-- Credit: @MBimrose
import OMAReductions.R_OeisA2407_conjecture_R2
import Mathlib

-- Builds on the merged reduction `reductions/OeisA2407.conjecture.R2.lean` by @perturbedmuffin.

/- Root-count refinement of `OMA.R_OeisA2407_conjecture_R2.H1`.

For `F k = 3 k (k+1) + 1`, let `rho d` be the number of roots of `F` modulo `d`.
The swapped short sum is `∑_{d≤√B} -μ(d) log d * N_B(d)`, where `N_B(d)` counts
`k ∈ [B,2B)` with `d ∣ F k`. Periodic counting gives
`|N_B(d) - B rho(d)/d| ≤ rho(d)`.

We prove `rho d ≤ 4 sqrt d` (by Chinese-remainder submultiplicativity and the
at-most-two-roots bound modulo prime powers), hence
`∑_{d≤x} rho(d) log d ≤ 4 x sqrt(x) log(x+2) = o(x^2)`.
The reduction splits `R2.H1` into `H1` (twisted Mertens lower bound `H1main`
for `-μ(d) rho(d) log d / d`) and `H2` (this elementary root-count bound);
`H2` is proved in this file, and `main_of_H1main` proves the target from `H1`
alone. -/

open scoped ArithmeticFunction ArithmeticFunction.Moebius BigOperators
open Filter Topology

namespace OMA.R_OeisA2407_conjecture_R2_H1_R1

/-- The cuban-prime polynomial. -/
private def F (k : ℕ) : ℕ := 3 * k * (k + 1) + 1

/-- Residues modulo `d` at which `F` vanishes. -/
private def rootsMod (d : ℕ) : Finset ℕ :=
  (Finset.range d).filter (fun r => F r % d = 0)

/-- Number of roots of `F` modulo `d`. -/
private def rho (d : ℕ) : ℕ := (rootsMod d).card

/-- Twisted Mertens lower bound. -/
private def H1main : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ x ≥ N,
    c ≤ ∑ d ∈ Finset.Ico 1 (x + 1),
      -((μ d : ℝ) * Real.log d) * (rho d : ℝ) / d

/-- Elementary error bound on the root-count average. -/
private def H2err : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 1 ≤ x →
    (∑ d ∈ Finset.Ico 1 (x + 1), (rho d : ℝ) * Real.log d)
      ≤ C * (x : ℝ) * Real.sqrt (x : ℝ) * (Real.log ((x : ℝ) + 2))

/-- Reduction hypothesis: twisted Mertens lower bound for `-μ(d) rho(d) log d / d`. -/
def H1 : Prop := H1main

/-- Reduction hypothesis: elementary root-count average bound. -/
def H2 : Prop := H2err

lemma F_modEq {a b m : ℕ} (h : a ≡ b [MOD m]) : F a ≡ F b [MOD m] := by
  have h1 : a + 1 ≡ b + 1 [MOD m] := h.add Nat.ModEq.rfl
  have h2 : a * (a + 1) ≡ b * (b + 1) [MOD m] := h.mul h1
  have h3 : 3 * (a * (a + 1)) ≡ 3 * (b * (b + 1)) [MOD m] := h2.mul_left 3
  have h4 : 3 * (a * (a + 1)) + 1 ≡ 3 * (b * (b + 1)) + 1 [MOD m] :=
    h3.add Nat.ModEq.rfl
  simpa [F, mul_assoc] using h4

lemma mem_rootsMod {d r : ℕ} :
    r ∈ rootsMod d ↔ r < d ∧ F r % d = 0 := by
  simp [rootsMod]

lemma rho_mul_le {m n : ℕ} (hcop : m.Coprime n) : rho (m * n) ≤ rho m * rho n := by
  classical
  let f : ℕ → ℕ × ℕ := fun r => (r % m, r % n)
  have hmap : Set.MapsTo f (rootsMod (m * n) : Set ℕ)
      (((rootsMod m).product (rootsMod n) : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
    intro r hr
    have hr' : r < m * n ∧ F r % (m * n) = 0 := mem_rootsMod.mp hr
    rw [Finset.mem_coe]
    change f r ∈ rootsMod m ×ˢ rootsMod n
    rw [Finset.mem_product]
    have hmpos : 0 < m := by
      by_contra hm
      have hm0 : m = 0 := by omega
      have : r < 0 := by simpa [hm0] using hr'.1
      omega
    have hnpos : 0 < n := by
      by_contra hn
      have hn0 : n = 0 := by omega
      have : r < 0 := by simpa [hn0] using hr'.1
      omega
    constructor
    · rw [mem_rootsMod]
      refine ⟨Nat.mod_lt r hmpos, ?_⟩
      have hdvd : m * n ∣ F r := Nat.dvd_of_mod_eq_zero hr'.2
      have hmdvd : m ∣ F r := (dvd_mul_right m n).trans hdvd
      have hF := F_modEq (Nat.mod_modEq r m)
      have hzero : F (r % m) ≡ 0 [MOD m] :=
        hF.trans (Nat.modEq_zero_iff_dvd.mpr hmdvd)
      exact Nat.dvd_iff_mod_eq_zero.mp (Nat.modEq_zero_iff_dvd.mp hzero)
    · rw [mem_rootsMod]
      refine ⟨Nat.mod_lt r hnpos, ?_⟩
      have hdvd : m * n ∣ F r := Nat.dvd_of_mod_eq_zero hr'.2
      have hndvd : n ∣ F r := (dvd_mul_left n m).trans hdvd
      have hF := F_modEq (Nat.mod_modEq r n)
      have hzero : F (r % n) ≡ 0 [MOD n] :=
        hF.trans (Nat.modEq_zero_iff_dvd.mpr hndvd)
      exact Nat.dvd_iff_mod_eq_zero.mp (Nat.modEq_zero_iff_dvd.mp hzero)
  have hinj : (rootsMod (m * n) : Set ℕ).InjOn f := by
    intro a ha b hb hab
    simp only [f, Prod.mk.injEq] at hab
    rw [Finset.mem_coe, mem_rootsMod] at ha hb
    have hma : a ≡ b [MOD m] := by
      have h1 : a % m ≡ a [MOD m] := Nat.mod_modEq a m
      have h2 : b % m ≡ b [MOD m] := Nat.mod_modEq b m
      exact h1.symm.trans (hab.1 ▸ h2)
    have hna : a ≡ b [MOD n] := by
      have h1 : a % n ≡ a [MOD n] := Nat.mod_modEq a n
      have h2 : b % n ≡ b [MOD n] := Nat.mod_modEq b n
      exact h1.symm.trans (hab.2 ▸ h2)
    have hAnd : a ≡ b [MOD m] ∧ a ≡ b [MOD n] := ⟨hma, hna⟩
    have hmul : a ≡ b [MOD m * n] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp hAnd
    exact Nat.ModEq.eq_of_lt_of_lt hmul ha.1 hb.1
  have hcard := Finset.card_le_card_of_injOn f hmap hinj
  simpa [rho, Finset.card_product] using hcard

lemma F_odd (k : ℕ) : Odd (F k) := by
  rcases Nat.even_mul_succ_self k with ⟨t, ht⟩
  refine ⟨3 * t, ?_⟩
  unfold F
  calc 3 * k * (k + 1) + 1 = 3 * (k * (k + 1)) + 1 := by ring
    _ = 3 * (t + t) + 1 := by rw [ht]
    _ = 2 * (3 * t) + 1 := by ring

lemma roots_two_pow_empty {e : ℕ} (he : 1 ≤ e) : rootsMod (2 ^ e) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro r hr
  rw [mem_rootsMod] at hr
  have hdvd : 2 ^ e ∣ F r := Nat.dvd_of_mod_eq_zero hr.2
  have h2 : 2 ∣ F r := (dvd_pow_self 2 (by omega : e ≠ 0)).trans hdvd
  rcases F_odd r with ⟨t, ht⟩
  have h2dvd : 2 ∣ 2 * t + 1 := by simpa [ht] using h2
  rcases h2dvd with ⟨u, hu⟩
  omega

lemma F_mod_three (k : ℕ) : F k % 3 = 1 := by
  have h : F k = 3 * (k * (k + 1)) + 1 := by unfold F; ring
  rw [h]
  omega

lemma roots_three_pow_empty {e : ℕ} (he : 1 ≤ e) : rootsMod (3 ^ e) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro r hr
  rw [mem_rootsMod] at hr
  have hdvd : 3 ^ e ∣ F r := Nat.dvd_of_mod_eq_zero hr.2
  have h3 : 3 ∣ F r := (dvd_pow_self 3 (by omega : e ≠ 0)).trans hdvd
  have hmod : F r % 3 = 0 := Nat.dvd_iff_mod_eq_zero.mp h3
  rw [F_mod_three] at hmod
  omega

lemma four_mul_F (s : ℕ) : 4 * F s = 3 * (2 * s + 1) ^ 2 + 1 := by
  unfold F
  ring

lemma root_pair_le {p e r s : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (he : 1 ≤ e) (hrs : r ≤ s)
    (hr : r ∈ rootsMod (p ^ e)) (hs : s ∈ rootsMod (p ^ e)) :
    s = r ∨ s = p ^ e - 1 - r := by
  have hr' := mem_rootsMod.mp hr
  have hs' := mem_rootsMod.mp hs
  have hp5 : 5 ≤ p := by
    have h2 := hp.two_le
    have hp4 : p ≠ 4 := by rintro rfl; norm_num at hp
    omega
  let t := s - r
  have hs_eq : s = r + t := by omega
  have hFr : (F r : ZMod (p ^ e)) = 0 :=
    (ZMod.natCast_eq_zero_iff (F r) (p ^ e)).mpr (Nat.dvd_of_mod_eq_zero hr'.2)
  have hFs : (F s : ZMod (p ^ e)) = 0 :=
    (ZMod.natCast_eq_zero_iff (F s) (p ^ e)).mpr (Nat.dvd_of_mod_eq_zero hs'.2)
  have hdiff : F s = F r + 3 * t * (s + r + 1) := by
    rw [hs_eq]
    unfold F
    ring
  have htermZ : (((3 * t * (s + r + 1) : ℕ)) : ZMod (p ^ e)) = 0 := by
    have hcast : ((F s : ℕ) : ZMod (p ^ e)) =
        (F r : ℕ) + (3 * t * (s + r + 1) : ℕ) := by
      rw [hdiff]
      push_cast
      ring
    rw [hFs, hFr, zero_add] at hcast
    exact hcast.symm
  have hdiv3 : p ^ e ∣ 3 * t * (s + r + 1) :=
    (ZMod.natCast_eq_zero_iff (3 * t * (s + r + 1)) (p ^ e)).mp htermZ
  have hcop3 : Nat.Coprime (p ^ e) 3 := by
    have hnd : ¬ p ∣ 3 := by
      intro hd
      have hle : p ≤ 3 := Nat.le_of_dvd (by norm_num) hd
      omega
    have hcop : Nat.Coprime p 3 := hp.coprime_iff_not_dvd.mpr hnd
    exact (Nat.coprime_pow_left_iff (by omega : 0 < e) p 3).mpr hcop
  have hdiv : p ^ e ∣ t * (s + r + 1) := by
    have h' : p ^ e ∣ 3 * (t * (s + r + 1)) := by
      simpa [mul_assoc] using hdiv3
    exact hcop3.dvd_of_dvd_mul_left h'
  have hnotboth : ¬ (p ∣ t ∧ p ∣ s + r + 1) := by
    rintro ⟨hpt, hpsum⟩
    have hp2s1 : p ∣ 2 * s + 1 := by
      have hsum' : (s - r) + (s + r + 1) = 2 * s + 1 := by omega
      rw [← hsum']
      exact dvd_add hpt hpsum
    have hFs' : p ∣ F s := by
      have hpe : p ∣ p ^ e := dvd_pow_self p (by omega : e ≠ 0)
      exact hpe.trans (Nat.dvd_of_mod_eq_zero hs'.2)
    have hFsz : (F s : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (F s) p).mpr hFs'
    have hlinz : ((2 * s + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff (2 * s + 1) p).mpr hp2s1
    have hfour : (4 : ZMod p) * (F s : ZMod p) =
        3 * ((2 * s + 1 : ZMod p)) ^ 2 + 1 := by
      have hnat : (4 : ℕ) * F s = 3 * (2 * s + 1) ^ 2 + 1 := four_mul_F s
      have hcast := congrArg (fun n : ℕ => (n : ZMod p)) hnat
      push_cast at hcast
      simpa [mul_assoc] using hcast
    have hlinz' : (2 : ZMod p) * (s : ZMod p) + 1 = 0 := by
      have htmp := hlinz
      push_cast at htmp
      simpa using htmp
    rw [hFsz, hlinz'] at hfour
    have h1z : (1 : ZMod p) = 0 := by simpa using hfour.symm
    have hp1 : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp (by simpa using h1z)
    exact hp.not_dvd_one hp1
  have hcase : p ^ e ∣ t ∨ p ^ e ∣ s + r + 1 := by
    by_cases hpdivt : p ∣ t
    · have hpndiv : ¬ p ∣ s + r + 1 := fun h => hnotboth ⟨hpdivt, h⟩
      have hcop : Nat.Coprime (p ^ e) (s + r + 1) :=
        (Nat.coprime_pow_left_iff (by omega : 0 < e) p (s + r + 1)).mpr
          (hp.coprime_iff_not_dvd.mpr hpndiv)
      exact Or.inl (hcop.dvd_mul_right.mp hdiv)
    · have hcop : Nat.Coprime (p ^ e) t :=
        (Nat.coprime_pow_left_iff (by omega : 0 < e) p t).mpr
          (hp.coprime_iff_not_dvd.mpr hpdivt)
      exact Or.inr (hcop.dvd_mul_left.mp hdiv)
  rcases hcase with hdivt | hdivsum
  · have htlt : t < p ^ e := by dsimp [t]; omega
    have ht0 : t = 0 := Nat.eq_zero_of_dvd_of_lt hdivt htlt
    left
    omega
  · have hpossum : 0 < s + r + 1 := by omega
    have hlt2 : s + r + 1 < 2 * p ^ e := by omega
    obtain ⟨k, hk⟩ := hdivsum
    have hkpos : 0 < k := by
      by_contra hk0
      have hkz : k = 0 := by omega
      rw [hkz, mul_zero] at hk
      omega
    have hklt2 : k < 2 := by
      by_contra hk2
      have hk2' : 2 ≤ k := by omega
      have hmul : p ^ e * 2 ≤ p ^ e * k := Nat.mul_le_mul_left _ hk2'
      omega
    have hk1 : k = 1 := by omega
    rw [hk1, mul_one] at hk
    right
    omega

lemma rho_one : rho 1 = 1 := by
  decide

lemma roots_prime_pow_card_le_two {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    rho (p ^ e) ≤ 2 := by
  by_cases hp2 : p = 2
  · subst p
    rw [rho, roots_two_pow_empty he]
    simp
  by_cases hp3 : p = 3
  · subst p
    rw [rho, roots_three_pow_empty he]
    simp
  by_cases hempty : rootsMod (p ^ e) = ∅
  · rw [rho, hempty]
    simp
  · obtain ⟨r, hr⟩ : (rootsMod (p ^ e)).Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    have hsub : rootsMod (p ^ e) ⊆ {r, p ^ e - 1 - r} := by
      intro s hs
      rw [Finset.mem_insert, Finset.mem_singleton]
      have hslt : s < p ^ e := (mem_rootsMod.mp hs).1
      have hrlt : r < p ^ e := (mem_rootsMod.mp hr).1
      by_cases hle : r ≤ s
      · exact root_pair_le hp hp2 hp3 he hle hr hs
      · have hsle : s ≤ r := by omega
        rcases root_pair_le hp hp2 hp3 he hsle hs hr with hsr | hsr
        · left; omega
        · right; omega
    have hcard := Finset.card_le_card hsub
    have h2 : ({r, p ^ e - 1 - r} : Finset ℕ).card ≤ 2 := by
      calc ({r, p ^ e - 1 - r} : Finset ℕ).card
          ≤ ({p ^ e - 1 - r} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    exact le_trans hcard h2

lemma rho_prod_le {ι : Type*} (s : Finset ι) (g : ι → ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (g i) (g j)) :
    rho (∏ i ∈ s, g i) ≤ ∏ i ∈ s, rho (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [rho_one]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hcop_rest : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (g i) (g j) := by
        intro i hi j hj hij
        exact hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
      have hcop_a : Nat.Coprime (g a) (∏ i ∈ s, g i) := by
        refine (Nat.coprime_prod_right_iff).mpr ?_
        intro i hi
        exact hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi)
          (fun h => ha (h ▸ hi))
      calc rho (g a * ∏ i ∈ s, g i)
          ≤ rho (g a) * rho (∏ i ∈ s, g i) := rho_mul_le hcop_a
        _ ≤ rho (g a) * ∏ i ∈ s, rho (g i) :=
            Nat.mul_le_mul_left _ (ih hcop_rest)

lemma rho_le_two_pow_primeFactors (d : ℕ) :
    rho d ≤ 2 ^ d.primeFactors.card := by
  by_cases hd : d = 0
  · subst d
    simp [rho, rootsMod]
  have hprod : d = ∏ p ∈ d.primeFactors, p ^ d.factorization p :=
    Nat.prod_primeFactors_pow_factorization hd
  have hbound : rho d ≤ ∏ p ∈ d.primeFactors, rho (p ^ d.factorization p) := by
    conv_lhs => rw [hprod]
    refine rho_prod_le d.primeFactors (fun p => p ^ d.factorization p) ?_
    intro p hp q hq hne
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    exact Nat.coprime_pow_primes _ _ hpp hqp hne
  have hfac : ∀ p ∈ d.primeFactors, rho (p ^ d.factorization p) ≤ 2 := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have hpos : 1 ≤ d.factorization p :=
      (Nat.Prime.dvd_iff_one_le_factorization hpp hd).mp hdvd
    exact roots_prime_pow_card_le_two hpp hpos
  calc rho d ≤ ∏ p ∈ d.primeFactors, rho (p ^ d.factorization p) := hbound
    _ ≤ ∏ _p ∈ d.primeFactors, 2 :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => hfac p hp)
    _ = 2 ^ d.primeFactors.card := by simp

lemma four_pow_card_primeFactors_le {d : ℕ} (hd : d ≠ 0) :
    4 ^ d.primeFactors.card ≤ 4 * d := by
  have hprod := Nat.prod_primeFactors_pow_factorization hd
  let c : ℕ → ℕ := fun p => if p = 2 ∨ p = 3 then 2 else 1
  have hlocal : ∀ p ∈ d.primeFactors, 4 ≤ c p * p ^ d.factorization p := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
    have he : 1 ≤ d.factorization p :=
      (Nat.Prime.dvd_iff_one_le_factorization hpp hd).mp hdvd
    by_cases hp2 : p = 2
    · subst p
      simp only [c, true_or, if_true]
      have h2e : 2 ≤ 2 ^ d.factorization 2 := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ d.factorization 2 := Nat.pow_le_pow_right (by norm_num) he
      omega
    by_cases hp3 : p = 3
    · subst p
      simp only [c, or_true, if_true]
      have h3e : 3 ≤ 3 ^ d.factorization 3 := by
        calc 3 = 3 ^ 1 := by norm_num
          _ ≤ 3 ^ d.factorization 3 := Nat.pow_le_pow_right (by norm_num) he
      have : 6 ≤ 2 * 3 ^ d.factorization 3 := Nat.mul_le_mul_left 2 h3e
      omega
    · have hp5 : 5 ≤ p := by
        have h2 := hpp.two_le
        have hp4 : p ≠ 4 := by rintro rfl; norm_num at hpp
        omega
      have hcp : c p = 1 := by
        simp only [c]
        have : ¬ (p = 2 ∨ p = 3) := by omega
        simp [this]
      have hpe : p ≤ p ^ d.factorization p := by
        calc p = p ^ 1 := by rw [pow_one]
          _ ≤ p ^ d.factorization p := Nat.pow_le_pow_right hpp.pos he
      rw [hcp, one_mul]
      omega
  have hc : ∏ p ∈ d.primeFactors, c p ≤ 4 := by
    have hsplit := Finset.prod_filter_mul_prod_filter_not d.primeFactors
      (fun p => p = 2 ∨ p = 3) c
    have hnot : ∏ p ∈ d.primeFactors.filter (fun p => ¬ (p = 2 ∨ p = 3)), c p = 1 := by
      refine Finset.prod_eq_one ?_
      intro p hp
      simp only [Finset.mem_filter] at hp
      have hnot' : ¬ (p = 2 ∨ p = 3) := hp.2
      simp [c, hnot']
    have hfil : ∏ p ∈ d.primeFactors.filter (fun p => p = 2 ∨ p = 3), c p
        = 2 ^ (d.primeFactors.filter (fun p => p = 2 ∨ p = 3)).card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl ?_
      intro p hp
      simp only [Finset.mem_filter] at hp
      simp [c, hp.2]
    rw [hnot, mul_one, hfil] at hsplit
    rw [← hsplit]
    have hsub : d.primeFactors.filter (fun p => p = 2 ∨ p = 3) ⊆ ({2, 3} : Finset ℕ) := by
      intro p hp
      simp only [Finset.mem_filter] at hp
      simpa using hp.2
    have hcard : (d.primeFactors.filter (fun p => p = 2 ∨ p = 3)).card ≤ 2 := by
      calc (d.primeFactors.filter (fun p => p = 2 ∨ p = 3)).card
          ≤ ({2, 3} : Finset ℕ).card := Finset.card_le_card hsub
        _ = 2 := by simp
    calc 2 ^ (d.primeFactors.filter (fun p => p = 2 ∨ p = 3)).card
        ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hcard
      _ = 4 := by norm_num
  calc 4 ^ d.primeFactors.card
      = ∏ _p ∈ d.primeFactors, (4 : ℕ) := by simp
    _ ≤ ∏ p ∈ d.primeFactors, (c p * p ^ d.factorization p) :=
        Finset.prod_le_prod' (fun p hp => hlocal p hp)
    _ = (∏ p ∈ d.primeFactors, c p) * d := by
        rw [Finset.prod_mul_distrib, ← hprod]
    _ ≤ 4 * d := Nat.mul_le_mul_right d hc

lemma rho_le_four_sqrt (d : ℕ) :
    (rho d : ℝ) ≤ 4 * Real.sqrt (d : ℝ) := by
  by_cases hd : d = 0
  · subst d
    simp [rho, rootsMod]
  have h4 := four_pow_card_primeFactors_le hd
  have hrho := rho_le_two_pow_primeFactors d
  have hsq_nat : rho d ^ 2 ≤ 4 * d := by
    calc rho d ^ 2 ≤ (2 ^ d.primeFactors.card) ^ 2 :=
          Nat.pow_le_pow_left hrho 2
      _ = 4 ^ d.primeFactors.card := by
          rw [← pow_mul, mul_comm, pow_mul]
          norm_num
      _ ≤ 4 * d := h4
  have hsq : (rho d : ℝ) ^ 2 ≤ 4 * (d : ℝ) := by exact_mod_cast hsq_nat
  have hsq' : (rho d : ℝ) ^ 2 ≤ (4 * Real.sqrt (d : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hrho0 : (0 : ℝ) ≤ rho d := Nat.cast_nonneg _
  have hR0 : (0 : ℝ) ≤ 4 * Real.sqrt (d : ℝ) := by positivity
  exact (sq_le_sq₀ hrho0 hR0).mp hsq'


lemma sum_rho_log_le (x : ℕ) (hx : 1 ≤ x) :
    (∑ d ∈ Finset.Ico 1 (x + 1), (rho d : ℝ) * Real.log d)
      ≤ 4 * (x : ℝ) * Real.sqrt (x : ℝ) * (Real.log ((x : ℝ) + 2)) := by
  have hterm : ∀ d ∈ Finset.Ico 1 (x + 1),
      (rho d : ℝ) * Real.log d
        ≤ (4 * Real.sqrt (x : ℝ)) * Real.log ((x : ℝ) + 2) := by
    intro d hd
    have hdmem := Finset.mem_Ico.mp hd
    have hd1 : 1 ≤ d := hdmem.1
    have hdx : d ≤ x := by omega
    have hlogd0 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
    have hlogx0 : 0 ≤ Real.log ((x : ℝ) + 2) := by
      apply Real.log_nonneg
      have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
      linarith
    have hlog_le : Real.log (d : ℝ) ≤ Real.log ((x : ℝ) + 2) := by
      apply Real.log_le_log
      · exact_mod_cast (show 0 < d by omega)
      · have : (d : ℝ) ≤ x := by exact_mod_cast hdx
        linarith
    have hsqrt_le : Real.sqrt (d : ℝ) ≤ Real.sqrt (x : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hdx)
    have hrho_le := rho_le_four_sqrt d
    calc (rho d : ℝ) * Real.log (d : ℝ)
        ≤ (4 * Real.sqrt (d : ℝ)) * Real.log ((x : ℝ) + 2) := by
          exact mul_le_mul hrho_le hlog_le hlogd0 (by positivity)
      _ ≤ (4 * Real.sqrt (x : ℝ)) * Real.log ((x : ℝ) + 2) := by
          apply mul_le_mul_of_nonneg_right _ hlogx0
          exact mul_le_mul_of_nonneg_left hsqrt_le (by norm_num)
  have hsumle := Finset.sum_le_sum hterm
  have hcard : (Finset.Ico 1 (x + 1)).card = x := by
    simp
  have hsumconst : (∑ _d ∈ Finset.Ico 1 (x + 1),
      (4 * Real.sqrt (x : ℝ)) * Real.log ((x : ℝ) + 2))
      = (x : ℝ) * ((4 * Real.sqrt (x : ℝ)) * Real.log ((x : ℝ) + 2)) := by
    rw [Finset.sum_const, hcard]
    simp [nsmul_eq_mul]
  calc (∑ d ∈ Finset.Ico 1 (x + 1), (rho d : ℝ) * Real.log d)
      ≤ (∑ _d ∈ Finset.Ico 1 (x + 1),
          (4 * Real.sqrt (x : ℝ)) * Real.log ((x : ℝ) + 2)) := hsumle
    _ = (x : ℝ) * ((4 * Real.sqrt (x : ℝ)) * Real.log ((x : ℝ) + 2)) := hsumconst
    _ = 4 * (x : ℝ) * Real.sqrt (x : ℝ) * Real.log ((x : ℝ) + 2) := by ring

lemma H2err_proved : H2err := by
  refine ⟨4, by norm_num, ?_⟩
  intro x hx
  exact sum_rho_log_le x hx

lemma H2_proved : H2 := H2err_proved

lemma F_pos (k : ℕ) : 0 < F k := by
  unfold F; omega

lemma F_periodic_mod (d : ℕ) : Function.Periodic (fun k : ℕ => F k % d) d := by
  intro k
  change F (k + d) % d = F k % d
  have hF : F (k + d) = F k + d * (3 * (2 * k + d + 1)) := by
    unfold F
    ring
  rw [hF, Nat.add_mul_mod_self_left]

lemma pred_periodic (d : ℕ) : Function.Periodic (fun k : ℕ => d ∣ F k) d := by
  intro k
  change (d ∣ F (k + d)) = (d ∣ F k)
  exact propext (by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
    have hper := F_periodic_mod d k
    change F (k + d) % d = F k % d at hper
    exact iff_of_eq (congrArg (fun z => z = 0) hper))

/-- A block of exactly `d` consecutive integers contains `rho d` roots. -/
lemma block_card (d B : ℕ) :
    ((Finset.Ico B (B + d)).filter (fun k => d ∣ F k)).card = rho d := by
  rw [Nat.filter_Ico_card_eq_of_periodic B d (fun k => d ∣ F k) (pred_periodic d)]
  rw [Nat.count_eq_card_filter_range]
  unfold rho rootsMod
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hk, hdvd⟩
    exact ⟨hk, Nat.dvd_iff_mod_eq_zero.mp hdvd⟩
  · rintro ⟨hk, hmod⟩
    exact ⟨hk, Nat.dvd_iff_mod_eq_zero.mpr hmod⟩

/-- `q` consecutive full blocks contain `q * rho d` roots. -/
lemma blocks_card (d B q : ℕ) :
    ((Finset.Ico B (B + q * d)).filter (fun k => d ∣ F k)).card = q * rho d := by
  induction q with
  | zero => simp
  | succ q ih =>
      have hle1 : B ≤ B + q * d := Nat.le_add_right _ _
      have hle2 : B + q * d ≤ B + (q + 1) * d := by
        have : q * d ≤ (q + 1) * d := Nat.mul_le_mul_right d (Nat.le_succ q)
        omega
      have hsplit : Finset.Ico B (B + (q + 1) * d)
          = Finset.Ico B (B + q * d) ∪ Finset.Ico (B + q * d) (B + (q + 1) * d) := by
        rw [Finset.Ico_union_Ico_eq_Ico hle1 hle2]
      have hdisj : Disjoint
          ((Finset.Ico B (B + q * d)).filter (fun k => d ∣ F k))
          ((Finset.Ico (B + q * d) (B + (q + 1) * d)).filter (fun k => d ∣ F k)) :=
        Finset.disjoint_filter_filter
          (Finset.Ico_disjoint_Ico_consecutive B (B + q * d) (B + (q + 1) * d))
      have hsucc : B + (q + 1) * d = (B + q * d) + d := by ring
      rw [hsucc] at hsplit hdisj ⊢
      rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj, ih,
        block_card d (B + q * d)]
      ring

/-- A remainder block shorter than `d` contains at most `rho d` roots. -/
lemma short_block_card (d A r : ℕ) (hr : r < d) :
    ((Finset.Ico A (A + r)).filter (fun k => d ∣ F k)).card ≤ rho d := by
  let T : Finset ℕ := (Finset.Ico A (A + r)).filter (fun k => d ∣ F k)
  refine Finset.card_le_card_of_injOn (fun k : ℕ => k % d) ?_ ?_
  · intro k hk
    have hk' := Finset.mem_filter.mp hk
    change k % d ∈ rootsMod d
    unfold rootsMod
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    have hper := (F_periodic_mod d).map_mod_nat k
    rw [hper]
    exact Nat.dvd_iff_mod_eq_zero.mp hk'.2
  · intro k1 hk1 k2 hk2 hmod
    have hk1I := Finset.mem_Ico.mp (Finset.mem_filter.mp hk1).1
    have hk2I := Finset.mem_Ico.mp (Finset.mem_filter.mp hk2).1
    -- injectivity on an interval of length r < d
    have hlt : ∀ k1 k2, k1 ∈ Finset.Ico A (A + r) → k2 ∈ Finset.Ico A (A + r) →
        k1 % d = k2 % d → k1 = k2 := by
      intro u v hu hv huv
      rcases le_total u v with huvle | hvule
      · have hdvd : d ∣ v - u := (Nat.modEq_iff_dvd' huvle).mp huv
        have hsub_lt : v - u < d := by
          have : v < A + r := (Finset.mem_Ico.mp hv).2
          have : u ≥ A := (Finset.mem_Ico.mp hu).1
          omega
        have hzero : v - u = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hsub_lt
        omega
      · have hdvd : d ∣ u - v := (Nat.modEq_iff_dvd' hvule).mp huv.symm
        have hsub_lt : u - v < d := by
          have : u < A + r := (Finset.mem_Ico.mp hu).2
          have : v ≥ A := (Finset.mem_Ico.mp hv).1
          omega
        have hzero : u - v = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hsub_lt
        omega
    exact hlt k1 k2 (Finset.mem_filter.mp hk1).1 (Finset.mem_filter.mp hk2).1 hmod

/-- Periodic counting of divisor conditions in a block. -/
lemma count_error (d B : ℕ) (hd : 0 < d) :
    |(((Finset.Ico B (2 * B)).filter (fun k => d ∣ F k)).card : ℝ)
        - (B : ℝ) * (rho d : ℝ) / (d : ℝ)| ≤ (rho d : ℝ) := by
  let q : ℕ := B / d
  let r : ℕ := B % d
  have hBdec : B = q * d + r := by
    have h := Nat.div_add_mod B d
    dsimp [q, r]
    rw [mul_comm d (B / d)] at h
    exact h.symm
  have hr_lt : r < d := Nat.mod_lt B hd
  let A : ℕ := B + q * d
  have h2B : 2 * B = A + r := by
    dsimp [A]
    calc 2 * B = B + B := by ring
      _ = B + (q * d + r) := by rw [hBdec]
      _ = B + q * d + r := by ring
  have hA_ge : B ≤ A := by
    dsimp [A]; omega
  have hA_le : A ≤ 2 * B := by omega
  have hsplit : Finset.Ico B (2 * B)
      = Finset.Ico B A ∪ Finset.Ico A (2 * B) := by
    rw [Finset.Ico_union_Ico_eq_Ico hA_ge hA_le]
  have hdisj : Disjoint
      ((Finset.Ico B A).filter (fun k => d ∣ F k))
      ((Finset.Ico A (2 * B)).filter (fun k => d ∣ F k)) :=
    Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive B A (2 * B))
  let rem : ℕ := ((Finset.Ico A (2 * B)).filter (fun k => d ∣ F k)).card
  have hNcard : ((Finset.Ico B (2 * B)).filter (fun k => d ∣ F k)).card
      = q * rho d + rem := by
    rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
    have hfull : ((Finset.Ico B A).filter (fun k => d ∣ F k)).card = q * rho d := by
      dsimp [A]
      exact blocks_card d B q
    rw [hfull]
  have hrem_le : rem ≤ rho d := by
    dsimp [rem]
    rw [show 2 * B = A + r from h2B]
    exact short_block_card d A r hr_lt
  have hNreal : (((Finset.Ico B (2 * B)).filter (fun k => d ∣ F k)).card : ℝ)
      = (q : ℝ) * (rho d : ℝ) + (rem : ℝ) := by
    rw [hNcard]
    push_cast
    ring
  have hBreal : (B : ℝ) = (q : ℝ) * (d : ℝ) + (r : ℝ) := by
    rw [hBdec]
    push_cast
    ring
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hBover : (B : ℝ) / (d : ℝ) = (q : ℝ) + (r : ℝ) / (d : ℝ) := by
    rw [hBreal]
    field_simp [ne_of_gt hdR]
  have hdelta : (((Finset.Ico B (2 * B)).filter (fun k => d ∣ F k)).card : ℝ)
      - (B : ℝ) * (rho d : ℝ) / (d : ℝ)
      = (rem : ℝ) - (r : ℝ) * (rho d : ℝ) / (d : ℝ) := by
    rw [hNreal, hBreal]
    field_simp [ne_of_gt hdR]
    ring
  rw [hdelta, abs_le]
  constructor
  · have hr_le : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast (le_of_lt hr_lt)
    have hrho0 : (0 : ℝ) ≤ rho d := Nat.cast_nonneg _
    have hrem0 : (0 : ℝ) ≤ rem := Nat.cast_nonneg _
    have hfrac : (r : ℝ) * (rho d : ℝ) / (d : ℝ) ≤ (rho d : ℝ) := by
      rw [div_le_iff₀ hdR]
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
      nlinarith
    linarith
  · have hremle : (rem : ℝ) ≤ (rho d : ℝ) := by exact_mod_cast hrem_le
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have hrho0 : (0 : ℝ) ≤ rho d := Nat.cast_nonneg _
    have hfrac0 : (0 : ℝ) ≤ (r : ℝ) * (rho d : ℝ) / (d : ℝ) := by positivity
    linarith

/-- Swap the finite sums in the short divisor sum. -/
lemma short_sum_eq (B : ℕ) :
    (∑ k ∈ Finset.Ico B (2 * B),
        ∑ d ∈ (F k).divisors.filter (fun d => d ^ 2 ≤ B),
          -((μ d : ℝ) * Real.log d))
      = ∑ d ∈ Finset.Ico 1 (B.sqrt + 1),
          -((μ d : ℝ) * Real.log d) *
            (((Finset.Ico B (2 * B)).filter (fun k => d ∣ F k)).card : ℝ) := by
  let S : Finset ℕ := Finset.Ico 1 (B.sqrt + 1)
  have hmem : ∀ k : ℕ, (F k).divisors.filter (fun d => d ^ 2 ≤ B)
      = S.filter (fun d => d ∣ F k) := by
    intro k
    ext d
    constructor
    · intro hd
      rw [Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hdvd, _hne⟩, hsq⟩ := hd
      have hdpos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (F_pos k)
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨hdpos, ?_⟩, hdvd⟩
      rw [Nat.lt_succ_iff, Nat.le_sqrt']
      exact hsq
    · intro hd
      rw [Finset.mem_filter, Finset.mem_Ico] at hd
      obtain ⟨⟨_hd1, hdS⟩, hdvd⟩ := hd
      rw [Finset.mem_filter, Nat.mem_divisors]
      refine ⟨⟨hdvd, (F_pos k).ne'⟩, ?_⟩
      rw [← Nat.le_sqrt']
      exact Nat.lt_succ_iff.mp hdS
  calc
    (∑ k ∈ Finset.Ico B (2 * B),
        ∑ d ∈ (F k).divisors.filter (fun d => d ^ 2 ≤ B),
          -((μ d : ℝ) * Real.log d))
        = ∑ k ∈ Finset.Ico B (2 * B),
            ∑ d ∈ S, if d ∣ F k then -((μ d : ℝ) * Real.log d) else 0 := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [hmem k, Finset.sum_filter]
    _ = ∑ d ∈ S, ∑ k ∈ Finset.Ico B (2 * B),
            if d ∣ F k then -((μ d : ℝ) * Real.log d) else 0 := by
          exact Finset.sum_comm
    _ = ∑ d ∈ S, -((μ d : ℝ) * Real.log d) *
            (((Finset.Ico B (2 * B)).filter (fun k => d ∣ F k)).card : ℝ) := by
          apply Finset.sum_congr rfl
          intro d hd
          rw [← Finset.sum_filter]
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring

/-- The elementary error bound is `o(x^2)`. -/
lemma error_o_sq (C c : ℝ) (hC : 0 < C) (hc : 0 < c) :
    ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
      C * (x : ℝ) * Real.sqrt (x : ℝ) * Real.log ((x : ℝ) + 2)
        ≤ (c / 4) * (x : ℝ) ^ 2 := by
  have hmap : Tendsto (fun x : ℕ => (x : ℝ) + 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  have hlogO := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp_tendsto hmap
  have hε : 0 < c / (8 * C) := by positivity
  have hev := hlogO.def hε
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨max N 2, ?_⟩
  intro x hx
  have hxN : N ≤ x := le_trans (le_max_left _ _) hx
  have hx2 : 2 ≤ x := le_trans (le_max_right _ _) hx
  have h := hN x hxN
  have hx0 : (0 : ℝ) ≤ x := by positivity
  have hx2R : (2 : ℝ) ≤ x := by exact_mod_cast hx2
  have hlog0 : 0 ≤ Real.log ((x : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hpow0 : 0 ≤ ((x : ℝ) + 2) ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (by linarith) _
  simp only [Function.comp_def] at h
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hlog0, abs_of_nonneg hpow0, ← Real.sqrt_eq_rpow] at h
  have hsqrt_le : Real.sqrt ((x : ℝ) + 2) ≤ 2 * Real.sqrt (x : ℝ) := by
    have hle : (x : ℝ) + 2 ≤ 2 * (x : ℝ) := by linarith
    calc Real.sqrt ((x : ℝ) + 2)
        ≤ Real.sqrt (2 * (x : ℝ)) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt 2 * Real.sqrt (x : ℝ) := Real.sqrt_mul (by norm_num) _
      _ ≤ 2 * Real.sqrt (x : ℝ) := by
          have hs2 : Real.sqrt 2 ≤ 2 := by
            have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
            nlinarith [Real.sqrt_nonneg 2]
          exact mul_le_mul_of_nonneg_right hs2 (Real.sqrt_nonneg _)
  have hlog_le : Real.log ((x : ℝ) + 2) ≤ (c / (8 * C)) * (2 * Real.sqrt (x : ℝ)) := by
    calc Real.log ((x : ℝ) + 2) ≤ (c / (8 * C)) * Real.sqrt ((x : ℝ) + 2) := h
      _ ≤ (c / (8 * C)) * (2 * Real.sqrt (x : ℝ)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
  have hsqrt0 : 0 ≤ Real.sqrt (x : ℝ) := Real.sqrt_nonneg _
  have hs : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = (x : ℝ) := by
    rw [← sq, Real.sq_sqrt hx0]
  calc C * (x : ℝ) * Real.sqrt (x : ℝ) * Real.log ((x : ℝ) + 2)
      ≤ C * (x : ℝ) * Real.sqrt (x : ℝ) * ((c / (8 * C)) * (2 * Real.sqrt (x : ℝ))) := by
          apply mul_le_mul_of_nonneg_left hlog_le
          positivity
    _ = (c / 4) * (x : ℝ) ^ 2 := by
          have hC0 : C ≠ 0 := hC.ne'
          field_simp [hC0]
          rw [sq, hs]
          ring

/-- The root-count discrepancy estimate. -/
lemma discrepancy_bound (B : ℕ) (hB : 0 < B) :
    |(∑ d ∈ Finset.Ico 1 (B.sqrt + 1),
        (-((μ d : ℝ) * Real.log d)) *
          ((((Finset.Ico B (2 * B)).filter (fun k => d ∣ F k)).card : ℝ)
            - (B : ℝ) * (rho d : ℝ) / (d : ℝ)))|
      ≤ ∑ d ∈ Finset.Ico 1 (B.sqrt + 1), (rho d : ℝ) * Real.log d := by
  let S : Finset ℕ := Finset.Ico 1 (B.sqrt + 1)
  calc
    |(∑ d ∈ S,
        (-((μ d : ℝ) * Real.log d)) *
          ((((Finset.Ico B (2 * B)).filter (fun k => d ∣ F k)).card : ℝ)
            - (B : ℝ) * (rho d : ℝ) / (d : ℝ)))|
        ≤ ∑ d ∈ S,
            |(-((μ d : ℝ) * Real.log d)) *
              ((((Finset.Ico B (2 * B)).filter (fun k => d ∣ F k)).card : ℝ)
                - (B : ℝ) * (rho d : ℝ) / (d : ℝ))| := by
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ S, (rho d : ℝ) * Real.log d := by
          apply Finset.sum_le_sum
          intro d hd
          have hd1 : 1 ≤ d := (Finset.mem_Ico.mp hd).1
          have hdpos : 0 < d := by omega
          have hlog : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd1)
          have hmu : |(μ d : ℝ)| ≤ 1 := by
            have h := ArithmeticFunction.abs_moebius_le_one (n := d)
            exact_mod_cast h
          have hdelta := count_error d B hdpos
          rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hlog]
          have hleft : |(μ d : ℝ)| * Real.log (d : ℝ) *
              |((((Finset.Ico B (2 * B)).filter (fun k => d ∣ F k)).card : ℝ)
                - (B : ℝ) * (rho d : ℝ) / (d : ℝ))|
              ≤ 1 * Real.log (d : ℝ) * (rho d : ℝ) := by
            gcongr
          calc
            |(μ d : ℝ)| * Real.log (d : ℝ) *
                |((((Finset.Ico B (2 * B)).filter (fun k => d ∣ F k)).card : ℝ)
                  - (B : ℝ) * (rho d : ℝ) / (d : ℝ))|
                ≤ 1 * Real.log (d : ℝ) * (rho d : ℝ) := hleft
            _ = (rho d : ℝ) * Real.log d := by ring

theorem main_with_error (h1 : H1main) (h2 : H2err) :
    OMA.R_OeisA2407_conjecture_R2.H1 := by
  obtain ⟨c, hc, N₁, h₁⟩ := h1
  obtain ⟨C, hC, h₂⟩ := h2
  obtain ⟨Nerr, herr⟩ := error_o_sq C c hC hc
  let M : ℕ := max (max N₁ Nerr) 1
  refine ⟨c / 2, by positivity, M ^ 2 + 1, ?_⟩
  intro B hB
  have hxM : M ≤ B.sqrt := by
    rw [Nat.le_sqrt']
    have : M ^ 2 ≤ B := by omega
    exact this
  have hN₁M : N₁ ≤ M :=
    le_trans (le_max_left N₁ Nerr) (le_max_left (max N₁ Nerr) 1)
  have hNerrM : Nerr ≤ M :=
    le_trans (le_max_right N₁ Nerr) (le_max_left (max N₁ Nerr) 1)
  have h1M : 1 ≤ M := le_max_right (max N₁ Nerr) 1
  have hxN₁ : N₁ ≤ B.sqrt := le_trans hN₁M hxM
  have hxNerr : Nerr ≤ B.sqrt := le_trans hNerrM hxM
  have hx1 : 1 ≤ B.sqrt := le_trans h1M hxM
  have hT : c ≤ ∑ d ∈ Finset.Ico 1 (B.sqrt + 1),
      -((μ d : ℝ) * Real.log d) * (rho d : ℝ) / d := h₁ B.sqrt hxN₁
  have hE : |(∑ d ∈ Finset.Ico 1 (B.sqrt + 1), (-((μ d : ℝ) * Real.log d)) *
        ((((Finset.Ico B (2 * B)).filter (fun k => d ∣ F k)).card : ℝ)
          - (B : ℝ) * (rho d : ℝ) / d))| ≤ ∑ d ∈ Finset.Ico 1 (B.sqrt + 1), (rho d : ℝ) * Real.log d := by
    exact discrepancy_bound B (by omega)
  have hsmall : (∑ d ∈ Finset.Ico 1 (B.sqrt + 1), (rho d : ℝ) * Real.log d) ≤ (c / 4) * (B : ℝ) := by
    have hs := h₂ B.sqrt hx1
    have ho := herr B.sqrt hxNerr
    have hx2 : ((B.sqrt : ℝ) ^ 2) ≤ (B : ℝ) := by exact_mod_cast Nat.sqrt_le' B
    calc
      (∑ d ∈ Finset.Ico 1 (B.sqrt + 1), (rho d : ℝ) * Real.log d)
          ≤ C * (B.sqrt : ℝ) * Real.sqrt (B.sqrt : ℝ) * Real.log ((B.sqrt : ℝ) + 2) := hs
      _ ≤ (c / 4) * (B.sqrt : ℝ) ^ 2 := ho
      _ ≤ (c / 4) * (B : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) B.sqrt]
  have hBpos : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hBnonneg : (0 : ℝ) ≤ B := by exact_mod_cast Nat.zero_le B
  have hxnonneg : (0 : ℝ) ≤ (B.sqrt : ℝ) := by exact_mod_cast Nat.zero_le B.sqrt
  have hshort : (∑ k ∈ Finset.Ico B (2 * B),
      ∑ d ∈ (F k).divisors.filter (fun d => d ^ 2 ≤ B),
        -((μ d : ℝ) * Real.log d))
      = (∑ d ∈ Finset.Ico 1 (B.sqrt + 1),
          -((μ d : ℝ) * Real.log d) * (rho d : ℝ) / d) * (B : ℝ)
        + ∑ d ∈ Finset.Ico 1 (B.sqrt + 1), (-((μ d : ℝ) * Real.log d)) *
            ((((Finset.Ico B (2 * B)).filter (fun k => d ∣ F k)).card : ℝ)
              - (B : ℝ) * (rho d : ℝ) / d) := by
    rw [short_sum_eq B]
    have hsplit : ∀ d, -((μ d : ℝ) * Real.log d) *
          (((Finset.Ico B (2 * B)).filter (fun k => d ∣ F k)).card : ℝ)
        = (-((μ d : ℝ) * Real.log d)) * ((B : ℝ) * (rho d : ℝ) / d)
          + (-((μ d : ℝ) * Real.log d)) *
            ((((Finset.Ico B (2 * B)).filter (fun k => d ∣ F k)).card : ℝ)
              - (B : ℝ) * (rho d : ℝ) / d) := by
      intro d; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro d hd
    have hdpos : (d : ℝ) ≠ 0 := by
      have : 1 ≤ d := (Finset.mem_Ico.mp hd).1
      exact_mod_cast (show d ≠ 0 by omega)
    field_simp [hdpos]
  have hEabs : -(c / 4) * (B : ℝ) ≤
      ∑ d ∈ Finset.Ico 1 (B.sqrt + 1), (-((μ d : ℝ) * Real.log d)) *
        ((((Finset.Ico B (2 * B)).filter (fun k => d ∣ F k)).card : ℝ)
          - (B : ℝ) * (rho d : ℝ) / d) := by
    have h1abs := neg_abs_le (∑ d ∈ Finset.Ico 1 (B.sqrt + 1), (-((μ d : ℝ) * Real.log d)) *
        ((((Finset.Ico B (2 * B)).filter (fun k => d ∣ F k)).card : ℝ)
          - (B : ℝ) * (rho d : ℝ) / d))
    linarith
  have hTB : (c : ℝ) * (B : ℝ) ≤
      (∑ d ∈ Finset.Ico 1 (B.sqrt + 1),
          -((μ d : ℝ) * Real.log d) * (rho d : ℝ) / d) * (B : ℝ) := by
    exact mul_le_mul_of_nonneg_right hT hBnonneg
  change c / 2 * (B : ℝ) ≤
    ∑ k ∈ Finset.Ico B (2 * B),
      ∑ d ∈ (F k).divisors.filter (fun d => d ^ 2 ≤ B),
        -((μ d : ℝ) * Real.log d)
  rw [hshort]
  nlinarith

theorem main : H1 → H2 → OMA.R_OeisA2407_conjecture_R2.H1 := by
  intro h1 h2
  exact main_with_error h1 h2

theorem main_of_H1main (h1 : H1main) : OMA.R_OeisA2407_conjecture_R2.H1 :=
  main_with_error h1 H2err_proved

end OMA.R_OeisA2407_conjecture_R2_H1_R1
