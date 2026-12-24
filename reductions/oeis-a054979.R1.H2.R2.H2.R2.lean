import OMAReductions.R_oeis_a054979_R1_H2_R2

-- Credit: @DanielP-clario
-- Builds on the rational finite-range budget in oeis-a054979.R1.H2.R2.
-- The 7/97 propagation incompatibility, odd-tail product bound, and
-- fifty-step rational rounding blocks extend the finite exclusion to 230.


/-! Independent local structural lemmas for the exponential divisor sum.
These definitions expand the catalog's sigmaE and IsEPerfect, without importing
its full Mathlib umbrella for the partial check. -/
namespace EPerfectBudget
open Finset

private def S (p a : ℕ) : ℕ := ∑ b ∈ a.divisors, p ^ b

private def sigmaE (k : ℕ) : ℕ := ∏ p ∈ k.primeFactors, S p (k.factorization p)

private def IsEPerfect (k : ℕ) : Prop := 0 < k ∧ sigmaE k = 2*k

lemma S_pos {p a : ℕ} (hp : 0 < p) (ha : 0 < a) : 0 < S p a := by
  have h : 1 ∈ a.divisors := Nat.one_mem_divisors.mpr ha.ne'
  have hle : p ^ 1 ≤ S p a := Finset.single_le_sum (fun b _ => Nat.zero_le _) h
  simpa using lt_of_lt_of_le (pow_pos hp 1) hle

lemma S_own_prime {p a : ℕ} (hp : p.Prime) (ha : 0 < a) :
    (S p a).factorization p = 1 := by
  have hm : 1 ∈ a.divisors := Nat.one_mem_divisors.mpr ha.ne'
  let T := ∑ b ∈ a.divisors.erase 1, p ^ b
  have hT : p^2 ∣ T := by
    apply Finset.dvd_sum
    intro b hb
    obtain ⟨hb1, hba⟩ := Finset.mem_erase.mp hb
    have hbpos := Nat.pos_of_mem_divisors hba
    exact pow_dvd_pow p (by omega)
  have hS : S p a = T + p := by
    unfold S T
    simpa only [pow_one] using (Finset.sum_erase_add (f := fun b : ℕ => p ^ b) _ hm).symm
  have hS0 := (S_pos hp.pos ha).ne'
  have hpd : p ∣ S p a := by
    rw [hS]
    exact dvd_add ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hT) (dvd_refl p)
  have hlow : 1 ≤ (S p a).factorization p :=
    (hp.dvd_iff_one_le_factorization hS0).mp hpd
  have hnot : ¬ p^2 ∣ S p a := by
    intro h
    rw [hS] at h
    have hx : p^2 ∣ p := by
      simpa only [Nat.add_sub_cancel_left] using (Nat.dvd_sub h hT)
    have he := Nat.le_of_dvd hp.pos hx
    nlinarith [hp.two_le]
  have hhigh : ¬ 2 ≤ (S p a).factorization p := fun h =>
    hnot ((hp.pow_dvd_iff_le_factorization hS0).mpr h)
  omega

lemma local_exp_pos {k p : ℕ} (hk : 0 < k) (hp : p ∈ k.primeFactors) :
    0 < k.factorization p := by
  obtain ⟨hpp,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  exact (hpp.dvd_iff_one_le_factorization hk.ne').mp hpd

lemma exact_budget {k q : ℕ} (hk : IsEPerfect k) :
    (∑ p ∈ k.primeFactors, (S p (k.factorization p)).factorization q) =
      (if 2 = q then 1 else 0) + k.factorization q := by
  have hpos : ∀ p ∈ k.primeFactors, S p (k.factorization p) ≠ 0 := by
    intro p hp
    exact (S_pos (Nat.mem_primeFactors.mp hp).1.pos (local_exp_pos hk.1 hp)).ne'
  rw [← Nat.factorization_prod_apply hpos]
  change (sigmaE k).factorization q = _
  rw [hk.2, Nat.factorization_mul (by decide) hk.1.ne', Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_apply]

lemma external_budget {k q : ℕ} (hk : IsEPerfect k) (hq : q ∈ k.primeFactors) :
    (∑ p ∈ k.primeFactors.erase q, (S p (k.factorization p)).factorization q) + 1 =
      (if 2 = q then 1 else 0) + k.factorization q := by
  have h := exact_budget (q := q) hk
  rw [← Finset.sum_erase_add _ _ hq] at h
  rw [S_own_prime (Nat.mem_primeFactors.mp hq).1 (local_exp_pos hk.1 hq)] at h
  exact h

/-- An odd external prime factor must enter with its incoming valuation plus one,
not merely with the incoming valuation. -/
lemma forced_foreign {k p q r : ℕ} (hk : IsEPerfect k) (hp : p ∈ k.primeFactors)
    (hq : q.Prime) (hq2 : q ≠ 2) (hpq : p ≠ q) (hr : 0 < r)
    (hd : q^r ∣ S p (k.factorization p)) : r+1 ≤ k.factorization q := by
  have hspos := S_pos (Nat.mem_primeFactors.mp hp).1.pos (local_exp_pos hk.1 hp)
  have hinc := (hq.pow_dvd_iff_le_factorization hspos.ne').mp hd
  have hbudget := exact_budget (q := q) hk
  rw [if_neg (Ne.symm hq2), zero_add] at hbudget
  have hle : (S p (k.factorization p)).factorization q ≤
      ∑ x ∈ k.primeFactors, (S x (k.factorization x)).factorization q :=
    Finset.single_le_sum (f := fun x : ℕ => (S x (k.factorization x)).factorization q) (fun x _ => Nat.zero_le _) hp
  have hqf : 1 ≤ k.factorization q := by omega
  have hqd := (hq.dvd_iff_one_le_factorization hk.1.ne').mpr hqf
  have hqm : q ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hqd,hk.1.ne'⟩
  have hB := external_budget hk hqm
  rw [if_neg (Ne.symm hq2), zero_add] at hB
  have hpm : p ∈ k.primeFactors.erase q := Finset.mem_erase.mpr ⟨hpq,hp⟩
  have hle' : (S p (k.factorization p)).factorization q ≤
      ∑ x ∈ k.primeFactors.erase q, (S x (k.factorization x)).factorization q :=
    Finset.single_le_sum (f := fun x : ℕ => (S x (k.factorization x)).factorization q) (fun x _ => Nat.zero_le _) hpm
  omega

end EPerfectBudget

/-! Multiplicative propagation and local congruence restrictions. -/
namespace EPerfectBudget
open Finset

theorem no_three_local {k p : ℕ} (hk : IsEPerfect k) (hNo : ¬ 3 ∣ k)
    (hp : p ∈ k.primeFactors) : ¬ 3 ∣ S p (k.factorization p) := by
  intro h
  have hD : 3 ∣ sigmaE k := h.trans (Finset.dvd_prod_of_mem _ hp)
  rw [hk.2] at hD
  exact hNo ((Nat.prime_three.dvd_mul.mp hD).resolve_left (by decide))

theorem local_two_sum (q : ℕ) : S q 2 = q + q^2 := by
  simp [S, Nat.Prime.divisors Nat.prime_two]

theorem no_exp_two_mod_three {k q : ℕ} (hk : IsEPerfect k) (hNo : ¬ 3 ∣ k)
    (hq : q ∈ k.primeFactors) (hm : q % 3 = 2) : k.factorization q ≠ 2 := by
  intro he
  have h := no_three_local hk hNo hq
  rw [he, local_two_sum, show q+q^2=q*(q+1) by ring] at h
  exact h (dvd_mul_of_dvd_right (by omega : 3 ∣ q+1) q)

theorem forced_mod_three {k p q r : ℕ} (hk : IsEPerfect k) (hNo : ¬ 3 ∣ k)
    (hp : p ∈ k.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2) (hpq : p ≠ q)
    (hr : 0 < r) (hd : q^r ∣ S p (k.factorization p)) (hm : q % 3 = 2) :
    3 ≤ k.factorization q := by
  have hlo := forced_foreign hk hp hq hq2 hpq hr hd
  have hqd := (hq.dvd_iff_one_le_factorization hk.1.ne').mpr (by omega : 1 ≤ k.factorization q)
  have hqm : q ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hqd,hk.1.ne'⟩
  exact by have := no_exp_two_mod_three hk hNo hqm hm; omega

theorem exact_two_budget {k : ℕ} (hk : IsEPerfect k) (h2 : 2 ∣ k) :
    (∑ p ∈ k.primeFactors.erase 2, (S p (k.factorization p)).factorization 2) =
      k.factorization 2 := by
  have hm : 2 ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2,hk.1.ne'⟩
  have h := external_budget hk hm
  simp only [if_true] at h
  omega

end EPerfectBudget

/-! Uniform congruence restrictions for exponential-divisor sums. -/
namespace EPerfectBudget
open Finset

/-- The divisors of an exponent `2^r * u` form a product for odd `u`.
Every odd divisor of `u` preserves the parity of the first factor. -/
theorem S_mod_three_neg_one {p r u : ℕ} (hp : p % 3 = 2) (hu : Odd u) :
    (S p (2^r*u) : ZMod 3) = ((r : ZMod 3)-1) * (u.divisors.card : ZMod 3) := by
  have hpn : (p : ZMod 3) = -1 := by
    rw [← ZMod.natCast_mod p 3, hp]
    decide
  have hnot : ¬ 2 ∣ u := by
    obtain ⟨j,hj⟩ := hu
    omega
  have hc : (2^r : ℕ).Coprime u := (Nat.prime_two.coprime_iff_not_dvd.mpr hnot).pow_left r
  unfold S
  rw [Nat.cast_sum, hc.divisors_mul]
  simp only [Nat.cast_pow, Finset.sum_map]
  change (∑ x ∈ ((2^r : ℕ).divisors ×ˢ u.divisors).attach, (p : ZMod 3)^(x.val.1*x.val.2)) = _
  rw [Finset.sum_attach _ (fun x : ℕ × ℕ => (p : ZMod 3)^(x.1*x.2)), Finset.sum_product]
  have he (x : ℕ) (y : ℕ) (hy : y ∈ u.divisors) :
      (p : ZMod 3)^(x*y) = (-1 : ZMod 3)^x := by
    have hyo : Odd y := by
      rcases Nat.even_or_odd y with hyE | hyO
      · exact (hnot ((even_iff_two_dvd.mp hyE).trans (Nat.dvd_of_mem_divisors hy))).elim
      · exact hyO
    rw [hpn, pow_mul]
    rcases Nat.even_or_odd x with hx | hx
    · rw [hx.neg_one_pow]; simp
    · rw [hx.neg_one_pow, hyo.neg_one_pow]
  calc
    _ = ∑ x ∈ (2^r : ℕ).divisors, (∑ _y ∈ u.divisors, (-1 : ZMod 3)^x) := by
      apply Finset.sum_congr rfl
      intro x hx
      exact Finset.sum_congr rfl (fun y hy => he x y hy)
    _ = (∑ x ∈ (2^r : ℕ).divisors, (-1 : ZMod 3)^x) * (u.divisors.card : ZMod 3) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x hx
      simp [nsmul_eq_mul, mul_comm]
    _ = ((r : ZMod 3)-1) * (u.divisors.card : ZMod 3) := by
      congr 1
      rw [Nat.sum_divisors_prime_pow Nat.prime_two, Finset.sum_range_succ']
      simp only [Nat.pow_zero, pow_one]
      have hn : ∀ i : ℕ, (-1 : ZMod 3)^(2^(i+1) : ℕ) = 1 := by
        intro i
        exact (even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega : i+1 ≠ 0))).neg_one_pow
      simp_rw [hn]
      simp [sub_eq_add_neg]

theorem S_mod_three_one {p a : ℕ} (hp : p % 3 = 1) :
    (S p a : ZMod 3) = (a.divisors.card : ZMod 3) := by
  have hpn : (p : ZMod 3) = 1 := by rw [← ZMod.natCast_mod p 3,hp]; rfl
  unfold S
  simp [Nat.cast_sum, hpn]

/-- The entire exponent class a ≡ 2 mod 4 is excluded for p ≡ 2 mod 3. -/
theorem three_dvd_S_mod4_two {p a : ℕ} (hp : p % 3 = 2) (ha : a % 4 = 2) : 3 ∣ S p a := by
  have hu : Odd (a/2) := by
    refine ⟨a/4,?_⟩
    omega
  have haEq : a=2^1*(a/2) := by omega
  rw [haEq, ← ZMod.natCast_eq_zero_iff]
  rw [S_mod_three_neg_one hp hu]
  norm_num

theorem three_free_exp_mod4_ne {k q : ℕ} (hk : IsEPerfect k) (hNo : ¬ 3 ∣ k)
    (hq : q ∈ k.primeFactors) (hm : q % 3 = 2) : k.factorization q % 4 ≠ 2 := by
  intro h
  exact no_three_local hk hNo hq (three_dvd_S_mod4_two hm h)

theorem three_free_exp_constraints {k q r u : ℕ} (hk : IsEPerfect k) (hNo : ¬ 3 ∣ k)
    (hq : q ∈ k.primeFactors) (hm : q % 3 = 2) (hu : Odd u)
    (he : k.factorization q = 2^r*u) : r % 3 ≠ 1 ∧ ¬ 3 ∣ u.divisors.card := by
  have nz : (S q (k.factorization q) : ZMod 3) ≠ 0 := fun h =>
    no_three_local hk hNo hq ((ZMod.natCast_eq_zero_iff _ _).mp h)
  rw [he, S_mod_three_neg_one hm hu] at nz
  constructor
  · intro hr
    have hc : (r : ZMod 3) = 1 := by
      exact (ZMod.natCast_eq_natCast_iff' r 1 3).mpr (by simpa using hr)
    rw [hc, sub_self, zero_mul] at nz
    exact nz rfl
  · intro hd
    have hc : (u.divisors.card : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [hc, mul_zero] at nz
    exact nz rfl

end EPerfectBudget

/-! Cumulative incoming prime valuations and concrete first-generation certificates.
The proved statements are conditional necessities, not exclusion of the entire
203/204/205 cases. -/
namespace EPerfectBudget
open Finset

theorem cumulative_budget {k q : ℕ} (hk : IsEPerfect k) (hq : q ∈ k.primeFactors)
    (hq2 : q ≠ 2) {T : Finset ℕ} (hT : T ⊆ k.primeFactors.erase q) :
    (∑ p ∈ T, (S p (k.factorization p)).factorization q) + 1 ≤ k.factorization q := by
  have h := external_budget hk hq
  rw [if_neg (Ne.symm hq2), zero_add] at h
  have hs : (∑ p ∈ T, (S p (k.factorization p)).factorization q) ≤
      ∑ p ∈ k.primeFactors.erase q, (S p (k.factorization p)).factorization q :=
    Finset.sum_le_sum_of_subset_of_nonneg hT (fun p _ _ => Nat.zero_le _)
  omega

theorem two_sources {k p s q r t : ℕ} (hk : IsEPerfect k) (hp : p ∈ k.primeFactors)
    (hs : s ∈ k.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (hpq : p ≠ q) (hsq : s ≠ q) (hps : p ≠ s) (hr : 0 < r) (_ht : 0 < t)
    (hdp : q^r ∣ S p (k.factorization p)) (hds : q^t ∣ S s (k.factorization s)) :
    r+t+1 ≤ k.factorization q := by
  have hlo := forced_foreign hk hp hq hq2 hpq hr hdp
  have hqd := (hq.dvd_iff_one_le_factorization hk.1.ne').mpr (by omega : 1 ≤ k.factorization q)
  have hqm : q ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hq,hqd,hk.1.ne'⟩
  have hT : ({p,s} : Finset ℕ) ⊆ k.primeFactors.erase q := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_erase.mpr ⟨hpq,hp⟩
    · exact Finset.mem_erase.mpr ⟨hsq,hs⟩
  have h := cumulative_budget hk hqm hq2 hT
  rw [Finset.sum_pair hps] at h
  have h1 := (hq.pow_dvd_iff_le_factorization (S_pos (Nat.mem_primeFactors.mp hp).1.pos (local_exp_pos hk.1 hp)).ne').mp hdp
  have h2 := (hq.pow_dvd_iff_le_factorization (S_pos (Nat.mem_primeFactors.mp hs).1.pos (local_exp_pos hk.1 hs)).ne').mp hds
  omega

theorem mem_of_exp {k p : ℕ} (hk : IsEPerfect k) (hp : p.Prime)
    (he : 0 < k.factorization p) : p ∈ k.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hp, (hp.dvd_iff_one_le_factorization hk.1.ne').mpr he, hk.1.ne'⟩

/-- The mutually incompatible branch for a₂=203, a₅=3, a₁₃=3. -/
theorem exclude_203_5_3_13_3 {k : ℕ} (hk : IsEPerfect k)
    (h203 : k.factorization 2 = 203) (h5 : k.factorization 5 = 3)
    (h13 : k.factorization 13 = 3) : False := by
  have hp2 := mem_of_exp hk Nat.prime_two (by omega : 0 < k.factorization 2)
  have hp13 := mem_of_exp hk (by decide : Nat.Prime 13) (by omega : 0 < k.factorization 13)
  have hd2 : 5^2 ∣ S 2 (k.factorization 2) := by rw [h203]; norm_num [S, show (203 : ℕ).divisors = {1, 7, 29, 203} from by decide]
  have hd13 : 5^1 ∣ S 13 (k.factorization 13) := by rw [h13]; norm_num [S, Nat.Prime.divisors Nat.prime_three]
  have h := two_sources hk hp2 hp13 (by decide : Nat.Prime 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hd2 hd13
  omega


end EPerfectBudget

namespace EPerfectBudget
open Finset
theorem odd_tail_product (t : ℕ) (ht : 3 ≤ t) (he : Even t) (s : Finset ℕ)
    (hs : ∀ p ∈ s, t ≤ p ∧ Odd p) :
    ∏ p ∈ s, (1+1/((p:ℚ)*((p:ℚ)-1))) ≤ (2*((t:ℚ)-1))/(2*((t:ℚ)-1)-1) := by
  let tailInc (p : ℕ) : ℚ := 1/((p:ℚ)*((p:ℚ)-1))
  have prod_inc_bound {s : Finset ℕ} {u : ℕ → ℚ}
      (hu : ∀ p ∈ s, 0 ≤ u p) {b : ℚ} (hb : b < 1)
      (hs : ∑ p ∈ s, u p ≤ b) : ∏ p ∈ s, (1+u p) ≤ 1/(1-b) := by
    have key : ∀ w : Finset ℕ, (∀ p ∈ w, 0 ≤ u p) →
        (∏ p ∈ w, (1+u p)) * (1-∑ p ∈ w, u p) ≤ 1 := by
      intro w
      induction w using Finset.induction_on with
      | empty => simp
      | @insert p w hp ih =>
          intro hw
          have htail : ∀ q ∈ w, 0 ≤ u q := fun q hq => hw q (Finset.mem_insert_of_mem hq)
          have hx : 0 ≤ u p := hw p (Finset.mem_insert_self _ _)
          have hy : 0 ≤ ∑ q ∈ w, u q := Finset.sum_nonneg htail
          have hz : 0 ≤ ∏ q ∈ w, (1+u q) :=
            Finset.prod_nonneg (fun q hq => by linarith [htail q hq])
          rw [Finset.prod_insert hp, Finset.sum_insert hp]
          calc
            _ = (∏ q ∈ w, (1+u q)) * ((1+u p)*(1-(u p+∑ q ∈ w,u q))) := by ring
            _ ≤ (∏ q ∈ w, (1+u q)) * (1-∑ q ∈ w,u q) := by
              apply mul_le_mul_of_nonneg_left _ hz
              nlinarith only [sq_nonneg (u p), mul_nonneg hx hy]
            _ ≤ 1 := ih htail
    apply (le_div_iff₀ (sub_pos.mpr hb)).mpr
    refine (mul_le_mul_of_nonneg_left (by linarith only [hs]) ?_).trans (key s hu)
    exact Finset.prod_nonneg (fun q hq => by linarith [hu q hq])

  have sum_adjacent (f : ℕ → ℚ) (N : ℕ) :
      ∑ i ∈ Finset.range N, (f i-f (i+1)) = f 0-f N := by
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring

  have sum_progression_upper (s : Finset ℕ) (u : ℕ → ℚ) (a b : ℕ)
      (hb : 0 < b) (hu : ∀ p : ℕ, 0 ≤ u (a+b*p))
      (h : ∀ p ∈ s, ∃ i : ℕ, p = a+b*i) :
      ∑ p ∈ s, u p ≤ ∑ i ∈ range (s.sup id+1), u (a+b*i) := by
    let t := (range (s.sup id+1)).image (fun i => a+b*i)
    have hsub : s ⊆ t := by
      intro p hp
      obtain ⟨i, rfl⟩ := h p hp
      have hbip : i ≤ a+b*i := (Nat.le_mul_of_pos_left _ hb).trans (Nat.le_add_left _ _)
      have hi := hbip.trans (Finset.le_sup (f:=id) hp)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩
    calc
      _ ≤ ∑ p ∈ t, u p := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => by
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
        exact hu i)
      _ = _ := by
        dsimp [t]
        apply Finset.sum_image
        intro i _ j _ he
        exact Nat.eq_of_mul_eq_mul_left hb (Nat.add_left_cancel he)

  have tail_inc_nonneg {p : ℕ} (hp : 3 ≤ p) : 0 ≤ tailInc p := by
    have h : (3:ℚ) ≤ p := by exact_mod_cast hp
    unfold tailInc
    exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))

  have tail_sum (t : ℕ) (ht : 3 ≤ t) (he : Even t) (s : Finset ℕ)
      (hs : ∀ p ∈ s, t ≤ p ∧ Odd p) :
      ∑ p ∈ s, tailInc p ≤ 1/(2*((t:ℚ)-1)) := by
    let N := s.sup id+1
    let f := fun i : ℕ => (1:ℚ)/(2*((t:ℚ)-1+2*i))
    have htr : (3:ℚ) ≤ t := by exact_mod_cast ht
    have hs' := sum_progression_upper s tailInc (t+1) 2 (by decide)
      (fun i => tail_inc_nonneg (by omega))
      (fun p hp => by
        obtain ⟨hl, ho⟩ := hs p hp
        obtain ⟨j,hj⟩ := he
        obtain ⟨m,hm⟩ := ho
        exact ⟨m-j, by omega⟩)
    have hformula (i : ℕ) : tailInc (t+1+2*i) ≤ f i-f (i+1) := by
      unfold tailInc f
      push_cast
      have hi : (0:ℚ) ≤ i := by positivity
      have hA : 0 < (t:ℚ)-1+2*i := by linarith
      have hB : 0 < (t:ℚ)+1+2*i := by linarith
      have hC : 0 < (t:ℚ)+2*i := by linarith
      have heq : (1:ℚ)/(2*((t:ℚ)-1+2*i)) -
          1/(2*((t:ℚ)-1+2*((i:ℚ)+1))) =
          1/(((t:ℚ)-1+2*i)*((t:ℚ)+1+2*i)) := by
        field_simp [hA.ne',hB.ne',show (t:ℚ)-1+2*((i:ℚ)+1) ≠ 0 by linarith]
        ring
      rw [heq]
      apply one_div_le_one_div_of_le (mul_pos hA hB)
      nlinarith
    calc
      _ ≤ ∑ i ∈ range N, tailInc (t+1+2*i) := hs'
      _ ≤ ∑ i ∈ range N, (f i-f (i+1)) :=
        Finset.sum_le_sum (fun i _ => hformula i)
      _ = f 0-f N := sum_adjacent f N
      _ ≤ _ := by
        have hfn : 0 ≤ f N := by
          unfold f
          exact div_nonneg zero_le_one (by linarith [(Nat.cast_nonneg N : (0:ℚ) ≤ N)])
        have h0 : f 0 = 1/(2*((t:ℚ)-1)) := by simp [f]
        rw [h0]
        linarith only [hfn]

  have tail_product (t : ℕ) (ht : 3 ≤ t) (he : Even t) (s : Finset ℕ)
      (hs : ∀ p ∈ s, t ≤ p ∧ Odd p) :
      ∏ p ∈ s, (1+tailInc p) ≤ (2*((t:ℚ)-1))/(2*((t:ℚ)-1)-1) := by
    have htr : (3:ℚ) ≤ t := by exact_mod_cast ht
    have h1 : 0 < 2*((t:ℚ)-1) := by linarith
    have h2 : 0 < 2*((t:ℚ)-1)-1 := by linarith
    have hb : 1/(2*((t:ℚ)-1)) < 1 := (div_lt_iff₀ h1).mpr (by linarith)
    have hprod := prod_inc_bound (s:=s) (u:=tailInc)
      (fun p hp => tail_inc_nonneg (ht.trans (hs p hp).1)) hb (tail_sum t ht he s hs)
    have heq : (1:ℚ)/(1-1/(2*((t:ℚ)-1))) = (2*((t:ℚ)-1))/(2*((t:ℚ)-1)-1) := by
      have h3 : (1:ℚ)-1/(2*((t:ℚ)-1)) ≠ 0 := (sub_pos.mpr hb).ne'
      apply (div_eq_iff h3).mpr
      rw [div_mul_eq_mul_div]
      apply (eq_div_iff h2.ne').mpr
      field_simp [h1.ne', show (t:ℚ)-1 ≠ 0 by linarith]
    rwa [heq] at hprod

  exact tail_product t ht he s hs
end EPerfectBudget

namespace EPerfectBudget
open Finset

/-- An adjusted full product may be bounded using the original certified full
product and one explicit correction ratio. This also covers a missing prime. -/
theorem prod_drop_bound {s lo : Finset ℕ} {q : ℕ} {c : ℕ → ℚ} {d B : ℚ}
    (hq : q ∈ s) (hlo : lo ⊆ s)
    (hc : ∀ p ∈ s, 1 ≤ c p) (hd : 1 ≤ d)
    (hB : (∏ p ∈ s, c p) ≤ B) :
    (∏ p ∈ lo, (if p=q then d else c p)) ≤ B * (d / c q) := by
  let f (p : ℕ) := if p=q then d else c p
  have hf : ∀ p ∈ s, 1 ≤ f p := by
    intro p hp
    by_cases h : p=q
    · simp [f,h,hd]
    · simp [f,h,hc p hp]
  have hsub : (∏ p ∈ lo, f p) ≤ ∏ p ∈ s, f p :=
    Finset.prod_le_prod_of_subset_of_one_le hlo
      (fun p hp => zero_le_one.trans (hf p (hlo hp))) (fun p hp _ => hf p hp)
  have he : (∏ p ∈ s.erase q, f p) = ∏ p ∈ s.erase q, c p := by
    apply Finset.prod_congr rfl
    intro p hp
    simp [f,(Finset.mem_erase.mp hp).1]
  have hfq : f q = d := by simp [f]
  have hq0 : 0 < c q := zero_lt_one.trans_le (hc q hq)
  have hfull : (∏ p ∈ s, f p) = (∏ p ∈ s,c p)*(d/c q) := by
    rw [← Finset.mul_prod_erase s f hq, hfq, he, ← Finset.mul_prod_erase s c hq]
    field_simp [hq0.ne']
  change (∏ p ∈ lo,f p) ≤ _
  rw [hfull] at hsub
  exact hsub.trans (mul_le_mul_of_nonneg_right hB (div_nonneg (zero_le_one.trans hd) hq0.le))

theorem not_both_7_97_two {k : ℕ} (hk : IsEPerfect k) :
    ¬ (k.factorization 7 = 2 ∧ k.factorization 97 = 2) := by
  intro h
  have hp := mem_of_exp hk (by norm_num : Nat.Prime 97) (by omega : 0 < k.factorization 97)
  have hdiv : 7^2 ∣ S 97 (k.factorization 97) := by
    rw [h.2, local_two_sum]
    norm_num
  have hmin := forced_foreign hk hp (by norm_num : Nat.Prime 7) (by decide)
    (by decide) (by decide : 0 < 2) hdiv
  omega
end EPerfectBudget

namespace EPerfectCap
open Finset
private def fourInc (p : ℕ) : ℚ := 1/(p : ℚ)^2 + 1/(p : ℚ)^3
private def highInc (p : ℕ) : ℚ := 1/((p : ℚ)^2*((p : ℚ)-1))
private def fullCharge (p a : ℕ) : ℕ :=
  if a=2 then (p+1).factorization 2 else if a=3 then 1 else 0
private def scaleBase (t : ℕ) : ℚ := 1+1/(t:ℚ)
private def correction (t p : ℕ) : ℚ :=
  max (1+highInc p)
    (max (if p%3=1 then (1+1/(p:ℚ))/(scaleBase t)^fullCharge p 2 else 1)
      (max ((1+1/(p:ℚ)^2)/scaleBase t) (if p%3=2 then 1+fourInc p else 1)))
private def wheelPrimes : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53}
private def wheel : ℕ := ∏ p ∈ wheelPrimes, p
private def candidate (p : ℕ) : Prop := 5 ≤ p ∧ (p ∈ wheelPrimes ∨ p.Coprime wheel)
private instance (p : ℕ) : Decidable (candidate p) := by unfold candidate; infer_instance
private def scale : ℕ := 1000000000
private def correctionCeil (t p : ℕ) : ℕ := ⌈correction t p * ((Nat.cast scale) : ℚ)⌉₊
private def rescale (n : ℕ) : ℕ := (n+scale-1)/scale
private def step (t i acc : ℕ) : ℕ := if candidate i then rescale (acc * correctionCeil t i) else acc
private def upper (t n : ℕ) : ℕ := Nat.rec scale (fun i acc => step t i acc) n
private def advance (t start n acc : ℕ) : ℕ := Nat.rec acc (fun i v => step t (start+i) v) n
theorem upper_advance (t start count : ℕ) :
    upper t (start+count) = advance t start count (upper t start) := by
  induction count with
  | zero => rfl
  | succ n ih =>
    rw [Nat.add_succ]
    change step t (start+n) (upper t (start+n)) = step t (start+n) (advance t start n (upper t start))
    rw [ih]
end EPerfectCap

namespace EPerfectCap

theorem advance_0_50 : advance 2700 0 50 1000000000 = 1490247574 := by decide +kernel
theorem upper_50 : upper 2700 50 = 1490247574 := by
  exact advance_0_50
theorem advance_50_100 : advance 2700 50 50 1490247574 = 1590831042 := by decide +kernel
theorem upper_100 : upper 2700 100 = 1590831042 := by
  rw [show 100 = 50+50 by decide, upper_advance, upper_50]
  exact advance_50_100
theorem advance_100_150 : advance 2700 100 50 1590831042 = 1638322048 := by decide +kernel
theorem upper_150 : upper 2700 150 = 1638322048 := by
  rw [show 150 = 100+50 by decide, upper_advance, upper_100]
  exact advance_100_150
theorem advance_150_200 : advance 2700 150 50 1638322048 = 1689630871 := by decide +kernel
theorem upper_200 : upper 2700 200 = 1689630871 := by
  rw [show 200 = 150+50 by decide, upper_advance, upper_150]
  exact advance_150_200
theorem advance_200_250 : advance 2700 200 50 1689630871 = 1714177657 := by decide +kernel
theorem upper_250 : upper 2700 250 = 1714177657 := by
  rw [show 250 = 200+50 by decide, upper_advance, upper_200]
  exact advance_200_250
end EPerfectCap

namespace EPerfectCap

theorem advance_250_300 : advance 2700 250 50 1714177657 = 1728474918 := by decide +kernel
theorem upper_300 : upper 2700 300 = 1728474918 := by
  rw [show 300 = 250+50 by decide, upper_advance, upper_250]
  exact advance_250_300
theorem advance_300_350 : advance 2700 300 50 1728474918 = 1750600145 := by decide +kernel
theorem upper_350 : upper 2700 350 = 1750600145 := by
  rw [show 350 = 300+50 by decide, upper_advance, upper_300]
  exact advance_300_350
theorem advance_350_400 : advance 2700 350 50 1750600145 = 1763983824 := by decide +kernel
theorem upper_400 : upper 2700 400 = 1763983824 := by
  rw [show 400 = 350+50 by decide, upper_advance, upper_350]
  exact advance_350_400
theorem advance_400_450 : advance 2700 400 50 1763983824 = 1776734283 := by decide +kernel
theorem upper_450 : upper 2700 450 = 1776734283 := by
  rw [show 450 = 400+50 by decide, upper_advance, upper_400]
  exact advance_400_450
theorem advance_450_500 : advance 2700 450 50 1776734283 = 1785124939 := by decide +kernel
theorem upper_500 : upper 2700 500 = 1785124939 := by
  rw [show 500 = 450+50 by decide, upper_advance, upper_450]
  exact advance_450_500
end EPerfectCap

namespace EPerfectCap

theorem advance_500_550 : advance 2700 500 50 1785124939 = 1791819973 := by decide +kernel
theorem upper_550 : upper 2700 550 = 1791819973 := by
  rw [show 550 = 500+50 by decide, upper_advance, upper_500]
  exact advance_500_550
theorem advance_550_600 : advance 2700 550 50 1791819973 = 1796104881 := by decide +kernel
theorem upper_600 : upper 2700 600 = 1796104881 := by
  rw [show 600 = 550+50 by decide, upper_advance, upper_550]
  exact advance_550_600
theorem advance_600_650 : advance 2700 600 50 1796104881 = 1804600729 := by decide +kernel
theorem upper_650 : upper 2700 650 = 1804600729 := by
  rw [show 650 = 600+50 by decide, upper_advance, upper_600]
  exact advance_600_650
theorem advance_650_700 : advance 2700 650 50 1804600729 = 1809969110 := by decide +kernel
theorem upper_700 : upper 2700 700 = 1809969110 := by
  rw [show 700 = 650+50 by decide, upper_advance, upper_650]
  exact advance_650_700
theorem advance_700_750 : advance 2700 700 50 1809969110 = 1815249759 := by decide +kernel
theorem upper_750 : upper 2700 750 = 1815249759 := by
  rw [show 750 = 700+50 by decide, upper_advance, upper_700]
  exact advance_700_750
end EPerfectCap

namespace EPerfectCap

theorem advance_750_800 : advance 2700 750 50 1815249759 = 1819635793 := by decide +kernel
theorem upper_800 : upper 2700 800 = 1819635793 := by
  rw [show 800 = 750+50 by decide, upper_advance, upper_750]
  exact advance_750_800
theorem advance_800_850 : advance 2700 800 50 1819635793 = 1822251136 := by decide +kernel
theorem upper_850 : upper 2700 850 = 1822251136 := by
  rw [show 850 = 800+50 by decide, upper_advance, upper_800]
  exact advance_800_850
theorem advance_850_900 : advance 2700 850 50 1822251136 = 1826611601 := by decide +kernel
theorem upper_900 : upper 2700 900 = 1826611601 := by
  rw [show 900 = 850+50 by decide, upper_advance, upper_850]
  exact advance_850_900
theorem advance_900_950 : advance 2700 900 50 1826611601 = 1828553060 := by decide +kernel
theorem upper_950 : upper 2700 950 = 1828553060 := by
  rw [show 950 = 900+50 by decide, upper_advance, upper_900]
  exact advance_900_950
theorem advance_950_1000 : advance 2700 950 50 1828553060 = 1829717233 := by decide +kernel
theorem upper_1000 : upper 2700 1000 = 1829717233 := by
  rw [show 1000 = 950+50 by decide, upper_advance, upper_950]
  exact advance_950_1000
end EPerfectCap

namespace EPerfectCap

theorem advance_1000_1050 : advance 2700 1000 50 1829717233 = 1833068718 := by decide +kernel
theorem upper_1050 : upper 2700 1050 = 1833068718 := by
  rw [show 1050 = 1000+50 by decide, upper_advance, upper_1000]
  exact advance_1000_1050
theorem advance_1050_1100 : advance 2700 1050 50 1833068718 = 1835493444 := by decide +kernel
theorem upper_1100 : upper 2700 1100 = 1835493444 := by
  rw [show 1100 = 1050+50 by decide, upper_advance, upper_1050]
  exact advance_1050_1100
theorem advance_1100_1150 : advance 2700 1100 50 1835493444 = 1837680288 := by decide +kernel
theorem upper_1150 : upper 2700 1150 = 1837680288 := by
  rw [show 1150 = 1100+50 by decide, upper_advance, upper_1100]
  exact advance_1100_1150
theorem advance_1150_1200 : advance 2700 1150 50 1837680288 = 1838807610 := by decide +kernel
theorem upper_1200 : upper 2700 1200 = 1838807610 := by
  rw [show 1200 = 1150+50 by decide, upper_advance, upper_1150]
  exact advance_1150_1200
theorem advance_1200_1250 : advance 2700 1200 50 1838807610 = 1842093850 := by decide +kernel
theorem upper_1250 : upper 2700 1250 = 1842093850 := by
  rw [show 1250 = 1200+50 by decide, upper_advance, upper_1200]
  exact advance_1200_1250
end EPerfectCap

namespace EPerfectCap

theorem advance_1250_1300 : advance 2700 1250 50 1842093850 = 1842898214 := by decide +kernel
theorem upper_1300 : upper 2700 1300 = 1842898214 := by
  rw [show 1300 = 1250+50 by decide, upper_advance, upper_1250]
  exact advance_1250_1300
theorem advance_1300_1350 : advance 2700 1300 50 1842898214 = 1843613713 := by decide +kernel
theorem upper_1350 : upper 2700 1350 = 1843613713 := by
  rw [show 1350 = 1300+50 by decide, upper_advance, upper_1300]
  exact advance_1300_1350
theorem advance_1350_1400 : advance 2700 1350 50 1843613713 = 1844268606 := by decide +kernel
theorem upper_1400 : upper 2700 1400 = 1844268606 := by
  rw [show 1400 = 1350+50 by decide, upper_advance, upper_1350]
  exact advance_1350_1400
theorem advance_1400_1450 : advance 2700 1400 50 1844268606 = 1844879559 := by decide +kernel
theorem upper_1450 : upper 2700 1450 = 1844879559 := by
  rw [show 1450 = 1400+50 by decide, upper_advance, upper_1400]
  exact advance_1400_1450
theorem advance_1450_1500 : advance 2700 1450 50 1844879559 = 1846025666 := by decide +kernel
theorem upper_1500 : upper 2700 1500 = 1846025666 := by
  rw [show 1500 = 1450+50 by decide, upper_advance, upper_1450]
  exact advance_1450_1500
end EPerfectCap

namespace EPerfectCap

theorem advance_1500_1550 : advance 2700 1500 50 1846025666 = 1846535133 := by decide +kernel
theorem upper_1550 : upper 2700 1550 = 1846535133 := by
  rw [show 1550 = 1500+50 by decide, upper_advance, upper_1500]
  exact advance_1500_1550
theorem advance_1550_1600 : advance 2700 1550 50 1846535133 = 1847010331 := by decide +kernel
theorem upper_1600 : upper 2700 1600 = 1847010331 := by
  rw [show 1600 = 1550+50 by decide, upper_advance, upper_1550]
  exact advance_1550_1600
theorem advance_1600_1650 : advance 2700 1600 50 1847010331 = 1847932855 := by decide +kernel
theorem upper_1650 : upper 2700 1650 = 1847932855 := by
  rw [show 1650 = 1600+50 by decide, upper_advance, upper_1600]
  exact advance_1600_1650
theorem advance_1650_1700 : advance 2700 1650 50 1847932855 = 1849194688 := by decide +kernel
theorem upper_1700 : upper 2700 1700 = 1849194688 := by
  rw [show 1700 = 1650+50 by decide, upper_advance, upper_1650]
  exact advance_1650_1700
theorem advance_1700_1750 : advance 2700 1700 50 1849194688 = 1849573691 := by decide +kernel
theorem upper_1750 : upper 2700 1750 = 1849573691 := by
  rw [show 1750 = 1700+50 by decide, upper_advance, upper_1700]
  exact advance_1700_1750
end EPerfectCap

namespace EPerfectCap

theorem advance_1750_1800 : advance 2700 1750 50 1849573691 = 1850648799 := by decide +kernel
theorem upper_1800 : upper 2700 1800 = 1850648799 := by
  rw [show 1800 = 1750+50 by decide, upper_advance, upper_1750]
  exact advance_1750_1800
theorem advance_1800_1850 : advance 2700 1800 50 1850648799 = 1850992489 := by decide +kernel
theorem upper_1850 : upper 2700 1850 = 1850992489 := by
  rw [show 1850 = 1800+50 by decide, upper_advance, upper_1800]
  exact advance_1800_1850
theorem advance_1850_1900 : advance 2700 1850 50 1850992489 = 1851605664 := by decide +kernel
theorem upper_1900 : upper 2700 1900 = 1851605664 := by
  rw [show 1900 = 1850+50 by decide, upper_advance, upper_1850]
  exact advance_1850_1900
theorem advance_1900_1950 : advance 2700 1900 50 1851605664 = 1851880198 := by decide +kernel
theorem upper_1950 : upper 2700 1950 = 1851880198 := by
  rw [show 1950 = 1900+50 by decide, upper_advance, upper_1900]
  exact advance_1900_1950
theorem advance_1950_2000 : advance 2700 1950 50 1851880198 = 1852124845 := by decide +kernel
theorem upper_2000 : upper 2700 2000 = 1852124845 := by
  rw [show 2000 = 1950+50 by decide, upper_advance, upper_1950]
  exact advance_1950_2000
end EPerfectCap

namespace EPerfectCap

theorem advance_2000_2050 : advance 2700 2000 50 1852124845 = 1852585211 := by decide +kernel
theorem upper_2050 : upper 2700 2050 = 1852585211 := by
  rw [show 2050 = 2000+50 by decide, upper_advance, upper_2000]
  exact advance_2000_2050
theorem advance_2050_2100 : advance 2700 2050 50 1852585211 = 1853004160 := by decide +kernel
theorem upper_2100 : upper 2700 2100 = 1853004160 := by
  rw [show 2100 = 2050+50 by decide, upper_advance, upper_2050]
  exact advance_2050_2100
theorem advance_2100_2150 : advance 2700 2100 50 1853004160 = 1853376746 := by decide +kernel
theorem upper_2150 : upper 2700 2150 = 1853376746 := by
  rw [show 2150 = 2100+50 by decide, upper_advance, upper_2100]
  exact advance_2100_2150
theorem advance_2150_2200 : advance 2700 2150 50 1853376746 = 1853548300 := by decide +kernel
theorem upper_2200 : upper 2700 2200 = 1853548300 := by
  rw [show 2200 = 2150+50 by decide, upper_advance, upper_2150]
  exact advance_2150_2200
theorem advance_2200_2250 : advance 2700 2200 50 1853548300 = 1853697809 := by decide +kernel
theorem upper_2250 : upper 2700 2250 = 1853697809 := by
  rw [show 2250 = 2200+50 by decide, upper_advance, upper_2200]
  exact advance_2200_2250
end EPerfectCap

namespace EPerfectCap

theorem advance_2250_2300 : advance 2700 2250 50 1853697809 = 1854077167 := by decide +kernel
theorem upper_2300 : upper 2700 2300 = 1854077167 := by
  rw [show 2300 = 2250+50 by decide, upper_advance, upper_2250]
  exact advance_2250_2300
theorem advance_2300_2350 : advance 2700 2300 50 1854077167 = 1854183471 := by decide +kernel
theorem upper_2350 : upper 2700 2350 = 1854183471 := by
  rw [show 2350 = 2300+50 by decide, upper_advance, upper_2300]
  exact advance_2300_2350
theorem advance_2350_2400 : advance 2700 2350 50 1854183471 = 1854367782 := by decide +kernel
theorem upper_2400 : upper 2700 2400 = 1854367782 := by
  rw [show 2400 = 2350+50 by decide, upper_advance, upper_2350]
  exact advance_2350_2400
theorem advance_2400_2450 : advance 2700 2400 50 1854367782 = 1854443458 := by decide +kernel
theorem upper_2450 : upper 2700 2450 = 1854443458 := by
  rw [show 2450 = 2400+50 by decide, upper_advance, upper_2400]
  exact advance_2400_2450
theorem advance_2450_2500 : advance 2700 2450 50 1854443458 = 1854507097 := by decide +kernel
theorem upper_2500 : upper 2700 2500 = 1854507097 := by
  rw [show 2500 = 2450+50 by decide, upper_advance, upper_2450]
  exact advance_2450_2500
end EPerfectCap

namespace EPerfectCap

theorem advance_2500_2550 : advance 2700 2500 50 1854507097 = 1854556719 := by decide +kernel
theorem upper_2550 : upper 2700 2550 = 1854556719 := by
  rw [show 2550 = 2500+50 by decide, upper_advance, upper_2500]
  exact advance_2500_2550
theorem advance_2550_2600 : advance 2700 2550 50 1854556719 = 1854624017 := by decide +kernel
theorem upper_2600 : upper 2700 2600 = 1854624017 := by
  rw [show 2600 = 2550+50 by decide, upper_advance, upper_2550]
  exact advance_2550_2600
theorem advance_2600_2650 : advance 2700 2600 50 1854624017 = 1854646611 := by decide +kernel
theorem upper_2650 : upper 2700 2650 = 1854646611 := by
  rw [show 2650 = 2600+50 by decide, upper_advance, upper_2600]
  exact advance_2600_2650
theorem advance_2650_2700 : advance 2700 2650 50 1854646611 = 1854656625 := by decide +kernel
theorem upper_2700 : upper 2700 2700 = 1854656625 := by
  rw [show 2700 = 2650+50 by decide, upper_advance, upper_2650]
  exact advance_2650_2700
end EPerfectCap

namespace EPerfectBudget
open Finset
private def localRatio (p a : ℕ) : ℚ := ((Nat.cast (S p a)) : ℚ) / (p : ℚ)^a
private def no2Correction (t p : ℕ) : ℚ := max (1+EPerfectCap.highInc p)
  ((1+1/(p:ℚ)^2)/EPerfectCap.scaleBase t)
private def pairCapBound (a : ℕ) : ℚ := (EPerfectCap.scaleBase 2700)^a * ((1854657000:ℚ)/1000000000) *
    (990164/1000000) * (5398/5397)

theorem penalty_bound (q : ℕ) (hq : q=7 ∨ q=97) :
    no2Correction 2700 q / EPerfectCap.correction 2700 q ≤ (990164:ℚ)/1000000 := by
  rcases hq with rfl | rfl
  · decide +kernel
  · decide +kernel

theorem pair_numeric_check : (1+1/(2:ℚ)^100) * pairCapBound 229 < 2 := by decide +kernel

theorem three_dvd_of_two_exp_230 {k : ℕ} (hk : IsEPerfect k) (ha : k.factorization 2 = 230) :
    3 ∣ k := by
  have hp := mem_of_exp hk Nat.prime_two (by omega : 0 < k.factorization 2)
  by_contra hn
  have h := no_three_local hk hn hp
  rw [ha] at h
  apply h
  norm_num [S, show (230:ℕ).divisors = {1,2,5,10,23,46,115,230} from by decide]

theorem two_ratio_bound (a : ℕ) (ha : 203 ≤ a) : localRatio 2 a ≤ 1+1/(2:ℚ)^100 := by
  have hsub : a.properDivisors ⊆ range (a/2+1) := by
    intro b hb
    obtain ⟨⟨d,hbd⟩,hlt⟩ := Nat.mem_properDivisors.mp hb
    have hd : 2 ≤ d := by by_contra! hd; interval_cases d <;> simp_all
    have ht := Nat.mul_le_mul_left b hd
    exact Finset.mem_range.mpr (by omega)
  have hsle : ∑ i ∈ a.properDivisors, (2:ℚ)^i ≤ ∑ i ∈ range (a/2+1), (2:ℚ)^i :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hg : (∑ i ∈ range (a/2+1), (2:ℚ)^i) = 2^(a/2+1)-1 := by
    have hh := geom_sum_mul (2:ℚ) (a/2+1)
    norm_num at hh
    exact hh
  have hpow : (2:ℚ)^(a/2+1) ≤ 2^(a-100) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hexp : (2:ℚ)^a = (2:ℚ)^(a-100)*(2:ℚ)^100 := by rw [← pow_add]; congr 1; omega
  have hid : (2:ℚ)^a * (1/(2:ℚ)^100) = (2:ℚ)^(a-100) := by
    rw [hexp]
    field_simp
  unfold localRatio EPerfectBudget.S
  push_cast
  rw [div_le_iff₀ (pow_pos (by norm_num : (0:ℚ)<2) _), mul_comm, mul_add, mul_one, hid,
    ← Nat.cons_self_properDivisors (by omega : a ≠ 0), Finset.sum_cons]
  rw [hg] at hsle
  linarith only [hsle,hpow]

end EPerfectBudget

/-! Local verification of an improved tail bound and incompatible exponents for 203≤a₂≤230.
The general rational budget argument is adapted from the existing Left to Solve
reduction oeis-a054979.R1.H2.R2.lean, with the original proof explicitly credited.
New contribution: odd-tail estimate and new exact cutoff/certificate. -/
namespace EPerfectBudget
open Finset
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem full_ratio_budget_drop (t : ℕ) (ht : 3 ≤ t) (he : Even t)
    (s : Finset ℕ) (a : ℕ → ℕ) (b q : ℕ) (hq : q < t)
    (hqc : EPerfectCap.candidate q) (hqmod : q%3=1) (hqne : a q ≠ 2)
    (hp : ∀ p ∈ s, p.Prime ∧ 5 ≤ p ∧ 0 < a p)
    (h3 : ∀ p ∈ s, ¬3 ∣ EPerfectBudget.S p (a p))
    (hb : ∑ p ∈ s, EPerfectCap.fullCharge p (a p) ≤ b) :
    ∏ p ∈ s, EPerfectBudget.localRatio p (a p) ≤
      (EPerfectCap.scaleBase t)^b *
        (((Nat.cast (EPerfectCap.upper t t) : ℚ)/(Nat.cast EPerfectCap.scale : ℚ)) *
          (EPerfectBudget.no2Correction t q / EPerfectCap.correction t q)) *
        (2*((t:ℚ)-1)/(2*((t:ℚ)-1)-1)) := by
  let S (p a : ℕ) : ℕ := ∑ b ∈ a.divisors, p ^ b

  let ratio (p a : ℕ) : ℚ := ((Nat.cast (S p a)) : ℚ) / (p : ℚ)^a

  let fourInc (p : ℕ) : ℚ := 1/(p : ℚ)^2 + 1/(p : ℚ)^3

  let highInc (p : ℕ) : ℚ := 1/((p : ℚ)^2*((p : ℚ)-1))

  have local_one (p : ℕ) : S p 1 = p := by simp [S]

  have local_two (p : ℕ) : S p 2 = p + p^2 := by
    simp [S, Nat.Prime.divisors Nat.prime_two]

  have local_three (p : ℕ) : S p 3 = p + p^3 := by
    simp [S, Nat.Prime.divisors (by decide : Nat.Prime 3)]

  have local_four (p : ℕ) : S p 4 = p + p^2 + p^4 := by
    simp [S, show (4:ℕ).divisors = {1,2,4} by decide +kernel]
    ring

  have local_ratio_two {p : ℕ} (hp : 0 < p) :
      ratio p 2 = 1+1/(p:ℚ) := by
    have hpq : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    simp only [ratio,local_two]
    push_cast
    field_simp [hpq]
    ring

  have local_ratio_three {p : ℕ} (hp : 0 < p) :
      ratio p 3 = 1+1/(p:ℚ)^2 := by
    have hpq : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    simp only [ratio,local_three]
    push_cast
    field_simp [hpq]
    ring

  have local_ratio_four {p : ℕ} (hp : 0 < p) :
      ratio p 4 = 1+fourInc p := by
    have hpq : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne'
    simp only [ratio,local_four,fourInc]
    push_cast
    field_simp [hpq]
    ring

  have local_ratio_high {p a : ℕ} (hp : 5 ≤ p) (ha : 5 ≤ a) :
      ratio p a ≤ 1+highInc p := by
    have hpq : (5:ℚ) ≤ p := by exact_mod_cast hp
    have hp0 : (0:ℚ) < p := by linarith
    have hp1 : (0:ℚ) < (p:ℚ)-1 := by linarith
    have hsub : a.properDivisors ⊆ range (a/2+1) := by
      intro b hb
      obtain ⟨⟨d,hbd⟩,hlt⟩ := Nat.mem_properDivisors.mp hb
      have hd : 2 ≤ d := by by_contra! hd; interval_cases d <;> simp_all
      have ht := Nat.mul_le_mul_left b hd
      exact Finset.mem_range.mpr (by omega)
    have hsle : ∑ i ∈ a.properDivisors, (p:ℚ)^i ≤ ∑ i ∈ range (a/2+1), (p:ℚ)^i :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hpow : (p:ℚ)^(a/2+1) ≤ (p:ℚ)^(a-2) := pow_le_pow_right₀ (by linarith) (by omega)
    have hs : (∑ i ∈ a.properDivisors, (p:ℚ)^i) ≤ (p:ℚ)^(a-2)/((p:ℚ)-1) := by
      apply (le_div_iff₀ hp1).mpr
      calc
        _ ≤ (∑ i ∈ range (a/2+1), (p:ℚ)^i)*((p:ℚ)-1) :=
          mul_le_mul_of_nonneg_right hsle hp1.le
        _ = (p:ℚ)^(a/2+1)-1 := geom_sum_mul _ _
        _ ≤ _ := by linarith
    have hexp : (p:ℚ)^a = (p:ℚ)^(a-2)*(p:ℚ)^2 := by rw [← pow_add]; congr 1; omega
    have hid : (p:ℚ)^a * highInc p = (p:ℚ)^(a-2)/((p:ℚ)-1) := by
      unfold highInc
      rw [hexp]
      field_simp [hp0.ne', hp1.ne']
    unfold ratio S
    rw [div_le_iff₀ (pow_pos hp0 _), mul_comm, mul_add, mul_one, hid,
      ← Nat.cons_self_properDivisors (by omega : a ≠ 0), Finset.sum_cons]
    push_cast
    linarith only [hs]

  have four_is_five_mod_six {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
      (h3 : ¬3 ∣ S p 4) : p % 6 = 5 := by
    have hnot : p % 3 ≠ 0 := by
      intro h
      have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    have hnot' : p % 3 ≠ 1 := by
      intro h
      apply h3
      have hm : p ≡ 1 [MOD 3] := by simpa [Nat.ModEq] using h
      have hh := (hm.add (hm.pow 2)).add (hm.pow 4)
      rw [local_four]
      exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hh)
    have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    omega

  let fullCharge (p a : ℕ) : ℕ :=
    if a=2 then (p+1).factorization 2 else if a=3 then 1 else 0

  let scaleBase (t : ℕ) : ℚ := 1+1/(t:ℚ)

  let correction (t p : ℕ) : ℚ :=
    max (1+highInc p)
      (max (if p%3=1 then (1+1/(p:ℚ))/(scaleBase t)^fullCharge p 2 else 1)
        (max ((1+1/(p:ℚ)^2)/scaleBase t) (if p%3=2 then 1+fourInc p else 1)))

  let tailInc (p : ℕ) : ℚ := 1/((p:ℚ)*((p:ℚ)-1))

  have scale_ge_one (t : ℕ) : 1 ≤ scaleBase t := by
    unfold scaleBase
    have h : 0 ≤ 1/(t:ℚ) := by positivity
    linarith

  have high_inc_nonneg {p : ℕ} (hp : 5 ≤ p) : 0 ≤ highInc p := by
    have hpq : (5:ℚ) ≤ p := by exact_mod_cast hp
    unfold highInc
    exact div_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (by linarith))

  have correction_ge_one {t p : ℕ} (hp : 5 ≤ p) : 1 ≤ correction t p := by
    unfold correction
    exact (show (1:ℚ) ≤ 1+highInc p by linarith only [high_inc_nonneg hp]).trans (le_max_left _ _)

  have tail_inc_nonneg {p : ℕ} (hp : 3 ≤ p) : 0 ≤ tailInc p := by
    have h : (3:ℚ) ≤ p := by exact_mod_cast hp
    unfold tailInc
    exact div_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))

  have four_inc_le_tail {p : ℕ} (hp : 5 ≤ p) : fourInc p ≤ tailInc p := by
    have hpq : (5:ℚ) ≤ p := by exact_mod_cast hp
    have hp0 : (0:ℚ) < p := by linarith
    have hp1 : (0:ℚ) < (p:ℚ)-1 := by linarith
    unfold fourInc tailInc
    have heq : 1/(p:ℚ)^2+1/(p:ℚ)^3 = ((p:ℚ)+1)/(p:ℚ)^3 := by field_simp
    rw [heq, div_le_div_iff₀ (pow_pos hp0 _) (mul_pos hp0 hp1)]
    nlinarith only [hpq]

  have high_inc_le_tail {p : ℕ} (hp : 5 ≤ p) : highInc p ≤ tailInc p := by
    have hpq : (5:ℚ) ≤ p := by exact_mod_cast hp
    have hp0 : (0:ℚ) < p := by linarith
    have hp1 : (0:ℚ) < (p:ℚ)-1 := by linarith
    unfold highInc tailInc
    apply one_div_le_one_div_of_le (mul_pos hp0 hp1)
    apply mul_le_mul_of_nonneg_right _ hp1.le
    nlinarith [mul_nonneg (sub_nonneg.mpr (show (1:ℚ) ≤ p by linarith)) hp0.le]

  have full_charge_dvd (p a : ℕ) (ho : Odd p) : 2^fullCharge p a ∣ S p a := by
    by_cases h2 : a=2
    · subst a
      unfold fullCharge
      rw [if_pos rfl, local_two, show p+p^2=p*(p+1) by ring]
      exact dvd_mul_of_dvd_right (Nat.ordProj_dvd (p+1) 2) p
    by_cases h3 : a=3
    · subst a
      have he : Even (p+p^3) := ho.add_odd (ho.pow)
      simpa [fullCharge, local_three] using (even_iff_two_dvd.mp he)
    · simp [fullCharge,h2,h3]

  have two_mod_three_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (h3 : ¬3 ∣ S p 2) :
      p % 3 = 1 := by
    have hnot : p%3 ≠ 0 := by
      intro h
      have he := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp (Nat.dvd_of_mod_eq_zero h)
      omega
    have hnot' : p%3 ≠ 2 := by
      intro h
      apply h3
      rw [local_two, show p+p^2=p*(p+1) by ring]
      exact dvd_mul_of_dvd_right (by omega : 3 ∣ p+1) p
    omega

  have local_below_correction {t p a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ha : 0 < a)
      (h3 : ¬3 ∣ S p a) :
      ratio p a ≤ (scaleBase t)^fullCharge p a * correction t p := by
    have hb := scale_ge_one t
    have hb0 : 0 < scaleBase t := by linarith
    have h1 := correction_ge_one (t:=t) hp5
    by_cases hH : 5 ≤ a
    · have hR := local_ratio_high hp5 hH
      have hc : fullCharge p a = 0 := by unfold fullCharge; split_ifs <;> omega
      rw [hc,pow_zero,one_mul]
      exact hR.trans (le_max_left _ _)
    interval_cases a
    · simpa [ratio,local_one, hp.ne_zero, fullCharge] using h1
    · have hm := two_mod_three_one hp hp5 h3
      have hC : (1+1/(p:ℚ))/(scaleBase t)^fullCharge p 2 ≤ correction t p := by
        unfold correction
        rw [if_pos hm]
        exact (le_max_left _ _).trans (le_max_right _ _)
      rw [local_ratio_two hp.pos, mul_comm]
      exact (div_le_iff₀ (pow_pos hb0 _)).mp hC
    · have hC : (1+1/(p:ℚ)^2)/scaleBase t ≤ correction t p :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hT := (div_le_iff₀ hb0).mp hC
      rw [local_ratio_three hp.pos, mul_comm]
      simpa [fullCharge] using hT
    · have hm := four_is_five_mod_six hp hp5 h3
      have hm3 : p%3=2 := by omega
      rw [local_ratio_four hp.pos]
      simp only [fullCharge, show (4:ℕ) ≠ 2 by decide, show (4:ℕ) ≠ 3 by decide,
        if_false,pow_zero,one_mul]
      unfold correction
      rw [if_pos hm3]
      exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

  let no2Correction (t p : ℕ) : ℚ := max (1+highInc p) ((1+1/(p:ℚ)^2)/scaleBase t)

  have no2_ge_one (t p : ℕ) (hp : 5 ≤ p) : 1 ≤ no2Correction t p :=
    (show (1:ℚ) ≤ 1+highInc p by linarith only [high_inc_nonneg hp]).trans (le_max_left _ _)

  have local_below_no2 {t p a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ha : 0 < a)
      (hm1 : p%3=1) (hne : a ≠ 2) (h3 : ¬3 ∣ S p a) :
      ratio p a ≤ (scaleBase t)^fullCharge p a * no2Correction t p := by
    have hb0 : 0 < scaleBase t := by linarith [scale_ge_one t]
    have h1 := no2_ge_one t p hp5
    by_cases hH : 5 ≤ a
    · have hR := local_ratio_high hp5 hH
      have hc : fullCharge p a = 0 := by unfold fullCharge; split_ifs <;> omega
      rw [hc,pow_zero,one_mul]
      exact hR.trans (le_max_left _ _)
    interval_cases a
    · simpa [ratio,local_one, hp.ne_zero, fullCharge] using h1
    · contradiction
    · have hC : (1+1/(p:ℚ)^2)/scaleBase t ≤ no2Correction t p := le_max_right _ _
      have hT := (div_le_iff₀ hb0).mp hC
      rw [local_ratio_three hp.pos, mul_comm]
      simpa [fullCharge] using hT
    · have hm := four_is_five_mod_six hp hp5 h3
      omega

  have local_above_tail {t p a : ℕ} (ht : t ≤ p) (hp : p.Prime) (hp5 : 5 ≤ p)
      (ht0 : 3 ≤ t) (ha : 0 < a) :
      ratio p a ≤ (scaleBase t)^fullCharge p a * (1+tailInc p) := by
    have htail := tail_inc_nonneg (by omega : 3 ≤ p)
    have hOne : (1:ℚ) ≤ 1+tailInc p := by linarith only [htail]
    have hb := scale_ge_one t
    have htp : (t:ℚ) ≤ (p:ℚ) := by exact_mod_cast ht
    have htr : (0:ℚ) < (t:ℚ) := by exact_mod_cast (show 0 < t by omega)
    have hpr : (5:ℚ) ≤ (p:ℚ) := by exact_mod_cast hp5
    by_cases hH : 5 ≤ a
    · have hR := local_ratio_high hp5 hH
      have hc : fullCharge p a = 0 := by unfold fullCharge; split_ifs <;> omega
      rw [hc,pow_zero,one_mul]
      exact hR.trans (by linarith only [high_inc_le_tail hp5])
    interval_cases a
    · simpa [ratio,local_one,hp.ne_zero,fullCharge] using hOne
    · have hcharge : 1 ≤ fullCharge p 2 := by
        simp only [fullCharge, if_pos rfl]
        apply (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp
        exact even_iff_two_dvd.mp ((hp.odd_of_ne_two (by omega)).add_one)
      have hq : ratio p 2 ≤ scaleBase t := by
        rw [local_ratio_two hp.pos]
        unfold scaleBase
        exact add_le_add_right (one_div_le_one_div_of_le htr htp) _
      exact hq.trans ((by simpa using pow_le_pow_right₀ hb hcharge :
        scaleBase t ≤ (scaleBase t)^fullCharge p 2).trans
          (le_mul_of_one_le_right (by positivity) hOne))
    · have htp2 : (t:ℚ) ≤ (p:ℚ)^2 := htp.trans (by nlinarith [mul_nonneg (show (0:ℚ) ≤ p by linarith) (sub_nonneg.mpr (show (1:ℚ) ≤ p by linarith))])
      have hq : ratio p 3 ≤ scaleBase t := by
        rw [local_ratio_three hp.pos]
        unfold scaleBase
        exact add_le_add_right (one_div_le_one_div_of_le htr htp2) _
      simpa [fullCharge] using hq.trans (le_mul_of_one_le_right (by linarith : 0 ≤ scaleBase t) hOne)
    · rw [local_ratio_four hp.pos]
      simp [fullCharge]
      exact four_inc_le_tail hp5


  let wheelPrimes : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53}

  let wheel : ℕ := ∏ p ∈ wheelPrimes, p

  let candidate (p : ℕ) : Prop :=
    5 ≤ p ∧ (p ∈ wheelPrimes ∨ p.Coprime wheel)
  let candidateDecidable (p : ℕ) : Decidable (candidate p) := by unfold candidate; infer_instance

  have wheel_small_primes :
      ∀ p : Fin 54, p.val.Prime → p.val ∈ wheelPrimes := by decide +kernel

  have wheel_mem_range (p : ℕ) (hp : p ∈ wheelPrimes) : 0 < p ∧ p≤53 := by
    have h : ∀ q ∈ wheelPrimes, 0 < q ∧ q≤53 := by decide +kernel
    exact h p hp

  have prime_is_candidate {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : candidate p := by
    refine ⟨h5,?_⟩
    by_cases h : p < 54
    · exact Or.inl (wheel_small_primes ⟨p,h⟩ hp)
    · right
      unfold wheel
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      have hh := wheel_mem_range q hq
      apply hp.coprime_iff_not_dvd.mpr
      intro hd
      have := Nat.le_of_dvd hh.1 hd
      omega

  let scale : ℕ := 1000000000

  let correctionCeil (t p : ℕ) : ℕ := ⌈correction t p * ((Nat.cast (scale)) : ℚ)⌉₊

  let rescale (n : ℕ) : ℕ := (n+scale-1)/scale

  let correctionUpper := EPerfectCap.upper

  have rescale_rounds_up (n : ℕ) : n ≤ scale*rescale n := by
    change n ≤ 1000000000 * ((n+1000000000-1)/1000000000)
    omega

  have correction_upper (t n : ℕ) :
      (∏ p ∈ range n, (if candidate p then correction t p else 1)) ≤
        ((Nat.cast (correctionUpper t n)) : ℚ)/((Nat.cast (scale)) : ℚ) := by
    have hscale : 0 < ((Nat.cast (scale)) : ℚ) := by norm_num [scale]
    induction n with
    | zero => norm_num [correctionUpper, EPerfectCap.upper, EPerfectCap.scale, scale]
    | succ n ih =>
        rw [Finset.prod_range_succ]
        change (∏ p ∈ range n, (if candidate p then correction t p else 1)) *
            (if candidate n then correction t n else 1) ≤
          (Nat.cast (if candidate n then rescale (correctionUpper t n * correctionCeil t n)
            else correctionUpper t n) : ℚ)/((Nat.cast (scale)) : ℚ)
        by_cases h : candidate n
        · rw [if_pos h, if_pos h]
          have hcorr0 : 0 ≤ correction t n := zero_le_one.trans (correction_ge_one h.1)
          have hceil : correction t n ≤ ((Nat.cast (correctionCeil t n)) : ℚ)/((Nat.cast (scale)) : ℚ) :=
            (le_div_iff₀ hscale).mpr (Nat.le_ceil _)
          have hh : ((Nat.cast (correctionUpper t n)) : ℚ)*((Nat.cast (correctionCeil t n)) : ℚ) ≤
              ((Nat.cast (scale)) : ℚ)*((Nat.cast (rescale (correctionUpper t n * correctionCeil t n))) : ℚ) := by
            exact_mod_cast rescale_rounds_up (correctionUpper t n * correctionCeil t n)
          calc
            _ ≤ (((Nat.cast (correctionUpper t n)) : ℚ)/((Nat.cast (scale)) : ℚ))*correction t n :=
              mul_le_mul_of_nonneg_right ih hcorr0
            _ ≤ (((Nat.cast (correctionUpper t n)) : ℚ)/((Nat.cast (scale)) : ℚ))*(((Nat.cast (correctionCeil t n)) : ℚ)/((Nat.cast (scale)) : ℚ)) :=
              mul_le_mul_of_nonneg_left hceil (by positivity)
            _ ≤ _ := by
              field_simp [hscale.ne']
              nlinarith only [hh]
        · simp only [if_neg h,mul_one]
          exact ih

  have full_ratio_budget (t : ℕ) (ht : 3 ≤ t) (he : Even t) (s : Finset ℕ) (a : ℕ → ℕ) (b q : ℕ)
      (hq : q < t) (hqc : candidate q) (hqmod : q%3=1) (hqne : a q ≠ 2)
      (hp : ∀ p ∈ s, p.Prime ∧ 5 ≤ p ∧ 0 < a p)
      (h3 : ∀ p ∈ s, ¬3 ∣ S p (a p))
      (hb : ∑ p ∈ s, fullCharge p (a p) ≤ b) :
      ∏ p ∈ s, ratio p (a p) ≤
        (scaleBase t)^b * ((((Nat.cast (correctionUpper t t)) : ℚ)/((Nat.cast (scale)) : ℚ)) *
        (no2Correction t q / correction t q)) * (2*((t:ℚ)-1)/(2*((t:ℚ)-1)-1)) := by
    let lo := s.filter (· < t)
    let hi := s.filter (t ≤ ·)
    have hlo : lo ⊆ (range t).filter candidate := by
      intro p h
      obtain ⟨hm, hlt⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_range.mpr hlt, prime_is_candidate (hp p hm).1 (hp p hm).2.1⟩
    let c (p : ℕ) := if p=q then no2Correction t q else correction t p
    have hP : ∏ p ∈ lo, c p ≤
        ((Nat.cast (correctionUpper t t) : ℚ)/((Nat.cast scale) : ℚ)) *
          (no2Correction t q / correction t q) := by
      have hmem : q ∈ (range t).filter candidate := mem_filter.mpr ⟨mem_range.mpr hq,hqc⟩
      have hC : (∏ p ∈ (range t).filter candidate, correction t p) ≤
          ((Nat.cast (correctionUpper t t)) : ℚ)/((Nat.cast scale) : ℚ) := by
        simpa only [Finset.prod_filter] using correction_upper t t
      exact EPerfectBudget.prod_drop_bound hmem hlo
        (fun p hp => correction_ge_one (mem_filter.mp hp).2.1)
        (no2_ge_one t q hqc.1) hC
    have hT : ∏ p ∈ hi, (1+tailInc p) ≤ 2*((t:ℚ)-1)/(2*((t:ℚ)-1)-1) :=
      EPerfectBudget.odd_tail_product t ht he hi (fun p h =>
        ⟨(mem_filter.mp h).2, (hp p (mem_filter.mp h).1).1.odd_of_ne_two (by have := (hp p (mem_filter.mp h).1).2.1; omega)⟩)
    have hPow : (scaleBase t)^(∑ p ∈ s, fullCharge p (a p)) ≤ (scaleBase t)^b :=
      pow_le_pow_right₀ (scale_ge_one t) hb
    have hP0 : 0 ≤ ∏ p ∈ lo, c p := by
      apply prod_nonneg
      intro p h
      have hp5 := (hp p (mem_filter.mp h).1).2.1
      by_cases hpq : p=q
      · simpa [c,hpq] using (zero_le_one.trans (no2_ge_one t p hp5))
      · simpa [c,hpq] using (zero_le_one.trans (correction_ge_one (t:=t) hp5))
    have hT0 : 0 ≤ ∏ p ∈ hi, (1+tailInc p) :=
      prod_nonneg (fun p h => add_nonneg zero_le_one (tail_inc_nonneg (ht.trans (mem_filter.mp h).2)))
    have hBase0 : 0 ≤ scaleBase t := zero_le_one.trans (scale_ge_one t)
    calc
      _ ≤ ∏ p ∈ s, (scaleBase t)^fullCharge p (a p) *
        (if p<t then c p else 1) * (if t≤p then 1+tailInc p else 1) := by
        apply Finset.prod_le_prod (fun p _ => by unfold ratio; positivity)
        intro p h
        obtain ⟨hprime, h5, ha⟩ := hp p h
        by_cases hlt : p<t
        · by_cases hpq : p=q
          · subst p
            simpa [hlt, show ¬t≤q by omega, c] using local_below_no2 (t:=t) hprime h5 ha hqmod hqne (h3 q h)
          · simpa [hlt, show ¬t≤p by omega, c,hpq] using local_below_correction (t:=t) hprime h5 ha (h3 p h)
        · simpa [hlt, show t≤p by omega] using local_above_tail (show t≤p by omega) hprime h5 ht ha
      _ = (scaleBase t)^(∑ p ∈ s, fullCharge p (a p)) *
          (∏ p ∈ lo, c p) * (∏ p ∈ hi, (1+tailInc p)) := by
        simp only [lo,hi,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_filter]
      _ ≤ _ := by gcongr


  exact full_ratio_budget t ht he s a b q hq hqc hqmod hqne hp h3 hb
end EPerfectBudget

namespace EPerfectBudget
open Finset EPerfectCap

theorem local_three_sum_final (p : ℕ) : S p 3 = p + p^3 := by
  simp [S, Nat.Prime.divisors (by decide : Nat.Prime 3)]

theorem full_charge_dvd_final (p a : ℕ) (ho : Odd p) : 2^fullCharge p a ∣ S p a := by
  by_cases h2 : a=2
  · subst a
    unfold fullCharge
    rw [if_pos rfl, local_two_sum, show p+p^2=p*(p+1) by ring]
    exact dvd_mul_of_dvd_right (Nat.ordProj_dvd (p+1) 2) p
  by_cases h3 : a=3
  · subst a
    have he : Even (p+p^3) := ho.add_odd (ho.pow)
    simpa [fullCharge, local_three_sum_final] using (even_iff_two_dvd.mp he)
  · simp [fullCharge,h2,h3]

theorem cap_bound_final (a q : ℕ) (hq : q=7 ∨ q=97) :
    (scaleBase 2700)^a *
      (((Nat.cast (upper 2700 2700) : ℚ)/(Nat.cast scale : ℚ)) *
        (no2Correction 2700 q / correction 2700 q)) *
      (2*((2700:ℚ)-1)/(2*((2700:ℚ)-1)-1)) ≤ pairCapBound a := by
  have hc : (Nat.cast (upper 2700 2700) : ℚ) ≤ 1854657000 := by
    have hcN : upper 2700 2700 ≤ 1854657000 := by rw [upper_2700]; decide
    exact_mod_cast hcN
  have hP := penalty_bound q hq
  have hA : ((Nat.cast (upper 2700 2700) : ℚ)/(Nat.cast scale : ℚ)) ≤
      (1854657000:ℚ)/1000000000 := by
    rw [show (Nat.cast scale : ℚ) = 1000000000 by norm_num [scale]]
    exact div_le_div_of_nonneg_right hc (by norm_num)
  have hnon : 0 ≤ no2Correction 2700 q / correction 2700 q := by
    rcases hq with rfl | rfl <;> decide +kernel
  have hm := mul_le_mul hA hP hnon (by norm_num : (0:ℚ) ≤ 1854657000/1000000000)
  rw [show (2*((2700:ℚ)-1)/(2*((2700:ℚ)-1)-1)) = 5398/5397 by norm_num]
  unfold pairCapBound
  rw [mul_assoc ((scaleBase 2700)^a) ((1854657000:ℚ)/1000000000) (990164/1000000)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (pow_nonneg (by norm_num [scaleBase]) _)) (by norm_num)

set_option maxHeartbeats 4000000 in
theorem three_dvd_of_two_exp_203_230 {k : ℕ} (hk : IsEPerfect k)
    (hlo : 203 ≤ k.factorization 2) (hhi : k.factorization 2 ≤ 230) : 3 ∣ k := by
  have hpair := not_both_7_97_two hk
  by_cases h230 : k.factorization 2 = 230
  · exact EPerfectBudget.three_dvd_of_two_exp_230 hk h230
  have hhi : k.factorization 2 ≤ 229 := by omega
  have local_two_even {a : ℕ} : 2 ∣ S 2 a := by
    unfold S
    apply Finset.dvd_sum
    intro b hb
    exact dvd_pow_self 2 (Nat.pos_of_mem_divisors hb).ne'


  by_contra hNo
  obtain ⟨hk0, hprod⟩ := hk
  let F := k.primeFactors
  let a := k.factorization
  let O := F.erase 2
  have h2d : 2 ∣ k := (Nat.prime_two.dvd_iff_one_le_factorization hk0.ne').mpr (by omega)
  have h2F : 2 ∈ F := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h2d,hk0.ne'⟩
  change ∏ p ∈ F, S p (a p) = 2*k at hprod
  have no3 : ∀ p ∈ F, ¬3 ∣ S p (a p) := by
    intro p hp hh
    have hD : 3 ∣ 2*k := by rw [← hprod]; exact hh.trans (Finset.dvd_prod_of_mem _ hp)
    exact hNo ((Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp hD |>.resolve_left (by decide))
  have hpO : ∀ p ∈ O, p.Prime ∧ 5 ≤ p ∧ 0 < a p := by
    intro p h
    obtain ⟨hnot2, hF⟩ := Finset.mem_erase.mp h
    obtain ⟨hp, hdvp, _⟩ := Nat.mem_primeFactors.mp hF
    have hp2 := hp.two_le
    have hnot3 : p ≠ 3 := fun e => hNo (e ▸ hdvp)
    have hnot4 : p ≠ 4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ hp)
    exact ⟨hp,by omega, (hp.dvd_iff_one_le_factorization hk0.ne').mp hdvp⟩
  have hcap_mono : pairCapBound (a 2) ≤ pairCapBound 229 := by
    unfold pairCapBound
    have haLe : a 2 ≤ 229 := hhi
    have hpow : (scaleBase 2700)^(a 2) ≤ (scaleBase 2700)^229 :=
      pow_le_pow_right₀ (by norm_num [scaleBase]) haLe
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (by norm_num)) (by norm_num)) (by norm_num)
  have hTab : localRatio 2 (a 2) * pairCapBound (a 2) < 2 := by
    have haLo : 203 ≤ a 2 := hlo
    have hr := two_ratio_bound (a 2) haLo
    exact (mul_le_mul hr hcap_mono (by unfold pairCapBound scaleBase; positivity) (by norm_num)).trans_lt pair_numeric_check
  have hdivNat : (∏ p ∈ O, S p (a p)) ∣ k := by
    obtain ⟨v, hv⟩ := (local_two_even (a:=a 2))
    have hOuter : S 2 (a 2) * ∏ p ∈ O, S p (a p) = 2*k := by
      exact (Finset.mul_prod_erase F (fun p => S p (a p)) h2F).trans hprod
    change S 2 (a 2) = 2*v at hv
    rw [hv, Nat.mul_assoc] at hOuter
    exact ⟨v, by rw [Nat.mul_comm]; exact (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hOuter).symm⟩
  have hcharge : 2^(∑ p ∈ O, fullCharge p (a p)) ∣ k := by
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Dvd.dvd.trans _ hdivNat
    exact Finset.prod_dvd_prod_of_dvd _ _
      (fun p h => full_charge_dvd_final p (a p) ((hpO p h).1.odd_of_ne_two (Finset.mem_erase.mp h).1))
  have hb : ∑ p ∈ O, fullCharge p (a p) ≤ a 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hk0.ne').mp hcharge
  have hq : ∃ q : ℕ, (q=7 ∨ q=97) ∧ a q ≠ 2 := by
    by_cases h7 : a 7 = 2
    · exact ⟨97,Or.inr rfl,fun h97 => hpair ⟨h7,h97⟩⟩
    · exact ⟨7,Or.inl rfl,h7⟩
  obtain ⟨q,hq,hqne⟩ := hq
  have hqLt : q < 2700 := by omega
  have hqCand : candidate q := by rcases hq with rfl | rfl <;> decide +kernel
  have hqmod : q%3=1 := by omega
  have hu0 := full_ratio_budget_drop 2700 (by decide) (by decide) O a (a 2) q hqLt hqCand hqmod hqne hpO
    (fun p h => no3 p (Finset.mem_erase.mp h).2) hb
  have hu : ∏ p ∈ O, localRatio p (a p) ≤ pairCapBound (a 2) := hu0.trans (cap_bound_final (a 2) q hq)
  have hrat : ∏ p ∈ F, localRatio p (a p) = 2 := by
    have hdenNat : ∏ p ∈ F, p^(a p) = k := by
      simpa [F,a,Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hk0.ne'
    have hden : ∏ p ∈ F, (p:ℚ)^(a p) = (k:ℚ) := by exact_mod_cast hdenNat
    have hnum : ∏ p ∈ F, ((Nat.cast (S p (a p))) : ℚ) = (2:ℚ)*(k:ℚ) := by exact_mod_cast hprod
    simp only [localRatio,Finset.prod_div_distrib,hnum,hden]
    field_simp [show (k:ℚ) ≠ 0 by exact_mod_cast hk0.ne']
  have hrat' : localRatio 2 (a 2) * ∏ p ∈ O, localRatio p (a p) = 2 := by
    exact (Finset.mul_prod_erase F (fun p => localRatio p (a p)) h2F).trans hrat
  have h0 : 0 ≤ localRatio 2 (a 2) :=
    div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num : (0:ℚ) ≤ 2) _)
  have hlt := mul_le_mul_of_nonneg_left hu h0
  rw [hrat'] at hlt
  exact (not_lt_of_ge hlt) hTab



end EPerfectBudget

namespace OMA.R_oeis_a054979_R1_H2_R2_H2_R2
open OMA.S_oeis_a054979

def H1 : Prop := ∀ k : ℕ, IsEPerfect k → 231 ≤ k.factorization 2 → Odd (k.factorization 2) → 3 ∣ k
def H2 : Prop := ∀ k : ℕ, IsEPerfect k → 231 ≤ k.factorization 2 → 4 ∣ k.factorization 2 → 3 ∣ k

theorem finite_range_original {k : ℕ} (hk : IsEPerfect k)
    (hlo : 203 ≤ k.factorization 2) (hhi : k.factorization 2 ≤ 230) : 3 ∣ k :=
  EPerfectBudget.three_dvd_of_two_exp_203_230 hk hlo hhi

theorem main : H1 → H2 → OMA.R_oeis_a054979_R1_H2_R2.H2 := by
  intro ho hf k hk hlo
  by_cases hhi : k.factorization 2 ≤ 230
  · exact finite_range_original hk hlo hhi
  have hlarge : 231 ≤ k.factorization 2 := by omega
  by_cases hodd : Odd (k.factorization 2)
  · exact ho k hk hlarge hodd
  by_cases hfour : 4 ∣ k.factorization 2
  · exact hf k hk hlarge hfour
  have heven : Even (k.factorization 2) := Nat.not_odd_iff_even.mp hodd
  obtain ⟨r, hr⟩ := heven
  have hm : k.factorization 2 % 4 = 2 := by omega
  have hk' : EPerfectBudget.IsEPerfect k := hk
  by_contra hn
  have hp := EPerfectBudget.mem_of_exp hk' Nat.prime_two (by omega : 0 < k.factorization 2)
  exact EPerfectBudget.no_three_local hk' hn hp
    (EPerfectBudget.three_dvd_S_mod4_two (by decide : 2 % 3 = 2) hm)

end OMA.R_oeis_a054979_R1_H2_R2_H2_R2
