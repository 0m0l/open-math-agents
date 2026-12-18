import OMAReductions.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R2
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

-- Step Erdos950.erdos_950.variants.sum_primes.R2.H2.R2.H1: hypothesis H1 of reduction Erdos950.erdos_950.variants.sum_primes.R2.H2.R2
-- Credit: @rongou

/-!
Elementary Selberg Lambda-squared sieve and Chebyshev proof of
`OMA.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R2.H1`.
-/

namespace OMA.Erdos950H1Aux

noncomputable section

open Filter Finset ArithmeticFunction
open scoped Nat.Prime

/- ### 1. Squarefree and multiplicative utilities -/

private def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

private lemma rad_primeFactors (n : ℕ) : (rad n).primeFactors = n.primeFactors :=
  Nat.primeFactors_prod_primeFactors n

private lemma squarefree_rad (n : ℕ) : Squarefree (rad n) := by
  have h1 : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => (Nat.mem_primeFactors.mp hp).1
  induction s : n.primeFactors using Finset.induction_on generalizing n with
  | empty =>
    simp [rad, s]
  | @insert a t ha ih =>
    -- Direct proof via prime factorization multiplicativity
    clear ih s
    have hsq : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → Squarefree (∏ p ∈ s, p) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert p s hp ihs =>
        intro hpr
        rw [Finset.prod_insert hp]
        have hp' : p.Prime := hpr p (Finset.mem_insert_self p s)
        have hs' : ∀ q ∈ s, q.Prime := fun q hq => hpr q (Finset.mem_insert_of_mem hq)
        refine (Nat.squarefree_mul ?_).mpr ⟨hp'.squarefree, ihs hs'⟩
        refine Nat.Coprime.prod_right fun q hq => ?_
        exact (Nat.coprime_primes hp' (hs' q hq)).mpr (fun heq => hp (heq ▸ hq))
    exact hsq n.primeFactors h1

private lemma rad_dvd (n : ℕ) : rad n ∣ n := by
  by_cases hn : n = 0
  · simp [hn]
  · exact Nat.prod_primeFactors_dvd n

private lemma rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos fun _ hp => (Nat.mem_primeFactors.mp hp).1.pos

private lemma rad_le {n : ℕ} (hn : 0 < n) : rad n ≤ n :=
  Nat.le_of_dvd hn (rad_dvd n)

private lemma rad_eq_self_of_squarefree {n : ℕ} (hn : Squarefree n) : rad n = n :=
  Nat.prod_primeFactors_of_squarefree hn

private lemma prime_dvd_lcm_iff {p a b : ℕ} (hp : p.Prime) :
    p ∣ Nat.lcm a b ↔ p ∣ a ∨ p ∣ b := by
  constructor
  · intro h
    exact hp.dvd_mul.mp (h.trans (Nat.lcm_dvd_mul a b))
  · rintro (h | h)
    · exact h.trans (Nat.dvd_lcm_left a b)
    · exact h.trans (Nat.dvd_lcm_right a b)

private lemma primeFactors_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  have hlcm : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha hb
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_union, hlcm, ha, hb, ne_eq, not_false_eq_true,
    and_true]
  constructor
  · rintro ⟨hp, hd⟩
    rcases (prime_dvd_lcm_iff hp).mp hd with h | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h⟩
  · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
    · exact ⟨hp, h.trans (Nat.dvd_lcm_left a b)⟩
    · exact ⟨hp, h.trans (Nat.dvd_lcm_right a b)⟩

private lemma primeFactors_gcd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
  have hgcd : Nat.gcd a b ≠ 0 := Nat.gcd_ne_zero_left ha
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_inter, hgcd, ha, hb, ne_eq, not_false_eq_true,
    and_true, Nat.dvd_gcd_iff]
  tauto

private lemma squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  have hne : Nat.lcm a b ≠ 0 := Nat.lcm_ne_zero ha.ne_zero hb.ne_zero
  have hgcd : Nat.gcd a b ≠ 0 := Nat.gcd_ne_zero_left ha.ne_zero
  have hq : b / Nat.gcd a b ∣ b := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right a b)
  have hsqq : Squarefree (b / Nat.gcd a b) := hb.squarefree_of_dvd hq
  have hlcm : Nat.lcm a b = a * (b / Nat.gcd a b) := by
    have h1 := Nat.gcd_mul_lcm a b
    have h2 : Nat.gcd a b * (b / Nat.gcd a b) = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)
    have h3 : Nat.gcd a b * Nat.lcm a b = Nat.gcd a b * (a * (b / Nat.gcd a b)) := by
      calc Nat.gcd a b * Nat.lcm a b = a * b := h1
        _ = a * (Nat.gcd a b * (b / Nat.gcd a b)) := by rw [h2]
        _ = Nat.gcd a b * (a * (b / Nat.gcd a b)) := by ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hgcd) h3
  rw [hlcm]
  refine (Nat.squarefree_mul ?_).mpr ⟨ha, hsqq⟩
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra h
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
  have hpa : p ∣ a := hpd.trans (Nat.gcd_dvd_left _ _)
  have hpq : p ∣ b / Nat.gcd a b := hpd.trans (Nat.gcd_dvd_right _ _)
  have hpb : p ∣ b := hpq.trans hq
  have hpg : p ∣ Nat.gcd a b := Nat.dvd_gcd hpa hpb
  have hpp : p * p ∣ b := by
    have := mul_dvd_mul hpg hpq
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right a b)] at this
  exact hp.not_isUnit (hb p hpp)

private lemma prod_one_add_primeFactors_eq_sum_divisors {m : ℕ} (hm : Squarefree m) (f : ℕ → ℝ) :
    (∏ p ∈ m.primeFactors, (1 + f p)) = ∑ e ∈ m.divisors, ∏ p ∈ e.primeFactors, f p := by
  rw [Finset.prod_one_add]
  refine Finset.sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_powerset] at hs
    rw [Nat.mem_divisors]
    refine ⟨?_, hm.ne_zero⟩
    calc ∏ p ∈ s, p ∣ ∏ p ∈ m.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hs
      _ = m := Nat.prod_primeFactors_of_squarefree hm
  · intro s₁ hs₁ s₂ hs₂ h
    rw [Finset.mem_powerset] at hs₁ hs₂
    have h₁ : ∀ p ∈ s₁, p.Prime := fun p hp => (Nat.mem_primeFactors.mp (hs₁ hp)).1
    have h₂ : ∀ p ∈ s₂, p.Prime := fun p hp => (Nat.mem_primeFactors.mp (hs₂ hp)).1
    have := congrArg Nat.primeFactors h
    rwa [Nat.primeFactors_prod h₁, Nat.primeFactors_prod h₂] at this
  · intro e he
    rw [Nat.mem_divisors] at he
    have hesq : Squarefree e := hm.squarefree_of_dvd he.1
    refine ⟨e.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono he.1 he.2), ?_⟩
    exact Nat.prod_primeFactors_of_squarefree hesq
  · intro s hs
    rw [Finset.mem_powerset] at hs
    have hs' : ∀ p ∈ s, p.Prime := fun p hp => (Nat.mem_primeFactors.mp (hs hp)).1
    rw [Nat.primeFactors_prod hs']

private lemma sum_moebius_divisors_real (n : ℕ) (hn : 0 < n) :
    (∑ t ∈ n.divisors, (moebius t : ℝ)) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun (f : ArithmeticFunction ℤ) => f n) moebius_mul_coe_zeta
  rw [ArithmeticFunction.mul_apply] at h
  have h1 : (∑ x ∈ Nat.divisorsAntidiagonal n, moebius x.1 * (zeta : ArithmeticFunction ℤ) x.2) =
      ∑ t ∈ n.divisors, moebius t := by
    rw [Nat.sum_divisorsAntidiagonal (f := fun a b => moebius a * (zeta : ArithmeticFunction ℤ) b)]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hne : n / t ≠ 0 := by
      have htd := (Nat.mem_divisors.mp ht).1
      exact Nat.div_ne_zero_iff.mpr ⟨(Nat.pos_of_dvd_of_pos htd hn).ne', Nat.le_of_dvd hn htd⟩
    simp [ArithmeticFunction.zeta_apply, hne]
  rw [h1, ArithmeticFunction.one_apply] at h
  have hcast : ((∑ t ∈ n.divisors, moebius t : ℤ) : ℝ) = ((if n = 1 then (1 : ℤ) else 0 : ℤ) : ℝ) :=
    congrArg (Int.cast : ℤ → ℝ) h
  simpa [Int.cast_sum] using hcast

private lemma totient_of_squarefree {k : ℕ} (hk : Squarefree k) :
    k.totient = ∏ p ∈ k.primeFactors, (p - 1) := by
  have h := Nat.totient_mul_prod_primeFactors k
  rw [Nat.prod_primeFactors_of_squarefree hk] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hk.ne_zero) (by linarith)

private lemma div_totient_eq_prod {d : ℕ} (hd : 0 < d) :
    (d : ℝ) / (d.totient : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
  have h := Nat.totient_mul_prod_primeFactors d
  have hcast : (d.totient : ℝ) * (∏ p ∈ d.primeFactors, (p : ℝ)) =
      (d : ℝ) * (∏ p ∈ d.primeFactors, ((p : ℝ) - 1)) := by
    have hc := congrArg (Nat.cast : ℕ → ℝ) h
    push_cast at hc
    rw [hc]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (Nat.mem_primeFactors.mp hp).1.one_le
    rw [Nat.cast_sub hp1, Nat.cast_one]
  have hφpos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hdenpos : (0 : ℝ) < ∏ p ∈ d.primeFactors, ((p : ℝ) - 1) := by
    refine Finset.prod_pos fun p hp => ?_
    have hp2 : 2 ≤ p := (Nat.mem_primeFactors.mp hp).1.two_le
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp2
    linarith
  rw [Finset.prod_div_distrib, div_eq_div_iff hφpos.ne' hdenpos.ne']
  linarith

private lemma div_totient_eq_sum_squarefree_divisors {d : ℕ} (hd : 0 < d) :
    (d : ℝ) / (d.totient : ℝ) =
      ∑ k ∈ d.divisors.filter Squarefree, ((k.totient : ℝ))⁻¹ := by
  rw [div_totient_eq_prod hd]
  have hrad : (∏ p ∈ d.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) =
      ∏ p ∈ (rad d).primeFactors, (1 + ((p : ℝ) - 1)⁻¹) := by
    rw [rad_primeFactors]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hne]
    ring
  rw [hrad, prod_one_add_primeFactors_eq_sum_divisors (squarefree_rad d)]
  have hdiv : (rad d).divisors = d.divisors.filter Squarefree := by
    ext k
    simp only [Nat.mem_divisors, Finset.mem_filter, (rad_pos d).ne', hd.ne', ne_eq,
      not_false_eq_true, and_true]
    constructor
    · intro hkd
      exact ⟨hkd.trans (rad_dvd d), (squarefree_rad d).squarefree_of_dvd hkd⟩
    · rintro ⟨hkd, hksq⟩
      have hsub : k.primeFactors ⊆ d.primeFactors := Nat.primeFactors_mono hkd hd.ne'
      calc k = ∏ p ∈ k.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hksq).symm
        _ ∣ ∏ p ∈ d.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hsub
  rw [hdiv]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hksq : Squarefree k := (Finset.mem_filter.mp hk).2
  rw [totient_of_squarefree hksq]
  push_cast
  rw [← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hp1 : 1 ≤ p := (Nat.mem_primeFactors.mp hp).1.one_le
  rw [Nat.cast_sub hp1, Nat.cast_one]

/- ### 2. Local sieve density and congruence counts -/

private def nuP (d p : ℕ) : ℕ := if p ∣ d then 1 else 2

private def nu (d m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, nuP d p

private def gFn (d m : ℕ) : ℝ := (nu d m : ℝ) / (m : ℝ)

private def hP (d p : ℕ) : ℝ := (nuP d p : ℝ) / ((p : ℝ) - (nuP d p : ℝ))

private def hFn (d m : ℕ) : ℝ := ∏ p ∈ m.primeFactors, hP d p

private def rootCount (d m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun r => m ∣ r * (r + d))).card

private lemma rootCount_eq_zmod_card (d m : ℕ) [NeZero m] :
    rootCount d m = Fintype.card {r : ZMod m // r * (r + (d : ZMod m)) = 0} := by
  unfold rootCount
  rw [Fintype.card_subtype]
  refine Finset.card_bij (fun r _ => (r : ZMod m)) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hcast : ((r * (r + d) : ℕ) : ZMod m) = (r : ZMod m) * ((r : ZMod m) + (d : ZMod m)) := by
      push_cast; rfl
    rw [← hcast, ZMod.natCast_eq_zero_iff]
    exact hr.2
  · intro r₁ hr₁ r₂ hr₂ heq
    have h₁ : r₁ < m := (Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1)
    have h₂ : r₂ < m := (Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1)
    have := congrArg ZMod.val heq
    rwa [ZMod.val_natCast_of_lt h₁, ZMod.val_natCast_of_lt h₂] at this
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    refine ⟨r.val, ?_, ZMod.natCast_zmod_val r⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt r, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    simpa [ZMod.natCast_zmod_val] using hr

private lemma rootCount_mul_of_coprime (d : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : a.Coprime b) :
    rootCount d (a * b) = rootCount d a * rootCount d b := by
  have : NeZero a := ⟨ha⟩
  have : NeZero b := ⟨hb⟩
  have : NeZero (a * b) := ⟨mul_ne_zero ha hb⟩
  rw [rootCount_eq_zmod_card d (a * b), rootCount_eq_zmod_card d a, rootCount_eq_zmod_card d b,
    ← Fintype.card_prod]
  let e := ZMod.chineseRemainder hcop
  refine Fintype.card_congr
    { toFun := fun x => (⟨(e x.1).1, ?_⟩, ⟨(e x.1).2, ?_⟩)
      invFun := fun y => ⟨e.symm (y.1.1, y.2.1), ?_⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Prod.ext (Subtype.ext (by simp)) (Subtype.ext (by simp)) }
  · have hx := congrArg (fun z => (e z).1) x.2
    simpa [map_mul, map_add, map_natCast, _root_.map_zero] using hx
  · have hx := congrArg (fun z => (e z).2) x.2
    simpa [map_mul, map_add, map_natCast, _root_.map_zero] using hx
  · apply e.injective
    ext
    · simpa [map_mul, map_add, map_natCast, _root_.map_zero] using y.1.2
    · simpa [map_mul, map_add, map_natCast, _root_.map_zero] using y.2.2

private lemma rootCount_prime (d : ℕ) {p : ℕ} (hp : p.Prime) :
    rootCount d p = nuP d p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [rootCount_eq_zmod_card d p, Fintype.card_subtype]
  have hset : (Finset.univ.filter (fun r : ZMod p => r * (r + (d : ZMod p)) = 0)) =
      {0, -(d : ZMod p)} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, mul_eq_zero, add_eq_zero_iff_eq_neg]
  rw [hset]
  unfold nuP
  by_cases hpd : p ∣ d
  · have hd0 : (d : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff d p).mpr hpd
    simp [hpd, hd0]
  · have hdne : (d : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff d p).mp hpd
    have h0ne : (0 : ZMod p) ≠ -(d : ZMod p) := by
      intro h
      exact hdne (neg_eq_zero.mp h.symm)
    simp [hpd, Finset.card_pair h0ne]

private lemma rootCount_eq_nu (d : ℕ) {m : ℕ} (hm : Squarefree m) :
    rootCount d m = nu d m := by
  have haux : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) →
      rootCount d (∏ p ∈ s, p) = ∏ p ∈ s, nuP d p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp [rootCount]
    | @insert p s hp ih =>
      intro hpr
      have hp' : p.Prime := hpr p (Finset.mem_insert_self p s)
      have hs' : ∀ q ∈ s, q.Prime := fun q hq => hpr q (Finset.mem_insert_of_mem hq)
      have hcop : p.Coprime (∏ q ∈ s, q) :=
        Nat.Coprime.prod_right fun q hq =>
          (Nat.coprime_primes hp' (hs' q hq)).mpr (fun heq => hp (heq ▸ hq))
      have hsne : (∏ q ∈ s, q) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun q hq => (hs' q hq).ne_zero
      rw [Finset.prod_insert hp, Finset.prod_insert hp,
        rootCount_mul_of_coprime d hp'.ne_zero hsne hcop,
        rootCount_prime d hp', ih hs']
  have h1 := haux m.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1)
  rwa [Nat.prod_primeFactors_of_squarefree hm] at h1

private lemma card_filter_range_mul (d m k : ℕ) :
    ((Finset.range (k * m)).filter (fun q => m ∣ q * (q + d))).card = k * rootCount d m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.range ((k + 1) * m) =
        Finset.range (k * m) ∪ Finset.Ico (k * m) ((k + 1) * m) := by
      ext q
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      have : (k + 1) * m = k * m + m := by ring
      omega
    have hdisj : Disjoint (Finset.range (k * m)) (Finset.Ico (k * m) ((k + 1) * m)) := by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      simp only [Finset.mem_range, Finset.mem_Ico] at hq1 hq2
      omega
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Disjoint.mono (Finset.filter_subset _ _)
        (Finset.filter_subset _ _) hdisj), ih]
    have hblock : ((Finset.Ico (k * m) ((k + 1) * m)).filter (fun q => m ∣ q * (q + d))).card =
        rootCount d m := by
      unfold rootCount
      refine Finset.card_bij (fun q _ => q - k * m) ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_Ico] at hq
        simp only [Finset.mem_filter, Finset.mem_range]
        have hkm : (k + 1) * m = k * m + m := by ring
        refine ⟨by omega, ?_⟩
        set r := q - k * m
        have hqeq : q = k * m + r := by omega
        have hdiff : q * (q + d) = r * (r + d) + m * (k * (k * m + 2 * r + d)) := by
          rw [hqeq]; ring
        have hdiv : m ∣ r * (r + d) + m * (k * (k * m + 2 * r + d)) := by
          rw [← hdiff]; exact hq.2
        exact (Nat.dvd_add_left (dvd_mul_right m _)).mp hdiv
      · intro q₁ hq₁ q₂ hq₂ heq
        simp only [Finset.mem_filter, Finset.mem_Ico] at hq₁ hq₂
        omega
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        refine ⟨k * m + r, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_Ico]
        have hkm : (k + 1) * m = k * m + m := by ring
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hdiff : (k * m + r) * (k * m + r + d) =
            r * (r + d) + m * (k * (k * m + 2 * r + d)) := by ring
        rw [hdiff]
        exact dvd_add hr.2 (dvd_mul_right m _)
    rw [hblock]
    ring

private lemma abs_card_sub_g_mul_le (d x : ℕ) {m : ℕ} (hm : Squarefree m) :
    |(((Finset.range x).filter (fun q => m ∣ q * (q + d))).card : ℝ) -
      gFn d m * (x : ℝ)| ≤ (nu d m : ℝ) := by
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  have hmposR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
  set k := x / m
  have hlowN : k * m ≤ x := Nat.div_mul_le_self x m
  have hhiN : x ≤ (k + 1) * m := by
    have := Nat.lt_mul_div_succ x hmpos
    have : m * (x / m + 1) = (k + 1) * m := by ring
    omega
  have hcard_low : k * rootCount d m ≤
      ((Finset.range x).filter (fun q => m ∣ q * (q + d))).card := by
    rw [← card_filter_range_mul d m k]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hlowN))
  have hcard_hi : ((Finset.range x).filter (fun q => m ∣ q * (q + d))).card ≤
      (k + 1) * rootCount d m := by
    rw [← card_filter_range_mul d m (k + 1)]
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hhiN))
  rw [rootCount_eq_nu d hm] at hcard_low hcard_hi
  have hlowR : (k : ℝ) * (nu d m : ℝ) ≤
      (((Finset.range x).filter (fun q => m ∣ q * (q + d))).card : ℝ) := by
    exact_mod_cast hcard_low
  have hhiR : (((Finset.range x).filter (fun q => m ∣ q * (q + d))).card : ℝ) ≤
      ((k : ℝ) + 1) * (nu d m : ℝ) := by
    exact_mod_cast hcard_hi
  have hk_le : (k : ℝ) ≤ (x : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hmposR]
    exact_mod_cast hlowN
  have hx_le : (x : ℝ) / (m : ℝ) ≤ (k : ℝ) + 1 := by
    rw [div_le_iff₀ hmposR]
    exact_mod_cast hhiN
  have hnu_nn : (0 : ℝ) ≤ (nu d m : ℝ) := Nat.cast_nonneg _
  have hg : gFn d m * (x : ℝ) = ((x : ℝ) / (m : ℝ)) * (nu d m : ℝ) := by
    unfold gFn; ring
  rw [hg, abs_le]
  constructor
  · nlinarith
  · nlinarith

/- ### 3. Selberg Lambda-squared sieve for even d -/

private lemma nuP_pos (d p : ℕ) : 0 < nuP d p := by
  unfold nuP; split_ifs <;> norm_num

private lemma sub_nuP_ge_one {d p : ℕ} (h2d : 2 ∣ d) (hp : p.Prime) :
    (1 : ℝ) ≤ (p : ℝ) - (nuP d p : ℝ) := by
  unfold nuP
  split_ifs with hpd
  · have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    norm_num; linarith
  · have hpne2 : p ≠ 2 := fun h => hpd (h ▸ h2d)
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    norm_num; linarith

private lemma hP_pos {d p : ℕ} (h2d : 2 ∣ d) (hp : p.Prime) : 0 < hP d p := by
  unfold hP
  have h1 : (0 : ℝ) < (nuP d p : ℝ) := by exact_mod_cast nuP_pos d p
  have h2 : (0 : ℝ) < (p : ℝ) - (nuP d p : ℝ) := by linarith [sub_nuP_ge_one h2d hp]
  exact div_pos h1 h2

private lemma hFn_pos {d : ℕ} (h2d : 2 ∣ d) (m : ℕ) : 0 < hFn d m :=
  Finset.prod_pos fun _ hp => hP_pos h2d (Nat.mem_primeFactors.mp hp).1

private lemma gFn_pos {d m : ℕ} (hm : m ≠ 0) : 0 < gFn d m := by
  unfold gFn nu
  have hnum : 0 < ∏ p ∈ m.primeFactors, nuP d p := Finset.prod_pos fun p _ => nuP_pos d p
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm
  positivity

private lemma gFn_one (d : ℕ) : gFn d 1 = 1 := by simp [gFn, nu]

private lemma hFn_one (d : ℕ) : hFn d 1 = 1 := by simp [hFn]

private lemma nu_le_of_squarefree (d : ℕ) {m : ℕ} (hm : Squarefree m) : nu d m ≤ m := by
  calc nu d m = ∏ p ∈ m.primeFactors, nuP d p := rfl
    _ ≤ ∏ p ∈ m.primeFactors, p := by
      refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp => ?_
      have hp2 : 2 ≤ p := (Nat.mem_primeFactors.mp hp).1.two_le
      unfold nuP; split_ifs <;> omega
    _ = m := Nat.prod_primeFactors_of_squarefree hm

private lemma gFn_eq_prod_of_squarefree (d : ℕ) {m : ℕ} (hm : Squarefree m) :
    gFn d m = ∏ p ∈ m.primeFactors, (nuP d p : ℝ) / (p : ℝ) := by
  unfold gFn nu
  rw [Finset.prod_div_distrib]
  have hprod : (∏ p ∈ m.primeFactors, (p : ℝ)) = (m : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hm]
  rw [hprod]
  push_cast
  rfl

private lemma gFn_lcm_mul_gcd (d : ℕ) {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    gFn d (Nat.lcm a b) * gFn d (Nat.gcd a b) = gFn d a * gFn d b := by
  have hlcm : Squarefree (Nat.lcm a b) := squarefree_lcm ha hb
  have hgcd : Squarefree (Nat.gcd a b) := ha.squarefree_of_dvd (Nat.gcd_dvd_left a b)
  rw [gFn_eq_prod_of_squarefree d hlcm, gFn_eq_prod_of_squarefree d hgcd,
    gFn_eq_prod_of_squarefree d ha, gFn_eq_prod_of_squarefree d hb,
    primeFactors_lcm ha.ne_zero hb.ne_zero, primeFactors_gcd ha.ne_zero hb.ne_zero]
  exact Finset.prod_union_inter

private lemma hFn_mul_of_coprime (d : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : a.Coprime b) : hFn d (a * b) = hFn d a * hFn d b := by
  unfold hFn
  rw [Nat.primeFactors_mul ha hb, Finset.prod_union hcop.disjoint_primeFactors]

private lemma inv_gFn_eq_sum_inv_hFn {d : ℕ} (h2d : 2 ∣ d) {c : ℕ} (hc : Squarefree c) :
    (gFn d c)⁻¹ = ∑ e ∈ c.divisors, (hFn d e)⁻¹ := by
  rw [gFn_eq_prod_of_squarefree d hc, ← Finset.prod_inv_distrib]
  have h1 : (∏ p ∈ c.primeFactors, ((nuP d p : ℝ) / (p : ℝ))⁻¹) =
      ∏ p ∈ c.primeFactors, (1 + (hP d p)⁻¹) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp' : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hnu : (nuP d p : ℝ) ≠ 0 := by exact_mod_cast (nuP_pos d p).ne'
    have hsub : (p : ℝ) - (nuP d p : ℝ) ≠ 0 := by linarith [sub_nuP_ge_one h2d hp']
    have hpne : (p : ℝ) ≠ 0 := by exact_mod_cast hp'.ne_zero
    unfold hP
    field_simp [hnu, hsub, hpne]
    ring
  rw [h1, prod_one_add_primeFactors_eq_sum_divisors hc]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold hFn
  rw [Finset.prod_inv_distrib]

private lemma hFn_div_gFn_eq_sum_divisors {d : ℕ} (h2d : 2 ∣ d) {m : ℕ} (hm : Squarefree m) :
    hFn d m / gFn d m = ∑ b ∈ m.divisors, hFn d b := by
  rw [gFn_eq_prod_of_squarefree d hm]
  unfold hFn
  rw [← Finset.prod_div_distrib]
  have h1 : (∏ p ∈ m.primeFactors, hP d p / ((nuP d p : ℝ) / (p : ℝ))) =
      ∏ p ∈ m.primeFactors, (1 + hP d p) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp' : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hnu : (nuP d p : ℝ) ≠ 0 := by exact_mod_cast (nuP_pos d p).ne'
    have hsub : (p : ℝ) - (nuP d p : ℝ) ≠ 0 := by linarith [sub_nuP_ge_one h2d hp']
    have hpne : (p : ℝ) ≠ 0 := by exact_mod_cast hp'.ne_zero
    unfold hP
    field_simp [hnu, hsub, hpne]
    ring
  rw [h1, prod_one_add_primeFactors_eq_sum_divisors hm]

private def sqfUpTo (z : ℕ) : Finset ℕ := (Finset.Icc 1 z).filter Squarefree

private def selbergG (d z : ℕ) : ℝ := ∑ m ∈ sqfUpTo z, hFn d m

private lemma one_mem_sqfUpTo {z : ℕ} (hz : 1 ≤ z) : 1 ∈ sqfUpTo z := by
  simp [sqfUpTo, hz]

private lemma selbergG_ge_one {d z : ℕ} (h2d : 2 ∣ d) (hz : 1 ≤ z) : 1 ≤ selbergG d z := by
  unfold selbergG
  calc (1 : ℝ) = hFn d 1 := (hFn_one d).symm
    _ ≤ ∑ m ∈ sqfUpTo z, hFn d m :=
      Finset.single_le_sum (fun m _ => (hFn_pos h2d m).le) (one_mem_sqfUpTo hz)

private def selbergLam (d z m : ℕ) : ℝ :=
  if m ∈ sqfUpTo z then
    (moebius m : ℝ) / (gFn d m * selbergG d z) *
      ∑ k ∈ (sqfUpTo z).filter (fun k => m ∣ k), hFn d k
  else 0

private lemma selbergLam_one {d z : ℕ} (h2d : 2 ∣ d) (hz : 1 ≤ z) : selbergLam d z 1 = 1 := by
  unfold selbergLam
  have h1 : 1 ∈ sqfUpTo z := one_mem_sqfUpTo hz
  have hG : selbergG d z ≠ 0 := by linarith [selbergG_ge_one h2d hz]
  have hfilt : (sqfUpTo z).filter (fun k => 1 ∣ k) = sqfUpTo z := by
    ext k; simp
  simp only [h1, ↓reduceIte, moebius_apply_one, Int.cast_one, gFn_one, one_mul, hfilt]
  change (1 / selbergG d z) * selbergG d z = 1
  field_simp [hG]

private lemma selbergLam_mul_gFn_sum {d z e : ℕ} (h2d : 2 ∣ d) (hz : 1 ≤ z) (he : e ∈ sqfUpTo z) :
    (∑ m ∈ (sqfUpTo z).filter (fun m => e ∣ m), selbergLam d z m * gFn d m) =
      (moebius e : ℝ) * hFn d e / selbergG d z := by
  have hG : selbergG d z ≠ 0 := by linarith [selbergG_ge_one h2d hz]
  have hstep1 :
      (∑ m ∈ (sqfUpTo z).filter (fun m => e ∣ m), selbergLam d z m * gFn d m) =
      (selbergG d z)⁻¹ *
        ∑ m ∈ (sqfUpTo z).filter (fun m => e ∣ m),
          ∑ k ∈ (sqfUpTo z).filter (fun k => m ∣ k), (moebius m : ℝ) * hFn d k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmS : m ∈ sqfUpTo z := (Finset.mem_filter.mp hm).1
    have hmsq : Squarefree m := (Finset.mem_filter.mp hmS).2
    have hgm : gFn d m ≠ 0 := (gFn_pos hmsq.ne_zero).ne'
    unfold selbergLam
    simp only [hmS, ↓reduceIte]
    rw [mul_assoc, mul_comm (∑ k ∈ (sqfUpTo z).filter (fun k => m ∣ k), hFn d k) (gFn d m),
      ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    field_simp [hgm, hG]
  rw [hstep1]
  -- Swap sums over m and k
  have hswap :
      (∑ m ∈ (sqfUpTo z).filter (fun m => e ∣ m),
        ∑ k ∈ (sqfUpTo z).filter (fun k => m ∣ k), (moebius m : ℝ) * hFn d k) =
      ∑ k ∈ (sqfUpTo z).filter (fun k => e ∣ k),
        hFn d k * ∑ m ∈ (sqfUpTo z).filter (fun m => e ∣ m ∧ m ∣ k), (moebius m : ℝ) := by
    trans (∑ m ∈ (sqfUpTo z).filter (fun m => e ∣ m),
      ∑ k ∈ (sqfUpTo z).filter (fun k => e ∣ k),
        if m ∣ k then (moebius m : ℝ) * hFn d k else 0)
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext k
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hk, hmk⟩ => ⟨⟨hk, (Finset.mem_filter.mp hm).2.trans hmk⟩, hmk⟩,
        fun ⟨⟨hk, _⟩, hmk⟩ => ⟨hk, hmk⟩⟩
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun m _ => by ring)
      ext m
      simp only [Finset.mem_filter]
      tauto
  rw [hswap]
  have hinner : ∀ k ∈ (sqfUpTo z).filter (fun k => e ∣ k),
      hFn d k * (∑ m ∈ (sqfUpTo z).filter (fun m => e ∣ m ∧ m ∣ k), (moebius m : ℝ)) =
      if k = e then (moebius e : ℝ) * hFn d e else 0 := by
    intro k hk
    have hkS : k ∈ sqfUpTo z := (Finset.mem_filter.mp hk).1
    have hek : e ∣ k := (Finset.mem_filter.mp hk).2
    have hksq : Squarefree k := (Finset.mem_filter.mp hkS).2
    have hkle : k ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkS).1).2
    have hepos : 0 < e := (Finset.mem_Icc.mp (Finset.mem_filter.mp he).1).1
    have hkpos : 0 < k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkS).1).1
    have hqpos : 0 < k / e := Nat.div_pos (Nat.le_of_dvd hkpos hek) hepos
    have hmul : e * (k / e) = k := Nat.mul_div_cancel' hek
    have hcop_eq : e.Coprime (k / e) := Nat.coprime_of_squarefree_mul (hmul.symm ▸ hksq)
    have hbij : (∑ m ∈ (sqfUpTo z).filter (fun m => e ∣ m ∧ m ∣ k), (moebius m : ℝ)) =
        (moebius e : ℝ) * ∑ t ∈ (k / e).divisors, (moebius t : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m / e) ?_ ?_ ?_ ?_
      · intro m hm
        have ⟨_, hem, hmk⟩ := Finset.mem_filter.mp hm
        rw [Nat.mem_divisors]
        refine ⟨?_, hqpos.ne'⟩
        rcases hem with ⟨t, rfl⟩
        rw [Nat.mul_div_cancel_left t hepos]
        exact (Nat.mul_dvd_mul_iff_left hepos).mp (hmul.symm ▸ hmk)
      · intro m₁ hm₁ m₂ hm₂ hdiv
        have h₁ : e ∣ m₁ := (Finset.mem_filter.mp hm₁).2.1
        have h₂ : e ∣ m₂ := (Finset.mem_filter.mp hm₂).2.1
        calc m₁ = e * (m₁ / e) := (Nat.mul_div_cancel' h₁).symm
          _ = e * (m₂ / e) := by rw [hdiv]
          _ = m₂ := Nat.mul_div_cancel' h₂
      · intro t ht
        have htq : t ∣ k / e := (Nat.mem_divisors.mp ht).1
        have hetk : e * t ∣ k := by rw [← hmul]; exact mul_dvd_mul_left e htq
        have htpos : 0 < t := Nat.pos_of_dvd_of_pos htq hqpos
        refine ⟨e * t, ?_, Nat.mul_div_cancel_left t hepos⟩
        simp only [Finset.mem_filter, sqfUpTo, Finset.mem_Icc]
        refine ⟨⟨⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hepos.ne' htpos.ne'),
          (Nat.le_of_dvd hkpos hetk).trans hkle⟩, hksq.squarefree_of_dvd hetk⟩,
          dvd_mul_right e t, hetk⟩
      · intro m hm
        have ⟨_, hem, hmk⟩ := Finset.mem_filter.mp hm
        have hmt : m / e ∣ k / e := by
          rcases hem with ⟨t, rfl⟩
          rw [Nat.mul_div_cancel_left t hepos]
          exact (Nat.mul_dvd_mul_iff_left hepos).mp (hmul.symm ▸ hmk)
        have hcop_mt : e.Coprime (m / e) := hcop_eq.coprime_dvd_right hmt
        have hm_eq : m = e * (m / e) := (Nat.mul_div_cancel' hem).symm
        conv_lhs => rw [hm_eq]
        rw [isMultiplicative_moebius.map_mul_of_coprime hcop_mt, Int.cast_mul]
    rw [hbij, sum_moebius_divisors_real (k / e) hqpos]
    by_cases hke : k = e
    · subst hke
      rw [Nat.div_self hepos]
      simp [mul_comm]
    · have hqne1 : k / e ≠ 1 := by
        intro h1
        rw [h1, mul_one] at hmul
        exact hke hmul.symm
      simp [hke, hqne1]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  have hemem : e ∈ (sqfUpTo z).filter (fun k => e ∣ k) := Finset.mem_filter.mpr ⟨he, dvd_rfl⟩
  simp only [hemem, ↓reduceIte]
  ring

private lemma selberg_quadratic_eq {d z : ℕ} (h2d : 2 ∣ d) (hz : 1 ≤ z) :
    (∑ m₁ ∈ sqfUpTo z, ∑ m₂ ∈ sqfUpTo z,
      selbergLam d z m₁ * selbergLam d z m₂ * gFn d (Nat.lcm m₁ m₂)) =
      1 / selbergG d z := by
  have hG : selbergG d z ≠ 0 := by linarith [selbergG_ge_one h2d hz]
  have h1 :
      (∑ m₁ ∈ sqfUpTo z, ∑ m₂ ∈ sqfUpTo z,
        selbergLam d z m₁ * selbergLam d z m₂ * gFn d (Nat.lcm m₁ m₂)) =
      ∑ m₁ ∈ sqfUpTo z, ∑ m₂ ∈ sqfUpTo z,
        ∑ e ∈ sqfUpTo z,
          if e ∣ m₁ ∧ e ∣ m₂ then
            (hFn d e)⁻¹ * (selbergLam d z m₁ * gFn d m₁) * (selbergLam d z m₂ * gFn d m₂)
          else 0 := by
    refine Finset.sum_congr rfl fun m₁ hm₁ => Finset.sum_congr rfl fun m₂ hm₂ => ?_
    have hsq₁ : Squarefree m₁ := (Finset.mem_filter.mp hm₁).2
    have hsq₂ : Squarefree m₂ := (Finset.mem_filter.mp hm₂).2
    have hgcdsq : Squarefree (Nat.gcd m₁ m₂) := hsq₁.squarefree_of_dvd (Nat.gcd_dvd_left m₁ m₂)
    have hgg : gFn d (Nat.gcd m₁ m₂) ≠ 0 := (gFn_pos hgcdsq.ne_zero).ne'
    have hlcm_eq : gFn d (Nat.lcm m₁ m₂) =
        gFn d m₁ * gFn d m₂ * (gFn d (Nat.gcd m₁ m₂))⁻¹ := by
      have := gFn_lcm_mul_gcd d hsq₁ hsq₂
      field_simp [hgg]
      linarith
    rw [hlcm_eq, inv_gFn_eq_sum_inv_hFn h2d hgcdsq, Finset.mul_sum, ← Finset.sum_filter]
    have hfilt : (sqfUpTo z).filter (fun e => e ∣ m₁ ∧ e ∣ m₂) = (Nat.gcd m₁ m₂).divisors := by
      ext e
      simp only [Finset.mem_filter, sqfUpTo, Finset.mem_Icc, Nat.mem_divisors, hgcdsq.ne_zero,
        ne_eq, not_false_eq_true, and_true, Nat.dvd_gcd_iff]
      constructor
      · intro h; exact h.2
      · rintro ⟨he1, he2⟩
        have hm1le : m₁ ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁).1).2
        have hm1pos : 0 < m₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁).1).1
        have hepos : 0 < e := Nat.pos_of_dvd_of_pos he1 hm1pos
        exact ⟨⟨⟨hepos, (Nat.le_of_dvd hm1pos he1).trans hm1le⟩, hsq₁.squarefree_of_dvd he1⟩,
          he1, he2⟩
    rw [hfilt, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => by ring
  rw [h1]
  -- Pull e outside
  have h2 :
      (∑ m₁ ∈ sqfUpTo z, ∑ m₂ ∈ sqfUpTo z, ∑ e ∈ sqfUpTo z,
        if e ∣ m₁ ∧ e ∣ m₂ then
          (hFn d e)⁻¹ * (selbergLam d z m₁ * gFn d m₁) * (selbergLam d z m₂ * gFn d m₂)
        else 0) =
      ∑ e ∈ sqfUpTo z, (hFn d e)⁻¹ *
        (∑ m₁ ∈ (sqfUpTo z).filter (fun m => e ∣ m), selbergLam d z m₁ * gFn d m₁) *
        (∑ m₂ ∈ (sqfUpTo z).filter (fun m => e ∣ m), selbergLam d z m₂ * gFn d m₂) := by
    calc _ = ∑ m₁ ∈ sqfUpTo z, ∑ e ∈ sqfUpTo z, ∑ m₂ ∈ sqfUpTo z,
          if e ∣ m₁ ∧ e ∣ m₂ then
            (hFn d e)⁻¹ * (selbergLam d z m₁ * gFn d m₁) * (selbergLam d z m₂ * gFn d m₂)
          else 0 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ e ∈ sqfUpTo z, ∑ m₁ ∈ sqfUpTo z, ∑ m₂ ∈ sqfUpTo z,
          if e ∣ m₁ ∧ e ∣ m₂ then
            (hFn d e)⁻¹ * (selbergLam d z m₁ * gFn d m₁) * (selbergLam d z m₂ * gFn d m₂)
          else 0 := Finset.sum_comm
      _ = _ := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
        trans (∑ m₁ ∈ (sqfUpTo z).filter (fun m => e ∣ m),
          ∑ m₂ ∈ (sqfUpTo z).filter (fun m => e ∣ m),
            (hFn d e)⁻¹ * (selbergLam d z m₁ * gFn d m₁) * (selbergLam d z m₂ * gFn d m₂))
        · rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun m₁ _ => ?_
          by_cases hm₁ : e ∣ m₁
          · simp [hm₁, Finset.sum_filter]
          · simp [hm₁]
        · refine Finset.sum_congr rfl fun m₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m₂ _ => by ring
  rw [h2]
  have h3 :
      (∑ e ∈ sqfUpTo z, (hFn d e)⁻¹ *
        (∑ m₁ ∈ (sqfUpTo z).filter (fun m => e ∣ m), selbergLam d z m₁ * gFn d m₁) *
        (∑ m₂ ∈ (sqfUpTo z).filter (fun m => e ∣ m), selbergLam d z m₂ * gFn d m₂)) =
      ∑ e ∈ sqfUpTo z, hFn d e / (selbergG d z) ^ 2 := by
    refine Finset.sum_congr rfl fun e he => ?_
    rw [selbergLam_mul_gFn_sum h2d hz he]
    have hesq : Squarefree e := (Finset.mem_filter.mp he).2
    have hmu : (moebius e : ℝ) ^ 2 = 1 := by
      exact_mod_cast moebius_sq_eq_one_of_squarefree hesq
    have hhe : hFn d e ≠ 0 := (hFn_pos h2d e).ne'
    have : (hFn d e)⁻¹ * ((moebius e : ℝ) * hFn d e / selbergG d z) *
        ((moebius e : ℝ) * hFn d e / selbergG d z) =
        (moebius e : ℝ) ^ 2 * hFn d e / (selbergG d z) ^ 2 := by
      field_simp [hhe, hG]
    rw [this, hmu, one_mul]
  rw [h3, ← Finset.sum_div]
  change selbergG d z / (selbergG d z) ^ 2 = 1 / selbergG d z
  field_simp [hG]

private lemma abs_selbergLam_le_one {d z m : ℕ} (h2d : 2 ∣ d) (hz : 1 ≤ z) (hm : m ∈ sqfUpTo z) :
    |selbergLam d z m| ≤ 1 := by
  have hGpos : 0 < selbergG d z := by linarith [selbergG_ge_one h2d hz]
  have hmsq : Squarefree m := (Finset.mem_filter.mp hm).2
  have hmpos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hgmpos : 0 < gFn d m := gFn_pos hmsq.ne_zero
  have hsum_nn : 0 ≤ ∑ k ∈ (sqfUpTo z).filter (fun k => m ∣ k), hFn d k :=
    Finset.sum_nonneg fun k _ => (hFn_pos h2d k).le
  have habs_mu : |(moebius m : ℝ)| = 1 := by
    exact_mod_cast abs_moebius_eq_one_of_squarefree hmsq
  have habs : |selbergLam d z m| * selbergG d z =
      (gFn d m)⁻¹ * ∑ k ∈ (sqfUpTo z).filter (fun k => m ∣ k), hFn d k := by
    unfold selbergLam
    simp only [hm, ↓reduceIte, abs_mul, abs_div, habs_mu, abs_of_pos (mul_pos hgmpos hGpos),
      abs_of_nonneg hsum_nn]
    field_simp [hgmpos.ne', hGpos.ne']
  rw [← mul_le_mul_iff_left₀ hGpos, one_mul, habs]
  -- Rewrite sum over k with m | k as hFn d m * sum over A_m
  let A := (sqfUpTo z).filter (fun a => m * a ≤ z ∧ m.Coprime a)
  have hfactor : (∑ k ∈ (sqfUpTo z).filter (fun k => m ∣ k), hFn d k) =
      hFn d m * ∑ a ∈ A, hFn d a := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => k / m) ?_ ?_ ?_ ?_
    · intro k hk
      have ⟨hkS, hmk⟩ := Finset.mem_filter.mp hk
      have hksq : Squarefree k := (Finset.mem_filter.mp hkS).2
      have ⟨hk1, hkz⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hkS).1
      have ha_pos : 0 < k / m := Nat.div_pos (Nat.le_of_dvd hk1 hmk) hmpos
      have hmul : m * (k / m) = k := Nat.mul_div_cancel' hmk
      have hcop : m.Coprime (k / m) := Nat.coprime_of_squarefree_mul (hmul.symm ▸ hksq)
      simp only [A, Finset.mem_filter, sqfUpTo, Finset.mem_Icc]
      refine ⟨⟨⟨ha_pos, (Nat.div_le_self k m).trans hkz⟩,
        hksq.squarefree_of_dvd (Nat.div_dvd_of_dvd hmk)⟩, hmul.le.trans hkz, hcop⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      have h₁ : m ∣ k₁ := (Finset.mem_filter.mp hk₁).2
      have h₂ : m ∣ k₂ := (Finset.mem_filter.mp hk₂).2
      calc k₁ = m * (k₁ / m) := (Nat.mul_div_cancel' h₁).symm
        _ = m * (k₂ / m) := by rw [heq]
        _ = k₂ := Nat.mul_div_cancel' h₂
    · intro a ha
      have ⟨haS, hmaz, hcop⟩ := Finset.mem_filter.mp ha
      have hasq : Squarefree a := (Finset.mem_filter.mp haS).2
      have hapos : 0 < a := (Finset.mem_Icc.mp (Finset.mem_filter.mp haS).1).1
      refine ⟨m * a, ?_, Nat.mul_div_cancel_left a hmpos⟩
      simp only [Finset.mem_filter, sqfUpTo, Finset.mem_Icc]
      refine ⟨⟨⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hmpos.ne' hapos.ne'), hmaz⟩,
        (Nat.squarefree_mul hcop).mpr ⟨hmsq, hasq⟩⟩, dvd_mul_right m a⟩
    · intro k hk
      have ⟨hkS, hmk⟩ := Finset.mem_filter.mp hk
      have hksq : Squarefree k := (Finset.mem_filter.mp hkS).2
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkS).1).1
      have hapos : 0 < k / m := Nat.div_pos (Nat.le_of_dvd hk1 hmk) hmpos
      have hmul : m * (k / m) = k := Nat.mul_div_cancel' hmk
      have hcop : m.Coprime (k / m) := Nat.coprime_of_squarefree_mul (hmul.symm ▸ hksq)
      conv_lhs => rw [← hmul]
      exact hFn_mul_of_coprime d hmpos.ne' hapos.ne' hcop
  rw [hfactor, ← mul_assoc, inv_mul_eq_div, hFn_div_gFn_eq_sum_divisors h2d hmsq,
    Finset.sum_mul_sum, ← Finset.sum_product']
  -- Map (b, a) |-> b * a injectively into sqfUpTo z
  have hmaps : ∀ p ∈ m.divisors ×ˢ A, p.1 * p.2 ∈ sqfUpTo z := by
    rintro ⟨b, a⟩ hp
    have ⟨hb, ha⟩ := Finset.mem_product.mp hp
    have hbm : b ∣ m := (Nat.mem_divisors.mp hb).1
    have hbpos : 0 < b := Nat.pos_of_dvd_of_pos hbm hmpos
    have ⟨haS, hmaz, hcop⟩ := Finset.mem_filter.mp ha
    have hasq : Squarefree a := (Finset.mem_filter.mp haS).2
    have hapos : 0 < a := (Finset.mem_Icc.mp (Finset.mem_filter.mp haS).1).1
    have hcop_ba : b.Coprime a := hcop.coprime_dvd_left hbm
    simp only [sqfUpTo, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hbpos.ne' hapos.ne'),
      (Nat.mul_le_mul_right a (Nat.le_of_dvd hmpos hbm)).trans hmaz⟩,
      (Nat.squarefree_mul hcop_ba).mpr ⟨hmsq.squarefree_of_dvd hbm, hasq⟩⟩
  have hinj : ∀ p₁ ∈ m.divisors ×ˢ A, ∀ p₂ ∈ m.divisors ×ˢ A,
      p₁.1 * p₁.2 = p₂.1 * p₂.2 → p₁ = p₂ := by
    rintro ⟨b₁, a₁⟩ hp₁ ⟨b₂, a₂⟩ hp₂ heq
    have hb₁ : b₁ ∣ m := (Nat.mem_divisors.mp (Finset.mem_product.mp hp₁).1).1
    have hb₂ : b₂ ∣ m := (Nat.mem_divisors.mp (Finset.mem_product.mp hp₂).1).1
    have hcop₁ : m.Coprime a₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).2).2.2
    have hcop₂ : m.Coprime a₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).2.2
    have hg₁ : Nat.gcd (b₁ * a₁) m = b₁ := by
      rw [Nat.gcd_comm, hcop₁.symm.gcd_mul_right_cancel_right, Nat.gcd_comm, Nat.gcd_eq_left hb₁]
    have hg₂ : Nat.gcd (b₂ * a₂) m = b₂ := by
      rw [Nat.gcd_comm, hcop₂.symm.gcd_mul_right_cancel_right, Nat.gcd_comm, Nat.gcd_eq_left hb₂]
    have hbeq : b₁ = b₂ := by rw [← hg₁, heq, hg₂]
    subst hbeq
    have hbpos : 0 < b₁ := Nat.pos_of_dvd_of_pos hb₁ hmpos
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hbpos heq)
  have heqsum : (∑ p ∈ m.divisors ×ˢ A, hFn d p.1 * hFn d p.2) =
      ∑ p ∈ m.divisors ×ˢ A, hFn d (p.1 * p.2) := by
    refine Finset.sum_congr rfl fun ⟨b, a⟩ hp => ?_
    have ⟨hb, ha⟩ := Finset.mem_product.mp hp
    have hbm : b ∣ m := (Nat.mem_divisors.mp hb).1
    have hbpos : 0 < b := Nat.pos_of_dvd_of_pos hbm hmpos
    have ⟨haS, _, hcop⟩ := Finset.mem_filter.mp ha
    have hapos : 0 < a := (Finset.mem_Icc.mp (Finset.mem_filter.mp haS).1).1
    exact (hFn_mul_of_coprime d hbpos.ne' hapos.ne' (hcop.coprime_dvd_left hbm)).symm
  rw [heqsum, ← Finset.sum_image (f := hFn d) (g := fun p : ℕ × ℕ => p.1 * p.2) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.image_subset_iff.mpr hmaps) (fun _ _ _ => (hFn_pos h2d _).le)

private lemma selberg_sieve_upper {d x z : ℕ} (h2d : 2 ∣ d) (hz : 1 ≤ z) :
    (((x.primesBelow.filter (fun q => z < q ∧ q + d < x ∧ (q + d).Prime)).card : ℝ)) ≤
      (x : ℝ) / selbergG d z + (z : ℝ) ^ 4 := by
  let T := x.primesBelow.filter (fun q => z < q ∧ q + d < x ∧ (q + d).Prime)
  let W (q : ℕ) : ℝ := (∑ m ∈ sqfUpTo z, if m ∣ q * (q + d) then selbergLam d z m else 0) ^ 2
  have hT_sub : T ⊆ Finset.range x := by
    intro q hq
    exact Finset.mem_range.mpr (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hq).1).1
  have hT_one : ∀ q ∈ T, W q = 1 := by
    intro q hq
    have ⟨hqB, hzq, _, hqdp⟩ := Finset.mem_filter.mp hq
    have hqp : q.Prime := (Nat.mem_primesBelow.mp hqB).2
    have honly : ∀ m ∈ sqfUpTo z, m ∣ q * (q + d) → m = 1 := by
      intro m hm hmd
      by_contra hm1
      obtain ⟨r, hrp, hrm⟩ := Nat.exists_prime_and_dvd hm1
      have hmle : m ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
      have hmpos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
      have hrle : r ≤ z := (Nat.le_of_dvd hmpos hrm).trans hmle
      have hrd : r ∣ q * (q + d) := hrm.trans hmd
      rcases hrp.dvd_mul.mp hrd with hrq | hrqd
      · have hreq : q = r := (hqp.dvd_iff_eq hrp.ne_one).mp hrq
        omega
      · have hreq : q + d = r := (hqdp.dvd_iff_eq hrp.ne_one).mp hrqd
        omega
    unfold W
    have hsum : (∑ m ∈ sqfUpTo z, if m ∣ q * (q + d) then selbergLam d z m else 0) =
        selbergLam d z 1 := by
      rw [Finset.sum_eq_single 1]
      · simp
      · intro m hm hm1
        split_ifs with hmd
        · exact absurd (honly m hm hmd) hm1
        · rfl
      · intro h1
        exact absurd (one_mem_sqfUpTo hz) h1
    rw [hsum, selbergLam_one h2d hz, one_pow]
  have hstep1 : (T.card : ℝ) ≤ ∑ q ∈ Finset.range x, W q := by
    calc (T.card : ℝ) = ∑ q ∈ T, (1 : ℝ) := by simp
      _ = ∑ q ∈ T, W q := Finset.sum_congr rfl fun q hq => (hT_one q hq).symm
      _ ≤ ∑ q ∈ Finset.range x, W q :=
        Finset.sum_le_sum_of_subset_of_nonneg hT_sub fun q _ _ => sq_nonneg _
  have hexpand : (∑ q ∈ Finset.range x, W q) =
      ∑ m₁ ∈ sqfUpTo z, ∑ m₂ ∈ sqfUpTo z,
        selbergLam d z m₁ * selbergLam d z m₂ *
          (((Finset.range x).filter (fun q => Nat.lcm m₁ m₂ ∣ q * (q + d))).card : ℝ) := by
    have hW : ∀ q, W q = ∑ m₁ ∈ sqfUpTo z, ∑ m₂ ∈ sqfUpTo z,
        if Nat.lcm m₁ m₂ ∣ q * (q + d) then selbergLam d z m₁ * selbergLam d z m₂ else 0 := by
      intro q
      unfold W
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
      by_cases h1 : m₁ ∣ q * (q + d) <;> by_cases h2 : m₂ ∣ q * (q + d) <;>
        simp [h1, h2, Nat.lcm_dvd_iff]
    simp_rw [hW]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Split main term + error term
  let err (m₁ m₂ : ℕ) : ℝ :=
    (((Finset.range x).filter (fun q => Nat.lcm m₁ m₂ ∣ q * (q + d))).card : ℝ) -
      gFn d (Nat.lcm m₁ m₂) * (x : ℝ)
  have hsplit : (∑ m₁ ∈ sqfUpTo z, ∑ m₂ ∈ sqfUpTo z,
      selbergLam d z m₁ * selbergLam d z m₂ *
        (((Finset.range x).filter (fun q => Nat.lcm m₁ m₂ ∣ q * (q + d))).card : ℝ)) =
      (x : ℝ) * (∑ m₁ ∈ sqfUpTo z, ∑ m₂ ∈ sqfUpTo z,
        selbergLam d z m₁ * selbergLam d z m₂ * gFn d (Nat.lcm m₁ m₂)) +
      ∑ m₁ ∈ sqfUpTo z, ∑ m₂ ∈ sqfUpTo z,
        selbergLam d z m₁ * selbergLam d z m₂ * err m₁ m₂ := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    dsimp only [err]
    ring
  have herr_bound :
      (∑ m₁ ∈ sqfUpTo z, ∑ m₂ ∈ sqfUpTo z,
        selbergLam d z m₁ * selbergLam d z m₂ * err m₁ m₂) ≤ (z : ℝ) ^ 4 := by
    have hcard_sqf : ((sqfUpTo z).card : ℝ) ≤ (z : ℝ) := by
      have h1 : (sqfUpTo z).card ≤ (Finset.Icc 1 z).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : (Finset.Icc 1 z).card = z := by simp
      exact_mod_cast h2 ▸ h1
    calc (∑ m₁ ∈ sqfUpTo z, ∑ m₂ ∈ sqfUpTo z,
          selbergLam d z m₁ * selbergLam d z m₂ * err m₁ m₂)
        ≤ ∑ m₁ ∈ sqfUpTo z, ∑ m₂ ∈ sqfUpTo z, (z : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun m₁ hm₁ => Finset.sum_le_sum fun m₂ hm₂ => ?_
          have hsq₁ : Squarefree m₁ := (Finset.mem_filter.mp hm₁).2
          have hsq₂ : Squarefree m₂ := (Finset.mem_filter.mp hm₂).2
          have hlcm_sq : Squarefree (Nat.lcm m₁ m₂) := squarefree_lcm hsq₁ hsq₂
          have hm1le : m₁ ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₁).1).2
          have hm2le : m₂ ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm₂).1).2
          have hnu_le : (nu d (Nat.lcm m₁ m₂) : ℝ) ≤ (z : ℝ) ^ 2 := by
            have h1 : nu d (Nat.lcm m₁ m₂) ≤ Nat.lcm m₁ m₂ := nu_le_of_squarefree d hlcm_sq
            have h2 : Nat.lcm m₁ m₂ ≤ m₁ * m₂ :=
              Nat.le_of_dvd (mul_pos (Nat.pos_of_ne_zero hsq₁.ne_zero)
                (Nat.pos_of_ne_zero hsq₂.ne_zero)) (Nat.lcm_dvd_mul m₁ m₂)
            have h3 : m₁ * m₂ ≤ z * z := Nat.mul_le_mul hm1le hm2le
            have h4 : nu d (Nat.lcm m₁ m₂) ≤ z ^ 2 := by
              calc nu d (Nat.lcm m₁ m₂) ≤ z * z := (h1.trans h2).trans h3
                _ = z ^ 2 := by ring
            exact_mod_cast h4
          have hl1 : |selbergLam d z m₁| ≤ 1 := abs_selbergLam_le_one h2d hz hm₁
          have hl2 : |selbergLam d z m₂| ≤ 1 := abs_selbergLam_le_one h2d hz hm₂
          have he : |err m₁ m₂| ≤ (nu d (Nat.lcm m₁ m₂) : ℝ) :=
            abs_card_sub_g_mul_le d x hlcm_sq
          calc selbergLam d z m₁ * selbergLam d z m₂ * err m₁ m₂
              ≤ |selbergLam d z m₁ * selbergLam d z m₂ * err m₁ m₂| := le_abs_self _
            _ = |selbergLam d z m₁| * |selbergLam d z m₂| * |err m₁ m₂| := by
              rw [abs_mul, abs_mul]
            _ ≤ 1 * 1 * (z : ℝ) ^ 2 := by
              have hprod1 : |selbergLam d z m₁| * |selbergLam d z m₂| ≤ 1 * 1 :=
                mul_le_mul hl1 hl2 (abs_nonneg _) zero_le_one
              exact mul_le_mul hprod1 (he.trans hnu_le) (abs_nonneg _) (by positivity)
            _ = (z : ℝ) ^ 2 := by ring
      _ = ((sqfUpTo z).card : ℝ) * (((sqfUpTo z).card : ℝ) * (z : ℝ) ^ 2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (z : ℝ) * ((z : ℝ) * (z : ℝ) ^ 2) := by
          gcongr
      _ = (z : ℝ) ^ 4 := by ring
  calc (T.card : ℝ)
      ≤ ∑ q ∈ Finset.range x, W q := hstep1
    _ = (x : ℝ) * (1 / selbergG d z) +
          ∑ m₁ ∈ sqfUpTo z, ∑ m₂ ∈ sqfUpTo z,
            selbergLam d z m₁ * selbergLam d z m₂ * err m₁ m₂ := by
        rw [hexpand, hsplit, selberg_quadratic_eq h2d hz]
    _ ≤ (x : ℝ) / selbergG d z + (z : ℝ) ^ 4 := by
        rw [mul_one_div]
        linarith

/- ### 4. Elementary lower bound on selbergG d z -/

private lemma geom_sum_le_inv' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∑ j ∈ Finset.range N, r ^ j) ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [le_div_iff₀ h1r]
  have htel : (∑ j ∈ Finset.range N, r ^ j) * (1 - r) = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  rw [htel]
  have : 0 ≤ r ^ N := pow_nonneg hr0 N
  linarith

private lemma geom_sum_Icc_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    (∑ j ∈ Finset.Icc 1 M, r ^ j) ≤ r / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [le_div_iff₀ h1r]
  have hsplit : (∑ j ∈ Finset.Icc 1 M, r ^ j) = (∑ j ∈ Finset.range (M + 1), r ^ j) - 1 := by
    have h0 : (0 : ℕ) ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.succ_pos M)
    have her : (Finset.range (M + 1)).erase 0 = Finset.Icc 1 M := by
      ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]; omega
    have hadd := Finset.add_sum_erase (Finset.range (M + 1)) (fun j => r ^ j) h0
    rw [her, pow_zero] at hadd
    linarith
  have hbound := geom_sum_le_inv' hr0 hr1 (M + 1)
  rw [le_div_iff₀ h1r] at hbound
  rw [hsplit]
  nlinarith

private lemma factorization_le_self {n p : ℕ} (hn : 0 < n) : n.factorization p ≤ n := by
  by_cases hp : p.Prime
  · have h1 : p ^ (n.factorization p) ≤ n :=
      Nat.le_of_dvd hn (Nat.ordProj_dvd n p)
    have h2 : n.factorization p < 2 ^ (n.factorization p) := Nat.lt_two_pow_self
    have h3 : 2 ^ (n.factorization p) ≤ p ^ (n.factorization p) :=
      Nat.pow_le_pow_left hp.two_le _
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime n hp]
    exact Nat.zero_le n

private lemma nat_eq_prod_primeFactors_pow {n : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : n.primeFactors ⊆ S) :
    n = ∏ p ∈ S, p ^ (n.factorization p) := by
  have h1 : n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) :=
    (Nat.prod_factorization_pow_eq_self hn).symm
  conv_lhs => rw [h1]
  refine Finset.prod_subset (f := fun p : ℕ => p ^ (n.factorization p)) hS fun p _ hpnot => ?_
  have : n.factorization p = 0 := by
    by_contra hne
    exact hpnot (Finsupp.mem_support_iff.mpr hne)
  rw [this, pow_zero]

private lemma harmonic_le_div_totient_mul_coprime_sum {d M : ℕ} (hd : 0 < d) :
    (harmonic M : ℝ) ≤
      ((d : ℝ) / (d.totient : ℝ)) *
        ∑ a ∈ (Finset.Icc 1 M).filter (fun a => a.Coprime d), (a : ℝ)⁻¹ := by
  rw [harmonic_eq_sum_Icc]
  push_cast
  let C := (Finset.Icc 1 M).filter (fun a => a.Coprime d)
  let E : (p : d.primeFactors) → Finset ℕ := fun _ => Finset.range (M + 1)
  let PiE := Fintype.piFinset E
  -- Map each n in Icc 1 M to (fun p => n.factorization p, n / prod_{p | d} p^{v_p(n)})
  let uOf (n : ℕ) : ℕ := ∏ p ∈ d.primeFactors, p ^ (n.factorization p)
  have hu_dvd : ∀ n, n ≠ 0 → uOf n ∣ n := by
    intro n hn
    have h1 : n = ∏ p ∈ n.primeFactors ∪ d.primeFactors, p ^ (n.factorization p) :=
      nat_eq_prod_primeFactors_pow hn Finset.subset_union_left
    conv_rhs => rw [h1]
    exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_right
  have hu_pos : ∀ n, 0 < uOf n := fun n =>
    Finset.prod_pos fun p hp => pow_pos (Nat.mem_primeFactors.mp hp).1.pos _
  have ha_mem : ∀ n ∈ Finset.Icc 1 M, n / uOf n ∈ C := by
    intro n hn
    have ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hn
    have hne : n ≠ 0 := by omega
    have hdvd := hu_dvd n hne
    have hapos : 0 < n / uOf n := Nat.div_pos (Nat.le_of_dvd hn1 hdvd) (hu_pos n)
    simp only [C, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hapos, (Nat.div_le_self n _).trans hnM⟩, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra h
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
    have hpa : p ∣ n / uOf n := hpd.trans (Nat.gcd_dvd_left _ _)
    have hpd' : p ∣ d := hpd.trans (Nat.gcd_dvd_right _ _)
    have hpmem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd', hd.ne'⟩
    have hppow : p ^ (n.factorization p) ∣ uOf n :=
      Finset.dvd_prod_of_mem (fun q => q ^ (n.factorization q)) hpmem
    have hpsucc : p ^ (n.factorization p + 1) ∣ n := by
      rw [pow_succ]
      conv_rhs => rw [← Nat.mul_div_cancel' hdvd]
      exact mul_dvd_mul hppow hpa
    have hle := (hp.pow_dvd_iff_le_factorization hne).mp hpsucc
    omega
  have hmaps : ∀ n ∈ Finset.Icc 1 M,
      ((fun p : d.primeFactors => n.factorization p.1), n / uOf n) ∈ PiE ×ˢ C := by
    intro n hn
    have ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hn
    refine Finset.mem_product.mpr ⟨?_, ha_mem n hn⟩
    rw [Fintype.mem_piFinset]
    intro p
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((factorization_le_self hn1).trans hnM))
  have hinj : Set.InjOn
      (fun n => ((fun p : d.primeFactors => n.factorization p.1), n / uOf n))
      (Finset.Icc 1 M : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ heq
    have hne₁ : n₁ ≠ 0 := by have := (Finset.mem_Icc.mp hn₁).1; omega
    have hne₂ : n₂ ≠ 0 := by have := (Finset.mem_Icc.mp hn₂).1; omega
    have hf : ∀ p : d.primeFactors, n₁.factorization p.1 = n₂.factorization p.1 :=
      fun p => congrFun (congrArg Prod.fst heq) p
    have hu_eq : uOf n₁ = uOf n₂ := by
      unfold uOf
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [hf ⟨p, hp⟩]
    have ha_eq : n₁ / uOf n₁ = n₂ / uOf n₂ := congrArg Prod.snd heq
    calc n₁ = uOf n₁ * (n₁ / uOf n₁) := (Nat.mul_div_cancel' (hu_dvd n₁ hne₁)).symm
      _ = uOf n₂ * (n₂ / uOf n₂) := by rw [ha_eq, hu_eq]
      _ = n₂ := Nat.mul_div_cancel' (hu_dvd n₂ hne₂)
  let F : ((p : d.primeFactors) → ℕ) × ℕ → ℝ :=
    fun x => (∏ p : d.primeFactors, ((p.1 : ℝ)⁻¹) ^ (x.1 p)) * (x.2 : ℝ)⁻¹
  have hval : ∀ n ∈ Finset.Icc 1 M,
      (n : ℝ)⁻¹ = F ((fun p : d.primeFactors => n.factorization p.1), n / uOf n) := by
    intro n hn
    have hne : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    have hmul : (n : ℝ) = (uOf n : ℝ) * ((n / uOf n : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' (hu_dvd n hne)).symm
    have huR : (uOf n : ℝ)⁻¹ = ∏ p : d.primeFactors, ((p.1 : ℝ)⁻¹) ^ (n.factorization p.1) := by
      unfold uOf
      rw [Nat.cast_prod, ← Finset.prod_inv_distrib, ← Finset.prod_coe_sort]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [Nat.cast_pow, inv_pow]
    dsimp only [F]
    rw [hmul, mul_inv, huR]
  have hle_prod : (∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹) ≤ ∑ x ∈ PiE ×ˢ C, F x := by
    calc (∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹)
        = ∑ n ∈ Finset.Icc 1 M, F ((fun p : d.primeFactors => n.factorization p.1), n / uOf n) :=
          Finset.sum_congr rfl hval
      _ = ∑ x ∈ (Finset.Icc 1 M).image
            (fun n => ((fun p : d.primeFactors => n.factorization p.1), n / uOf n)), F x :=
          (Finset.sum_image (by simpa [Set.InjOn] using hinj)).symm
      _ ≤ ∑ x ∈ PiE ×ˢ C, F x :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr hmaps)
            (fun x _ _ => by dsimp only [F]; positivity)
  have hsum_eq : (∑ x ∈ PiE ×ˢ C, F x) =
      (∏ p : d.primeFactors, ∑ j ∈ Finset.range (M + 1), ((p.1 : ℝ)⁻¹) ^ j) *
        ∑ a ∈ C, (a : ℝ)⁻¹ := by
    dsimp only [F]
    rw [Finset.sum_product]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_mul, Finset.prod_univ_sum]
  have hprod_le : (∏ p : d.primeFactors, ∑ j ∈ Finset.range (M + 1), ((p.1 : ℝ)⁻¹) ^ j) ≤
      (d : ℝ) / (d.totient : ℝ) := by
    rw [div_totient_eq_prod hd, ← Finset.prod_coe_sort d.primeFactors (fun p => (p : ℝ) / ((p : ℝ) - 1))]
    refine Finset.prod_le_prod (fun p _ => by positivity) fun p _ => ?_
    have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (Nat.mem_primeFactors.mp p.2).1.two_le
    have hr0 : (0 : ℝ) ≤ (p.1 : ℝ)⁻¹ := by positivity
    have hr1 : (p.1 : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    calc (∑ j ∈ Finset.range (M + 1), ((p.1 : ℝ)⁻¹) ^ j)
        ≤ 1 / (1 - (p.1 : ℝ)⁻¹) := geom_sum_le_inv' hr0 hr1 (M + 1)
      _ = (p.1 : ℝ) / ((p.1 : ℝ) - 1) := by
        have hp0 : (p.1 : ℝ) ≠ 0 := by linarith
        have hpm1 : (p.1 : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hp0, hpm1]
  calc (∑ i ∈ Finset.Icc 1 M, (i : ℝ)⁻¹)
      ≤ ∑ x ∈ PiE ×ˢ C, F x := hle_prod
    _ = (∏ p : d.primeFactors, ∑ j ∈ Finset.range (M + 1), ((p.1 : ℝ)⁻¹) ^ j) *
          ∑ a ∈ C, (a : ℝ)⁻¹ := hsum_eq
    _ ≤ ((d : ℝ) / (d.totient : ℝ)) * ∑ a ∈ C, (a : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right hprod_le (Finset.sum_nonneg fun _ _ => by positivity)

private lemma coprime_prod_le_selbergG {d z : ℕ} (h2d : 2 ∣ d) (_hz : 1 ≤ z) :
    let M := z.sqrt
    (∑ a ∈ (Finset.Icc 1 M).filter (fun a => a.Coprime d), (a : ℝ)⁻¹) *
      (harmonic M : ℝ) ≤ selbergG d z := by
  intro M
  rw [harmonic_eq_sum_Icc]
  push_cast
  let C := (Finset.Icc 1 M).filter (fun a => a.Coprime d)
  let I := Finset.Icc 1 M
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hmaps_rad : ∀ x ∈ C ×ˢ I, rad (x.1 * x.2) ∈ sqfUpTo z := by
    rintro ⟨a, b⟩ hx
    have ⟨ha, hb⟩ := Finset.mem_product.mp hx
    have ⟨ha1, haM⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
    have ⟨hb1, hbM⟩ := Finset.mem_Icc.mp hb
    have hab_pos : 0 < a * b := Nat.mul_pos ha1 hb1
    have hab_le : a * b ≤ z := (Nat.mul_le_mul haM hbM).trans (Nat.sqrt_le z)
    simp only [sqfUpTo, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨rad_pos _, (rad_le hab_pos).trans hab_le⟩, squarefree_rad _⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_rad]
  unfold selbergG
  refine Finset.sum_le_sum fun s hs => ?_
  have hssq : Squarefree s := (Finset.mem_filter.mp hs).2
  -- Bound the fiber of s by hFn d s
  let Ep : (p : s.primeFactors) → Finset (ℕ × ℕ) := fun p =>
    if p.1 ∣ d then ({0} : Finset ℕ) ×ˢ Finset.Icc 1 M
    else ((Finset.range (M + 1)) ×ˢ (Finset.range (M + 1))).filter (fun e => 1 ≤ e.1 + e.2)
  let PiEp := Fintype.piFinset Ep
  let φ : ℕ × ℕ → ((p : s.primeFactors) → ℕ × ℕ) :=
    fun x p => (x.1.factorization p.1, x.2.factorization p.1)
  have hfib_maps : ∀ x ∈ (C ×ˢ I).filter (fun x => rad (x.1 * x.2) = s), φ x ∈ PiEp := by
    rintro ⟨a, b⟩ hx
    have ⟨hmem, hrad⟩ := Finset.mem_filter.mp hx
    have ⟨ha, hb⟩ := Finset.mem_product.mp hmem
    have ⟨haI, hacop⟩ := Finset.mem_filter.mp ha
    have ⟨ha1, haM⟩ := Finset.mem_Icc.mp haI
    have ⟨hb1, hbM⟩ := Finset.mem_Icc.mp hb
    have hane : a ≠ 0 := by omega
    have hbne : b ≠ 0 := by omega
    have hpf : (a * b).primeFactors = s.primeFactors := by
      rw [← rad_primeFactors (a * b), hrad]
    rw [Fintype.mem_piFinset]
    intro ⟨p, hp⟩
    have hp_ab : p ∈ (a * b).primeFactors := hpf.symm ▸ hp
    have hsum_pos : 1 ≤ a.factorization p + b.factorization p := by
      have : (a * b).factorization p ≠ 0 := Finsupp.mem_support_iff.mp hp_ab
      rw [Nat.factorization_mul hane hbne, Finsupp.coe_add, Pi.add_apply] at this
      omega
    have hea : a.factorization p ≤ M := (factorization_le_self ha1).trans haM
    have heb : b.factorization p ≤ M := (factorization_le_self hb1).trans hbM
    dsimp only [φ, Ep]
    split_ifs with hpd
    · have hp' : p.Prime := (Nat.mem_primeFactors.mp hp).1
      have hpa : ¬ p ∣ a := fun h =>
        hp'.not_dvd_one (hacop.gcd_eq_one ▸ Nat.dvd_gcd h hpd)
      have hea0 : a.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpa
      refine Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr hea0, Finset.mem_Icc.mpr ⟨by omega, heb⟩⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hea),
          Finset.mem_range.mpr (Nat.lt_succ_of_le heb)⟩, hsum_pos⟩
  have hfib_inj : Set.InjOn φ
      (((C ×ˢ I).filter (fun x => rad (x.1 * x.2) = s)) : Set (ℕ × ℕ)) := by
    rintro ⟨a₁, b₁⟩ hx₁ ⟨a₂, b₂⟩ hx₂ heq
    have ⟨hmem₁, hrad₁⟩ := Finset.mem_filter.mp hx₁
    have ⟨hmem₂, hrad₂⟩ := Finset.mem_filter.mp hx₂
    have ha₁ : a₁ ≠ 0 := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hmem₁).1).1).1
      omega
    have hb₁ : b₁ ≠ 0 := by
      have := (Finset.mem_Icc.mp (Finset.mem_product.mp hmem₁).2).1; omega
    have ha₂ : a₂ ≠ 0 := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hmem₂).1).1).1
      omega
    have hb₂ : b₂ ≠ 0 := by
      have := (Finset.mem_Icc.mp (Finset.mem_product.mp hmem₂).2).1; omega
    have hsub_a₁ : a₁.primeFactors ⊆ s.primeFactors := by
      rw [← hrad₁, rad_primeFactors, Nat.primeFactors_mul ha₁ hb₁]; exact Finset.subset_union_left
    have hsub_b₁ : b₁.primeFactors ⊆ s.primeFactors := by
      rw [← hrad₁, rad_primeFactors, Nat.primeFactors_mul ha₁ hb₁]; exact Finset.subset_union_right
    have hsub_a₂ : a₂.primeFactors ⊆ s.primeFactors := by
      rw [← hrad₂, rad_primeFactors, Nat.primeFactors_mul ha₂ hb₂]; exact Finset.subset_union_left
    have hsub_b₂ : b₂.primeFactors ⊆ s.primeFactors := by
      rw [← hrad₂, rad_primeFactors, Nat.primeFactors_mul ha₂ hb₂]; exact Finset.subset_union_right
    have haeq : a₁ = a₂ := by
      rw [nat_eq_prod_primeFactors_pow ha₁ hsub_a₁, nat_eq_prod_primeFactors_pow ha₂ hsub_a₂]
      refine Finset.prod_congr rfl fun p hp => ?_
      have := congrArg Prod.fst (congrFun heq ⟨p, hp⟩)
      dsimp only [φ] at this
      rw [this]
    have hbeq : b₁ = b₂ := by
      rw [nat_eq_prod_primeFactors_pow hb₁ hsub_b₁, nat_eq_prod_primeFactors_pow hb₂ hsub_b₂]
      refine Finset.prod_congr rfl fun p hp => ?_
      have := congrArg Prod.snd (congrFun heq ⟨p, hp⟩)
      dsimp only [φ] at this
      rw [this]
    exact Prod.ext haeq hbeq
  let G : ((p : s.primeFactors) → ℕ × ℕ) → ℝ :=
    fun f => ∏ p : s.primeFactors, ((p.1 : ℝ)⁻¹) ^ ((f p).1 + (f p).2)
  have hfib_val : ∀ x ∈ (C ×ˢ I).filter (fun x => rad (x.1 * x.2) = s),
      (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹ = G (φ x) := by
    rintro ⟨a, b⟩ hx
    have ⟨hmem, hrad⟩ := Finset.mem_filter.mp hx
    have ha : a ≠ 0 := by
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_product.mp hmem).1).1).1
      omega
    have hb : b ≠ 0 := by
      have := (Finset.mem_Icc.mp (Finset.mem_product.mp hmem).2).1; omega
    have hpf : (a * b).primeFactors = s.primeFactors := by
      rw [← rad_primeFactors (a * b), hrad]
    have hab_eq : a * b = ∏ p ∈ s.primeFactors, p ^ (a.factorization p + b.factorization p) := by
      have h1 := nat_eq_prod_primeFactors_pow (mul_ne_zero ha hb) hpf.le
      rw [h1]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [Nat.factorization_mul ha hb, Finsupp.coe_add, Pi.add_apply]
    dsimp only [G, φ]
    rw [← mul_inv, ← Nat.cast_mul, hab_eq, Nat.cast_prod, ← Finset.prod_inv_distrib,
      ← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, inv_pow]
  calc (∑ x ∈ (C ×ˢ I).filter (fun x => rad (x.1 * x.2) = s), (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹)
      = ∑ x ∈ (C ×ˢ I).filter (fun x => rad (x.1 * x.2) = s), G (φ x) :=
        Finset.sum_congr rfl hfib_val
    _ = ∑ f ∈ ((C ×ˢ I).filter (fun x => rad (x.1 * x.2) = s)).image φ, G f :=
        (Finset.sum_image (by simpa [Set.InjOn] using hfib_inj)).symm
    _ ≤ ∑ f ∈ PiEp, G f :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hfib_maps)
          (fun f _ _ => by dsimp only [G]; positivity)
    _ = ∏ p : s.primeFactors, ∑ e ∈ Ep p, ((p.1 : ℝ)⁻¹) ^ (e.1 + e.2) :=
        (Finset.prod_univ_sum Ep (fun p e => ((p.1 : ℝ)⁻¹) ^ (e.1 + e.2))).symm
    _ ≤ ∏ p : s.primeFactors, hP d p.1 := by
        refine Finset.prod_le_prod (fun p _ => by positivity) fun ⟨p, hp⟩ _ => ?_
        have hp' : p.Prime := (Nat.mem_primeFactors.mp hp).1
        set r : ℝ := (p : ℝ)⁻¹
        have hr0 : 0 ≤ r := by positivity
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp'.two_le
        have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (by linarith)
        dsimp only [Ep]
        split_ifs with hpd
        · -- p | d: single geometric sum over Icc 1 M
          have hsum : (∑ e ∈ ({0} : Finset ℕ) ×ˢ Finset.Icc 1 M, r ^ (e.1 + e.2)) =
              ∑ j ∈ Finset.Icc 1 M, r ^ j := by
            rw [Finset.sum_product]
            simp
          rw [hsum]
          calc (∑ j ∈ Finset.Icc 1 M, r ^ j)
              ≤ r / (1 - r) := geom_sum_Icc_le hr0 hr1 M
            _ = hP d p := by
              unfold hP nuP
              simp only [hpd, ↓reduceIte, Nat.cast_one]
              have hp0 : (p : ℝ) ≠ 0 := by linarith
              have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
              dsimp only [r]
              field_simp [hp0, hpm1]
        · -- not (p | d): so p >= 3 since 2 | d
          have hpne2 : p ≠ 2 := fun h => hpd (h ▸ h2d)
          have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
            have := hp'.two_le
            exact_mod_cast (show 3 ≤ p by omega)
          let R := Finset.range (M + 1)
          have hsum : (∑ e ∈ (R ×ˢ R).filter (fun e => 1 ≤ e.1 + e.2), r ^ (e.1 + e.2)) =
              (∑ j ∈ R, r ^ j) ^ 2 - 1 := by
            have h00 : (0, 0) ∈ R ×ˢ R :=
              Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos M),
                Finset.mem_range.mpr (Nat.succ_pos M)⟩
            have her : (R ×ˢ R).erase (0, 0) = (R ×ˢ R).filter (fun e => 1 ≤ e.1 + e.2) := by
              ext ⟨a, b⟩
              simp only [Finset.mem_erase, Finset.mem_filter, ne_eq, Prod.mk.injEq]
              constructor
              · rintro ⟨hne, hmem⟩; exact ⟨hmem, by omega⟩
              · rintro ⟨hmem, hge⟩; exact ⟨by omega, hmem⟩
            have hadd := Finset.add_sum_erase (R ×ˢ R) (fun e => r ^ (e.1 + e.2)) h00
            rw [her] at hadd
            have htot : (∑ e ∈ R ×ˢ R, r ^ (e.1 + e.2)) = (∑ j ∈ R, r ^ j) ^ 2 := by
              rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
              refine Finset.sum_congr rfl fun e _ => by rw [pow_add]
            rw [htot] at hadd
            simp only [add_zero, pow_zero] at hadd
            linarith
          rw [hsum]
          have hgeo : (∑ j ∈ R, r ^ j) ≤ 1 / (1 - r) := geom_sum_le_inv' hr0 hr1 (M + 1)
          have hgeo_nn : 0 ≤ ∑ j ∈ R, r ^ j := Finset.sum_nonneg fun _ _ => pow_nonneg hr0 _
          have hsq : (∑ j ∈ R, r ^ j) ^ 2 ≤ (1 / (1 - r)) ^ 2 :=
            pow_le_pow_left₀ hgeo_nn hgeo 2
          have hcomp : (1 / (1 - r)) ^ 2 - 1 ≤ hP d p := by
            unfold hP nuP
            simp only [hpd, ↓reduceIte, Nat.cast_ofNat]
            have hp0 : (p : ℝ) ≠ 0 := by linarith
            have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
            have hpm2 : (p : ℝ) - 2 ≠ 0 := by linarith
            have h1r : 1 - r = ((p : ℝ) - 1) / (p : ℝ) := by
              dsimp only [r]; field_simp [hp0]
            rw [h1r]
            have hpos : 0 < ((p : ℝ) - 1) ^ 2 * ((p : ℝ) - 2) := by
              have : 0 < (p : ℝ) - 1 := by linarith
              have : 0 < (p : ℝ) - 2 := by linarith
              positivity
            rw [sub_le_iff_le_add]
            have hrewrite : (1 / (((p : ℝ) - 1) / (p : ℝ))) ^ 2 =
                (p : ℝ) ^ 2 / ((p : ℝ) - 1) ^ 2 := by
              field_simp [hp0, hpm1]
            rw [hrewrite, div_le_iff₀ (by positivity : (0 : ℝ) < ((p : ℝ) - 1) ^ 2)]
            have h2 : (2 / ((p : ℝ) - 2) + 1) * ((p : ℝ) - 1) ^ 2 - (p : ℝ) ^ 2 =
                (p : ℝ) / ((p : ℝ) - 2) := by
              field_simp [hpm2]
              ring
            have hpos2 : 0 < (p : ℝ) / ((p : ℝ) - 2) := by
              have : 0 < (p : ℝ) := by linarith
              have : 0 < (p : ℝ) - 2 := by linarith
              positivity
            linarith
          linarith
    _ = hFn d s := by
        unfold hFn
        exact Finset.prod_coe_sort s.primeFactors (hP d)

private lemma selbergG_lower_bound {d z : ℕ} (h2d : 2 ∣ d) (hd : 0 < d) (hz : 1 ≤ z) :
    ((d.totient : ℝ) / (d : ℝ)) * (harmonic z.sqrt : ℝ) ^ 2 ≤ selbergG d z := by
  have h1 := harmonic_le_div_totient_mul_coprime_sum (M := z.sqrt) hd
  have h2 := coprime_prod_le_selbergG h2d hz
  dsimp only at h2
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hφpos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hHnn : (0 : ℝ) ≤ (harmonic z.sqrt : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; positivity
  have hcop : ((d.totient : ℝ) / (d : ℝ)) * (harmonic z.sqrt : ℝ) ≤
      ∑ a ∈ (Finset.Icc 1 z.sqrt).filter (fun a => a.Coprime d), (a : ℝ)⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg hφpos.le hdpos.le)
    have hcancel : ((d.totient : ℝ) / (d : ℝ)) * ((d : ℝ) / (d.totient : ℝ)) = 1 := by
      field_simp [hdpos.ne', hφpos.ne']
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul
  calc ((d.totient : ℝ) / (d : ℝ)) * (harmonic z.sqrt : ℝ) ^ 2
      = (((d.totient : ℝ) / (d : ℝ)) * (harmonic z.sqrt : ℝ)) * (harmonic z.sqrt : ℝ) := by ring
    _ ≤ (∑ a ∈ (Finset.Icc 1 z.sqrt).filter (fun a => a.Coprime d), (a : ℝ)⁻¹) *
          (harmonic z.sqrt : ℝ) := mul_le_mul_of_nonneg_right hcop hHnn
    _ ≤ selbergG d z := h2

/- ### 5. Sum of reciprocal totients -/

private lemma sum_inv_mul_sub_one_le_one (N : ℕ) :
    (∑ n ∈ Finset.Icc 2 N, ((n : ℝ) * ((n : ℝ) - 1))⁻¹) ≤ 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    by_cases hN : N < 1
    · have : N = 0 := by omega
      subst this; simp
    · have h1 : Finset.Icc 2 (N + 1) = insert (N + 1) (Finset.Icc 2 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : N + 1 ∉ Finset.Icc 2 N := by simp
      have htel : ∀ M : ℕ, 1 ≤ M →
          (∑ n ∈ Finset.Icc 2 M, ((n : ℝ) * ((n : ℝ) - 1))⁻¹) = 1 - (M : ℝ)⁻¹ := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base => simp
        | succ M hM ihM =>
          have hI : Finset.Icc 2 (M + 1) = insert (M + 1) (Finset.Icc 2 M) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hni : M + 1 ∉ Finset.Icc 2 M := by simp
          rw [hI, Finset.sum_insert hni, ihM]
          have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
          have hM1 : (0 : ℝ) < (M : ℝ) + 1 := by linarith
          push_cast
          field_simp [hMpos.ne', hM1.ne']
          ring
      rw [htel (N + 1) (by omega)]
      have : (0 : ℝ) ≤ (((N + 1 : ℕ) : ℝ))⁻¹ := by positivity
      linarith

private lemma sum_inv_mul_totient_sqf_le_three (D : ℕ) :
    (∑ k ∈ sqfUpTo D, ((k : ℝ) * (k.totient : ℝ))⁻¹) ≤ 3 := by
  let P := (Finset.Icc 2 D).filter Nat.Prime
  have hmaps : ∀ k ∈ sqfUpTo D, k.primeFactors ∈ P.powerset := by
    intro k hk
    rw [Finset.mem_powerset]
    intro p hp
    have ⟨hp', hpk, _⟩ := Nat.mem_primeFactors.mp hp
    have ⟨hk1, hkD⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
    simp only [P, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hp'.two_le, (Nat.le_of_dvd hk1 hpk).trans hkD⟩, hp'⟩
  have hinj : ∀ k₁ ∈ sqfUpTo D, ∀ k₂ ∈ sqfUpTo D,
      k₁.primeFactors = k₂.primeFactors → k₁ = k₂ := by
    intro k₁ hk₁ k₂ hk₂ heq
    have h₁ : Squarefree k₁ := (Finset.mem_filter.mp hk₁).2
    have h₂ : Squarefree k₂ := (Finset.mem_filter.mp hk₂).2
    rw [← Nat.prod_primeFactors_of_squarefree h₁, ← Nat.prod_primeFactors_of_squarefree h₂, heq]
  let f (p : ℕ) : ℝ := ((p : ℝ) * ((p : ℝ) - 1))⁻¹
  have hval : ∀ k ∈ sqfUpTo D,
      ((k : ℝ) * (k.totient : ℝ))⁻¹ = ∏ p ∈ k.primeFactors, f p := by
    intro k hk
    have hksq : Squarefree k := (Finset.mem_filter.mp hk).2
    have hk_eq : (k : ℝ) = ∏ p ∈ k.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hksq]
    have hφ_eq : (k.totient : ℝ) = ∏ p ∈ k.primeFactors, ((p : ℝ) - 1) := by
      rw [totient_of_squarefree hksq, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp1 : 1 ≤ p := (Nat.mem_primeFactors.mp hp).1.one_le
      rw [Nat.cast_sub hp1, Nat.cast_one]
    rw [hk_eq, hφ_eq, ← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
  have hf_nn : ∀ p ∈ P, 0 ≤ f p := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    dsimp only [f]
    have : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
    exact inv_nonneg.mpr this.le
  calc (∑ k ∈ sqfUpTo D, ((k : ℝ) * (k.totient : ℝ))⁻¹)
      = ∑ k ∈ sqfUpTo D, ∏ p ∈ k.primeFactors, f p := Finset.sum_congr rfl hval
    _ = ∑ s ∈ (sqfUpTo D).image Nat.primeFactors, ∏ p ∈ s, f p :=
        (Finset.sum_image (f := fun s => ∏ p ∈ s, f p) (g := Nat.primeFactors) hinj).symm
    _ ≤ ∑ s ∈ P.powerset, ∏ p ∈ s, f p :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          (fun s hs _ => Finset.prod_nonneg fun p hp => hf_nn p (Finset.mem_powerset.mp hs hp))
    _ = ∏ p ∈ P, (1 + f p) := (Finset.prod_one_add P).symm
    _ ≤ ∏ p ∈ P, Real.exp (f p) :=
        Finset.prod_le_prod (fun p hp => by linarith [hf_nn p hp])
          (fun p _ => by linarith [Real.add_one_le_exp (f p)])
    _ = Real.exp (∑ p ∈ P, f p) := (Real.exp_sum P f).symm
    _ ≤ Real.exp (∑ n ∈ Finset.Icc 2 D, f n) := by
        apply Real.exp_le_exp.mpr
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n hn _ => ?_
        have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        dsimp only [f]
        have : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
        exact inv_nonneg.mpr this.le
    _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (sum_inv_mul_sub_one_le_one D)
    _ ≤ 3 := by linarith [Real.exp_one_lt_d9]

private lemma sum_inv_totient_le_three_harmonic (D : ℕ) :
    (∑ d ∈ Finset.Icc 1 D, (d.totient : ℝ)⁻¹) ≤ 3 * (harmonic D : ℝ) := by
  have h1 : (∑ d ∈ Finset.Icc 1 D, (d.totient : ℝ)⁻¹) =
      ∑ d ∈ Finset.Icc 1 D,
        ∑ k ∈ sqfUpTo D, if k ∣ d then (d : ℝ)⁻¹ * (k.totient : ℝ)⁻¹ else 0 := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd
    have hsplit : (d.totient : ℝ)⁻¹ = (d : ℝ)⁻¹ * ((d : ℝ) / (d.totient : ℝ)) := by
      have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      field_simp [hdne]
    rw [hsplit, div_totient_eq_sum_squarefree_divisors hd1, Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k
    simp only [Finset.mem_filter, Nat.mem_divisors, sqfUpTo, Finset.mem_Icc,
      (show d ≠ 0 by omega), ne_eq, not_false_eq_true, and_true]
    constructor
    · rintro ⟨hkd, hksq⟩
      have hk1 : 1 ≤ k := Nat.pos_of_dvd_of_pos hkd hd1
      exact ⟨⟨⟨hk1, (Nat.le_of_dvd hd1 hkd).trans hdD⟩, hksq⟩, hkd⟩
    · rintro ⟨⟨_, hksq⟩, hkd⟩
      exact ⟨hkd, hksq⟩
  rw [h1, Finset.sum_comm]
  have h2 : ∀ k ∈ sqfUpTo D,
      (∑ d ∈ Finset.Icc 1 D, if k ∣ d then (d : ℝ)⁻¹ * (k.totient : ℝ)⁻¹ else 0) ≤
      ((k : ℝ) * (k.totient : ℝ))⁻¹ * (harmonic D : ℝ) := by
    intro k hk
    have ⟨hk1, _⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
    rw [← Finset.sum_filter, ← Finset.sum_mul, harmonic_eq_sum_Icc]
    push_cast
    have hmult : (∑ d ∈ (Finset.Icc 1 D).filter (fun d => k ∣ d), (d : ℝ)⁻¹) ≤
        (k : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 D, (m : ℝ)⁻¹ := by
      rw [Finset.mul_sum]
      have hmaps : ∀ d ∈ (Finset.Icc 1 D).filter (fun d => k ∣ d), d / k ∈ Finset.Icc 1 D := by
        intro d hd
        have ⟨hdI, hkd⟩ := Finset.mem_filter.mp hd
        have ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hdI
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd1 hkd) hk1,
          (Nat.div_le_self d k).trans hdD⟩
      have hinj : ∀ d₁ ∈ (Finset.Icc 1 D).filter (fun d => k ∣ d),
          ∀ d₂ ∈ (Finset.Icc 1 D).filter (fun d => k ∣ d),
          d₁ / k = d₂ / k → d₁ = d₂ := by
        intro d₁ hd₁ d₂ hd₂ heq
        have h₁ : k ∣ d₁ := (Finset.mem_filter.mp hd₁).2
        have h₂ : k ∣ d₂ := (Finset.mem_filter.mp hd₂).2
        calc d₁ = k * (d₁ / k) := (Nat.mul_div_cancel' h₁).symm
          _ = k * (d₂ / k) := by rw [heq]
          _ = d₂ := Nat.mul_div_cancel' h₂
      have hval : ∀ d ∈ (Finset.Icc 1 D).filter (fun d => k ∣ d),
          (d : ℝ)⁻¹ = (k : ℝ)⁻¹ * ((d / k : ℕ) : ℝ)⁻¹ := by
        intro d hd
        have hkd : k ∣ d := (Finset.mem_filter.mp hd).2
        have heq : (d : ℝ) = (k : ℝ) * ((d / k : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hkd).symm
        rw [heq, mul_inv]
      calc (∑ d ∈ (Finset.Icc 1 D).filter (fun d => k ∣ d), (d : ℝ)⁻¹)
          = ∑ d ∈ (Finset.Icc 1 D).filter (fun d => k ∣ d), (k : ℝ)⁻¹ * ((d / k : ℕ) : ℝ)⁻¹ :=
            Finset.sum_congr rfl hval
        _ = ∑ m ∈ ((Finset.Icc 1 D).filter (fun d => k ∣ d)).image (fun d => d / k),
              (k : ℝ)⁻¹ * (m : ℝ)⁻¹ :=
            (Finset.sum_image (f := fun m : ℕ => (k : ℝ)⁻¹ * (m : ℝ)⁻¹)
              (g := fun d : ℕ => d / k) (fun d₁ hd₁ d₂ hd₂ heq => hinj d₁ hd₁ d₂ hd₂ heq)).symm
        _ ≤ ∑ m ∈ Finset.Icc 1 D, (k : ℝ)⁻¹ * (m : ℝ)⁻¹ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
              (fun _ _ _ => by positivity)
    have hφnn : (0 : ℝ) ≤ (k.totient : ℝ)⁻¹ := by positivity
    calc (∑ d ∈ (Finset.Icc 1 D).filter (fun d => k ∣ d), (d : ℝ)⁻¹) * (k.totient : ℝ)⁻¹
        ≤ ((k : ℝ)⁻¹ * ∑ m ∈ Finset.Icc 1 D, (m : ℝ)⁻¹) * (k.totient : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hmult hφnn
      _ = ((k : ℝ) * (k.totient : ℝ))⁻¹ * ∑ m ∈ Finset.Icc 1 D, (m : ℝ)⁻¹ := by
          rw [mul_inv]; ring
  calc (∑ k ∈ sqfUpTo D, ∑ d ∈ Finset.Icc 1 D,
        if k ∣ d then (d : ℝ)⁻¹ * (k.totient : ℝ)⁻¹ else 0)
      ≤ ∑ k ∈ sqfUpTo D, ((k : ℝ) * (k.totient : ℝ))⁻¹ * (harmonic D : ℝ) :=
        Finset.sum_le_sum h2
    _ = (∑ k ∈ sqfUpTo D, ((k : ℝ) * (k.totient : ℝ))⁻¹) * (harmonic D : ℝ) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ 3 * (harmonic D : ℝ) := by
        have hHnn : (0 : ℝ) ≤ (harmonic D : ℝ) := by
          rw [harmonic_eq_sum_Icc]; push_cast; positivity
        exact mul_le_mul_of_nonneg_right (sum_inv_mul_totient_sqf_le_three D) hHnn

/- ### 6. Prime pair grouping, sqrt chain, and Chebyshev lower bound -/

private def pairCount (x d : ℕ) : ℕ :=
  (x.primesBelow.filter (fun q => q + d < x ∧ (q + d).Prime)).card

private lemma pair_sum_eq_sum_d (x D : ℕ) :
    let pairs := (x.primesBelow ×ˢ x.primesBelow).filter (fun z => z.2 < z.1)
    (∑ z ∈ pairs.filter (fun z => z.1 - z.2 ≤ D), ((z.1 - z.2 : ℕ) : ℝ)⁻¹) =
      ∑ d ∈ Finset.Icc 1 D, (d : ℝ)⁻¹ * (pairCount x d : ℝ) := by
  intro pairs
  have hmaps : ∀ z ∈ pairs.filter (fun z => z.1 - z.2 ≤ D), z.1 - z.2 ∈ Finset.Icc 1 D := by
    intro z hz
    have ⟨hp, hle⟩ := Finset.mem_filter.mp hz
    have hlt : z.2 < z.1 := (Finset.mem_filter.mp hp).2
    exact Finset.mem_Icc.mpr ⟨by omega, hle⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d hd => ?_
  have ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hd
  have hconst : (∑ z ∈ (pairs.filter (fun z => z.1 - z.2 ≤ D)).filter (fun z => z.1 - z.2 = d),
      ((z.1 - z.2 : ℕ) : ℝ)⁻¹) =
      (((pairs.filter (fun z => z.1 - z.2 ≤ D)).filter (fun z => z.1 - z.2 = d)).card : ℝ) *
        (d : ℝ)⁻¹ := by
    trans (∑ _z ∈ (pairs.filter (fun z => z.1 - z.2 ≤ D)).filter (fun z => z.1 - z.2 = d),
        (d : ℝ)⁻¹)
    · refine Finset.sum_congr rfl fun z hz => ?_
      rw [(Finset.mem_filter.mp hz).2]
    · rw [Finset.sum_const, nsmul_eq_mul]
  rw [hconst, mul_comm]
  congr 1
  norm_cast
  unfold pairCount
  refine Finset.card_bij (fun z _ => z.2) ?_ ?_ ?_
  · intro z hz
    have ⟨h1, heq⟩ := Finset.mem_filter.mp hz
    have ⟨hp, _⟩ := Finset.mem_filter.mp h1
    have ⟨hprod, hlt⟩ := Finset.mem_filter.mp hp
    have ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod
    have ⟨h1lt, h1pr⟩ := Nat.mem_primesBelow.mp hp1
    have hsum : z.2 + d = z.1 := by omega
    exact Finset.mem_filter.mpr ⟨hp2, hsum.symm ▸ h1lt, hsum.symm ▸ h1pr⟩
  · intro z₁ hz₁ z₂ hz₂ h2
    have hlt₁ : z₁.2 < z₁.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz₁).1).1).2
    have hlt₂ : z₂.2 < z₂.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hz₂).1).1).2
    have heq₁ : z₁.1 - z₁.2 = d := (Finset.mem_filter.mp hz₁).2
    have heq₂ : z₂.1 - z₂.2 = d := (Finset.mem_filter.mp hz₂).2
    exact Prod.ext (by omega) h2
  · intro q hq
    have ⟨hqB, hqdx, hqdp⟩ := Finset.mem_filter.mp hq
    refine ⟨(q + d, q), ?_, rfl⟩
    simp only [pairs, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨⟨⟨Nat.mem_primesBelow.mpr ⟨hqdx, hqdp⟩, hqB⟩, by omega⟩, by omega⟩, by omega⟩

private lemma pairCount_le_one_of_odd {x d : ℕ} (hodd : ¬ 2 ∣ d) : pairCount x d ≤ 1 := by
  unfold pairCount
  have hsub : x.primesBelow.filter (fun q => q + d < x ∧ (q + d).Prime) ⊆ {2} := by
    intro q hq
    have ⟨hqB, _, hqdp⟩ := Finset.mem_filter.mp hq
    have hqp : q.Prime := (Nat.mem_primesBelow.mp hqB).2
    rw [Finset.mem_singleton]
    rcases hqp.eq_two_or_odd with rfl | hqodd
    · rfl
    · exfalso
      have hdodd : d % 2 = 1 := by omega
      have h2qd : 2 ∣ q + d := by omega
      have hqd_gt : 2 < q + d := by have := hqp.two_le; omega
      have heq := (hqdp.dvd_iff_eq (by norm_num)).mp h2qd
      omega
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma pairCount_even_le {x d z : ℕ} (h2d : 2 ∣ d) (hd : 0 < d) (hz : 1 ≤ z)
    (hHpos : 0 < (harmonic z.sqrt : ℝ)) :
    (pairCount x d : ℝ) ≤
      (x : ℝ) * ((d : ℝ) / (d.totient : ℝ)) / (harmonic z.sqrt : ℝ) ^ 2 +
        (z : ℝ) + (z : ℝ) ^ 4 := by
  let S := x.primesBelow.filter (fun q => q + d < x ∧ (q + d).Prime)
  have hsplit : S.card = (S.filter (fun q => q ≤ z)).card + (S.filter (fun q => ¬ q ≤ z)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext q
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro q hq1 hq2
      exact (Finset.mem_filter.mp hq2).2 (Finset.mem_filter.mp hq1).2
  have hlow : (S.filter (fun q => q ≤ z)).card ≤ z := by
    have hsub : S.filter (fun q => q ≤ z) ⊆ Finset.Icc 1 z := by
      intro q hq
      have ⟨hqS, hqz⟩ := Finset.mem_filter.mp hq
      have hqp : q.Prime := (Nat.mem_primesBelow.mp (Finset.mem_filter.mp hqS).1).2
      exact Finset.mem_Icc.mpr ⟨hqp.one_le, hqz⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  have hhigh_eq : S.filter (fun q => ¬ q ≤ z) =
      x.primesBelow.filter (fun q => z < q ∧ q + d < x ∧ (q + d).Prime) := by
    ext q
    simp only [S, Finset.mem_filter, not_le]
    tauto
  have hhigh := selberg_sieve_upper (x := x) h2d hz
  have hG_low := selbergG_lower_bound h2d hd hz
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hφpos : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
  have hlhs_pos : 0 < ((d.totient : ℝ) / (d : ℝ)) * (harmonic z.sqrt : ℝ) ^ 2 := by positivity
  have hinv : 1 / selbergG d z ≤
      ((d : ℝ) / (d.totient : ℝ)) / (harmonic z.sqrt : ℝ) ^ 2 := by
    have h1 := one_div_le_one_div_of_le hlhs_pos hG_low
    have h2 : 1 / (((d.totient : ℝ) / (d : ℝ)) * (harmonic z.sqrt : ℝ) ^ 2) =
        ((d : ℝ) / (d.totient : ℝ)) / (harmonic z.sqrt : ℝ) ^ 2 := by
      field_simp [hdpos.ne', hφpos.ne', hHpos.ne']
    rwa [h2] at h1
  have hmain : (x : ℝ) / selbergG d z ≤
      (x : ℝ) * ((d : ℝ) / (d.totient : ℝ)) / (harmonic z.sqrt : ℝ) ^ 2 := by
    rw [div_eq_mul_one_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg x)
  change (S.card : ℝ) ≤ _
  rw [hsplit, hhigh_eq, Nat.cast_add]
  have hlowR : ((S.filter (fun q => q ≤ z)).card : ℝ) ≤ (z : ℝ) := by exact_mod_cast hlow
  linarith

private lemma lt_sqrt4_pow_sixteen (x : ℕ) :
    x < (x.sqrt.sqrt.sqrt.sqrt + 1) ^ 16 := by
  set a := x.sqrt
  set b := a.sqrt
  set c := b.sqrt
  set M := c.sqrt
  have h1 : c + 1 ≤ (M + 1) ^ 2 := by
    have hc : c < (M + 1) * (M + 1) := Nat.lt_succ_sqrt c
    rw [sq]; omega
  have h2 : b + 1 ≤ (M + 1) ^ 4 := by
    have hb : b < (c + 1) * (c + 1) := Nat.lt_succ_sqrt b
    have hsq : (c + 1) * (c + 1) ≤ (M + 1) ^ 4 := by
      calc (c + 1) * (c + 1) ≤ (M + 1) ^ 2 * (M + 1) ^ 2 := Nat.mul_le_mul h1 h1
        _ = (M + 1) ^ 4 := by ring
    omega
  have h3 : a + 1 ≤ (M + 1) ^ 8 := by
    have ha : a < (b + 1) * (b + 1) := Nat.lt_succ_sqrt a
    have hsq : (b + 1) * (b + 1) ≤ (M + 1) ^ 8 := by
      calc (b + 1) * (b + 1) ≤ (M + 1) ^ 4 * (M + 1) ^ 4 := Nat.mul_le_mul h2 h2
        _ = (M + 1) ^ 8 := by ring
    omega
  have hx : x < (a + 1) * (a + 1) := Nat.lt_succ_sqrt x
  have hsq : (a + 1) * (a + 1) ≤ (M + 1) ^ 16 := by
    calc (a + 1) * (a + 1) ≤ (M + 1) ^ 8 * (M + 1) ^ 8 := Nat.mul_le_mul h3 h3
      _ = (M + 1) ^ 16 := by ring
  omega

private lemma sqrt3_pow_four_le_real_sqrt (x : ℕ) :
    ((x.sqrt.sqrt.sqrt : ℕ) : ℝ) ^ 4 ≤ Real.sqrt (x : ℝ) := by
  have h1 : x.sqrt.sqrt.sqrt ^ 2 ≤ x.sqrt.sqrt := by
    rw [sq]; exact Nat.sqrt_le _
  have h2 : x.sqrt.sqrt.sqrt ^ 4 ≤ x.sqrt := by
    calc x.sqrt.sqrt.sqrt ^ 4 = x.sqrt.sqrt.sqrt ^ 2 * x.sqrt.sqrt.sqrt ^ 2 := by ring
      _ ≤ x.sqrt.sqrt * x.sqrt.sqrt := Nat.mul_le_mul h1 h1
      _ ≤ x.sqrt := Nat.sqrt_le _
  have h3 : (x.sqrt.sqrt.sqrt ^ 4) ^ 2 ≤ x := by
    calc (x.sqrt.sqrt.sqrt ^ 4) ^ 2 = x.sqrt.sqrt.sqrt ^ 4 * x.sqrt.sqrt.sqrt ^ 4 := by ring
      _ ≤ x.sqrt * x.sqrt := Nat.mul_le_mul h2 h2
      _ ≤ x := Nat.sqrt_le _
  have h3R : (((x.sqrt.sqrt.sqrt : ℕ) : ℝ) ^ 4) ^ 2 ≤ (x : ℝ) := by exact_mod_cast h3
  calc ((x.sqrt.sqrt.sqrt : ℕ) : ℝ) ^ 4
      = Real.sqrt ((((x.sqrt.sqrt.sqrt : ℕ) : ℝ) ^ 4) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt (x : ℝ) := Real.sqrt_le_sqrt h3R

private lemma log_div_sixteen_le_harmonic_sqrt4 {x : ℕ} (hx : 1 ≤ x) :
    Real.log (x : ℝ) / 16 ≤ (harmonic x.sqrt.sqrt.sqrt.sqrt : ℝ) := by
  have hlt : (x : ℝ) ≤ (((x.sqrt.sqrt.sqrt.sqrt + 1 : ℕ) : ℝ)) ^ 16 := by
    exact_mod_cast (lt_sqrt4_pow_sixteen x).le
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hlog : Real.log (x : ℝ) ≤ 16 * Real.log ((x.sqrt.sqrt.sqrt.sqrt + 1 : ℕ) : ℝ) := by
    calc Real.log (x : ℝ)
        ≤ Real.log ((((x.sqrt.sqrt.sqrt.sqrt + 1 : ℕ) : ℝ)) ^ 16) :=
          Real.log_le_log hxpos hlt
      _ = 16 * Real.log ((x.sqrt.sqrt.sqrt.sqrt + 1 : ℕ) : ℝ) := by
          rw [Real.log_pow]; norm_num
  have hH := log_add_one_le_harmonic x.sqrt.sqrt.sqrt.sqrt
  linarith

private lemma log_sq_le_mul_sqrt {x : ℕ} (hx : 1 ≤ x) :
    (Real.log (x : ℝ)) ^ 2 ≤ 64 * Real.sqrt (Real.sqrt (x : ℝ)) := by
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  set y : ℝ := Real.sqrt (Real.sqrt (Real.sqrt (x : ℝ)))
  have hypos : 0 < y := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hxpos))
  have hlog_y : Real.log y = Real.log (x : ℝ) / 8 := by
    dsimp only [y]
    rw [Real.log_sqrt (by positivity), Real.log_sqrt (by positivity), Real.log_sqrt (by positivity)]
    ring
  have hlog_le : Real.log y ≤ y := by linarith [Real.log_le_sub_one_of_pos hypos]
  have hlogx : Real.log (x : ℝ) ≤ 8 * y := by linarith
  have hlog_nn : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast hx)
  have hysq : y ^ 2 = Real.sqrt (Real.sqrt (x : ℝ)) := Real.sq_sqrt (by positivity)
  calc (Real.log (x : ℝ)) ^ 2 ≤ (8 * y) ^ 2 := pow_le_pow_left₀ hlog_nn hlogx 2
    _ = 64 * y ^ 2 := by ring
    _ = 64 * Real.sqrt (Real.sqrt (x : ℝ)) := by rw [hysq]

private lemma chebyshev_lower_pi' {x : ℕ} (hx : 64 ≤ x) :
    (x : ℝ) / Real.log (x : ℝ) ≤ 4 * (π' x : ℝ) := by
  rw [← Nat.primeCounting_sub_one x]
  have hpi := Chebyshev.pi_ge (x - 1)
  have hx1_pos : (0 : ℝ) < ((x - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < x - 1 by omega)
  have hx1_gt1 : (1 : ℝ) < ((x - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 < x - 1 by omega)
  have hlog_pos : 0 < Real.log ((x - 1 : ℕ) : ℝ) := Real.log_pos hx1_gt1
  have hlog_le : Real.log ((x - 1 : ℕ) : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_le_log hx1_pos (by exact_mod_cast Nat.sub_le x 1)
  have hlogx_pos : 0 < Real.log (x : ℝ) := lt_of_lt_of_le hlog_pos hlog_le
  have hlog2 : (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogx_upper : Real.log (x : ℝ) ≤ (x : ℝ) / 8 + 3 * Real.log 2 := by
    have h8 : (0 : ℝ) < (x : ℝ) / 8 := by
      have : (64 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      linarith
    have hlog8 : Real.log (x : ℝ) = Real.log ((x : ℝ) / 8) + Real.log 8 := by
      rw [← Real.log_mul h8.ne' (by norm_num : (8 : ℝ) ≠ 0)]
      congr 1; ring
    have h8eq : Real.log 8 = 3 * Real.log 2 := by
      have : (8 : ℝ) = 2 ^ 3 := by norm_num
      rw [this, Real.log_pow]; norm_num
    have hsub := Real.log_le_sub_one_of_pos h8
    linarith
  have hx_cast : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hnum_ge : (x : ℝ) / 4 ≤ ((x - 1 : ℕ) : ℝ) * Real.log 2 - Real.log (((x - 1 : ℕ) : ℝ) + 1) := by
    have hsub1 : ((x - 1 : ℕ) : ℝ) + 1 = (x : ℝ) := by rw [hx_cast]; ring
    rw [hsub1, hx_cast]
    have hxR : (64 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have hlog2_le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    nlinarith
  have hstep : (x : ℝ) / (4 * Real.log (x : ℝ)) ≤ (π (x - 1) : ℝ) := by
    calc (x : ℝ) / (4 * Real.log (x : ℝ))
        = ((x : ℝ) / 4) / Real.log (x : ℝ) := by ring
      _ ≤ (((x - 1 : ℕ) : ℝ) * Real.log 2 - Real.log (((x - 1 : ℕ) : ℝ) + 1)) / Real.log (x : ℝ) :=
        div_le_div_of_nonneg_right hnum_ge hlogx_pos.le
      _ ≤ (((x - 1 : ℕ) : ℝ) * Real.log 2 - Real.log (((x - 1 : ℕ) : ℝ) + 1)) /
            Real.log ((x - 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (by linarith [show (0 : ℝ) ≤ (x : ℝ) / 4 by positivity])
          hlog_pos hlog_le
      _ ≤ (π (x - 1) : ℝ) := hpi
  have := mul_le_mul_of_nonneg_left hstep (by norm_num : (0 : ℝ) ≤ 4)
  have hcancel : 4 * ((x : ℝ) / (4 * Real.log (x : ℝ))) = (x : ℝ) / Real.log (x : ℝ) := by
    field_simp [hlogx_pos.ne']
  linarith

end

end OMA.Erdos950H1Aux

/- ### 7. Main theorem -/

open Filter Finset OMA.Erdos950H1Aux
open scoped Nat.Prime

theorem OMA.solution : OMA.R_Erdos950_erdos_950_variants_sum_primes_R2_H2_R2.H1 := by
  intro ε hε
  let δ : ℝ := min (1 / 2) (ε / 10000)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hδ_le : δ ≤ ε / 10000 := min_le_right _ _
  refine ⟨δ, hδ, hδ1, ?_⟩
  have hlog_ev : ∀ᶠ x : ℕ in atTop, 1 / δ ≤ Real.log (x : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  let N0 : ℕ := max 64 (Nat.ceil ((384 / δ) ^ 4))
  filter_upwards [hlog_ev, eventually_ge_atTop N0] with x hlog_ge hxN
  have hx64 : 64 ≤ x := le_trans (le_max_left _ _) hxN
  have hx1 : 1 ≤ x := by omega
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
  have hlog_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  let D := max 1 (min x ⌊(x : ℝ) ^ δ⌋₊)
  let pairs := (x.primesBelow ×ˢ x.primesBelow).filter (fun z => z.2 < z.1)
  show (∑ z ∈ pairs.filter (fun z => z.1 - z.2 ≤ D), ((z.1 - z.2 : ℕ) : ℝ)⁻¹) ≤ ε * (π' x : ℝ)
  rw [pair_sum_eq_sum_d x D]
  set z := x.sqrt.sqrt.sqrt
  set M := z.sqrt
  have hz1 : 1 ≤ z := by
    have h1 : 1 ≤ x.sqrt := Nat.sqrt_pos.mpr hx1
    have h2 : 1 ≤ x.sqrt.sqrt := Nat.sqrt_pos.mpr h1
    exact Nat.sqrt_pos.mpr h2
  have hHM_ge : Real.log (x : ℝ) / 16 ≤ (harmonic M : ℝ) := log_div_sixteen_le_harmonic_sqrt4 hx1
  have hHM_pos : 0 < (harmonic M : ℝ) := by linarith
  -- Pointwise bound on each d in Icc 1 D
  have hterm : ∀ d ∈ Finset.Icc 1 D,
      (d : ℝ)⁻¹ * (pairCount x d : ℝ) ≤
        ((x : ℝ) / (harmonic M : ℝ) ^ 2) * (d.totient : ℝ)⁻¹ +
          (d : ℝ)⁻¹ * (1 + (z : ℝ) + (z : ℝ) ^ 4) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    by_cases h2d : 2 ∣ d
    · have hc := pairCount_even_le (x := x) h2d hd1 hz1 hHM_pos
      have hmul := mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hdpos.le)
      have hcancel : (d : ℝ)⁻¹ * ((x : ℝ) * ((d : ℝ) / (d.totient : ℝ)) / (harmonic M : ℝ) ^ 2) =
          ((x : ℝ) / (harmonic M : ℝ) ^ 2) * (d.totient : ℝ)⁻¹ := by
        field_simp [hdpos.ne']
      have : (d : ℝ)⁻¹ * ((x : ℝ) * ((d : ℝ) / (d.totient : ℝ)) / (harmonic M : ℝ) ^ 2 +
            (z : ℝ) + (z : ℝ) ^ 4) =
          ((x : ℝ) / (harmonic M : ℝ) ^ 2) * (d.totient : ℝ)⁻¹ +
            (d : ℝ)⁻¹ * ((z : ℝ) + (z : ℝ) ^ 4) := by
        rw [mul_add, mul_add, hcancel]; ring
      have h1nn : (0 : ℝ) ≤ (d : ℝ)⁻¹ * 1 := by positivity
      linarith
    · have hc : (pairCount x d : ℝ) ≤ 1 := by exact_mod_cast pairCount_le_one_of_odd h2d
      have hmul := mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hdpos.le)
      have hnonneg1 : 0 ≤ ((x : ℝ) / (harmonic M : ℝ) ^ 2) * (d.totient : ℝ)⁻¹ := by positivity
      have hnonneg2 : 0 ≤ (d : ℝ)⁻¹ * ((z : ℝ) + (z : ℝ) ^ 4) := by positivity
      linarith
  have hsum_bound : (∑ d ∈ Finset.Icc 1 D, (d : ℝ)⁻¹ * (pairCount x d : ℝ)) ≤
      3 * (x : ℝ) * (harmonic D : ℝ) / (harmonic M : ℝ) ^ 2 +
        3 * Real.sqrt (x : ℝ) * (harmonic D : ℝ) := by
    calc (∑ d ∈ Finset.Icc 1 D, (d : ℝ)⁻¹ * (pairCount x d : ℝ))
        ≤ ∑ d ∈ Finset.Icc 1 D,
            (((x : ℝ) / (harmonic M : ℝ) ^ 2) * (d.totient : ℝ)⁻¹ +
              (d : ℝ)⁻¹ * (1 + (z : ℝ) + (z : ℝ) ^ 4)) := Finset.sum_le_sum hterm
      _ = ((x : ℝ) / (harmonic M : ℝ) ^ 2) * (∑ d ∈ Finset.Icc 1 D, (d.totient : ℝ)⁻¹) +
            (∑ d ∈ Finset.Icc 1 D, (d : ℝ)⁻¹) * (1 + (z : ℝ) + (z : ℝ) ^ 4) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ ((x : ℝ) / (harmonic M : ℝ) ^ 2) * (3 * (harmonic D : ℝ)) +
            (harmonic D : ℝ) * (3 * Real.sqrt (x : ℝ)) := by
          have hH_eq : (∑ d ∈ Finset.Icc 1 D, (d : ℝ)⁻¹) = (harmonic D : ℝ) := by
            rw [harmonic_eq_sum_Icc]; push_cast; rfl
          have hHD_nn : (0 : ℝ) ≤ (harmonic D : ℝ) := by
            rw [← hH_eq]; positivity
          have hz_ge1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
          have hz_le : 1 + (z : ℝ) + (z : ℝ) ^ 4 ≤ 3 * Real.sqrt (x : ℝ) := by
            have hz4 : (z : ℝ) ^ 4 ≤ Real.sqrt (x : ℝ) := sqrt3_pow_four_le_real_sqrt x
            have hz_le4 : (z : ℝ) ≤ (z : ℝ) ^ 4 := le_self_pow₀ hz_ge1 (by norm_num)
            have h1_le4 : (1 : ℝ) ≤ (z : ℝ) ^ 4 := one_le_pow₀ hz_ge1
            linarith
          have htot := sum_inv_totient_le_three_harmonic D
          rw [hH_eq]
          gcongr
      _ = 3 * (x : ℝ) * (harmonic D : ℝ) / (harmonic M : ℝ) ^ 2 +
            3 * Real.sqrt (x : ℝ) * (harmonic D : ℝ) := by ring
  -- Upper bound harmonic D <= 2 * delta * log x
  have hD_le : (D : ℝ) ≤ (x : ℝ) ^ δ := by
    have h1 : (1 : ℝ) ≤ (x : ℝ) ^ δ := Real.one_le_rpow (by exact_mod_cast hx1) hδ.le
    have h2 : ((min x ⌊(x : ℝ) ^ δ⌋₊ : ℕ) : ℝ) ≤ (x : ℝ) ^ δ := by
      calc ((min x ⌊(x : ℝ) ^ δ⌋₊ : ℕ) : ℝ)
          ≤ (⌊(x : ℝ) ^ δ⌋₊ : ℝ) := by exact_mod_cast min_le_right x ⌊(x : ℝ) ^ δ⌋₊
        _ ≤ (x : ℝ) ^ δ := Nat.floor_le (by positivity)
    dsimp only [D]
    rw [Nat.cast_max, Nat.cast_one]
    exact max_le h1 h2
  have hD_pos : (0 : ℝ) < (D : ℝ) := by
    exact_mod_cast (show 0 < D by dsimp only [D]; omega)
  have hHD_le : (harmonic D : ℝ) ≤ 2 * δ * Real.log (x : ℝ) := by
    have h1 := harmonic_le_one_add_log D
    have h2 : Real.log (D : ℝ) ≤ δ * Real.log (x : ℝ) := by
      calc Real.log (D : ℝ) ≤ Real.log ((x : ℝ) ^ δ) := Real.log_le_log hD_pos hD_le
        _ = δ * Real.log (x : ℝ) := Real.log_rpow hxpos δ
    have h3 : 1 ≤ δ * Real.log (x : ℝ) := by
      have := (div_le_iff₀ hδ).mp hlog_ge
      linarith
    linarith
  -- Main term bound: <= 1536 * delta * x / log x
  have hHM_sq : (Real.log (x : ℝ)) ^ 2 / 256 ≤ (harmonic M : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hHM_ge 2
    linarith
  have hmain_term : 3 * (x : ℝ) * (harmonic D : ℝ) / (harmonic M : ℝ) ^ 2 ≤
      1536 * δ * ((x : ℝ) / Real.log (x : ℝ)) := by
    have h1 : 3 * (x : ℝ) * (harmonic D : ℝ) / (harmonic M : ℝ) ^ 2 ≤
        3 * (x : ℝ) * (2 * δ * Real.log (x : ℝ)) / ((Real.log (x : ℝ)) ^ 2 / 256) := by
      apply div_le_div₀ (by positivity)
      · exact mul_le_mul_of_nonneg_left hHD_le (by positivity)
      · positivity
      · exact hHM_sq
    have h2 : 3 * (x : ℝ) * (2 * δ * Real.log (x : ℝ)) / ((Real.log (x : ℝ)) ^ 2 / 256) =
        1536 * δ * ((x : ℝ) / Real.log (x : ℝ)) := by
      field_simp [hlog_pos.ne']
      ring
    linarith
  -- Error term bound: 3 * sqrt x * harmonic D <= delta * x / log x
  have herr_term : 3 * Real.sqrt (x : ℝ) * (harmonic D : ℝ) ≤
      δ * ((x : ℝ) / Real.log (x : ℝ)) := by
    have hHD_le' : (harmonic D : ℝ) ≤ 2 * Real.log (x : ℝ) := by
      nlinarith [hHD_le, hδ1]
    have h1 : 3 * Real.sqrt (x : ℝ) * (harmonic D : ℝ) ≤
        6 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) := by
      have := mul_le_mul_of_nonneg_left hHD_le' (by positivity : (0 : ℝ) ≤ 3 * Real.sqrt (x : ℝ))
      linarith
    have hx_big : (384 / δ) ^ 4 ≤ (x : ℝ) := by
      have hceil : (Nat.ceil ((384 / δ) ^ 4) : ℝ) ≤ (x : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) hxN
      exact (Nat.le_ceil _).trans hceil
    have hq_big : 384 / δ ≤ Real.sqrt (Real.sqrt (x : ℝ)) := by
      have hsq1 : (384 / δ) ^ 2 ≤ Real.sqrt (x : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (384 / δ) ^ 2)]
        apply Real.sqrt_le_sqrt
        have : ((384 / δ) ^ 2) ^ 2 = (384 / δ) ^ 4 := by ring
        linarith
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 384 / δ)]
      exact Real.sqrt_le_sqrt hsq1
    have hlogsq : 6 * (Real.log (x : ℝ)) ^ 2 ≤ δ * Real.sqrt (x : ℝ) := by
      have hls := log_sq_le_mul_sqrt hx1
      have hmul : 384 ≤ δ * Real.sqrt (Real.sqrt (x : ℝ)) := by
        have := (div_le_iff₀ hδ).mp hq_big
        linarith
      have hss : Real.sqrt (Real.sqrt (x : ℝ)) * Real.sqrt (Real.sqrt (x : ℝ)) =
          Real.sqrt (x : ℝ) := Real.mul_self_sqrt (by positivity)
      have hmul2 := mul_le_mul_of_nonneg_right hmul
        (by positivity : (0 : ℝ) ≤ Real.sqrt (Real.sqrt (x : ℝ)))
      rw [mul_assoc, hss] at hmul2
      linarith
    have h2 : 6 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) ≤ δ * ((x : ℝ) / Real.log (x : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hlog_pos]
      have hsx : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = (x : ℝ) :=
        Real.mul_self_sqrt hxpos.le
      have hmul := mul_le_mul_of_nonneg_left hlogsq (by positivity : (0 : ℝ) ≤ Real.sqrt (x : ℝ))
      calc 6 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) * Real.log (x : ℝ)
          = Real.sqrt (x : ℝ) * (6 * (Real.log (x : ℝ)) ^ 2) := by ring
        _ ≤ Real.sqrt (x : ℝ) * (δ * Real.sqrt (x : ℝ)) := hmul
        _ = δ * (Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ)) := by ring
        _ = δ * (x : ℝ) := by rw [hsx]
    linarith
  -- Combine with Chebyshev lower bound
  have hcheb : (x : ℝ) / Real.log (x : ℝ) ≤ 4 * (π' x : ℝ) := chebyshev_lower_pi' hx64
  have htot : (∑ d ∈ Finset.Icc 1 D, (d : ℝ)⁻¹ * (pairCount x d : ℝ)) ≤
      1537 * δ * ((x : ℝ) / Real.log (x : ℝ)) := by
    linarith
  have hpi_nn : (0 : ℝ) ≤ (π' x : ℝ) := Nat.cast_nonneg _
  calc (∑ d ∈ Finset.Icc 1 D, (d : ℝ)⁻¹ * (pairCount x d : ℝ))
      ≤ 1537 * δ * ((x : ℝ) / Real.log (x : ℝ)) := htot
    _ ≤ 1537 * δ * (4 * (π' x : ℝ)) :=
      mul_le_mul_of_nonneg_left hcheb (by positivity)
    _ = 6148 * δ * (π' x : ℝ) := by ring
    _ ≤ ε * (π' x : ℝ) := by
      refine mul_le_mul_of_nonneg_right ?_ hpi_nn
      linarith
