import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R1_H1_R1
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.FieldSimp

/-!
Reduction AgohGiuga.agoh_giuga.variants.giuga.R1.H3.R1.H1.R1.H2.R1
of step AgohGiuga.agoh_giuga.variants.giuga.R1.H3.R1.H1.R1.H2.
-/

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R1_H1_R1_H2_R1

open scoped BigOperators

private theorem K_pos_and_even {m : ℕ} (hm : 1 < m) (ho : Odd m) :
    let K := m.primeFactors.lcm (fun r => r - 1)
    0 < K ∧ 2 ∣ K := by
  dsimp only
  set K := m.primeFactors.lcm (fun r => r - 1)
  obtain ⟨r, hr⟩ := Nat.nonempty_primeFactors.mpr hm
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  have hr2 : r ≠ 2 := by
    intro h; subst h
    obtain ⟨k, hk⟩ := ho
    obtain ⟨j, hj⟩ := hrd
    omega
  have hro : Odd r := hrp.odd_of_ne_two hr2
  have h2r : 2 ∣ r - 1 := by
    obtain ⟨k, hk⟩ := hro
    exact ⟨k, by omega⟩
  have h2K : 2 ∣ K := h2r.trans (Finset.dvd_lcm hr)
  have hK0 : K ≠ 0 := by
    intro h
    obtain ⟨s, hs, hs0⟩ := (Finset.lcm_eq_zero_iff (s := m.primeFactors) (f := fun s => s - 1)).mp h
    have hsp := (Nat.prime_of_mem_primeFactors hs).two_le
    omega
  exact ⟨Nat.pos_of_ne_zero hK0, h2K⟩

private theorem prime_pow_dvd_lcm {s : Finset ℕ} {f : ℕ → ℕ} {p k : ℕ} (hp : p.Prime)
    (h : p ^ k ∣ s.lcm f) (hk : 0 < k) : ∃ r ∈ s, p ^ k ∣ f r := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty] at h
    have h1 : p ^ k ≤ 1 := Nat.le_of_dvd Nat.one_pos h
    have h2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow hk.ne' p)
    omega
  | @insert a t ha ih =>
    rw [Finset.lcm_insert] at h
    have hdiv : p ^ k ∣ f a ∨ p ^ k ∣ t.lcm f := by
      by_cases hfa : f a = 0
      · left; simp [hfa]
      · by_cases htl : t.lcm f = 0
        · right; simp [htl]
        · have hv := Nat.Prime.pow_dvd_iff_le_factorization (k := k) hp (Nat.lcm_ne_zero hfa htl)
          have hle := hv.mp h
          rw [Nat.factorization_lcm hfa htl, Finsupp.sup_apply] at hle
          rcases le_sup_iff.mp hle with h1 | h2
          · left; exact (Nat.Prime.pow_dvd_iff_le_factorization (k := k) hp hfa).mpr h1
          · right; exact (Nat.Prime.pow_dvd_iff_le_factorization (k := k) hp htl).mpr h2
    rcases hdiv with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a t, h1⟩
    · obtain ⟨r, hr, hdr⟩ := ih h2
      exact ⟨r, Finset.mem_insert_of_mem hr, hdr⟩

private theorem three_dvd_K_iff {m : ℕ} :
    (3 ∣ m.primeFactors.lcm (fun r => r - 1)) ↔ ∃ r ∈ m.primeFactors, r % 3 = 1 := by
  constructor
  · intro h
    have h' : 3 ^ 1 ∣ m.primeFactors.lcm (fun r => r - 1) := by simpa using h
    obtain ⟨r, hr, hdr⟩ := prime_pow_dvd_lcm Nat.prime_three h' Nat.one_pos
    refine ⟨r, hr, ?_⟩
    have hr2 := (Nat.prime_of_mem_primeFactors hr).two_le
    simp only [pow_one] at hdr
    omega
  · rintro ⟨r, hr, hmod⟩
    have hdr : 3 ∣ r - 1 := by omega
    exact hdr.trans (Finset.dvd_lcm hr)

private theorem four_dvd_K_iff {m : ℕ} :
    (4 ∣ m.primeFactors.lcm (fun r => r - 1)) ↔ ∃ r ∈ m.primeFactors, r % 4 = 1 := by
  constructor
  · intro h
    have h' : 2 ^ 2 ∣ m.primeFactors.lcm (fun r => r - 1) := by norm_num; exact h
    obtain ⟨r, hr, hdr⟩ := prime_pow_dvd_lcm Nat.prime_two h' (by decide)
    refine ⟨r, hr, ?_⟩
    have hr2 := (Nat.prime_of_mem_primeFactors hr).two_le
    norm_num at hdr
    omega
  · rintro ⟨r, hr, hmod⟩
    have hdr : 4 ∣ r - 1 := by omega
    exact hdr.trans (Finset.dvd_lcm hr)

private theorem normality_of_coprime_K {m : ℕ}
    (hmK : m.Coprime (m.primeFactors.lcm (fun r => r - 1))) :
    ∀ r ∈ m.primeFactors, ∀ s ∈ m.primeFactors, ¬ (r ∣ s - 1) := by
  intro r hr s hs hdvd
  have hrm : r ∣ m := Nat.dvd_of_mem_primeFactors hr
  have hrK : r ∣ m.primeFactors.lcm (fun t => t - 1) := hdvd.trans (Finset.dvd_lcm hs)
  have hr1 : r ∣ 1 := hmK.gcd_eq_one ▸ Nat.dvd_gcd hrm hrK
  exact (Nat.prime_of_mem_primeFactors hr).not_dvd_one hr1

private theorem numerator_mul_prime {m p : ℕ} (hm : 0 < m) (hp : p.Prime)
    (hc : m.Coprime p) :
    (∑ r ∈ (m * p).primeFactors, m * p / r) =
      p * (∑ r ∈ m.primeFactors, m / r) + m := by
  have hpNot : p ∉ m.primeFactors := fun h =>
    (hp.coprime_iff_not_dvd.mp hc.symm) (Nat.dvd_of_mem_primeFactors h)
  rw [Nat.primeFactors_mul hm.ne' hp.ne_zero, hp.primeFactors, Finset.union_comm]
  simp only [Finset.singleton_union, Finset.sum_insert hpNot, Nat.mul_div_cancel _ hp.pos,
    Finset.mul_sum]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [mul_comm m p, Nat.mul_div_assoc p (Nat.dvd_of_mem_primeFactors hr)]

private theorem card_even_of_numerator {n : ℕ} (ho : Odd n)
    (hs : ∑ r ∈ n.primeFactors, n / r = n + 1) :
    Even n.primeFactors.card := by
  have hn : n % 2 = 1 := Nat.odd_iff.mp ho
  have hterm (r : ℕ) (hr : r ∈ n.primeFactors) : (↑(n / r) : ZMod 2) = 1 := by
    have hd := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hr)
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
    have hnd : ¬ 2 ∣ n := by omega
    have hrd : ¬ 2 ∣ n / r := fun h => hnd (h.trans hd)
    omega
  have hc := congrArg (fun x : ℕ => (x : ZMod 2)) hs
  push_cast at hc
  have hsum : ∑ r ∈ n.primeFactors, (↑(n / r) : ZMod 2) =
      ∑ _r ∈ n.primeFactors, (1 : ZMod 2) := Finset.sum_congr rfl hterm
  rw [hsum, Finset.sum_const, nsmul_one] at hc
  have hn' : (n : ZMod 2) = 1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
    exact hn
  rw [hn'] at hc
  norm_num at hc
  exact Nat.even_iff.mpr ((ZMod.natCast_eq_zero_iff _ _).mp hc |> Nat.dvd_iff_mod_eq_zero.mp)

private theorem prod_primeFactors_eq_of_squarefree {m : ℕ} (_hm : m ≠ 0) (hf : Squarefree m) :
    ∏ r ∈ m.primeFactors, r = m := by
  exact Nat.prod_primeFactors_of_squarefree hf

private theorem mod_three_prod_all_two {m : ℕ} (hm : m ≠ 0) (hf : Squarefree m)
    (he : Even m.primeFactors.card) (hall : ∀ r ∈ m.primeFactors, r % 3 = 2) :
    m % 3 = 1 := by
  have hprod : ∏ r ∈ m.primeFactors, (r : ZMod 3) = (m : ZMod 3) := by
    rw [← Nat.cast_prod, prod_primeFactors_eq_of_squarefree hm hf]
  have hneg : ∏ r ∈ m.primeFactors, (r : ZMod 3) = ∏ _r ∈ m.primeFactors, (-1 : ZMod 3) := by
    refine Finset.prod_congr rfl fun r hr => ?_
    have h2 : (r : ZMod 3) = (2 : ℕ) := (ZMod.natCast_eq_natCast_iff' r 2 3).mpr (hall r hr)
    rw [h2]; decide
  rw [hneg, Finset.prod_const, he.neg_one_pow] at hprod
  have := (ZMod.natCast_eq_natCast_iff' m 1 3).mp (by simpa using hprod.symm)
  exact this

private theorem mod_four_prod_all_three {m : ℕ} (hm : m ≠ 0) (hf : Squarefree m)
    (he : Even m.primeFactors.card) (hall : ∀ r ∈ m.primeFactors, r % 4 = 3) :
    m % 4 = 1 := by
  have hprod : ∏ r ∈ m.primeFactors, (r : ZMod 4) = (m : ZMod 4) := by
    rw [← Nat.cast_prod, prod_primeFactors_eq_of_squarefree hm hf]
  have hneg : ∏ r ∈ m.primeFactors, (r : ZMod 4) = ∏ _r ∈ m.primeFactors, (-1 : ZMod 4) := by
    refine Finset.prod_congr rfl fun r hr => ?_
    have h3 : (r : ZMod 4) = (3 : ℕ) := (ZMod.natCast_eq_natCast_iff' r 3 4).mpr (hall r hr)
    rw [h3]; decide
  rw [hneg, Finset.prod_const, he.neg_one_pow] at hprod
  have := (ZMod.natCast_eq_natCast_iff' m 1 4).mp (by simpa using hprod.symm)
  exact this

private theorem card_mod_six_of_all_mod_three_two {m : ℕ} (hm : 1 < m) (hf : Squarefree m)
    (hD : (∑ r ∈ m.primeFactors, m / r) < m) (he : Even m.primeFactors.card)
    (hall : ∀ r ∈ m.primeFactors, r % 3 = 2)
    (hg3 : (m - ∑ r ∈ m.primeFactors, m / r) % 3 = 0 ∨
           (m - ∑ r ∈ m.primeFactors, m / r) % 3 = 1) :
    m.primeFactors.card % 6 = 0 ∨ m.primeFactors.card % 6 = 2 := by
  have hm3 : m % 3 = 1 := mod_three_prod_all_two (by omega) hf he hall
  have hterm : ∀ r ∈ m.primeFactors, (m / r) % 3 = 2 := by
    intro r hr
    have hd := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hr)
    have hr3 := hall r hr
    have hmod : (r * (m / r)) % 3 = (r % 3 * ((m / r) % 3)) % 3 := Nat.mul_mod r (m / r) 3
    rw [hd, hm3, hr3] at hmod
    omega
  have hD3 : (∑ r ∈ m.primeFactors, ((m / r : ℕ) : ZMod 3)) = (2 * m.primeFactors.card : ZMod 3) := by
    have h1 : ∀ r ∈ m.primeFactors, ((m / r : ℕ) : ZMod 3) = (2 : ZMod 3) := by
      intro r hr
      exact (ZMod.natCast_eq_natCast_iff' (m / r) 2 3).mpr (hterm r hr)
    calc (∑ r ∈ m.primeFactors, ((m / r : ℕ) : ZMod 3))
        = ∑ _r ∈ m.primeFactors, (2 : ZMod 3) := Finset.sum_congr rfl h1
      _ = m.primeFactors.card • (2 : ZMod 3) := Finset.sum_const _
      _ = (2 * m.primeFactors.card : ZMod 3) := by rw [nsmul_eq_mul, mul_comm]
  have hDmod : (∑ r ∈ m.primeFactors, m / r) % 3 = (2 * m.primeFactors.card) % 3 := by
    have hcast : ((∑ r ∈ m.primeFactors, m / r : ℕ) : ZMod 3) = ((2 * m.primeFactors.card : ℕ) : ZMod 3) := by
      push_cast; exact hD3
    exact (ZMod.natCast_eq_natCast_iff' _ _ 3).mp hcast
  obtain ⟨k, hk⟩ := he
  omega

private theorem terminal_cofactor_bound {a b c g u v : ℕ}
    (ha : 0 < a) (ha2 : 2 ∣ a) (hb2 : 2 ∣ b)
    (hg : 2 ≤ g) (hu : 0 < u) (hv : 0 < v)
    (hleft : g * a = c + u * b) (hright : g * b = c + v * a)
    (heq : g * (a + 1) * (b + 1) + 1 = (g + c) * (a + b + 2)) :
    2 * (g + c) < g ^ 3 := by
  let t := a.gcd b
  have hta : t ∣ a := Nat.gcd_dvd_left _ _
  have htb : t ∣ b := Nat.gcd_dvd_right _ _
  have ht : 0 < t := Nat.gcd_pos_of_pos_left _ ha
  have htc : t ∣ c := by
    have hd : t ∣ c + u * b := hleft ▸ dvd_mul_of_dvd_right hta g
    exact (Nat.dvd_add_left (dvd_mul_of_dvd_right htb u)).mp hd
  have ht2 : 2 ∣ t := Nat.dvd_gcd ha2 hb2
  have htSum : t ^ 2 ∣ (g - 1) + 2 * c := by
    have hprod : t ^ 2 ∣ g * (a * b) := by
      rw [pow_two]
      exact dvd_mul_of_dvd_right (mul_dvd_mul hta htb) g
    have htcs : t ^ 2 ∣ c * (a + b) := by
      rw [pow_two]
      exact mul_dvd_mul htc (Nat.dvd_add hta htb)
    have hEq : g * (a * b) = c * (a + b) + ((g - 1) + 2 * c) := by
      nlinarith only [heq, Nat.sub_add_cancel (show 1 ≤ g by omega)]
    rw [hEq] at hprod
    exact (Nat.dvd_add_right htcs).mp hprod
  have h2tDvd : 2 * t ∣ g - 1 := by
    have htSquare : 2 * t ∣ t ^ 2 := by
      rw [pow_two]
      exact mul_dvd_mul ht2 (dvd_refl _)
    exact (Nat.dvd_add_left (Nat.mul_dvd_mul_left 2 htc)).mp (htSquare.trans htSum)
  have h2t := Nat.le_of_dvd (show 0 < g - 1 by omega) h2tDvd
  have hratio : (g + u) * b = a * (g + v) := by nlinarith only [hleft, hright]
  have hadd : a ∣ (g + u) * t := Nat.dvd_mul_gcd_iff_dvd_mul.mpr ⟨g + v, hratio⟩
  have haLe := Nat.le_of_dvd (Nat.mul_pos (by omega : 0 < g + u) ht) hadd
  have hcore : (g + u) * c < g ^ 2 * a := by
    have huv := Nat.mul_pos (Nat.mul_pos hu hv) ha
    nlinarith only [congrArg (g * ·) hleft, congrArg (u * ·) hright, huv]
  have hc : c < t * g ^ 2 := by
    apply Nat.lt_of_mul_lt_mul_left (a := g + u)
    calc
      (g + u) * c < g ^ 2 * a := hcore
      _ ≤ g ^ 2 * ((g + u) * t) := Nat.mul_le_mul_left _ haLe
      _ = (g + u) * (t * g ^ 2) := by ring
  have h2c : 2 * c < (g - 1) * g ^ 2 := by
    calc
      2 * c < 2 * (t * g ^ 2) := Nat.mul_lt_mul_of_pos_left hc (by decide)
      _ = (2 * t) * g ^ 2 := by ring
      _ ≤ (g - 1) * g ^ 2 := Nat.mul_le_mul_right _ h2t
  have h2g : 2 * g ≤ g ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul_right g hg
  have hBalance := congrArg (· * g ^ 2) (Nat.sub_add_cancel (show 1 ≤ g by omega))
  nlinarith only [h2c, h2g, hBalance]

private theorem cofactor_structure {m g p q : ℕ} (hm : 1 < m) (hg : 13 ≤ g) (hgm : g ≤ m)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hpo : Odd p) (hqo : Odd q)
    (hEq : g * p * q + 1 = m * (p + q))
    (hdvd1 : (q - 1) ∣ g * p - m) (hdvd2 : (p - 1) ∣ g * q - m) :
    m < g * p ∧ g * p < 2 * m ∧ (g * p - m) * (g * q - m) = m ^ 2 - g ∧
      2 * m < g ^ 3 ∧ p < g ^ 2 ∧ q ^ 2 < g * p ^ 2 := by
  have hm0 : 0 < m := by omega
  have hgp_gt : m < g * p := by
    by_contra! h
    have h1 : g * p * q ≤ m * q := Nat.mul_le_mul_right q h
    have h2 : 1 < m * p := by nlinarith [hp.two_le]
    nlinarith only [hEq, h1, h2]
  have hgq_gt : m < g * q := hgp_gt.trans (Nat.mul_lt_mul_of_pos_left hpq (by omega))
  have hgp_lt : g * p < 2 * m := by
    by_contra! h
    have h1 := Nat.mul_le_mul_right q h
    have h2 := Nat.mul_lt_mul_of_pos_left hpq hm0
    nlinarith only [h1, h2, hEq]
  have hprod : (g * p - m) * (g * q - m) = m ^ 2 - g := by
    have h1 : g * p - m + m = g * p := Nat.sub_add_cancel hgp_gt.le
    have h2 : g * q - m + m = g * q := Nat.sub_add_cancel hgq_gt.le
    have h3 : g ≤ m ^ 2 := by nlinarith
    have h4 : m ^ 2 - g + g = m ^ 2 := Nat.sub_add_cancel h3
    nlinarith only [hEq, h1, h2, h4]
  obtain ⟨u, hu⟩ := hdvd1
  obtain ⟨v, hv⟩ := hdvd2
  have hu0 : 0 < u := Nat.pos_of_ne_zero (by intro h; simp [h] at hu; omega)
  have hv0 : 0 < v := Nat.pos_of_ne_zero (by intro h; simp [h] at hv; omega)
  let c := m - g
  have hc : g + c = m := by dsimp [c]; omega
  have hp1 := Nat.sub_add_cancel hp.one_le
  have hq1 := Nat.sub_add_cancel hq.one_le
  have hleft : g * (p - 1) = c + u * (q - 1) := by
    have hsub : g * p - m + m = g * p := Nat.sub_add_cancel hgp_gt.le
    nlinarith only [hsub, hu, hc, congrArg (g * ·) hp1]
  have hright : g * (q - 1) = c + v * (p - 1) := by
    have hsub : g * q - m + m = g * q := Nat.sub_add_cancel hgq_gt.le
    nlinarith only [hsub, hv, hc, congrArg (g * ·) hq1]
  have hcof_eq : g * ((p - 1) + 1) * ((q - 1) + 1) + 1 = (g + c) * ((p - 1) + (q - 1) + 2) := by
    rw [hp1, hq1, hc, show (p - 1) + (q - 1) + 2 = p + q by omega]
    exact hEq
  have hpEven : 2 ∣ p - 1 := by have h := Nat.odd_iff.mp hpo; omega
  have hqEven : 2 ∣ q - 1 := by have h := Nat.odd_iff.mp hqo; omega
  have hmBound : 2 * m < g ^ 3 := hc ▸ terminal_cofactor_bound
    (by have h := hp.two_le; omega) hpEven hqEven
    (by omega) hu0 hv0 hleft hright hcof_eq
  have hpBound : p < g ^ 2 := by
    have hgp' : g * p < g * g ^ 2 := hgp_lt.trans (by nlinarith)
    exact (Nat.mul_lt_mul_left (by omega : 0 < g)).mp hgp'
  have hpoly : u * (q - 1) * (p + q) + 1 = g * p ^ 2 := by
    have hsub : g * p - m + m = g * p := Nat.sub_add_cancel hgp_gt.le
    nlinarith only [hEq, congrArg (· * (p + q)) hsub, congrArg (· * (p + q)) hu]
  have hqq : q ^ 2 ≤ (q - 1) * (p + q) := by
    have hqEq := congrArg (· * q) hq1
    have hqp : q ≤ p * (q - 1) :=
      (show q ≤ 2 * (q - 1) by omega).trans (Nat.mul_le_mul_right _ hp.two_le)
    nlinarith only [hqEq, hqp]
  have hqBound : q ^ 2 < g * p ^ 2 := by
    calc q ^ 2 ≤ (q - 1) * (p + q) := hqq
      _ ≤ u * ((q - 1) * (p + q)) := Nat.le_mul_of_pos_left _ hu0
      _ < g * p ^ 2 := by
        have hpoly' : u * ((q - 1) * (p + q)) + 1 = g * p ^ 2 := by
          simpa only [mul_assoc] using hpoly
        omega
  exact ⟨hgp_gt, hgp_lt, hprod, hmBound, hpBound, hqBound⟩

private theorem sum_toFinset_le_map_sum (f : ℕ → ℕ) :
    ∀ L : List ℕ, ∑ r ∈ L.toFinset, f r ≤ (L.map f).sum
  | [] => by simp
  | a :: t => by
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ t.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      exact (sum_toFinset_le_map_sum f t).trans (Nat.le_add_left _ _)
    · rw [Finset.sum_insert ha]
      exact Nat.add_le_add_left (sum_toFinset_le_map_sum f t) _

private theorem ceil_div_mul_ge {n r : ℕ} (hr : 0 < r) : n ≤ ((n + r - 1) / r) * r := by
  have h := Nat.lt_div_mul_add (a := n + r - 1) hr
  omega

private theorem prime_div_check {r : ℕ} (hr : r.Prime) (ds : List ℕ)
    (hds : ∀ d ∈ ds, 2 ≤ d) :
    ds.all (fun d => r == d || r % d != 0) = true := by
  rw [List.all_eq_true]
  intro d hd
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
  by_cases hrd : r = d
  · left; exact hrd
  · right
    intro hmod
    have hdiv : d ∣ r := Nat.dvd_of_mod_eq_zero hmod
    rcases hr.eq_one_or_self_of_dvd d hdiv with h1 | h2
    · have := hds d hd; omega
    · exact hrd h2.symm

private theorem harmonic_sum_gt_one {m p q : ℕ} (hm : 0 < m)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hord : ∀ r ∈ m.primeFactors, r < p)
    (hnum : ∑ r ∈ (m * p * q).primeFactors, m * p * q / r = m * p * q + 1) :
    (1 : ℚ) < (∑ r ∈ m.primeFactors, (1 : ℚ) / r) + 1 / p + 1 / q := by
  have hpC : m.Coprime p := hp.coprime_iff_not_dvd.mpr (fun hd =>
    (Nat.lt_irrefl p) (hord p ((Nat.mem_primeFactors_of_ne_zero hm.ne').mpr ⟨hp, hd⟩))) |>.symm
  have hqC : m.Coprime q := hq.coprime_iff_not_dvd.mpr (fun hd =>
    (not_lt_of_ge hpq.le) (hord q ((Nat.mem_primeFactors_of_ne_zero hm.ne').mpr ⟨hq, hd⟩))) |>.symm
  have hpqC : p.Coprime q := hq.coprime_iff_not_dvd.mpr
    (fun hd => (not_le_of_gt hpq) (Nat.le_of_dvd hp.pos hd)) |>.symm
  have hpNot : p ∉ m.primeFactors := fun h =>
    (hp.coprime_iff_not_dvd.mp hpC.symm) (Nat.dvd_of_mem_primeFactors h)
  have hqNot : q ∉ m.primeFactors := fun h =>
    (hq.coprime_iff_not_dvd.mp hqC.symm) (Nat.dvd_of_mem_primeFactors h)
  have hpf : (m * p * q).primeFactors = insert q (insert p m.primeFactors) := by
    rw [Nat.primeFactors_mul (Nat.mul_pos hm hp.pos).ne' hq.ne_zero,
      Nat.primeFactors_mul hm.ne' hp.ne_zero, hp.primeFactors, hq.primeFactors]
    ext r
    simp [or_left_comm]
  have hn : 0 < m * p * q := Nat.mul_pos (Nat.mul_pos hm hp.pos) hq.pos
  have hnQ : (0 : ℚ) < (m * p * q : ℕ) := by exact_mod_cast hn
  have hsumQ : (∑ r ∈ (m * p * q).primeFactors, (1 : ℚ) / r) =
      ((m * p * q + 1 : ℕ) : ℚ) / (m * p * q : ℕ) := by
    have hcast : ((∑ r ∈ (m * p * q).primeFactors, m * p * q / r : ℕ) : ℚ) =
        ((m * p * q + 1 : ℕ) : ℚ) := by exact_mod_cast hnum
    rw [← hcast, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).ne_zero
    have hd := Nat.dvd_of_mem_primeFactors hr
    have hmul : ((m * p * q / r : ℕ) : ℚ) * r = (m * p * q : ℕ) := by
      exact_mod_cast Nat.div_mul_cancel hd
    field_simp [hnQ.ne', hr0]
    linarith
  have hgt : (1 : ℚ) < ∑ r ∈ (m * p * q).primeFactors, (1 : ℚ) / r := by
    rw [hsumQ, one_lt_div hnQ]
    push_cast
    linarith
  rw [hpf, Finset.sum_insert (by simp [hqNot, hpq.ne']), Finset.sum_insert hpNot] at hgt
  linarith

private theorem sum_inv_le_of_subset {S : Finset ℕ} {L : List ℕ} {Q T : ℕ}
    (hQ : 0 < Q) (hsub : S ⊆ L.toFinset) (hpos : ∀ r ∈ S, 0 < r)
    (hT : (L.map (fun r => (Q + r - 1) / r)).sum ≤ T) :
    ∑ r ∈ S, (1 : ℚ) / r ≤ (T : ℚ) / Q := by
  have hQ0 : (0 : ℚ) < Q := by exact_mod_cast hQ
  calc ∑ r ∈ S, (1 : ℚ) / r
      ≤ ∑ r ∈ S, (((Q + r - 1) / r : ℕ) : ℚ) / Q := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hr0 : (0 : ℚ) < r := by exact_mod_cast hpos r hr
        rw [div_le_div_iff₀ hr0 hQ0, one_mul]
        exact_mod_cast ceil_div_mul_ge (hpos r hr)
    _ ≤ ∑ r ∈ L.toFinset, (((Q + r - 1) / r : ℕ) : ℚ) / Q := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => by positivity
    _ = ((∑ r ∈ L.toFinset, (Q + r - 1) / r : ℕ) : ℚ) / Q := by
        rw [← Finset.sum_div, Nat.cast_sum]
    _ ≤ (T : ℚ) / Q := by
        refine div_le_div_of_nonneg_right ?_ hQ0.le
        exact_mod_cast (sum_toFinset_le_map_sum (fun r => (Q + r - 1) / r) L).trans hT

private theorem p_gt_100 {m p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hord : ∀ r ∈ m.primeFactors, r < p)
    (hge5 : ∀ r ∈ m.primeFactors, 5 ≤ r) (hp5 : 5 ≤ p)
    (hsum : (1 : ℚ) < (∑ r ∈ m.primeFactors, (1 : ℚ) / r) + 1 / p + 1 / q) :
    100 < p := by
  by_contra! hp100
  let L : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
  let ds : List ℕ := [2, 3, 5, 7]
  have hcov : (List.range 101).all (fun r =>
      if 5 ≤ r && ds.all (fun d => r == d || r % d != 0) then L.any (· == r) else true) = true := by
    decide
  have hT : (L.map (fun r => (100000 + r - 1) / r)).sum ≤ 96957 := by decide
  have hmem : ∀ r : ℕ, r.Prime → 5 ≤ r → r ≤ 100 → r ∈ L := by
    intro r hrp hr5 hr100
    have h1 := List.all_eq_true.mp hcov r (List.mem_range.mpr (by omega))
    have h2 : ds.all (fun d => r == d || r % d != 0) = true :=
      prime_div_check hrp ds (by intro d hd; simp [ds] at hd; omega)
    have h3 : (5 ≤ r && ds.all (fun d => r == d || r % d != 0)) = true := by
      simp [hr5, h2]
    rw [h3] at h1
    simp only [↓reduceIte, List.any_eq_true, beq_iff_eq] at h1
    obtain ⟨x, hx, rfl⟩ := h1
    exact hx
  have hsub : insert p m.primeFactors ⊆ L.toFinset := by
    intro r hr
    rw [List.mem_toFinset]
    rcases Finset.mem_insert.mp hr with rfl | hrm
    · exact hmem r hp hp5 hp100
    · exact hmem r (Nat.prime_of_mem_primeFactors hrm) (hge5 r hrm) (by have := hord r hrm; omega)
  have hpNot : p ∉ m.primeFactors := fun h => (Nat.lt_irrefl p) (hord p h)
  have hpos : ∀ r ∈ insert p m.primeFactors, 0 < r := by
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hrm
    · exact hp.pos
    · exact (Nat.prime_of_mem_primeFactors hrm).pos
  by_cases hq100 : q ≤ 100
  · have hsub2 : insert q (insert p m.primeFactors) ⊆ L.toFinset := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hrest
      · exact List.mem_toFinset.mpr (hmem r hq (by omega) hq100)
      · exact hsub hrest
    have hqNot : q ∉ insert p m.primeFactors := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hpq.ne', fun h => by have := hord q h; omega⟩
    have hpos2 : ∀ r ∈ insert q (insert p m.primeFactors), 0 < r := by
      intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hrest
      · exact hq.pos
      · exact hpos r hrest
    have hle := sum_inv_le_of_subset (Q := 100000) (T := 96957) (by decide) hsub2 hpos2 hT
    rw [Finset.sum_insert hqNot, Finset.sum_insert hpNot] at hle
    norm_num at hle
    simp only [one_div] at hsum
    linarith
  · have hle := sum_inv_le_of_subset (Q := 100000) (T := 96957) (by decide) hsub hpos hT
    rw [Finset.sum_insert hpNot] at hle
    have hq101 : (1 : ℚ) / q ≤ 1 / 101 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      exact_mod_cast (show 101 ≤ q by omega)
    norm_num at hle
    simp only [one_div] at hsum hq101
    linarith

private theorem p_gt_and_card_ge_of_cutoff {m p q B T1 T2 : ℕ}
    {L : List ℕ}
    (hp : p.Prime) (hp100 : 100 < p) (hpq : p < q)
    (hord : ∀ r ∈ m.primeFactors, r < p)
    (hsum : (1 : ℚ) < (∑ r ∈ m.primeFactors, (1 : ℚ) / r) + 1 / p + 1 / q)
    (hcov : ∀ r ∈ m.primeFactors, r ≤ B → r ∈ L)
    (hT1 : (L.map (fun r => (100000 + r - 1) / r)).sum ≤ T1)
    (hT1_ok : 101 * T1 + 200000 ≤ 10100000)
    (hT2 : (L.map (fun r => (100000 * (B + 1 - r) + r - 1) / r)).sum ≤ T2) :
    B < p ∧ 100000 * (B + 1) < 100000 * (m.primeFactors.card + 2) + T2 := by
  have hpB : B < p := by
    by_contra! hle
    have hsub : m.primeFactors ⊆ L.toFinset := by
      intro r hr
      exact List.mem_toFinset.mpr (hcov r hr (by have := hord r hr; omega))
    have hpos : ∀ r ∈ m.primeFactors, 0 < r := fun r hr => (Nat.prime_of_mem_primeFactors hr).pos
    have hs := sum_inv_le_of_subset (Q := 100000) (T := T1) (by decide) hsub hpos hT1
    have hp101 : (1 : ℚ) / p ≤ 1 / 101 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      exact_mod_cast (show 101 ≤ p by omega)
    have hq101 : (1 : ℚ) / q ≤ 1 / 101 := by
      refine one_div_le_one_div_of_le (by norm_num) ?_
      exact_mod_cast (show 101 ≤ q by omega)
    have hT1Q : (T1 : ℚ) / 100000 + 2 / 101 ≤ 1 := by
      have h1 : (101 * T1 + 200000 : ℚ) ≤ 10100000 := by exact_mod_cast hT1_ok
      linarith
    linarith
  refine ⟨hpB, ?_⟩
  set S1 := m.primeFactors.filter (· ≤ B)
  set S2 := m.primeFactors.filter (fun r => ¬ r ≤ B)
  have hB1 : (0 : ℚ) < (B + 1 : ℕ) := by positivity
  have hmul : ((B + 1 : ℕ) : ℚ) <
      (∑ r ∈ m.primeFactors, ((B + 1 : ℕ) : ℚ) / r) +
        ((B + 1 : ℕ) : ℚ) / p + ((B + 1 : ℕ) : ℚ) / q := by
    have h1 := mul_lt_mul_of_pos_left hsum hB1
    simp only [mul_one, mul_add, Finset.mul_sum, mul_one_div] at h1
    exact h1
  have hp_le : ((B + 1 : ℕ) : ℚ) / p ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hp.pos)]
    exact_mod_cast (show B + 1 ≤ p by omega)
  have hq_le : ((B + 1 : ℕ) : ℚ) / q ≤ 1 := by
    rw [div_le_one (by exact_mod_cast (show 0 < q by omega))]
    exact_mod_cast (show B + 1 ≤ q by omega)
  have hsplit : ∑ r ∈ m.primeFactors, ((B + 1 : ℕ) : ℚ) / r =
      (∑ r ∈ S1, ((B + 1 : ℕ) : ℚ) / r) + ∑ r ∈ S2, ((B + 1 : ℕ) : ℚ) / r :=
    (Finset.sum_filter_add_sum_filter_not m.primeFactors (· ≤ B) _).symm
  have hS2 : ∑ r ∈ S2, ((B + 1 : ℕ) : ℚ) / r ≤ S2.card := by
    calc ∑ r ∈ S2, ((B + 1 : ℕ) : ℚ) / r
        ≤ ∑ _r ∈ S2, (1 : ℚ) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr' := (Finset.mem_filter.mp hr)
          have hrpos : 0 < r := (Nat.prime_of_mem_primeFactors hr'.1).pos
          rw [div_le_one (by exact_mod_cast hrpos)]
          exact_mod_cast (show B + 1 ≤ r by omega)
      _ = S2.card := by simp
  have hS1_sub : S1 ⊆ L.toFinset := by
    intro r hr
    have hr' := Finset.mem_filter.mp hr
    exact List.mem_toFinset.mpr (hcov r hr'.1 hr'.2)
  have hS1 : ∑ r ∈ S1, ((B + 1 : ℕ) : ℚ) / r ≤ S1.card + (T2 : ℚ) / 100000 := by
    have hrew : ∑ r ∈ S1, ((B + 1 : ℕ) : ℚ) / r =
        (S1.card : ℚ) + ∑ r ∈ S1, ((B + 1 - r : ℕ) : ℚ) / r := by
      have : ∀ r ∈ S1, ((B + 1 : ℕ) : ℚ) / r = 1 + ((B + 1 - r : ℕ) : ℚ) / r := by
        intro r hr
        have hr' := Finset.mem_filter.mp hr
        have hrpos : (0 : ℚ) < r := by exact_mod_cast (Nat.prime_of_mem_primeFactors hr'.1).pos
        have hsub : ((B + 1 - r : ℕ) : ℚ) = ((B + 1 : ℕ) : ℚ) - r := by
          rw [Nat.cast_sub (by omega)]
        rw [hsub]
        field_simp [hrpos.ne']
        ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib]
      simp
    rw [hrew]
    have htail : ∑ r ∈ S1, ((B + 1 - r : ℕ) : ℚ) / r ≤ (T2 : ℚ) / 100000 := by
      calc ∑ r ∈ S1, ((B + 1 - r : ℕ) : ℚ) / r
          ≤ ∑ r ∈ S1, (((100000 * (B + 1 - r) + r - 1) / r : ℕ) : ℚ) / 100000 := by
            refine Finset.sum_le_sum fun r hr => ?_
            have hr' := Finset.mem_filter.mp hr
            have hrpos : 0 < r := (Nat.prime_of_mem_primeFactors hr'.1).pos
            rw [div_le_div_iff₀ (by exact_mod_cast hrpos) (by norm_num : (0 : ℚ) < 100000)]
            have hc := ceil_div_mul_ge (n := 100000 * (B + 1 - r)) hrpos
            have hcQ : (100000 : ℚ) * ((B + 1 - r : ℕ) : ℚ) ≤
                (((100000 * (B + 1 - r) + r - 1) / r : ℕ) : ℚ) * r := by exact_mod_cast hc
            linarith
        _ ≤ ∑ r ∈ L.toFinset, (((100000 * (B + 1 - r) + r - 1) / r : ℕ) : ℚ) / 100000 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hS1_sub fun r _ _ => by positivity
        _ = ((∑ r ∈ L.toFinset, (100000 * (B + 1 - r) + r - 1) / r : ℕ) : ℚ) / 100000 := by
            rw [← Finset.sum_div, Nat.cast_sum]
        _ ≤ (T2 : ℚ) / 100000 := by
            refine div_le_div_of_nonneg_right ?_ (by norm_num)
            exact_mod_cast (sum_toFinset_le_map_sum
              (fun r => (100000 * (B + 1 - r) + r - 1) / r) L).trans hT2
    linarith
  have hcard : S1.card + S2.card = m.primeFactors.card :=
    Finset.card_filter_add_card_filter_not (s := m.primeFactors) (p := (· ≤ B))
  have hcardQ : (S1.card : ℚ) + S2.card = m.primeFactors.card := by exact_mod_cast hcard
  have hfinalQ : ((B + 1 : ℕ) : ℚ) < (m.primeFactors.card : ℚ) + 2 + (T2 : ℚ) / 100000 := by
    linarith
  have hfinalQ2 : (100000 * (B + 1) : ℚ) < (100000 * (m.primeFactors.card + 2) + T2 : ℚ) := by
    push_cast at hfinalQ ⊢
    linarith
  exact_mod_cast hfinalQ2

private theorem universal_omega_ge_62 {m p q : ℕ}
    (hp : p.Prime) (hp100 : 100 < p) (hpq : p < q)
    (hord : ∀ r ∈ m.primeFactors, r < p)
    (hge5 : ∀ r ∈ m.primeFactors, 5 ≤ r)
    (hnorm : ∀ r ∈ m.primeFactors, ∀ s ∈ m.primeFactors, ¬ (r ∣ s - 1))
    (hsum : (1 : ℚ) < (∑ r ∈ m.primeFactors, (1 : ℚ) / r) + 1 / p + 1 / q) :
    250 < p ∧ 62 ≤ m.primeFactors.card := by
  by_cases h5 : 5 ∈ m.primeFactors
  · let L : List ℕ := [5, 7, 13, 17, 19, 23, 29, 37, 43, 47, 53, 59, 67, 73, 79, 83, 89, 97, 103, 107, 109, 113, 127, 137, 139, 149, 157, 163, 167, 173, 179, 193, 197, 199, 223, 227, 229, 233, 239, 257, 263, 269, 277, 283, 293, 307, 313, 317, 337, 347, 349]
    let ds : List ℕ := [2, 3, 5, 7, 11, 13, 17]
    have hcovB : (List.range 8).all (fun a => (List.range 50).all (fun b =>
        let r := 50 * a + b
        if r ≤ 350 && 5 ≤ r && r % 5 != 1 && ds.all (fun d => r == d || r % d != 0)
        then L.any (· == r) else true)) = true := by decide
    have hT1 : (L.map (fun r => (100000 + r - 1) / r)).sum ≤ 96500 := by decide
    have hT2 : (L.map (fun r => (100000 * (350 + 1 - r) + r - 1) / r)).sum ≤ 28763414 := by decide
    have hcov : ∀ r ∈ m.primeFactors, r ≤ 350 → r ∈ L := by
      intro r hr hr350
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hr5 := hge5 r hr
      have hr5mod : r % 5 ≠ 1 := by
        intro h1
        exact hnorm 5 h5 r hr (by omega)
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcovB (r / 50) (List.mem_range.mpr (by omega)))
        (r % 50) (List.mem_range.mpr (by omega))
      have hr_eq : 50 * (r / 50) + r % 50 = r := Nat.div_add_mod r 50
      dsimp only at h1
      rw [hr_eq] at h1
      have h2 : ds.all (fun d => r == d || r % d != 0) = true :=
        prime_div_check hrp ds (by intro d hd; simp [ds] at hd; omega)
      have h3 : (r ≤ 350 && 5 ≤ r && r % 5 != 1 && ds.all (fun d => r == d || r % d != 0)) = true := by
        simp [hr350, hr5, hr5mod, h2]
      rw [h3] at h1
      simp only [↓reduceIte, List.any_eq_true, beq_iff_eq] at h1
      obtain ⟨x, hx, rfl⟩ := h1
      exact hx
    obtain ⟨hp350, hcard⟩ := p_gt_and_card_ge_of_cutoff (B := 350) (T1 := 96500) (T2 := 28763414)
      hp hp100 hpq hord hsum hcov hT1 (by decide) hT2
    exact ⟨by omega, by omega⟩
  · let L : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241]
    let ds : List ℕ := [2, 3, 5, 7, 11, 13]
    have hcovB : (List.range 6).all (fun a => (List.range 50).all (fun b =>
        let r := 50 * a + b
        if r ≤ 250 && 7 ≤ r && ds.all (fun d => r == d || r % d != 0)
        then L.any (· == r) else true)) = true := by decide
    have hT1 : (L.map (fun r => (100000 + r - 1) / r)).sum ≤ 94654 := by decide
    have hT2 : (L.map (fun r => (100000 * (250 + 1 - r) + r - 1) / r)).sum ≤ 18752702 := by decide
    have hcov : ∀ r ∈ m.primeFactors, r ≤ 250 → r ∈ L := by
      intro r hr hr250
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hr5 := hge5 r hr
      have hrne5 : r ≠ 5 := fun h => h5 (h ▸ hr)
      have hr7 : 7 ≤ r := by
        by_contra! hlt
        interval_cases r
        · exact absurd rfl hrne5
        · exact absurd hrp (by decide)
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcovB (r / 50) (List.mem_range.mpr (by omega)))
        (r % 50) (List.mem_range.mpr (by omega))
      have hr_eq : 50 * (r / 50) + r % 50 = r := Nat.div_add_mod r 50
      dsimp only at h1
      rw [hr_eq] at h1
      have h2 : ds.all (fun d => r == d || r % d != 0) = true :=
        prime_div_check hrp ds (by intro d hd; simp [ds] at hd; omega)
      have h3 : (r ≤ 250 && 7 ≤ r && ds.all (fun d => r == d || r % d != 0)) = true := by
        simp [hr250, hr7, h2]
      rw [h3] at h1
      simp only [↓reduceIte, List.any_eq_true, beq_iff_eq] at h1
      obtain ⟨x, hx, rfl⟩ := h1
      exact hx
    obtain ⟨hp250, hcard⟩ := p_gt_and_card_ge_of_cutoff (B := 250) (T1 := 94654) (T2 := 18752702)
      hp hp100 hpq hord hsum hcov hT1 (by decide) hT2
    exact ⟨hp250, by omega⟩

private theorem omega_ge_334_of_mod3eq2 {m p q : ℕ}
    (hp : p.Prime) (hp100 : 100 < p) (hpq : p < q)
    (he : Even m.primeFactors.card)
    (hord : ∀ r ∈ m.primeFactors, r < p)
    (hge5 : ∀ r ∈ m.primeFactors, 5 ≤ r)
    (hall : ∀ r ∈ m.primeFactors, r % 3 = 2)
    (hsum : (1 : ℚ) < (∑ r ∈ m.primeFactors, (1 : ℚ) / r) + 1 / p + 1 / q) :
    1000 < p ∧ 334 ≤ m.primeFactors.card := by
  let L : List ℕ := [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359, 383, 389, 401, 419, 431, 443, 449, 461, 467, 479, 491, 503, 509, 521, 557, 563, 569, 587, 593, 599, 617, 641, 647, 653, 659, 677, 683, 701, 719, 743, 761, 773, 797, 809, 821, 827, 839, 857, 863, 881, 887, 911, 929, 941, 947, 953, 971, 977, 983]
  let ds : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
  have hcovB : (List.range 21).all (fun a => (List.range 50).all (fun b =>
      let r := 50 * a + b
      if r ≤ 1000 && 5 ≤ r && r % 3 == 2 && ds.all (fun d => r == d || r % d != 0)
      then L.any (· == r) else true)) = true := by decide
  have hT1 : (L.map (fun r => (100000 + r - 1) / r)).sum ≤ 75263 := by decide
  have hT2 : (L.map (fun r => (100000 * (1000 + 1 - r) + r - 1) / r)).sum ≤ 66698455 := by decide
  have hcov : ∀ r ∈ m.primeFactors, r ≤ 1000 → r ∈ L := by
    intro r hr hr1000
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hr5 := hge5 r hr
    have hr3 := hall r hr
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcovB (r / 50) (List.mem_range.mpr (by omega)))
      (r % 50) (List.mem_range.mpr (by omega))
    have hr_eq : 50 * (r / 50) + r % 50 = r := Nat.div_add_mod r 50
    dsimp only at h1
    rw [hr_eq] at h1
    have h2 : ds.all (fun d => r == d || r % d != 0) = true :=
      prime_div_check hrp ds (by intro d hd; simp [ds] at hd; omega)
    have h3 : (r ≤ 1000 && 5 ≤ r && r % 3 == 2 && ds.all (fun d => r == d || r % d != 0)) = true := by
      simp [hr1000, hr5, hr3, h2]
    rw [h3] at h1
    simp only [↓reduceIte, List.any_eq_true, beq_iff_eq] at h1
    obtain ⟨x, hx, rfl⟩ := h1
    exact hx
  obtain ⟨hp1000, hcard⟩ := p_gt_and_card_ge_of_cutoff (B := 1000) (T1 := 75263) (T2 := 66698455)
    hp hp100 hpq hord hsum hcov hT1 (by decide) hT2
  obtain ⟨k, hk⟩ := he
  exact ⟨hp1000, by omega⟩

private theorem omega_ge_404_of_mod4eq3 {m p q : ℕ}
    (hp : p.Prime) (hp100 : 100 < p) (hpq : p < q)
    (he : Even m.primeFactors.card)
    (hord : ∀ r ∈ m.primeFactors, r < p)
    (hge5 : ∀ r ∈ m.primeFactors, 5 ≤ r)
    (hall : ∀ r ∈ m.primeFactors, r % 4 = 3)
    (hsum : (1 : ℚ) < (∑ r ∈ m.primeFactors, (1 : ℚ) / r) + 1 / p + 1 / q) :
    1000 < p ∧ 404 ≤ m.primeFactors.card := by
  let L : List ℕ := [7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107, 127, 131, 139, 151, 163, 167, 179, 191, 199, 211, 223, 227, 239, 251, 263, 271, 283, 307, 311, 331, 347, 359, 367, 379, 383, 419, 431, 439, 443, 463, 467, 479, 487, 491, 499, 503, 523, 547, 563, 571, 587, 599, 607, 619, 631, 643, 647, 659, 683, 691, 719, 727, 739, 743, 751, 787, 811, 823, 827, 839, 859, 863, 883, 887, 907, 911, 919, 947, 967, 971, 983, 991]
  let ds : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
  have hcovB : (List.range 21).all (fun a => (List.range 50).all (fun b =>
      let r := 50 * a + b
      if r ≤ 1000 && 7 ≤ r && r % 4 == 3 && ds.all (fun d => r == d || r % d != 0)
      then L.any (· == r) else true)) = true := by decide
  have hT1 : (L.map (fun r => (100000 + r - 1) / r)).sum ≤ 68270 := by decide
  have hT2 : (L.map (fun r => (100000 * (1000 + 1 - r) + r - 1) / r)).sum ≤ 59698787 := by decide
  have hcov : ∀ r ∈ m.primeFactors, r ≤ 1000 → r ∈ L := by
    intro r hr hr1000
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hr5 := hge5 r hr
    have hr4 := hall r hr
    have hr7 : 7 ≤ r := by omega
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcovB (r / 50) (List.mem_range.mpr (by omega)))
      (r % 50) (List.mem_range.mpr (by omega))
    have hr_eq : 50 * (r / 50) + r % 50 = r := Nat.div_add_mod r 50
    dsimp only at h1
    rw [hr_eq] at h1
    have h2 : ds.all (fun d => r == d || r % d != 0) = true :=
      prime_div_check hrp ds (by intro d hd; simp [ds] at hd; omega)
    have h3 : (r ≤ 1000 && 7 ≤ r && r % 4 == 3 && ds.all (fun d => r == d || r % d != 0)) = true := by
      simp [hr1000, hr7, hr4, h2]
    rw [h3] at h1
    simp only [↓reduceIte, List.any_eq_true, beq_iff_eq] at h1
    obtain ⟨x, hx, rfl⟩ := h1
    exact hx
  obtain ⟨hp1000, hcard⟩ := p_gt_and_card_ge_of_cutoff (B := 1000) (T1 := 68270) (T2 := 59698787)
    hp hp100 hpq hord hsum hcov hT1 (by decide) hT2
  obtain ⟨k, hk⟩ := he
  exact ⟨hp1000, by omega⟩

private theorem omega_ge_1434_of_mod12eq11 {m p q : ℕ}
    (hp : p.Prime) (hp100 : 100 < p) (hpq : p < q)
    (he : Even m.primeFactors.card)
    (hord : ∀ r ∈ m.primeFactors, r < p)
    (hge5 : ∀ r ∈ m.primeFactors, 5 ≤ r)
    (hall : ∀ r ∈ m.primeFactors, r % 12 = 11)
    (hsum : (1 : ℚ) < (∑ r ∈ m.primeFactors, (1 : ℚ) / r) + 1 / p + 1 / q) :
    2000 < p ∧ 1434 ≤ m.primeFactors.card := by
  let L : List ℕ := [11, 23, 47, 59, 71, 83, 107, 131, 167, 179, 191, 227, 239, 251, 263, 311, 347, 359, 383, 419, 431, 443, 467, 479, 491, 503, 563, 587, 599, 647, 659, 683, 719, 743, 827, 839, 863, 887, 911, 947, 971, 983, 1019, 1031, 1091, 1103, 1151, 1163, 1187, 1223, 1259, 1283, 1307, 1319, 1367, 1427, 1439, 1451, 1487, 1499, 1511, 1523, 1559, 1571, 1583, 1607, 1619, 1667, 1787, 1811, 1823, 1847, 1871, 1907, 1931, 1979]
  let ds : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
  have hcovB : (List.range 41).all (fun a => (List.range 50).all (fun b =>
      let r := 50 * a + b
      if r ≤ 2000 && 11 ≤ r && r % 12 == 11 && ds.all (fun d => r == d || r % d != 0)
      then L.any (· == r) else true)) = true := by decide
  have hT1 : (L.map (fun r => (100000 + r - 1) / r)).sum ≤ 32102 := by decide
  have hT2 : (L.map (fun r => (100000 * (2000 + 1 - r) + r - 1) / r)).sum ≤ 56570485 := by decide
  have hcov : ∀ r ∈ m.primeFactors, r ≤ 2000 → r ∈ L := by
    intro r hr hr2000
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hr5 := hge5 r hr
    have hr12 := hall r hr
    have hr11 : 11 ≤ r := by omega
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hcovB (r / 50) (List.mem_range.mpr (by omega)))
      (r % 50) (List.mem_range.mpr (by omega))
    have hr_eq : 50 * (r / 50) + r % 50 = r := Nat.div_add_mod r 50
    dsimp only at h1
    rw [hr_eq] at h1
    have h2 : ds.all (fun d => r == d || r % d != 0) = true :=
      prime_div_check hrp ds (by intro d hd; simp [ds] at hd; omega)
    have h3 : (r ≤ 2000 && 11 ≤ r && r % 12 == 11 && ds.all (fun d => r == d || r % d != 0)) = true := by
      simp [hr2000, hr11, hr12, h2]
    rw [h3] at h1
    simp only [↓reduceIte, List.any_eq_true, beq_iff_eq] at h1
    obtain ⟨x, hx, rfl⟩ := h1
    exact hx
  obtain ⟨hp2000, hcard⟩ := p_gt_and_card_ge_of_cutoff (B := 2000) (T1 := 32102) (T2 := 56570485)
    hp hp100 hpq hord hsum hcov hT1 (by decide) hT2
  obtain ⟨k, hk⟩ := he
  exact ⟨hp2000, by omega⟩

private theorem modeq_to_dvd {m g K x : ℕ} (hm : 1 < m) (hx1 : 1 ≤ m * x)
    (h1 : Nat.ModEq m (g * x) (m - 1)) (h2 : Nat.ModEq K (m * x) 1) :
    m ∣ g * x + 1 ∧ K ∣ m * x - 1 := by
  have hd1 : m ∣ g * x + 1 := by
    have h := h1.add_right 1
    rw [Nat.sub_add_cancel (by omega)] at h
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h)
  have hd2 : K ∣ m * x - 1 := by
    have h := Nat.ModEq.symm h2
    exact (Nat.modEq_iff_dvd' hx1).mp h
  exact ⟨hd1, hd2⟩

private theorem card_le_half_K_divisors {m : ℕ} (hm : 1 < m) (ho : Odd m) :
    let K := m.primeFactors.lcm (fun r => r - 1)
    m.primeFactors.card ≤ (K / 2).divisors.card := by
  dsimp only
  set K := m.primeFactors.lcm (fun r => r - 1)
  obtain ⟨hK0, h2K⟩ := K_pos_and_even hm ho
  have hK2pos : 0 < K / 2 := by
    obtain ⟨t, ht⟩ := h2K
    omega
  refine Finset.card_le_card_of_injOn (fun r => (r - 1) / 2) ?_ ?_
  · intro r hr
    rw [Finset.mem_coe, Nat.mem_divisors]
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := Nat.dvd_of_mem_primeFactors hr
    have hr2 : r ≠ 2 := by
      intro h; subst h
      obtain ⟨k, hk⟩ := ho
      obtain ⟨j, hj⟩ := hrd
      omega
    have hro := hrp.odd_of_ne_two hr2
    have hrK : r - 1 ∣ K := Finset.dvd_lcm hr
    have hdvd : (r - 1) / 2 ∣ K / 2 := by
      obtain ⟨u, hu⟩ := hrK
      refine ⟨u, ?_⟩
      obtain ⟨k, hk⟩ := hro
      obtain ⟨t, ht⟩ := h2K
      have h1 : (r - 1) / 2 = k := by omega
      have h2 : K / 2 = t := by omega
      rw [h1, h2]
      have h3 : r - 1 = 2 * k := by omega
      nlinarith only [hu, h3, ht]
    exact ⟨hdvd, hK2pos.ne'⟩
  · intro r1 hr1 r2 hr2 heq
    rw [Finset.mem_coe] at hr1 hr2
    dsimp only at heq
    have h1o : Odd r1 := (Nat.prime_of_mem_primeFactors hr1).odd_of_ne_two (by
      intro h; subst h; obtain ⟨k, hk⟩ := ho; obtain ⟨j, hj⟩ := Nat.dvd_of_mem_primeFactors hr1; omega)
    have h2o : Odd r2 := (Nat.prime_of_mem_primeFactors hr2).odd_of_ne_two (by
      intro h; subst h; obtain ⟨k, hk⟩ := ho; obtain ⟨j, hj⟩ := Nat.dvd_of_mem_primeFactors hr2; omega)
    obtain ⟨k1, hk1⟩ := h1o
    obtain ⟨k2, hk2⟩ := h2o
    omega

/-- Branch 12 ∣ K (4 ∣ K and 3 ∣ K) with cofactor, normality, and omega(m) >= 62 bounds. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m → Squarefree m →
    let D := ∑ r ∈ m.primeFactors, m / r
    D < m →
    let g := m - D
    13 ≤ g → g.Coprime m →
    let K := m.primeFactors.lcm (fun r => r - 1)
    m.Coprime K → g * K < 2 * m →
    ∀ x p q : ℕ,
      0 < x → g * x < 2 * m ^ 2 →
      Nat.ModEq m (g * x) (m - 1) → Nat.ModEq K (m * x) 1 →
      p * q = x → p + q = (g * x + 1) / m →
      p.Prime → q.Prime → p < q → q < m →
      (∀ r ∈ m.primeFactors, r < p) →
      (q - 1) ∣ g * p - m → (p - 1) ∣ g * q - m →
      (m * x) % 12 = 1 → (g + (p - 1) * (q - 1)) % 24 = 1 → 4 * (m * x) ^ 2 < g ^ 15 →
      (∃ y : ZMod K, y ^ 2 = ((g : ZMod K) + m) ^ 2 - 4 * (m : ZMod K) ^ 3) →
      g * x + 1 = m * (p + q) → K ∣ m * x - 1 →
      m < g * p → g * p < 2 * m → (g * p - m) * (g * q - m) = m ^ 2 - g →
      2 * m < g ^ 3 → p < g ^ 2 → q ^ 2 < g * p ^ 2 →
      K < g ^ 2 → m.primeFactors.card ≤ (K / 2).divisors.card →
      (∀ r ∈ m.primeFactors, r ≤ K + 1) →
      Even m.primeFactors.card → (g % 12 = 1 ∨ g % 12 = 9) →
      (∀ r ∈ m.primeFactors, 5 ≤ r ∧ (r % 6 = 1 ∨ r % 6 = 5)) →
      (∀ r ∈ m.primeFactors, ∀ s ∈ m.primeFactors, ¬ (r ∣ s - 1)) →
      12 ∣ K → 62 ≤ m.primeFactors.card → 250 < p →
      (∃ r ∈ m.primeFactors, r % 4 = 1) → (∃ s ∈ m.primeFactors, s % 3 = 1) →
      False

/-- Branch 4 ∣ K and ¬ 3 ∣ K with all r ≡ 2 (mod 3) and omega(m) >= 334. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m → Squarefree m →
    let D := ∑ r ∈ m.primeFactors, m / r
    D < m →
    let g := m - D
    13 ≤ g → g.Coprime m →
    let K := m.primeFactors.lcm (fun r => r - 1)
    m.Coprime K → g * K < 2 * m →
    ∀ x p q : ℕ,
      0 < x → g * x < 2 * m ^ 2 →
      Nat.ModEq m (g * x) (m - 1) → Nat.ModEq K (m * x) 1 →
      p * q = x → p + q = (g * x + 1) / m →
      p.Prime → q.Prime → p < q → q < m →
      (∀ r ∈ m.primeFactors, r < p) →
      (q - 1) ∣ g * p - m → (p - 1) ∣ g * q - m →
      (m * x) % 12 = 1 → (g + (p - 1) * (q - 1)) % 24 = 1 → 4 * (m * x) ^ 2 < g ^ 15 →
      (∃ y : ZMod K, y ^ 2 = ((g : ZMod K) + m) ^ 2 - 4 * (m : ZMod K) ^ 3) →
      g * x + 1 = m * (p + q) → K ∣ m * x - 1 →
      m < g * p → g * p < 2 * m → (g * p - m) * (g * q - m) = m ^ 2 - g →
      2 * m < g ^ 3 → p < g ^ 2 → q ^ 2 < g * p ^ 2 →
      K < g ^ 2 → m.primeFactors.card ≤ (K / 2).divisors.card →
      (∀ r ∈ m.primeFactors, r ≤ K + 1) →
      Even m.primeFactors.card → (g % 12 = 1 ∨ g % 12 = 9) →
      (∀ r ∈ m.primeFactors, 5 ≤ r ∧ (r % 6 = 1 ∨ r % 6 = 5)) →
      (∀ r ∈ m.primeFactors, ∀ s ∈ m.primeFactors, ¬ (r ∣ s - 1)) →
      4 ∣ K → ¬ 3 ∣ K → (∀ r ∈ m.primeFactors, r % 3 = 2) → m % 3 = 1 →
      (m.primeFactors.card % 6 = 0 ∨ m.primeFactors.card % 6 = 2) →
      334 ≤ m.primeFactors.card → 1000 < p → (∃ r ∈ m.primeFactors, r % 4 = 1) →
      False

/-- Branch K % 12 = 6 (¬ 4 ∣ K and 3 ∣ K) with all r ≡ 3 (mod 4) and omega(m) >= 404. -/
def H3 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m → Squarefree m →
    let D := ∑ r ∈ m.primeFactors, m / r
    D < m →
    let g := m - D
    13 ≤ g → g.Coprime m →
    let K := m.primeFactors.lcm (fun r => r - 1)
    m.Coprime K → g * K < 2 * m →
    ∀ x p q : ℕ,
      0 < x → g * x < 2 * m ^ 2 →
      Nat.ModEq m (g * x) (m - 1) → Nat.ModEq K (m * x) 1 →
      p * q = x → p + q = (g * x + 1) / m →
      p.Prime → q.Prime → p < q → q < m →
      (∀ r ∈ m.primeFactors, r < p) →
      (q - 1) ∣ g * p - m → (p - 1) ∣ g * q - m →
      (m * x) % 12 = 1 → (g + (p - 1) * (q - 1)) % 24 = 1 → 4 * (m * x) ^ 2 < g ^ 15 →
      (∃ y : ZMod K, y ^ 2 = ((g : ZMod K) + m) ^ 2 - 4 * (m : ZMod K) ^ 3) →
      g * x + 1 = m * (p + q) → K ∣ m * x - 1 →
      m < g * p → g * p < 2 * m → (g * p - m) * (g * q - m) = m ^ 2 - g →
      2 * m < g ^ 3 → p < g ^ 2 → q ^ 2 < g * p ^ 2 →
      K < g ^ 2 → m.primeFactors.card ≤ (K / 2).divisors.card →
      (∀ r ∈ m.primeFactors, r ≤ K + 1) →
      Even m.primeFactors.card → (g % 12 = 1 ∨ g % 12 = 9) →
      (∀ r ∈ m.primeFactors, 5 ≤ r ∧ (r % 6 = 1 ∨ r % 6 = 5)) →
      (∀ r ∈ m.primeFactors, ∀ s ∈ m.primeFactors, ¬ (r ∣ s - 1)) →
      K % 12 = 6 → (∀ r ∈ m.primeFactors, r % 4 = 3) → m % 4 = 1 → ¬ 5 ∣ m →
      ((p % 4 = 1 ∧ q % 4 = 1 ∧ g % 8 = 1) ∨ (p % 4 = 3 ∧ q % 4 = 3 ∧ g % 8 = 5)) →
      404 ≤ m.primeFactors.card → 1000 < p → (∃ s ∈ m.primeFactors, s % 3 = 1) →
      False

/-- Branch ¬ 4 ∣ K and ¬ 3 ∣ K with all r ≡ 11 (mod 12) and omega(m) >= 1434. -/
def H4 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m → Squarefree m →
    let D := ∑ r ∈ m.primeFactors, m / r
    D < m →
    let g := m - D
    13 ≤ g → g.Coprime m →
    let K := m.primeFactors.lcm (fun r => r - 1)
    m.Coprime K → g * K < 2 * m →
    ∀ x p q : ℕ,
      0 < x → g * x < 2 * m ^ 2 →
      Nat.ModEq m (g * x) (m - 1) → Nat.ModEq K (m * x) 1 →
      p * q = x → p + q = (g * x + 1) / m →
      p.Prime → q.Prime → p < q → q < m →
      (∀ r ∈ m.primeFactors, r < p) →
      (q - 1) ∣ g * p - m → (p - 1) ∣ g * q - m →
      (m * x) % 12 = 1 → (g + (p - 1) * (q - 1)) % 24 = 1 → 4 * (m * x) ^ 2 < g ^ 15 →
      (∃ y : ZMod K, y ^ 2 = ((g : ZMod K) + m) ^ 2 - 4 * (m : ZMod K) ^ 3) →
      g * x + 1 = m * (p + q) → K ∣ m * x - 1 →
      m < g * p → g * p < 2 * m → (g * p - m) * (g * q - m) = m ^ 2 - g →
      2 * m < g ^ 3 → p < g ^ 2 → q ^ 2 < g * p ^ 2 →
      K < g ^ 2 → m.primeFactors.card ≤ (K / 2).divisors.card →
      (∀ r ∈ m.primeFactors, r ≤ K + 1) →
      Even m.primeFactors.card → (g % 12 = 1 ∨ g % 12 = 9) →
      (∀ r ∈ m.primeFactors, 5 ≤ r ∧ (r % 6 = 1 ∨ r % 6 = 5)) →
      (∀ r ∈ m.primeFactors, ∀ s ∈ m.primeFactors, ¬ (r ∣ s - 1)) →
      ¬ 4 ∣ K → ¬ 3 ∣ K → (∀ r ∈ m.primeFactors, r % 12 = 11) → m % 12 = 1 →
      ¬ 5 ∣ m → ¬ 7 ∣ m → (m.primeFactors.card % 6 = 0 ∨ m.primeFactors.card % 6 = 2) →
      ((p % 4 = 1 ∧ q % 4 = 1 ∧ g % 8 = 1) ∨ (p % 4 = 3 ∧ q % 4 = 3 ∧ g % 8 = 5)) →
      1434 ≤ m.primeFactors.card → 2000 < p →
      False

theorem main : H1 → H2 → H3 → H4 → OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  unfold OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R1_H1_R1.H2
  intro m hm ho hf
  dsimp only
  set D := ∑ r ∈ m.primeFactors, m / r
  intro hD
  set g := m - D
  intro hg hgc
  set K := m.primeFactors.lcm (fun r => r - 1)
  intro hmK hSmall x p q hx0 hgx_lt hResM hResK hpq_eq hsum_eq hp hq hpq hqm hord hdvd1 hdvd2 hmx12 hgap24 hHeight hDelta
  have hm0 : 0 < m := by omega
  obtain ⟨hK0, h2K⟩ := K_pos_and_even hm ho
  obtain ⟨hmdvd, hKdvd⟩ := modeq_to_dvd hm (Nat.mul_pos hm0 hx0) hResM hResK
  have hEqX : g * x + 1 = m * (p + q) := by
    rw [hsum_eq, Nat.mul_div_cancel' hmdvd]
  have hEq : g * p * q + 1 = m * (p + q) := by
    rw [mul_assoc, hpq_eq]; exact hEqX
  obtain ⟨r0, hr0⟩ := Nat.nonempty_primeFactors.mpr hm
  have hr0_2 := (Nat.prime_of_mem_primeFactors hr0).two_le
  have hp2 : p ≠ 2 := by have := hord r0 hr0; omega
  have hq2 : q ≠ 2 := by have := hp.two_le; omega
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hqo : Odd q := hq.odd_of_ne_two hq2
  have hgm : g ≤ m := Nat.sub_le _ _
  obtain ⟨hgp_gt, hgp_lt, hprod, hmBound, hpBound, hqBound⟩ :=
    cofactor_structure hm hg hgm hp hq hpq hpo hqo hEq hdvd1 hdvd2
  have hK_lt_g2 : K < g ^ 2 := by
    have h1 : g * K < g * g ^ 2 := hSmall.trans (by nlinarith)
    exact (Nat.mul_lt_mul_left (by omega : 0 < g)).mp h1
  have hK_div_card : m.primeFactors.card ≤ (K / 2).divisors.card :=
    card_le_half_K_divisors hm ho
  have hr_le_K1 : ∀ r ∈ m.primeFactors, r ≤ K + 1 := by
    intro r hr
    have hd : r - 1 ∣ K := Finset.dvd_lcm hr
    have hle := Nat.le_of_dvd hK0 hd
    omega
  have hpC : m.Coprime p := hp.coprime_iff_not_dvd.mpr (fun hd =>
    (Nat.lt_irrefl p) (hord p ((Nat.mem_primeFactors_of_ne_zero hm0.ne').mpr ⟨hp, hd⟩))) |>.symm
  have hqC : m.Coprime q := hq.coprime_iff_not_dvd.mpr (fun hd =>
    (not_lt_of_ge hpq.le) (hord q ((Nat.mem_primeFactors_of_ne_zero hm0.ne').mpr ⟨hq, hd⟩))) |>.symm
  have hpqC : p.Coprime q := hq.coprime_iff_not_dvd.mpr
    (fun hd => (not_le_of_gt hpq) (Nat.le_of_dvd hp.pos hd)) |>.symm
  have hqmp : (m * p).Coprime q := hqC.mul_left hpqC
  have hnum : ∑ r ∈ (m * p * q).primeFactors, m * p * q / r = m * p * q + 1 := by
    rw [numerator_mul_prime (Nat.mul_pos hm0 hp.pos) hq hqmp, numerator_mul_prime hm0 hp hpC]
    change q * (p * D + m) + m * p = m * p * q + 1
    have hsumDg : D + g = m := by omega
    nlinarith only [hEq, congrArg (· * (p * q)) hsumDg]
  have hno : Odd (m * p * q) := (ho.mul hpo).mul hqo
  have hnEven : Even (m * p * q).primeFactors.card := card_even_of_numerator hno hnum
  have hpNot : p ∉ m.primeFactors := fun h =>
    (hp.coprime_iff_not_dvd.mp hpC.symm) (Nat.dvd_of_mem_primeFactors h)
  have hqNot : q ∉ m.primeFactors := fun h =>
    (hq.coprime_iff_not_dvd.mp hqC.symm) (Nat.dvd_of_mem_primeFactors h)
  have hpf : (m * p * q).primeFactors = insert q (insert p m.primeFactors) := by
    rw [Nat.primeFactors_mul (Nat.mul_pos hm0 hp.pos).ne' hq.ne_zero,
      Nat.primeFactors_mul hm0.ne' hp.ne_zero, hp.primeFactors, hq.primeFactors]
    ext r; simp [or_left_comm]
  have hcard_eq : (m * p * q).primeFactors.card = m.primeFactors.card + 2 := by
    rw [hpf, Finset.card_insert_of_notMem (by simp [hqNot, hpq.ne']),
      Finset.card_insert_of_notMem hpNot]
  have hmEven : Even m.primeFactors.card := by
    obtain ⟨k, hk⟩ := hnEven
    exact ⟨k - 1, by omega⟩
  have hmx12' : (m * p * q) % 12 = 1 := by simpa [mul_assoc, hpq_eq] using hmx12
  have hnot3n : ¬ 3 ∣ m * p * q := by omega
  have hnot3m : ¬ 3 ∣ m := fun h => hnot3n (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h p) q)
  have hnot3p : ¬ 3 ∣ p := fun h => hnot3n (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h m) q)
  have hnot3q : ¬ 3 ∣ q := fun h => hnot3n (dvd_mul_of_dvd_right h (m * p))
  have hge5_mod6 : ∀ r ∈ m.primeFactors, 5 ≤ r ∧ (r % 6 = 1 ∨ r % 6 = 5) := by
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := Nat.dvd_of_mem_primeFactors hr
    have hr2 : r ≠ 2 := by
      intro h; subst h; obtain ⟨k, hk⟩ := ho; obtain ⟨j, hj⟩ := hrd; omega
    have hr3 : r ≠ 3 := fun h => hnot3m (h ▸ hrd)
    have hr2lt := hrp.two_le
    have hro := Nat.odd_iff.mp (hrp.odd_of_ne_two hr2)
    have hrm3 : r % 3 ≠ 0 := fun h => hnot3m ((Nat.dvd_of_mod_eq_zero h).trans hrd)
    omega
  have hge5 : ∀ r ∈ m.primeFactors, 5 ≤ r := fun r hr => (hge5_mod6 r hr).1
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    have := Nat.odd_iff.mp hpo
    have : p % 3 ≠ 0 := fun h => hnot3p (Nat.dvd_of_mod_eq_zero h)
    omega
  have hg12 : g % 12 = 1 ∨ g % 12 = 9 := by
    have hp2' := Nat.odd_iff.mp hpo
    have hq2' := Nat.odd_iff.mp hqo
    have hp3' : p % 3 = 1 ∨ p % 3 = 2 := by omega
    have hq3' : q % 3 = 1 ∨ q % 3 = 2 := by omega
    have h4 : (p - 1) * (q - 1) % 4 = 0 := by
      have h2p : 2 ∣ p - 1 := by omega
      have h2q : 2 ∣ q - 1 := by omega
      obtain ⟨a, ha⟩ := h2p
      obtain ⟨b, hb⟩ := h2q
      have : (p - 1) * (q - 1) = 4 * (a * b) := by rw [ha, hb]; ring
      omega
    have h3 : (p - 1) * (q - 1) % 3 = 0 ∨ (p - 1) * (q - 1) % 3 = 1 := by
      rcases hp3' with hp3 | hp3 <;> rcases hq3' with hq3 | hq3
      · left; have : 3 ∣ p - 1 := by omega
        obtain ⟨a, ha⟩ := this; rw [ha, mul_assoc]; exact Nat.mul_mod_right 3 _
      · left; have : 3 ∣ p - 1 := by omega
        obtain ⟨a, ha⟩ := this; rw [ha, mul_assoc]; exact Nat.mul_mod_right 3 _
      · left; have : 3 ∣ q - 1 := by omega
        obtain ⟨b, hb⟩ := this
        rw [hb, show (p - 1) * (3 * b) = 3 * ((p - 1) * b) by ring]
        exact Nat.mul_mod_right 3 _
      · right
        have ha : (p - 1) % 3 = 1 := by omega
        have hb : (q - 1) % 3 = 1 := by omega
        have : ((p - 1) * (q - 1)) % 3 = ((p - 1) % 3 * ((q - 1) % 3)) % 3 := Nat.mul_mod _ _ 3
        rw [ha, hb] at this
        omega
    omega
  have hg3 : g % 3 = 0 ∨ g % 3 = 1 := by omega
  have hnorm : ∀ r ∈ m.primeFactors, ∀ s ∈ m.primeFactors, ¬ (r ∣ s - 1) :=
    normality_of_coprime_K hmK
  have hharm : (1 : ℚ) < (∑ r ∈ m.primeFactors, (1 : ℚ) / r) + 1 / p + 1 / q :=
    harmonic_sum_gt_one hm0 hp hq hpq hord hnum
  have hp100 : 100 < p := p_gt_100 hp hq hpq hord hge5 hp5 hharm
  have hpq_mod4_of_m4 : m % 4 = 1 →
      (p % 4 = 1 ∧ q % 4 = 1 ∧ g % 8 = 1) ∨ (p % 4 = 3 ∧ q % 4 = 3 ∧ g % 8 = 5) := by
    intro hm4
    have hpo' := Nat.odd_iff.mp hpo
    have hqo' := Nat.odd_iff.mp hqo
    have hmpq4 : (m * p * q) % 4 = 1 := by omega
    have hprod4 : (p * q) % 4 = 1 := by
      have : (m * (p * q)) % 4 = (m % 4 * ((p * q) % 4)) % 4 := Nat.mul_mod m (p * q) 4
      rw [← mul_assoc, hm4, one_mul, Nat.mod_mod] at this
      omega
    have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rcases hp4 with hp1 | hp3 <;> rcases hq4 with hq1 | hq3
    · left
      refine ⟨hp1, hq1, ?_⟩
      have h4p : 4 ∣ p - 1 := by omega
      have h4q : 4 ∣ q - 1 := by omega
      obtain ⟨a, ha⟩ := h4p
      obtain ⟨b, hb⟩ := h4q
      have : (p - 1) * (q - 1) = 16 * (a * b) := by rw [ha, hb]; ring
      omega
    · exfalso
      have : (p * q) % 4 = (p % 4 * (q % 4)) % 4 := Nat.mul_mod p q 4
      rw [hp1, hq3] at this
      omega
    · exfalso
      have : (p * q) % 4 = (p % 4 * (q % 4)) % 4 := Nat.mul_mod p q 4
      rw [hp3, hq1] at this
      omega
    · right
      refine ⟨hp3, hq3, ?_⟩
      have ha : (p - 1) % 4 = 2 := by omega
      have hb : (q - 1) % 4 = 2 := by omega
      obtain ⟨a, ha'⟩ : ∃ a, p - 1 = 4 * a + 2 := ⟨(p - 1) / 4, by omega⟩
      obtain ⟨b, hb'⟩ : ∃ b, q - 1 = 4 * b + 2 := ⟨(q - 1) / 4, by omega⟩
      have : (p - 1) * (q - 1) = 8 * (2 * a * b + a + b) + 4 := by rw [ha', hb']; ring
      omega
  by_cases h4K : 4 ∣ K
  · by_cases h3K : 3 ∣ K
    · have h12K : 12 ∣ K := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h4K h3K
      obtain ⟨hp250, hcard62⟩ := universal_omega_ge_62 hp hp100 hpq hord hge5 hnorm hharm
      exact h1 m hm ho hf hD hg hgc hmK hSmall x p q hx0 hgx_lt hResM hResK hpq_eq hsum_eq hp hq hpq hqm hord hdvd1 hdvd2 hmx12 hgap24 hHeight hDelta hEqX hKdvd hgp_gt hgp_lt hprod hmBound hpBound hqBound hK_lt_g2 hK_div_card hr_le_K1 hmEven hg12 hge5_mod6 hnorm h12K hcard62 hp250 (four_dvd_K_iff.mp h4K) (three_dvd_K_iff.mp h3K)
    · have hall3 : ∀ r ∈ m.primeFactors, r % 3 = 2 := by
        intro r hr
        have hnot1 : r % 3 ≠ 1 := fun h => h3K (three_dvd_K_iff.mpr ⟨r, hr, h⟩)
        have h6 := (hge5_mod6 r hr).2
        omega
      have hm3 : m % 3 = 1 := mod_three_prod_all_two hm0.ne' hf hmEven hall3
      have hcard6 : m.primeFactors.card % 6 = 0 ∨ m.primeFactors.card % 6 = 2 :=
        card_mod_six_of_all_mod_three_two hm hf hD hmEven hall3 hg3
      obtain ⟨hp1000, hcard334⟩ := omega_ge_334_of_mod3eq2 hp hp100 hpq hmEven hord hge5 hall3 hharm
      exact h2 m hm ho hf hD hg hgc hmK hSmall x p q hx0 hgx_lt hResM hResK hpq_eq hsum_eq hp hq hpq hqm hord hdvd1 hdvd2 hmx12 hgap24 hHeight hDelta hEqX hKdvd hgp_gt hgp_lt hprod hmBound hpBound hqBound hK_lt_g2 hK_div_card hr_le_K1 hmEven hg12 hge5_mod6 hnorm h4K h3K hall3 hm3 hcard6 hcard334 hp1000 (four_dvd_K_iff.mp h4K)
  · have hall4 : ∀ r ∈ m.primeFactors, r % 4 = 3 := by
      intro r hr
      have hnot1 : r % 4 ≠ 1 := fun h => h4K (four_dvd_K_iff.mpr ⟨r, hr, h⟩)
      have h6 := (hge5_mod6 r hr).2
      omega
    have hm4 : m % 4 = 1 := mod_four_prod_all_three hm0.ne' hf hmEven hall4
    have hnot5m : ¬ 5 ∣ m := by
      intro h5
      have h5mem : 5 ∈ m.primeFactors := (Nat.mem_primeFactors_of_ne_zero hm0.ne').mpr ⟨by decide, h5⟩
      have := hall4 5 h5mem
      omega
    have hpq4 := hpq_mod4_of_m4 hm4
    by_cases h3K : 3 ∣ K
    · have hK12 : K % 12 = 6 := by
        obtain ⟨a, ha⟩ := h2K
        obtain ⟨b, hb⟩ := h3K
        have hnot4 : K % 4 ≠ 0 := fun h => h4K (Nat.dvd_of_mod_eq_zero h)
        omega
      obtain ⟨hp1000, hcard404⟩ := omega_ge_404_of_mod4eq3 hp hp100 hpq hmEven hord hge5 hall4 hharm
      exact h3 m hm ho hf hD hg hgc hmK hSmall x p q hx0 hgx_lt hResM hResK hpq_eq hsum_eq hp hq hpq hqm hord hdvd1 hdvd2 hmx12 hgap24 hHeight hDelta hEqX hKdvd hgp_gt hgp_lt hprod hmBound hpBound hqBound hK_lt_g2 hK_div_card hr_le_K1 hmEven hg12 hge5_mod6 hnorm hK12 hall4 hm4 hnot5m hpq4 hcard404 hp1000 (three_dvd_K_iff.mp h3K)
    · have hall3 : ∀ r ∈ m.primeFactors, r % 3 = 2 := by
        intro r hr
        have hnot1 : r % 3 ≠ 1 := fun h => h3K (three_dvd_K_iff.mpr ⟨r, hr, h⟩)
        have h6 := (hge5_mod6 r hr).2
        omega
      have hall12 : ∀ r ∈ m.primeFactors, r % 12 = 11 := by
        intro r hr
        have h3 := hall3 r hr
        have h4 := hall4 r hr
        omega
      have hm3 : m % 3 = 1 := mod_three_prod_all_two hm0.ne' hf hmEven hall3
      have hm12 : m % 12 = 1 := by omega
      have hnot7m : ¬ 7 ∣ m := by
        intro h7
        have h7mem : 7 ∈ m.primeFactors := (Nat.mem_primeFactors_of_ne_zero hm0.ne').mpr ⟨by decide, h7⟩
        have := hall12 7 h7mem
        omega
      have hcard6 : m.primeFactors.card % 6 = 0 ∨ m.primeFactors.card % 6 = 2 :=
        card_mod_six_of_all_mod_three_two hm hf hD hmEven hall3 hg3
      obtain ⟨hp2000, hcard1434⟩ := omega_ge_1434_of_mod12eq11 hp hp100 hpq hmEven hord hge5 hall12 hharm
      exact h4 m hm ho hf hD hg hgc hmK hSmall x p q hx0 hgx_lt hResM hResK hpq_eq hsum_eq hp hq hpq hqm hord hdvd1 hdvd2 hmx12 hgap24 hHeight hDelta hEqX hKdvd hgp_gt hgp_lt hprod hmBound hpBound hqBound hK_lt_g2 hK_div_card hr_le_K1 hmEven hg12 hge5_mod6 hnorm h4K h3K hall12 hm12 hnot5m hnot7m hcard6 hpq4 hcard1434 hp2000

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R1_H3_R1_H1_R1_H2_R1
