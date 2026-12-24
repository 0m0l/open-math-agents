import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R1_H1_R1

/-!
If a large prime p in the ternary exponent also divides the order of the
second source modulo r, both source exponents are multiples of p. Count the
primitive divisors congruent to 1 modulo 2p for both sources together. A
simple prime can occur only once across the two sources. Each repeated prime
in that congruence class counts twice only if it divides both shifted powers
and both base orders contain p. Thus for odd D,E with pD and pE dividing
the respective exponents, τ(D)+τ(E) ≤ |C|+W+|I|, where C is the eligible
repeated-prime set and I the subset that can occur on both sides.
When p does not divide the second order, the second base has roots of every
p-power degree modulo r.

Credit: @UlteriorAI. The primitive divisor injection and the count of simple
targets supplied from outside the simple set are from @sarrazola's parent
reduction (#69942). The joint count here is restricted to one congruence
class. Related joint divisor counts for a single repeated odd prime are due
to @jacklarmer.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R1_H1_R1_H2_R1
open Finset

/-- Count targets from the two components, counting their common targets twice. -/
private theorem target_counts {n p q W : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let S := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z ≠ 1)
    let P := n.primeFactors.filter (fun z => z ≠ 2 ∧ n.factorization z = 1)
    let C := S.filter (fun t => max q 3 < t ∧ 2*p ∣ t-1)
    let support := fun z : ℕ => (z ^ n.factorization z + 1).primeFactors.filter
      (fun t => max q 3 < t ∧ 2*p ∣ t-1 ∧ p ∣ orderOf (z : ZMod t))
    let common := fun s : ℕ => C.filter (fun t => t ∣ 1 + 3^n.factorization 3 ∧
      t ∣ 1 + s^n.factorization s ∧ p ∣ orderOf (3 : ZMod t) ∧ p ∣ orderOf (s : ZMod t))
    3 ∈ S → (P.filter (fun z => ∀ c ∈ P, ¬c ∣ z+1)).card ≤ W →
    (support 3).card ≤ C.card + W ∧
    ∀ s ∈ n.primeFactors \ P, s ≠ 3 →
      (support 3).card + (support s).card ≤ C.card + W + (common s).card := by
  classical
  intro S P C support common three leaves
  let X := P.filter (fun t => ∃ z ∈ n.primeFactors \ P, t ∣ 1 + z^n.factorization z)
  have xcard : X.card ≤ W :=
    (PrimePrefixForest.external_simple hn P (fun t ht => mem_filter.mp ht)).trans leaves
  have source3 : 3 ∈ n.primeFactors \ P := mem_sdiff.mpr
    ⟨(mem_filter.mp three).1, fun h => (mem_filter.mp three).2.2 (mem_filter.mp h).2.2⟩
  have hit {z t : ℕ} (ht : t ∈ support z) : t ∣ 1 + z^n.factorization z := by
    simpa only [Nat.add_comm 1] using Nat.dvd_of_mem_primeFactors (mem_filter.mp ht).1
  have incl {z : ℕ} (hz : z ∈ n.primeFactors \ P) : support z ⊆ C ∪ X := by
    intro t ht
    obtain ⟨tm, large, congr, _⟩ := mem_filter.mp ht
    have tp := Nat.prime_of_mem_primeFactors tm
    have t2 : t ≠ 2 := by have := le_max_right q 3; omega
    have dn : t ∣ 2*n := by
      rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
      exact (hit ht).trans (dvd_prod_of_mem _ (mem_sdiff.mp hz).1)
    have tn : t ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨tp, (tp.dvd_mul.mp dn).resolve_left (fun h => t2 ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp h)),
        hn.2.ne'⟩
    by_cases he : n.factorization t = 1
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨tn,t2,he⟩,z,hz,hit ht⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨tn,t2,he⟩,large,congr⟩)
  have bound : (C ∪ X).card ≤ C.card + W :=
    (card_union_le _ _).trans (Nat.add_le_add_left xcard _)
  refine ⟨(card_le_card (incl source3)).trans bound, ?_⟩
  intro s hs sne
  let F := support 3
  let G := support s
  have unionBound : (F ∪ G).card ≤ C.card + W :=
    (card_le_card (union_subset (incl source3) (incl hs))).trans bound
  have commonSub : F ∩ G ⊆ common s := by
    intro t ht
    obtain ⟨hf,hg⟩ := mem_inter.mp ht
    rcases mem_union.mp (incl source3 hf) with hc | hx
    · exact mem_filter.mpr ⟨hc, hit hf, hit hg, (mem_filter.mp hf).2.2.2, (mem_filter.mp hg).2.2.2⟩
    · obtain ⟨tn,t2,te⟩ := mem_filter.mp (mem_filter.mp hx).1
      exact (sne (PrimePrefixForest.unique_component hn tn t2 te
        (mem_sdiff.mp hs).1 (mem_sdiff.mp source3).1 (hit hg) (hit hf))).elim
  have interBound := card_le_card commonSub
  have sum := card_union_add_card_inter F G
  change F.card + G.card ≤ C.card + W + (common s).card
  omega

/- The binary primitive-divisor theorem used here is the public Lean proof
from Erdős 1052 R5.H1 by @Hankyone, from @JamesSlash (MO 383878) and
@sebastianbachmaier (Erdős 977). The multiplicity lemma comes from the
parent module. -/
namespace BinaryPrimitive
open Polynomial

lemma maxPF_mem {n : ℕ} (h : 1 < n) : n.primeFactors.sup id ∈ n.primeFactors := by
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.2 h
  obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_eq_sup n.primeFactors hne id
  rw [hx']
  exact hx

lemma prime_maxPF (n : ℕ) (h : 1 < n) : (n.primeFactors.sup id).Prime :=
  (Nat.mem_primeFactors.1 (maxPF_mem h)).1

lemma maxPF_dvd {n : ℕ} (h : 1 < n) : n.primeFactors.sup id ∣ n :=
  (Nat.mem_primeFactors.1 (maxPF_mem h)).2.1

lemma le_maxPF {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) : p ≤ n.primeFactors.sup id :=
  Finset.le_sup (f := id) (Nat.mem_primeFactors.2 ⟨hp, hpn, hn⟩)

lemma le_of_prime_factors (N n e : ℕ) (hN : 1 < N) (hn : 0 < n)
    (h : ∀ q, q.Prime → q ∣ N → q ∣ n ∧ (∀ t, t.Prime → t ∣ n → t ≤ q) ∧ N.factorization q ≤ e) :
    N ≤ (n.primeFactors.sup id) ^ e := by
  obtain ⟨q, hq, hqN⟩ := Nat.exists_prime_and_dvd hN.ne'
  obtain ⟨hqn, hqmax, hqe⟩ := h q hq hqN
  have huniq : ∀ {d : ℕ}, d.Prime → d ∣ N → d = q := by
    intro d hd hdN
    obtain ⟨hdn, hdmax, _⟩ := h d hd hdN
    exact le_antisymm (hqmax _ hd hdn) (hdmax _ hq hqn)
  have hNe := Nat.eq_prime_pow_of_unique_prime_dvd (by omega) huniq
  have hf : N.factorization q = N.primeFactorsList.length := by
    conv_lhs => rw [hNe]
    simp [hq.factorization_pow]
  rw [hNe, ← hf]
  calc q ^ N.factorization q ≤ q ^ e := Nat.pow_le_pow_right hq.pos hqe
    _ ≤ _ := Nat.pow_le_pow_left (le_maxPF hn.ne' hq hqn) e

lemma norm_cyclotomic_le (m : ℕ) (hm : 0 < m) (Y : ℂ) :
    ‖eval Y (cyclotomic m ℂ)‖ ≤ (‖Y‖ + 1) ^ Nat.totient m := by
  have hζ := Complex.isPrimitiveRoot_exp m hm.ne'
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod, norm_prod,
    ← Complex.card_primitiveRoots m, ← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro μ hμ
  rw [mem_primitiveRoots hm] at hμ
  simp only [eval_sub, eval_X, eval_C]
  calc ‖Y - μ‖ ≤ ‖Y‖ + ‖μ‖ := norm_sub_le _ _
    _ = ‖Y‖ + 1 := by rw [hμ.norm'_eq_one hm.ne']

lemma norm_cyclotomic_ge (m : ℕ) (hm : 0 < m) (Y : ℂ) (hY : 1 ≤ ‖Y‖) :
    (‖Y‖ - 1) ^ Nat.totient m ≤ ‖eval Y (cyclotomic m ℂ)‖ := by
  have hζ := Complex.isPrimitiveRoot_exp m hm.ne'
  rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ, eval_prod, norm_prod,
    ← Complex.card_primitiveRoots m, ← Finset.prod_const]
  apply Finset.prod_le_prod (fun _ _ => sub_nonneg.2 hY)
  intro μ hμ
  rw [mem_primitiveRoots hm] at hμ
  simp only [eval_sub, eval_X, eval_C]
  calc ‖Y‖ - 1 = ‖Y‖ - ‖μ‖ := by rw [hμ.norm'_eq_one hm.ne']
    _ ≤ ‖Y - μ‖ := norm_sub_norm_le _ _

lemma eval_cyclotomic_mul_pow (R : Type*) [CommRing R] (r : ℕ) (hr : r.Prime) (a : ℕ)
    (har : r ∣ a) : ∀ (t : ℕ) (z : R),
    eval z (cyclotomic (a * r ^ t) R) = eval (z ^ (r ^ t)) (cyclotomic a R)
  | 0, z => by simp
  | t + 1, z => by
    rw [pow_succ, ← mul_assoc, ← cyclotomic_expand_eq_cyclotomic hr (dvd_mul_of_dvd_left har _),
      expand_eval, eval_cyclotomic_mul_pow R r hr a har t, ← pow_mul]
    congr 2; ring

lemma lower_bound (r s m : ℕ) (hr : r.Prime) (hs : 1 ≤ s) (hm : 0 < m) (hrm : ¬ r ∣ m)
    (z : ℂ) (hz : 1 ≤ ‖z‖) :
    ((‖z‖ ^ (r ^ (s - 1))) ^ r - 1) ^ Nat.totient m ≤
      ‖eval z (cyclotomic (r ^ s * m) ℂ)‖ * (‖z‖ ^ (r ^ (s - 1)) + 1) ^ Nat.totient m := by
  have hk : r ^ s * m = (m * r) * r ^ (s - 1) := by
    obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' hs
    simp [pow_succ]; ring
  have h1 : eval z (cyclotomic (r ^ s * m) ℂ) =
      eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ) := by
    rw [hk, eval_cyclotomic_mul_pow ℂ r hr (m * r) (dvd_mul_left r m)]
  have h2 : eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ) *
      eval (z ^ (r ^ (s - 1))) (cyclotomic m ℂ) =
      eval ((z ^ (r ^ (s - 1))) ^ r) (cyclotomic m ℂ) := by
    rw [← eval_mul, ← cyclotomic_expand_eq_cyclotomic_mul hr hrm, expand_eval]
  have hy : ‖z ^ (r ^ (s - 1))‖ = ‖z‖ ^ (r ^ (s - 1)) := norm_pow _ _
  have hy1 : 1 ≤ ‖z ^ (r ^ (s - 1))‖ := hy ▸ one_le_pow₀ hz
  have h3 := norm_cyclotomic_ge m hm ((z ^ (r ^ (s - 1))) ^ r)
    (by rw [norm_pow]; exact one_le_pow₀ hy1)
  have h4 := norm_cyclotomic_le m hm (z ^ (r ^ (s - 1)))
  rw [norm_pow, hy] at h3
  rw [hy] at h4
  rw [h1]
  calc _ ≤ ‖eval ((z ^ (r ^ (s - 1))) ^ r) (cyclotomic m ℂ)‖ := h3
    _ = ‖eval (z ^ (r ^ (s - 1))) (cyclotomic (m * r) ℂ)‖ *
        ‖eval (z ^ (r ^ (s - 1))) (cyclotomic m ℂ)‖ := by rw [← h2, norm_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)

lemma pow_ineq (u A c r : ℝ) (φ : ℕ) (hφ : φ ≠ 0) (hu : 0 < u + 1) (hc : 0 ≤ c)
    (hA : c * (u + 1) < A) (hr : r ≤ c ^ φ) : r * (u + 1) ^ φ < A ^ φ := by
  calc r * (u + 1) ^ φ ≤ c ^ φ * (u + 1) ^ φ := mul_le_mul_of_nonneg_right hr (pow_pos hu _).le
    _ = (c * (u + 1)) ^ φ := (mul_pow _ _ _).symm
    _ < A ^ φ := pow_lt_pow_left₀ hA (by positivity) hφ

lemma grow (u : ℝ) (hu : 14 / 5 ≤ u) : ∀ r : ℕ, 3 ≤ r → (r : ℝ) * (u + 1) < u ^ r - 1 := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base =>
    have h2 : 14 / 5 * u ≤ u * u := mul_le_mul_of_nonneg_right hu (by linarith)
    have h3 : 14 / 5 * (u * u) ≤ u * (u * u) := mul_le_mul_of_nonneg_right hu (by positivity)
    push_cast
    nlinarith
  | succ r hr ih =>
    have hu0 : 0 < u := by linarith
    have h1 := mul_lt_mul_of_pos_left ih hu0
    push_cast
    rw [pow_succ]
    have : (3:ℝ) ≤ r := by exact_mod_cast hr
    have h2 : (0:ℝ) ≤ (u + 1) * (u * r - r - 1) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith

lemma grow3 : ∀ r : ℕ, 4 ≤ r → 3 * r + 1 < 2 ^ r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ r hr ih => rw [pow_succ]; omega

lemma totient_ge_two (m : ℕ) (hm : 3 ≤ m) : 2 ≤ Nat.totient m := by
  have h1 := Nat.totient_even (by omega : 2 < m)
  have h2 : 0 < Nat.totient m := Nat.totient_pos.2 (by omega)
  obtain ⟨t, ht⟩ := h1
  omega


lemma conclude (X u A r : ℝ) (φ : ℕ) (hu : 0 < u + 1) (LB : A ^ φ ≤ X * (u + 1) ^ φ)
    (key : r * (u + 1) ^ φ < A ^ φ) : r < X :=
  lt_of_mul_lt_mul_right (lt_of_lt_of_le key LB) (pow_pos hu _).le

lemma cyc_two_complex (n : ℕ) :
    ‖eval (2:ℂ) (cyclotomic n ℂ)‖ = ((eval (2:ℤ) (cyclotomic n ℤ)).natAbs : ℝ) := by
  have := cyclotomic.eval_apply (2:ℤ) n (Int.castRingHom ℂ)
  simp only [eq_intCast, Int.cast_ofNat] at this
  rw [this, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]

lemma zsigmondy (n : ℕ) (hn : 7 ≤ n) : ∃ q, q.Prime ∧ orderOf (2 : ZMod q) = n := by
  have hN1 : 1 < (eval (2:ℤ) (cyclotomic n ℤ)).natAbs := by
    have := sub_one_lt_natAbs_cyclotomic_eval (n := n) (q := 2) (by omega) (by norm_num)
    simpa using this
  have hodd : ¬ (2:ℤ) ∣ eval (2:ℤ) (cyclotomic n ℤ) := by
    have h := sub_dvd_eval_sub (2:ℤ) 0 (cyclotomic n ℤ)
    rw [← coeff_zero_eq_eval_zero, cyclotomic_coeff_zero ℤ (by omega)] at h
    intro h2
    have := dvd_sub h2 h
    norm_num at this
  by_contra hcon
  push Not at hcon
  have hall : ∀ q, q.Prime → q ∣ (eval (2:ℤ) (cyclotomic n ℤ)).natAbs → q ∣ n := by
    intro q hq hqN
    by_contra hqn
    apply hcon q hq
    haveI := Fact.mk hq
    haveI : NeZero (n : ZMod q) := ⟨by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hqn⟩
    have hroot : IsRoot (cyclotomic n (ZMod q)) (2 : ZMod q) := by
      rw [IsRoot.def]
      have := cyclotomic.eval_apply (2:ℤ) n (Int.castRingHom (ZMod q))
      simp only [eq_intCast, Int.cast_ofNat] at this
      rw [this, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact Int.natCast_dvd.2 hqN
    exact ((isRoot_cyclotomic_iff).1 hroot).eq_orderOf.symm
  have hP : ∀ q, q.Prime → q ∣ (eval (2:ℤ) (cyclotomic n ℤ)).natAbs →
      q ∣ n ∧ (∀ t, t.Prime → t ∣ n → t ≤ q) ∧
        (eval (2:ℤ) (cyclotomic n ℤ)).natAbs.factorization q ≤ 1 := by
    intro q hq hqN
    have hqn := hall q hq hqN
    have hqΦ : (q:ℤ) ∣ eval (2:ℤ) (cyclotomic n ℤ) := Int.natCast_dvd.2 hqN
    have hq2 : q ≠ 2 := by rintro rfl; exact hodd (by exact_mod_cast hqΦ)
    obtain ⟨h1, h2⟩ := ThreeSourcePrimitive.P_lemma 2 (by norm_num) n q (by omega) hq hq2 hqn hqΦ
    refine ⟨hqn, h1, ?_⟩
    by_contra hf
    push Not at hf
    apply h2
    have : q ^ 2 ∣ (eval (2:ℤ) (cyclotomic n ℤ)).natAbs :=
      (hq.pow_dvd_iff_le_factorization (by omega)).2 hf
    exact Int.natCast_dvd.2 (by exact_mod_cast this)
  have hle := le_of_prime_factors _ n 1 hN1 (by omega) hP
  rw [pow_one] at hle
  obtain ⟨q0, hq0, hq0N⟩ := Nat.exists_prime_and_dvd hN1.ne'
  obtain ⟨hq0n, -, -⟩ := hP q0 hq0 hq0N
  have hq02 : q0 ≠ 2 := by
    rintro rfl; exact hodd (by exact_mod_cast (Int.natCast_dvd.2 hq0N))
  have hrp : (n.primeFactors.sup id).Prime := prime_maxPF n (by omega)
  have hr3 : 3 ≤ n.primeFactors.sup id := by
    have := le_maxPF (by omega) hq0 hq0n
    have := hq0.two_le
    omega
  set r := n.primeFactors.sup id with hr
  obtain ⟨s, m, hrm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : n ≠ 0) r (by omega)
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hnm; omega
    · exact h
  have hs : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · exfalso
      have hrn : r ∣ n := hr ▸ maxPF_dvd (show 1 < n by omega)
      rw [h, pow_zero, one_mul] at hnm; rw [hnm] at hrn; exact hrm hrn
    · exact h
  have LB := lower_bound r s m hrp hs hm hrm (2:ℂ) (by norm_num)
  rw [← hnm, cyc_two_complex] at LB
  have h2n : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [h2n] at LB
  have hφ : Nat.totient m ≠ 0 := (Nat.totient_pos.2 hm).ne'
  have hrR : (3:ℝ) ≤ r := by exact_mod_cast hr3
  have key : (r:ℝ) < ((eval (2:ℤ) (cyclotomic n ℤ)).natAbs : ℝ) := by
    apply conclude _ _ _ _ _ (by positivity) LB
    rcases (by omega : s = 1 ∨ 2 ≤ s) with hs1 | hs2
    · subst hs1
      simp only [Nat.sub_self, pow_zero, pow_one]
      rcases (by omega : r = 3 ∨ 4 ≤ r) with hr3' | hr4
      · have hm3 : 3 ≤ m := by rw [hr3', pow_one] at hnm; omega
        have hφ2 := totient_ge_two m hm3
        apply pow_ineq _ _ (23 / 10) _ _ hφ (by norm_num) (by norm_num)
        · rw [hr3']; norm_num
        · rw [hr3']
          calc ((3:ℕ):ℝ) ≤ (23/10) ^ 2 := by norm_num
            _ ≤ _ := pow_le_pow_right₀ (by norm_num) hφ2
      · apply pow_ineq _ _ r _ _ hφ (by norm_num) (by positivity)
        · have := grow3 r hr4
          have : ((3 * r + 1 : ℕ) : ℝ) < ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast this
          push_cast at this
          linarith
        · exact le_self_pow₀ (by linarith) hφ
    · have hu : (14 / 5 : ℝ) ≤ 2 ^ (r ^ (s - 1)) := by
        have h1 : 3 ≤ r ^ (s - 1) :=
          le_trans hr3 (Nat.le_self_pow (by omega) r)
        calc (14 / 5 : ℝ) ≤ 2 ^ 3 := by norm_num
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) h1
      apply pow_ineq _ _ r _ _ hφ (by positivity) (by positivity)
      · exact grow _ hu r hr3
      · exact le_self_pow₀ (by linarith) hφ
  have : ((eval (2:ℤ) (cyclotomic n ℤ)).natAbs : ℝ) ≤ r := by exact_mod_cast hle
  linarith


end BinaryPrimitive

/-- Each odd divisor index gives a different prime whose order for the original
base z is divisible by p. This includes z = 2 with an odd exponent. -/
private theorem divisor_count {n z D p Q : ℕ} (pr : p.Prime) (hp : 3 < p) (large : Q < p)
    (zp : z.Prime) (ze : n.factorization z ≠ 0) (oddD : Odd D)
    (div : p*D ∣ n.factorization z) :
    let F := (z ^ n.factorization z + 1).primeFactors.filter
      (fun t => Q < t ∧ 2*p ∣ t-1 ∧ p ∣ orderOf (z : ZMod t))
    D.divisors.card ≤ F.card := by
  classical
  intro F
  obtain ⟨a,ha⟩ := div
  have ap : a ≠ 0 := fun zero => ze (by simpa only [zero, mul_zero] using ha)
  let x := z^a
  have xb : 2 ≤ x := zp.two_le.trans (Nat.le_self_pow ap z)
  have exp : n.factorization z = a*(p*D) := ha.trans (Nat.mul_comm _ _)
  have exists_target (i : D.divisors) : ∃ t ∈ F, orderOf (x : ZMod t) = 2*(p*i.val) := by
    have ip := Nat.pos_of_mem_divisors i.property
    obtain ⟨k,hk⟩ := Nat.dvd_of_mem_divisors i.property
    have ko := (Nat.odd_mul.mp (hk ▸ oddD)).2
    have step : p ≤ p*i.val := Nat.le_mul_of_pos_right _ ip
    have prim : ∃ t, t.Prime ∧ orderOf (x : ZMod t) = 2*(p*i.val) := by
      by_cases big : 3 ≤ x
      · exact ThreeSourcePrimitive.even_order big (by omega)
          ((pr.odd_of_ne_two (by omega)).mul (oddD.of_dvd_nat (Nat.dvd_of_mem_divisors i.property)))
      · have two : x = 2 := by omega
        simpa only [two, Nat.cast_ofNat] using BinaryPrimitive.zsigmondy (2*(p*i.val)) (by omega)
    obtain ⟨t,ht,ord⟩ := prim
    letI : Fact t.Prime := ⟨ht⟩
    have nz : (x : ZMod t) ≠ 0 := by
      intro zero
      rw [zero, orderOf_zero] at ord
      omega
    have rank := ZMod.orderOf_dvd_card_sub_one nz
    rw [ord, ← Nat.mul_assoc] at rank
    have multiple := (dvd_mul_right (2*p) i.val).trans rank
    have low := Nat.le_of_dvd (show 0 < t-1 by have := ht.two_le; omega) multiple
    have charge : p ∣ orderOf (z : ZMod t) := by
      have powDvd := orderOf_pow_dvd (x := (z : ZMod t)) a
      have cast : (x : ZMod t) = (z : ZMod t)^a := Nat.cast_pow z a
      rw [← cast, ord] at powDvd
      exact (dvd_mul_of_dvd_right (dvd_mul_right p i.val) 2).trans powDvd
    have neg : (x : ZMod t)^(p*i.val) = -1 := by
      have sq : (x : ZMod t)^(p*i.val) * (x : ZMod t)^(p*i.val) = 1 := by
        rw [← pow_add, ← two_mul, ← ord, pow_orderOf_eq_one]
      rcases mul_self_eq_one_iff.mp sq with one | minus
      · have dvd := orderOf_dvd_of_pow_eq_one one
        rw [ord] at dvd
        have := Nat.le_of_dvd (by omega) dvd
        omega
      · exact minus
    have hit : t ∣ z^n.factorization z + 1 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [exp, pow_mul z a]
      change ((x^(p*D) + 1 : ℕ) : ZMod t) = 0
      push_cast
      rw [hk, ← Nat.mul_assoc, pow_mul, neg, ko.neg_one_pow, neg_add_cancel]
    exact ⟨t, mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨ht,hit,Nat.succ_ne_zero _⟩,
      by omega, multiple, charge⟩, ord⟩
  choose g prop using exists_target
  let f (i : D.divisors) : F := ⟨g i, (prop i).1⟩
  have inj : Function.Injective f := by
    intro i j eq
    have same : g i = g j := congrArg Subtype.val eq
    have orders := congrArg (fun t : ℕ => orderOf (x : ZMod t)) same
    rw [(prop i).2, (prop j).2] at orders
    apply Subtype.ext
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) (by omega)
  simpa [F] using Fintype.card_le_of_injective f inj

private theorem power_roots {p s r : ℕ} (prime : p.Prime)
    (cop : ¬p ∣ orderOf (s : ZMod r)) (a : ℕ) : ∃ x : ZMod r, x^(p^a) = s := by
  obtain ⟨m,hm⟩ := exists_pow_eq_self_of_coprime ((prime.coprime_iff_not_dvd.mpr cop).pow_left a)
  exact ⟨(s : ZMod r)^m, by simpa only [← pow_mul, Nat.mul_comm m] using hm⟩

private theorem shared_exponent {r s e p : ℕ} (prime : p.Prime) (np : p ≠ 2)
    (hit : r ∣ 1+s^e) (shares : p ∣ orderOf (s : ZMod r)) : p ∣ e := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hit
  push_cast at hz
  have neg : (s : ZMod r)^e = -1 := by linear_combination hz
  have square : (s : ZMod r)^(2*e) = 1 := by rw [Nat.mul_comm, pow_mul, neg]; norm_num
  exact (prime.dvd_mul.mp (shares.trans (orderOf_dvd_of_pow_eq_one square))).resolve_left
    (fun h => np ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h))


private theorem repeated_budget {q p B : ℕ} {S : Finset ℕ}
    (three : 3 ∈ S) (qs : q ∈ S) (q3 : q ≠ 3) (bound : S.card ≤ B) :
    (S.filter (fun t => max q 3 < t ∧ 2*p ∣ t-1)).card + 2 ≤ B := by
  let C := S.filter (fun t => max q 3 < t ∧ 2*p ∣ t-1)
  have no3 : 3 ∉ C := fun h => (not_lt_of_ge (le_max_right q 3)) (mem_filter.mp h).2.1
  have noq : q ∉ C := fun h => (not_lt_of_ge (le_max_left q 3)) (mem_filter.mp h).2.1
  have sub : insert q (insert 3 C) ⊆ S := insert_subset qs (insert_subset three (filter_subset ..))
  have count := (card_le_card sub).trans bound
  rw [card_insert_of_notMem (fun h => (mem_insert.mp h).elim q3 noq), card_insert_of_notMem no3] at count
  exact count


/-- The second base has order prime to p at r. -/
def H1 : Prop :=
  ∀ (q B W : ℕ) (f m : ℕ → ℕ) (M : ℕ), StrictMono f → (∀ j, (f j).Prime) →
    (∀ j, f (j+1)+1 = m j*f j) → (∀ j, m j ≤ M) →
    (∀ i j, f i ∣ f (j+1)+1 → i=j) →
    (∀ N : ℕ, ∃ j ≥ N, 8 ≤ m j) →
    (∀ N : ℕ, ∃ j ≥ N, 3 ∣ m j) →
    ∃ k A T : ℕ, ∀ n : ℕ,
      let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
      let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
      let L := P.filter (fun z => ∀ c∈P, ¬c∣z+1)
      let U := L.filter (fun z => z≤10000*(W+1))
      Erdos1052.IsUnitaryPerfect n → 3∈S → q∈S → q≠3 → S.card≤B →
      L.card ≤ W → (5≤U.card ∧ (5∈U ∨ 7≤U.card) ∧ (7∈U ∨ 6≤U.card)) → A < n.factorization 2 → (∀ j≤k, f j∈P) →
      ∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), ∀ u r : ℕ, Odd u → n.factorization 3=d*u →
      r.Prime → max (10001*(W+1)) (max M q) < r → orderOf (3:ZMod r) = 2*n.factorization 3 →
      r∣1+3^n.factorization 3 →
      (u.divisors.erase 1).card + (3^d+1).primeFactors.card ≤ B+W+1 → 3≤S.card → r∈S →
      ∀ s ∈ n.primeFactors, s ≠ 3 → (∀ j < k, s ≠ f (j+1)) → r ∣ 1 + s^n.factorization s →
      ∀ p ∈ u.primeFactors, max q 3 < p →
      let C := S.filter (fun t => max q 3 < t ∧ 2*p ∣ t-1)
      let I := C.filter (fun t => t ∣ 1 + 3^n.factorization 3 ∧ t ∣ 1 + s^n.factorization s ∧
        p ∣ orderOf (3 : ZMod t) ∧ p ∣ orderOf (s : ZMod t))
      r ∈ C → C.card + 2 ≤ B →
      (∀ D : ℕ, Odd D → p*D ∣ n.factorization 3 → D.divisors.card ≤ C.card + W) →
      (∀ D E : ℕ, Odd D → Odd E → p*D ∣ n.factorization 3 → p*E ∣ n.factorization s →
        D.divisors.card + E.divisors.card ≤ C.card + W + I.card) →
      ¬ p ∣ orderOf (s : ZMod r) →
      (∀ j : ℕ, ∃ x : ZMod r, x^(p^j) = s) → I.card < C.card → p ≤ T

/-- Both base orders at r are divisible by p. -/
def H2 : Prop :=
  ∀ (q B W : ℕ) (f m : ℕ → ℕ) (M : ℕ), StrictMono f → (∀ j, (f j).Prime) →
    (∀ j, f (j+1)+1 = m j*f j) → (∀ j, m j ≤ M) →
    (∀ i j, f i ∣ f (j+1)+1 → i=j) →
    (∀ N : ℕ, ∃ j ≥ N, 8 ≤ m j) →
    (∀ N : ℕ, ∃ j ≥ N, 3 ∣ m j) →
    ∃ k A T : ℕ, ∀ n : ℕ,
      let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
      let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
      let L := P.filter (fun z => ∀ c∈P, ¬c∣z+1)
      let U := L.filter (fun z => z≤10000*(W+1))
      Erdos1052.IsUnitaryPerfect n → 3∈S → q∈S → q≠3 → S.card≤B →
      L.card ≤ W → (5≤U.card ∧ (5∈U ∨ 7≤U.card) ∧ (7∈U ∨ 6≤U.card)) → A < n.factorization 2 → (∀ j≤k, f j∈P) →
      ∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), ∀ u r : ℕ, Odd u → n.factorization 3=d*u →
      r.Prime → max (10001*(W+1)) (max M q) < r → orderOf (3:ZMod r) = 2*n.factorization 3 →
      r∣1+3^n.factorization 3 →
      (u.divisors.erase 1).card + (3^d+1).primeFactors.card ≤ B+W+1 → 3≤S.card → r∈S →
      ∀ s ∈ n.primeFactors, s ≠ 3 → (∀ j < k, s ≠ f (j+1)) → r ∣ 1 + s^n.factorization s →
      ∀ p ∈ u.primeFactors, max q 3 < p →
      let C := S.filter (fun t => max q 3 < t ∧ 2*p ∣ t-1)
      let I := C.filter (fun t => t ∣ 1 + 3^n.factorization 3 ∧ t ∣ 1 + s^n.factorization s ∧
        p ∣ orderOf (3 : ZMod t) ∧ p ∣ orderOf (s : ZMod t))
      r ∈ C → C.card + 2 ≤ B →
      (∀ D : ℕ, Odd D → p*D ∣ n.factorization 3 → D.divisors.card ≤ C.card + W) →
      (∀ D E : ℕ, Odd D → Odd E → p*D ∣ n.factorization 3 → p*E ∣ n.factorization s →
        D.divisors.card + E.divisors.card ≤ C.card + W + I.card) →
      p ∣ orderOf (s : ZMod r) → p ∣ n.factorization s → (s = 2 ∨ s ∈ S) → r ∈ I → p ≤ T

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R1_H1_R1.H2 := by
  classical
  intro first second q B W f m M mono primes edges bounded unique high recurrent
  obtain ⟨k₁,A₁,T₁,h₁⟩ := first q B W f m M mono primes edges bounded unique high recurrent
  obtain ⟨k₂,A₂,T₂,h₂⟩ := second q B W f m M mono primes edges bounded unique high recurrent
  refine ⟨max k₁ k₂, max A₁ A₂, max (max q 3) (max T₁ T₂), ?_⟩
  intro n S P L U hn three qs q3 sc leaves small big chain d hd u r odd exp
    rp large ord hit budget count rs supplier p pm
  by_cases away : max q 3 < p
  · obtain ⟨s,sm,s3,off,source⟩ := supplier
    let C := S.filter (fun t => max q 3 < t ∧ 2*p ∣ t-1)
    let I := C.filter (fun t => t ∣ 1 + 3^n.factorization 3 ∧ t ∣ 1 + s^n.factorization s ∧
      p ∣ orderOf (3 : ZMod t) ∧ p ∣ orderOf (s : ZMod t))
    have rc : max q 3 < r := by omega
    have pp := Nat.prime_of_mem_primeFactors pm
    have pd := Nat.dvd_of_mem_primeFactors pm
    have hp : 3 < p := (le_max_right q 3).trans_lt away
    have de : p ∣ n.factorization 3 := exp ▸ dvd_mul_of_dvd_right pd d
    have rank3 : p ∣ orderOf (3 : ZMod r) := ord ▸ dvd_mul_of_dvd_right de 2
    have double : 2*p ∣ r-1 := by
      letI : Fact r.Prime := ⟨rp⟩
      have nz : (3 : ZMod r) ≠ 0 := by
        change ((3 : ℕ) : ZMod r) ≠ 0
        intro eq
        have := Nat.le_of_dvd (by decide : 0 < 3) ((ZMod.natCast_eq_zero_iff _ _).mp eq)
        omega
      have dv := ZMod.orderOf_dvd_card_sub_one nz
      rw [ord] at dv
      exact (Nat.mul_dvd_mul_left 2 de).trans dv
    have rC : r ∈ C := mem_filter.mpr ⟨rs,rc,double⟩
    have cap : C.card+2 ≤ B := repeated_budget three qs q3 sc
    have estimates := target_counts (p := p) (q := q) hn three leaves
    have n3 : n.factorization 3 ≠ 0 := Finsupp.mem_support_iff.mp (mem_filter.mp three).1
    have ns : n.factorization s ≠ 0 := Finsupp.mem_support_iff.mp sm
    have outside (dv : p ∣ n.factorization s) : s ∈ n.primeFactors \ P := by
      refine mem_sdiff.mpr ⟨sm,fun hs => ?_⟩
      rw [(mem_filter.mp hs).2.2] at dv
      exact pp.ne_one (Nat.dvd_one.mp dv)
    have single (D : ℕ) (od : Odd D) (dv : p*D ∣ n.factorization 3) : D.divisors.card ≤ C.card+W :=
      (divisor_count pp hp away Nat.prime_three n3 od dv).trans estimates.1
    have both (D E : ℕ) (od : Odd D) (oe : Odd E)
        (dv : p*D ∣ n.factorization 3) (ev : p*E ∣ n.factorization s) :
        D.divisors.card + E.divisors.card ≤ C.card + W + I.card := by
      have a := divisor_count pp hp away Nat.prime_three n3 od dv
      have b := divisor_count pp hp away (Nat.prime_of_mem_primeFactors sm) ns oe ev
      exact (Nat.add_le_add a b).trans (estimates.2 s (outside ((dvd_mul_right p E).trans ev)) s3)
    by_cases share : p ∣ orderOf (s : ZMod r)
    · have pe := shared_exponent pp (by omega) source share
      have kind : s = 2 ∨ s ∈ S := by
        by_cases two : s = 2
        · exact Or.inl two
        · exact Or.inr (mem_filter.mpr ⟨sm,two,fun one =>
            (mem_sdiff.mp (outside pe)).2 (mem_filter.mpr ⟨sm,two,one⟩)⟩)
      have rI : r ∈ I := mem_filter.mpr ⟨rC,hit,source,rank3,share⟩
      have bound := h₂ n hn three qs q3 sc leaves small (by omega)
        (fun j hj => chain j (hj.trans (le_max_right _ _))) d hd u r odd exp rp large ord hit budget
        count rs s sm s3 (fun j hj => off j (hj.trans_le (le_max_right _ _))) source
        p pm away rC cap single both share pe kind rI
      omega
    · have rnot : r ∉ I := fun h => share (mem_filter.mp h).2.2.2.2
      have sub : I ⊆ C.erase r := by
        intro t ht
        exact mem_erase.mpr ⟨fun eq => rnot (eq ▸ ht), (mem_filter.mp ht).1⟩
      have lt : I.card < C.card := by
        have h := card_le_card sub
        rw [card_erase_of_mem rC] at h
        have pos := card_pos.mpr ⟨r,rC⟩
        omega
      have bound := h₁ n hn three qs q3 sc leaves small (by omega)
        (fun j hj => chain j (hj.trans (le_max_left _ _))) d hd u r odd exp rp large ord hit budget
        count rs s sm s3 (fun j hj => off j (hj.trans_le (le_max_left _ _))) source
        p pm away rC cap single both share (power_roots pp share) lt
      omega
  · exact (le_of_not_gt away).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R1_H1_R1_H2_R1

