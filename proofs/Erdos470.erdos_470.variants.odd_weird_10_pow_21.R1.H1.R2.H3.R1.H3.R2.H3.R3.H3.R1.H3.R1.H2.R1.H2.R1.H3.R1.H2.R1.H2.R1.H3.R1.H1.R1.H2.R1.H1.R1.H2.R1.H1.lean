import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1

namespace Erdos470H1Proof

open Finset

/-! ### Part 1: Basic `sigmaPE` and divisor sum lemmas -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp only [sigmaPE]; exact Nat.le_add_left _ _

private lemma sigmaPE_ge_add_one (p : ℕ) {e : ℕ} (he : 1 ≤ e) : p ^ e + 1 ≤ sigmaPE p e := by
  induction e with
  | zero => omega
  | succ e ih =>
    cases e with
    | zero => simp [sigmaPE]
    | succ e =>
      have hpos := sigmaPE_pos p (e + 1)
      change p ^ (e + 2) + 1 ≤ sigmaPE p (e + 1) + p ^ (e + 2)
      omega

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, sum_range_succ, ih]

private lemma sigmaPE_mul_sub_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    simp only [sigmaPE]
    have h1 : (sigmaPE p e + p ^ (e + 1)) * (p - 1) + 1 =
        (sigmaPE p e * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by ring
    rw [h1, ih]
    have h2 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h2, show 1 + (p - 1) = p by omega, ← pow_succ]

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p * p ^ e := by
  have h := sigmaPE_mul_sub_add_one hp e
  rw [pow_succ'] at h
  omega

private lemma sigmaPE_mul_sub_lt_of_le {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < p ^ e * b := by
  have h1 := sigmaPE_mul_sub_lt (by omega : 1 ≤ p) e
  have h2 : (b - 1) * p ≤ b * (p - 1) := by
    have ha : (b - 1) * p + p = b * p := by
      have : b - 1 + 1 = b := by omega
      calc (b - 1) * p + p = (b - 1 + 1) * p := by ring
        _ = b * p := by rw [this]
    have hc : b * (p - 1) + b = b * p := by
      have : p - 1 + 1 = p := by omega
      calc b * (p - 1) + b = b * (p - 1 + 1) := by ring
        _ = b * p := by rw [this]
    omega
  have h3 : (sigmaPE p e * (b - 1)) * p < (p ^ e * b) * p := by
    calc (sigmaPE p e * (b - 1)) * p
        = sigmaPE p e * ((b - 1) * p) := by ring
      _ ≤ sigmaPE p e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = b * (sigmaPE p e * (p - 1)) := by ring
      _ < b * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = (p ^ e * b) * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma sigmaPE_mod_three_of_one {p : ℕ} (hp : p % 3 = 1) (e : ℕ) :
    sigmaPE p e % 3 = (e + 1) % 3 := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    have hpow : p ^ (e + 1) % 3 = 1 := by
      rw [Nat.pow_mod, hp, one_pow]; decide
    rw [sigmaPE, Nat.add_mod, ih, hpow]
    omega

private lemma sigmaPE_mod_three_of_two {p : ℕ} (hp : p % 3 = 2) (e : ℕ) :
    sigmaPE p e % 3 = if e % 2 = 0 then 1 else 0 := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    have hpow : p ^ (e + 1) % 3 = if (e + 1) % 2 = 0 then 1 else 2 := by
      rw [Nat.pow_mod, hp]
      have : ∀ k, (2 ^ k) % 3 = if k % 2 = 0 then 1 else 2 := by
        intro k
        induction k with
        | zero => decide
        | succ k ihk =>
          rw [pow_succ, Nat.mul_mod, ihk]
          split_ifs <;> omega
      exact this (e + 1)
    rw [sigmaPE, Nat.add_mod, ih, hpow]
    split_ifs <;> omega

private lemma sigmaPE_seven_mod_five (b : ℕ) :
    sigmaPE 7 b % 5 = match b % 4 with | 0 => 1 | 1 => 3 | 2 => 2 | _ => 0 := by
  have hpow : ∀ k, 7 ^ k % 5 = match k % 4 with | 0 => 1 | 1 => 2 | 2 => 4 | _ => 3 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with h | h | h | h <;>
        simp [h, show (k + 1) % 4 = (k % 4 + 1) % 4 by omega]
  induction b with
  | zero => decide
  | succ b ih =>
    rw [sigmaPE, Nat.add_mod, ih, hpow (b + 1)]
    rcases (show b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 by omega) with h | h | h | h <;>
      simp [h, show (b + 1) % 4 = (b % 4 + 1) % 4 by omega]

private lemma coprime_pow_of_lt {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p < q) :
    Nat.Coprime (p ^ a) (q ^ b) :=
  ((Nat.coprime_primes hp hq).mpr (by omega)).pow a b

private lemma odd_prime_ge_53 {p : ℕ} (hp : p.Prime) (h49 : 49 ≤ p) : 53 ≤ p := by
  by_contra hlt
  have : p = 49 ∨ p = 50 ∨ p = 51 ∨ p = 52 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> norm_num at hp

private lemma weird_not_subset_sum {n : ℕ} (hw : n.Weird)
    (T : Finset ℕ) (hT : T ⊆ n.divisors) (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n)
    (hsmall : (∑ d ∈ n.divisors, d) - 2 * n < n) : False := by
  have hab : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hw.1
  have hn_not : n ∉ T := by
    intro hmem
    have hle : n ≤ ∑ d ∈ T, d := single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hmem
    omega
  have hcomp_sum : ∑ d ∈ n.divisors \ T, d = 2 * n := by
    have hsd := sum_sdiff hT (f := fun d => d)
    omega
  have hn_pos : 0 < n := by omega
  have hn_mem : n ∈ n.divisors \ T :=
    mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, hn_pos.ne'⟩, hn_not⟩
  let S := (n.divisors \ T).erase n
  have hS_sub : S ⊆ n.properDivisors := by
    intro d hd
    have hne : d ≠ n := ne_of_mem_erase hd
    have hdiv : d ∈ n.divisors := (mem_sdiff.mp (mem_of_mem_erase hd)).1
    exact Nat.mem_properDivisors.mpr ⟨(Nat.mem_divisors.mp hdiv).1,
      lt_of_le_of_ne (Nat.le_of_dvd hn_pos (Nat.mem_divisors.mp hdiv).1) hne⟩
  have hS_sum : ∑ d ∈ S, d = n := by
    have h := sum_erase_add _ (fun d => d) hn_mem
    change (∑ d ∈ S, d) + n = ∑ d ∈ n.divisors \ T, d at h
    omega
  exact hw.2 ⟨hn_pos, S, hS_sub, hS_sum⟩

/-! ### Part 2: Coverage predicate and lifting lemmas (gap set `{2, 14, 17}`) -/

private def IsGap (z : ℕ) : Prop := z = 2 ∨ z = 14 ∨ z = 17

private def Cov (D : Finset ℕ) (U : ℕ) : Prop :=
  ∀ z ≤ U, ¬ IsGap z → ∃ T ⊆ D, ∑ d ∈ T, d = z

private def maskOf (ds : List ℕ) : ℕ :=
  ds.foldl (fun m d => m ||| (m <<< d)) 1

private lemma testBit_foldl_nodup (ds : List ℕ) (hnd : ds.Nodup) (m : ℕ) (S : Finset ℕ)
    (hdisj : ∀ d ∈ ds, d ∉ S)
    (hm : ∀ z, m.testBit z = true → ∃ T ⊆ S, ∑ x ∈ T, x = z)
    (z : ℕ) (hz : (ds.foldl (fun acc d => acc ||| (acc <<< d)) m).testBit z = true) :
    ∃ T ⊆ S ∪ ds.toFinset, ∑ x ∈ T, x = z := by
  induction ds generalizing m S with
  | nil =>
    simp only [List.foldl_nil, List.toFinset_nil, union_empty] at hz ⊢
    exact hm z hz
  | cons d ds ih =>
    rw [List.nodup_cons] at hnd
    have hd_notS : d ∉ S := hdisj d (List.mem_cons_self ..)
    have hstep : ∀ w, (m ||| (m <<< d)).testBit w = true →
        ∃ T ⊆ insert d S, ∑ x ∈ T, x = w := by
      intro w hw
      rw [Nat.testBit_or, Bool.or_eq_true] at hw
      rcases hw with h1 | h2
      · obtain ⟨T, hTS, hTsum⟩ := hm w h1
        exact ⟨T, hTS.trans (subset_insert d S), hTsum⟩
      · rw [Nat.testBit_shiftLeft] at h2
        by_cases hdw : d ≤ w
        · have hw' : m.testBit (w - d) = true := by
            simp only [decide_eq_true hdw, Bool.true_and] at h2; exact h2
          obtain ⟨T, hTS, hTsum⟩ := hm (w - d) hw'
          have hdT : d ∉ T := fun hd => hd_notS (hTS hd)
          refine ⟨insert d T, insert_subset_insert d hTS, ?_⟩
          rw [sum_insert hdT, hTsum]; omega
        · simp [hdw] at h2
    have hdisj' : ∀ x ∈ ds, x ∉ insert d S := by
      intro x hx
      simp only [mem_insert, not_or]
      exact ⟨fun h => hnd.1 (h ▸ hx), hdisj x (List.mem_cons_of_mem d hx)⟩
    obtain ⟨T, hTsub, hTsum⟩ := ih hnd.2 (m ||| (m <<< d)) (insert d S) hdisj' hstep hz
    refine ⟨T, ?_, hTsum⟩
    intro x hx
    have := hTsub hx
    simp only [mem_union, mem_insert, List.toFinset_cons] at this ⊢
    tauto

private lemma base525_mask_ok :
    (List.range 15).all (fun b =>
      (List.range 30).all (fun j =>
        let z := 30 * b + j
        z == 2 || z == 14 || z == 17 ||
        (maskOf [1, 3, 5, 7, 15, 21, 25, 35, 75, 105, 175, 525]).testBit z)) = true := by
  decide

private lemma base525_divisors :
    (3 * 5 ^ 2 * 7 : ℕ).divisors =
      ([1, 3, 5, 7, 15, 21, 25, 35, 75, 105, 175, 525] : List ℕ).toFinset := by
  decide

private lemma cov_base525 : Cov (3 * 5 ^ 2 * 7 : ℕ).divisors 449 := by
  intro z hz hng
  have hmem := List.all_eq_true.mp
    (List.all_eq_true.mp base525_mask_ok (z / 30) (List.mem_range.mpr (by omega)))
    (z % 30) (List.mem_range.mpr (Nat.mod_lt z (by decide)))
  rw [show 30 * (z / 30) + z % 30 = z by omega] at hmem
  simp only [Bool.or_eq_true, beq_iff_eq] at hmem
  have hbit : (maskOf [1, 3, 5, 7, 15, 21, 25, 35, 75, 105, 175, 525]).testBit z = true := by
    rcases hmem with ((h | h) | h) | h
    · exact absurd (Or.inl h) hng
    · exact absurd (Or.inr (Or.inl h)) hng
    · exact absurd (Or.inr (Or.inr h)) hng
    · exact h
  have hbase : ∀ w, (1 : ℕ).testBit w = true → ∃ T ⊆ (∅ : Finset ℕ), ∑ x ∈ T, x = w := by
    intro w hw
    have : w = 0 := by
      cases w with
      | zero => rfl
      | succ w =>
        have hlt : 1 < 2 ^ (w + 1) := by
          calc 1 < 2 := by decide
            _ = 2 ^ 1 := by decide
            _ ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt] at hw
    subst this
    exact ⟨∅, subset_refl _, rfl⟩
  obtain ⟨T, hT, hsum⟩ := testBit_foldl_nodup
    [1, 3, 5, 7, 15, 21, 25, 35, 75, 105, 175, 525] (by decide) 1 ∅ (by simp) hbase z hbit
  rw [empty_union, ← base525_divisors] at hT
  exact ⟨T, hT, hsum⟩

private lemma cov_sum_disjoint {A B : Finset ℕ} {q r x : ℕ}
    (hdisj : ∀ a ∈ A, q * a ∉ B)
    (T₁ : Finset ℕ) (hT₁ : T₁ ⊆ B) (hs₁ : ∑ d ∈ T₁, d = r)
    (T₂ : Finset ℕ) (hT₂ : T₂ ⊆ A) (hs₂ : ∑ d ∈ T₂, d = x) (hq : 0 < q) :
    ∃ T ⊆ B ∪ A.image (q * ·), ∑ d ∈ T, d = r + q * x := by
  have hinj : Function.Injective (q * ·) := fun u v h => Nat.eq_of_mul_eq_mul_left hq h
  let T₂' := T₂.image (q * ·)
  have hdisjT : Disjoint T₁ T₂' := by
    rw [disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hy₂
    exact hdisj a (hT₂ ha) (hT₁ hy₁)
  refine ⟨T₁ ∪ T₂', union_subset_union hT₁ (image_subset_image hT₂), ?_⟩
  rw [sum_union hdisjT, hs₁, sum_image (fun u _ v _ h => hinj h), ← mul_sum, hs₂]

private lemma cov_mul_five_step {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) {U : ℕ} (hU : 449 ≤ U)
    (hcov : Cov (3 * 5 ^ a * 7 ^ b).divisors U) :
    Cov (3 * 5 ^ (a + 1) * 7 ^ b).divisors (5 * U) := by
  set D := (3 * 5 ^ a * 7 ^ b).divisors
  set B := (3 * 7 ^ b).divisors
  set D' := (3 * 5 ^ (a + 1) * 7 ^ b).divisors
  have hposD' : 3 * 5 ^ (a + 1) * 7 ^ b ≠ 0 := by positivity
  have hsubD : D ⊆ D' := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hd).1 ⟨5, by ring⟩, hposD'⟩
  have hsubU : B ∪ D.image (5 * ·) ⊆ D' := by
    intro d hd
    rcases mem_union.mp hd with hB | hI
    · exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hB).1 ⟨5 ^ (a + 1), by ring⟩, hposD'⟩
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hI
      refine Nat.mem_divisors.mpr ⟨?_, hposD'⟩
      have : 3 * 5 ^ (a + 1) * 7 ^ b = 5 * (3 * 5 ^ a * 7 ^ b) := by ring
      rw [this]
      exact Nat.mul_dvd_mul_left 5 (Nat.mem_divisors.mp ht).1
  have hdisj : ∀ t ∈ D, 5 * t ∉ B := by
    intro t _ hmem
    have h5d : 5 ∣ 3 * 7 ^ b := dvd_trans ⟨t, rfl⟩ (Nat.mem_divisors.mp hmem).1
    have hcop : Nat.Coprime 5 (3 * 7 ^ b) :=
      (by decide : Nat.Coprime 5 3).mul_right ((by decide : Nat.Coprime 5 7).pow_right b)
    exact (by decide : ¬ (5 ∣ 1)) (hcop.dvd_of_dvd_mul_right (by simpa using h5d))
  have hrep : ∀ r < 5, ∃ (v : ℕ) (T : Finset ℕ), v ≤ 7 ∧ v % 5 = r ∧ T ⊆ B ∧ ∑ d ∈ T, d = v := by
    intro r hr
    have h37sub : (3 * 7).divisors ⊆ B := by
      intro d hd
      refine Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hd).1 ?_, by positivity⟩
      exact Nat.mul_dvd_mul_left 3 (Nat.pow_dvd_pow 7 hb)
    interval_cases r
    · exact ⟨0, ∅, by omega, by omega, empty_subset _, rfl⟩
    · exact ⟨1, {1}, by omega, by omega,
        singleton_subset_iff.mpr (h37sub (by decide)), by simp⟩
    · exact ⟨7, {7}, by omega, by omega,
        singleton_subset_iff.mpr (h37sub (by decide)), by simp⟩
    · exact ⟨3, {3}, by omega, by omega,
        singleton_subset_iff.mpr (h37sub (by decide)), by simp⟩
    · exact ⟨4, {1, 3}, by omega, by omega,
        (by decide : ({1, 3} : Finset ℕ) ⊆ (3 * 7).divisors).trans h37sub, by decide⟩
  intro z hz hng
  by_cases hzU : z ≤ U
  · obtain ⟨T, hT, hs⟩ := hcov z hzU hng
    exact ⟨T, hT.trans hsubD, hs⟩
  · obtain ⟨v, T₁, hv7, hvm, hT₁, hs₁⟩ := hrep (z % 5) (Nat.mod_lt z (by decide))
    have hvz : v ≤ z := by omega
    set x := (z - v) / 5
    have heq : v + 5 * x = z := by omega
    have hxU : x ≤ U := by omega
    have hx18 : 18 ≤ x := by omega
    have hxng : ¬ IsGap x := by intro hg; rcases hg with h | h | h <;> omega
    obtain ⟨T₂, hT₂, hs₂⟩ := hcov x hxU hxng
    obtain ⟨T, hT, hs⟩ := cov_sum_disjoint hdisj T₁ hT₁ hs₁ T₂ hT₂ hs₂ (by decide)
    exact ⟨T, hT.trans hsubU, by rw [hs, heq]⟩

private lemma cov_mul_seven_step {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) {U : ℕ} (hU : 449 ≤ U)
    (hcov : Cov (3 * 5 ^ a * 7 ^ b).divisors U) :
    Cov (3 * 5 ^ a * 7 ^ (b + 1)).divisors (7 * U) := by
  set D := (3 * 5 ^ a * 7 ^ b).divisors
  set B := (3 * 5 ^ a).divisors
  set D' := (3 * 5 ^ a * 7 ^ (b + 1)).divisors
  have hposD' : 3 * 5 ^ a * 7 ^ (b + 1) ≠ 0 := by positivity
  have hsubD : D ⊆ D' := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hd).1 ⟨7, by ring⟩, hposD'⟩
  have hsubU : B ∪ D.image (7 * ·) ⊆ D' := by
    intro d hd
    rcases mem_union.mp hd with hB | hI
    · exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hB).1 ⟨7 ^ (b + 1), by ring⟩, hposD'⟩
    · obtain ⟨t, ht, rfl⟩ := mem_image.mp hI
      refine Nat.mem_divisors.mpr ⟨?_, hposD'⟩
      have : 3 * 5 ^ a * 7 ^ (b + 1) = 7 * (3 * 5 ^ a * 7 ^ b) := by ring
      rw [this]
      exact Nat.mul_dvd_mul_left 7 (Nat.mem_divisors.mp ht).1
  have hdisj : ∀ t ∈ D, 7 * t ∉ B := by
    intro t _ hmem
    have h7d : 7 ∣ 3 * 5 ^ a := dvd_trans ⟨t, rfl⟩ (Nat.mem_divisors.mp hmem).1
    have hcop : Nat.Coprime 7 (3 * 5 ^ a) :=
      (by decide : Nat.Coprime 7 3).mul_right ((by decide : Nat.Coprime 7 5).pow_right a)
    exact (by decide : ¬ (7 ∣ 1)) (hcop.dvd_of_dvd_mul_right (by simpa using h7d))
  have hrep : ∀ r < 7, ∃ (v : ℕ) (T : Finset ℕ), v ≤ 9 ∧ v % 7 = r ∧ T ⊆ B ∧ ∑ d ∈ T, d = v := by
    intro r hr
    have h35sub : (3 * 5 ^ 2).divisors ⊆ B := by
      intro d hd
      refine Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hd).1 ?_, by positivity⟩
      exact Nat.mul_dvd_mul_left 3 (Nat.pow_dvd_pow 5 ha)
    interval_cases r
    · exact ⟨0, ∅, by omega, by omega, empty_subset _, rfl⟩
    · exact ⟨1, {1}, by omega, by omega, (by decide : ({1} : Finset ℕ) ⊆ (3 * 5 ^ 2).divisors).trans h35sub, by decide⟩
    · exact ⟨9, {1, 3, 5}, by omega, by omega, (by decide : ({1, 3, 5} : Finset ℕ) ⊆ (3 * 5 ^ 2).divisors).trans h35sub, by decide⟩
    · exact ⟨3, {3}, by omega, by omega, (by decide : ({3} : Finset ℕ) ⊆ (3 * 5 ^ 2).divisors).trans h35sub, by decide⟩
    · exact ⟨4, {1, 3}, by omega, by omega, (by decide : ({1, 3} : Finset ℕ) ⊆ (3 * 5 ^ 2).divisors).trans h35sub, by decide⟩
    · exact ⟨5, {5}, by omega, by omega, (by decide : ({5} : Finset ℕ) ⊆ (3 * 5 ^ 2).divisors).trans h35sub, by decide⟩
    · exact ⟨6, {1, 5}, by omega, by omega, (by decide : ({1, 5} : Finset ℕ) ⊆ (3 * 5 ^ 2).divisors).trans h35sub, by decide⟩
  intro z hz hng
  by_cases hzU : z ≤ U
  · obtain ⟨T, hT, hs⟩ := hcov z hzU hng
    exact ⟨T, hT.trans hsubD, hs⟩
  · obtain ⟨v, T₁, hv9, hvm, hT₁, hs₁⟩ := hrep (z % 7) (Nat.mod_lt z (by decide))
    have hvz : v ≤ z := by omega
    set x := (z - v) / 7
    have heq : v + 7 * x = z := by omega
    have hxU : x ≤ U := by omega
    have hx18 : 18 ≤ x := by omega
    have hxng : ¬ IsGap x := by intro hg; rcases hg with h | h | h <;> omega
    obtain ⟨T₂, hT₂, hs₂⟩ := hcov x hxU hxng
    obtain ⟨T, hT, hs⟩ := cov_sum_disjoint hdisj T₁ hT₁ hs₁ T₂ hT₂ hs₂ (by decide)
    exact ⟨T, hT.trans hsubU, by rw [hs, heq]⟩

private lemma cov_357 {a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) :
    Cov (3 * 5 ^ a * 7 ^ b).divisors (449 * 5 ^ (a - 2) * 7 ^ (b - 1)) := by
  have stepA : ∀ k : ℕ, Cov (3 * 5 ^ (2 + k) * 7 ^ 1).divisors (449 * 5 ^ k) := by
    intro k
    induction k with
    | zero => simpa using cov_base525
    | succ k ih =>
      have hU : 449 ≤ 449 * 5 ^ k := Nat.le_mul_of_pos_right 449 (by positivity)
      have h := cov_mul_five_step (by omega) (by omega) hU ih
      have h1 : 5 * (449 * 5 ^ k) = 449 * 5 ^ (k + 1) := by ring
      have h2 : 2 + k + 1 = 2 + (k + 1) := by omega
      rwa [h1, h2] at h
  have stepB : ∀ k : ℕ, Cov (3 * 5 ^ a * 7 ^ (1 + k)).divisors (449 * 5 ^ (a - 2) * 7 ^ k) := by
    intro k
    induction k with
    | zero =>
      have h := stepA (a - 2)
      simpa [show 2 + (a - 2) = a by omega] using h
    | succ k ih =>
      have hU : 449 ≤ 449 * 5 ^ (a - 2) * 7 ^ k := by
        rw [mul_assoc]; exact Nat.le_mul_of_pos_right 449 (by positivity)
      have h := cov_mul_seven_step ha (by omega) hU ih
      have h1 : 7 * (449 * 5 ^ (a - 2) * 7 ^ k) = 449 * 5 ^ (a - 2) * 7 ^ (k + 1) := by ring
      have h2 : 1 + k + 1 = 1 + (k + 1) := by omega
      rwa [h1, h2] at h
  have h := stepB (b - 1)
  rwa [show 1 + (b - 1) = b by omega] at h

private lemma cov_add_layer {D₀ D : Finset ℕ} {U₀ U q : ℕ}
    (h0 : Cov D₀ U₀) (hD : Cov D U)
    (hU0 : 449 ≤ U₀) (hU : U₀ ≤ U) (hq18 : 18 ≤ q) (hqU : 2 * q + 17 ≤ U)
    (hdisj : ∀ d ∈ D₀, q * d ∉ D) :
    Cov (D ∪ D₀.image (q * ·)) (U + q * U₀) := by
  intro z hz hng
  by_cases hzU : z ≤ U
  · obtain ⟨T, hT, hs⟩ := hD z hzU hng
    exact ⟨T, hT.trans subset_union_left, hs⟩
  · have hz18 : 18 ≤ z - 18 := by omega
    by_cases hxU0 : (z - 18) / q ≥ U₀
    · have hy_lo : 18 ≤ z - q * U₀ := by
        have h1 : q * U₀ ≤ q * ((z - 18) / q) := Nat.mul_le_mul_left q hxU0
        have h2 : q * ((z - 18) / q) ≤ z - 18 := Nat.mul_div_le (z - 18) q
        omega
      have hy_hi : z - q * U₀ ≤ U := by omega
      have hng_x : ¬ IsGap U₀ := by intro hg; rcases hg with h | h | h <;> omega
      have hng_y : ¬ IsGap (z - q * U₀) := by intro hg; rcases hg with h | h | h <;> omega
      obtain ⟨T₁, hT₁, hs₁⟩ := hD (z - q * U₀) hy_hi hng_y
      obtain ⟨T₂, hT₂, hs₂⟩ := h0 U₀ le_rfl hng_x
      obtain ⟨T, hT, hs⟩ := cov_sum_disjoint hdisj T₁ hT₁ hs₁ T₂ hT₂ hs₂ (by omega)
      exact ⟨T, hT, by rw [hs]; omega⟩
    · have hxlt : (z - 18) / q < U₀ := Nat.lt_of_not_ge hxU0
      set x := (z - 18) / q
      set y := z - q * x
      have hy_lo : 18 ≤ y := by
        have hmul : q * x ≤ z - 18 := Nat.mul_div_le (z - 18) q
        omega
      have hy_hi : y ≤ q + 17 := by
        have hmod : (z - 18) % q < q := Nat.mod_lt _ (by omega)
        have hdiv : q * x + (z - 18) % q = z - 18 := Nat.div_add_mod (z - 18) q
        omega
      by_cases hgx : IsGap x
      · have hx1 : 1 ≤ x := by rcases hgx with h | h | h <;> omega
        set x' := x - 1
        set y' := z - q * x'
        have hy'_eq : y' = y + q := by
          have : q * x = q * x' + q := by
            have hx' : x = x' + 1 := by omega
            rw [hx']; ring
          omega
        have hx'U0 : x' ≤ U₀ := by omega
        have hng_x' : ¬ IsGap x' := by rcases hgx with h | h | h <;> intro h' <;> rcases h' with h' | h' | h' <;> omega
        have hy'_hi : y' ≤ U := by omega
        have hng_y' : ¬ IsGap y' := by intro h'; rcases h' with h' | h' | h' <;> omega
        obtain ⟨T₁, hT₁, hs₁⟩ := hD y' hy'_hi hng_y'
        obtain ⟨T₂, hT₂, hs₂⟩ := h0 x' hx'U0 hng_x'
        obtain ⟨T, hT, hs⟩ := cov_sum_disjoint hdisj T₁ hT₁ hs₁ T₂ hT₂ hs₂ (by omega)
        exact ⟨T, hT, by rw [hs]; omega⟩
      · have hyU : y ≤ U := by omega
        have hng_y : ¬ IsGap y := by intro h'; rcases h' with h' | h' | h' <;> omega
        obtain ⟨T₁, hT₁, hs₁⟩ := hD y hyU hng_y
        obtain ⟨T₂, hT₂, hs₂⟩ := h0 x hxlt.le hgx
        obtain ⟨T, hT, hs⟩ := cov_sum_disjoint hdisj T₁ hT₁ hs₁ T₂ hT₂ hs₂ (by omega)
        exact ⟨T, hT, by rw [hs]; omega⟩

private lemma cov_mul_coprime_prime_pow {m q e U : ℕ}
    (hm : m ≠ 0) (hq : q.Prime) (hcop : Nat.Coprime q m) (hq18 : 18 ≤ q)
    (hU : 449 ≤ U) (hcov : Cov m.divisors U) (hfit : 2 * q + 17 ≤ U) :
    Cov (m * q ^ e).divisors (U * sigmaPE q e) := by
  have step : ∀ j : ℕ, Cov (m * q ^ j).divisors (U * sigmaPE q j) := by
    intro j
    induction j with
    | zero => simpa [sigmaPE] using hcov
    | succ j ih =>
      have hUj_ge : U ≤ U * sigmaPE q j := Nat.le_mul_of_pos_right U (sigmaPE_pos q j)
      have hqpow18 : 18 ≤ q ^ (j + 1) := by
        calc 18 ≤ q := hq18
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hqfit : 2 * q ^ (j + 1) + 17 ≤ U * sigmaPE q j := by
        cases j with
        | zero => simpa [sigmaPE] using hfit
        | succ k =>
          have h1 : 2 * q ≤ U - 17 := by omega
          have h2 : q ^ (k + 1) ≤ sigmaPE q (k + 1) := sigmaPE_ge_pow q (k + 1)
          have h3 : 17 ≤ 17 * q ^ (k + 1) := Nat.le_mul_of_pos_right 17 (by positivity)
          have h4 : (2 * q) * q ^ (k + 1) ≤ (U - 17) * q ^ (k + 1) :=
            Nat.mul_le_mul_right _ h1
          have h5 : (U - 17) * q ^ (k + 1) + 17 * q ^ (k + 1) = U * q ^ (k + 1) := by
            rw [← add_mul, Nat.sub_add_cancel (by omega)]
          have h6 : U * q ^ (k + 1) ≤ U * sigmaPE q (k + 1) := Nat.mul_le_mul_left U h2
          rw [show q ^ (k + 1 + 1) = q * q ^ (k + 1) by rw [pow_succ']]
          nlinarith
      have hdisj : ∀ d ∈ m.divisors, q ^ (j + 1) * d ∉ (m * q ^ j).divisors := by
        intro d _ hmem
        have hdvd : q ^ (j + 1) ∣ m * q ^ j := dvd_trans ⟨d, rfl⟩ (Nat.mem_divisors.mp hmem).1
        have hcop' : Nat.Coprime (q ^ (j + 1)) m := hcop.pow_left (j + 1)
        have hdvd' : q ^ (j + 1) ∣ q ^ j := hcop'.dvd_of_dvd_mul_left hdvd
        have hle := Nat.le_of_dvd (Nat.pow_pos hq.pos) hdvd'
        have hlt : q ^ j < q ^ (j + 1) := Nat.pow_lt_pow_right hq.one_lt (by omega)
        omega
      have hadd := cov_add_layer hcov ih hU hUj_ge hqpow18 hqfit hdisj
      have hsub : (m * q ^ j).divisors ∪ m.divisors.image (q ^ (j + 1) * ·) ⊆
          (m * q ^ (j + 1)).divisors := by
        intro d hd
        have hpos : m * q ^ (j + 1) ≠ 0 := mul_ne_zero hm (pow_ne_zero _ hq.ne_zero)
        rcases mem_union.mp hd with h1 | h2
        · exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp h1).1
            (Nat.mul_dvd_mul_left m (Nat.pow_dvd_pow q (by omega))), hpos⟩
        · obtain ⟨t, ht, rfl⟩ := mem_image.mp h2
          refine Nat.mem_divisors.mpr ⟨?_, hpos⟩
          rw [mul_comm m (q ^ (j + 1))]
          exact Nat.mul_dvd_mul_left (q ^ (j + 1)) (Nat.mem_divisors.mp ht).1
      intro z hz hng
      have hz' : z ≤ U * sigmaPE q j + q ^ (j + 1) * U := by
        simpa [sigmaPE, mul_add, mul_comm] using hz
      obtain ⟨T, hT, hs⟩ := hadd z hz' hng
      exact ⟨T, hT.trans hsub, hs⟩
  exact step e

/-! ### Part 3: Gap `{2, 14}` elimination via fuel-recursive kernel checker -/

private def primes53_650 : List ℕ :=
  [53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149,
   151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241,
   251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
   359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461,
   463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587,
   593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647]

private lemma primes53_650_pw : primes53_650.Pairwise (· ≤ ·) := by decide
private lemma primes53_650_lo : ∀ x ∈ primes53_650, 53 ≤ x := by decide
private lemma primes53_650_hi : ∀ x ∈ primes53_650, x ≤ 650 := by decide

private lemma mem_primes53_650 {p : ℕ} (hp : p.Prime) (hlo : 53 ≤ p) (hhi : p < 650) :
    p ∈ primes53_650 := by
  have hcheck : (List.range 13).all (fun b =>
      (List.range 50).all (fun j =>
        let n := 50 * b + j
        !(53 ≤ n) || primes53_650.contains n ||
        (List.range 26).any (fun d => 2 ≤ d && d < n && n % d == 0))) = true := by
    decide
  have h := List.all_eq_true.mp
    (List.all_eq_true.mp hcheck (p / 50) (List.mem_range.mpr (by omega)))
    (p % 50) (List.mem_range.mpr (Nat.mod_lt p (by decide)))
  rw [show 50 * (p / 50) + p % 50 = p by omega] at h
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.contains_eq_mem,
    decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (h1 | h2) | ⟨d, _, ⟨hd2, hdp⟩, hdvd⟩
  · exact absurd hlo h1
  · exact h2
  · have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdvd)
    omega

private lemma ratio_mono {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    b * (a - 1) ≤ a * (b - 1) := by
  have h1 : b * (a - 1) + b = b * a := by
    have : a - 1 + 1 = a := by omega
    calc b * (a - 1) + b = b * (a - 1 + 1) := by ring
      _ = b * a := by rw [this]
  have h2 : a * (b - 1) + a = a * b := by
    have : b - 1 + 1 = b := by omega
    calc a * (b - 1) + a = a * (b - 1 + 1) := by ring
      _ = a * b := by rw [this]
  nlinarith

private lemma tailRatio_bound {p q : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) (e : ℕ) :
    sigmaPE q e * (p - 1) < q ^ e * p :=
  sigmaPE_mul_sub_lt_of_le hp hpq e

private lemma pow53_15_ge : 10 ^ 21 ≤ 53 ^ 15 := by decide

private def checkE4ge2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _ => true
  | fuel + 1, s, K, sK, p4, pe4, s4 =>
    if 10 ^ 21 ≤ K * pe4 then true
    else if sK * s4 == 2 * K * pe4 + s then false
    else checkE4ge2 fuel s K sK p4 (pe4 * p4) (s4 + pe4 * p4)

private lemma checkE4ge2_sound (fuel s K sK p4 : ℕ) (hK : 0 < K) (hp4 : 53 ≤ p4) :
    ∀ e4 e : ℕ, e4 ≤ e → e - e4 < fuel → K * p4 ^ e < 10 ^ 21 →
      checkE4ge2 fuel s K sK p4 (p4 ^ e4) (sigmaPE p4 e4) = true →
      sK * sigmaPE p4 e ≠ 2 * K * p4 ^ e + s := by
  induction fuel with
  | zero => intro _ _ _ h; omega
  | succ fuel ih =>
    intro e4 e hle hdist hsz hok
    have hcur_lt : K * p4 ^ e4 < 10 ^ 21 := by
      have hp : p4 ^ e4 ≤ p4 ^ e := Nat.pow_le_pow_right (by omega) hle
      exact lt_of_le_of_lt (Nat.mul_le_mul_left K hp) hsz
    unfold checkE4ge2 at hok
    rw [if_neg (by omega)] at hok
    by_cases heq : (sK * sigmaPE p4 e4 == 2 * K * p4 ^ e4 + s) = true
    · simp only [heq, ↓reduceIte] at hok; cases hok
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hok
      by_cases hbase : e = e4
      · subst hbase; simpa [beq_iff_eq] using heq
      · have hpe : p4 ^ e4 * p4 = p4 ^ (e4 + 1) := by rw [pow_succ]
        rw [hpe] at hok
        have hs : sigmaPE p4 e4 + p4 ^ (e4 + 1) = sigmaPE p4 (e4 + 1) := rfl
        rw [hs] at hok
        exact ih (e4 + 1) e (by omega) (by omega) hsz hok

private def checkK (s K sK p3 nextP : ℕ) : Bool :=
  if 2 * K ≤ sK then true
  else
    let d := 2 * K - sK
    if sK * nextP ≤ 2 * K * (nextP - 1) then true
    else
      let e1ok := ((sK - s) % d != 0) ||
        (let p4 := (sK - s) / d; p4 ≤ p3 || 10 ^ 21 ≤ K * p4)
      let p4 := sK / d + 1
      let e2ok := (p4 ≤ p3) || (10 ^ 21 ≤ K * (p4 * p4)) ||
        checkE4ge2 15 s K sK p4 (p4 * p4) (1 + p4 + p4 * p4)
      e1ok && e2ok

private lemma checkK_sound {s K sK p3 nextP p4 e4 : ℕ}
    (hs : s ≤ 14) (hK : 0 < K) (hsK_lo : 15 ≤ sK)
    (hsK_lt : sK < 2 * K) (hp4_53 : 53 ≤ p4) (hp4_gt : p3 < p4) (hp4_ge : nextP ≤ p4)
    (hnx : 2 ≤ nextP) (he4 : 1 ≤ e4) (hsz : K * p4 ^ e4 < 10 ^ 21)
    (hok : checkK s K sK p3 nextP = true) :
    sK * sigmaPE p4 e4 ≠ 2 * K * p4 ^ e4 + s := by
  unfold checkK at hok
  rw [if_neg (by omega)] at hok
  dsimp only at hok
  set d := 2 * K - sK
  have hd_pos : 0 < d := by omega
  split_ifs at hok with hratio
  · intro heq
    have hlt := tailRatio_bound hnx hp4_ge e4
    have h1 : sK * (sigmaPE p4 e4 * (nextP - 1)) < sK * (p4 ^ e4 * nextP) :=
      Nat.mul_lt_mul_of_pos_left hlt (by omega)
    have h2 : sK * (p4 ^ e4 * nextP) ≤ 2 * K * (nextP - 1) * p4 ^ e4 := by
      calc sK * (p4 ^ e4 * nextP) = (sK * nextP) * p4 ^ e4 := by ring
        _ ≤ (2 * K * (nextP - 1)) * p4 ^ e4 := Nat.mul_le_mul_right _ hratio
    have h3 : (2 * K * p4 ^ e4 + s) * (nextP - 1) ≤ sK * (sigmaPE p4 e4 * (nextP - 1)) := by
      rw [← mul_assoc, heq]
    have h4 : (2 * K * p4 ^ e4) * (nextP - 1) ≤ (2 * K * p4 ^ e4 + s) * (nextP - 1) :=
      Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    have h5 : (2 * K * p4 ^ e4) * (nextP - 1) = 2 * K * (nextP - 1) * p4 ^ e4 := by ring
    omega
  · simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hok
    intro heq
    cases e4 with
    | zero => omega
    | succ e4' =>
      cases e4' with
      | zero =>
        simp only [zero_add, pow_one, sigmaPE] at heq hsz
        have hd_eq : d * p4 = sK - s := by
          have h1 : sK + sK * p4 = 2 * K * p4 + s := by
            have : sK * (1 + p4) = sK + sK * p4 := by ring
            rw [this] at heq; exact heq
          have hsub : d * p4 + sK * p4 = 2 * K * p4 := by
            rw [← add_mul, Nat.sub_add_cancel hsK_lt.le]
          omega
        have hmod : (sK - s) % d = 0 := by rw [← hd_eq, Nat.mul_mod_right]
        have hdiv : (sK - s) / d = p4 := by rw [← hd_eq, Nat.mul_div_cancel_left _ hd_pos]
        rcases hok.1 with hne | hle | hbig
        · exact hne hmod
        · rw [hdiv] at hle; omega
        · rw [hdiv] at hbig; omega
      | succ k =>
        set e := k + 2
        have hsig_split : sigmaPE p4 e = sigmaPE p4 (e - 1) + p4 ^ e := by
          change sigmaPE p4 (k + 2) = sigmaPE p4 (k + 1) + p4 ^ (k + 2)
          rfl
        have hrel : sK * sigmaPE p4 (e - 1) = d * p4 ^ e + s := by
          have h1 : sK * sigmaPE p4 (e - 1) + sK * p4 ^ e = 2 * K * p4 ^ e + s := by
            rw [← mul_add, ← hsig_split, heq]
          have h2 : d * p4 ^ e + sK * p4 ^ e = 2 * K * p4 ^ e := by
            rw [← add_mul, Nat.sub_add_cancel hsK_lt.le]
          linarith
        have hlo : sK < d * p4 := by
          have hge := sigmaPE_ge_add_one p4 (show 1 ≤ e - 1 by omega)
          have h1 : sK * p4 ^ (e - 1) + sK ≤ d * p4 ^ e + s := by
            have := Nat.mul_le_mul_left sK hge
            rw [mul_add, mul_one] at this
            omega
          have h2 : sK * p4 ^ (e - 1) < d * p4 ^ e := by omega
          have hpe : p4 ^ e = p4 * p4 ^ (e - 1) := by
            have : e = (e - 1) + 1 := by omega
            conv_lhs => rw [this, pow_succ']
          rw [hpe] at h2
          have h3 : sK * p4 ^ (e - 1) < (d * p4) * p4 ^ (e - 1) := by linarith
          exact Nat.lt_of_mul_lt_mul_right h3
        have hhi : d * p4 < sK + d := by
          have hlt := sigmaPE_mul_sub_add_one (by omega : 1 ≤ p4) (e - 1)
          have he1 : e - 1 + 1 = e := by omega
          rw [he1] at hlt
          have h1 : d * p4 ^ e * (p4 - 1) ≤ (d * p4 ^ e + s) * (p4 - 1) :=
            Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
          have h2 : (d * p4 ^ e + s) * (p4 - 1) = sK * (sigmaPE p4 (e - 1) * (p4 - 1)) := by
            rw [← mul_assoc, hrel]
          have h3 : sK * (sigmaPE p4 (e - 1) * (p4 - 1)) < sK * p4 ^ e :=
            Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
          have h4 : (d * (p4 - 1)) * p4 ^ e < sK * p4 ^ e := by
            have : d * p4 ^ e * (p4 - 1) = (d * (p4 - 1)) * p4 ^ e := by ring
            omega
          have h5 : d * (p4 - 1) < sK := Nat.lt_of_mul_lt_mul_right h4
          have h6 : d * p4 = d * (p4 - 1) + d := by
            have : p4 = (p4 - 1) + 1 := by omega
            conv_lhs => rw [this, mul_add, mul_one]
          omega
        have hp4_eq : sK / d + 1 = p4 := by
          have h1 : sK / d = p4 - 1 := by
            apply Nat.div_eq_of_lt_le
            · have : (p4 - 1) * d = d * p4 - d := by
                have : p4 = (p4 - 1) + 1 := by omega
                have hmul : d * p4 = d * (p4 - 1) + d := by conv_lhs => rw [this, mul_add, mul_one]
                rw [mul_comm]; omega
              omega
            · have : (p4 - 1 + 1) * d = d * p4 := by
                rw [show p4 - 1 + 1 = p4 by omega, mul_comm]
              omega
          omega
        rcases hok.2 with (hle | hbig) | hchk
        · rw [hp4_eq] at hle; omega
        · rw [hp4_eq] at hbig
          have hpow : p4 * p4 ≤ p4 ^ e := by
            rw [← sq]
            exact Nat.pow_le_pow_right (by omega) (by omega)
          have := Nat.mul_le_mul_left K hpow
          omega
        · rw [hp4_eq] at hchk
          have hdist : e - 2 < 15 := by
            by_contra hge
            have h1 : 53 ^ 15 ≤ p4 ^ e := by
              calc 53 ^ 15 ≤ p4 ^ 15 := Nat.pow_le_pow_left hp4_53 15
                _ ≤ p4 ^ e := Nat.pow_le_pow_right (by omega) (by omega)
            have h2 : p4 ^ e ≤ K * p4 ^ e := Nat.le_mul_of_pos_left _ hK
            exact not_lt.mpr (pow53_15_ge.trans (h1.trans h2)) hsz
          have hchk' : checkE4ge2 15 s K sK p4 (p4 ^ 2) (sigmaPE p4 2) = true := by
            simpa [sq, sigmaPE, add_assoc] using hchk
          exact checkE4ge2_sound 15 s K sK p4 hK hp4_53 2 e (by omega) hdist hsz hchk' heq

private def badMod (s sp : ℕ) : Bool :=
  sp % 3 == 0 || sp % 5 == 0 || sp % 47 == 0 || (s == 2 && sp % 7 == 0)

private def nextHead (l : List ℕ) : ℕ :=
  match l with
  | [] => 650
  | x :: _ => x

private def prodN (l : List ℕ) (k : ℕ) : ℕ × ℕ :=
  match k with
  | 0 => (1, 1)
  | k + 1 =>
    let p := nextHead l
    let (a, b) := prodN (l.drop 1) k
    (p * a, (p - 1) * b)

private def checkE3 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _, _, _ => true
  | fuel + 1, s, M3, sM3, p1, p2, p3, nextP, pe3, s3 =>
    if 10 ^ 21 ≤ M3 * pe3 * (p3 + 2) then true
    else
      let okHere :=
        if badMod s s3 || s3 % p1 == 0 || s3 % p2 == 0 then true
        else checkK s (M3 * pe3) (sM3 * s3) p3 nextP
      let mulP := if p3 % 3 == 1 then p3 else p3 * p3
      let pe' := pe3 * mulP
      let s' := if p3 % 3 == 1 then s3 + pe' else s3 + pe3 * p3 + pe'
      okHere && checkE3 fuel s M3 sM3 p1 p2 p3 nextP pe' s'

private def align16 (x : ℕ) : ℕ := x + (7 - x % 6) % 6

private lemma align16_spec {x y : ℕ} (hxy : x ≤ y) (hy : y % 6 = 1) :
    x ≤ align16 x ∧ align16 x % 6 = 1 ∧ align16 x ≤ y := by
  unfold align16; omega

private def checkBin (step : ℕ) (stop ok : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, x => if stop x then true else ok x
  | d + 1, x =>
    if stop x then true
    else
      let mid := x + step * 2 ^ d
      if stop mid then checkBin step stop ok d x
      else checkBin step stop ok d x && checkBin step stop ok d mid

private def checkBinTop (step : ℕ) (stop ok : ℕ → Bool) (d x : ℕ) : Bool :=
  stop (x + step * 2 ^ d) && checkBin step stop ok d x

private lemma checkBin_sound (step : ℕ) (stop ok : ℕ → Bool)
    (hmono : ∀ u v, 2 ≤ u → u ≤ v → stop u = true → stop v = true) (d : ℕ) :
    ∀ x y : ℕ, 2 ≤ x → x ≤ y → y < x + step * 2 ^ d → (y - x) % step = 0 →
      (∀ z, x ≤ z → z ≤ y → stop z = false) →
      checkBin step stop ok d x = true → ok y = true := by
  induction d with
  | zero =>
    intro x y _ hxy hlt hmod hns hok
    have hyx : y = x := by
      simp only [pow_zero, mul_one] at hlt
      by_contra hne
      have hpos : 0 < y - x := by omega
      have hlt_s : y - x < step := by omega
      rw [Nat.mod_eq_of_lt hlt_s] at hmod
      omega
    subst hyx
    unfold checkBin at hok
    rw [hns y le_rfl le_rfl] at hok
    exact hok
  | succ d ih =>
    intro x y hx2 hxy hlt hmod hns hok
    unfold checkBin at hok
    rw [hns x le_rfl hxy] at hok
    simp only [Bool.false_eq_true, ↓reduceIte] at hok
    set mid := x + step * 2 ^ d
    have hlt_top : y < mid + step * 2 ^ d := by
      have : x + step * 2 ^ (d + 1) = mid + step * 2 ^ d := by
        simp only [mid, pow_succ]; ring
      omega
    by_cases hmid : stop mid = true
    · rw [if_pos hmid] at hok
      have hylt : y < mid := by
        by_contra hge
        have hst := hmono _ _ (le_trans hx2 (Nat.le_add_right _ _)) (Nat.le_of_not_lt hge) hmid
        rw [hns y hxy le_rfl] at hst; cases hst
      exact ih x y hx2 hxy hylt hmod hns hok
    · rw [if_neg hmid] at hok
      simp only [Bool.and_eq_true] at hok
      by_cases hylt : y < mid
      · exact ih x y hx2 hxy hylt hmod hns hok.1
      · have hmod' : (y - mid) % step = 0 := by
          have hsub : y - x = step * 2 ^ d + (y - mid) := by omega
          rw [hsub, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod] at hmod
          exact hmod
        exact ih mid y (by omega) (by omega) hlt_top hmod'
          (fun z hzx hzy => hns z (by omega) hzy) hok.2

private lemma checkBinTop_sound (step : ℕ) (stop ok : ℕ → Bool)
    (hmono : ∀ u v, 2 ≤ u → u ≤ v → stop u = true → stop v = true) (d x y : ℕ)
    (hx2 : 2 ≤ x) (hxy : x ≤ y) (hmod : (y - x) % step = 0)
    (hns : ∀ z, x ≤ z → z ≤ y → stop z = false)
    (hok : checkBinTop step stop ok d x = true) : ok y = true := by
  unfold checkBinTop at hok
  simp only [Bool.and_eq_true] at hok
  have hylt : y < x + step * 2 ^ d := by
    by_contra hge
    have hst := hmono _ _ (le_trans hx2 (Nat.le_add_right _ _)) (Nat.le_of_not_lt hge) hok.1
    rw [hns y hxy le_rfl] at hst; cases hst
  exact checkBin_sound step stop ok hmono d x y hx2 hxy hylt hmod hns hok.2

private lemma ratio_stop_mono {M2 sM2 u v : ℕ} (hu : 2 ≤ u) (huv : u ≤ v)
    (h : sM2 * (u * (u + 2)) ≤ 2 * M2 * ((u - 1) * (u + 1))) :
    sM2 * (v * (v + 2)) ≤ 2 * M2 * ((v - 1) * (v + 1)) := by
  have r1 : v * (u - 1) ≤ u * (v - 1) := ratio_mono hu huv
  have r2 : (v + 2) * (u + 1) ≤ (u + 2) * (v + 1) := by
    have := ratio_mono (by omega : 2 ≤ u + 2) (by omega : u + 2 ≤ v + 2)
    simpa [Nat.add_sub_cancel] using this
  have r12 : (v * (v + 2)) * ((u - 1) * (u + 1)) ≤ (u * (u + 2)) * ((v - 1) * (v + 1)) := by
    calc (v * (v + 2)) * ((u - 1) * (u + 1))
        = (v * (u - 1)) * ((v + 2) * (u + 1)) := by ring
      _ ≤ (u * (v - 1)) * ((u + 2) * (v + 1)) := Nat.mul_le_mul r1 r2
      _ = (u * (u + 2)) * ((v - 1) * (v + 1)) := by ring
  have hmul : (sM2 * (v * (v + 2))) * ((u - 1) * (u + 1)) ≤
      (2 * M2 * ((v - 1) * (v + 1))) * ((u - 1) * (u + 1)) := by
    calc (sM2 * (v * (v + 2))) * ((u - 1) * (u + 1))
        = sM2 * ((v * (v + 2)) * ((u - 1) * (u + 1))) := by ring
      _ ≤ sM2 * ((u * (u + 2)) * ((v - 1) * (v + 1))) := Nat.mul_le_mul_left _ r12
      _ = (sM2 * (u * (u + 2))) * ((v - 1) * (v + 1)) := by ring
      _ ≤ (2 * M2 * ((u - 1) * (u + 1))) * ((v - 1) * (v + 1)) := Nat.mul_le_mul_right _ h
      _ = (2 * M2 * ((v - 1) * (v + 1))) * ((u - 1) * (u + 1)) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos (by omega) (by omega))

private lemma ratio3_stop_mono {M1 sM1 u v : ℕ} (hu : 2 ≤ u) (huv : u ≤ v)
    (h : sM1 * (u * (u + 2) * (u + 4)) ≤ 2 * M1 * ((u - 1) * (u + 1) * (u + 3))) :
    sM1 * (v * (v + 2) * (v + 4)) ≤ 2 * M1 * ((v - 1) * (v + 1) * (v + 3)) := by
  have r1 : v * (u - 1) ≤ u * (v - 1) := ratio_mono hu huv
  have r2 : (v + 2) * (u + 1) ≤ (u + 2) * (v + 1) := by
    have := ratio_mono (by omega : 2 ≤ u + 2) (by omega : u + 2 ≤ v + 2)
    simpa [Nat.add_sub_cancel] using this
  have r3 : (v + 4) * (u + 3) ≤ (u + 4) * (v + 3) := by
    have := ratio_mono (by omega : 2 ≤ u + 4) (by omega : u + 4 ≤ v + 4)
    simpa [Nat.add_sub_cancel] using this
  have r123 : (v * (v + 2) * (v + 4)) * ((u - 1) * (u + 1) * (u + 3)) ≤
      (u * (u + 2) * (u + 4)) * ((v - 1) * (v + 1) * (v + 3)) := by
    calc (v * (v + 2) * (v + 4)) * ((u - 1) * (u + 1) * (u + 3))
        = ((v * (u - 1)) * ((v + 2) * (u + 1))) * ((v + 4) * (u + 3)) := by ring
      _ ≤ ((u * (v - 1)) * ((u + 2) * (v + 1))) * ((u + 4) * (v + 3)) :=
          Nat.mul_le_mul (Nat.mul_le_mul r1 r2) r3
      _ = (u * (u + 2) * (u + 4)) * ((v - 1) * (v + 1) * (v + 3)) := by ring
  have hmul : (sM1 * (v * (v + 2) * (v + 4))) * ((u - 1) * (u + 1) * (u + 3)) ≤
      (2 * M1 * ((v - 1) * (v + 1) * (v + 3))) * ((u - 1) * (u + 1) * (u + 3)) := by
    calc (sM1 * (v * (v + 2) * (v + 4))) * ((u - 1) * (u + 1) * (u + 3))
        = sM1 * ((v * (v + 2) * (v + 4)) * ((u - 1) * (u + 1) * (u + 3))) := by ring
      _ ≤ sM1 * ((u * (u + 2) * (u + 4)) * ((v - 1) * (v + 1) * (v + 3))) := Nat.mul_le_mul_left _ r123
      _ = (sM1 * (u * (u + 2) * (u + 4))) * ((v - 1) * (v + 1) * (v + 3)) := by ring
      _ ≤ (2 * M1 * ((u - 1) * (u + 1) * (u + 3))) * ((v - 1) * (v + 1) * (v + 3)) := Nat.mul_le_mul_right _ h
      _ = (2 * M1 * ((v - 1) * (v + 1) * (v + 3))) * ((u - 1) * (u + 1) * (u + 3)) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))

private def checkP3TailE1 (s M2 sM2 p1 p2 start : ℕ) : Bool :=
  let stop := fun x => Nat.ble (sM2 * (x * (x + 2))) (2 * M2 * ((x - 1) * (x + 1))) || Nat.ble (10 ^ 21) (M2 * (x * (x + 2)))
  let ok := fun x =>
    if badMod s (1 + x) || (1 + x) % p1 == 0 || (1 + x) % p2 == 0 then true
    else checkK s (M2 * x) (sM2 * (1 + x)) x (x + 2)
  checkBinTop 6 stop ok 10 start

private def checkP3TailE2 (s M2 sM2 p1 p2 : ℕ) : Bool :=
  let stop := fun x => Nat.ble (sM2 * (x * (x + 2))) (2 * M2 * ((x - 1) * (x + 1))) || Nat.ble (10 ^ 21) (M2 * (x * x * (x + 2)))
  let ok := fun x =>
    if x % 3 == 0 then true
    else checkE3 15 s M2 sM2 p1 p2 x (x + 2) (x * x) (1 + x + x * x)
  checkBinTop 2 stop ok 10 651

private def checkP3List (s M2 sM2 p1 p2 : ℕ) (l : List ℕ) (s1 s2 : ℕ) : Bool :=
  match l with
  | [] => true
  | p3 :: rest =>
    let (pn, pd) := prodN (p3 :: rest) 2
    if sM2 * pn ≤ 2 * M2 * pd then true
    else
      let okHere :=
        if s1 % p3 == 0 || s2 % p3 == 0 then true
        else if p3 % 3 == 1 then
          checkE3 15 s M2 sM2 p1 p2 p3 (nextHead rest) p3 (1 + p3)
        else
          checkE3 15 s M2 sM2 p1 p2 p3 (nextHead rest) (p3 * p3) (1 + p3 + p3 * p3)
      okHere && checkP3List s M2 sM2 p1 p2 rest s1 s2

private def checkP3Tail (s M2 sM2 p1 p2 : ℕ) : Bool :=
  if 10 ^ 21 ≤ M2 * (650 * 652) then true
  else if sM2 * (650 * 650) ≤ 2 * M2 * (649 * 649) then true
  else
    let d2 := 2 * M2 - sM2
    let start := align16 (max 650 (sM2 / d2 + 1))
    checkP3TailE1 s M2 sM2 p1 p2 start &&
    (if 10 ^ 21 ≤ M2 * (650 * 650 * 652) then true
     else checkP3TailE2 s M2 sM2 p1 p2)

private def checkP3 (s M2 sM2 p1 p2 : ℕ) (l : List ℕ) (s1 s2 : ℕ) : Bool :=
  if 2 * M2 ≤ sM2 then true
  else checkP3Tail s M2 sM2 p1 p2 && checkP3List s M2 sM2 p1 p2 l s1 s2

private lemma checkBin_succ_of_and (step : ℕ) (stop ok : ℕ → Bool) (d x : ℕ)
    (h1 : checkBin step stop ok d x = true)
    (h2 : checkBin step stop ok d (x + step * 2 ^ d) = true) :
    checkBin step stop ok (d + 1) x = true := by
  unfold checkBin; split_ifs <;> simp [h1, h2]

private lemma checkBin_of_stop (step : ℕ) (stop ok : ℕ → Bool) (d x : ℕ)
    (h : stop x = true) : checkBin step stop ok d x = true := by
  cases d <;> simp [checkBin, h]

private lemma checkBinTop9_of_5 (step : ℕ) (stop ok : ℕ → Bool) (x : ℕ)
    (c0 : checkBin step stop ok 6 x = true)
    (c1 : checkBin step stop ok 6 (x + step * 64) = true)
    (c2 : checkBin step stop ok 6 (x + step * 128) = true)
    (c3 : checkBin step stop ok 6 (x + step * 192) = true)
    (c4 : checkBin step stop ok 6 (x + step * 256) = true)
    (s5 : stop (x + step * 320) = true)
    (s6 : stop (x + step * 384) = true)
    (s7 : stop (x + step * 448) = true)
    (s8 : stop (x + step * 512) = true) :
    checkBinTop step stop ok 9 x = true := by
  have d7a := checkBin_succ_of_and step stop ok 6 x c0 c1
  have d7b := checkBin_succ_of_and step stop ok 6 (x + step * 128) c2 (by convert c3 using 2; ring)
  have d7c := checkBin_succ_of_and step stop ok 6 (x + step * 256) c4 (by convert checkBin_of_stop step stop ok 6 _ s5 using 2; ring)
  have d7d := checkBin_succ_of_and step stop ok 6 (x + step * 384) (checkBin_of_stop step stop ok 6 _ s6) (by convert checkBin_of_stop step stop ok 6 _ s7 using 2; ring)
  have d8a := checkBin_succ_of_and step stop ok 7 x d7a (by convert d7b using 2; ring)
  have d8b := checkBin_succ_of_and step stop ok 7 (x + step * 256) d7c (by convert d7d using 2; ring)
  have d9 := checkBin_succ_of_and step stop ok 8 x d8a (by convert d8b using 2; ring)
  simp [checkBinTop, s8, d9]

private def p2tStop (M1 sM1 x : ℕ) : Bool :=
  Nat.ble (sM1 * (x * (x + 2) * (x + 4))) (2 * M1 * ((x - 1) * (x + 1) * (x + 3))) ||
    Nat.ble (10 ^ 21) (M1 * (x * (x + 2) * (x + 4)))

private def p2tOk (s M1 sM1 p1 s1 x : ℕ) : Bool :=
  let M2 := M1 * x
  let sM2 := sM1 * (1 + x)
  if 2 * M2 ≤ sM2 || badMod s (1 + x) || (1 + x) % p1 == 0 || s1 % x == 0 then true
  else
    let d2 := 2 * M2 - sM2
    checkP3TailE1 s M2 sM2 p1 x (align16 (max (x + 2) (sM2 / d2 + 1)))

private def checkP2Tail (s M1 sM1 p1 s1 start : ℕ) : Bool :=
  checkBinTop 6 (p2tStop M1 sM1) (p2tOk s M1 sM1 p1 s1) 9 start

private def checkE2 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _, _, _ => true
  | fuel + 1, s, M1, sM1, p1, p2, rest, s1, pe2, s2 =>
    if 10 ^ 21 ≤ M1 * pe2 * (p2 + 2) * (p2 + 4) then true
    else
      let okHere :=
        if badMod s s2 || s2 % p1 == 0 then true
        else checkP3 s (M1 * pe2) (sM1 * s2) p1 p2 rest s1 s2
      let mulP := if p2 % 3 == 1 then p2 else p2 * p2
      let pe' := pe2 * mulP
      let s' := if p2 % 3 == 1 then s2 + pe' else s2 + pe2 * p2 + pe'
      okHere && checkE2 fuel s M1 sM1 p1 p2 rest s1 pe' s'

private def checkP2List (s M1 sM1 p1 : ℕ) (l : List ℕ) (s1 : ℕ) : Bool :=
  match l with
  | [] => true
  | p2 :: rest =>
    let (pn, pd) := prodN (p2 :: rest) 3
    if sM1 * pn ≤ 2 * M1 * pd then true
    else
      let okHere :=
        if s1 % p2 == 0 then true
        else if p2 % 3 == 1 then
          checkE2 15 s M1 sM1 p1 p2 rest s1 p2 (1 + p2)
        else
          checkE2 15 s M1 sM1 p1 p2 rest s1 (p2 * p2) (1 + p2 + p2 * p2)
      okHere && checkP2List s M1 sM1 p1 rest s1

private def checkP2TailAll (s M1 sM1 p1 s1 : ℕ) : Bool :=
  if 10 ^ 21 ≤ M1 * (650 * 652 * 654) then true
  else if sM1 * (650 * 650 * 650) ≤ 2 * M1 * (649 * 649 * 649) then true
  else if 10 ^ 21 ≤ M1 * (650 * 650 * 652 * 654) then
    let d1 := 2 * M1 - sM1
    checkP2Tail s M1 sM1 p1 s1 (align16 (max 650 (sM1 / d1 + 1)))
  else false

private def checkP2 (s M1 sM1 p1 : ℕ) (l : List ℕ) (s1 : ℕ) : Bool :=
  if 2 * M1 ≤ sM1 then true
  else checkP2TailAll s M1 sM1 p1 s1 && checkP2List s M1 sM1 p1 l s1

private def checkE1 : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _ => true
  | fuel + 1, s, M, sM, p1, rest, pe1, s1 =>
    if 10 ^ 21 ≤ M * pe1 * (p1 + 2) * (p1 + 4) * (p1 + 6) then true
    else
      let okHere :=
        if badMod s s1 then true
        else checkP2 s (M * pe1) (sM * s1) p1 rest s1
      let mulP := if p1 % 3 == 1 then p1 else p1 * p1
      let pe' := pe1 * mulP
      let s' := if p1 % 3 == 1 then s1 + pe' else s1 + pe1 * p1 + pe'
      okHere && checkE1 fuel s M sM p1 rest pe' s'

private def checkP1 (s M sM : ℕ) (l : List ℕ) : Bool :=
  match l with
  | [] => decide (sM * (650 * 650 * 650 * 650) ≤ 2 * M * (649 * 649 * 649 * 649))
  | p1 :: rest =>
    let (pn, pd) := prodN (p1 :: rest) 4
    if sM * pn ≤ 2 * M * pd then true
    else
      let okHere :=
        if p1 % 3 == 1 then
          checkE1 15 s M sM p1 rest p1 (1 + p1)
        else
          checkE1 15 s M sM p1 rest (p1 * p1) (1 + p1 + p1 * p1)
      okHere && checkP1 s M sM rest

private def checkABC (s a b c : ℕ) : Bool :=
  let M := 3 * 5 ^ a * 7 ^ b * 47 ^ c
  let sM := 4 * sigmaPE 5 a * sigmaPE 7 b * sigmaPE 47 c
  if badMod s sM then true
  else checkP1 s M sM (primes53_650.filter (fun p => sM % p != 0))

/-! ### Part 4: Soundness of `checkP1` -/

private lemma prodN_ge_of_pairwise {l : List ℕ} (hl : l.Pairwise (· ≤ ·))
    (hlo : ∀ x ∈ l, 2 ≤ x) (hhi : ∀ x ∈ l, x ≤ 650) :
    ∀ (k : ℕ) (qs : List ℕ), qs.length = k →
      qs.Pairwise (· < ·) → (∀ q ∈ qs, nextHead l ≤ q) →
      (∀ q ∈ qs, q < 650 → q ∈ l) →
      (qs.map id).prod * (prodN l k).2 ≤
        (qs.map (fun q => q - 1)).prod * (prodN l k).1 := by
  intro k
  induction k generalizing l with
  | zero =>
    intro qs hlen _ _ _
    have : qs = [] := List.eq_nil_of_length_eq_zero hlen
    subst this; simp [prodN]
  | succ k ih =>
    intro qs hlen hpw hge hmem
    cases qs with
    | nil => simp at hlen
    | cons q qs' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.pairwise_cons] at hpw
      have hq_ge : nextHead l ≤ q := hge q (List.mem_cons_self ..)
      have hhead2 : 2 ≤ nextHead l := by
        cases l with
        | nil => simp [nextHead]
        | cons x xs => exact hlo x (List.mem_cons_self ..)
      have hfirst : q * (nextHead l - 1) ≤ (q - 1) * nextHead l := by
        have := ratio_mono hhead2 hq_ge
        nlinarith
      cases l with
      | nil =>
        have hqs_ge : ∀ r ∈ qs', nextHead ([] : List ℕ) ≤ r := fun r hr => by
          have := hpw.1 r hr; simp [nextHead] at hq_ge ⊢; omega
        have hrest := ih (l := []) (by simp) (by simp) (by simp) qs' hlen hpw.2 hqs_ge
          (fun r hr hrhi => by
            have := hqs_ge r hr; simp [nextHead] at this; omega)
        simp only [List.map_cons, List.prod_cons, id_eq, prodN, List.drop_nil] at hrest ⊢
        calc q * (qs'.map id).prod * ((nextHead [] - 1) * (prodN [] k).2)
            = (q * (nextHead [] - 1)) * ((qs'.map id).prod * (prodN [] k).2) := by ring
          _ ≤ ((q - 1) * nextHead []) * ((qs'.map (fun r => r - 1)).prod * (prodN [] k).1) :=
              Nat.mul_le_mul hfirst hrest
          _ = (q - 1) * (qs'.map (fun r => r - 1)).prod * (nextHead [] * (prodN [] k).1) := by ring
      | cons x xs =>
        rw [List.pairwise_cons] at hl
        have hx_le : ∀ r ∈ qs', nextHead xs ≤ r := by
          intro r hr
          have hqr : q < r := hpw.1 r hr
          by_cases hrhi : r < 650
          · have hrm : r ∈ x :: xs := hmem r (List.mem_cons_of_mem q hr) hrhi
            simp only [List.mem_cons] at hrm
            rcases hrm with rfl | hrxs
            · simp [nextHead] at hq_ge; omega
            · cases xs with
              | nil => simp at hrxs
              | cons y ys =>
                simp only [nextHead, List.mem_cons] at hrxs ⊢
                rcases hrxs with rfl | hrys
                · exact le_rfl
                · exact (List.pairwise_cons.mp hl.2).1 r hrys
          · cases xs with
            | nil => simp [nextHead]; omega
            | cons y ys =>
              simp only [nextHead]
              have := hhi y (List.mem_cons_of_mem x (List.mem_cons_self ..))
              omega
        have hrmem : ∀ r ∈ qs', r < 650 → r ∈ xs := by
          intro r hr hrhi
          have hrm := hmem r (List.mem_cons_of_mem q hr) hrhi
          simp only [List.mem_cons] at hrm
          rcases hrm with rfl | hrxs
          · have := hpw.1 r hr; simp [nextHead] at hq_ge; omega
          · exact hrxs
        have hrest := ih (l := xs) hl.2 (fun y hy => hlo y (List.mem_cons_of_mem x hy))
          (fun y hy => hhi y (List.mem_cons_of_mem x hy)) qs' hlen hpw.2 hx_le hrmem
        simp only [List.map_cons, List.prod_cons, id_eq, prodN, List.drop_succ_cons, List.drop_zero] at hrest ⊢
        calc q * (qs'.map id).prod * ((nextHead (x :: xs) - 1) * (prodN xs k).2)
            = (q * (nextHead (x :: xs) - 1)) * ((qs'.map id).prod * (prodN xs k).2) := by ring
          _ ≤ ((q - 1) * nextHead (x :: xs)) * ((qs'.map (fun r => r - 1)).prod * (prodN xs k).1) :=
              Nat.mul_le_mul hfirst hrest
          _ = (q - 1) * (qs'.map (fun r => r - 1)).prod * (nextHead (x :: xs) * (prodN xs k).1) := by ring

private lemma prod_sigma_lt_prodN {l : List ℕ} (hl : l.Pairwise (· ≤ ·))
    (hlo : ∀ x ∈ l, 2 ≤ x) (hhi : ∀ x ∈ l, x ≤ 650)
    (qs : List (ℕ × ℕ)) (hpw : qs.Pairwise (fun x y => x.1 < y.1))
    (hge : ∀ x ∈ qs, nextHead l ≤ x.1)
    (hmem : ∀ x ∈ qs, x.1 < 650 → x.1 ∈ l)
    (M sM : ℕ)
    (hbd : sM * (prodN l qs.length).1 ≤ 2 * M * (prodN l qs.length).2) :
    sM * (qs.map fun x => sigmaPE x.1 x.2).prod ≤
      2 * M * (qs.map fun x => x.1 ^ x.2).prod := by
  have hps_pw : (qs.map Prod.fst).Pairwise (· < ·) := by rwa [List.pairwise_map]
  have hps_ge : ∀ q ∈ qs.map Prod.fst, nextHead l ≤ q := by
    intro q hq; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq; exact hge x hx
  have hps_mem : ∀ q ∈ qs.map Prod.fst, q < 650 → q ∈ l := by
    intro q hq hqhi; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq; exact hmem x hx hqhi
  have hpr := prodN_ge_of_pairwise hl hlo hhi qs.length (qs.map Prod.fst)
    (by simp) hps_pw hps_ge hps_mem
  have hsig_prod : ∀ ys : List (ℕ × ℕ), (∀ x ∈ ys, 1 ≤ x.1) →
      (ys.map fun x => sigmaPE x.1 x.2).prod * (ys.map fun x => x.1 - 1).prod ≤
        (ys.map fun x => x.1 ^ x.2).prod * (ys.map Prod.fst).prod := by
    intro ys hys
    induction ys with
    | nil => simp
    | cons x ys' ih =>
      have hx := hys x (List.mem_cons_self ..)
      have h1 := (sigmaPE_mul_sub_lt hx x.2).le
      have h2 := ih (fun y hy => hys y (List.mem_cons_of_mem x hy))
      simp only [List.map_cons, List.prod_cons]
      calc sigmaPE x.1 x.2 * (ys'.map fun y => sigmaPE y.1 y.2).prod *
            ((x.1 - 1) * (ys'.map fun y => y.1 - 1).prod)
          = (sigmaPE x.1 x.2 * (x.1 - 1)) *
            ((ys'.map fun y => sigmaPE y.1 y.2).prod * (ys'.map fun y => y.1 - 1).prod) := by ring
        _ ≤ (x.1 * x.1 ^ x.2) *
            ((ys'.map fun y => y.1 ^ y.2).prod * (ys'.map Prod.fst).prod) :=
            Nat.mul_le_mul h1 h2
        _ = x.1 ^ x.2 * (ys'.map fun y => y.1 ^ y.2).prod * (x.1 * (ys'.map Prod.fst).prod) := by ring
  have hqs1 : ∀ x ∈ qs, 1 ≤ x.1 := by
    intro x hx
    have hgx := hge x hx
    cases l with
    | nil => have : 650 ≤ x.1 := hgx; omega
    | cons y ys => have := hlo y (List.mem_cons_self ..); have : y ≤ x.1 := hgx; omega
  have hs1 := hsig_prod qs hqs1
  have hpm1_pos : 0 < (qs.map fun x => x.1 - 1).prod := by
    apply List.prod_pos
    intro v hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    have hgx := hge x hx
    cases l with
    | nil => have : 650 ≤ x.1 := hgx; omega
    | cons y ys => have := hlo y (List.mem_cons_self ..); have : y ≤ x.1 := hgx; omega
  have hpd_pos : 0 < (prodN l qs.length).2 := by
    have hgen : ∀ (m : ℕ) (ll : List ℕ), ll.Pairwise (· ≤ ·) →
        (∀ x ∈ ll, 2 ≤ x) → (∀ x ∈ ll, x ≤ 650) → 0 < (prodN ll m).2 := by
      intro m
      induction m with
      | zero => intro _ _ _ _; simp [prodN]
      | succ m ih =>
        intro ll hpw hlo' hhi'
        simp only [prodN]
        apply Nat.mul_pos
        · cases ll with
          | nil => simp [nextHead]
          | cons y ys => have := hlo' y (List.mem_cons_self ..); simp [nextHead]; omega
        · cases ll with
          | nil => exact ih [] (by simp) (by simp) (by simp)
          | cons y ys =>
            exact ih ys (List.pairwise_cons.mp hpw).2
              (fun z hz => hlo' z (List.mem_cons_of_mem y hz))
              (fun z hz => hhi' z (List.mem_cons_of_mem y hz))
    exact hgen qs.length l hl hlo hhi
  have hmul : sM * (qs.map fun x => sigmaPE x.1 x.2).prod * ((qs.map fun x => x.1 - 1).prod * (prodN l qs.length).2) ≤
      2 * M * (qs.map fun x => x.1 ^ x.2).prod * ((qs.map fun x => x.1 - 1).prod * (prodN l qs.length).2) := by
    simp only [List.map_map, Function.comp_def, id_eq] at hpr hs1 ⊢
    calc sM * (qs.map fun x => sigmaPE x.1 x.2).prod * ((qs.map fun x => x.1 - 1).prod * (prodN l qs.length).2)
        = sM * ((qs.map fun x => sigmaPE x.1 x.2).prod * (qs.map fun x => x.1 - 1).prod) * (prodN l qs.length).2 := by ring
      _ ≤ sM * ((qs.map fun x => x.1 ^ x.2).prod * (qs.map Prod.fst).prod) * (prodN l qs.length).2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs1)
      _ = sM * (qs.map fun x => x.1 ^ x.2).prod * ((qs.map Prod.fst).prod * (prodN l qs.length).2) := by ring
      _ ≤ sM * (qs.map fun x => x.1 ^ x.2).prod * ((qs.map fun x => x.1 - 1).prod * (prodN l qs.length).1) :=
          Nat.mul_le_mul_left _ hpr
      _ = (sM * (prodN l qs.length).1) * (qs.map fun x => x.1 ^ x.2).prod * (qs.map fun x => x.1 - 1).prod := by ring
      _ ≤ (2 * M * (prodN l qs.length).2) * (qs.map fun x => x.1 ^ x.2).prod * (qs.map fun x => x.1 - 1).prod :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hbd)
      _ = 2 * M * (qs.map fun x => x.1 ^ x.2).prod * ((qs.map fun x => x.1 - 1).prod * (prodN l qs.length).2) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos hpm1_pos hpd_pos)

private lemma e_step_sound {p e : ℕ} (hp : p.Prime) (hp53 : 53 ≤ p) (he : 1 ≤ e)
    (hndvd : ¬ 3 ∣ sigmaPE p e) :
    ∃ k : ℕ, e = (if p % 3 = 1 then 1 else 2) + k * (if p % 3 = 1 then 1 else 2) := by
  have hp3 : p % 3 = 1 ∨ p % 3 = 2 := by
    have h0 : p % 3 ≠ 0 := fun h => by
      have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h); omega
    omega
  rcases hp3 with h1 | h2
  · rw [if_pos h1]; exact ⟨e - 1, by omega⟩
  · rw [if_neg (by omega)]
    have hmod := sigmaPE_mod_three_of_two h2 e
    have heven : e % 2 = 0 := by
      by_contra hodd
      rw [if_neg hodd] at hmod
      exact hndvd (Nat.dvd_of_mod_eq_zero hmod)
    exact ⟨(e - 2) / 2, by omega⟩

private lemma advance_sigmaPE {p e : ℕ} (hp1 : p % 3 = 1 ∨ p % 3 = 2) :
    let st := if p % 3 = 1 then 1 else 2
    let mulP := if p % 3 == 1 then p else p * p
    p ^ e * mulP = p ^ (e + st) ∧
    (if p % 3 == 1 then sigmaPE p e + p ^ (e + st)
     else sigmaPE p e + p ^ e * p + p ^ (e + st)) = sigmaPE p (e + st) := by
  rcases hp1 with h | h
  · simp [h, pow_succ, sigmaPE]
  · simp [h, show p % 3 ≠ 1 by omega, pow_add, sigmaPE, sq, mul_assoc]

private lemma nextHead_tail_le {q x : ℕ} {rest : List ℕ}
    (hl : (q :: rest).Pairwise (· ≤ ·)) (hhi : ∀ y ∈ q :: rest, y ≤ 650)
    (hgt : q < x) (hm : x < 650 → x ∈ q :: rest) : nextHead rest ≤ x := by
  by_cases hxh : x < 650
  · have hmem := hm hxh
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | hr
    · omega
    · cases rest with
      | nil => simp at hr
      | cons y ys =>
        simp only [nextHead, List.mem_cons] at hr ⊢
        rcases hr with rfl | hys
        · exact le_rfl
        · exact (List.pairwise_cons.mp (List.pairwise_cons.mp hl).2).1 x hys
  · cases rest with
    | nil => simp [nextHead]; omega
    | cons y ys =>
      simp only [nextHead]
      have := hhi y (List.mem_cons_of_mem q (List.mem_cons_self ..))
      omega

private lemma nextHead_le_of_mem {l : List ℕ} (hl : l.Pairwise (· ≤ ·))
    (hhi : ∀ y ∈ l, y ≤ 650) {x : ℕ} (hm : x < 650 → x ∈ l) : nextHead l ≤ x := by
  cases l with
  | nil =>
    simp only [nextHead]
    by_contra hlt; exact List.not_mem_nil (hm (by omega))
  | cons y ys =>
    simp only [nextHead]
    by_cases hxh : x < 650
    · have hmem := hm hxh
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hy
      · exact le_rfl
      · exact (List.pairwise_cons.mp hl).1 x hy
    · have := hhi y (List.mem_cons_self ..); omega

private lemma checkE3_sound (fuel s M3 sM3 p1 p2 p3 nextP : ℕ)
    (hs : s ≤ 14) (hM3 : 0 < M3) (hsM3 : 15 ≤ sM3)
    (hp3_mod : p3 % 3 = 1 ∨ p3 % 3 = 2) (hp3_53 : 53 ≤ p3) :
    ∀ e3 k p4 e4 : ℕ, k < fuel → 1 ≤ e4 → p3 + 2 ≤ p4 → nextP ≤ p4 → 2 ≤ nextP →
      badMod s (sigmaPE p3 (e3 + k * (if p3 % 3 = 1 then 1 else 2))) = false →
      ¬ p1 ∣ sigmaPE p3 (e3 + k * (if p3 % 3 = 1 then 1 else 2)) →
      ¬ p2 ∣ sigmaPE p3 (e3 + k * (if p3 % 3 = 1 then 1 else 2)) →
      M3 * p3 ^ (e3 + k * (if p3 % 3 = 1 then 1 else 2)) * p4 ^ e4 < 10 ^ 21 →
      sM3 * sigmaPE p3 (e3 + k * (if p3 % 3 = 1 then 1 else 2)) <
        2 * (M3 * p3 ^ (e3 + k * (if p3 % 3 = 1 then 1 else 2))) →
      checkE3 fuel s M3 sM3 p1 p2 p3 nextP (p3 ^ e3) (sigmaPE p3 e3) = true →
      sM3 * sigmaPE p3 (e3 + k * (if p3 % 3 = 1 then 1 else 2)) * sigmaPE p4 e4 ≠
        2 * (M3 * p3 ^ (e3 + k * (if p3 % 3 = 1 then 1 else 2)) * p4 ^ e4) + s := by
  induction fuel with
  | zero => intro _ k _ _ hk; omega
  | succ fuel ih =>
    intro e3 k p4 e4 hk he4 hp34 hp4_ge hnx hbad hnp1 hnp2 hsz hdef hok
    set st := if p3 % 3 = 1 then 1 else 2
    have hpow4 : p3 + 2 ≤ p4 ^ e4 := by
      calc p3 + 2 ≤ p4 := hp34
        _ = p4 ^ 1 := (pow_one p4).symm
        _ ≤ p4 ^ e4 := Nat.pow_le_pow_right (by omega) he4
    have hcur_lt : M3 * p3 ^ e3 * (p3 + 2) < 10 ^ 21 := by
      have hp_le : p3 ^ e3 ≤ p3 ^ (e3 + k * st) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
      have h1 : M3 * p3 ^ e3 * (p3 + 2) ≤ M3 * p3 ^ (e3 + k * st) * p4 ^ e4 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left M3 hp_le) hpow4
      exact lt_of_le_of_lt h1 hsz
    unfold checkE3 at hok
    rw [if_neg (by omega)] at hok
    simp only [Bool.and_eq_true] at hok
    cases k with
    | zero =>
      simp only [zero_mul, add_zero] at hbad hnp1 hnp2 hsz hdef ⊢
      have hok1 := hok.1
      have hf : (badMod s (sigmaPE p3 e3) || sigmaPE p3 e3 % p1 == 0 || sigmaPE p3 e3 % p2 == 0) = false := by
        simp [hbad, show sigmaPE p3 e3 % p1 ≠ 0 from fun h => hnp1 (Nat.dvd_of_mod_eq_zero h),
          show sigmaPE p3 e3 % p2 ≠ 0 from fun h => hnp2 (Nat.dvd_of_mod_eq_zero h)]
      rw [if_neg (by simp [hf])] at hok1
      have hsK_lo : 15 ≤ sM3 * sigmaPE p3 e3 := by have := sigmaPE_pos p3 e3; nlinarith
      simpa only [mul_assoc] using checkK_sound hs (Nat.mul_pos hM3 (Nat.pow_pos (by omega))) hsK_lo hdef (by omega) (by omega) hp4_ge hnx he4 hsz hok1
    | succ k' =>
      obtain ⟨hpe, hsig⟩ := advance_sigmaPE (p := p3) (e := e3) hp3_mod
      have h2 := hok.2
      rw [hpe, hsig] at h2
      have heq_e : e3 + st + k' * st = e3 + (k' + 1) * st := by ring
      rw [← heq_e] at hbad hnp1 hnp2 hsz hdef ⊢
      exact ih (e3 + st) k' p4 e4 (by omega) he4 hp34 hp4_ge hnx hbad hnp1 hnp2 hsz hdef h2

private lemma ratio_stop_sound {M2 sM2 a p3 e3 p4 e4 : ℕ}
    (ha : 2 ≤ a) (hap3 : a ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hbd : sM2 * (a * (a + 2)) ≤ 2 * M2 * ((a - 1) * (a + 1))) (hsM2 : 0 < sM2) :
    sM2 * sigmaPE p3 e3 * sigmaPE p4 e4 < 2 * (M2 * p3 ^ e3 * p4 ^ e4) := by
  have h1 := tailRatio_bound ha hap3 e3
  have h2 := tailRatio_bound (by omega : 2 ≤ a + 2) (by omega : a + 2 ≤ p4) e4
  have hprod : (sigmaPE p3 e3 * (a - 1)) * (sigmaPE p4 e4 * (a + 1)) <
      (p3 ^ e3 * a) * (p4 ^ e4 * (a + 2)) :=
    Nat.mul_lt_mul_of_lt_of_lt h1 h2
  have hmul : (sM2 * sigmaPE p3 e3 * sigmaPE p4 e4) * ((a - 1) * (a + 1)) <
      (2 * (M2 * p3 ^ e3 * p4 ^ e4)) * ((a - 1) * (a + 1)) := by
    calc (sM2 * sigmaPE p3 e3 * sigmaPE p4 e4) * ((a - 1) * (a + 1))
        = sM2 * ((sigmaPE p3 e3 * (a - 1)) * (sigmaPE p4 e4 * (a + 1))) := by ring
      _ < sM2 * ((p3 ^ e3 * a) * (p4 ^ e4 * (a + 2))) := Nat.mul_lt_mul_of_pos_left hprod hsM2
      _ = (sM2 * (a * (a + 2))) * (p3 ^ e3 * p4 ^ e4) := by ring
      _ ≤ (2 * M2 * ((a - 1) * (a + 1))) * (p3 ^ e3 * p4 ^ e4) := Nat.mul_le_mul_right _ hbd
      _ = (2 * (M2 * p3 ^ e3 * p4 ^ e4)) * ((a - 1) * (a + 1)) := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma checkP3TailE1_sound {s M2 sM2 p1 p2 start p3 p4 e4 : ℕ}
    (hs0 : 0 < s) (hs : s ≤ 14) (hM2 : 0 < M2) (hsM2 : 15 ≤ sM2)
    (hstart : 53 ≤ start) (hle : start ≤ p3) (hmod : (p3 - start) % 6 = 0)
    (he4 : 1 ≤ e4) (hp34 : p3 + 2 ≤ p4)
    (hbad : badMod s (sigmaPE p3 1) = false) (hnp1 : ¬ p1 ∣ sigmaPE p3 1) (hnp2 : ¬ p2 ∣ sigmaPE p3 1)
    (hsz : M2 * p3 ^ 1 * p4 ^ e4 < 10 ^ 21)
    (hdef : sM2 * sigmaPE p3 1 < 2 * (M2 * p3 ^ 1))
    (hok : checkP3TailE1 s M2 sM2 p1 p2 start = true) :
    sM2 * sigmaPE p3 1 * sigmaPE p4 e4 ≠ 2 * (M2 * p3 ^ 1 * p4 ^ e4) + s := by
  intro heq
  unfold checkP3TailE1 at hok
  set stop := fun x => Nat.ble (sM2 * (x * (x + 2))) (2 * M2 * ((x - 1) * (x + 1))) || Nat.ble (10 ^ 21) (M2 * (x * (x + 2)))
  have hmono : ∀ u v, 2 ≤ u → u ≤ v → stop u = true → stop v = true := by
    intro u v hu2 huv hu
    simp only [stop, Bool.or_eq_true, Nat.ble_eq] at hu ⊢
    exact hu.elim (fun h => Or.inl (ratio_stop_mono hu2 huv h))
      (fun h => Or.inr (le_trans h (Nat.mul_le_mul_left M2 (Nat.mul_le_mul huv (by omega)))))
  have hns : ∀ z, start ≤ z → z ≤ p3 → stop z = false := by
    intro z hsz_lo hzp3
    change (Nat.ble (sM2 * (z * (z + 2))) (2 * M2 * ((z - 1) * (z + 1))) || Nat.ble (10 ^ 21) (M2 * (z * (z + 2)))) = false
    rw [Bool.or_eq_false_iff, Bool.eq_false_iff, Bool.eq_false_iff]
    simp only [ne_eq, Nat.ble_eq, not_le]
    refine ⟨?_, ?_⟩
    · by_contra hle'
      push Not at hle'
      have hlt := ratio_stop_sound (e3 := 1) (e4 := e4) (by omega) hzp3 hp34 hle' (by omega)
      omega
    · have g4 : z + 2 ≤ p4 ^ e4 := by
        calc z + 2 ≤ p4 := by omega
          _ = p4 ^ 1 := (pow_one p4).symm
          _ ≤ p4 ^ e4 := Nat.pow_le_pow_right (by omega) he4
      have h2 := Nat.mul_le_mul_left M2 (Nat.mul_le_mul hzp3 g4)
      have hsz' : M2 * (p3 * p4 ^ e4) < 10 ^ 21 := by simpa [pow_one, mul_assoc] using hsz
      exact lt_of_le_of_lt h2 hsz'
  have hres := checkBinTop_sound 6 stop _ hmono 10 start p3 (by omega) hle hmod hns hok
  have hsig1 : sigmaPE p3 1 = 1 + p3 := by simp [sigmaPE]
  rw [hsig1] at hbad hnp1 hnp2 hdef heq
  have hf : (badMod s (1 + p3) || (1 + p3) % p1 == 0 || (1 + p3) % p2 == 0) = false := by
    simp [hbad, show (1 + p3) % p1 ≠ 0 from fun h => hnp1 (Nat.dvd_of_mod_eq_zero h),
      show (1 + p3) % p2 ≠ 0 from fun h => hnp2 (Nat.dvd_of_mod_eq_zero h)]
  rw [if_neg (by simp [hf])] at hres
  have hsK_lo : 15 ≤ sM2 * (1 + p3) := by nlinarith
  have hsz' : M2 * p3 * p4 ^ e4 < 10 ^ 21 := by simpa [pow_one] using hsz
  have hdef' : sM2 * (1 + p3) < 2 * (M2 * p3) := by simpa [pow_one] using hdef
  have hne := checkK_sound hs (Nat.mul_pos hM2 (by omega)) hsK_lo hdef'
    (by omega) (by omega) hp34 (by omega) he4 hsz' hres
  exact hne (by simpa [pow_one, mul_assoc] using heq)

private lemma checkP3TailE2_sound {s M2 sM2 p1 p2 p3 e3 p4 e4 : ℕ}
    (hs0 : 0 < s) (hs : s ≤ 14) (hM2 : 0 < M2) (hsM2 : 15 ≤ sM2)
    (hp3 : p3.Prime) (hle : 651 ≤ p3) (hmod : (p3 - 651) % 2 = 0)
    (he3 : 2 ≤ e3) (he4 : 1 ≤ e4) (hp34 : p3 + 2 ≤ p4)
    (hbad : badMod s (sigmaPE p3 e3) = false) (hnp1 : ¬ p1 ∣ sigmaPE p3 e3) (hnp2 : ¬ p2 ∣ sigmaPE p3 e3)
    (hsz : M2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 21)
    (hdef : sM2 * sigmaPE p3 e3 < 2 * (M2 * p3 ^ e3))
    (hok : checkP3TailE2 s M2 sM2 p1 p2 = true) :
    sM2 * sigmaPE p3 e3 * sigmaPE p4 e4 ≠ 2 * (M2 * p3 ^ e3 * p4 ^ e4) + s := by
  intro heq
  unfold checkP3TailE2 at hok
  set stop := fun x => Nat.ble (sM2 * (x * (x + 2))) (2 * M2 * ((x - 1) * (x + 1))) || Nat.ble (10 ^ 21) (M2 * (x * x * (x + 2)))
  have hmono : ∀ u v, 2 ≤ u → u ≤ v → stop u = true → stop v = true := by
    intro u v hu2 huv hu
    simp only [stop, Bool.or_eq_true, Nat.ble_eq] at hu ⊢
    exact hu.elim (fun h => Or.inl (ratio_stop_mono hu2 huv h))
      (fun h => Or.inr (le_trans h (Nat.mul_le_mul_left M2
        (Nat.mul_le_mul (Nat.mul_le_mul huv huv) (by omega)))))
  have hns : ∀ z, 651 ≤ z → z ≤ p3 → stop z = false := by
    intro z hzlo hzp3
    change (Nat.ble (sM2 * (z * (z + 2))) (2 * M2 * ((z - 1) * (z + 1))) || Nat.ble (10 ^ 21) (M2 * (z * z * (z + 2)))) = false
    rw [Bool.or_eq_false_iff, Bool.eq_false_iff, Bool.eq_false_iff]
    simp only [ne_eq, Nat.ble_eq, not_le]
    refine ⟨?_, ?_⟩
    · by_contra hle'
      push Not at hle'
      have hlt := ratio_stop_sound (e3 := e3) (e4 := e4) (by omega) hzp3 hp34 hle' (by omega)
      omega
    · have h1 : z * z ≤ p3 ^ e3 := by
        calc z * z = z ^ 2 := (sq z).symm
          _ ≤ p3 ^ 2 := Nat.pow_le_pow_left hzp3 2
          _ ≤ p3 ^ e3 := Nat.pow_le_pow_right (by omega) he3
      have g4 : z + 2 ≤ p4 ^ e4 := by
        calc z + 2 ≤ p4 := by omega
          _ = p4 ^ 1 := (pow_one p4).symm
          _ ≤ p4 ^ e4 := Nat.pow_le_pow_right (by omega) he4
      have h2 := Nat.mul_le_mul_left M2 (Nat.mul_le_mul h1 g4)
      have hsz' : M2 * (p3 ^ e3 * p4 ^ e4) < 10 ^ 21 := by simpa [mul_assoc] using hsz
      exact lt_of_le_of_lt h2 hsz'
  have hres := checkBinTop_sound 2 stop _ hmono 10 651 p3 (by decide) hle hmod hns hok
  have hp3_mod : p3 % 3 = 1 ∨ p3 % 3 = 2 := by
    have : p3 % 3 ≠ 0 := fun h => by
      have := hp3.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h); omega
    omega
  have h3ne : (p3 % 3 == 0) = false := by
    simp only [beq_eq_false_iff_ne]; rcases hp3_mod with h | h <;> omega
  rw [if_neg (by simp [h3ne])] at hres
  have hndvd3 : ¬ 3 ∣ sigmaPE p3 e3 := fun h => by
    simp [badMod, Nat.mod_eq_zero_of_dvd h] at hbad
  have hstep : ∃ k : ℕ, e3 = 2 + k * (if p3 % 3 = 1 then 1 else 2) := by
    rcases hp3_mod with h1 | h2
    · rw [if_pos h1]; exact ⟨e3 - 2, by omega⟩
    · rw [if_neg (by omega)]
      have hm := sigmaPE_mod_three_of_two h2 e3
      have hev : e3 % 2 = 0 := by
        by_contra ho; rw [if_neg ho] at hm; exact hndvd3 (Nat.dvd_of_mod_eq_zero hm)
      exact ⟨(e3 - 2) / 2, by omega⟩
  obtain ⟨k, hk⟩ := hstep
  have hk_lt : k < 15 := by
    by_contra hge15
    have hke : 15 ≤ e3 := by
      by_cases hm : p3 % 3 = 1
      · rw [if_pos hm] at hk; omega
      · rw [if_neg hm] at hk; omega
    have h1 : 53 ^ 15 ≤ p3 ^ e3 := by
      calc 53 ^ 15 ≤ p3 ^ 15 := Nat.pow_le_pow_left (by omega) 15
        _ ≤ p3 ^ e3 := Nat.pow_le_pow_right (by omega) hke
    have h2 : p3 ^ e3 ≤ M2 * p3 ^ e3 * p4 ^ e4 :=
      (Nat.le_mul_of_pos_left _ hM2).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
    exact not_lt.mpr (pow53_15_ge.trans (h1.trans h2)) hsz
  have hstart : checkE3 15 s M2 sM2 p1 p2 p3 (p3 + 2) (p3 ^ 2) (sigmaPE p3 2) = true := by
    simpa [sq, sigmaPE, add_assoc, pow_one] using hres
  rw [hk] at hbad hnp1 hnp2 hsz hdef heq
  exact checkE3_sound 15 s M2 sM2 p1 p2 p3 (p3 + 2) hs hM2 hsM2 hp3_mod (by omega)
    2 k p4 e4 hk_lt he4 hp34 hp34 (by omega) hbad hnp1 hnp2 hsz hdef hstart heq

private lemma checkP2Tail_sound {s M1 sM1 p1 s1 start p2 e2 p3 e3 p4 e4 : ℕ}
    (hs0 : 0 < s) (hs : s ≤ 14) (hM1 : 0 < M1) (hsM1 : 15 ≤ sM1)
    (hp2 : p2.Prime) (hp3 : p3.Prime) (hstart : 650 ≤ start) (hle : start ≤ p2) (hmod : (p2 - start) % 6 = 0)
    (he2_1 : e2 = 1) (he3_1 : e3 = 1) (he4 : 1 ≤ e4) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4)
    (hbad2 : badMod s (sigmaPE p2 1) = false) (hbad3 : badMod s (sigmaPE p3 1) = false)
    (hnp1_2 : ¬ p1 ∣ sigmaPE p2 1) (hnp1_3 : ¬ p1 ∣ sigmaPE p3 1) (hnp2_3 : ¬ p2 ∣ sigmaPE p3 1)
    (hns1_2 : ¬ p2 ∣ s1)
    (hsz : M1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 21)
    (hM2def : sM1 * sigmaPE p2 e2 < 2 * (M1 * p2 ^ e2))
    (hdef : sM1 * sigmaPE p2 e2 * sigmaPE p3 e3 < 2 * (M1 * p2 ^ e2 * p3 ^ e3))
    (hok : checkP2Tail s M1 sM1 p1 s1 start = true) :
    sM1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 ≠
      2 * (M1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) + s := by
  subst he2_1; subst he3_1
  intro heq
  unfold checkP2Tail at hok
  have hmono : ∀ u v, 2 ≤ u → u ≤ v → p2tStop M1 sM1 u = true → p2tStop M1 sM1 v = true := by
    intro u v hu2 huv hu
    simp only [p2tStop, Bool.or_eq_true, Nat.ble_eq] at hu ⊢
    exact hu.elim (fun h => Or.inl (ratio3_stop_mono hu2 huv h))
      (fun h => Or.inr (le_trans h (Nat.mul_le_mul_left M1
        (Nat.mul_le_mul (Nat.mul_le_mul huv (by omega)) (by omega)))))
  have hns : ∀ z, start ≤ z → z ≤ p2 → p2tStop M1 sM1 z = false := by
    intro z hzlo hzp2
    change (Nat.ble (sM1 * (z * (z + 2) * (z + 4))) (2 * M1 * ((z - 1) * (z + 1) * (z + 3))) ||
      Nat.ble (10 ^ 21) (M1 * (z * (z + 2) * (z + 4)))) = false
    rw [Bool.or_eq_false_iff, Bool.eq_false_iff, Bool.eq_false_iff]
    simp only [ne_eq, Nat.ble_eq, not_le]
    refine ⟨?_, ?_⟩
    · by_contra hrat
      push Not at hrat
      have r1 := tailRatio_bound (by omega : 2 ≤ z) hzp2 1
      have r2 := tailRatio_bound (by omega : 2 ≤ z + 2) (by omega : z + 2 ≤ p3) 1
      have r3 := tailRatio_bound (by omega : 2 ≤ z + 4) (by omega : z + 4 ≤ p4) e4
      have hprod := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt r1 r2) r3
      have hmul : (sM1 * sigmaPE p2 1 * sigmaPE p3 1 * sigmaPE p4 e4) * ((z - 1) * (z + 1) * (z + 3)) <
          (2 * (M1 * p2 ^ 1 * p3 ^ 1 * p4 ^ e4)) * ((z - 1) * (z + 1) * (z + 3)) := by
        calc (sM1 * sigmaPE p2 1 * sigmaPE p3 1 * sigmaPE p4 e4) * ((z - 1) * (z + 1) * (z + 3))
            = sM1 * ((sigmaPE p2 1 * (z - 1)) * (sigmaPE p3 1 * (z + 1)) * (sigmaPE p4 e4 * (z + 3))) := by ring
          _ < sM1 * ((p2 ^ 1 * z) * (p3 ^ 1 * (z + 2)) * (p4 ^ e4 * (z + 4))) :=
              Nat.mul_lt_mul_of_pos_left hprod (by omega)
          _ = (sM1 * (z * (z + 2) * (z + 4))) * (p2 ^ 1 * p3 ^ 1 * p4 ^ e4) := by ring
          _ ≤ (2 * M1 * ((z - 1) * (z + 1) * (z + 3))) * (p2 ^ 1 * p3 ^ 1 * p4 ^ e4) := Nat.mul_le_mul_right _ hrat
          _ = (2 * (M1 * p2 ^ 1 * p3 ^ 1 * p4 ^ e4)) * ((z - 1) * (z + 1) * (z + 3)) := by ring
      have := Nat.lt_of_mul_lt_mul_right hmul; omega
    · have g3 : z + 2 ≤ p3 := by omega
      have g4 : z + 4 ≤ p4 ^ e4 := by
        calc z + 4 ≤ p4 := by omega
          _ = p4 ^ 1 := (pow_one p4).symm
          _ ≤ p4 ^ e4 := Nat.pow_le_pow_right (by omega) he4
      have h2 := Nat.mul_le_mul_left M1 (Nat.mul_le_mul (Nat.mul_le_mul hzp2 g3) g4)
      have hsz' : M1 * (p2 * p3 * p4 ^ e4) < 10 ^ 21 := by simpa [pow_one, mul_assoc] using hsz
      exact lt_of_le_of_lt h2 hsz'
  have hres := checkBinTop_sound 6 (p2tStop M1 sM1) (p2tOk s M1 sM1 p1 s1) hmono 9 start p2 (by omega) hle hmod hns hok
  unfold p2tOk at hres
  have hsig2 : sigmaPE p2 1 = 1 + p2 := by simp [sigmaPE]
  have hM2d' : ¬ 2 * (M1 * p2) ≤ sM1 * (1 + p2) := by
    have : sM1 * (1 + p2) < 2 * (M1 * p2) := by simpa [pow_one, hsig2] using hM2def
    omega
  rw [hsig2] at hbad2 hnp1_2
  have hf : (2 * (M1 * p2) ≤ sM1 * (1 + p2) || badMod s (1 + p2) || (1 + p2) % p1 == 0 || s1 % p2 == 0) = false := by
    simp [hM2d', hbad2, show (1 + p2) % p1 ≠ 0 from fun h => hnp1_2 (Nat.dvd_of_mod_eq_zero h),
      show s1 % p2 ≠ 0 from fun h => hns1_2 (Nat.dvd_of_mod_eq_zero h)]
  rw [if_neg (by simp [hf])] at hres
  set M2 := M1 * p2
  set sM2 := sM1 * (1 + p2)
  set d2 := 2 * M2 - sM2
  have hM2def' : sM2 < 2 * M2 := by omega
  have hp3_mod1 : p3 % 3 = 1 := by
    have h0 : p3 % 3 ≠ 0 := fun h => by
      have := hp3.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h); omega
    have h2 : p3 % 3 ≠ 2 := fun h => by
      have hm := sigmaPE_mod_three_of_two h 1
      have h3 : 3 ∣ sigmaPE p3 1 := Nat.dvd_of_mod_eq_zero (by simpa using hm)
      simp [badMod, Nat.mod_eq_zero_of_dvd h3] at hbad3
    omega
  have hp3_odd : p3 % 2 = 1 := by rcases hp3.eq_two_or_odd with rfl | h; omega; exact h
  have hp3_6 : p3 % 6 = 1 := by omega
  have hq0_le : sM2 / d2 + 1 ≤ p3 := by
    have h1 : sM2 < d2 * p3 := by
      have hdef1 : sM2 + sM2 * p3 < 2 * M2 * p3 := by
        simpa [pow_one, sigmaPE, mul_add, mul_one, mul_assoc, M2, sM2, hsig2] using hdef
      have hsub : d2 * p3 + sM2 * p3 = 2 * M2 * p3 := by
        rw [← add_mul, Nat.sub_add_cancel hM2def'.le]
      omega
    have hlt : sM2 / d2 < p3 := Nat.div_lt_of_lt_mul h1
    omega
  obtain ⟨hst_ge, hst_mod, hst_le⟩ := align16_spec (max_le hp23 hq0_le) hp3_6
  have hsM2_lo : 15 ≤ sM2 := by
    calc 15 = 15 * 1 := by ring
      _ ≤ sM1 * (1 + p2) := Nat.mul_le_mul hsM1 (by omega)
  have hsz3 : M2 * p3 ^ 1 * p4 ^ e4 < 10 ^ 21 := by simpa [M2, pow_one, mul_assoc] using hsz
  have hdef3 : sM2 * sigmaPE p3 1 < 2 * (M2 * p3 ^ 1) := by simpa [M2, sM2, hsig2, pow_one] using hdef
  have hne := checkP3TailE1_sound hs0 hs (Nat.mul_pos hM1 (by omega)) hsM2_lo (by omega) hst_le (by omega)
    he4 hp34 hbad3 hnp1_3 hnp2_3 hsz3 hdef3 hres
  exact hne (by simpa [M2, sM2, hsig2, pow_one, mul_assoc] using heq)

private lemma checkP3Tail_sound {s M2 sM2 p1 p2 : ℕ}
    (hs0 : 0 < s) (hs : s ≤ 14) (hM2 : 0 < M2) (hsM2 : 15 ≤ sM2) (hM2def : sM2 < 2 * M2)
    (hok : checkP3Tail s M2 sM2 p1 p2 = true) :
    ∀ p3 e3 p4 e4 : ℕ, p3.Prime → p4.Prime → 1 ≤ e3 → 1 ≤ e4 →
      p3 + 2 ≤ p4 → 650 ≤ p3 →
      badMod s (sigmaPE p3 e3) = false →
      ¬ p1 ∣ sigmaPE p3 e3 → ¬ p2 ∣ sigmaPE p3 e3 →
      M2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 21 →
      sM2 * sigmaPE p3 e3 < 2 * (M2 * p3 ^ e3) →
      sM2 * sigmaPE p3 e3 * sigmaPE p4 e4 ≠ 2 * (M2 * p3 ^ e3 * p4 ^ e4) + s := by
  intro p3 e3 p4 e4 hp3 hp4 he3 he4 hp34 hp3_650 hbad hnp1 hnp2 hsz hdef heq
  unfold checkP3Tail at hok
  by_cases hbig1 : 10 ^ 21 ≤ M2 * (650 * 652)
  · have h1 : 650 ≤ p3 ^ e3 := hp3_650.trans (Nat.le_self_pow (by omega) p3)
    have h2 : 652 ≤ p4 ^ e4 := (by omega : 652 ≤ p4).trans (Nat.le_self_pow (by omega) p4)
    have := Nat.mul_le_mul_left M2 (Nat.mul_le_mul h1 h2)
    linarith
  · rw [if_neg hbig1] at hok
    by_cases hrat1 : sM2 * (650 * 650) ≤ 2 * M2 * (649 * 649)
    · have hbd : sM2 * (prodN [] 2).1 ≤ 2 * M2 * (prodN [] 2).2 := by
        simpa [prodN, nextHead, mul_assoc] using hrat1
      have hpr := prod_sigma_lt_prodN (l := []) (by simp) (by simp) (by simp)
        [(p3, e3), (p4, e4)] (by simp; omega)
        (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact (by simpa [nextHead] using hp3_650); simp [nextHead]; omega)
        (fun x hx hxhi => by simp at hx; rcases hx with rfl | rfl <;> omega)
        M2 sM2 hbd
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hpr
      linarith
    · rw [if_neg hrat1] at hok
      simp only [Bool.and_eq_true] at hok
      have hp3_odd : p3 % 2 = 1 := by rcases hp3.eq_two_or_odd with rfl | h; omega; exact h
      by_cases he3_1 : e3 = 1
      · rcases he3_1 with rfl
        have hp3_mod1 : p3 % 3 = 1 := by
          have h0 : p3 % 3 ≠ 0 := fun h => by
            have := hp3.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h); omega
          have h2 : p3 % 3 ≠ 2 := fun h => by
            have hm := sigmaPE_mod_three_of_two h 1
            have h3 : 3 ∣ sigmaPE p3 1 := Nat.dvd_of_mod_eq_zero (by simpa using hm)
            simp [badMod, Nat.mod_eq_zero_of_dvd h3] at hbad
          omega
        have hp3_6 : p3 % 6 = 1 := by omega
        set d2 := 2 * M2 - sM2
        have hd2_pos : 0 < d2 := by omega
        have hq0_le : sM2 / d2 + 1 ≤ p3 := by
          have h1 : sM2 < d2 * p3 := by
            have hdef1 : sM2 + sM2 * p3 < 2 * M2 * p3 := by
              simpa [pow_one, sigmaPE, mul_add, mul_one, mul_assoc] using hdef
            have hsub : d2 * p3 + sM2 * p3 = 2 * M2 * p3 := by
              rw [← add_mul, Nat.sub_add_cancel hM2def.le]
            omega
          have hlt : sM2 / d2 < p3 := Nat.div_lt_of_lt_mul h1
          omega
        obtain ⟨hstart_ge, hstart_mod, hstart_le⟩ := align16_spec (max_le hp3_650 hq0_le) hp3_6
        exact checkP3TailE1_sound hs0 hs hM2 hsM2 (by omega) hstart_le (by omega)
          he4 hp34 hbad hnp1 hnp2 hsz hdef hok.1 heq
      · have he3_2 : 2 ≤ e3 := by omega
        have hok2 := hok.2
        by_cases hbig2 : 10 ^ 21 ≤ M2 * (650 * 650 * 652)
        · have h1 : 650 * 650 ≤ p3 ^ e3 := by
            calc 650 * 650 = 650 ^ 2 := by decide
              _ ≤ p3 ^ 2 := Nat.pow_le_pow_left hp3_650 2
              _ ≤ p3 ^ e3 := Nat.pow_le_pow_right (by omega) he3_2
          have h2 : 652 ≤ p4 ^ e4 := (by omega : 652 ≤ p4).trans (Nat.le_self_pow (by omega) p4)
          have := Nat.mul_le_mul_left M2 (Nat.mul_le_mul h1 h2)
          linarith
        · rw [if_neg hbig2] at hok2
          exact checkP3TailE2_sound hs0 hs hM2 hsM2 hp3 (by omega) (by omega) he3_2 he4 hp34
            hbad hnp1 hnp2 hsz hdef hok2 heq

private lemma checkP3List_sound {s M2 sM2 p1 p2 : ℕ} {l : List ℕ} {s1 s2 : ℕ}
    (hs0 : 0 < s) (hs : s ≤ 14) (hM2 : 0 < M2) (hsM2 : 15 ≤ sM2)
    (hl : l.Pairwise (· ≤ ·)) (hlo : ∀ x ∈ l, 53 ≤ x) (hhi : ∀ x ∈ l, x ≤ 650)
    (hok : checkP3List s M2 sM2 p1 p2 l s1 s2 = true) :
    ∀ p3 e3 p4 e4 : ℕ, p3.Prime → p4.Prime → 1 ≤ e3 → 1 ≤ e4 →
      p3 + 2 ≤ p4 → nextHead l ≤ p3 → p3 < 650 →
      p3 ∈ l → (p4 < 650 → p4 ∈ l) →
      badMod s (sigmaPE p3 e3) = false →
      ¬ p1 ∣ sigmaPE p3 e3 → ¬ p2 ∣ sigmaPE p3 e3 →
      ¬ p3 ∣ s1 → ¬ p3 ∣ s2 →
      M2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 21 →
      sM2 * sigmaPE p3 e3 < 2 * (M2 * p3 ^ e3) →
      sM2 * sigmaPE p3 e3 * sigmaPE p4 e4 ≠ 2 * (M2 * p3 ^ e3 * p4 ^ e4) + s := by
  induction l with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ hm3; cases hm3
  | cons q rest ih =>
    have hl_full := hl
    rw [List.pairwise_cons] at hl
    unfold checkP3List at hok
    dsimp only at hok
    by_cases hbd : sM2 * (prodN (q :: rest) 2).1 ≤ 2 * M2 * (prodN (q :: rest) 2).2
    · intro p3 e3 p4 e4 _ _ _ _ hp34 hge hp3_lt hm3 hm4 _ _ _ _ _ _ _ heq
      have hpr := prod_sigma_lt_prodN hl_full
        (fun x hx => by have := hlo x hx; omega) hhi
        [(p3, e3), (p4, e4)] (by simp; omega)
        (fun x hx => by simp at hx; rcases hx with rfl | rfl; exact hge; omega)
        (fun x hx _ => by simp at hx; rcases hx with rfl | rfl; exact hm3; exact hm4 (by assumption))
        M2 sM2 hbd
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hpr
      linarith
    · rw [if_neg hbd] at hok
      simp only [Bool.and_eq_true] at hok
      intro p3 e3 p4 e4 hp3 hp4 he3 he4 hp34 hge hp3_lt hm3 hm4 hbad hnp1 hnp2 hns1 hns2 hsz hdef
      by_cases hq_eq : p3 = q
      · rcases hq_eq with rfl
        have hq53 : 53 ≤ p3 := hlo p3 (List.mem_cons_self ..)
        have hq_mod : p3 % 3 = 1 ∨ p3 % 3 = 2 := by
          have : p3 % 3 ≠ 0 := fun h => by
            have := hp3.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h); omega
          omega
        have hndvd3 : ¬ 3 ∣ sigmaPE p3 e3 := fun h => by
          simp [badMod, Nat.mod_eq_zero_of_dvd h] at hbad
        obtain ⟨k, hk⟩ := e_step_sound hp3 hq53 he3 hndvd3
        set e0 := if p3 % 3 = 1 then 1 else 2
        have hok1 := hok.1
        have hf : (s1 % p3 == 0 || s2 % p3 == 0) = false := by
          simp [show s1 % p3 ≠ 0 from fun h => hns1 (Nat.dvd_of_mod_eq_zero h),
            show s2 % p3 ≠ 0 from fun h => hns2 (Nat.dvd_of_mod_eq_zero h)]
        rw [if_neg (by simp [hf])] at hok1
        have hstart : checkE3 15 s M2 sM2 p1 p2 p3 (nextHead rest) (p3 ^ e0) (sigmaPE p3 e0) = true := by
          rcases hq_mod with h1 | h2
          · simp only [e0, h1, ↓reduceIte, zero_add, pow_one, sigmaPE, beq_iff_eq] at hok1 ⊢
            exact hok1
          · have hne : p3 % 3 ≠ 1 := by omega
            simp only [e0, hne, ↓reduceIte, zero_add, pow_one, sigmaPE, add_assoc] at hok1 ⊢
            simp only [show p3 ^ (1 + 1) = p3 * p3 by rw [pow_succ, pow_one]]
            simp only [beq_iff_eq, hne, ↓reduceIte] at hok1
            exact hok1
        have hk_lt : k < 15 := by
          by_contra hge15
          have hke : 15 ≤ e3 := by
            rcases (show e0 = 1 ∨ e0 = 2 by dsimp only [e0]; split_ifs <;> omega) with he | he <;>
              (rw [he] at hk; omega)
          have h1 : 53 ^ 15 ≤ p3 ^ e3 := by
            calc 53 ^ 15 ≤ p3 ^ 15 := Nat.pow_le_pow_left hq53 15
              _ ≤ p3 ^ e3 := Nat.pow_le_pow_right (by omega) hke
          have h2 : p3 ^ e3 ≤ M2 * p3 ^ e3 * p4 ^ e4 := by
            have := Nat.le_mul_of_pos_left (p3 ^ e3) hM2
            exact this.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp4.pos))
          exact not_lt.mpr (pow53_15_ge.trans (h1.trans h2)) hsz
        have hp4_ge : nextHead rest ≤ p4 := nextHead_tail_le hl_full hhi (by omega) hm4
        have hnx2 : 2 ≤ nextHead rest := by
          cases rest with
          | nil => simp [nextHead]
          | cons y ys => have := hlo y (List.mem_cons_of_mem p3 (List.mem_cons_self ..)); simp [nextHead]; omega
        rw [hk] at hbad hnp1 hnp2 hsz hdef ⊢
        exact checkE3_sound 15 s M2 sM2 p1 p2 p3 (nextHead rest) hs hM2 hsM2 hq_mod hq53
          e0 k p4 e4 hk_lt he4 hp34 hp4_ge hnx2 hbad hnp1 hnp2 hsz hdef hstart
      · have hq_lt : q < p3 := by
          have : q ≤ p3 := by simpa [nextHead] using hge
          omega
        have ge' : nextHead rest ≤ p3 := nextHead_tail_le hl_full hhi hq_lt (fun _ => hm3)
        have hm3' : p3 ∈ rest := (List.mem_cons.mp hm3).resolve_left hq_eq
        have hm4' : p4 < 650 → p4 ∈ rest := fun h =>
          (List.mem_cons.mp (hm4 h)).resolve_left (by omega)
        exact ih hl.2 (fun x hx => hlo x (List.mem_cons_of_mem q hx))
          (fun x hx => hhi x (List.mem_cons_of_mem q hx)) hok.2
          p3 e3 p4 e4 hp3 hp4 he3 he4 hp34 ge' hp3_lt hm3' hm4' hbad hnp1 hnp2 hns1 hns2 hsz hdef

private lemma checkP3_sound {s M2 sM2 p1 p2 : ℕ} {l : List ℕ} {s1 s2 : ℕ}
    (hs0 : 0 < s) (hs : s ≤ 14) (hM2 : 0 < M2) (hsM2 : 15 ≤ sM2) (hM2def : sM2 < 2 * M2)
    (hl : l.Pairwise (· ≤ ·)) (hlo : ∀ x ∈ l, 53 ≤ x) (hhi : ∀ x ∈ l, x ≤ 650)
    (hok : checkP3 s M2 sM2 p1 p2 l s1 s2 = true) :
    ∀ p3 e3 p4 e4 : ℕ, p3.Prime → p4.Prime → 1 ≤ e3 → 1 ≤ e4 →
      p3 + 2 ≤ p4 → nextHead l ≤ p3 →
      (p3 < 650 → p3 ∈ l) → (p4 < 650 → p4 ∈ l) →
      badMod s (sigmaPE p3 e3) = false →
      ¬ p1 ∣ sigmaPE p3 e3 → ¬ p2 ∣ sigmaPE p3 e3 →
      ¬ p3 ∣ s1 → ¬ p3 ∣ s2 →
      M2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 21 →
      sM2 * sigmaPE p3 e3 < 2 * (M2 * p3 ^ e3) →
      sM2 * sigmaPE p3 e3 * sigmaPE p4 e4 ≠ 2 * (M2 * p3 ^ e3 * p4 ^ e4) + s := by
  unfold checkP3 at hok
  rw [if_neg (by omega)] at hok
  simp only [Bool.and_eq_true] at hok
  intro p3 e3 p4 e4 hp3 hp4 he3 he4 hp34 hge hm3 hm4 hbad hnp1 hnp2 hns1 hns2 hsz hdef
  by_cases hp3_lt : p3 < 650
  · exact checkP3List_sound hs0 hs hM2 hsM2 hl hlo hhi hok.2
      p3 e3 p4 e4 hp3 hp4 he3 he4 hp34 hge hp3_lt (hm3 hp3_lt) hm4 hbad hnp1 hnp2 hns1 hns2 hsz hdef
  · exact checkP3Tail_sound hs0 hs hM2 hsM2 hM2def hok.1
      p3 e3 p4 e4 hp3 hp4 he3 he4 hp34 (by omega) hbad hnp1 hnp2 hsz hdef

private lemma checkE2_sound (fuel s M1 sM1 p1 p2 : ℕ) (rest : List ℕ) (s1 : ℕ)
    (hs0 : 0 < s) (hs : s ≤ 14) (hM1 : 0 < M1) (hsM1 : 15 ≤ sM1)
    (hrest_pw : rest.Pairwise (· ≤ ·)) (hrest_lo : ∀ x ∈ rest, 53 ≤ x) (hrest_hi : ∀ x ∈ rest, x ≤ 650)
    (hp2_mod : p2 % 3 = 1 ∨ p2 % 3 = 2) (hp2_53 : 53 ≤ p2) :
    ∀ e2 k p3 e3 p4 e4 : ℕ, k < fuel → p3.Prime → p4.Prime → 1 ≤ e3 → 1 ≤ e4 →
      p2 + 2 ≤ p3 → p3 + 2 ≤ p4 →
      nextHead rest ≤ p3 → (p3 < 650 → p3 ∈ rest) → (p4 < 650 → p4 ∈ rest) →
      badMod s (sigmaPE p2 (e2 + k * (if p2 % 3 = 1 then 1 else 2))) = false →
      ¬ p1 ∣ sigmaPE p2 (e2 + k * (if p2 % 3 = 1 then 1 else 2)) →
      badMod s (sigmaPE p3 e3) = false →
      ¬ p1 ∣ sigmaPE p3 e3 → ¬ p2 ∣ sigmaPE p3 e3 →
      ¬ p3 ∣ s1 → ¬ p3 ∣ sigmaPE p2 (e2 + k * (if p2 % 3 = 1 then 1 else 2)) →
      M1 * p2 ^ (e2 + k * (if p2 % 3 = 1 then 1 else 2)) * p3 ^ e3 * p4 ^ e4 < 10 ^ 21 →
      sM1 * sigmaPE p2 (e2 + k * (if p2 % 3 = 1 then 1 else 2)) <
        2 * (M1 * p2 ^ (e2 + k * (if p2 % 3 = 1 then 1 else 2))) →
      sM1 * sigmaPE p2 (e2 + k * (if p2 % 3 = 1 then 1 else 2)) * sigmaPE p3 e3 <
        2 * (M1 * p2 ^ (e2 + k * (if p2 % 3 = 1 then 1 else 2)) * p3 ^ e3) →
      checkE2 fuel s M1 sM1 p1 p2 rest s1 (p2 ^ e2) (sigmaPE p2 e2) = true →
      sM1 * sigmaPE p2 (e2 + k * (if p2 % 3 = 1 then 1 else 2)) * sigmaPE p3 e3 * sigmaPE p4 e4 ≠
        2 * (M1 * p2 ^ (e2 + k * (if p2 % 3 = 1 then 1 else 2)) * p3 ^ e3 * p4 ^ e4) + s := by
  induction fuel with
  | zero => intro _ k _ _ _ _ hk; omega
  | succ fuel ih =>
    intro e2 k p3 e3 p4 e4 hk hp3 hp4 he3 he4 hp23 hp34 hge3 hm3 hm4
      hbad2 hnp1_2 hbad3 hnp1_3 hnp2_3 hns1_3 hns2_3 hsz hM2def hdef hok
    set st := if p2 % 3 = 1 then 1 else 2
    have hpow3 : p2 + 2 ≤ p3 ^ e3 := by
      calc p2 + 2 ≤ p3 := hp23
        _ = p3 ^ 1 := (pow_one p3).symm
        _ ≤ p3 ^ e3 := Nat.pow_le_pow_right (by omega) he3
    have hpow4 : p2 + 4 ≤ p4 ^ e4 := by
      calc p2 + 4 ≤ p4 := by omega
        _ = p4 ^ 1 := (pow_one p4).symm
        _ ≤ p4 ^ e4 := Nat.pow_le_pow_right (by omega) he4
    have hcur_lt : M1 * p2 ^ e2 * (p2 + 2) * (p2 + 4) < 10 ^ 21 := by
      have hp_le : p2 ^ e2 ≤ p2 ^ (e2 + k * st) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
      have h1 : M1 * p2 ^ e2 * (p2 + 2) * (p2 + 4) ≤ M1 * p2 ^ (e2 + k * st) * p3 ^ e3 * p4 ^ e4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M1 hp_le) hpow3) hpow4
      exact lt_of_le_of_lt h1 hsz
    unfold checkE2 at hok
    rw [if_neg (by omega)] at hok
    simp only [Bool.and_eq_true] at hok
    cases k with
    | zero =>
      simp only [zero_mul, add_zero] at hbad2 hnp1_2 hns2_3 hsz hM2def hdef ⊢
      have hok1 := hok.1
      have hf : (badMod s (sigmaPE p2 e2) || sigmaPE p2 e2 % p1 == 0) = false := by
        simp [hbad2, show sigmaPE p2 e2 % p1 ≠ 0 from fun h => hnp1_2 (Nat.dvd_of_mod_eq_zero h)]
      rw [if_neg (by simp [hf])] at hok1
      have hsM2_lo : 15 ≤ sM1 * sigmaPE p2 e2 := by have := sigmaPE_pos p2 e2; nlinarith
      exact checkP3_sound hs0 hs (by positivity) hsM2_lo hM2def hrest_pw hrest_lo hrest_hi hok1
        p3 e3 p4 e4 hp3 hp4 he3 he4 hp34 hge3 hm3 hm4 hbad3 hnp1_3 hnp2_3 hns1_3 hns2_3 hsz hdef
    | succ k' =>
      obtain ⟨hpe, hsig⟩ := advance_sigmaPE (p := p2) (e := e2) hp2_mod
      have h2 := hok.2
      rw [hpe, hsig] at h2
      have heq_e : e2 + st + k' * st = e2 + (k' + 1) * st := by ring
      rw [← heq_e] at hbad2 hnp1_2 hns2_3 hsz hM2def hdef ⊢
      exact ih (e2 + st) k' p3 e3 p4 e4 (by omega) hp3 hp4 he3 he4 hp23 hp34 hge3 hm3 hm4
        hbad2 hnp1_2 hbad3 hnp1_3 hnp2_3 hns1_3 hns2_3 hsz hM2def hdef h2

private lemma checkP2TailAll_sound {s M1 sM1 p1 s1 : ℕ}
    (hs0 : 0 < s) (hs : s ≤ 14) (hM1 : 0 < M1) (hsM1 : 15 ≤ sM1) (hM1def : sM1 < 2 * M1)
    (hok : checkP2TailAll s M1 sM1 p1 s1 = true) :
    ∀ p2 e2 p3 e3 p4 e4 : ℕ, p2.Prime → p3.Prime → p4.Prime → 1 ≤ e2 → 1 ≤ e3 → 1 ≤ e4 →
      p2 + 2 ≤ p3 → p3 + 2 ≤ p4 → 650 ≤ p2 →
      badMod s (sigmaPE p2 e2) = false → badMod s (sigmaPE p3 e3) = false →
      ¬ p1 ∣ sigmaPE p2 e2 → ¬ p1 ∣ sigmaPE p3 e3 → ¬ p2 ∣ sigmaPE p3 e3 →
      ¬ p2 ∣ s1 →
      M1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 21 →
      sM1 * sigmaPE p2 e2 < 2 * (M1 * p2 ^ e2) →
      sM1 * sigmaPE p2 e2 * sigmaPE p3 e3 < 2 * (M1 * p2 ^ e2 * p3 ^ e3) →
      sM1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 ≠
        2 * (M1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) + s := by
  intro p2 e2 p3 e3 p4 e4 hp2 hp3 _ he2 he3 he4 hp23 hp34 hp2_650 hbad2 hbad3 hnp1_2 hnp1_3 hnp2_3 hns1_2 hsz hM2def hdef heq
  unfold checkP2TailAll at hok
  by_cases hbig1 : 10 ^ 21 ≤ M1 * (650 * 652 * 654)
  · have g2 : 650 ≤ p2 ^ e2 := hp2_650.trans (Nat.le_self_pow (by omega) p2)
    have g3 : 652 ≤ p3 ^ e3 := (by omega : 652 ≤ p3).trans (Nat.le_self_pow (by omega) p3)
    have g4 : 654 ≤ p4 ^ e4 := (by omega : 654 ≤ p4).trans (Nat.le_self_pow (by omega) p4)
    have := Nat.mul_le_mul_left M1 (Nat.mul_le_mul (Nat.mul_le_mul g2 g3) g4)
    linarith
  · rw [if_neg hbig1] at hok
    by_cases hrat1 : sM1 * (650 * 650 * 650) ≤ 2 * M1 * (649 * 649 * 649)
    · have hbd : sM1 * (prodN [] 3).1 ≤ 2 * M1 * (prodN [] 3).2 := by
        simpa [prodN, nextHead, mul_assoc] using hrat1
      have hpr := prod_sigma_lt_prodN (l := []) (by simp) (by simp) (by simp)
        [(p2, e2), (p3, e3), (p4, e4)] (by simp; omega)
        (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl; exact (by simpa [nextHead] using hp2_650); simp [nextHead]; omega; simp [nextHead]; omega)
        (fun x hx hxhi => by simp at hx; rcases hx with rfl | rfl | rfl <;> omega)
        M1 sM1 hbd
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hpr
      linarith
    · rw [if_neg hrat1] at hok
      by_cases hbig2 : 10 ^ 21 ≤ M1 * (650 * 650 * 652 * 654)
      · rw [if_pos hbig2] at hok
        have he2_1 : e2 = 1 := by
          by_contra hne
          have g2 : 650 * 650 ≤ p2 ^ e2 := by
            calc 650 * 650 = 650 ^ 2 := by decide
              _ ≤ p2 ^ 2 := Nat.pow_le_pow_left hp2_650 2
              _ ≤ p2 ^ e2 := Nat.pow_le_pow_right (by omega) (by omega)
          have g3 : 652 ≤ p3 ^ e3 := (by omega : 652 ≤ p3).trans (Nat.le_self_pow (by omega) p3)
          have g4 : 654 ≤ p4 ^ e4 := (by omega : 654 ≤ p4).trans (Nat.le_self_pow (by omega) p4)
          have := Nat.mul_le_mul_left M1 (Nat.mul_le_mul (Nat.mul_le_mul g2 g3) g4)
          linarith
        have he3_1 : e3 = 1 := by
          by_contra hne
          have g2 : 650 ≤ p2 ^ e2 := hp2_650.trans (Nat.le_self_pow (by omega) p2)
          have g3 : 650 * 652 ≤ p3 ^ e3 := by
            calc 650 * 652 ≤ 652 * 652 := by decide
              _ = 652 ^ 2 := by ring
              _ ≤ p3 ^ 2 := Nat.pow_le_pow_left (by omega) 2
              _ ≤ p3 ^ e3 := Nat.pow_le_pow_right (by omega) (by omega)
          have g4 : 654 ≤ p4 ^ e4 := (by omega : 654 ≤ p4).trans (Nat.le_self_pow (by omega) p4)
          have := Nat.mul_le_mul_left M1 (Nat.mul_le_mul (Nat.mul_le_mul g2 g3) g4)
          linarith
        rcases he2_1 with rfl; rcases he3_1 with rfl
        have hp2_mod1 : p2 % 3 = 1 := by
          have h0 : p2 % 3 ≠ 0 := fun h => by
            have := hp2.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h); omega
          have h2 : p2 % 3 ≠ 2 := fun h => by
            have hm := sigmaPE_mod_three_of_two h 1
            have h3 : 3 ∣ sigmaPE p2 1 := Nat.dvd_of_mod_eq_zero (by simpa using hm)
            simp [badMod, Nat.mod_eq_zero_of_dvd h3] at hbad2
          omega
        have hp2_odd : p2 % 2 = 1 := by rcases hp2.eq_two_or_odd with rfl | h; omega; exact h
        have hp2_6 : p2 % 6 = 1 := by omega
        set d1 := 2 * M1 - sM1
        have hq0_le : sM1 / d1 + 1 ≤ p2 := by
          have h1 : sM1 < d1 * p2 := by
            have hdef1 : sM1 + sM1 * p2 < 2 * M1 * p2 := by
              simpa [pow_one, sigmaPE, mul_add, mul_one, mul_assoc] using hM2def
            have hsub : d1 * p2 + sM1 * p2 = 2 * M1 * p2 := by
              rw [← add_mul, Nat.sub_add_cancel hM1def.le]
            omega
          have hlt : sM1 / d1 < p2 := Nat.div_lt_of_lt_mul h1
          omega
        obtain ⟨hst_ge, hst_mod, hst_le⟩ := align16_spec (max_le hp2_650 hq0_le) hp2_6
        exact checkP2Tail_sound hs0 hs hM1 hsM1 hp2 hp3 (by omega) hst_le (by omega)
          rfl rfl he4 hp23 hp34 hbad2 hbad3 hnp1_2 hnp1_3 hnp2_3 hns1_2 hsz hM2def hdef hok heq
      · rw [if_neg hbig2] at hok; cases hok

private lemma checkP2List_sound {s M1 sM1 p1 : ℕ} {l : List ℕ} {s1 : ℕ}
    (hs0 : 0 < s) (hs : s ≤ 14) (hM1 : 0 < M1) (hsM1 : 15 ≤ sM1)
    (hl : l.Pairwise (· ≤ ·)) (hlo : ∀ x ∈ l, 53 ≤ x) (hhi : ∀ x ∈ l, x ≤ 650)
    (hok : checkP2List s M1 sM1 p1 l s1 = true) :
    ∀ p2 e2 p3 e3 p4 e4 : ℕ, p2.Prime → p3.Prime → p4.Prime → 1 ≤ e2 → 1 ≤ e3 → 1 ≤ e4 →
      p2 + 2 ≤ p3 → p3 + 2 ≤ p4 → nextHead l ≤ p2 → p2 < 650 →
      p2 ∈ l → (p3 < 650 → p3 ∈ l) → (p4 < 650 → p4 ∈ l) →
      badMod s (sigmaPE p2 e2) = false → badMod s (sigmaPE p3 e3) = false →
      ¬ p1 ∣ sigmaPE p2 e2 → ¬ p1 ∣ sigmaPE p3 e3 → ¬ p2 ∣ sigmaPE p3 e3 →
      ¬ p2 ∣ s1 → ¬ p3 ∣ s1 → ¬ p3 ∣ sigmaPE p2 e2 →
      M1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 21 →
      sM1 * sigmaPE p2 e2 < 2 * (M1 * p2 ^ e2) →
      sM1 * sigmaPE p2 e2 * sigmaPE p3 e3 < 2 * (M1 * p2 ^ e2 * p3 ^ e3) →
      sM1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 ≠
        2 * (M1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) + s := by
  induction l with
  | nil => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm2; cases hm2
  | cons q rest ih =>
    have hl_full := hl
    rw [List.pairwise_cons] at hl
    unfold checkP2List at hok
    dsimp only at hok
    by_cases hbd : sM1 * (prodN (q :: rest) 3).1 ≤ 2 * M1 * (prodN (q :: rest) 3).2
    · intro p2 e2 p3 e3 p4 e4 _ _ _ _ _ _ hp23 hp34 hge hp2_lt hm2 hm3 hm4 _ _ _ _ _ _ _ _ _ _ _ heq
      have hpr := prod_sigma_lt_prodN hl_full
        (fun x hx => by have := hlo x hx; omega) hhi
        [(p2, e2), (p3, e3), (p4, e4)] (by simp; omega)
        (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl; exact hge; omega; omega)
        (fun x hx _ => by simp at hx; rcases hx with rfl | rfl | rfl; exact hm2; exact hm3 (by assumption); exact hm4 (by assumption))
        M1 sM1 hbd
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hpr
      linarith
    · rw [if_neg hbd] at hok
      simp only [Bool.and_eq_true] at hok
      intro p2 e2 p3 e3 p4 e4 hp2 hp3 hp4 he2 he3 he4 hp23 hp34 hge hp2_lt hm2 hm3 hm4
        hbad2 hbad3 hnp1_2 hnp1_3 hnp2_3 hns1_2 hns1_3 hns2_3 hsz hM2def hdef
      by_cases hq_eq : p2 = q
      · rcases hq_eq with rfl
        have hq53 : 53 ≤ p2 := hlo p2 (List.mem_cons_self ..)
        have hq_mod : p2 % 3 = 1 ∨ p2 % 3 = 2 := by
          have : p2 % 3 ≠ 0 := fun h => by
            have := hp2.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h); omega
          omega
        have hndvd3 : ¬ 3 ∣ sigmaPE p2 e2 := fun h => by
          simp [badMod, Nat.mod_eq_zero_of_dvd h] at hbad2
        obtain ⟨k, hk⟩ := e_step_sound hp2 hq53 he2 hndvd3
        set e0 := if p2 % 3 = 1 then 1 else 2
        have hok1 := hok.1
        rw [if_neg (by simp [show s1 % p2 ≠ 0 from fun h => hns1_2 (Nat.dvd_of_mod_eq_zero h)])] at hok1
        have hstart : checkE2 15 s M1 sM1 p1 p2 rest s1 (p2 ^ e0) (sigmaPE p2 e0) = true := by
          rcases hq_mod with h1 | h2
          · simp only [e0, h1, ↓reduceIte, zero_add, pow_one, sigmaPE, beq_iff_eq] at hok1 ⊢; exact hok1
          · have hne : p2 % 3 ≠ 1 := by omega
            simp only [e0, hne, ↓reduceIte, zero_add, pow_one, sigmaPE, add_assoc] at hok1 ⊢
            simp only [show p2 ^ (1 + 1) = p2 * p2 by rw [pow_succ, pow_one]]
            simp only [beq_iff_eq, hne, ↓reduceIte] at hok1; exact hok1
        have hk_lt : k < 15 := by
          by_contra hge15
          have hke : 15 ≤ e2 := by
            rcases (show e0 = 1 ∨ e0 = 2 by dsimp only [e0]; split_ifs <;> omega) with he | he <;>
              (rw [he] at hk; omega)
          have h1 : 53 ^ 15 ≤ p2 ^ e2 := by
            calc 53 ^ 15 ≤ p2 ^ 15 := Nat.pow_le_pow_left hq53 15
              _ ≤ p2 ^ e2 := Nat.pow_le_pow_right (by omega) hke
          have h2 : p2 ^ e2 ≤ M1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
            have := Nat.le_mul_of_pos_left (p2 ^ e2) hM1
            exact (this.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp3.pos))).trans
              (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp4.pos))
          exact not_lt.mpr (pow53_15_ge.trans (h1.trans h2)) hsz
        have hge3 : nextHead rest ≤ p3 := nextHead_tail_le hl_full hhi (by omega) hm3
        have hm3' : p3 < 650 → p3 ∈ rest := fun h =>
          (List.mem_cons.mp (hm3 h)).resolve_left (by omega)
        have hm4' : p4 < 650 → p4 ∈ rest := fun h =>
          (List.mem_cons.mp (hm4 h)).resolve_left (by omega)
        rw [hk] at hbad2 hnp1_2 hns2_3 hsz hM2def hdef ⊢
        exact checkE2_sound 15 s M1 sM1 p1 p2 rest s1 hs0 hs hM1 hsM1 hl.2
          (fun x hx => hlo x (List.mem_cons_of_mem p2 hx))
          (fun x hx => hhi x (List.mem_cons_of_mem p2 hx))
          hq_mod hq53 e0 k p3 e3 p4 e4 hk_lt hp3 hp4 he3 he4 hp23 hp34 hge3 hm3' hm4'
          hbad2 hnp1_2 hbad3 hnp1_3 hnp2_3 hns1_3 hns2_3 hsz hM2def hdef hstart
      · have hq_lt : q < p2 := by
          have : q ≤ p2 := by simpa [nextHead] using hge
          omega
        have hge' : nextHead rest ≤ p2 := nextHead_tail_le hl_full hhi hq_lt (fun _ => hm2)
        have hm2' : p2 ∈ rest := (List.mem_cons.mp hm2).resolve_left hq_eq
        have hm3' : p3 < 650 → p3 ∈ rest := fun h => (List.mem_cons.mp (hm3 h)).resolve_left (by omega)
        have hm4' : p4 < 650 → p4 ∈ rest := fun h => (List.mem_cons.mp (hm4 h)).resolve_left (by omega)
        exact ih hl.2 (fun x hx => hlo x (List.mem_cons_of_mem q hx))
          (fun x hx => hhi x (List.mem_cons_of_mem q hx)) hok.2
          p2 e2 p3 e3 p4 e4 hp2 hp3 hp4 he2 he3 he4 hp23 hp34 hge' hp2_lt hm2' hm3' hm4'
          hbad2 hbad3 hnp1_2 hnp1_3 hnp2_3 hns1_2 hns1_3 hns2_3 hsz hM2def hdef

private lemma checkP2_sound {s M1 sM1 p1 : ℕ} {l : List ℕ} {s1 : ℕ}
    (hs0 : 0 < s) (hs : s ≤ 14) (hM1 : 0 < M1) (hsM1 : 15 ≤ sM1) (hM1def : sM1 < 2 * M1)
    (hl : l.Pairwise (· ≤ ·)) (hlo : ∀ x ∈ l, 53 ≤ x) (hhi : ∀ x ∈ l, x ≤ 650)
    (hok : checkP2 s M1 sM1 p1 l s1 = true) :
    ∀ p2 e2 p3 e3 p4 e4 : ℕ, p2.Prime → p3.Prime → p4.Prime → 1 ≤ e2 → 1 ≤ e3 → 1 ≤ e4 →
      p2 + 2 ≤ p3 → p3 + 2 ≤ p4 → nextHead l ≤ p2 →
      (p2 < 650 → p2 ∈ l) → (p3 < 650 → p3 ∈ l) → (p4 < 650 → p4 ∈ l) →
      badMod s (sigmaPE p2 e2) = false → badMod s (sigmaPE p3 e3) = false →
      ¬ p1 ∣ sigmaPE p2 e2 → ¬ p1 ∣ sigmaPE p3 e3 → ¬ p2 ∣ sigmaPE p3 e3 →
      ¬ p2 ∣ s1 → ¬ p3 ∣ s1 → ¬ p3 ∣ sigmaPE p2 e2 →
      M1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 21 →
      sM1 * sigmaPE p2 e2 < 2 * (M1 * p2 ^ e2) →
      sM1 * sigmaPE p2 e2 * sigmaPE p3 e3 < 2 * (M1 * p2 ^ e2 * p3 ^ e3) →
      sM1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 ≠
        2 * (M1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) + s := by
  unfold checkP2 at hok
  rw [if_neg (by omega)] at hok
  simp only [Bool.and_eq_true] at hok
  intro p2 e2 p3 e3 p4 e4 hp2 hp3 hp4 he2 he3 he4 hp23 hp34 hge hm2 hm3 hm4
    hbad2 hbad3 hnp1_2 hnp1_3 hnp2_3 hns1_2 hns1_3 hns2_3 hsz hM2def hdef
  by_cases hp2_lt : p2 < 650
  · exact checkP2List_sound hs0 hs hM1 hsM1 hl hlo hhi hok.2
      p2 e2 p3 e3 p4 e4 hp2 hp3 hp4 he2 he3 he4 hp23 hp34 hge hp2_lt (hm2 hp2_lt) hm3 hm4
      hbad2 hbad3 hnp1_2 hnp1_3 hnp2_3 hns1_2 hns1_3 hns2_3 hsz hM2def hdef
  · exact checkP2TailAll_sound hs0 hs hM1 hsM1 hM1def hok.1
      p2 e2 p3 e3 p4 e4 hp2 hp3 hp4 he2 he3 he4 hp23 hp34 (by omega)
      hbad2 hbad3 hnp1_2 hnp1_3 hnp2_3 hns1_2 hsz hM2def hdef

private lemma checkE1_sound (fuel s M sM p1 : ℕ) (rest : List ℕ)
    (hs0 : 0 < s) (hs : s ≤ 14) (hM : 0 < M) (hsM : 15 ≤ sM)
    (hrest_pw : rest.Pairwise (· ≤ ·)) (hrest_lo : ∀ x ∈ rest, 53 ≤ x) (hrest_hi : ∀ x ∈ rest, x ≤ 650)
    (hp1_mod : p1 % 3 = 1 ∨ p1 % 3 = 2) (hp1_53 : 53 ≤ p1) :
    ∀ e1 k p2 e2 p3 e3 p4 e4 : ℕ, k < fuel → p2.Prime → p3.Prime → p4.Prime →
      1 ≤ e2 → 1 ≤ e3 → 1 ≤ e4 → p1 + 2 ≤ p2 → p2 + 2 ≤ p3 → p3 + 2 ≤ p4 →
      nextHead rest ≤ p2 →
      (p2 < 650 → p2 ∈ rest) → (p3 < 650 → p3 ∈ rest) → (p4 < 650 → p4 ∈ rest) →
      badMod s (sigmaPE p1 (e1 + k * (if p1 % 3 = 1 then 1 else 2))) = false →
      badMod s (sigmaPE p2 e2) = false → badMod s (sigmaPE p3 e3) = false →
      ¬ p1 ∣ sigmaPE p2 e2 → ¬ p1 ∣ sigmaPE p3 e3 → ¬ p2 ∣ sigmaPE p3 e3 →
      ¬ p2 ∣ sigmaPE p1 (e1 + k * (if p1 % 3 = 1 then 1 else 2)) →
      ¬ p3 ∣ sigmaPE p1 (e1 + k * (if p1 % 3 = 1 then 1 else 2)) →
      ¬ p3 ∣ sigmaPE p2 e2 →
      M * p1 ^ (e1 + k * (if p1 % 3 = 1 then 1 else 2)) * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 21 →
      sM * sigmaPE p1 (e1 + k * (if p1 % 3 = 1 then 1 else 2)) <
        2 * (M * p1 ^ (e1 + k * (if p1 % 3 = 1 then 1 else 2))) →
      sM * sigmaPE p1 (e1 + k * (if p1 % 3 = 1 then 1 else 2)) * sigmaPE p2 e2 <
        2 * (M * p1 ^ (e1 + k * (if p1 % 3 = 1 then 1 else 2)) * p2 ^ e2) →
      sM * sigmaPE p1 (e1 + k * (if p1 % 3 = 1 then 1 else 2)) * sigmaPE p2 e2 * sigmaPE p3 e3 <
        2 * (M * p1 ^ (e1 + k * (if p1 % 3 = 1 then 1 else 2)) * p2 ^ e2 * p3 ^ e3) →
      checkE1 fuel s M sM p1 rest (p1 ^ e1) (sigmaPE p1 e1) = true →
      sM * sigmaPE p1 (e1 + k * (if p1 % 3 = 1 then 1 else 2)) * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 ≠
        2 * (M * p1 ^ (e1 + k * (if p1 % 3 = 1 then 1 else 2)) * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) + s := by
  induction fuel with
  | zero => intro _ k _ _ _ _ _ _ hk; omega
  | succ fuel ih =>
    intro e1 k p2 e2 p3 e3 p4 e4 hk hp2 hp3 hp4 he2 he3 he4 hp12 hp23 hp34 hge2 hm2 hm3 hm4
      hbad1 hbad2 hbad3 hnp1_2 hnp1_3 hnp2_3 hns1_2 hns1_3 hns2_3 hsz hM1def hM2def hdef hok
    set st := if p1 % 3 = 1 then 1 else 2
    have hpow2 : p1 + 2 ≤ p2 ^ e2 := by
      calc p1 + 2 ≤ p2 := hp12
        _ = p2 ^ 1 := (pow_one p2).symm
        _ ≤ p2 ^ e2 := Nat.pow_le_pow_right (by omega) he2
    have hpow3 : p1 + 4 ≤ p3 ^ e3 := by
      calc p1 + 4 ≤ p3 := by omega
        _ = p3 ^ 1 := (pow_one p3).symm
        _ ≤ p3 ^ e3 := Nat.pow_le_pow_right (by omega) he3
    have hpow4 : p1 + 6 ≤ p4 ^ e4 := by
      calc p1 + 6 ≤ p4 := by omega
        _ = p4 ^ 1 := (pow_one p4).symm
        _ ≤ p4 ^ e4 := Nat.pow_le_pow_right (by omega) he4
    have hcur_lt : M * p1 ^ e1 * (p1 + 2) * (p1 + 4) * (p1 + 6) < 10 ^ 21 := by
      have hp_le : p1 ^ e1 ≤ p1 ^ (e1 + k * st) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)
      have h1 : M * p1 ^ e1 * (p1 + 2) * (p1 + 4) * (p1 + 6) ≤
          M * p1 ^ (e1 + k * st) * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left M hp_le) hpow2) hpow3) hpow4
      exact lt_of_le_of_lt h1 hsz
    unfold checkE1 at hok
    rw [if_neg (by omega)] at hok
    simp only [Bool.and_eq_true] at hok
    cases k with
    | zero =>
      simp only [zero_mul, add_zero] at hbad1 hns1_2 hns1_3 hsz hM1def hM2def hdef ⊢
      have hok1 := hok.1
      rw [if_neg (by simp [hbad1])] at hok1
      have hsM1_lo : 15 ≤ sM * sigmaPE p1 e1 := by have := sigmaPE_pos p1 e1; nlinarith
      exact checkP2_sound hs0 hs (by positivity) hsM1_lo hM1def hrest_pw hrest_lo hrest_hi hok1
        p2 e2 p3 e3 p4 e4 hp2 hp3 hp4 he2 he3 he4 hp23 hp34 hge2 hm2 hm3 hm4
        hbad2 hbad3 hnp1_2 hnp1_3 hnp2_3 hns1_2 hns1_3 hns2_3 hsz hM2def hdef
    | succ k' =>
      obtain ⟨hpe, hsig⟩ := advance_sigmaPE (p := p1) (e := e1) hp1_mod
      have h2 := hok.2
      rw [hpe, hsig] at h2
      have heq_e : e1 + st + k' * st = e1 + (k' + 1) * st := by ring
      rw [← heq_e] at hbad1 hns1_2 hns1_3 hsz hM1def hM2def hdef ⊢
      exact ih (e1 + st) k' p2 e2 p3 e3 p4 e4 (by omega) hp2 hp3 hp4 he2 he3 he4 hp12 hp23 hp34 hge2 hm2 hm3 hm4
        hbad1 hbad2 hbad3 hnp1_2 hnp1_3 hnp2_3 hns1_2 hns1_3 hns2_3 hsz hM1def hM2def hdef h2

private lemma checkP1_sound {s M sM : ℕ} {l : List ℕ}
    (hs0 : 0 < s) (hs : s ≤ 14) (hM : 0 < M) (hsM : 15 ≤ sM)
    (hl : l.Pairwise (· ≤ ·)) (hlo : ∀ x ∈ l, 53 ≤ x) (hhi : ∀ x ∈ l, x ≤ 650)
    (hok : checkP1 s M sM l = true) :
    ∀ p1 e1 p2 e2 p3 e3 p4 e4 : ℕ, p1.Prime → p2.Prime → p3.Prime → p4.Prime →
      1 ≤ e1 → 1 ≤ e2 → 1 ≤ e3 → 1 ≤ e4 →
      p1 + 2 ≤ p2 → p2 + 2 ≤ p3 → p3 + 2 ≤ p4 → nextHead l ≤ p1 →
      (p1 < 650 → p1 ∈ l) → (p2 < 650 → p2 ∈ l) → (p3 < 650 → p3 ∈ l) → (p4 < 650 → p4 ∈ l) →
      badMod s (sigmaPE p1 e1) = false → badMod s (sigmaPE p2 e2) = false → badMod s (sigmaPE p3 e3) = false →
      ¬ p1 ∣ sigmaPE p2 e2 → ¬ p1 ∣ sigmaPE p3 e3 → ¬ p2 ∣ sigmaPE p3 e3 →
      ¬ p2 ∣ sigmaPE p1 e1 → ¬ p3 ∣ sigmaPE p1 e1 → ¬ p3 ∣ sigmaPE p2 e2 →
      M * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 21 →
      sM * sigmaPE p1 e1 < 2 * (M * p1 ^ e1) →
      sM * sigmaPE p1 e1 * sigmaPE p2 e2 < 2 * (M * p1 ^ e1 * p2 ^ e2) →
      sM * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 <
        2 * (M * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) →
      sM * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 ≠
        2 * (M * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) + s := by
  induction l with
  | nil =>
    intro p1 e1 p2 e2 p3 e3 p4 e4 _ _ _ _ _ _ _ _ hp12 hp23 hp34 hge hm1 hm2 hm3 hm4 _ _ _ _ _ _ _ _ _ _ _ _ _ heq
    unfold checkP1 at hok
    have hbd : sM * (prodN [] 4).1 ≤ 2 * M * (prodN [] 4).2 := by
      have h := of_decide_eq_true hok
      simpa [prodN, nextHead, mul_assoc] using h
    have hpr := prod_sigma_lt_prodN (l := []) (by simp) (by simp) (by simp)
      [(p1, e1), (p2, e2), (p3, e3), (p4, e4)] (by simp; omega)
      (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl | rfl; exact hge; omega; omega; omega)
      (fun x hx hxhi => by simp at hx; rcases hx with rfl | rfl | rfl | rfl; exact hm1 hxhi; exact hm2 hxhi; exact hm3 hxhi; exact hm4 hxhi)
      M sM hbd
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hpr
    linarith
  | cons q rest ih =>
    have hl_full := hl
    rw [List.pairwise_cons] at hl
    unfold checkP1 at hok
    dsimp only at hok
    by_cases hbd : sM * (prodN (q :: rest) 4).1 ≤ 2 * M * (prodN (q :: rest) 4).2
    · intro p1 e1 p2 e2 p3 e3 p4 e4 _ _ _ _ _ _ _ _ hp12 hp23 hp34 hge hm1 hm2 hm3 hm4 _ _ _ _ _ _ _ _ _ _ _ _ _ heq
      have hpr := prod_sigma_lt_prodN hl_full
        (fun x hx => by have := hlo x hx; omega) hhi
        [(p1, e1), (p2, e2), (p3, e3), (p4, e4)] (by simp; omega)
        (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl | rfl; exact hge; omega; omega; omega)
        (fun x hx hxhi => by simp at hx; rcases hx with rfl | rfl | rfl | rfl; exact hm1 hxhi; exact hm2 hxhi; exact hm3 hxhi; exact hm4 hxhi)
        M sM hbd
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hpr
      linarith
    · rw [if_neg hbd] at hok
      simp only [Bool.and_eq_true] at hok
      intro p1 e1 p2 e2 p3 e3 p4 e4 hp1 hp2 hp3 hp4 he1 he2 he3 he4 hp12 hp23 hp34 hge hm1 hm2 hm3 hm4
        hbad1 hbad2 hbad3 hnp1_2 hnp1_3 hnp2_3 hns1_2 hns1_3 hns2_3 hsz hM1def hM2def hdef
      by_cases hq_eq : p1 = q
      · rcases hq_eq with rfl
        have hq53 : 53 ≤ p1 := hlo p1 (List.mem_cons_self ..)
        have hq_mod : p1 % 3 = 1 ∨ p1 % 3 = 2 := by
          have : p1 % 3 ≠ 0 := fun h => by
            have := hp1.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h); omega
          omega
        have hndvd3 : ¬ 3 ∣ sigmaPE p1 e1 := fun h => by
          simp [badMod, Nat.mod_eq_zero_of_dvd h] at hbad1
        obtain ⟨k, hk⟩ := e_step_sound hp1 hq53 he1 hndvd3
        set e0 := if p1 % 3 = 1 then 1 else 2
        have hok1 := hok.1
        have hstart : checkE1 15 s M sM p1 rest (p1 ^ e0) (sigmaPE p1 e0) = true := by
          rcases hq_mod with h1 | h2
          · simp only [e0, h1, ↓reduceIte, zero_add, pow_one, sigmaPE, beq_iff_eq] at hok1 ⊢; exact hok1
          · have hne : p1 % 3 ≠ 1 := by omega
            simp only [e0, hne, ↓reduceIte, zero_add, pow_one, sigmaPE, add_assoc] at hok1 ⊢
            simp only [show p1 ^ (1 + 1) = p1 * p1 by rw [pow_succ, pow_one]]
            simp only [beq_iff_eq, hne, ↓reduceIte] at hok1; exact hok1
        have hk_lt : k < 15 := by
          by_contra hge15
          have hke : 15 ≤ e1 := by
            rcases (show e0 = 1 ∨ e0 = 2 by dsimp only [e0]; split_ifs <;> omega) with he | he <;>
              (rw [he] at hk; omega)
          have h1 : 53 ^ 15 ≤ p1 ^ e1 := by
            calc 53 ^ 15 ≤ p1 ^ 15 := Nat.pow_le_pow_left hq53 15
              _ ≤ p1 ^ e1 := Nat.pow_le_pow_right (by omega) hke
          have h2 : p1 ^ e1 ≤ M * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
            have := Nat.le_mul_of_pos_left (p1 ^ e1) hM
            exact ((this.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp2.pos))).trans
              (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp3.pos))).trans
              (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp4.pos))
          exact not_lt.mpr (pow53_15_ge.trans (h1.trans h2)) hsz
        have hge2 : nextHead rest ≤ p2 := nextHead_tail_le hl_full hhi (by omega) hm2
        have hm2' : p2 < 650 → p2 ∈ rest := fun h => (List.mem_cons.mp (hm2 h)).resolve_left (by omega)
        have hm3' : p3 < 650 → p3 ∈ rest := fun h => (List.mem_cons.mp (hm3 h)).resolve_left (by omega)
        have hm4' : p4 < 650 → p4 ∈ rest := fun h => (List.mem_cons.mp (hm4 h)).resolve_left (by omega)
        rw [hk] at hbad1 hns1_2 hns1_3 hsz hM1def hM2def hdef ⊢
        exact checkE1_sound 15 s M sM p1 rest hs0 hs hM hsM hl.2
          (fun x hx => hlo x (List.mem_cons_of_mem p1 hx))
          (fun x hx => hhi x (List.mem_cons_of_mem p1 hx))
          hq_mod hq53 e0 k p2 e2 p3 e3 p4 e4 hk_lt hp2 hp3 hp4 he2 he3 he4 hp12 hp23 hp34
          hge2 hm2' hm3' hm4' hbad1 hbad2 hbad3 hnp1_2 hnp1_3 hnp2_3 hns1_2 hns1_3 hns2_3 hsz hM1def hM2def hdef hstart
      · have hq_lt : q < p1 := by
          have : q ≤ p1 := by simpa [nextHead] using hge
          omega
        have hge' : nextHead rest ≤ p1 := nextHead_tail_le hl_full hhi hq_lt hm1
        have hm1' : p1 < 650 → p1 ∈ rest := fun h => (List.mem_cons.mp (hm1 h)).resolve_left hq_eq
        have hm2' : p2 < 650 → p2 ∈ rest := fun h => (List.mem_cons.mp (hm2 h)).resolve_left (by omega)
        have hm3' : p3 < 650 → p3 ∈ rest := fun h => (List.mem_cons.mp (hm3 h)).resolve_left (by omega)
        have hm4' : p4 < 650 → p4 ∈ rest := fun h => (List.mem_cons.mp (hm4 h)).resolve_left (by omega)
        exact ih hl.2 (fun x hx => hlo x (List.mem_cons_of_mem q hx))
          (fun x hx => hhi x (List.mem_cons_of_mem q hx)) hok.2
          p1 e1 p2 e2 p3 e3 p4 e4 hp1 hp2 hp3 hp4 he1 he2 he3 he4 hp12 hp23 hp34
          hge' hm1' hm2' hm3' hm4' hbad1 hbad2 hbad3 hnp1_2 hnp1_3 hnp2_3 hns1_2 hns1_3 hns2_3 hsz hM1def hM2def hdef

private lemma checkABC_sound {s a b c : ℕ} (hs0 : 0 < s) (hs : s ≤ 14) (ha : 2 ≤ a)
    (hok : checkABC s a b c = true) :
    ∀ p1 e1 p2 e2 p3 e3 p4 e4 : ℕ, p1.Prime → p2.Prime → p3.Prime → p4.Prime →
      53 ≤ p1 → 1 ≤ e1 → 1 ≤ e2 → 1 ≤ e3 → 1 ≤ e4 →
      p1 + 2 ≤ p2 → p2 + 2 ≤ p3 → p3 + 2 ≤ p4 →
      let M := 3 * 5 ^ a * 7 ^ b * 47 ^ c
      let sM := 4 * sigmaPE 5 a * sigmaPE 7 b * sigmaPE 47 c
      badMod s sM = false →
      badMod s (sigmaPE p1 e1) = false → badMod s (sigmaPE p2 e2) = false → badMod s (sigmaPE p3 e3) = false →
      ¬ p1 ∣ sM → ¬ p2 ∣ sM → ¬ p3 ∣ sM → ¬ p4 ∣ sM →
      ¬ p1 ∣ sigmaPE p2 e2 → ¬ p1 ∣ sigmaPE p3 e3 → ¬ p2 ∣ sigmaPE p3 e3 →
      ¬ p2 ∣ sigmaPE p1 e1 → ¬ p3 ∣ sigmaPE p1 e1 → ¬ p3 ∣ sigmaPE p2 e2 →
      M * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 < 10 ^ 21 →
      sM * sigmaPE p1 e1 < 2 * (M * p1 ^ e1) →
      sM * sigmaPE p1 e1 * sigmaPE p2 e2 < 2 * (M * p1 ^ e1 * p2 ^ e2) →
      sM * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 <
        2 * (M * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) →
      sM * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4 ≠
        2 * (M * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) + s := by
  intro p1 e1 p2 e2 p3 e3 p4 e4 hp1 hp2 hp3 hp4 hp1_53 he1 he2 he3 he4 hp12 hp23 hp34 M sM
    hbadM hbad1 hbad2 hbad3 hnp1M hnp2M hnp3M hnp4M hnp1_2 hnp1_3 hnp2_3 hns1_2 hns1_3 hns2_3 hsz hM1def hM2def hdef
  set l := primes53_650.filter (fun p => sM % p != 0)
  unfold checkABC at hok
  dsimp only at hok
  change (if badMod s sM then true else checkP1 s M sM l) = true at hok
  rw [hbadM] at hok
  change checkP1 s M sM l = true at hok
  have hM_pos : 0 < M := by positivity
  have hsM_lo : 15 ≤ sM := by
    have h5 : 26 ≤ sigmaPE 5 a := by
      have := sigmaPE_ge_add_one 5 (by omega : 1 ≤ a)
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 5) ha
      omega
    have h7 : 1 ≤ sigmaPE 7 b := sigmaPE_pos 7 b
    have h47 : 1 ≤ sigmaPE 47 c := sigmaPE_pos 47 c
    have h1 : 4 * 26 * 1 * 1 ≤ 4 * sigmaPE 5 a * sigmaPE 7 b * sigmaPE 47 c := by gcongr
    omega
  have hl_pw : l.Pairwise (· ≤ ·) := primes53_650_pw.filter _
  have hl_lo : ∀ x ∈ l, 53 ≤ x := fun x hx => primes53_650_lo x (List.mem_of_mem_filter hx)
  have hl_hi : ∀ x ∈ l, x ≤ 650 := fun x hx => primes53_650_hi x (List.mem_of_mem_filter hx)
  have hmem : ∀ p, p.Prime → 53 ≤ p → ¬ p ∣ sM → p < 650 → p ∈ l := fun p hp h53 hnd hhi =>
    List.mem_filter.mpr ⟨mem_primes53_650 hp h53 hhi,
      by simp [show sM % p ≠ 0 from fun h => hnd (Nat.dvd_of_mod_eq_zero h)]⟩
  have hm1 := hmem p1 hp1 hp1_53 hnp1M
  have hm2 := hmem p2 hp2 (by omega) hnp2M
  have hm3 := hmem p3 hp3 (by omega) hnp3M
  have hm4 := hmem p4 hp4 (by omega) hnp4M
  have hge := nextHead_le_of_mem hl_pw hl_hi hm1
  exact checkP1_sound hs0 hs hM_pos hsM_lo hl_pw hl_lo hl_hi hok
    p1 e1 p2 e2 p3 e3 p4 e4 hp1 hp2 hp3 hp4 he1 he2 he3 he4 hp12 hp23 hp34
    hge hm1 hm2 hm3 hm4 hbad1 hbad2 hbad3 hnp1_2 hnp1_3 hnp2_3 hns1_2 hns1_3 hns2_3 hsz hM1def hM2def hdef

/-! ### Part 5: Certified evaluations for all 21 `(a, b, c)` triples (`s = 2` and `s = 14`) -/

private theorem chk_2_2_1_2 : checkABC 2 2 1 2 = true := by decide
private theorem chk_2_2_1_4 : checkABC 2 2 1 4 = true := by decide
private theorem chk_2_2_1_6 : checkABC 2 2 1 6 = true := by decide
private theorem chk_2_2_4_4 : checkABC 2 2 4 4 = true := by decide
private theorem chk_2_2_6_2 : checkABC 2 2 6 2 = true := by decide
private theorem chk_2_2_9_2 : checkABC 2 2 9 2 = true := by decide
private theorem chk_2_4_1_2 : checkABC 2 4 1 2 = true := by decide
private theorem chk_2_4_1_4 : checkABC 2 4 1 4 = true := by decide
private theorem chk_2_4_4_2 : checkABC 2 4 4 2 = true := by decide
private theorem chk_2_4_4_4 : checkABC 2 4 4 4 = true := by decide
private theorem chk_2_4_6_2 : checkABC 2 4 6 2 = true := by decide
private theorem chk_2_6_1_2 : checkABC 2 6 1 2 = true := by decide
private theorem chk_2_6_1_4 : checkABC 2 6 1 4 = true := by decide
private theorem chk_2_6_4_2 : checkABC 2 6 4 2 = true := by decide
private theorem chk_2_6_6_2 : checkABC 2 6 6 2 = true := by decide
private theorem chk_2_8_1_2 : checkABC 2 8 1 2 = true := by decide
private theorem chk_2_8_1_4 : checkABC 2 8 1 4 = true := by decide
private theorem chk_2_8_4_2 : checkABC 2 8 4 2 = true := by decide
private theorem chk_2_10_1_2 : checkABC 2 10 1 2 = true := by decide
private theorem chk_2_12_1_2 : checkABC 2 12 1 2 = true := by decide

private theorem chk_14_2_1_2 : checkABC 14 2 1 2 = true := by decide
private theorem chk_14_2_1_4 : checkABC 14 2 1 4 = true := by decide
private theorem chk_14_2_1_6 : checkABC 14 2 1 6 = true := by decide
private def checkP1Take : ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _ => true
  | _, _, _, _, [] => true
  | k + 1, s, M, sM, p1 :: rest =>
    let (pn, pd) := prodN (p1 :: rest) 4
    if sM * pn ≤ 2 * M * pd then true
    else
      let okHere :=
        if p1 % 3 == 1 then
          checkE1 15 s M sM p1 rest p1 (1 + p1)
        else
          checkE1 15 s M sM p1 rest (p1 * p1) (1 + p1 + p1 * p1)
      okHere && checkP1Take k s M sM rest

private lemma checkP1_of_split (k s M sM : ℕ) (l : List ℕ)
    (h1 : checkP1Take k s M sM l = true) (h2 : checkP1 s M sM (l.drop k) = true) :
    checkP1 s M sM l = true := by
  induction k generalizing l with
  | zero => simpa using h2
  | succ k ih =>
    cases l with
    | nil => simpa using h2
    | cons p1 rest =>
      simp only [checkP1Take] at h1
      simp only [checkP1]
      simp only [List.drop_succ_cons] at h2
      by_cases hbd : sM * (prodN (p1 :: rest) 4).1 ≤ 2 * M * (prodN (p1 :: rest) 4).2
      · simp [hbd]
      · simp only [hbd, ↓reduceIte, Bool.and_eq_true] at h1 ⊢
        exact ⟨h1.1, ih rest h1.2 h2⟩

private lemma checkP1_of_drop (i k s M sM : ℕ) (l : List ℕ)
    (h1 : checkP1Take k s M sM (l.drop i) = true)
    (h2 : checkP1 s M sM (l.drop (i + k)) = true) :
    checkP1 s M sM (l.drop i) = true := by
  refine checkP1_of_split k s M sM (l.drop i) h1 ?_
  convert h2 using 2
  rw [List.drop_drop]

private def L_14_2_4_2 : List ℕ :=
  primes53_650.filter (fun p => (4 * sigmaPE 5 2 * sigmaPE 7 4 * sigmaPE 47 2) % p != 0)
private abbrev M_14_2_4_2 : ℕ := 3 * 5 ^ 2 * 7 ^ 4 * 47 ^ 2
private abbrev sM_14_2_4_2 : ℕ := 4 * sigmaPE 5 2 * sigmaPE 7 4 * sigmaPE 47 2
private abbrev M_73 : ℕ := M_14_2_4_2 * 73
private abbrev sM_73 : ℕ := sM_14_2_4_2 * 74

private theorem chk2_242_t0 : checkBin 6 (p2tStop M_73 sM_73) (p2tOk 2 M_73 sM_73 73 74) 6 865 = true := by decide
private theorem chk2_242_t1 : checkBin 6 (p2tStop M_73 sM_73) (p2tOk 2 M_73 sM_73 73 74) 6 1249 = true := by decide
private theorem chk2_242_t2 : checkBin 6 (p2tStop M_73 sM_73) (p2tOk 2 M_73 sM_73 73 74) 6 1633 = true := by decide
private theorem chk2_242_t3 : checkBin 6 (p2tStop M_73 sM_73) (p2tOk 2 M_73 sM_73 73 74) 6 2017 = true := by decide
private theorem chk2_242_t4 : checkBin 6 (p2tStop M_73 sM_73) (p2tOk 2 M_73 sM_73 73 74) 6 2401 = true := by decide
private theorem chk14_242_t0 : checkBin 6 (p2tStop M_73 sM_73) (p2tOk 14 M_73 sM_73 73 74) 6 865 = true := by decide
private theorem chk14_242_t1a : checkBin 6 (p2tStop M_73 sM_73) (p2tOk 14 M_73 sM_73 73 74) 5 1249 = true := by decide
private theorem chk14_242_t1b : checkBin 6 (p2tStop M_73 sM_73) (p2tOk 14 M_73 sM_73 73 74) 5 1441 = true := by decide
private theorem chk14_242_t1 : checkBin 6 (p2tStop M_73 sM_73) (p2tOk 14 M_73 sM_73 73 74) 6 1249 = true :=
  checkBin_succ_of_and 6 (p2tStop M_73 sM_73) (p2tOk 14 M_73 sM_73 73 74) 5 1249 chk14_242_t1a chk14_242_t1b
private theorem chk14_242_t2 : checkBin 6 (p2tStop M_73 sM_73) (p2tOk 14 M_73 sM_73 73 74) 6 1633 = true := by decide
private theorem chk14_242_t3 : checkBin 6 (p2tStop M_73 sM_73) (p2tOk 14 M_73 sM_73 73 74) 6 2017 = true := by decide
private theorem chk14_242_t4 : checkBin 6 (p2tStop M_73 sM_73) (p2tOk 14 M_73 sM_73 73 74) 6 2401 = true := by decide

private lemma chk_p1_73 (s : ℕ)
    (c0 : checkBin 6 (p2tStop M_73 sM_73) (p2tOk s M_73 sM_73 73 74) 6 865 = true)
    (c1 : checkBin 6 (p2tStop M_73 sM_73) (p2tOk s M_73 sM_73 73 74) 6 1249 = true)
    (c2 : checkBin 6 (p2tStop M_73 sM_73) (p2tOk s M_73 sM_73 73 74) 6 1633 = true)
    (c3 : checkBin 6 (p2tStop M_73 sM_73) (p2tOk s M_73 sM_73 73 74) 6 2017 = true)
    (c4 : checkBin 6 (p2tStop M_73 sM_73) (p2tOk s M_73 sM_73 73 74) 6 2401 = true)
    (hlist : checkP2List s M_73 sM_73 73 (L_14_2_4_2.drop 5) 74 = true)
    (hbm : badMod s 74 = false)
    (hrest_e : checkE1 14 s M_14_2_4_2 sM_14_2_4_2 73 (L_14_2_4_2.drop 5) 5329 5403 = true) :
    checkP1Take 1 s M_14_2_4_2 sM_14_2_4_2 (L_14_2_4_2.drop 4) = true := by
  have hdrop : L_14_2_4_2.drop 4 = 73 :: L_14_2_4_2.drop 5 := by decide
  have ht : checkP2Tail s M_73 sM_73 73 74 865 = true :=
    checkBinTop9_of_5 6 (p2tStop M_73 sM_73) (p2tOk s M_73 sM_73 73 74) 865
      c0 c1 c2 c3 c4 (by decide) (by decide) (by decide) (by decide)
  have hta : checkP2TailAll s M_73 sM_73 73 74 = true := by
    unfold checkP2TailAll
    rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    exact ht
  have hp2 : checkP2 s M_73 sM_73 73 (L_14_2_4_2.drop 5) 74 = true := by
    unfold checkP2; rw [if_neg (by decide)]; simp [hta, hlist]
  rw [hdrop]; unfold checkP1Take; dsimp only
  rw [if_neg (by decide : ¬ sM_14_2_4_2 * (prodN (73 :: L_14_2_4_2.drop 5) 4).1 ≤ 2 * M_14_2_4_2 * (prodN (73 :: L_14_2_4_2.drop 5) 4).2)]
  have hm73 : (73 % 3 == 1) = true := by decide
  rw [if_pos hm73]
  simp only [Bool.and_eq_true]
  refine ⟨?_, rfl⟩
  unfold checkE1; rw [if_neg (by decide)]
  simp [hbm, hp2, hrest_e]

private theorem chk2_242_s0 : checkP1Take 4 2 M_14_2_4_2 sM_14_2_4_2 (L_14_2_4_2.drop 0) = true := by decide
private theorem chk2_242_s1 : checkP1Take 1 2 M_14_2_4_2 sM_14_2_4_2 (L_14_2_4_2.drop 4) = true :=
  chk_p1_73 2 chk2_242_t0 chk2_242_t1 chk2_242_t2 chk2_242_t3 chk2_242_t4 (by decide) (by decide) (by decide)
private theorem chk2_242_s2 : checkP1 2 M_14_2_4_2 sM_14_2_4_2 (L_14_2_4_2.drop 5) = true := by decide

private theorem chk_2_2_4_2 : checkABC 2 2 4 2 = true := by
  unfold checkABC; dsimp only
  have hbm : badMod 2 sM_14_2_4_2 = false := by decide
  change (if badMod 2 sM_14_2_4_2 then true else checkP1 2 M_14_2_4_2 sM_14_2_4_2 (L_14_2_4_2.drop 0)) = true
  rw [hbm]
  change checkP1 2 M_14_2_4_2 sM_14_2_4_2 (L_14_2_4_2.drop 0) = true
  refine checkP1_of_drop 0 4 _ _ _ _ chk2_242_s0 ?_
  exact checkP1_of_drop 4 1 _ _ _ _ chk2_242_s1 chk2_242_s2

private theorem chk14_242_s0 : checkP1Take 2 14 M_14_2_4_2 sM_14_2_4_2 (L_14_2_4_2.drop 0) = true := by decide
private theorem chk14_242_s1 : checkP1Take 2 14 M_14_2_4_2 sM_14_2_4_2 (L_14_2_4_2.drop 2) = true := by decide
private theorem chk14_242_s2a : checkP1Take 1 14 M_14_2_4_2 sM_14_2_4_2 (L_14_2_4_2.drop 4) = true :=
  chk_p1_73 14 chk14_242_t0 chk14_242_t1 chk14_242_t2 chk14_242_t3 chk14_242_t4 (by decide) (by decide) (by decide)
private theorem chk14_242_s2b : checkP1Take 1 14 M_14_2_4_2 sM_14_2_4_2 (L_14_2_4_2.drop 5) = true := by decide
private theorem chk14_242_s3 : checkP1Take 3 14 M_14_2_4_2 sM_14_2_4_2 (L_14_2_4_2.drop 6) = true := by decide
private theorem chk14_242_s4 : checkP1Take 3 14 M_14_2_4_2 sM_14_2_4_2 (L_14_2_4_2.drop 9) = true := by decide
private theorem chk14_242_s5 : checkP1Take 4 14 M_14_2_4_2 sM_14_2_4_2 (L_14_2_4_2.drop 12) = true := by decide
private theorem chk14_242_s6 : checkP1Take 6 14 M_14_2_4_2 sM_14_2_4_2 (L_14_2_4_2.drop 16) = true := by decide
private theorem chk14_242_s7 : checkP1Take 10 14 M_14_2_4_2 sM_14_2_4_2 (L_14_2_4_2.drop 22) = true := by decide
private theorem chk14_242_s8 : checkP1 14 M_14_2_4_2 sM_14_2_4_2 (L_14_2_4_2.drop 32) = true := by decide

private theorem chk_14_2_4_2 : checkABC 14 2 4 2 = true := by
  unfold checkABC; dsimp only
  have hbm : badMod 14 sM_14_2_4_2 = false := by decide
  change (if badMod 14 sM_14_2_4_2 then true else checkP1 14 M_14_2_4_2 sM_14_2_4_2 (L_14_2_4_2.drop 0)) = true
  rw [hbm]
  change checkP1 14 M_14_2_4_2 sM_14_2_4_2 (L_14_2_4_2.drop 0) = true
  refine checkP1_of_drop 0 2 _ _ _ _ chk14_242_s0 ?_
  refine checkP1_of_drop 2 2 _ _ _ _ chk14_242_s1 ?_
  refine checkP1_of_drop 4 1 _ _ _ _ chk14_242_s2a ?_
  refine checkP1_of_drop 5 1 _ _ _ _ chk14_242_s2b ?_
  refine checkP1_of_drop 6 3 _ _ _ _ chk14_242_s3 ?_
  refine checkP1_of_drop 9 3 _ _ _ _ chk14_242_s4 ?_
  refine checkP1_of_drop 12 4 _ _ _ _ chk14_242_s5 ?_
  refine checkP1_of_drop 16 6 _ _ _ _ chk14_242_s6 ?_
  refine checkP1_of_drop 22 10 _ _ _ _ chk14_242_s7 chk14_242_s8
private theorem chk_14_2_4_4 : checkABC 14 2 4 4 = true := by decide
private theorem chk_14_2_6_2 : checkABC 14 2 6 2 = true := by decide
private theorem chk_14_2_9_2 : checkABC 14 2 9 2 = true := by decide
private theorem chk_14_4_1_2 : checkABC 14 4 1 2 = true := by decide
private theorem chk_14_4_1_4 : checkABC 14 4 1 4 = true := by decide
private theorem chk_14_4_4_2 : checkABC 14 4 4 2 = true := by decide
private theorem chk_14_4_4_4 : checkABC 14 4 4 4 = true := by decide
private theorem chk_14_4_6_2 : checkABC 14 4 6 2 = true := by decide
private theorem chk_14_6_1_2 : checkABC 14 6 1 2 = true := by decide
private theorem chk_14_6_1_4 : checkABC 14 6 1 4 = true := by decide
private theorem chk_14_6_4_2 : checkABC 14 6 4 2 = true := by decide
private theorem chk_14_6_6_2 : checkABC 14 6 6 2 = true := by decide
private theorem chk_14_8_1_2 : checkABC 14 8 1 2 = true := by decide
private theorem chk_14_8_1_4 : checkABC 14 8 1 4 = true := by decide
private theorem chk_14_8_4_2 : checkABC 14 8 4 2 = true := by decide
private theorem chk_14_10_1_2 : checkABC 14 10 1 2 = true := by decide
private theorem chk_14_12_1_2 : checkABC 14 12 1 2 = true := by decide

private lemma checkABC_all {s a b c : ℕ} (hs : s = 2 ∨ s = 14)
    (ha2 : 2 ≤ a) (hb1 : 1 ≤ b) (hc2 : 2 ≤ c) (haE : a % 2 = 0) (hcE : c % 2 = 0)
    (hb3 : b % 3 ≠ 2) (hb4 : b % 4 ≠ 3)
    (hsz : 3 * 5 ^ a * 7 ^ b * 47 ^ c * 23569729 < 10 ^ 21) :
    checkABC s a b c = true := by
  have ha13 : a ≤ 13 := by
    by_contra h
    have h1 : 5 ^ 14 ≤ 5 ^ a := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 7 ^ 1 ≤ 7 ^ b := Nat.pow_le_pow_right (by decide) hb1
    have h3 : 47 ^ 2 ≤ 47 ^ c := Nat.pow_le_pow_right (by decide) hc2
    have h4 : 3 * 5 ^ 14 * 7 ^ 1 * 47 ^ 2 * 23569729 ≤ 3 * 5 ^ a * 7 ^ b * 47 ^ c * 23569729 := by
      gcongr
    have : 10 ^ 21 ≤ 3 * 5 ^ 14 * 7 ^ 1 * 47 ^ 2 * 23569729 := by decide
    omega
  have hb9 : b ≤ 9 := by
    by_contra h
    have h1 : 5 ^ 2 ≤ 5 ^ a := Nat.pow_le_pow_right (by decide) ha2
    have h2 : 7 ^ 10 ≤ 7 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 47 ^ 2 ≤ 47 ^ c := Nat.pow_le_pow_right (by decide) hc2
    have h4 : 3 * 5 ^ 2 * 7 ^ 10 * 47 ^ 2 * 23569729 ≤ 3 * 5 ^ a * 7 ^ b * 47 ^ c * 23569729 := by
      gcongr
    have : 10 ^ 21 ≤ 3 * 5 ^ 2 * 7 ^ 10 * 47 ^ 2 * 23569729 := by decide
    omega
  have hc7 : c ≤ 7 := by
    by_contra h
    have h1 : 5 ^ 2 ≤ 5 ^ a := Nat.pow_le_pow_right (by decide) ha2
    have h2 : 7 ^ 1 ≤ 7 ^ b := Nat.pow_le_pow_right (by decide) hb1
    have h3 : 47 ^ 8 ≤ 47 ^ c := Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : 3 * 5 ^ 2 * 7 ^ 1 * 47 ^ 8 * 23569729 ≤ 3 * 5 ^ a * 7 ^ b * 47 ^ c * 23569729 := by
      gcongr
    have : 10 ^ 21 ≤ 3 * 5 ^ 2 * 7 ^ 1 * 47 ^ 8 * 23569729 := by decide
    omega
  have hchk : (List.range 14).all (fun a =>
    (List.range 10).all (fun b =>
      (List.range 8).all (fun c =>
        !(2 ≤ a && 1 ≤ b && 2 ≤ c && a % 2 == 0 && c % 2 == 0 && b % 3 != 2 && b % 4 != 3 &&
          3 * 5 ^ a * 7 ^ b * 47 ^ c * 23569729 < 10 ^ 21) ||
        [(2,1,2), (2,1,4), (2,1,6), (2,4,2), (2,4,4), (2,6,2), (2,9,2),
         (4,1,2), (4,1,4), (4,4,2), (4,4,4), (4,6,2),
         (6,1,2), (6,1,4), (6,4,2), (6,6,2),
         (8,1,2), (8,1,4), (8,4,2), (10,1,2), (12,1,2)].contains (a, b, c)))) = true := by decide
  have hm := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp hchk a (List.mem_range.mpr (by omega)))
      b (List.mem_range.mpr (by omega))) c (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, decide_eq_true_eq, beq_eq_false_iff_ne, bne_eq_false_iff_eq,
    List.contains_eq_mem] at hm
  have hmem : (a, b, c) ∈
      [(2,1,2), (2,1,4), (2,1,6), (2,4,2), (2,4,4), (2,6,2), (2,9,2),
       (4,1,2), (4,1,4), (4,4,2), (4,4,4), (4,6,2),
       (6,1,2), (6,1,4), (6,4,2), (6,6,2),
       (8,1,2), (8,1,4), (8,4,2), (10,1,2), (12,1,2)] := by
    rcases hm with hbad | hok
    · exfalso
      rcases hbad with (((((((h | h) | h) | h) | h) | h) | h) | h) <;> omega
    · simpa [List.contains_eq_mem] using hok
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hs with rfl | rfl
  · rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩
    · exact chk_2_2_1_2
    · exact chk_2_2_1_4
    · exact chk_2_2_1_6
    · exact chk_2_2_4_2
    · exact chk_2_2_4_4
    · exact chk_2_2_6_2
    · exact chk_2_2_9_2
    · exact chk_2_4_1_2
    · exact chk_2_4_1_4
    · exact chk_2_4_4_2
    · exact chk_2_4_4_4
    · exact chk_2_4_6_2
    · exact chk_2_6_1_2
    · exact chk_2_6_1_4
    · exact chk_2_6_4_2
    · exact chk_2_6_6_2
    · exact chk_2_8_1_2
    · exact chk_2_8_1_4
    · exact chk_2_8_4_2
    · exact chk_2_10_1_2
    · exact chk_2_12_1_2
  · rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩
    · exact chk_14_2_1_2
    · exact chk_14_2_1_4
    · exact chk_14_2_1_6
    · exact chk_14_2_4_2
    · exact chk_14_2_4_4
    · exact chk_14_2_6_2
    · exact chk_14_2_9_2
    · exact chk_14_4_1_2
    · exact chk_14_4_1_4
    · exact chk_14_4_4_2
    · exact chk_14_4_4_4
    · exact chk_14_4_6_2
    · exact chk_14_6_1_2
    · exact chk_14_6_1_4
    · exact chk_14_6_4_2
    · exact chk_14_6_6_2
    · exact chk_14_8_1_2
    · exact chk_14_8_1_4
    · exact chk_14_8_4_2
    · exact chk_14_10_1_2
    · exact chk_14_12_1_2

/-! ### Part 6: Top-level reduction to `{2, 14, 17}` and final elimination -/

private lemma next_mod3_one_primes {p1 p2 p3 p4 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h53 : 53 ≤ p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (m1 : p1 % 3 = 1) (m2 : p2 % 3 = 1) (m3 : p3 % 3 = 1) (m4 : p4 % 3 = 1) :
    61 ≤ p1 ∧ 67 ≤ p2 ∧ 73 ≤ p3 ∧ 79 ≤ p4 := by
  have hcheck : (List.range 80).all (fun p =>
      !(53 ≤ p && p % 3 == 1) ||
      p == 61 || p == 67 || p == 73 || p == 79 ||
      (List.range 10).any (fun d => 2 ≤ d && d < p && p % d == 0)) = true := by decide
  have cls : ∀ p, p.Prime → 53 ≤ p → p % 3 = 1 → p < 80 →
      p = 61 ∨ p = 67 ∨ p = 73 ∨ p = 79 := by
    intro p hp hlo hm hhi
    have h := List.all_eq_true.mp hcheck p (List.mem_range.mpr hhi)
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_eq_false_iff_ne, beq_iff_eq,
      List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with (((((h | h) | h) | h) | h) | h) | ⟨d, _, ⟨hd2, hdp⟩, hdvd⟩
    · exact absurd hlo h
    · exact absurd hm h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hdvd); omega
  have g1 : 61 ≤ p1 := by
    by_contra h
    rcases cls p1 hp1 h53 m1 (by omega) with rfl | rfl | rfl | rfl <;> omega
  have g2 : 67 ≤ p2 := by
    by_contra h
    rcases cls p2 hp2 (by omega) m2 (by omega) with rfl | rfl | rfl | rfl <;> omega
  have g3 : 73 ≤ p3 := by
    by_contra h
    rcases cls p3 hp3 (by omega) m3 (by omega) with rfl | rfl | rfl | rfl <;> omega
  have g4 : 79 ≤ p4 := by
    by_contra h
    rcases cls p4 hp4 (by omega) m4 (by omega) with rfl | rfl | rfl | rfl <;> omega
  exact ⟨g1, g2, g3, g4⟩

private lemma min4_bound {p1 p2 p3 p4 e1 e2 e3 e4 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h53 : 53 ≤ p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4)
    (nd1 : ¬ 3 ∣ sigmaPE p1 e1) (nd2 : ¬ 3 ∣ sigmaPE p2 e2)
    (nd3 : ¬ 3 ∣ sigmaPE p3 e3) (nd4 : ¬ 3 ∣ sigmaPE p4 e4) :
    23569729 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
  have mod12 : ∀ p, p.Prime → 53 ≤ p → p % 3 = 1 ∨ p % 3 = 2 := by
    intro p hp hlo
    have h0 : p % 3 ≠ 0 := fun h => by
      have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h); omega
    omega
  have even_pow : ∀ p e, p % 3 = 2 → 53 ≤ p → 1 ≤ e → ¬ 3 ∣ sigmaPE p e → 2809 ≤ p ^ e := by
    intro p e hm hlo he hnd
    have hmod := sigmaPE_mod_three_of_two hm e
    have hev : e % 2 = 0 := by
      by_contra ho; rw [if_neg ho] at hmod; exact hnd (Nat.dvd_of_mod_eq_zero hmod)
    have h2 : 2 ≤ e := by omega
    calc 2809 = 53 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hlo 2
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) h2
  have pe_ge : ∀ p e, 1 ≤ p → 1 ≤ e → p ≤ p ^ e := fun p e hp he => by
    calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp he
  have q1 : 53 ≤ p1 ^ e1 := h53.trans (pe_ge p1 e1 (by omega) he1)
  have q2 : 53 ≤ p2 ^ e2 := (by omega : 53 ≤ p2).trans (pe_ge p2 e2 (by omega) he2)
  have q3 : 53 ≤ p3 ^ e3 := (by omega : 53 ≤ p3).trans (pe_ge p3 e3 (by omega) he3)
  have q4 : 53 ≤ p4 ^ e4 := (by omega : 53 ≤ p4).trans (pe_ge p4 e4 (by omega) he4)
  rcases mod12 p1 hp1 h53 with m1 | m1
  · rcases mod12 p2 hp2 (by omega) with m2 | m2
    · rcases mod12 p3 hp3 (by omega) with m3 | m3
      · rcases mod12 p4 hp4 (by omega) with m4 | m4
        · obtain ⟨g1, g2, g3, g4⟩ := next_mod3_one_primes hp1 hp2 hp3 hp4 h53 h12 h23 h34 m1 m2 m3 m4
          have h1 := g1.trans (pe_ge p1 e1 (by omega) he1)
          have h2 := g2.trans (pe_ge p2 e2 (by omega) he2)
          have h3 := g3.trans (pe_ge p3 e3 (by omega) he3)
          have h4 := g4.trans (pe_ge p4 e4 (by omega) he4)
          have : 61 * 67 * 73 * 79 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by gcongr
          omega
        · have h4 := even_pow p4 e4 m4 (by omega) he4 nd4
          have : 53 * 53 * 53 * 2809 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by gcongr
          omega
      · have h3 := even_pow p3 e3 m3 (by omega) he3 nd3
        have : 53 * 53 * 2809 * 53 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by gcongr
        omega
    · have h2 := even_pow p2 e2 m2 (by omega) he2 nd2
      have : 53 * 2809 * 53 * 53 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by gcongr
      omega
  · have h1 := even_pow p1 e1 m1 h53 he1 nd1
    have : 2809 * 53 * 53 * 53 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by gcongr
    omega

private lemma dvd_not_of_dvd_sigma_and_n {n s d : ℕ} (hs_eq : s = (∑ x ∈ n.divisors, x) - 2 * n)
    (hdn : d ∣ n) (hds : ¬ d ∣ s) :
    ¬ d ∣ ∑ x ∈ n.divisors, x := by
  intro hd
  have h1 : d ∣ 2 * n := dvd_mul_of_dvd_right hdn 2
  have h2 : d ∣ (∑ x ∈ n.divisors, x) - 2 * n := Nat.dvd_sub hd h1
  exact hds (hs_eq ▸ h2)

private lemma main_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro xs ys ⟨hxs, hys_f, hys_len⟩ _ n₀ hbound hweird hdef
  -- Destructure xs = [(3, 1), (5, a), (7, b), (47, c)]
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨xp1, xe1⟩, xs1, ⟨_, hx1, _, he1_hi⟩, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨xp2, a⟩, xs2, ⟨_, hx2, ha, _⟩, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨xp3, b⟩, xs3, ⟨_, hx3, hb, _⟩, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨xp4, c⟩, xs4, ⟨_, hx4, hc, _⟩, hxs4, rfl⟩
  have hxs4_eq : xs4 = [] := List.forall₂_nil_left_iff.mp hxs4
  subst hxs4_eq
  simp only at hx1 he1_hi hx2 ha hx3 hb hx4 hc
  subst hx1; subst hx2; subst hx3; subst hx4
  have he1_eq : xe1 = 1 := (he1_hi trivial).symm
  subst he1_eq
  -- Destructure ys = [(p1, e1), (p2, e2), (p3, e3), (p4, e4)]
  rcases ys with _ | ⟨⟨p1, e1⟩, ys1⟩
  · simp at hys_len
  rcases ys1 with _ | ⟨⟨p2, e2⟩, ys2⟩
  · simp at hys_len
  rcases ys2 with _ | ⟨⟨p3, e3⟩, ys3⟩
  · simp at hys_len
  rcases ys3 with _ | ⟨⟨p4, e4⟩, ys4⟩
  · simp at hys_len
  cases ys4 with
  | cons _ _ => simp at hys_len
  | nil =>
    simp only [List.foldr_cons, List.foldr_nil, and_true] at hys_f
    obtain ⟨hp1_49, _, hp1, _, he1, hp2_cut, _, hp2, _, he2,
      hp3_cut, _, hp3, _, he3, hp4_cut, _, hp4, _, he4⟩ := hys_f
    have hp1_53 : 53 ≤ p1 := odd_prime_ge_53 hp1 hp1_49
    have hp12 : p1 + 2 ≤ p2 := hp2_cut
    have hp23 : p2 + 2 ≤ p3 := hp3_cut
    have hp34 : p3 + 2 ≤ p4 := hp4_cut
    -- Set up n and its factorization
    set M := 3 * 5 ^ a * 7 ^ b * 47 ^ c
    set M2 := M * p1 ^ e1
    set M3 := M2 * p2 ^ e2
    set K := M3 * p3 ^ e3
    set n := K * p4 ^ e4
    have hn_eq : n₀ = n := by
      simp only [n₀, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one, pow_one, M, M2, M3, K, n]
      ring
    rw [hn_eq] at hbound hweird hdef
    have hM_pos : 0 < M := by positivity
    have hM2_pos : 0 < M2 := by positivity
    have hM3_pos : 0 < M3 := by positivity
    have hK_pos : 0 < K := by positivity
    have hn_pos : 0 < n := by positivity
    -- Coprimality and sigma(n) factorization
    have hc35 : Nat.Coprime 3 (5 ^ a) := (by decide : Nat.Coprime 3 5).pow_right a
    have hc35_7 : Nat.Coprime (3 * 5 ^ a) (7 ^ b) :=
      ((by decide : Nat.Coprime 3 7).mul_left ((by decide : Nat.Coprime 5 7).pow_left a)).pow_right b
    have hc357_47 : Nat.Coprime (3 * 5 ^ a * 7 ^ b) (47 ^ c) :=
      ((((by decide : Nat.Coprime 3 47).mul_left ((by decide : Nat.Coprime 5 47).pow_left a)).mul_left
        ((by decide : Nat.Coprime 7 47).pow_left b))).pow_right c
    have hcop_M : ∀ p e, p.Prime → 53 ≤ p → Nat.Coprime (p ^ e) M := by
      intro p e hp hlo
      refine (((((Nat.coprime_primes hp (by decide)).mpr (by omega)).pow_left e).mul_right
        (coprime_pow_of_lt (by decide) hp (by omega)).symm).mul_right
        (coprime_pow_of_lt (by decide) hp (by omega)).symm).mul_right
        (coprime_pow_of_lt (by decide) hp (by omega)).symm
    have hcop_p1 : Nat.Coprime (p1 ^ e1) M := hcop_M p1 e1 hp1 hp1_53
    have hcop_p2 : Nat.Coprime (p2 ^ e2) M2 :=
      (hcop_M p2 e2 hp2 (by omega)).mul_right (coprime_pow_of_lt hp1 hp2 (by omega)).symm
    have hcop_p3 : Nat.Coprime (p3 ^ e3) M3 :=
      ((hcop_M p3 e3 hp3 (by omega)).mul_right (coprime_pow_of_lt hp1 hp3 (by omega)).symm).mul_right
        (coprime_pow_of_lt hp2 hp3 (by omega)).symm
    have hcop_p4 : Nat.Coprime (p4 ^ e4) K :=
      (((hcop_M p4 e4 hp4 (by omega)).mul_right (coprime_pow_of_lt hp1 hp4 (by omega)).symm).mul_right
        (coprime_pow_of_lt hp2 hp4 (by omega)).symm).mul_right
        (coprime_pow_of_lt hp3 hp4 (by omega)).symm
    set sM := 4 * sigmaPE 5 a * sigmaPE 7 b * sigmaPE 47 c
    set sM2 := sM * sigmaPE p1 e1
    set sM3 := sM2 * sigmaPE p2 e2
    set sK := sM3 * sigmaPE p3 e3
    set sN := sK * sigmaPE p4 e4
    have hsigM : ∑ d ∈ M.divisors, d = sM := by
      show ∑ d ∈ (3 * 5 ^ a * 7 ^ b * 47 ^ c).divisors, d = _
      rw [sum_divisors_mul_coprime hc357_47, sum_divisors_mul_coprime hc35_7,
        sum_divisors_mul_coprime hc35,
        sum_divisors_prime_pow_eq_sigmaPE (by decide) a,
        sum_divisors_prime_pow_eq_sigmaPE (by decide) b,
        sum_divisors_prime_pow_eq_sigmaPE (by decide) c]
      rw [show ∑ d ∈ (3 : ℕ).divisors, d = 4 by decide]
    have hsigM2 : ∑ d ∈ M2.divisors, d = sM2 := by
      rw [sum_divisors_mul_coprime hcop_p1.symm, hsigM, sum_divisors_prime_pow_eq_sigmaPE hp1 e1]
    have hsigM3 : ∑ d ∈ M3.divisors, d = sM3 := by
      rw [sum_divisors_mul_coprime hcop_p2.symm, hsigM2, sum_divisors_prime_pow_eq_sigmaPE hp2 e2]
    have hsigK : ∑ d ∈ K.divisors, d = sK := by
      rw [sum_divisors_mul_coprime hcop_p3.symm, hsigM3, sum_divisors_prime_pow_eq_sigmaPE hp3 e3]
    have hsigN : ∑ d ∈ n.divisors, d = sN := by
      rw [sum_divisors_mul_coprime hcop_p4.symm, hsigK, sum_divisors_prime_pow_eq_sigmaPE hp4 e4]
    have hab : 2 * n < sN := by
      have h := Nat.abundant_iff_sum_divisors.mp hweird.1
      rwa [hsigN] at h
    have hKdef : sK < 2 * K := by
      have hmem : K ∈ n.properDivisors := Nat.mem_properDivisors.mpr
        ⟨⟨p4 ^ e4, rfl⟩, lt_mul_of_one_lt_right hK_pos (one_lt_pow₀ hp4.one_lt (by omega))⟩
      have h := hdef K hmem
      unfold Nat.Deficient at h
      have hsplit : (∑ d ∈ K.properDivisors, d) + K = ∑ d ∈ K.divisors, d := by
        rw [← Nat.insert_self_properDivisors hK_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
        ring
      omega
    -- Global upper bound: sN < (5/2) * n
    have hsN_lt : 2 * sN < 5 * n := by
      have h5 := sigmaPE_mul_sub_lt (by decide : 1 ≤ 5) a
      have h7 := sigmaPE_mul_sub_lt (by decide : 1 ≤ 7) b
      have h47 := sigmaPE_mul_sub_lt (by decide : 1 ≤ 47) c
      have hq1 := sigmaPE_mul_sub_lt_of_le (p := p1) (by decide : 2 ≤ 53) hp1_53 e1
      have hq2 := sigmaPE_mul_sub_lt_of_le (p := p2) (by decide : 2 ≤ 53) (by omega) e2
      have hq3 := sigmaPE_mul_sub_lt_of_le (p := p3) (by decide : 2 ≤ 53) (by omega) e3
      have hq4 := sigmaPE_mul_sub_lt_of_le (p := p4) (by decide : 2 ≤ 53) (by omega) e4
      have hprod : (sigmaPE 5 a * 4) * (sigmaPE 7 b * 6) * (sigmaPE 47 c * 46) *
          (sigmaPE p1 e1 * 52) * (sigmaPE p2 e2 * 52) * (sigmaPE p3 e3 * 52) * (sigmaPE p4 e4 * 52) <
          (5 * 5 ^ a) * (7 * 7 ^ b) * (47 * 47 ^ c) *
          (p1 ^ e1 * 53) * (p2 ^ e2 * 53) * (p3 ^ e3 * 53) * (p4 ^ e4 * 53) := by
        exact Nat.mul_lt_mul_of_lt_of_lt
          (Nat.mul_lt_mul_of_lt_of_lt
            (Nat.mul_lt_mul_of_lt_of_lt
              (Nat.mul_lt_mul_of_lt_of_lt
                (Nat.mul_lt_mul_of_lt_of_lt
                  (Nat.mul_lt_mul_of_lt_of_lt h5 h7)
                  h47)
                hq1)
              hq2)
            hq3)
          hq4
      -- sN * (4*6*46*52^4) = 4 * (LHS) < 4 * (RHS)
      have hnum : 2 * (4 * (5 * 7 * 47 * 53 ^ 4)) ≤ 5 * (3 * (4 * 6 * 46 * 52 ^ 4)) := by decide
      have h1 : (2 * sN) * (3 * (4 * 6 * 46 * 52 ^ 4)) <
          (5 * n) * (3 * (4 * 6 * 46 * 52 ^ 4)) := by
        calc (2 * sN) * (3 * (4 * 6 * 46 * 52 ^ 4))
            = 2 * 4 * 3 * ((sigmaPE 5 a * 4) * (sigmaPE 7 b * 6) * (sigmaPE 47 c * 46) *
                (sigmaPE p1 e1 * 52) * (sigmaPE p2 e2 * 52) * (sigmaPE p3 e3 * 52) * (sigmaPE p4 e4 * 52)) := by
              simp only [sN, sK, sM3, sM2, sM]; ring
          _ < 2 * 4 * 3 * ((5 * 5 ^ a) * (7 * 7 ^ b) * (47 * 47 ^ c) *
                (p1 ^ e1 * 53) * (p2 ^ e2 * 53) * (p3 ^ e3 * 53) * (p4 ^ e4 * 53)) :=
              Nat.mul_lt_mul_of_pos_left hprod (by decide)
          _ = (2 * (4 * (5 * 7 * 47 * 53 ^ 4))) * n := by
              simp only [n, K, M3, M2, M]; ring
          _ ≤ (5 * (3 * (4 * 6 * 46 * 52 ^ 4))) * n := Nat.mul_le_mul_right n hnum
          _ = (5 * n) * (3 * (4 * 6 * 46 * 52 ^ 4)) := by ring
      exact Nat.lt_of_mul_lt_mul_right h1
    set s := sN - 2 * n
    have hs_eq : sN = 2 * n + s := by omega
    have hs_lt_half : 2 * s < n := by omega
    -- Coverage chain: 3 * 5^a * 7^b → M → M2 → M3 → K → n
    set U0 := 449 * 5 ^ (a - 2) * 7 ^ (b - 1)
    set U1 := U0 * sigmaPE 47 c
    set U2 := U1 * sigmaPE p1 e1
    set U3 := U2 * sigmaPE p2 e2
    set U4 := U3 * sigmaPE p3 e3
    have hU0_ge : 449 ≤ U0 := by
      show 449 ≤ 449 * 5 ^ (a - 2) * 7 ^ (b - 1)
      rw [mul_assoc]; exact Nat.le_mul_of_pos_right 449 (by positivity)
    have hcov0 : Cov (3 * 5 ^ a * 7 ^ b).divisors U0 := cov_357 ha hb
    have hU1_ge : 449 * 48 ≤ U1 := by
      have h48 : 48 ≤ sigmaPE 47 c := by
        calc 48 = 47 ^ 1 + 1 := by decide
          _ ≤ 47 ^ c + 1 := Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) hc) 1
          _ ≤ sigmaPE 47 c := sigmaPE_ge_add_one 47 hc
      exact Nat.mul_le_mul hU0_ge h48
    have hcov1 : Cov M.divisors U1 :=
      cov_mul_coprime_prime_pow (by positivity) (by decide)
        (((by decide : Nat.Coprime 47 3).mul_right ((by decide : Nat.Coprime 47 5).pow_right a)).mul_right
          ((by decide : Nat.Coprime 47 7).pow_right b))
        (by decide) hU0_ge hcov0 (by omega)
    have hU1_ratio : 873 * M ≤ 1000 * U1 := by
      have h5eq : 5 ^ a = 25 * 5 ^ (a - 2) := by
        have : a = 2 + (a - 2) := by omega
        conv_lhs => rw [this, pow_add]; norm_num
      have h7eq : 7 ^ b = 7 * 7 ^ (b - 1) := by
        have : b = 1 + (b - 1) := by omega
        conv_lhs => rw [this, pow_add]; norm_num
      have hc47 : 48 * 47 ^ c ≤ 47 * sigmaPE 47 c := by
        have h3 : 47 ^ (c - 1) * 47 = 47 ^ c := by
          have : c = (c - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ]
        have h4 : 47 ^ c + 47 ^ (c - 1) ≤ sigmaPE 47 c := by
          cases c with
          | zero => omega
          | succ c' =>
            simp only [Nat.add_sub_cancel, sigmaPE]
            have := sigmaPE_ge_pow 47 c'
            omega
        calc 48 * 47 ^ c = 47 * 47 ^ c + 47 ^ (c - 1) * 47 := by rw [h3]; ring
          _ = 47 * (47 ^ c + 47 ^ (c - 1)) := by ring
          _ ≤ 47 * sigmaPE 47 c := Nat.mul_le_mul_left 47 h4
      have hcoef : 873 * (3 * 25 * 7 * 47) ≤ 1000 * (449 * 48) := by decide
      have hbase : 873 * (3 * 25 * 7 * 47 ^ c) ≤ 1000 * (449 * sigmaPE 47 c) := by
        have hmul : (873 * (3 * 25 * 7 * 47 ^ c)) * 47 ≤ (1000 * (449 * sigmaPE 47 c)) * 47 := by
          calc (873 * (3 * 25 * 7 * 47 ^ c)) * 47
              = (873 * (3 * 25 * 7 * 47)) * 47 ^ c := by ring
            _ ≤ (1000 * (449 * 48)) * 47 ^ c := Nat.mul_le_mul_right _ hcoef
            _ = 1000 * 449 * (48 * 47 ^ c) := by ring
            _ ≤ 1000 * 449 * (47 * sigmaPE 47 c) := Nat.mul_le_mul_left _ hc47
            _ = (1000 * (449 * sigmaPE 47 c)) * 47 := by ring
        exact Nat.le_of_mul_le_mul_right hmul (by decide)
      have hM_eq : M = (3 * 25 * 7 * 47 ^ c) * (5 ^ (a - 2) * 7 ^ (b - 1)) := by
        simp only [M, h5eq, h7eq]; ring
      have hU1_eq : U1 = (449 * sigmaPE 47 c) * (5 ^ (a - 2) * 7 ^ (b - 1)) := by
        simp only [U1, U0]; ring
      rw [hM_eq, hU1_eq]
      calc 873 * ((3 * 25 * 7 * 47 ^ c) * (5 ^ (a - 2) * 7 ^ (b - 1)))
          = (873 * (3 * 25 * 7 * 47 ^ c)) * (5 ^ (a - 2) * 7 ^ (b - 1)) := by ring
        _ ≤ (1000 * (449 * sigmaPE 47 c)) * (5 ^ (a - 2) * 7 ^ (b - 1)) := Nat.mul_le_mul_right _ hbase
        _ = 1000 * ((449 * sigmaPE 47 c) * (5 ^ (a - 2) * 7 ^ (b - 1))) := by ring
    -- Step p1
    have hfit1 : 2 * p1 + 17 ≤ U1 := by
      by_contra hgt
      by_cases hbig : 3 ≤ a ∨ 2 ≤ b ∨ 2 ≤ c
      · have hM1_ge : 123375 ≤ M ∧ 107760 ≤ U1 := by
          rcases hbig with ha3 | hb2 | hc2
          · constructor
            · have h1 : 5 ^ 3 ≤ 5 ^ a := Nat.pow_le_pow_right (by decide) ha3
              have h2 : 7 ^ 1 ≤ 7 ^ b := Nat.pow_le_pow_right (by decide) hb
              have h3 : 47 ^ 1 ≤ 47 ^ c := Nat.pow_le_pow_right (by decide) hc
              have hm : 3 * 5 ^ 3 * 7 ^ 1 * 47 ^ 1 ≤ M :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h1) h2) h3
              exact le_trans (by decide) hm
            · have h5 : 5 ≤ 5 ^ (a - 2) := by
                calc 5 = 5 ^ 1 := by decide
                  _ ≤ 5 ^ (a - 2) := Nat.pow_le_pow_right (by decide) (by omega)
              have h48 : 48 ≤ sigmaPE 47 c := by
                have := sigmaPE_ge_add_one 47 hc
                have := Nat.pow_le_pow_right (by decide : 1 ≤ 47) hc; omega
              have hu : 449 * 5 * 1 * 48 ≤ U1 :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 449 h5) (Nat.pow_pos (by decide))) h48
              exact le_trans (by decide) hu
          · constructor
            · have h1 : 5 ^ 2 ≤ 5 ^ a := Nat.pow_le_pow_right (by decide) ha
              have h2 : 7 ^ 2 ≤ 7 ^ b := Nat.pow_le_pow_right (by decide) hb2
              have h3 : 47 ^ 1 ≤ 47 ^ c := Nat.pow_le_pow_right (by decide) hc
              have hm : 3 * 5 ^ 2 * 7 ^ 2 * 47 ^ 1 ≤ M :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h1) h2) h3
              exact le_trans (by decide) hm
            · have h7 : 7 ≤ 7 ^ (b - 1) := by
                calc 7 = 7 ^ 1 := by decide
                  _ ≤ 7 ^ (b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
              have h48 : 48 ≤ sigmaPE 47 c := by
                have := sigmaPE_ge_add_one 47 hc
                have := Nat.pow_le_pow_right (by decide : 1 ≤ 47) hc; omega
              have hu : 449 * 1 * 7 * 48 ≤ U1 :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 449 (Nat.pow_pos (by decide))) h7) h48
              exact le_trans (by decide) hu
          · constructor
            · have h1 : 5 ^ 2 ≤ 5 ^ a := Nat.pow_le_pow_right (by decide) ha
              have h2 : 7 ^ 1 ≤ 7 ^ b := Nat.pow_le_pow_right (by decide) hb
              have h3 : 47 ^ 2 ≤ 47 ^ c := Nat.pow_le_pow_right (by decide) hc2
              have hm : 3 * 5 ^ 2 * 7 ^ 1 * 47 ^ 2 ≤ M :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h1) h2) h3
              exact le_trans (by decide) hm
            · have h47 : 2210 ≤ sigmaPE 47 c := by
                have := sigmaPE_ge_add_one 47 hc
                have := Nat.pow_le_pow_right (by decide : 1 ≤ 47) hc2; omega
              have hu : 449 * 1 * 1 * 2210 ≤ U1 :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 449 (Nat.pow_pos (by decide)))
                  (Nat.pow_pos (by decide))) h47
              exact le_trans (by decide) hu
        have hp1_lo : 53872 ≤ p1 := by omega
        have pe_ge : ∀ q e, 1 ≤ q → 1 ≤ e → q ≤ q ^ e := fun q e hq he => by
          calc q = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ e := Nat.pow_le_pow_right hq he
        have hp_prod : p1 ^ 4 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
          have g1 : p1 ≤ p1 ^ e1 := pe_ge p1 e1 (by omega) he1
          have g2 : p1 ≤ p2 ^ e2 := (by omega : p1 ≤ p2).trans (pe_ge p2 e2 (by omega) he2)
          have g3 : p1 ≤ p3 ^ e3 := (by omega : p1 ≤ p3).trans (pe_ge p3 e3 (by omega) he3)
          have g4 : p1 ≤ p4 ^ e4 := (by omega : p1 ≤ p4).trans (pe_ge p4 e4 (by omega) he4)
          calc p1 ^ 4 = p1 * p1 * p1 * p1 := by ring
            _ ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul g1 g2) g3) g4
        have hn_lo : 123375 * 53872 ^ 4 ≤ n := by
          calc 123375 * 53872 ^ 4 ≤ M * p1 ^ 4 :=
              Nat.mul_le_mul hM1_ge.1 (Nat.pow_le_pow_left hp1_lo 4)
            _ ≤ M * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := Nat.mul_le_mul_left M hp_prod
            _ = n := by simp only [n, K, M3, M2]; ring
        have : 10 ^ 21 ≤ 123375 * 53872 ^ 4 := by decide
        omega
      · have ha_eq : a = 2 := by omega
        have hb_eq : b = 1 := by omega
        have hc_eq : c = 1 := by omega
        subst ha_eq; subst hb_eq; subst hc_eq
        have hU1_eq : U1 = 21552 := by simp [U1, U0, sigmaPE]
        have hp1_lo : 10768 ≤ p1 := by omega
        have hq1 := sigmaPE_mul_sub_lt_of_le (p := p1) (by decide : 2 ≤ 10768) hp1_lo e1
        have hq2 := sigmaPE_mul_sub_lt_of_le (p := p2) (by decide : 2 ≤ 10768) (by omega) e2
        have hq3 := sigmaPE_mul_sub_lt_of_le (p := p3) (by decide : 2 ≤ 10768) (by omega) e3
        have hq4 := sigmaPE_mul_sub_lt_of_le (p := p4) (by decide : 2 ≤ 10768) (by omega) e4
        have hprod : (sigmaPE p1 e1 * 10767) * (sigmaPE p2 e2 * 10767) *
            (sigmaPE p3 e3 * 10767) * (sigmaPE p4 e4 * 10767) <
            (p1 ^ e1 * 10768) * (p2 ^ e2 * 10768) * (p3 ^ e3 * 10768) * (p4 ^ e4 * 10768) :=
          Nat.mul_lt_mul_of_lt_of_lt
            (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hq1 hq2) hq3) hq4
        have hsM_eq : sM = 47616 := by simp [sM, sigmaPE]
        have hM_eq : M = 24675 := by simp [M]
        have hcoef : 47616 * 10768 ^ 4 ≤ 2 * 24675 * 10767 ^ 4 := by decide
        have hsN_le : sN * 10767 ^ 4 < (2 * n) * 10767 ^ 4 := by
          calc sN * 10767 ^ 4
              = 47616 * ((sigmaPE p1 e1 * 10767) * (sigmaPE p2 e2 * 10767) *
                  (sigmaPE p3 e3 * 10767) * (sigmaPE p4 e4 * 10767)) := by
                simp only [sN, sK, sM3, sM2, hsM_eq]; ring
            _ < 47616 * ((p1 ^ e1 * 10768) * (p2 ^ e2 * 10768) *
                  (p3 ^ e3 * 10768) * (p4 ^ e4 * 10768)) :=
                Nat.mul_lt_mul_of_pos_left hprod (by decide)
            _ = (47616 * 10768 ^ 4) * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by ring
            _ ≤ (2 * 24675 * 10767 ^ 4) * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) :=
                Nat.mul_le_mul_right _ hcoef
            _ = (2 * n) * 10767 ^ 4 := by simp only [n, K, M3, M2, hM_eq]; ring
        have := Nat.lt_of_mul_lt_mul_right hsN_le
        omega
    have hcov2 : Cov M2.divisors U2 :=
      cov_mul_coprime_prime_pow hM_pos.ne' hp1 (by simpa [pow_one] using hcop_M p1 1 hp1 hp1_53)
        (by omega) (by omega) hcov1 hfit1
    -- Helper ratio bounds
    have hU2_ratio : 873 * M2 ≤ 1000 * U2 := by
      have hg := sigmaPE_ge_pow p1 e1
      calc 873 * (M * p1 ^ e1) = (873 * M) * p1 ^ e1 := by ring
        _ ≤ (1000 * U1) * sigmaPE p1 e1 := Nat.mul_le_mul hU1_ratio hg
        _ = 1000 * U2 := by simp only [U2]; ring
    have hU2_ge : 449 ≤ U2 := le_trans (by omega : 449 ≤ U1) (Nat.le_mul_of_pos_right _ (sigmaPE_pos _ _))
    -- Step p2
    have hfit2 : 2 * p2 + 17 ≤ U2 := by
      by_contra hgt
      have hM2_ge : 24675 * 53 ≤ M2 := by
        have hM_ge : 24675 ≤ M := by
          have h1 : 5 ^ 2 ≤ 5 ^ a := Nat.pow_le_pow_right (by decide) ha
          have h2 : 7 ^ 1 ≤ 7 ^ b := Nat.pow_le_pow_right (by decide) hb
          have h3 : 47 ^ 1 ≤ 47 ^ c := Nat.pow_le_pow_right (by decide) hc
          exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h1) h2) h3)
        have hp1e : 53 ≤ p1 ^ e1 := hp1_53.trans (le_trans (by simp) (Nat.pow_le_pow_right (by omega) he1))
        exact Nat.mul_le_mul hM_ge hp1e
      have hp2_lo : 570000 ≤ p2 := by omega
      have htail : p2 ^ 3 ≤ p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
        have pe_ge : ∀ q e, 1 ≤ q → 1 ≤ e → q ≤ q ^ e := fun q e hq he => by
          calc q = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ e := Nat.pow_le_pow_right hq he
        have g2 : p2 ≤ p2 ^ e2 := pe_ge p2 e2 (by omega) he2
        have g3 : p2 ≤ p3 ^ e3 := (by omega : p2 ≤ p3).trans (pe_ge p3 e3 (by omega) he3)
        have g4 : p2 ≤ p4 ^ e4 := (by omega : p2 ≤ p4).trans (pe_ge p4 e4 (by omega) he4)
        calc p2 ^ 3 = p2 * p2 * p2 := by ring
          _ ≤ p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := Nat.mul_le_mul (Nat.mul_le_mul g2 g3) g4
      have hn_lo : 24675 * 53 * 570000 ^ 3 ≤ n := by
        calc 24675 * 53 * 570000 ^ 3 ≤ M2 * p2 ^ 3 :=
            Nat.mul_le_mul hM2_ge (Nat.pow_le_pow_left hp2_lo 3)
          _ ≤ M2 * (p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := Nat.mul_le_mul_left _ htail
          _ = n := by simp only [n, K, M3]; ring
      have : 10 ^ 21 ≤ 24675 * 53 * 570000 ^ 3 := by decide
      omega
    have hcop_base : ∀ q, q.Prime → 53 ≤ q → Nat.Coprime q M := fun q hq hlo => by
      simpa [pow_one] using hcop_M q 1 hq hlo
    have hcop_lt1 : ∀ q r e, q.Prime → r.Prime → r < q → Nat.Coprime q (r ^ e) :=
      fun q r e hq hr hlt => ((Nat.coprime_primes hq hr).mpr (by omega)).pow_right e
    have hcov3 : Cov M3.divisors U3 :=
      cov_mul_coprime_prime_pow hM2_pos.ne' hp2
        ((hcop_base p2 hp2 (by omega)).mul_right (hcop_lt1 p2 p1 e1 hp2 hp1 (by omega)))
        (by omega) hU2_ge hcov2 hfit2
    have hU3_ratio : 873 * M3 ≤ 1000 * U3 := by
      have hg := sigmaPE_ge_pow p2 e2
      calc 873 * (M2 * p2 ^ e2) = (873 * M2) * p2 ^ e2 := by ring
        _ ≤ (1000 * U2) * sigmaPE p2 e2 := Nat.mul_le_mul hU2_ratio hg
        _ = 1000 * U3 := by simp only [U3]; ring
    have hU3_ge : 449 ≤ U3 := le_trans hU2_ge (Nat.le_mul_of_pos_right _ (sigmaPE_pos _ _))
    -- Step p3
    have hfit3 : 2 * p3 + 17 ≤ U3 := by
      by_contra hgt
      have hM3_ge : 24675 * 53 * 59 ≤ M3 := by
        have hM_ge : 24675 ≤ M := by
          have h1 : 5 ^ 2 ≤ 5 ^ a := Nat.pow_le_pow_right (by decide) ha
          have h2 : 7 ^ 1 ≤ 7 ^ b := Nat.pow_le_pow_right (by decide) hb
          have h3 : 47 ^ 1 ≤ 47 ^ c := Nat.pow_le_pow_right (by decide) hc
          exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h1) h2) h3)
        have hp2_59 : 59 ≤ p2 := by
          by_contra hlt
          have : p2 = 55 ∨ p2 = 56 ∨ p2 = 57 ∨ p2 = 58 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> norm_num at hp2
        have hp1e : 53 ≤ p1 ^ e1 := hp1_53.trans (le_trans (by simp) (Nat.pow_le_pow_right (by omega) he1))
        have hp2e : 59 ≤ p2 ^ e2 := hp2_59.trans (le_trans (by simp) (Nat.pow_le_pow_right (by omega) he2))
        calc 24675 * 53 * 59 ≤ M * p1 ^ e1 * p2 ^ e2 :=
            Nat.mul_le_mul (Nat.mul_le_mul hM_ge hp1e) hp2e
          _ = M3 := rfl
      have hp3_lo : 33000000 ≤ p3 := by omega
      have htail : p3 ^ 2 ≤ p3 ^ e3 * p4 ^ e4 := by
        have pe_ge : ∀ q e, 1 ≤ q → 1 ≤ e → q ≤ q ^ e := fun q e hq he => by
          calc q = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ e := Nat.pow_le_pow_right hq he
        have g3 : p3 ≤ p3 ^ e3 := pe_ge p3 e3 (by omega) he3
        have g4 : p3 ≤ p4 ^ e4 := (by omega : p3 ≤ p4).trans (pe_ge p4 e4 (by omega) he4)
        calc p3 ^ 2 = p3 * p3 := by ring
          _ ≤ p3 ^ e3 * p4 ^ e4 := Nat.mul_le_mul g3 g4
      have hn_lo : 24675 * 53 * 59 * 33000000 ^ 2 ≤ n := by
        calc 24675 * 53 * 59 * 33000000 ^ 2 ≤ M3 * p3 ^ 2 :=
            Nat.mul_le_mul hM3_ge (Nat.pow_le_pow_left hp3_lo 2)
          _ ≤ M3 * (p3 ^ e3 * p4 ^ e4) := Nat.mul_le_mul_left _ htail
          _ = n := by simp only [n, K]; ring
      have : 10 ^ 21 ≤ 24675 * 53 * 59 * 33000000 ^ 2 := by decide
      omega
    have hcov4 : Cov K.divisors U4 :=
      cov_mul_coprime_prime_pow hM3_pos.ne' hp3
        (((hcop_base p3 hp3 (by omega)).mul_right (hcop_lt1 p3 p1 e1 hp3 hp1 (by omega))).mul_right
          (hcop_lt1 p3 p2 e2 hp3 hp2 (by omega)))
        (by omega) hU3_ge hcov3 hfit3
    have hU4_ratio : 873 * K ≤ 1000 * U4 := by
      have hg := sigmaPE_ge_pow p3 e3
      calc 873 * (M3 * p3 ^ e3) = (873 * M3) * p3 ^ e3 := by ring
        _ ≤ (1000 * U3) * sigmaPE p3 e3 := Nat.mul_le_mul hU3_ratio hg
        _ = 1000 * U4 := by simp only [U4]; ring
    have hU4_ge : 449 ≤ U4 := le_trans hU3_ge (Nat.le_mul_of_pos_right _ (sigmaPE_pos _ _))
    -- Step p4: deduce IsGap s
    have hgap : IsGap s := by
      by_contra hng
      by_cases hfit4 : 2 * p4 + 17 ≤ U4
      · have hcov5 : Cov n.divisors (U4 * sigmaPE p4 e4) :=
          cov_mul_coprime_prime_pow hK_pos.ne' hp4
            ((((hcop_base p4 hp4 (by omega)).mul_right (hcop_lt1 p4 p1 e1 hp4 hp1 (by omega))).mul_right
              (hcop_lt1 p4 p2 e2 hp4 hp2 (by omega))).mul_right
              (hcop_lt1 p4 p3 e3 hp4 hp3 (by omega)))
            (by omega) hU4_ge hcov4 hfit4
        have hU5_ratio : 873 * n ≤ 1000 * (U4 * sigmaPE p4 e4) := by
          have hg := sigmaPE_ge_pow p4 e4
          calc 873 * (K * p4 ^ e4) = (873 * K) * p4 ^ e4 := by ring
            _ ≤ (1000 * U4) * sigmaPE p4 e4 := Nat.mul_le_mul hU4_ratio hg
            _ = 1000 * (U4 * sigmaPE p4 e4) := by ring
        have hs_le : s ≤ U4 * sigmaPE p4 e4 := by omega
        obtain ⟨T, hT, hsum⟩ := hcov5 s hs_le hng
        exact weird_not_subset_sum hweird T hT (by rw [hsigN, hsum]) (by rw [hsigN]; omega)
      · have hK_ge : 4000000000 ≤ K := by
          have hM_ge : 24675 ≤ M := by
            have h1 : 5 ^ 2 ≤ 5 ^ a := Nat.pow_le_pow_right (by decide) ha
            have h2 : 7 ^ 1 ≤ 7 ^ b := Nat.pow_le_pow_right (by decide) hb
            have h3 : 47 ^ 1 ≤ 47 ^ c := Nat.pow_le_pow_right (by decide) hc
            exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 h1) h2) h3)
          have hp1e : 53 ≤ p1 ^ e1 := hp1_53.trans (le_trans (by simp) (Nat.pow_le_pow_right (by omega) he1))
          have hp2e : 55 ≤ p2 ^ e2 := (by omega : 55 ≤ p2).trans (le_trans (by simp) (Nat.pow_le_pow_right (by omega) he2))
          have hp3e : 57 ≤ p3 ^ e3 := (by omega : 57 ≤ p3).trans (le_trans (by simp) (Nat.pow_le_pow_right (by omega) he3))
          exact le_trans (by decide) (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hM_ge hp1e) hp2e) hp3e)
        have hp4_lo : 1700000000 ≤ p4 := by omega
        have he4_eq : e4 = 1 := by
          by_contra hne
          have he4_ge2 : 2 ≤ e4 := by omega
          have hn_lo : 4000000000 * 1700000000 ^ 2 ≤ n := by
            have hp : p4 ^ 2 ≤ p4 ^ e4 := Nat.pow_le_pow_right (by omega) he4_ge2
            have : 4000000000 * 1700000000 ^ 2 ≤ K * p4 ^ 2 :=
              Nat.mul_le_mul hK_ge (Nat.pow_le_pow_left hp4_lo 2)
            exact this.trans (Nat.mul_le_mul_left K hp)
          have : 10 ^ 21 ≤ 4000000000 * 1700000000 ^ 2 := by decide
          omega
        have hs_form : s + (2 * K - sK) * p4 = sK := by
          have hsN_e : sN = sK * (p4 + 1) := by
            dsimp only [sN]; rw [he4_eq]; simp only [sigmaPE, zero_add, pow_one]; ring
          have hn_e : n = K * p4 := by simp [n, he4_eq]
          have hsub : (2 * K - sK) * p4 + sK * p4 = 2 * K * p4 := by
            rw [← add_mul, Nat.sub_add_cancel hKdef.le]
          linarith
        by_cases hsU4 : s ≤ U4
        · obtain ⟨T, hT, hsum⟩ := hcov4 s hsU4 hng
          have hsub : K.divisors ⊆ n.divisors := fun d hd =>
            Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp hd).1 ⟨p4 ^ e4, rfl⟩, hn_pos.ne'⟩
          exact weird_not_subset_sum hweird T (hT.trans hsub) (by rw [hsigN, hsum]) (by rw [hsigN]; omega)
        · have h4sK : 4 ∣ sK := ⟨sigmaPE 5 a * sigmaPE 7 b * sigmaPE 47 c *
              sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3, by dsimp only [sK, sM3, sM2, sM]; ring⟩
          have hKodd : K % 2 = 1 := by
            have h3o : (3 : ℕ) % 2 = 1 := by decide
            have h5o : 5 ^ a % 2 = 1 := by rw [Nat.pow_mod]; norm_num
            have h7o : 7 ^ b % 2 = 1 := by rw [Nat.pow_mod]; norm_num
            have h47o : 47 ^ c % 2 = 1 := by rw [Nat.pow_mod]; norm_num
            have hpo : ∀ q e, q.Prime → 53 ≤ q → q ^ e % 2 = 1 := fun q e hq hlo => by
              have hq2 : q % 2 = 1 := by
                have := hq.eq_two_or_odd; omega
              rw [Nat.pow_mod, hq2, one_pow]; decide
            have hp1o := hpo p1 e1 hp1 hp1_53
            have hp2o := hpo p2 e2 hp2 (by omega)
            have hp3o := hpo p3 e3 hp3 (by omega)
            simp only [K, M3, M2, M, Nat.mul_mod, h3o, h5o, h7o, h47o, hp1o, hp2o, hp3o]
          have hd_mod : (2 * K - sK) % 4 = 2 := by
            obtain ⟨t, ht⟩ := h4sK; omega
          have hd_eq2 : 2 * K - sK = 2 := by
            by_contra hne
            have hd6 : 6 ≤ 2 * K - sK := by omega
            have h6p4 : 6 * p4 ≤ (2 * K - sK) * p4 := Nat.mul_le_mul_right p4 hd6
            omega
          have hs_eq2 : s + 2 * p4 = sK := by rw [← hd_eq2]; exact hs_form
          have hlo_sp : 18 ≤ s - p4 := by omega
          have hhi_sp : s - p4 ≤ U4 := by omega
          have hng_sp : ¬ IsGap (s - p4) := by intro h; rcases h with h | h | h <;> omega
          obtain ⟨T, hT, hsum⟩ := hcov4 (s - p4) hhi_sp hng_sp
          have hp4_notK : p4 ∉ K.divisors := by
            intro hm
            have hd : p4 ∣ K := (Nat.mem_divisors.mp hm).1
            have hc1 : Nat.Coprime p4 K := by simpa [he4_eq] using hcop_p4
            exact hp4.not_dvd_one (hc1.dvd_of_dvd_mul_right (by simpa using hd))
          have hp4_notT : p4 ∉ T := fun hm => hp4_notK (hT hm)
          have hsub : insert p4 T ⊆ n.divisors := by
            intro d hd
            rcases mem_insert.mp hd with rfl | hdT
            · exact Nat.mem_divisors.mpr ⟨⟨K, by simp [n, he4_eq, mul_comm]⟩, hn_pos.ne'⟩
            · exact Nat.mem_divisors.mpr ⟨dvd_trans (Nat.mem_divisors.mp (hT hdT)).1 ⟨p4 ^ e4, rfl⟩, hn_pos.ne'⟩
          have hsum_ins : ∑ d ∈ insert p4 T, d = s := by
            rw [sum_insert hp4_notT, hsum]; omega
          exact weird_not_subset_sum hweird (insert p4 T) hsub (by rw [hsigN, hsum_ins]) (by rw [hsigN]; omega)
    -- Rule out s = 17 via 2 ∣ sN
    have hs214 : s = 2 ∨ s = 14 := by
      rcases hgap with h | h | h17
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        have h2sN : 2 ∣ sN := ⟨2 * sigmaPE 5 a * sigmaPE 7 b * sigmaPE 47 c *
            sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4,
            by dsimp only [sN, sK, sM3, sM2, sM]; ring⟩
        have h2s : 2 ∣ s := by
          obtain ⟨t, ht⟩ := h2sN
          exact ⟨t - n, by omega⟩
        omega
    -- Deduce non-divisibility of sigma(n) by 3, 5, 47, (7 if s=2), p1, p2, p3, p4
    have hnd_sN : ∀ q, q.Prime → q ∣ n → ¬ q ∣ s → ¬ q ∣ sN := by
      intro q _ hqn hqs
      rw [← hsigN]
      exact dvd_not_of_dvd_sigma_and_n (by rw [hsigN]) hqn (by simpa [s] using hqs)
    have hnd3 : ¬ 3 ∣ sN := hnd_sN 3 (by decide)
      ⟨5 ^ a * 7 ^ b * 47 ^ c * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4, by simp [n, K, M3, M2, M]; ring⟩
      (by rcases hs214 with h | h <;> omega)
    have hnd5 : ¬ 5 ∣ sN := hnd_sN 5 (by decide)
      ⟨3 * 5 ^ (a - 1) * 7 ^ b * 47 ^ c * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4, by
        have : 5 ^ a = 5 * 5 ^ (a - 1) := by conv_lhs => rw [show a = 1 + (a - 1) by omega, pow_add]; simp
        simp only [n, K, M3, M2, M, this]; ring⟩
      (by rcases hs214 with h | h <;> omega)
    have hnd47 : ¬ 47 ∣ sN := hnd_sN 47 (by decide)
      ⟨3 * 5 ^ a * 7 ^ b * 47 ^ (c - 1) * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4, by
        have : 47 ^ c = 47 * 47 ^ (c - 1) := by conv_lhs => rw [show c = 1 + (c - 1) by omega, pow_add]; simp
        simp only [n, K, M3, M2, M, this]; ring⟩
      (by rcases hs214 with h | h <;> omega)
    have hnd7 : s = 2 → ¬ 7 ∣ sN := fun hs2 => hnd_sN 7 (by decide)
      ⟨3 * 5 ^ a * 7 ^ (b - 1) * 47 ^ c * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4, by
        have : 7 ^ b = 7 * 7 ^ (b - 1) := by conv_lhs => rw [show b = 1 + (b - 1) by omega, pow_add]; simp
        simp only [n, K, M3, M2, M, this]; ring⟩
      (by omega)
    have hndp : ∀ q, q.Prime → 53 ≤ q → q ∣ n → ¬ q ∣ sN := fun q hq h53 hqn =>
      hnd_sN q hq hqn (fun hd => by
        have hle := Nat.le_of_dvd (by rcases hs214 with h | h <;> omega) hd
        rcases hs214 with h | h <;> omega)
    have hnd_p1 : ¬ p1 ∣ sN := hndp p1 hp1 hp1_53 ⟨3 * 5 ^ a * 7 ^ b * 47 ^ c * p1 ^ (e1 - 1) * p2 ^ e2 * p3 ^ e3 * p4 ^ e4, by
      have : p1 ^ e1 = p1 * p1 ^ (e1 - 1) := by conv_lhs => rw [show e1 = 1 + (e1 - 1) by omega, pow_add]; simp
      simp only [n, K, M3, M2, M, this]; ring⟩
    have hnd_p2 : ¬ p2 ∣ sN := hndp p2 hp2 (by omega) ⟨3 * 5 ^ a * 7 ^ b * 47 ^ c * p1 ^ e1 * p2 ^ (e2 - 1) * p3 ^ e3 * p4 ^ e4, by
      have : p2 ^ e2 = p2 * p2 ^ (e2 - 1) := by conv_lhs => rw [show e2 = 1 + (e2 - 1) by omega, pow_add]; simp
      simp only [n, K, M3, M2, M, this]; ring⟩
    have hnd_p3 : ¬ p3 ∣ sN := hndp p3 hp3 (by omega) ⟨3 * 5 ^ a * 7 ^ b * 47 ^ c * p1 ^ e1 * p2 ^ e2 * p3 ^ (e3 - 1) * p4 ^ e4, by
      have : p3 ^ e3 = p3 * p3 ^ (e3 - 1) := by conv_lhs => rw [show e3 = 1 + (e3 - 1) by omega, pow_add]; simp
      simp only [n, K, M3, M2, M, this]; ring⟩
    have hnd_p4 : ¬ p4 ∣ sN := hndp p4 hp4 (by omega) ⟨3 * 5 ^ a * 7 ^ b * 47 ^ c * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ (e4 - 1), by
      have : p4 ^ e4 = p4 * p4 ^ (e4 - 1) := by conv_lhs => rw [show e4 = 1 + (e4 - 1) by omega, pow_add]; simp
      simp only [n, K, M3, M2, M, this]; ring⟩
    have nd_of_fac : ∀ f q, f ∣ sN → ¬ q ∣ sN → ¬ q ∣ f := fun _ _ h1 h2 h3 => h2 (dvd_trans h3 h1)
    have hbm : ∀ f, f ∣ sN → badMod s f = false := fun f hf => by
      have h3 : f % 3 ≠ 0 := fun h => hnd3 (dvd_trans (Nat.dvd_of_mod_eq_zero h) hf)
      have h5 : f % 5 ≠ 0 := fun h => hnd5 (dvd_trans (Nat.dvd_of_mod_eq_zero h) hf)
      have h47 : f % 47 ≠ 0 := fun h => hnd47 (dvd_trans (Nat.dvd_of_mod_eq_zero h) hf)
      have h7 : s = 2 → f % 7 ≠ 0 := fun hs2 h => hnd7 hs2 (dvd_trans (Nat.dvd_of_mod_eq_zero h) hf)
      simp only [badMod, Bool.or_eq_false_iff, beq_eq_false_iff_ne, Bool.and_eq_false_iff]
      refine ⟨⟨⟨h3, h5⟩, h47⟩, ?_⟩
      by_cases hs2 : s = 2
      · exact Or.inr (h7 hs2)
      · exact Or.inl hs2
    -- Deduce congruences on a, b, c
    have haE : a % 2 = 0 := by
      have h := sigmaPE_mod_three_of_two (by decide : 5 % 3 = 2) a
      by_contra ho; rw [if_neg ho] at h
      exact hnd3 (dvd_trans (Nat.dvd_of_mod_eq_zero h) ⟨4 * sigmaPE 7 b * sigmaPE 47 c *
        sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4, by simp [sN, sK, sM3, sM2, sM]; ring⟩)
    have hcE : c % 2 = 0 := by
      have h := sigmaPE_mod_three_of_two (by decide : 47 % 3 = 2) c
      by_contra ho; rw [if_neg ho] at h
      exact hnd3 (dvd_trans (Nat.dvd_of_mod_eq_zero h) ⟨4 * sigmaPE 5 a * sigmaPE 7 b *
        sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4, by simp [sN, sK, sM3, sM2, sM]; ring⟩)
    have hb3 : b % 3 ≠ 2 := by
      intro hb2
      have h : sigmaPE 7 b % 3 = 0 := by rw [sigmaPE_mod_three_of_one (by decide : 7 % 3 = 1)]; omega
      exact hnd3 (dvd_trans (Nat.dvd_of_mod_eq_zero h) ⟨4 * sigmaPE 5 a * sigmaPE 47 c *
        sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4, by simp [sN, sK, sM3, sM2, sM]; ring⟩)
    have hb4 : b % 4 ≠ 3 := by
      intro hb3'
      have h : sigmaPE 7 b % 5 = 0 := by rw [sigmaPE_seven_mod_five, hb3']; rfl
      exact hnd5 (dvd_trans (Nat.dvd_of_mod_eq_zero h) ⟨4 * sigmaPE 5 a * sigmaPE 47 c *
        sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4, by dsimp only [sN, sK, sM3, sM2, sM]; ring⟩)
    have hmin4 : 23569729 ≤ p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
      min4_bound hp1 hp2 hp3 hp4 hp1_53 (by omega) (by omega) (by omega) he1 he2 he3 he4
        (nd_of_fac _ 3 ⟨sM * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4, by dsimp only [sN, sK, sM3, sM2]; ring⟩ hnd3)
        (nd_of_fac _ 3 ⟨sM * sigmaPE p1 e1 * sigmaPE p3 e3 * sigmaPE p4 e4, by dsimp only [sN, sK, sM3, sM2]; ring⟩ hnd3)
        (nd_of_fac _ 3 ⟨sM * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p4 e4, by dsimp only [sN, sK, sM3, sM2]; ring⟩ hnd3)
        (nd_of_fac _ 3 ⟨sK, by dsimp only [sN]; ring⟩ hnd3)
    have hM_sz : M * 23569729 < 10 ^ 21 := by
      have : M * 23569729 ≤ M * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := Nat.mul_le_mul_left M hmin4
      have heq : M * (p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) = n := by dsimp only [n, K, M3, M2]; ring
      omega
    have hM2def_val : sM2 < 2 * M2 := by
      have hn_M2 : n = M2 * (p2 ^ e2 * p3 ^ e3 * p4 ^ e4) := by
        show K * p4 ^ e4 = _; rw [show K = M3 * p3 ^ e3 from rfl, show M3 = M2 * p2 ^ e2 from rfl]
        simp only [mul_assoc]
      have hQ2 : 1 < p2 ^ e2 * p3 ^ e3 * p4 ^ e4 := by
        have h2 : 1 < p2 ^ e2 := one_lt_pow₀ hp2.one_lt (by omega)
        have h3 : 1 ≤ p3 ^ e3 := Nat.one_le_pow _ _ hp3.pos
        have h4 : 1 ≤ p4 ^ e4 := Nat.one_le_pow _ _ hp4.pos
        exact lt_of_lt_of_le h2 ((Nat.le_mul_of_pos_right _ h3).trans (Nat.le_mul_of_pos_right _ h4))
      have hmem : M2 ∈ n.properDivisors := Nat.mem_properDivisors.mpr
        ⟨⟨p2 ^ e2 * p3 ^ e3 * p4 ^ e4, hn_M2⟩, by
          rw [hn_M2]; exact lt_mul_of_one_lt_right hM2_pos hQ2⟩
      have h := hdef M2 hmem
      unfold Nat.Deficient at h
      have hsplit : (∑ d ∈ M2.properDivisors, d) + M2 = ∑ d ∈ M2.divisors, d := by
        rw [← Nat.insert_self_properDivisors hM2_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
        exact Nat.add_comm _ _
      rw [hsigM2] at hsplit
      omega
    have hM3def : sM3 < 2 * M3 := by
      have hn_M3 : n = M3 * (p3 ^ e3 * p4 ^ e4) := by
        show K * p4 ^ e4 = _; rw [show K = M3 * p3 ^ e3 from rfl, mul_assoc]
      have hQ3 : 1 < p3 ^ e3 * p4 ^ e4 := by
        have h3 : 1 < p3 ^ e3 := one_lt_pow₀ hp3.one_lt (by omega)
        have h4 : 1 ≤ p4 ^ e4 := Nat.one_le_pow _ _ hp4.pos
        exact lt_of_lt_of_le h3 (Nat.le_mul_of_pos_right _ h4)
      have hmem : M3 ∈ n.properDivisors := Nat.mem_properDivisors.mpr
        ⟨⟨p3 ^ e3 * p4 ^ e4, hn_M3⟩, by
          rw [hn_M3]; exact lt_mul_of_one_lt_right hM3_pos hQ3⟩
      have h := hdef M3 hmem
      unfold Nat.Deficient at h
      have hsplit : (∑ d ∈ M3.properDivisors, d) + M3 = ∑ d ∈ M3.divisors, d := by
        rw [← Nat.insert_self_properDivisors hM3_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
        exact Nat.add_comm _ _
      rw [hsigM3] at hsplit
      omega
    have hchk := checkABC_all hs214 ha hb (by omega) haE hcE hb3 hb4 hM_sz
    have hne := checkABC_sound (by rcases hs214 with h | h <;> omega) (by rcases hs214 with h | h <;> omega) ha hchk
      p1 e1 p2 e2 p3 e3 p4 e4 hp1 hp2 hp3 hp4 hp1_53 he1 he2 he3 he4 hp12 hp23 hp34
      (hbm sM ⟨sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4, by dsimp only [sN, sK, sM3, sM2]; ring⟩)
      (hbm (sigmaPE p1 e1) ⟨sM * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4, by dsimp only [sN, sK, sM3, sM2]; ring⟩)
      (hbm (sigmaPE p2 e2) ⟨sM * sigmaPE p1 e1 * sigmaPE p3 e3 * sigmaPE p4 e4, by dsimp only [sN, sK, sM3, sM2]; ring⟩)
      (hbm (sigmaPE p3 e3) ⟨sM * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p4 e4, by dsimp only [sN, sK, sM3, sM2]; ring⟩)
      (nd_of_fac sM p1 ⟨sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4, by dsimp only [sN, sK, sM3, sM2]; ring⟩ hnd_p1)
      (nd_of_fac sM p2 ⟨sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4, by dsimp only [sN, sK, sM3, sM2]; ring⟩ hnd_p2)
      (nd_of_fac sM p3 ⟨sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4, by dsimp only [sN, sK, sM3, sM2]; ring⟩ hnd_p3)
      (nd_of_fac sM p4 ⟨sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4, by dsimp only [sN, sK, sM3, sM2]; ring⟩ hnd_p4)
      (nd_of_fac _ p1 ⟨sM * sigmaPE p1 e1 * sigmaPE p3 e3 * sigmaPE p4 e4, by dsimp only [sN, sK, sM3, sM2]; ring⟩ hnd_p1)
      (nd_of_fac _ p1 ⟨sM * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p4 e4, by dsimp only [sN, sK, sM3, sM2]; ring⟩ hnd_p1)
      (nd_of_fac _ p2 ⟨sM * sigmaPE p1 e1 * sigmaPE p2 e2 * sigmaPE p4 e4, by dsimp only [sN, sK, sM3, sM2]; ring⟩ hnd_p2)
      (nd_of_fac _ p2 ⟨sM * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4, by dsimp only [sN, sK, sM3, sM2]; ring⟩ hnd_p2)
      (nd_of_fac _ p3 ⟨sM * sigmaPE p2 e2 * sigmaPE p3 e3 * sigmaPE p4 e4, by dsimp only [sN, sK, sM3, sM2]; ring⟩ hnd_p3)
      (nd_of_fac _ p3 ⟨sM * sigmaPE p1 e1 * sigmaPE p3 e3 * sigmaPE p4 e4, by dsimp only [sN, sK, sM3, sM2]; ring⟩ hnd_p3)
      hbound hM2def_val hM3def hKdef
    exact hne hs_eq

end Erdos470H1Proof

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 :=
  Erdos470H1Proof.main_proof
