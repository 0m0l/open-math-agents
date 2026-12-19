import OMAReductions.R_oeis_a350520_R1
import Mathlib

/-!
A monic binary composition collision at degree n with odd part greater
than one needs a tie among its largest power-difference summands.
Both indices in a tie are within the final 2^r positions, where r is
the exponent of 2 in n. Removing their common power of two gives the
odd numerator and Mersenne denominator in H2. At r = 2 the fraction
must be 1/3, so the only unresolved difference degree is 2*n/3.
-/

open Polynomial OMA.R_oeis_a350520_R1

namespace OMA.R_oeis_a350520_R1_H1_R1

private theorem factor_two {r m : ℕ} (hm : Odd m) :
    (2 ^ r * m).factorization 2 = r := by
  have hn : m ≠ 0 := by obtain ⟨w, hw⟩ := hm; omega
  have hd : ¬ 2 ∣ m := by obtain ⟨w, hw⟩ := hm; omega
  rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) hn, Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hd, add_zero]

private theorem degree_times_add_gap {n b j : ℕ} {f g : (ZMod 2)[X]}
    (hf : IsMonicOfDegree f n) (hg : IsMonicOfDegree g n)
    (hdeg : (f - g).natDegree = b) (hb : 0 < b) (hbn : b < n) (hj : 0 < j) :
    (f ^ j - g ^ j).natDegree + (n - b) * 2 ^ j.factorization 2 = n * j := by
  have hfg : f ≠ g := by
    rintro rfl
    simp at hdeg
    omega
  obtain ⟨a, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd hj.ne'
  have hmp : 0 < m := by obtain ⟨w, hw⟩ := hm; omega
  have hold : (f ^ m - g ^ m).natDegree = n * (m - 1) + b := by
    rw [← hdeg]
    exact le_antisymm (powerSubBound hf.1 hg.1 m) (powerSubOdd hf hg hm hfg)
  have hval := factor_two (r := a) hm
  have hterm : (f ^ j - g ^ j).natDegree = (n * (m - 1) + b) * 2 ^ a := by
    have hr : j = m * 2 ^ a := he.trans (Nat.mul_comm _ _)
    rw [hr, pow_mul, pow_mul, ← sub_pow_char_pow (f ^ m) (g ^ m) a, natDegree_pow, hold]
    exact Nat.mul_comm _ _
  rw [hterm, he, hval]
  have hcancel : n * (m - 1) + b + (n - b) = n * m := by
    calc
      _ = n * (m - 1) + n := by rw [Nat.add_assoc, Nat.add_sub_of_le hbn.le]
      _ = n * ((m - 1) + 1) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hmp]
  calc
    _ = (n * (m - 1) + b + (n - b)) * 2 ^ a := by ring
    _ = _ := by rw [hcancel]; ring

private theorem comp_support_powers (u v : (ZMod 2)[X]) :
    u.comp v = ∑ j ∈ u.support, v ^ j := by
  classical
  conv_lhs => lhs; rw [u.as_sum_support_C_mul_X_pow]
  simp only [Polynomial.sum_comp, mul_comp, C_comp, pow_comp, X_comp]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(binary _).resolve_left (mem_support_iff.mp hi), C_1, one_mul]

private theorem top_tie {T : Finset ℕ} (v : ℕ → (ZMod 2)[X]) {m : ℕ} (hm : m ∈ T)
    (hbig : (∑ j ∈ T, v j).natDegree < (v m).natDegree) :
    ∃ i ∈ T, ∃ j ∈ T, i ≠ j ∧ (v i).natDegree = (v j).natDegree ∧
      (v m).natDegree ≤ (v i).natDegree := by
  obtain ⟨i, hi, hmax⟩ := T.exists_max_image (fun j => (v j).natDegree) ⟨m, hm⟩
  by_cases ht : ∃ j ∈ T, j ≠ i ∧ (v j).natDegree = (v i).natDegree
  · obtain ⟨j, hj, hji, he⟩ := ht
    exact ⟨i, hi, j, hj, hji.symm, he.symm, hmax m hm⟩
  · exfalso
    have hip : 0 < (v i).natDegree := (Nat.zero_le _).trans_lt (hbig.trans_le (hmax m hm))
    have hs : (∑ j ∈ T.erase i, v j).natDegree ≤ (v i).natDegree - 1 := by
      apply natDegree_sum_le_of_forall_le
      intro j hj
      obtain ⟨hji, hjT⟩ := Finset.mem_erase.mp hj
      have hle := hmax j hjT
      have hne : (v j).natDegree ≠ (v i).natDegree := fun he => ht ⟨j, hjT, hji, he⟩
      omega
    have hsmall : (∑ j ∈ T.erase i, v j).natDegree < (v i).natDegree := by omega
    have heq : ∑ j ∈ T, v j = v i + ∑ j ∈ T.erase i, v j := by
      rw [add_comm, Finset.sum_erase_add _ _ hi]
    rw [heq, natDegree_add_eq_left_of_natDegree_lt hsmall] at hbig
    exact (hmax m hm).not_gt hbig

private theorem collision_top_tie {n b r : ℕ} {f g : (ZMod 2)[X]}
    (hf : IsMonicOfDegree f n) (hg : IsMonicOfDegree g n)
    (hr : n.factorization 2 = r) (hnr : 2 ^ r < n)
    (hd : (f - g).natDegree = b) (hb : 0 < b) (hbn : b < n)
    (he : f.comp f = g.comp g) :
    ∃ i ∈ f.support, ∃ j ∈ f.support, i ≠ j ∧
      (f ^ i - g ^ i).natDegree = (f ^ j - g ^ j).natDegree ∧
      (f ^ n - g ^ n).natDegree ≤ (f ^ i - g ^ i).natDegree := by
  let v (j : ℕ) := f ^ j - g ^ j
  have hn : 0 < n := (Nat.zero_le _).trans_lt hnr
  have hnSupp : n ∈ f.support := by
    rw [← hf.1]
    exact natDegree_mem_support_of_nonzero hf.2.ne_zero
  have hcomp : f.comp f - f.comp g = (g - f).comp g := by rw [he, sub_comp]
  have hdegree : (∑ j ∈ f.support, v j).natDegree = n * b := by
    rw [show (∑ j ∈ f.support, v j) = f.comp f - f.comp g by
      simp only [v, comp_support_powers, Finset.sum_sub_distrib]]
    rw [hcomp, natDegree_comp, ← natDegree_neg (g - f), neg_sub, hd, hg.1, Nat.mul_comm]
  have hDn := degree_times_add_gap hf hg hd hb hbn hn
  rw [hr] at hDn
  have hdlt : n * b < (v n).natDegree := by
    change (v n).natDegree + (n - b) * 2 ^ r = n * n at hDn
    have hl := Nat.mul_lt_mul_of_pos_left hnr (show 0 < n - b by omega)
    have hgap := congrArg (fun a : ℕ => n * a) (Nat.sub_add_cancel hbn.le)
    have hl' : (n - b) * 2 ^ r < n * (n - b) := by simpa [Nat.mul_comm] using hl
    nlinarith only [hDn, hl', hgap]
  apply top_tie v hnSupp
  rwa [hdegree]

private theorem tie_index_range {n b r : ℕ} {f g : (ZMod 2)[X]}
    (hf : IsMonicOfDegree f n) (hg : IsMonicOfDegree g n)
    (hn : 0 < n) (hr : n.factorization 2 = r)
    (hd : (f - g).natDegree = b) (hb : 0 < b) (hbn : b < n)
    {j : ℕ} (hj : j ∈ f.support)
    (ht : (f ^ n - g ^ n).natDegree ≤ (f ^ j - g ^ j).natDegree) :
    0 < j ∧ n - j < 2 ^ r ∧ j ≤ n ∧ j.factorization 2 ≤ r := by
  have hnPos : 0 < (f ^ n - g ^ n).natDegree := by
    have h := degree_times_add_gap hf hg hd hb hbn hn
    rw [hr] at h
    have ndiv : 2 ^ r ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').2 (by omega)
    have hnge := Nat.le_of_dvd hn ndiv
    have heq := congrArg (fun z : ℕ => n * z) (Nat.sub_add_cancel hbn.le)
    have hm := Nat.mul_le_mul_right (n - b) hnge
    have hpos := Nat.mul_pos hn hb
    nlinarith only [h, heq, hm, hpos]
  have hjp : 0 < j := by
    by_contra! h
    have hj0 : j = 0 := by omega
    simp [hj0] at ht
    omega
  have hjn : j ≤ n := (le_natDegree_of_mem_supp _ hj).trans_eq hf.1
  have h1 := degree_times_add_gap hf hg hd hb hbn hn
  have h2 := degree_times_add_gap hf hg hd hb hbn hjp
  rw [hr] at h1
  have hsmall : n - j < 2 ^ r := by
    by_contra! hnsmall
    have hp := Nat.mul_le_mul_left n hnsmall
    have heq := congrArg (fun z : ℕ => n * z) (Nat.sub_add_cancel hjn)
    have hpos := Nat.mul_pos hb (show 0 < (2 : ℕ) ^ r by positivity)
    have hsplit := congrArg (fun z : ℕ => z * 2 ^ r) (Nat.sub_add_cancel hbn.le)
    have hjDeg : (f ^ j - g ^ j).natDegree ≤ n * j := by omega
    nlinarith only [h1, hjDeg, ht, hp, heq, hpos, hsplit]
  refine ⟨hjp, hsmall, hjn, ?_⟩
  by_contra! h
  have hnDiv : 2 ^ r ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').2 (by omega)
  have hjDiv : 2 ^ r ∣ j := (Nat.prime_two.pow_dvd_iff_le_factorization hjp.ne').2 h.le
  have hneq : j ≠ n := by rintro rfl; omega
  exact hsmall.not_ge (Nat.le_of_dvd (by omega) (Nat.dvd_sub hnDiv hjDiv))

private theorem tie_fraction {n b r i j : ℕ} {f g : (ZMod 2)[X]}
    (hf : IsMonicOfDegree f n) (hg : IsMonicOfDegree g n)
    (hn : 0 < n) (hd : (f - g).natDegree = b) (hb : 0 < b) (hbn : b < n)
    (hi : 0 < i) (hj : 0 < j) (hji : j < i) (hir : i.factorization 2 ≤ r)
    (htie : (f ^ i - g ^ i).natDegree = (f ^ j - g ^ j).natDegree) :
    ∃ e z : ℕ, 2 ≤ e ∧ e ≤ r ∧ 0 < z ∧ Odd z ∧ z < 2 ^ e - 1 ∧
      n * z = (n - b) * (2 ^ e - 1) := by
  obtain ⟨t, u, hu, hit⟩ := Nat.exists_eq_two_pow_mul_odd hi.ne'
  obtain ⟨s, v, hv, hjs⟩ := Nat.exists_eq_two_pow_mul_odd hj.ne'
  have hiVal : i.factorization 2 = t := by rw [hit, factor_two hu]
  have hjVal : j.factorization 2 = s := by rw [hjs, factor_two hv]
  have hfi := degree_times_add_gap hf hg hd hb hbn hi
  have hfj := degree_times_add_gap hf hg hd hb hbn hj
  rw [hiVal, htie] at hfi
  rw [hjVal] at hfj
  have hst : s < t := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h
    have hmul := Nat.mul_le_mul_left (n - b) hpow
    have hij := Nat.mul_lt_mul_of_pos_left hji hn
    omega
  have hgap : n * (i - j) = (n - b) * (2 ^ t - 2 ^ s) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
    omega
  let e := t - s
  have he : 0 < e := by dsimp [e]; omega
  have hst' : s + e = t := by dsimp [e]; omega
  have hsPow : 2 ^ s * 2 ^ e = 2 ^ t := by rw [← pow_add, hst']
  have hiFac : i = 2 ^ s * (2 ^ e * u) := by rw [hit, ← mul_assoc, hsPow]
  have hinside : v < 2 ^ e * u :=
    Nat.lt_of_mul_lt_mul_left (by simpa only [hjs, hiFac] using hji)
  let z := 2 ^ e * u - v
  have hz : 0 < z := by dsimp [z]; omega
  have hzOdd : Odd z := by
    have heven : Even (2 ^ e * u) := even_iff_two_dvd.mpr
      ((dvd_pow_self 2 he.ne').trans (dvd_mul_right _ _))
    obtain ⟨a, ha⟩ := heven
    obtain ⟨c, hc⟩ := hv
    exact ⟨a - c - 1, by dsimp [z]; omega⟩
  have hindex : i - j = 2 ^ s * z := by
    rw [hiFac, hjs, ← Nat.mul_sub_left_distrib]
  have hpowers : 2 ^ t - 2 ^ s = 2 ^ s * (2 ^ e - 1) := by
    rw [Nat.mul_sub_left_distrib, hsPow, mul_one]
  rw [hindex, hpowers] at hgap
  have hcancel := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ) ^ s) (show
    2 ^ s * (n * z) = 2 ^ s * ((n - b) * (2 ^ e - 1)) by
    calc
      _ = n * (2 ^ s * z) := by ring
      _ = (n - b) * (2 ^ s * (2 ^ e - 1)) := hgap
      _ = _ := by ring)
  have hden : 0 < (2 : ℕ) ^ e - 1 := by
    have hl : (2 : ℕ) ^ 1 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he
    omega
  have hzLt : z < 2 ^ e - 1 := by
    by_contra! h
    have h1 := Nat.mul_le_mul_left n h
    have h2 := Nat.mul_lt_mul_of_pos_right (show n - b < n by omega) hden
    omega
  have he2 : 2 ≤ e := by
    by_contra! h
    have heq : e = 1 := by omega
    rw [heq] at hzLt
    norm_num at hzLt
    omega
  refine ⟨e, z, he2, ?_, hz, hzOdd, hzLt, hcancel⟩
  rw [hiVal] at hir
  dsimp [e]
  omega

theorem collision_mersenne_fraction {n b r : ℕ} {f g : (ZMod 2)[X]}
    (hf : IsMonicOfDegree f n) (hg : IsMonicOfDegree g n)
    (hr : n.factorization 2 = r) (hnr : 2 ^ r < n)
    (hd : (f - g).natDegree = b) (hb : 0 < b) (hbn : b < n)
    (he : f.comp f = g.comp g) :
    ∃ e z : ℕ, 2 ≤ e ∧ e ≤ r ∧ 0 < z ∧ Odd z ∧ z < 2 ^ e - 1 ∧
      n * z = (n - b) * (2 ^ e - 1) := by
  have hn : 0 < n := (Nat.zero_le _).trans_lt hnr
  obtain ⟨i, hi, j, hj, hij, ht, htop⟩ := collision_top_tie hf hg hr hnr hd hb hbn he
  obtain ⟨hip, _, _, hir⟩ := tie_index_range hf hg hn hr hd hb hbn hi htop
  obtain ⟨hjp, _, _, hjr⟩ := tie_index_range hf hg hn hr hd hb hbn hj (ht ▸ htop)
  rcases lt_or_gt_of_ne hij with h | h
  · exact tie_fraction hf hg hn hd hb hbn hjp hip h hjr ht.symm
  · exact tie_fraction hf hg hn hd hb hbn hip hjp h hir ht

def H1 : Prop :=
  ∀ a : ℕ, 0 < a → Odd a → ∀ f g : (ZMod 2)[X],
    IsMonicOfDegree f (12 * a) → IsMonicOfDegree g (12 * a) →
    (f - g).natDegree = 8 * a → f.derivative ≠ 0 → f.comp f ≠ g.comp g

def H2 : Prop :=
  ∀ n r : ℕ, n.factorization 2 = r → 3 ≤ r → 2 ^ r < n →
    ∀ f g : (ZMod 2)[X], IsMonicOfDegree f n → IsMonicOfDegree g n →
    ∀ b : ℕ, (f - g).natDegree = b → 0 < b → b < n →
    (∃ e z : ℕ, 2 ≤ e ∧ e ≤ r ∧ 0 < z ∧ Odd z ∧ z < 2 ^ e - 1 ∧
      n * z = (n - b) * (2 ^ e - 1)) →
    f.derivative ≠ 0 → f.comp f ≠ g.comp g

theorem main : H1 → H2 → OMA.R_oeis_a350520_R1.H1 := by
  intro h4 hlarge n hn hdiv hodd f g hfm hfn hgm hgn hdf he
  by_contra hne
  let b := (f - g).natDegree
  have hb : 0 < b := Nat.pos_of_ne_zero hne
  have hf : IsMonicOfDegree f n := ⟨hfn, hfm⟩
  have hg : IsMonicOfDegree g n := ⟨hgn, hgm⟩
  have hbn : b < n := hf.natDegree_sub_lt hn.ne' hg
  obtain ⟨r, m, hm, hnEq⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hrFact : n.factorization 2 = r := by rw [hnEq, factor_two hm]
  have hmGt : 1 < m := by
    by_contra! h
    have hm1 : m = 1 := by obtain ⟨c, hc⟩ := hm; omega
    obtain ⟨d, hd, hdo, hdn⟩ := hodd
    have hpow : d ∣ (2 : ℕ) ^ r := by simpa [hnEq, hm1] using hdn
    have hc : d.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr (by
      obtain ⟨c, hc⟩ := hdo
      omega)).symm
    have h1 : d ∣ 1 := by
      have hgcd : d ∣ Nat.gcd d (2 ^ r) := Nat.dvd_gcd (dvd_refl d) hpow
      rwa [(hc.pow_right _).gcd_eq_one] at hgcd
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hd) h1
  have hnr : 2 ^ r < n := by
    rw [hnEq]
    simpa using Nat.mul_lt_mul_of_pos_left hmGt (show 0 < (2 : ℕ) ^ r by positivity)
  have hr2 := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne' (k := 2)).mp hdiv
  rw [hrFact] at hr2
  have hcases := collision_mersenne_fraction hf hg hrFact hnr rfl hb hbn he
  by_cases hr : r = 2
  · obtain ⟨e, z, he2, her, hz, hzo, hzl, heq⟩ := hcases
    have heTwo : e = 2 := by omega
    rw [heTwo] at hzl heq
    norm_num at hzl heq
    have hzOne : z = 1 := by obtain ⟨c, hc⟩ := hzo; omega
    rw [hzOne, mul_one] at heq
    have hn4 : n = 4 * m := by simpa [hr] using hnEq
    let a := m / 3
    have ha : m = 3 * a := by dsimp [a]; omega
    have han : n = 12 * a := by omega
    have hab : b = 8 * a := by omega
    have hapos : 0 < a := by omega
    have haOdd : Odd a := by
      rcases Nat.even_or_odd a with ⟨t, ht⟩ | h
      · exfalso
        obtain ⟨c, hc⟩ := hm
        omega
      · exact h
    exact h4 a hapos haOdd f g (han ▸ hf) (han ▸ hg) hab hdf he
  · exact hlarge n r hrFact (by omega) hnr f g hf hg b rfl hb hbn hcases hdf he

end OMA.R_oeis_a350520_R1_H1_R1
