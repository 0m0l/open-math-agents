import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1
import Mathlib

/-!
The first case of @Draconna's reduction #52105. We derive six repeated
primes from the exponent of 65537, following @AlfredMelson (#41447).
Our H4 argument (receipt 98003) then excludes this case, just as in
#41447 H1. It adapts the work of @xor2k (#187111) and @drdedge.
The bounds are uniform in the choice of the prime r.

The following KernelRestriction lemmas come from @drdedge's parallel
reduction, which is outside the imports of this branch.
https://github.com/lefttosolve2/open-math-agents/blob/293a514f10fc2c374b8aa70203eb96663b87ee10/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R3.lean
They build on Erdos1052C11, Erdos1052C16 and the Mersenne bounds of C19.
-/

namespace OMA.Erdos1052SixProof

namespace KernelRestriction
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C11 Erdos1052C16

/-- The cardinality in the kernel product bounds its whole Euler product. -/
lemma euler_bound {S : Finset ℕ} (adm : ∀ z ∈ S, S.card+3 ≤ z)
    (hX : (∏ z ∈ S, ((z:ℚ)+1)/(z-2-(S.card:ℚ))) ≤ 2101/2097) :
    (∏ z ∈ S, (z:ℚ)/(z-1)) - 1 ≤ 4/(2097*((S.card:ℚ)+3)) := by
  let k : ℚ := S.card+3
  let g := fun z : ℕ => k/((z:ℚ)-2-S.card)
  have ck : 1 ≤ k := by dsimp [k]; have := Nat.cast_nonneg (α:=ℚ) S.card; linarith
  have pos (z : ℕ) (hz : z ∈ S) : 0 < (z:ℚ)-2-S.card := by
    have zz : (S.card:ℚ)+3 ≤ z := by exact_mod_cast adm z hz
    linarith
  have idg {z : ℕ} (hz : z ∈ S) : 1+g z = ((z:ℚ)+1)/(z-2-S.card) := by
    dsimp [g,k]; field_simp [(pos z hz).ne']; ring
  have ref := prod_one_add_mul_le S g (1/k) (by positivity) (by rw [div_le_one (by positivity)]; exact ck)
    (fun z hz => div_nonneg (by positivity) (pos z hz).le)
  have upper : ∏ z ∈ S, (z:ℚ)/(z-1) ≤ ∏ z ∈ S, (1+1/k*g z) := by
    apply prod_le_prod
    · intro z hz; exact div_nonneg (by positivity) (by have := pos z hz; have := Nat.cast_nonneg (α:=ℚ) S.card; linarith)
    · intro z hz
      have h := pos z hz
      have h' : (0:ℚ)<z-1 := by have := Nat.cast_nonneg (α:=ℚ) S.card; linarith
      have e : 1/k*g z = 1/((z:ℚ)-2-S.card) := by dsimp [g]; field_simp
      rw [e,show (z:ℚ)/(z-1) = 1+1/(z-1) by field_simp; ring]
      apply add_le_add_right
      apply one_div_le_one_div_of_le h
      have := Nat.cast_nonneg (α:=ℚ) S.card
      linarith
  rw [prod_congr rfl (fun _ h => idg h)] at ref
  have kp : (0:ℚ) ≤ 1/k := by positivity
  have zz := mul_le_mul_of_nonneg_left (sub_le_sub_right hX 1) kp
  change _ ≤ 4/(2097*k)
  have norm : 1/k*((2101:ℚ)/2097-1) = 4/(2097*k) := by ring
  linarith only [upper,ref,zz,norm]

/-- Smooth weights over the full Euler product, allowing a discount for
any selected kernel primes congruent to two modulo three. -/
lemma discounted_sum {S B : Finset ℕ} (pr : ∀ z ∈ S, z.Prime ∧ 2622 ≤ z)
    (incl : B ⊆ S) (bad : ∀ z ∈ B, z%3 = 2) (U : Finset ℕ)
    (sm : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) :
    let c : ℚ := 4/3*(7866/7862)
    (∑ u ∈ U, if u%3 = 1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)) ≤
    c*((∏ z ∈ S, (z:ℚ)/(z-1))-1) - ∑ z ∈ B, (c/z - 2/(3*(z:ℚ)-2)) := by
  intro c
  let V := U∪B
  let w := fun u : ℕ => if u%3 = 1 then 4/(3*(u:ℚ)-4) else 2/(3*(u:ℚ)-2)
  have vsm (u : ℕ) (h : u ∈ V) : u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S := by
    rcases mem_union.mp h with h | h
    · exact sm u h
    · have p := (pr u (incl h)).1
      exact ⟨p.ne_zero,p.ne_one,fun r hr d => (Nat.prime_dvd_prime_iff_eq hr p).mp d ▸ incl h⟩
  have big {u : ℕ} (h : u ∈ V) : 2622 ≤ u := by
    obtain ⟨hn,ho,all⟩ := vsm u h
    exact ((pr u.minFac (all _ (Nat.minFac_prime ho) (Nat.minFac_dvd u))).2).trans (Nat.minFac_le (Nat.pos_of_ne_zero hn))
  have non {u : ℕ} (h : u ∈ V) : 0 ≤ w u := by
    have hu : (2622:ℚ) ≤ u := by exact_mod_cast big h
    dsimp [w]; split_ifs <;> apply div_nonneg (by norm_num) <;> linarith
  have fee {u : ℕ} (h : u ∈ V) : w u ≤ c*(1/u) := by
    have est := xw_le (c:=2622) (by decide) (big h)
    norm_num [c,w] at est ⊢; exact est
  have marked : B ⊆ V := subset_union_right
  have fees : (∑ u ∈ V,w u)+(∑ z ∈ B,(c/z-2/(3*(z:ℚ)-2))) ≤ ∑ u ∈ V,c*(1/u) := by
    let saving := fun u : ℕ => c*(1/u)-w u
    have sub := sum_le_sum_of_subset_of_nonneg (f:=saving) marked (fun i hi _ => sub_nonneg.mpr (fee hi))
    have bes : (∑ u ∈ B,saving u) = ∑ z ∈ B,(c/z-2/(3*(z:ℚ)-2)) := by
      apply sum_congr rfl
      intro z hz
      simp [saving,w,bad z hz,div_eq_mul_inv]
    rw [bes,show (∑ u ∈ V,saving u) = (∑ u ∈ V,c*(1/u)) - ∑ u ∈ V,w u from sum_sub_distrib ..] at sub
    linarith
  have one : 1 ∉ V := fun h => (vsm 1 h).2.1 rfl
  have e := smooth_recip S (fun z h => (pr z h).1) (insert 1 V) (fun u h => by
    rcases mem_insert.mp h with rfl | h
    · exact ⟨one_ne_zero,fun r p d => (p.not_dvd_one d).elim⟩
    · exact ⟨(vsm u h).1,(vsm u h).2.2⟩)
  rw [sum_insert one] at e
  norm_num only [Nat.cast_one,div_one] at e
  have e' := mul_le_mul_of_nonneg_left (show (∑ u ∈ V,1/(u:ℚ)) ≤ (∏ z ∈ S,(z:ℚ)/(z-1))-1 by linarith) (show 0 ≤ c by norm_num [c])
  rw [mul_sum] at e'
  have up := sum_le_sum_of_subset_of_nonneg (f:=w) (show U ⊆ V from subset_union_left) (fun i h _ => non h)
  change (∑ u ∈ U,w u) ≤ _
  linarith

end KernelRestriction

namespace KernelRestriction
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16

theorem not_prime_of_mul {p a b : ℕ} (ha : a ≠ 1) (hb : b ≠ 1) (h : p = a * b) : ¬ p.Prime := by
  rw [h]
  exact Nat.not_prime_mul ha hb

theorem mersenne_small19 {q k : ℕ} (hq : q.Prime) (hk : q + 1 = 2 ^ k) (hlt : q < 2147483647) :
    q = 3 ∨ q = 7 ∨ q = 31 ∨ q = 127 ∨ q = 8191 ∨ q = 131071 ∨ q = 524287 := by
  have hk31 : k < 31 := by
    by_contra h
    have : 2 ^ 31 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  by_cases h17 : k < 17
  · have hq17 : q < 131071 := by
      have : 2 ^ k ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rcases mersenne_small7 hq hk hq17 with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · have hklo : 17 ≤ k := by omega
    interval_cases k
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 87381) (by decide) (by decide) (by omega))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 349525) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 7) (b := 299593) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 1398101) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 47) (b := 178481) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 5592405) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 31) (b := 1082401) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 22369621) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 7) (b := 19173961) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 89478485) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 233) (b := 2304167) (by decide) (by decide) (by omega))
    · exact absurd hq (not_prime_of_mul (a := 3) (b := 357913941) (by decide) (by decide) (by omega))

theorem mersenne_bound19 (β : ℕ → ℚ) (L : Finset ℕ) (hLp : ∀ q ∈ L, q.Prime)
    (hLm : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k)
    (hLβ : ∀ q ∈ L, 0 < β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287) :
    ∏ q ∈ L, β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => q < 2147483647) β
  have hsmall : ∏ q ∈ L.filter (fun q => q < 2147483647), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287) := by
    have hsub : L.filter (fun q => q < 2147483647) ⊆
        ({3, 7, 31, 127, 8191, 131071, 524287} : Finset ℕ) := by
      intro q hq
      obtain ⟨hqL, hlt⟩ := Finset.mem_filter.mp hq
      obtain ⟨k, hk⟩ := hLm q hqL
      have := mersenne_small19 (hLp q hqL) hk hlt
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact this
    have h := Finset.prod_le_prod_of_subset_of_one_le (f := β) hsub
      (fun i hi => (hLβ i (Finset.mem_filter.mp hi).1).1.le) (fun i hi _ => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h1.1
      · exact h1.2.1
      · exact h1.2.2.1
      · exact h1.2.2.2
      · exact h8
      · exact h17
      · exact h19)
    have e : ∏ q ∈ ({3, 7, 31, 127, 8191, 131071, 524287} : Finset ℕ), β q =
        (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_singleton]
      ring
    rwa [e] at h
  have hmemT : ∀ q ∈ L.filter (fun q => ¬ q < 2147483647), q ∈ L ∧ 2147483647 ≤ q := fun q hq => by
    obtain ⟨ha, hb⟩ := Finset.mem_filter.mp hq
    exact ⟨ha, by omega⟩
  have htail : ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), β q ≤ 536870912 / 536870911 := by
    have hle : ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), β q ≤
        ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_le_prod (fun q hq => (hLβ q (hmemT q hq).1).1.le)
        (fun q hq => (hLβ q (hmemT q hq).1).2)
    have htb := tail_bound _ _ 2147483647 rfl (by norm_num) (fun q hq => (hmemT q hq).2)
      (fun q hq q' hq' hlt => by
        obtain ⟨k, hk⟩ := hLm q (hmemT q hq).1
        obtain ⟨k', hk'⟩ := hLm q' (hmemT q' hq').1
        have hkk : k < k' := by
          by_contra hcon
          have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (k + 1) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    refine hle.trans (htb.trans ?_)
    norm_num
  have hnnT : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ q < 2147483647), β q :=
    Finset.prod_nonneg fun q hq => (hLβ q (hmemT q hq).1).1.le
  have hM : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287) := by
    have h3 : (0 : ℚ) ≤ β 3 := by linarith [h1.1]
    have h7 : (0 : ℚ) ≤ β 7 := by linarith [h1.2.1]
    have h31 : (0 : ℚ) ≤ β 31 := by linarith [h1.2.2.1]
    have h127 : (0 : ℚ) ≤ β 127 := by linarith [h1.2.2.2]
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    have h17' : (0 : ℚ) ≤ β 131071 := by linarith
    have h19' : (0 : ℚ) ≤ β 524287 := by linarith
    positivity
  have hmul := mul_le_mul hsmall htail hnnT hM
  rw [hsplit] at hmul
  linarith

theorem master_refined {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ D)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287)
    (hfin : 1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => (hB q (hLP q (Finset.mem_filter.mp hq).1)).2)).trans ?_
    refine nleaf3 (fun z hz => ⟨(hN z hz).1, hNb z hz⟩) D hD1 hD _ (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    refine mersenne_bound19 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8 h17 h19
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    have b17 : (0:ℚ) ≤ β 131071 := by linarith
    have b19 : (0:ℚ) ≤ β 524287 := by linarith
    positivity
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1048577 / 1048576 := by
    have h2 : (2 : ℚ) ^ 20 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 20 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have e2 : 1048577 / 1048576 * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)))) =
      1048577 / 1048576 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith

theorem large_parent19 {p L : ℕ} (lim : L ≤ 7000) (hp : p.Prime) (hd : 19 ∣ p + 1) (hsq : ¬ 19 * 19 ∣ p + 1)
    (hgap : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → r = 19 ∨ r = 1783 ∨ L ≤ r)
    (h152 : 152 ≤ p) (h607 : p ≠ 607) : 38*L-1 ≤ p := by
  by_contra hlt
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at hd
  obtain ⟨e, m, hmo, hj⟩ := split_odd hp hp2 (by norm_num) hd
  have he0 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  by_cases hm1 : m = 1
  · subst hm1
    rw [mul_one] at hj
    have hlt2 : 2 ^ e < 2 ^ 13 := by
      generalize 2 ^ e = t at hj
      norm_num
      omega
    have he : e < 13 := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hlt2
    obtain rfl : p = 2 * 19 * 2 ^ e - 1 := by omega
    clear hj hd hsq hgap hlt hp2 hmo he0 hlt2
    interval_cases e <;> revert hp h152 h607 <;> norm_num
  · obtain ⟨r, k, hr, hr2, rfl, hk⟩ := odd_prime_factor hmo hm1
    have hrp : r ∣ p + 1 := ⟨2 * 19 * 2 ^ e * k, by rw [hj]; ring⟩
    have hrk : r ≤ 2 ^ e * (r * k) :=
      le_trans (Nat.le_mul_of_pos_right r hk) (Nat.le_mul_of_pos_left _ he0)
    have htk : 1 ≤ 2 ^ e * k := Nat.mul_le_mul he0 hk
    rcases hgap r hr hr2 hrp with h | h | h
    · subst h
      exact hsq ⟨2 * 2 ^ e * k, by rw [hj]; ring⟩
    · subst h
      have hj' : p + 1 = 2 * 19 * 1783 * (2 ^ e * k) := by rw [hj]; ring
      generalize 2 ^ e * k = t at hj' htk
      have ht : t < 4 := by omega
      obtain rfl : p = 2 * 19 * 1783 * t - 1 := by omega
      clear hj hd hsq hgap hlt hp2 hmo he0 hrk hrp hk hm1 hj' h152 h607
      interval_cases t <;> revert hp <;> norm_num
    · generalize 2 ^ e * (r * k) = t at hj hrk
      omega

lemma parent19_of_kernel_gap {P N : Finset ℕ} {m K K' L:ℕ}
    (hP : ∀ p ∈ P,p.Prime ∧ p ≠ 2) (hK : ∀ c:ℕ,c.Prime → c ∣ K → c ∈ N)
    (E: (2^m+1)*K'*(∏p ∈ P,(p+1)) = 2^(m+1)*K*∏p ∈ P,p)
    (hNb: ∀z ∈ N,2100 ≤ z) (ker:∀z ∈ N,L ≤ z) (below:1899 ≤ L) (lim:L ≤ 7000)
    (raw:∀ q ∈ P,q<1899 → q ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ))
    (T3:∀ p ∈ P,3 ∣ p+1 → p = 5) (T5:∀ p ∈ P,5 ∣ p+1 → p = 19)
    (T7:∀ p ∈ P,7 ∣ p+1 → p = 223) (T31:∀ p ∈ P,31 ∣ p+1 → p = 991)
    (T223:∀ p ∈ P,223 ∣ p+1 → p = 1783) (T991:∀ p ∈ P,991 ∣ p+1 → p = 7927) :
    ∀p ∈ P,19 ∣ p+1 → 38*L-1 ≤ p := by
  obtain ⟨closed,_,_,_,_,sq,_,_⟩ := facts hP hK E
  let core : Finset ℕ := {3,5,7,19,31,223,991,1783}
  have parents {p r : ℕ} (hp:p ∈ P) (hc:r ∈ core) (div:r ∣ p+1)
      (nc:p ∉ core) (away:p ≠ 7927) : r = 19 ∨ r = 1783 := by
    simp only [core,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (nc (by rw [T3 p hp div]; decide)).elim
    · exact (nc (by rw [T5 p hp div]; decide)).elim
    · exact (nc (by rw [T7 p hp div]; decide)).elim
    · exact Or.inl rfl
    · exact (nc (by rw [T31 p hp div]; decide)).elim
    · exact (nc (by rw [T223 p hp div]; decide)).elim
    · exact (away (T991 p hp div)).elim
    · exact Or.inr rfl
  have bound {p} (hp:p ∈ P) (d:19 ∣ p+1) (big:1899 ≤ p) := large_parent19 lim (hP p hp).1 d
    (sq 19 (by norm_num) (by decide) (big_notMem hNb (by decide)) p hp) (h152:=by omega) (h607:=by omega)
  have gap (q : ℕ) : q ∈ P → q<L → q ∈ core := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      intro hp small
      by_contra nc
      have big : 1899 ≤ q := by by_contra! lt; exact nc (raw q hp lt)
      have only (r : ℕ) (rp:r.Prime) (rn:r ≠ 2) (d:r ∣ q+1) : r = 19 ∨ r = 1783 := by
        have twice := two_mul_le rp rn (hP q hp).1 (hP q hp).2 d
        have rN : r ∉ N := fun h => by have := ker r h; omega
        exact parents hp (ih r (by omega) (closed r rp rn rN q hp d) (by omega)) d nc (by omega)
      by_cases d19 : 19 ∣ q+1
      · have t := bound hp d19 big (fun r rp rn d => (only r rp rn d).elim Or.inl (fun h => Or.inr (Or.inl h)))
        omega
      by_cases d1783 : 1783 ∣ q+1
      · obtain ⟨j,hj⟩ := d1783
        have x : q = 3565 ∨ q = 5348 := by omega
        have prime := (hP q hp).1
        rcases x with rfl|rfl <;> norm_num at prime
      have noOdd (r : ℕ) (rp : r.Prime) (rn : r ≠ 2) (d : r ∣ q+1) : False := by
        rcases only r rp rn d with rfl|rfl
        · exact d19 d
        · exact d1783 d
      rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (q+1) with ⟨k,hk⟩ | ⟨r,rp,dr,odd⟩
      swap
      · exact noOdd r rp (by rintro rfl; exact absurd odd (by decide)) dr
      have := mersenne_small7 (hP q hp).1 hk (by omega)
      omega
  intro p hp d
  have nc : p ∉ core := by
    intro hc
    simp only [core,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num at d
  have big :1899 ≤ p := by by_contra! small; exact nc (raw p hp small)
  apply bound hp d big
  intro r rp rn dr
  by_cases ge : L ≤ r
  · exact Or.inr (Or.inr ge)
  have rN : r ∉ N := fun h => ge (ker r h)
  have away : p ≠ 7927 := by rintro rfl; norm_num at d
  exact (parents hp (gap r (closed r rp rn rN p hp dr) (by omega)) dr nc away).elim Or.inl (fun h => Or.inr (Or.inl h))

lemma relaxed7927 {p : ℕ} (hp:p.Prime) (hd:7927 ∣ p+1) (sq:¬7927*7927 ∣ p+1)
    (other:∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r) : 1014655 ≤ p := by
  by_contra! small
  apply (not_le.mpr small)
  apply T7927w hp hd sq
  intro r hr r2 dr
  by_contra! lt
  have co := (Nat.coprime_primes hr (by norm_num : Nat.Prime 7927)).mpr (show r ≠ 7927 by omega)
  have both := Nat.le_of_dvd (by positivity : 0<p+1) (co.mul_dvd_of_dvd_of_dvd dr hd)
  have := other r hr r2 dr
  omega

end KernelRestriction

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
  (prod_eq_two_mul exists_prime_mod3 facts exists_child K_pos path_bound two_mul_le B_step one_add_le_B step_ge)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1 (big_notMem adm_ge_2100)

-- Support bound from the same reduction by @drdedge.
private theorem kernel_min_card {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hΛ : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097) :
    ∀ z ∈ N, 2101 * N.card + 6299 ≤ 4*z := by
  intro z hz
  have hNq : ∀ w ∈ N, (N.card : ℚ) + 3 ≤ w := fun w hw => by exact_mod_cast (hN w hw).2.2
  have h1 : ∀ w ∈ N, (1 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (N.card : ℚ)) := fun w hw => by
    have := hNq w hw
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hle : ((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ)) ≤
      ∏ w ∈ N, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (N.card : ℚ))) := by
    have := Finset.prod_le_prod_of_subset_of_one_le (f := fun w : ℕ =>
      ((w : ℚ) + 1) / ((w : ℚ) - 2 - (N.card : ℚ))) (Finset.singleton_subset_iff.mpr hz)
      (fun w hw => by
        rw [Finset.mem_singleton] at hw
        subst hw
        exact le_trans zero_le_one (h1 w hz))
      (fun w hw _ => h1 w hw)
    rwa [Finset.prod_singleton] at this
  have hc1 : (1 : ℚ) ≤ (N.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr ⟨z, hz⟩
  have hzq := hNq z hz
  have h2 := hle.trans hΛ
  rw [div_le_iff₀ (by linarith)] at h2
  have h3 : 2101*(N.card : ℚ)+6299 ≤ 4*z := by linarith
  exact_mod_cast h3

-- Adapted from @AlfredMelson's FermatSuccessors in reduction #41447.
-- https://github.com/lefttosolve2/open-math-agents/pull/41447
namespace FermatSuccessorsD

-- Binary modular exponentiation and the Lucas test, following the verifier
-- in Menelik Baye’s MSE 4756846 reduction (c14d2155d) and futurum-dev’s Erdős 1052 proof (ccd28151f892).
set_option maxRecDepth 12000 in
private theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)

set_option maxRecDepth 12000 in
private theorem prime4365089 : Nat.Prime 4365089 := by
  apply prime_of_cert 4365089 12 [2, 2, 2, 2, 2, 7, 13, 1499] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
set_option maxRecDepth 12000 in
private theorem prime58689313 : Nat.Prime 58689313 := by
  apply prime_of_cert 58689313 5 [2, 2, 2, 2, 2, 3, 11, 149, 373] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
set_option maxRecDepth 12000 in
private theorem prime332873 : Nat.Prime 332873 := by
  apply prime_of_cert 332873 3 [2, 2, 2, 41609] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
set_option maxRecDepth 12000 in
private theorem prime6657461 : Nat.Prime 6657461 := by
  apply prime_of_cert 6657461 2 [2, 2, 5, 332873] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime332873
set_option maxRecDepth 12000 in
private theorem prime33766642193 : Nat.Prime 33766642193 := by
  apply prime_of_cert 33766642193 3 [2, 2, 2, 2, 317, 6657461] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime6657461
set_option maxRecDepth 12000 in
private theorem prime38899171806337 : Nat.Prime 38899171806337 := by
  apply prime_of_cert 38899171806337 5 [2, 2, 2, 2, 2, 2, 2, 3, 3, 33766642193] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime33766642193
set_option maxRecDepth 12000 in
private theorem prime29416339 : Nat.Prime 29416339 := by
  apply prime_of_cert 29416339 3 [2, 3, 3, 3, 7, 59, 1319] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
set_option maxRecDepth 12000 in
private theorem prime731762088686190817 : Nat.Prime 731762088686190817 := by
  apply prime_of_cert 731762088686190817 5 [2, 2, 2, 2, 2, 3, 19, 19, 43, 16693, 29416339] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime29416339
set_option maxRecDepth 12000 in
private theorem prime54667 : Nat.Prime 54667 := by
  apply prime_of_cert 54667 2 [2, 3, 3, 3037] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
set_option maxRecDepth 12000 in
private theorem prime24307900219 : Nat.Prime 24307900219 := by
  apply prime_of_cert 24307900219 2 [2, 3, 3, 7, 3529, 54667] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime54667
set_option maxRecDepth 12000 in
private theorem prime7350952105227791 : Nat.Prime 7350952105227791 := by
  apply prime_of_cert 7350952105227791 11 [2, 5, 30241, 24307900219] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · exact prime24307900219
set_option maxRecDepth 12000 in
private theorem prime9787278161463437771131 : Nat.Prime 9787278161463437771131 := by
  apply prime_of_cert 9787278161463437771131 2 [2, 3, 5, 44381, 7350952105227791] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime7350952105227791
set_option maxRecDepth 12000 in
private theorem prime7941317009635833532183463618657 : Nat.Prime 7941317009635833532183463618657 := by
  apply prime_of_cert 7941317009635833532183463618657 3 [2, 2, 2, 2, 2, 13, 17, 17, 17, 397, 9787278161463437771131] (by decide)
  intro q hq
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · exact prime9787278161463437771131

private theorem component {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : Nat.Coprime q 2)
    (hd : q ∣ 1 + p ^ n.factorization p) : q ∣ n := by
  apply hq.dvd_of_dvd_mul_left
  rw [← prod_eq_two_mul hn]
  apply hd.trans
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.2.ne'⟩)

private theorem force_square {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : Nat.Coprime q 2)
    (hd : q ∣ 1+p) (he : ¬q ∣ n) : p^2 ∣ n := by
  by_contra hs
  have he1 := (hp.pow_dvd_iff_le_factorization hn.2.ne').mp
    (show p^1 ∣ n by simpa using hpn)
  have he2 := mt (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr hs
  have h1 : n.factorization p = 1 := by omega
  exact he (component hn hp hpn hq (by simpa [h1] using hd))

private theorem low_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hF : 65537 ^ 2 ∣ n)
    (he : n.factorization 65537 % 32 = 16) {d : ℕ}
    (hcop : Nat.Coprime d 2) (hdiv : d ∣ 65537^16+1) : d ∣ n := by
  let e := n.factorization 65537
  have hex : n.factorization 65537 = 16 * (2*(e / 32)+1) := by dsimp [e]; omega
  have hodd : Odd (2*(e / 32)+1) := ⟨_,rfl⟩
  have base : 65537^16 + 1 ∣ 1 + 65537^(n.factorization 65537) := by
    rw [hex, pow_mul, add_comm 1]; simpa only [one_pow] using hodd.nat_add_dvd_pow_add_pow (65537^16) 1
  exact component hn (by norm_num : Nat.Prime 65537) (dvd_trans (by decide : 65537 ∣ 65537^2) hF) hcop (hdiv.trans base)

private theorem low_square {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hF : 65537 ^ 2 ∣ n)
    (he : n.factorization 65537 % 32 = 16) {p q : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p 2) (hdiv : p ∣ 65537^16+1) (hq : Nat.Coprime q 2)
    (hsucc : q ∣ 1+p) (hmiss : ¬q ∣ n) : p^2 ∣ n :=
  force_square hn hp (low_dvd hn hF he hcop hdiv) hq hsucc hmiss

private theorem no4339 {S : Finset ℕ} (hN : ∀ z ∈ S, S.card + 3 ≤ z)
    (hX : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (ht : 6 ≤ S.card) : 4339 ∉ S := by
  intro hz
  let f (z : ℕ) := ((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))
  have hNq (z : ℕ) (hz : z ∈ S) : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hN z hz
  have h1 (z : ℕ) (hz : z ∈ S) : 1 ≤ f z := by
    dsimp [f]
    have := hNq z hz
    rw [le_div_iff₀ (by linarith)]
    linarith [Nat.cast_nonneg (α := ℚ) S.card]
  have hsg := Finset.prod_le_prod_of_subset_of_one_le (f := f)
    (Finset.singleton_subset_iff.mpr hz) (fun z hm => le_trans zero_le_one (h1 z ((Finset.singleton_subset_iff.mpr hz) hm)))
    (fun z hm _ => h1 z hm)
  rw [Finset.prod_singleton] at hsg
  have hb := hsg.trans hX
  dsimp [f] at hb
  have hbound := hNq 4339 hz
  have hc : (6 : ℚ) ≤ S.card := by exact_mod_cast ht
  norm_num at hb hbound
  rw [div_le_iff₀ (by linarith)] at hb
  linarith

set_option maxRecDepth 12000 in
private theorem fifth {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (hN : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hX : ∏ z ∈ S, (((z : ℚ)+1)/((z : ℚ)-2-(S.card : ℚ))) ≤ 2101/2097)
    (h19 : 19 ∣ n) (hL : ({65537,4365089,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ) ⊆ S)
    (hF : 65537^2 ∣ n) (he : n.factorization 65537 % 32 = 16) (hprime : Nat.Prime 58689313) : 58689313 ^ 2 ∣ n := by
  apply force_square hn hprime (low_dvd hn hF he (by decide) (by decide)) (q := 4339) (by decide) (by decide)
  intro hpn
  have notsq (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hlt : q < 128) : ¬q^2 ∣ n := fun h =>
    (Nat.not_le_of_lt hlt) (hN q ((hS q).mpr ⟨hq,hq2,h⟩)).1
  have simple (p : ℕ) (hp : p.Prime) (hpn : p ∣ n) (hns : ¬p^2 ∣ n) : n.factorization p = 1 := by
    have lo := (hp.pow_dvd_iff_le_factorization hn.2.ne').mp (show p^1 ∣ n by simpa using hpn)
    have hi := mt (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr hns
    omega
  have sq : 4339^2 ∣ n := by
    by_contra hns
    have h19e := simple 19 (by decide) h19 (notsq 19 (by decide) (by decide) (by decide))
    have hpe := simple 4339 (by norm_num) hpn hns
    have h1 := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 4339),hpn,hn.2.ne'⟩
    have h2 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 19),h19,hn.2.ne'⟩
    have h25 : 5*5 ∣ 2*n := by
      rw [← prod_eq_two_mul hn, ← Finset.mul_prod_erase _ _ h1,
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨(by decide : 19 ≠ 4339),h2⟩), ← mul_assoc]
      exact Dvd.dvd.mul_right (mul_dvd_mul (show 5 ∣ 1+4339^n.factorization 4339 by rw [hpe]; decide)
        (show 5 ∣ 1+19^n.factorization 19 by rw [h19e]; decide)) _
    exact notsq 5 (by decide) (by decide) (by decide) ((by decide : Nat.Coprime 25 2).dvd_of_dvd_mul_left h25)
  have hm := (hS 4339).mpr ⟨by norm_num,by decide,sq⟩
  apply no4339 (fun z hz => (hN z hz).2) hX _ hm
  have ht := Finset.card_le_card (Finset.insert_subset hm hL)
  exact (by decide : 6 ≤ ({4339,65537,4365089,38899171806337,731762088686190817,7941317009635833532183463618657} : Finset ℕ).card).trans ht

end FermatSuccessorsD

section
open FermatSuccessorsD

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem sixD {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hsize : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hX : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (h19 : 19 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (hmem : 65537 ∈ S) (he : n.factorization 65537 % 32 = 16) :
    ({65537, 4365089, 58689313, 38899171806337, 731762088686190817,
      7941317009635833532183463618657} : Finset ℕ) ⊆ S := by
  have hF : 65537 ^ 2 ∣ n := ((hS 65537).mp hmem).2.2
  have absent (q : ℕ) (hp : q.Prime) (hlt : q < 1899)
      (hk : q ∉ ([2,3,5,7,19,31,223,991,1783] : List ℕ)) : ¬ q ∣ n := by
    intro hd
    exact hk (by simpa using hsmall q hp hd hlt)
  have member (p q : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hf : p.Coprime 2)
      (hd : p ∣ 65537 ^ 16 + 1) (hop : q.Coprime 2) (hs : q ∣ 1+p)
      (hq : q.Prime) (hlt : q < 1899) (hk : q ∉ ([2,3,5,7,19,31,223,991,1783] : List ℕ)) : p ∈ S :=
    (hS p).mpr ⟨hp, hp2, low_square hn hF he hp hf hd hop hs (absent q hq hlt hk)⟩
  have member1 := member 4365089 17 prime4365089 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have member3 := member 38899171806337 23 prime38899171806337 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have member4 := member 731762088686190817 131 prime731762088686190817 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have member5 := member 7941317009635833532183463618657 607 prime7941317009635833532183463618657 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hL : ({65537, 4365089, 38899171806337, 731762088686190817, 7941317009635833532183463618657} : Finset ℕ) ⊆ S := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hmem,member1,member3,member4,member5⟩
  have hextra := (hS 58689313).mpr ⟨prime58689313, by decide, fifth hn hS hsize hX h19 hL hF he prime58689313⟩
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨hmem, member1, hextra, member3, member4, member5⟩

end

private def seeds : Finset ℕ := {65537, 4365089, 58689313, 38899171806337,
  731762088686190817, 7941317009635833532183463618657}

-- Compare abstract sets before evaluating the two finite certificates.
private theorem size_from_thickness {S T : Finset ℕ} (ht : T ⊆ S) (hcard : T.card = 6)
    (htop : (∏ p ∈ T, (1 + 5 / (p : ℚ))) ≤ 2501 / 2500)
    (hthick : 2501 / 2500 < ∏ p ∈ S, (1 + 5 / (p : ℚ))) : 7 ≤ S.card := by
  by_contra h
  have hle : S.card ≤ 6 := Nat.le_of_lt_succ (Nat.lt_of_not_ge h)
  have heq : T = S := eq_of_subset_of_card_le ht (hle.trans hcard.ge)
  subst S
  exact (not_lt_of_ge htop) hthick

private theorem seeds_card : seeds.card = 6 := by decide +kernel

private theorem seeds_thin :
    (∏ p ∈ seeds, (1 + 5 / (p : ℚ))) ≤ 2501 / 2500 := by decide +kernel

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Erdos1052C7 Erdos1052C9 Erdos1052C11 Erdos1052C16
open KernelRestriction

private def usualWeight (u : ℕ) : ℚ :=
  if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)

-- A small quotient of a shift can have no prime factors except two.
private theorem shiftPowCases {p c L e : ℕ} (hd : c ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → L ≤ r)
    (he : 2 ^ e ≤ L) (h : p + 1 < c * 2 ^ e) :
    ∃ j : Fin e, p = c * 2 ^ j.val - 1 := by
  obtain ⟨m, hm⟩ := hd
  have hm0 : m ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hm
    omega
  have hlt : m < 2 ^ e := by
    by_contra! hh
    rw [hm] at h
    exact h.not_ge (Nat.mul_le_mul_left c hh)
  have hpow : m = 2 ^ m.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd hm0
    intro r hr hrd
    by_contra hne
    have hd' : r ∣ p + 1 := by rw [hm]; exact dvd_mul_of_dvd_right hrd _
    exact hlt.not_ge ((he.trans (hmin r hr hne hd')).trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hrd))
  have hj : m.primeFactorsList.length < e := by
    by_contra! hge
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) hge
    exact hlt.not_ge (hle.trans hpow.ge)
  refine ⟨⟨_, hj⟩, ?_⟩
  change p = c * 2 ^ m.primeFactorsList.length - 1
  rw [← hpow, ← hm, Nat.add_sub_cancel]

-- The sieve modulus is 2·3·5·7·11·13·17·19·29·83·181·233.
set_option maxRecDepth 4096 in
private theorem screen_coprime {p : ℕ} (hp : p.Prime) (hbig : 233 < p) :
    Nat.Coprime p 984619518472590 := by
  have hc : Nat.Coprime p (Nat.factorial 233) :=
    hp.coprime_iff_not_dvd.mpr (fun h => hbig.not_ge (hp.dvd_factorial.mp h))
  exact Nat.Coprime.of_dvd_right (by decide +kernel : 984619518472590 ∣ Nat.factorial 233) hc

set_option maxRecDepth 4096 in
private theorem shift131071 {p : ℕ} (hp : p.Prime) (hd : 131071 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r) :
    4194271 ≤ p := by
  by_contra! hlt
  obtain ⟨j, eq⟩ := shiftPowCases (e := 5) hd hmin (by decide)
    (by norm_num; omega)
  have hbig : 233 < p := by
    have := Nat.le_of_dvd (Nat.succ_pos p) hd
    omega
  have hc := screen_coprime hp hbig
  have h : ∀ j : Fin 5, let t := 131071 * 2 ^ j.val - 1;
    Nat.Coprime t 984619518472590 → t = 0 := by decide +kernel
  rw [eq] at hc
  have hv : p = 0 := eq.trans (h j hc)
  omega

set_option maxRecDepth 4096 in
private theorem shift228223 {p : ℕ} (hp : p.Prime) (hd : 228223 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r) :
    29212543 ≤ p := by
  by_contra! hlt
  obtain ⟨j, eq⟩ := shiftPowCases (e := 7) hd hmin (by decide)
    (by norm_num; omega)
  have hbig : 233 < p := by
    have := Nat.le_of_dvd (Nat.succ_pos p) hd
    omega
  have hc := screen_coprime hp hbig
  have h : ∀ j : Fin 7, let t := 228223 * 2 ^ j.val - 1;
    Nat.Coprime t 984619518472590 → t = 0 := by decide +kernel
  rw [eq] at hc
  have hv : p = 0 := eq.trans (h j hc)
  omega

set_option maxRecDepth 4096 in
private theorem shift7927 {p : ℕ} (hp : p.Prime) (hd : 7927 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r) :
    4058623 ≤ p := by
  by_contra! hlt
  obtain ⟨j, eq⟩ := shiftPowCases (e := 9) hd hmin (by decide)
    (by norm_num; omega)
  have hbig : 233 < p := by
    have := Nat.le_of_dvd (Nat.succ_pos p) hd
    omega
  have hc := screen_coprime hp hbig
  have h : ∀ j : Fin 9, let t := 7927 * 2 ^ j.val - 1;
    Nat.Coprime t 984619518472590 → t = 0 := by decide +kernel
  rw [eq] at hc
  have hv : p = 0 := eq.trans (h j hc)
  omega

set_option maxRecDepth 4096 in
private theorem shift16381 {p : ℕ} (hp : p.Prime) (hd : 16381 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r) :
    8387071 ≤ p := by
  by_contra! hlt
  obtain ⟨j, eq⟩ := shiftPowCases (e := 9) hd hmin (by decide)
    (by norm_num; omega)
  have hbig : 233 < p := by
    have := Nat.le_of_dvd (Nat.succ_pos p) hd
    omega
  have hc := screen_coprime hp hbig
  have h : ∀ j : Fin 9, let t := 16381 * 2 ^ j.val - 1;
    Nat.Coprime t 984619518472590 → t = 0 := by decide +kernel
  rw [eq] at hc
  have hv : p = 0 := eq.trans (h j hc)
  omega

set_option maxRecDepth 4096 in
private theorem shift1783 {p : ℕ} (hp : p.Prime) (hd : 1783 ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 1783 ≤ r) :
    p = 228223 ∨ 456447 ≤ p := by
  by_cases excl : p = 228223
  · exact .inl excl
  right
  by_contra! hlt
  obtain ⟨j, eq⟩ := shiftPowCases (e := 8) hd hmin (by decide)
    (by norm_num; omega)
  have hbig : 233 < p := by
    have := Nat.le_of_dvd (Nat.succ_pos p) hd
    omega
  have hc := screen_coprime hp hbig
  have h : ∀ j : Fin 8, let t := 1783 * 2 ^ j.val - 1;
    Nat.Coprime t 984619518472590 → t = 228223 := by decide +kernel
  rw [eq] at hc
  have hv : p = 228223 := eq.trans (h j hc)
  omega


set_option maxHeartbeats 600000 in
private theorem kernel_floor7 {S : Finset ℕ} (hcard : 7 ≤ S.card)
    (hadm : ∀ p ∈ S, S.card + 3 ≤ p)
    (hprod : ∏ p ∈ S, (((p : ℚ) + 1) / (p - 2 - S.card)) ≤ 2101 / 2097)
    (hF : 65537 ∈ S) (h463 : 4365089 ∈ S) {p : ℕ} (hp : p ∈ S) : 5716 ≤ p := by
  by_contra! hlt
  have hpF : p ≠ 65537 := by omega
  have hp463 : p ≠ 4365089 := by omega
  let f (z : ℕ) : ℚ := ((z : ℚ) + 1) / (z - 2 - S.card)
  have hcardq : (7 : ℚ) ≤ S.card := by exact_mod_cast hcard
  have hpos (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - S.card := by
    have hle : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hadm z hz
    linarith
  have hone (z : ℕ) (hz : z ∈ S) : 1 ≤ f z := by
    dsimp [f]
    rw [one_le_div (hpos z hz)]
    linarith
  have sub : ({p, 65537, 4365089} : Finset ℕ) ⊆ S :=
    insert_subset hp (insert_subset hF (singleton_subset_iff.mpr h463))
  have hh := (prod_le_prod_of_subset_of_one_le (f := f) sub
    (fun z hz => zero_le_one.trans (hone z (sub hz))) (fun z hz _ => hone z hz)).trans hprod
  rw [prod_insert (by simpa only [mem_insert, mem_singleton, not_or] using And.intro hpF hp463),
    prod_insert (by decide : (65537 : ℕ) ∉ ({4365089} : Finset ℕ)), prod_singleton] at hh
  have hpq : (p : ℚ) ≤ 5715 := by exact_mod_cast (show p ≤ 5715 by omega)
  have hb : (5716 : ℚ) / 5706 ≤ f p := by
    dsimp [f]
    rw [le_div_iff₀ (hpos p hp)]
    linarith
  have hbF : (65538 : ℚ) / 65528 ≤ f 65537 := by
    dsimp [f]
    have hden : 0 < (65537 : ℚ) - 2 - S.card := by
      simpa only [Nat.cast_ofNat] using hpos 65537 hF
    rw [le_div_iff₀ hden]
    norm_num
    linarith
  have hb463 : (4365090 : ℚ) / 4365080 ≤ f 4365089 := by
    dsimp [f]
    have hden : 0 < (4365089 : ℚ) - 2 - S.card := by
      simpa only [Nat.cast_ofNat] using hpos 4365089 h463
    rw [le_div_iff₀ hden]
    norm_num
    linarith
  have ht := mul_le_mul hb (mul_le_mul hbF hb463 (by positivity)
    (zero_le_one.trans (hone 65537 hF))) (by positivity)
    (zero_le_one.trans (hone p hp))
  have bad := ht.trans hh
  norm_num at bad

set_option maxHeartbeats 600000 in
private theorem kernel_floor8 {S : Finset ℕ} (hcard : 8 ≤ S.card)
    (hadm : ∀ p ∈ S, S.card + 3 ≤ p)
    (hprod : ∏ p ∈ S, (((p : ℚ) + 1) / (p - 2 - S.card)) ≤ 2101 / 2097)
    (hF : 65537 ∈ S) (h463 : 4365089 ∈ S) {p : ℕ} (hp : p ∈ S) : 6344 ≤ p := by
  by_contra! hlt
  have hpF : p ≠ 65537 := by omega
  have hp463 : p ≠ 4365089 := by omega
  let f (z : ℕ) : ℚ := ((z : ℚ) + 1) / (z - 2 - S.card)
  have hcardq : (8 : ℚ) ≤ S.card := by exact_mod_cast hcard
  have hpos (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - S.card := by
    have hle : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hadm z hz
    linarith
  have hone (z : ℕ) (hz : z ∈ S) : 1 ≤ f z := by
    dsimp [f]
    rw [one_le_div (hpos z hz)]
    linarith
  have sub : ({p, 65537, 4365089} : Finset ℕ) ⊆ S :=
    insert_subset hp (insert_subset hF (singleton_subset_iff.mpr h463))
  have hh := (prod_le_prod_of_subset_of_one_le (f := f) sub
    (fun z hz => zero_le_one.trans (hone z (sub hz))) (fun z hz _ => hone z hz)).trans hprod
  rw [prod_insert (by simpa only [mem_insert, mem_singleton, not_or] using And.intro hpF hp463),
    prod_insert (by decide : (65537 : ℕ) ∉ ({4365089} : Finset ℕ)), prod_singleton] at hh
  have hpq : (p : ℚ) ≤ 6343 := by exact_mod_cast (show p ≤ 6343 by omega)
  have hb : (6344 : ℚ) / 6333 ≤ f p := by
    dsimp [f]
    rw [le_div_iff₀ (hpos p hp)]
    linarith
  have hbF : (65538 : ℚ) / 65527 ≤ f 65537 := by
    dsimp [f]
    have hden : 0 < (65537 : ℚ) - 2 - S.card := by
      simpa only [Nat.cast_ofNat] using hpos 65537 hF
    rw [le_div_iff₀ hden]
    norm_num
    linarith
  have hb463 : (4365090 : ℚ) / 4365079 ≤ f 4365089 := by
    dsimp [f]
    have hden : 0 < (4365089 : ℚ) - 2 - S.card := by
      simpa only [Nat.cast_ofNat] using hpos 4365089 h463
    rw [le_div_iff₀ hden]
    norm_num
    linarith
  have ht := mul_le_mul hb (mul_le_mul hbF hb463 (by positivity)
    (zero_le_one.trans (hone 65537 hF))) (by positivity)
    (zero_le_one.trans (hone p hp))
  have bad := ht.trans hh
  norm_num at bad

-- 2 · 5 · 7 · 11 · 13 · 17 · 19 · 23 · 29 · 31 · 37 · 47 · 53 · 61 · 73 · 83 · 193 · 263 · 2017
private abbrev pass63 (p : ℕ) : Prop := Nat.Coprime p 233157463694110264486778891290

set_option maxRecDepth 4096 in
private theorem pass63_prime {p : ℕ} (hp : p.Prime) (hl : 5000 < p) : pass63 p := by
  have hs : Nat.Coprime p (Nat.factorial 263) :=
    hp.coprime_iff_not_dvd.mpr (fun h => (by omega : ¬ p ≤ 263) (hp.dvd_factorial.mp h))
  have ha : Nat.Coprime p 115596164449236620965185370 :=
    Nat.Coprime.of_dvd_right
      (by decide +kernel : 115596164449236620965185370 ∣ Nat.factorial 263) hs
  have hb : Nat.Coprime p 2017 :=
    hp.coprime_iff_not_dvd.mpr (fun h => (by omega : ¬ p ≤ 2017) (Nat.le_of_dvd (by decide) h))
  exact ha.mul_right hb

-- Upper bounds for the remaining path, in units of 1 / (1024 * (c - 1)).
private def cost63 : ℕ → ℕ → ℕ
  | 0, _ => 2048
  | n + 1, c =>
    if pass63 (2 * c - 1) then 1024 + (cost63 n (2 * c - 1) + 1) / 2
    else if pass63 (8 * c - 1) then 1280
    else if pass63 (32 * c - 1) then 1088
    else 1040

private def cap63 (c : ℕ) : ℚ :=
  1 + (cost63 4 c : ℚ) / (1024 * ((c : ℚ) - 1))

private theorem cost63_range (n c : ℕ) :
    1024 ≤ cost63 n c ∧ cost63 n c ≤ 2048 := by
  induction n generalizing c with
  | zero => rw [cost63]; decide
  | succ n ih =>
    have h := ih (2 * c - 1)
    rw [cost63]
    split_ifs <;> omega

private theorem cost63_mono (n c : ℕ) : cost63 (n + 1) c ≤ cost63 n c := by
  induction n generalizing c with
  | zero => exact (cost63_range 1 c).2
  | succ n ih =>
    have h := ih (2 * c - 1)
    conv_lhs => rw [cost63]
    conv_rhs => rw [cost63]
    split_ifs <;> omega

private theorem cap63_bounds {c : ℕ} (h : 2 ≤ c) :
    1 + 1 / (c : ℚ) ≤ cap63 c ∧ cap63 c ≤ ((c : ℚ) + 1) / (c - 1) := by
  have hc : (2 : ℚ) ≤ c := by exact_mod_cast h
  have hc0 : (0 : ℚ) < c := by linarith
  have hc1 : 0 < (c : ℚ) - 1 := by linarith
  have hl : (1024 : ℚ) ≤ cost63 4 c := by exact_mod_cast (cost63_range 4 c).1
  have hu : (cost63 4 c : ℚ) ≤ 2048 := by exact_mod_cast (cost63_range 4 c).2
  unfold cap63
  constructor
  · refine add_le_add le_rfl ?_
    apply (div_le_div_iff₀ hc0 (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right hl hc0.le]
  · field_simp
    linarith only [hu]

-- Among shifts smaller than 128c, only three quotients need to be checked.
-- For each even exponent, the candidate prime is a multiple of three.
private theorem cap63_shifts {p c : ℕ} (hp : p.Prime) (hc : 10000 ≤ c)
    (h3 : c % 3 = 1) (hd : c ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r) :
    p = 2 * c - 1 ∨ p = 8 * c - 1 ∨ p = 32 * c - 1 ∨ 128 * c ≤ p + 1 := by
  by_cases h : 128 * c ≤ p + 1
  · exact .inr (.inr (.inr h))
  have hne : p % 3 ≠ 0 := by
    intro hz
    have hp3 := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz)
    have hpc := Nat.le_of_dvd (Nat.succ_pos p) hd
    omega
  obtain ⟨j, hj⟩ := shiftPowCases (e := 7) hd hmin (by decide) (by norm_num; omega)
  fin_cases j <;> norm_num at hj <;> omega

private theorem cost63_step {p c : ℕ} (hp : p.Prime) (hc : 10000 ≤ c)
    (h3 : c % 3 = 1) (hd : c ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r) :
    cost63 4 p * (c - 1) ≤ (cost63 4 c - 1024) * (p - 1) := by
  have bound (k : ℕ) (hk : 2 ≤ k) (h : k * c ≤ p + 1)
      (ha : cost63 4 p ≤ (cost63 4 c - 1024) * k) :
      cost63 4 p * (c - 1) ≤ (cost63 4 c - 1024) * (p - 1) := by
    have h' : k * (c - 1) ≤ p - 1 := by rw [Nat.mul_sub, Nat.mul_one]; omega
    calc
      _ ≤ (cost63 4 c - 1024) * k * (c - 1) := Nat.mul_le_mul_right _ ha
      _ = (cost63 4 c - 1024) * (k * (c - 1)) := Nat.mul_assoc _ _ _
      _ ≤ _ := Nat.mul_le_mul_left _ h'
  have hpc := Nat.le_of_dvd (Nat.succ_pos p) hd
  have hpass := pass63_prime hp (by omega)
  have hup := (cost63_range 4 p).2
  have hlo := (cost63_range 3 (2 * c - 1)).1
  have he : cost63 4 c =
      if pass63 (2 * c - 1) then 1024 + (cost63 3 (2 * c - 1) + 1) / 2
      else if pass63 (8 * c - 1) then 1280
      else if pass63 (32 * c - 1) then 1088
      else 1040 := by rw [cost63]
  rcases cap63_shifts hp hc h3 hd hmin with h | h | h | h
  · refine bound 2 (by decide) (by omega) ?_
    rw [h] at hpass
    rw [if_pos hpass] at he
    have hm : cost63 4 p ≤ cost63 3 (2 * c - 1) := by
      rw [← h]
      exact cost63_mono 3 p
    omega
  · refine bound 8 (by decide) (by omega) ?_
    rw [h] at hpass
    rw [if_pos hpass] at he
    split_ifs at he <;> omega
  · refine bound 32 (by decide) (by omega) ?_
    rw [h] at hpass
    rw [if_pos hpass] at he
    split_ifs at he <;> omega
  · refine bound 128 (by decide) h ?_
    split_ifs at he <;> omega

private theorem cap63_step {p c : ℕ} (hp : p.Prime) (hc : 10000 ≤ c)
    (h3 : c % 3 = 1) (hd : c ∣ p + 1)
    (hmin : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r) :
    (1 + 1 / (c : ℚ)) * cap63 p ≤ cap63 c := by
  have hcQ : (10000 : ℚ) ≤ c := by exact_mod_cast hc
  have hpQ : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  have hc0 : (0 : ℚ) < c := by linarith
  have hc1 : 0 < (c : ℚ) - 1 := by linarith
  have hp1 : 0 < (p : ℚ) - 1 := by linarith
  have hu : (cost63 4 c : ℚ) ≤ 2048 := by exact_mod_cast (cost63_range 4 c).2
  have hh : ((cost63 4 p * (c - 1) : ℕ) : ℚ) ≤
      (((cost63 4 c - 1024) * (p - 1) : ℕ) : ℚ) := by
    exact_mod_cast cost63_step hp hc h3 hd hmin
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show 1 ≤ c by omega),
    Nat.cast_sub (cost63_range 4 c).1, Nat.cast_sub (show 1 ≤ p by have := hp.two_le; omega)] at hh
  norm_num only [Nat.cast_one, Nat.cast_ofNat] at hh
  have hrat : (cost63 4 p : ℚ) / (1024 * ((p : ℚ) - 1)) ≤
      ((cost63 4 c : ℚ) - 1024) / (1024 * ((c : ℚ) - 1)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [hh]
  unfold cap63
  calc
    _ ≤ (1 + 1 / (c : ℚ)) *
        (1 + ((cost63 4 c : ℚ) - 1024) / (1024 * ((c : ℚ) - 1))) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hrat) (by positivity)
    _ ≤ _ := by
      field_simp
      linarith only [hu]

private def add63 (u k : ℕ) : ℕ :=
  if pass63 (2^k*u-1) then cost63 4 (2^k*u-1) * (512 / 2^k) else 0

private def cert63 (u : ℕ) : ℕ :=
  add63 u 1 + add63 u 3 + add63 u 5 + add63 u 7 + add63 u 9

-- The indices cover the residue class 1 modulo 3 from 5716 through 35281.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem cert63_screen : ∀ i : Fin 77, ∀ j : Fin 8, ∀ k : Fin 16,
    let t := 5716 + 3 * (128 * i.val + 16 * j.val + k.val);
    pass63 t → cert63 t ≤ 598000 ∧ (t < 6300 → cert63 t ≤ 539000) := by
  decide +kernel

private theorem cert63_le {u : ℕ} (hp : pass63 u) (h3 : u%3=1) (hl : 5716 ≤ u)
    (hh : u ≤ 35000) : cert63 u ≤ 598000 ∧ (u < 6300 → cert63 u ≤ 539000) := by
  let v := (u - 5716) / 3
  have hv : v < 77 * 128 := by dsimp [v]; omega
  have hu : 5716 + 3 * v = u := by dsimp [v]; omega
  let i : Fin 77 := ⟨v / 128, by omega⟩
  let j : Fin 8 := ⟨v % 128 / 16, by omega⟩
  let k : Fin 16 := ⟨v % 128 % 16, by omega⟩
  have he : 128 * i.val + 16 * j.val + k.val = v := by dsimp [i, j, k]; omega
  have hs := cert63_screen i j k
  dsimp only at hs
  rw [he, hu] at hs
  exact hs hp

private theorem cap63_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ cap63 p :=
  le_trans (by positivity) (cap63_bounds hp.two_le).1

private def leafWeight (u : ℕ) : ℚ :=
  if u = 65537 then min ((267:ℚ)/1000/65537) (usualWeight u)
  else if u.Prime ∧ 5716 ≤ u ∧ u ≤ 35000 then
    min ((115:ℚ)/100/u) (min (184/1000000) (usualWeight u))
  else usualWeight u

private theorem usual_nonneg {u : ℕ} (hu : 3 ≤ u) : 0 ≤ usualWeight u := by
  have huq : (3 : ℚ) ≤ u := by exact_mod_cast hu
  unfold usualWeight
  split <;> exact div_nonneg (by norm_num) (by linarith)

private theorem weight_nonneg {u : ℕ} (hu : 3 ≤ u) : 0 ≤ leafWeight u := by
  have h := usual_nonneg hu
  unfold leafWeight
  split_ifs <;> first | exact h | positivity

private theorem weight_le (u : ℕ) : leafWeight u ≤ usualWeight u := by
  unfold leafWeight
  split_ifs
  · exact min_le_right _ _
  · exact le_trans (min_le_right _ _) (min_le_right _ _)
  · exact le_rfl

private theorem weight_special : leafWeight 65537 ≤ (267:ℚ)/1000/65537 := by
  rw [leafWeight, if_pos rfl]
  exact min_le_left _ _

private theorem weight_small {u : ℕ} (hp : u.Prime) (hl : 5716 ≤ u) (hh : u ≤ 35000) :
    leafWeight u ≤ (115:ℚ)/100/u := by
  rw [leafWeight, if_neg (show u ≠ 65537 by omega), if_pos ⟨hp,hl,hh⟩]
  exact min_le_left _ _

private theorem weight_single {u : ℕ} (hp : u.Prime) (hl : 5716 ≤ u) :
    leafWeight u ≤ (184:ℚ)/1000000 := by
  by_cases h : u ≤ 35000
  · rw [leafWeight, if_neg (show u ≠ 65537 by omega), if_pos ⟨hp,hl,h⟩]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hu : (35000 : ℚ) ≤ u := by exact_mod_cast (le_of_not_ge h)
  apply (weight_le u).trans
  unfold usualWeight
  split <;> rw [div_le_iff₀ (by linarith)] <;> linarith

private theorem special_tail {u : ℕ} (d t : ℕ) (ht : 3 ≤ t) (hz : t ≤ 2^d*u)
    (hm : (2^d*u)%3=1) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, (q+1)%3=2 ∧ ∃ k : ℕ, d<k ∧ q+1=2^k*u) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / (q - 1)) ≤ 1 + 4 / (3 * (t : ℚ) - 4) := by
  have hh := fiber3 (u := 2^d*u) (ht.trans hz) (by omega) Q (by
    intro q hq
    obtain ⟨h3, k, hk, he⟩ := hQ q hq
    refine ⟨h3, k-d, by omega, ?_⟩
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk.le, he])
  rw [if_pos hm] at hh
  refine hh.trans (add_le_add_right (div_le_div_of_nonneg_left (by norm_num) ?_ ?_) _)
  · have h : (3 : ℚ) ≤ t := by exact_mod_cast ht
    linarith
  · have h : (t : ℚ) ≤ ((2^d*u : ℕ) : ℚ) := by exact_mod_cast hz
    linarith

-- For u = 65537, shifts through k = 7 leave only the term at k = 2.
set_option maxHeartbeats 1000000 in
private theorem fermat_fiber {u : ℕ} (he : u = 65537) (Q : Finset ℕ)
    (pr : ∀ q ∈ Q, q.Prime)
    (hQ : ∀ q ∈ Q, (q+1)%3=2 ∧ ∃ k : ℕ, 1≤k ∧ q+1=2^k*u) :
    ∏ q ∈ Q, cap63 q ≤ 1 + (267 : ℚ) / 1000 / 65537 := by
  subst u
  have ht := special_tail (u := 65537) 7 (128*65537) (by decide) (by decide) (by decide)
    (Q.erase 262147) (by
      intro q hq
      obtain ⟨hne, hqQ⟩ := mem_erase.mp hq
      have hpr := pr q hqQ
      obtain ⟨h3, k, hk, heq⟩ := hQ q hqQ
      refine ⟨h3, k, ?_, heq⟩
      by_contra! hle
      interval_cases k <;> norm_num at heq <;> try omega
      all_goals
        obtain rfl : q = _ := Nat.eq_sub_of_add_eq heq
        norm_num at hpr)
  have htail : ∏ q ∈ Q.erase 262147, cap63 q ≤
      1 + 4 / (3 * ((128 * 65537 : ℕ) : ℚ) - 4) := by
    refine le_trans ?_ ht
    exact Finset.prod_le_prod
      (fun q hq => cap63_nonneg (pr q (mem_erase.mp hq).2))
      (fun q hq => (cap63_bounds (pr q (mem_erase.mp hq).2).two_le).2)
  by_cases ha : 262147 ∈ Q
  · have hcost : cost63 4 262147 = 1040 := by decide +kernel
    have hc : cap63 262147 = 1 + (1040 : ℚ) / (1024 * (262147 - 1)) := by
      simp only [cap63, hcost, Nat.cast_ofNat]
    rw [← mul_prod_erase _ _ ha, hc]
    exact (mul_le_mul_of_nonneg_left htail (by norm_num)).trans (by norm_num)
  · rw [erase_eq_of_notMem ha] at htail
    exact htail.trans (by norm_num)

-- Adapted from KernelRestriction.obstruct_out by @drdedge.  The stronger bound
-- for parents of 131071 permits the seven-prime smooth sum in this branch.
set_option maxHeartbeats 2400000 in
private theorem obstruct_out63 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (rate : ℚ) (rate_lt : rate < 1) (cap : rate ≤ (if 8191 ∈ P then 245 else 424)/1000000) (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ rate)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 20 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h607 : 607 ∉ P) (h7927 : 7927 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have hA : ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact m3
    · exact m5
    · exact m7
    · exact m19
    · exact m31
    · exact h223
    · exact h991
    · exact h1783
  have gap : ∀ q ∈ P, q ≠ 3 → q ≠ 5 → q ≠ 7 → q ≠ 19 → q ≠ 31 → q ≠ 223 → 920 ≤ q := by
    intro q hq e3 e5 e7 e19 e31 e223
    by_cases e991 : q = 991
    · omega
    by_cases e1783 : q = 1783
    · omega
    have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
    rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
    have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), (p + 1) = 48711975567360 := by decide
    have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ), p = 24368817447555 := by decide
    rw [e1, e2] at h
    omega
  -- an odd prime factor r of p + 1 (p ∈ P): either r ∈ N (so r ≥ 2100) or r ∈ P
  have fac : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 →
      2100 ≤ r ∨ (r ∉ N ∧ (r = 3 ∨ r = 5 ∨ r = 7 ∨ r = 19 ∨ r = 31 ∨ r = 223 ∨ 920 ≤ r)) := by
    intro p hp r hr hr2 hrd
    by_cases hrN : r ∈ N
    · exact Or.inl (hNb r hrN)
    · right
      refine ⟨hrN, ?_⟩
      have hrP := S1 r hr hr2 hrN p hp hrd
      by_cases e3 : r = 3
      · exact Or.inl e3
      by_cases e5 : r = 5
      · exact Or.inr (Or.inl e5)
      by_cases e7 : r = 7
      · exact Or.inr (Or.inr (Or.inl e7))
      by_cases e19 : r = 19
      · exact Or.inr (Or.inr (Or.inr (Or.inl e19)))
      by_cases e31 : r = 31
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e31))))
      by_cases e223 : r = 223
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl e223)))))
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (gap r hrP e3 e5 e7 e19 e31 e223))))))
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (34960 / 34958))) else
      if p = 5 then 6 / 5 * (20 / 19 * (34960 / 34958)) else
      if p = 19 then 20 / 19 * (34960 / 34958) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228222)) else
      if p = 1783 then 1784 / 1783 * (228224 / 228222) else
      if p = 31 then 32 / 31 * (992 / 991 * (126848 / 126846)) else
      if p = 991 then 992 / 991 * (126848 / 126846) else
      if p = 8191 then (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) else
      if p = 16381 then 16382 / 16381 * (1048384 / 1048382) else
      if p = 131071 then 131072 / 131071 * (4194272 / 4194270) else
      if p = 127 then 1 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (34960 / 34958))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (34960 / 34958)) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (34960 / 34958) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228222))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228222)) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228222) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (126848 / 126846)) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (126848 / 126846) := by rw [hβ]; norm_num
  have b8191 : β 8191 = (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (1048384 / 1048382)) else 1) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (1048384 / 1048382) := by rw [hβ]; norm_num
  have b131071 : β 131071 = 131072 / 131071 * (4194272 / 4194270) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 8191 → c ≠ 16381 → c ≠ 131071 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e131071 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e8191, if_neg e16381, if_neg e131071, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191,if_pos hp]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e131071 : p = 131071
    · subst e131071; rw [b131071]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e131071 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  refine master_refined hP hN hK hKr hNb rate rate_lt hD E hm T3 β hB ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge : 34959 ≤ p := T19a (hP p hp).1 hd
        (S4b 19 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => by
          rcases fac p hp r hr hr2 hrd with h | ⟨hrN, h⟩
          · omega
          · have h19r := hmin r hr hr2 hrN hrd
            rcases h with h | h | h | h | h | h | h
            · omega
            · omega
            · omega
            · exact Or.inl h
            · exfalso
              subst h
              have e991 : p = 991 := T31 p hp hrd
              subst e991
              norm_num at hd
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr h))
        (by
          by_contra hlt
          rcases hs p hp (by omega) with rfl | rfl | rfl | rfl | rfl <;> norm_num at hd)
        (fun h => h607 (h ▸ hp))
      rw [b19]
      exact step_ge (t := 34959) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      have hge : 228223 ≤ p := T1783w (hP p hp).1 hd
        (S4b 1783 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
      rw [b1783]
      exact step_ge (t := 228223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      have hge : 126847 ≤ p := T991c (hP p hp).1 hd
        (S4b 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp)
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd)
        (fun h => h7927 (h ▸ hp))
      rw [b991]
      exact step_ge (t := 126847) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rw [if_pos hc] at b8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191, bd 262111 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
        norm_num
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 1048383 ≤ p := T16381z (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 1048383) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e131071 : c = 131071
    · subst e131071
      have hge := shift131071 (hP p hp).1 hd (hmin2100 p hp 131071 (by norm_num) hmin)
      rw [b131071]
      exact step_ge (t := 4194271) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    exact absurd (bd c e3 e5 e19 e7 e223 e1783 e31 e991 e8191 e16381 e131071 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b8191]; split_ifs <;> norm_num
  · rw [hβ]; norm_num
  · rw [hβ]; norm_num
  · have m19' : β 524287 = 524288/524286 := by rw [hβ]; norm_num
    rw [b3,b7,b31,b127,b8191,b131071,m19']
    have den : 0 < 1-rate := by linarith
    rw [show (1+1/((2097:ℚ)*2100))*(1/(1-rate)) = (1+1/(2097*2100))/(1-rate) by ring,←mul_div_assoc,div_lt_iff₀ den]
    by_cases seen : 8191 ∈ P <;> norm_num [seen] at cap ⊢ <;> linarith

set_option maxHeartbeats 1200000 in
private theorem absent63 {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p)
    (hprod : ∏ p ∈ S, (((p : ℚ) + 1) / (p - 2 - S.card)) ≤ 2101 / 2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) (ha : 48 ≤ padicValNat 2 n)
    (habs : ¬(7927 ∣ n ∧ ¬7927 ^ 2 ∣ n)) (hsize : 7 ≤ S.card)
    (hF : 65537 ∈ S) : False := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans ha)
  have hNS : ∀ p ∈ S, p.Prime ∧ 128 ≤ p ∧ S.card + 3 ≤ p := fun p hp =>
    ⟨((hS p).mp hp).1, hadm p hp⟩
  have hmin : ∀ p ∈ S, p.Prime ∧ 2622 ≤ p := by
    intro p hp
    refine ⟨(hNS p hp).1, ?_⟩
    have hf := kernel_min_card hNS hprod p hp
    clear * - hf hsize
    omega
  let c : ℚ := 4 / 3 * (7866 / 7862)
  have hc : 0 ≤ c := by norm_num [c]
  have heuler : (∏ p ∈ S, (p : ℚ) / (p - 1)) - 1 ≤ 4 / (2097 * 10) := by
    apply (euler_bound (fun p hp => (hNS p hp).2.2) hprod).trans
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    have hq : (7 : ℚ) ≤ S.card := by exact_mod_cast hsize
    linarith
  have hnum : c * (4 / (2097 * 10)) - (c / 65537 - 2 / (3 * 65537 - 2)) ≤
      245 / 1000000 := by decide +kernel
  have hB : ({65537} : Finset ℕ) ⊆ S := singleton_subset_iff.mpr hF
  have hD (U : Finset ℕ)
      (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) :
      (∑ u ∈ U, if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
        245 / 1000000 := by
    have hs := KernelRestriction.discounted_sum hmin hB (by decide) U hU
    have hb : (∑ u ∈ U, if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤
        c * ((∏ p ∈ S, (p : ℚ) / (p - 1)) - 1) - (c / 65537 - 2 / (3 * 65537 - 2)) := by
      simpa only [sum_singleton, Nat.cast_ofNat, c] using hs
    exact hb.trans ((sub_le_sub_right (mul_le_mul_of_nonneg_left heuler hc) _).trans hnum)
  have hNb : ∀ p ∈ S, 2100 ≤ p := adm_ge_2100 hNS hprod
  have hY := adm_hY hNS hprod
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100) :=
    hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have mem (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hqn : q ∣ n) (hlt : q < 2100) :
      q ∈ P := (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have m3 := mem 3 (by decide) (by decide) h3 (by decide)
  have m5 := mem 5 (by decide) (by decide) h5 (by decide)
  have m7 := mem 7 (by decide) (by decide) h7 (by decide)
  have m19 := mem 19 (by decide) (by decide) h19 (by decide)
  have m31 := mem 31 (by decide) (by decide) h31 (by decide)
  have m223 := mem 223 (by norm_num) (by decide) h223 (by decide)
  have m991 := mem 991 (by norm_num) (by decide) h991 (by decide)
  have m1783 := mem 1783 (by norm_num) (by decide) h1783 (by decide)
  have m7927 : 7927 ∉ P := by
    intro hp
    obtain ⟨hpr, hodd, hd, hnp⟩ := (hmem 7927).mp hp
    exact habs ⟨hd, fun hs => hnp ((hS 7927).mpr ⟨hpr, hodd, hs⟩)⟩
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)
  have raw (q : ℕ) (hq : q ∈ P) (hlt : q < 1899) :
      q ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) := by
    obtain ⟨hp, hne, hd, _⟩ := (hmem q).mp hq
    simpa only [mem_insert, mem_singleton, hne, false_or] using hsmall q hp hd hlt
  exact obstruct_out63 (m := padicValNat 2 n) (K := K) (K' := K') (N := S) (P := P)
    hP hNS hK hKr hKK1 hNb (245 / 1000000) (by norm_num) (by split <;> norm_num) hD E
    ((by decide : 20 ≤ 48).trans ha) T3 T5
    (fun q hq hlt => by
      have hh := raw q hq (hlt.trans (by decide : 152 < 1899))
      simp only [mem_insert, mem_singleton] at hh
      clear * - hlt hh
      omega) m3 m5 m7 m19 m31 m223 m991 m1783
    (fun h607 => by have hh := raw 607 h607 (by decide); norm_num at hh) m7927

-- Separate the prime terms of the Euler sum. The nonprime terms together
-- cost at most the square of the Euler excess.
private theorem smooth_product (S : Finset ℕ) (h : ∀ p ∈ S, 2 ≤ p) :
    (1 - ∑ p ∈ S, 1 / (p : ℚ)) * (∏ p ∈ S, (p : ℚ) / (p - 1)) ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p T hp ih =>
    have ht : ∀ r ∈ T, 2 ≤ r := fun r hr => h r (mem_insert_of_mem hr)
    have hq : (2 : ℚ) ≤ p := by exact_mod_cast h p (mem_insert_self _ _)
    have hprod : 0 ≤ ∏ r ∈ T, (r : ℚ) / (r - 1) := by
      apply prod_nonneg
      intro r hr
      have hrq : (2 : ℚ) ≤ r := by exact_mod_cast ht r hr
      exact div_nonneg (by linarith) (by linarith)
    have hsum : 0 ≤ ∑ r ∈ T, 1 / (r : ℚ) := sum_nonneg fun _ _ => by positivity
    rw [sum_insert hp, prod_insert hp, ← mul_assoc]
    refine le_trans ?_ (ih ht)
    refine mul_le_mul_of_nonneg_right ?_ hprod
    rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
    have cancel : 1 / (p : ℚ) * p = 1 := div_mul_cancel₀ _ (by linarith)
    linarith only [cancel, hsum]

private theorem smooth_fee {u : ℕ} (hu : 5716 ≤ u) :
    leafWeight u ≤ 13341 / 10000 * (1 / (u : ℚ)) := by
  apply (weight_le u).trans
  apply (xw_le (c := 2622) (by decide) ((by decide : 2622 ≤ 5716).trans hu)).trans
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

-- The discount at 65537 is crucial even though the other five fixed
-- prime contributions are already small.
private theorem smooth_fixed (hfloor : ∀ p ∈ seeds, 5716 ≤ p) :
    ∑ p ∈ seeds, leafWeight p ≤ 441 / 100000000 := by
  let fee := fun p : ℕ => if p = 65537 then (267 : ℚ) / 1000 / 65537
    else 13341 / 10000 * (1 / (p : ℚ))
  have h : ∑ p ∈ seeds, leafWeight p ≤ ∑ p ∈ seeds, fee p := by
    apply sum_le_sum
    intro p hp
    dsimp only [fee]
    split_ifs with he
    · subst p
      exact weight_special
    exact smooth_fee (hfloor p hp)
  exact h.trans (by unfold fee; decide +kernel)

private theorem smooth_fixed_recip :
    (155 : ℚ) / 10000000 ≤ ∑ p ∈ seeds, 1 / (p : ℚ) := by decide +kernel

-- In a set of at most three extra primes, either all are large, or at
-- most card-1 of them need the weaker coefficient above 35000.
private theorem smooth_extra (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime ∧ 5716 ≤ p) :
    (∑ p ∈ T, leafWeight p) ≤ (T.card : ℚ) * (13341 / 10000 / 35000) ∨
    (∑ p ∈ T, leafWeight p) ≤
      115 / 100 * (∑ p ∈ T, 1 / (p : ℚ)) + ((T.card : ℚ) - 1) * (526 / 100000000) := by
  let L := T.filter (fun p => 35000 < p)
  have sub : L ⊆ T := filter_subset _ _
  by_cases h : L = T
  · left
    have fee (p : ℕ) (hp : p ∈ T) : leafWeight p ≤ 13341 / 10000 / 35000 := by
      have hl : 35000 < p := (mem_filter.mp (show p ∈ L by rw [h]; exact hp)).2
      have hq : (35000 : ℚ) ≤ p := by exact_mod_cast hl.le
      apply (smooth_fee (hT p hp).2).trans
      rw [← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq
    simpa only [sum_const, nsmul_eq_mul] using sum_le_sum fee
  right
  have hlt : L.card < T.card := lt_of_not_ge (fun he => h (eq_of_subset_of_card_le sub he))
  have hc : (L.card : ℚ) + 1 ≤ T.card := by exact_mod_cast (Nat.succ_le_of_lt hlt)
  have fee (p : ℕ) (hp : p ∈ T) : leafWeight p ≤
      115 / 100 * (1 / (p : ℚ)) + (if 35000 < p then 526 / 100000000 else 0) := by
    obtain ⟨prime, lo⟩ := hT p hp
    split_ifs with hi
    · have hq : (35000 : ℚ) ≤ p := by exact_mod_cast hi.le
      have hr := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 35000) hq
      linarith only [smooth_fee lo, hr]
    rw [add_zero, ← mul_div_assoc, mul_one]
    exact weight_small prime lo (le_of_not_gt hi)
  have total := sum_le_sum fee
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul] at total
  change (∑ p ∈ T, leafWeight p) ≤ 115 / 100 * (∑ p ∈ T, 1 / (p : ℚ)) +
    (L.card : ℚ) * (526 / 100000000) at total
  linarith only [total, hc]

-- Include all of S before using the Euler estimate. This works for an
-- arbitrary finite set of S-smooth integers, as in @drdedge's discounted_sum.
set_option maxHeartbeats 900000 in
private theorem smooth_split {S : Finset ℕ}
    (hNS : ∀ p ∈ S, p.Prime ∧ 128 ≤ p ∧ S.card + 3 ≤ p)
    (hfloor : ∀ p ∈ S, 5716 ≤ p)
    (hsmall : (∏ p ∈ S, (p : ℚ) / (p - 1)) - 1 ≤ 191 / 1000000)
    (U : Finset ℕ)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ S) :
    (∑ p ∈ S, 1 / (p : ℚ)) ≤ (∏ p ∈ S, (p : ℚ) / (p - 1)) - 1 ∧
    (∑ u ∈ U, leafWeight u) ≤ (∑ p ∈ S, leafWeight p) + 5 / 100000000 := by
  let V := U ∪ S
  let r := fun p : ℕ => 1 / (p : ℚ)
  let E := (∏ p ∈ S, (p : ℚ) / (p - 1)) - 1
  let R := ∑ p ∈ S, r p
  have sm (u : ℕ) (hu : u ∈ V) :
      u ≠ 0 ∧ u ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ S := by
    rcases mem_union.mp hu with h | h
    · exact hU _ h
    have pr := (hNS u h).1
    exact ⟨pr.ne_zero, pr.ne_one, fun p hp hd =>
      (Nat.prime_dvd_prime_iff_eq hp pr).mp hd ▸ h⟩
  have floor (u : ℕ) (hu : u ∈ V) : 5716 ≤ u := by
    obtain ⟨hn, ho, all⟩ := sm u hu
    exact (hfloor u.minFac (all _ (Nat.minFac_prime ho) (Nat.minFac_dvd u))).trans
      (Nat.minFac_le (Nat.pos_of_ne_zero hn))
  have one : 1 ∉ V := fun h => (sm _ h).2.1 rfl
  have all := smooth_recip S (fun p h => (hNS p h).1) (insert 1 V) (fun u hu => by
    rcases mem_insert.mp hu with rfl | h
    · exact ⟨one_ne_zero, fun p hp hd => (hp.not_dvd_one hd).elim⟩
    exact ⟨(sm u h).1, (sm u h).2.2⟩)
  have sub : S ⊆ V := subset_union_right
  rw [sum_insert one, Nat.cast_one, div_one, ← sum_sdiff sub] at all
  have sum_bound : (∑ p ∈ V \ S, r p) + R ≤ E := by
    dsimp only [r, R, E]
    linarith only [all]
  have pos : 0 ≤ ∑ p ∈ V \ S, r p := sum_nonneg fun _ _ => by dsimp [r]; positivity
  have hR : R ≤ E := by linarith only [sum_bound, pos]
  refine ⟨hR, ?_⟩
  have hEuler : (1 - R) * (1 + E) ≤ 1 := by
    dsimp only [R, E, r]
    rw [add_comm (1 : ℚ), sub_add_cancel]
    exact smooth_product S (fun p hp => (hNS p hp).1.two_le)
  have hE : E ≤ 191 / 1000000 := hsmall
  have hR0 : 0 ≤ R := sum_nonneg fun _ _ => by dsimp [r]; positivity
  have hmul : R * E ≤ 191 / 1000000 * (191 / 1000000) :=
    mul_le_mul (hR.trans hE) hE (hR0.trans hR) (by norm_num)
  have comp : ∑ p ∈ V \ S, leafWeight p ≤ 5 / 100000000 := by
    have h := sum_le_sum (s := V \ S) (fun u hu => smooth_fee (floor u (mem_sdiff.mp hu).1))
    rw [← mul_sum] at h
    change (∑ p ∈ V \ S, leafWeight p) ≤ 13341 / 10000 * (∑ p ∈ V \ S, r p) at h
    linarith only [h, hmul, hEuler, sum_bound]
  have up := sum_le_sum_of_subset_of_nonneg (f := leafWeight) (show U ⊆ V from subset_union_left)
    (fun i hi _ => weight_nonneg ((by decide : 3 ≤ 5716).trans (floor i hi)))
  rw [← sum_sdiff sub] at up
  linarith only [up, comp]

set_option maxHeartbeats 1500000 in
private theorem smooth_bound {S : Finset ℕ}
    (hNS : ∀ p ∈ S, p.Prime ∧ 128 ≤ p ∧ S.card + 3 ≤ p)
    (hprod : ∏ p ∈ S, (((p : ℚ) + 1) / (p - 2 - S.card)) ≤ 2101 / 2097)
    (hseeds : seeds ⊆ S) (hsize : 7 ≤ S.card)
    (hfloor : ∀ p ∈ S, 5716 ≤ p)
    (_hthick : 2501 / 2500 < ∏ p ∈ S, (1 + 5 / (p : ℚ)))
    (U : Finset ℕ)
    (hU : ∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ p : ℕ, p.Prime → p ∣ u → p ∈ S) :
    ∑ u ∈ U, leafWeight u ≤
      if S.card = 7 then 189 / 1000000 else 1914 / 10000000 := by
  let T := S \ seeds
  have card : T.card = S.card - 6 := by
    dsimp only [T]
    rw [card_sdiff_of_subset hseeds, seeds_card]
  have hT (p : ℕ) (hp : p ∈ T) : p.Prime ∧ 5716 ≤ p :=
    ⟨(hNS p (mem_sdiff.mp hp).1).1, hfloor p (mem_sdiff.mp hp).1⟩
  have euler := euler_bound (fun p hp => (hNS p hp).2.2) hprod
  have small : (∏ p ∈ S, (p : ℚ) / (p - 1)) - 1 ≤ 191 / 1000000 := by
    have hq : (7 : ℚ) ≤ S.card := by exact_mod_cast hsize
    apply euler.trans
    rw [div_le_iff₀ (by positivity)]
    linarith only [hq]
  obtain ⟨recip, cost⟩ := smooth_split hNS hfloor small U hU
  rw [← sum_sdiff hseeds] at recip cost
  have prime_budget :
      (∑ p ∈ T, 1 / (p : ℚ)) + 155 / 10000000 ≤ 4 / (2097 * ((S.card : ℚ) + 3)) :=
    (add_le_add_right smooth_fixed_recip _).trans (recip.trans euler)
  have fixed := smooth_fixed (fun p hp => hfloor p (hseeds hp))
  have total : (∑ u ∈ U, leafWeight u) ≤ (∑ p ∈ T, leafWeight p) + 446 / 100000000 := by
    dsimp only [T]
    linarith only [cost, fixed]
  split_ifs with k7
  · have one : T.card = 1 := by omega
    have h := sum_le_sum (fun p hp => weight_single (hT p hp).1 (hT p hp).2)
    rw [sum_const, one, one_smul] at h
    linarith only [total, h]
  by_cases big : 10 ≤ S.card
  · have hq : (10 : ℚ) ≤ S.card := by exact_mod_cast big
    have hcap : (∑ p ∈ T, 1 / (p : ℚ)) + 155 / 10000000 ≤ 147 / 1000000 := by
      apply prime_budget.trans
      rw [div_le_iff₀ (by positivity)]
      linarith only [hq]
    have h := sum_le_sum (fun p hp => smooth_fee (hT p hp).2)
    rw [← mul_sum] at h
    linarith only [total, h, hcap]
  rcases smooth_extra T hT with h | h
  · have hc : (T.card : ℚ) ≤ 3 := by exact_mod_cast (show T.card ≤ 3 by omega)
    linarith only [total, h, hc]
  rcases (show S.card = 8 ∨ S.card = 9 by omega) with k | k
  · have ht : T.card = 2 := by omega
    rw [k] at prime_budget
    rw [ht] at h
    norm_num only [Nat.cast_ofNat] at h prime_budget
    linarith only [total, h, prime_budget]
  · have ht : T.card = 3 := by omega
    rw [k] at prime_budget
    rw [ht] at h
    norm_num only [Nat.cast_ofNat] at h prime_budget
    linarith only [total, h, prime_budget]

-- A shift with exponent k costs at most add63 u k units. Each unit
-- is 1 / (524288 (u-1)), with 524288 = 1024 * 512.
private theorem peel63 {u k : ℕ} (hu : 5716 ≤ u) (hk : 1 ≤ k) (h9 : k ≤ 9)
    (Q : Finset ℕ) (pr : ∀ q ∈ Q, q.Prime) (v : ℕ)
    (h : (1 - (v:ℚ)/(524288*((u:ℚ)-1))) *
      ∏ q ∈ Q.erase (2^k*u-1), cap63 q ≤ 1) :
    (1 - ((add63 u k + v : ℕ):ℚ)/(524288*((u:ℚ)-1))) *
      ∏ q ∈ Q, cap63 q ≤ 1 := by
  let D := 524288*((u:ℚ)-1)
  have huq : (5716:ℚ) ≤ u := by exact_mod_cast hu
  have hpos : 0 < D := by dsimp [D]; linarith
  have hx : 0 ≤ (add63 u k:ℚ) / D := by positivity
  have hv : 0 ≤ (v:ℚ) / D := by positivity
  push_cast
  rw [add_div]
  by_cases ha : 2^k*u-1 ∈ Q
  case neg =>
    rw [erase_eq_of_notMem ha] at h
    refine le_trans (mul_le_mul_of_nonneg_right ?_
      (prod_nonneg (fun q hq => cap63_nonneg (pr q hq)))) h
    exact sub_le_sub_left (le_add_of_nonneg_left hx) _
  have hpe := pr _ ha
  have hpow : 2 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hmul := Nat.mul_le_mul_right u hpow
  have hpass := pass63_prime hpe (by omega)
  have hd : (512 / 2^k) * 2^k = 512 := by
    interval_cases k <;> decide
  have hm : ((512 / 2^k : ℕ):ℚ) * (2:ℚ)^k = 512 := by exact_mod_cast hd
  have hcast : ((2^k*u-1 : ℕ):ℚ) = (2:ℚ)^k * u - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hkq : (2:ℚ) ≤ 2^k := by exact_mod_cast hpow
  have hq : (1:ℚ) < ((2^k*u-1 : ℕ):ℚ) := by exact_mod_cast hpe.one_lt
  have hu0 : 0 < (u:ℚ)-1 := by linarith
  have hc : cap63 (2^k*u-1) ≤ 1 + (add63 u k:ℚ)/D := by
    rw [cap63, add63, if_pos hpass, Nat.cast_mul]
    apply add_le_add_right
    rw [show D = (1024*((2:ℚ)^k*(u-1))) * ((512 / 2^k : ℕ):ℚ) by
      dsimp [D]; linear_combination -1024*((u:ℚ)-1) * hm]
    have hdiv : 0 < ((512 / 2^k : ℕ):ℚ) := by
      by_contra! hn
      have he := mul_nonpos_of_nonpos_of_nonneg hn (by positivity : 0 ≤ (2:ℚ)^k)
      linarith
    rw [mul_div_mul_right _ _ hdiv.ne']
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [hcast]
    linarith
  have hn : 0 ≤ ∏ q ∈ Q.erase (2^k*u-1), cap63 q :=
    prod_nonneg (fun q hq => cap63_nonneg (pr q (mem_erase.mp hq).2))
  rw [← mul_prod_erase Q cap63 ha, ← mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hn) h
  change (1 - ((add63 u k:ℚ)/D + (v:ℚ)/D)) * cap63 (2^k*u-1) ≤ 1 - (v:ℚ)/D
  have hlow := (cap63_bounds hpe.two_le).1
  have h1 : 1 ≤ cap63 (2^k*u-1) := le_trans (by simp) hlow
  nlinarith [mul_le_mul_of_nonneg_left h1 (add_nonneg hx hv)]

private theorem low_shift63 {u : ℕ} (hl : 5716 ≤ u) (hr : u%3=1)
    (Q : Finset ℕ) (pr : ∀ q ∈ Q, q.Prime)
    (hQ : ∀ q ∈ Q, (q+1)%3=2 ∧ ∃ k : ℕ, 1≤k ∧ q+1=2^k*u) :
    (1 - ((cert63 u+720 : ℕ):ℚ)/(524288*((u:ℚ)-1))) *
       ∏ q ∈ Q, cap63 q ≤ 1 := by
  let Q1 := Q.erase (2^1*u-1)
  let Q2 := Q1.erase (2^3*u-1)
  let Q3 := Q2.erase (2^5*u-1)
  let Q4 := Q3.erase (2^7*u-1)
  let Q5 := Q4.erase (2^9*u-1)
  have lift (A : Finset ℕ) (a : ℕ) (h : ∀ q ∈ A, q.Prime) :
      ∀ q ∈ A.erase a, q.Prime := fun q hq => h q (mem_erase.mp hq).2
  have p1 : ∀ q ∈ Q1, q.Prime := lift _ _ pr
  have p2 : ∀ q ∈ Q2, q.Prime := lift _ _ p1
  have p3 : ∀ q ∈ Q3, q.Prime := lift _ _ p2
  have p4 : ∀ q ∈ Q4, q.Prime := lift _ _ p3
  have p5 : ∀ q ∈ Q5, q.Prime := lift _ _ p4
  simp only [cert63, Nat.add_assoc]
  refine peel63 (k:=1) hl (by decide) (by decide) Q pr _ ?_
  refine peel63 (k:=3) hl (by decide) (by decide) Q1 p1 _ ?_
  refine peel63 (k:=5) hl (by decide) (by decide) Q2 p2 _ ?_
  refine peel63 (k:=7) hl (by decide) (by decide) Q3 p3 _ ?_
  refine peel63 (k:=9) hl (by decide) (by decide) Q4 p4 _ ?_
  have ht := special_tail (u:=u) 10 (1024*u) (by omega) (by norm_num)
    (by norm_num; omega) Q5 (by
      intro q hq
      simp only [Q5,Q4,Q3,Q2,Q1,mem_erase] at hq
      obtain ⟨h3, k, hk, he⟩ := hQ q hq.2.2.2.2.2
      refine ⟨h3,k,?_,he⟩
      by_contra! hle
      interval_cases k <;> norm_num at he hq <;> omega)
  have hP : ∏ q ∈ Q5, cap63 q ≤ 1 + 4 / (3 * (((1024*u:ℕ):ℚ)) - 4) :=
    (prod_le_prod (fun q hq => cap63_nonneg (p5 q hq))
      (fun q hq => (cap63_bounds (p5 q hq).two_le).2)).trans ht
  have hu : (5716:ℚ) ≤ u := by exact_mod_cast hl
  push_cast at hP ⊢
  have hd : (0:ℚ) < 524288*((u:ℚ)-1) := by linarith
  have hc : 4/(3*(1024*(u:ℚ))-4) ≤ 720/(524288*((u:ℚ)-1)) := by
    rw [div_le_div_iff₀ (by linarith) hd]
    linarith
  have hn : (0:ℚ) ≤ 1 - 720/(524288*((u:ℚ)-1)) := by
    rw [sub_nonneg, div_le_iff₀ hd]; linarith
  refine (mul_le_mul_of_nonneg_left (hP.trans (add_le_add_right hc 1)) hn).trans ?_
  nlinarith [sq_nonneg (720/(524288*((u:ℚ)-1)))]

private theorem fiber_conclude63 {a b p : ℚ} (hb : 0 ≤ b)
    (ha : a ≤ b / (1+b)) (ht : (1-a)*p ≤ 1) : p ≤ 1+b := by
  rw [le_div_iff₀ (by linarith)] at ha
  have h : 0 < 1-a := by
    by_contra! hn
    nlinarith
  apply le_of_mul_le_mul_left _ h
  linarith

set_option maxHeartbeats 1600000 in
private theorem weight_fiber {u : ℕ} (hu : 3 ≤ u) (hu3 : u%3 ≠ 0) (Q : Finset ℕ)
    (pr : ∀ q ∈ Q, q.Prime)
    (hQ : ∀ q ∈ Q, (q+1)%3=2 ∧ ∃ k : ℕ, 1≤k ∧ q+1=2^k*u) :
    ∏ q ∈ Q, cap63 q ≤ 1 + leafWeight u := by
  have general : ∏ q ∈ Q, cap63 q ≤ 1 + usualWeight u :=
    (prod_le_prod (fun q hq => cap63_nonneg (pr q hq))
      (fun q hq => (cap63_bounds (pr q hq).two_le).2)).trans (fiber3 hu hu3 Q hQ)
  rw [leafWeight]
  split
  · rename_i he
    rw [add_min]
    exact le_min (fermat_fiber he Q pr hQ) general
  split
  case isFalse => exact general
  rename_i hf
  obtain ⟨hp,hl,hh⟩ := hf
  have huq : (5716:ℚ) ≤ u := by exact_mod_cast hl
  have hu0 : 0 < (u:ℚ) := by linarith
  rw [add_min, add_min]
  refine le_min ?_ (le_min ?_ general) <;> by_cases hr : u%3=1
  · have hc := (cert63_le (pass63_prime hp (by omega)) hr hl hh).1
    have hd : (((cert63 u+720:ℕ):ℚ)) ≤ 598720 := by exact_mod_cast (show cert63 u + 720 ≤ 598720 by omega)
    refine fiber_conclude63 (by positivity) ?_ (low_shift63 hl hr Q pr hQ)
    apply (div_le_div_of_nonneg_right hd (by linarith)).trans
    have hm : 0 < (u:ℚ) - 1 := by linarith
    field_simp
    linarith
  · apply general.trans
    rw [usualWeight, if_neg hr]
    apply add_le_add_right
    rw [div_le_div_iff₀ (by linarith) hu0]; linarith
  · obtain ⟨hc,hs⟩ := cert63_le (pass63_prime hp (by omega)) hr hl hh
    refine fiber_conclude63 (by norm_num) ?_ (low_shift63 hl hr Q pr hQ)
    rw [div_le_iff₀ (by linarith)]
    by_cases ht : u < 6300
    · have hd : (((cert63 u+720:ℕ):ℚ)) ≤ 539720 := by
        exact_mod_cast (show cert63 u+720 ≤ 539720 by have := hs ht; omega)
      linarith
    · have hd : (((cert63 u+720:ℕ):ℚ)) ≤ 598720 := by
        exact_mod_cast (show cert63 u+720 ≤ 598720 by omega)
      have he : (6300:ℚ) ≤ u := by exact_mod_cast (le_of_not_gt ht)
      linarith
  · apply general.trans
    rw [usualWeight, if_neg hr]
    apply add_le_add_right
    rw [div_le_iff₀ (by linarith)]
    linarith

-- The grouped leaf estimate follows the adjustable weight lemma in
-- Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H1.R1.H2.R1.H1.R1.
private theorem nleaf_adjusted (w : ℕ → ℚ) (nonneg : ∀ {u : ℕ}, 3≤u → 0≤w u)
    (fiber : ∀ {u : ℕ}, 3≤u → u%3≠0 → ∀ Q : Finset ℕ, (∀ q∈Q,q.Prime) → (∀ q∈Q,(q+1)%3=2 ∧ ∃ k : ℕ,1≤k ∧ q+1=2^k*u) → ∏ q ∈ Q, cap63 q ≤ 1 + w u) {N : Finset ℕ} (hN : ∀ z ∈ N, z.Prime ∧ 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, ((w u)) ≤ D)
    (L : Finset ℕ)
    (prime : ∀ q ∈ L, q.Prime)
    (hL : ∀ q ∈ L, 2 ∣ q + 1 ∧ (q + 1) % 3 = 2 ∧ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1 ∧
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) :
    ∏ q ∈ L, cap63 q ≤ 1 / (1 - D) := by
  have hu : ∀ q ∈ L, (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 0 ∧
      ¬ 2 ∣ (q + 1) / 2 ^ (q + 1).factorization 2 ∧ 1 ≤ (q + 1).factorization 2 ∧
      q + 1 = 2 ^ (q + 1).factorization 2 * ((q + 1) / 2 ^ (q + 1).factorization 2) :=
    fun q hq => by
      obtain ⟨h2, _, _, _⟩ := hL q hq
      have hN0 : q + 1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 hN0).ne', Nat.not_dvd_ordCompl Nat.prime_two hN0,
        Nat.prime_two.factorization_pos_of_dvd hN0 h2,
        (Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2).symm⟩
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun q => (q + 1) / 2 ^ (q + 1).factorization 2)
    (t := L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2))
    (fun x hx => Finset.mem_image_of_mem _ hx)]
  obtain ⟨U, hU⟩ : ∃ U : Finset ℕ, U = L.image (fun q => (q + 1) / 2 ^ (q + 1).factorization 2) :=
    ⟨_, rfl⟩
  rw [← hU]
  have h3 : ∀ u ∈ U, 3 ≤ u ∧ u % 3 ≠ 0 ∧
      (u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) := fun u hu' => by
    rw [hU] at hu'
    obtain ⟨q, hq, hqu⟩ := Finset.mem_image.mp hu'
    obtain ⟨h0, hodd, hk, he⟩ := hu q hq
    obtain ⟨h2, _, hne1, hc⟩ := hL q hq
    have hdvd : u ∣ q + 1 := hqu ▸ Nat.ordCompl_dvd (q + 1) 2
    rw [hqu] at h0 hodd hne1
    have hr : ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N := fun r hr hrd =>
      hc r hr (fun h2' => hodd (h2' ▸ hrd)) (hrd.trans hdvd)
    refine ⟨by omega, fun h30 => ?_, h0, hne1, hr⟩
    have := (hN 3 (hr 3 (by norm_num) (Nat.dvd_of_mod_eq_zero h30))).2
    omega
  have hx0 : ∀ u ∈ U, (0 : ℚ) ≤ ((w u)) := fun u hu' => nonneg (h3 u hu').1
  refine (Finset.prod_le_prod (g := fun u : ℕ => 1 + ((w u)))
    (fun u _ => Finset.prod_nonneg fun x hx => ?_) (fun u hu' => ?_)).trans ?_
  · exact cap63_nonneg (prime x (Finset.mem_filter.mp hx).1)
  · exact fiber (h3 u hu').1 (h3 u hu').2.1 _ (fun q hq => prime q (Finset.mem_filter.mp hq).1) (fun q hq => by
      obtain ⟨hqL, hqu⟩ := Finset.mem_filter.mp hq
      obtain ⟨h0, hodd, hk, he⟩ := hu q hqL
      exact ⟨(hL q hqL).2.1, _, hk, by rw [← hqu]; exact he⟩)
  have hσ := hD U (fun u hu' => (h3 u hu').2.2)
  have hL1 := one_sub_sum_mul_prod_le U (fun u : ℕ => ((w u))) hx0
  have hP0 : (0 : ℚ) ≤ ∏ u ∈ U, (1 + ((w u))) :=
    Finset.prod_nonneg fun u hu' => by linarith [hx0 u hu']
  rw [le_div_iff₀ (by linarith)]
  have hcmp : (1 : ℚ) - D ≤ 1 - ∑ u ∈ U, ((w u)) := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hcmp hP0]

-- The divisor paths and the bounds for their small starting primes are
-- adapted from @drdedge's Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R3.
set_option maxHeartbeats 1500000 in
private theorem master_adjusted {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100))
    (hNb : ∀ z ∈ N, 2100 ≤ z) (D : ℚ) (hD1 : D < 1)
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, leafWeight u ≤ D)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 32 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5)
    (β : ℕ → ℚ)
    (hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hcap : ∀ p ∈ P, 10000 ≤ p → β p ≤ cap63 p)
    (hL : ∀ p ∈ N, 5716 ≤ p)
    (h4 : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
        (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
        β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c)
    (h1 : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127) (h8 : 1 ≤ β 8191) (h17 : 1 ≤ β 131071) (h19 : 1 ≤ β 524287)
    (hfin : 4294967297 / 4294967296 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) < 2) :
    False := by
  obtain ⟨S1, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨g, hg⟩ := exists_child N
  have hK0 : 0 < K := K_pos hN hK
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).1.pos
  have hβpos : ∀ p ∈ P, 0 < β p := fun p hp => by
    have h0 : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith [(hB p hp).1]
  have hg1 : ∀ p ∈ P, g p ∈ P → g p ≠ 1 := fun p _ h h1 => by
    have := (hP _ h).1
    rw [h1] at this
    exact Nat.not_prime_one this
  have hgP : ∀ p ∈ P, g p ≠ 1 → g p ∈ P := fun p hp h =>
    S1 _ ((hg p).2.2.1 h).1 ((hg p).2.2.1 h).2.1 ((hg p).2.2.1 h).2.2 p hp (hg p).1
  have hpath := path_bound g β P.card P rfl hpos
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      have := two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1
      have := hc.1.two_le
      omega)
    (fun p hp p' hp' h he => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      exact S2 _ hc.1 hc.2.1 hc.2.2 p hp p' hp' (hg p).1 (he ▸ (hg p').1))
    (fun p hp => (hB p hp).1)
    (fun p hp h => by
      have hc := (hg p).2.2.1 (hg1 p hp h)
      by_cases hsp : β (g p) = (((g p : ℕ) : ℚ) + 1) / (((g p : ℕ) : ℚ) - 1)
      · rw [hsp]
        have h0 : (0 : ℚ) ≤ 1 + 1 / ((g p : ℕ) : ℚ) := by positivity
        exact (mul_le_mul_of_nonneg_left (hB p hp).2 h0).trans
          (B_step hc.1.two_le (two_mul_le hc.1 hc.2.1 (hP p hp).1 (hP p hp).2 (hg p).1))
      · exact h4 p hp (g p) h (hg p).1 (hg p).2.2.2 hsp)
  -- a path starts at a prime q such that every odd prime factor of q + 1 lies in N
  have hleaf : ∀ q ∈ P.filter (fun q => g q ∉ P),
      ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N := fun q hq => by
    obtain ⟨hqP, hgq⟩ := Finset.mem_filter.mp hq
    by_cases h : g q = 1
    · exact (hg q).2.1 h
    · exact absurd (hgP q hqP h) hgq
  have hLP : ∀ q ∈ P.filter (fun q => g q ∉ P), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  -- A non-Mersenne leaf has an odd prime divisor of q + 1 in the kernel.
  have hlarge (q : ℕ) (hq : q ∈ P.filter (fun q => g q ∉ P))
      (hne : (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) : 10000 ≤ q := by
    let u := (q + 1) / 2 ^ (q + 1).factorization 2
    have hpr : u.minFac.Prime := Nat.minFac_prime hne
    have hodd : ¬ 2 ∣ u := Nat.not_dvd_ordCompl Nat.prime_two (by omega : q + 1 ≠ 0)
    have hn2 : u.minFac ≠ 2 := by
      intro he
      apply hodd
      rw [← he]
      exact Nat.minFac_dvd u
    have hd : u.minFac ∣ q + 1 := (Nat.minFac_dvd u).trans (Nat.ordCompl_dvd (q + 1) 2)
    have hl := hL _ (hleaf q hq _ hpr hn2 hd)
    have hqp := hP q (hLP q hq)
    have hmul := two_mul_le hpr hn2 hqp.1 hqp.2 hd
    clear * - hl hmul
    omega
  have hsplit := Finset.prod_filter_mul_prod_filter_not (P.filter (fun q => g q ∉ P))
    (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1) β
  have hs0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
  have hzleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      1 / (1 - D) := by
    refine (Finset.prod_le_prod
      (fun q hq => (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le)
      (fun q hq => hcap q (hLP q (Finset.mem_filter.mp hq).1)
        (hlarge q (Finset.mem_filter.mp hq).1 (Finset.mem_filter.mp hq).2))).trans ?_
    refine nleaf_adjusted leafWeight weight_nonneg weight_fiber
      (fun z hz => ⟨(hN z hz).1, hNb z hz⟩) D hD1 hD _
      (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1) (fun q hq => ?_)
    obtain ⟨hqL, hne⟩ := Finset.mem_filter.mp hq
    have hqP := hP q (hLP q hqL)
    have h2 : 2 ∣ q + 1 := by
      rcases hqP.1.eq_two_or_odd with h | h
      · exact absurd h hqP.2
      · omega
    have hn3 : ¬ 3 ∣ q + 1 := fun h3 => by
      have := T3 q (hLP q hqL) h3
      have h3N := hleaf q hqL 3 (by norm_num) (by norm_num) h3
      have := hNb 3 h3N
      omega
    have hq3 : ¬ 3 ∣ q := fun h3 => by
      have hq3' : q = 3 := ((Nat.prime_dvd_prime_iff_eq (by norm_num) hqP.1).mp h3).symm
      apply hne
      subst hq3'
      have hd : (3 + 1) / 2 ^ (3 + 1).factorization 2 ∣ 4 := Nat.ordCompl_dvd (3 + 1) 2
      have hodd : ¬ 2 ∣ (3 + 1) / 2 ^ (3 + 1).factorization 2 :=
        Nat.not_dvd_ordCompl Nat.prime_two (by norm_num)
      have hle := Nat.le_of_dvd (by norm_num) hd
      generalize (3 + 1) / 2 ^ (3 + 1).factorization 2 = d at hd hodd hle
      interval_cases d <;> omega
    exact ⟨h2, by omega, hne, hleaf q hqL⟩
  have hmleaves : ∏ q ∈ (P.filter (fun q => g q ∉ P)).filter
        (fun q => ¬ (q + 1) / 2 ^ (q + 1).factorization 2 ≠ 1), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    refine mersenne_bound19 β _ (fun q hq => (hP q (hLP q (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => ?_)
      (fun q hq => ⟨hβpos q (hLP q (Finset.mem_filter.mp hq).1),
        (hB q (hLP q (Finset.mem_filter.mp hq).1)).2⟩) h1 h8 h17 h19
    obtain ⟨hqL, hzd⟩ := Finset.mem_filter.mp hq
    have h1' : (q + 1) / 2 ^ (q + 1).factorization 2 = 1 := not_not.mp hzd
    have hmul := Nat.ordProj_mul_ordCompl_eq_self (q + 1) 2
    rw [h1', mul_one] at hmul
    exact ⟨(q + 1).factorization 2, hmul.symm⟩
  have hM0 : (0 : ℚ) ≤ (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) := by
    obtain ⟨a, b, c, d⟩ := h1
    have h3 : (0 : ℚ) ≤ β 3 := by linarith
    have h7 : (0 : ℚ) ≤ β 7 := by linarith
    have h31 : (0 : ℚ) ≤ β 31 := by linarith
    have h127 : (0 : ℚ) ≤ β 127 := by linarith
    have h8' : (0 : ℚ) ≤ β 8191 := by linarith
    have b17 : (0:ℚ) ≤ β 131071 := by linarith
    have b19 : (0:ℚ) ≤ β 524287 := by linarith
    positivity
  have hNL0 : (0 : ℚ) ≤ 1 / (1 - D) := div_nonneg zero_le_one (by linarith)
  have hprodL : ∏ q ∈ P.filter (fun q => g q ∉ P), β q ≤
      (1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911))) := by
    rw [← hsplit]
    refine mul_le_mul hzleaves hmleaves ?_ hNL0
    exact Finset.prod_nonneg fun q hq =>
      (hβpos q (hLP q (Finset.mem_filter.mp hq).1)).le
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 4294967297 / 4294967296 := by
    have h2 : (2 : ℚ) ^ 32 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 32 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hA : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) ≤ 4294967297 / 4294967296 * (1 + 1 / (2097 * 2100)) :=
    mul_le_mul hT hKr hKr0 (by norm_num)
  have hC := mul_le_mul hA (hpath.trans hprodL)
    (Finset.prod_nonneg fun p _ => by positivity) (by norm_num)
  have e2 : 4294967297 / 4294967296 * (1 + 1 / (2097 * 2100)) *
      ((1 / (1 - D)) *
        ((β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)))) =
      4294967297 / 4294967296 * (β 3 * β 7 * β 31 * β 127) * (β 8191 * β 131071 * β 524287 * (536870912 / 536870911)) *
      ((1 + 1 / (2097 * 2100)) * (1 / (1 - D))) := by ring
  rw [hEq, e2] at hC
  linarith

set_option maxHeartbeats 3200000 in
private theorem obstruct_present {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100)) (hKK1 : K ≤ K')
    (hNb : ∀ z ∈ N, 2100 ≤ z)
    (L : ℕ) (opts : L = 5716 ∨ L = 6344) (ker : ∀ r ∈ N, L ≤ r)
    (raw : ∀ r ∈ P, r<1899 → r ∈ ({3,5,7,19,31,223,991,1783}:Finset ℕ))
    (rate : ℚ) (rate_lt : rate < 1)
    (cap : rate ≤ (if L = 5716 then 189 / 1000000 else 1914 / 10000000))
    (hD : ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ u ≠ 1 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
      ∑ u ∈ U, leafWeight u ≤ rate)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 32 ≤ m)
    (T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5) (T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19)
    (hs : ∀ q ∈ P, q < 152 → q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31)
    (m3 : 3 ∈ P) (m5 : 5 ∈ P) (m7 : 7 ∈ P) (m19 : 19 ∈ P) (m31 : 31 ∈ P)
    (h223 : 223 ∈ P) (h991 : 991 ∈ P) (h1783 : 1783 ∈ P) (h7927 : 7927 ∈ P) (h7927N : 7927 ∉ N)
    (h607 : 607 ∉ P) :
    False := by
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have h127 : 127 ∉ P := fun h => by
    have := hs 127 h (by norm_num)
    omega
  have T7 : ∀ p ∈ P, 7 ∣ p + 1 → p = 223 := fun p hp hd =>
    S2 7 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 223 h223 hd (by norm_num)
  have T31 : ∀ p ∈ P, 31 ∣ p + 1 → p = 991 := fun p hp hd =>
    S2 31 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 991 h991 hd (by norm_num)
  have T223 : ∀ p ∈ P, 223 ∣ p + 1 → p = 1783 := fun p hp hd =>
    S2 223 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 1783 h1783 hd (by norm_num)
  have T991p : ∀ p ∈ P, 991 ∣ p + 1 → p = 7927 := fun p hp hd =>
    S2 991 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 7927 h7927 hd (by norm_num)
  have below : 1899 ≤ L := by omega
  have lim : L ≤ 7000 := by omega
  have h19 := parent19_of_kernel_gap hP hK E hNb ker below lim raw T3 T5 T7 T31 T223 T991p
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p =
      if p = 3 then 4 / 3 * (6 / 5 * (20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2))))) else
      if p = 5 then 6 / 5 * (20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2)))) else
      if p = 19 then 20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2))) else
      if p = 7 then 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228223 * (29212544 / 29212542)))) else
      if p = 223 then 224 / 223 * (1784 / 1783 * (228224 / 228223 * (29212544 / 29212542))) else
      if p = 1783 then 1784 / 1783 * (228224 / 228223 * (29212544 / 29212542)) else
      if p = 31 then 32 / 31 * (992 / 991 * (7928 / 7927 * (4058624 / 4058622))) else
      if p = 991 then 992 / 991 * (7928 / 7927 * (4058624 / 4058622)) else
      if p = 7927 then 7928 / 7927 * (4058624 / 4058622) else
      if p = 8191 then (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (8387072 / 8387070)) else 1) else
      if p = 16381 then 16382 / 16381 * (8387072 / 8387070) else
      if p = 228223 then 228224 / 228223 * (29212544 / 29212542) else
      if p = 131071 then 131072 / 131071 * (4194272 / 4194270) else
      if p = 127 then 1 else
      if 10000 ≤ p then cap63 p else ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2))))) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2)))) := by rw [hβ]; norm_num
  have b19 : β 19 = 20 / 19 * (((38*(L:ℚ))/(38*(L:ℚ)-2))) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (224 / 223 * (1784 / 1783 * (228224 / 228223 * (29212544 / 29212542)))) := by rw [hβ]; norm_num
  have b223 : β 223 = 224 / 223 * (1784 / 1783 * (228224 / 228223 * (29212544 / 29212542))) := by rw [hβ]; norm_num
  have b1783 : β 1783 = 1784 / 1783 * (228224 / 228223 * (29212544 / 29212542)) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (992 / 991 * (7928 / 7927 * (4058624 / 4058622))) := by rw [hβ]; norm_num
  have b991 : β 991 = 992 / 991 * (7928 / 7927 * (4058624 / 4058622)) := by rw [hβ]; norm_num
  have b7927 : β 7927 = 7928 / 7927 * (4058624 / 4058622) := by rw [hβ]; norm_num
  have b8191 : β 8191 = (if 8191 ∈ P then 8192 / 8191 * (16382 / 16381 * (8387072 / 8387070)) else 1) := by rw [hβ]; norm_num
  have b16381 : β 16381 = 16382 / 16381 * (8387072 / 8387070) := by rw [hβ]; norm_num
  have b228223 : β 228223 = 228224 / 228223 * (29212544 / 29212542) := by rw [hβ]; norm_num
  have b131071 : β 131071 = 131072 / 131071 * (4194272 / 4194270) := by rw [hβ]; norm_num
  have b127 : β 127 = 1 := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 19 → c ≠ 7 → c ≠ 223 → c ≠ 1783 → c ≠ 31 → c ≠ 991 → c ≠ 7927 → c ≠ 8191 → c ≠ 16381 → c ≠ 228223 → c ≠ 131071 → c ≠ 127 →
      β c = if 10000 ≤ c then cap63 c else ((c : ℚ) + 1) / ((c : ℚ) - 1) :=
    fun c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e228223 e131071 e127 => by
      rw [hβ, if_neg e3, if_neg e5, if_neg e19, if_neg e7, if_neg e223, if_neg e1783, if_neg e31, if_neg e991, if_neg e7927, if_neg e8191, if_neg e16381, if_neg e228223, if_neg e131071, if_neg e127]
  have largeβ (p : ℕ) (hp : 10000 ≤ p) (e131071 : p ≠ 131071)
      (e228223 : p ≠ 228223) (e16381 : p ≠ 16381) : β p = cap63 p := by
    clear * - hp e131071 e228223 e16381 bd
    rw [bd p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) e16381 e228223 e131071 (by omega), if_pos hp]
  have bm19 : β 524287 = cap63 524287 :=
    largeβ _ (by decide) (by decide) (by decide) (by decide)
  have hm19 := cap63_bounds (c := 524287) (by decide)
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3
    · subst e3; rw [b3]; rcases opts with rfl|rfl <;> norm_num
    by_cases e5 : p = 5
    · subst e5; rw [b5]; rcases opts with rfl|rfl <;> norm_num
    by_cases e19 : p = 19
    · subst e19; rw [b19]; rcases opts with rfl|rfl <;> norm_num
    by_cases e7 : p = 7
    · subst e7; rw [b7]; norm_num
    by_cases e223 : p = 223
    · subst e223; rw [b223]; norm_num
    by_cases e1783 : p = 1783
    · subst e1783; rw [b1783]; norm_num
    by_cases e31 : p = 31
    · subst e31; rw [b31]; norm_num
    by_cases e991 : p = 991
    · subst e991; rw [b991]; norm_num
    by_cases e7927 : p = 7927
    · subst e7927; rw [b7927]; norm_num
    by_cases e8191 : p = 8191
    · subst e8191; rw [b8191,if_pos hp]; norm_num
    by_cases e16381 : p = 16381
    · subst e16381; rw [b16381]; norm_num
    by_cases e228223 : p = 228223
    · subst e228223; rw [b228223]; norm_num
    by_cases e131071 : p = 131071
    · subst e131071; rw [b131071]; norm_num
    by_cases e127 : p = 127
    · subst e127; exact absurd hp h127
    rw [bd p e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e228223 e131071 e127]
    split
    · exact cap63_bounds (hP p hp).1.two_le
    · exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  -- every odd prime factor of p + 1 that is not in N is at least c, and the ones in N are ≥ 2100
  have hmin2100 : ∀ p ∈ P, ∀ c : ℕ, 2100 ≤ c →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ p + 1 → 2100 ≤ r := fun p _ c hc hmin r hr hr2 hrd =>
    if hrN : r ∈ N then hNb r hrN else le_trans hc (hmin r hr hr2 hrN hrd)
  have hcap : ∀ p ∈ P, 10000 ≤ p → β p ≤ cap63 p := by
    intro p _ hp
    by_cases e₁ : p = 131071
    · subst p
      rw [b131071]
      decide +kernel
    by_cases e₂ : p = 228223
    · subst p
      rw [b228223]
      decide +kernel
    by_cases e₃ : p = 16381
    · subst p
      rw [b16381]
      decide +kernel
    exact (largeβ p hp e₁ e₂ e₃).le
  have hL : ∀ p ∈ N, 5716 ≤ p :=
    fun p hp => le_trans (show 5716 ≤ L by omega) (ker p hp)
  refine master_adjusted hP hN hK hKr hNb rate rate_lt hD E hm T3 β hB hcap hL ?_ ?_ ?_ ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := T3 p hp hd
      rw [b3, b5]; rcases opts with rfl|rfl <;> norm_num
    by_cases e5 : c = 5
    · subst e5
      obtain rfl : p = 19 := T5 p hp hd
      rw [b5, b19]; rcases opts with rfl|rfl <;> norm_num
    by_cases e19 : c = 19
    · subst e19
      have hge := h19 p hp hd
      rw [b19]
      exact step_ge (t := 38*L-1) (by omega) hge (hB p hp).2 (by rcases opts with rfl|rfl <;> norm_num)
    by_cases e7 : c = 7
    · subst e7
      obtain rfl : p = 223 := T7 p hp hd
      rw [b7, b223]; norm_num
    by_cases e223 : c = 223
    · subst e223
      obtain rfl : p = 1783 := T223 p hp hd
      rw [b223, b1783]; norm_num
    by_cases e1783 : c = 1783
    · subst e1783
      rw [b1783]
      rcases shift1783 (hP p hp).1 hd
        (fun r hr hr2 hrd => if hrN : r ∈ N then by have := hNb r hrN; omega
          else hmin r hr hr2 hrN hrd) with rfl | hge
      · rw [b228223]; norm_num
      · exact step_ge (t := 456447) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e228223 : c = 228223
    · subst e228223
      have hge := shift228223 (hP p hp).1 hd (hmin2100 p hp 228223 (by norm_num) hmin)
      rw [b228223]
      exact step_ge (t := 29212543) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e131071 : c = 131071
    · subst e131071
      have hge := shift131071 (hP p hp).1 hd (hmin2100 p hp 131071 (by norm_num) hmin)
      rw [b131071]
      exact step_ge (t := 4194271) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      obtain rfl : p = 991 := T31 p hp hd
      rw [b31, b991]; norm_num
    by_cases e991 : c = 991
    · subst e991
      obtain rfl : p = 7927 := T991p p hp hd
      rw [b991, b7927]; norm_num
    by_cases e7927 : c = 7927
    · subst e7927
      have hge := shift7927 (hP p hp).1 hd (hmin2100 p hp 7927 (by norm_num) hmin)
      rw [b7927]
      exact step_ge (t := 4058623) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e8191 : c = 8191
    · subst e8191
      rw [if_pos hc] at b8191
      rcases T8191z (hP p hp).1 hd (hmin2100 p hp 8191 (by norm_num) hmin) with rfl | rfl | hge
      · rw [b8191, b16381]; norm_num
      · rw [b8191]
        exact step_ge (t := 262111) (by norm_num) (le_refl _) (hB 262111 hp).2 (by norm_num)
      · rw [b8191]
        exact step_ge (t := 524223) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e16381 : c = 16381
    · subst e16381
      have hge : 8387071 ≤ p := shift16381 (hP p hp).1 hd (hmin2100 p hp 16381 (by norm_num) hmin)
      rw [b16381]
      exact step_ge (t := 8387071) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      exact absurd hc h127
    have hlarge : 10000 ≤ c := by
      by_contra h
      apply hne
      rw [bd c e3 e5 e19 e7 e223 e1783 e31 e991 e7927 e8191 e16381 e228223 e131071 e127, if_neg h]
    have h3 : c % 3 = 1 := by
      have h₀ : ¬ 3 ∣ c := fun d =>
        (by omega : 3 ≠ c) ((Nat.prime_dvd_prime_iff_eq (by decide) (hP c hc).1).mp d)
      have h₂ : ¬ 3 ∣ c + 1 := fun d => e5 (T3 c hc d)
      clear * - h₀ h₂
      omega
    have hmin' := hmin2100 p hp c ((by decide : 2100 ≤ 10000).trans hlarge) hmin
    have hpc := two_mul_le (hP c hc).1 (hP c hc).2 (hP p hp).1 (hP p hp).2 hd
    have hpbig : 10000 ≤ p := by omega
    rw [largeβ c hlarge e131071 e228223 e16381]
    exact (mul_le_mul_of_nonneg_left (hcap p hp hpbig) (by positivity)).trans
      (cap63_step (hP p hp).1 hlarge h3 hd hmin')
  · rw [b3, b7, b31, b127]; rcases opts with rfl|rfl <;> norm_num
  · rw [b8191]; split_ifs <;> norm_num
  · rw [b131071]; norm_num
  · rw [bm19]
    exact le_trans (by norm_num) hm19.1
  · have m19' : β 524287 ≤ 524288 / 524286 := by
      rw [bm19]
      exact hm19.2.trans (by norm_num)
    rw [b3,b7,b31,b127,b8191,b131071]
    have den : 0 < 1-rate := by linarith
    rw [show (1+1/((2097:ℚ)*2100))*(1/(1-rate)) = (1+1/(2097*2100))/(1-rate) by ring,←mul_div_assoc,div_lt_iff₀ den]
    rcases opts with rfl|rfl <;> by_cases seen : 8191 ∈ P <;>
      norm_num [seen] at cap ⊢ <;> linarith only [cap, m19']

set_option maxHeartbeats 600000 in
private theorem impossible {n : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ p ∈ S, 128 ≤ p ∧ S.card + 3 ≤ p)
    (hprod : ∏ p ∈ S, (((p : ℚ) + 1) / (p - 2 - S.card)) ≤ 2101 / 2097)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h19 : 19 ∣ n) (h31 : 31 ∣ n)
    (hsmall : ∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783)
    (h223 : 223 ∣ n) (h991 : 991 ∣ n) (h1783 : 1783 ∣ n) (ha : 48 ≤ padicValNat 2 n)
    (hseeds : seeds ⊆ S)
    (hthick : 2501 / 2500 < ∏ p ∈ S, (1 + 5 / (p : ℚ))) : False := by
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans ha)
  have hNS : ∀ p ∈ S, p.Prime ∧ 128 ≤ p ∧ S.card + 3 ≤ p := fun p hp =>
    ⟨((hS p).mp hp).1, hadm p hp⟩
  have hsize := size_from_thickness hseeds seeds_card seeds_thin hthick
  have hF : 65537 ∈ S := hseeds (by decide)
  have hP4 : 4365089 ∈ S := hseeds (by decide)
  by_cases h7927 : 7927 ∣ n ∧ ¬7927 ^ 2 ∣ n
  case neg =>
    exact absent63 h hS hadm hprod h3 h5 h7 h19 h31 hsmall h223 h991 h1783 ha
      h7927 hsize hF
  have hlower : ∀ p ∈ S, 5716 ≤ p := fun p hp => kernel_floor7 hsize
    (fun q hq => (hadm q hq).2) hprod hF hP4 hp
  let L : ℕ := if S.card = 7 then 5716 else 6344
  have hop : L = 5716 ∨ L = 6344 := by unfold L; split <;> simp
  have hL : ∀ p ∈ S, L ≤ p := by
    intro p hp
    unfold L
    split
    · exact hlower p hp
    · rename_i hne
      have h8 : 8 ≤ S.card := Nat.succ_le_of_lt (lt_of_le_of_ne hsize (Ne.symm hne))
      exact kernel_floor8 h8 (fun q hq => (hadm q hq).2) hprod hF hP4 hp
  let rate : ℚ := if S.card = 7 then 189 / 1000000 else 1914 / 10000000
  have hr : rate < 1 := by unfold rate; split <;> norm_num
  have hcap : rate ≤ (if L = 5716 then 189 / 1000000 else 1914 / 10000000) := by
    by_cases he : S.card = 7 <;> simp [L, rate, he]
  have hNb : ∀ p ∈ S, 2100 ≤ p := adm_ge_2100 hNS hprod
  have hY := adm_hY hNS hprod
  obtain ⟨K, K', P, hP, hK, hKK1, hKr0, E, hmem⟩ := setup7 h hS h2
  have hKr : (K' : ℚ) / K ≤ 1 + 1 / (2097 * 2100) :=
    hKr0.trans (kk_bound subset_rfl hNb hY)
  obtain ⟨S1, S5, S2, S3, S4a, S4b, S6, S7⟩ := facts hP hK E
  have mem (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hqn : q ∣ n) (hlt : q < 2100) :
      q ∈ P := (hmem q).mpr ⟨hq, hq2, hqn, big_notMem hNb hlt⟩
  have simple (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ n ∧ ¬q ^ 2 ∣ n) : q ∈ P :=
    (hmem q).mpr ⟨hq, hq2, hd.1, fun hs => hd.2 ((hS q).mp hs).2.2⟩
  have m3 := mem 3 (by decide) (by decide) h3 (by decide)
  have m5 := mem 5 (by decide) (by decide) h5 (by decide)
  have m7 := mem 7 (by decide) (by decide) h7 (by decide)
  have m19 := mem 19 (by decide) (by decide) h19 (by decide)
  have m31 := mem 31 (by decide) (by decide) h31 (by decide)
  have m223 := mem 223 (by norm_num) (by decide) h223 (by decide)
  have m991 := mem 991 (by norm_num) (by decide) h991 (by decide)
  have m1783 := mem 1783 (by norm_num) (by decide) h1783 (by decide)
  have m7927 := simple 7927 (by norm_num) (by decide) h7927
  have T3 : ∀ p ∈ P, 3 ∣ p + 1 → p = 5 := fun p hp hd =>
    S2 3 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 5 m5 hd (by norm_num)
  have T5 : ∀ p ∈ P, 5 ∣ p + 1 → p = 19 := fun p hp hd =>
    S2 5 (by norm_num) (by norm_num) (big_notMem hNb (by norm_num)) p hp 19 m19 hd (by norm_num)
  have raw (q : ℕ) (hq : q ∈ P) (hlt : q < 1899) :
      q ∈ ({3, 5, 7, 19, 31, 223, 991, 1783} : Finset ℕ) := by
    obtain ⟨hp, hne, hd, _⟩ := (hmem q).mp hq
    simpa only [mem_insert, mem_singleton, hne, false_or] using hsmall q hp hd hlt
  exact obstruct_present (m := padicValNat 2 n) (K := K) (K' := K') (N := S) (P := P)
    hP hNS hK hKr hKK1 hNb L hop hL raw
    rate hr hcap
    (smooth_bound hNS hprod hseeds hsize hlower hthick) E
    ((by decide : 32 ≤ 48).trans ha) T3 T5
    (fun q hq hlt => by
      have hh := raw q hq (hlt.trans (by decide : 152 < 1899))
      simp only [mem_insert, mem_singleton] at hh
      clear * - hlt hh
      omega) m3 m5 m7 m19 m31 m223 m991 m1783 m7927 ((hmem 7927).mp m7927).2.2.2
    (fun h607 => by have hh := raw 607 h607 (by decide); norm_num at hh)

end OMA.Erdos1052SixProof

open OMA.Erdos1052SixProof in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H1_R1.H1 := by
  intro r hr hrmin hr32 horder h64 h3r h7r
  refine ⟨0, ?_⟩
  intro n h hnonsq S hS hadm hprod ha4 h3 h5 h7 h19 huniv ha16 ha64 h31 hsmall
    h223 h991 h1783 ha80 hthick h20 hrS hrdiv ha32 ha3 ha7 hF h16 hF64 hF128
    hrnot havoid hcard2 hcard7 he he3 he13 he29 he53
  have hseeds := sixD h hS hadm hprod h19 hsmall hF he
  exact (impossible h hS hadm hprod h3 h5 h7 h19 h31 hsmall h223 h991 h1783
    ((by decide : 48 ≤ 80).trans ha80) hseeds hthick).elim
