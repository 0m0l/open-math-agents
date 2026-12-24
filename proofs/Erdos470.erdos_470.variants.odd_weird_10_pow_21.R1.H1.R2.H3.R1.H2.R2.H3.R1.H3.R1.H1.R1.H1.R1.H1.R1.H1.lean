import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-
Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H3.R1.H3.R1.H1.R1.H1.R1.H1.R1.H1.

Closes the box `[(3,1,true),(5,4,true),(7,1,true),(23,2,true),(211,1,true)]` with two remaining odd
primes `q₁ < q₂` at least `121183` and `n < 10^21`.
1. Since `1464999375 * 121183^3 > 10^21`, both remaining prime exponents must be `1`.
2. Abundance forces `q₁ ≤ 159949` and `q₂ ≤ 310375`.
3. Proper divisors of `m₀ = 1464999375` cover `[18, 1464962719]`; two multiplicative extensions
   cover `[18, 1464962719 * (q₁ + 1) * (q₂ + 1)]`, exceeding `e = σ(n) - 2n`. If `18 ≤ e`,
   complementing a subset summing to `e` makes `n` pseudoperfect, contradicting `n.Weird`.
4. Hence `1 ≤ e ≤ 17`. Since `4 ∣ σ(m₀)` with odd `n` (`e % 4 = 2`) and `7 ∣ m₀, 7 ∣ σ(m₀)`
   (`7 ∣ e`), we must have `e = 14`.
5. This reduces to `(18319 * q₁ - 1464981056) * (18319 * q₂ - 1464981056) = 2146196331426711767`,
   which has no integer solution for odd `q₁ ∈ [121183, 159949]`.
-/

namespace E470_121183

open Finset ArithmeticFunction

def SpanCovers (m L U : ℕ) : Prop :=
  ∀ x : ℕ, L ≤ x → x ≤ U → ∃ s ⊆ m.properDivisors, ∑ i ∈ s, i = x

private def first : List ℕ := [1, 3, 5, 7, 15, 21, 23, 25, 35]

private def rest : List ℕ :=
  [488333125, 292999875, 209285625, 97666625, 69761875, 63695625, 58599975, 41857125,
   21231875, 19533325, 13952375, 12739125, 11719995, 9099375, 8371425, 6943125,
   4246375, 3906665, 3033125, 2790475, 2769375, 2547825, 2343999, 2314375,
   1819875, 1674285, 1388625, 991875, 923125, 849275, 781333, 606625,
   558095, 553875, 509565, 462875, 395625, 363975, 334857, 330625,
   301875, 277725, 198375, 184625, 169855, 131875, 121325, 111619,
   110775, 101913, 100625, 92575, 79125, 72795, 66125, 60375,
   55545, 43125, 39675, 36925, 33971, 26375, 24265, 22155,
   20125, 18515, 15825, 14559, 14375, 13225, 13125, 12075,
   11109, 8625, 7935, 7385, 5275, 4853, 4431, 4375,
   4025, 3703, 3165, 2875, 2645, 2625, 2415, 1875,
   1725, 1587, 1477, 1055, 875, 805, 633, 625,
   575, 529, 525, 483, 375, 345, 211, 175,
   161, 125, 115, 105, 75, 69]

private def subsetSums : List ℕ → List ℕ
  | [] => [0]
  | d :: ds => subsetSums ds ++ (subsetSums ds).map (d + ·)

private lemma realize_subset (ds : List ℕ) (nd : ds.Nodup) (x : ℕ)
    (hx : x ∈ subsetSums ds) : ∃ s ⊆ ds.toFinset, ∑ i ∈ s, i = x := by
  induction ds generalizing x with
  | nil =>
    have h : x = 0 := by simpa [subsetSums] using hx
    exact ⟨∅, empty_subset _, by simp [h]⟩
  | cons d ds ih =>
    obtain ⟨fresh, hn⟩ := List.nodup_cons.mp nd
    rw [subsetSums, List.mem_append] at hx
    rw [List.toFinset_cons]
    rcases hx with h | h
    · obtain ⟨s, hs, eq⟩ := ih hn x h
      exact ⟨s, hs.trans (subset_insert _ _), eq⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      obtain ⟨s, hs, eq⟩ := ih hn y hy
      have ns : d ∉ s := fun hmem => fresh (List.mem_toFinset.mp (hs hmem))
      exact ⟨insert d s, insert_subset_insert d hs, by rw [sum_insert ns, eq]⟩

set_option maxRecDepth 2048 in
private lemma seed : ∀ x ∈ Icc 18 117, x ∈ subsetSums first := by
  decide +kernel

private def fits : List ℕ → Bool
  | [] => true
  | d :: ds => decide (d ≤ 100 + ds.sum) && fits ds

private lemma extend_interval (ds : List ℕ) (nd : (ds ++ first).Nodup) (ok : fits ds = true)
    (x : ℕ) (lo : 18 ≤ x) (hi : x ≤ 117 + ds.sum) :
    ∃ s ⊆ (ds ++ first).toFinset, ∑ i ∈ s, i = x := by
  induction ds generalizing x with
  | nil =>
    exact realize_subset first nd x (seed x (mem_Icc.mpr ⟨lo, by simpa using hi⟩))
  | cons d ds ih =>
    rw [List.cons_append, List.nodup_cons] at nd
    rw [fits, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [List.cons_append, List.toFinset_cons]
    by_cases bound : x ≤ 117 + ds.sum
    · obtain ⟨s, hs, eq⟩ := ih nd.2 ok.2 x lo bound
      exact ⟨s, hs.trans (subset_insert _ _), eq⟩
    · rw [List.sum_cons] at hi
      obtain ⟨s, hs, eq⟩ := ih nd.2 ok.2 (x - d) (by omega) (by omega)
      have ns : d ∉ s := fun hmem => nd.1 (List.mem_toFinset.mp (hs hmem))
      refine ⟨insert d s, insert_subset_insert d hs, ?_⟩
      rw [sum_insert ns, eq]
      omega

set_option maxRecDepth 2048 in
private lemma base_span : SpanCovers 1464999375 18 1464962719 := by
  have valid : ∀ d ∈ rest ++ first, d ∣ 1464999375 ∧ d < 1464999375 := by decide +kernel
  have nodup : (rest ++ first).Nodup := by decide +kernel
  have ok : fits rest = true := by decide +kernel
  have total : 117 + rest.sum = 1464962719 := by decide +kernel
  intro x lo hi
  obtain ⟨s, hs, eq⟩ := extend_interval rest nodup ok x lo (by omega)
  exact ⟨s, fun d hd => Nat.mem_properDivisors.mpr (valid d (List.mem_toFinset.mp (hs hd))), eq⟩

private lemma extend_span {m L U p : ℕ} (h : SpanCovers m L U) (_hm : 0 < m)
    (cp : p.Coprime m) (hp : p.Prime) (hpU : L + p ≤ U) :
    SpanCovers (m * p) ((p + 1) * L) ((p + 1) * U) := by
  intro x hx hx'
  have hLU : L ≤ U := by omega
  let z := min U ((x - L) / p)
  have hpxL : (p + 1) * L = p * L + L := by ring
  have hLpx : L * p + L ≤ x := (show L * p + L = (p + 1) * L by ring) ▸ hx
  have hz_lo : L ≤ z := le_min hLU ((Nat.le_div_iff_mul_le hp.pos).mpr (by omega))
  have hz_hi : z ≤ U := min_le_left _ _
  have hpz_le : p * z ≤ x - L := by
    have hz_div : z ≤ (x - L) / p := min_le_right _ _
    have hzp := (Nat.le_div_iff_mul_le hp.pos).mp hz_div
    simpa [mul_comm z p] using hzp
  let y := x - p * z
  have hy_lo : L ≤ y := by unfold y; omega
  have hy_hi : y ≤ U := by
    unfold y z
    rcases le_total U ((x - L) / p) with hz | hz
    · rw [min_eq_left hz]
      have hpu : (p + 1) * U = p * U + U := by ring
      omega
    · rw [min_eq_right hz]
      have hd := Nat.div_add_mod (x - L) p
      have hmod := Nat.mod_lt (x - L) hp.pos
      have hLx : L ≤ x := le_trans (Nat.le_add_left L (p * L)) (hpxL ▸ hx)
      omega
  obtain ⟨A, hA, sumA⟩ := h y hy_lo hy_hi
  obtain ⟨B, hB, sumB⟩ := h z hz_lo hz_hi
  have dm : ∀ i ∈ A, i ∣ m := fun i hi => (Nat.mem_properDivisors.mp (hA hi)).1
  have dis : Disjoint A (B.image (fun i => p * i)) := by
    refine disjoint_left.mpr ?_
    intro i hi hi'
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi'
    exact hp.coprime_iff_not_dvd.mp cp (dvd_trans (dvd_mul_right p j) (dm _ hi))
  refine ⟨A ∪ B.image (fun i => p * i), ?_, ?_⟩
  · intro i hi
    apply Nat.mem_properDivisors.mpr
    rcases mem_union.mp hi with hi | hi
    · obtain ⟨d, lt⟩ := Nat.mem_properDivisors.mp (hA hi)
      exact ⟨dvd_mul_of_dvd_left d p, lt_of_lt_of_le lt (Nat.le_mul_of_pos_right m hp.pos)⟩
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      obtain ⟨d, lt⟩ := Nat.mem_properDivisors.mp (hB hj)
      rw [mul_comm m p]
      exact ⟨mul_dvd_mul_left p d, Nat.mul_lt_mul_of_pos_left lt hp.pos⟩
  · have inj : Function.Injective (fun i : ℕ => p * i) :=
      fun _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he
    rw [sum_union dis, sumA, sum_image inj.injOn, ← Finset.mul_sum, sumB]
    unfold y
    omega

private lemma span_mono_dvd {m n L U : ℕ} (h : SpanCovers m L U) (hdvd : m ∣ n) (hlt : m < n) :
    SpanCovers n L U := by
  intro x lo hi
  obtain ⟨s, hs, eq⟩ := h x lo hi
  refine ⟨s, fun d hd => ?_, eq⟩
  obtain ⟨dm, lm⟩ := Nat.mem_properDivisors.mp (hs hd)
  exact Nat.mem_properDivisors.mpr ⟨dvd_trans dm hdvd, lt_trans lm hlt⟩

private lemma sigma_m0 : sigma 1 1464999375 = 2929962112 := by
  have hm : (1464999375 : ℕ) = 3 * 5 ^ 4 * 7 * 23 ^ 2 * 211 := by norm_num
  rw [hm]
  have h1 : (3 : ℕ).Coprime (5 ^ 4) := by decide
  have h2 : (3 * 5 ^ 4 : ℕ).Coprime 7 := by decide
  have h3 : (3 * 5 ^ 4 * 7 : ℕ).Coprime (23 ^ 2) := by decide
  have h4 : (3 * 5 ^ 4 * 7 * 23 ^ 2 : ℕ).Coprime 211 := by decide
  rw [isMultiplicative_sigma.map_mul_of_coprime h4,
      isMultiplicative_sigma.map_mul_of_coprime h3,
      isMultiplicative_sigma.map_mul_of_coprime h2,
      isMultiplicative_sigma.map_mul_of_coprime h1]
  have s3 : sigma 1 3 = 4 := by
    have := sigma_one_apply_prime_pow (i := 1) (by decide : Nat.Prime 3)
    norm_num [Finset.sum_range_succ] at this
    simpa using this
  have s5 : sigma 1 (5 ^ 4) = 781 := by
    have := sigma_one_apply_prime_pow (i := 4) (by decide : Nat.Prime 5)
    norm_num [Finset.sum_range_succ] at this
    exact this
  have s7 : sigma 1 7 = 8 := by
    have := sigma_one_apply_prime_pow (i := 1) (by decide : Nat.Prime 7)
    norm_num [Finset.sum_range_succ] at this
    simpa using this
  have s23 : sigma 1 (23 ^ 2) = 553 := by
    have := sigma_one_apply_prime_pow (i := 2) (by decide : Nat.Prime 23)
    norm_num [Finset.sum_range_succ] at this
    exact this
  have s211 : sigma 1 211 = 212 := by
    have := sigma_one_apply_prime_pow (i := 1) (by norm_num : Nat.Prime 211)
    norm_num [Finset.sum_range_succ] at this
    simpa using this
  rw [s3, s5, s7, s23, s211]
  norm_num

private def locked (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private lemma fixed_prefix {slots : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (data : List.Forall₂ locked slots xs) (fixed : ∀ s ∈ slots, s.2.2 = true) :
    xs = slots.map (fun s => (s.1, s.2.1)) := by
  induction data with
  | nil => rfl
  | @cons s x slots xs h _ ih =>
    rw [List.map_cons, ih (fun t ht => fixed t (by simp [ht]))]
    exact congrArg (fun z => z :: slots.map (fun t => (t.1, t.2.1)))
      (show x = (s.1, s.2.1) from Prod.ext h.2.1.symm (h.2.2.2 (fixed s (by simp))).symm)

private def checkInner (base : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 => decide (2146196331426711767 % (36638 * (base + j) + 754970321) ≠ 0) &&
      checkInner base j

private def checkOuter : ℕ → Bool
  | 0 => true
  | i + 1 => checkInner (500 * i) 500 && checkOuter i

private lemma checkInner_sound {base m j : ℕ} (h : checkInner base m = true) (hj : j < m) :
    2146196331426711767 % (36638 * (base + j) + 754970321) ≠ 0 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [checkInner, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ih h.2 hlt
    · exact h.1

private lemma checkOuter_sound {n k : ℕ} (h : checkOuter n = true) (hk : k < 500 * n) :
    2146196331426711767 % (36638 * k + 754970321) ≠ 0 := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    rw [checkOuter, Bool.and_eq_true] at h
    by_cases hlt : k < 500 * n
    · exact ih h.2 hlt
    · have hk_eq : k = 500 * n + (k - 500 * n) := by omega
      have hrem : k - 500 * n < 500 := by omega
      rw [hk_eq]
      exact checkInner_sound h.1 hrem

private lemma no_e14_div : checkOuter 39 = true := by
  decide +kernel

private lemma coprime_m0 {p : ℕ} (hp : p.Prime) (hlo : 121183 ≤ p) :
    p.Coprime 1464999375 := by
  have part (k : ℕ) (hk : 0 < k) (hle : k ≤ 211) : p.Coprime k := by
    apply hp.coprime_iff_not_dvd.mpr
    intro dv
    have := Nat.le_of_dvd hk dv
    omega
  rw [show (1464999375 : ℕ) = 3 * (5 * (5 * (5 * (5 * (7 * (23 * (23 * 211))))))) by norm_num]
  repeat' first | apply Nat.Coprime.mul_right | exact part _ (by decide) (by decide)

end E470_121183

open E470_121183 Finset ArithmeticFunction

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1]
  intro xs ys data _ hbound weird _
  obtain ⟨hx, hy, len⟩ := data
  obtain ⟨a, b, rfl⟩ : ∃ a b, ys = [a, b] := by
    rcases ys with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp at len
    · simp at len
    · simp only [List.length_cons] at len
      have hl : l.length = 0 := by omega
      obtain rfl := List.length_eq_zero_iff.mp hl
      exact ⟨a, b, rfl⟩
  dsimp only [List.foldr] at hy
  rcases hy with ⟨ha_lo, _, pa, ha_odd, fa_pos, hb_lo, _, pb, hb_odd, fb_pos, _⟩
  let slots : List (ℕ × ℕ × Bool) := [(3,1,true),(5,4,true),(7,1,true),(23,2,true),(211,1,true)]
  have hx' : List.Forall₂ locked slots xs := hx
  have hxs : xs = [(3,1),(5,4),(7,1),(23,2),(211,1)] :=
    fixed_prefix hx' (by simp [slots])
  subst xs
  have hn_eq : (List.map (fun x : ℕ × ℕ => x.1 ^ x.2)
      ([(3,1),(5,4),(7,1),(23,2),(211,1)] ++ [a, b])).prod =
      1464999375 * a.1 ^ a.2 * b.1 ^ b.2 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    ring
  rw [hn_eq] at hbound weird
  have ha1 : a.2 = 1 := by
    by_contra hne
    have h2 : 2 ≤ a.2 := by omega
    have hq1 : 121183 ^ 2 ≤ a.1 ^ a.2 :=
      (Nat.pow_le_pow_left ha_lo 2).trans (Nat.pow_le_pow_right pa.pos h2)
    have hq2 : 121185 ≤ b.1 ^ b.2 :=
      le_trans (by omega) ((pow_one b.1).symm.le.trans (Nat.pow_le_pow_right pb.pos fb_pos))
    have hmul : 1464999375 * 121183 ^ 2 * 121185 ≤ 1464999375 * a.1 ^ a.2 * b.1 ^ b.2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hq1) hq2
    norm_num at hmul
    omega
  have hb1 : b.2 = 1 := by
    by_contra hne
    have h2 : 2 ≤ b.2 := by omega
    have hq1 : 121183 ≤ a.1 ^ a.2 :=
      le_trans ha_lo ((pow_one a.1).symm.le.trans (Nat.pow_le_pow_right pa.pos fa_pos))
    have hq2 : 121185 ^ 2 ≤ b.1 ^ b.2 :=
      (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right pb.pos h2)
    have hmul : 1464999375 * 121183 * 121185 ^ 2 ≤ 1464999375 * a.1 ^ a.2 * b.1 ^ b.2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hq1) hq2
    norm_num at hmul
    omega
  rw [ha1, hb1, pow_one, pow_one] at hbound weird
  set q₁ := a.1
  set q₂ := b.1
  let n := 1464999375 * q₁ * q₂
  have hcp1 : q₁.Coprime 1464999375 := coprime_m0 pa ha_lo
  have hcp2 : q₂.Coprime 1464999375 := coprime_m0 pb (by omega)
  have hcp12 : q₁.Coprime q₂ := (Nat.coprime_primes pa pb).mpr (by omega)
  have hcp2m : q₂.Coprime (1464999375 * q₁) := hcp2.mul_right hcp12.symm
  have hsig1 : sigma 1 q₁ = q₁ + 1 := by
    have := sigma_one_apply_prime_pow (i := 1) pa
    norm_num [Finset.sum_range_succ] at this
    simpa [add_comm] using this
  have hsig2 : sigma 1 q₂ = q₂ + 1 := by
    have := sigma_one_apply_prime_pow (i := 1) pb
    norm_num [Finset.sum_range_succ] at this
    simpa [add_comm] using this
  have hsig_n : sigma 1 n = 2929962112 * (q₁ + 1) * (q₂ + 1) := by
    change sigma 1 (1464999375 * q₁ * q₂) = _
    rw [isMultiplicative_sigma.map_mul_of_coprime hcp2m.symm,
        isMultiplicative_sigma.map_mul_of_coprime hcp1.symm,
        sigma_m0, hsig1, hsig2]
  have hab : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp weird.1
  have hab_ineq : 2 * 1464999375 * q₁ * q₂ < 2929962112 * (q₁ + 1) * (q₂ + 1) := by
    rw [hsig_n] at hab
    simpa only [n, mul_assoc] using hab
  have hab_diff : 36638 * (q₁ * q₂) < 2929962112 * (q₁ + q₂ + 1) := by
    have hid0 : 2 * 1464999375 * q₁ * q₂ = 2929998750 * (q₁ * q₂) := by ring
    have hid1 : 2929962112 * (q₁ + 1) * (q₂ + 1) =
        2929962112 * (q₁ * q₂) + 2929962112 * (q₁ + q₂ + 1) := by ring
    linarith
  have hq1_ub : q₁ ≤ 159949 := by
    by_contra hgt
    have hge : 159950 ≤ q₁ := by omega
    have hq2_ge : 159950 ≤ q₂ := by omega
    have h1 : 5860248100 * q₂ ≤ 36638 * (q₁ * q₂) := by
      calc 5860248100 * q₂ = (36638 * 159950) * q₂ := by norm_num
        _ ≤ (36638 * q₁) * q₂ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hge)
        _ = 36638 * (q₁ * q₂) := by ring
    have h2 : 2929962112 * (q₁ + q₂ + 1) ≤ 5859924224 * q₂ + 2929962112 := by
      have : 2929962112 * (q₁ + q₂ + 1) ≤ 2929962112 * (2 * q₂ + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      linarith
    linarith
  have hq2_ub : q₂ ≤ 310375 := by
    by_contra hgt
    have hge : 310376 ≤ q₂ := by omega
    have h1 : 4439902754 * q₂ ≤ 36638 * (q₁ * q₂) := by
      calc 4439902754 * q₂ = (36638 * 121183) * q₂ := by norm_num
        _ ≤ (36638 * q₁) * q₂ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha_lo)
        _ = 36638 * (q₁ * q₂) := by ring
    have h2 : 2929962112 * (q₁ + q₂ + 1) ≤ 2929962112 * q₂ + 468647439814400 := by
      have : q₁ + q₂ + 1 ≤ q₂ + 159950 := by omega
      have hmul := Nat.mul_le_mul_left 2929962112 this
      linarith
    linarith
  let e := sigma 1 n - 2 * n
  have he_pos : 0 < e := by unfold e; omega
  have hsum_prop : ∑ i ∈ n.properDivisors, i = n + e := by
    have h1 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    rw [← sigma_one_apply] at h1
    unfold e
    omega
  have he_not_sum : ∀ T ⊆ n.properDivisors, ∑ i ∈ T, i ≠ e := by
    intro T hT hTe
    apply weird.2
    refine ⟨weird.1.pos, n.properDivisors \ T, sdiff_subset, ?_⟩
    have hsdiff := Finset.sum_sdiff (f := fun i : ℕ => i) hT
    omega
  have he_ub : e ≤ 1464962719 * (q₁ + 1) * (q₂ + 1) := by
    have h1 : e ≤ 2929962112 * (q₁ + q₂ + 1) := by
      unfold e
      rw [hsig_n]
      apply Nat.sub_le_of_le_add
      have hid : 2929962112 * (q₁ + 1) * (q₂ + 1) + 36638 * (q₁ * q₂) =
          2929962112 * (q₁ + q₂ + 1) + 2 * n := by unfold n; ring
      exact (Nat.le_add_right _ _).trans hid.le
    have hq_sum : 5 * (q₁ + q₂ + 1) ≤ (q₁ + 1) * (q₂ + 1) := by
      have hle : q₁ ≤ q₂ := by omega
      have h10 : 5 * (q₁ + q₂ + 1) ≤ 121184 * (q₂ + 1) := by linarith
      exact h10.trans (Nat.mul_le_mul_right _ (by omega))
    have h2 : 2929962112 * (q₁ + q₂ + 1) ≤ 1464962719 * (q₁ + 1) * (q₂ + 1) := by
      have hcoef : 2929962112 ≤ 5 * 1464962719 := by decide
      calc 2929962112 * (q₁ + q₂ + 1)
          ≤ (5 * 1464962719) * (q₁ + q₂ + 1) := Nat.mul_le_mul_right _ hcoef
        _ = 1464962719 * (5 * (q₁ + q₂ + 1)) := by ring
        _ ≤ 1464962719 * ((q₁ + 1) * (q₂ + 1)) := Nat.mul_le_mul_left _ hq_sum
        _ = 1464962719 * (q₁ + 1) * (q₂ + 1) := by ring
    exact h1.trans h2
  have span1 : SpanCovers (1464999375 * q₁) (18 * (q₁ + 1)) (1464962719 * (q₁ + 1)) := by
    simpa [mul_comm (q₁ + 1)] using
      extend_span base_span (by decide) hcp1 pa (by omega)
  have span2 : SpanCovers n (18 * (q₁ + 1) * (q₂ + 1)) (1464962719 * (q₁ + 1) * (q₂ + 1)) := by
    have hq2_le : q₂ ≤ 1464962701 * (q₁ + 1) :=
      le_trans hq2_ub (le_trans (by decide : 310375 ≤ 1464962701)
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    have harg : 18 * (q₁ + 1) + q₂ ≤ 1464962719 * (q₁ + 1) := by
      calc 18 * (q₁ + 1) + q₂ ≤ 18 * (q₁ + 1) + 1464962701 * (q₁ + 1) := Nat.add_le_add_left hq2_le _
        _ = 1464962719 * (q₁ + 1) := by ring
    have h := extend_span span1 (by positivity) hcp2m pb harg
    simpa only [n, mul_assoc, mul_comm (q₂ + 1) (18 * (q₁ + 1)),
      mul_comm (q₂ + 1) (1464962719 * (q₁ + 1))] using h
  have span0_n : SpanCovers n 18 1464962719 := by
    have hq12 : 1 < q₁ * q₂ := by
      calc 1 < q₁ := by omega
        _ = q₁ * 1 := (mul_one q₁).symm
        _ ≤ q₁ * q₂ := Nat.mul_le_mul_left _ (by omega)
    exact span_mono_dvd base_span ⟨q₁ * q₂, by unfold n; ring⟩
      (by unfold n; rw [mul_assoc]; exact lt_mul_of_one_lt_right (by decide) hq12)
  have span1_n : SpanCovers n (18 * (q₁ + 1)) (1464962719 * (q₁ + 1)) :=
    span_mono_dvd span1 ⟨q₂, rfl⟩ (lt_mul_of_one_lt_right (by positivity) (by omega : 1 < q₂))
  have he_lt18 : e ≤ 17 := by
    by_contra hge
    have h18 : 18 ≤ e := by omega
    by_cases hc1 : e ≤ 1464962719
    · obtain ⟨T, hT, hTe⟩ := span0_n e h18 hc1
      exact he_not_sum T hT hTe
    · by_cases hc2 : e ≤ 1464962719 * (q₁ + 1)
      · have hc1' : 1464962719 < e := lt_of_not_ge hc1
        have hlo1 : 18 * (q₁ + 1) ≤ e := by linarith
        obtain ⟨T, hT, hTe⟩ := span1_n e hlo1 hc2
        exact he_not_sum T hT hTe
      · have hc2' : 1464962719 * (q₁ + 1) < e := lt_of_not_ge hc2
        have h18_le : 18 * (q₁ + 1) * (q₂ + 1) ≤ 1464962719 * (q₁ + 1) := by
          calc 18 * (q₁ + 1) * (q₂ + 1) ≤ 18 * (q₁ + 1) * 310376 := Nat.mul_le_mul_left _ (by omega)
            _ = 5586768 * (q₁ + 1) := by ring
            _ ≤ 1464962719 * (q₁ + 1) := Nat.mul_le_mul_right _ (by decide)
        have hlo2 : 18 * (q₁ + 1) * (q₂ + 1) ≤ e := h18_le.trans hc2'.le
        obtain ⟨T, hT, hTe⟩ := span2 e hlo2 he_ub
        exact he_not_sum T hT hTe
  have he_mod4 : e % 4 = 2 := by
    have h4sig : 4 ∣ sigma 1 n := by
      rw [hsig_n]
      exact ⟨732490528 * (q₁ + 1) * (q₂ + 1), by ring⟩
    have hn_odd : Odd n := by
      unfold n
      exact ((Odd.mul (by decide : Odd 1464999375) ha_odd)).mul hb_odd
    obtain ⟨t, ht⟩ := hn_odd
    obtain ⟨u, hu⟩ := h4sig
    unfold e
    omega
  have he_mod7 : 7 ∣ e := by
    have h7n : 7 ∣ n := ⟨209285625 * q₁ * q₂, by unfold n; ring⟩
    have h7sig : 7 ∣ sigma 1 n := by
      rw [hsig_n]
      exact ⟨418566016 * (q₁ + 1) * (q₂ + 1), by ring⟩
    exact Nat.dvd_sub h7sig (dvd_mul_of_dvd_right h7n 2)
  have he14 : e = 14 := by
    obtain ⟨v, hv⟩ := he_mod7
    omega
  have hdioph_nat : 2929962112 * (q₁ + 1) * (q₂ + 1) = 2 * 1464999375 * q₁ * q₂ + 14 := by
    have hadd : e + 2 * n = sigma 1 n := Nat.sub_add_cancel hab.le
    rw [he14, hsig_n] at hadd
    change 14 + 2 * (1464999375 * q₁ * q₂) = 2929962112 * (q₁ + 1) * (q₂ + 1) at hadd
    linarith
  have hdioph_half : 1464981056 * (q₁ + 1) * (q₂ + 1) = 1464999375 * q₁ * q₂ + 7 := by
    apply Nat.mul_left_cancel (by decide : 0 < 2)
    calc 2 * (1464981056 * (q₁ + 1) * (q₂ + 1))
        = 2929962112 * (q₁ + 1) * (q₂ + 1) := by ring
      _ = 2 * 1464999375 * q₁ * q₂ + 14 := hdioph_nat
      _ = 2 * (1464999375 * q₁ * q₂ + 7) := by ring
  have h1 : 1464981056 < 18319 * q₁ := by omega
  have h2 : 1464981056 < 18319 * q₂ := by omega
  have hprod :
      (18319 * q₁ - 1464981056) * (18319 * q₂ - 1464981056) = 2146196331426711767 := by
    zify [h1.le, h2.le]
    have hq_z : (1464981056 : ℤ) * (q₁ + 1) * (q₂ + 1) = 1464999375 * q₁ * q₂ + 7 := by
      exact_mod_cast hdioph_half
    linarith
  have hdvd : (18319 * q₁ - 1464981056) ∣ 2146196331426711767 := ⟨18319 * q₂ - 1464981056, hprod.symm⟩
  change Odd q₁ at ha_odd
  obtain ⟨k, hk⟩ := ha_odd
  have hq1_eq : q₁ = 2 * ((q₁ - 121183) / 2) + 121183 := by omega
  have hk_lt : (q₁ - 121183) / 2 < 500 * 39 := by omega
  have hmod := checkOuter_sound no_e14_div hk_lt
  have hfac_eq :
      18319 * q₁ - 1464981056 = 36638 * ((q₁ - 121183) / 2) + 754970321 := by
    omega
  rw [← hfac_eq] at hmod
  exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
