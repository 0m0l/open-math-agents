import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H4_R1_H2_R1
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Tauto
-- Credit: @huurou
-- 同じ分割の491の場合を証明した @huurou のPR #324571を今回の479に合わせて使用。
-- https://github.com/lefttosolve2/open-math-agents/pull/324571
-- 区間拡張の補題は @huurou の PR #323769 と #319060 を今回の固定因子に合わせて使用。
-- https://github.com/lefttosolve2/open-math-agents/pull/323769
-- https://github.com/lefttosolve2/open-math-agents/pull/319060
-- 固定因子の真約数一覧とリストの展開は @dr-jun の PR #285687 に基づく。
-- https://github.com/lefttosolve2/open-math-agents/pull/285687
-- Wenjie Fang, Searching on the boundary of abundance for odd weird numbers:
-- https://arxiv.org/abs/2207.12906

namespace E470T479
open Finset ArithmeticFunction
lemma abundant_sigma {n : ℕ} (weird : n.Weird) : 2 * n < sigma 1 n := by
  rw [sigma_one_apply]
  exact Nat.abundant_iff_sum_divisors.mp weird.1

theorem weird_excess_not_sum {n : ℕ} (weird : n.Weird)
    (T : Finset ℕ) (hT : T ⊆ n.properDivisors)
    (hTe : ∑ i ∈ T, i = sigma 1 n - 2 * n) : False := by
  have hab := abundant_sigma weird
  have hsum_prop := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [← sigma_one_apply] at hsum_prop
  apply weird.2
  refine ⟨weird.1.pos, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun i : ℕ => i) hT
  omega
def SpanCovers (m L U : ℕ) : Prop :=
  ∀ x : ℕ, L ≤ x → x ≤ U → ∃ s ⊆ m.properDivisors, ∑ i ∈ s, i = x

private def first : List ℕ := [1,3,5,9,13,15,25]
private def smallRest : List ℕ :=
  [8775,5265,2925,2025,1755,1053,975,675,585,405,351,325,225,195,135,
   117,81,75,65,45,39,27]
private def core : List ℕ := smallRest ++ first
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

private def fits (w : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (d ≤ w + ds.sum) && fits w ds

private lemma extend_interval (start ds : List ℕ) (L U : ℕ)
    (initial : ∀ x : ℕ, L ≤ x → x ≤ U → ∃ s ⊆ start.toFinset, ∑ i ∈ s, i = x)
    (nd : (ds ++ start).Nodup) (ok : fits (U+1-L) ds = true)
    (hLU : L ≤ U) (x : ℕ) (lo : L ≤ x) (hi : x ≤ U + ds.sum) :
    ∃ s ⊆ (ds ++ start).toFinset, ∑ i ∈ s, i = x := by
  induction ds generalizing x with
  | nil => exact initial x lo (by simpa using hi)
  | cons d ds ih =>
    rw [List.cons_append, List.nodup_cons] at nd
    rw [fits, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [List.cons_append, List.toFinset_cons]
    by_cases bound : x ≤ U + ds.sum
    · obtain ⟨s, hs, eq⟩ := ih nd.2 ok.2 x lo bound
      exact ⟨s, hs.trans (subset_insert _ _), eq⟩
    · rw [List.sum_cons] at hi
      obtain ⟨s, hs, eq⟩ := ih nd.2 ok.2 (x - d) (by omega) (by omega)
      have ns : d ∉ s := fun hmem => nd.1 (List.mem_toFinset.mp (hs hmem))
      refine ⟨insert d s, insert_subset_insert d hs, ?_⟩
      rw [sum_insert ns, eq]
      omega

private lemma span_core : SpanCovers 26325 12 26177 := by
  have basic : ∀ x ∈ Icc 12 59, x ∈ subsetSums first := by decide +kernel
  have seed : ∀ x : ℕ, 12 ≤ x → x ≤ 59 →
      ∃ s ⊆ first.toFinset, ∑ i ∈ s, i = x :=
    fun x hlo hhi => realize_subset first (by decide) x (basic x (mem_Icc.mpr ⟨hlo,hhi⟩))
  have total : 59 + smallRest.sum = 26177 := by decide +kernel
  intro x hlo hhi
  obtain ⟨s,hs,eq⟩ := extend_interval first smallRest 12 59 seed
    (by decide) (by decide) (by decide) x hlo (by omega)
  refine ⟨s, fun d hd => Nat.mem_properDivisors.mpr ?_, eq⟩
  have hvalid : ∀ d ∈ core.toFinset, d ∣ 26325 ∧ d < 26325 := by decide +kernel
  exact hvalid d (hs hd)

private lemma small_cover (E : ℕ) (h : E = 4 ∨ E = 6 ∨ E = 8 ∨ E = 10) :
    ∃ s ⊆ (26325 : ℕ).properDivisors, ∑ i ∈ s, i = E := by
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨{1,3}, by intro d hd; simp only [mem_insert,mem_singleton] at hd; rcases hd with rfl|rfl <;> exact Nat.mem_properDivisors.mpr (by decide), by decide⟩
  · exact ⟨{1,5}, by intro d hd; simp only [mem_insert,mem_singleton] at hd; rcases hd with rfl|rfl <;> exact Nat.mem_properDivisors.mpr (by decide), by decide⟩
  · exact ⟨{3,5}, by intro d hd; simp only [mem_insert,mem_singleton] at hd; rcases hd with rfl|rfl <;> exact Nat.mem_properDivisors.mpr (by decide), by decide⟩
  · exact ⟨{1,9}, by intro d hd; simp only [mem_insert,mem_singleton] at hd; rcases hd with rfl|rfl <;> exact Nat.mem_properDivisors.mpr (by decide), by decide⟩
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

private lemma span_mono_dvd {m n L U : ℕ} (h : SpanCovers m L U) (hdvd : m ∣ n) (hlt : m ≤ n) :
    SpanCovers n L U := by
  intro x lo hi
  obtain ⟨s, hs, eq⟩ := h x lo hi
  refine ⟨s, fun d hd => ?_, eq⟩
  obtain ⟨dm, lm⟩ := Nat.mem_properDivisors.mp (hs hd)
  exact Nat.mem_properDivisors.mpr ⟨dvd_trans dm hdvd, lt_of_lt_of_le lm hlt⟩

private lemma extend_from12 {m U p : ℕ} (h : SpanCovers m 12 U) (hm : 0 < m)
    (cp : p.Coprime m) (hp : p.Prime) (hU : 12 * (p + 1) ≤ U) :
    SpanCovers (m * p) 12 (U * (p + 1)) := by
  intro x hlo hhi
  by_cases hx : x ≤ U
  · exact span_mono_dvd h ⟨p, rfl⟩ (Nat.le_mul_of_pos_right m hp.pos) x hlo hx
  · have hext := extend_span h hm cp hp (by omega : 12 + p ≤ U)
    exact hext x (by omega) (by simpa [mul_comm] using hhi)

private lemma no_large_prime_dvd_26325 :
    ∀ p : ℕ, p.Prime → 13 < p → ¬ p ∣ 26325 := by
  intro p hp h13 hd
  have h26325 : 26325 = 3 ^ 4 * (5 ^ 2 * 13) := by norm_num
  rw [h26325] at hd
  rcases hp.dvd_mul.mp hd with h3 | h513
  · have : p = 3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp (hp.dvd_of_dvd_pow h3) |>.resolve_left hp.ne_one
    omega
  · rcases hp.dvd_mul.mp h513 with h5 | h13d
    · have : p = 5 := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp (hp.dvd_of_dvd_pow h5) |>.resolve_left hp.ne_one
      omega
    · have : p = 13 := (Nat.dvd_prime (by decide : Nat.Prime 13)).mp h13d |>.resolve_left hp.ne_one
      omega

private lemma unpack_xs {xs : List (ℕ × ℕ)}
    (h : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
      [(3, 4, true), (5, 2, true), (13, 1, true), (479, 1, false)] xs) :
    ∃ e4, 1 ≤ e4 ∧ xs = [(3, 4), (5, 2), (13, 1), (479, e4)] := by
  cases h with
  | cons h1 t1 => cases t1 with
    | cons h2 t2 => cases t2 with
      | cons h3 t3 => cases t3 with
        | cons h4 t4 => cases t4 with
          | nil =>
            dsimp only at h1 h2 h3 h4
            rcases h1 with ⟨_, hp1, _, he1⟩
            rcases h2 with ⟨_, hp2, _, he2⟩
            rcases h3 with ⟨_, hp3, _, he3⟩
            rcases h4 with ⟨_, hp4, he4, _⟩
            refine ⟨_, he4, ?_⟩
            have he1' : 4 = _ := he1 rfl
            have he2' : 2 = _ := he2 rfl
            have he3' : 1 = _ := he3 rfl
            refine congr (congrArg List.cons ?_)
              (congr (congrArg List.cons ?_)
              (congr (congrArg List.cons ?_)
              (congr (congrArg List.cons ?_) rfl)))
            · exact Prod.ext hp1.symm he1'.symm
            · exact Prod.ext hp2.symm he2'.symm
            · exact Prod.ext hp3.symm he3'.symm
            · exact Prod.ext hp4.symm rfl

private lemma unpack_ys {ys : List (ℕ × ℕ)}
    (hfold : ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) 481)
    (hlen : ys.length = 3) :
    ∃ p5 e5 p6 e6 p7 e7,
      ys = [(p5, e5), (p6, e6), (p7, e7)] ∧
      481 ≤ p5 ∧ p5.Prime ∧ 1 ≤ e5 ∧
      p5 + 2 ≤ p6 ∧ p6.Prime ∧ 1 ≤ e6 ∧
      p6 + 2 ≤ p7 ∧ p7.Prime ∧ 1 ≤ e7 := by
  match ys with
  | [(p5, e5), (p6, e6), (p7, e7)] =>
    dsimp only [List.foldr] at hfold
    rcases hfold with ⟨hp5_lo, _, hp5, _, he5, hp6_lo, _, hp6, _, he6, hp7_lo, _, hp7, _, he7, _⟩
    exact ⟨p5, e5, p6, e6, p7, e7, rfl, hp5_lo, hp5, he5, hp6_lo, hp6, he6, hp7_lo, hp7, he7⟩
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
    simp only [List.length_nil, List.length_cons] at hlen
    omega


private lemma prime_coprime_fixed {p : ℕ} (hp : p.Prime) (h : 13 < p) :
    p.Coprime 26325 :=
  hp.coprime_iff_not_dvd.mpr (no_large_prime_dvd_26325 p hp h)

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  have h := sigma_one_apply_prime_pow (i := 1) hp
  norm_num [Finset.sum_range_succ] at h
  simpa [add_comm] using h

private lemma sigma_square {p : ℕ} (hp : p.Prime) : sigma 1 (p^2) = 1+p+p^2 := by
  rw [sigma_one_apply_prime_pow hp]
  norm_num [Finset.sum_range_succ]

private lemma sigma_square_mod_three {p : ℕ} (hp : p.Prime)
    (hm : (1+p+p^2)%3 = 1) : sigma 1 (p^(1+1)) % 3 = 1 := by
  have h := congrArg (fun s : ℕ => s % 3) (sigma_square hp)
  exact h.trans hm
private lemma sigma_fixed : sigma 1 26325 = 52514 := by
  rw [show (26325 : ℕ) = 3^4 * 5^2 * 13 by norm_num]
  rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : (3^4*5^2 : ℕ).Coprime 13),
      isMultiplicative_sigma.map_mul_of_coprime (by decide : (3^4 : ℕ).Coprime (5^2)),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
      sigma_one_apply_prime_pow (by decide : Nat.Prime 5), sigma_prime (by decide : Nat.Prime 13)]
  norm_num [Finset.sum_range_succ]

private lemma sigma_pair {a b s t : ℕ} (h : a.Coprime b)
    (ha : sigma 1 a = s) (hb : sigma 1 b = t) : sigma 1 (a*b) = s*t :=
  ((isMultiplicative_sigma (k := 1)).map_mul_of_coprime h).trans
    (congrArg₂ (· * ·) ha hb)

private lemma residue_product (a b c d : ℕ)
    (ha : a % 3 = 1)
    (hb : b % 3 = 0 ∨ b % 3 = 2)
    (hc : c % 3 = 0 ∨ c % 3 = 2)
    (hd : d % 3 = 0 ∨ d % 3 = 2) :
    (52514*a*b*c*d)%3 ≠ 2 := by
  rcases hb with hb|hb <;> rcases hc with hc|hc <;> rcases hd with hd|hd <;>
    simp [Nat.mul_mod,ha,hb,hc,hd]
private lemma deficient_sigma {n d : ℕ} (h : ∀ j ∈ n.properDivisors, j.Deficient)
    (dv : d ∣ n) (lt : d < n) (_pos : 0 < d) : sigma 1 d < 2*d := by
  have hdef := h d (Nat.mem_properDivisors.mpr ⟨dv,lt⟩)
  unfold Nat.Deficient at hdef
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma prime_ne_mod_three {p : ℕ} (hp : p.Prime) (h : 3 < p) :
    p % 3 ≠ 0 := by
  intro hz
  have dv : 3 ∣ p := Nat.dvd_of_mod_eq_zero hz
  rcases (Nat.dvd_prime hp).mp dv with hd | hd <;> omega

private lemma sigma_next {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sigma 1 (p^(k+1)) = 1 + p * sigma 1 (p^k) := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp, Finset.sum_range_succ',
    pow_zero, add_comm]
  congr 1
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ']

private lemma cap_excess (u r k : ℕ) (hp : r.Prime) (hc : r.Coprime u) (hu : 0 < u)
    (weird : (u*r^(k+1)).Weird)
    (hdef : ∀ d ∈ (u*r^(k+1)).properDivisors, d.Deficient) :
    sigma 1 (u*r^(k+1)) - 2*(u*r^(k+1)) < 2*u := by
  have rp := hp.pos
  have posk : 0 < u*r^k := by positivity
  have dv0 : u ∣ u*r^(k+1) := ⟨_,rfl⟩
  have dv1 : u*r^k ∣ u*r^(k+1) := ⟨r,by rw [pow_succ]; ring⟩
  have lt1 : u*r^k < u*r^(k+1) := by
    rw [pow_succ, ← mul_assoc]
    exact lt_mul_of_one_lt_right posk hp.one_lt
  have lt0 : u < u*r^(k+1) :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) lt1
  have d0 := deficient_sigma hdef dv0 lt0 hu
  have d1 := deficient_sigma hdef dv1 lt1 posk
  have heq : sigma 1 (u*r^(k+1)) =
      sigma 1 u + r*sigma 1 (u*r^k) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left (k+1)).symm,
      isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left k).symm, sigma_next hp]
    ring
  have hmul := Nat.mul_lt_mul_of_pos_left d1 hp.pos
  rw [pow_succ]
  have hh := abundant_sigma weird
  rw [pow_succ] at hh heq
  have hadd := Nat.sub_add_cancel hh.le
  nlinarith only [heq,d0,hmul,hadd]

end E470T479

open E470T479 ArithmeticFunction Finset

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H4_R1_H1_R1_H4_R2_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R2_H4_R1_H2_R1.H1 := by
  intro xs ys ⟨hxs, hys_fold, hys_len⟩ _ n hn_lt weird hdef
  obtain ⟨e, he, rfl⟩ := unpack_xs hxs
  obtain ⟨x, a, y, b, z, c, rfl, hx, px, ha, hxy, py, hb, hyz, pz, hc⟩ :=
    unpack_ys hys_fold hys_len
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' he
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' ha
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hb
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le' hc
  have pt : Nat.Prime 479 := by norm_num
  have hxpos := px.pos
  have hypos := py.pos
  have hzpos := pz.pos
  let m : ℕ := 26325*479*x*y*z
  let P : ℕ := 479^i*x^j*y^k*z^l
  have hn_eq' : n = 26325*479^(i+1)*x^(j+1)*y^(k+1)*z^(l+1) := by
    dsimp only [n]
    simp only [List.cons_append,List.nil_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    norm_num
    ring
  have hn_eq : n = m*P := by
    rw [hn_eq']
    dsimp [m,P]
    simp only [pow_succ]
    ring
  have hmpos : 0 < m := by dsimp [m]; positivity
  have hPpos : 0 < P := by dsimp [P]; positivity
  have hmdvd : m ∣ n := ⟨P,hn_eq⟩
  have hmle : m ≤ n := by rw [hn_eq]; exact Nat.le_mul_of_pos_right _ hPpos
  have ctF : Nat.Coprime 479 26325 := by decide
  have cxF := prime_coprime_fixed px (by omega)
  have cyF := prime_coprime_fixed py (by omega)
  have czF := prime_coprime_fixed pz (by omega)
  have cxt := (Nat.coprime_primes px pt).mpr (by omega)
  have cyt := (Nat.coprime_primes py pt).mpr (by omega)
  have czt := (Nat.coprime_primes pz pt).mpr (by omega)
  have cyx := (Nat.coprime_primes py px).mpr (by omega)
  have czx := (Nat.coprime_primes pz px).mpr (by omega)
  have czy := (Nat.coprime_primes pz py).mpr (by omega)
  have cx := cxF.mul_right cxt
  have cy := (cyF.mul_right cyt).mul_right cyx
  have cz := ((czF.mul_right czt).mul_right czx).mul_right czy

  -- 26325*479*xはnの真約数になる。
  have dmin : 26325*479*x ∣ m := ⟨y*z,by dsimp [m] <;> ring⟩
  have lmin : 26325*479*x < m := by
    dsimp [m]
    have hpos : 0 < 26325*479*x := by positivity
    have h1 := lt_mul_of_one_lt_right hpos py.one_lt
    exact h1.trans_le (Nat.le_mul_of_pos_right _ pz.pos)
  have ds := deficient_sigma hdef (dvd_trans dmin hmdvd) (lmin.trans_le hmle)
    (by positivity)
  have hsft : sigma 1 (26325*479) = 25206720 := by
    have h : sigma 1 (26325*479) = 52514*(479+1) :=
      sigma_pair ctF.symm sigma_fixed (sigma_prime pt)
    exact h.trans (by norm_num)
  have hsmin : sigma 1 (26325*479*x) = 25206720*(x+1) :=
    (isMultiplicative_sigma.map_mul_of_coprime cx.symm).trans
      (congrArg₂ (· * ·) hsft (sigma_prime px))
  have ds' : 25206720*(x+1) < 2*(26325*479*x) := hsmin ▸ ds
  have hxlo : 1801 ≤ x := by norm_num at ds'; omega
  have hylo : 1801 ≤ y := by omega
  have hzlo : 1801 ≤ z := by omega

  have hm_lt := hmle.trans_lt hn_lt
  have hxhi : x < 43000 := by
    by_contra h
    have hlow : 26325*479*43000*43000*43000 ≤ m := by
      dsimp [m]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 12609675 (by omega : 43000 ≤ x))
        (by omega : 43000 ≤ y)) (by omega : 43000 ≤ z)
    norm_num at hlow hm_lt
    omega
  have hyhi : y < 220000 := by
    by_contra h
    have hlow : 26325*479*1801*220000*220000 ≤ m := by
      dsimp [m]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 12609675 hxlo)
        (by omega : 220000 ≤ y)) (by omega : 220000 ≤ z)
    norm_num at hlow hm_lt
    omega
  have hzhi : z < 25000000 := by
    by_contra h
    have hlow : 26325*479*1801*1801*25000000 ≤ m := by
      dsimp [m]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 12609675 hxlo) hylo)
        (by omega : 25000000 ≤ z)
    norm_num at hlow hm_lt
    omega

  -- 上限から、最小の積にさらに素因数を二つ以上掛けることはできない。
  have extras : i+j+k+l ≤ 1 := by
    by_contra h
    have hprod : 479^(i+j+k+l) ≤ P := by
      simp only [pow_add,P]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
        (Nat.pow_le_pow_left (by omega : 479 ≤ x) j))
        (Nat.pow_le_pow_left (by omega : 479 ≤ y) k))
        (Nat.pow_le_pow_left (by omega : 479 ≤ z) l)
    have hlP : 479^2 ≤ P := (Nat.pow_le_pow_right (by decide : 0 < 479)
      (by omega : 2 ≤ i+j+k+l)).trans hprod
    have hlm : 26325*479*1801*1801*1801 ≤ m := by
      dsimp [m]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 12609675 hxlo) hylo) hzlo
    have hln := Nat.mul_le_mul hlm hlP
    rw [← hn_eq] at hln
    norm_num at hln hn_lt
    omega

  have cx' := cxF.mul_right (cxt.pow_right (i+1))
  have cy' := (cyF.mul_right (cyt.pow_right (i+1))).mul_right (cyx.pow_right (j+1))
  have cz' := ((czF.mul_right (czt.pow_right (i+1))).mul_right (czx.pow_right (j+1))).mul_right
    (czy.pow_right (k+1))
  have hs : sigma 1 n = 52514*sigma 1 (479^(i+1))*sigma 1 (x^(j+1))*
      sigma 1 (y^(k+1))*sigma 1 (z^(l+1)) := by
    have hsft' : sigma 1 (26325*479^(i+1)) = 52514*sigma 1 (479^(i+1)) :=
      (isMultiplicative_sigma.map_mul_of_coprime (ctF.pow_left (i+1)).symm).trans
        (congrArg (· * sigma 1 (479^(i+1))) sigma_fixed)
    have hsx : sigma 1 (26325*479^(i+1)*x^(j+1)) =
        52514*sigma 1 (479^(i+1))*sigma 1 (x^(j+1)) :=
      (isMultiplicative_sigma.map_mul_of_coprime (cx'.pow_left (j+1)).symm).trans
        (congrArg (· * sigma 1 (x^(j+1))) hsft')
    have hsy : sigma 1 (26325*479^(i+1)*x^(j+1)*y^(k+1)) =
        52514*sigma 1 (479^(i+1))*sigma 1 (x^(j+1))*sigma 1 (y^(k+1)) :=
      (isMultiplicative_sigma.map_mul_of_coprime (cy'.pow_left (k+1)).symm).trans
        (congrArg (· * sigma 1 (y^(k+1))) hsx)
    exact (congrArg (sigma 1) hn_eq').trans
      ((isMultiplicative_sigma.map_mul_of_coprime (cz'.pow_left (l+1)).symm).trans
        (congrArg (· * sigma 1 (z^(l+1))) hsy))
  have hσeven : sigma 1 n % 2 = 0 := by rw [hs]; simp [Nat.mul_mod]
  have hn3 : (2*n) % 3 = 0 := by rw [hn_eq']; simp [Nat.mul_mod]
  have hsmod : sigma 1 n % 3 ≠ 2 := by
    by_cases ht : i = 0
    · rw [hs,ht]
      simp [sigma_prime pt, Nat.mul_mod]
    · have hi : i = 1 := by omega
      have hj : j = 0 := by omega
      have hk : k = 0 := by omega
      have hl : l = 0 := by omega
      have mx := prime_ne_mod_three px (by omega)
      have my := prime_ne_mod_three py (by omega)
      have mz := prime_ne_mod_three pz (by omega)
      have mx' : (x+1)%3 = 0 ∨ (x+1)%3 = 2 := by omega
      have my' : (y+1)%3 = 0 ∨ (y+1)%3 = 2 := by omega
      have mz' : (z+1)%3 = 0 ∨ (z+1)%3 = 2 := by omega
      rw [hs,hi,hj,hk,hl]
      apply residue_product
      · exact sigma_square_mod_three pt (by norm_num)
      · simpa only [Nat.zero_add,pow_one,sigma_prime px] using mx'
      · simpa only [Nat.zero_add,pow_one,sigma_prime py] using my'
      · simpa only [Nat.zero_add,pow_one,sigma_prime pz] using mz'
  let E := sigma 1 n - 2*n
  have hab := abundant_sigma weird
  have hE : E + 2*n = sigma 1 n := Nat.sub_add_cancel hab.le
  have hEeven : E % 2 = 0 := by omega
  have hE2 : E ≠ 2 := by
    intro he
    apply hsmod
    rw [← hE,he,Nat.add_mod,hn3]
  have hEpos : 0 < E := by dsimp [E]; omega

  let U := 26177*(479+1)*(x+1)*(y+1)*(z+1)
  have s0 := extend_from12 span_core (by decide) ctF pt (by decide)
  have s1 := extend_from12 s0 (by norm_num) cx px (by omega)
  have s2 := extend_from12 s1 (by positivity) cy py (by
    have h : 26177*(479+1) ≤ 26177*(479+1)*(x+1) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    omega)
  have s3 := extend_from12 s2 (by positivity) cz pz (by
    have h : 26177*(479+1)*1801 ≤ 26177*(479+1)*(x+1)*(y+1) :=
      (Nat.mul_le_mul_left _ (by omega : 1801 ≤ x+1)).trans
        (Nat.le_mul_of_pos_right _ (by positivity))
    omega)
  have hspan : SpanCovers n 12 U := span_mono_dvd s3 hmdvd hmle

  have hmU : m ≤ 2*U := by
    dsimp [m,U]
    calc
      _ ≤ (2*26177)*(479+1)*(x+1)*(y+1)*(z+1) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (by decide : 26325*479 ≤ (2*26177)*(479+1)) (by omega : x ≤ x+1))
          (by omega : y ≤ y+1)) (by omega : z ≤ z+1)
      _ = _ := by ring
  have cap (u r q : ℕ) (pr : r.Prime) (cp : r.Coprime u) (pu : 0 < u)
      (hr : 4 ≤ r) (eqm : m = u*r) (eqn : n = u*r^(q+1)) : E ≤ U := by
    have hh : sigma 1 (u*r^(q+1)) - 2*(u*r^(q+1)) < 2*u :=
      cap_excess u r q pr cp pu (eqn ▸ weird) (eqn ▸ hdef)
    have hEu : E < 2*u := by simpa [E,eqn] using hh
    have hu4 : 4*u ≤ m := by rw [eqm,mul_comm 4]; exact Nat.mul_le_mul_left u hr
    omega
  have cases : (i=0 ∧ j=0 ∧ k=0 ∧ l=0) ∨ (i=1 ∧ j=0 ∧ k=0 ∧ l=0) ∨
      (i=0 ∧ j=1 ∧ k=0 ∧ l=0) ∨ (i=0 ∧ j=0 ∧ k=1 ∧ l=0) ∨
      (i=0 ∧ j=0 ∧ k=0 ∧ l=1) := by omega
  have hcap : E ≤ U := by
    rcases cases with h|h|h|h|h
    · exact cap (26325*x*y*z) 479 0 pt
        (((ctF.mul_right cxt.symm).mul_right cyt.symm).mul_right czt.symm)
        (by positivity) (by decide) (by dsimp [m] <;> ring)
        (by rw [hn_eq']; obtain ⟨rfl,rfl,rfl,rfl⟩ := h; simp <;> ring)
    · exact cap (26325*x*y*z) 479 1 pt
        (((ctF.mul_right cxt.symm).mul_right cyt.symm).mul_right czt.symm)
        (by positivity) (by decide) (by dsimp [m] <;> ring)
        (by rw [hn_eq']; obtain ⟨rfl,rfl,rfl,rfl⟩ := h; simp <;> ring)
    · exact cap (26325*479*y*z) x 1 px
        ((cx.mul_right cyx.symm).mul_right czx.symm)
        (by positivity) (by omega) (by dsimp [m] <;> ring)
        (by rw [hn_eq']; obtain ⟨rfl,rfl,rfl,rfl⟩ := h; simp <;> ring)
    · exact cap (26325*479*x*z) y 1 py (cy.mul_right czy.symm)
        (by positivity) (by omega) (by dsimp [m] <;> ring)
        (by rw [hn_eq']; obtain ⟨rfl,rfl,rfl,rfl⟩ := h; simp <;> ring)
    · exact cap (26325*479*x*y) z 1 pz cz
        (by positivity) (by omega) (by dsimp [m] <;> ring)
        (by rw [hn_eq']; obtain ⟨rfl,rfl,rfl,rfl⟩ := h; simp <;> ring)

  by_cases hlarge : 12 ≤ E
  · obtain ⟨s,hs,hse⟩ := hspan E hlarge hcap
    exact weird_excess_not_sum weird s hs hse
  · obtain ⟨s,hs,hse⟩ := small_cover E (by omega)
    have hbase : 26325 ∣ m := ⟨479*x*y*z, by dsimp [m] <;> ring⟩
    have hbasele : 26325 ≤ m := by
      dsimp [m]
      exact ((Nat.le_mul_of_pos_right _ (by decide : 0 < 479)).trans
        (Nat.le_mul_of_pos_right _ px.pos)).trans
        ((Nat.le_mul_of_pos_right _ py.pos).trans (Nat.le_mul_of_pos_right _ pz.pos))
    apply weird_excess_not_sum weird s ?_ hse
    intro d hd
    obtain ⟨dv,lt⟩ := Nat.mem_properDivisors.mp (hs hd)
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans (dvd_trans dv hbase) hmdvd,lt.trans_le (hbasele.trans hmle)⟩
