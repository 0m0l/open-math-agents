import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @zy32tang
/- Adapt the interval construction in #285336 to the prime power 19².
   Start with a divisor of size 1619085, keeping the specified exponents.
   Below the cutoff 61, use the first free prime separately. The other
   six have geometric mean at most 163. AM-GM on their reciprocals
   bounds the growth of the divisor-sum interval from below. -/

open Finset

namespace OddBox

def Covers (m R : ℕ) : Prop :=
  ∀ x : ℕ, 1619135 * R ≤ m+x → m+x ≤ 3072334 * R →
    ∃ s ⊆ m.properDivisors, ∑ i ∈ s, i = x

private def first : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 57, 65]

-- Descending order lets induction build the interval starting with the smallest divisors.
private def rest : List ℕ :=
  [539695, 323817, 124545, 107939, 85215, 70395, 41515, 28405, 24909,
   23465, 17043, 14079, 8303, 6555, 5681, 5415, 4693, 4485,
   3705, 2185, 1805, 1495, 1311, 1235, 1083, 897, 741,
   437, 361, 345, 299, 285, 247, 195, 115, 95,
   69]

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
    rw [List.toFinset_cons]
    rw [subsetSums, List.mem_append] at hx
    rcases hx with h | h
    · obtain ⟨s, hs, eq⟩ := ih hn x h
      exact ⟨s, hs.trans (subset_insert _ _), eq⟩
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
      obtain ⟨s, hs, eq⟩ := ih hn y hy
      have ns : d ∉ s := fun h => fresh (List.mem_toFinset.mp (hs h))
      exact ⟨insert d s, insert_subset_insert d hs, by rw [sum_insert ns, eq]⟩

set_option maxRecDepth 2048 in
private lemma seed : ∀ x ∈ Icc 50 190, x ∈ subsetSums first := by
  decide +kernel

private def fits : List ℕ → Bool
  | [] => true
  | d :: ds => decide (d ≤ 141 + ds.sum) && fits ds

private lemma extend_interval (ds : List ℕ) (nd : (ds ++ first).Nodup) (ok : fits ds = true)
    (x : ℕ) (lo : 50 ≤ x) (hi : x ≤ 190 + ds.sum) :
    ∃ s ⊆ (ds ++ first).toFinset, ∑ i ∈ s, i = x := by
  induction ds generalizing x with
  | nil =>
    exact realize_subset first nd x (seed x (mem_Icc.mpr ⟨lo, by simpa using hi⟩))
  | cons d ds ih =>
    rw [List.cons_append, List.nodup_cons] at nd
    rw [fits, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [List.cons_append, List.toFinset_cons]
    by_cases bound : x ≤ 190 + ds.sum
    · obtain ⟨s, hs, eq⟩ := ih nd.2 ok.2 x lo bound
      exact ⟨s, hs.trans (subset_insert _ _), eq⟩
    · rw [List.sum_cons] at hi
      obtain ⟨s, hs, eq⟩ := ih nd.2 ok.2 (x-d) (by omega) (by omega)
      have ns : d ∉ s := fun h => nd.1 (List.mem_toFinset.mp (hs h))
      refine ⟨insert d s, insert_subset_insert d hs, ?_⟩
      rw [sum_insert ns, eq]
      omega

set_option maxRecDepth 2048 in
theorem base_cover : Covers 1619085 1 := by
  have valid : ∀ d ∈ rest ++ first, d ∣ 1619085 ∧ d < 1619085 := by decide +kernel
  have nodup : (rest ++ first).Nodup := by decide +kernel
  have ok : fits rest = true := by decide +kernel
  have total : 190 + rest.sum = 1453249 := by decide +kernel
  intro x lo hi
  obtain ⟨s, hs, eq⟩ := extend_interval rest nodup ok x (by omega) (by omega)
  exact ⟨s, fun d hd => Nat.mem_properDivisors.mpr (valid d (List.mem_toFinset.mp (hs hd))), eq⟩

theorem extend_cover {m R p : ℕ} (h : Covers m R) (hm : 0 < m)
    (lo : m ≤ 1619085 * R) (cp : p.Coprime m) (hp : p.Prime)
    (bound : p ≤ 500000) : Covers (m * p) (R * (p + 1)) := by
  intro x hx hx'
  let a := 1619135 * R
  let b := 3072334 * R
  let n := m * p + x
  have ma : m ≤ a := by unfold a; omega
  have width : a + p ≤ b := by unfold a b; omega
  have low : a + a * p ≤ n := by
    rw [← mul_assoc, mul_add, mul_one, add_comm] at hx
    exact hx
  have high : n ≤ b + b * p := by
    rw [← mul_assoc, mul_add, mul_one, add_comm _ (3072334 * R)] at hx'
    exact hx'
  -- Choose a scaled term in the original interval with a remainder in the same interval.
  let Z := min b ((n - a) / p)
  have aZ : a ≤ Z := le_min (by omega) ((Nat.le_div_iff_mul_le hp.pos).mpr (by omega))
  have Zb : Z ≤ b := min_le_left _ _
  have lower : a + Z * p ≤ n := by
    have hz : Z * p ≤ n - a := (Nat.le_div_iff_mul_le hp.pos).mp (min_le_right _ _)
    omega
  have upper : n ≤ b + Z * p := by
    unfold Z
    rcases le_total b ((n - a) / p) with hz | hz
    · rw [min_eq_left hz]
      exact high
    · rw [min_eq_right hz]
      have hd := Nat.mod_add_div (n - a) p
      rw [mul_comm p] at hd
      have := Nat.mod_lt (n - a) hp.pos
      omega
  let y := n - Z * p - m
  let z := Z - m
  have hy : a ≤ m + y ∧ m + y ≤ b := by unfold y; omega
  have hz : m + z = Z := by unfold z; omega
  have total : m + y + p * z = x := by
    have e : m + y + Z * p = m * p + x := by unfold y n; omega
    rw [← hz, add_mul, mul_comm z p] at e
    omega
  obtain ⟨A, hA, sumA⟩ := h y hy.1 hy.2
  obtain ⟨B, hB, sumB⟩ := h z (hz.symm ▸ aZ) (hz.symm ▸ Zb)
  have dm (i : ℕ) (hi : i ∈ insert m A) : i ∣ m := by
    rcases mem_insert.mp hi with rfl | hmem
    · exact dvd_rfl
    exact (Nat.mem_properDivisors.mp (hA hmem)).1
  have dis : Disjoint (insert m A) (B.image (fun i => p * i)) := by
    refine disjoint_left.mpr ?_
    intro i hi hi'
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi'
    exact hp.coprime_iff_not_dvd.mp cp (dvd_trans (dvd_mul_right p j) (dm _ hi))
  refine ⟨insert m A ∪ B.image (fun i => p * i), ?_, ?_⟩
  · intro i hi
    apply Nat.mem_properDivisors.mpr
    rcases mem_union.mp hi with hi | hi
    · have d := dm i hi
      refine ⟨dvd_mul_of_dvd_left d _, (Nat.le_of_dvd hm d).trans_lt ?_⟩
      simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hm
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
      obtain ⟨d, lt⟩ := Nat.mem_properDivisors.mp (hB hj)
      rw [mul_comm m p]
      exact ⟨mul_dvd_mul_left p d, Nat.mul_lt_mul_of_pos_left lt hp.pos⟩
  · have ha : m ∉ A := fun hmem => (Nat.mem_properDivisors.mp (hA hmem)).2.false
    have inj : Function.Injective (fun i : ℕ => p * i) :=
      fun _ _ he => Nat.eq_of_mul_eq_mul_left hp.pos he
    rw [sum_union dis, sum_insert ha, sumA, sum_image inj.injOn, ← Finset.mul_sum, sumB]
    exact total

private theorem shifted_prod (s : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ i ∈ s, 0 < x i) :
    1 + ∑ i ∈ s, (x i)⁻¹ ≤ ∏ i ∈ s, (1 + (x i)⁻¹) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have h := (inv_pos.mpr (hx i (mem_insert_self _ _))).le
    have pos : ∀ j ∈ s, 0 < x j := fun j hj => hx j (mem_insert_of_mem hj)
    have hsum : 0 ≤ ∑ j ∈ s, (x j)⁻¹ :=
      sum_nonneg fun j hj => (inv_pos.mpr (pos j hj)).le
    exact le_trans (by linarith only [mul_nonneg h hsum])
      (mul_le_mul_of_nonneg_left (ih pos) (add_nonneg zero_le_one h))

private theorem mean_real (q : ℝ) (ql : 33 ≤ q) (qu : q ≤ 60) (s : Finset ℕ) (len : s.card = 6) (x : ℕ → ℝ)
    (hx : ∀ i ∈ s, 33 ≤ x i) (cap : 1619085 * (q * ∏ i ∈ s, x i) < 10^21) :
    let R := (q+1) * ∏ i ∈ s, (x i+1)
    let m := 1619085 * (q * ∏ i ∈ s, x i)
    1619135 * R ≤ m+m ∧ m+m ≤ 3072334 * R := by
  have pos : ∀ i ∈ s, 0 < x i := fun i hi => lt_of_lt_of_le (by norm_num) (hx i hi)
  have hp : 0 < ∏ i ∈ s, x i := prod_pos pos
  have hprod : ∏ i ∈ s, x i ≤ 163^6 := by
    linarith only [cap, mul_le_mul_of_nonneg_right ql hp.le]
  -- AM-GM on the scaled reciprocals.
  have lower : 1 ≤ ∏ i ∈ s, (163 * (x i)⁻¹) := by
    rw [prod_mul_distrib, prod_inv_distrib, prod_const, len,
      ← div_eq_mul_inv, le_div_iff₀ hp, one_mul]
    exact hprod
  have am : 0 ≤ ∑ i ∈ s, (163 * (x i)⁻¹ - 1) := by
    apply Real.one_le_exp_iff.mp
    rw [Real.exp_sum]
    refine lower.trans (prod_le_prod (fun i hi => mul_nonneg (by norm_num)
      (inv_pos.mpr (pos i hi)).le) ?_)
    intro i _
    simpa using Real.add_one_le_exp (163 * (x i)⁻¹ - 1)
  rw [sum_sub_distrib, ← mul_sum, sum_const, len] at am
  norm_num at am
  have ratios : (1+6/163 : ℝ) ≤ (∏ i ∈ s, (x i+1)) / (∏ i ∈ s, x i) := by
    rw [← prod_div_distrib]
    refine le_trans (by linarith only [am] : (1+6/163 : ℝ) ≤ 1 + ∑ i ∈ s, (x i)⁻¹)
      ((shifted_prod s x pos).trans_eq ?_)
    refine prod_congr rfl fun i hi => ?_
    rw [add_div, div_self (pos i hi).ne', one_div]
  have small : ∏ i ∈ s, (x i+1) ≤ (34/33)^6 * ∏ i ∈ s, x i := by
    have step : ∀ i ∈ s, x i+1 ≤ 34/33 * x i := fun i hi => by linarith [hx i hi]
    have h := prod_le_prod (s := s) (fun i hi => add_nonneg (pos i hi).le zero_le_one) step
    simpa only [prod_mul_distrib, prod_const, len] using h
  dsimp only
  constructor
  · have h := mul_le_mul (show q+1 ≤ 34/33*q by linarith) small
      (prod_nonneg fun i hi => add_nonneg (pos i hi).le zero_le_one) (by positivity)
    linarith only [h, mul_pos (show 0 < q by linarith) hp]
  · have h := mul_le_mul (show 61/60*q ≤ q+1 by linarith) ((le_div_iff₀ hp).mp ratios)
      (by positivity) (by positivity)
    linarith only [h, mul_pos (show 0 < q by linarith) hp]

private theorem mean_bound (q : ℕ) (ql : 33 ≤ q) (qu : q ≤ 60) (l : List ℕ) (len : l.length = 6) (nd : l.Nodup)
    (lo : ∀ p ∈ l, 33 ≤ p) (cap : 1619085 * (q*l.prod) < 10^21) :
    let R := (q+1) * (l.map (·+1)).prod
    let m := 1619085 * (q*l.prod)
    1619135 * R ≤ m+m ∧ m+m ≤ 3072334 * R := by
  have hprod : (∏ i ∈ l.toFinset, i) = l.prod := by
    simpa using List.prod_toFinset id nd
  have hs : l.toFinset.card = 6 := (List.toFinset_card_of_nodup nd).trans len
  have low : ∀ i ∈ l.toFinset, (33 : ℝ) ≤ i := by
    intro i hi
    exact_mod_cast lo i (List.mem_toFinset.mp hi)
  have cap' : (1619085 : ℝ) * (q * ∏ i ∈ l.toFinset, (i : ℝ)) < 10^21 := by
    rw [← hprod] at cap
    have eq : (∏ i ∈ l.toFinset, (i : ℝ)) = ((∏ i ∈ l.toFinset, i : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
    rw [eq]
    exact_mod_cast cap
  have h := mean_real q (by exact_mod_cast ql) (by exact_mod_cast qu) l.toFinset hs (fun i => (i : ℝ)) low cap'
  dsimp only at h ⊢
  rw [← hprod, ← List.prod_toFinset (fun i : ℕ => i+1) nd]
  have eq : (∏ i ∈ l.toFinset, (i : ℝ)) = ((∏ i ∈ l.toFinset, i : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
  have eq' : (∏ i ∈ l.toFinset, ((i : ℝ)+1)) = ((∏ i ∈ l.toFinset, (i+1) : ℕ) : ℝ) := by
    simp only [Nat.cast_prod,Nat.cast_add,Nat.cast_one]
  rw [eq,eq'] at h
  exact_mod_cast h

private theorem prod_low (l : List ℕ) (lo : ∀ p ∈ l, 33 ≤ p) :
    33 ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (lo a (by simp)) (ih fun p h => lo p (by simp [h]))

private theorem factors_small (l : List ℕ) (len : l.length = 7)
    (lo : ∀ p ∈ l, 33 ≤ p) (cap : 1619085 * l.prod < 10^21) :
    ∀ p ∈ l, p ≤ 500000 := by
  intro p hp
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hp
  have low := prod_low (u++v) (by
    intro q h
    apply lo
    simp only [List.mem_append,List.mem_cons] at *
    tauto)
  have sz : (u++v).length = 6 := by
    simp only [List.length_append,List.length_cons] at len ⊢
    omega
  rw [sz] at low
  have eq : (u++p::v).prod = p*(u++v).prod := by
    rw [List.prod_append,List.prod_cons,List.prod_append];ring
  rw [eq] at cap
  have := Nat.mul_le_mul_left p low
  norm_num at this cap
  omega

private theorem base_coprime {p : ℕ} (pr : p.Prime) (h : 33 ≤ p) :
    p.Coprime 1619085 := by
  have part (k : ℕ) (hk : 0 < k) (le : k ≤ 23) : p.Coprime k := by
    apply pr.coprime_iff_not_dvd.mpr
    intro dv
    have := Nat.le_of_dvd hk dv
    omega
  rw [show 1619085 = 3*5*13*19*19*23 by decide]
  repeat' first | apply Nat.Coprime.mul_right | exact part _ (by decide) (by decide)

private theorem support_cover (l : List ℕ) (pr : ∀ p ∈ l, p.Prime)
    (lo : ∀ p ∈ l, 33 ≤ p) (hi : ∀ p ∈ l, p ≤ 500000)
    (ord : l.Pairwise (· < ·)) :
    Covers (1619085*l.prod) ((l.map (·+1)).prod) ∧
      0 < l.prod ∧ l.prod ≤ (l.map (·+1)).prod := by
  induction l with
  | nil => simpa using base_cover
  | cons p l ih =>
    have pp := pr p (by simp)
    obtain ⟨greater,order⟩ := List.pairwise_cons.mp ord
    obtain ⟨cover,pos,small⟩ := ih (fun x hx => pr x (by simp [hx]))
      (fun x hx => lo x (by simp [hx])) (fun x hx => hi x (by simp [hx])) order
    have pl : p.Coprime l.prod := by
      apply Nat.coprime_list_prod_right_iff.mpr
      intro x hx
      exact (Nat.coprime_primes pp (pr x (by simp [hx]))).mpr (greater x hx).ne
    have cop := (base_coprime pp (lo p (by simp))).mul_right pl
    have step := extend_cover cover (by positivity) (Nat.mul_le_mul_left _ small)
      cop pp (hi p (by simp))
    simp only [List.prod_cons,List.map_cons]
    refine ⟨?_,Nat.mul_pos pp.pos pos,Nat.mul_le_mul (Nat.le_succ p) small⟩
    rw [Nat.mul_comm p l.prod, ← Nat.mul_assoc, Nat.mul_comm (p+1)]
    exact step

private def locked (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) :=
  x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

private theorem prefix_dvd {slots : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (data : List.Forall₂ locked slots xs) :
    (slots.map fun s => s.1 ^ s.2.1).prod ∣ (xs.map fun x => x.1 ^ x.2).prod := by
  induction data with
  | nil => exact dvd_rfl
  | @cons s x slots xs h _ ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [h.2.1]
    exact mul_dvd_mul (pow_dvd_pow _ h.2.2.1) ih

private theorem tail_data (ys : List (ℕ × ℕ)) (cut : ℕ)
    (h : (ys.foldr (fun x (rest : ℕ → Prop) p =>
      p ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ => True)) cut) :
    (∀ p ∈ ys.map Prod.fst, cut ≤ p ∧ p.Prime) ∧
    (ys.map Prod.fst).prod ∣ (ys.map fun x => x.1 ^ x.2).prod := by
  induction ys generalizing cut with
  | nil => simp
  | cons a ys ih =>
    obtain ⟨start,_,pr,_,pos,tail⟩ := h
    obtain ⟨bound,dv⟩ := ih _ tail
    simp only [List.map_cons, List.prod_cons]
    refine ⟨?_,mul_dvd_mul (dvd_pow_self _ pos.ne') dv⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hs
    · exact ⟨start,pr⟩
    obtain ⟨l,r⟩ := bound p hs
    exact ⟨by omega,r⟩

private theorem tail_cover (l : List ℕ) (len : l.length = 7)
    (fst : ∃ a t, l = a :: t ∧ a ≤ 60)
    (pr : ∀ p ∈ l, Nat.Prime p) (ord : l.Pairwise (· < ·))
    (low : ∀ p ∈ l, 33 ≤ p) (bound : 1619085 * l.prod < 10^21) :
    Nat.Pseudoperfect (1619085 * l.prod) := by
  have upper := factors_small l len low bound
  obtain ⟨cover,pos,_⟩ := support_cover l pr low upper ord
  have nd : l.Nodup := ord.imp (fun h => ne_of_lt h)
  refine ⟨Nat.mul_pos (by decide) pos, cover _ ?_ ?_⟩
  all_goals
    obtain ⟨q,t,rfl,upperQ⟩ := fst
    have both := mean_bound q (low q (by simp)) upperQ t (Nat.succ.inj len)
      (List.nodup_cons.mp nd).2 (fun p hp => low p (List.mem_cons_of_mem _ hp)) bound
    first | exact both.1 | exact both.2

end OddBox

open OddBox

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H1
  intro fitsBox closed high xs ys data order n cap weird deficient
  obtain ⟨hx,hy,len⟩ := data
  have first : ∃ a t, ys.map Prod.fst = a :: t ∧ a ≤ 60 := by
    obtain ⟨u,t,rfl⟩ := List.exists_cons_of_length_eq_add_one len
    by_cases big : 61 ≤ u.1
    · exfalso
      exact high xs (u::t) ⟨hx,⟨big,hy.2⟩,len⟩ order cap weird deficient
    · exact ⟨u.1,t.map Prod.fst,rfl,by omega⟩
  let slots : List (ℕ × ℕ × Bool) := [(3,1,true),(5,1,true),(13,1,true),(19,2,true),(23,1,true)]
  have hx' : List.Forall₂ locked slots xs := hx
  have left : 1619085 ∣ (xs.map fun x => x.1 ^ x.2).prod := prefix_dvd hx'
  obtain ⟨tail,right⟩ := tail_data ys 33 hy
  let l := ys.map Prod.fst
  have sz : l.length = 7 := by simpa [l] using len
  have pr : ∀ p ∈ l, Nat.Prime p := fun p hp => (tail p hp).2
  have low : ∀ p ∈ l, 33 ≤ p := fun p hp => (tail p hp).1
  have sort : l.Pairwise (· < ·) :=
    (List.pairwise_map (f := Prod.fst)).mpr (order.2.sublist (List.sublist_append_right xs ys))
  have dv : 1619085 * l.prod ∣ n := by
    unfold n
    rw [List.map_append,List.prod_append]
    exact mul_dvd_mul left right
  have pos : 0 < n := by
    by_contra! hn
    have hz : n = 0 := by omega
    have ab := weird.1
    rw [hz] at ab
    simp [Nat.Abundant] at ab
  have bound := lt_of_le_of_lt (Nat.le_of_dvd pos dv) cap
  exact weird.2 (OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1.pp_of_dvd dv pos
    (tail_cover l sz first pr sort low bound))
