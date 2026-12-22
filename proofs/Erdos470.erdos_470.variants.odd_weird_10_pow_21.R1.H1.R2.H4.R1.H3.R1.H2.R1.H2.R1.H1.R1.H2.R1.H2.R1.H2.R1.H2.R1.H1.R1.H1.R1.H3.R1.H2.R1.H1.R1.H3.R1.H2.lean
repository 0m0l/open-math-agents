import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @zy32tang
/-! Adapt the interval construction of #285336 to the prefix ending in 41.
   The proper divisors of 3493815 cover [31,3279914]. Adjoin 59 and the
   five remaining primes. The size cap bounds their product by 345^5,
   so AM-GM on their reciprocals ensures the radical is representable. -/

open Finset

namespace OddBox

def Covers (m R : ℕ) : Prop :=
  ∀ x : ℕ, 3493846 * R ≤ m+x → m+x ≤ 6773729 * R →
    ∃ s ⊆ m.properDivisors, ∑ i ∈ s, i = x

private def first : List ℕ := [1, 3, 5, 13, 15, 19, 23, 39, 41]

-- Descending order lets induction build the interval starting with the smallest divisors.
private def rest : List ℕ :=
  [1164605, 698763, 268755, 232921, 183885, 151905, 89585, 85215, 61295, 53751,
   50635, 36777, 30381, 28405, 17917, 17043, 14145, 12259, 11685, 10127,
   7995, 6555, 5681, 4715, 4485, 3895, 3705, 2829, 2665, 2337,
   2185, 1599, 1495, 1311, 1235, 943, 897, 779, 741, 615,
   533, 437, 345, 299, 285, 247, 205, 195, 123, 115,
   95, 69, 65, 57]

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
private lemma seed : ∀ x ∈ Icc 31 128, x ∈ subsetSums first := by
  decide +kernel

private def fits : List ℕ → Bool
  | [] => true
  | d :: ds => decide (d ≤ 98 + ds.sum) && fits ds

private lemma extend_interval (ds : List ℕ) (nd : (ds ++ first).Nodup) (ok : fits ds = true)
    (x : ℕ) (lo : 31 ≤ x) (hi : x ≤ 128 + ds.sum) :
    ∃ s ⊆ (ds ++ first).toFinset, ∑ i ∈ s, i = x := by
  induction ds generalizing x with
  | nil =>
    exact realize_subset first nd x (seed x (mem_Icc.mpr ⟨lo, by simpa using hi⟩))
  | cons d ds ih =>
    rw [List.cons_append, List.nodup_cons] at nd
    rw [fits, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [List.cons_append, List.toFinset_cons]
    by_cases bound : x ≤ 128 + ds.sum
    · obtain ⟨s, hs, eq⟩ := ih nd.2 ok.2 x lo bound
      exact ⟨s, hs.trans (subset_insert _ _), eq⟩
    · rw [List.sum_cons] at hi
      obtain ⟨s, hs, eq⟩ := ih nd.2 ok.2 (x-d) (by omega) (by omega)
      have ns : d ∉ s := fun h => nd.1 (List.mem_toFinset.mp (hs h))
      refine ⟨insert d s, insert_subset_insert d hs, ?_⟩
      rw [sum_insert ns, eq]
      omega

set_option maxRecDepth 2048 in
theorem base_cover : Covers 3493815 1 := by
  have valid : ∀ d ∈ rest ++ first, d ∣ 3493815 ∧ d < 3493815 := by decide +kernel
  have nodup : (rest ++ first).Nodup := by decide +kernel
  have ok : fits rest = true := by decide +kernel
  have total : 128 + rest.sum = 3279914 := by decide +kernel
  intro x lo hi
  obtain ⟨s, hs, eq⟩ := extend_interval rest nodup ok x (by omega) (by omega)
  exact ⟨s, fun d hd => Nat.mem_properDivisors.mpr (valid d (List.mem_toFinset.mp (hs hd))), eq⟩

theorem extend_cover {m R p : ℕ} (h : Covers m R) (hm : 0 < m)
    (lo : m ≤ 3493815 * R) (cp : p.Coprime m) (hp : p.Prime)
    (bound : p ≤ 500000) : Covers (m * p) (R * (p + 1)) := by
  intro x hx hx'
  let a := 3493846 * R
  let b := 6773729 * R
  let n := m * p + x
  have ma : m ≤ a := by unfold a; omega
  have width : a + p ≤ b := by unfold a b; omega
  have low : a + a * p ≤ n := by
    rw [← mul_assoc, mul_add, mul_one, add_comm] at hx
    exact hx
  have high : n ≤ b + b * p := by
    rw [← mul_assoc, mul_add, mul_one, add_comm _ (6773729 * R)] at hx'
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

private theorem shifted_prod (x : Fin 5 → ℝ) (hx : ∀ i, 0 < x i)
    (s : Finset (Fin 5)) :
    1 + ∑ i ∈ s, (x i)⁻¹ ≤ ∏ i ∈ s, (1 + (x i)⁻¹) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have h := (inv_pos.mpr (hx i)).le
    have hsum : 0 ≤ ∑ j ∈ s, (x j)⁻¹ :=
      sum_nonneg fun j _ => (inv_pos.mpr (hx j)).le
    exact le_trans (by linarith only [mul_nonneg h hsum])
      (mul_le_mul_of_nonneg_left ih (add_nonneg zero_le_one h))

private theorem mean_real (q : ℝ) (x : Fin 5 → ℝ)
    (lo : 59 ≤ q) (hi : q ≤ 59) (hx : ∀ i, 59 ≤ x i)
    (cap : 3493815 * (q * ∏ i, x i) < 10^21) :
    let R := (q+1) * ∏ i, (x i+1)
    let m := 3493815 * (q * ∏ i, x i)
    3493846 * R ≤ m+m ∧ m+m ≤ 6773729 * R := by
  have pos : ∀ i, 0 < x i := fun i => lt_of_lt_of_le (by norm_num) (hx i)
  have hp : 0 < ∏ i, x i := prod_pos fun i _ => pos i
  have hq : 0 < q := by linarith
  have hprod : ∏ i, x i ≤ 345^5 := by
    linarith only [cap, mul_le_mul_of_nonneg_right lo hp.le]
  -- AM-GM, applied to the five scaled reciprocals.
  have lower : 1 ≤ ∏ i, (345 * (x i)⁻¹) := by
    rw [prod_mul_distrib, prod_inv_distrib, prod_const, card_univ, Fintype.card_fin,
      ← div_eq_mul_inv, le_div_iff₀ hp, one_mul]
    exact hprod
  have am : 0 ≤ ∑ i, (345 * (x i)⁻¹ - 1) := by
    apply Real.one_le_exp_iff.mp
    rw [Real.exp_sum]
    refine lower.trans (prod_le_prod (fun i _ => mul_nonneg (by norm_num)
      (inv_pos.mpr (pos i)).le) ?_)
    intro i _
    simpa using Real.add_one_le_exp (345 * (x i)⁻¹ - 1)
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin] at am
  norm_num at am
  have ratios : (1+5/345 : ℝ) ≤ (∏ i, (x i+1)) / (∏ i, x i) := by
    rw [← prod_div_distrib]
    refine le_trans (by linarith only [am] : (1+5/345 : ℝ) ≤ 1 + ∑ i, (x i)⁻¹)
      ((shifted_prod x pos univ).trans_eq ?_)
    refine prod_congr rfl fun i _ => ?_
    rw [add_div, div_self (pos i).ne', one_div]
  have small : ∏ i, (x i+1) ≤ (60/59)^5 * ∏ i, x i := by
    have step : ∀ i, x i+1 ≤ 60/59 * x i := fun i => by linarith [hx i]
    have h := prod_le_prod (s := univ) (fun i _ => add_nonneg (pos i).le zero_le_one)
      (fun i _ => step i)
    simpa only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin] using h
  dsimp only
  constructor
  · have h := mul_le_mul (show q+1 ≤ 60/59*q by linarith) small
      (prod_nonneg fun i _ => add_nonneg (pos i).le zero_le_one) (by positivity)
    linarith only [h, mul_pos hq hp]
  · have h := mul_le_mul (show 60/59*q ≤ q+1 by linarith) ((le_div_iff₀ hp).mp ratios)
      (by positivity) (by positivity)
    linarith only [h, mul_pos hq hp]

theorem mean_bound (q a b c d e : ℕ) (hq : q = 59)
    (ha : 59 ≤ a) (hb : 59 ≤ b) (hc : 59 ≤ c) (hd : 59 ≤ d) (he : 59 ≤ e)
    (cap : 3493815 * (q*a*b*c*d*e) < 10^21) :
    let R := (q+1)*(a+1)*(b+1)*(c+1)*(d+1)*(e+1)
    let m := 3493815 * (q*a*b*c*d*e)
    3493846 * R ≤ m+m ∧ m+m ≤ 6773729 * R := by
  have lo : (59 : ℝ) ≤ q := by exact_mod_cast (show 59 ≤ q by omega)
  have hi : (q : ℝ) ≤ 59 := by exact_mod_cast (show q ≤ 59 by omega)
  let x : Fin 5 → ℝ := ![a,b,c,d,e]
  have hx : ∀ i, 59 ≤ x i := by
    intro i
    fin_cases i <;> simp [x] <;> assumption
  have hcap : 3493815 * ((q : ℝ) * ∏ i, x i) < 10^21 := by
    simp only [x, Fin.prod_univ_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Fin.prod_univ_zero, mul_one, ← mul_assoc]
    exact_mod_cast (by simpa only [← mul_assoc] using cap :
      3493815 * q * a * b * c * d * e < 10^21)
  have h := mean_real q x lo hi hx hcap
  simp [x, Fin.prod_univ_succ] at h
  simp only [mul_assoc]
  exact_mod_cast h

private theorem prod_low (l : List ℕ) (lo : ∀ p ∈ l, 59 ≤ p) :
    59 ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons,List.length_cons,pow_succ']
    exact Nat.mul_le_mul (lo a (by simp)) (ih fun p h => lo p (by simp [h]))

private theorem factors_small (l : List ℕ) (len : l.length = 6)
    (lo : ∀ p ∈ l, 59 ≤ p) (cap : 3493815 * l.prod < 10^21) :
    ∀ p ∈ l, p ≤ 500000 := by
  intro p hp
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hp
  have low := prod_low (u++v) (by
    intro q h
    apply lo
    simp only [List.mem_append,List.mem_cons] at *
    tauto)
  have sz : (u++v).length = 5 := by
    simp only [List.length_append,List.length_cons] at len ⊢
    omega
  rw [sz] at low
  have eq : (u++p::v).prod = p*(u++v).prod := by
    rw [List.prod_append,List.prod_cons,List.prod_append];ring
  rw [eq] at cap
  have := Nat.mul_le_mul_left p low
  norm_num at this cap
  omega

private theorem base_coprime {p : ℕ} (pr : p.Prime) (h : 59 ≤ p) :
    p.Coprime 3493815 := by
  have part (k : ℕ) (hk : 0 < k) (le : k ≤ 41) : p.Coprime k := by
    apply pr.coprime_iff_not_dvd.mpr
    intro dv
    have := Nat.le_of_dvd hk dv
    omega
  rw [show 3493815 = 3*5*13*19*23*41 by decide]
  repeat' first | apply Nat.Coprime.mul_right | exact part _ (by decide) (by decide)

private theorem support_cover (l : List ℕ) (pr : ∀ p ∈ l, p.Prime)
    (lo : ∀ p ∈ l, 59 ≤ p) (hi : ∀ p ∈ l, p ≤ 500000)
    (ord : l.Pairwise (· < ·)) :
    Covers (3493815*l.prod) ((l.map (·+1)).prod) ∧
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

private theorem fixed_prefix {slots : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (data : List.Forall₂ locked slots xs) (fixed : ∀ s ∈ slots, s.2.2 = true) :
    xs = slots.map (fun s => (s.1,s.2.1)) := by
  induction data with
  | nil => rfl
  | @cons s x slots xs h _ ih =>
    rw [List.map_cons, ih (fun t ht => fixed t (by simp [ht]))]
    exact congrArg (fun z => z :: slots.map (fun t => (t.1,t.2.1)))
      (show x = (s.1,s.2.1) from Prod.ext h.2.1.symm (h.2.2.2 (fixed s (by simp))).symm)

private theorem five_entries {α : Type} (l : List α) (h : l.length = 5) :
    ∃ a b c d e : α, l = [a,b,c,d,e] := by
  obtain ⟨a,l,rfl⟩ := List.exists_cons_of_length_eq_add_one h
  simp only [List.length_cons,Nat.succ.injEq] at h
  obtain ⟨b,l,rfl⟩ := List.exists_cons_of_length_eq_add_one h
  simp only [List.length_cons,Nat.succ.injEq] at h
  obtain ⟨c,l,rfl⟩ := List.exists_cons_of_length_eq_add_one h
  simp only [List.length_cons,Nat.succ.injEq] at h
  obtain ⟨d,l,rfl⟩ := List.exists_cons_of_length_eq_add_one h
  simp only [List.length_cons,Nat.succ.injEq] at h
  obtain ⟨e,l,rfl⟩ := List.exists_cons_of_length_eq_add_one h
  simp at h
  subst l
  exact ⟨a,b,c,d,e,rfl⟩

private theorem six_cover (q a b c d e : ℕ) (hq : q = 59)
    (pr : ∀ p ∈ [q,a,b,c,d,e], Nat.Prime p)
    (ord : [q,a,b,c,d,e].Pairwise (· < ·))
    (bound : 3493815 * [q,a,b,c,d,e].prod < 10^21) :
    Nat.Pseudoperfect (3493815 * [q,a,b,c,d,e].prod) := by
  have low (x) (hx : x ∈ [q,a,b,c,d,e]) : 59 ≤ x := by
    rcases List.mem_cons.mp hx with rfl | h
    · omega
    · have := (List.pairwise_cons.mp ord).1 x h
      omega
  have upper := factors_small _ rfl low bound
  obtain ⟨cover,pos,_⟩ := support_cover _ pr low upper ord
  refine ⟨Nat.mul_pos (by decide) pos, cover _ ?_ ?_⟩
  all_goals
    have eq : [q,a,b,c,d,e].prod = q*a*b*c*d*e := by
      simp only [List.prod_cons,List.prod_nil]; ring
    have eq' : ([q,a,b,c,d,e].map (·+1)).prod =
        (q+1)*(a+1)*(b+1)*(c+1)*(d+1)*(e+1) := by
      simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]; ring
    rw [eq] at bound
    rw [eq,eq']
    have both := mean_bound q a b c d e hq (low _ (by simp)) (low _ (by simp))
      (low _ (by simp)) (low _ (by simp)) (low _ (by simp)) bound
    first | exact both.1 | exact both.2

end OddBox

open OddBox

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2
  intro fitsBox closed xs ys data order
  obtain ⟨hx,hy,len⟩ := data
  obtain ⟨a,b,c,d,e,rfl⟩ := five_entries ys len
  obtain ⟨start,_,pa,_,ha,_,_,pb,_,hb,_,_,pc,_,hc,_,_,pd,_,hd,_,_,pe,_,he,_⟩ := hy
  change 75 ≤ a.1 at start
  let slots : List (ℕ × ℕ × Bool) :=
    [(3,1,true),(5,1,true),(13,1,true),(19,1,true),(23,1,true),(41,1,true),(59,1,true)]
  have hx' : List.Forall₂ locked slots xs := hx
  have base : xs = [(3,1),(5,1),(13,1),(19,1),(23,1),(41,1),(59,1)] :=
    fixed_prefix hx' (by simp [slots])
  have pr : ∀ p ∈ [59,a.1,b.1,c.1,d.1,e.1], Nat.Prime p := by
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl <;> first | assumption | decide
  have sort : [59,a.1,b.1,c.1,d.1,e.1].Pairwise (· < ·) := by
    have h := order.2.sublist (List.sublist_append_right xs [a,b,c,d,e])
    have g : [a.1,b.1,c.1,d.1,e.1].Pairwise (· < ·) :=
      (List.pairwise_map (f := Prod.fst)).mpr h
    refine List.pairwise_cons.mpr ⟨?_,g⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | tail
    · omega
    · have := (List.pairwise_cons.mp g).1 z tail
      omega
  subst xs
  intro n cap weird _
  have dv : 3493815 * [59,a.1,b.1,c.1,d.1,e.1].prod ∣ n := by
    unfold n
    rw [List.map_append,List.prod_append]
    change 3493815 * (59 * [a.1,b.1,c.1,d.1,e.1].prod) ∣
      (3493815 * 59) * ([a,b,c,d,e].map (fun x => x.1 ^ x.2)).prod
    rw [← mul_assoc]
    apply Nat.mul_dvd_mul_left
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    exact mul_dvd_mul (dvd_pow_self _ ha.ne')
      (mul_dvd_mul (dvd_pow_self _ hb.ne') (mul_dvd_mul (dvd_pow_self _ hc.ne')
        (mul_dvd_mul (dvd_pow_self _ hd.ne') (mul_dvd_mul (dvd_pow_self _ he.ne') dvd_rfl))))
  have pos : 0 < n := by
    by_contra! hn
    have hz : n = 0 := by omega
    have ab := weird.1
    rw [hz] at ab
    simp [Nat.Abundant] at ab
  have bound := lt_of_le_of_lt (Nat.le_of_dvd pos dv) cap
  exact weird.2 (OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1.pp_of_dvd dv pos
    (six_cover 59 _ _ _ _ _ rfl pr sort bound))
