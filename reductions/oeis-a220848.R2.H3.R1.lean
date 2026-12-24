import OMAReductions.R_oeis_a220848_R2

/-!
For all positive m and n with twice as many divisors of m as of n, the sums of
the successive divisor products of m and n are different (OEIS A220848).
The result applies regardless of which input is larger. The two remaining
hypotheses restrict the high-divisor inverse problem to ratios below and above two.

Author: @PythonProgrammer77. Jaroslav Krizek proposed the injectivity conjecture.
The registered statement is by @mradon1337. We use @intellicoins1's verified
inverse reconstruction and finite theorem, including the product and peeling
bounds credited to @tongjingqi. The three-term tail estimates, uniform
integer-square comparison and doubled-divisor conclusion are proved below.
Source: https://github.com/lefttosolve2/open-math-agents/blob/0fb2378a7802556daa5e27631ebd99891498866c/reductions/oeis-a220848.R2.lean
Source: https://github.com/lefttosolve2/open-math-agents/pull/103238
-/


namespace DivisorSearch
open Finset OMA.S_oeis_a220848

-- Adapted from PythonProgrammer77's finite-list prefix-product argument, desk note 2402616.
theorem eval_fold {m : ℕ} {ds : List ℕ} (hd : m.divisors = ds.toFinset)
    (hs : ds.Pairwise (· < ·)) : a m = ds.foldr (fun d r => d*(1+r)) 0 := by
  let total (S : Finset ℕ) := ∑ d ∈ S, ∏ e ∈ S.filter (· ≤ d), e
  have prepend (p : ℕ) (S : Finset ℕ) (low : ∀ d ∈ S, p < d) :
      total (insert p S) = p*(1+total S) := by
    have hn : p ∉ S := fun hp => (lt_irrefl p) (low p hp)
    have hem : S.filter (· ≤ p) = ∅ := by
      ext d
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      exact fun hd => not_le.mpr (low d hd)
    dsimp only [total]
    rw [sum_insert hn]
    simp only [Finset.filter_insert, le_refl, ite_true, hem,
      Finset.prod_insert (Finset.notMem_empty _), Finset.prod_empty, mul_one]
    rw [mul_add, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro d hd
    rw [if_pos (le_of_lt (low d hd)), Finset.prod_insert]
    exact fun he => hn (Finset.mem_filter.mp he).1
  change total m.divisors = _
  rw [hd]
  clear hd
  induction ds with
  | nil => simp [total]
  | cons d ds ih =>
    obtain ⟨low, tail⟩ := List.pairwise_cons.mp hs
    rw [List.toFinset_cons, prepend d _ (by simpa using low), ih tail, List.foldr_cons]

end DivisorSearch

namespace DivisorSearch

private theorem all_products {n : ℕ} {L : List (ℕ × ℕ)}
    (h : ∀ x ∈ L, x.1 * x.2 = n) :
    List.Forall₂ (fun x y => x * y = n) (L.map Prod.fst) (L.map Prod.snd) := by
  induction L with
  | nil => exact .nil
  | cons z zs ih =>
    exact .cons (h z (by simp)) (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem sorted_factors (n : ℕ) : ∃ ds : List ℕ,
    n.divisors = ds.toFinset ∧ ds.Pairwise (· < ·) ∧ ds.length = n.divisors.card ∧
      List.Forall₂ (fun x y => x * y = n) ds ds.reverse := by
  let L := n.divisorsAntidiagonalList
  let ds := L.map Prod.fst
  have hs : ds.Pairwise (· < ·) := Nat.sortedLT_map_fst_divisorsAntidiagonalList.pairwise
  have hd : ds.toFinset = n.divisors := by
    ext a
    change a ∈ (n.divisorsAntidiagonalList.map Prod.fst).toFinset ↔ _
    rw [List.mem_toFinset, List.mem_map, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨u,v⟩, hu, rfl⟩
      obtain ⟨hprod, hn⟩ := Nat.mem_divisorsAntidiagonalList.mp hu
      exact ⟨⟨v,hprod.symm⟩,hn⟩
    · rintro ⟨⟨v,hv⟩, hn⟩
      exact ⟨(a,v), Nat.mem_divisorsAntidiagonalList.mpr ⟨hv.symm,hn⟩, rfl⟩
  have hrev : ds.reverse = L.map Prod.snd := by
    rw [show ds = L.map Prod.fst from rfl, ← List.map_reverse]
    simp [L, Nat.reverse_divisorsAntidiagonalList, List.map_map, Function.comp_def]
  refine ⟨ds, hd.symm, hs, ?_, ?_⟩
  · rw [← hd, List.toFinset_card_of_nodup hs.nodup]
  · rw [hrev]
    exact all_products (fun _ h => (Nat.mem_divisorsAntidiagonalList.mp h).1)

private theorem first_factor {n x : ℕ} {xs : List ℕ} (hn : n ≠ 0)
    (hd : n.divisors = (x :: xs).toFinset) (hs : (x :: xs).Pairwise (· < ·)) : x = 1 := by
  have hx : x ∈ n.divisors := by rw [hd]; simp
  have hp := Nat.pos_of_mem_divisors hx
  have ho := Nat.one_mem_divisors.mpr hn
  rw [hd, List.mem_toFinset, List.mem_cons] at ho
  rcases ho with h | h
  · exact h.symm
  · have := (List.pairwise_cons.mp hs).1 1 h
    omega

private theorem first_two_nontrivial {m s t : ℕ} {xs : List ℕ} (hm : m ≠ 0)
    (hd : m.divisors = (1 :: s :: t :: xs).toFinset)
    (hs : (1 :: s :: t :: xs).Pairwise (· < ·)) :
    s = m.minFac ∧ ∀ d, d ∣ m → s < d → t ≤ d := by
  have h1 := (List.pairwise_cons.mp hs).1 s (by simp)
  have ss := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2)
  have st := ss.1 t (by simp)
  have tt := (List.pairwise_cons.mp ss.2).1
  have hsd : s ∈ m.divisors := by rw [hd]; simp
  have hm1 : m ≠ 1 := by
    intro e
    rw [e] at hsd
    simp [show s ≠ 1 by omega] at hsd
  have hmin := (Nat.minFac_prime hm1).two_le
  have hminmem := Nat.mem_divisors.mpr ⟨Nat.minFac_dvd m, hm⟩
  rw [hd, List.mem_toFinset, List.mem_cons, List.mem_cons, List.mem_cons] at hminmem
  constructor
  · apply le_antisymm _ (Nat.minFac_le_of_dvd h1 <| Nat.dvd_of_mem_divisors hsd)
    rcases hminmem with e | e | e | h
    · omega
    · omega
    · omega
    · exact le_of_lt (ss.1 _ (List.mem_cons_of_mem _ h))
  · intro d hdm hds
    have hmem := Nat.mem_divisors.mpr ⟨hdm, hm⟩
    rw [hd, List.mem_toFinset, List.mem_cons, List.mem_cons, List.mem_cons] at hmem
    rcases hmem with e | e | e | h
    · omega
    · omega
    · omega
    · exact le_of_lt (tt _ h)

theorem ordered_leading_three {n : ℕ} (hc : 3 ≤ n.divisors.card) :
    ∃ s t : ℕ, ∃ xs : List ℕ,
      n.divisors = (1::s::t::xs).toFinset ∧ (1::s::t::xs).Pairwise (· < ·) ∧
      List.Forall₂ (fun x y => x*y=n) (1::s::t::xs) (1::s::t::xs).reverse ∧
        s=n.minFac ∧ ∀ d, d∣n → s<d → t≤d := by
  have hn : n ≠ 0 := by rintro rfl; simp at hc
  obtain ⟨ds,hd,hs,hl,hp⟩ := sorted_factors n
  obtain ⟨x,L,rfl⟩ := List.exists_cons_of_length_pos (l := ds) (by omega)
  obtain ⟨s,L',rfl⟩ := List.exists_cons_of_length_pos (l := L) (by simp at hl; omega)
  obtain ⟨t,xs,rfl⟩ := List.exists_cons_of_length_pos (l := L') (by simp at hl; omega)
  have hx := first_factor hn hd hs
  subst x
  exact ⟨s,t,xs,hd,hs,hp,first_two_nontrivial hn hd hs⟩

end DivisorSearch

namespace DivisorSearch

/-- For every integer with at least seven divisors, the two least nontrivial divisors
have product at most its two-thirds power. The minimality condition also allows a smaller `t`. -/
theorem small_divisor_product {m s t : ℕ} (hc : 7 ≤ m.divisors.card)
    (hs : s = m.minFac) (hthird : ∀ d : ℕ, d ∣ m → s < d → t ≤ d) :
    (s * t) ^ 3 ≤ m ^ 2 := by
  have hm : 0 < m := by
    by_contra! h
    have hz : m = 0 := by omega
    simp [hz] at hc
  have hmOne : m ≠ 1 := by rintro rfl; simp at hc
  have hp : s.Prime := hs.symm ▸ Nat.minFac_prime hmOne
  have hsDiv : s ∣ m := hs.symm ▸ Nat.minFac_dvd m
  let e := m.factorization s
  let b := ordCompl[s] m
  have he : 0 < e := hp.factorization_pos_of_dvd hm.ne' hsDiv
  have hb : 0 < b := Nat.ordCompl_pos s hm.ne'
  have hcop : s.Coprime b := Nat.coprime_ordCompl hp hm.ne'
  have heq : s ^ e * b = m := Nat.ordProj_mul_ordCompl_eq_self m s
  have hcard := (hcop.pow_left e).card_divisors_mul
  rw [heq, Nat.divisors_prime_pow hp] at hcard
  simp only [Finset.card_map, Finset.card_range] at hcard
  have hbd : b ∣ m := Nat.ordCompl_dvd m s
  have hbMin (h1 : b ≠ 1) : s < b.minFac := by
    have hq := Nat.minFac_prime h1
    have hqb := Nat.minFac_dvd b
    have sq : s ≤ b.minFac := hs ▸ Nat.minFac_le_of_dvd hq.two_le (hqb.trans hbd)
    exact lt_of_le_of_ne sq (by intro eq; rw [← eq] at hqb; exact (hp.coprime_iff_not_dvd.mp hcop) hqb)
  by_cases heSmall : e ≤ 2
  · have hcb : 3 ≤ b.divisors.card := by
      by_contra! low
      have up : (e + 1) * b.divisors.card ≤ 3 * 2 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hbOne : b ≠ 1 := by intro h; simp [h] at hcb
    have hbNot : ¬ b.Prime := by
      intro h
      rw [h.divisors] at hcb
      simp [Ne.symm h.ne_one] at hcb
    let q := b.minFac
    have hsq : s < q := hbMin hbOne
    have ht : t ≤ q := hthird q ((Nat.minFac_dvd b).trans hbd) hsq
    have hq2 : q ^ 2 ≤ b := Nat.minFac_sq_le_self hb hbNot
    have hsp : s ≤ s ^ e := by simpa using Nat.pow_le_pow_right hp.pos (show 1 ≤ e by omega)
    calc
      (s * t) ^ 3 = s ^ 2 * (t ^ 3 * s) := by ring
      _ ≤ s ^ 2 * (q ^ 3 * q) := by gcongr
      _ = (s * q ^ 2) ^ 2 := by ring
      _ ≤ (s ^ e * b) ^ 2 := by gcongr
      _ = m ^ 2 := by rw [heq]
  · have he3 : 3 ≤ e := by omega
    have hs2 : s ^ 2 ∣ m := by
      rw [← heq]
      exact (pow_dvd_pow s (by omega : 2 ≤ e)).trans (dvd_mul_right _ _)
    have hslt : s < s ^ 2 := by nlinarith [hp.two_le, Nat.mul_self_le_mul_self hp.two_le]
    have ht2 := hthird (s ^ 2) hs2 hslt
    by_cases hbOne : b = 1
    · have he6 : 6 ≤ e := by rw [hbOne] at hcard; simp at hcard; omega
      calc
        (s * t) ^ 3 ≤ (s * s ^ 2) ^ 3 := by gcongr
        _ = s ^ 9 := by ring
        _ ≤ s ^ (e * 2) := Nat.pow_le_pow_right hp.pos (by omega)
        _ = m ^ 2 := by rw [pow_mul, ← heq, hbOne, mul_one]
    · have htq := hthird b.minFac ((Nat.minFac_dvd b).trans hbd) (hbMin hbOne)
      have htb : t ≤ b := htq.trans (Nat.le_of_dvd hb (Nat.minFac_dvd b))
      have ht3 : t ≤ s ^ 3 := ht2.trans (Nat.pow_le_pow_right hp.pos (by decide))
      have hsp := Nat.pow_le_pow_right hp.pos he3
      calc
        (s * t) ^ 3 = (s ^ 3 * t ^ 2) * t := by ring
        _ ≤ (s ^ 3 * t ^ 2) * s ^ 3 := by gcongr
        _ = (s ^ 3 * t) ^ 2 := by ring
        _ ≤ (s ^ e * b) ^ 2 := by gcongr
        _ = m ^ 2 := by rw [heq]

end DivisorSearch

namespace DivisorSearch
open Finset OMA.S_oeis_a220848

-- Source for the geometric prefix bound: https://github.com/lefttosolve2/open-math-agents/blob/6ea5db71ea043eabe7283ea852d2f6b0f584c407/reductions/oeis-a220848.R1.lean (tongjingqi).
-- Here the same argument for lists retains the first three complementary divisors.
private theorem cost_snoc (ds : List ℕ) (d : ℕ) : (ds ++ [d]).foldr (fun x r : ℕ => x*(1+r)) 0 =
      ds.foldr (fun x r : ℕ => x*(1+r)) 0 + ds.prod*d := by
  induction ds with
  | nil => simp [List.foldr]
  | cons x xs ih => simp only [List.cons_append, List.foldr_cons, List.prod_cons, ih]; ring

private theorem reverse_cost {ds : List ℕ} (hpos : ∀ d ∈ ds, 0 < d) :
    ((ds.foldr (fun d r : ℕ => d*(1+r)) 0 : ℕ) : ℝ) = (ds.prod : ℝ) * (ds.reverse.foldr (fun (d : ℕ) (w : ℝ) => 1+w/d) 0) := by
  induction ds using List.reverseRecOn with
  | nil => simp [List.foldr]
  | append_singleton ds d ih =>
    have hp : (d : ℝ) ≠ 0 := by exact_mod_cast (hpos d (by simp)).ne'
    have hi := ih fun x hx => hpos x (by simp [hx])
    rw [cost_snoc, Nat.cast_add, Nat.cast_mul, hi]
    simp
    field_simp [hp]
    ring

private theorem tail_interval {ds : List ℕ} (hs : ds.Pairwise (· > ·))
    (hpos : ∀ d ∈ ds, 0 < d) : 0 ≤ (ds.foldr (fun (d : ℕ) (w : ℝ) => 1+w/d) 0) ∧ (ds.foldr (fun (d : ℕ) (w : ℝ) => 1+w/d) 0) ≤ 2 := by
  induction ds with
  | nil => norm_num [List.foldr]
  | cons x xs ih =>
    have hxp := hpos x List.mem_cons_self
    have htail := ih (List.pairwise_cons.mp hs).2 fun d hd => hpos d (List.mem_cons_of_mem _ hd)
    cases xs with
    | nil => simp [List.foldr]
    | cons y ys =>
      have hy := hpos y (by simp)
      have hlt := (List.pairwise_cons.mp hs).1 y (by simp)
      have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast (show 2 ≤ x by omega)
      have hxpos : (0 : ℝ) < x := by exact_mod_cast hxp
      have he : ((y::ys).foldr (fun (d : ℕ) (w : ℝ) => 1+w/d) 0) / x ≤ 1 := (div_le_one hxpos).mpr (htail.2.trans hx2)
      change 0 ≤ 1 + ((y::ys).foldr (fun (d : ℕ) (w : ℝ) => 1+w/d) 0)/x ∧ 1 + ((y::ys).foldr (fun (d : ℕ) (w : ℝ) => 1+w/d) 0)/x ≤ 2
      exact ⟨by linarith [div_nonneg htail.1 hxpos.le], by linarith⟩

theorem leading_tail_bounds {n : ℕ} (hc : 3 ≤ n.divisors.card) :
    ∃ s t : ℕ, s=n.minFac ∧ (∀ d, d∣n → s<d → t≤d) ∧ 1<s ∧ s<t ∧
      ∃ u : ℝ, (a n : ℝ)=(↑(∏ d ∈ n.divisors,d) : ℝ)*(1+u) ∧
        1 ≤ (n:ℝ)*u ∧ (n:ℝ)*u ≤ 2 ∧
        (n:ℝ)+s ≤ (n:ℝ)^2*u ∧ (n:ℝ)^2*u ≤ n+s+2*(s:ℝ)*t/n ∧
        (n:ℝ)^2*u ≤ n+2*(s:ℝ) := by
  obtain ⟨s,t,xs,hd,hs,hpair,hmin,hthird⟩ := ordered_leading_three hc
  let D := 1 :: s :: t :: xs
  have hD : n.divisors=D.toFinset := hd
  have hs1 := (List.pairwise_cons.mp hs).1 s (by simp)
  have hst := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 t (by simp)
  have hpos (d : ℕ) (he : d ∈ D) : 0 < d := by
    apply Nat.pos_of_mem_divisors (n := n)
    rw [hD, List.mem_toFinset]
    exact he
  obtain ⟨z,L1,hz,hpair1,hrev⟩ := List.forall₂_cons_left_iff.mp hpair
  simp only [one_mul] at hz
  subst z
  obtain ⟨p,L2,hsp,hpair2,hL1⟩ := List.forall₂_cons_left_iff.mp hpair1
  obtain ⟨q,L3,htq,_,hL2⟩ := List.forall₂_cons_left_iff.mp hpair2
  subst L1
  subst L2
  change D.reverse = n::p::q::L3 at hrev
  have hback : (n::p::q::L3).Pairwise (· > ·) := by rw [← hrev]; exact hs.reverse
  have hposback (d : ℕ) (he : d ∈ n::p::q::L3) : 0 < d := by
    rw [← hrev, List.mem_reverse] at he
    exact hpos d he
  have hn : (0 : ℝ) < n := by exact_mod_cast hposback n (by simp)
  have hp : (0 : ℝ) < p := by exact_mod_cast hposback p (by simp)
  have hq : (0 : ℝ) < q := by exact_mod_cast hposback q (by simp)
  have b1 := tail_interval (List.pairwise_cons.mp hback).2 (fun d hd' => hposback d (by simp [hd']))
  have b2 := tail_interval (List.pairwise_cons.mp (List.pairwise_cons.mp hback).2).2
    (fun d hd' => hposback d (by simp [hd']))
  have b3 := tail_interval (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hback).2).2).2
    (fun d hd' => hposback d (by simp [hd']))
  have hprod : (∏ d ∈ n.divisors,d) = D.prod := by
    rw [hD, List.prod_toFinset _ hs.nodup]
    simp [D]
  let u := ((p::q::L3).foldr (fun (d : ℕ) (w : ℝ) => 1+w/d) 0) / n
  have hnu : (n : ℝ)*u = ((p::q::L3).foldr (fun (d : ℕ) (w : ℝ) => 1+w/d) 0) := by
    dsimp only [u]
    field_simp [hn.ne']
  have hpr : (s:ℝ)*p=n := by exact_mod_cast hsp
  have hqr : (t:ℝ)*q=n := by exact_mod_cast htq
  have hnu2 : (n:ℝ)^2*u = n + s*((q::L3).foldr (fun (d : ℕ) (w : ℝ) => 1+w/d) 0) := by
    calc
      _ = n*((n:ℝ)*u) := by ring
      _ = n*(1+((q::L3).foldr (fun (d : ℕ) (w : ℝ) => 1+w/d) 0)/p) := by rw [hnu, List.foldr_cons]
      _ = _ := by field_simp [hp.ne']; nlinarith [congrArg (· * ((q::L3).foldr (fun (d : ℕ) (w : ℝ) => 1+w/d) 0)) hpr]
  have hnu3 : (n:ℝ)^2*u = n+s+((s:ℝ)*t/n)*(L3.foldr (fun (d : ℕ) (w : ℝ) => 1+w/d) 0) := by
    rw [hnu2,List.foldr_cons]
    field_simp [hq.ne',hn.ne']
    nlinarith [congrArg (· * ((s:ℝ)*(L3.foldr (fun (d : ℕ) (w : ℝ) => 1+w/d) 0))) hqr]
  refine ⟨s,t,hmin,hthird,hs1,hst,u,?_,?_,?_,?_,?_,?_⟩
  · rw [eval_fold hd hs, hprod, reverse_cost hpos]
    rw [hrev, List.foldr_cons]
  · rw [hnu, List.foldr_cons]
    linarith [div_nonneg b2.1 hp.le]
  · simpa only [hnu] using b1.2
  · rw [hnu3]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) b3.1)
  · rw [hnu3]
    have hst' : 0 ≤ (s:ℝ)*t/n := by positivity
    calc
      _ ≤ (n:ℝ)+s+(s*t/n)*2 := add_le_add_right (mul_le_mul_of_nonneg_left b3.2 hst') _
      _ = _ := by ring
  · rw [hnu2]
    linarith [mul_le_mul_of_nonneg_left b2.2 (show (0:ℝ) ≤ s by positivity)]

end DivisorSearch

namespace DivisorSearch

/-- Uniform quadratic expansion in the range `k*x ≤ 1`. -/
theorem binomial_remainder (x : ℝ) (hx : 0 ≤ x) (k : ℕ) (hk : (k:ℝ)*x ≤ 1) :
    let y := (k:ℝ)*x
    let r := (1+x)^k - 1 - y - ((k:ℝ)*((k:ℝ)-1)/2)*x^2
    0 ≤ r ∧ r ≤ y^3 := by
  dsimp only
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast at hk ⊢
    have hk0 : 0 ≤ (k:ℝ) := by positivity
    have hkx : (k:ℝ)*x ≤ 1 := by nlinarith
    obtain ⟨hr, hu⟩ := ih hkx
    let K : ℝ := k
    let r := (1+x)^k - 1 - K*x - K*(K-1)/2*x^2
    change 0 ≤ r at hr
    change r ≤ (K*x)^3 at hu
    have hK : 0 ≤ K := hk0
    have hK1 : 0 ≤ K*(K-1) := by
      rcases k with _ | k
      · simp [K]
      · have h : 1 ≤ K := by simp [K]
        positivity
    have hd : (1+x)^(k+1) - 1 - (K+1)*x - (K+1)*(K+1-1)/2*x^2
        = r*(1+x) + K*(K-1)/2*x^3 := by rw [pow_succ];dsimp [r];ring
    change 0 ≤ (1+x)^(k+1)-1-(K+1)*x-(K+1)*(K+1-1)/2*x^2 ∧ _
    rw [hd]
    constructor
    · positivity
    · have hcross := mul_le_mul_of_nonneg_right hkx (show 0 ≤ K^2*x^3 by positivity)
      have hrem := mul_le_mul_of_nonneg_right hu (show 0 ≤ 1+x by positivity)
      change _ ≤ ((K+1)*x)^3
      change K*x*(K^2*x^3) ≤ 1*(K^2*x^3) at hcross
      nlinarith only [hrem, hcross, show 0 ≤ K^2*x^3 by positivity,
        show 0 ≤ K*x^3 by positivity, show 0 ≤ x^3 by positivity]

/-- The integer obstruction is uniform in the half-divisor count `k`. Here `m²+h` is
the second input, and `u,v` are the relative contributions of the proper prefixes. -/
theorem uniform_double_window {m s h u v : ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hm : 1000 ≤ m) (hs : 0 ≤ s) (hsm : 100*s ≤ m) (hh : 0 ≤ h)
    (hu₁ : m+s ≤ m^2*u) (hu₂ : m^2*u ≤ m+s+1/5)
    (hv₁ : 1 ≤ (m^2+h)*v) (hv₂ : m^2*v ≤ 1+2/m)
    (heq : (1+h/m^2)^k*(1+v) = 1+u) :
    m+s-2 < (k:ℝ)*h ∧ (k:ℝ)*h < m+s-1 := by
  let K : ℝ := k
  let x := h/m^2
  let y := K*x
  let B := (1+x)^k
  let q := m*y
  let V := m^2*v
  let α := (K-1)/(2*K)
  let R := B - 1 - y - K*(K-1)/2*x^2
  have hm0 : 0 < m := by linarith
  have hm2 : 0 < m^2 := by positivity
  have hk2 : (2:ℝ) ≤ K := by dsimp only [K]; exact_mod_cast hk
  have hk0 : 0 < K := by linarith
  have hx : 0 ≤ x := div_nonneg hh hm2.le
  have hxm : x*m^2 = h := div_mul_cancel₀ h hm2.ne'
  have hy : 0 ≤ y := mul_nonneg hk0.le hx
  have hq : 0 ≤ q := mul_nonneg hm0.le hy
  have hV : 0 ≤ v := by
    by_contra! bad
    nlinarith only [hv₁, mul_neg_of_pos_of_neg (show 0 < m^2+h by linarith) bad]
  have hV0 : 0 ≤ V := mul_nonneg hm2.le hV
  have hαlo : 1/4 ≤ α := (le_div_iff₀ (by positivity : 0 < 2*K)).mpr (by linarith)
  have hαhi : α ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < 2*K)).mpr (by linarith)
  have hαeq : α*(2*K) = K-1 := div_mul_cancel₀ _ (by positivity)
  have hBY : 1+y ≤ B := one_add_mul_le_pow (by linarith : -2 ≤ x) k
  have hB0 : 0 ≤ B := by linarith
  change B*(1+v) = 1+u at heq
  have hBU : B ≤ 1+u := by nlinarith only [heq, mul_nonneg hB0 hV]
  have hyu : y ≤ u := by linarith
  have hUm : m^2*u ≤ 11/10*m := by linarith
  have hu1 : m*u ≤ 11/10 := by
    apply le_of_mul_le_mul_right _ hm0
    nlinarith only [hUm]
  have huSmall : u ≤ 1/500 := by
    by_contra! high
    have ht := mul_lt_mul_of_pos_left high hm0
    nlinarith only [ht, hu1, hm]
  have hqhi : q ≤ 11/10 := (mul_le_mul_of_nonneg_left hyu hm0.le).trans hu1
  have hySmall : y ≤ 1/500 := hyu.trans huSmall
  have hxSmall : x ≤ 1/500 := by
    have hxy : x ≤ y := by change x ≤ K*x; nlinarith only [mul_nonneg (show 0 ≤ K-1 by linarith) hx]
    exact hxy.trans hySmall
  have hVhi : V ≤ 501/500 := by
    have hr : 2/m ≤ 1/500 := (div_le_iff₀ hm0).mpr (by linarith)
    dsimp [V]; linarith
  have hVlo : 99/100 ≤ V := by
    have hv1 : 1 ≤ V+x*V := by
      have hprod := congrArg (fun a : ℝ => a*v) hxm
      dsimp [V]; nlinarith only [hv₁, hprod]
    have bound := mul_le_mul hxSmall hVhi hV0 (by norm_num : (0:ℝ) ≤ 1/500)
    linarith
  have hpow := binomial_remainder x hx k (show (k:ℝ)*x ≤ 1 by change y ≤ 1; linarith)
  change 0 ≤ R ∧ R ≤ y^3 at hpow
  have hq2 : q^2 ≤ (11/10:ℝ)^2 := by gcongr
  have hRS : m^2*R ≤ 3/1000 := by
    have hmul := mul_le_mul_of_nonneg_left hpow.2 hm2.le
    have hby := mul_le_mul hq2 hySmall hy (by norm_num : (0:ℝ) ≤ (11/10)^2)
    dsimp [q] at hby
    nlinarith only [hmul, hby]
  have hW : (B-1)*V ≤ 3/1000 := by
    have hBsmall : B-1 ≤ 1/500 := by linarith
    have hmul := mul_le_mul hBsmall hVhi hV0 (by norm_num : (0:ℝ) ≤ 1/500)
    linarith
  have hW0 : 0 ≤ (B-1)*V := mul_nonneg (by linarith) hV0
  have hS0 : 0 ≤ m^2*R := mul_nonneg hm2.le hpow.1
  have hz : K*h = m*q := by
    dsimp [q,y]
    rw [← hxm]
    ring
  have hbalance : K*h = m^2*u - α*q^2 - m^2*R - V - (B-1)*V := by
    have hrel : α*q^2 = m^2*(K*(K-1)/2*x^2) := by
      dsimp [q,y]
      linear_combination (m^2*K*x^2/2)*hαeq
    have hmul := congrArg (fun a : ℝ => m^2*a) heq
    dsimp only [R, V, y]
    linear_combination hmul + hrel - K*hxm
  have hαqhi : α*q^2 ≤ 121/200 := by
    have hmul := mul_le_mul hαhi hq2 (sq_nonneg q) (by norm_num : (0:ℝ) ≤ 1/2)
    linarith
  have hl : m+s-2 < K*h := by linarith
  have hql : 99/100 ≤ q := by
    by_contra! low
    have ht := mul_lt_mul_of_pos_left low hm0
    nlinarith only [ht, hz, hl, hm, hs]
  have hql2 : (99/100:ℝ)^2 ≤ q^2 := by gcongr
  have hαqlo : 24/100 ≤ α*q^2 := by
    have hmul := mul_le_mul hαlo hql2 (by norm_num : (0:ℝ) ≤ (99/100)^2) (by linarith : 0 ≤ α)
    linarith
  exact ⟨hl, by linarith⟩

/-- Integer collision obstruction for two outputs whose proper-prefix tails
satisfy the normalized bounds above the common power threshold. -/
theorem no_doubled_collision {m n s k A B : ℕ} {u v : ℝ}
    (hk : 2 ≤ k) (hm : 1000 ≤ m) (hs : 100*s ≤ m) (hmn : m^2 ≤ n)
    (hu₁ : (m:ℝ)+s ≤ (m:ℝ)^2*u) (hu₂ : (m:ℝ)^2*u ≤ (m:ℝ)+s+1/5)
    (hv₁ : 1 ≤ (n:ℝ)*v) (hv₂ : (m:ℝ)^2*v ≤ 1+2/(m:ℝ))
    (hA : (A:ℝ) = (m:ℝ)^(2*k)*(1+u)) (hB : (B:ℝ) = (n:ℝ)^k*(1+v)) :
    A ≠ B := by
  rintro rfl
  let h := n-m^2
  have hn : n = m^2+h := by dsimp only [h]; omega
  have hnR : (n:ℝ) = (m:ℝ)^2 + h := by exact_mod_cast hn
  have hmR : (1000:ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0:ℝ) < m := by linarith
  have hm2 : (0:ℝ) < (m:ℝ)^2 := by positivity
  have hbase : 1+(h:ℝ)/(m:ℝ)^2 = (n:ℝ)/(m:ℝ)^2 := by
    rw [hnR, add_div, div_self hm2.ne']
  have heq : (1+(h:ℝ)/(m:ℝ)^2)^k*(1+v) = 1+u := by
    rw [hbase, div_pow, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    rw [← hB, hA, pow_mul, mul_comm]
  obtain ⟨lo,hi⟩ := uniform_double_window (k:=k) (m:=(m:ℝ)) (s:=(s:ℝ)) (h:=(h:ℝ))
    hk hmR (by positivity) (by exact_mod_cast hs) (by positivity) hu₁ hu₂
    (hnR ▸ hv₁) hv₂ heq
  have loI : (m:ℤ)+s-2 < (k:ℤ)*h := by exact_mod_cast lo
  have hiI : (k:ℤ)*h < (m:ℤ)+s-1 := by exact_mod_cast hi
  omega

end DivisorSearch

namespace DivisorSearch

open Finset OMA.S_oeis_a220848

/-- A collision at twice the divisor count can only occur strictly between
two consecutive squares of integers. -/
theorem square_gap {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hc : m.divisors.card = 2*n.divisors.card) (he : a m = a n) :
    m^2 < n ∧ n < (m+1)^2 := by
  have cn : 0 < n.divisors.card := card_pos.mpr ⟨n, Nat.mem_divisors_self n hn.ne'⟩
  have hm1 : 1 < m := by
    by_contra! low
    have hm' : m=1 := by omega
    simp [hm'] at hc
    omega
  have ne : n ≠ m^2 := by
    rintro rfl
    have sub := Nat.divisors_subset_of_dvd hn.ne' (show m ∣ m^2 by simp [pow_two])
    have hcard := card_le_card sub
    omega
  have lo : m^2 < n := by
    by_contra! h
    have hlt := lt_of_le_of_ne h ne
    have f := calc
      (a n)^2 ≤ (n+1)^n.divisors.card := OMA.T67Bounds.upper n hn
      _ ≤ (m^2)^n.divisors.card := Nat.pow_le_pow_left hlt _
      _ = m^m.divisors.card := by rw [hc,pow_mul]
      _ < (a m)^2 := OMA.T67Bounds.lower m hm1
    rw [he] at f
    exact (lt_irrefl _ f)
  have hn1 : 1 < n := by nlinarith
  refine ⟨lo, ?_⟩
  by_contra! h
  have f := calc
    (a m)^2 ≤ (m+1)^m.divisors.card := OMA.T67Bounds.upper m hm
    _ = ((m+1)^2)^n.divisors.card := by rw [hc,pow_mul]
    _ ≤ n^n.divisors.card := Nat.pow_le_pow_left h _
    _ < (a n)^2 := OMA.T67Bounds.lower n hn1
  rw [he] at f
  exact (lt_irrefl _ f)

/-- The usual parity obstruction to a nonsquare having an odd divisor count,
obtained directly from the product-of-divisors identity. -/
theorem square_of_odd_divisor_count {n : ℕ} (hn : 0 < n) (ho : Odd n.divisors.card) :
    ∃ b : ℕ, n=b^2 := by
  obtain ⟨k,hk⟩ := ho
  let P := ∏ d ∈ n.divisors, d
  have hP : P^2=(n^k)^2*n := by
    change (∏ d ∈ n.divisors, d)^2=_
    rw [OMA.T67Bounds.product_square,hk,pow_add,pow_one,mul_comm 2 k,pow_mul]
  have hpQ : (P:ℚ)^2=((n:ℚ)^k)^2*n := by exact_mod_cast hP
  have hnQ : (0:ℚ)<n := by exact_mod_cast hn
  apply (isSquare_iff_exists_sq n).mp
  apply Rat.isSquare_natCast_iff.mp
  apply (isSquare_iff_exists_sq (n:ℚ)).mpr
  refine ⟨P/(n:ℚ)^k, ?_⟩
  rw [div_pow, eq_div_iff (by positivity), hpQ, mul_comm]

/-- A positive doubled-count collision has even divisor count on the larger
side. -/
theorem even_count_of_collision {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hc : m.divisors.card = 2*n.divisors.card) (he : a m = a n) :
    Even n.divisors.card := by
  apply Nat.not_odd_iff_even.mp
  intro ho
  obtain ⟨b,rfl⟩ := square_of_odd_divisor_count hn ho
  obtain ⟨lo,hi⟩ := square_gap hm hn hc he
  have hmb : m < b := lt_of_pow_lt_pow_left' 2 lo
  have hbm : b < m+1 := lt_of_pow_lt_pow_left' 2 hi
  omega

/-- A positive integer greater than one that is composite has at least its
two endpoints and its smallest prime factor as distinct divisors. -/
theorem three_divisors_of_composite {n : ℕ} (hn : 1 < n) (hp : ¬n.Prime) :
    3 ≤ n.divisors.card := by
  have h1 : 1 < n.minFac := (Nat.minFac_prime (by omega)).one_lt
  have h2 : n.minFac < n := (Nat.not_prime_iff_minFac_lt hn).mp hp
  have sub : ({1,n.minFac,n} : Finset ℕ) ⊆ n.divisors := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors.mpr ⟨Nat.minFac_dvd _, by omega⟩
    · exact Nat.mem_divisors_self _ (by omega)
  simpa [ne_of_lt h1,ne_of_lt h2,ne_of_lt hn] using card_le_card sub

/-- The entire doubled-count exclusion reduces to the large even case. -/
theorem double_from_large
    (large : ∀ {m n k : ℕ}, 2 ≤ k → 1000 ≤ m → m^2 ≤ n →
      m.divisors.card=4*k → n.divisors.card=2*k → a m ≠ a n)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hc : m.divisors.card=2*n.divisors.card) :
    a m ≠ a n := by
  intro he
  have hgap := (square_gap hm hn hc he).1
  have hmn : m < n := by nlinarith [Nat.mul_le_mul_left m hm]
  by_cases small : m ≤ 1024
  · exact OMA.T67FiniteFinal.finite_1024 hm small hmn he
  by_cases prime : n.Prime
  · exact OMA.T67Bounds.avoids_larger_prime hm hmn prime he
  have cn := three_divisors_of_composite (show 1 < n by omega) prime
  obtain ⟨k,hk⟩ := even_count_of_collision hm hn hc he
  exact large (k:=k) (by omega) (by omega) hgap.le (by omega) (by omega) he

end DivisorSearch

namespace DivisorSearch
open Finset OMA.S_oeis_a220848

-- Source: tongjingqi's divisor-product identity, recorded and credited in the merged R2.
private theorem even_divisor_product {n k : ℕ} (hc : n.divisors.card = 2*k) :
    (∏ d ∈ n.divisors,d) = n^k := by
  apply Nat.pow_left_injective (by decide : 2 ≠ 0)
  change (∏ d ∈ n.divisors,d)^2 = (n^k)^2
  rw [OMA.T67Bounds.product_square,hc,← pow_mul,Nat.mul_comm k 2]

theorem large_even_count {m n k : ℕ} (hk : 2 ≤ k) (hm : 1000 ≤ m) (hmn : m^2 ≤ n)
    (hmc : m.divisors.card = 4*k) (hnc : n.divisors.card = 2*k) : a m ≠ a n := by
  obtain ⟨s,t,hs,hthird,_,hst,u,ham,_,_,hu1,hu3,_⟩ := leading_tail_bounds (n := m) (by omega)
  obtain ⟨r,_,hr,_,_,_,v,han,hv1,_,_,_,hv3⟩ := leading_tail_bounds (n := n) (by omega)
  have hstCube := small_divisor_product (by omega : 7 ≤ m.divisors.card) hs hthird
  have hten : 10*(s*t) ≤ m := by
    apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    calc
      _ = 1000*(s*t)^3 := by ring
      _ ≤ m*m^2 := Nat.mul_le_mul hm hstCube
      _ = _ := by ring
  have hs100 : 100*s ≤ m := by
    by_cases ht : 10 ≤ t
    · calc
        _ = 10*(s*10) := by ring
        _ ≤ 10*(s*t) := by gcongr
        _ ≤ _ := hten
    · omega
  have mp : 0 < m := by omega
  have np : 0 < n := (pow_pos mp 2).trans_le hmn
  have mr : (0:ℝ) < m := by exact_mod_cast mp
  have nr : (0:ℝ) < n := by exact_mod_cast np
  have hg : (m:ℝ)^2 ≤ n := by exact_mod_cast hmn
  have htenr : 10*((s:ℝ)*t) ≤ m := by exact_mod_cast hten
  have upperu : (m:ℝ)^2*u ≤ m+s+1/5 := by
    have h : 2*(s:ℝ)*t/m ≤ 1/5 := (div_le_iff₀ mr).mpr (by linarith)
    linarith
  have nc : ¬ n.Prime := by
    intro hf
    simp [hf.divisors,hf.ne_one.symm] at hnc
    omega
  have r2num : r^2 ≤ n := hr ▸ Nat.minFac_sq_le_self np nc
  have r2 : (r:ℝ)^2 ≤ n := by exact_mod_cast r2num
  have mrle : (m:ℝ)*r ≤ n := by nlinarith [sq_nonneg ((m:ℝ)-r)]
  have vp : 0 ≤ v := by
    by_contra! hneg
    linarith [mul_neg_of_pos_of_neg nr hneg]
  have inv : 2*(r:ℝ)/n ≤ 2/(m:ℝ) := by
    apply (div_le_div_iff₀ nr mr).mpr
    nlinarith
  have e : (n:ℝ)*v ≤ 1+2*r/n := by
    apply (mul_le_mul_iff_right₀ nr).mp
    field_simp [nr.ne']
    nlinarith
  have upperv : (m:ℝ)^2*v ≤ 1+2/(m:ℝ) := by
    calc
      _ ≤ (n:ℝ)*v := mul_le_mul_of_nonneg_right hg vp
      _ ≤ 1+2*r/n := e
      _ ≤ _ := add_le_add_right inv _
  rw [even_divisor_product (n:=m) (k:=2*k) (by omega)] at ham
  rw [even_divisor_product hnc] at han
  push_cast at ham han
  exact no_doubled_collision hk hm hs100 hmn hu1 upperu hv1 upperv ham han

end DivisorSearch

namespace DivisorSearch
open OMA.S_oeis_a220848

/-- On the positive domain of A220848 the outputs of any two divisor-count
classes in ratio two are disjoint. -/
theorem double_count {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hc : m.divisors.card = 2*n.divisors.card) : a m ≠ a n :=
  double_from_large large_even_count hm hn hc

end DivisorSearch

namespace OMA.R_oeis_a220848_R2_H3_R1
open Finset OMA.S_oeis_a220848

/-- The source has more divisors than the candidate preimage, but fewer than twice as many. -/
def H1 : Prop := ∀ m n : ℕ, 1024 < m → m < n → 5 ≤ n.divisors.card →
    n.divisors.card < m.divisors.card → m.divisors.card < 2*n.divisors.card → a m ≠ a n

/-- The source has strictly more than twice as many divisors as the candidate preimage. -/
def H2 : Prop := ∀ m n : ℕ, 1024 < m → m < n → 5 ≤ n.divisors.card →
    2*n.divisors.card < m.divisors.card → a m ≠ a n

theorem main : H1 → H2 → OMA.R_oeis_a220848_R2.H3 := by
  intro low high m c hm hc hcm
  let A := a m
  let n := Nat.nthRoot c (A^2-1)
  let P := (n^c).sqrt
  let p := (A-P-P/n)*n^2/P
  dsimp only
  intro hlt _ _ _ _ hcount hmin he
  change m < n at hlt
  change n.divisors.card = c at hcount
  change p = n.minFac at hmin
  have hP : P = ∏ d ∈ n.divisors, d := by
    change (n^c).sqrt = _
    rw [←hcount, ←OMA.T67Bounds.product_square n, Nat.sqrt_eq']
  have hv := OMA.T67Recovery.residual_value (n := n) (by omega)
  dsimp only at hv
  change A = P + P/n + ∑ d ∈ (n.divisors.erase n).erase (n/p),
    ∏ e ∈ ((n.divisors.erase n).erase (n/p)).filter (· ≤ d), e at he
  rw [hmin, hP] at he
  have collision : a m = a n := he.trans hv.symm
  rcases lt_trichotomy m.divisors.card (2*n.divisors.card) with h | h | h
  · exact low m n hm hlt (by omega) (by omega) h collision
  · exact DivisorSearch.double_count (by omega) (by omega) h collision
  · exact high m n hm hlt (by omega) h collision

end OMA.R_oeis_a220848_R2_H3_R1
