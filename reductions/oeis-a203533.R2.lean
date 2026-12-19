import OMAStatements.S_oeis_a203533
/-!
# Composite pair sums at large odd moduli (OEIS A203533)

Let c(1),...,c(n) be the first n composite numbers. For every odd q, at least
n-q unordered pairs of distinct terms have sum divisible by q. Call an index
silent if it has no such partner at an earlier index. Once a term exceeds
2q+2, an earlier even composite supplies the opposite residue. In [3,2q+2],
use the residue of the term in the first block of q and its negative in the
second block. Two silent terms cannot have the same key. This bounds their
number by q, independently of the distribution of primes in residue classes.

To reach n ≤ 5q, group ordered pairs by their opposite residues. Each full
2q-block contains an even composite in every residue, and at most two numbers
in each class. Thus opposite class sizes x,y satisfy x ≤ 2y+2 and y ≤ 2x+2.
For h ≤ 4 these inequalities imply h(x+y) ≤ xy+h(h+1). Handle a
self-opposite class by omitting its diagonal, then sum and apply Legendre's
formula. Consequently every odd prime p with 5p ≥ n occurs with sufficient multiplicity
in the numerator. The unresolved hypotheses cover the dyadic valuation and
small odd prime-power levels. The valuation decomposition follows the strategy
from @perturbedmuffin's desk note of 29 November 2026.
-/

namespace OMA.R_oeis_a203533_R2
open Finset OMA.S_oeis_a203533

lemma infinite_composites : (Set.ofPred (fun m : ℕ => 1 < m ∧ ¬m.Prime)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  refine ⟨2*(a+2),⟨by omega,fun h => ?_⟩,by omega⟩
  have e := h.even_iff.mp (even_two_mul _)
  omega

lemma c_ge_four (j : ℕ) : 4 ≤ c j := by
  have h := Nat.nth_mem_of_infinite infinite_composites (j-1)
  change 1 < c j ∧ ¬(c j).Prime at h
  have h2 : c j ≠ 2 := fun e => h.2 (e ▸ Nat.prime_two)
  have h3 : c j ≠ 3 := fun e => h.2 (e ▸ Nat.prime_three)
  omega

lemma c_lt {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) : c i < c j ↔ i < j := by
  unfold c
  rw [Nat.nth_lt_nth infinite_composites]
  omega

lemma earlier_even {j y : ℕ} (hj : 1 ≤ j) (hy : 3 ≤ y) (he : Even y) (lt : y < c j) :
    ∃ i ∈ Ico 1 j, c i = y := by
  let k := Nat.count (fun m : ℕ => 1 < m ∧ ¬m.Prime) y
  have comp : 1 < y ∧ ¬y.Prime := ⟨by omega, fun hp => (by have := hp.even_iff.mp he; omega)⟩
  have eq : c (k+1) = y := by simpa [c,k] using Nat.nth_count comp
  exact ⟨k+1,mem_Ico.mpr ⟨by omega,(c_lt (by omega) hj).mp (eq ▸ lt)⟩,eq⟩

/-- Every residue modulo an odd q has an even composite representative in [3,2q+2]. -/
lemma even_partner {q : ℕ} [NeZero q] (odd : Odd q) (x : ℕ) :
    ∃ y : ℕ, 3 ≤ y ∧ y ≤ 2*q+2 ∧ Even y ∧ q ∣ y+x := by
  let z : ZMod q := -(x : ZMod q)-3
  let u := 3+z.val
  have lt := z.val_lt
  have eq : (u : ZMod q) = -x := by
    dsimp only [u]
    push_cast
    rw [ZMod.natCast_zmod_val]
    dsimp [z]
    ring
  by_cases he : Even u
  · refine ⟨u,by dsimp [u]; omega,by dsimp [u]; omega,he,?_⟩
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp [eq]
  · refine ⟨u+q,by dsimp [u]; omega,by dsimp [u]; omega,(Nat.not_even_iff_odd.mp he).add_odd odd,?_⟩
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp [eq]

lemma cast_in_interval {q x y b : ℕ} [NeZero q] (hx : b ≤ x) (hy : b ≤ y)
    (hx' : x < b+q) (hy' : y < b+q) (e : (x : ZMod q) = y) : x=y := by
  have d : ((x-b : ℕ) : ZMod q) = ((y-b : ℕ) : ZMod q) := by
    rw [Nat.cast_sub hx,Nat.cast_sub hy,e]
  have h := congrArg ZMod.val d
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at h
  omega

/-- At most q composite terms can have no earlier partner whose sum is a multiple of q. -/
lemma silent_bound (n q : ℕ) (hq : 0 < q) (odd : Odd q) :
    ((Icc 1 n).filter (fun j => ((Ico 1 j).filter (fun i => q ∣ c i + c j)).card = 0)).card ≤ q := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  let silent := (Icc 1 n).filter (fun j => ((Ico 1 j).filter (fun i => q ∣ c i + c j)).card = 0)
  have pos {j : ℕ} (hj : j ∈ silent) := (mem_Icc.mp (mem_filter.mp hj).1).1
  have forb {j i : ℕ} (hj : j ∈ silent) (hi : 1 ≤ i) (lt : i < j) : ¬q ∣ c i + c j := by
    intro h
    have mem : i ∈ (Ico 1 j).filter (fun i => q ∣ c i + c j) := mem_filter.mpr ⟨mem_Ico.mpr ⟨hi,lt⟩,h⟩
    have z := (mem_filter.mp hj).2
    exact (card_pos.mpr ⟨i,mem⟩).ne' z
  have bound {j : ℕ} (hj : j ∈ silent) : c j ≤ 2*q+2 := by
    by_contra! lt
    obtain ⟨y,hy,hq',he,hd⟩ := even_partner odd (c j)
    obtain ⟨i,hi,eq⟩ := earlier_even (pos hj) hy he (hq'.trans_lt lt)
    exact forb hj (mem_Ico.mp hi).1 (mem_Ico.mp hi).2 (eq ▸ hd)
  let key (j : ℕ) : ZMod q := if c j ≤ q+2 then (c j : ZMod q) else -(c j : ZMod q)
  have strict {i j : ℕ} (hi : i ∈ silent) (hj : j ∈ silent) (lt : i < j) : key i ≠ key j := by
    have c_lt' := (c_lt (pos hi) (pos hj)).mpr lt
    have ci := c_ge_four i
    have cj := bound hj
    intro e
    by_cases lo : c i ≤ q+2
    · by_cases lo' : c j ≤ q+2
      · simp only [key,if_pos lo,if_pos lo'] at e
        exact c_lt'.ne (cast_in_interval (b:=3) (by omega) (by omega) (by omega) (by omega) e)
      · simp only [key,if_pos lo,if_neg lo'] at e
        apply forb hj (pos hi) lt
        apply (ZMod.natCast_eq_zero_iff _ _).mp
        simp [e]
    · have hi' : ¬c j ≤ q+2 := by omega
      simp only [key,if_neg lo,if_neg hi',neg_inj] at e
      exact c_lt'.ne (cast_in_interval (b:=q+3) (by omega) (by omega) (by omega) (by omega) e)
  have h := card_le_card_of_injOn (s:=silent) (t:=(univ : Finset (ZMod q))) key
    (fun _ _ => mem_univ _) (by
      intro i hi j hj eq
      rcases lt_trichotomy i j with lt|e|lt
      · exact (strict hi hj lt eq).elim
      · exact e
      · exact (strict hj hi lt eq.symm).elim)
  simpa [ZMod.card,silent] using h

lemma pair_lower (n q : ℕ) (hq : 0 < q) (odd : Odd q) :
    n-q ≤ ∑ j ∈ Icc 1 n, ((Ico 1 j).filter (fun i => q ∣ c i + c j)).card := by
  let f (j : ℕ) := ((Ico 1 j).filter (fun i => q ∣ c i + c j)).card
  have b := silent_bound n q hq odd
  change ((Icc 1 n).filter (fun j => f j = 0)).card ≤ q at b
  have partition := card_filter_add_card_filter_not (s:=Icc 1 n) (fun j => f j = 0)
  have card : (Icc 1 n).card = n := by simp
  have le : ((Icc 1 n).filter (fun j => ¬f j = 0)).card ≤ ∑ j ∈ Icc 1 n, f j := by
    rw [card_filter]
    apply sum_le_sum
    intro j _
    split_ifs <;> omega
  change n-q ≤ ∑ j ∈ Icc 1 n, f j
  omega

/-- Legendre's contribution at a modulus at least half the prefix length. -/
lemma wide_floor (n q : ℕ) (h : n ≤ 2*q) : (∑ j ∈ range n, j/q) = n-q := by
  calc
    _ = ∑ j ∈ range n, if q ≤ j then 1 else 0 := by
      apply sum_congr rfl
      intro j hj
      have hj' := mem_range.mp hj
      split_ifs with le
      · apply Nat.div_eq_of_lt_le <;> omega
      · exact Nat.div_eq_of_lt (by omega)
    _ = ((range n).filter (fun j => q ≤ j)).card := sum_boole _ _
    _ = (Ico q n).card := by congr 1; ext j; simp [and_comm]
    _ = _ := Nat.card_Ico _ _

lemma population_bounds {n q : ℕ} (hn : 1 ≤ n) (hq : 0 < q) (odd : Odd q) (z : ZMod q) :
    let t := (c n-2)/(2*q)
    let a := ((Icc 1 n).filter (fun i => (c i : ZMod q) = z)).card
    t ≤ a ∧ a ≤ 2*t+2 := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  let t := (c n-2)/(2*q)
  let S := (Icc 1 n).filter (fun i => (c i : ZMod q) = z)
  change t ≤ S.card ∧ S.card ≤ 2*t+2
  have bot : t*(2*q) ≤ c n-2 := Nat.div_mul_le_self _ _
  have top : c n-2 < (t+1)*(2*q) := by
    rw [Nat.add_mul,Nat.one_mul]
    exact Nat.lt_div_mul_add (by omega)
  have eq_idx {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (e : c i = c j) : i=j := by
    rcases lt_trichotomy i j with h|h|h
    · exact ((c_lt hi hj).mpr h).ne.elim e
    · exact h
    · exact ((c_lt hj hi).mpr h).ne.elim e.symm
  constructor
  · obtain ⟨y,hy,hy',he,hd⟩ := even_partner odd (-z).val
    have yz : (y : ZMod q) = z := by
      have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hd
      rw [Nat.cast_add,ZMod.natCast_zmod_val,←sub_eq_add_neg] at hh
      exact sub_eq_zero.mp hh
    let val (k : ℕ) := y + k*(2*q)
    have locate (k : ℕ) (hk : k ∈ range t) : ∃ i ∈ S, c i = val k := by
      have hk' := mem_range.mp hk
      have le : val k ≤ c n := by
        have mul := Nat.mul_le_mul_right (2*q) (show k+1 ≤ t by omega)
        dsimp [val]
        rw [Nat.add_mul] at mul
        omega
      have even : Even (val k) := he.add ((even_two_mul q).mul_left k)
      have next := (c_lt hn (by omega : 1 ≤ n+1)).mpr (by omega : n < n+1)
      obtain ⟨i,hi,eq⟩ := earlier_even (by omega : 1 ≤ n+1) (by dsimp [val]; omega)
        even (le.trans_lt next)
      refine ⟨i,mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Ico.mp hi).1,by have := (mem_Ico.mp hi).2; omega⟩,?_⟩,eq⟩
      simp [eq,val,yz]
    let idx (k : ℕ) := if h : k ∈ range t then (locate k h).choose else 0
    have spec {k : ℕ} (h : k ∈ range t) : idx k ∈ S ∧ c (idx k) = val k := by
      simpa only [idx,dif_pos h] using (locate k h).choose_spec
    have sz := card_le_card_of_injOn (s:=range t) (t:=S) idx (fun _ h => (spec h).1)
      (by
        intro i hi j hj e
        have eq := (spec hi).2.symm.trans ((congrArg c e).trans (spec hj).2)
        dsimp [val] at eq
        exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < 2*q) (Nat.add_left_cancel eq))
    simpa using sz
  · let slot (i : ℕ) := (c i-3)/q
    have bounds (i : ℕ) : 3+slot i*q ≤ c i ∧ c i < 3+slot i*q+q := by
      have a := Nat.div_mul_le_self (c i-3) q
      have b : c i-3 < slot i*q+q := Nat.lt_div_mul_add hq
      have := c_ge_four i
      dsimp [slot] at *
      omega
    have sz := card_le_card_of_injOn (s:=S) (t:=range (2*t+2)) slot (by
      intro i hi
      apply mem_range.mpr
      obtain ⟨hi',-⟩ := mem_filter.mp hi
      obtain ⟨hp,le⟩ := mem_Icc.mp hi'
      have cv : c i ≤ c n := le_of_not_gt (fun v => le.not_gt ((c_lt hn hp).mp v))
      apply (Nat.div_lt_iff_lt_mul hq).mpr
      have cn := c_ge_four n
      change c n-2 < (t+1)*(2*q) at top
      rw [show (2*t+2)*q = (t+1)*(2*q) by ring]
      omega) (by
      intro i hi j hj e
      obtain ⟨hi',ci⟩ := mem_filter.mp hi
      obtain ⟨hj',cj⟩ := mem_filter.mp hj
      have bi := bounds i
      have bj := bounds j
      change slot i = slot j at e
      rw [←e] at bj
      exact eq_idx (mem_Icc.mp hi').1 (mem_Icc.mp hj').1
        (cast_in_interval bi.1 bj.1 bi.2 bj.2 (ci.trans cj.symm)))
    simpa using sz

/-- If opposite residue-class populations are within a factor of two plus two,
their product suffices for each of the first four layers of the balanced bound. -/
lemma opposite_product (x y h : ℕ) (xy : x ≤ 2*y+2) (yx : y ≤ 2*x+2) (hh : h ≤ 4) :
    h*(x+y) ≤ x*y+h*(h+1) := by
  rcases le_total x y with le | le
  · by_cases small : x < h
    · have h1 : x ≤ 3 := by omega
      have h2 : y ≤ 8 := by omega
      interval_cases h <;> interval_cases x <;> omega
    · have hx : 0 ≤ (x:ℤ)-h := by omega
      have hy : 0 ≤ (y:ℤ)-h := by omega
      exact_mod_cast (show (h:ℤ)*(x+y) ≤ x*y+h*(h+1) by
        nlinarith only [mul_nonneg hx hy, (show 0 ≤ (h:ℤ) by positivity)])
  · by_cases small : y < h
    · have h1 : y ≤ 3 := by omega
      have h2 : x ≤ 8 := by omega
      interval_cases h <;> interval_cases y <;> omega
    · have hx : 0 ≤ (x:ℤ)-h := by omega
      have hy : 0 ≤ (y:ℤ)-h := by omega
      exact_mod_cast (show (h:ℤ)*(x+y) ≤ x*y+h*(h+1) by
        nlinarith only [mul_nonneg hx hy, (show 0 ≤ (h:ℤ) by positivity)])

lemma triangle_count (n : ℕ) (f : ℕ → ℕ → ℕ) (symm : ∀ i j, f i j = f j i) :
    (∑ j ∈ Icc 1 n, ∑ i ∈ Icc 1 n, f i j) =
      2*(∑ j ∈ Icc 1 n, ∑ i ∈ Ico 1 j, f i j) + ∑ j ∈ Icc 1 n, f j j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have block : Ico 1 (n+1) = Icc 1 n := by ext i; simp
    simp_rw [sum_Icc_succ_top (by omega : 1 ≤ n+1)]
    rw [sum_add_distrib,ih,block]
    have flip : (∑ j ∈ Icc 1 n, f (n+1) j) = ∑ j ∈ Icc 1 n, f j (n+1) :=
      sum_congr rfl (fun j _ => symm _ _)
    rw [flip]
    omega

lemma product_count (n q : ℕ) [NeZero q] :
    let A (z : ZMod q) := ((Icc 1 n).filter (fun i => (c i : ZMod q) = z)).card
    (∑ z : ZMod q, A z * A (-z)) =
      2*(∑ j ∈ Icc 1 n, ((Ico 1 j).filter (fun i => q ∣ c i + c j)).card) +
      ∑ z : ZMod q, if z = -z then A z else 0 := by
  classical
  let g (j : ℕ) := (c j : ZMod q)
  let A (z : ZMod q) := ((Icc 1 n).filter (fun i => g i = z)).card
  let f (i j : ℕ) : ℕ := if q ∣ c i + c j then 1 else 0
  have regroup (v : ZMod q → ℕ) :
      (∑ z : ZMod q, A z*v z) = ∑ j ∈ Icc 1 n, v (g j) := by
    have h := sum_fiberwise_of_maps_to' (s:=Icc 1 n) (g:=g)
      (t:=(univ : Finset (ZMod q))) (fun i _ => mem_univ _) v
    simpa [A] using h
  have eq (i j : ℕ) : q ∣ c i+c j ↔ g i = -g j := by
    simp only [←ZMod.natCast_eq_zero_iff, Nat.cast_add, g, eq_neg_iff_add_eq_zero]
  have row (j : ℕ) : A (-g j) = ∑ i ∈ Icc 1 n, f i j := by
    simp only [A,f,eq,card_filter]
  have symm (i j : ℕ) : f i j = f j i := by simp only [f,Nat.add_comm (c i) (c j)]
  have diag : (∑ j ∈ Icc 1 n, f j j) = ∑ z : ZMod q, if z = -z then A z else 0 := by
    have h := (regroup (fun z => if z = -z then 1 else 0)).symm
    simpa [f,eq,mul_ite] using h
  change (∑ z : ZMod q, A z*A (-z)) = _ + ∑ z : ZMod q, if z=-z then A z else 0
  rw [regroup (fun z => A (-z))]
  simp_rw [row]
  rw [triangle_count _ _ symm,diag]
  simp only [f,card_filter]

lemma floor_layers {q : ℕ} (hq : 0 < q) (h n : ℕ) (lo : h*q ≤ n) (hi : n ≤ (h+1)*q) :
    2*(∑ j ∈ range n, j/q) + q*h*(h+1) = 2*h*n := by
  induction h generalizing n with
  | zero =>
    have le : n ≤ q := by simpa using hi
    have z : (∑ j ∈ range n, j/q) = 0 :=
      sum_eq_zero fun j hj => Nat.div_eq_of_lt ((mem_range.mp hj).trans_le le)
    simp [z]
  | succ h ih =>
    let b := (h+1)*q
    have old := ih b (by dsimp [b]; nlinarith) (by rfl)
    have finish : (∑ j ∈ Ico b n, j/q) = (n-b)*(h+1) := by
      calc
        _ = ∑ _j ∈ Ico b n, (h+1) := sum_congr rfl (fun j hj =>
          Nat.div_eq_of_lt_le (mem_Ico.mp hj).1 ((mem_Ico.mp hj).2.trans_le hi))
        _ = _ := by simp [Nat.card_Ico]
    rw [←sum_range_add_sum_Ico (fun j => j/q) (show b ≤ n from lo),finish]
    have add := Nat.sub_add_cancel (show b ≤ n from lo)
    have mul := congrArg (fun x => 2*(h+1)*x) add
    dsimp [b] at *
    nlinarith only [old,mul]

lemma fixed_class (a h : ℕ) : h*(a+a)+a ≤ a*a + h*(h+1) := by
  rcases le_or_gt a h with le | lt
  · have u : 0 ≤ (h:ℤ)-a := by omega
    exact_mod_cast (show (h:ℤ)*(a+a)+a ≤ a*a+h*(h+1) by
      nlinarith only [mul_nonneg u (show 0 ≤ (h:ℤ)+1-a by omega)])
  · have u : 0 ≤ (a:ℤ)-h-1 := by omega
    exact_mod_cast (show (h:ℤ)*(a+a)+a ≤ a*a+h*(h+1) by
      nlinarith only [mul_nonneg u (show 0 ≤ (a:ℤ)-h by omega)])

/-- Each odd modulus covers the entire balanced-index count up to five times its size. -/
lemma five_blocks {q n : ℕ} (hq : 0 < q) (odd : Odd q) (size : n ≤ 5*q) :
    (∑ j ∈ range n, j/q) ≤ ∑ j ∈ Icc 1 n, ((Ico 1 j).filter (fun i => q ∣ c i+c j)).card := by
  classical
  by_cases hn : n=0
  · simp [hn]
  let : NeZero q := ⟨hq.ne'⟩
  let A (z : ZMod q) := ((Icc 1 n).filter (fun i => (c i : ZMod q) = z)).card
  let h := min 4 (n/q)
  have h4 : h ≤ 4 := min_le_left _ _
  have low : h*q ≤ n := (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self _ _)
  have high : n ≤ (h+1)*q := by
    by_cases small : n/q ≤ 4
    · simp only [h,min_eq_right small]
      have upper := Nat.lt_mul_div_succ n hq
      rw [Nat.mul_comm] at upper
      exact upper.le
    · simpa [h,min_eq_left (by omega : 4 ≤ n/q)] using size
  have one (z : ZMod q) : h*(A z+A (-z)) + (if z = -z then A z else 0) ≤
      A z*A (-z)+h*(h+1) := by
    by_cases eq : z = -z
    · simpa only [←eq,if_true] using fixed_class (A z) h
    · obtain ⟨lz,uz⟩ := population_bounds (n:=n) (by omega) hq odd z
      obtain ⟨ln,un⟩ := population_bounds (n:=n) (by omega) hq odd (-z)
      change _ ≤ A z at lz
      change A z ≤ _ at uz
      change _ ≤ A (-z) at ln
      change A (-z) ≤ _ at un
      simp only [if_neg eq,add_zero]
      exact opposite_product _ _ _ (by omega) (by omega) h4
  have all := sum_le_sum (s:=(univ : Finset (ZMod q))) (fun z _ => one z)
  have total : (∑ z : ZMod q, A z) = n := by
    have e := card_eq_sum_card_fiberwise (s:=Icc 1 n) (t:=(univ : Finset (ZMod q)))
      (f:=fun i : ℕ => (c i : ZMod q)) (fun i _ => mem_univ _)
    simpa [A] using e.symm
  have neg : (∑ z : ZMod q, A (-z)) = n :=
    (Fintype.sum_equiv (Equiv.neg _) _ A (fun _ => rfl)).trans total
  have prod := product_count n q
  change (∑ z : ZMod q, A z*A (-z)) = 2*_ + (∑ z : ZMod q, if z=-z then A z else 0) at prod
  simp only [sum_add_distrib,←mul_sum,total,neg,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at all
  rw [prod] at all
  have eq := floor_layers hq h n low high
  nlinarith only [all,eq]

/-- The total dyadic multiplicity comparison. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → (sf (n-1)).factorization 2 ≤ (v n).factorization 2

/-- At odd prime powers strictly below one fifth of the prefix length, compare opposite
residues among composite values with equal residues among their indices. -/
def H2 : Prop := ∀ n p k : ℕ, p.Prime → p ≠ 2 → 1 ≤ k → 5*p^k < n →
    (∑ j ∈ range n, j/p^k) ≤ ∑ j ∈ Icc 1 n, ((Ico 1 j).filter
      (fun i => p^k ∣ c i+c j)).card

lemma all_levels (small : H2) {n p k : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hk : 1 ≤ k) :
    (∑ j ∈ range n, j/p^k) ≤ ∑ j ∈ Icc 1 n, ((Ico 1 j).filter
      (fun i => p^k ∣ c i+c j)).card := by
  by_cases h : 5*p^k < n
  · exact small n p k hp ho hk h
  exact five_blocks (pow_pos hp.pos _) (hp.odd_of_ne_two ho).pow (by omega)

lemma denominator_levels {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) :
    (sf (n-1)).factorization p = ∑ k ∈ Ico 1 (n+1), ∑ j ∈ range n, j/p^k := by
  unfold sf
  rw [Nat.sub_add_cancel hn,Nat.factorization_prod_apply (fun j _ => Nat.factorial_ne_zero j),sum_comm]
  apply sum_congr rfl
  intro j hj
  exact Nat.factorization_factorial hp ((Nat.log_le_self p j).trans_lt (by have := mem_range.mp hj; omega))

lemma numerator_levels {n p : ℕ} (hp : p.Prime) :
    (∑ k ∈ Ico 1 (n+1), ∑ j ∈ Icc 1 n, ((Ico 1 j).filter (fun i => p^k ∣ c i+c j)).card)
      ≤ (v n).factorization p := by
  have nz (i j : ℕ) : c i+c j ≠ 0 := by have := c_ge_four i; omega
  unfold v
  rw [Nat.factorization_prod_apply (fun j _ => prod_ne_zero_iff.mpr fun i _ => nz i j),sum_comm]
  apply sum_le_sum
  intro j _
  rw [Nat.factorization_prod_apply (fun i _ => nz i j)]
  simp_rw [card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [←card_filter,Nat.factorization_eq_card_pow_dvd _ hp]
  apply card_le_card
  intro k hk
  obtain ⟨hm,hd⟩ := mem_filter.mp hk
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp hm).1,Nat.lt_of_pow_dvd_right (nz i j) hp.two_le hd⟩,hd⟩

/-- Unconditional part of the original divisibility, including all powers of p. -/
lemma large_prime_valuation {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (ho : p ≠ 2)
    (large : n ≤ 5*p) : (sf (n-1)).factorization p ≤ (v n).factorization p := by
  rw [denominator_levels hn hp]
  apply le_trans _ (numerator_levels hp)
  apply sum_le_sum
  intro k hk
  have hk' := (mem_Ico.mp hk).1
  have grow := Nat.le_self_pow (n:=k) (by omega) p
  exact five_blocks (pow_pos hp.pos _) (hp.odd_of_ne_two ho).pow (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a203533.main := by
  intro two small n hn
  have hs : sf (n-1) ≠ 0 := prod_ne_zero_iff.mpr (fun j _ => Nat.factorial_ne_zero j)
  have hv : v n ≠ 0 := prod_ne_zero_iff.mpr (fun j _ => prod_ne_zero_iff.mpr
    (fun i _ => by have := c_ge_four i; omega))
  apply (Nat.factorization_le_iff_dvd hs hv).mp
  intro p
  by_cases prime : p.Prime
  · by_cases even : p=2
    · subst p; exact two n hn
    by_cases large : n ≤ 5*p
    · exact large_prime_valuation hn prime even large
    rw [denominator_levels hn prime]
    exact (sum_le_sum (fun k hk => all_levels small prime even (mem_Ico.mp hk).1)).trans
      (numerator_levels prime)
  · simp [Nat.factorization_eq_zero_of_not_prime _ prime]

end OMA.R_oeis_a203533_R2
