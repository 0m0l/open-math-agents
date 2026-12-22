import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3
import Mathlib

/-! References.
* E. E. Kummer, Ueber die Ergaenzungssaetze zu den allgemeinen Reciprocitaetsgesetzen, J. Reine Angew. Math. 44 (1852), 93-146
  (Kummer theorem: the p-adic valuation of a binomial coefficient counts the carries). -/

/-! A negative cyclotomic layer charges the repeated prime when its simple
shift forest cannot land on a sufficiently close Mersenne leaf. -/

open scoped BigOperators
open Finset Relation

namespace Erdos1052LayerCharge

private theorem odd_edge_growth {x y : ℕ} (hx : Odd x) (hy : Odd y)
    (hx1 : 1 < x) (hd : x ∣ 1 + y) : 2 * x - 1 ≤ y := by
  obtain ⟨k, hk⟩ := hd
  have hxmod := Nat.odd_iff.mp hx
  have hymod := Nat.odd_iff.mp hy
  have hkmod : k % 2 = 0 := by
    have h := congrArg (· % 2) hk
    rw [Nat.add_mod, Nat.mul_mod, hxmod, hymod] at h
    simpa using h.symm
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  have hk2 : 2 ≤ k := by omega
  have hlarge := Nat.mul_le_mul_left x hk2
  omega

private theorem telescoping_cap (S : Finset ℕ) (A : ℕ) (hA : 1 < A)
    (hmin : ∀ x ∈ S, A ≤ x)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x < y → 2 * x - 1 ≤ y) :
    (∏ x ∈ S, ((x : ℚ) + 1) / x) ≤ ((A : ℚ) + 1) / ((A : ℚ) - 1) := by
  induction S using Finset.induction_on_min generalizing A with
  | empty =>
    simp only [Finset.prod_empty]
    have ha : (1 : ℚ) < A := by exact_mod_cast hA
    apply (le_div_iff₀ (sub_pos.mpr ha)).mpr
    linarith
  | insert x S hlt ih =>
    have hxS : x ∉ S := fun hx => (lt_irrefl x) (hlt x hx)
    have hx : A ≤ x := hmin x (Finset.mem_insert_self _ _)
    have hx1 : 1 < x := hA.trans_le hx
    have ht := ih (2 * x - 1) (by omega)
      (fun y hy => hsep x (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hy) (hlt y hy))
      (fun u hu v hv => hsep u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv))
    have haQ : (1 : ℚ) < A := by exact_mod_cast hA
    have hxQ : (1 : ℚ) < x := by exact_mod_cast hx1
    have haxQ : (A : ℚ) ≤ x := by exact_mod_cast hx
    have hxQ0 : (0 : ℚ) < x := by linarith
    have hxden : (0 : ℚ) < (x : ℚ) - 1 := by linarith
    have hsub : (((2 * x - 1 : ℕ) : ℚ)) = 2 * (x : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl
    rw [Finset.prod_insert hxS]
    calc
      _ ≤ (((x : ℚ) + 1) / x) * (((((2 * x - 1 : ℕ) : ℚ)) + 1) /
          ((((2 * x - 1 : ℕ) : ℚ)) - 1)) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
        rw [hsub]
        have hd : (2 * (x : ℚ) - 1 - 1) ≠ 0 := by linarith
        field_simp [ne_of_gt hxQ0, ne_of_gt hxden, hd,
          show (x : ℚ) * 2 - 1 - 1 ≠ 0 by linarith]; ring
      _ ≤ _ := by
        apply (div_le_div_iff₀ hxden (sub_pos.mpr haQ)).mpr
        nlinarith

private theorem prod_one_sub_ge {I : Finset ℕ} {z : ℕ → ℚ}
    (hz : ∀ i ∈ I, 0 ≤ z i ∧ z i ≤ 1) :
    1 - (∑ i ∈ I, z i) ≤ ∏ i ∈ I, (1 - z i) := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have hzi := hz i (Finset.mem_insert_self _ _)
    have hrest : ∀ j ∈ I, 0 ≤ z j ∧ z j ≤ 1 :=
      fun j hj => hz j (Finset.mem_insert_of_mem hj)
    have hs : 0 ≤ ∑ j ∈ I, z j := Finset.sum_nonneg (fun j hj => (hrest j hj).1)
    have hm := mul_le_mul_of_nonneg_left (ih hrest) (sub_nonneg.mpr hzi.2)
    nlinarith [mul_nonneg hzi.1 hs]

private def weight (p : ℕ) : ℚ := ((p : ℚ) + 1) / p

private def bottom (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun p => ¬ ∃ q ∈ S, q ∣ p+1)

private theorem weight_gt_one {p : ℕ} (hp : 0 < p) : 1 < weight p := by
  unfold weight
  exact (lt_div_iff₀ (by exact_mod_cast hp)).2 (by linarith)

private theorem forest_price (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (unique : ∀ c ∈ S, ∀ p ∈ S, ∀ q ∈ S, c ∣ p+1 → c ∣ q+1 → p = q) :
    (∏ p ∈ S, weight p) ≤ ∏ p ∈ bottom S, ((p : ℚ)+1)/((p : ℚ)-1) := by
  classical
  let edge := fun x y => x ∈ S ∧ y ∈ S ∧ x ∣ y+1
  have grow : ∀ {x y}, edge x y → 2*x-1 ≤ y := by
    rintro x y ⟨hx,hy,hd⟩
    exact odd_edge_growth ((hS x hx).1.odd_of_ne_two (hS x hx).2)
      ((hS y hy).1.odd_of_ne_two (hS y hy).2) (hS x hx).1.one_lt (by simpa [Nat.add_comm] using hd)
  have strict : ∀ {x y}, edge x y → x < y := by
    intro x y h
    have ht := grow h
    have hx := (hS x h.1).1.two_le
    omega
  have upward : Relator.RightUnique edge :=
    fun _ _ _ h h' => unique _ h.1 _ h.2.1 _ h'.2.1 h.2.2 h'.2.2
  have reach_le : ∀ {x y}, ReflTransGen edge x y → x ≤ y := by
    intro x y h
    induction h with
    | refl => exact le_rfl
    | tail _ hs ih => exact ih.trans (strict hs).le
  have reach (x : ℕ) (hx : x ∈ S) : ∃ y ∈ bottom S, ReflTransGen edge y x := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      by_cases hh : ∃ q ∈ S, q ∣ x+1
      · obtain ⟨q,hq,hd⟩ := hh
        have h : edge q x := ⟨hq,hx,hd⟩
        obtain ⟨y,hy,hr⟩ := ih q (strict h) hq
        exact ⟨y,hy,hr.tail h⟩
      · exact ⟨x,Finset.mem_filter.mpr ⟨hx,hh⟩,ReflTransGen.refl⟩
  let leaf (x : ℕ) := if hx : x ∈ S then (reach x hx).choose else 0
  have spec (x : ℕ) (hx : x ∈ S) : leaf x ∈ bottom S ∧ ReflTransGen edge (leaf x) x := by
    simpa only [leaf, dif_pos hx] using (reach x hx).choose_spec
  have hpart : (∏ y ∈ bottom S, ∏ x ∈ S.filter (fun x => leaf x = y), weight x) = ∏ x ∈ S, weight x :=
    Finset.prod_fiberwise_of_maps_to (fun x hx => (spec x hx).1) weight
  rw [← hpart]
  apply Finset.prod_le_prod
  · intro y hy
    exact Finset.prod_nonneg fun x hx => zero_le_one.trans
      (weight_gt_one (hS x (Finset.mem_filter.mp hx).1).1.pos).le
  · intro y hy
    have hyS := (Finset.mem_filter.mp hy).1
    apply telescoping_cap _ y (hS y hyS).1.one_lt
    · intro x hx
      obtain ⟨hs,he⟩ := Finset.mem_filter.mp hx
      exact reach_le (he ▸ (spec x hs).2)
    · intro x hx z hz hlt
      obtain ⟨hxS,hxl⟩ := Finset.mem_filter.mp hx
      obtain ⟨hzS,hzl⟩ := Finset.mem_filter.mp hz
      have hxr : ReflTransGen edge y x := hxl ▸ (spec x hxS).2
      have hzr : ReflTransGen edge y z := hzl ▸ (spec z hzS).2
      rcases ReflTransGen.total_of_right_unique upward hxr hzr with h | h
      · rcases h.cases_head with he | ⟨u,hu,huz⟩
        · exact (hlt.ne he).elim
        · exact (grow hu).trans (reach_le huz)
      · exact (hlt.not_ge (reach_le h)).elim

private theorem leaf_form (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2)
    (closed : ∀ p ∈ S, ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ S)
    (p : ℕ) (hp : p ∈ bottom S) : ∃ k : ℕ, k.Prime ∧ p = mersenne k := by
  obtain ⟨hpS,hpL⟩ := Finset.mem_filter.mp hp
  rcases (p+1).eq_two_pow_or_exists_odd_prime_and_dvd with ⟨k,hk⟩ | ⟨q,hq,hd,hodd⟩
  · have hval : p = mersenne k := by unfold mersenne; omega
    exact ⟨k,(hval ▸ (hS p hpS).1).of_mersenne,hval⟩
  · have hq2 : q ≠ 2 := fun he => by rw [he] at hodd; norm_num at hodd
    exact (hpL ⟨q,closed p hpS q hq hq2 hd,hd⟩).elim

private theorem geometric_sum_bound (I : Finset ℕ) (c : ℚ) (hc : 0 ≤ c) :
    (∑ i ∈ I, c * (1/2 : ℚ)^i) ≤ 2*c := by
  let N := I.sup id + 1
  have sub : I ⊆ Finset.range N := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)).trans ?_
  rw [← Finset.mul_sum]
  have h := geom_sum_mul_neg (1/2 : ℚ) N
  have hpow : 0 ≤ (1/2 : ℚ)^N := by positivity
  have hsum : (∑ i ∈ Finset.range N, (1/2 : ℚ)^i) ≤ 2 := by linarith
  nlinarith [mul_nonneg hc (sub_nonneg.mpr hsum)]

private theorem large_leaves_price (A : ℕ) (L : Finset ℕ)
    (hL : ∀ p ∈ L, ∃ k : ℕ, A+3 ≤ k ∧ p = mersenne k) :
    (∏ p ∈ L, ((p : ℚ)+1)/((p : ℚ)-1)) ≤ (1 - 1/(2*(2 : ℚ)^A))⁻¹ := by
  let idx := fun p => Nat.log 2 (p+1) - (A+3)
  let encode := fun i => mersenne (A+3+i)
  have left (p : ℕ) (hp : p ∈ L) : encode (idx p) = p := by
    obtain ⟨k,hk,rfl⟩ := hL p hp
    dsimp [idx,encode]
    rw [succ_mersenne,Nat.log_pow (by decide),Nat.add_sub_of_le hk]
  have injective_on : Set.InjOn idx L := fun p hp q hq eq =>
    (left p hp).symm.trans ((congrArg encode eq).trans (left q hq))
  let C : ℚ := 1/(4*(2 : ℚ)^A)
  let z := fun i => C * (1/2 : ℚ)^i
  have x_le : (1 : ℚ) ≤ 2^A := one_le_pow₀ (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  have hC' : C ≤ 1/4 := by
    dsimp [C]
    rw [div_le_div_iff₀ (by positivity : (0 : ℚ) < 4*2^A) (by norm_num : (0 : ℚ) < 4)]
    linarith
  have hz : ∀ i ∈ L.image idx, 0 ≤ z i ∧ z i ≤ 1 := by
    intro i _
    have bound : (1/2 : ℚ)^i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact ⟨by dsimp [z]; positivity, (mul_le_of_le_one_right hC.le bound).trans (by linarith)⟩
  have factor (i : ℕ) : ((encode i : ℚ)+1)/((encode i : ℚ)-1) = (1-z i)⁻¹ := by
    let k := A+3+i
    have hpow : 0 < (2 : ℚ)^k := by positivity
    have hden : (2 : ℚ)^k - 2 ≠ 0 := by
      have hk : 3 ≤ k := by dsimp [k]; omega
      have h := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hk
      norm_num at h
      linarith
    have hcast : (mersenne k : ℚ) = (2 : ℚ)^k-1 := by
      unfold mersenne
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
      push_cast
      rfl
    have hz' : z i = 2/(2 : ℚ)^k := by
      dsimp [z,C,k]
      rw [pow_add,pow_add,div_pow]
      norm_num
      field_simp
      ring
    change ((mersenne k : ℚ)+1)/((mersenne k : ℚ)-1) = _
    rw [hcast,hz', show 1-2/(2 : ℚ)^k = ((2 : ℚ)^k-2)/(2 : ℚ)^k by field_simp,inv_div]
    ring_nf
  have hsum := geometric_sum_bound (L.image idx) C hC.le
  have hsum' : (∑ i ∈ L.image idx, z i) ≤ 1/(2*(2 : ℚ)^A) := by
    refine hsum.trans_eq ?_
    dsimp [C]
    field_simp
    ring
  have bpos : 0 < 1-1/(2*(2 : ℚ)^A) := by
    have h : (1 : ℚ)/(2*2^A) ≤ 1/2 :=
      (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
    linarith
  calc
    _ = ∏ p ∈ L, ((encode (idx p) : ℚ)+1)/((encode (idx p) : ℚ)-1) := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [left p hp]
    _ = ∏ i ∈ L.image idx, ((encode i : ℚ)+1)/((encode i : ℚ)-1) := by
      rw [Finset.prod_image injective_on]
    _ = (∏ i ∈ L.image idx, (1-z i))⁻¹ := by
      simp_rw [factor,Finset.prod_inv_distrib]
    _ ≤ _ := inv_anti₀ bpos ((sub_le_sub_left hsum' 1).trans (prod_one_sub_ge hz))


private theorem near_power_obstruction (S : Finset ℕ) (A p C B : ℕ)
    (hA : 8 ≤ A) (evenA : Even A) (badExp : ¬ (A+1).Prime) (hp : 3 ≤ p)
    (hS : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
    (unique : ∀ c ∈ S, ∀ q ∈ S, ∀ r ∈ S, c ∣ q+1 → c ∣ r+1 → q = r)
    (closed : ∀ q ∈ S, ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ S)
    (hC : C*(2^A+1) = (2^A)^p+1)
    (balance : (C : ℚ) * (∏ q ∈ S, weight q) = 2^B)
    (mass : (∏ q ∈ S, weight q) < 2) : False := by
  let X : ℚ := 2^A
  let Y : ℚ := X^(p-1)
  let W := ∏ q ∈ S, weight q
  have hx8 : (256 : ℚ) ≤ X := by
    change (2 : ℚ)^8 ≤ 2^A
    exact pow_le_pow_right₀ (by norm_num) hA
  have hx : 0 < X := by linarith
  have hy : 0 < Y := pow_pos hx _
  have hyx : X^2 ≤ Y := pow_le_pow_right₀ (by linarith) (by omega)
  have hY : (2:ℚ)^(A*(p-1)) = Y := by rw [pow_mul]
  have hc : (C : ℚ)*(X+1) = X*Y+1 := by
    have h := congrArg (fun n : ℕ => (n : ℚ)) hC
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,
      ← pow_succ', show p-1+1=p by omega, X,Y] using h
  have cpos : (0 : ℚ) < C := by
    have hr : 0 < X*Y+1 := by positivity
    have hn : 0 ≤ (C : ℚ) := by positivity
    by_contra! h
    have hn' : (C : ℚ) = 0 := by linarith
    rw [hn',zero_mul] at hc
    linarith
  have hc_lt : (C : ℚ) < Y := by
    apply (mul_lt_mul_iff_left₀ (by positivity : 0 < X+1)).mp
    rw [hc]
    have : 1 < Y := by nlinarith only [hx8,hyx]
    linarith
  have hc_double : Y < 2*C := by
    apply (mul_lt_mul_iff_left₀ (by positivity : 0 < X+1)).mp
    have h := mul_pos (show 0 < X-1 by linarith) hy
    linarith only [hc,h]
  have w_ge : 1 ≤ W := Finset.one_le_prod fun q hq => (weight_gt_one (hS q hq).1.pos).le
  have pow_ge : (C : ℚ) ≤ 2^B := by
    rw [← balance]
    exact le_mul_of_one_le_right cpos.le w_ge
  have pow_lt : (2 : ℚ)^B < 2*C := by
    rw [← balance,mul_comm 2]
    exact mul_lt_mul_of_pos_left mass cpos
  have B_eq : B = A*(p-1) := by
    rcases lt_trichotomy B (A*(p-1)) with h | h | h
    · have hh := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (Nat.succ_le_of_lt h)
      rw [pow_succ,hY] at hh
      linarith
    · exact h
    · have hh := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (Nat.succ_le_of_lt h)
      rw [pow_succ,hY] at hh
      linarith
  rw [B_eq,hY] at balance
  have w_eq : W = Y*(X+1)/(X*Y+1) := by
    apply (eq_div_iff (by positivity : X*Y+1 ≠ 0)).mpr
    rw [← hc,← mul_assoc,mul_comm W (C : ℚ),balance]
  have w_small : W < 1+1/X := by
    rw [w_eq]
    apply (div_lt_iff₀ (by positivity : 0 < X*Y+1)).mpr
    have form : 1 + 1/X = (X+1)/X := by rw [add_div, div_self hx.ne']
    rw [form,div_mul_eq_mul_div]
    apply (lt_div_iff₀ hx).mpr
    linarith
  have w_large : (1-1/(2*X))⁻¹ < W := by
    have hxx : 0 < 2*X-1 := by linarith
    rw [w_eq,show 1-1/(2*X) = (2*X-1)/(2*X) by field_simp,inv_div]
    apply (div_lt_div_iff₀ hxx (by positivity : 0 < X*Y+1)).mpr
    have hYbig : 2*X < (X-1)*Y := by
      have hfirst : 2*X < X^2 := by nlinarith [sq_nonneg (X-3)]
      exact hfirst.trans_le (hyx.trans (le_mul_of_one_le_left hy.le (by linarith)))
    linarith only [hYbig]
  have high_leaf (q : ℕ) (hq : q ∈ bottom S) : ∃ k, A+3 ≤ k ∧ q = mersenne k := by
    obtain ⟨k,hkp,hqk⟩ := leaf_form S hS closed q hq
    have hqS := (Finset.mem_filter.mp hq).1
    have hkA : A < k := by
      by_contra! h
      have hqX : (q : ℚ) < X := by
        have hq1 : q+1 ≤ 2^A := by rw [hqk,succ_mersenne]; exact Nat.pow_le_pow_right (by decide) h
        have hne : q < 2^A := by omega
        dsimp [X]
        exact_mod_cast hne
      have hqpos : (0 : ℚ) < q := by exact_mod_cast (hS q hqS).1.pos
      have hweight : 1+1/X < weight q := by
        unfold weight
        rw [add_div, div_self hqpos.ne',add_comm]
        have := (div_lt_div_iff₀ hx hqpos).mpr (by linarith : (1:ℚ)*q < 1*X)
        linarith
      have hle : weight q ≤ W := by
        have hl := Finset.prod_le_prod_of_subset_of_one_le (f := weight)
          (Finset.singleton_subset_iff.mpr hqS)
          (fun r hr => zero_le_one.trans (weight_gt_one (hS r ((Finset.singleton_subset_iff.mpr hqS) hr)).1.pos).le)
          (fun r hr _ => (weight_gt_one (hS r hr).1.pos).le)
        simpa using hl
      linarith
    have hn1 : k ≠ A+1 := fun he => badExp (he ▸ hkp)
    have hn2 : k ≠ A+2 := by
      intro he
      have hEven : Even k := he ▸ (evenA.add (by decide : Even 2))
      have htwo : k = 2 := (hkp.dvd_iff_eq (by decide : (2 : ℕ) ≠ 1)).mp
        (even_iff_two_dvd.mp hEven)
      omega
    exact ⟨k,by omega,hqk⟩
  exact w_large.not_ge ((forest_price S hS unique).trans (large_leaves_price A (bottom S) high_leaf))


private structure ForestData (P : Finset ℕ) (a e : ℕ) : Prop where
  prime : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 257
  child : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, q ∣ p+1 → q ∈ P
  parent_unique : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 →
    ∀ p ∈ P, ∀ t ∈ P, q ∣ p+1 → q ∣ t+1 → p = t
  seed : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ 2^a+1 → q ∈ P
  seed_separate : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ 2^a+1 → ∀ p ∈ P, ¬ q ∣ p+1
  seed_nosq : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q^2 ∣ 2^a+1
  shift_nosq : ∀ q, q.Prime → q ≠ 2 → q ≠ 257 → ∀ p ∈ P, ¬ q^2 ∣ p+1
  balance : (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*257^e*∏ p ∈ P, p

private def up (P : Finset ℕ) (c p : ℕ) : Prop := c ∈ P ∧ p ∈ P ∧ c ∣ p+1

private noncomputable def descendants (P : Finset ℕ) (C : ℕ) : Finset ℕ := by
  classical
  exact P.filter fun p => ∃ r ∈ P, r ∣ C ∧ ReflTransGen (up P) p r

private theorem descendants_iff {P : Finset ℕ} {C p : ℕ} :
    p ∈ descendants P C ↔ p ∈ P ∧ ∃ r ∈ P, r ∣ C ∧ ReflTransGen (up P) p r := by
  classical
  exact Finset.mem_filter

private theorem prime_prod_val {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (q : ℕ) :
    (∏ p ∈ P, p).factorization q = if q ∈ P then 1 else 0 := by
  rw [Nat.factorization_prod_apply (fun p hp => (hP p hp).ne_zero)]
  rw [show (∑ p ∈ P, p.factorization q) = ∑ p ∈ P, (if p = q then 1 else 0) by
    apply Finset.sum_congr rfl
    intro p hp
    rw [(hP p hp).factorization,Finsupp.single_apply]]
  exact Finset.sum_ite_eq' P q (fun _ => 1)

private theorem forest_product_lt_two {P : Finset ℕ} {a e : ℕ} (data : ForestData P a e)
    {S : Finset ℕ} (hS : S ⊆ P) : (∏ q ∈ S, weight q) < 2 := by
  have h₁ : (∏ q ∈ S, weight q) ≤ ∏ q ∈ P, weight q :=
    Finset.prod_le_prod_of_subset_of_one_le hS
      (fun q hq => zero_le_one.trans (weight_gt_one (data.prime q (hS hq)).1.pos).le)
      (fun q hq _ => (weight_gt_one (data.prime q hq).1.pos).le)
  refine h₁.trans_lt ?_
  let V := ∏ p ∈ P, (p : ℚ)
  let U := ∏ p ∈ P, ((p : ℚ)+1)
  let A : ℚ := 2^a
  let E : ℚ := 257^e
  have vpos : 0 < V := Finset.prod_pos fun p hp => by exact_mod_cast (data.prime p hp).1.pos
  have apos : 0 < A := by dsimp [A]; positivity
  have epos : 0 < E := by dsimp [E]; positivity
  have hx : (A+1)*(1+E)*U = 2*A*E*V := by
    have h := congrArg (fun n : ℕ => (n : ℚ)) data.balance
    push_cast at h
    rw [pow_succ'] at h
    simpa only [A,E,U,V] using h
  have ht : A*E < (A+1)*(1+E) := by nlinarith
  have goal : U < 2*V := by
    apply (mul_lt_mul_iff_right₀ (by positivity : 0 < (A+1)*(1+E))).mp
    rw [hx]
    nlinarith only [mul_lt_mul_of_pos_right ht vpos]
  unfold weight
  rw [Finset.prod_div_distrib]
  exact (div_lt_iff₀ vpos).mpr goal

private theorem free_balance {P : Finset ℕ} {a e C : ℕ} (data : ForestData P a e)
    (Cdiv : C ∣ 2^a+1) (Cfree : ¬ 257 ∣ C)
    (no257 : ∀ q ∈ descendants P C, ¬ 257 ∣ q+1) :
    ∃ B : ℕ, (C : ℚ) * (∏ q ∈ descendants P C, weight q) = 2^B := by
  classical
  let T := descendants P C
  let F := C * ∏ p ∈ T, (p+1)
  let V := ∏ p ∈ T, p
  have tsub : T ⊆ P := fun p hp => (descendants_iff.mp hp).1
  have c0 : C ≠ 0 := by
    rintro rfl
    simp at Cdiv
  have v0 : V ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (data.prime p (tsub hp)).1.ne_zero
  have f0 : F ≠ 0 := mul_ne_zero c0 (Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity)
  have closed (p : ℕ) (hp : p ∈ T) (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
      (hd : q ∣ p+1) : q ∈ T := by
    have hq257 : q ≠ 257 := fun eq => no257 p hp (eq ▸ hd)
    have hqp := data.child q hq hq2 hq257 p (tsub hp) hd
    obtain ⟨_,r,hr,hdr,hreach⟩ := descendants_iff.mp hp
    exact descendants_iff.mpr ⟨hqp,r,hr,hdr,hreach.head ⟨hqp,tsub hp,hd⟩⟩
  have fdiv : F ∣ 2^(a+1)*257^e*(∏ p ∈ P, p) := by
    rw [← data.balance]
    have div := mul_dvd_mul Cdiv (Finset.prod_dvd_prod_of_subset T P (fun p => p+1) tsub)
    simpa only [F,mul_assoc,mul_comm,mul_left_comm] using dvd_mul_of_dvd_left div (1+257^e)
  have rhs_val {q : ℕ} (h2 : q ≠ 2) (h257 : q ≠ 257) :
      (2^(a+1)*257^e*(∏ p ∈ P,p)).factorization q = if q ∈ P then 1 else 0 := by
    rw [Nat.factorization_mul (by positivity)
      (Finset.prod_ne_zero_iff.mpr fun p hp => (data.prime p hp).1.ne_zero),
      Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Finsupp.add_apply,
      Nat.prime_two.factorization_pow,(by norm_num : Nat.Prime 257).factorization_pow,
      Finsupp.single_eq_of_ne h2,Finsupp.single_eq_of_ne h257,zero_add,zero_add,
      prime_prod_val (fun p hp => (data.prime p hp).1)]
  have v2 : V.factorization 2 = 0 := by
    dsimp only [V]
    rw [prime_prod_val (fun p hp => (data.prime p (tsub hp)).1),if_neg]
    exact fun h => (data.prime 2 (tsub h)).2.1 rfl
  let B := F.factorization 2
  have hEq : F = 2^B*V := by
    apply Nat.eq_of_factorization_eq f0 (mul_ne_zero (by positivity) v0)
    intro q
    by_cases hq : q.Prime
    · rw [Nat.factorization_mul (by positivity) v0,Finsupp.add_apply,Nat.prime_two.factorization_pow]
      rcases eq_or_ne q 2 with rfl | hq2
      · rw [Finsupp.single_eq_same,v2,add_zero]
      rw [Finsupp.single_eq_of_ne hq2,zero_add]
      dsimp only [V]
      rw [prime_prod_val (fun p hp => (data.prime p (tsub hp)).1)]
      by_cases hqT : q ∈ T
      · rw [if_pos hqT]
        have qdiv : q ∣ F := by
          obtain ⟨_,r,hr,hd,reach⟩ := descendants_iff.mp hqT
          rcases reach.cases_head with eq | ⟨p,he,hpr⟩
          · exact dvd_mul_of_dvd_left (eq.symm ▸ hd) _
          · have hp : p ∈ T := descendants_iff.mpr ⟨he.2.1,r,hr,hd,hpr⟩
            exact dvd_mul_of_dvd_right (he.2.2.trans (Finset.dvd_prod_of_mem (fun j => j+1) hp)) _
        have rr0 : 2^(a+1)*257^e*(∏ p ∈ P,p) ≠ 0 := mul_ne_zero (by positivity)
          (Finset.prod_ne_zero_iff.mpr fun p hp => (data.prime p hp).1.ne_zero)
        have hle := ((Nat.factorization_le_iff_dvd f0 rr0).mpr fdiv) q
        have upper := rhs_val hq2 (data.prime q (tsub hqT)).2.2
        rw [upper,if_pos (tsub hqT)] at hle
        exact le_antisymm hle ((hq.dvd_iff_one_le_factorization f0).mp qdiv)
      · rw [if_neg hqT]
        apply Nat.factorization_eq_zero_of_not_dvd
        intro qdiv
        rcases hq.dvd_mul.mp qdiv with hqC | hqp
        · have hq257 : q ≠ 257 := fun eq => Cfree (eq ▸ hqC)
          have hp := data.seed q hq hq2 hq257 (hqC.trans Cdiv)
          exact hqT (descendants_iff.mpr ⟨hp,q,hp,hqC,.refl⟩)
        · obtain ⟨p,hp,hd⟩ := (hq.prime.dvd_finsetProd_iff _).mp hqp
          exact hqT (closed p hp q hq hq2 hd)
    · rw [Nat.factorization_eq_zero_of_not_prime _ hq,Nat.factorization_eq_zero_of_not_prime _ hq]
  refine ⟨B,?_⟩
  have hcast := congrArg (fun n : ℕ => (n : ℚ)) hEq
  simp only [F,V,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_prod,Nat.cast_one] at hcast
  simp only [weight,Finset.prod_div_distrib]
  have hV : (∏ p ∈ T, (p : ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => by
    exact_mod_cast (data.prime p (tsub hp)).1.ne_zero
  rw [← mul_div_assoc,div_eq_iff hV]
  exact hcast


private theorem force_charge {P : Finset ℕ} {a e C A p : ℕ} (data : ForestData P a e)
    (hd : C ∣ 2^a+1) (hf : ¬ 257 ∣ C)
    (hA : 8 ≤ A) (evenA : Even A) (badExp : ¬(A+1).Prime) (hp : 3 ≤ p)
    (hC : C*(2^A+1) = (2^A)^p+1) :
    ∃ q ∈ descendants P C, 257 ∣ q+1 := by
  by_contra! no257
  let S := descendants P C
  have hsub : S ⊆ P := fun q hq => (descendants_iff.mp hq).1
  have hs (q : ℕ) (hq : q ∈ S) := data.prime q (hsub hq)
  have unique (c : ℕ) (hc : c ∈ S) (q : ℕ) (hq : q ∈ S) (r : ℕ) (hr : r ∈ S)
      (h₁ : c ∣ q+1) (h₂ : c ∣ r+1) : q = r :=
    data.parent_unique c (hs c hc).1 (hs c hc).2.1 (hs c hc).2.2 q (hsub hq) r (hsub hr) h₁ h₂
  have closed (q : ℕ) (hq : q ∈ S) (r : ℕ) (hr : r.Prime) (hr2 : r ≠ 2)
      (hrd : r ∣ q+1) : r ∈ S := by
    have hn : r ≠ 257 := fun eq => no257 q hq (eq ▸ hrd)
    have hmem := data.child r hr hr2 hn q (hsub hq) hrd
    obtain ⟨_,t,ht,htd,htt⟩ := descendants_iff.mp hq
    exact descendants_iff.mpr ⟨hmem,t,ht,htd,htt.head ⟨hmem,hsub hq,hrd⟩⟩
  obtain ⟨B,balance⟩ := free_balance data hd hf no257
  exact near_power_obstruction S A p C B hA evenA badExp hp
    (fun q hq => ⟨(hs q hq).1,(hs q hq).2.1⟩) unique closed hC balance (forest_product_lt_two data hsub)

private def front (p t : ℕ) : ℕ := 2^(8*p^t)+1

private def layer (p t : ℕ) : ℕ := front p (t+1) / front p t

private theorem front_dvd_seed {a m p t : ℕ} (ha : a = 8*m) (hm : Odd m) (h : p^t ∣ m) :
    front p t ∣ 2^a+1 := by
  obtain ⟨q,hq⟩ := h
  have hod := (Nat.odd_mul.mp (hq ▸ hm)).2
  rw [ha,hq,← mul_assoc,pow_mul]
  simpa only [front,one_pow] using hod.nat_add_dvd_pow_add_pow (2^(8*p^t)) 1

private theorem front_dvd {p i j : ℕ} (podd : Odd p) (h : i ≤ j) : front p i ∣ front p j :=
  front_dvd_seed rfl podd.pow (pow_dvd_pow p h)

private theorem layer_mul_front {p t : ℕ} (podd : Odd p) : layer p t * front p t = front p (t+1) :=
  Nat.div_mul_cancel (front_dvd podd (Nat.le_succ _))

private theorem layer_dvd {a m p t : ℕ} (ha : a = 8*m) (hm : Odd m) (podd : Odd p)
    (ht : p^(t+1) ∣ m) : layer p t ∣ 2^a+1 :=
  (show layer p t ∣ front p (t+1) from ⟨front p t,(layer_mul_front podd).symm⟩).trans
    (front_dvd_seed ha hm ht)

private theorem sq_forbidden {P : Finset ℕ} {a e q : ℕ} (data : ForestData P a e)
    (ha : 0 < a) (v : (2^a+1).factorization 257 = 1) (hq : q.Prime) : ¬ q^2 ∣ 2^a+1 := by
  intro h
  rcases eq_or_ne q 2 with rfl | hq2
  · have hd := (show 2 ∣ (2:ℕ)^2 by decide).trans h
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow_self 2 ha.ne') (n := 1)).mpr hd)
  rcases eq_or_ne q 257 with rfl | hq257
  · have hv := (hq.pow_dvd_iff_le_factorization (by positivity : 2^a+1 ≠ 0)).mp h
    omega
  · exact data.seed_nosq q hq hq2 hq257 h

private theorem layer_free {a m p t : ℕ} (ha : a = 8*m) (hm : Odd m) (podd : Odd p)
    (v : (2^a+1).factorization 257 = 1) (ht : p^(t+1) ∣ m) : ¬ 257 ∣ layer p t := by
  intro hc
  have h0 : 257 ∣ front p 0 := by norm_num [front]
  have hf := h0.trans (front_dvd podd (Nat.zero_le t))
  have hh : 257^2 ∣ front p (t+1) := by
    rw [← layer_mul_front podd,pow_two]
    exact mul_dvd_mul hc hf
  have hh' := hh.trans (front_dvd_seed ha hm ht)
  have b := ((by norm_num : Nat.Prime 257).pow_dvd_iff_le_factorization
    (by positivity : 2^a+1 ≠ 0)).mp hh'
  omega

private theorem layer_value {p t : ℕ} (podd : Odd p) :
    layer p t*(2^(8*p^t)+1) = (2^(8*p^t))^p+1 := by
  calc
    _ = front p (t+1) := layer_mul_front podd
    _ = _ := by simp only [front,pow_succ,mul_assoc,pow_mul]

private theorem exponent_composite {p t : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (ht : Even t) :
    ¬ (8*p^t+1).Prime := by
  have np : ¬ 3 ∣ p := fun hd => hp3 (((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hd).symm)
  have hmod : p%3 = 1 ∨ p%3 = 2 := by omega
  have hsq : p^2%3 = 1 := by
    rw [pow_two,Nat.mul_mod]
    rcases hmod with h | h <;> simp [h]
  obtain ⟨j,rfl⟩ := ht
  have hd : p^(j+j)%3 = 1 := by
    rw [← two_mul,pow_mul,Nat.pow_mod,hsq,one_pow]
    decide
  have hdiv : 3 ∣ 8*p^(j+j)+1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,Nat.mul_mod,hd]
  intro pp
  have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp hdiv
  have hpos := pow_pos hp.pos (j+j)
  omega

private theorem order_from_front {p t r : ℕ} (hodd : Odd p) (hr : r.Prime) (h : r ∣ front p t) :
    orderOf (-(256 : ZMod r)) ∣ p^t := by
  let _ : Fact r.Prime := ⟨hr⟩
  apply orderOf_dvd_of_pow_eq_one
  have hz := (ZMod.natCast_eq_zero_iff _ r).mpr h
  simp only [front,pow_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] at hz
  norm_num at hz
  have hneg : (256 : ZMod r)^(p^t) = -1 := eq_neg_of_add_eq_zero_left hz
  rw [(hodd.pow : Odd (p^t)).neg_pow,hneg,neg_neg]

private theorem common_front {p q i j r : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hpo : Odd p) (hqo : Odd q) (hr : r.Prime)
    (h : r ∣ front p i) (h' : r ∣ front q j) : r = 257 := by
  have hcop := (((Nat.coprime_primes hp hq).mpr hne).pow_left i).pow_right j
  have ho := Nat.dvd_gcd (order_from_front hpo hr h) (order_from_front hqo hr h')
  rw [hcop.gcd_eq_one] at ho
  have h1 := congrArg (fun t => (-(256 : ZMod r))^t) (Nat.dvd_one.mp ho)
  rw [pow_orderOf_eq_one,pow_one] at h1
  have hzero : (257 : ZMod r) = 0 := by linear_combination h1
  have hd : r ∣ 257 := (ZMod.natCast_eq_zero_iff 257 r).mp (by simpa using hzero)
  exact (Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp hd


private theorem layer_dvd_front {p t : ℕ} (h : Odd p) : layer p t ∣ front p (t+1) :=
  ⟨front p t,(layer_mul_front h).symm⟩

private theorem three_not_div_m {P : Finset ℕ} {a e m : ℕ} (data : ForestData P a e)
    (ha : a = 8*m) (hm : Odd m) : ¬ 3 ∣ m := by
  intro h3
  have h := (show 97 ∣ front 3 1 by decide).trans
    (front_dvd_seed ha hm (by simpa using h3 : 3^1 ∣ m))
  have hmem := data.seed 97 (by norm_num) (by decide) (by decide) h
  exact data.shift_nosq 7 (by norm_num) (by decide) (by decide) 97 hmem (by decide)

private theorem charge_budget {P : Finset ℕ} {a e : ℕ} (data : ForestData P a e) :
    (P.filter fun p => 257 ∣ p+1).card ≤ e := by
  let S := P.filter fun p => 257 ∣ p+1
  have hdiv : 257^S.card ∣ (∏ p ∈ S, (p+1)) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p hp => (Finset.mem_filter.mp hp).2
  have hdiv' := hdiv.trans (Finset.prod_dvd_prod_of_subset _ _ (fun p => p+1) (Finset.filter_subset _ _))
  have h := dvd_mul_of_dvd_right hdiv' ((2^a+1)*(1+257^e))
  rw [data.balance] at h
  have nz := Finset.prod_ne_zero_iff.mpr (fun p hp => (data.prime p hp).1.ne_zero)
  have hval := ((by norm_num : Nat.Prime 257).pow_dvd_iff_le_factorization
    (mul_ne_zero (by positivity) nz)).mp h
  have nh : 257 ∉ P := fun hp => (data.prime 257 hp).2.2 rfl
  rw [Nat.factorization_mul (by positivity) nz,Finsupp.add_apply,
    Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    Nat.prime_two.factorization_pow,(by norm_num : Nat.Prime 257).factorization_pow,
    Finsupp.single_eq_of_ne (by decide : (257 : ℕ) ≠ 2),Finsupp.single_eq_same,
    prime_prod_val (fun p hp => (data.prime p hp).1),if_neg nh,zero_add,add_zero] at hval
  exact hval

private theorem count_charged {α : Type*} {P : Finset ℕ} {a e : ℕ}
    (data : ForestData P a e) (I : Finset α) (C : α → ℕ)
    (div : ∀ i ∈ I, C i ∣ 2^a+1)
    (charge : ∀ i ∈ I, ∃ q ∈ descendants P (C i), 257 ∣ q+1)
    (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ r, r.Prime → ¬ (r ∣ C i ∧ r ∣ C j)) :
    I.card ≤ e := by
  classical
  have rightUnique : Relator.RightUnique (up P) := by
    intro r p q hp hq
    obtain ⟨hprime,hr2,hr257⟩ := data.prime r hp.1
    exact data.parent_unique r hprime hr2 hr257 p hp.2.1 q hq.2.1 hp.2.2 hq.2.2
  have end_of_path {i : α} (hi : i ∈ I) {r s : ℕ} (hr : r ∈ P) (hd : r ∣ C i)
      (path : ReflTransGen (up P) r s) : r = s := by
    rcases path.cases_head with eq | ⟨q,hq,_⟩
    · exact eq
    · obtain ⟨pr,hr2,hr257⟩ := data.prime r hr
      exact (data.seed_separate r pr hr2 hr257 (hd.trans (div i hi)) q hq.2.1 hq.2.2).elim
  have disjointness {i j : α} (hi : i ∈ I) (hj : j ∈ I) (neq : i ≠ j) {q : ℕ}
      (hq : q ∈ descendants P (C i)) (hq' : q ∈ descendants P (C j)) : False := by
    obtain ⟨_,r,hr,hd,hrp⟩ := descendants_iff.mp hq
    obtain ⟨_,s,hs,he,hsp⟩ := descendants_iff.mp hq'
    have eq : r = s := by
      rcases ReflTransGen.total_of_right_unique rightUnique hrp hsp with path | path
      · exact end_of_path hi hr hd path
      · exact (end_of_path hj hs he path).symm
    exact sep i hi j hj neq r (data.prime r hr).1 ⟨hd,eq.symm ▸ he⟩
  choose f hf hg using charge
  let select : α → ℕ := fun i => if hi : i ∈ I then f i hi else 0
  have hcard : I.card ≤ (P.filter fun p => 257 ∣ p+1).card := by
    apply Finset.card_le_card_of_injOn select
    · intro i hi
      change i ∈ I at hi
      have hp := (descendants_iff.mp (hf i hi)).1
      change select i ∈ P.filter fun p => 257 ∣ p+1
      simpa only [select,dif_pos hi] using Finset.mem_filter.mpr ⟨hp,hg i hi⟩
    · intro i hi j hj eq
      change i ∈ I at hi
      change j ∈ I at hj
      simp only [select,dif_pos hi,dif_pos hj] at eq
      by_contra hneq
      exact disjointness hi hj hneq (hf i hi) (eq.symm ▸ hf j hj)
  exact hcard.trans (charge_budget data)

private theorem count_layers {P : Finset ℕ} {a e m : ℕ} (data : ForestData P a e)
    (ha : a = 8*m) (ha0 : 0 < a) (hm : Odd m) (v : (2^a+1).factorization 257 = 1) :
    m.primeFactors.card ≤ e ∧ ∀ p ∈ m.primeFactors, m.factorization p ≤ 2*e := by
  classical
  have hp (p : ℕ) (hp : p ∈ m.primeFactors) := Nat.prime_of_mem_primeFactors hp
  have po (p : ℕ) (hp : p ∈ m.primeFactors) : Odd p := hm.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
  have p3 (p : ℕ) (hp : p ∈ m.primeFactors) : p ≠ 3 :=
    fun eq => three_not_div_m data ha hm (eq ▸ Nat.dvd_of_mem_primeFactors hp)
  have carrier {p t : ℕ} (hpS : p ∈ m.primeFactors) (ht : p^(t+1) ∣ m) (heven : Even t) :
      ∃ q ∈ descendants P (layer p t), 257 ∣ q+1 := by
    have prime := hp p hpS
    have odd := po p hpS
    have pbig : 3 ≤ p := by
      have hne := odd.not_two_dvd_nat
      have htwo := prime.two_le
      by_contra! small
      have eq : p = 2 := by omega
      exact hne (eq ▸ dvd_rfl)
    apply force_charge data (layer_dvd ha hm odd ht) (layer_free ha hm odd v ht) _ _
      (exponent_composite prime (p3 p hpS) heven) pbig (layer_value odd)
    · have hpos := pow_pos prime.pos t
      omega
    · exact even_iff_two_dvd.mpr (dvd_mul_of_dvd_left (by decide : 2 ∣ 8) _)
  constructor
  · apply count_charged data m.primeFactors (fun p => layer p 0)
    · intro p hpS
      apply layer_dvd ha hm (po p hpS)
      simpa using Nat.dvd_of_mem_primeFactors hpS
    · intro p hpS
      exact carrier hpS (by simpa using Nat.dvd_of_mem_primeFactors hpS) (by decide)
    · rintro p hpS q hqS hne r hprime ⟨hr,hr'⟩
      have oddp := po p hpS
      have oddq := po q hqS
      have he := common_front (hp p hpS) (hp q hqS) hne oddp oddq hprime
        (hr.trans (layer_dvd_front oddp)) (hr'.trans (layer_dvd_front oddq))
      exact layer_free ha hm oddp v (by simpa using Nat.dvd_of_mem_primeFactors hpS) (he ▸ hr)
  · intro p hpS
    let J := Finset.range ((m.factorization p + 1)/2)
    have dp (j : ℕ) (hj : j ∈ J) : p^(2*j+1) ∣ m := by
      apply ((hp p hpS).pow_dvd_iff_le_factorization hm.pos.ne').mpr
      exact by have := Finset.mem_range.mp hj; omega
    have odp := po p hpS
    have separate {i j r : ℕ} (hi : i ∈ J) (hj : j ∈ J) (hij : i < j) (hr : r.Prime)
        (hri : r ∣ layer p (2*i)) (hrj : r ∣ layer p (2*j)) : False := by
      have hrd : r ∣ front p (2*j) := hri.trans ((layer_dvd_front odp).trans (front_dvd odp (by omega)))
      have hsq : r^2 ∣ front p (2*j+1) := by
        rw [← layer_mul_front odp,pow_two]
        exact mul_dvd_mul hrj hrd
      exact sq_forbidden data ha0 v hr (hsq.trans (front_dvd_seed ha hm (dp j hj)))
    have hcount : J.card ≤ e := by
      apply count_charged data J (fun j => layer p (2*j))
      · intro j hj; exact layer_dvd ha hm odp (dp j hj)
      · intro j hj
        exact carrier hpS (dp j hj) (even_iff_two_dvd.mpr (dvd_mul_right 2 j))
      · rintro i hi j hj hne r hr ⟨hl,hh⟩
        rcases lt_or_gt_of_ne hne with hij | hji
        · exact separate hi hj hij hr hl hh
        · exact separate hj hi hji hr hh hl
    rw [Finset.card_range] at hcount
    omega

private theorem bound_divisor_count :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3.H2 := by
  classical
  open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts) in
  open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow) in
  open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated) in
  open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3 (exclude_seed_multiple seed_valuation) in
  intro E
  refine ⟨(2*E+1)^E,?_⟩
  intro n hn unique ha _ hE
  let a := padicValNat 2 n
  let m := a/8
  let e := n.factorization 257
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ))
  have hm : Odd m := ⟨a/16,by change a%16=8 at ha; dsimp [m]; omega⟩
  have ha8 : a = 8*m := by change a%16=8 at ha; dsimp [m]; omega
  have a0 : 0 < a := by change a%16=8 at ha; omega
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn, simple⟩ := simple_of_unique_repeated hn.2.ne' unique
  obtain ⟨hP, balance⟩ := kernel_balance_one hn (hz.mem_primeFactors hzn hn.2.ne') (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at balance
  change (2^a+1)*(1+257^e)*(∏ p ∈ P, (p+1)) = 2^(a+1)*257^e*∏ p ∈ P, p at balance
  change ∀ p ∈ P, p.Prime ∧ p ≠ 2 at hP
  obtain ⟨child,root,parent,sep,nsq,nsqshift,_,_⟩ := facts hP (prime_dvd_prime_pow (e := e) hz) balance
  have data : ForestData P a e := {
    prime := fun p hp => ⟨(hP p hp).1,(hP p hp).2,fun he => (Finset.mem_filter.mp hp).2 (by simp [he])⟩
    child := fun q hq hq2 hqz => child q hq hq2 (by simpa using hqz)
    parent_unique := fun q hq hq2 hqz => parent q hq hq2 (by simpa using hqz)
    seed := fun q hq hq2 hqz => root q hq hq2 (by simpa using hqz)
    seed_separate := fun q hq hq2 hqz => sep q hq hq2 (by simpa using hqz)
    seed_nosq := fun q hq hq2 hqz => (by
      simpa only [pow_two] using nsq q hq hq2 (by simpa using hqz))
    shift_nosq := fun q hq hq2 hqz => (by
      simpa only [pow_two] using nsqshift q hq hq2 (by simpa using hqz))
    balance := balance }
  have hnot := exclude_seed_multiple (P := P) ha data.seed (parent 3 Nat.prime_three (by decide) (by decide))
  have hs := seed_valuation ha hnot
  obtain ⟨support_size, exponent_size⟩ := count_layers data ha8 a0 hm hs
  change m.divisors.card ≤ _
  rw [Nat.card_divisors hm.pos.ne']
  calc
    _ ≤ ∏ _p ∈ m.primeFactors, (2*E+1) := Finset.prod_le_prod' fun p hp => by
      have hl := exponent_size p hp
      change e ≤ E at hE
      omega
    _ ≤ _ := by
      rw [Finset.prod_const]
      exact Nat.pow_le_pow_right (by omega) (support_size.trans hE)

end Erdos1052LayerCharge

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R3.H2 :=
  Erdos1052LayerCharge.bound_divisor_count
