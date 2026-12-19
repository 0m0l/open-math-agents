import OMAReductions.R_oeis_a359795_R1_H1_R1
import Mathlib

/-!
# A359795: wider exclusion for two exceptional weights

If the later exceptional exponent is large, congruence of the linear
part forces a long consecutive run of ordinary weights. The product
of those weights rules out collision through a quadratic bound on the
later exponent. The remaining six-element ordinary supports are excluded
by three small, kernel-checked initial-run certificates. No ordinary
weight can reach the later exceptional index even outside the band.

The existing parent reduction is due to RoaringRagnar and the contributors
credited there. The modular-three and least-index interface used below
comes from jknollm's merged sibling reduction. The forced-run argument,
quadratic band and fixed-cardinality certificates are proved here.
Credit: @Hiphex.
-/

/-!
# Restrictions on odd cross-family collisions in A359795

The two weighted sums have the same least index in a collision. Modulo three,
the parameter-three sum is one and the parameter-one sum is
`1 + x + x^2 - |S|`, where `x = ∑ i ∈ S, 2^(i+1)`.
This excludes `|S| ≡ 1 (mod 3)`. Positivity excludes a singleton right set
and either containment of the two sets. If both sets have three elements,
the highest-degree terms and the shared least index bound the required ratio
of their dyadic products strictly between eight and sixteen.
-/

-- Credit: @jknollm

/-! Congruence obstructions for cross-family collisions in A359795. -/
namespace DottyCrossSupport

private def weighted (b : ℕ) (S : Finset ℕ) : ℕ :=
  ∑ I ∈ S.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2^(i+1)

@[simp] theorem weighted_empty (b : ℕ) : weighted b ∅ = 1 := by simp [weighted]

theorem weighted_insert (b i : ℕ) (S : Finset ℕ) (hi : i ∉ S) :
    weighted b (insert i S) = weighted b S + b*2^(i+1)*weighted (b+1) S := by
  unfold weighted
  rw [Finset.sum_powerset_insert hi]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro I hI
  have hi' : i ∉ I := fun h => hi (Finset.mem_powerset.mp hI h)
  rw [Finset.card_insert_of_notMem hi', Finset.prod_insert hi',
    Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
  ring

private def digitSum (S : Finset ℕ) : ZMod 3 :=
  ∑ i ∈ S, 2^(i+1)

theorem weighted_three_mod (S : Finset ℕ) : (weighted 3 S : ZMod 3) = 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => simp [weighted_insert 3 i S hi, ih, show (3:ZMod 3)=0 by decide]

private theorem weighted_two_mod (S : Finset ℕ) :
    (weighted 2 S : ZMod 3) = 1 + 2*digitSum S := by
  induction S using Finset.induction_on with
  | empty => simp [digitSum]
  | @insert i S hi ih =>
    simp only [weighted_insert 2 i S hi, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, ih, show (2:ℕ)+1=3 by decide, weighted_three_mod, mul_one, digitSum, Finset.sum_insert hi]
    ring

theorem weighted_one_mod (S : Finset ℕ) :
    (weighted 1 S : ZMod 3) = 1 + digitSum S + digitSum S^2 - (S.card:ZMod 3) := by
  induction S using Finset.induction_on with
  | empty => simp [digitSum]
  | @insert i S hi ih =>
    have hx : ((2:ZMod 3)^(i+1))^2 = 1 := by
      rw [← pow_mul, Nat.mul_comm (i+1) 2, pow_mul, show (2:ZMod 3)^2=1 by decide, one_pow]
    simp only [weighted_insert 1 i S hi, one_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, ih, show (1:ℕ)+1=2 by decide, weighted_two_mod, digitSum, Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_one]
    linear_combination -hx

theorem no_collision_of_card_one_mod_three {S T : Finset ℕ} (hs : S.card % 3 = 1) :
    weighted 1 S ≠ weighted 3 T := by
  intro h
  have hc : (S.card:ZMod 3) = 1 := by
    apply (ZMod.natCast_eq_natCast_iff' S.card 1 3).mpr
    exact hs
  have hd := congrArg (fun n : ℕ => (n:ZMod 3)) h
  rw [weighted_three_mod, weighted_one_mod, hc] at hd
  have hf : ∀ s : ZMod 3, 1+s+s^2-1 ≠ 1 := by decide
  exact hf _ hd

theorem weighted_mod_one (b k : ℕ) (S : Finset ℕ) (h : ∀ i ∈ S, k ≤ i) :
    weighted b S ≡ 1 [MOD 2^(k+1)] := by
  induction S using Finset.induction_on generalizing b with
  | empty => simp only [weighted_empty]; rfl
  | @insert i S hi ih =>
    rw [weighted_insert b i S hi]
    have hki := h i (Finset.mem_insert_self _ _)
    have hd : 2^(k+1) ∣ b*2^(i+1)*weighted (b+1) S :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega)) _) _
    have hh := ih b (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa only [add_zero] using hh.add (Nat.modEq_zero_iff_dvd.mpr hd)

theorem modulo_at_least_index (b s : ℕ) (S : Finset ℕ) (hs : s ∈ S)
    (hmin : ∀ j ∈ S, s ≤ j) :
    weighted b S ≡ 1 + b*2^(s+1) [MOD 2^(s+2)] := by
  have hlarge (j : ℕ) (hj : j ∈ S.erase s) : s+1 ≤ j := by
    have hne := (Finset.mem_erase.mp hj).1
    have hle := hmin j (Finset.mem_of_mem_erase hj)
    omega
  have hErase := weighted_insert b s (S.erase s) (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hs] at hErase
  rw [hErase]
  have h1 := weighted_mod_one b (s+1) (S.erase s) hlarge
  have h2 := weighted_mod_one (b+1) (s+1) (S.erase s) hlarge
  simpa only [mul_one] using h1.add (h2.mul_left (b*2^(s+1)))

private theorem not_modulo_one_at_least_index (b s : ℕ) (hb : Odd b) (S : Finset ℕ)
    (hs : s ∈ S) (hmin : ∀ j ∈ S, s ≤ j) :
    ¬ weighted b S ≡ 1 [MOD 2^(s+2)] := by
  intro h
  have hh := (modulo_at_least_index b s S hs hmin).symm.trans h
  have hd := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' (c := 1)
    (show 1+b*2^(s+1) ≡ 1+0 [MOD 2^(s+2)] by simpa using hh))
  rw [show s+2=(s+1)+1 by omega, pow_succ, mul_comm b, Nat.mul_dvd_mul_iff_left (by positivity)] at hd
  exact hb.not_two_dvd_nat hd

theorem least_index_agrees (S T : Finset ℕ) (hS : S.Nonempty) (hT : T.Nonempty)
    (he : weighted 1 S = weighted 3 T) : S.min' hS = T.min' hT := by
  rcases lt_trichotomy (S.min' hS) (T.min' hT) with h | h | h
  · have ht := weighted_mod_one 3 (S.min' hS+1) T (fun j hj =>
      Nat.succ_le_of_lt (h.trans_le (Finset.min'_le T j hj)))
    exact False.elim (not_modulo_one_at_least_index 1 _ (by decide) S
      (Finset.min'_mem S hS) (Finset.min'_le S) (he.symm ▸ ht))
  · exact h
  · have hs := weighted_mod_one 1 (T.min' hT+1) S (fun j hj =>
      Nat.succ_le_of_lt (h.trans_le (Finset.min'_le S j hj)))
    exact False.elim (not_modulo_one_at_least_index 3 _ (by decide) T
      (Finset.min'_mem T hT) (Finset.min'_le T) (he ▸ hs))

theorem weighted_mono (b : ℕ) {S T : Finset ℕ} (h : S ⊆ T) : weighted b S ≤ weighted b T := by
  unfold weighted
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.mpr h) (fun _ _ _ => Nat.zero_le _)


open Finset

private theorem wodd (b : ℕ) (S : Finset ℕ) : Odd (weighted b S) := by
  have h := weighted_mod_one b 0 S (fun _ _ => Nat.zero_le _)
  exact Nat.odd_iff.mpr (by simpa [Nat.ModEq] using h)

private theorem weighted_high (b k : ℕ) (P R : Finset ℕ)
    (hs : ∀ r∈R, k≤r) :
    ∃ t : ℕ, weighted b (P∪R)=weighted b P+2^(k+1)*t := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert r R hr ih =>
    obtain ⟨t,ht⟩ := ih (fun i hi => hs i (Finset.mem_insert_of_mem hi))
    have er : P∪insert r R = insert r (P∪R) := by ext; simp [or_left_comm]
    rw [er]
    by_cases H : r ∈ P∪R
    · exact ⟨t,by rwa [Finset.insert_eq_of_mem H]⟩
    · have hk : k≤r := hs r (Finset.mem_insert_self _ _)
      obtain ⟨d,hd⟩ : 2^(k+1) ∣ (2:ℕ)^(r+1) := pow_dvd_pow _ (by omega)
      refine ⟨t+b*d*weighted (b+1) (P∪R),?_⟩
      rw [weighted_insert b r _ H,ht,hd]
      ring

private theorem prefix_odd_delta (P R : Finset ℕ) (hr : R.Nonempty)
    (hd : Disjoint P R) :
    ∃ t : ℕ, Odd t ∧
    weighted 1 (P∪R)=weighted 1 P+2^(R.min' hr+1)*t := by
  classical
  let j := R.min' hr
  have hj : j ∈ R := Finset.min'_mem R hr
  have hP : j ∉ P := by
    intro h
    exact Finset.disjoint_left.mp hd h hj
  have higher : ∀ i ∈ R.erase j, j+1 ≤ i := by
    intro i hi
    have mn := Finset.min'_le R i (Finset.mem_of_mem_erase hi)
    have ne := (Finset.mem_erase.mp hi).1
    change j ≤ i at mn
    omega
  obtain ⟨u,hu⟩ := weighted_high 1 (j+1) (insert j P) (R.erase j) higher
  have eq : (insert j P)∪R.erase j=P∪R := by
    rw [Finset.insert_union,← Finset.union_insert,Finset.insert_erase hj]
  rw [eq,weighted_insert 1 j P hP,one_mul] at hu
  change _ = weighted 1 P + 2^(j+1)*weighted 2 P + 2^(j+1+1)*u at hu
  refine ⟨weighted 2 P+2*u,?_ ,?_⟩
  · obtain ⟨m,hm⟩ := wodd 2 P
    exact ⟨m+u,by omega⟩
  · rw [hu,pow_succ]; ring

private theorem not_next_div (i t : ℕ) (ht : Odd t) :
    ¬ 2^(i+1) ∣ (2:ℕ)^i*t := by
  intro H
  rw [pow_succ] at H
  exact ht.not_two_dvd_nat (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<(2:ℕ)^i) H)

private theorem pow_odd_unique (i j t u : ℕ) (ht : Odd t) (hu : Odd u)
    (h : (2:ℕ)^i*t=2^j*u) : i=j := by
  rcases lt_trichotomy i j with h1|h1|h1
  · exfalso
    apply not_next_div i t ht
    rw [h]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  · exact h1
  · exfalso
    apply not_next_div j u hu
    rw [← h]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _

private theorem singleton (b i : ℕ) : weighted b {i} = 1+b*2^(i+1) := by
  have e : ({i}:Finset ℕ) = insert i ∅ := rfl
  rw [e,weighted_insert b i ∅ (by simp),weighted_empty,weighted_empty,mul_one]

private theorem double (b i j : ℕ) (h : i≠j) :
    weighted b {i,j} = 1+b*(2^(i+1)+2^(j+1))+b*(b+1)*2^(i+1)*2^(j+1) := by
  rw [weighted_insert b i {j} (by simpa),singleton,singleton]
  ring

private theorem card_six (S : Finset ℕ) (s0 : S.Nonempty) (hEven : Even S.card)
    (i j : ℕ)
    (he : weighted 1 S = weighted 3 {i,j}) (hi : i ∈ S) (hj : i+1 ∈ S) (sep : i+1<j) :
    6≤ S.card := by
  by_contra! h
  have hc : S.card=2 ∨ S.card=4 := by
    have p := Finset.card_pos.mpr s0
    have m := Nat.even_iff.mp hEven
    omega
  rcases hc with h2|h4
  · have sub : ({i,i+1}:Finset ℕ) ⊆ S := by
      simp [Finset.insert_subset_iff,hi,hj]
    have card : ({i,i+1}:Finset ℕ).card=S.card := by simp [h2]
    have eqs := Finset.eq_of_subset_of_card_le sub card.ge
    rw [← eqs,double 1 _ _ (by omega),double 3 _ _ (by omega)] at he
    have B : (2:ℕ)^(i+1) ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have w : 0 < (2:ℕ)^(i+1) := by positivity
    have W := Nat.mul_le_mul_left ((2:ℕ)^(i+1)) B
    have ex : (2:ℕ)^(i+1+1)=2*2^(i+1) := by rw [pow_succ']
    rw [ex] at he
    nlinarith
  · exact no_collision_of_card_one_mod_three (S:=S) (T:={i,j}) (by simp [h4]) he

private theorem min_index (S : Finset ℕ) (i j : ℕ) (hij : i<j) (hS : S.Nonempty)
    (he : weighted 1 S = weighted 3 {i,j}) : S.min' hS=i := by
  have ht : ({i,j}:Finset ℕ).Nonempty := ⟨i,by simp⟩
  have mn : ({i,j}:Finset ℕ).min' ht=i := by
    apply le_antisymm (Finset.min'_le _ i (by simp))
    apply Finset.le_min'
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl|rfl <;> omega
  exact (least_index_agrees S {i,j} hS ht he).trans mn

private theorem prefix_second (S : Finset ℕ) (i j : ℕ) (hij : i+1<j) (hS : S.Nonempty)
    (he : weighted 1 S = weighted 3 {i,j}) :
    i∈S ∧ i+1∈S := by
  classical
  have mn := min_index S i j (by omega) hS he
  have hi := mn ▸ Finset.min'_mem S hS
  refine ⟨hi,?_⟩
  let R := S.erase i
  have hd : Disjoint ({i}:Finset ℕ) R := by simp [R]
  have ueq : ({i}:Finset ℕ)∪R = S := by simpa [R] using Finset.insert_erase hi
  by_contra! n
  have H (r : ℕ) (hr : r∈R) : i+2≤r := by
    have ne := (Finset.mem_erase.mp hr).1
    have B := Finset.min'_le S r (Finset.mem_erase.mp hr).2
    rw [mn] at B
    have er : r ≠ i+1 := fun e => n (e ▸ (Finset.mem_erase.mp hr).2)
    omega
  obtain ⟨u,hu⟩ := weighted_high 1 (i+2) {i} R H
  rw [ueq,he,singleton,double 3 _ _ (by omega)] at hu
  obtain ⟨v,hv⟩ : (2:ℕ)^(i+3) ∣ 2^(j+1) := pow_dvd_pow _ (by omega)
  have pow2 : (2:ℕ)^(i+3)=2^(i+2)*2 := by rw [pow_succ]
  have pow1 : (2:ℕ)^(i+2)=2^(i+1)*2 := by rw [pow_succ]
  rw [hv,pow2] at hu
  have hu' : (2:ℕ)^(i+2)* (1+2*(3+12*2^(i+1))*v) = 2^(i+2)*(2*u) := by
    rw [pow1] at hu ⊢
    ring_nf at hu ⊢
    omega
  have C := Nat.eq_of_mul_eq_mul_left (by positivity : 0<(2:ℕ)^(i+2)) hu'
  rw [mul_assoc 2] at C
  omega


/-- No nonconsecutive two-element exceptional support collides with an even
ordinary support in this band of exponent ratios. -/
theorem no_two_support_band (S : Finset ℕ) (i j : ℕ) (hS : S.Nonempty)
    (hEven : Even S.card) (hij : i+1<j) (band : j+1 ≤ 9*(i+1)+5) :
    weighted 1 S ≠ weighted 3 {i,j} := by
  classical
  intro eq
  obtain ⟨hi,hi'⟩ := prefix_second S i j hij hS eq
  have six := card_six S hS hEven i j eq hi hi' hij
  let P : Finset ℕ := {i,i+1}
  let R := S \ P
  have p2 : P.card=2 := by simp [P]
  have psub : P⊆S := by simp [P,Finset.insert_subset_iff,hi,hi']
  have ueq : P∪R=S := Finset.union_sdiff_of_subset psub
  have hd : Disjoint P R := Finset.disjoint_sdiff
  have r4 : 4≤R.card := by
    have H := Finset.card_sdiff_of_subset psub
    change R.card=S.card-P.card at H
    omega
  have rne : R.Nonempty := Finset.card_pos.mp (by omega)
  let l := R.min' rne
  have ll : l ∈ R := Finset.min'_mem R rne
  obtain ⟨t,oddT,hdiff⟩ := prefix_odd_delta P R rne hd
  rw [ueq,eq] at hdiff
  let w : ℕ := 2^(i+1)
  let v : ℕ := 2^(j+1)
  have w2 : 2≤w := by
    have H : (2:ℕ)^1 ≤ 2^(i+1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa [w] using H
  have wpos : 0<w := by omega
  have vw : w≤v := Nat.pow_le_pow_right (by decide) (by omega)
  have e2 : (2:ℕ)^(i+1+1)=2*w := by dsimp [w]; rw [pow_succ']
  have W1 : weighted 1 P = 1+3*w+4*w^2 := by
    dsimp [P]
    rw [double 1 _ _ (by omega),e2]
    ring
  have W2 : weighted 2 P = 1+6*w+12*w^2 := by
    dsimp [P]
    rw [double 2 _ _ (by omega),e2]
    ring
  have E : weighted 3 {i,j}=1+3*w+(3+12*w)*v := by
    rw [double 3 _ _ (by omega)]
    dsimp [w,v]; ring
  have G : (2:ℕ)^(l+1)*t + 4*w^2=(3+12*w)*v := by
    rw [W1,E] at hdiff
    change 1+3*w+(3+12*w)*v = 1+3*w+4*w^2+2^(l+1)*t at hdiff
    omega
  have ww : 4*w^2=(2:ℕ)^(2*(i+1)+2) := by
    dsimp [w]; rw [← pow_mul,show (4:ℕ)=2^2 by decide,← pow_add]
    congr 1
    omega
  have minBound : min (j+1) (2*(i+1)+2) ≤ l+1 := by
    by_contra! C
    have A : (2:ℕ)^(l+2) ∣ 4*w^2 := by
      rw [ww]; exact pow_dvd_pow _ (by omega)
    have B : (2:ℕ)^(l+2) ∣ (3+12*w)*v :=
      dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
    have H : (2:ℕ)^(l+2) ∣ 2^(l+1)*t := (Nat.dvd_add_iff_left A).mpr (G ▸ B)
    exact not_next_div (l+1) t oddT H
  by_cases small : j+1 ≤ 2*(i+1)+2
  · have Jr : j ≤ l := by rw [min_eq_left small] at minBound; omega
    have notP : l ∉ P := (Finset.mem_sdiff.mp ll).2
    have ssub : insert l P ⊆ S := Finset.insert_subset_iff.mpr
      ⟨(Finset.mem_sdiff.mp ll).1,psub⟩
    have U : weighted 1 (insert l P) ≤ weighted 3 {i,j} :=
      (weighted_mono 1 ssub).trans (le_of_eq eq)
    rw [weighted_insert 1 l P notP,one_mul,W1,W2,E] at U
    have vl : v ≤ (2:ℕ)^(l+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have L := Nat.mul_le_mul_right (1+6*w+12*w^2) vl
    have M : 3+12*w < 1+6*w+12*w^2 := by nlinarith
    have N := Nat.mul_lt_mul_of_pos_left M (by dsimp [v]; positivity : 0<v)
    rw [mul_comm (3+12*w) v] at U
    omega
  · have Jr : 2*(i+1)+2 ≤ l+1 := by rw [min_eq_right (by omega)] at minBound; exact minBound
    have entry (k : ℕ) (hk : k∈R) : 4*w^2 ≤ (2:ℕ)^(k+1) := by
      have L := Finset.min'_le R k hk
      change l ≤ k at L
      rw [ww]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have rl : (4*w^2)^4 ≤ ∏ k∈R, (2:ℕ)^(k+1) := by
      calc
        _ ≤ (4*w^2)^R.card := Nat.pow_le_pow_right (by positivity) r4
        _ = ∏ _k∈R, 4*w^2 := by rw [Finset.prod_const]
        _ ≤ _ := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) entry
    have ubS : 512*w^10 ≤ ∏ k∈S, (2:ℕ)^(k+1) := by
      calc
        _ = w*(2*w)*(4*w^2)^4 := by ring
        _ ≤ w*(2*w)*(∏ k∈R, (2:ℕ)^(k+1)) := Nat.mul_le_mul_left _ rl
        _ = _ := by
          rw [← ueq,Finset.prod_union hd]
          congr 1
          simp [P,e2,w]
    have weightLower : (∏ k∈S, (2:ℕ)^(k+1)) ≤ weighted 1 S := by
      unfold weighted
      have mem : S∈S.powerset := Finset.mem_powerset.mpr (by simp)
      have H := Finset.single_le_sum (f:=fun I : Finset ℕ =>
        (1:ℕ).ascFactorial I.card * ∏ k∈I, (2:ℕ)^(k+1))
        (fun _ _ => Nat.zero_le _) mem
      exact (Nat.le_mul_of_pos_left _ (by rw [Nat.one_ascFactorial]; positivity)).trans H
    have vv : v ≤ 32*w^9 := by
      have H : (2:ℕ)^(j+1) ≤ 2^(9*(i+1)+5) := Nat.pow_le_pow_right (by decide) band
      have E : (2:ℕ)^(9*(i+1)+5) = 32*w^9 := by
        rw [pow_add,show 9*(i+1)=(i+1)*9 by ring,pow_mul]
        dsimp [w]
        rw [mul_comm]
      rw [E] at H
      exact H
    have upper : weighted 3 {i,j} < 16*w*v := by
      rw [E]
      have A : 1 ≤ w*v := Nat.one_le_iff_ne_zero.mpr (by positivity : w*v≠0)
      have B : 0<v := by dsimp [v]; positivity
      have C := Nat.mul_le_mul_right v w2
      have J := Nat.mul_le_mul_left w vw
      nlinarith
    have high : 16*w*v ≤ 512*w^10 := by
      calc
        _ ≤ 16*w*(32*w^9) := Nat.mul_le_mul_left _ vv
        _ = _ := by ring
    exact (upper.trans_le high).not_ge (eq ▸ ubS.trans weightLower)

end DottyCrossSupport

namespace DottyCrossSupport
open Finset

private theorem weighted_linear (k : ℕ) (P R : Finset ℕ)
    (h : Disjoint P R) (hh : ∀ r∈R, k ≤ r) :
    ∃ u, weighted 1 (P∪R) =
      weighted 1 P + weighted 2 P*(∑ r∈R, 2^(r+1)) + (2^(k+1))^2*u := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert r R hr ih =>
    have d : Disjoint P R := h.mono_right (Finset.subset_insert _ _)
    have high : ∀ i∈R, k ≤ i := fun i hi => hh i (Finset.mem_insert_of_mem hi)
    obtain ⟨u,hu⟩ := ih d high
    obtain ⟨v,hv⟩ := weighted_high 2 k P R high
    have notP : r∉P := fun hp => (Finset.disjoint_left.mp h hp) (Finset.mem_insert_self _ _)
    have nm : r∉P∪R := by simp [notP,hr]
    have er : P∪insert r R = insert r (P∪R) := by ext; simp
    have hk : k ≤ r := hh r (Finset.mem_insert_self _ _)
    obtain ⟨g,hg⟩ : (2:ℕ)^(k+1) ∣ 2^(r+1) := pow_dvd_pow _ (by omega)
    refine ⟨u+g*v,?_⟩
    rw [er,weighted_insert 1 r _ nm,hu,hv,Finset.sum_insert hr,hg]
    ring

private theorem geom_sum (n : ℕ) : (∑ j∈Finset.range n, (2:ℕ)^j)+1=2^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,pow_succ]; omega

private theorem cover_by_sum (F : Finset ℕ) (n : ℕ)
    (h : (2:ℕ)^n ∣ 1+∑ j∈F, 2^j) : Finset.range n ⊆ F := by
  classical
  let L := F.filter (fun j => j<n)
  let H := F.filter (fun j => ¬ j<n)
  have ls : L ⊆ Finset.range n := fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  have sum : (∑ j∈L, (2:ℕ)^j)+(∑ j∈H, 2^j)=∑ j∈F, 2^j :=
    Finset.sum_filter_add_sum_filter_not F (fun j => j<n) _
  have DH : (2:ℕ)^n ∣ ∑ j∈H, 2^j := by
    apply Finset.dvd_sum
    intro j hj
    exact pow_dvd_pow _ (Nat.le_of_not_gt (Finset.mem_filter.mp hj).2)
  have D : (2:ℕ)^n ∣ 1+∑ j∈L, 2^j := by
    apply (Nat.dvd_add_iff_left DH).mpr
    rw [add_assoc,sum]
    exact h
  have Pos : 0 < 1+∑ j∈L, (2:ℕ)^j := by omega
  have Lo := Nat.le_of_dvd Pos D
  show Finset.range n ⊆ F
  suffices E : L=Finset.range n by
    rw [← E]
    exact Finset.filter_subset _ _
  by_contra HN
  have strict : L ⊂ Finset.range n := Finset.ssubset_iff_subset_ne.mpr ⟨ls,HN⟩
  have lt : (∑ j∈L, (2:ℕ)^j) < ∑ j∈Finset.range n, 2^j := by
    obtain ⟨t,ht,hL⟩ := Finset.exists_of_ssubset strict
    exact Finset.sum_lt_sum_of_subset ls ht hL (by positivity) (fun _ _ _ => Nat.zero_le _)
  have J := geom_sum n
  omega

/-- A very late second exceptional weight forces every ordinary weight of
exponent from 2(i+1)+2 through 3(i+1)+2. -/
theorem forced_run (S : Finset ℕ) (i j : ℕ) (hS : S.Nonempty)
    (late : 3*(i+1)+3  ≤  j+1) (eq : weighted 1 S=weighted 3 {i,j}) :
    ∀ z : ℕ, 2*(i+1)+1  ≤  z → z < 3*(i+1)+2 → z ∈ S := by
  classical
  obtain ⟨hi,hi'⟩ := prefix_second S i j (by omega) hS eq
  let P : Finset ℕ := {i,i+1}
  let R := S \ P
  let a := i+1
  let w : ℕ := 2^a
  let s := 2*a+2
  let L : ℕ := 2^(a+1)
  let U : ℕ := 2^s
  let v : ℕ := 2^(j+1)
  let C : ℕ := 1+3*w
  have hs : s-1+1=s := by dsimp [s] <;> omega
  have lu : U=L*L := by dsimp [U,L,s]; rw [← pow_add]; congr 1; omega
  have le : L=2*w := by dsimp [L,w]; rw [pow_succ']
  have ue : U=4*w^2 := by rw [lu,le]; ring
  have wP : weighted 1 P=C+U := by
    dsimp [P]
    rw [double 1 _ _ (by omega),ue]
    change 1+1*((2:ℕ)^(i+1)+2^(i+1+1))+1*(1+1)*2^(i+1)*2^(i+1+1)=C+4*w^2
    rw [show (2:ℕ)^(i+1+1)=2*w by dsimp [w,a]; rw [pow_succ']]
    dsimp [C,w,a]; ring
  have wQ : weighted 2 P=1+L*(3+6*w) := by
    dsimp [P]
    rw [double 2 _ _ (by omega),le,
      show (2:ℕ)^(i+1+1)=2*w by dsimp [w,a]; rw [pow_succ']]
    dsimp [w,a]; ring
  have W : weighted 3 {i,j}=C+(3+12*w)*v := by
    rw [double 3 _ _ (by omega)]
    dsimp [C,w,v,a]; ring
  have sub : P⊆S := by simp [P,Finset.insert_subset_iff,hi,hi']
  have un : P∪R=S := Finset.union_sdiff_of_subset sub
  have dis : Disjoint P R := Finset.disjoint_sdiff
  have high : ∀ r∈R, s  ≤  r+1 := by
    intro r hr
    have hn : R.Nonempty := ⟨r,hr⟩
    let m := R.min' hn
    obtain ⟨t,ht,D⟩ := prefix_odd_delta P R hn dis
    rw [un,eq,wP,W] at D
    have E : (2:ℕ)^(m+1)*t + U=(3+12*w)*v := by
      change C+(3+12*w)*v = C+U+2^(m+1)*t at D
      omega
    have mr : m ≤ r := Finset.min'_le R r hr
    by_contra! B
    have J : m+2 ≤ s := by omega
    have A : (2:ℕ)^(m+2) ∣ U := pow_dvd_pow _ J
    have B' : (2:ℕ)^(m+2) ∣ (3+12*w)*v := dvd_mul_of_dvd_right
      (pow_dvd_pow _ (by dsimp [s,a] at J; omega)) _
    have dd : (2:ℕ)^(m+2) ∣ 2^(m+1)*t :=
      (Nat.dvd_add_iff_left A).mpr (by rw [E]; exact B')
    exact not_next_div (m+1) t ht dd
  obtain ⟨q,hq⟩ := weighted_linear (s-1) P R dis (fun r hr => by have := high r hr; omega)
  rw [un,eq,W,wP,wQ,hs] at hq
  change C+(3+12*w)*v = C+U+(1+L*(3+6*w))*(∑ r∈R, (2:ℕ)^(r+1))+U^2*q at hq
  let F := R.image (fun r => r+1-s)
  let B : ℕ := ∑ k∈F, 2^k
  have eqsum : (∑ r∈R, (2:ℕ)^(r+1))=U*B := by
    dsimp [B,F]
    rw [Finset.sum_image (fun x hx y hy e => by
      have X := high x hx; have Y := high y hy; omega),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [show U*2^(x+1-s)=2^(x+1) by dsimp [U]; rw [← pow_add,show s+(x+1-s)=x+1 by have := high x hx; omega]]
  rw [eqsum] at hq
  obtain ⟨z,hz⟩ : U*L∣v := by
    dsimp [U,L,v]; rw [←pow_add]; exact pow_dvd_pow _ (by dsimp [a,s]; omega)
  have E : U*(L*((3+12*w)*z))=U*((1+B)+L*((3+6*w)*B+L*q)) := by
    rw [hz] at hq
    have M : (3+12*w)*(U*L*z) = U+ (1+L*(3+6*w))*(U*B)+U^2*q := by omega
    calc
      _ = (3+12*w)*(U*L*z) := by ring
      _ = _ := M
      _ = _ := by rw [show U^2=U*(L*L) by rw [← lu]; ring]; ring
  have E' := Nat.eq_of_mul_eq_mul_left (by dsimp [U]; positivity : 0<U) E
  have D : L ∣ 1+B := (Nat.dvd_add_iff_left (dvd_mul_right L _)).mpr
    (by rw [← E']; exact dvd_mul_right _ _)
  have all := cover_by_sum F (a+1) D
  intro t ht ht'
  have inF : t+1-s∈F := all (Finset.mem_range.mpr (by dsimp [s,a] at *; omega))
  obtain ⟨r,hr,eqt⟩ := Finset.mem_image.mp inF
  have er : r=t := by have H := high r hr; dsimp [s,a] at *; omega
  rw [← er]
  exact (Finset.mem_sdiff.mp hr).1

end DottyCrossSupport

namespace DottyCrossSupport
open Finset

/-- A quadratic-width band of nonconsecutive exceptional two-weight supports
cannot collide with any ordinary support of even cardinality. -/
theorem no_two_support_quadratic (S : Finset ℕ) (i j : ℕ) (hS : S.Nonempty)
    (hEven : Even S.card) (hij : i+1<j)
    (band : j+2 ≤ 2*(i+1)^2+5*(i+1)) :
    weighted 1 S ≠ weighted 3 {i,j} := by
  classical
  by_cases late : 3*(i+1)+3 ≤ j+1
  · intro eq
    obtain ⟨hi,hi'⟩ := prefix_second S i j hij hS eq
    let a := i+1
    let P : Finset ℕ := {i,i+1}
    let Q := Finset.Ico (2*a+1) (3*a+2)
    have pS : P ⊆ S := by simp [P,Finset.insert_subset_iff,hi,hi']
    have qS : Q ⊆ S := fun k h =>
      forced_run S i j hS late eq k (Finset.mem_Ico.mp h).1 (Finset.mem_Ico.mp h).2
    have dis : Disjoint P Q := by
      apply Finset.disjoint_left.mpr
      intro r hr hq
      have B := (Finset.mem_Ico.mp hq).1
      simp only [P,Finset.mem_insert,Finset.mem_singleton] at hr
      rcases hr with hr|hr <;> dsimp [a] at B <;> omega
    have size : Q.card=a+1 := by
      dsimp [Q]
      rw [Nat.card_Ico]
      omega
    have Qlow : ((2:ℕ)^(2*a+2))^(a+1) ≤ ∏ k∈Q, 2^(k+1) := by
      rw [← size, ← Finset.prod_const]
      refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun k hk => ?_)
      exact Nat.pow_le_pow_right (by decide) (by have := (Finset.mem_Ico.mp hk).1; omega)
    have PP : (∏ k∈P, (2:ℕ)^(k+1))=2^(2*a+1) := by
      dsimp [P]
      rw [Finset.prod_insert (by simp),Finset.prod_singleton,← pow_add]
      congr 1
      dsimp [a]; omega
    have L : (2:ℕ)^(2*a^2+6*a+3) ≤ ∏ k∈S, 2^(k+1) := by
      have subset : P∪Q ⊆ S := Finset.union_subset pS qS
      calc
        _ = 2^(2*a+1)*((2:ℕ)^(2*a+2))^(a+1) := by
          rw [← pow_mul,← pow_add]
          congr 1
          ring
        _ ≤ 2^(2*a+1)*(∏ k∈Q, (2:ℕ)^(k+1)) := Nat.mul_le_mul_left _ Qlow
        _ = ∏ k∈P∪Q, (2:ℕ)^(k+1) := by rw [Finset.prod_union dis,PP]
        _ ≤ _ := Nat.le_of_dvd (Finset.prod_pos (fun _ _ => by positivity))
                (Finset.prod_dvd_prod_of_subset _ _ _ subset)
    have wt : (∏ k∈S, (2:ℕ)^(k+1)) ≤ weighted 1 S := by
      unfold weighted
      have H := Finset.single_le_sum (f:=fun I : Finset ℕ =>
        (1:ℕ).ascFactorial I.card * ∏ k∈I, (2:ℕ)^(k+1))
        (fun _ _ => Nat.zero_le _) (Finset.mem_powerset.mpr (show S ⊆ S by simp))
      exact (Nat.le_mul_of_pos_left _ (by rw [Nat.one_ascFactorial]; positivity)).trans H
    let w : ℕ := 2^a
    let v : ℕ := 2^(j+1)
    have uv : weighted 3 {i,j} < 16*w*v := by
      rw [double 3 _ _ (by omega)]
      change 1+3*(w+v)+3*(3+1)*w*v < 16*w*v
      have w2 : 2≤w := by
        have H : (2:ℕ)^1 ≤ 2^a := Nat.pow_le_pow_right (by decide) (by dsimp [a]; omega)
        simpa [w] using H
      have vw : w≤v := Nat.pow_le_pow_right (by decide) (by dsimp [a]; omega)
      have A : 1 ≤ w*v := Nat.one_le_iff_ne_zero.mpr (by positivity : w*v≠0)
      have B : 0<v := by dsimp [v]; positivity
      have C := Nat.mul_le_mul_right v w2
      have J := Nat.mul_le_mul_left w vw
      nlinarith
    have uv' : 16*w*v ≤ 2^(2*a^2+6*a+3) := by
      dsimp [w,v]
      rw [show (16:ℕ)=2^4 by decide,←pow_add,←pow_add]
      apply Nat.pow_le_pow_right (by decide)
      change j+2≤2*a^2+5*a at band
      omega
    exact (uv.trans_le uv').not_ge (eq ▸ L.trans wt)
  · exact no_two_support_band S i j hS hEven hij (by omega)

end DottyCrossSupport

namespace DottyCrossSupport
open Finset

private theorem force_mod (S P : Finset ℕ) (sub : P⊆S) (e : ℕ) (hp : 0<e)
    (H : weighted 1 S ≡ weighted 1 P + 2^e [MOD 2^(e+1)]) :
    e-1∈S := by
  classical
  let R := S \ P
  have un := Finset.union_sdiff_of_subset sub
  change P∪R=S at un
  by_cases hr : R.Nonempty
  · obtain ⟨u,oddU,E⟩ := prefix_odd_delta P R hr Finset.disjoint_sdiff
    rw [un] at E
    rw [E] at H
    let k := R.min' hr+1
    have C : (2:ℕ)^k*u ≡ 2^e [MOD 2^(e+1)] :=
      Nat.ModEq.add_left_cancel' (weighted 1 P) H
    have ke : k=e := by
      rcases lt_trichotomy k e with h|h|h
      · exfalso
        have B := C.of_dvd (pow_dvd_pow (2:ℕ) (show k+1 ≤ e+1 by omega))
        have D : (2:ℕ)^e ≡ 0 [MOD 2^(k+1)] :=
          Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow _ (by omega))
        exact not_next_div k u oddU (Nat.modEq_zero_iff_dvd.mp (B.trans D))
      · exact h
      · exfalso
        have D : (2:ℕ)^k*u ≡ 0 [MOD 2^(e+1)] :=
          Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _)
        have N : ¬ (2:ℕ)^(e+1) ∣ 2^e := by simpa using not_next_div e 1 (by decide)
        exact N (Nat.modEq_zero_iff_dvd.mp (C.symm.trans D))
    have ek : R.min' hr=e-1 := by dsimp [k] at ke; omega
    rw [← ek]
    exact (Finset.mem_sdiff.mp (Finset.min'_mem _ hr)).1
  · have re := Finset.not_nonempty_iff_eq_empty.mp hr
    have ps : P=S := by simpa [re] using un
    rw [← ps] at H
    have C : (0:ℕ) ≡ 2^e [MOD 2^(e+1)] :=
      Nat.ModEq.add_left_cancel' (weighted 1 P) (by simpa only [add_zero] using H)
    have N : ¬ (2:ℕ)^(e+1) ∣ 2^e := by simpa using not_next_div e 1 (by decide)
    exact False.elim (N (Nat.modEq_zero_iff_dvd.mp C.symm))

private theorem initial_constant (S : Finset ℕ) (i j m : ℕ) (ij : i≠j) (hm : m ≤ j+1)
    (he : weighted 1 S=weighted 3 {i,j}) :
    weighted 1 S ≡ 1+3*2^(i+1) [MOD 2^m] := by
  rw [he,double 3 _ _ ij]
  have hd : (2:ℕ)^m ∣ (3+12*2^(i+1))*2^(j+1) :=
    dvd_mul_of_dvd_right (pow_dvd_pow _ hm) _
  have H := (Nat.ModEq.refl (1+3*(2:ℕ)^(i+1))).add (Nat.modEq_zero_iff_dvd.mpr hd)
  convert H using 1 <;> ring

private theorem high_count (S : Finset ℕ) (i j : ℕ) (hS : S.Nonempty)
    (late : 3*(i+1)+3 ≤ j+1) (he : weighted 1 S=weighted 3 {i,j}) :
    i+4 ≤  S.card := by
  classical
  obtain ⟨hi,hi'⟩ := prefix_second S i j (by omega) hS he
  let P : Finset ℕ := {i,i+1}
  let Q := Finset.Ico (2*(i+1)+1) (3*(i+1)+2)
  have pS : P⊆S := by simp [P,Finset.insert_subset_iff,hi,hi']
  have qS : Q⊆S := fun k h => forced_run S i j hS late he k
    (Finset.mem_Ico.mp h).1 (Finset.mem_Ico.mp h).2
  have dis : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro r hr hq
    have B := (Finset.mem_Ico.mp hq).1
    simp only [P,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with hr|hr <;> omega
  have h := Finset.card_le_card (Finset.union_subset pS qS)
  rw [Finset.card_union_of_disjoint dis] at h
  have p2 : P.card=2 := by simp [P]
  have q : Q.card=i+2 := by dsimp [Q]; rw [Nat.card_Ico]; omega
  omega

private theorem small_left_1 (S : Finset ℕ) (j : ℕ)
    (h : 15  ≤  j+1) (he : weighted 1 S=weighted 3 {0,j}) : 7  ≤  S.card := by
  have H := initial_constant S 0 j 15 (by omega) h he
  have c0 : 0 ∈ S := by
    have B := H.of_dvd (show (2:ℕ)^(2) ∣ 2^15 by decide)
    have C : 1+3*(2:ℕ)^(0+1) ≡ weighted 1 ∅+2^1 [MOD 2^2] := by decide
    simpa using force_mod S ∅ (by simp [Finset.insert_subset_iff]) 1 (by decide) (B.trans C)
  have c1 : 1 ∈ S := by
    have B := H.of_dvd (show (2:ℕ)^(3) ∣ 2^15 by decide)
    have C : 1+3*(2:ℕ)^(0+1) ≡ weighted 1 {0}+2^2 [MOD 2^3] := by decide
    simpa using force_mod S {0} (by simp [Finset.insert_subset_iff,c0]) 2 (by decide) (B.trans C)
  have c2 : 3 ∈ S := by
    have B := H.of_dvd (show (2:ℕ)^(5) ∣ 2^15 by decide)
    have C : 1+3*(2:ℕ)^(0+1) ≡ weighted 1 {0,1}+2^4 [MOD 2^5] := by decide
    simpa using force_mod S {0,1} (by simp [Finset.insert_subset_iff,c0,c1]) 4 (by decide) (B.trans C)
  have c3 : 4 ∈ S := by
    have B := H.of_dvd (show (2:ℕ)^(6) ∣ 2^15 by decide)
    have C : 1+3*(2:ℕ)^(0+1) ≡ weighted 1 {0,1,3}+2^5 [MOD 2^6] := by decide
    simpa using force_mod S {0,1,3} (by simp [Finset.insert_subset_iff,c0,c1,c2]) 5 (by decide) (B.trans C)
  have c4 : 6 ∈ S := by
    have B := H.of_dvd (show (2:ℕ)^(8) ∣ 2^15 by decide)
    have C : 1+3*(2:ℕ)^(0+1) ≡ weighted 1 {0,1,3,4}+2^7 [MOD 2^8] := by decide
    simpa using force_mod S {0,1,3,4} (by simp [Finset.insert_subset_iff,c0,c1,c2,c3]) 7 (by decide) (B.trans C)
  have c5 : 8 ∈ S := by
    have B := H.of_dvd (show (2:ℕ)^(10) ∣ 2^15 by decide)
    have C : 1+3*(2:ℕ)^(0+1) ≡ weighted 1 {0,1,3,4,6}+2^9 [MOD 2^10] := by decide
    simpa using force_mod S {0,1,3,4,6} (by simp [Finset.insert_subset_iff,c0,c1,c2,c3,c4]) 9 (by decide) (B.trans C)
  have c6 : 13 ∈ S := by
    have B := H.of_dvd (show (2:ℕ)^(15) ∣ 2^15 by decide)
    have C : 1+3*(2:ℕ)^(0+1) ≡ weighted 1 {0,1,3,4,6,8}+2^14 [MOD 2^15] := by decide
    simpa using force_mod S {0,1,3,4,6,8} (by simp [Finset.insert_subset_iff,c0,c1,c2,c3,c4,c5]) 14 (by decide) (B.trans C)
  have sub : ({0,1,3,4,6,8,13}:Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff,c0,c1,c2,c3,c4,c5,c6]
  simpa using Finset.card_le_card sub

private theorem small_left_2 (S : Finset ℕ) (j : ℕ)
    (h : 14  ≤  j+1) (he : weighted 1 S=weighted 3 {1,j}) : 7  ≤  S.card := by
  have H := initial_constant S 1 j 14 (by omega) h he
  have c0 : 1 ∈ S := by
    have B := H.of_dvd (show (2:ℕ)^(3) ∣ 2^14 by decide)
    have C : 1+3*(2:ℕ)^(1+1) ≡ weighted 1 ∅+2^2 [MOD 2^3] := by decide
    simpa using force_mod S ∅ (by simp [Finset.insert_subset_iff]) 2 (by decide) (B.trans C)
  have c1 : 2 ∈ S := by
    have B := H.of_dvd (show (2:ℕ)^(4) ∣ 2^14 by decide)
    have C : 1+3*(2:ℕ)^(1+1) ≡ weighted 1 {1}+2^3 [MOD 2^4] := by decide
    simpa using force_mod S {1} (by simp [Finset.insert_subset_iff,c0]) 3 (by decide) (B.trans C)
  have c2 : 5 ∈ S := by
    have B := H.of_dvd (show (2:ℕ)^(7) ∣ 2^14 by decide)
    have C : 1+3*(2:ℕ)^(1+1) ≡ weighted 1 {1,2}+2^6 [MOD 2^7] := by decide
    simpa using force_mod S {1,2} (by simp [Finset.insert_subset_iff,c0,c1]) 6 (by decide) (B.trans C)
  have c3 : 6 ∈ S := by
    have B := H.of_dvd (show (2:ℕ)^(8) ∣ 2^14 by decide)
    have C : 1+3*(2:ℕ)^(1+1) ≡ weighted 1 {1,2,5}+2^7 [MOD 2^8] := by decide
    simpa using force_mod S {1,2,5} (by simp [Finset.insert_subset_iff,c0,c1,c2]) 7 (by decide) (B.trans C)
  have c4 : 7 ∈ S := by
    have B := H.of_dvd (show (2:ℕ)^(9) ∣ 2^14 by decide)
    have C : 1+3*(2:ℕ)^(1+1) ≡ weighted 1 {1,2,5,6}+2^8 [MOD 2^9] := by decide
    simpa using force_mod S {1,2,5,6} (by simp [Finset.insert_subset_iff,c0,c1,c2,c3]) 8 (by decide) (B.trans C)
  have c5 : 9 ∈ S := by
    have B := H.of_dvd (show (2:ℕ)^(11) ∣ 2^14 by decide)
    have C : 1+3*(2:ℕ)^(1+1) ≡ weighted 1 {1,2,5,6,7}+2^10 [MOD 2^11] := by decide
    simpa using force_mod S {1,2,5,6,7} (by simp [Finset.insert_subset_iff,c0,c1,c2,c3,c4]) 10 (by decide) (B.trans C)
  have c6 : 12 ∈ S := by
    have B := H.of_dvd (show (2:ℕ)^(14) ∣ 2^14 by decide)
    have C : 1+3*(2:ℕ)^(1+1) ≡ weighted 1 {1,2,5,6,7,9}+2^13 [MOD 2^14] := by decide
    simpa using force_mod S {1,2,5,6,7,9} (by simp [Finset.insert_subset_iff,c0,c1,c2,c3,c4,c5]) 13 (by decide) (B.trans C)
  have sub : ({1,2,5,6,7,9,12}:Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff,c0,c1,c2,c3,c4,c5,c6]
  simpa using Finset.card_le_card sub

private theorem small_left_3 (S : Finset ℕ) (j : ℕ)
    (h : 14  ≤  j+1) (he : weighted 1 S=weighted 3 {2,j}) : 7  ≤  S.card := by
  have H := initial_constant S 2 j 14 (by omega) h he
  have c0 : 2 ∈ S := by
    have B := H.of_dvd (show (2:ℕ)^(4) ∣ 2^14 by decide)
    have C : 1+3*(2:ℕ)^(2+1) ≡ weighted 1 ∅+2^3 [MOD 2^4] := by decide
    simpa using force_mod S ∅ (by simp [Finset.insert_subset_iff]) 3 (by decide) (B.trans C)
  have c1 : 3 ∈ S := by
    have B := H.of_dvd (show (2:ℕ)^(5) ∣ 2^14 by decide)
    have C : 1+3*(2:ℕ)^(2+1) ≡ weighted 1 {2}+2^4 [MOD 2^5] := by decide
    simpa using force_mod S {2} (by simp [Finset.insert_subset_iff,c0]) 4 (by decide) (B.trans C)
  have c2 : 7 ∈ S := by
    have B := H.of_dvd (show (2:ℕ)^(9) ∣ 2^14 by decide)
    have C : 1+3*(2:ℕ)^(2+1) ≡ weighted 1 {2,3}+2^8 [MOD 2^9] := by decide
    simpa using force_mod S {2,3} (by simp [Finset.insert_subset_iff,c0,c1]) 8 (by decide) (B.trans C)
  have c3 : 8 ∈ S := by
    have B := H.of_dvd (show (2:ℕ)^(10) ∣ 2^14 by decide)
    have C : 1+3*(2:ℕ)^(2+1) ≡ weighted 1 {2,3,7}+2^9 [MOD 2^10] := by decide
    simpa using force_mod S {2,3,7} (by simp [Finset.insert_subset_iff,c0,c1,c2]) 9 (by decide) (B.trans C)
  have c4 : 9 ∈ S := by
    have B := H.of_dvd (show (2:ℕ)^(11) ∣ 2^14 by decide)
    have C : 1+3*(2:ℕ)^(2+1) ≡ weighted 1 {2,3,7,8}+2^10 [MOD 2^11] := by decide
    simpa using force_mod S {2,3,7,8} (by simp [Finset.insert_subset_iff,c0,c1,c2,c3]) 10 (by decide) (B.trans C)
  have c5 : 10 ∈ S := by
    have B := H.of_dvd (show (2:ℕ)^(12) ∣ 2^14 by decide)
    have C : 1+3*(2:ℕ)^(2+1) ≡ weighted 1 {2,3,7,8,9}+2^11 [MOD 2^12] := by decide
    simpa using force_mod S {2,3,7,8,9} (by simp [Finset.insert_subset_iff,c0,c1,c2,c3,c4]) 11 (by decide) (B.trans C)
  have c6 : 12 ∈ S := by
    have B := H.of_dvd (show (2:ℕ)^(14) ∣ 2^14 by decide)
    have C : 1+3*(2:ℕ)^(2+1) ≡ weighted 1 {2,3,7,8,9,10}+2^13 [MOD 2^14] := by decide
    simpa using force_mod S {2,3,7,8,9,10} (by simp [Finset.insert_subset_iff,c0,c1,c2,c3,c4,c5]) 13 (by decide) (B.trans C)
  have sub : ({2,3,7,8,9,10,12}:Finset ℕ) ⊆ S := by simp [Finset.insert_subset_iff,c0,c1,c2,c3,c4,c5,c6]
  simpa using Finset.card_le_card sub

theorem no_six_against_two (S : Finset ℕ) (i j : ℕ) (h : S.card=6)
    (late : 3*(i+1)+3  ≤  j+1) : weighted 1 S ≠ weighted 3 {i,j} := by
  intro he
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  have even : Even S.card := by rw [h]; decide
  have hc := high_count S i j hS late he
  have hsmall : i ≤ 2 := by omega
  interval_cases i
  · by_cases hL : 15  ≤  j+1
    · have E := small_left_1 S j hL he; omega
    · exact no_two_support_band S 0 j hS even (by omega) (by omega) he
  · by_cases hL : 14  ≤  j+1
    · have E := small_left_2 S j hL he; omega
    · exact no_two_support_band S 1 j hS even (by omega) (by omega) he
  · by_cases hL : 14  ≤  j+1
    · have E := small_left_3 S j hL he; omega
    · exact no_two_support_band S 2 j hS even (by omega) (by omega) he

end DottyCrossSupport

namespace DottyCrossSupport
open Finset

theorem indices_below_exception (S : Finset ℕ) (i j : ℕ) (hS : S.Nonempty)
    (sep : i+1<j) (eq : weighted 1 S=weighted 3 {i,j}) :
    ∀ k∈S, k<j := by
  classical
  intro k hk
  by_contra! K
  obtain ⟨hi,hi'⟩ := prefix_second S i j sep hS eq
  let P : Finset ℕ := {i,i+1}
  have notP : k∉P := by simp [P,show k≠i by omega,show k≠i+1 by omega]
  have sub : insert k P ⊆ S := Finset.insert_subset_iff.mpr
    ⟨hk,by simp [P,Finset.insert_subset_iff,hi,hi']⟩
  have U := (weighted_mono 1 sub).trans (le_of_eq eq)
  let w : ℕ := 2^(i+1)
  let v : ℕ := 2^(j+1)
  have h2 : (2:ℕ)^(i+1+1)=2*w := by dsimp [w]; rw [pow_succ']
  have W1 : weighted 1 P=1+3*w+4*w^2 := by
    dsimp [P]; rw [double 1 _ _ (by omega),h2]; dsimp [w]; ring
  have W2 : weighted 2 P=1+6*w+12*w^2 := by
    dsimp [P]; rw [double 2 _ _ (by omega),h2]; dsimp [w]; ring
  have E : weighted 3 {i,j}=1+3*w+v*(3+12*w) := by
    rw [double 3 _ _ (by omega)]; dsimp [w,v]; ring
  rw [weighted_insert 1 k P notP,one_mul,W1,W2,E] at U
  have vl : v ≤ (2:ℕ)^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have L := Nat.mul_le_mul_right (1+6*w+12*w^2) vl
  have p : 2≤w := by
    have H : (2:ℕ)^1 ≤ 2^(i+1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa [w] using H
  have M : 3+12*w < 1+6*w+12*w^2 := by nlinarith
  have N := Nat.mul_lt_mul_of_pos_left M (by dsimp [v]; positivity : 0<v)
  omega

end DottyCrossSupport

namespace OMA.R_oeis_a359795_R1_H1_R1_H1_R1
open Finset DottyCrossSupport

/-- Sparse ordinary supports beyond the proved quadratic band. -/
def H1 : Prop := ∀ (S : Finset ℕ) (i j : ℕ),
  Even S.card → 8 ≤ S.card → i+4 ≤ S.card → S.card ≤ 2*i+10 →
  3*i+4 < j → 2*(i+1)^2+5*(i+1) < j+2 →
  (∀ k∈S, k<j) →
  (S.card : ZMod 3) = (∑ k∈S, (2:ZMod 3)^(k+1))^2 + ∑ k∈S, (2:ZMod 3)^(k+1) →
  (∑ I∈S.powerset, I.card.factorial * ∏ k∈I, 2^(k+1)) ≠
    1+3*2^(i+1)+3*2^(j+1)+12*(2^(i+1)*2^(j+1))

/-- Dense ordinary supports beyond the proved quadratic band. -/
def H2 : Prop := ∀ (S : Finset ℕ) (i j : ℕ),
  Even S.card → 8 ≤ S.card → i+4 ≤ S.card → 2*i+10 < S.card →
  3*i+4 < j → 2*(i+1)^2+5*(i+1) < j+2 →
  (∀ k∈S, k<j) →
  (S.card : ZMod 3) = (∑ k∈S, (2:ZMod 3)^(k+1))^2 + ∑ k∈S, (2:ZMod 3)^(k+1) →
  (∑ I∈S.powerset, I.card.factorial * ∏ k∈I, 2^(k+1)) ≠
    1+3*2^(i+1)+3*2^(j+1)+12*(2^(i+1)*2^(j+1))

theorem main : H1 → H2 → OMA.R_oeis_a359795_R1_H1_R1.H1 := by
  intro hsmall hlarge S i j parity h6 sep hmod raw
  have nS : S.Nonempty := Finset.card_pos.mp (by omega)
  have W : weighted 3 {i,j}=1+3*2^(i+1)+3*2^(j+1)+12*(2^(i+1)*2^(j+1)) := by
    rw [double 3 _ _ (by omega)]
    ring
  have E : weighted 1 S=weighted 3 {i,j} := by
    rw [W]
    simpa only [weighted, Nat.one_ascFactorial] using raw
  have late : 3*(i+1)+3≤j+1 := by omega
  by_cases eq6 : S.card=6
  · exact no_six_against_two S i j eq6 late E
  by_cases band : j+2 ≤ 2*(i+1)^2+5*(i+1)
  · exact no_two_support_quadratic S i j nS parity (by omega) band E
  have heights := indices_below_exception S i j nS (by omega) E
  have low := high_count S i j nS late E
  have h8 : 8≤S.card := by have K := Nat.even_iff.mp parity; omega
  by_cases hc : S.card ≤ 2*i+10
  · exact hsmall S i j parity h8 low hc sep (by omega) heights hmod raw
  · exact hlarge S i j parity h8 low (by omega) sep (by omega) heights hmod raw

end OMA.R_oeis_a359795_R1_H1_R1_H1_R1
