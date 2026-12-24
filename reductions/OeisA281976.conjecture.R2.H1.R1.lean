import OMAReductions.R_OeisA281976_conjecture_R2

-- Reduction OeisA281976.conjecture.R2.H1.R1 of step OeisA281976.conjecture.R2.H1
-- Credit: @qadmium

namespace OMA.R_OeisA281976_conjecture_R2_H1_R1

private lemma one_shift {α : Type} (s : List α) (f : α → ℕ) (r : α → ℕ) (n : ℕ)
    (h : (s.foldl (fun v i => v ||| (r i <<< f i)) (0 : ℕ)).testBit n = true) :
    ∃ (m : ℕ) (i : α), i ∈ s ∧ (r i).testBit m = true ∧ n = m + f i := by
  suffices ∀ b : ℕ, (s.foldl (fun v i => v ||| (r i <<< f i)) b).testBit n = true →
      b.testBit n = true ∨ ∃ (m : ℕ) (i : α), i ∈ s ∧ (r i).testBit m = true ∧ n = m + f i by
    exact (this 0 h).resolve_left (by simp)
  clear h
  induction s with
  | nil => exact fun b h => .inl h
  | cons i s ih =>
    intro b h
    rcases ih _ (show (s.foldl _ (b ||| (r i <<< f i))).testBit n = true from h) with h' | h'
    · rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
        decide_eq_true_eq] at h'
      rcases h' with h' | ⟨hi,hr⟩
      · exact .inl h'
      · exact .inr ⟨n-f i, i, by simp, hr, by omega⟩
    · obtain ⟨m,j,hj,hb,he⟩ := h'
      exact .inr ⟨m, j, List.mem_cons_of_mem i hj, hb, he⟩

private def block {α : Type} (xs : α → List ℕ) (f : α → ℕ → ℕ)
    (r a b : ℕ) (j : α) : ℕ :=
  ((xs j).filter fun i ↦ (a + f j i) % 16 == r).foldl
    (fun v i ↦ v ||| (b <<< ((a + f j i) / 16))) 0

private def layer {α : Type} (prev : List (ℕ × ℕ)) (js : List α)
    (xs : α → List ℕ) (f : α → ℕ → ℕ) (r : ℕ) : ℕ :=
  ((prev.product js).filter fun p ↦ (p.1.1 + f p.2 0) % 16 == r).foldl
    (fun w p ↦ w ||| block xs f r p.1.1 p.1.2 p.2) 0

private lemma layer_bit {α : Type} (prev : List (ℕ × ℕ)) (js : List α)
    (xs : α → List ℕ) (f : α → ℕ → ℕ) (r n : ℕ)
    (h : (layer prev js xs f r).testBit n = true) :
    ∃ (a b m : ℕ) (j : α) (i : ℕ), (a,b) ∈ prev ∧ j ∈ js ∧ b.testBit m = true ∧
      16*n+r = 16*m+a+f j i := by
  obtain ⟨k,⟨⟨a,b⟩,j⟩,hp,hk,ek⟩ := one_shift
    ((prev.product js).filter fun p ↦ (p.1.1 + f p.2 0) % 16 == r)
    (fun _ ↦ 0) (fun p ↦ block xs f r p.1.1 p.1.2 p.2) n (by
      simpa only [layer, Nat.shiftLeft_zero] using h)
  obtain ⟨ha,hj⟩ := List.mem_product.mp (List.mem_filter.mp hp).1
  obtain ⟨m,i,hi,hb,he⟩ := one_shift
    ((xs j).filter fun i ↦ (a + f j i) % 16 == r)
    (fun i ↦ (a + f j i) / 16) (fun _ ↦ b) k hk
  have hr : (a + f j i) % 16 = r := eq_of_beq (List.mem_filter.mp hi).2
  exact ⟨a,b,m,j,i,ha,hj,hb,by omega⟩

private def sqTerm (j i : ℕ) : ℕ := (8*i+j)^2

private def bases : List ℕ :=
  (List.range 16).flatMap fun q ↦ (List.range 8).map fun j ↦ 256*q+j

private def sqBlock (j : ℕ) : ℕ :=
  (List.range 32).foldl (fun v i ↦ v ||| (1 <<< (i*(4*i+j)))) 0

private def sqRow (r : ℕ) : ℕ :=
  (bases.filter fun j ↦ j^2 % 16 == r).foldl (fun v j ↦ v ||| (sqBlock j <<< (j^2/16))) 0

private def squares : List (ℕ × ℕ) := [0,1,4,9].map fun r ↦ (r, sqRow r)

private lemma square_bit (r n : ℕ) (h : (sqRow r).testBit n = true) :
    ∃ z : ℕ, 16*n+r = z^2 := by
  obtain ⟨l,j,hj,hl,he⟩ := one_shift
    (bases.filter fun j ↦ j^2 % 16 == r) (fun j ↦ j^2/16) sqBlock n h
  have hr : j^2 % 16 = r := eq_of_beq (List.mem_filter.mp hj).2
  obtain ⟨k,i,_,hk,hi⟩ := one_shift (List.range 32) (fun i ↦ i*(4*i+j)) (fun _ ↦ 1) l hl
  change (2^0 : ℕ).testBit k = true at hk
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at hk
  have hx : (8*i+j)^2 = 16*(i*(4*i+j))+j^2 := by ring
  exact ⟨8*i+j,by omega⟩

private def indices : List ℕ :=
  List.range 46 ++ [51,55,58,63,64,66,68,69,70,77,80,83,107]

private def sums : List (ℕ × ℕ) :=
  [0,1,2,4,5,8,9,10,13].map fun r ↦
    (r, layer squares (List.range 8) (fun _ ↦ indices) sqTerm r)

private def rays : List (ℕ × ℕ) :=
  ([1, 2, 5, 26, 36, 50, 90, 145, 226, 260, 356, 626] : List ℕ).product [0,1]

private def rayTerm (ct : ℕ × ℕ) (i : ℕ) : ℕ := ct.1 * (2*i+ct.2)^4

private def rayIndices (ct : ℕ × ℕ) : List ℕ :=
  (List.range 32).filter fun i ↦ rayTerm ct i < 16777216

private def covered (r : ℕ) : Prop :=
  layer sums rays rayIndices rayTerm r % 2^1048576 = 2^1048576 - 1

private lemma cert (n : ℕ) (hn : n < 16777216) (h : covered (n % 16)) :
    ∃ c ∈ ([1, 2, 5, 26, 36, 50, 90, 145, 226, 260, 356, 626] : List ℕ),
      ∃ t z w : ℕ, n = c*t^4 + z^2 + w^2 := by
  unfold covered at h
  have he := congrArg (fun r : ℕ ↦ r.testBit (n / 16)) h
  have hq : n / 16 < 1048576 := by omega
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hq,
    decide_true, Bool.true_and] at he
  obtain ⟨a,b,m,⟨c,t⟩,i,ha,hr,hw,eq⟩ :=
    layer_bit sums rays rayIndices rayTerm (n % 16) (n / 16) he
  have hc := (List.mem_product.mp hr).1
  obtain ⟨r,_,er⟩ := List.mem_map.mp ha
  cases er
  obtain ⟨d,e,l,w,j,hd,_,hz,h2⟩ :=
    layer_bit squares (List.range 8) (fun _ ↦ indices) sqTerm a m hw
  obtain ⟨s,_,es⟩ := List.mem_map.mp hd
  cases es
  obtain ⟨z,h3⟩ := square_bit d l hz
  change 16*(n/16)+n%16 = 16*m+a+c*(2*i+t)^4 at eq
  unfold sqTerm at h2
  exact ⟨c,hc,2*i+t,z,8*j+w,by omega⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
private lemma finite_case (n : ℕ) (hn : n < 16777216) (ho : n % 2 = 1) :
    ∃ c ∈ ([1, 2, 5, 26, 36, 50, 90, 145, 226, 260, 356, 626] : List ℕ),
      ∃ t z w : ℕ, n = c*t^4 + z^2 + w^2 := by
  apply cert n hn
  rcases (show n%16 = 1 ∨ n%16 = 3 ∨ n%16 = 5 ∨ n%16 = 7 ∨
      n%16 = 9 ∨ n%16 = 11 ∨ n%16 = 13 ∨ n%16 = 15 by omega) with
    h | h | h | h | h | h | h | h <;> rw [h] <;> unfold covered <;> decide +kernel

private lemma first_prime (a : ℕ) (h : ¬ ∃ x y : ℕ, a = x^2 + y^2) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ a ∧ Odd (padicValNat p a) := by
  rw [Nat.eq_sq_add_sq_iff] at h
  push Not at h
  obtain ⟨p,hp,h4,ho⟩ := h
  exact ⟨p, Nat.prime_of_mem_primeFactors hp, h4, Nat.dvd_of_mem_primeFactors hp,
    Nat.not_even_iff_odd.mp ho⟩

private lemma bad_pair (a : ℕ) (ha : a%4 = 1) (h : ¬ ∃ x y : ℕ, a=x^2+y^2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p%4 = 3 ∧ q%4 = 3 ∧ p*q ∣ a ∧
      Odd (padicValNat p a) ∧ Odd (padicValNat q a) := by
  obtain ⟨p,hp,hp4,hpa,hpo⟩ := first_prime a h
  have : Fact p.Prime := ⟨hp⟩
  let e := padicValNat p a
  have hn : a ≠ 0 := by omega
  obtain ⟨b,hb⟩ := (pow_padicValNat_dvd (n := a) (p := p) : p^e ∣ a)
  have hp0 : p^e ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hb0 : b ≠ 0 := by intro he; rw [he, mul_zero] at hb; contradiction
  have hbc : ¬ p ∣ b := by
    have hu : padicValNat p (p^e * b) = e := congrArg (padicValNat p) hb.symm
    rw [padicValNat.mul hp0 hb0, padicValNat.pow, padicValNat.self hp.one_lt, mul_one] at hu
    have he : padicValNat p b = 0 := by omega
    exact (padicValNat.eq_zero_iff.mp he).resolve_left hp.ne_one |>.resolve_left hb0
  have hb4 : b%4 = 3 := by
    have he : p^e%4 = 3 := by
      obtain ⟨t, ht⟩ : Odd e := hpo
      rw [ht, pow_succ, pow_mul]
      have hs : p^2 ≡ 1 [MOD 4] := by rw [Nat.ModEq, Nat.pow_mod, hp4]
      exact ((hs.pow t).mul (show p ≡ 3 [MOD 4] from hp4)).trans
        (by simp only [one_pow, one_mul]; exact Nat.ModEq.refl _)
    rw [hb, Nat.mul_mod, he] at ha
    omega
  have hbne : ¬ ∃ x y : ℕ, b = x^2 + y^2 := by
    rintro ⟨x,y,hxy⟩
    have hs (z : ℕ) : z^2%4 = 0 ∨ z^2%4 = 1 := by
      rw [Nat.pow_mod]
      have : z%4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases z%4 <;> decide
    rw [hxy, Nat.add_mod] at hb4
    have := hs x
    have := hs y
    omega
  obtain ⟨q,hq,hq4,hqb,hqo⟩ := first_prime b hbne
  have hneq : p ≠ q := by rintro rfl; contradiction
  have hqa : q ∣ a := by rw [hb]; exact dvd_mul_of_dvd_right hqb _
  have ho : Odd (padicValNat q a) := by
    have : Fact q.Prime := ⟨hq⟩
    have hqp : ¬ q ∣ p := (Nat.coprime_primes hq hp).mpr (Ne.symm hneq) |>
      hq.coprime_iff_not_dvd.mp
    rw [hb, padicValNat.mul hp0 hb0, padicValNat.pow,
      padicValNat.eq_zero_of_not_dvd hqp, mul_zero, zero_add]
    exact hqo
  have hdiv := ((Nat.coprime_primes hp hq).mpr hneq).mul_dvd_of_dvd_of_dvd hpa hqa
  rcases lt_or_gt_of_ne hneq with lt | gt
  · exact ⟨p,q,hp,hq,lt,hp4,hq4,hdiv,hpo,ho⟩
  · exact ⟨q,p,hq,hp,gt,hq4,hp4,by rw [mul_comm]; exact hdiv,ho,hpo⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cd61d5a6642ed47474b058d98be87a0740364fd4/reductions/oeis-a343391.R2.H2.R1.lean#L208-L221 (via LTS Wiki)
private lemma fourth_same_parity {x y p : ℕ} (pp : p.Prime) (pm : p%4 = 3)
    (hx : x < p) (hy : y < p) (hs : x%2 = y%2) (eq : x^4 ≡ y^4 [MOD p]) : x = y := by
  let _ : Fact p.Prime := ⟨pp⟩
  have e : (x:ZMod p)^4 = (y:ZMod p)^4 := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr eq
  have f (a : ZMod p) : (a^4)^(p/4+1) = a^2 := by
    rw [← pow_mul,show 4*(p/4+1) = p+1 by omega,pow_succ,ZMod.pow_card,pow_two]
  have sq : (x:ZMod p)^2 = (y:ZMod p)^2 := by rw [← f,← f (y:ZMod p),e]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h
  · exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).eq_of_lt_of_lt (by omega) (by omega)
  · have zero : ((x+y:ℕ):ZMod p) = 0 := by rw [Nat.cast_add,h,neg_add_cancel]
    have dv := (ZMod.natCast_eq_zero_iff _ _).mp zero
    obtain ⟨k,hk⟩ := dv
    have hk2 : k < 2 := by
      by_contra! h
      have := Nat.mul_le_mul_left p h
      omega
    interval_cases k <;> simp only [mul_zero, mul_one] at hk <;> omega

private lemma same_row {n c p t u : ℕ} (pp : p.Prime) (pm : p % 4 = 3)
    (hc : ¬ p ∣ c) (ht : t < p) (hu : u < p) (hh : t%2 = u%2)
    (h1 : c*t^4 < n) (h2 : c*u^4 < n)
    (dt : p ∣ n - c*t^4) (du : p ∣ n - c*u^4) : t = u := by
  apply fourth_same_parity pp pm ht hu hh
  have ht' := (Nat.modEq_iff_dvd' h1.le).mpr dt
  have hu' := (Nat.modEq_iff_dvd' h2.le).mpr du
  have hp : Fact p.Prime := ⟨pp⟩
  have hne : (c : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have h := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (ht'.trans hu'.symm)
  rw [Nat.cast_mul,Nat.cast_mul] at h
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mp (mul_left_cancel₀ hne h)

private lemma distinct_primes (n c K : ℕ) (S : Finset ℕ)
    (safe : ∀ p : ℕ, p.Prime → p%4=3 → K < p → ¬ p ∣ c)
    (OK : ∀ t ∈ S, t ≤ K ∧ t%2 = (n/2)%2 ∧ c*t^4 < n ∧
      (n-c*t^4)%4=1 ∧ ∀ p ∈ (n-c*t^4).primeFactors, p%4=3 → p ≤ K →
      Even (padicValNat p (n-c*t^4)))
    (bad : ∀ t ∈ S, ¬ ∃ z w : ℕ, n-c*t^4=z^2+w^2) :
    let D := (∏ t ∈ S, (n-c*t^4)).primeFactors
    2*S.card ≤ (D.filter fun p => p%4=3 ∧ K < p ∧ p^3 ≤ n).card +
      (D.filter fun p => p%4=3 ∧ K < p ∧ n < p^3).card := by
  intro D
  let A (t : ℕ) := (n-c*t^4).primeFactors.filter fun p => p%4=3 ∧ K < p
  have two (t) (ht : t ∈ S) : 2 ≤ (A t).card := by
    obtain ⟨_,_,_,h4,small⟩ := OK t ht
    obtain ⟨p,q,hp,hq,hlt,hp4,hq4,dvd,po,qo⟩ := bad_pair _ h4 (bad t ht)
    have mem (r : ℕ) (hr : r.Prime) (hd : r ∣ n-c*t^4) (h : r%4=3)
        (ro : Odd (padicValNat r (n-c*t^4))) : r ∈ A t := by
      have hr' := Nat.mem_primeFactors.mpr ⟨hr,hd,by omega⟩
      exact Finset.mem_filter.mpr ⟨hr',h,lt_of_not_ge
        (fun le => Nat.not_even_iff_odd.mpr ro (small r hr' h le))⟩
    rw [← Finset.card_pair hlt.ne]
    apply Finset.card_le_card
    exact Finset.insert_subset (mem p hp (dvd_of_mul_right_dvd dvd) hp4 po)
      (Finset.singleton_subset_iff.mpr (mem q hq (dvd_of_mul_left_dvd dvd) hq4 qo))
  have disj : (S : Set ℕ).PairwiseDisjoint A := by
    intro t ht u hu htu
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨h,pm,hK⟩ := Finset.mem_filter.mp hp
    have pp := Nat.prime_of_mem_primeFactors h
    obtain ⟨htK,hte,htn,_⟩ := OK t ht
    obtain ⟨huK,hue,hun,_⟩ := OK u hu
    exact htu (same_row pp pm (safe p pp pm hK) (htK.trans_lt hK) (huK.trans_lt hK)
      (hte.trans hue.symm) htn hun (Nat.dvd_of_mem_primeFactors h)
        (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hq).1))
  have all : S.biUnion A ⊆ (D.filter fun p => p%4=3 ∧ K < p ∧ p^3 ≤ n) ∪
      (D.filter fun p => p%4=3 ∧ K < p ∧ n < p^3) := by
    intro p hp
    obtain ⟨t,ht,hh⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨h,pm,hK⟩ := Finset.mem_filter.mp hh
    have hD : p ∈ D := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors h,
        (Nat.dvd_of_mem_primeFactors h).trans (Finset.dvd_prod_of_mem (fun i => n-c*i^4) ht),
        Finset.prod_ne_zero_iff.mpr fun i hi => Nat.sub_ne_zero_of_lt (OK i hi).2.2.1⟩
    rcases le_or_gt (p^3) n with h|h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hD,pm,hK,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hD,pm,hK,h⟩)
  calc
    2*S.card = ∑ _ ∈ S, (2:ℕ) := by simp [mul_comm]
    _ ≤ ∑ t ∈ S, (A t).card := Finset.sum_le_sum two
    _ = (S.biUnion A).card := (Finset.card_biUnion disj).symm
    _ ≤ _ := (Finset.card_le_card all).trans (Finset.card_union_le _ _)

def H1 : Prop :=
  ∀ n : ℕ, 16777216 ≤ n → n % 2 = 1 → (∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ n) →
    (∃ p ∈ n.primeFactors, p%4 = 3 ∧ Odd (padicValNat p n)) →
    let K := n.sqrt.sqrt
    let C := ({2,26,50,90,226,626} : Finset ℕ)
    let S (c : ℕ) := (Finset.Icc 1 K).filter fun t =>
      t%2 = (n/2)%2 ∧ c*t^4 < n ∧ (n-c*t^4)%4=1 ∧
      ∀ p ∈ (n-c*t^4).primeFactors, p%4=3 → p ≤ K → Even (padicValNat p (n-c*t^4))
    let D (c : ℕ) := (∏ t ∈ S c, (n-c*t^4)).primeFactors
    3 * (∑ c ∈ C, ((D c).filter fun p => p%4=3 ∧ K < p ∧ p^3 ≤ n).card) ≤
      2 * (∑ c ∈ C, (S c).card)

def H2 : Prop :=
  ∀ n : ℕ, 16777216 ≤ n → n % 2 = 1 → (∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ n) →
    (∃ p ∈ n.primeFactors, p%4 = 3 ∧ Odd (padicValNat p n)) →
    let K := n.sqrt.sqrt
    let C := ({2,26,50,90,226,626} : Finset ℕ)
    let S (c : ℕ) := (Finset.Icc 1 K).filter fun t =>
      t%2 = (n/2)%2 ∧ c*t^4 < n ∧ (n-c*t^4)%4=1 ∧
      ∀ p ∈ (n-c*t^4).primeFactors, p%4=3 → p ≤ K → Even (padicValNat p (n-c*t^4))
    let D (c : ℕ) := (∏ t ∈ S c, (n-c*t^4)).primeFactors
    3 * (∑ c ∈ C, ((D c).filter fun p => p%4=3 ∧ K < p ∧ n < p^3).card) <
      4 * (∑ c ∈ C, (S c).card)

theorem main : H1 → H2 → OMA.R_OeisA281976_conjecture_R2.H1 := by
  intro h₁ h₂ n hn hf
  by_cases small : n < 16777216
  · obtain ⟨c,hc,t,z,w,he⟩ := finite_case n small hn
    exact ⟨c,hc,t,by omega,Nat.eq_sq_add_sq_iff.mp ⟨z,w,by omega⟩⟩
  by_cases sq : ∃ z w : ℕ, n = z^2+w^2
  · exact ⟨1,by simp,0,by simp,by simpa using Nat.eq_sq_add_sq_iff.mp sq⟩
  obtain ⟨p,hp,h4,hpn,hpo⟩ := first_prime n sq
  have obs : ∃ p ∈ n.primeFactors, p%4 = 3 ∧ Odd (padicValNat p n) :=
    ⟨p,Nat.mem_primeFactors.mpr ⟨hp,hpn,by omega⟩,h4,hpo⟩
  let K := n.sqrt.sqrt
  let C := ({2,26,50,90,226,626} : Finset ℕ)
  let S (c : ℕ) := (Finset.Icc 1 K).filter fun t =>
      t%2 = (n/2)%2 ∧ c*t^4 < n ∧ (n-c*t^4)%4=1 ∧
      ∀ p ∈ (n-c*t^4).primeFactors, p%4=3 → p ≤ K → Even (padicValNat p (n-c*t^4))
  let D (c : ℕ) := (∏ t ∈ S c, (n-c*t^4)).primeFactors
  let L (c : ℕ) := ((D c).filter fun p => p%4=3 ∧ K < p ∧ p^3 ≤ n).card
  let U (c : ℕ) := ((D c).filter fun p => p%4=3 ∧ K < p ∧ n < p^3).card
  have lo : 3 * (∑ c ∈ C, L c) ≤ 2 * (∑ c ∈ C, (S c).card) :=
    h₁ n (by omega) hn hf obs
  have hi : 3 * (∑ c ∈ C, U c) < 4 * (∑ c ∈ C, (S c).card) :=
    h₂ n (by omega) hn hf obs
  have hK : 64 ≤ K := Nat.le_sqrt.mpr (Nat.le_sqrt.mpr (by omega))
  by_contra miss
  have each (c : ℕ) (hc : c ∈ C) : 2 * (S c).card ≤ L c + U c := by
    have incl : ∀ c ∈ ({2,26,50,90,226,626} : Finset ℕ),
        0 < c ∧ c ≤ 626 ∧ c ∈ ([1, 2, 5, 26, 36, 50, 90, 145, 226, 260, 356, 626] : List ℕ) := by decide
    obtain ⟨pos,cmax,allowed⟩ := incl c hc
    apply distinct_primes n c K
    · intro r hr h4r hKr hrdiv
      have safe : ∀ d ∈ ({2,26,50,90,226,626} : Finset ℕ),
          ∀ q ∈ d.primeFactors, q%4=3 → q ≤ 64 := by decide +kernel
      have le := safe c hc r (Nat.mem_primeFactors.mpr ⟨hr,hrdiv,pos.ne'⟩) h4r
      omega
    · intro t ht
      obtain ⟨ht',hh⟩ := Finset.mem_filter.mp ht
      exact ⟨(Finset.mem_Icc.mp ht').2,hh⟩
    · intro t ht hrep
      exact miss ⟨c,allowed,t,(Finset.mem_filter.mp ht).2.2.1.le,Nat.eq_sq_add_sq_iff.mp hrep⟩
  have total := Finset.sum_le_sum each
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at total
  omega

end OMA.R_OeisA281976_conjecture_R2_H1_R1
