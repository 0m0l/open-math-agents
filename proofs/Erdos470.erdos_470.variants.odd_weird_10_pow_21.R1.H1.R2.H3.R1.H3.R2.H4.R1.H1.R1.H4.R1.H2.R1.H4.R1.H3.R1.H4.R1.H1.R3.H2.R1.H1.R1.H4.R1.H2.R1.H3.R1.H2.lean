import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1

/-
Formal verification by Astra 6.3 Medium. The parent bound on odd weird
numbers is known (Fang, arXiv:2207.12906). For this particular pattern
we construct a pseudoperfect divisor. Starting from a finite set of small
divisors, subset sums cover a central interval. At each new prime p we
can add a translated copy scaled by p, as well as the old number itself.
AM–GM and the size bound show that the final interval reaches our target.
-/

open Finset

private def reaches (n b t : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ n ∧ i < b) ∧ ∑ i ∈ s, i = t

private def covers (n b S L : ℕ) : Prop :=
  ∀ t, t = S ∨ (L ≤ t ∧ t + L ≤ S) → reaches n b t

private lemma addCoin {n b S L a c : ℕ} (h : covers n b S L)
    (ha : a ∣ n) (hb : b ≤ a) (hc : a < c) (hs : a + 2*L ≤ S+1) :
    covers n c (S+a) L := by
  intro t ht
  by_cases hlow : t + L ≤ S
  · obtain ⟨s, hh, he⟩ := h t (.inr ⟨by omega, hlow⟩)
    exact ⟨s, fun i hi => ⟨(hh i hi).1, by have := (hh i hi).2; omega⟩, he⟩
  obtain ⟨s, hh, he⟩ := h (t-a) (by omega)
  have hout : a ∉ s := fun ha' => (hh a ha').2.not_ge hb
  refine ⟨insert a s, ?_, ?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact ⟨ha,hc⟩
    · exact ⟨(hh i hi).1, by have := (hh i hi).2; omega⟩
  · rw [sum_insert hout, he]; omega

private lemma splitSum {t p S L : ℕ} (hp : 1 < p) (hl : 1 ≤ L)
    (hwide : p*L + 2*L ≤ S)
    (ht : t = S+p*S ∨ (L ≤ t ∧ t+L ≤ S+p*S)) :
    ∃ a b, (a = S ∨ (L ≤ a ∧ a+L ≤ S)) ∧
      (b = 0 ∨ b = S ∨ (L ≤ b ∧ b+L ≤ S)) ∧ a+p*b = t := by
  by_cases e : t = S+p*S
  · exact ⟨S,S,.inl rfl,.inr (.inl rfl),e.symm⟩
  by_cases low : t+L ≤ S
  · exact ⟨t,0,by omega,.inl rfl,by simp⟩
  by_cases high : p*S+L ≤ t
  · exact ⟨t-p*S,S,by omega,.inr (.inl rfl),by omega⟩
  have hpl := Nat.mul_le_mul_left p hl
  rw [mul_one] at hpl
  let q := (t-L)/p
  have hq : L ≤ q := (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr (by rw [mul_comm]; omega)
  have hq' : p*q ≤ t-L := Nat.mul_div_le _ _
  have hq'' : t-L < p*q+p := by
    have hmod := Nat.mod_lt (t-L) (show 0 < p by omega)
    have he := Nat.mod_add_div (t-L) p
    unfold q; omega
  by_cases mid : q+L ≤ S
  · exact ⟨t-p*q,q,by omega,.inr (.inr ⟨hq,mid⟩),by omega⟩
  have he : p*(S-L) = p*S-p*L := Nat.mul_sub p S L
  have hle := Nat.mul_le_mul_left p (show S-L ≤ q by omega)
  exact ⟨t-p*(S-L),S-L,by omega,by omega,by omega⟩

private lemma combine {n p a b : ℕ} (hp : 1 < p) (hcp : n.Coprime p)
    (ha : reaches n n a) (hb : reaches n n b) :
    ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ n*p ∧ i < n*p ∧ i ≠ n) ∧ ∑ i ∈ s, i = a+p*b := by
  obtain ⟨s,hs,rfl⟩ := ha
  obtain ⟨u,hu,rfl⟩ := hb
  have inj : Function.Injective (p * ·) := fun _ _ h => Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) h
  have disj : Disjoint s (u.image (p * ·)) := by
    rw [disjoint_left]
    intro i hi h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    have hv : p ∣ n := dvd_trans (dvd_mul_right _ _) (hs _ hi).1
    exact hp.ne' (Nat.eq_one_of_dvd_one (by simpa [hcp.gcd_eq_one] using Nat.dvd_gcd hv (dvd_refl p)))
  refine ⟨s ∪ u.image (p * ·), ?_, ?_⟩
  · intro i hi
    rcases mem_union.mp hi with h|h
    · have hh := hs i h
      exact ⟨dvd_mul_of_dvd_left hh.1 _, hh.2.trans_le (Nat.le_mul_of_pos_right _ (by omega)),hh.2.ne⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      have hne : p*j ≠ n := by
        intro h
        have hv : p ∣ n := h ▸ dvd_mul_right _ _
        exact hp.ne' (Nat.eq_one_of_dvd_one (by simpa [hcp.gcd_eq_one] using Nat.dvd_gcd hv (dvd_refl p)))
      rw [mul_comm n p]
      exact ⟨Nat.mul_dvd_mul (dvd_refl p) (hu j hj).1, Nat.mul_lt_mul_of_pos_left (hu j hj).2 (by omega), hne⟩
  · rw [sum_union disj, sum_image inj.injOn, Finset.mul_sum]

private lemma grow {n p S L : ℕ} (h : covers n n S L) (hp : 1 < p)
    (hcp : n.Coprime p) (hl : 1 ≤ L) (hwide : p*L + 2*L ≤ S)
    (hgap : n + 2*L ≤ S+p*S+1) :
    covers (n*p) (n*p) (S+p*S+n) L := by
  intro t ht
  have core (v : ℕ) (hv : v = S+p*S ∨ (L ≤ v ∧ v+L ≤ S+p*S)) :
      ∃ s : Finset ℕ, (∀ i ∈ s, i ∣ n*p ∧ i < n*p ∧ i ≠ n) ∧ ∑ i ∈ s, i = v := by
    obtain ⟨a,b,ha,hb,rfl⟩ := splitSum hp hl hwide hv
    have hbb : reaches n n b := by
      rcases hb with rfl|h'
      · exact ⟨∅, by simp⟩
      exact h _ h'
    exact combine hp hcp (h _ ha) hbb
  by_cases small : t+L ≤ S+p*S
  · obtain ⟨s,hs,he⟩ := core t (by omega)
    exact ⟨s,fun i hi => ⟨(hs i hi).1,(hs i hi).2.1⟩,he⟩
  obtain ⟨s,hs,he⟩ := core (t-n) (by omega)
  have hn : 0 < n := by
    by_contra! hzero
    simp [show n=0 by omega] at hcp
    omega
  refine ⟨insert n s, ?_, ?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact ⟨dvd_mul_right _ _, by simpa using Nat.mul_lt_mul_of_pos_left hp hn⟩
    exact ⟨(hs i hi).1,(hs i hi).2.1⟩
  · rw [sum_insert (fun hi => (hs _ hi).2.2 rfl),he]; omega

private lemma finish {n m S L : ℕ} (h : covers m m S L)
    (hL : L ≤ m) (hS : m+L ≤ S) (hn : 0 < n) (hd : m ∣ n) :
    n.Pseudoperfect := by
  obtain ⟨s,hs,he⟩ := h m (.inr ⟨hL,hS⟩)
  obtain ⟨k,rfl⟩ := hd
  have hk : 0 < k := Nat.pos_of_mul_pos_left hn
  have inj : Function.Injective (· * k) := fun _ _ e => Nat.eq_of_mul_eq_mul_right hk e
  refine ⟨hn,s.image (· * k),?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul (hs _ hj).1 (dvd_refl _),
      Nat.mul_lt_mul_of_pos_right (hs _ hj).2 hk⟩
  · rw [sum_image inj.injOn, ← Finset.sum_mul, he]

private def ready (n S L : ℕ) : Prop :=
  covers n n S L ∧ n ≤ 2*S ∧ 300000*L + 2*L ≤ S ∧ 1 ≤ L

private lemma nextPrime {n S L p : ℕ} (h : ready n S L) (hp : 2 < p) (hu : p ≤ 300000)
    (hc : n.Coprime p) : ready (n*p) (S+p*S+n) L := by
  obtain ⟨hcov,hn,hs,hl⟩ := h
  have hps := Nat.mul_le_mul_right S (show 3 ≤ p by omega)
  have hns := Nat.mul_le_mul_right p hn
  rw [show 2*S*p = 2*(p*S) by ring] at hns
  exact ⟨grow hcov (by omega) hc hl (by have := Nat.mul_le_mul_right L hu; omega)
    (by omega), by omega, by omega, hl⟩

private lemma root_bound {a b k : ℕ} (hk : 0 < k) (h : a^k ≤ b^k) : a ≤ b := by
  by_contra! hab
  exact (not_lt_of_ge h) (Nat.pow_lt_pow_left hab hk.ne')


private lemma am3 (a b c : ℕ) (ha : 0 < a) : 27*(a*b*c) ≤ (a+b+c)^3 := by
  have aux (x y z : ℕ) : 3*(x*y+x*z+y*z) ≤ (x+y+z)^2 := by
    nlinarith [sq_nonneg ((x : ℤ)-y), sq_nonneg ((y : ℤ)-z), sq_nonneg ((x : ℤ)-z)]
  apply Nat.le_of_mul_le_mul_left (c := a+b+c) _ (by omega)
  calc
    _ = 9 * (3*(a*b*(a*c)+a*b*(b*c)+a*c*(b*c))) := by ring
    _ ≤ 9 * (a*b+a*c+b*c)^2 := Nat.mul_le_mul_left _ (aux _ _ _)
    _ = (3*(a*b+a*c+b*c))^2 := by ring
    _ ≤ ((a+b+c)^2)^2 := Nat.pow_le_pow_left (aux _ _ _) _
    _ = _ := by ring

private lemma reciprocalBound {x y z m : ℕ} (hpos : 0 < x*y) (h : x*y*z ≤ m^3) :
    3*(x*y*z) ≤ m*(x*y+x*z+y*z) := by
  apply root_bound (k := 3) (by decide)
  calc
    _ = x*y*z * (27*(x*y*(x*z)*(y*z))) := by ring
    _ ≤ m^3 * (x*y+x*z+y*z)^3 := Nat.mul_le_mul h (am3 _ _ _ hpos)
    _ = _ := by ring

set_option maxHeartbeats 2400000 in
private lemma seed : covers 27225 27225 26374 23 := by
  have h0 : covers 27225 45 102 23 := by
    intro t ht
    rcases ht with rfl | ⟨h1,h2⟩
    · exact ⟨{1, 3, 5, 9, 11, 15, 25, 33}, by decide, by decide⟩
    have h3 : t ≤ 79 := by omega
    interval_cases t
    · exact ⟨{3, 5, 15}, by decide, by decide⟩
    · exact ⟨{9, 15}, by decide, by decide⟩
    · exact ⟨{25}, by decide, by decide⟩
    · exact ⟨{1, 25}, by decide, by decide⟩
    · exact ⟨{1, 11, 15}, by decide, by decide⟩
    · exact ⟨{3, 25}, by decide, by decide⟩
    · exact ⟨{1, 3, 25}, by decide, by decide⟩
    · exact ⟨{5, 25}, by decide, by decide⟩
    · exact ⟨{1, 5, 25}, by decide, by decide⟩
    · exact ⟨{1, 5, 11, 15}, by decide, by decide⟩
    · exact ⟨{33}, by decide, by decide⟩
    · exact ⟨{1, 33}, by decide, by decide⟩
    · exact ⟨{1, 9, 25}, by decide, by decide⟩
    · exact ⟨{3, 33}, by decide, by decide⟩
    · exact ⟨{1, 3, 33}, by decide, by decide⟩
    · exact ⟨{5, 33}, by decide, by decide⟩
    · exact ⟨{1, 5, 33}, by decide, by decide⟩
    · exact ⟨{15, 25}, by decide, by decide⟩
    · exact ⟨{3, 5, 33}, by decide, by decide⟩
    · exact ⟨{9, 33}, by decide, by decide⟩
    · exact ⟨{1, 9, 33}, by decide, by decide⟩
    · exact ⟨{11, 33}, by decide, by decide⟩
    · exact ⟨{1, 11, 33}, by decide, by decide⟩
    · exact ⟨{1, 3, 9, 33}, by decide, by decide⟩
    · exact ⟨{3, 11, 33}, by decide, by decide⟩
    · exact ⟨{15, 33}, by decide, by decide⟩
    · exact ⟨{1, 15, 33}, by decide, by decide⟩
    · exact ⟨{1, 5, 11, 33}, by decide, by decide⟩
    · exact ⟨{3, 15, 33}, by decide, by decide⟩
    · exact ⟨{1, 3, 15, 33}, by decide, by decide⟩
    · exact ⟨{5, 15, 33}, by decide, by decide⟩
    · exact ⟨{1, 5, 15, 33}, by decide, by decide⟩
    · exact ⟨{1, 3, 11, 15, 25}, by decide, by decide⟩
    · exact ⟨{3, 5, 15, 33}, by decide, by decide⟩
    · exact ⟨{9, 15, 33}, by decide, by decide⟩
    · exact ⟨{25, 33}, by decide, by decide⟩
    · exact ⟨{1, 25, 33}, by decide, by decide⟩
    · exact ⟨{1, 11, 15, 33}, by decide, by decide⟩
    · exact ⟨{3, 25, 33}, by decide, by decide⟩
    · exact ⟨{1, 3, 25, 33}, by decide, by decide⟩
    · exact ⟨{5, 25, 33}, by decide, by decide⟩
    · exact ⟨{1, 5, 25, 33}, by decide, by decide⟩
    · exact ⟨{1, 5, 11, 15, 33}, by decide, by decide⟩
    · exact ⟨{3, 5, 25, 33}, by decide, by decide⟩
    · exact ⟨{9, 25, 33}, by decide, by decide⟩
    · exact ⟨{1, 9, 25, 33}, by decide, by decide⟩
    · exact ⟨{11, 25, 33}, by decide, by decide⟩
    · exact ⟨{1, 11, 25, 33}, by decide, by decide⟩
    · exact ⟨{1, 3, 9, 25, 33}, by decide, by decide⟩
    · exact ⟨{3, 11, 25, 33}, by decide, by decide⟩
    · exact ⟨{15, 25, 33}, by decide, by decide⟩
    · exact ⟨{1, 15, 25, 33}, by decide, by decide⟩
    · exact ⟨{1, 5, 11, 25, 33}, by decide, by decide⟩
    · exact ⟨{3, 15, 25, 33}, by decide, by decide⟩
    · exact ⟨{1, 3, 15, 25, 33}, by decide, by decide⟩
    · exact ⟨{5, 15, 25, 33}, by decide, by decide⟩
    · exact ⟨{1, 5, 15, 25, 33}, by decide, by decide⟩
  have h1 : covers 27225 55 147 23 :=
    addCoin (a := 45) h0 (by decide) le_rfl (by decide) (by decide)
  have h2 : covers 27225 75 202 23 :=
    addCoin (a := 55) h1 (by decide) le_rfl (by decide) (by decide)
  have h3 : covers 27225 99 277 23 :=
    addCoin (a := 75) h2 (by decide) le_rfl (by decide) (by decide)
  have h4 : covers 27225 121 376 23 :=
    addCoin (a := 99) h3 (by decide) le_rfl (by decide) (by decide)
  have h5 : covers 27225 165 497 23 :=
    addCoin (a := 121) h4 (by decide) le_rfl (by decide) (by decide)
  have h6 : covers 27225 225 662 23 :=
    addCoin (a := 165) h5 (by decide) le_rfl (by decide) (by decide)
  have h7 : covers 27225 275 887 23 :=
    addCoin (a := 225) h6 (by decide) le_rfl (by decide) (by decide)
  have h8 : covers 27225 363 1162 23 :=
    addCoin (a := 275) h7 (by decide) le_rfl (by decide) (by decide)
  have h9 : covers 27225 495 1525 23 :=
    addCoin (a := 363) h8 (by decide) le_rfl (by decide) (by decide)
  have h10 : covers 27225 605 2020 23 :=
    addCoin (a := 495) h9 (by decide) le_rfl (by decide) (by decide)
  have h11 : covers 27225 825 2625 23 :=
    addCoin (a := 605) h10 (by decide) le_rfl (by decide) (by decide)
  have h12 : covers 27225 1089 3450 23 :=
    addCoin (a := 825) h11 (by decide) le_rfl (by decide) (by decide)
  have h13 : covers 27225 1815 4539 23 :=
    addCoin (a := 1089) h12 (by decide) le_rfl (by decide) (by decide)
  have h14 : covers 27225 2475 6354 23 :=
    addCoin (a := 1815) h13 (by decide) le_rfl (by decide) (by decide)
  have h15 : covers 27225 3025 8829 23 :=
    addCoin (a := 2475) h14 (by decide) le_rfl (by decide) (by decide)
  have h16 : covers 27225 5445 11854 23 :=
    addCoin (a := 3025) h15 (by decide) le_rfl (by decide) (by decide)
  have h17 : covers 27225 9075 17299 23 :=
    addCoin (a := 5445) h16 (by decide) le_rfl (by decide) (by decide)
  have h18 : covers 27225 27225 26374 23 :=
    addCoin (a := 9075) h17 (by decide) le_rfl (by decide) (by decide)
  exact h18

private lemma start : ready (3^2 * 5^2 * 11^2 * 67^1 * 1777^1) 3238952221 23 := by
  have h := grow (p := 67) seed (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨grow (p := 1777) h (by decide) (by decide) (by decide) (by decide) (by decide),
    by decide, by decide, by decide⟩

set_option maxHeartbeats 2600000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0, e0⟩, _, ⟨_, rfl, h0, _⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1, e1⟩, _, ⟨_, rfl, h1, _⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2, e2⟩, _, ⟨_, rfl, h2, _⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3, e3⟩, _, ⟨_, rfl, h3, _⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4, e4⟩, _, ⟨_, rfl, h4, _⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain rfl := List.forall₂_nil_left_iff.mp hs5
  obtain ⟨⟨x, ex⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨y, ey⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨z, ez⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain rfl := List.length_eq_zero_iff.mp hl3
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hx, hx2, hxp, _, hxe, hy, hy2, hyp, _, hye, hz, hz2, hzp, _, hze, _⟩
  intro n hn hweird _
  have hnpos : 0 < n := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    positivity
  have hdiv : 3^2 * 5^2 * 11^2 * 67^1 * 1777^1 * x * y * z ∣ n := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
    refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 (show 2 ≤ e0 from h0)) ?_
    refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 5 (show 2 ≤ e1 from h1)) ?_
    refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 11 (show 2 ≤ e2 from h2)) ?_
    refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 67 (show 1 ≤ e3 from h3)) ?_
    refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 1777 (show 1 ≤ e4 from h4)) ?_
    refine Nat.mul_dvd_mul (dvd_pow_self x hxe.ne') ?_
    refine Nat.mul_dvd_mul (dvd_pow_self y hye.ne') ?_
    exact dvd_pow_self z hze.ne'
  have hsmall := lt_of_le_of_lt (Nat.le_of_dvd hnpos hdiv) hn
  have hprod : x * y * z ≤ 6758^3 := by
    ring_nf at hsmall
    omega
  have hrec := reciprocalBound (show 0 < x*y by positivity) hprod
  have hmax : z ≤ 300000 := by
    have hlower : 1777*1777*z ≤ x * y * z := by
      apply Nat.mul_le_mul _ (by omega)
      exact Nat.mul_le_mul (by omega) (by omega)
    omega
  have hcx : Nat.Coprime (3^2 * 5^2 * 11^2 * 67^1 * 1777^1) x := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by norm_num : Nat.Prime 3) hxp).mpr (by omega)).pow_left 2,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hxp).mpr (by omega)).pow_left 2⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 11) hxp).mpr (by omega)).pow_left 2⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 67) hxp).mpr (by omega)).pow_left 1⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 1777) hxp).mpr (by omega)).pow_left 1⟩
  have hcy : Nat.Coprime (3^2 * 5^2 * 11^2 * 67^1 * 1777^1 * x) y := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by norm_num : Nat.Prime 3) hyp).mpr (by omega)).pow_left 2,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hyp).mpr (by omega)).pow_left 2⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 11) hyp).mpr (by omega)).pow_left 2⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 67) hyp).mpr (by omega)).pow_left 1⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 1777) hyp).mpr (by omega)).pow_left 1⟩,
      (Nat.coprime_primes hxp hyp).mpr (by omega)⟩
  have hcz : Nat.Coprime (3^2 * 5^2 * 11^2 * 67^1 * 1777^1 * x * y) z := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨⟨((Nat.coprime_primes (by norm_num : Nat.Prime 3) hzp).mpr (by omega)).pow_left 2,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hzp).mpr (by omega)).pow_left 2⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 11) hzp).mpr (by omega)).pow_left 2⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 67) hzp).mpr (by omega)).pow_left 1⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 1777) hzp).mpr (by omega)).pow_left 1⟩,
      (Nat.coprime_primes hxp hzp).mpr (by omega)⟩,
      (Nat.coprime_primes hyp hzp).mpr (by omega)⟩
  have hrx := nextPrime start hx2 (by omega) hcx
  have hry := nextPrime hrx hy2 (by omega) hcy
  have hrz := nextPrime hry hz2 (by omega) hcz
  apply hweird.2
  refine finish hrz.1 ?_ ?_ hnpos hdiv
  · have hpos : 0 < x * y * z := by positivity
    ring_nf
    omega
  · ring_nf at hrec ⊢
    omega
