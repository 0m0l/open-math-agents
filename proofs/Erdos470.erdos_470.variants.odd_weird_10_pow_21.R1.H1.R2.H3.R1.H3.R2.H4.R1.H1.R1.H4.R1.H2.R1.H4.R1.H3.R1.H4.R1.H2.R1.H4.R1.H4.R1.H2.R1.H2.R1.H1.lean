import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1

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


private lemma am4 (a b c d : ℕ) : 256*(a*b*c*d) ≤ (a+b+c+d)^4 := by
  have pair (x y : ℕ) : 4*(x*y) ≤ (x+y)^2 := by
    nlinarith [sq_nonneg ((x : ℤ)-y)]
  calc
    _ = 16 * ((4*(a*b))*(4*(c*d))) := by ring
    _ ≤ 16 * ((a+b)^2 * (c+d)^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (pair a b) (pair c d))
    _ = (4*((a+b)*(c+d)))^2 := by ring
    _ ≤ ((a+b+(c+d))^2)^2 := Nat.pow_le_pow_left (pair _ _) _
    _ = _ := by ring

private lemma reciprocalBound {x y z w m : ℕ} (h : x*y*z*w ≤ m^4) :
    4*(x*y*z*w) ≤ m*(x*y*z+x*y*w+x*z*w+y*z*w) := by
  apply root_bound (k := 4) (by decide)
  calc
    _ = x*y*z*w * (256*(x*y*z*(x*y*w)*(x*z*w)*(y*z*w))) := by ring
    _ ≤ m^4 * (x*y*z+x*y*w+x*z*w+y*z*w)^4 := Nat.mul_le_mul h (am4 _ _ _ _)
    _ = _ := by ring

set_option maxHeartbeats 2400000 in
private lemma seed : covers 26325 26325 26189 12 := by
  have h0 : covers 26325 27 71 12 := by
    intro t ht
    rcases ht with rfl | ⟨h1,h2⟩
    · exact ⟨{1, 3, 5, 9, 13, 15, 25}, by decide, by decide⟩
    have h3 : t ≤ 59 := by omega
    interval_cases t
    · exact ⟨{3, 9}, by decide, by decide⟩
    · exact ⟨{13}, by decide, by decide⟩
    · exact ⟨{1, 13}, by decide, by decide⟩
    · exact ⟨{15}, by decide, by decide⟩
    · exact ⟨{1, 15}, by decide, by decide⟩
    · exact ⟨{1, 3, 13}, by decide, by decide⟩
    · exact ⟨{3, 15}, by decide, by decide⟩
    · exact ⟨{1, 3, 15}, by decide, by decide⟩
    · exact ⟨{5, 15}, by decide, by decide⟩
    · exact ⟨{1, 5, 15}, by decide, by decide⟩
    · exact ⟨{9, 13}, by decide, by decide⟩
    · exact ⟨{3, 5, 15}, by decide, by decide⟩
    · exact ⟨{9, 15}, by decide, by decide⟩
    · exact ⟨{25}, by decide, by decide⟩
    · exact ⟨{1, 25}, by decide, by decide⟩
    · exact ⟨{3, 9, 15}, by decide, by decide⟩
    · exact ⟨{3, 25}, by decide, by decide⟩
    · exact ⟨{1, 3, 25}, by decide, by decide⟩
    · exact ⟨{5, 25}, by decide, by decide⟩
    · exact ⟨{1, 5, 25}, by decide, by decide⟩
    · exact ⟨{1, 3, 13, 15}, by decide, by decide⟩
    · exact ⟨{3, 5, 25}, by decide, by decide⟩
    · exact ⟨{9, 25}, by decide, by decide⟩
    · exact ⟨{1, 9, 25}, by decide, by decide⟩
    · exact ⟨{3, 5, 13, 15}, by decide, by decide⟩
    · exact ⟨{3, 9, 25}, by decide, by decide⟩
    · exact ⟨{13, 25}, by decide, by decide⟩
    · exact ⟨{1, 13, 25}, by decide, by decide⟩
    · exact ⟨{15, 25}, by decide, by decide⟩
    · exact ⟨{1, 15, 25}, by decide, by decide⟩
    · exact ⟨{1, 3, 13, 25}, by decide, by decide⟩
    · exact ⟨{3, 15, 25}, by decide, by decide⟩
    · exact ⟨{1, 3, 15, 25}, by decide, by decide⟩
    · exact ⟨{5, 15, 25}, by decide, by decide⟩
    · exact ⟨{1, 5, 15, 25}, by decide, by decide⟩
    · exact ⟨{9, 13, 25}, by decide, by decide⟩
    · exact ⟨{3, 5, 15, 25}, by decide, by decide⟩
    · exact ⟨{9, 15, 25}, by decide, by decide⟩
    · exact ⟨{1, 9, 15, 25}, by decide, by decide⟩
    · exact ⟨{1, 3, 9, 13, 25}, by decide, by decide⟩
    · exact ⟨{3, 9, 15, 25}, by decide, by decide⟩
    · exact ⟨{13, 15, 25}, by decide, by decide⟩
    · exact ⟨{1, 13, 15, 25}, by decide, by decide⟩
    · exact ⟨{1, 5, 9, 15, 25}, by decide, by decide⟩
    · exact ⟨{3, 13, 15, 25}, by decide, by decide⟩
    · exact ⟨{1, 3, 13, 15, 25}, by decide, by decide⟩
    · exact ⟨{5, 13, 15, 25}, by decide, by decide⟩
    · exact ⟨{1, 5, 13, 15, 25}, by decide, by decide⟩
  have h1 : covers 26325 39 98 12 :=
    addCoin (a := 27) h0 (by decide) le_rfl (by decide) (by decide)
  have h2 : covers 26325 45 137 12 :=
    addCoin (a := 39) h1 (by decide) le_rfl (by decide) (by decide)
  have h3 : covers 26325 65 182 12 :=
    addCoin (a := 45) h2 (by decide) le_rfl (by decide) (by decide)
  have h4 : covers 26325 75 247 12 :=
    addCoin (a := 65) h3 (by decide) le_rfl (by decide) (by decide)
  have h5 : covers 26325 81 322 12 :=
    addCoin (a := 75) h4 (by decide) le_rfl (by decide) (by decide)
  have h6 : covers 26325 117 403 12 :=
    addCoin (a := 81) h5 (by decide) le_rfl (by decide) (by decide)
  have h7 : covers 26325 135 520 12 :=
    addCoin (a := 117) h6 (by decide) le_rfl (by decide) (by decide)
  have h8 : covers 26325 195 655 12 :=
    addCoin (a := 135) h7 (by decide) le_rfl (by decide) (by decide)
  have h9 : covers 26325 225 850 12 :=
    addCoin (a := 195) h8 (by decide) le_rfl (by decide) (by decide)
  have h10 : covers 26325 325 1075 12 :=
    addCoin (a := 225) h9 (by decide) le_rfl (by decide) (by decide)
  have h11 : covers 26325 351 1400 12 :=
    addCoin (a := 325) h10 (by decide) le_rfl (by decide) (by decide)
  have h12 : covers 26325 405 1751 12 :=
    addCoin (a := 351) h11 (by decide) le_rfl (by decide) (by decide)
  have h13 : covers 26325 585 2156 12 :=
    addCoin (a := 405) h12 (by decide) le_rfl (by decide) (by decide)
  have h14 : covers 26325 675 2741 12 :=
    addCoin (a := 585) h13 (by decide) le_rfl (by decide) (by decide)
  have h15 : covers 26325 975 3416 12 :=
    addCoin (a := 675) h14 (by decide) le_rfl (by decide) (by decide)
  have h16 : covers 26325 1053 4391 12 :=
    addCoin (a := 975) h15 (by decide) le_rfl (by decide) (by decide)
  have h17 : covers 26325 1755 5444 12 :=
    addCoin (a := 1053) h16 (by decide) le_rfl (by decide) (by decide)
  have h18 : covers 26325 2025 7199 12 :=
    addCoin (a := 1755) h17 (by decide) le_rfl (by decide) (by decide)
  have h19 : covers 26325 2925 9224 12 :=
    addCoin (a := 2025) h18 (by decide) le_rfl (by decide) (by decide)
  have h20 : covers 26325 5265 12149 12 :=
    addCoin (a := 2925) h19 (by decide) le_rfl (by decide) (by decide)
  have h21 : covers 26325 8775 17414 12 :=
    addCoin (a := 5265) h20 (by decide) le_rfl (by decide) (by decide)
  have h22 : covers 26325 26325 26189 12 :=
    addCoin (a := 8775) h21 (by decide) le_rfl (by decide) (by decide)
  exact h22

private lemma start : ready (3^4 * 5^2 * 13^1 * 757^1) 19877587 12 := by
  exact ⟨grow (p := 757) seed (by decide) (by decide) (by decide) (by decide) (by decide),
    by decide, by decide, by decide⟩

set_option maxHeartbeats 2600000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0, e0⟩, _, ⟨_, rfl, h0, _⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1, e1⟩, _, ⟨_, rfl, h1, _⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2, e2⟩, _, ⟨_, rfl, h2, _⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3, e3⟩, _, ⟨_, rfl, h3, _⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain rfl := List.forall₂_nil_left_iff.mp hs4
  obtain ⟨⟨x, ex⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨y, ey⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨z, ez⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain ⟨⟨w, ew⟩, _, rfl, hl4⟩ := List.length_eq_succ_iff.mp hl3
  obtain rfl := List.length_eq_zero_iff.mp hl4
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hx, hx2, hxp, _, hxe, hy, hy2, hyp, _, hye, hz, hz2, hzp, _, hze, hw, hw2, hwp, _, hwe, _⟩
  intro n hn hweird _
  have hnpos : 0 < n := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    positivity
  have hdiv : 3^4 * 5^2 * 13^1 * 757^1 * x * y * z * w ∣ n := by
    dsimp only [n]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
    refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 3 (show 4 ≤ e0 from h0)) ?_
    refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 5 (show 2 ≤ e1 from h1)) ?_
    refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 13 (show 1 ≤ e2 from h2)) ?_
    refine Nat.mul_dvd_mul (Nat.pow_dvd_pow 757 (show 1 ≤ e3 from h3)) ?_
    refine Nat.mul_dvd_mul (dvd_pow_self x hxe.ne') ?_
    refine Nat.mul_dvd_mul (dvd_pow_self y hye.ne') ?_
    refine Nat.mul_dvd_mul (dvd_pow_self z hze.ne') ?_
    exact dvd_pow_self w hwe.ne'
  have hsmall := lt_of_le_of_lt (Nat.le_of_dvd hnpos hdiv) hn
  have hprod : x * y * z * w ≤ 2662^4 := by
    ring_nf at hsmall
    omega
  have hrec := reciprocalBound hprod
  have hmax : w ≤ 300000 := by
    have hlower : 757*757*757*w ≤ x * y * z * w := by
      apply Nat.mul_le_mul _ (by omega)
      apply Nat.mul_le_mul _ (by omega)
      exact Nat.mul_le_mul (by omega) (by omega)
    omega
  have hcx : Nat.Coprime (3^4 * 5^2 * 13^1 * 757^1) x := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨((Nat.coprime_primes (by norm_num : Nat.Prime 3) hxp).mpr (by omega)).pow_left 4,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hxp).mpr (by omega)).pow_left 2⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hxp).mpr (by omega)).pow_left 1⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 757) hxp).mpr (by omega)).pow_left 1⟩
  have hcy : Nat.Coprime (3^4 * 5^2 * 13^1 * 757^1 * x) y := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨((Nat.coprime_primes (by norm_num : Nat.Prime 3) hyp).mpr (by omega)).pow_left 4,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hyp).mpr (by omega)).pow_left 2⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hyp).mpr (by omega)).pow_left 1⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 757) hyp).mpr (by omega)).pow_left 1⟩,
      (Nat.coprime_primes hxp hyp).mpr (by omega)⟩
  have hcz : Nat.Coprime (3^4 * 5^2 * 13^1 * 757^1 * x * y) z := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨((Nat.coprime_primes (by norm_num : Nat.Prime 3) hzp).mpr (by omega)).pow_left 4,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hzp).mpr (by omega)).pow_left 2⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hzp).mpr (by omega)).pow_left 1⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 757) hzp).mpr (by omega)).pow_left 1⟩,
      (Nat.coprime_primes hxp hzp).mpr (by omega)⟩,
      (Nat.coprime_primes hyp hzp).mpr (by omega)⟩
  have hcw : Nat.Coprime (3^4 * 5^2 * 13^1 * 757^1 * x * y * z) w := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨⟨((Nat.coprime_primes (by norm_num : Nat.Prime 3) hwp).mpr (by omega)).pow_left 4,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 5) hwp).mpr (by omega)).pow_left 2⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 13) hwp).mpr (by omega)).pow_left 1⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 757) hwp).mpr (by omega)).pow_left 1⟩,
      (Nat.coprime_primes hxp hwp).mpr (by omega)⟩,
      (Nat.coprime_primes hyp hwp).mpr (by omega)⟩,
      (Nat.coprime_primes hzp hwp).mpr (by omega)⟩
  have hrx := nextPrime start hx2 (by omega) hcx
  have hry := nextPrime hrx hy2 (by omega) hcy
  have hrz := nextPrime hry hz2 (by omega) hcz
  have hrw := nextPrime hrz hw2 (by omega) hcw
  apply hweird.2
  refine finish hrw.1 ?_ ?_ hnpos hdiv
  · have hpos : 0 < x * y * z * w := by positivity
    ring_nf
    omega
  · ring_nf at hrec ⊢
    omega
