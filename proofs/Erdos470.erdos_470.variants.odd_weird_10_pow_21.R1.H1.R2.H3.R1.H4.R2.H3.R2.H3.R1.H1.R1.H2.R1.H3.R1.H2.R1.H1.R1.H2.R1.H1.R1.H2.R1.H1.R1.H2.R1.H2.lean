import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-
Formal verification by Astra 6.3 Medium. The parent bound on odd weird
numbers is known (Fang, arXiv:2207.12906). For this particular pattern
we construct a pseudoperfect divisor. Starting from a finite set of small
divisors, subset sums cover a central interval. At each new prime p we
can add a translated copy scaled by p, as well as the old number itself.
A factorization of the small possible excesses excludes the gaps at the
end of this interval.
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
  covers n n S L ∧ n ≤ 2*S ∧ 1000000*L + 2*L ≤ S ∧ 1 ≤ L

private lemma nextPrime {n S L p : ℕ} (h : ready n S L) (hp : 2 < p) (hu : p ≤ 1000000)
    (hc : n.Coprime p) : ready (n*p) (S+p*S+n) L := by
  obtain ⟨hcov,hn,hs,hl⟩ := h
  have hps := Nat.mul_le_mul_right S (show 3 ≤ p by omega)
  have hns := Nat.mul_le_mul_right p hn
  rw [show 2*S*p = 2*(p*S) by ring] at hns
  exact ⟨grow hcov (by omega) hc hl (by have := Nat.mul_le_mul_right L hu; omega)
    (by omega), by omega, by omega, hl⟩



private def sig (n : ℕ) := ∑ d ∈ n.divisors, d

private lemma sig_mul {a b : ℕ} (h : a.Coprime b) :
    sig (a*b) = sig a * sig b := h.sum_divisors_mul

private lemma sig_prime {p : ℕ} (h : p.Prime) : sig p = 1+p := by
  simpa [sig, Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k := 1) (f := fun i => i) h)

private lemma abundant_sum {n : ℕ} (h : n.Abundant) : 2*n < sig n := by
  unfold sig
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self, two_mul]
  exact Nat.add_lt_add_right h n

private lemma exponent {x y e f b l : ℕ} (h : b*x^e*y^f < 10^21) (he : 0 < e)
    (hf : 0 < f) (hx : l ≤ x) (hy : l ≤ y) (hl : 10^21 ≤ b*l^2*l) : e = 1 := by
  by_contra hne
  have hlp : 0 < l := by
    by_contra! hz
    simp [show l = 0 by omega] at hl
  have hxe : l^2 ≤ x^e := (Nat.pow_le_pow_left hx _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))
  have hyf : l ≤ y^f := hy.trans (Nat.le_self_pow hf.ne' _)
  exact h.not_ge (hl.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hxe) hyf))
set_option maxHeartbeats 2400000 in
private lemma seed : covers 1716099 1716099 1601661 18 := by
  have h0 : covers 1716099 21 58 18 := by
    intro t ht
    rcases ht with rfl | ⟨h1,h2⟩
    · exact ⟨{1, 3, 7, 11, 17, 19}, by decide, by decide⟩
    have h3 : t ≤ 40 := by omega
    interval_cases t
    · exact ⟨{1, 17}, by decide, by decide⟩
    · exact ⟨{19}, by decide, by decide⟩
    · exact ⟨{1, 19}, by decide, by decide⟩
    · exact ⟨{1, 3, 17}, by decide, by decide⟩
    · exact ⟨{3, 19}, by decide, by decide⟩
    · exact ⟨{1, 3, 19}, by decide, by decide⟩
    · exact ⟨{7, 17}, by decide, by decide⟩
    · exact ⟨{1, 7, 17}, by decide, by decide⟩
    · exact ⟨{7, 19}, by decide, by decide⟩
    · exact ⟨{1, 7, 19}, by decide, by decide⟩
    · exact ⟨{11, 17}, by decide, by decide⟩
    · exact ⟨{3, 7, 19}, by decide, by decide⟩
    · exact ⟨{11, 19}, by decide, by decide⟩
    · exact ⟨{1, 11, 19}, by decide, by decide⟩
    · exact ⟨{1, 3, 11, 17}, by decide, by decide⟩
    · exact ⟨{3, 11, 19}, by decide, by decide⟩
    · exact ⟨{1, 3, 11, 19}, by decide, by decide⟩
    · exact ⟨{7, 11, 17}, by decide, by decide⟩
    · exact ⟨{17, 19}, by decide, by decide⟩
    · exact ⟨{1, 17, 19}, by decide, by decide⟩
    · exact ⟨{1, 7, 11, 19}, by decide, by decide⟩
    · exact ⟨{3, 17, 19}, by decide, by decide⟩
    · exact ⟨{1, 3, 17, 19}, by decide, by decide⟩
  have h1 : covers 1716099 23 79 18 :=
    addCoin (a := 21) h0 (by decide) le_rfl (by decide) (by decide)
  have h2 : covers 1716099 33 102 18 :=
    addCoin (a := 23) h1 (by decide) le_rfl (by decide) (by decide)
  have h3 : covers 1716099 51 135 18 :=
    addCoin (a := 33) h2 (by decide) le_rfl (by decide) (by decide)
  have h4 : covers 1716099 57 186 18 :=
    addCoin (a := 51) h3 (by decide) le_rfl (by decide) (by decide)
  have h5 : covers 1716099 69 243 18 :=
    addCoin (a := 57) h4 (by decide) le_rfl (by decide) (by decide)
  have h6 : covers 1716099 77 312 18 :=
    addCoin (a := 69) h5 (by decide) le_rfl (by decide) (by decide)
  have h7 : covers 1716099 119 389 18 :=
    addCoin (a := 77) h6 (by decide) le_rfl (by decide) (by decide)
  have h8 : covers 1716099 133 508 18 :=
    addCoin (a := 119) h7 (by decide) le_rfl (by decide) (by decide)
  have h9 : covers 1716099 161 641 18 :=
    addCoin (a := 133) h8 (by decide) le_rfl (by decide) (by decide)
  have h10 : covers 1716099 187 802 18 :=
    addCoin (a := 161) h9 (by decide) le_rfl (by decide) (by decide)
  have h11 : covers 1716099 209 989 18 :=
    addCoin (a := 187) h10 (by decide) le_rfl (by decide) (by decide)
  have h12 : covers 1716099 231 1198 18 :=
    addCoin (a := 209) h11 (by decide) le_rfl (by decide) (by decide)
  have h13 : covers 1716099 253 1429 18 :=
    addCoin (a := 231) h12 (by decide) le_rfl (by decide) (by decide)
  have h14 : covers 1716099 323 1682 18 :=
    addCoin (a := 253) h13 (by decide) le_rfl (by decide) (by decide)
  have h15 : covers 1716099 357 2005 18 :=
    addCoin (a := 323) h14 (by decide) le_rfl (by decide) (by decide)
  have h16 : covers 1716099 391 2362 18 :=
    addCoin (a := 357) h15 (by decide) le_rfl (by decide) (by decide)
  have h17 : covers 1716099 399 2753 18 :=
    addCoin (a := 391) h16 (by decide) le_rfl (by decide) (by decide)
  have h18 : covers 1716099 437 3152 18 :=
    addCoin (a := 399) h17 (by decide) le_rfl (by decide) (by decide)
  have h19 : covers 1716099 483 3589 18 :=
    addCoin (a := 437) h18 (by decide) le_rfl (by decide) (by decide)
  have h20 : covers 1716099 561 4072 18 :=
    addCoin (a := 483) h19 (by decide) le_rfl (by decide) (by decide)
  have h21 : covers 1716099 627 4633 18 :=
    addCoin (a := 561) h20 (by decide) le_rfl (by decide) (by decide)
  have h22 : covers 1716099 759 5260 18 :=
    addCoin (a := 627) h21 (by decide) le_rfl (by decide) (by decide)
  have h23 : covers 1716099 969 6019 18 :=
    addCoin (a := 759) h22 (by decide) le_rfl (by decide) (by decide)
  have h24 : covers 1716099 1173 6988 18 :=
    addCoin (a := 969) h23 (by decide) le_rfl (by decide) (by decide)
  have h25 : covers 1716099 1309 8161 18 :=
    addCoin (a := 1173) h24 (by decide) le_rfl (by decide) (by decide)
  have h26 : covers 1716099 1311 9470 18 :=
    addCoin (a := 1309) h25 (by decide) le_rfl (by decide) (by decide)
  have h27 : covers 1716099 1463 10781 18 :=
    addCoin (a := 1311) h26 (by decide) le_rfl (by decide) (by decide)
  have h28 : covers 1716099 1771 12244 18 :=
    addCoin (a := 1463) h27 (by decide) le_rfl (by decide) (by decide)
  have h29 : covers 1716099 2261 14015 18 :=
    addCoin (a := 1771) h28 (by decide) le_rfl (by decide) (by decide)
  have h30 : covers 1716099 2737 16276 18 :=
    addCoin (a := 2261) h29 (by decide) le_rfl (by decide) (by decide)
  have h31 : covers 1716099 3059 19013 18 :=
    addCoin (a := 2737) h30 (by decide) le_rfl (by decide) (by decide)
  have h32 : covers 1716099 3553 22072 18 :=
    addCoin (a := 3059) h31 (by decide) le_rfl (by decide) (by decide)
  have h33 : covers 1716099 3927 25625 18 :=
    addCoin (a := 3553) h32 (by decide) le_rfl (by decide) (by decide)
  have h34 : covers 1716099 4301 29552 18 :=
    addCoin (a := 3927) h33 (by decide) le_rfl (by decide) (by decide)
  have h35 : covers 1716099 4389 33853 18 :=
    addCoin (a := 4301) h34 (by decide) le_rfl (by decide) (by decide)
  have h36 : covers 1716099 4807 38242 18 :=
    addCoin (a := 4389) h35 (by decide) le_rfl (by decide) (by decide)
  have h37 : covers 1716099 5313 43049 18 :=
    addCoin (a := 4807) h36 (by decide) le_rfl (by decide) (by decide)
  have h38 : covers 1716099 6783 48362 18 :=
    addCoin (a := 5313) h37 (by decide) le_rfl (by decide) (by decide)
  have h39 : covers 1716099 7429 55145 18 :=
    addCoin (a := 6783) h38 (by decide) le_rfl (by decide) (by decide)
  have h40 : covers 1716099 8211 62574 18 :=
    addCoin (a := 7429) h39 (by decide) le_rfl (by decide) (by decide)
  have h41 : covers 1716099 9177 70785 18 :=
    addCoin (a := 8211) h40 (by decide) le_rfl (by decide) (by decide)
  have h42 : covers 1716099 10659 79962 18 :=
    addCoin (a := 9177) h41 (by decide) le_rfl (by decide) (by decide)
  have h43 : covers 1716099 12903 90621 18 :=
    addCoin (a := 10659) h42 (by decide) le_rfl (by decide) (by decide)
  have h44 : covers 1716099 14421 103524 18 :=
    addCoin (a := 12903) h43 (by decide) le_rfl (by decide) (by decide)
  have h45 : covers 1716099 22287 117945 18 :=
    addCoin (a := 14421) h44 (by decide) le_rfl (by decide) (by decide)
  have h46 : covers 1716099 24871 140232 18 :=
    addCoin (a := 22287) h45 (by decide) le_rfl (by decide) (by decide)
  have h47 : covers 1716099 30107 165103 18 :=
    addCoin (a := 24871) h46 (by decide) le_rfl (by decide) (by decide)
  have h48 : covers 1716099 33649 195210 18 :=
    addCoin (a := 30107) h47 (by decide) le_rfl (by decide) (by decide)
  have h49 : covers 1716099 52003 228859 18 :=
    addCoin (a := 33649) h48 (by decide) le_rfl (by decide) (by decide)
  have h50 : covers 1716099 74613 280862 18 :=
    addCoin (a := 52003) h49 (by decide) le_rfl (by decide) (by decide)
  have h51 : covers 1716099 81719 355475 18 :=
    addCoin (a := 74613) h50 (by decide) le_rfl (by decide) (by decide)
  have h52 : covers 1716099 90321 437194 18 :=
    addCoin (a := 81719) h51 (by decide) le_rfl (by decide) (by decide)
  have h53 : covers 1716099 100947 527515 18 :=
    addCoin (a := 90321) h52 (by decide) le_rfl (by decide) (by decide)
  have h54 : covers 1716099 156009 628462 18 :=
    addCoin (a := 100947) h53 (by decide) le_rfl (by decide) (by decide)
  have h55 : covers 1716099 245157 784471 18 :=
    addCoin (a := 156009) h54 (by decide) le_rfl (by decide) (by decide)
  have h56 : covers 1716099 572033 1029628 18 :=
    addCoin (a := 245157) h55 (by decide) le_rfl (by decide) (by decide)
  have h57 : covers 1716099 1716099 1601661 18 :=
    addCoin (a := 572033) h56 (by decide) le_rfl (by decide) (by decide)
  exact h57

private lemma start : ready (3^1 * 7^1 * 11^1 * 17^1 * 19^1 * 23^1 * 29^1) 49765929 18 := by
  exact ⟨grow (p := 29) seed (by decide) (by decide) (by decide) (by decide) (by decide),
    by decide, by decide, by decide⟩

private def fast : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, e => (fast k (e/2) ^ 2 * 11 ^ (e%2)) % 27732630241

private lemma fast_spec (k e : ℕ) (he : e < 2^k) :
    (11 : ZMod 27732630241)^e = (fast k e : ℕ) := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    simp [this, fast]
  | succ k ih =>
    rw [pow_succ] at he
    rw [fast, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ← ih (e/2) (by omega), ← pow_mul, show (↑(11:ℕ) : ZMod 27732630241) = 11 by norm_num, ← pow_add]
    norm_num [show e / 2 * 2 + e % 2 = e by omega]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem bigPrime : Nat.Prime 27732630241 := by
  apply lucas_primality _ 11
  · rw [fast_spec 35 _ (by decide), show fast 35 27732630240 = 1 by decide +kernel]; decide
  intro q hq hd
  rw [show 27732630241-1 = 2^5*3^2*5*7*2751253 by decide, hq.dvd_mul, hq.dvd_mul, hq.dvd_mul, hq.dvd_mul] at hd
  rcases hd with (((h|h)|h)|h)|h
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)
    subst q
    rw [fast_spec 35 _ (by decide), show fast 35 13866315120 = 27732630240 by decide +kernel]; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h)
    subst q
    rw [fast_spec 35 _ (by decide), show fast 35 9244210080 = 925779720 by decide +kernel]; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp h
    subst q
    rw [fast_spec 35 _ (by decide), show fast 35 5546526048 = 4415431501 by decide +kernel]; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 7)).mp h
    subst q
    rw [fast_spec 35 _ (by decide), show fast 35 3961804320 = 6496999567 by decide +kernel]; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2751253)).mp h
    subst q
    rw [fast_spec 35 _ (by decide), show fast 35 10080 = 22264863649 by decide +kernel]; decide

set_option maxRecDepth 10000 in
private lemma avoid6 {x y : ℕ} (hx : 141067 ≤ x) (hy : 141067 ≤ y)
    (hxx : x ≤ 1000000) (hyy : y ≤ 1000000)
    (eq : 99532800*(1+x)*(1+y) = 2*(49766871*x*y)+6) : False := by
  have pair : (157*x-16588800)*(157*y-16588800) = 275190889881443 := by
    have h1 : 16588800 ≤ 157*x := by omega
    have h2 : 16588800 ≤ 157*y := by omega
    zify [h1,h2] at eq ⊢
    linarith
  have hd : 27732630241 ∣ (157*x-16588800)*(157*y-16588800) := by rw [pair]; decide
  rcases bigPrime.dvd_mul.mp hd with d|d
  · have := Nat.le_of_dvd (by omega : 0 < 157*x-16588800) d; clear d hd; omega
  · have := Nat.le_of_dvd (by omega : 0 < 157*y-16588800) d; clear d hd; omega


private lemma gap {u v : ℕ} (h : v < u) (ha : u ≠ v+6)
    (hu : 12 ∣ u) (hv : ∃ k, v = 12*k+6) : v+18 ≤ u := by
  obtain ⟨a,rfl⟩ := hu
  obtain ⟨b,rfl⟩ := hv
  omega

set_option maxHeartbeats 2600000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro _
  intro xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0, e0⟩, _, ⟨_, rfl, h0, he0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1, e1⟩, _, ⟨_, rfl, h1, he1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2, e2⟩, _, ⟨_, rfl, h2, he2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3, e3⟩, _, ⟨_, rfl, h3, he3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4, e4⟩, _, ⟨_, rfl, h4, he4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain ⟨⟨p5, e5⟩, _, ⟨_, rfl, h5, he5⟩, hs6, rfl⟩ := List.forall₂_cons_left_iff.mp hs5
  obtain ⟨⟨p6, e6⟩, _, ⟨_, rfl, h6, he6⟩, hs7, rfl⟩ := List.forall₂_cons_left_iff.mp hs6
  obtain rfl := List.forall₂_nil_left_iff.mp hs7
  obtain ⟨⟨x, ex⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨y, ey⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain rfl := List.length_eq_zero_iff.mp hl2
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hx, hx2, hxp, hxo, hxe, hy, hy2, hyp, hyo, hye, _⟩
  intro n hn hweird _
  have hh0 : 1 = e0 := he0 rfl
  subst e0
  have hh1 : 1 = e1 := he1 rfl
  subst e1
  have hh2 : 1 = e2 := he2 rfl
  subst e2
  have hh3 : 1 = e3 := he3 rfl
  subst e3
  have hh4 : 1 = e4 := he4 rfl
  subst e4
  have hh5 : 1 = e5 := he5 rfl
  subst e5
  have hh6 : 1 = e6 := he6 rfl
  subst e6
  have shape : n = 49766871*x^ex*y^ey := by
    dsimp [n]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    ring
  rw [shape] at hn
  have hxl : 141067 ≤ x := by omega
  have hyl : 141067 ≤ y := by omega
  have he := exponent hn hxe hye hxl hyl (by decide)
  have hf := exponent (b := 49766871) (x := y) (e := ey) (y := x) (f := ex)
    (by rw [mul_right_comm]; exact hn) hye hxe hyl hxl (by decide)
  rw [he,hf,pow_one,pow_one] at shape hn
  have hcx : Nat.Coprime (3^1 * 7^1 * 11^1 * 17^1 * 19^1 * 23^1 * 29^1) x := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨⟨((Nat.coprime_primes (by norm_num : Nat.Prime 3) hxp).mpr (by omega)).pow_left 1,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 7) hxp).mpr (by omega)).pow_left 1⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 11) hxp).mpr (by omega)).pow_left 1⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 17) hxp).mpr (by omega)).pow_left 1⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hxp).mpr (by omega)).pow_left 1⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hxp).mpr (by omega)).pow_left 1⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 29) hxp).mpr (by omega)).pow_left 1⟩
  have hcy : Nat.Coprime (3^1 * 7^1 * 11^1 * 17^1 * 19^1 * 23^1 * 29^1 * x) y := by
    simp only [Nat.coprime_mul_iff_left]
    exact ⟨⟨⟨⟨⟨⟨⟨((Nat.coprime_primes (by norm_num : Nat.Prime 3) hyp).mpr (by omega)).pow_left 1,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 7) hyp).mpr (by omega)).pow_left 1⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 11) hyp).mpr (by omega)).pow_left 1⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 17) hyp).mpr (by omega)).pow_left 1⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 19) hyp).mpr (by omega)).pow_left 1⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 23) hyp).mpr (by omega)).pow_left 1⟩,
      ((Nat.coprime_primes (by norm_num : Nat.Prime 29) hyp).mpr (by omega)).pow_left 1⟩,
      (Nat.coprime_primes hxp hyp).mpr (by omega)⟩
  have hbase : sig (3^1 * 7^1 * 11^1 * 17^1 * 19^1 * 23^1 * 29^1) = 99532800 := by
    rw [sig_mul (show Nat.Coprime (3^1 * 7^1 * 11^1 * 17^1 * 19^1 * 23^1) (29^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1 * 7^1 * 11^1 * 17^1 * 19^1) (23^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1 * 7^1 * 11^1 * 17^1) (19^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1 * 7^1 * 11^1) (17^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1 * 7^1) (11^1) by decide)]
    rw [sig_mul (show Nat.Coprime (3^1) (7^1) by decide)]
    unfold sig
    rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 3),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 7),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 11),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 17),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 19),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 23),
        Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 29)]
    decide
  have hsum := abundant_sum hweird.1
  rw [shape] at hsum
  change 2*(49766871*x*y) < sig (3^1 * 7^1 * 11^1 * 17^1 * 19^1 * 23^1 * 29^1*x*y) at hsum
  rw [sig_mul hcy, sig_mul hcx, hbase, sig_prime hxp, sig_prime hyp] at hsum
  have hmax : y ≤ 1000000 := by
    have bound := mul_nonneg (sub_nonneg.mpr (show (141067:ℤ) ≤ x by omega)) (sub_nonneg.mpr (show (141067:ℤ) ≤ y by omega))
    zify at hsum ⊢
    linarith only [hsum,bound,show (0:ℤ) ≤ x by omega]
  have hrx := nextPrime start hx2 (by omega) hcx
  have hry := nextPrime hrx hy2 (by omega) hcy
  apply hweird.2
  rw [shape]
  refine finish hry.1 ?_ ?_ (by positivity) (dvd_refl _)
  · have hpos : 0 < x*y := by positivity
    ring_nf; omega
  · have hA6 := avoid6 hxl hyl (by omega) hmax
    have hg := gap hsum hA6
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _)
      (by
        obtain ⟨k, hk⟩ := hxo.mul hyo
        refine ⟨16588957*k+8294478, ?_⟩
        rw [mul_assoc 49766871, hk]
        ring)
    linarith only [hg]
