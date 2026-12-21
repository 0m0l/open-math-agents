import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1
/-
Erdős 470, a case of the known bound in Fang (arXiv:2207.12906).
Astra 6.3 Medium, adapting our team's subset-sum interval lemmas.
The proper divisors of 3·5·13·19·23·31 cover a central interval.
Deficiency and the size bound constrain the last two primes. The one
unrepresented candidate excess, 30, forces their product into a short
arithmetic progression. None of its terms gives a possible prime pair.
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

private def sig (n : ℕ) := ∑ d ∈ n.divisors, d

private lemma sig_mul {a b : ℕ} (h : a.Coprime b) :
    sig (a*b) = sig a * sig b := h.sum_divisors_mul

private lemma sig_prime {p : ℕ} (h : p.Prime) : sig p = 1+p := by
  simpa [sig, Finset.sum_range_succ] using
    (Nat.sum_divisors_prime_pow (k := 1) (f := fun i => i) h)

private lemma sig_def {n d z : ℕ} (hn : 0 < n) (hz : 1 < z)
    (hd : d*z ∣ n) (h : ∀ k ∈ n.properDivisors, k.Deficient) : sig d < 2*d := by
  have hp : 0 < d := Nat.pos_of_dvd_of_pos (dvd_trans (dvd_mul_right d z) hd) hn
  have hlt : d < n := lt_of_lt_of_le (by simpa using Nat.mul_lt_mul_of_pos_left hz hp)
    (Nat.le_of_dvd hn hd)
  have hh := h d (Nat.mem_properDivisors.mpr ⟨dvd_trans (dvd_mul_right d z) hd, hlt⟩)
  unfold Nat.Deficient at hh
  unfold sig
  rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
  omega

private lemma extend {N S p : ℕ} (cov : covers N N S 31) (hp : p.Prime)
    (hc : N.Coprime p) (hn : 10000 ≤ N) (hl : N ≤ 2*S)
    (wide : p * 31 + 62 ≤ S) (sn : sig N = S+N) :
    covers (N*p) (N*p) (S+p*S+N) 31 ∧ N*p ≤ 2*(S+p*S+N) ∧
    sig (N*p) = S+p*S+N+N*p := by
  have h := Nat.mul_le_mul_right S hp.two_le
  have hh := Nat.mul_le_mul_right p hl
  rw [show 2*S*p=2*(p*S) by ring] at hh
  refine ⟨grow cov hp.one_lt hc (by decide) wide (by omega), by omega,?_⟩
  rw [sig_mul hc, sn, sig_prime hp]
  ring


set_option maxHeartbeats 1500000 in
private lemma seed : covers 2641665 2641665 2519295 31 := by
  have start : covers 2641665 32 110 31 := by
    intro t ht
    rcases ht with h|⟨lo,hi⟩
    · subst t; exact ⟨{1,3,5,13,15,19,23,31},by decide,by decide⟩
    have u : t ≤ 79 := by omega
    interval_cases t
    · exact ⟨{31},by decide,by decide⟩
    · exact ⟨{1,31},by decide,by decide⟩
    · exact ⟨{1,13,19},by decide,by decide⟩
    · exact ⟨{3,31},by decide,by decide⟩
    · exact ⟨{1,3,31},by decide,by decide⟩
    · exact ⟨{5,31},by decide,by decide⟩
    · exact ⟨{1,5,31},by decide,by decide⟩
    · exact ⟨{15,23},by decide,by decide⟩
    · exact ⟨{1,15,23},by decide,by decide⟩
    · exact ⟨{1,3,5,31},by decide,by decide⟩
    · exact ⟨{3,15,23},by decide,by decide⟩
    · exact ⟨{19,23},by decide,by decide⟩
    · exact ⟨{1,19,23},by decide,by decide⟩
    · exact ⟨{13,31},by decide,by decide⟩
    · exact ⟨{1,13,31},by decide,by decide⟩
    · exact ⟨{15,31},by decide,by decide⟩
    · exact ⟨{1,15,31},by decide,by decide⟩
    · exact ⟨{1,3,13,31},by decide,by decide⟩
    · exact ⟨{3,15,31},by decide,by decide⟩
    · exact ⟨{19,31},by decide,by decide⟩
    · exact ⟨{1,19,31},by decide,by decide⟩
    · exact ⟨{1,5,15,31},by decide,by decide⟩
    · exact ⟨{3,19,31},by decide,by decide⟩
    · exact ⟨{23,31},by decide,by decide⟩
    · exact ⟨{1,23,31},by decide,by decide⟩
    · exact ⟨{1,5,19,31},by decide,by decide⟩
    · exact ⟨{3,23,31},by decide,by decide⟩
    · exact ⟨{1,3,23,31},by decide,by decide⟩
    · exact ⟨{5,23,31},by decide,by decide⟩
    · exact ⟨{1,5,23,31},by decide,by decide⟩
    · exact ⟨{1,3,15,19,23},by decide,by decide⟩
    · exact ⟨{3,5,23,31},by decide,by decide⟩
    · exact ⟨{13,19,31},by decide,by decide⟩
    · exact ⟨{1,13,19,31},by decide,by decide⟩
    · exact ⟨{15,19,31},by decide,by decide⟩
    · exact ⟨{1,15,19,31},by decide,by decide⟩
    · exact ⟨{13,23,31},by decide,by decide⟩
    · exact ⟨{1,13,23,31},by decide,by decide⟩
    · exact ⟨{15,23,31},by decide,by decide⟩
    · exact ⟨{1,15,23,31},by decide,by decide⟩
    · exact ⟨{1,3,13,23,31},by decide,by decide⟩
    · exact ⟨{3,15,23,31},by decide,by decide⟩
    · exact ⟨{19,23,31},by decide,by decide⟩
    · exact ⟨{1,19,23,31},by decide,by decide⟩
    · exact ⟨{1,5,15,23,31},by decide,by decide⟩
    · exact ⟨{3,19,23,31},by decide,by decide⟩
    · exact ⟨{1,3,19,23,31},by decide,by decide⟩
    · exact ⟨{5,19,23,31},by decide,by decide⟩
    · exact ⟨{1,5,19,23,31},by decide,by decide⟩
  have s8 := addCoin (a:=39) (c:=40) start (by decide) (by decide) (by decide) (by decide)
  have s9 := addCoin (a:=57) (c:=58) s8 (by decide) (by decide) (by decide) (by decide)
  have s10 := addCoin (a:=65) (c:=66) s9 (by decide) (by decide) (by decide) (by decide)
  have s11 := addCoin (a:=69) (c:=70) s10 (by decide) (by decide) (by decide) (by decide)
  have s12 := addCoin (a:=93) (c:=94) s11 (by decide) (by decide) (by decide) (by decide)
  have s13 := addCoin (a:=95) (c:=96) s12 (by decide) (by decide) (by decide) (by decide)
  have s14 := addCoin (a:=115) (c:=116) s13 (by decide) (by decide) (by decide) (by decide)
  have s15 := addCoin (a:=155) (c:=156) s14 (by decide) (by decide) (by decide) (by decide)
  have s16 := addCoin (a:=195) (c:=196) s15 (by decide) (by decide) (by decide) (by decide)
  have s17 := addCoin (a:=247) (c:=248) s16 (by decide) (by decide) (by decide) (by decide)
  have s18 := addCoin (a:=285) (c:=286) s17 (by decide) (by decide) (by decide) (by decide)
  have s19 := addCoin (a:=299) (c:=300) s18 (by decide) (by decide) (by decide) (by decide)
  have s20 := addCoin (a:=345) (c:=346) s19 (by decide) (by decide) (by decide) (by decide)
  have s21 := addCoin (a:=403) (c:=404) s20 (by decide) (by decide) (by decide) (by decide)
  have s22 := addCoin (a:=437) (c:=438) s21 (by decide) (by decide) (by decide) (by decide)
  have s23 := addCoin (a:=465) (c:=466) s22 (by decide) (by decide) (by decide) (by decide)
  have s24 := addCoin (a:=589) (c:=590) s23 (by decide) (by decide) (by decide) (by decide)
  have s25 := addCoin (a:=713) (c:=714) s24 (by decide) (by decide) (by decide) (by decide)
  have s26 := addCoin (a:=741) (c:=742) s25 (by decide) (by decide) (by decide) (by decide)
  have s27 := addCoin (a:=897) (c:=898) s26 (by decide) (by decide) (by decide) (by decide)
  have s28 := addCoin (a:=1209) (c:=1210) s27 (by decide) (by decide) (by decide) (by decide)
  have s29 := addCoin (a:=1235) (c:=1236) s28 (by decide) (by decide) (by decide) (by decide)
  have s30 := addCoin (a:=1311) (c:=1312) s29 (by decide) (by decide) (by decide) (by decide)
  have s31 := addCoin (a:=1495) (c:=1496) s30 (by decide) (by decide) (by decide) (by decide)
  have s32 := addCoin (a:=1767) (c:=1768) s31 (by decide) (by decide) (by decide) (by decide)
  have s33 := addCoin (a:=2015) (c:=2016) s32 (by decide) (by decide) (by decide) (by decide)
  have s34 := addCoin (a:=2139) (c:=2140) s33 (by decide) (by decide) (by decide) (by decide)
  have s35 := addCoin (a:=2185) (c:=2186) s34 (by decide) (by decide) (by decide) (by decide)
  have s36 := addCoin (a:=2945) (c:=2946) s35 (by decide) (by decide) (by decide) (by decide)
  have s37 := addCoin (a:=3565) (c:=3566) s36 (by decide) (by decide) (by decide) (by decide)
  have s38 := addCoin (a:=3705) (c:=3706) s37 (by decide) (by decide) (by decide) (by decide)
  have s39 := addCoin (a:=4485) (c:=4486) s38 (by decide) (by decide) (by decide) (by decide)
  have s40 := addCoin (a:=5681) (c:=5682) s39 (by decide) (by decide) (by decide) (by decide)
  have s41 := addCoin (a:=6045) (c:=6046) s40 (by decide) (by decide) (by decide) (by decide)
  have s42 := addCoin (a:=6555) (c:=6556) s41 (by decide) (by decide) (by decide) (by decide)
  have s43 := addCoin (a:=7657) (c:=7658) s42 (by decide) (by decide) (by decide) (by decide)
  have s44 := addCoin (a:=8835) (c:=8836) s43 (by decide) (by decide) (by decide) (by decide)
  have s45 := addCoin (a:=9269) (c:=9270) s44 (by decide) (by decide) (by decide) (by decide)
  have s46 := addCoin (a:=10695) (c:=10696) s45 (by decide) (by decide) (by decide) (by decide)
  have s47 := addCoin (a:=13547) (c:=13548) s46 (by decide) (by decide) (by decide) (by decide)
  have s48 := addCoin (a:=17043) (c:=17044) s47 (by decide) (by decide) (by decide) (by decide)
  have s49 := addCoin (a:=22971) (c:=22972) s48 (by decide) (by decide) (by decide) (by decide)
  have s50 := addCoin (a:=27807) (c:=27808) s49 (by decide) (by decide) (by decide) (by decide)
  have s51 := addCoin (a:=28405) (c:=28406) s50 (by decide) (by decide) (by decide) (by decide)
  have s52 := addCoin (a:=38285) (c:=38286) s51 (by decide) (by decide) (by decide) (by decide)
  have s53 := addCoin (a:=40641) (c:=40642) s52 (by decide) (by decide) (by decide) (by decide)
  have s54 := addCoin (a:=46345) (c:=46346) s53 (by decide) (by decide) (by decide) (by decide)
  have s55 := addCoin (a:=67735) (c:=67736) s54 (by decide) (by decide) (by decide) (by decide)
  have s56 := addCoin (a:=85215) (c:=85216) s55 (by decide) (by decide) (by decide) (by decide)
  have s57 := addCoin (a:=114855) (c:=114856) s56 (by decide) (by decide) (by decide) (by decide)
  have s58 := addCoin (a:=139035) (c:=139036) s57 (by decide) (by decide) (by decide) (by decide)
  have s59 := addCoin (a:=176111) (c:=176112) s58 (by decide) (by decide) (by decide) (by decide)
  have s60 := addCoin (a:=203205) (c:=203206) s59 (by decide) (by decide) (by decide) (by decide)
  have s61 := addCoin (a:=528333) (c:=528334) s60 (by decide) (by decide) (by decide) (by decide)
  have s62 := addCoin (a:=880555) (c:=2641665) s61 (by decide) (by decide) (by decide) (by decide)
  exact s62

private lemma finish {n S : ℕ} (hw : n.Weird) (sn : sig n = S + n)
    (cov : covers n n S 31) (dn : 195 ∣ n) (big : 195 < n) (odd : Odd n)
    (multiple : 12 ∣ sig n) (ne : sig n ≠ 2*n+30) : False := by
  have hsum : sig n = (∑ i ∈ n.properDivisors, i) + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hab : n < ∑ i ∈ n.properDivisors, i := hw.1
  obtain ⟨j,hj⟩ := odd
  have rep : reaches n n (sig n - 2*n) := by
    by_cases hl : 31 ≤ sig n - 2*n
    · exact cov _ (.inr ⟨hl,by omega⟩)
    have : sig n - 2*n = 6 ∨ sig n - 2*n = 18 := by
      have div3 : 3 ∣ n := dvd_trans (by decide) dn
      clear dn
      omega
    rcases this with e|e <;> rw [e]
    · refine ⟨{1,5},?_,by decide⟩
      intro i hi; simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl <;> exact ⟨dvd_trans (by decide) dn,by omega⟩
    · refine ⟨{5,13},?_,by decide⟩
      intro i hi; simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl <;> exact ⟨dvd_trans (by decide) dn,by omega⟩
  obtain ⟨w,h,e⟩ := rep
  have sub : w ⊆ n.properDivisors := fun i hi => Nat.mem_properDivisors.mpr (h i hi)
  refine hw.2 ⟨by omega,n.properDivisors \ w,sdiff_subset,?_⟩
  have := sum_sdiff sub (f := fun x => x)
  omega

private lemma rangeBound {N M v z m : ℕ} (tiny : 0 < v) (rel : m+v = M*z)
    (top : N*m < 10^21) (b : ℕ)
    (limit : 10^21 + N*v ≤ N*(M*(b+1))) : 1 ≤ z ∧ z ≤ b := by
  constructor
  · by_contra! f; rw [show z=0 by omega,mul_zero] at rel; omega
  · by_contra! f
    have rhs := Nat.mul_le_mul_left N (Nat.mul_le_mul_left M (show b+1 ≤ z from f))
    rw [← rel,mul_add N m v] at rhs
    omega

private lemma pairGap {p q m j : ℕ} (hm : p*q = m) (hj : p+q = j) :
    ∃ v : ℕ, j^2 = 4*m+v^2 := by
  subst m j
  rcases le_total p q with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨d,by ring⟩
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨d,by ring⟩

private lemma noSquare {v a b : ℕ} (h : a + v^2 = b)
    (d : ℕ) (lo : a+d^2 < b) (hi : b < a+(d+1)^2) : False := by
  by_cases hv : v ≤ d
  · have := Nat.pow_le_pow_left hv 2; omega
  · have := Nat.pow_le_pow_left (show d+1 ≤ v by omega) 2; omega

private lemma sigK : sig 2641665 = 5160960 := by
  change sig (3*5*13*19*23*31) = _
  rw [sig_mul (by decide : Nat.Coprime (3*5*13*19*23) 31)]
  rw [sig_mul (by decide : Nat.Coprime (3*5*13*19) 23)]
  rw [sig_mul (by decide : Nat.Coprime (3*5*13) 19)]
  rw [sig_mul (by decide : Nat.Coprime (3*5) 13)]
  rw [sig_mul (by decide : Nat.Coprime (3) 5)]
  rw [sig_prime (by norm_num : Nat.Prime 3)]
  rw [sig_prime (by norm_num : Nat.Prime 5)]
  rw [sig_prime (by norm_num : Nat.Prime 13)]
  rw [sig_prime (by norm_num : Nat.Prime 19)]
  rw [sig_prime (by norm_num : Nat.Prime 23)]
  rw [sig_prime (by norm_num : Nat.Prime 31)]

private lemma pair421 {p q : ℕ} (top : 52270625355*p*q < 10^21)
    (eq : 104540405760*(1+p)*(1+q) = 2*(52270625355*p*q)+30) : False := by
  have raw : 28165*(p*q)+1 = 3484680192*(1+p+q) := by
    rw [show 104540405760*(1+p)*(1+q) = 104540405760*(1+p+q+p*q) by ring,
        show 2*(52270625355*p*q) = 104541250710*(p*q) by ring] at eq
    nlinarith only [eq]
  clear eq
  have modEq : 3484680192 ∣ p*q+1062416077 := by
    have rel : 1062416077*(28165*(p*q)+1) = 3484680192*(8587*(p*q)) + (p*q+1062416077) := by ring
    rw [raw] at rel
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
      (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  rw [mul_assoc] at top
  obtain ⟨z,hz⟩ := modEq
  obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 1062416077) hz top 5 (by decide)
  interval_cases z
  · have hm : p*q = 2422264115 := Nat.add_right_cancel (hz.trans (by decide))
    have hj : p+q = 19577 := by
      rw [hm] at raw
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 3484680192 by decide)
      rw [show 3484680192*(1+p+q) = 3484680192+3484680192*(p+q) by ring] at raw
      exact Nat.add_left_cancel (raw.symm.trans (by decide))
    obtain ⟨v,hv⟩ := pairGap hm hj
    exact (by decide : 19577^2 < 4*2422264115).not_ge ((Nat.le_add_right _ _).trans_eq hv.symm)
  · have hm : p*q = 5906944307 := Nat.add_right_cancel (hz.trans (by decide))
    have hj : p+q = 47742 := by
      rw [hm] at raw
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 3484680192 by decide)
      rw [show 3484680192*(1+p+q) = 3484680192+3484680192*(p+q) by ring] at raw
      exact Nat.add_left_cancel (raw.symm.trans (by decide))
    obtain ⟨v,hv⟩ := pairGap hm hj
    exact (by decide : 47742^2 < 4*5906944307).not_ge ((Nat.le_add_right _ _).trans_eq hv.symm)
  · have hm : p*q = 9391624499 := Nat.add_right_cancel (hz.trans (by decide))
    have hj : p+q = 75907 := by
      rw [hm] at raw
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 3484680192 by decide)
      rw [show 3484680192*(1+p+q) = 3484680192+3484680192*(p+q) by ring] at raw
      exact Nat.add_left_cancel (raw.symm.trans (by decide))
    obtain ⟨v,hv⟩ := pairGap hm hj
    exact (by decide : 75907^2 < 4*9391624499).not_ge ((Nat.le_add_right _ _).trans_eq hv.symm)
  · have hm : p*q = 12876304691 := Nat.add_right_cancel (hz.trans (by decide))
    have hj : p+q = 104072 := by
      rw [hm] at raw
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 3484680192 by decide)
      rw [show 3484680192*(1+p+q) = 3484680192+3484680192*(p+q) by ring] at raw
      exact Nat.add_left_cancel (raw.symm.trans (by decide))
    obtain ⟨v,hv⟩ := pairGap hm hj
    exact (by decide : 104072^2 < 4*12876304691).not_ge ((Nat.le_add_right _ _).trans_eq hv.symm)
  · have hm : p*q = 16360984883 := Nat.add_right_cancel (hz.trans (by decide))
    have hj : p+q = 132237 := by
      rw [hm] at raw
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 3484680192 by decide)
      rw [show 3484680192*(1+p+q) = 3484680192+3484680192*(p+q) by ring] at raw
      exact Nat.add_left_cancel (raw.symm.trans (by decide))
    obtain ⟨v,hv⟩ := pairGap hm hj
    exact (by decide : 132237^2 < 4*16360984883).not_ge ((Nat.le_add_right _ _).trans_eq hv.symm)

private lemma pair431 {p q : ℕ} (top : 53512207905*p*q < 10^21)
    (eq : 107017666560*(1+p)*(1+q) = 2*(53512207905*p*q)+30) : False := by
  have raw : 224975*(p*q)+1 = 3567255552*(1+p+q) := by
    rw [show 107017666560*(1+p)*(1+q) = 107017666560*(1+p+q+p*q) by ring,
        show 2*(53512207905*p*q) = 107024415810*(p*q) by ring] at eq
    nlinarith only [eq]
  clear eq
  have modEq : 3567255552 ∣ p*q+1107351599 := by
    have rel : 1107351599*(224975*(p*q)+1) = 3567255552*(69837*(p*q)) + (p*q+1107351599) := by ring
    rw [raw] at rel
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
      (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  rw [mul_assoc] at top
  obtain ⟨z,hz⟩ := modEq
  obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 1107351599) hz top 5 (by decide)
  interval_cases z
  · have hm : p*q = 2459903953 := Nat.add_right_cancel (hz.trans (by decide))
    have hj : p+q = 155137 := by
      rw [hm] at raw
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 3567255552 by decide)
      rw [show 3567255552*(1+p+q) = 3567255552+3567255552*(p+q) by ring] at raw
      exact Nat.add_left_cancel (raw.symm.trans (by decide))
    obtain ⟨v,hv⟩ := pairGap hm hj
    exact noSquare hv.symm 119280 (by decide) (by decide)
  · have hm : p*q = 6027159505 := Nat.add_right_cancel (hz.trans (by decide))
    have hj : p+q = 380112 := by
      rw [hm] at raw
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 3567255552 by decide)
      rw [show 3567255552*(1+p+q) = 3567255552+3567255552*(p+q) by ring] at raw
      exact Nat.add_left_cancel (raw.symm.trans (by decide))
    obtain ⟨v,hv⟩ := pairGap hm hj
    exact noSquare hv.symm 346953 (by decide) (by decide)
  · have hm : p*q = 9594415057 := Nat.add_right_cancel (hz.trans (by decide))
    have hj : p+q = 605087 := by
      rw [hm] at raw
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 3567255552 by decide)
      rw [show 3567255552*(1+p+q) = 3567255552+3567255552*(p+q) by ring] at raw
      exact Nat.add_left_cancel (raw.symm.trans (by decide))
    obtain ⟨v,hv⟩ := pairGap hm hj
    exact noSquare hv.symm 572496 (by decide) (by decide)
  · have hm : p*q = 13161670609 := Nat.add_right_cancel (hz.trans (by decide))
    have hj : p+q = 830062 := by
      rw [hm] at raw
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 3567255552 by decide)
      rw [show 3567255552*(1+p+q) = 3567255552+3567255552*(p+q) by ring] at raw
      exact Nat.add_left_cancel (raw.symm.trans (by decide))
    obtain ⟨v,hv⟩ := pairGap hm hj
    exact noSquare hv.symm 797719 (by decide) (by decide)
  · have hm : p*q = 16728926161 := Nat.add_right_cancel (hz.trans (by decide))
    have hj : p+q = 1055037 := by
      rw [hm] at raw
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 3567255552 by decide)
      rw [show 3567255552*(1+p+q) = 3567255552+3567255552*(p+q) by ring] at raw
      exact Nat.add_left_cancel (raw.symm.trans (by decide))
    obtain ⟨v,hv⟩ := pairGap hm hj
    exact noSquare hv.symm 1022833 (by decide) (by decide)


set_option maxHeartbeats 2400000 in
private lemma box421 (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 423 ≤ p) (hq : p+2 ≤ q)
    (e4 e5 e6 e7 b c : ℕ) (he4 : 0 < e4) (he5 : 0 < e5) (he6 : 0 < e6) (he7 : 0 < e7) (he8 : 0 < b) (he9 : 0 < c) :
    let n := 3 * 5 * 13 * 19 * 23^e4 * 31^e5 * 47^e6 * 421^e7 * p^b * q^c
    n < 10^21 → n.Weird → (∀ k ∈ n.properDivisors, k.Deficient) → False := by
  intro n top hw hd
  have hn : 0 < n := hw.1.pos
  have cp : Nat.Coprime 52270625355 p := (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((Nat.coprime_primes (by norm_num : Nat.Prime 3) P).mpr (by omega)) ((Nat.coprime_primes (by norm_num : Nat.Prime 5) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 13) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 19) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 23) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 31) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 47) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 421) P).mpr (by omega)))
  have cq : Nat.Coprime (52270625355*p) q :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((Nat.coprime_primes (by norm_num : Nat.Prime 3) Q).mpr (by omega)) ((Nat.coprime_primes (by norm_num : Nat.Prime 5) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 13) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 19) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 23) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 31) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 47) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 421) Q).mpr (by omega))).mul_left ((Nat.coprime_primes P Q).mpr (by omega))
  have sg : sig 52270625355 = 104540405760 := by
    have ht : Nat.Prime 421 := by norm_num
    change sig (2641665*47*421) = _
    rw [sig_mul (by decide : Nat.Coprime (2641665*47) 421),
        sig_mul (by decide : Nat.Coprime 2641665 47),sigK,sig_prime (by norm_num : Nat.Prime 47),sig_prime ht]
  have div : 52270625355*p*q ∣ n := by
    change 3 * 5 * 13 * 19 * 23 * 31 * 47 * 421 * p * q ∣ 3 * 5 * 13 * 19 * 23^e4 * 31^e5 * 47^e6 * 421^e7 * p^b * q^c
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_refl 19)) (dvd_pow_self 23 he4.ne')) (dvd_pow_self 31 he5.ne')) (dvd_pow_self 47 he6.ne')) (dvd_pow_self 421 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
  have weak := sig_def hn Q.one_lt div hd
  rw [sig_mul cp,sg,sig_prime P] at weak
  have minP : 123724 ≤ p := by nlinarith only [weak]
  have minQ : 123724 ≤ q := by omega
  have lim := Nat.le_of_dvd hn div
  have up : p ≤ 138315 := by
    by_contra! h
    have h' : 138316 ≤ q := by omega
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 52270625355 h) h'
    exact (by decide : (10:ℕ)^21 ≤ 52270625355*138316*138316).not_gt (lt_of_le_of_lt (this.trans lim) top)
  have uq : q ≤ 154628 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 52270625355 minP) h
    exact (by decide : (10:ℕ)^21 ≤ 52270625355*123724*154629).not_gt (lt_of_le_of_lt (this.trans lim) top)
  have e4eq : e4 = 1 := by
    by_contra! h
    have more : 2 ≤ e4 := by omega
    have ex : 52270625355*p*q*23 ∣ n := by
      rw [show 52270625355*p*q*23 = 3 * 5 * 13 * 19 * 23^2 * 31 * 47 * 421 * p * q by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_refl 19)) (pow_dvd_pow 23 more)) (dvd_pow_self 31 he5.ne')) (dvd_pow_self 47 he6.ne')) (dvd_pow_self 421 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
    have h1 := Nat.le_of_dvd hn ex
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 52270625355 minP) minQ) (le_refl 23)
    exact (by decide : (10:ℕ)^21 ≤ 52270625355*123724*123724*23).not_gt (lt_of_le_of_lt (h2.trans h1) top)
  have e5eq : e5 = 1 := by
    by_contra! h
    have more : 2 ≤ e5 := by omega
    have ex : 52270625355*p*q*31 ∣ n := by
      rw [show 52270625355*p*q*31 = 3 * 5 * 13 * 19 * 23 * 31^2 * 47 * 421 * p * q by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_refl 19)) (dvd_pow_self 23 he4.ne')) (pow_dvd_pow 31 more)) (dvd_pow_self 47 he6.ne')) (dvd_pow_self 421 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
    have h1 := Nat.le_of_dvd hn ex
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 52270625355 minP) minQ) (le_refl 31)
    exact (by decide : (10:ℕ)^21 ≤ 52270625355*123724*123724*31).not_gt (lt_of_le_of_lt (h2.trans h1) top)
  have e6eq : e6 = 1 := by
    by_contra! h
    have more : 2 ≤ e6 := by omega
    have ex : 52270625355*p*q*47 ∣ n := by
      rw [show 52270625355*p*q*47 = 3 * 5 * 13 * 19 * 23 * 31 * 47^2 * 421 * p * q by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_refl 19)) (dvd_pow_self 23 he4.ne')) (dvd_pow_self 31 he5.ne')) (pow_dvd_pow 47 more)) (dvd_pow_self 421 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
    have h1 := Nat.le_of_dvd hn ex
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 52270625355 minP) minQ) (le_refl 47)
    exact (by decide : (10:ℕ)^21 ≤ 52270625355*123724*123724*47).not_gt (lt_of_le_of_lt (h2.trans h1) top)
  have e7eq : e7 = 1 := by
    by_contra! h
    have more : 2 ≤ e7 := by omega
    have ex : 52270625355*p*q*421 ∣ n := by
      rw [show 52270625355*p*q*421 = 3 * 5 * 13 * 19 * 23 * 31 * 47 * 421^2 * p * q by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_refl 19)) (dvd_pow_self 23 he4.ne')) (dvd_pow_self 31 he5.ne')) (dvd_pow_self 47 he6.ne')) (pow_dvd_pow 421 more)) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
    have h1 := Nat.le_of_dvd hn ex
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 52270625355 minP) minQ) (le_refl 421)
    exact (by decide : (10:ℕ)^21 ≤ 52270625355*123724*123724*421).not_gt (lt_of_le_of_lt (h2.trans h1) top)
  have e8eq : b = 1 := by
    by_contra! h
    have more : 2 ≤ b := by omega
    have ex : 52270625355*p*q*p ∣ n := by
      rw [show 52270625355*p*q*p = 3 * 5 * 13 * 19 * 23 * 31 * 47 * 421 * p^2 * q by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_refl 19)) (dvd_pow_self 23 he4.ne')) (dvd_pow_self 31 he5.ne')) (dvd_pow_self 47 he6.ne')) (dvd_pow_self 421 he7.ne')) (pow_dvd_pow p more)) (dvd_pow_self q he9.ne'))
    have h1 := Nat.le_of_dvd hn ex
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 52270625355 minP) minQ) minP
    exact (by decide : (10:ℕ)^21 ≤ 52270625355*123724*123724*123724).not_gt (lt_of_le_of_lt (h2.trans h1) top)
  have e9eq : c = 1 := by
    by_contra! h
    have more : 2 ≤ c := by omega
    have ex : 52270625355*p*q*q ∣ n := by
      rw [show 52270625355*p*q*q = 3 * 5 * 13 * 19 * 23 * 31 * 47 * 421 * p * q^2 by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_refl 19)) (dvd_pow_self 23 he4.ne')) (dvd_pow_self 31 he5.ne')) (dvd_pow_self 47 he6.ne')) (dvd_pow_self 421 he7.ne')) (dvd_pow_self p he8.ne')) (pow_dvd_pow q more))
    have h1 := Nat.le_of_dvd hn ex
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 52270625355 minP) minQ) minQ
    exact (by decide : (10:ℕ)^21 ≤ 52270625355*123724*123724*123724).not_gt (lt_of_le_of_lt (h2.trans h1) top)
  have en : n = 52270625355*p*q := by
    unfold n
    rw [e4eq,e5eq,e6eq,e7eq,e8eq,e9eq]
    ring
  rw [en] at top hw
  clear weak lim div hd hn
  have sa := extend seed (by norm_num : Nat.Prime 47) (by decide) (by decide) (by decide) (by decide) sigK
  have st := extend sa.1 (by norm_num : Nat.Prime 421) (by decide) (by decide) sa.2.1 (by decide) sa.2.2
  have ST : covers 52270625355 52270625355 52269780405 31 := st.1
  have sp := extend ST P cp (by decide) (by decide) (by omega) sg
  have sq := extend sp.1 Q cq (by omega) sp.2.1 (by omega) sp.2.2
  have eq : sig (52270625355*p*q) = 104540405760*(1+p)*(1+q) := by
    rw [sig_mul cq,sig_mul cp,sg,sig_prime P,sig_prime Q]
  refine finish hw sq.2.2 sq.1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) ?_ ?_ ?_ ?_
  · have := Nat.mul_le_mul (Nat.mul_le_mul_left 52270625355 minP) minQ; omega
  · exact ((show Odd 52270625355 by decide).mul (P.odd_of_ne_two (by omega))).mul (Q.odd_of_ne_two (by omega))
  · rw [eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  · rw [eq]; exact pair421 top


set_option maxHeartbeats 2400000 in
private lemma box431 (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 433 ≤ p) (hq : p+2 ≤ q)
    (e4 e5 e6 e7 b c : ℕ) (he4 : 0 < e4) (he5 : 0 < e5) (he6 : 0 < e6) (he7 : 0 < e7) (he8 : 0 < b) (he9 : 0 < c) :
    let n := 3 * 5 * 13 * 19 * 23^e4 * 31^e5 * 47^e6 * 431^e7 * p^b * q^c
    n < 10^21 → n.Weird → (∀ k ∈ n.properDivisors, k.Deficient) → False := by
  intro n top hw hd
  have hn : 0 < n := hw.1.pos
  have cp : Nat.Coprime 53512207905 p := (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((Nat.coprime_primes (by norm_num : Nat.Prime 3) P).mpr (by omega)) ((Nat.coprime_primes (by norm_num : Nat.Prime 5) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 13) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 19) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 23) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 31) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 47) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 431) P).mpr (by omega)))
  have cq : Nat.Coprime (53512207905*p) q :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((Nat.coprime_primes (by norm_num : Nat.Prime 3) Q).mpr (by omega)) ((Nat.coprime_primes (by norm_num : Nat.Prime 5) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 13) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 19) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 23) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 31) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 47) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 431) Q).mpr (by omega))).mul_left ((Nat.coprime_primes P Q).mpr (by omega))
  have sg : sig 53512207905 = 107017666560 := by
    have ht : Nat.Prime 431 := by norm_num
    change sig (2641665*47*431) = _
    rw [sig_mul (by decide : Nat.Coprime (2641665*47) 431),
        sig_mul (by decide : Nat.Coprime 2641665 47),sigK,sig_prime (by norm_num : Nat.Prime 47),sig_prime ht]
  have div : 53512207905*p*q ∣ n := by
    change 3 * 5 * 13 * 19 * 23 * 31 * 47 * 431 * p * q ∣ 3 * 5 * 13 * 19 * 23^e4 * 31^e5 * 47^e6 * 431^e7 * p^b * q^c
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_refl 19)) (dvd_pow_self 23 he4.ne')) (dvd_pow_self 31 he5.ne')) (dvd_pow_self 47 he6.ne')) (dvd_pow_self 431 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
  have weak := sig_def hn Q.one_lt div hd
  rw [sig_mul cp,sg,sig_prime P] at weak
  have minP : 15857 ≤ p := by nlinarith only [weak]
  have minQ : 15857 ≤ q := by omega
  have lim := Nat.le_of_dvd hn div
  have up : p ≤ 136701 := by
    by_contra! h
    have h' : 136702 ≤ q := by omega
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 53512207905 h) h'
    exact (by decide : (10:ℕ)^21 ≤ 53512207905*136702*136702).not_gt (lt_of_le_of_lt (this.trans lim) top)
  have uq : q ≤ 1178490 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 53512207905 minP) h
    exact (by decide : (10:ℕ)^21 ≤ 53512207905*15857*1178491).not_gt (lt_of_le_of_lt (this.trans lim) top)
  have e4eq : e4 = 1 := by
    by_contra! h
    have more : 2 ≤ e4 := by omega
    have ex : 53512207905*p*q*23 ∣ n := by
      rw [show 53512207905*p*q*23 = 3 * 5 * 13 * 19 * 23^2 * 31 * 47 * 431 * p * q by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_refl 19)) (pow_dvd_pow 23 more)) (dvd_pow_self 31 he5.ne')) (dvd_pow_self 47 he6.ne')) (dvd_pow_self 431 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
    have div' : (53512207905*23)*(p*q) ∣ n := by
      rw [show (53512207905*23)*(p*q) = 53512207905*p*q*23 by ring]
      exact ex
    have h1 := sig_def hn (lt_of_lt_of_le P.one_lt (Nat.le_mul_of_pos_right p Q.pos)) div' hd
    have sc : sig (53512207905*23) = 4459069440*(1+23+23^2) := by
      have ss : sig 2326617735 = 4459069440 := by
        change sig (2326617735*23) = _ at sg
        rw [sig_mul (by decide : Nat.Coprime 2326617735 23)] at sg
        have su : sig 23 = 1+23 := sig_prime (by norm_num)
        conv_lhs at sg => rhs; rw [su]
        exact Nat.eq_of_mul_eq_mul_right (show 0 < 1+23 by decide) sg
      rw [show 53512207905*23 = 2326617735*23^2 by decide]
      rw [sig_mul (by decide : Nat.Coprime 2326617735 (23^2)),ss]
      unfold sig
      rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 23)]
      decide
    rw [sc] at h1
    exact (by decide : ¬ 4459069440*(1+23+23^2) < 2*(53512207905*23)) h1
  have e5eq : e5 = 1 := by
    by_contra! h
    have more : 2 ≤ e5 := by omega
    have ex : 53512207905*p*q*31 ∣ n := by
      rw [show 53512207905*p*q*31 = 3 * 5 * 13 * 19 * 23 * 31^2 * 47 * 431 * p * q by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_refl 19)) (dvd_pow_self 23 he4.ne')) (pow_dvd_pow 31 more)) (dvd_pow_self 47 he6.ne')) (dvd_pow_self 431 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
    have div' : (53512207905*31)*(p*q) ∣ n := by
      rw [show (53512207905*31)*(p*q) = 53512207905*p*q*31 by ring]
      exact ex
    have h1 := sig_def hn (lt_of_lt_of_le P.one_lt (Nat.le_mul_of_pos_right p Q.pos)) div' hd
    have sc : sig (53512207905*31) = 3344302080*(1+31+31^2) := by
      have ss : sig 1726200255 = 3344302080 := by
        change sig (1726200255*31) = _ at sg
        rw [sig_mul (by decide : Nat.Coprime 1726200255 31)] at sg
        have su : sig 31 = 1+31 := sig_prime (by norm_num)
        conv_lhs at sg => rhs; rw [su]
        exact Nat.eq_of_mul_eq_mul_right (show 0 < 1+31 by decide) sg
      rw [show 53512207905*31 = 1726200255*31^2 by decide]
      rw [sig_mul (by decide : Nat.Coprime 1726200255 (31^2)),ss]
      unfold sig
      rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 31)]
      decide
    rw [sc] at h1
    exact (by decide : ¬ 3344302080*(1+31+31^2) < 2*(53512207905*31)) h1
  have e6eq : e6 = 1 := by
    by_contra! h
    have more : 2 ≤ e6 := by omega
    have ex : 53512207905*p*q*47 ∣ n := by
      rw [show 53512207905*p*q*47 = 3 * 5 * 13 * 19 * 23 * 31 * 47^2 * 431 * p * q by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_refl 19)) (dvd_pow_self 23 he4.ne')) (dvd_pow_self 31 he5.ne')) (pow_dvd_pow 47 more)) (dvd_pow_self 431 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
    have div' : (53512207905*47)*(p*q) ∣ n := by
      rw [show (53512207905*47)*(p*q) = 53512207905*p*q*47 by ring]
      exact ex
    have h1 := sig_def hn (lt_of_lt_of_le P.one_lt (Nat.le_mul_of_pos_right p Q.pos)) div' hd
    have sc : sig (53512207905*47) = 2229534720*(1+47+47^2) := by
      have ss : sig 1138557615 = 2229534720 := by
        change sig (1138557615*47) = _ at sg
        rw [sig_mul (by decide : Nat.Coprime 1138557615 47)] at sg
        have su : sig 47 = 1+47 := sig_prime (by norm_num)
        conv_lhs at sg => rhs; rw [su]
        exact Nat.eq_of_mul_eq_mul_right (show 0 < 1+47 by decide) sg
      rw [show 53512207905*47 = 1138557615*47^2 by decide]
      rw [sig_mul (by decide : Nat.Coprime 1138557615 (47^2)),ss]
      unfold sig
      rw [Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 47)]
      decide
    rw [sc] at h1
    exact (by decide : ¬ 2229534720*(1+47+47^2) < 2*(53512207905*47)) h1
  have e7eq : e7 = 1 := by
    by_contra! h
    have more : 2 ≤ e7 := by omega
    have ex : 53512207905*p*q*431 ∣ n := by
      rw [show 53512207905*p*q*431 = 3 * 5 * 13 * 19 * 23 * 31 * 47 * 431^2 * p * q by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_refl 19)) (dvd_pow_self 23 he4.ne')) (dvd_pow_self 31 he5.ne')) (dvd_pow_self 47 he6.ne')) (pow_dvd_pow 431 more)) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
    have h1 := Nat.le_of_dvd hn ex
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 53512207905 minP) minQ) (le_refl 431)
    exact (by decide : (10:ℕ)^21 ≤ 53512207905*15857*15857*431).not_gt (lt_of_le_of_lt (h2.trans h1) top)
  have e8eq : b = 1 := by
    by_contra! h
    have more : 2 ≤ b := by omega
    have ex : 53512207905*p*q*p ∣ n := by
      rw [show 53512207905*p*q*p = 3 * 5 * 13 * 19 * 23 * 31 * 47 * 431 * p^2 * q by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_refl 19)) (dvd_pow_self 23 he4.ne')) (dvd_pow_self 31 he5.ne')) (dvd_pow_self 47 he6.ne')) (dvd_pow_self 431 he7.ne')) (pow_dvd_pow p more)) (dvd_pow_self q he9.ne'))
    have h1 := Nat.le_of_dvd hn ex
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 53512207905 minP) minQ) minP
    exact (by decide : (10:ℕ)^21 ≤ 53512207905*15857*15857*15857).not_gt (lt_of_le_of_lt (h2.trans h1) top)
  have e9eq : c = 1 := by
    by_contra! h
    have more : 2 ≤ c := by omega
    have ex : 53512207905*p*q*q ∣ n := by
      rw [show 53512207905*p*q*q = 3 * 5 * 13 * 19 * 23 * 31 * 47 * 431 * p * q^2 by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_refl 19)) (dvd_pow_self 23 he4.ne')) (dvd_pow_self 31 he5.ne')) (dvd_pow_self 47 he6.ne')) (dvd_pow_self 431 he7.ne')) (dvd_pow_self p he8.ne')) (pow_dvd_pow q more))
    have h1 := Nat.le_of_dvd hn ex
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 53512207905 minP) minQ) minQ
    exact (by decide : (10:ℕ)^21 ≤ 53512207905*15857*15857*15857).not_gt (lt_of_le_of_lt (h2.trans h1) top)
  have en : n = 53512207905*p*q := by
    unfold n
    rw [e4eq,e5eq,e6eq,e7eq,e8eq,e9eq]
    ring
  rw [en] at top hw
  clear weak lim div hd hn
  have sa := extend seed (by norm_num : Nat.Prime 47) (by decide) (by decide) (by decide) (by decide) sigK
  have st := extend sa.1 (by norm_num : Nat.Prime 431) (by decide) (by decide) sa.2.1 (by decide) sa.2.2
  have ST : covers 53512207905 53512207905 53505458655 31 := st.1
  have sp := extend ST P cp (by decide) (by decide) (by omega) sg
  have sq := extend sp.1 Q cq (by omega) sp.2.1 (by omega) sp.2.2
  have eq : sig (53512207905*p*q) = 107017666560*(1+p)*(1+q) := by
    rw [sig_mul cq,sig_mul cp,sg,sig_prime P,sig_prime Q]
  refine finish hw sq.2.2 sq.1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) ?_ ?_ ?_ ?_
  · have := Nat.mul_le_mul (Nat.mul_le_mul_left 53512207905 minP) minQ; omega
  · exact ((show Odd 53512207905 by decide).mul (P.odd_of_ne_two (by omega))).mul (Q.odd_of_ne_two (by omega))
  · rw [eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  · rw [eq]; exact pair431 top

set_option maxHeartbeats 1500000 in
private lemma case421 :
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, false), (31, 1, false), (47, 1, false), (421, 1, false)] 423 2 (10 ^ 21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4,e4⟩, _, ⟨_, rfl, he4, g4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain ⟨⟨p5,e5⟩, _, ⟨_, rfl, he5, g5⟩, hs6, rfl⟩ := List.forall₂_cons_left_iff.mp hs5
  obtain ⟨⟨p6,e6⟩, _, ⟨_, rfl, he6, g6⟩, hs7, rfl⟩ := List.forall₂_cons_left_iff.mp hs6
  obtain ⟨⟨p7,e7⟩, _, ⟨_, rfl, he7, g7⟩, hs8, rfl⟩ := List.forall₂_cons_left_iff.mp hs7
  obtain rfl := List.forall₂_nil_left_iff.mp hs8
  obtain ⟨⟨p,b⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,c⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain rfl := List.length_eq_zero_iff.mp hl2
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,_,hb,hq,_,Q,_,hc,_⟩
  have eq0 : 1 = e0 := g0 rfl
  subst e0
  have eq1 : 1 = e1 := g1 rfl
  subst e1
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  have eq3 : 1 = e3 := g3 rfl
  subst e3
  intro n top hw hd
  have en : n = 3 * 5 * 13 * 19 * 23^e4 * 31^e5 * 47^e6 * 421^e7 * p^b * q^c := by simp [n]; ring
  rw [en] at top hw hd
  exact box421 p q P Q hp hq e4 e5 e6 e7 b c he4 he5 he6 he7 hb hc top hw hd

set_option maxHeartbeats 1500000 in
private lemma case431 :
  let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
    ∀ xs ys : List (ℕ × ℕ),
      List.Forall₂ (fun s x =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
      (ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) next) ∧ ys.length = remaining →
      ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
      let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
      n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
  closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, false), (31, 1, false), (47, 1, false), (431, 1, false)] 433 2 (10 ^ 21) := by
  intro closes xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨p0,e0⟩, _, ⟨_, rfl, he0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨p1,e1⟩, _, ⟨_, rfl, he1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p2,e2⟩, _, ⟨_, rfl, he2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p3,e3⟩, _, ⟨_, rfl, he3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p4,e4⟩, _, ⟨_, rfl, he4, g4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain ⟨⟨p5,e5⟩, _, ⟨_, rfl, he5, g5⟩, hs6, rfl⟩ := List.forall₂_cons_left_iff.mp hs5
  obtain ⟨⟨p6,e6⟩, _, ⟨_, rfl, he6, g6⟩, hs7, rfl⟩ := List.forall₂_cons_left_iff.mp hs6
  obtain ⟨⟨p7,e7⟩, _, ⟨_, rfl, he7, g7⟩, hs8, rfl⟩ := List.forall₂_cons_left_iff.mp hs7
  obtain rfl := List.forall₂_nil_left_iff.mp hs8
  obtain ⟨⟨p,b⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q,c⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain rfl := List.length_eq_zero_iff.mp hl2
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp,_,P,_,hb,hq,_,Q,_,hc,_⟩
  have eq0 : 1 = e0 := g0 rfl
  subst e0
  have eq1 : 1 = e1 := g1 rfl
  subst e1
  have eq2 : 1 = e2 := g2 rfl
  subst e2
  have eq3 : 1 = e3 := g3 rfl
  subst e3
  intro n top hw hd
  have en : n = 3 * 5 * 13 * 19 * 23^e4 * 31^e5 * 47^e6 * 431^e7 * p^b * q^c := by simp [n]; ring
  rw [en] at top hw hd
  exact box431 p q P Q hp hq e4 e5 e6 e7 b c he4 he5 he6 he7 hb hc top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1.H2 := ⟨case421,case431⟩
