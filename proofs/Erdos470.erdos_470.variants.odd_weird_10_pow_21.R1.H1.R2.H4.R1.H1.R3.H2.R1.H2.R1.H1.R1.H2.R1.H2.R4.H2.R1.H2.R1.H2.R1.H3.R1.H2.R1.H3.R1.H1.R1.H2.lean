import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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

private lemma pair2473 {p q : ℕ} (top : 280912014435*p*q < 10^21)
    (eq : 561801461760*(1+p)*(1+q) = 2*(280912014435*p*q)+30) : False := by
  have raw : 752237*(p*q)+1 = 18726715392*(1+p+q) := by
    rw [show 561801461760*(1+p)*(1+q) = 561801461760*(1+p+q+p*q) by ring,
        show 2*(280912014435*p*q) = 561824028870*(p*q) by ring] at eq
    nlinarith only [eq]
  clear eq
  have modEq : 18726715392 ∣ p*q+17199898469 := by
    have rel : 17199898469*(752237*(p*q)+1) = 18726715392*(690906*(p*q)) + (p*q+17199898469) := by ring
    rw [raw] at rel
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp
      (rel ▸ dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  rw [mul_assoc] at top
  obtain ⟨z,hz⟩ := modEq
  obtain ⟨lo,hi⟩ := rangeBound (by decide : 0 < 17199898469) hz top 1 (by decide)
  interval_cases z
  · have hm : p*q = 1526816923 := Nat.add_right_cancel (hz.trans (by decide))
    have hj : p+q = 61330 := by
      rw [hm] at raw
      apply Nat.eq_of_mul_eq_mul_left (show 0 < 18726715392 by decide)
      rw [show 18726715392*(1+p+q) = 18726715392+18726715392*(p+q) by ring] at raw
      exact Nat.add_left_cancel (raw.symm.trans (by decide))
    obtain ⟨v,hv⟩ := pairGap hm hj
    exact (by decide : 61330^2 < 4*1526816923).not_ge ((Nat.le_add_right _ _).trans_eq hv.symm)


set_option maxHeartbeats 2400000 in
private lemma box2473 (p q : ℕ) (P : p.Prime) (Q : q.Prime)
    (hp : 2475 ≤ p) (hq : p+2 ≤ q)
    (e7 b c : ℕ) (he7 : 0 < e7) (he8 : 0 < b) (he9 : 0 < c) :
    let n := 3 * 5 * 13 * 19 * 23 * 31 * 43 * 2473^e7 * p^b * q^c
    n < 10^21 → n.Weird → (∀ k ∈ n.properDivisors, k.Deficient) → False := by
  intro n top hw hd
  have hn : 0 < n := hw.1.pos
  have cp : Nat.Coprime 280912014435 p := (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((Nat.coprime_primes (by norm_num : Nat.Prime 3) P).mpr (by omega)) ((Nat.coprime_primes (by norm_num : Nat.Prime 5) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 13) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 19) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 23) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 31) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 43) P).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 2473) P).mpr (by omega)))
  have cq : Nat.Coprime (280912014435*p) q :=
    (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left ((Nat.coprime_primes (by norm_num : Nat.Prime 3) Q).mpr (by omega)) ((Nat.coprime_primes (by norm_num : Nat.Prime 5) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 13) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 19) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 23) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 31) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 43) Q).mpr (by omega))) ((Nat.coprime_primes (by norm_num : Nat.Prime 2473) Q).mpr (by omega))).mul_left ((Nat.coprime_primes P Q).mpr (by omega))
  have sg : sig 280912014435 = 561801461760 := by
    have ht : Nat.Prime 2473 := by norm_num
    change sig (2641665*43*2473) = _
    rw [sig_mul (by decide : Nat.Coprime (2641665*43) 2473),
        sig_mul (by decide : Nat.Coprime 2641665 43),sigK,sig_prime (by norm_num : Nat.Prime 43),sig_prime ht]
  have div : 280912014435*p*q ∣ n := by
    change 3 * 5 * 13 * 19 * 23 * 31 * 43 * 2473 * p * q ∣ 3 * 5 * 13 * 19 * 23 * 31 * 43 * 2473^e7 * p^b * q^c
    exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_refl 19)) (dvd_refl 23)) (dvd_refl 31)) (dvd_refl 43)) (dvd_pow_self 2473 he7.ne')) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
  have weak := sig_def hn Q.one_lt div hd
  rw [sig_mul cp,sg,sig_prime P] at weak
  have minP : 24895 ≤ p := by nlinarith only [weak]
  have minQ : 24895 ≤ q := by omega
  have lim := Nat.le_of_dvd hn div
  have up : p ≤ 59664 := by
    by_contra! h
    have h' : 59665 ≤ q := by omega
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 280912014435 h) h'
    exact (by decide : (10:ℕ)^21 ≤ 280912014435*59665*59665).not_gt (lt_of_le_of_lt (this.trans lim) top)
  have uq : q ≤ 142993 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 280912014435 minP) h
    exact (by decide : (10:ℕ)^21 ≤ 280912014435*24895*142994).not_gt (lt_of_le_of_lt (this.trans lim) top)
  have e7eq : e7 = 1 := by
    by_contra! h
    have more : 2 ≤ e7 := by omega
    have ex : 280912014435*p*q*2473 ∣ n := by
      rw [show 280912014435*p*q*2473 = 3 * 5 * 13 * 19 * 23 * 31 * 43 * 2473^2 * p * q by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_refl 19)) (dvd_refl 23)) (dvd_refl 31)) (dvd_refl 43)) (pow_dvd_pow 2473 more)) (dvd_pow_self p he8.ne')) (dvd_pow_self q he9.ne'))
    have h1 := Nat.le_of_dvd hn ex
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 280912014435 minP) minQ) (le_refl 2473)
    exact (by decide : (10:ℕ)^21 ≤ 280912014435*24895*24895*2473).not_gt (lt_of_le_of_lt (h2.trans h1) top)
  have e8eq : b = 1 := by
    by_contra! h
    have more : 2 ≤ b := by omega
    have ex : 280912014435*p*q*p ∣ n := by
      rw [show 280912014435*p*q*p = 3 * 5 * 13 * 19 * 23 * 31 * 43 * 2473 * p^2 * q by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_refl 19)) (dvd_refl 23)) (dvd_refl 31)) (dvd_refl 43)) (dvd_pow_self 2473 he7.ne')) (pow_dvd_pow p more)) (dvd_pow_self q he9.ne'))
    have h1 := Nat.le_of_dvd hn ex
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 280912014435 minP) minQ) minP
    exact (by decide : (10:ℕ)^21 ≤ 280912014435*24895*24895*24895).not_gt (lt_of_le_of_lt (h2.trans h1) top)
  have e9eq : c = 1 := by
    by_contra! h
    have more : 2 ≤ c := by omega
    have ex : 280912014435*p*q*q ∣ n := by
      rw [show 280912014435*p*q*q = 3 * 5 * 13 * 19 * 23 * 31 * 43 * 2473 * p * q^2 by ring]
      exact (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul (dvd_refl 3) (dvd_refl 5)) (dvd_refl 13)) (dvd_refl 19)) (dvd_refl 23)) (dvd_refl 31)) (dvd_refl 43)) (dvd_pow_self 2473 he7.ne')) (dvd_pow_self p he8.ne')) (pow_dvd_pow q more))
    have h1 := Nat.le_of_dvd hn ex
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 280912014435 minP) minQ) minQ
    exact (by decide : (10:ℕ)^21 ≤ 280912014435*24895*24895*24895).not_gt (lt_of_le_of_lt (h2.trans h1) top)
  have en : n = 280912014435*p*q := by
    unfold n
    rw [e7eq,e8eq,e9eq]
    ring
  rw [en] at top hw
  clear weak lim div hd hn
  have sa := extend seed (by norm_num : Nat.Prime 43) (by decide) (by decide) (by decide) (by decide) sigK
  have st := extend sa.1 (by norm_num : Nat.Prime 2473) (by decide) (by decide) sa.2.1 (by decide) sa.2.2
  have ST : covers 280912014435 280912014435 280889447325 31 := st.1
  have sp := extend ST P cp (by decide) (by decide) (by omega) sg
  have sq := extend sp.1 Q cq (by omega) sp.2.1 (by omega) sp.2.2
  have eq : sig (280912014435*p*q) = 561801461760*(1+p)*(1+q) := by
    rw [sig_mul cq,sig_mul cp,sg,sig_prime P,sig_prime Q]
  refine finish hw sq.2.2 sq.1 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) ?_ ?_ ?_ ?_
  · have := Nat.mul_le_mul (Nat.mul_le_mul_left 280912014435 minP) minQ; omega
  · exact ((show Odd 280912014435 by decide).mul (P.odd_of_ne_two (by omega))).mul (Q.odd_of_ne_two (by omega))
  · rw [eq]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
  · rw [eq]; exact pair2473 top

set_option maxHeartbeats 1500000 in
private lemma case2473 :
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
  closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true), (23, 1, true), (31, 1, true), (43, 1, true), (2473, 1, false)] 2475 2 (10 ^ 21) := by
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
  have eq4 : 1 = e4 := g4 rfl
  subst e4
  have eq5 : 1 = e5 := g5 rfl
  subst e5
  have eq6 : 1 = e6 := g6 rfl
  subst e6
  intro n top hw hd
  have en : n = 3 * 5 * 13 * 19 * 23 * 31 * 43 * 2473^e7 * p^b * q^c := by simp [n]; ring
  rw [en] at top hw hd
  exact box2473 p q P Q hp hq e7 b c he7 hb hc top hw hd

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := case2473
