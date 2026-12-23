import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H3_R2_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1

/-
Erdős 470, odd weird numbers below 10^21, fixed prefix 3·5·7·11·1193·1361.
Original bound by Fang (arXiv:2207.12906). Formalization by Astra 6.3 Medium.
The interval and divisor-sum lemmas adapt the team's Astra1 subset-sum proof.
The first nineteen divisors bridge the gaps around 1193. The resulting interval
covers the abundance excess, except for small sums handled separately using the excess modulo twelve.
The size bound allows at most one repeated prime. In that case the deficiency
of the squarefree part bounds the excess by the divisor sum with that prime removed.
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

private lemma small : covers 1155 1155 1149 3 := by
  have h5 : covers 1155 15 27 3 := by
    intro t ht
    rcases ht with rfl|⟨h,h2⟩
    · exact ⟨{1,3,5,7,11},by decide,by decide⟩
    have : t ≤ 24 := by omega
    interval_cases t
    · exact ⟨{3},by decide,by decide⟩
    · exact ⟨{1,3},by decide,by decide⟩
    · exact ⟨{5},by decide,by decide⟩
    · exact ⟨{1,5},by decide,by decide⟩
    · exact ⟨{7},by decide,by decide⟩
    · exact ⟨{1,7},by decide,by decide⟩
    · exact ⟨{1,3,5},by decide,by decide⟩
    · exact ⟨{3,7},by decide,by decide⟩
    · exact ⟨{11},by decide,by decide⟩
    · exact ⟨{1,11},by decide,by decide⟩
    · exact ⟨{1,5,7},by decide,by decide⟩
    · exact ⟨{3,11},by decide,by decide⟩
    · exact ⟨{1,3,11},by decide,by decide⟩
    · exact ⟨{5,11},by decide,by decide⟩
    · exact ⟨{1,5,11},by decide,by decide⟩
    · exact ⟨{7,11},by decide,by decide⟩
    · exact ⟨{1,7,11},by decide,by decide⟩
    · exact ⟨{1,3,5,11},by decide,by decide⟩
    · exact ⟨{3,7,11},by decide,by decide⟩
    · exact ⟨{1,3,7,11},by decide,by decide⟩
    · exact ⟨{5,7,11},by decide,by decide⟩
    · exact ⟨{1,5,7,11},by decide,by decide⟩
  have h6 : covers 1155 21 42 3 := addCoin h5 (a := 15) (by decide) (by decide) (by decide) (by decide)
  have h7 : covers 1155 33 63 3 := addCoin h6 (a := 21) (by decide) (by decide) (by decide) (by decide)
  have h8 : covers 1155 35 96 3 := addCoin h7 (a := 33) (by decide) (by decide) (by decide) (by decide)
  have h9 : covers 1155 55 131 3 := addCoin h8 (a := 35) (by decide) (by decide) (by decide) (by decide)
  have h10 : covers 1155 77 186 3 := addCoin h9 (a := 55) (by decide) (by decide) (by decide) (by decide)
  have h11 : covers 1155 105 263 3 := addCoin h10 (a := 77) (by decide) (by decide) (by decide) (by decide)
  have h12 : covers 1155 165 368 3 := addCoin h11 (a := 105) (by decide) (by decide) (by decide) (by decide)
  have h13 : covers 1155 231 533 3 := addCoin h12 (a := 165) (by decide) (by decide) (by decide) (by decide)
  have h14 : covers 1155 385 764 3 := addCoin h13 (a := 231) (by decide) (by decide) (by decide) (by decide)
  have h15 : covers 1155 1155 1149 3 := addCoin h14 (a := 385) (by decide) (by decide) (by decide) (by decide)
  exact h15
private lemma seed : covers 1875342315 1875342315 1871486997 1158 := by
  have patch (u : Finset ℕ) (hu : ∀ i ∈ u, 1155 ≤ i ∧ i ∣ 1875342315 ∧ i < 4083) (t : ℕ)
      (ht : t = (∑ i ∈ u, i)+1149 ∨ ((∑ i ∈ u, i)+3 ≤ t ∧ t ≤ (∑ i ∈ u, i)+1146)) :
      reaches 1875342315 4083 t := by
    obtain ⟨s,hs,he⟩ := small (t-∑ i ∈ u, i) (by omega)
    have hd := disjoint_left.mpr (show ∀ ⦃x⦄, x ∈ s → x ∈ u → False from
      fun x h k => (hs x h).2.not_ge (hu x k).1)
    refine ⟨s ∪ u,?_,?_⟩
    · intro i h
      rcases mem_union.mp h with h|h
      · exact ⟨dvd_trans (hs i h).1 (by decide : 1155 ∣ 1875342315), (hs i h).2.trans (by decide)⟩
      · exact (hu i h).2
    · rw [sum_union hd, he]; omega
  have h19 : covers 1875342315 4083 8437 1158 := by
    intro t ht
    by_cases e1155 : t ≤ 2301
    · apply patch {1155} (by decide)
      rw [show (∑ i ∈ ({1155} : Finset ℕ), i) = 1155 by decide]; omega
    by_cases e1361 : t ≤ 2507
    · apply patch {1361} (by decide)
      rw [show (∑ i ∈ ({1361} : Finset ℕ), i) = 1361 by decide]; omega
    by_cases e2348 : t ≤ 3494
    · apply patch {1155,1193} (by decide)
      rw [show (∑ i ∈ ({1155,1193} : Finset ℕ), i) = 2348 by decide]; omega
    by_cases e2554 : t ≤ 3700
    · apply patch {1193,1361} (by decide)
      rw [show (∑ i ∈ ({1193,1361} : Finset ℕ), i) = 2554 by decide]; omega
    by_cases e3579 : t ≤ 4725
    · apply patch {3579} (by decide)
      rw [show (∑ i ∈ ({3579} : Finset ℕ), i) = 3579 by decide]; omega
    by_cases e3709 : t ≤ 4855
    · apply patch {1155,1193,1361} (by decide)
      rw [show (∑ i ∈ ({1155,1193,1361} : Finset ℕ), i) = 3709 by decide]; omega
    by_cases e4772 : t ≤ 5918
    · apply patch {1193,3579} (by decide)
      rw [show (∑ i ∈ ({1193,3579} : Finset ℕ), i) = 4772 by decide]; omega
    by_cases e4940 : t ≤ 6086
    · apply patch {1361,3579} (by decide)
      rw [show (∑ i ∈ ({1361,3579} : Finset ℕ), i) = 4940 by decide]; omega
    by_cases e5927 : t ≤ 7073
    · apply patch {1155,1193,3579} (by decide)
      rw [show (∑ i ∈ ({1155,1193,3579} : Finset ℕ), i) = 5927 by decide]; omega
    by_cases e6133 : t ≤ 7279
    · apply patch {1193,1361,3579} (by decide)
      rw [show (∑ i ∈ ({1193,1361,3579} : Finset ℕ), i) = 6133 by decide]; omega
    apply patch {1155,1193,1361,3579} (by decide)
    rw [show (∑ i ∈ ({1155,1193,1361,3579} : Finset ℕ), i) = 7288 by decide]; omega
  have h20 : covers 1875342315 5965 12520 1158 := addCoin h19 (a := 4083) (by decide) (by decide) (by decide) (by decide)
  have h21 : covers 1875342315 6805 18485 1158 := addCoin h20 (a := 5965) (by decide) (by decide) (by decide) (by decide)
  have h22 : covers 1875342315 8351 25290 1158 := addCoin h21 (a := 6805) (by decide) (by decide) (by decide) (by decide)
  have h23 : covers 1875342315 9527 33641 1158 := addCoin h22 (a := 8351) (by decide) (by decide) (by decide) (by decide)
  have h24 : covers 1875342315 13123 43168 1158 := addCoin h23 (a := 9527) (by decide) (by decide) (by decide) (by decide)
  have h25 : covers 1875342315 14971 56291 1158 := addCoin h24 (a := 13123) (by decide) (by decide) (by decide) (by decide)
  have h26 : covers 1875342315 17895 71262 1158 := addCoin h25 (a := 14971) (by decide) (by decide) (by decide) (by decide)
  have h27 : covers 1875342315 20415 89157 1158 := addCoin h26 (a := 17895) (by decide) (by decide) (by decide) (by decide)
  have h28 : covers 1875342315 25053 109572 1158 := addCoin h27 (a := 20415) (by decide) (by decide) (by decide) (by decide)
  have h29 : covers 1875342315 28581 134625 1158 := addCoin h28 (a := 25053) (by decide) (by decide) (by decide) (by decide)
  have h30 : covers 1875342315 39369 163206 1158 := addCoin h29 (a := 28581) (by decide) (by decide) (by decide) (by decide)
  have h31 : covers 1875342315 41755 202575 1158 := addCoin h30 (a := 39369) (by decide) (by decide) (by decide) (by decide)
  have h32 : covers 1875342315 44913 244330 1158 := addCoin h31 (a := 41755) (by decide) (by decide) (by decide) (by decide)
  have h33 : covers 1875342315 47635 289243 1158 := addCoin h32 (a := 44913) (by decide) (by decide) (by decide) (by decide)
  have h34 : covers 1875342315 65615 336878 1158 := addCoin h33 (a := 47635) (by decide) (by decide) (by decide) (by decide)
  have h35 : covers 1875342315 74855 402493 1158 := addCoin h34 (a := 65615) (by decide) (by decide) (by decide) (by decide)
  have h36 : covers 1875342315 91861 477348 1158 := addCoin h35 (a := 74855) (by decide) (by decide) (by decide) (by decide)
  have h37 : covers 1875342315 104797 569209 1158 := addCoin h36 (a := 91861) (by decide) (by decide) (by decide) (by decide)
  have h38 : covers 1875342315 125265 674006 1158 := addCoin h37 (a := 104797) (by decide) (by decide) (by decide) (by decide)
  have h39 : covers 1875342315 142905 799271 1158 := addCoin h38 (a := 125265) (by decide) (by decide) (by decide) (by decide)
  have h40 : covers 1875342315 196845 942176 1158 := addCoin h39 (a := 142905) (by decide) (by decide) (by decide) (by decide)
  have h41 : covers 1875342315 224565 1139021 1158 := addCoin h40 (a := 196845) (by decide) (by decide) (by decide) (by decide)
  have h42 : covers 1875342315 275583 1363586 1158 := addCoin h41 (a := 224565) (by decide) (by decide) (by decide) (by decide)
  have h43 : covers 1875342315 314391 1639169 1158 := addCoin h42 (a := 275583) (by decide) (by decide) (by decide) (by decide)
  have h44 : covers 1875342315 459305 1953560 1158 := addCoin h43 (a := 314391) (by decide) (by decide) (by decide) (by decide)
  have h45 : covers 1875342315 523985 2412865 1158 := addCoin h44 (a := 459305) (by decide) (by decide) (by decide) (by decide)
  have h46 : covers 1875342315 1377915 2936850 1158 := addCoin h45 (a := 523985) (by decide) (by decide) (by decide) (by decide)
  have h47 : covers 1875342315 1571955 4314765 1158 := addCoin h46 (a := 1377915) (by decide) (by decide) (by decide) (by decide)
  have h48 : covers 1875342315 1623673 5886720 1158 := addCoin h47 (a := 1571955) (by decide) (by decide) (by decide) (by decide)
  have h49 : covers 1875342315 4871019 7510393 1158 := addCoin h48 (a := 1623673) (by decide) (by decide) (by decide) (by decide)
  have h50 : covers 1875342315 8118365 12381412 1158 := addCoin h49 (a := 4871019) (by decide) (by decide) (by decide) (by decide)
  have h51 : covers 1875342315 11365711 20499777 1158 := addCoin h50 (a := 8118365) (by decide) (by decide) (by decide) (by decide)
  have h52 : covers 1875342315 17860403 31865488 1158 := addCoin h51 (a := 11365711) (by decide) (by decide) (by decide) (by decide)
  have h53 : covers 1875342315 24355095 49725891 1158 := addCoin h52 (a := 17860403) (by decide) (by decide) (by decide) (by decide)
  have h54 : covers 1875342315 34097133 74080986 1158 := addCoin h53 (a := 24355095) (by decide) (by decide) (by decide) (by decide)
  have h55 : covers 1875342315 53581209 108178119 1158 := addCoin h54 (a := 34097133) (by decide) (by decide) (by decide) (by decide)
  have h56 : covers 1875342315 56828555 161759328 1158 := addCoin h55 (a := 53581209) (by decide) (by decide) (by decide) (by decide)
  have h57 : covers 1875342315 89302015 218587883 1158 := addCoin h56 (a := 56828555) (by decide) (by decide) (by decide) (by decide)
  have h58 : covers 1875342315 125022821 307889898 1158 := addCoin h57 (a := 89302015) (by decide) (by decide) (by decide) (by decide)
  have h59 : covers 1875342315 170485665 432912719 1158 := addCoin h58 (a := 125022821) (by decide) (by decide) (by decide) (by decide)
  have h60 : covers 1875342315 267906045 603398384 1158 := addCoin h59 (a := 170485665) (by decide) (by decide) (by decide) (by decide)
  have h61 : covers 1875342315 375068463 871304429 1158 := addCoin h60 (a := 267906045) (by decide) (by decide) (by decide) (by decide)
  have h62 : covers 1875342315 625114105 1246372892 1158 := addCoin h61 (a := 375068463) (by decide) (by decide) (by decide) (by decide)
  have h63 : covers 1875342315 1875342315 1871486997 1158 := addCoin h62 (a := 625114105) (by decide) (by decide) (by decide) (by decide)
  exact h63
private lemma excess_bound {N p : ℕ} (hp : p.Prime) (dp : p ∣ N) (hn : 0 < N)
    (defi : ∀ d ∈ (N*p).properDivisors, d.Deficient) :
    (sig (N*p) - 2*(N*p))*p ≤ 2*N := by
  have np := Nat.mul_pos hn hp.pos
  have low := sig_def np hp.one_lt (dvd_refl (N*p)) defi
  obtain ⟨a,ha⟩ := dp
  have ap : 0 < a := by rw [ha] at hn; exact Nat.pos_of_mul_pos_left hn
  have low' := sig_def np hp.one_lt (show a*p ∣ N*p by
    rw [mul_comm a, ← ha]; exact dvd_mul_right _ _) defi
  have part : (N*p).divisors ⊆ a.divisors ∪ N.divisors.image (p * ·) := by
    intro d hd
    have dd := Nat.dvd_of_mem_divisors hd
    by_cases h : p ∣ d
    · obtain ⟨k,rfl⟩ := h
      rw [mul_comm N p] at dd
      exact mem_union_right _ (mem_image.mpr ⟨k,Nat.mem_divisors.mpr
        ⟨Nat.dvd_of_mul_dvd_mul_left hp.pos dd,hn.ne'⟩,rfl⟩)
    have hcp := (hp.coprime_iff_not_dvd.mpr h).symm
    have dd' := hcp.dvd_of_dvd_mul_right dd
    rw [ha] at dd'
    exact mem_union_left _ (Nat.mem_divisors.mpr ⟨hcp.dvd_of_dvd_mul_left dd',ap.ne'⟩)
  have major : sig (N*p) ≤ sig a + p * sig N := by
    have hi : Function.Injective (p * ·) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
    unfold sig
    apply le_trans (sum_le_sum_of_subset part)
    have h := sum_union_inter (s₁ := a.divisors) (s₂ := N.divisors.image (p * ·))  (f := fun x => x)
    rw [sum_image hi.injOn, ← Finset.mul_sum] at h
    omega
  have hh := Nat.mul_le_mul_left p low.le
  rw [show p*(2*N) = 2*(N*p) by ring] at hh
  calc
    _ ≤ 2*a*p := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [ha]; ring

private lemma conclude {n N S : ℕ} (hw : n.Weird) (hn : 0 < n) (D : N ∣ n)
    (hnl : 1155 < N) (d0 : 1377915 ∣ N)
    (cover : covers N N S 1158) (small : covers 1155 1155 1149 3)
    (div : 12 ∣ sig n ∧ Odd n ∧ 3 ∣ n) (bound : sig n - 2*n + 1158 ≤ S) : False := by
  let t := sig n - 2*n
  have hsum : sig n = (∑ i ∈ n.properDivisors, i) + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hab : n < ∑ i ∈ n.properDivisors, i := hw.1
  have tp : 0 < t := by unfold t; omega
  have rep : reaches N N t := by
    by_cases hl : 1158 ≤ t
    · exact cover t (.inr ⟨hl,bound⟩)
    rcases div with ⟨hd,⟨u,hu⟩,h3⟩
    unfold t at *
    obtain ⟨s,hs,he⟩ := small (sig n - 2*n) (.inr (by omega))
    exact ⟨s, fun i hi => ⟨dvd_trans (hs _ hi).1 (dvd_trans (by decide : 1155 ∣ 1377915) d0),
      (hs _ hi).2.trans hnl⟩,he⟩
  obtain ⟨s,hs,he⟩ := rep
  have sub : s ⊆ n.properDivisors := fun i hi => Nat.mem_properDivisors.mpr
    ⟨dvd_trans (hs i hi).1 D, (hs i hi).2.trans_le (Nat.le_of_dvd hn D)⟩
  refine hw.2 ⟨hn,n.properDivisors \ s,sdiff_subset,?_⟩
  have := sum_sdiff sub (f := fun x => x)
  change ∑ i ∈ s, i = sig n - 2*n at he
  omega

private lemma byExcess {N S n : ℕ} (cov : covers N N S 1158) (hw : n.Weird)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (large : 10000 ≤ N) (lower : N ≤ 2*S) (sn : sig N = S + N)
    (d0 : 1377915 ∣ N) (div : 12 ∣ sig n ∧ Odd n ∧ 3 ∣ n)
    (alt : n = N ∨ ∃ p : ℕ, p.Prime ∧ 1193 ≤ p ∧ p ∣ N ∧ n = N*p) : False := by
  rcases alt with rfl|⟨p,hp,hl,dp,rfl⟩
  · exact conclude hw (by omega) (dvd_refl _) (by omega) d0 cov small div (by omega)
  · have hv := excess_bound hp dp (by omega) hd
    have := Nat.mul_le_mul_left (sig (N*p) - 2*(N*p)) hl
    exact conclude hw (Nat.mul_pos (by omega) hp.pos) (dvd_mul_right _ _)
      (by omega) d0 cov small div (by omega)

private lemma extend {N S p : ℕ} (cov : covers N N S 1158) (hp : p.Prime)
    (hc : N.Coprime p) (hn : 10000 ≤ N) (hl : N ≤ 2*S)
    (wide : p * 1158 + 2316 ≤ S) (sn : sig N = S+N) :
    covers (N*p) (N*p) (S+p*S+N) 1158 ∧ N*p ≤ 2*(S+p*S+N) ∧
    sig (N*p) = S+p*S+N+N*p := by
  have h := Nat.mul_le_mul_right S hp.two_le
  have hh := Nat.mul_le_mul_right p hl
  rw [show 2*S*p=2*(p*S) by ring] at hh
  refine ⟨grow cov hp.one_lt hc (by decide) wide (by omega), by omega,?_⟩
  rw [sig_mul hc, sn, sig_prime hp]
  ring

private lemma radical {r p q a b c d : ℕ}
    (hr : r.Prime) (hpr : p.Prime) (hqr : q.Prime)
    (hr0 : 1195 ≤ r) (hp : r+2 ≤ p) (hq : p+2 ≤ q)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hn : 1155 * 1193^a * r^b * p^c * q^d < 10^21) :
    let N := 1377915 * r * p * q
    let n := 1155 * 1193^a * r^b * p^c * q^d
    N < 10^21 ∧ (n = N ∨ ∃ t : ℕ, t.Prime ∧ 1193 ≤ t ∧ t ∣ N ∧ n = N*t) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  dsimp only
  let N := 1377915*r*p*q
  have Npos : 0 < N := by dsimp [N]; have := hr.pos; have := hpr.pos; have := hqr.pos; positivity
  have bound : N * 1193^(i+j+k+l) < 10^21 := by
    refine lt_of_le_of_lt ?_ hn
    rw [pow_add, pow_add, pow_add]
    have h := Nat.mul_le_mul_left N
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (1193^i)
        (Nat.pow_le_pow_left (show 1193 ≤ r by omega) j))
        (Nat.pow_le_pow_left (show 1193 ≤ p by omega) k))
        (Nat.pow_le_pow_left (show 1193 ≤ q by omega) l))
    apply h.trans
    dsimp [N]; simp only [pow_succ]; exact le_of_eq (by ring)
  refine ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_right N (by positivity)) bound,?_⟩
  have total : i+j+k+l < 2 := by
    by_contra! ht
    have minN : 1377915*1195*1195*1195 ≤ N :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr0) (by omega)) (by omega)
    have bad := Nat.mul_le_mul minN (Nat.pow_le_pow_right (by decide : 0<1193) ht)
    omega
  have modes : (i=0 ∧ j=0 ∧ k=0 ∧ l=0) ∨ (i=1 ∧ j=0 ∧ k=0 ∧ l=0) ∨
      (i=0 ∧ j=1 ∧ k=0 ∧ l=0) ∨ (i=0 ∧ j=0 ∧ k=1 ∧ l=0) ∨
      (i=0 ∧ j=0 ∧ k=0 ∧ l=1) := by omega
  rcases modes with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · left; ring
  · right; refine ⟨1193,by norm_num,le_rfl,?_,by ring⟩
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _
  · right; exact ⟨r,hr,by omega,dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _,by ring⟩
  · right; exact ⟨p,hpr,by omega,dvd_mul_of_dvd_left (dvd_mul_left _ _) _,by ring⟩
  · right; exact ⟨q,hqr,by omega,dvd_mul_left _ _,by ring⟩

private lemma sig_base : sig 1377915 = 2750976 := by
  change sig (3*5*7*11*1193) = _
  rw [sig_mul (a:=3*5*7*11) (b:=1193) (by decide),
      sig_mul (a:=3*5*7) (b:=11) (by decide), sig_mul (a:=3*5) (b:=7) (by decide),
      sig_mul (a:=3) (b:=5) (by decide), sig_prime (by norm_num : Nat.Prime 3),
      sig_prime (by norm_num : Nat.Prime 5), sig_prime (by norm_num : Nat.Prime 7),
      sig_prime (by norm_num : Nat.Prime 11), sig_prime (by norm_num : Nat.Prime 1193)]

private lemma base_coprime {p : ℕ} (hp : p.Prime) (h : 1193 < p) : Nat.Coprime 1377915 p := by
  change Nat.Coprime (3*5*7*11*1193) p
  simp only [Nat.coprime_mul_iff_left]
  exact ⟨⟨⟨⟨(Nat.coprime_primes (by decide) hp).mpr (by omega),
    (Nat.coprime_primes (by decide) hp).mpr (by omega)⟩,
    (Nat.coprime_primes (by decide) hp).mpr (by omega)⟩,
    (Nat.coprime_primes (by decide) hp).mpr (by omega)⟩,
    (Nat.coprime_primes (by norm_num) hp).mpr (by omega)⟩

private lemma congruence {r p q a b c d : ℕ} (hr : r.Prime) (hpr : p.Prime) (hqr : q.Prime)
    (hr0 : 1195 ≤ r) (hp : r+2 ≤ p) (hq : p+2 ≤ q) :
    let n := 1155 * 1193^a * r^b * p^c * q^d
    12 ∣ sig n ∧ Odd n ∧ 3 ∣ n := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · have eq : 1155 * 1193^a * r^b * p^c * q^d = 11 * (105 * 1193^a * r^b * p^c * q^d) := by ring
    have h11 : Nat.Prime 11 := by decide
    have cop : Nat.Coprime 11 (105 * 1193^a * r^b * p^c * q^d) := by
      simp only [Nat.coprime_mul_iff_right]
      exact ⟨⟨⟨⟨by decide, (show Nat.Coprime 11 1193 by decide).pow_right a⟩,
        ((Nat.coprime_primes h11 hr).mpr (by omega)).pow_right b⟩,
        ((Nat.coprime_primes h11 hpr).mpr (by omega)).pow_right c⟩,
        ((Nat.coprime_primes h11 hqr).mpr (by omega)).pow_right d⟩
    rw [eq,sig_mul cop,sig_prime h11]
    exact dvd_mul_right _ _
  · exact ((((show Odd (1155 : ℕ) from ⟨577,rfl⟩).mul ((show Odd (1193 : ℕ) from ⟨596,rfl⟩).pow)).mul
      ((hr.odd_of_ne_two (by omega)).pow)).mul ((hpr.odd_of_ne_two (by omega)).pow)).mul
      ((hqr.odd_of_ne_two (by omega)).pow)
  · exact ⟨385 * 1193^a * r^b * p^c * q^d,by ring⟩

private lemma closeBox {r p q a b c d S : ℕ}
    (hr : r.Prime) (hpr : p.Prime) (hqr : q.Prime)
    (hr0 : 1195 ≤ r) (hp : r+2 ≤ p) (hq : p+2 ≤ q)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (cov : covers (1377915*r) (1377915*r) S 1158)
    (sum : S + 1377915*r = 2750976*(1+r)) :
    let n := 1155 * 1193^a * r^b * p^c * q^d
    n < 10^21 → n.Weird → (∀ j ∈ n.properDivisors, j.Deficient) → False := by
  intro n hn hw hf
  obtain ⟨bound,alt⟩ := radical hr hpr hqr hr0 hp hq ha hb hc hd hn
  have big : 1500000000 ≤ 1377915*r := by omega
  have bigS : 1500000000 ≤ S := by omega
  have pl : 1195 ≤ p := by omega
  have bigP := Nat.mul_le_mul big pl
  have endbig := Nat.mul_le_mul bigP (show 1195 ≤ q by omega)
  have pmax : p ≤ 1000000 := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.mul_le_mul big h.le) (show 1000000 ≤ q by omega)
    omega
  have qmax : q ≤ 1000000000 := by
    by_contra! h
    have := Nat.mul_le_mul bigP h.le
    omega
  have copP := (base_coprime hpr (by omega)).mul_left ((Nat.coprime_primes hr hpr).mpr (by omega))
  have copQ := ((base_coprime hqr (by omega)).mul_left
    ((Nat.coprime_primes hr hqr).mpr (by omega))).mul_left ((Nat.coprime_primes hpr hqr).mpr (by omega))
  have s : sig (1377915*r) = S + 1377915*r := by
    rw [sig_mul (base_coprime hr (by omega)),sig_base,sig_prime hr,sum]
  obtain ⟨covP,leP,sumP⟩ := extend cov hpr copP (by omega) (by omega) (by omega) s
  have bigPS := Nat.mul_le_mul pl bigS
  obtain ⟨covQ,leQ,sumQ⟩ := extend covP hqr copQ (by omega) leP (by omega) sumP
  exact byExcess covQ hw hf (by omega) leQ sumQ
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    (congruence hr hpr hqr hr0 hp hq) alt

set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H2_R1_H3_R2_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro xs ys h _
  rcases h with ⟨hs0, ht, hl0⟩
  obtain ⟨⟨v0, e0⟩, _, ⟨_, rfl, h0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨v1, e1⟩, _, ⟨_, rfl, h1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨v2, e2⟩, _, ⟨_, rfl, h2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨v3, e3⟩, _, ⟨_, rfl, h3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨v4, e4⟩, _, ⟨_, rfl, h4, g4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain ⟨⟨v5, e5⟩, _, ⟨_, rfl, h5, g5⟩, hs6, rfl⟩ := List.forall₂_cons_left_iff.mp hs5
  obtain rfl := List.forall₂_nil_left_iff.mp hs6
  obtain ⟨⟨p, c⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp hl0
  obtain ⟨⟨q, d⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain rfl := List.length_eq_zero_iff.mp hl2
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hp, _, hpr, _, hc, hq, _, hqr, _, hd, _⟩
  have eq0 : 1 = e0 := g0 rfl
  have eq1 : 1 = e1 := g1 rfl
  have eq2 : 1 = e2 := g2 rfl
  have eq3 : 1 = e3 := g3 rfl
  subst e0 e1 e2 e3
  intro n hn hw hf
  have ne : n = 1155 * 1193^e4 * 1361^e5 * p^c * q^d := by
    change 3 * (5 * (7 * (11 * (1193^e4 * (1361^e5 * (p^c * (q^d * 1))))))) = _; ring
  rw [ne] at hn hw hf
  exact closeBox (r := 1361) (by norm_num) hpr hqr (by decide) hp hq h4 h5 hc hd seed (by decide) hn hw hf
