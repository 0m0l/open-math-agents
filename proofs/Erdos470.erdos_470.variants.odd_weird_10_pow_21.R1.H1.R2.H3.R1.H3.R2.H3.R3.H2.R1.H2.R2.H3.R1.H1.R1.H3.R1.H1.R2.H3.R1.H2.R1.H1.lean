import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H2_R1

/-
Erdős 470, odd weird numbers below 10^21, fixed prefix 3·5·7·11·1201·1217.
Original bound by Fang (arXiv:2207.12906). Formalization by Astra 6.3 Medium.
The interval and divisor-sum lemmas adapt the team's Astra1 subset-sum proof.
The first twenty-one divisors bridge the gaps around 1201. Abundance forces p ≤ 2200, which closes a second gap. The resulting interval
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
set_option maxHeartbeats 1000000 in
private lemma seed : covers 1688167635 1688167635 1684971309 3610 := by
  have patch (u : Finset ℕ) (hu : ∀ i ∈ u, 1155 ≤ i ∧ i ∣ 1688167635 ∧ i < 6085) (t : ℕ)
      (ht : t = (∑ i ∈ u, i)+1149 ∨ ((∑ i ∈ u, i)+3 ≤ t ∧ t ≤ (∑ i ∈ u, i)+1146)) :
      reaches 1688167635 6085 t := by
    obtain ⟨s,hs,he⟩ := small (t-∑ i ∈ u, i) (by omega)
    have hd := disjoint_left.mpr (show ∀ ⦃x⦄, x ∈ s → x ∈ u → False from
      fun x h k => (hs x h).2.not_ge (hu x k).1)
    refine ⟨s ∪ u,?_,?_⟩
    · intro i h
      rcases mem_union.mp h with h|h
      · exact ⟨dvd_trans (hs i h).1 (by decide : 1155 ∣ 1688167635), (hs i h).2.trans (by decide)⟩
      · exact (hu i h).2
    · rw [sum_union hd, he]; omega
  have h21 : covers 1688167635 6085 17981 3610 := by
    intro t ht
    by_cases e3603 : t ≤ 4749
    · apply patch {3603} (by decide)
      rw [show (∑ i ∈ ({3603} : Finset ℕ), i) = 3603 by decide]; omega
    by_cases e3651 : t ≤ 4797
    · apply patch {3651} (by decide)
      rw [show (∑ i ∈ ({3651} : Finset ℕ), i) = 3651 by decide]; omega
    by_cases e4758 : t ≤ 5904
    · apply patch {1155,3603} (by decide)
      rw [show (∑ i ∈ ({1155,3603} : Finset ℕ), i) = 4758 by decide]; omega
    by_cases e4868 : t ≤ 6014
    · apply patch {1217,3651} (by decide)
      rw [show (∑ i ∈ ({1217,3651} : Finset ℕ), i) = 4868 by decide]; omega
    by_cases e6007 : t ≤ 7153
    · apply patch {1155,1201,3651} (by decide)
      rw [show (∑ i ∈ ({1155,1201,3651} : Finset ℕ), i) = 6007 by decide]; omega
    by_cases e6069 : t ≤ 7215
    · apply patch {1201,1217,3651} (by decide)
      rw [show (∑ i ∈ ({1201,1217,3651} : Finset ℕ), i) = 6069 by decide]; omega
    by_cases e7206 : t ≤ 8352
    · apply patch {1201,6005} (by decide)
      rw [show (∑ i ∈ ({1201,6005} : Finset ℕ), i) = 7206 by decide]; omega
    by_cases e7254 : t ≤ 8400
    · apply patch {3603,3651} (by decide)
      rw [show (∑ i ∈ ({3603,3651} : Finset ℕ), i) = 7254 by decide]; omega
    by_cases e8377 : t ≤ 9523
    · apply patch {1155,1217,6005} (by decide)
      rw [show (∑ i ∈ ({1155,1217,6005} : Finset ℕ), i) = 8377 by decide]; omega
    by_cases e8471 : t ≤ 9617
    · apply patch {1217,3603,3651} (by decide)
      rw [show (∑ i ∈ ({1217,3603,3651} : Finset ℕ), i) = 8471 by decide]; omega
    by_cases e9610 : t ≤ 10756
    · apply patch {1155,1201,3603,3651} (by decide)
      rw [show (∑ i ∈ ({1155,1201,3603,3651} : Finset ℕ), i) = 9610 by decide]; omega
    by_cases e9672 : t ≤ 10818
    · apply patch {1201,1217,3603,3651} (by decide)
      rw [show (∑ i ∈ ({1201,1217,3603,3651} : Finset ℕ), i) = 9672 by decide]; omega
    by_cases e10811 : t ≤ 11957
    · apply patch {1155,3651,6005} (by decide)
      rw [show (∑ i ∈ ({1155,3651,6005} : Finset ℕ), i) = 10811 by decide]; omega
    by_cases e10873 : t ≤ 12019
    · apply patch {1217,3651,6005} (by decide)
      rw [show (∑ i ∈ ({1217,3651,6005} : Finset ℕ), i) = 10873 by decide]; omega
    by_cases e12012 : t ≤ 13158
    · apply patch {1155,1201,3651,6005} (by decide)
      rw [show (∑ i ∈ ({1155,1201,3651,6005} : Finset ℕ), i) = 12012 by decide]; omega
    by_cases e12074 : t ≤ 13220
    · apply patch {1201,1217,3651,6005} (by decide)
      rw [show (∑ i ∈ ({1201,1217,3651,6005} : Finset ℕ), i) = 12074 by decide]; omega
    by_cases e13181 : t ≤ 14327
    · apply patch {1155,1201,1217,3603,6005} (by decide)
      rw [show (∑ i ∈ ({1155,1201,1217,3603,6005} : Finset ℕ), i) = 13181 by decide]; omega
    by_cases e13259 : t ≤ 14405
    · apply patch {3603,3651,6005} (by decide)
      rw [show (∑ i ∈ ({3603,3651,6005} : Finset ℕ), i) = 13259 by decide]; omega
    apply patch {1155,1201,1217,3603,3651,6005} (by decide)
    rw [show (∑ i ∈ ({1155,1201,1217,3603,3651,6005} : Finset ℕ), i) = 16832 by decide]; omega
  have h22 : covers 1688167635 8407 24066 3610 := addCoin h21 (a := 6085) (by decide) (by decide) (by decide) (by decide)
  have h23 : covers 1688167635 8519 32473 3610 := addCoin h22 (a := 8407) (by decide) (by decide) (by decide) (by decide)
  have h24 : covers 1688167635 13211 40992 3610 := addCoin h23 (a := 8519) (by decide) (by decide) (by decide) (by decide)
  have h25 : covers 1688167635 13387 54203 3610 := addCoin h24 (a := 13211) (by decide) (by decide) (by decide) (by decide)
  have h26 : covers 1688167635 18015 67590 3610 := addCoin h25 (a := 13387) (by decide) (by decide) (by decide) (by decide)
  have h27 : covers 1688167635 18255 85605 3610 := addCoin h26 (a := 18015) (by decide) (by decide) (by decide) (by decide)
  have h28 : covers 1688167635 25221 103860 3610 := addCoin h27 (a := 18255) (by decide) (by decide) (by decide) (by decide)
  have h29 : covers 1688167635 25557 129081 3610 := addCoin h28 (a := 25221) (by decide) (by decide) (by decide) (by decide)
  have h30 : covers 1688167635 39633 154638 3610 := addCoin h29 (a := 25557) (by decide) (by decide) (by decide) (by decide)
  have h31 : covers 1688167635 40161 194271 3610 := addCoin h30 (a := 39633) (by decide) (by decide) (by decide) (by decide)
  have h32 : covers 1688167635 42035 234432 3610 := addCoin h31 (a := 40161) (by decide) (by decide) (by decide) (by decide)
  have h33 : covers 1688167635 42595 276467 3610 := addCoin h32 (a := 42035) (by decide) (by decide) (by decide) (by decide)
  have h34 : covers 1688167635 66055 319062 3610 := addCoin h33 (a := 42595) (by decide) (by decide) (by decide) (by decide)
  have h35 : covers 1688167635 66935 385117 3610 := addCoin h34 (a := 66055) (by decide) (by decide) (by decide) (by decide)
  have h36 : covers 1688167635 92477 452052 3610 := addCoin h35 (a := 66935) (by decide) (by decide) (by decide) (by decide)
  have h37 : covers 1688167635 93709 544529 3610 := addCoin h36 (a := 92477) (by decide) (by decide) (by decide) (by decide)
  have h38 : covers 1688167635 126105 638238 3610 := addCoin h37 (a := 93709) (by decide) (by decide) (by decide) (by decide)
  have h39 : covers 1688167635 127785 764343 3610 := addCoin h38 (a := 126105) (by decide) (by decide) (by decide) (by decide)
  have h40 : covers 1688167635 198165 892128 3610 := addCoin h39 (a := 127785) (by decide) (by decide) (by decide) (by decide)
  have h41 : covers 1688167635 200805 1090293 3610 := addCoin h40 (a := 198165) (by decide) (by decide) (by decide) (by decide)
  have h42 : covers 1688167635 277431 1291098 3610 := addCoin h41 (a := 200805) (by decide) (by decide) (by decide) (by decide)
  have h43 : covers 1688167635 281127 1568529 3610 := addCoin h42 (a := 277431) (by decide) (by decide) (by decide) (by decide)
  have h44 : covers 1688167635 462385 1849656 3610 := addCoin h43 (a := 281127) (by decide) (by decide) (by decide) (by decide)
  have h45 : covers 1688167635 468545 2312041 3610 := addCoin h44 (a := 462385) (by decide) (by decide) (by decide) (by decide)
  have h46 : covers 1688167635 1387155 2780586 3610 := addCoin h45 (a := 468545) (by decide) (by decide) (by decide) (by decide)
  have h47 : covers 1688167635 1405635 4167741 3610 := addCoin h46 (a := 1387155) (by decide) (by decide) (by decide) (by decide)
  have h48 : covers 1688167635 1461617 5573376 3610 := addCoin h47 (a := 1405635) (by decide) (by decide) (by decide) (by decide)
  have h49 : covers 1688167635 4384851 7034993 3610 := addCoin h48 (a := 1461617) (by decide) (by decide) (by decide) (by decide)
  have h50 : covers 1688167635 7308085 11419844 3610 := addCoin h49 (a := 4384851) (by decide) (by decide) (by decide) (by decide)
  have h51 : covers 1688167635 10231319 18727929 3610 := addCoin h50 (a := 7308085) (by decide) (by decide) (by decide) (by decide)
  have h52 : covers 1688167635 16077787 28959248 3610 := addCoin h51 (a := 10231319) (by decide) (by decide) (by decide) (by decide)
  have h53 : covers 1688167635 21924255 45037035 3610 := addCoin h52 (a := 16077787) (by decide) (by decide) (by decide) (by decide)
  have h54 : covers 1688167635 30693957 66961290 3610 := addCoin h53 (a := 21924255) (by decide) (by decide) (by decide) (by decide)
  have h55 : covers 1688167635 48233361 97655247 3610 := addCoin h54 (a := 30693957) (by decide) (by decide) (by decide) (by decide)
  have h56 : covers 1688167635 51156595 145888608 3610 := addCoin h55 (a := 48233361) (by decide) (by decide) (by decide) (by decide)
  have h57 : covers 1688167635 80388935 197045203 3610 := addCoin h56 (a := 51156595) (by decide) (by decide) (by decide) (by decide)
  have h58 : covers 1688167635 112544509 277434138 3610 := addCoin h57 (a := 80388935) (by decide) (by decide) (by decide) (by decide)
  have h59 : covers 1688167635 153469785 389978647 3610 := addCoin h58 (a := 112544509) (by decide) (by decide) (by decide) (by decide)
  have h60 : covers 1688167635 241166805 543448432 3610 := addCoin h59 (a := 153469785) (by decide) (by decide) (by decide) (by decide)
  have h61 : covers 1688167635 337633527 784615237 3610 := addCoin h60 (a := 241166805) (by decide) (by decide) (by decide) (by decide)
  have h62 : covers 1688167635 562722545 1122248764 3610 := addCoin h61 (a := 337633527) (by decide) (by decide) (by decide) (by decide)
  have h63 : covers 1688167635 1688167635 1684971309 3610 := addCoin h62 (a := 562722545) (by decide) (by decide) (by decide) (by decide)
  exact h63
private lemma lowSum {r p N : ℕ} (hr : 1213 ≤ r) (hu : r ≤ 1249) (hp : r+2 ≤ p)
    (D : 1387155*r ∣ N) (t : ℕ) (ht : 1158 ≤ t ∧ t ≤ 3502) : reaches N p t := by
  have d1 : 1155 ∣ N := dvd_trans (dvd_mul_of_dvd_left (by decide : 1155 ∣ 1387155) r) D
  have d2 : 1201 ∣ N := dvd_trans (dvd_mul_of_dvd_left (by decide : 1201 ∣ 1387155) r) D
  have dr : r ∣ N := dvd_trans (dvd_mul_left _ _) D
  have patch (u : Finset ℕ) (hu : ∀ i ∈ u, 1155 ≤ i ∧ i ∣ N ∧ i < p)
      (h : (∑ i ∈ u, i)+3 ≤ t ∧ t ≤ (∑ i ∈ u, i)+1146) : reaches N p t := by
    obtain ⟨s,hs,he⟩ := small (t-∑ i ∈ u, i) (by omega)
    have hd := disjoint_left.mpr (show ∀ ⦃x⦄, x ∈ s → x ∈ u → False from
      fun x h k => (hs x h).2.not_ge (hu x k).1)
    refine ⟨s ∪ u,?_,?_⟩
    · intro i h
      rcases mem_union.mp h with h|h
      · exact ⟨dvd_trans (hs i h).1 d1, (hs i h).2.trans (by omega)⟩
      · exact (hu i h).2
    · rw [sum_union hd, he]; omega
  by_cases ha : t ≤ 2301
  · apply patch {1155}
    · simp only [mem_singleton,forall_eq]; exact ⟨le_rfl,d1,by omega⟩
    · rw [sum_singleton]; omega
  by_cases hb : t ≤ 2347
  · apply patch {1201}
    · simp only [mem_singleton,forall_eq]; exact ⟨by decide,d2,by omega⟩
    · rw [sum_singleton]; omega
  by_cases hc : t ≤ 2358
  · apply patch {r}
    · simp only [mem_singleton,forall_eq]; exact ⟨by omega,dr,by omega⟩
    · rw [sum_singleton]; omega
  apply patch {1155,1201}
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl
    · exact ⟨le_rfl,d1,by omega⟩
    · exact ⟨by decide,d2,by omega⟩
  · rw [show (∑ i ∈ ({1155,1201} : Finset ℕ),i) = 2356 by decide]; omega

private lemma bridge {r p q : ℕ} (hr : 1213 ≤ r) (hu : r ≤ 1249) (hp : r+2 ≤ p)
    (hq : p+2 ≤ q) (hcap : p ≤ 2200) (t : ℕ) (ht : 1158 ≤ t ∧ t < 3610) :
    reaches (1387155*r*p*q) (1387155*r*p*q) t := by
  let N := 1387155*r*p*q
  have D : 1387155*r ∣ N := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have big : p < N := by
    have h := Nat.mul_le_mul (show 1387155*1213 ≤ 1387155*r by omega) (show 1215 ≤ p by omega)
    have := Nat.mul_le_mul h (show 1217 ≤ q by omega)
    unfold N; omega
  by_cases z : t ≤ 3502
  · obtain ⟨s,hs,he⟩ := lowSum hr hu hp D t (by omega)
    exact ⟨s,fun i hi => ⟨(hs i hi).1,(hs i hi).2.trans big⟩,he⟩
  obtain ⟨s,hs,he⟩ := lowSum hr hu hp D (t-p) (by omega)
  have hps : p ∉ s := fun h => lt_irrefl p (hs p h).2
  refine ⟨insert p s,?_,?_⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact ⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) _,big⟩
    · exact ⟨(hs i hi).1,(hs i hi).2.trans big⟩
  · rw [sum_insert hps,he]; omega

private lemma pCap {B N r p q : ℕ} (hr : 1213 ≤ r)
    (hb : B = 1387155*r) (hN : N = B*p*q)
    (s : sig N = 2769408*(1+r)*(1+p)*(1+q))
    (hp : r+2 ≤ p) (hq : p+2 ≤ q)
    (hnear : (2*N-sig N)*1000000 ≤ 2*N) : p ≤ 2200 := by
  by_contra! h
  have base : 1000000*(2769408*(1+r)) ≤ 1998120*B := by omega
  have ap : 2200*(1+p) ≤ 2201*p := by omega
  have aq : 2200*(1+q) ≤ 2201*q := by omega
  have e : 1000000*2200*2200*sig N ≤ 1998120*2201*2201*N := by
    rw [s,hN]
    convert Nat.mul_le_mul (Nat.mul_le_mul base ap) aq using 1 <;> ring
  have hn : 0 < N := by rw [hN,hb]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  omega

private lemma nearby {N p : ℕ} (hp : p.Prime) (dp : p ∣ N) (hl : 1201 ≤ p) (hw : (N*p).Weird) (hn : 0 < N)
    (defi : ∀ d ∈ (N*p).properDivisors, d.Deficient) :
    (2*N - sig N)*1000000 ≤ 2*N := by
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

  have hsum : sig (N*p) = (∑ i ∈ (N*p).properDivisors, i) + N*p :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hab : N*p < ∑ i ∈ (N*p).properDivisors, i := hw.1
  have eq : (2*N-sig N)*p ≤ 2*a := by
    rw [Nat.sub_mul, mul_assoc, mul_comm (sig N) p]
    omega
  calc
    _ ≤ (2*N - sig N)*(p*p) := Nat.mul_le_mul_left _ (by
      have := Nat.mul_le_mul hl hl
      omega)
    _ = (2*N-sig N)*p*p := by ring
    _ ≤ 2*a*p := Nat.mul_le_mul_right p eq
    _ = 2*N := by rw [ha];ring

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
    (hnl : 1155 < N) (d0 : 1387155 ∣ N)
    (mid : ∀ t, 1158 ≤ t ∧ t < 3610 → reaches N N t)
    (cover : covers N N S 3610) (small : covers 1155 1155 1149 3)
    (div : 12 ∣ sig n ∧ Odd n ∧ 3 ∣ n) (bound : sig n - 2*n + 3610 ≤ S) : False := by
  let t := sig n - 2*n
  have hsum : sig n = (∑ i ∈ n.properDivisors, i) + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hab : n < ∑ i ∈ n.properDivisors, i := hw.1
  have tp : 0 < t := by unfold t; omega
  have rep : reaches N N t := by
    by_cases hl : 3610 ≤ t
    · exact cover t (.inr ⟨hl,bound⟩)
    by_cases hs : 1158 ≤ t
    · exact mid t (by omega)
    rcases div with ⟨hd,⟨u,hu⟩,h3⟩
    unfold t at *
    obtain ⟨s,hs,he⟩ := small (sig n - 2*n) (.inr (by omega))
    exact ⟨s, fun i hi => ⟨dvd_trans (hs _ hi).1 (dvd_trans (by decide : 1155 ∣ 1387155) d0),
      (hs _ hi).2.trans hnl⟩,he⟩
  obtain ⟨s,hs,he⟩ := rep
  have sub : s ⊆ n.properDivisors := fun i hi => Nat.mem_properDivisors.mpr
    ⟨dvd_trans (hs i hi).1 D, (hs i hi).2.trans_le (Nat.le_of_dvd hn D)⟩
  refine hw.2 ⟨hn,n.properDivisors \ s,sdiff_subset,?_⟩
  have := sum_sdiff sub (f := fun x => x)
  change ∑ i ∈ s, i = sig n - 2*n at he
  omega

private lemma byExcess {N S n : ℕ} (cov : covers N N S 3610) (hw : n.Weird)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (large : 10000 ≤ N) (lower : N ≤ 2*S) (sn : sig N = S + N)
    (mid : ∀ t, 1158 ≤ t ∧ t < 3610 → reaches N N t)
    (d0 : 1387155 ∣ N) (div : 12 ∣ sig n ∧ Odd n ∧ 3 ∣ n)
    (alt : n = N ∨ ∃ p : ℕ, p.Prime ∧ 1201 ≤ p ∧ p ∣ N ∧ n = N*p) : False := by
  rcases alt with rfl|⟨p,hp,hl,dp,rfl⟩
  · exact conclude hw (by omega) (dvd_refl _) (by omega) d0 mid cov small div (by omega)
  · have hv := excess_bound hp dp (by omega) hd
    have := Nat.mul_le_mul_left (sig (N*p) - 2*(N*p)) hl
    exact conclude hw (Nat.mul_pos (by omega) hp.pos) (dvd_mul_right _ _)
      (by omega) d0 mid cov small div (by omega)

private lemma extend {N S p : ℕ} (cov : covers N N S 3610) (hp : p.Prime)
    (hc : N.Coprime p) (hn : 10000 ≤ N) (hl : N ≤ 2*S)
    (wide : p * 3610 + 7220 ≤ S) (sn : sig N = S+N) :
    covers (N*p) (N*p) (S+p*S+N) 3610 ∧ N*p ≤ 2*(S+p*S+N) ∧
    sig (N*p) = S+p*S+N+N*p := by
  have h := Nat.mul_le_mul_right S hp.two_le
  have hh := Nat.mul_le_mul_right p hl
  rw [show 2*S*p=2*(p*S) by ring] at hh
  refine ⟨grow cov hp.one_lt hc (by decide) wide (by omega), by omega,?_⟩
  rw [sig_mul hc, sn, sig_prime hp]
  ring

private lemma radical {r p q a b c d : ℕ}
    (hr : r.Prime) (hpr : p.Prime) (hqr : q.Prime)
    (hr0 : 1213 ≤ r) (hp : r+2 ≤ p) (hq : p+2 ≤ q)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hn : 1155 * 1201^a * r^b * p^c * q^d < 10^21) :
    let N := 1387155 * r * p * q
    let n := 1155 * 1201^a * r^b * p^c * q^d
    N < 10^21 ∧ (n = N ∨ ∃ t : ℕ, t.Prime ∧ 1201 ≤ t ∧ t ∣ N ∧ n = N*t) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  dsimp only
  let N := 1387155*r*p*q
  have Npos : 0 < N := by dsimp [N]; have := hr.pos; have := hpr.pos; have := hqr.pos; positivity
  have bound : N * 1201^(i+j+k+l) < 10^21 := by
    refine lt_of_le_of_lt ?_ hn
    rw [pow_add, pow_add, pow_add]
    have h := Nat.mul_le_mul_left N
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (1201^i)
        (Nat.pow_le_pow_left (show 1201 ≤ r by omega) j))
        (Nat.pow_le_pow_left (show 1201 ≤ p by omega) k))
        (Nat.pow_le_pow_left (show 1201 ≤ q by omega) l))
    apply h.trans
    dsimp [N]; simp only [pow_succ]; exact le_of_eq (by ring)
  refine ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_right N (by positivity)) bound,?_⟩
  have total : i+j+k+l < 2 := by
    by_contra! ht
    have minN : 1387155*1213*1213*1213 ≤ N :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr0) (by omega)) (by omega)
    have bad := Nat.mul_le_mul minN (Nat.pow_le_pow_right (by decide : 0<1201) ht)
    omega
  have modes : (i=0 ∧ j=0 ∧ k=0 ∧ l=0) ∨ (i=1 ∧ j=0 ∧ k=0 ∧ l=0) ∨
      (i=0 ∧ j=1 ∧ k=0 ∧ l=0) ∨ (i=0 ∧ j=0 ∧ k=1 ∧ l=0) ∨
      (i=0 ∧ j=0 ∧ k=0 ∧ l=1) := by omega
  rcases modes with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · left; ring
  · right; refine ⟨1201,by norm_num,le_rfl,?_,by ring⟩
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _
  · right; exact ⟨r,hr,by omega,dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _,by ring⟩
  · right; exact ⟨p,hpr,by omega,dvd_mul_of_dvd_left (dvd_mul_left _ _) _,by ring⟩
  · right; exact ⟨q,hqr,by omega,dvd_mul_left _ _,by ring⟩

private lemma sig_base : sig 1387155 = 2769408 := by
  change sig (3*5*7*11*1201) = _
  rw [sig_mul (a:=3*5*7*11) (b:=1201) (by decide),
      sig_mul (a:=3*5*7) (b:=11) (by decide), sig_mul (a:=3*5) (b:=7) (by decide),
      sig_mul (a:=3) (b:=5) (by decide), sig_prime (by norm_num : Nat.Prime 3),
      sig_prime (by norm_num : Nat.Prime 5), sig_prime (by norm_num : Nat.Prime 7),
      sig_prime (by norm_num : Nat.Prime 11), sig_prime (by norm_num : Nat.Prime 1201)]

private lemma base_coprime {p : ℕ} (hp : p.Prime) (h : 1201 < p) : Nat.Coprime 1387155 p := by
  change Nat.Coprime (3*5*7*11*1201) p
  simp only [Nat.coprime_mul_iff_left]
  exact ⟨⟨⟨⟨(Nat.coprime_primes (by decide) hp).mpr (by omega),
    (Nat.coprime_primes (by decide) hp).mpr (by omega)⟩,
    (Nat.coprime_primes (by decide) hp).mpr (by omega)⟩,
    (Nat.coprime_primes (by decide) hp).mpr (by omega)⟩,
    (Nat.coprime_primes (by norm_num) hp).mpr (by omega)⟩

private lemma congruence {r p q a b c d : ℕ} (hr : r.Prime) (hpr : p.Prime) (hqr : q.Prime)
    (hr0 : 1213 ≤ r) (hp : r+2 ≤ p) (hq : p+2 ≤ q) :
    let n := 1155 * 1201^a * r^b * p^c * q^d
    12 ∣ sig n ∧ Odd n ∧ 3 ∣ n := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · have eq : 1155 * 1201^a * r^b * p^c * q^d = 11 * (105 * 1201^a * r^b * p^c * q^d) := by ring
    have h11 : Nat.Prime 11 := by decide
    have cop : Nat.Coprime 11 (105 * 1201^a * r^b * p^c * q^d) := by
      simp only [Nat.coprime_mul_iff_right]
      exact ⟨⟨⟨⟨by decide, (show Nat.Coprime 11 1201 by decide).pow_right a⟩,
        ((Nat.coprime_primes h11 hr).mpr (by omega)).pow_right b⟩,
        ((Nat.coprime_primes h11 hpr).mpr (by omega)).pow_right c⟩,
        ((Nat.coprime_primes h11 hqr).mpr (by omega)).pow_right d⟩
    rw [eq,sig_mul cop,sig_prime h11]
    exact dvd_mul_right _ _
  · exact ((((show Odd (1155 : ℕ) from ⟨577,rfl⟩).mul ((show Odd (1201 : ℕ) from ⟨600,rfl⟩).pow)).mul
      ((hr.odd_of_ne_two (by omega)).pow)).mul ((hpr.odd_of_ne_two (by omega)).pow)).mul
      ((hqr.odd_of_ne_two (by omega)).pow)
  · exact ⟨385 * 1201^a * r^b * p^c * q^d,by ring⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
private lemma closeBox {r p q a b c d S : ℕ}
    (hr : r.Prime) (hpr : p.Prime) (hqr : q.Prime)
    (hr0 : 1213 ≤ r) (hp : r+2 ≤ p) (hq : p+2 ≤ q)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hu : r ≤ 1249)
    (cov : covers (1387155*r) (1387155*r) S 3610)
    (sum : S + 1387155*r = 2769408*(1+r)) :
    let n := 1155 * 1201^a * r^b * p^c * q^d
    n < 10^21 → n.Weird → (∀ j ∈ n.properDivisors, j.Deficient) → False := by
  intro n hn hw hf
  obtain ⟨bound,alt⟩ := radical hr hpr hqr hr0 hp hq ha hb hc hd hn
  have big : 1650000000 ≤ 1387155*r := by omega
  have bigS : 1650000000 ≤ S := by omega
  have pl : 1213 ≤ p := by omega
  have bigP := Nat.mul_le_mul big pl
  have endbig := Nat.mul_le_mul bigP (show 1213 ≤ q by omega)
  have qmax : q ≤ 510000000 := by
    by_contra! h
    have := Nat.mul_le_mul bigP h.le
    omega
  have copP := (base_coprime hpr (by omega)).mul_left ((Nat.coprime_primes hr hpr).mpr (by omega))
  have copQ := ((base_coprime hqr (by omega)).mul_left
    ((Nat.coprime_primes hr hqr).mpr (by omega))).mul_left ((Nat.coprime_primes hpr hqr).mpr (by omega))
  have s : sig (1387155*r) = S + 1387155*r := by
    rw [sig_mul (base_coprime hr (by omega)),sig_base,sig_prime hr,sum]
  have near : (2*(1387155*r*p*q)-sig (1387155*r*p*q))*1000000 ≤ 2*(1387155*r*p*q) := by
    unfold n at hw hf
    rcases alt with eq|⟨z,hz,hl,dz,eq⟩
    · have hw' : (1387155*r*p*q).Weird := by rw [eq] at hw; exact hw
      have hs : sig (1387155*r*p*q) = (∑ i ∈ (1387155*r*p*q).properDivisors, i) + 1387155*r*p*q :=
        Nat.sum_divisors_eq_sum_properDivisors_add_self
      have ha : 1387155*r*p*q < ∑ i ∈ (1387155*r*p*q).properDivisors, i := hw'.1
      omega
    · rw [eq] at hw hf
      exact nearby hz dz hl hw (by omega) hf
  have sp : sig (1387155*r*p*q) = 2769408*(1+r)*(1+p)*(1+q) := by
    rw [sig_mul copQ,sig_mul copP,s,sum,sig_prime hpr,sig_prime hqr]
  have pmax := pCap hr0 rfl rfl sp hp hq near
  clear near sp
  obtain ⟨covP,leP,sumP⟩ := extend cov hpr copP (by omega) (by omega) (by omega) s
  have bigPS := Nat.mul_le_mul pl bigS
  obtain ⟨covQ,leQ,sumQ⟩ := extend covP hqr copQ (by omega) leP (by omega) sumP
  exact byExcess covQ hw hf (by omega) leQ sumQ (bridge hr0 hu hp hq pmax)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    (congruence hr hpr hqr hr0 hp hq) alt

set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H1_R2_H3_R1_H2_R1.H1 := by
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
  have ne : n = 1155 * 1201^e4 * 1217^e5 * p^c * q^d := by
    change 3 * (5 * (7 * (11 * (1201^e4 * (1217^e5 * (p^c * (q^d * 1))))))) = _; ring
  rw [ne] at hn hw hf
  exact closeBox (r := 1217) (by norm_num) hpr hqr (by decide) hp hq h4 h5 hc hd (by decide) seed (by decide) hn hw hf
