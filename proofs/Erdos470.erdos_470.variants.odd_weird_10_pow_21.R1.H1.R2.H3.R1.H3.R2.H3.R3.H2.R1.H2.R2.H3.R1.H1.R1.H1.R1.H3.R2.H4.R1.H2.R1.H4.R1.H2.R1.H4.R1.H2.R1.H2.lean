import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H3_R2_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1
/-
Erdős 470, Fang's odd weird number bound (arXiv:2207.12906).
Proof by Astra 6.3 Medium adapting the team's subset-sum lemmas.
We bound the smallest tail prime by applying the geometric series
bound to the four odd prime powers. Three ranges suffice for a fixed
order of the squarefree divisors in the interval argument.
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
set_option maxRecDepth 14000 in
set_option maxHeartbeats 6000000 in
private lemma seed0 (r : ℕ) (hl : 1533 ≤ r) (hh : r ≤ 1585) : covers (1343265*r) (1343265*r) (1338591*r+2681856) 1158 := by
  have patch (u : Finset ℕ) (hu : ∀ i ∈ u, 1155 ≤ i ∧ i ∣ (1343265*r) ∧ i < (3*r)) (t : ℕ)
      (ht : t = (∑ i ∈ u, i)+1149 ∨ ((∑ i ∈ u, i)+3 ≤ t ∧ t ≤ (∑ i ∈ u, i)+1146)) :
      reaches (1343265*r) (3*r) t := by
    obtain ⟨s,hs,he⟩ := small (t-∑ i ∈ u, i) (by omega)
    have hd := disjoint_left.mpr (show ∀ ⦃x⦄, x ∈ s → x ∈ u → False from
      fun x h k => (hs x h).2.not_ge (hu x k).1)
    refine ⟨s ∪ u,?_,?_⟩
    · intro i h
      rcases mem_union.mp h with h|h
      · exact ⟨dvd_trans (hs i h).1 (dvd_mul_of_dvd_left (by decide : 1155 ∣ 1343265) r), (hs i h).2.trans (by omega)⟩
      · exact (hu i h).2
    · rw [sum_union hd, he]; omega
  have h19 : covers (1343265*r) (3*r) (1*r+6956) 1158 := by
    intro t ht
    by_cases e0 : t ≤ 1155+1146
    · apply patch {1155}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl
        exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1155 ∣ 1343265) r),by omega⟩
      · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; right; constructor <;> omega
    by_cases e1 : t ≤ (1*r)+1146
    · apply patch {(1*r)}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl
        exact ⟨by omega, (Nat.mul_dvd_mul_right (by decide : 1 ∣ 1343265) r),by omega⟩
      · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; right; constructor <;> omega
    clear e0
    by_cases e2 : t ≤ 2318+1146
    · apply patch {1155,1163}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1155 ∣ 1343265) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1163 ∣ 1343265) r),by omega⟩
      · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; right; constructor <;> omega
    clear e1
    by_cases e3 : t ≤ (1*r+1163)+1146
    · apply patch {1163,(1*r)}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1163 ∣ 1343265) r),by omega⟩
        · exact ⟨by omega, (Nat.mul_dvd_mul_right (by decide : 1 ∣ 1343265) r),by omega⟩
      · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; right; constructor <;> omega
    clear e2
    by_cases e4 : t ≤ 3489+1146
    · apply patch {3489}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl
        exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 3489 ∣ 1343265) r),by omega⟩
      · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; right; constructor <;> omega
    clear e3
    by_cases e5 : t ≤ (1*r+2318)+1146
    · apply patch {1155,1163,(1*r)}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1155 ∣ 1343265) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1163 ∣ 1343265) r),by omega⟩
        · exact ⟨by omega, (Nat.mul_dvd_mul_right (by decide : 1 ∣ 1343265) r),by omega⟩
      · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; right; constructor <;> omega
    clear e4
    by_cases e6 : t ≤ 4652+1146
    · apply patch {1163,3489}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1163 ∣ 1343265) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 3489 ∣ 1343265) r),by omega⟩
      · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; right; constructor <;> omega
    clear e5
    by_cases e7 : t ≤ (1*r+3489)+1146
    · apply patch {(1*r),3489}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact ⟨by omega, (Nat.mul_dvd_mul_right (by decide : 1 ∣ 1343265) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 3489 ∣ 1343265) r),by omega⟩
      · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; right; constructor <;> omega
    clear e6
    by_cases e8 : t ≤ 5807+1146
    · apply patch {1155,1163,3489}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1155 ∣ 1343265) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1163 ∣ 1343265) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 3489 ∣ 1343265) r),by omega⟩
      · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; right; constructor <;> omega
    clear e7
    by_cases e9 : t ≤ (1*r+4652)+1146
    · apply patch {1163,(1*r),3489}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1163 ∣ 1343265) r),by omega⟩
        · exact ⟨by omega, (Nat.mul_dvd_mul_right (by decide : 1 ∣ 1343265) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 3489 ∣ 1343265) r),by omega⟩
      · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; right; constructor <;> omega
    clear e8
    apply patch {1163,1155,(1*r),3489}
    · intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact ⟨by omega,dvd_mul_of_dvd_left (by decide) _,by omega⟩
      · exact ⟨by omega,dvd_mul_of_dvd_left (by decide) _,by omega⟩
      · exact ⟨by omega,Nat.mul_dvd_mul_right (by decide) r,by omega⟩
      · exact ⟨by omega,dvd_mul_of_dvd_left (by decide) _,by omega⟩
    · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; left; omega
  have h20 : covers (1343265*r) 5815 (4*r+6956) 1158 := by
    have h := addCoin h19 (a := (3*r)) (c := 5815) (Nat.mul_dvd_mul_right (by decide : 3 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (1*r+6956)+(3*r) = (4*r+6956) by omega] at h; exact h
  have h21 : covers (1343265*r) (5*r) (4*r+12771) 1158 := by
    have h := addCoin h20 (a := 5815) (c := (5*r)) (dvd_mul_of_dvd_left (by decide : 5815 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (4*r+6956)+5815 = (4*r+12771) by omega] at h; exact h
  have h22 : covers (1343265*r) 8141 (9*r+12771) 1158 := by
    have h := addCoin h21 (a := (5*r)) (c := 8141) (Nat.mul_dvd_mul_right (by decide : 5 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (4*r+12771)+(5*r) = (9*r+12771) by omega] at h; exact h
  have h23 : covers (1343265*r) (7*r) (9*r+20912) 1158 := by
    have h := addCoin h22 (a := 8141) (c := (7*r)) (dvd_mul_of_dvd_left (by decide : 8141 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (9*r+12771)+8141 = (9*r+20912) by omega] at h; exact h
  have h24 : covers (1343265*r) 12793 (16*r+20912) 1158 := by
    have h := addCoin h23 (a := (7*r)) (c := 12793) (Nat.mul_dvd_mul_right (by decide : 7 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (9*r+20912)+(7*r) = (16*r+20912) by omega] at h; exact h
  have h25 : covers (1343265*r) (11*r) (16*r+33705) 1158 := by
    have h := addCoin h24 (a := 12793) (c := (11*r)) (dvd_mul_of_dvd_left (by decide : 12793 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (16*r+20912)+12793 = (16*r+33705) by omega] at h; exact h
  have h26 : covers (1343265*r) 17445 (27*r+33705) 1158 := by
    have h := addCoin h25 (a := (11*r)) (c := 17445) (Nat.mul_dvd_mul_right (by decide : 11 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (16*r+33705)+(11*r) = (27*r+33705) by omega] at h; exact h
  have h27 : covers (1343265*r) (15*r) (27*r+51150) 1158 := by
    have h := addCoin h26 (a := 17445) (c := (15*r)) (dvd_mul_of_dvd_left (by decide : 17445 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (27*r+33705)+17445 = (27*r+51150) by omega] at h; exact h
  have h28 : covers (1343265*r) 24423 (42*r+51150) 1158 := by
    have h := addCoin h27 (a := (15*r)) (c := 24423) (Nat.mul_dvd_mul_right (by decide : 15 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (27*r+51150)+(15*r) = (42*r+51150) by omega] at h; exact h
  have h29 : covers (1343265*r) (21*r) (42*r+75573) 1158 := by
    have h := addCoin h28 (a := 24423) (c := (21*r)) (dvd_mul_of_dvd_left (by decide : 24423 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (42*r+51150)+24423 = (42*r+75573) by omega] at h; exact h
  have h30 : covers (1343265*r) 38379 (63*r+75573) 1158 := by
    have h := addCoin h29 (a := (21*r)) (c := 38379) (Nat.mul_dvd_mul_right (by decide : 21 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (42*r+75573)+(21*r) = (63*r+75573) by omega] at h; exact h
  have h31 : covers (1343265*r) 40705 (63*r+113952) 1158 := by
    have h := addCoin h30 (a := 38379) (c := 40705) (dvd_mul_of_dvd_left (by decide : 38379 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (63*r+75573)+38379 = (63*r+113952) by omega] at h; exact h
  have h32 : covers (1343265*r) (33*r) (63*r+154657) 1158 := by
    have h := addCoin h31 (a := 40705) (c := (33*r)) (dvd_mul_of_dvd_left (by decide : 40705 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (63*r+113952)+40705 = (63*r+154657) by omega] at h; exact h
  have h33 : covers (1343265*r) (35*r) (96*r+154657) 1158 := by
    have h := addCoin h32 (a := (33*r)) (c := (35*r)) (Nat.mul_dvd_mul_right (by decide : 33 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (63*r+154657)+(33*r) = (96*r+154657) by omega] at h; exact h
  have h34 : covers (1343265*r) 63965 (131*r+154657) 1158 := by
    have h := addCoin h33 (a := (35*r)) (c := 63965) (Nat.mul_dvd_mul_right (by decide : 35 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (96*r+154657)+(35*r) = (131*r+154657) by omega] at h; exact h
  have h35 : covers (1343265*r) (55*r) (131*r+218622) 1158 := by
    have h := addCoin h34 (a := 63965) (c := (55*r)) (dvd_mul_of_dvd_left (by decide : 63965 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (131*r+154657)+63965 = (131*r+218622) by omega] at h; exact h
  have h36 : covers (1343265*r) 89551 (186*r+218622) 1158 := by
    have h := addCoin h35 (a := (55*r)) (c := 89551) (Nat.mul_dvd_mul_right (by decide : 55 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (131*r+218622)+(55*r) = (186*r+218622) by omega] at h; exact h
  have h37 : covers (1343265*r) (77*r) (186*r+308173) 1158 := by
    have h := addCoin h36 (a := 89551) (c := (77*r)) (dvd_mul_of_dvd_left (by decide : 89551 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (186*r+218622)+89551 = (186*r+308173) by omega] at h; exact h
  have h38 : covers (1343265*r) 122115 (263*r+308173) 1158 := by
    have h := addCoin h37 (a := (77*r)) (c := 122115) (Nat.mul_dvd_mul_right (by decide : 77 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (186*r+308173)+(77*r) = (263*r+308173) by omega] at h; exact h
  have h39 : covers (1343265*r) (105*r) (263*r+430288) 1158 := by
    have h := addCoin h38 (a := 122115) (c := (105*r)) (dvd_mul_of_dvd_left (by decide : 122115 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (263*r+308173)+122115 = (263*r+430288) by omega] at h; exact h
  have h40 : covers (1343265*r) 191895 (368*r+430288) 1158 := by
    have h := addCoin h39 (a := (105*r)) (c := 191895) (Nat.mul_dvd_mul_right (by decide : 105 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (263*r+430288)+(105*r) = (368*r+430288) by omega] at h; exact h
  have h41 : covers (1343265*r) (165*r) (368*r+622183) 1158 := by
    have h := addCoin h40 (a := 191895) (c := (165*r)) (dvd_mul_of_dvd_left (by decide : 191895 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (368*r+430288)+191895 = (368*r+622183) by omega] at h; exact h
  have h42 : covers (1343265*r) 268653 (533*r+622183) 1158 := by
    have h := addCoin h41 (a := (165*r)) (c := 268653) (Nat.mul_dvd_mul_right (by decide : 165 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (368*r+622183)+(165*r) = (533*r+622183) by omega] at h; exact h
  have h43 : covers (1343265*r) (231*r) (533*r+890836) 1158 := by
    have h := addCoin h42 (a := 268653) (c := (231*r)) (dvd_mul_of_dvd_left (by decide : 268653 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (533*r+622183)+268653 = (533*r+890836) by omega] at h; exact h
  have h44 : covers (1343265*r) 447755 (764*r+890836) 1158 := by
    have h := addCoin h43 (a := (231*r)) (c := 447755) (Nat.mul_dvd_mul_right (by decide : 231 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (533*r+890836)+(231*r) = (764*r+890836) by omega] at h; exact h
  have h45 : covers (1343265*r) (385*r) (764*r+1338591) 1158 := by
    have h := addCoin h44 (a := 447755) (c := (385*r)) (dvd_mul_of_dvd_left (by decide : 447755 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (764*r+890836)+447755 = (764*r+1338591) by omega] at h; exact h
  have h46 : covers (1343265*r) 1343265 (1149*r+1338591) 1158 := by
    have h := addCoin h45 (a := (385*r)) (c := 1343265) (Nat.mul_dvd_mul_right (by decide : 385 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (764*r+1338591)+(385*r) = (1149*r+1338591) by omega] at h; exact h
  have h47 : covers (1343265*r) (1155*r) (1149*r+2681856) 1158 := by
    have h := addCoin h46 (a := 1343265) (c := (1155*r)) (dvd_mul_of_dvd_left (by decide : 1343265 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (1149*r+1338591)+1343265 = (1149*r+2681856) by omega] at h; exact h
  have h48 : covers (1343265*r) (1163*r) (2304*r+2681856) 1158 := by
    have h := addCoin h47 (a := (1155*r)) (c := (1163*r)) (Nat.mul_dvd_mul_right (by decide : 1155 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (1149*r+2681856)+(1155*r) = (2304*r+2681856) by omega] at h; exact h
  have h49 : covers (1343265*r) (3489*r) (3467*r+2681856) 1158 := by
    have h := addCoin h48 (a := (1163*r)) (c := (3489*r)) (Nat.mul_dvd_mul_right (by decide : 1163 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (2304*r+2681856)+(1163*r) = (3467*r+2681856) by omega] at h; exact h
  have h50 : covers (1343265*r) (5815*r) (6956*r+2681856) 1158 := by
    have h := addCoin h49 (a := (3489*r)) (c := (5815*r)) (Nat.mul_dvd_mul_right (by decide : 3489 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (3467*r+2681856)+(3489*r) = (6956*r+2681856) by omega] at h; exact h
  have h51 : covers (1343265*r) (8141*r) (12771*r+2681856) 1158 := by
    have h := addCoin h50 (a := (5815*r)) (c := (8141*r)) (Nat.mul_dvd_mul_right (by decide : 5815 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (6956*r+2681856)+(5815*r) = (12771*r+2681856) by omega] at h; exact h
  have h52 : covers (1343265*r) (12793*r) (20912*r+2681856) 1158 := by
    have h := addCoin h51 (a := (8141*r)) (c := (12793*r)) (Nat.mul_dvd_mul_right (by decide : 8141 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (12771*r+2681856)+(8141*r) = (20912*r+2681856) by omega] at h; exact h
  have h53 : covers (1343265*r) (17445*r) (33705*r+2681856) 1158 := by
    have h := addCoin h52 (a := (12793*r)) (c := (17445*r)) (Nat.mul_dvd_mul_right (by decide : 12793 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (20912*r+2681856)+(12793*r) = (33705*r+2681856) by omega] at h; exact h
  have h54 : covers (1343265*r) (24423*r) (51150*r+2681856) 1158 := by
    have h := addCoin h53 (a := (17445*r)) (c := (24423*r)) (Nat.mul_dvd_mul_right (by decide : 17445 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (33705*r+2681856)+(17445*r) = (51150*r+2681856) by omega] at h; exact h
  have h55 : covers (1343265*r) (38379*r) (75573*r+2681856) 1158 := by
    have h := addCoin h54 (a := (24423*r)) (c := (38379*r)) (Nat.mul_dvd_mul_right (by decide : 24423 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (51150*r+2681856)+(24423*r) = (75573*r+2681856) by omega] at h; exact h
  have h56 : covers (1343265*r) (40705*r) (113952*r+2681856) 1158 := by
    have h := addCoin h55 (a := (38379*r)) (c := (40705*r)) (Nat.mul_dvd_mul_right (by decide : 38379 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (75573*r+2681856)+(38379*r) = (113952*r+2681856) by omega] at h; exact h
  have h57 : covers (1343265*r) (63965*r) (154657*r+2681856) 1158 := by
    have h := addCoin h56 (a := (40705*r)) (c := (63965*r)) (Nat.mul_dvd_mul_right (by decide : 40705 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (113952*r+2681856)+(40705*r) = (154657*r+2681856) by omega] at h; exact h
  have h58 : covers (1343265*r) (89551*r) (218622*r+2681856) 1158 := by
    have h := addCoin h57 (a := (63965*r)) (c := (89551*r)) (Nat.mul_dvd_mul_right (by decide : 63965 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (154657*r+2681856)+(63965*r) = (218622*r+2681856) by omega] at h; exact h
  have h59 : covers (1343265*r) (122115*r) (308173*r+2681856) 1158 := by
    have h := addCoin h58 (a := (89551*r)) (c := (122115*r)) (Nat.mul_dvd_mul_right (by decide : 89551 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (218622*r+2681856)+(89551*r) = (308173*r+2681856) by omega] at h; exact h
  have h60 : covers (1343265*r) (191895*r) (430288*r+2681856) 1158 := by
    have h := addCoin h59 (a := (122115*r)) (c := (191895*r)) (Nat.mul_dvd_mul_right (by decide : 122115 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (308173*r+2681856)+(122115*r) = (430288*r+2681856) by omega] at h; exact h
  have h61 : covers (1343265*r) (268653*r) (622183*r+2681856) 1158 := by
    have h := addCoin h60 (a := (191895*r)) (c := (268653*r)) (Nat.mul_dvd_mul_right (by decide : 191895 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (430288*r+2681856)+(191895*r) = (622183*r+2681856) by omega] at h; exact h
  have h62 : covers (1343265*r) (447755*r) (890836*r+2681856) 1158 := by
    have h := addCoin h61 (a := (268653*r)) (c := (447755*r)) (Nat.mul_dvd_mul_right (by decide : 268653 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (622183*r+2681856)+(268653*r) = (890836*r+2681856) by omega] at h; exact h
  have h63 : covers (1343265*r) (1343265*r) (1338591*r+2681856) 1158 := by
    have h := addCoin h62 (a := (447755*r)) (c := (1343265*r)) (Nat.mul_dvd_mul_right (by decide : 447755 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (890836*r+2681856)+(447755*r) = (1338591*r+2681856) by omega] at h; exact h
  exact h63
set_option maxRecDepth 14000 in
set_option maxHeartbeats 6000000 in
private lemma seed1 (r : ℕ) (hl : 1586 ≤ r) (hh : r ≤ 1628) : covers (1343265*r) (1343265*r) (1338591*r+2681856) 1158 := by
  have patch (u : Finset ℕ) (hu : ∀ i ∈ u, 1155 ≤ i ∧ i ∣ (1343265*r) ∧ i < (3*r)) (t : ℕ)
      (ht : t = (∑ i ∈ u, i)+1149 ∨ ((∑ i ∈ u, i)+3 ≤ t ∧ t ≤ (∑ i ∈ u, i)+1146)) :
      reaches (1343265*r) (3*r) t := by
    obtain ⟨s,hs,he⟩ := small (t-∑ i ∈ u, i) (by omega)
    have hd := disjoint_left.mpr (show ∀ ⦃x⦄, x ∈ s → x ∈ u → False from
      fun x h k => (hs x h).2.not_ge (hu x k).1)
    refine ⟨s ∪ u,?_,?_⟩
    · intro i h
      rcases mem_union.mp h with h|h
      · exact ⟨dvd_trans (hs i h).1 (dvd_mul_of_dvd_left (by decide : 1155 ∣ 1343265) r), (hs i h).2.trans (by omega)⟩
      · exact (hu i h).2
    · rw [sum_union hd, he]; omega
  have h19 : covers (1343265*r) (3*r) (1*r+6956) 1158 := by
    intro t ht
    by_cases e0 : t ≤ 1155+1146
    · apply patch {1155}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl
        exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1155 ∣ 1343265) r),by omega⟩
      · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; right; constructor <;> omega
    by_cases e1 : t ≤ (1*r)+1146
    · apply patch {(1*r)}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl
        exact ⟨by omega, (Nat.mul_dvd_mul_right (by decide : 1 ∣ 1343265) r),by omega⟩
      · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; right; constructor <;> omega
    clear e0
    by_cases e2 : t ≤ 2318+1146
    · apply patch {1155,1163}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1155 ∣ 1343265) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1163 ∣ 1343265) r),by omega⟩
      · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; right; constructor <;> omega
    clear e1
    by_cases e3 : t ≤ (1*r+1163)+1146
    · apply patch {1163,(1*r)}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1163 ∣ 1343265) r),by omega⟩
        · exact ⟨by omega, (Nat.mul_dvd_mul_right (by decide : 1 ∣ 1343265) r),by omega⟩
      · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; right; constructor <;> omega
    clear e2
    by_cases e4 : t ≤ 3489+1146
    · apply patch {3489}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl
        exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 3489 ∣ 1343265) r),by omega⟩
      · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; right; constructor <;> omega
    clear e3
    by_cases e5 : t ≤ (1*r+2318)+1146
    · apply patch {1155,1163,(1*r)}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1155 ∣ 1343265) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1163 ∣ 1343265) r),by omega⟩
        · exact ⟨by omega, (Nat.mul_dvd_mul_right (by decide : 1 ∣ 1343265) r),by omega⟩
      · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; right; constructor <;> omega
    clear e4
    by_cases e6 : t ≤ 4652+1146
    · apply patch {1163,3489}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1163 ∣ 1343265) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 3489 ∣ 1343265) r),by omega⟩
      · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; right; constructor <;> omega
    clear e5
    by_cases e7 : t ≤ (1*r+3489)+1146
    · apply patch {(1*r),3489}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact ⟨by omega, (Nat.mul_dvd_mul_right (by decide : 1 ∣ 1343265) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 3489 ∣ 1343265) r),by omega⟩
      · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; right; constructor <;> omega
    clear e6
    by_cases e8 : t ≤ 5807+1146
    · apply patch {1155,1163,3489}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1155 ∣ 1343265) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1163 ∣ 1343265) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 3489 ∣ 1343265) r),by omega⟩
      · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; right; constructor <;> omega
    clear e7
    by_cases e9 : t ≤ (1*r+4652)+1146
    · apply patch {1163,(1*r),3489}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1163 ∣ 1343265) r),by omega⟩
        · exact ⟨by omega, (Nat.mul_dvd_mul_right (by decide : 1 ∣ 1343265) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 3489 ∣ 1343265) r),by omega⟩
      · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; right; constructor <;> omega
    clear e8
    apply patch {1163,1155,(1*r),3489}
    · intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact ⟨by omega,dvd_mul_of_dvd_left (by decide) _,by omega⟩
      · exact ⟨by omega,dvd_mul_of_dvd_left (by decide) _,by omega⟩
      · exact ⟨by omega,Nat.mul_dvd_mul_right (by decide) r,by omega⟩
      · exact ⟨by omega,dvd_mul_of_dvd_left (by decide) _,by omega⟩
    · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; left; omega
  have h20 : covers (1343265*r) 5815 (4*r+6956) 1158 := by
    have h := addCoin h19 (a := (3*r)) (c := 5815) (Nat.mul_dvd_mul_right (by decide : 3 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (1*r+6956)+(3*r) = (4*r+6956) by omega] at h; exact h
  have h21 : covers (1343265*r) (5*r) (4*r+12771) 1158 := by
    have h := addCoin h20 (a := 5815) (c := (5*r)) (dvd_mul_of_dvd_left (by decide : 5815 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (4*r+6956)+5815 = (4*r+12771) by omega] at h; exact h
  have h22 : covers (1343265*r) 8141 (9*r+12771) 1158 := by
    have h := addCoin h21 (a := (5*r)) (c := 8141) (Nat.mul_dvd_mul_right (by decide : 5 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (4*r+12771)+(5*r) = (9*r+12771) by omega] at h; exact h
  have h23 : covers (1343265*r) (7*r) (9*r+20912) 1158 := by
    have h := addCoin h22 (a := 8141) (c := (7*r)) (dvd_mul_of_dvd_left (by decide : 8141 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (9*r+12771)+8141 = (9*r+20912) by omega] at h; exact h
  have h24 : covers (1343265*r) 12793 (16*r+20912) 1158 := by
    have h := addCoin h23 (a := (7*r)) (c := 12793) (Nat.mul_dvd_mul_right (by decide : 7 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (9*r+20912)+(7*r) = (16*r+20912) by omega] at h; exact h
  have h25 : covers (1343265*r) 17445 (16*r+33705) 1158 := by
    have h := addCoin h24 (a := 12793) (c := 17445) (dvd_mul_of_dvd_left (by decide : 12793 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (16*r+20912)+12793 = (16*r+33705) by omega] at h; exact h
  have h26 : covers (1343265*r) (11*r) (16*r+51150) 1158 := by
    have h := addCoin h25 (a := 17445) (c := (11*r)) (dvd_mul_of_dvd_left (by decide : 17445 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (16*r+33705)+17445 = (16*r+51150) by omega] at h; exact h
  have h27 : covers (1343265*r) (15*r) (27*r+51150) 1158 := by
    have h := addCoin h26 (a := (11*r)) (c := (15*r)) (Nat.mul_dvd_mul_right (by decide : 11 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (16*r+51150)+(11*r) = (27*r+51150) by omega] at h; exact h
  have h28 : covers (1343265*r) 24423 (42*r+51150) 1158 := by
    have h := addCoin h27 (a := (15*r)) (c := 24423) (Nat.mul_dvd_mul_right (by decide : 15 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (27*r+51150)+(15*r) = (42*r+51150) by omega] at h; exact h
  have h29 : covers (1343265*r) (21*r) (42*r+75573) 1158 := by
    have h := addCoin h28 (a := 24423) (c := (21*r)) (dvd_mul_of_dvd_left (by decide : 24423 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (42*r+51150)+24423 = (42*r+75573) by omega] at h; exact h
  have h30 : covers (1343265*r) 38379 (63*r+75573) 1158 := by
    have h := addCoin h29 (a := (21*r)) (c := 38379) (Nat.mul_dvd_mul_right (by decide : 21 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (42*r+75573)+(21*r) = (63*r+75573) by omega] at h; exact h
  have h31 : covers (1343265*r) 40705 (63*r+113952) 1158 := by
    have h := addCoin h30 (a := 38379) (c := 40705) (dvd_mul_of_dvd_left (by decide : 38379 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (63*r+75573)+38379 = (63*r+113952) by omega] at h; exact h
  have h32 : covers (1343265*r) (33*r) (63*r+154657) 1158 := by
    have h := addCoin h31 (a := 40705) (c := (33*r)) (dvd_mul_of_dvd_left (by decide : 40705 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (63*r+113952)+40705 = (63*r+154657) by omega] at h; exact h
  have h33 : covers (1343265*r) (35*r) (96*r+154657) 1158 := by
    have h := addCoin h32 (a := (33*r)) (c := (35*r)) (Nat.mul_dvd_mul_right (by decide : 33 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (63*r+154657)+(33*r) = (96*r+154657) by omega] at h; exact h
  have h34 : covers (1343265*r) 63965 (131*r+154657) 1158 := by
    have h := addCoin h33 (a := (35*r)) (c := 63965) (Nat.mul_dvd_mul_right (by decide : 35 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (96*r+154657)+(35*r) = (131*r+154657) by omega] at h; exact h
  have h35 : covers (1343265*r) (55*r) (131*r+218622) 1158 := by
    have h := addCoin h34 (a := 63965) (c := (55*r)) (dvd_mul_of_dvd_left (by decide : 63965 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (131*r+154657)+63965 = (131*r+218622) by omega] at h; exact h
  have h36 : covers (1343265*r) 89551 (186*r+218622) 1158 := by
    have h := addCoin h35 (a := (55*r)) (c := 89551) (Nat.mul_dvd_mul_right (by decide : 55 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (131*r+218622)+(55*r) = (186*r+218622) by omega] at h; exact h
  have h37 : covers (1343265*r) 122115 (186*r+308173) 1158 := by
    have h := addCoin h36 (a := 89551) (c := 122115) (dvd_mul_of_dvd_left (by decide : 89551 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (186*r+218622)+89551 = (186*r+308173) by omega] at h; exact h
  have h38 : covers (1343265*r) (77*r) (186*r+430288) 1158 := by
    have h := addCoin h37 (a := 122115) (c := (77*r)) (dvd_mul_of_dvd_left (by decide : 122115 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (186*r+308173)+122115 = (186*r+430288) by omega] at h; exact h
  have h39 : covers (1343265*r) (105*r) (263*r+430288) 1158 := by
    have h := addCoin h38 (a := (77*r)) (c := (105*r)) (Nat.mul_dvd_mul_right (by decide : 77 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (186*r+430288)+(77*r) = (263*r+430288) by omega] at h; exact h
  have h40 : covers (1343265*r) 191895 (368*r+430288) 1158 := by
    have h := addCoin h39 (a := (105*r)) (c := 191895) (Nat.mul_dvd_mul_right (by decide : 105 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (263*r+430288)+(105*r) = (368*r+430288) by omega] at h; exact h
  have h41 : covers (1343265*r) (165*r) (368*r+622183) 1158 := by
    have h := addCoin h40 (a := 191895) (c := (165*r)) (dvd_mul_of_dvd_left (by decide : 191895 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (368*r+430288)+191895 = (368*r+622183) by omega] at h; exact h
  have h42 : covers (1343265*r) 268653 (533*r+622183) 1158 := by
    have h := addCoin h41 (a := (165*r)) (c := 268653) (Nat.mul_dvd_mul_right (by decide : 165 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (368*r+622183)+(165*r) = (533*r+622183) by omega] at h; exact h
  have h43 : covers (1343265*r) (231*r) (533*r+890836) 1158 := by
    have h := addCoin h42 (a := 268653) (c := (231*r)) (dvd_mul_of_dvd_left (by decide : 268653 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (533*r+622183)+268653 = (533*r+890836) by omega] at h; exact h
  have h44 : covers (1343265*r) 447755 (764*r+890836) 1158 := by
    have h := addCoin h43 (a := (231*r)) (c := 447755) (Nat.mul_dvd_mul_right (by decide : 231 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (533*r+890836)+(231*r) = (764*r+890836) by omega] at h; exact h
  have h45 : covers (1343265*r) (385*r) (764*r+1338591) 1158 := by
    have h := addCoin h44 (a := 447755) (c := (385*r)) (dvd_mul_of_dvd_left (by decide : 447755 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (764*r+890836)+447755 = (764*r+1338591) by omega] at h; exact h
  have h46 : covers (1343265*r) 1343265 (1149*r+1338591) 1158 := by
    have h := addCoin h45 (a := (385*r)) (c := 1343265) (Nat.mul_dvd_mul_right (by decide : 385 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (764*r+1338591)+(385*r) = (1149*r+1338591) by omega] at h; exact h
  have h47 : covers (1343265*r) (1155*r) (1149*r+2681856) 1158 := by
    have h := addCoin h46 (a := 1343265) (c := (1155*r)) (dvd_mul_of_dvd_left (by decide : 1343265 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (1149*r+1338591)+1343265 = (1149*r+2681856) by omega] at h; exact h
  have h48 : covers (1343265*r) (1163*r) (2304*r+2681856) 1158 := by
    have h := addCoin h47 (a := (1155*r)) (c := (1163*r)) (Nat.mul_dvd_mul_right (by decide : 1155 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (1149*r+2681856)+(1155*r) = (2304*r+2681856) by omega] at h; exact h
  have h49 : covers (1343265*r) (3489*r) (3467*r+2681856) 1158 := by
    have h := addCoin h48 (a := (1163*r)) (c := (3489*r)) (Nat.mul_dvd_mul_right (by decide : 1163 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (2304*r+2681856)+(1163*r) = (3467*r+2681856) by omega] at h; exact h
  have h50 : covers (1343265*r) (5815*r) (6956*r+2681856) 1158 := by
    have h := addCoin h49 (a := (3489*r)) (c := (5815*r)) (Nat.mul_dvd_mul_right (by decide : 3489 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (3467*r+2681856)+(3489*r) = (6956*r+2681856) by omega] at h; exact h
  have h51 : covers (1343265*r) (8141*r) (12771*r+2681856) 1158 := by
    have h := addCoin h50 (a := (5815*r)) (c := (8141*r)) (Nat.mul_dvd_mul_right (by decide : 5815 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (6956*r+2681856)+(5815*r) = (12771*r+2681856) by omega] at h; exact h
  have h52 : covers (1343265*r) (12793*r) (20912*r+2681856) 1158 := by
    have h := addCoin h51 (a := (8141*r)) (c := (12793*r)) (Nat.mul_dvd_mul_right (by decide : 8141 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (12771*r+2681856)+(8141*r) = (20912*r+2681856) by omega] at h; exact h
  have h53 : covers (1343265*r) (17445*r) (33705*r+2681856) 1158 := by
    have h := addCoin h52 (a := (12793*r)) (c := (17445*r)) (Nat.mul_dvd_mul_right (by decide : 12793 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (20912*r+2681856)+(12793*r) = (33705*r+2681856) by omega] at h; exact h
  have h54 : covers (1343265*r) (24423*r) (51150*r+2681856) 1158 := by
    have h := addCoin h53 (a := (17445*r)) (c := (24423*r)) (Nat.mul_dvd_mul_right (by decide : 17445 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (33705*r+2681856)+(17445*r) = (51150*r+2681856) by omega] at h; exact h
  have h55 : covers (1343265*r) (38379*r) (75573*r+2681856) 1158 := by
    have h := addCoin h54 (a := (24423*r)) (c := (38379*r)) (Nat.mul_dvd_mul_right (by decide : 24423 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (51150*r+2681856)+(24423*r) = (75573*r+2681856) by omega] at h; exact h
  have h56 : covers (1343265*r) (40705*r) (113952*r+2681856) 1158 := by
    have h := addCoin h55 (a := (38379*r)) (c := (40705*r)) (Nat.mul_dvd_mul_right (by decide : 38379 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (75573*r+2681856)+(38379*r) = (113952*r+2681856) by omega] at h; exact h
  have h57 : covers (1343265*r) (63965*r) (154657*r+2681856) 1158 := by
    have h := addCoin h56 (a := (40705*r)) (c := (63965*r)) (Nat.mul_dvd_mul_right (by decide : 40705 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (113952*r+2681856)+(40705*r) = (154657*r+2681856) by omega] at h; exact h
  have h58 : covers (1343265*r) (89551*r) (218622*r+2681856) 1158 := by
    have h := addCoin h57 (a := (63965*r)) (c := (89551*r)) (Nat.mul_dvd_mul_right (by decide : 63965 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (154657*r+2681856)+(63965*r) = (218622*r+2681856) by omega] at h; exact h
  have h59 : covers (1343265*r) (122115*r) (308173*r+2681856) 1158 := by
    have h := addCoin h58 (a := (89551*r)) (c := (122115*r)) (Nat.mul_dvd_mul_right (by decide : 89551 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (218622*r+2681856)+(89551*r) = (308173*r+2681856) by omega] at h; exact h
  have h60 : covers (1343265*r) (191895*r) (430288*r+2681856) 1158 := by
    have h := addCoin h59 (a := (122115*r)) (c := (191895*r)) (Nat.mul_dvd_mul_right (by decide : 122115 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (308173*r+2681856)+(122115*r) = (430288*r+2681856) by omega] at h; exact h
  have h61 : covers (1343265*r) (268653*r) (622183*r+2681856) 1158 := by
    have h := addCoin h60 (a := (191895*r)) (c := (268653*r)) (Nat.mul_dvd_mul_right (by decide : 191895 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (430288*r+2681856)+(191895*r) = (622183*r+2681856) by omega] at h; exact h
  have h62 : covers (1343265*r) (447755*r) (890836*r+2681856) 1158 := by
    have h := addCoin h61 (a := (268653*r)) (c := (447755*r)) (Nat.mul_dvd_mul_right (by decide : 268653 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (622183*r+2681856)+(268653*r) = (890836*r+2681856) by omega] at h; exact h
  have h63 : covers (1343265*r) (1343265*r) (1338591*r+2681856) 1158 := by
    have h := addCoin h62 (a := (447755*r)) (c := (1343265*r)) (Nat.mul_dvd_mul_right (by decide : 447755 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (890836*r+2681856)+(447755*r) = (1338591*r+2681856) by omega] at h; exact h
  exact h63
set_option maxRecDepth 14000 in
set_option maxHeartbeats 6000000 in
private lemma seed2 (r : ℕ) (hl : 1629 ≤ r) (hh : r ≤ 1724) : covers (1343265*r) (1343265*r) (1338591*r+2681856) 1158 := by
  have patch (u : Finset ℕ) (hu : ∀ i ∈ u, 1155 ≤ i ∧ i ∣ (1343265*r) ∧ i < (3*r)) (t : ℕ)
      (ht : t = (∑ i ∈ u, i)+1149 ∨ ((∑ i ∈ u, i)+3 ≤ t ∧ t ≤ (∑ i ∈ u, i)+1146)) :
      reaches (1343265*r) (3*r) t := by
    obtain ⟨s,hs,he⟩ := small (t-∑ i ∈ u, i) (by omega)
    have hd := disjoint_left.mpr (show ∀ ⦃x⦄, x ∈ s → x ∈ u → False from
      fun x h k => (hs x h).2.not_ge (hu x k).1)
    refine ⟨s ∪ u,?_,?_⟩
    · intro i h
      rcases mem_union.mp h with h|h
      · exact ⟨dvd_trans (hs i h).1 (dvd_mul_of_dvd_left (by decide : 1155 ∣ 1343265) r), (hs i h).2.trans (by omega)⟩
      · exact (hu i h).2
    · rw [sum_union hd, he]; omega
  have h19 : covers (1343265*r) (3*r) (1*r+6956) 1158 := by
    intro t ht
    by_cases e0 : t ≤ 1155+1146
    · apply patch {1155}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl
        exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1155 ∣ 1343265) r),by omega⟩
      · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; right; constructor <;> omega
    by_cases e1 : t ≤ (1*r)+1146
    · apply patch {(1*r)}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl
        exact ⟨by omega, (Nat.mul_dvd_mul_right (by decide : 1 ∣ 1343265) r),by omega⟩
      · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; right; constructor <;> omega
    clear e0
    by_cases e2 : t ≤ 2318+1146
    · apply patch {1155,1163}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1155 ∣ 1343265) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1163 ∣ 1343265) r),by omega⟩
      · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; right; constructor <;> omega
    clear e1
    by_cases e3 : t ≤ (1*r+1163)+1146
    · apply patch {1163,(1*r)}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1163 ∣ 1343265) r),by omega⟩
        · exact ⟨by omega, (Nat.mul_dvd_mul_right (by decide : 1 ∣ 1343265) r),by omega⟩
      · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; right; constructor <;> omega
    clear e2
    by_cases e4 : t ≤ 3489+1146
    · apply patch {3489}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl
        exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 3489 ∣ 1343265) r),by omega⟩
      · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; right; constructor <;> omega
    clear e3
    by_cases e5 : t ≤ (1*r+2318)+1146
    · apply patch {1155,1163,(1*r)}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1155 ∣ 1343265) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1163 ∣ 1343265) r),by omega⟩
        · exact ⟨by omega, (Nat.mul_dvd_mul_right (by decide : 1 ∣ 1343265) r),by omega⟩
      · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; right; constructor <;> omega
    clear e4
    by_cases e6 : t ≤ 4652+1146
    · apply patch {1163,3489}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1163 ∣ 1343265) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 3489 ∣ 1343265) r),by omega⟩
      · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; right; constructor <;> omega
    clear e5
    by_cases e7 : t ≤ (1*r+3489)+1146
    · apply patch {(1*r),3489}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact ⟨by omega, (Nat.mul_dvd_mul_right (by decide : 1 ∣ 1343265) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 3489 ∣ 1343265) r),by omega⟩
      · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; right; constructor <;> omega
    clear e6
    by_cases e8 : t ≤ 5807+1146
    · apply patch {1155,1163,3489}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1155 ∣ 1343265) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1163 ∣ 1343265) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 3489 ∣ 1343265) r),by omega⟩
      · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; right; constructor <;> omega
    clear e7
    by_cases e9 : t ≤ (1*r+4652)+1146
    · apply patch {1163,(1*r),3489}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1163 ∣ 1343265) r),by omega⟩
        · exact ⟨by omega, (Nat.mul_dvd_mul_right (by decide : 1 ∣ 1343265) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 3489 ∣ 1343265) r),by omega⟩
      · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; right; constructor <;> omega
    clear e8
    apply patch {1163,1155,(1*r),3489}
    · intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact ⟨by omega,dvd_mul_of_dvd_left (by decide) _,by omega⟩
      · exact ⟨by omega,dvd_mul_of_dvd_left (by decide) _,by omega⟩
      · exact ⟨by omega,Nat.mul_dvd_mul_right (by decide) r,by omega⟩
      · exact ⟨by omega,dvd_mul_of_dvd_left (by decide) _,by omega⟩
    · simp (disch := simp only [mem_insert,mem_singleton] <;> omega) only [sum_insert,sum_singleton]; left; omega
  have h20 : covers (1343265*r) 5815 (4*r+6956) 1158 := by
    have h := addCoin h19 (a := (3*r)) (c := 5815) (Nat.mul_dvd_mul_right (by decide : 3 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (1*r+6956)+(3*r) = (4*r+6956) by omega] at h; exact h
  have h21 : covers (1343265*r) 8141 (4*r+12771) 1158 := by
    have h := addCoin h20 (a := 5815) (c := 8141) (dvd_mul_of_dvd_left (by decide : 5815 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (4*r+6956)+5815 = (4*r+12771) by omega] at h; exact h
  have h22 : covers (1343265*r) (5*r) (4*r+20912) 1158 := by
    have h := addCoin h21 (a := 8141) (c := (5*r)) (dvd_mul_of_dvd_left (by decide : 8141 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (4*r+12771)+8141 = (4*r+20912) by omega] at h; exact h
  have h23 : covers (1343265*r) (7*r) (9*r+20912) 1158 := by
    have h := addCoin h22 (a := (5*r)) (c := (7*r)) (Nat.mul_dvd_mul_right (by decide : 5 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (4*r+20912)+(5*r) = (9*r+20912) by omega] at h; exact h
  have h24 : covers (1343265*r) 12793 (16*r+20912) 1158 := by
    have h := addCoin h23 (a := (7*r)) (c := 12793) (Nat.mul_dvd_mul_right (by decide : 7 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (9*r+20912)+(7*r) = (16*r+20912) by omega] at h; exact h
  have h25 : covers (1343265*r) 17445 (16*r+33705) 1158 := by
    have h := addCoin h24 (a := 12793) (c := 17445) (dvd_mul_of_dvd_left (by decide : 12793 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (16*r+20912)+12793 = (16*r+33705) by omega] at h; exact h
  have h26 : covers (1343265*r) (11*r) (16*r+51150) 1158 := by
    have h := addCoin h25 (a := 17445) (c := (11*r)) (dvd_mul_of_dvd_left (by decide : 17445 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (16*r+33705)+17445 = (16*r+51150) by omega] at h; exact h
  have h27 : covers (1343265*r) 24423 (27*r+51150) 1158 := by
    have h := addCoin h26 (a := (11*r)) (c := 24423) (Nat.mul_dvd_mul_right (by decide : 11 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (16*r+51150)+(11*r) = (27*r+51150) by omega] at h; exact h
  have h28 : covers (1343265*r) (15*r) (27*r+75573) 1158 := by
    have h := addCoin h27 (a := 24423) (c := (15*r)) (dvd_mul_of_dvd_left (by decide : 24423 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (27*r+51150)+24423 = (27*r+75573) by omega] at h; exact h
  have h29 : covers (1343265*r) (21*r) (42*r+75573) 1158 := by
    have h := addCoin h28 (a := (15*r)) (c := (21*r)) (Nat.mul_dvd_mul_right (by decide : 15 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (27*r+75573)+(15*r) = (42*r+75573) by omega] at h; exact h
  have h30 : covers (1343265*r) 38379 (63*r+75573) 1158 := by
    have h := addCoin h29 (a := (21*r)) (c := 38379) (Nat.mul_dvd_mul_right (by decide : 21 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (42*r+75573)+(21*r) = (63*r+75573) by omega] at h; exact h
  have h31 : covers (1343265*r) 40705 (63*r+113952) 1158 := by
    have h := addCoin h30 (a := 38379) (c := 40705) (dvd_mul_of_dvd_left (by decide : 38379 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (63*r+75573)+38379 = (63*r+113952) by omega] at h; exact h
  have h32 : covers (1343265*r) (33*r) (63*r+154657) 1158 := by
    have h := addCoin h31 (a := 40705) (c := (33*r)) (dvd_mul_of_dvd_left (by decide : 40705 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (63*r+113952)+40705 = (63*r+154657) by omega] at h; exact h
  have h33 : covers (1343265*r) (35*r) (96*r+154657) 1158 := by
    have h := addCoin h32 (a := (33*r)) (c := (35*r)) (Nat.mul_dvd_mul_right (by decide : 33 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (63*r+154657)+(33*r) = (96*r+154657) by omega] at h; exact h
  have h34 : covers (1343265*r) 63965 (131*r+154657) 1158 := by
    have h := addCoin h33 (a := (35*r)) (c := 63965) (Nat.mul_dvd_mul_right (by decide : 35 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (96*r+154657)+(35*r) = (131*r+154657) by omega] at h; exact h
  have h35 : covers (1343265*r) 89551 (131*r+218622) 1158 := by
    have h := addCoin h34 (a := 63965) (c := 89551) (dvd_mul_of_dvd_left (by decide : 63965 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (131*r+154657)+63965 = (131*r+218622) by omega] at h; exact h
  have h36 : covers (1343265*r) (55*r) (131*r+308173) 1158 := by
    have h := addCoin h35 (a := 89551) (c := (55*r)) (dvd_mul_of_dvd_left (by decide : 89551 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (131*r+218622)+89551 = (131*r+308173) by omega] at h; exact h
  have h37 : covers (1343265*r) 122115 (186*r+308173) 1158 := by
    have h := addCoin h36 (a := (55*r)) (c := 122115) (Nat.mul_dvd_mul_right (by decide : 55 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (131*r+308173)+(55*r) = (186*r+308173) by omega] at h; exact h
  have h38 : covers (1343265*r) (77*r) (186*r+430288) 1158 := by
    have h := addCoin h37 (a := 122115) (c := (77*r)) (dvd_mul_of_dvd_left (by decide : 122115 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (186*r+308173)+122115 = (186*r+430288) by omega] at h; exact h
  have h39 : covers (1343265*r) (105*r) (263*r+430288) 1158 := by
    have h := addCoin h38 (a := (77*r)) (c := (105*r)) (Nat.mul_dvd_mul_right (by decide : 77 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (186*r+430288)+(77*r) = (263*r+430288) by omega] at h; exact h
  have h40 : covers (1343265*r) 191895 (368*r+430288) 1158 := by
    have h := addCoin h39 (a := (105*r)) (c := 191895) (Nat.mul_dvd_mul_right (by decide : 105 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (263*r+430288)+(105*r) = (368*r+430288) by omega] at h; exact h
  have h41 : covers (1343265*r) 268653 (368*r+622183) 1158 := by
    have h := addCoin h40 (a := 191895) (c := 268653) (dvd_mul_of_dvd_left (by decide : 191895 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (368*r+430288)+191895 = (368*r+622183) by omega] at h; exact h
  have h42 : covers (1343265*r) (165*r) (368*r+890836) 1158 := by
    have h := addCoin h41 (a := 268653) (c := (165*r)) (dvd_mul_of_dvd_left (by decide : 268653 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (368*r+622183)+268653 = (368*r+890836) by omega] at h; exact h
  have h43 : covers (1343265*r) (231*r) (533*r+890836) 1158 := by
    have h := addCoin h42 (a := (165*r)) (c := (231*r)) (Nat.mul_dvd_mul_right (by decide : 165 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (368*r+890836)+(165*r) = (533*r+890836) by omega] at h; exact h
  have h44 : covers (1343265*r) 447755 (764*r+890836) 1158 := by
    have h := addCoin h43 (a := (231*r)) (c := 447755) (Nat.mul_dvd_mul_right (by decide : 231 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (533*r+890836)+(231*r) = (764*r+890836) by omega] at h; exact h
  have h45 : covers (1343265*r) (385*r) (764*r+1338591) 1158 := by
    have h := addCoin h44 (a := 447755) (c := (385*r)) (dvd_mul_of_dvd_left (by decide : 447755 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (764*r+890836)+447755 = (764*r+1338591) by omega] at h; exact h
  have h46 : covers (1343265*r) 1343265 (1149*r+1338591) 1158 := by
    have h := addCoin h45 (a := (385*r)) (c := 1343265) (Nat.mul_dvd_mul_right (by decide : 385 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (764*r+1338591)+(385*r) = (1149*r+1338591) by omega] at h; exact h
  have h47 : covers (1343265*r) (1155*r) (1149*r+2681856) 1158 := by
    have h := addCoin h46 (a := 1343265) (c := (1155*r)) (dvd_mul_of_dvd_left (by decide : 1343265 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (1149*r+1338591)+1343265 = (1149*r+2681856) by omega] at h; exact h
  have h48 : covers (1343265*r) (1163*r) (2304*r+2681856) 1158 := by
    have h := addCoin h47 (a := (1155*r)) (c := (1163*r)) (Nat.mul_dvd_mul_right (by decide : 1155 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (1149*r+2681856)+(1155*r) = (2304*r+2681856) by omega] at h; exact h
  have h49 : covers (1343265*r) (3489*r) (3467*r+2681856) 1158 := by
    have h := addCoin h48 (a := (1163*r)) (c := (3489*r)) (Nat.mul_dvd_mul_right (by decide : 1163 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (2304*r+2681856)+(1163*r) = (3467*r+2681856) by omega] at h; exact h
  have h50 : covers (1343265*r) (5815*r) (6956*r+2681856) 1158 := by
    have h := addCoin h49 (a := (3489*r)) (c := (5815*r)) (Nat.mul_dvd_mul_right (by decide : 3489 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (3467*r+2681856)+(3489*r) = (6956*r+2681856) by omega] at h; exact h
  have h51 : covers (1343265*r) (8141*r) (12771*r+2681856) 1158 := by
    have h := addCoin h50 (a := (5815*r)) (c := (8141*r)) (Nat.mul_dvd_mul_right (by decide : 5815 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (6956*r+2681856)+(5815*r) = (12771*r+2681856) by omega] at h; exact h
  have h52 : covers (1343265*r) (12793*r) (20912*r+2681856) 1158 := by
    have h := addCoin h51 (a := (8141*r)) (c := (12793*r)) (Nat.mul_dvd_mul_right (by decide : 8141 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (12771*r+2681856)+(8141*r) = (20912*r+2681856) by omega] at h; exact h
  have h53 : covers (1343265*r) (17445*r) (33705*r+2681856) 1158 := by
    have h := addCoin h52 (a := (12793*r)) (c := (17445*r)) (Nat.mul_dvd_mul_right (by decide : 12793 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (20912*r+2681856)+(12793*r) = (33705*r+2681856) by omega] at h; exact h
  have h54 : covers (1343265*r) (24423*r) (51150*r+2681856) 1158 := by
    have h := addCoin h53 (a := (17445*r)) (c := (24423*r)) (Nat.mul_dvd_mul_right (by decide : 17445 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (33705*r+2681856)+(17445*r) = (51150*r+2681856) by omega] at h; exact h
  have h55 : covers (1343265*r) (38379*r) (75573*r+2681856) 1158 := by
    have h := addCoin h54 (a := (24423*r)) (c := (38379*r)) (Nat.mul_dvd_mul_right (by decide : 24423 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (51150*r+2681856)+(24423*r) = (75573*r+2681856) by omega] at h; exact h
  have h56 : covers (1343265*r) (40705*r) (113952*r+2681856) 1158 := by
    have h := addCoin h55 (a := (38379*r)) (c := (40705*r)) (Nat.mul_dvd_mul_right (by decide : 38379 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (75573*r+2681856)+(38379*r) = (113952*r+2681856) by omega] at h; exact h
  have h57 : covers (1343265*r) (63965*r) (154657*r+2681856) 1158 := by
    have h := addCoin h56 (a := (40705*r)) (c := (63965*r)) (Nat.mul_dvd_mul_right (by decide : 40705 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (113952*r+2681856)+(40705*r) = (154657*r+2681856) by omega] at h; exact h
  have h58 : covers (1343265*r) (89551*r) (218622*r+2681856) 1158 := by
    have h := addCoin h57 (a := (63965*r)) (c := (89551*r)) (Nat.mul_dvd_mul_right (by decide : 63965 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (154657*r+2681856)+(63965*r) = (218622*r+2681856) by omega] at h; exact h
  have h59 : covers (1343265*r) (122115*r) (308173*r+2681856) 1158 := by
    have h := addCoin h58 (a := (89551*r)) (c := (122115*r)) (Nat.mul_dvd_mul_right (by decide : 89551 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (218622*r+2681856)+(89551*r) = (308173*r+2681856) by omega] at h; exact h
  have h60 : covers (1343265*r) (191895*r) (430288*r+2681856) 1158 := by
    have h := addCoin h59 (a := (122115*r)) (c := (191895*r)) (Nat.mul_dvd_mul_right (by decide : 122115 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (308173*r+2681856)+(122115*r) = (430288*r+2681856) by omega] at h; exact h
  have h61 : covers (1343265*r) (268653*r) (622183*r+2681856) 1158 := by
    have h := addCoin h60 (a := (191895*r)) (c := (268653*r)) (Nat.mul_dvd_mul_right (by decide : 191895 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (430288*r+2681856)+(191895*r) = (622183*r+2681856) by omega] at h; exact h
  have h62 : covers (1343265*r) (447755*r) (890836*r+2681856) 1158 := by
    have h := addCoin h61 (a := (268653*r)) (c := (447755*r)) (Nat.mul_dvd_mul_right (by decide : 268653 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (622183*r+2681856)+(268653*r) = (890836*r+2681856) by omega] at h; exact h
  have h63 : covers (1343265*r) (1343265*r) (1338591*r+2681856) 1158 := by
    have h := addCoin h62 (a := (447755*r)) (c := (1343265*r)) (Nat.mul_dvd_mul_right (by decide : 447755 ∣ 1343265) r) le_rfl (by omega) (by omega)
    rw [show (890836*r+2681856)+(447755*r) = (1338591*r+2681856) by omega] at h; exact h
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
    (hnl : 1155 < N) (d0 : 1343265 ∣ N)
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
    exact ⟨s, fun i hi => ⟨dvd_trans (hs _ hi).1 (dvd_trans (by decide : 1155 ∣ 1343265) d0),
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
    (d0 : 1343265 ∣ N) (div : 12 ∣ sig n ∧ Odd n ∧ 3 ∣ n)
    (alt : n = N ∨ ∃ p : ℕ, p.Prime ∧ 1163 ≤ p ∧ p ∣ N ∧ n = N*p) : False := by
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
    (hr0 : 1165 ≤ r) (hp : r+2 ≤ p) (hq : p+2 ≤ q)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hn : 1155 * 1163^a * r^b * p^c * q^d < 10^21) :
    let N := 1343265 * r * p * q
    let n := 1155 * 1163^a * r^b * p^c * q^d
    N < 10^21 ∧ (n = N ∨ ∃ t : ℕ, t.Prime ∧ 1163 ≤ t ∧ t ∣ N ∧ n = N*t) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  dsimp only
  let N := 1343265*r*p*q
  have Npos : 0 < N := by dsimp [N]; have := hr.pos; have := hpr.pos; have := hqr.pos; positivity
  have bound : N * 1163^(i+j+k+l) < 10^21 := by
    refine lt_of_le_of_lt ?_ hn
    rw [pow_add, pow_add, pow_add]
    have h := Nat.mul_le_mul_left N
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (1163^i)
        (Nat.pow_le_pow_left (show 1163 ≤ r by omega) j))
        (Nat.pow_le_pow_left (show 1163 ≤ p by omega) k))
        (Nat.pow_le_pow_left (show 1163 ≤ q by omega) l))
    apply h.trans
    dsimp [N]; simp only [pow_succ]; exact le_of_eq (by ring)
  refine ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_right N (by positivity)) bound,?_⟩
  have total : i+j+k+l < 2 := by
    by_contra! ht
    have minN : 1343265*1165*1165*1165 ≤ N :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr0) (by omega)) (by omega)
    have bad := Nat.mul_le_mul minN (Nat.pow_le_pow_right (by decide : 0<1163) ht)
    omega
  have modes : (i=0 ∧ j=0 ∧ k=0 ∧ l=0) ∨ (i=1 ∧ j=0 ∧ k=0 ∧ l=0) ∨
      (i=0 ∧ j=1 ∧ k=0 ∧ l=0) ∨ (i=0 ∧ j=0 ∧ k=1 ∧ l=0) ∨
      (i=0 ∧ j=0 ∧ k=0 ∧ l=1) := by omega
  rcases modes with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · left; ring
  · right; refine ⟨1163,by norm_num,le_rfl,?_,by ring⟩
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _
  · right; exact ⟨r,hr,by omega,dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _,by ring⟩
  · right; exact ⟨p,hpr,by omega,dvd_mul_of_dvd_left (dvd_mul_left _ _) _,by ring⟩
  · right; exact ⟨q,hqr,by omega,dvd_mul_left _ _,by ring⟩

private lemma sig_base : sig 1343265 = 2681856 := by
  change sig (3*5*7*11*1163) = _
  rw [sig_mul (a:=3*5*7*11) (b:=1163) (by decide),
      sig_mul (a:=3*5*7) (b:=11) (by decide), sig_mul (a:=3*5) (b:=7) (by decide),
      sig_mul (a:=3) (b:=5) (by decide), sig_prime (by norm_num : Nat.Prime 3),
      sig_prime (by norm_num : Nat.Prime 5), sig_prime (by norm_num : Nat.Prime 7),
      sig_prime (by norm_num : Nat.Prime 11), sig_prime (by norm_num : Nat.Prime 1163)]

private lemma base_coprime {p : ℕ} (hp : p.Prime) (h : 1163 < p) : Nat.Coprime 1343265 p := by
  change Nat.Coprime (3*5*7*11*1163) p
  simp only [Nat.coprime_mul_iff_left]
  exact ⟨⟨⟨⟨(Nat.coprime_primes (by decide) hp).mpr (by omega),
    (Nat.coprime_primes (by decide) hp).mpr (by omega)⟩,
    (Nat.coprime_primes (by decide) hp).mpr (by omega)⟩,
    (Nat.coprime_primes (by decide) hp).mpr (by omega)⟩,
    (Nat.coprime_primes (by norm_num) hp).mpr (by omega)⟩

private lemma congruence {r p q a b c d : ℕ} (hr : r.Prime) (hpr : p.Prime) (hqr : q.Prime)
    (hr0 : 1165 ≤ r) (hp : r+2 ≤ p) (hq : p+2 ≤ q) :
    let n := 1155 * 1163^a * r^b * p^c * q^d
    12 ∣ sig n ∧ Odd n ∧ 3 ∣ n := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · have eq : 1155 * 1163^a * r^b * p^c * q^d = 11 * (105 * 1163^a * r^b * p^c * q^d) := by ring
    have h11 : Nat.Prime 11 := by decide
    have cop : Nat.Coprime 11 (105 * 1163^a * r^b * p^c * q^d) := by
      simp only [Nat.coprime_mul_iff_right]
      exact ⟨⟨⟨⟨by decide, (show Nat.Coprime 11 1163 by decide).pow_right a⟩,
        ((Nat.coprime_primes h11 hr).mpr (by omega)).pow_right b⟩,
        ((Nat.coprime_primes h11 hpr).mpr (by omega)).pow_right c⟩,
        ((Nat.coprime_primes h11 hqr).mpr (by omega)).pow_right d⟩
    rw [eq,sig_mul cop,sig_prime h11]
    exact dvd_mul_right _ _
  · exact ((((show Odd (1155 : ℕ) from ⟨577,rfl⟩).mul ((show Odd (1163 : ℕ) from ⟨581,rfl⟩).pow)).mul
      ((hr.odd_of_ne_two (by omega)).pow)).mul ((hpr.odd_of_ne_two (by omega)).pow)).mul
      ((hqr.odd_of_ne_two (by omega)).pow)
  · exact ⟨385 * 1163^a * r^b * p^c * q^d,by ring⟩

private lemma closeBox {r p q a b c d S : ℕ}
    (hr : r.Prime) (hpr : p.Prime) (hqr : q.Prime)
    (hr0 : 1165 ≤ r) (hp : r+2 ≤ p) (hq : p+2 ≤ q)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (cov : covers (1343265*r) (1343265*r) S 1158)
    (sum : S + 1343265*r = 2681856*(1+r)) :
    let n := 1155 * 1163^a * r^b * p^c * q^d
    n < 10^21 → n.Weird → (∀ j ∈ n.properDivisors, j.Deficient) → False := by
  intro n hn hw hf
  obtain ⟨bound,alt⟩ := radical hr hpr hqr hr0 hp hq ha hb hc hd hn
  have big : 1500000000 ≤ 1343265*r := by omega
  have bigS : 1500000000 ≤ S := by omega
  have pl : 1165 ≤ p := by omega
  have bigP := Nat.mul_le_mul big pl
  have endbig := Nat.mul_le_mul bigP (show 1165 ≤ q by omega)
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
  have s : sig (1343265*r) = S + 1343265*r := by
    rw [sig_mul (base_coprime hr (by omega)),sig_base,sig_prime hr,sum]
  obtain ⟨covP,leP,sumP⟩ := extend cov hpr copP (by omega) (by omega) (by omega) s
  have bigPS := Nat.mul_le_mul pl bigS
  obtain ⟨covQ,leQ,sumQ⟩ := extend covP hqr copQ (by omega) leP (by omega) sumP
  exact byExcess covQ hw hf (by omega) leQ sumQ
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    (congruence hr hpr hqr hr0 hp hq) alt
private def geomSum (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => geomSum x e + x^(e+1)

private lemma geomEq (x e : ℕ) : x*geomSum x e+1 = geomSum x e+x*x^e := by
  induction e with
  | zero => simp [geomSum,add_comm]
  | succ e ih =>
    rw [geomSum,pow_succ]
    nlinarith only [ih]

private lemma geomBig (x e : ℕ) : x^e ≤ geomSum x e := by
  cases e with
  | zero => simp [geomSum]
  | succ e => rw [geomSum]; omega

private lemma sigSum {x : ℕ} (X : x.Prime) (e : ℕ) : sig (x^e) = geomSum x e := by
  unfold sig
  rw [Nat.sum_divisors_prime_pow (f:=fun i => i) X]
  induction e with
  | zero => simp [geomSum]
  | succ e ih => rw [Finset.sum_range_succ,ih,geomSum]

private lemma geomRate {x u : ℕ} (h : u+1 ≤ x) (e : ℕ) :
    u*geomSum x e ≤ (u+1)*x^e := by
  have aux := Nat.mul_le_mul_left (x-(u+1)) (geomBig x e)
  have t := Nat.sub_add_cancel h
  nlinarith only [geomEq x e,aux,congrArg (fun i => i*geomSum x e) t,congrArg (fun i => i*x^e) t]


private lemma threshold {r p q a b c d : ℕ} (hr : r.Prime) (hp : p.Prime) (hq : q.Prime)
    (rp : r+2 ≤ p) (pq : p+2 ≤ q) (hw : (1155*1163^a*r^b*p^c*q^d).Weird) : r < 1725 := by
  by_contra! h
  have X : Nat.Prime 1163 := by norm_num
  have co {z : ℕ} (Z : z.Prime) (hz : 1725 ≤ z) : Nat.Coprime (1155*1163^a) z := by
    have e := base_coprime Z (by omega)
    change Nat.Coprime (1155*1163) z at e
    rw [Nat.coprime_mul_iff_left] at e
    exact e.1.mul_left (e.2.pow_left _)
  have eq : sig (1155*1163^a*r^b*p^c*q^d) =
      2304 * geomSum 1163 a * geomSum r b * geomSum p c * geomSum q d := by
    have cr := co hr h
    have cp := (co hp (by omega)).mul_left (((Nat.coprime_primes hr hp).mpr (by omega)).pow_left b)
    have cq := ((co hq (by omega)).mul_left (((Nat.coprime_primes hr hq).mpr (by omega)).pow_left b)).mul_left
      (((Nat.coprime_primes hp hq).mpr (by omega)).pow_left c)
    have bs : sig 1155 = 2304 := by
      change sig (3*5*7*11) = _
      rw [sig_mul (a:=3*5*7) (b:=11) (by decide), sig_mul (a:=3*5) (b:=7) (by decide),
          sig_mul (a:=3) (b:=5) (by decide), sig_prime (by norm_num : Nat.Prime 3),
          sig_prime (by norm_num : Nat.Prime 5), sig_prime (by norm_num : Nat.Prime 7),
          sig_prime (by norm_num : Nat.Prime 11)]
    rw [sig_mul (cq.pow_right _),sig_mul (cp.pow_right _),sig_mul (cr.pow_right _),
      sig_mul ((show Nat.Coprime 1155 1163 by decide).pow_right _),bs,sigSum X,sigSum hr,sigSum hp,sigSum hq]
  have big : 2*(1155*1163^a*r^b*p^c*q^d) < 2304 * geomSum 1163 a * geomSum r b * geomSum p c * geomSum q d := by
    rw [←eq]
    let n := 1155*1163^a*r^b*p^c*q^d
    have up : n < ∑ x ∈ n.properDivisors, x := hw.1
    change 2*n < sig n
    unfold sig; rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]; omega
  have low := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (geomRate (show 1162+1≤1163 by decide) a)
    (geomRate (show 1724+1≤r by omega) b))
    (geomRate (show 1724+1≤p by omega) c))
    (geomRate (show 1724+1≤q by omega) d)
  nlinarith only [big,low,Nat.zero_le (1163^a*r^b*p^c*q^d)]

set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H3_R2_H4_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro xs ys h ord
  obtain ⟨⟨r,e5⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp h.2.2
  have hs0 := h.1
  have ht := h.2.1
  obtain ⟨⟨v0, e0⟩, _, ⟨_, rfl, h0, g0⟩, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hs0
  obtain ⟨⟨v1, e1⟩, _, ⟨_, rfl, h1, g1⟩, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨v2, e2⟩, _, ⟨_, rfl, h2, g2⟩, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨v3, e3⟩, _, ⟨_, rfl, h3, g3⟩, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨v4, e4⟩, _, ⟨_, rfl, h4, g4⟩, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain rfl := List.forall₂_nil_left_iff.mp hs5
  obtain ⟨⟨p, c⟩, _, rfl, hl2⟩ := List.length_eq_succ_iff.mp hl1
  obtain ⟨⟨q, d⟩, _, rfl, hl3⟩ := List.length_eq_succ_iff.mp hl2
  obtain rfl := List.length_eq_zero_iff.mp hl3
  simp only [List.foldr_cons, List.foldr_nil] at ht
  rcases ht with ⟨hr0,_,hr,_,h5,hp, _, hpr, _, hc, hq, _, hqr, _, hd, _⟩
  have eq0 : 1 = e0 := g0 rfl
  have eq1 : 1 = e1 := g1 rfl
  have eq2 : 1 = e2 := g2 rfl
  have eq3 : 1 = e3 := g3 rfl
  subst e0 e1 e2 e3
  intro n hn hw hf
  have ne : n = 1155 * 1163^e4 * r^e5 * p^c * q^d := by
    change 3 * (5 * (7 * (11 * (1163^e4 * (r^e5 * (p^c * (q^d * 1))))))) = _; ring
  rw [ne] at hn hw hf
  have lh := threshold hr hpr hqr hp hq hw
  by_cases sub0 : r < 1586
  ·   exact closeBox hr hpr hqr (by omega) hp hq h4 h5 hc hd (seed0 r (by omega) (by omega)) (by omega) hn hw hf
  by_cases sub1 : r < 1629
  ·   exact closeBox hr hpr hqr (by omega) hp hq h4 h5 hc hd (seed1 r (by omega) (by omega)) (by omega) hn hw hf
  exact closeBox hr hpr hqr (by omega) hp hq h4 h5 hc hd (seed2 r (by omega) (by omega)) (by omega) hn hw hf
