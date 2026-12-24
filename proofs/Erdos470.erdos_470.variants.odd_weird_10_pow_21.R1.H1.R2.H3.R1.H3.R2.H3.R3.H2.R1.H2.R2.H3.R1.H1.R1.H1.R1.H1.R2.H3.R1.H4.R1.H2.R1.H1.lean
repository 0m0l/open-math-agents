import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R2_H3_R1_H4_R1_H2_R1
/-
Erdős 470, Fang's odd weird number bound (arXiv:2207.12906).
Proof by Astra 6.3 Medium adapting the team's subset-sum lemmas.
The given terminal case covers the range starting at 1473. For smaller
primes r starting at 1369, the order of the 64 squarefree divisors of
1155·1151·r stays fixed. Their subset sums cover a central interval by
a single argument linear in r. Extending twice and bounding the excess
even in the one repeated prime case rules out weirdness.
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

private lemma small : covers 1155 1151 1149 3 := by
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
  have h15 : covers 1155 1151 1149 3 := addCoin h14 (a := 385) (by decide) (by decide) (by decide) (by decide)
  exact h15
set_option maxRecDepth 4000 in
set_option maxHeartbeats 6000000 in
private lemma seed (r : ℕ) (hl : 1369 ≤ r) (hh : r ≤ 1472) : covers (1329405*r) (1329405*r) (1324803*r+2654208) 1154 := by
  have patch (u : Finset ℕ) (hu : ∀ i ∈ u, 1151 ≤ i ∧ i ∣ (1329405*r) ∧ i < (3*r)) (t : ℕ)
      (ht : t = (∑ i ∈ u, i)+1149 ∨ ((∑ i ∈ u, i)+3 ≤ t ∧ t ≤ (∑ i ∈ u, i)+1146)) :
      reaches (1329405*r) (3*r) t := by
    obtain ⟨s,hs,he⟩ := small (t-∑ i ∈ u, i) (by omega)
    have hd := disjoint_left.mpr (show ∀ ⦃x⦄, x ∈ s → x ∈ u → False from
      fun x h k => (hs x h).2.not_ge (hu x k).1)
    refine ⟨s ∪ u,?_,?_⟩
    · intro i h
      rcases mem_union.mp h with h|h
      · exact ⟨dvd_trans (hs i h).1 (dvd_mul_of_dvd_left (by decide : 1155 ∣ 1329405) r), (hs i h).2.trans (by omega)⟩
      · exact (hu i h).2
    · rw [sum_union hd, he]; omega
  have h19 : covers (1329405*r) (3*r) (1*r+6908) 1154 := by
    intro t ht
    by_cases e0 : t ≤ 1151+1146
    · apply patch {1151}
      · intro i hi
        simp only [mem_singleton] at hi
        rcases hi with rfl
        exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1151 ∣ 1329405) r),by omega⟩
      · rw [sum_singleton]; omega
    by_cases e1 : t ≤ (1*r)+1146
    · apply patch {(1*r)}
      · intro i hi
        simp only [mem_singleton] at hi
        rcases hi with rfl
        exact ⟨by omega, (Nat.mul_dvd_mul_right (by decide : 1 ∣ 1329405) r),by omega⟩
      · rw [sum_singleton]; omega
    by_cases e2 : t ≤ 2306+1146
    · apply patch {1151,1155}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1151 ∣ 1329405) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1155 ∣ 1329405) r),by omega⟩
      · rw [sum_insert (by simp only [mem_singleton] <;> omega : 1151 ∉ ({1155} : Finset ℕ)), sum_singleton]; omega
    by_cases e3 : t ≤ (1*r+1155)+1146
    · apply patch {1155,(1*r)}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1155 ∣ 1329405) r),by omega⟩
        · exact ⟨by omega, (Nat.mul_dvd_mul_right (by decide : 1 ∣ 1329405) r),by omega⟩
      · rw [sum_insert (by simp only [mem_singleton] <;> omega : 1155 ∉ ({(1*r)} : Finset ℕ)), sum_singleton]; omega
    by_cases e4 : t ≤ 3453+1146
    · apply patch {3453}
      · intro i hi
        simp only [mem_singleton] at hi
        rcases hi with rfl
        exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 3453 ∣ 1329405) r),by omega⟩
      · rw [sum_singleton]; omega
    by_cases e5 : t ≤ (1*r+2306)+1146
    · apply patch {1151,1155,(1*r)}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1151 ∣ 1329405) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1155 ∣ 1329405) r),by omega⟩
        · exact ⟨by omega, (Nat.mul_dvd_mul_right (by decide : 1 ∣ 1329405) r),by omega⟩
      · clear e0 e1 e2
        have value : (∑ i ∈ ({1151,1155,(1*r)} : Finset ℕ), i) = 1*r+2306 := by
          rw [sum_insert (by simp only [mem_insert,mem_singleton] <;> omega : 1151 ∉ ({1155,(1*r)} : Finset ℕ)), sum_insert (by simp only [mem_singleton] <;> omega : 1155 ∉ ({(1*r)} : Finset ℕ)), sum_singleton]
          ring
        rw [value]; omega
    by_cases e6 : t ≤ 4608+1146
    · apply patch {1155,3453}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1155 ∣ 1329405) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 3453 ∣ 1329405) r),by omega⟩
      · rw [sum_insert (by simp only [mem_singleton] <;> omega : 1155 ∉ ({3453} : Finset ℕ)), sum_singleton]; omega
    by_cases e7 : t ≤ (1*r+3453)+1146
    · apply patch {(1*r),3453}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact ⟨by omega, (Nat.mul_dvd_mul_right (by decide : 1 ∣ 1329405) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 3453 ∣ 1329405) r),by omega⟩
      · rw [sum_insert (by simp only [mem_singleton] <;> omega : (1*r) ∉ ({3453} : Finset ℕ)), sum_singleton]; omega
    by_cases e8 : t ≤ 5759+1146
    · apply patch {1151,1155,3453}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1151 ∣ 1329405) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1155 ∣ 1329405) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 3453 ∣ 1329405) r),by omega⟩
      · clear e0 e1 e2
        rw [sum_insert (by simp only [mem_insert,mem_singleton] <;> omega : 1151 ∉ ({1155,3453} : Finset ℕ)), sum_insert (by simp only [mem_singleton] <;> omega : 1155 ∉ ({3453} : Finset ℕ)), sum_singleton]; omega
    by_cases e9 : t ≤ (1*r+4608)+1146
    · apply patch {1155,(1*r),3453}
      · intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl | rfl
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 1155 ∣ 1329405) r),by omega⟩
        · exact ⟨by omega, (Nat.mul_dvd_mul_right (by decide : 1 ∣ 1329405) r),by omega⟩
        · exact ⟨by omega, (dvd_mul_of_dvd_left (by decide : 3453 ∣ 1329405) r),by omega⟩
      · clear e0 e1 e2
        have value : (∑ i ∈ ({1155,(1*r),3453} : Finset ℕ), i) = 1*r+4608 := by
          rw [sum_insert (by simp only [mem_insert,mem_singleton] <;> omega : 1155 ∉ ({(1*r),3453} : Finset ℕ)), sum_insert (by simp only [mem_singleton] <;> omega : (1*r) ∉ ({3453} : Finset ℕ)), sum_singleton]
          ring
        rw [value]; omega
    apply patch {1151,1155,(1*r),3453}
    · intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl
      · exact ⟨by omega,dvd_mul_of_dvd_left (by decide) _,by omega⟩
      · exact ⟨by omega,dvd_mul_of_dvd_left (by decide) _,by omega⟩
      · exact ⟨by omega,Nat.mul_dvd_mul_right (by decide) r,by omega⟩
      · exact ⟨by omega,dvd_mul_of_dvd_left (by decide) _,by omega⟩
    · clear e0 e1 e2
      have value : (∑ i ∈ ({1151,1155,(1*r),3453} : Finset ℕ), i) = 1*r+5759 := by
        rw [sum_insert (by simp only [mem_insert,mem_singleton] <;> omega : 1151 ∉ ({1155,(1*r),3453} : Finset ℕ)), sum_insert (by simp only [mem_insert,mem_singleton] <;> omega : 1155 ∉ ({(1*r),3453} : Finset ℕ)), sum_insert (by simp only [mem_singleton] <;> omega : (1*r) ∉ ({3453} : Finset ℕ)), sum_singleton]
        ring
      rw [value]; omega
  have h20 : covers (1329405*r) 5755 (4*r+6908) 1154 := by
    have h := addCoin h19 (a := (3*r)) (c := 5755) (Nat.mul_dvd_mul_right (by decide : 3 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (1*r+6908)+(3*r) = (4*r+6908) by omega] at h; exact h
  have h21 : covers (1329405*r) (5*r) (4*r+12663) 1154 := by
    have h := addCoin h20 (a := 5755) (c := (5*r)) (dvd_mul_of_dvd_left (by decide : 5755 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (4*r+6908)+5755 = (4*r+12663) by omega] at h; exact h
  have h22 : covers (1329405*r) 8057 (9*r+12663) 1154 := by
    have h := addCoin h21 (a := (5*r)) (c := 8057) (Nat.mul_dvd_mul_right (by decide : 5 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (4*r+12663)+(5*r) = (9*r+12663) by omega] at h; exact h
  have h23 : covers (1329405*r) (7*r) (9*r+20720) 1154 := by
    have h := addCoin h22 (a := 8057) (c := (7*r)) (dvd_mul_of_dvd_left (by decide : 8057 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (9*r+12663)+8057 = (9*r+20720) by omega] at h; exact h
  have h24 : covers (1329405*r) 12661 (16*r+20720) 1154 := by
    have h := addCoin h23 (a := (7*r)) (c := 12661) (Nat.mul_dvd_mul_right (by decide : 7 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (9*r+20720)+(7*r) = (16*r+20720) by omega] at h; exact h
  have h25 : covers (1329405*r) (11*r) (16*r+33381) 1154 := by
    have h := addCoin h24 (a := 12661) (c := (11*r)) (dvd_mul_of_dvd_left (by decide : 12661 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (16*r+20720)+12661 = (16*r+33381) by omega] at h; exact h
  have h26 : covers (1329405*r) 17265 (27*r+33381) 1154 := by
    have h := addCoin h25 (a := (11*r)) (c := 17265) (Nat.mul_dvd_mul_right (by decide : 11 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (16*r+33381)+(11*r) = (27*r+33381) by omega] at h; exact h
  have h27 : covers (1329405*r) (15*r) (27*r+50646) 1154 := by
    have h := addCoin h26 (a := 17265) (c := (15*r)) (dvd_mul_of_dvd_left (by decide : 17265 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (27*r+33381)+17265 = (27*r+50646) by omega] at h; exact h
  have h28 : covers (1329405*r) 24171 (42*r+50646) 1154 := by
    have h := addCoin h27 (a := (15*r)) (c := 24171) (Nat.mul_dvd_mul_right (by decide : 15 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (27*r+50646)+(15*r) = (42*r+50646) by omega] at h; exact h
  have h29 : covers (1329405*r) (21*r) (42*r+74817) 1154 := by
    have h := addCoin h28 (a := 24171) (c := (21*r)) (dvd_mul_of_dvd_left (by decide : 24171 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (42*r+50646)+24171 = (42*r+74817) by omega] at h; exact h
  have h30 : covers (1329405*r) 37983 (63*r+74817) 1154 := by
    have h := addCoin h29 (a := (21*r)) (c := 37983) (Nat.mul_dvd_mul_right (by decide : 21 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (42*r+74817)+(21*r) = (63*r+74817) by omega] at h; exact h
  have h31 : covers (1329405*r) 40285 (63*r+112800) 1154 := by
    have h := addCoin h30 (a := 37983) (c := 40285) (dvd_mul_of_dvd_left (by decide : 37983 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (63*r+74817)+37983 = (63*r+112800) by omega] at h; exact h
  have h32 : covers (1329405*r) (33*r) (63*r+153085) 1154 := by
    have h := addCoin h31 (a := 40285) (c := (33*r)) (dvd_mul_of_dvd_left (by decide : 40285 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (63*r+112800)+40285 = (63*r+153085) by omega] at h; exact h
  have h33 : covers (1329405*r) (35*r) (96*r+153085) 1154 := by
    have h := addCoin h32 (a := (33*r)) (c := (35*r)) (Nat.mul_dvd_mul_right (by decide : 33 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (63*r+153085)+(33*r) = (96*r+153085) by omega] at h; exact h
  have h34 : covers (1329405*r) 63305 (131*r+153085) 1154 := by
    have h := addCoin h33 (a := (35*r)) (c := 63305) (Nat.mul_dvd_mul_right (by decide : 35 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (96*r+153085)+(35*r) = (131*r+153085) by omega] at h; exact h
  have h35 : covers (1329405*r) (55*r) (131*r+216390) 1154 := by
    have h := addCoin h34 (a := 63305) (c := (55*r)) (dvd_mul_of_dvd_left (by decide : 63305 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (131*r+153085)+63305 = (131*r+216390) by omega] at h; exact h
  have h36 : covers (1329405*r) 88627 (186*r+216390) 1154 := by
    have h := addCoin h35 (a := (55*r)) (c := 88627) (Nat.mul_dvd_mul_right (by decide : 55 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (131*r+216390)+(55*r) = (186*r+216390) by omega] at h; exact h
  have h37 : covers (1329405*r) (77*r) (186*r+305017) 1154 := by
    have h := addCoin h36 (a := 88627) (c := (77*r)) (dvd_mul_of_dvd_left (by decide : 88627 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (186*r+216390)+88627 = (186*r+305017) by omega] at h; exact h
  have h38 : covers (1329405*r) 120855 (263*r+305017) 1154 := by
    have h := addCoin h37 (a := (77*r)) (c := 120855) (Nat.mul_dvd_mul_right (by decide : 77 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (186*r+305017)+(77*r) = (263*r+305017) by omega] at h; exact h
  have h39 : covers (1329405*r) (105*r) (263*r+425872) 1154 := by
    have h := addCoin h38 (a := 120855) (c := (105*r)) (dvd_mul_of_dvd_left (by decide : 120855 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (263*r+305017)+120855 = (263*r+425872) by omega] at h; exact h
  have h40 : covers (1329405*r) 189915 (368*r+425872) 1154 := by
    have h := addCoin h39 (a := (105*r)) (c := 189915) (Nat.mul_dvd_mul_right (by decide : 105 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (263*r+425872)+(105*r) = (368*r+425872) by omega] at h; exact h
  have h41 : covers (1329405*r) (165*r) (368*r+615787) 1154 := by
    have h := addCoin h40 (a := 189915) (c := (165*r)) (dvd_mul_of_dvd_left (by decide : 189915 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (368*r+425872)+189915 = (368*r+615787) by omega] at h; exact h
  have h42 : covers (1329405*r) 265881 (533*r+615787) 1154 := by
    have h := addCoin h41 (a := (165*r)) (c := 265881) (Nat.mul_dvd_mul_right (by decide : 165 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (368*r+615787)+(165*r) = (533*r+615787) by omega] at h; exact h
  have h43 : covers (1329405*r) (231*r) (533*r+881668) 1154 := by
    have h := addCoin h42 (a := 265881) (c := (231*r)) (dvd_mul_of_dvd_left (by decide : 265881 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (533*r+615787)+265881 = (533*r+881668) by omega] at h; exact h
  have h44 : covers (1329405*r) 443135 (764*r+881668) 1154 := by
    have h := addCoin h43 (a := (231*r)) (c := 443135) (Nat.mul_dvd_mul_right (by decide : 231 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (533*r+881668)+(231*r) = (764*r+881668) by omega] at h; exact h
  have h45 : covers (1329405*r) (385*r) (764*r+1324803) 1154 := by
    have h := addCoin h44 (a := 443135) (c := (385*r)) (dvd_mul_of_dvd_left (by decide : 443135 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (764*r+881668)+443135 = (764*r+1324803) by omega] at h; exact h
  have h46 : covers (1329405*r) 1329405 (1149*r+1324803) 1154 := by
    have h := addCoin h45 (a := (385*r)) (c := 1329405) (Nat.mul_dvd_mul_right (by decide : 385 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (764*r+1324803)+(385*r) = (1149*r+1324803) by omega] at h; exact h
  have h47 : covers (1329405*r) (1151*r) (1149*r+2654208) 1154 := by
    have h := addCoin h46 (a := 1329405) (c := (1151*r)) (dvd_mul_of_dvd_left (by decide : 1329405 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (1149*r+1324803)+1329405 = (1149*r+2654208) by omega] at h; exact h
  have h48 : covers (1329405*r) (1155*r) (2300*r+2654208) 1154 := by
    have h := addCoin h47 (a := (1151*r)) (c := (1155*r)) (Nat.mul_dvd_mul_right (by decide : 1151 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (1149*r+2654208)+(1151*r) = (2300*r+2654208) by omega] at h; exact h
  have h49 : covers (1329405*r) (3453*r) (3455*r+2654208) 1154 := by
    have h := addCoin h48 (a := (1155*r)) (c := (3453*r)) (Nat.mul_dvd_mul_right (by decide : 1155 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (2300*r+2654208)+(1155*r) = (3455*r+2654208) by omega] at h; exact h
  have h50 : covers (1329405*r) (5755*r) (6908*r+2654208) 1154 := by
    have h := addCoin h49 (a := (3453*r)) (c := (5755*r)) (Nat.mul_dvd_mul_right (by decide : 3453 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (3455*r+2654208)+(3453*r) = (6908*r+2654208) by omega] at h; exact h
  have h51 : covers (1329405*r) (8057*r) (12663*r+2654208) 1154 := by
    have h := addCoin h50 (a := (5755*r)) (c := (8057*r)) (Nat.mul_dvd_mul_right (by decide : 5755 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (6908*r+2654208)+(5755*r) = (12663*r+2654208) by omega] at h; exact h
  have h52 : covers (1329405*r) (12661*r) (20720*r+2654208) 1154 := by
    have h := addCoin h51 (a := (8057*r)) (c := (12661*r)) (Nat.mul_dvd_mul_right (by decide : 8057 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (12663*r+2654208)+(8057*r) = (20720*r+2654208) by omega] at h; exact h
  have h53 : covers (1329405*r) (17265*r) (33381*r+2654208) 1154 := by
    have h := addCoin h52 (a := (12661*r)) (c := (17265*r)) (Nat.mul_dvd_mul_right (by decide : 12661 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (20720*r+2654208)+(12661*r) = (33381*r+2654208) by omega] at h; exact h
  have h54 : covers (1329405*r) (24171*r) (50646*r+2654208) 1154 := by
    have h := addCoin h53 (a := (17265*r)) (c := (24171*r)) (Nat.mul_dvd_mul_right (by decide : 17265 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (33381*r+2654208)+(17265*r) = (50646*r+2654208) by omega] at h; exact h
  have h55 : covers (1329405*r) (37983*r) (74817*r+2654208) 1154 := by
    have h := addCoin h54 (a := (24171*r)) (c := (37983*r)) (Nat.mul_dvd_mul_right (by decide : 24171 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (50646*r+2654208)+(24171*r) = (74817*r+2654208) by omega] at h; exact h
  have h56 : covers (1329405*r) (40285*r) (112800*r+2654208) 1154 := by
    have h := addCoin h55 (a := (37983*r)) (c := (40285*r)) (Nat.mul_dvd_mul_right (by decide : 37983 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (74817*r+2654208)+(37983*r) = (112800*r+2654208) by omega] at h; exact h
  have h57 : covers (1329405*r) (63305*r) (153085*r+2654208) 1154 := by
    have h := addCoin h56 (a := (40285*r)) (c := (63305*r)) (Nat.mul_dvd_mul_right (by decide : 40285 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (112800*r+2654208)+(40285*r) = (153085*r+2654208) by omega] at h; exact h
  have h58 : covers (1329405*r) (88627*r) (216390*r+2654208) 1154 := by
    have h := addCoin h57 (a := (63305*r)) (c := (88627*r)) (Nat.mul_dvd_mul_right (by decide : 63305 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (153085*r+2654208)+(63305*r) = (216390*r+2654208) by omega] at h; exact h
  have h59 : covers (1329405*r) (120855*r) (305017*r+2654208) 1154 := by
    have h := addCoin h58 (a := (88627*r)) (c := (120855*r)) (Nat.mul_dvd_mul_right (by decide : 88627 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (216390*r+2654208)+(88627*r) = (305017*r+2654208) by omega] at h; exact h
  have h60 : covers (1329405*r) (189915*r) (425872*r+2654208) 1154 := by
    have h := addCoin h59 (a := (120855*r)) (c := (189915*r)) (Nat.mul_dvd_mul_right (by decide : 120855 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (305017*r+2654208)+(120855*r) = (425872*r+2654208) by omega] at h; exact h
  have h61 : covers (1329405*r) (265881*r) (615787*r+2654208) 1154 := by
    have h := addCoin h60 (a := (189915*r)) (c := (265881*r)) (Nat.mul_dvd_mul_right (by decide : 189915 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (425872*r+2654208)+(189915*r) = (615787*r+2654208) by omega] at h; exact h
  have h62 : covers (1329405*r) (443135*r) (881668*r+2654208) 1154 := by
    have h := addCoin h61 (a := (265881*r)) (c := (443135*r)) (Nat.mul_dvd_mul_right (by decide : 265881 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (615787*r+2654208)+(265881*r) = (881668*r+2654208) by omega] at h; exact h
  have h63 : covers (1329405*r) (1329405*r) (1324803*r+2654208) 1154 := by
    have h := addCoin h62 (a := (443135*r)) (c := (1329405*r)) (Nat.mul_dvd_mul_right (by decide : 443135 ∣ 1329405) r) le_rfl (by omega) (by omega)
    rw [show (881668*r+2654208)+(443135*r) = (1324803*r+2654208) by omega] at h; exact h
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
    (hnl : 1151 < N) (d0 : 1329405 ∣ N)
    (cover : covers N N S 1154) (small : covers 1155 1151 1149 3)
    (div : 6 ∣ sig n - 2*n) (bound : sig n - 2*n + 1154 ≤ S) : False := by
  let t := sig n - 2*n
  have hsum : sig n = (∑ i ∈ n.properDivisors, i) + n :=
    Nat.sum_divisors_eq_sum_properDivisors_add_self
  have hab : n < ∑ i ∈ n.properDivisors, i := hw.1
  have tp : 0 < t := by unfold t; omega
  have rep : reaches N N t := by
    by_cases hl : 1154 ≤ t
    · exact cover t (.inr ⟨hl,bound⟩)
    have h6 : 6 ∣ t := div
    by_cases hm : t = 1152
    · rw [hm]
      exact ⟨{1,1151}, by
        intro i hi
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact ⟨one_dvd _,by omega⟩
        · exact ⟨dvd_trans (by decide : 1151 ∣ 1329405) d0,hnl⟩,by decide⟩
    obtain ⟨s,hs,he⟩ := small t (.inr (by omega))
    exact ⟨s, fun i hi => ⟨dvd_trans (hs _ hi).1 (dvd_trans (by decide : 1155 ∣ 1329405) d0),
      (hs _ hi).2.trans hnl⟩,he⟩
  obtain ⟨s,hs,he⟩ := rep
  have sub : s ⊆ n.properDivisors := fun i hi => Nat.mem_properDivisors.mpr
    ⟨dvd_trans (hs i hi).1 D, (hs i hi).2.trans_le (Nat.le_of_dvd hn D)⟩
  refine hw.2 ⟨hn,n.properDivisors \ s,sdiff_subset,?_⟩
  have := sum_sdiff sub (f := fun x => x)
  change ∑ i ∈ s, i = sig n - 2*n at he
  omega

private lemma byExcess {N S n : ℕ} (cov : covers N N S 1154) (hw : n.Weird)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (large : 10000 ≤ N) (lower : N ≤ 2*S) (sn : sig N = S + N)
    (d0 : 1329405 ∣ N) (div : 6 ∣ sig n - 2*n)
    (alt : n = N ∨ ∃ p : ℕ, p.Prime ∧ 1151 ≤ p ∧ p ∣ N ∧ n = N*p) : False := by
  rcases alt with rfl|⟨p,hp,hl,dp,rfl⟩
  · exact conclude hw (by omega) (dvd_refl _) (by omega) d0 cov small div (by omega)
  · have hv := excess_bound hp dp (by omega) hd
    have := Nat.mul_le_mul_left (sig (N*p) - 2*(N*p)) hl
    exact conclude hw (Nat.mul_pos (by omega) hp.pos) (dvd_mul_right _ _)
      (by omega) d0 cov small div (by omega)

private lemma extend {N S p : ℕ} (cov : covers N N S 1154) (hp : p.Prime)
    (hc : N.Coprime p) (hn : 10000 ≤ N) (hl : N ≤ 2*S)
    (wide : p * 1154 + 2308 ≤ S) (sn : sig N = S+N) :
    covers (N*p) (N*p) (S+p*S+N) 1154 ∧ N*p ≤ 2*(S+p*S+N) ∧
    sig (N*p) = S+p*S+N+N*p := by
  have h := Nat.mul_le_mul_right S hp.two_le
  have hh := Nat.mul_le_mul_right p hl
  rw [show 2*S*p=2*(p*S) by ring] at hh
  refine ⟨grow cov hp.one_lt hc (by decide) wide (by omega), by omega,?_⟩
  rw [sig_mul hc, sn, sig_prime hp]
  ring

private lemma radical {r p q a b c d : ℕ}
    (hr : r.Prime) (hpr : p.Prime) (hqr : q.Prime)
    (hr0 : 1153 ≤ r) (hp : r+2 ≤ p) (hq : p+2 ≤ q)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (hn : 1155 * 1151^a * r^b * p^c * q^d < 10^21) :
    let N := 1329405 * r * p * q
    let n := 1155 * 1151^a * r^b * p^c * q^d
    N < 10^21 ∧ (n = N ∨ ∃ t : ℕ, t.Prime ∧ 1151 ≤ t ∧ t ∣ N ∧ n = N*t) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  dsimp only
  let N := 1329405*r*p*q
  have Npos : 0 < N := by dsimp [N]; have := hr.pos; have := hpr.pos; have := hqr.pos; positivity
  have bound : N * 1151^(i+j+k+l) < 10^21 := by
    refine lt_of_le_of_lt ?_ hn
    rw [pow_add, pow_add, pow_add]
    have h := Nat.mul_le_mul_left N
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (1151^i)
        (Nat.pow_le_pow_left (show 1151 ≤ r by omega) j))
        (Nat.pow_le_pow_left (show 1151 ≤ p by omega) k))
        (Nat.pow_le_pow_left (show 1151 ≤ q by omega) l))
    apply h.trans
    dsimp [N]; simp only [pow_succ]; exact le_of_eq (by ring)
  refine ⟨lt_of_le_of_lt (Nat.le_mul_of_pos_right N (by positivity)) bound,?_⟩
  have total : i+j+k+l < 2 := by
    by_contra! ht
    have minN : 1329405*1153*1153*1153 ≤ N :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr0) (by omega)) (by omega)
    have bad := Nat.mul_le_mul minN (Nat.pow_le_pow_right (by decide : 0<1151) ht)
    omega
  have modes : (i=0 ∧ j=0 ∧ k=0 ∧ l=0) ∨ (i=1 ∧ j=0 ∧ k=0 ∧ l=0) ∨
      (i=0 ∧ j=1 ∧ k=0 ∧ l=0) ∨ (i=0 ∧ j=0 ∧ k=1 ∧ l=0) ∨
      (i=0 ∧ j=0 ∧ k=0 ∧ l=1) := by omega
  rcases modes with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
  · left; ring
  · right; refine ⟨1151,by norm_num,le_rfl,?_,by ring⟩
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _) _
  · right; exact ⟨r,hr,by omega,dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _,by ring⟩
  · right; exact ⟨p,hpr,by omega,dvd_mul_of_dvd_left (dvd_mul_left _ _) _,by ring⟩
  · right; exact ⟨q,hqr,by omega,dvd_mul_left _ _,by ring⟩

private lemma sig_base : sig 1329405 = 2654208 := by
  change sig (3*5*7*11*1151) = _
  rw [sig_mul (a:=3*5*7*11) (b:=1151) (by decide),
      sig_mul (a:=3*5*7) (b:=11) (by decide), sig_mul (a:=3*5) (b:=7) (by decide),
      sig_mul (a:=3) (b:=5) (by decide), sig_prime (by norm_num : Nat.Prime 3),
      sig_prime (by norm_num : Nat.Prime 5), sig_prime (by norm_num : Nat.Prime 7),
      sig_prime (by norm_num : Nat.Prime 11), sig_prime (by norm_num : Nat.Prime 1151)]

private lemma base_coprime {p : ℕ} (hp : p.Prime) (h : 1151 < p) : Nat.Coprime 1329405 p := by
  change Nat.Coprime (3*5*7*11*1151) p
  simp only [Nat.coprime_mul_iff_left]
  exact ⟨⟨⟨⟨(Nat.coprime_primes (by decide) hp).mpr (by omega),
    (Nat.coprime_primes (by decide) hp).mpr (by omega)⟩,
    (Nat.coprime_primes (by decide) hp).mpr (by omega)⟩,
    (Nat.coprime_primes (by decide) hp).mpr (by omega)⟩,
    (Nat.coprime_primes (by norm_num) hp).mpr (by omega)⟩

private lemma six {r p q a b c d : ℕ} (hr : r.Prime) (hpr : p.Prime) (hqr : q.Prime)
    (hr0 : 1153 ≤ r) (hp : r+2 ≤ p) (hq : p+2 ≤ q) :
    let n := 1155 * 1151^a * r^b * p^c * q^d
    6 ∣ sig n - 2*n := by
  dsimp only
  apply Nat.dvd_sub
  · have eq : 1155 * 1151^a * r^b * p^c * q^d = 5 * (231 * 1151^a * r^b * p^c * q^d) := by ring
    have h5 : Nat.Prime 5 := by decide
    have cop : Nat.Coprime 5 (231 * 1151^a * r^b * p^c * q^d) := by
      simp only [Nat.coprime_mul_iff_right]
      exact ⟨⟨⟨⟨by decide, (show Nat.Coprime 5 1151 by decide).pow_right a⟩,
        ((Nat.coprime_primes h5 hr).mpr (by omega)).pow_right b⟩,
        ((Nat.coprime_primes h5 hpr).mpr (by omega)).pow_right c⟩,
        ((Nat.coprime_primes h5 hqr).mpr (by omega)).pow_right d⟩
    rw [eq,sig_mul cop,sig_prime h5]
    exact dvd_mul_right _ _
  · exact ⟨385 * 1151^a * r^b * p^c * q^d,by ring⟩

private lemma closeBox {r p q a b c d S : ℕ}
    (hr : r.Prime) (hpr : p.Prime) (hqr : q.Prime)
    (hr0 : 1153 ≤ r) (hp : r+2 ≤ p) (hq : p+2 ≤ q)
    (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (cov : covers (1329405*r) (1329405*r) S 1154)
    (sum : S + 1329405*r = 2654208*(1+r)) :
    let n := 1155 * 1151^a * r^b * p^c * q^d
    n < 10^21 → n.Weird → (∀ j ∈ n.properDivisors, j.Deficient) → False := by
  intro n hn hw hf
  obtain ⟨bound,alt⟩ := radical hr hpr hqr hr0 hp hq ha hb hc hd hn
  have big : 1500000000 ≤ 1329405*r := by omega
  have bigS : 1500000000 ≤ S := by omega
  have pl : 1153 ≤ p := by omega
  have bigP := Nat.mul_le_mul big pl
  have endbig := Nat.mul_le_mul bigP (show 1153 ≤ q by omega)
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
  have s : sig (1329405*r) = S + 1329405*r := by
    rw [sig_mul (base_coprime hr (by omega)),sig_base,sig_prime hr,sum]
  obtain ⟨covP,leP,sumP⟩ := extend cov hpr copP (by omega) (by omega) (by omega) s
  have bigPS := Nat.mul_le_mul pl bigS
  obtain ⟨covQ,leQ,sumQ⟩ := extend covP hqr copQ (by omega) leP (by omega) sumP
  exact byExcess covQ hw hf (by omega) leQ sumQ
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    (six hr hpr hqr hr0 hp hq) alt

set_option maxHeartbeats 1800000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R2_H3_R1_H4_R1_H2_R1.H1 := by
  intro terminal xs ys h ord
  obtain ⟨⟨r,e5⟩, _, rfl, hl1⟩ := List.length_eq_succ_iff.mp h.2.2
  by_cases hi : 1473 ≤ r
  · exact terminal.2.2.2.2.2.2.2 _ _ ⟨h.1,⟨hi,h.2.1.2⟩,h.2.2⟩ ord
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
  have ne : n = 1155 * 1151^e4 * r^e5 * p^c * q^d := by
    change 3 * (5 * (7 * (11 * (1151^e4 * (r^e5 * (p^c * (q^d * 1))))))) = _; ring
  rw [ne] at hn hw hf
  exact closeBox hr hpr hqr (by omega) hp hq h4 h5 hc hd (seed r hr0 (by omega)) (by omega) hn hw hf
