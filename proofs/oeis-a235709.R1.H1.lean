import OMAReductions.R_oeis_a235709_R1

open OMA.S_oeis_a235709

private def noDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if d * d > p then true
    else if p % d == 0 then false
    else noDiv p fuel (d + 1)

private lemma noDiv_true_sound (p : ℕ) :
    ∀ fuel d, noDiv p fuel d = true → p < (d + fuel) * (d + fuel) →
      ∀ k, d ≤ k → k * k ≤ p → ¬ k ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d _ hlt k hdk hkk; nlinarith
  | succ fuel ih =>
    intro d hnd hlt k hdk hkk hdvd
    simp only [noDiv] at hnd
    split_ifs at hnd with h1 h2
    · nlinarith
    · by_cases hkd : k = d
      · subst hkd
        simp only [beq_iff_eq] at h2
        exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) hnd (by ring_nf at hlt ⊢; omega) k (by omega) hkk hdvd

private lemma noDiv_false_sound (p : ℕ) :
    ∀ fuel d, 2 ≤ d → noDiv p fuel d = false → ∃ k, 2 ≤ k ∧ k * k ≤ p ∧ k ∣ p := by
  intro fuel
  induction fuel with
  | zero => intro d _ h; simp [noDiv] at h
  | succ fuel ih =>
    intro d hd hnd
    simp only [noDiv] at hnd
    split_ifs at hnd with h1 h2
    · exact ⟨d, hd, by omega, Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)⟩
    · exact ih (d + 1) (by omega) hnd

private lemma prime_of_noDiv {p : ℕ} (hp2 : 2 ≤ p) (hplt : p < 900)
    (hnd : noDiv p 30 2 = true) : p.Prime := by
  by_contra hcomp
  have hp1 : p ≠ 1 := by omega
  have hr : p.minFac.Prime := Nat.minFac_prime hp1
  have hrd : p.minFac ∣ p := Nat.minFac_dvd p
  have hrsq : p.minFac * p.minFac ≤ p := by
    have := Nat.minFac_sq_le_self (by omega) hcomp
    nlinarith
  exact noDiv_true_sound p 30 2 hnd (by omega) p.minFac hr.two_le hrsq hrd

private lemma not_prime_of_noDiv_false {p : ℕ} (hnd : noDiv p 30 2 = false) : ¬ p.Prime := by
  intro hp
  obtain ⟨k, hk2, hksq, hkdvd⟩ := noDiv_false_sound p 30 2 (le_refl 2) hnd
  rcases hp.eq_one_or_self_of_dvd k hkdvd with h1 | hself
  · omega
  · nlinarith

private def checkOne (p q x : ℕ) : Bool :=
  if noDiv p 30 2 then
    2 ≤ q && q < p && q < 60 && noDiv q 30 2 &&
    (2 ^ q - 1) % p != 0 &&
    (x * x) % p == (2 ^ q - 1) % p
  else true

private lemma checkOne_sound {p q x : ℕ} (hp : p.Prime)
    (h : checkOne p q x = true) :
    ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ IsQuadraticResidue (2 ^ q - 1) p := by
  simp only [checkOne] at h
  split_ifs at h with hnd
  · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨hq2, hqp⟩, hq60⟩, hqnd⟩, hnz⟩, hsq⟩
    refine ⟨q, prime_of_noDiv hq2 (by omega) hqnd, hqp, ?_, ⟨x, ?_⟩⟩
    · intro hdvd
      exact hnz (Nat.mod_eq_zero_of_dvd hdvd)
    · change x ^ 2 % p = (2 ^ q - 1) % p
      rw [sq]
      exact hsq
  · exfalso
    exact not_prime_of_noDiv_false (Bool.eq_false_iff.mpr hnd) hp

private def checkSeg : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | cur, (q, x) :: rest =>
    if checkOne cur q x then checkSeg (cur + 1) rest else false

private lemma checkSeg_sound :
    ∀ (l : List (ℕ × ℕ)) (cur : ℕ), cur + l.length ≤ 701 → checkSeg cur l = true →
      ∀ p, cur ≤ p → p < cur + l.length → p.Prime →
        ∃ q : ℕ, Nat.Prime q ∧ q < p ∧ IsQuadraticResidue (2 ^ q - 1) p := by
  intro l
  induction l with
  | nil => intro cur _ _ p h1 h2; simp at h2; omega
  | cons hd tl ih =>
    rcases hd with ⟨q, x⟩
    intro cur hle h p h1 h2 hp
    simp only [checkSeg] at h
    split_ifs at h with h1'
    by_cases heq : p = cur
    · subst heq
      exact checkOne_sound hp h1'
    · exact ih (cur + 1) (by simp at hle ⊢; omega) h p (by omega) (by simp at h2 ⊢; omega) hp

private def seg1 : List (ℕ × ℕ) := [(0,0),(0,0),(0,0),(2,5),(0,0),(2,4),(0,0),(0,0),(0,0),(7,5),(0,0),(3,8),(0,0),(0,0),(0,0),(2,7),(0,0),(0,0),(0,0),(0,0),(0,0),(3,6),(0,0),(3,10),(0,0),(0,0),(0,0),(0,0),(0,0),(2,15),(0,0),(0,0),(0,0),(5,20),(0,0)]
private theorem seg1_ok : checkSeg 8 seg1 = true := by rfl
private def seg2 : List (ℕ × ℕ) := [(5,17),(0,0),(0,0),(0,0),(2,12),(0,0),(0,0),(0,0),(0,0),(0,0),(3,22),(0,0),(0,0),(0,0),(0,0),(0,0),(2,11),(0,0),(2,8),(0,0),(0,0),(0,0),(0,0),(0,0),(7,23),(0,0),(0,0),(0,0),(2,28),(0,0),(2,21),(0,0),(0,0),(0,0),(0,0)]
private theorem seg2_ok : checkSeg 43 seg2 = true := by rfl
private def seg3 : List (ℕ × ℕ) := [(0,0),(5,30),(0,0),(0,0),(0,0),(2,13),(0,0),(0,0),(0,0),(0,0),(0,0),(23,1),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(2,10),(0,0),(0,0),(0,0),(5,43),(0,0),(3,25),(0,0),(0,0),(0,0),(2,18),(0,0),(2,49),(0,0),(0,0),(0,0)]
private theorem seg3_ok : checkSeg 78 seg3 = true := by rfl
private def seg4 : List (ℕ × ℕ) := [(3,32),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(5,44),(0,0),(0,0),(0,0),(2,38),(0,0),(0,0),(0,0),(0,0),(0,0),(3,12),(0,0),(3,29),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]
private theorem seg4_ok : checkSeg 113 seg4 = true := by rfl
private def seg5 : List (ℕ × ℕ) := [(0,0),(3,56),(0,0),(5,22),(0,0),(0,0),(0,0),(0,0),(0,0),(2,72),(0,0),(0,0),(0,0),(0,0),(0,0),(11,55),(0,0),(0,0),(0,0),(2,62),(0,0),(0,0),(0,0),(0,0),(0,0),(5,66),(0,0),(0,0),(0,0),(0,0),(0,0),(2,19),(0,0),(2,33),(0,0)]
private theorem seg5_ok : checkSeg 148 seg5 = true := by rfl
private def seg6 : List (ℕ × ℕ) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(2,24),(0,0),(2,14),(0,0),(0,0),(0,0),(3,91),(0,0),(3,87),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(11,88),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]
private theorem seg6_ok : checkSeg 183 seg6 = true := by rfl
private def seg7 : List (ℕ × ℕ) := [(0,0),(0,0),(0,0),(0,0),(0,0),(3,26),(0,0),(0,0),(0,0),(2,50),(0,0),(2,71),(0,0),(0,0),(0,0),(3,70),(0,0),(0,0),(0,0),(0,0),(0,0),(2,106),(0,0),(2,56),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(2,76),(0,0)]
private theorem seg7_ok : checkSeg 218 seg7 = true := by rfl
private def seg8 : List (ℕ × ℕ) := [(0,0),(0,0),(0,0),(0,0),(5,51),(0,0),(0,0),(0,0),(0,0),(0,0),(2,23),(0,0),(0,0),(0,0),(0,0),(0,0),(7,76),(0,0),(3,121),(0,0),(0,0),(0,0),(0,0),(0,0),(2,130),(0,0),(0,0),(0,0),(3,102),(0,0),(3,63),(0,0),(0,0),(0,0),(0,0)]
private theorem seg8_ok : checkSeg 253 seg8 = true := by rfl
private def seg9 : List (ℕ × ℕ) := [(0,0),(0,0),(0,0),(0,0),(0,0),(5,18),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(3,43),(0,0),(0,0),(0,0),(2,25),(0,0),(2,83),(0,0),(0,0),(0,0),(3,18),(0,0),(0,0),(0,0),(0,0),(0,0)]
private theorem seg9_ok : checkSeg 288 seg9 = true := by rfl
private def seg10 : List (ℕ × ℕ) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(5,32),(0,0),(0,0),(0,0),(0,0),(0,0),(2,45),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(2,95),(0,0),(2,165),(0,0),(0,0),(0,0),(7,132),(0,0),(0,0),(0,0),(0,0)]
private theorem seg10_ok : checkSeg 323 seg10 = true := by rfl
private def seg11 : List (ℕ × ℕ) := [(0,0),(2,163),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(3,47),(0,0),(0,0),(0,0),(0,0),(0,0),(2,131),(0,0),(0,0),(0,0),(0,0),(0,0),(7,49),(0,0),(0,0),(0,0),(2,159),(0,0),(0,0),(0,0),(0,0),(0,0),(3,120),(0,0),(0,0),(0,0)]
private theorem seg11_ok : checkSeg 358 seg11 = true := by rfl
private def seg12 : List (ℕ × ℕ) := [(0,0),(0,0),(0,0),(0,0),(2,20),(0,0),(0,0),(0,0),(3,85),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(2,168),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(2,29),(0,0),(2,74),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]
private theorem seg12_ok : checkSeg 393 seg12 = true := by rfl
private def seg13 : List (ℕ × ℕ) := [(0,0),(0,0),(0,0),(2,36),(0,0),(2,51),(0,0),(0,0),(0,0),(0,0),(0,0),(3,165),(0,0),(0,0),(0,0),(2,171),(0,0),(0,0),(0,0),(0,0),(0,0),(3,160),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(2,145),(0,0),(0,0),(0,0),(11,184),(0,0)]
private theorem seg13_ok : checkSeg 428 seg13 = true := by rfl
private def seg14 : List (ℕ × ℕ) := [(5,53),(0,0),(0,0),(0,0),(2,166),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(2,31),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(5,121),(0,0),(0,0),(0,0),(2,113),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]
private theorem seg14_ok : checkSeg 463 seg14 = true := by rfl
private def seg15 : List (ℕ × ℕ) := [(0,0),(5,55),(0,0),(0,0),(0,0),(2,232),(0,0),(0,0),(0,0),(0,0),(0,0),(7,104),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(5,97),(0,0),(3,141),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]
private theorem seg15_ok : checkSeg 498 seg15 = true := by rfl
private def seg16 : List (ℕ × ℕ) := [(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(2,57),(0,0),(0,0),(0,0),(0,0),(0,0),(7,180),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(3,243),(0,0),(0,0),(0,0),(0,0),(0,0),(2,121),(0,0),(0,0),(0,0),(0,0)]
private theorem seg16_ok : checkSeg 533 seg16 = true := by rfl
private def seg17 : List (ℕ × ℕ) := [(0,0),(3,24),(0,0),(5,131),(0,0),(0,0),(0,0),(0,0),(0,0),(2,138),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(2,42),(0,0),(0,0),(0,0),(0,0),(0,0),(5,140),(0,0),(0,0),(0,0),(0,0),(0,0),(2,188),(0,0),(2,115),(0,0)]
private theorem seg17_ok : checkSeg 568 seg17 = true := by rfl
private def seg18 : List (ℕ × ℕ) := [(0,0),(0,0),(0,0),(0,0),(3,282),(0,0),(0,0),(0,0),(0,0),(0,0),(2,294),(0,0),(0,0),(0,0),(3,161),(0,0),(3,61),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(5,250),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]
private theorem seg18_ok : checkSeg 603 seg18 = true := by rfl
private def seg19 : List (ℕ × ℕ) := [(0,0),(0,0),(0,0),(3,76),(0,0),(3,44),(0,0),(0,0),(0,0),(2,122),(0,0),(0,0),(0,0),(0,0),(0,0),(3,230),(0,0),(0,0),(0,0),(0,0),(0,0),(2,176),(0,0),(2,63),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]
private theorem seg19_ok : checkSeg 638 seg19 = true := by rfl
private def seg20 : List (ℕ × ℕ) := [(2,26),(0,0),(0,0),(0,0),(7,169),(0,0),(0,0),(0,0),(0,0),(0,0),(2,37),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(3,207),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0),(0,0)]
private theorem seg20_ok : checkSeg 673 seg20 = true := by rfl

theorem OMA.solution : OMA.R_oeis_a235709_R1.H1 := by
  intro p hle hp h7
  by_cases h1 : p < 43
  · exact checkSeg_sound seg1 8 (by decide) seg1_ok p (by omega) h1 hp
  by_cases h2 : p < 78
  · exact checkSeg_sound seg2 43 (by decide) seg2_ok p (by omega) h2 hp
  by_cases h3 : p < 113
  · exact checkSeg_sound seg3 78 (by decide) seg3_ok p (by omega) h3 hp
  by_cases h4 : p < 148
  · exact checkSeg_sound seg4 113 (by decide) seg4_ok p (by omega) h4 hp
  by_cases h5 : p < 183
  · exact checkSeg_sound seg5 148 (by decide) seg5_ok p (by omega) h5 hp
  by_cases h6 : p < 218
  · exact checkSeg_sound seg6 183 (by decide) seg6_ok p (by omega) h6 hp
  by_cases h7 : p < 253
  · exact checkSeg_sound seg7 218 (by decide) seg7_ok p (by omega) h7 hp
  by_cases h8 : p < 288
  · exact checkSeg_sound seg8 253 (by decide) seg8_ok p (by omega) h8 hp
  by_cases h9 : p < 323
  · exact checkSeg_sound seg9 288 (by decide) seg9_ok p (by omega) h9 hp
  by_cases h10 : p < 358
  · exact checkSeg_sound seg10 323 (by decide) seg10_ok p (by omega) h10 hp
  by_cases h11 : p < 393
  · exact checkSeg_sound seg11 358 (by decide) seg11_ok p (by omega) h11 hp
  by_cases h12 : p < 428
  · exact checkSeg_sound seg12 393 (by decide) seg12_ok p (by omega) h12 hp
  by_cases h13 : p < 463
  · exact checkSeg_sound seg13 428 (by decide) seg13_ok p (by omega) h13 hp
  by_cases h14 : p < 498
  · exact checkSeg_sound seg14 463 (by decide) seg14_ok p (by omega) h14 hp
  by_cases h15 : p < 533
  · exact checkSeg_sound seg15 498 (by decide) seg15_ok p (by omega) h15 hp
  by_cases h16 : p < 568
  · exact checkSeg_sound seg16 533 (by decide) seg16_ok p (by omega) h16 hp
  by_cases h17 : p < 603
  · exact checkSeg_sound seg17 568 (by decide) seg17_ok p (by omega) h17 hp
  by_cases h18 : p < 638
  · exact checkSeg_sound seg18 603 (by decide) seg18_ok p (by omega) h18 hp
  by_cases h19 : p < 673
  · exact checkSeg_sound seg19 638 (by decide) seg19_ok p (by omega) h19 hp
  · exact checkSeg_sound seg20 673 (by decide) seg20_ok p (by omega) (by change p < 701; omega) hp
