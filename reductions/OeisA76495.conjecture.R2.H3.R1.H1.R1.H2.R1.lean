import OMAReductions.R_OeisA76495_conjecture_R2_H3_R1_H1_R1

/-
# A076495 with n twice an odd number and σ(n) = 2n + 5

The odd cofactor m is square, is prime to 3, and satisfies 3σ(m) = 4m + 5.
We prove lower bounds on the number of its distinct prime divisors.

  smallest possible prime    5   11   13   17   19
  minimum number of primes   5    7    8    9   11

The search uses the interval method of #297287, extended to unbounded
primes as in the odd-square step OeisA76495.conjecture.R2.H1.R1.H2.R1.
The new prefix comparison is 3R ∏(x−1) versus 4Q ∏x, where R and Q
are products of primes and of their predecessors, and x = p^(vₚ(m)+1).
The exponent in x is odd and at least three. A search limit never counts
as a proof. A tail estimate handles all prime choices beyond the scan.
-/

namespace OMA.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1

open ArithmeticFunction Finset

/-- Pairs of a prime and the current lower bound for its shifted prime power. -/
private abbrev Box := List (ℕ × ℕ)

private def put (p t : ℕ) : Box → Box
  | [] => [(p,t)]
  | (q,v) :: l => if t ≤ v then (p,t) :: (q,v) :: l else (q,v) :: put p t l

private def low : Box → ℕ
  | [] => 1
  | (_,t) :: l => (t-1) * low l

private def den : Box → ℕ
  | [] => 1
  | (_,t) :: l => t * den l

/-- P/Q bounds the contribution of all remaining primes. P=Q=1 when
all primes have been chosen. Every exhausted search returns false. -/
private def finish (C P Q : ℕ) : ℕ → ℕ → ℕ → Box → Bool
  | 0, _, _, _ => false
  | k+1, A, B, l =>
    if A*P ≤ B*Q then true else if B * den l + C < A * low l then true else
    match l with
    | [] => false
    | (p,t) :: w =>
      finish C P Q k (A*(t-1)) (B*t) w && finish C P Q k A B (put p (t*p^2) w)

/-- For the last prime r, use (r+1)/r ≤ σ(r^e)/r^e < r/(r-1). -/
private def cover (C b : ℕ) : ℕ → ℕ → ℕ → Box → Bool
  | 0, _, _, _ => false
  | k+1, A, B, l =>
    let X := A * low l
    let Y := B * den l
    if X ≤ C then false else if Y ≤ X then true else
    let lo := max b ((X-C-1)/(Y-X)+1)
    let hi := (B-1)/(B-A)
    if A < B ∧ hi < lo then true else if A < B ∧ hi ≤ lo+1 then
      let r := hi - (if hi%2 = 0 then 1 else 0)
      if r < lo then true else
      finish (C*r*(r-1)) 1 1 20 (A*r) (B*(r-1)) (put r (r^3) l)
    else
      match l with
      | [] => false
      | (p,t) :: w =>
        cover C b k (A*(t-1)) (B*t) w && cover C b k A B (put p (t*p^2) w)

private def start (s : List ℕ) : Box := s.reverse.map (fun p => (p,p^3))

private def test (s : List ℕ) : Bool :=
  let R := s.prod
  let Q := (s.map (· - 1)).prod
  cover (5*R*Q) (s.headD 0 + 1) 24 (3*R) (4*Q) (start s)

/-- Above 23, filter composites by the small-prime wheel. -/
private def skip (p : ℕ) : Bool :=
  if p ≤ 23 then decide (¬ p.Prime) else decide (Nat.gcd p 223092870 ≠ 1)

private lemma keep_prime {p : ℕ} (hp : p.Prime) : skip p ≠ true := by
  unfold skip
  split
  · simp [hp]
  · have h (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 23) : p.Coprime j :=
      hp.coprime_iff_not_dvd.mpr fun hd => (show j < p by omega).not_ge (Nat.le_of_dvd hj hd)
    have hc : Nat.gcd p 223092870 = 1 :=
      ((((((((h 2 (by decide) (by decide)).mul_right (h 3 (by decide) (by decide))).mul_right (h 5 (by decide) (by decide))).mul_right (h 7 (by decide) (by decide))).mul_right (h 11 (by decide) (by decide))).mul_right (h 13 (by decide) (by decide))).mul_right (h 17 (by decide) (by decide))).mul_right (h 19 (by decide) (by decide))).mul_right (h 23 (by decide) (by decide))
    simp [hc]

/-- s is the reversed prefix. The d+1 unchosen primes are all at least p.
When the explicit scan ends, bound the entire tail by (p/(p−1))^(d+1). -/
private def scan (i : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, d, p, A, B, s =>
    finish (5*s.prod*(s.map (· - 1)).prod) (p^(d+1)) ((p-1)^(d+1)) 6 A B (start s)
  | k+1, d, p, A, B, s =>
    if A * p^(d+1) ≤ B * (p-1)^(d+1) then true else
    match d with
    | 0 => if s.sum / 2 % 4 = i then test s else true
    | j+1 =>
      (skip p || scan i k j (p+1) (A*p) (B*(p-1)) (p::s)) &&
        scan i k (j+1) (p+1) A B s

private def complete (k d p : ℕ) := ∀ i : ℕ, i < 4 → scan i k d p 3 4 [] = true

set_option maxRecDepth 7000 in
private theorem cert3 : complete 40 2 5 := by
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2000000 in
private theorem cert4_0 : scan 0 645 3 5 3 4 [] = true := by decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2000000 in
private theorem cert4_1 : scan 1 645 3 5 3 4 [] = true := by decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2000000 in
private theorem cert4_2 : scan 2 645 3 5 3 4 [] = true := by decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2000000 in
private theorem cert4_3 : scan 3 645 3 5 3 4 [] = true := by decide +kernel

private theorem cert4 : complete 645 3 5 := by
  intro i hi
  interval_cases i
  · exact cert4_0
  · exact cert4_1
  · exact cert4_2
  · exact cert4_3

set_option maxRecDepth 7000 in
private theorem cert5 : complete 40 4 11 := by
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2000000 in
private theorem cert6_0 : scan 0 639 5 11 3 4 [] = true := by decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2000000 in
private theorem cert6_1 : scan 1 639 5 11 3 4 [] = true := by decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2000000 in
private theorem cert6_2 : scan 2 639 5 11 3 4 [] = true := by decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2000000 in
private theorem cert6_3 : scan 3 639 5 11 3 4 [] = true := by decide +kernel

private theorem cert6 : complete 639 5 11 := by
  intro i hi
  interval_cases i
  · exact cert6_0
  · exact cert6_1
  · exact cert6_2
  · exact cert6_3

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2000000 in
private theorem cert7_0 : scan 0 150 6 13 3 4 [] = true := by decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2000000 in
private theorem cert7_1 : scan 1 150 6 13 3 4 [] = true := by decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2000000 in
private theorem cert7_2 : scan 2 150 6 13 3 4 [] = true := by decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2000000 in
private theorem cert7_3 : scan 3 150 6 13 3 4 [] = true := by decide +kernel

private theorem cert7 : complete 150 6 13 := by
  intro i hi
  interval_cases i
  · exact cert7_0
  · exact cert7_1
  · exact cert7_2
  · exact cert7_3

set_option maxRecDepth 7000 in
private theorem cert8 : complete 55 7 17 := by
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxRecDepth 7000 in
private theorem cert9 : complete 40 8 19 := by
  intro i hi
  interval_cases i <;> decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2000000 in
private theorem cert10_0 : scan 0 75 9 19 3 4 [] = true := by decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2000000 in
private theorem cert10_1 : scan 1 75 9 19 3 4 [] = true := by decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2000000 in
private theorem cert10_2 : scan 2 75 9 19 3 4 [] = true := by decide +kernel

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2000000 in
private theorem cert10_3 : scan 3 75 9 19 3 4 [] = true := by decide +kernel

private theorem cert10 : complete 75 9 19 := by
  intro i hi
  interval_cases i
  · exact cert10_0
  · exact cert10_1
  · exact cert10_2
  · exact cert10_3

/-- Replace lower bounds with actual shifted prime powers. -/
private def actual (f : ℕ → ℕ) (l : Box) : Box := l.map fun z => (z.1, f z.1)

private def good (f : ℕ → ℕ) (z : ℕ × ℕ) : Prop :=
  2 ≤ z.1 ∧ 2 ≤ z.2 ∧ ∃ j : ℕ, f z.1 = z.2 * (z.1^2)^j

private lemma put_perm (p t : ℕ) (l : Box) : (put p t l).Perm ((p,t)::l) := by
  induction l with
  | nil => simp [put]
  | cons z l ih =>
    obtain ⟨q,v⟩ := z
    rw [put]
    split
    · exact List.Perm.refl _
    · exact (ih.cons _).trans (List.Perm.swap _ _ _)

private lemma perm_actual {f : ℕ → ℕ} {l w : Box} (h : l.Perm w) :
    low (actual f l) = low (actual f w) ∧ den (actual f l) = den (actual f w) := by
  have h1 (s : Box) : low s = (s.map (fun z => z.2 - 1)).prod := by
    induction s with
    | nil => rfl
    | cons z s ih => simp [low, ih]
  have h2 (s : Box) : den s = (s.map Prod.snd).prod := by
    induction s with
    | nil => rfl
    | cons z s ih => simp [den, ih]
  rw [h1, h1, h2, h2]
  have he : (actual f l).Perm (actual f w) := h.map _
  exact ⟨(he.map _).prod_eq, (he.map _).prod_eq⟩

private lemma below {p t : ℕ} {f : ℕ → ℕ} (h : good f (p,t)) : t ≤ f p := by
  obtain ⟨hp, _, j,hj⟩ := h
  change 2 ≤ p at hp
  change f p = t * (p^2)^j at hj
  rw [hj]
  exact Nat.le_mul_of_pos_right t (by positivity)

private lemma raise {p t : ℕ} {f : ℕ → ℕ} {w : Box}
    (h : good f (p,t)) (ht : f p ≠ t) (hw : ∀ z ∈ w, good f z) :
    ∀ z ∈ put p (t*p^2) w, good f z := by
  intro z hz
  rcases List.mem_cons.mp ((put_perm _ _ _).mem_iff.mp hz) with rfl | hzw
  · obtain ⟨hp,ht2,j,hj⟩ := h
    change 2 ≤ p at hp
    change 2 ≤ t at ht2
    change f p = t * (p^2)^j at hj
    refine ⟨hp, ht2.trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < p^2)), ?_⟩
    cases j with
    | zero => exact False.elim (ht (by simpa using hj))
    | succ j => exact ⟨j, by simpa [pow_succ', mul_assoc] using hj⟩
  · exact hw _ hzw

private lemma bounds {f : ℕ → ℕ} {l : Box} (g : ∀ z ∈ l, good f z) :
    0 < den (actual f l) ∧ low (actual f l) ≤ den (actual f l) ∧
    den l ≤ den (actual f l) ∧ low l * den (actual f l) ≤ low (actual f l) * den l := by
  induction l with
  | nil => simp [actual, den, low]
  | cons z l ih =>
    obtain ⟨p,t⟩ := z
    obtain ⟨hz,hl⟩ := List.forall_mem_cons.mp g
    obtain ⟨ha,hb,hc,hd⟩ := ih hl
    have ht : 2 ≤ t := hz.2.1
    have h := below hz
    have hx : (t-1)*f p ≤ (f p-1)*t := by
      nlinarith only [h, congrArg (fun k => k*f p) (Nat.sub_add_cancel (by omega : 1 ≤ t)),
        congrArg (fun k => k*t) (Nat.sub_add_cancel (by omega : 1 ≤ f p))]
    change 0 < f p * den (actual f l) ∧ (f p-1) * low (actual f l) ≤ f p * den (actual f l) ∧
      t * den l ≤ f p * den (actual f l) ∧
      (t-1) * low l * (f p * den (actual f l)) ≤ (f p-1) * low (actual f l) * (t * den l)
    refine ⟨Nat.mul_pos (by omega) ha, Nat.mul_le_mul (Nat.sub_le _ _) hb,
      Nat.mul_le_mul h hc, ?_⟩
    linarith only [Nat.mul_le_mul hx hd]

private lemma transfer {f : ℕ → ℕ} {l : Box} (g : ∀ z ∈ l, good f z)
    {A B C : ℕ} (h : A * low (actual f l) ≤ B * den (actual f l) + C) :
    A * low l ≤ B * den l + C := by
  obtain ⟨hp,_,hle,hlo⟩ := bounds g
  apply Nat.le_of_mul_le_mul_right _ hp
  linarith only [Nat.mul_le_mul_right (den l) h, Nat.mul_le_mul_left A hlo,
    Nat.mul_le_mul_left C hle]

private lemma upper {A B P Q : ℕ} {f : ℕ → ℕ} {l : Box}
    (g : ∀ z ∈ l, good f z)
    (h : B * den (actual f l) * Q < A * low (actual f l) * P) : B*Q < A*P := by
  by_contra! hh
  linarith only [h, Nat.mul_le_mul hh (bounds g).2.1]

private lemma finish_false (C P Q : ℕ) (f : ℕ → ℕ) (k A B : ℕ) (l : Box)
    (g : ∀ z ∈ l, good f z)
    (hlo : A * low (actual f l) ≤ B * den (actual f l) + C)
    (hhi : B * den (actual f l) * Q < A * low (actual f l) * P) :
    finish C P Q k A B l ≠ true := by
  induction k generalizing A B l with
  | zero => simp [finish]
  | succ k ih =>
    have ha := upper g hhi
    have he := transfer g hlo
    rw [finish.eq_def]
    simp only [not_le.mpr ha, if_false, not_lt.mpr he]
    intro hw
    cases l with
    | nil => contradiction
    | cons z l =>
      obtain ⟨p,t⟩ := z
      obtain ⟨hz,hl⟩ := List.forall_mem_cons.mp g
      obtain ⟨hy,hn⟩ := (Bool.and_eq_true _ _).mp hw
      change A * ((f p-1) * low (actual f l)) ≤ B * (f p * den (actual f l)) + C at hlo
      change B * (f p * den (actual f l)) * Q < A * ((f p-1) * low (actual f l)) * P at hhi
      by_cases ht : f p = t
      · apply ih _ _ l hl _ _ hy
        · simpa only [ht, mul_assoc] using hlo
        · simpa only [ht, mul_assoc] using hhi
      · obtain ⟨h1,h2⟩ := perm_actual (f := f) (put_perm p (t*p^2) l)
        apply ih _ _ _ (raise hz ht hl) _ _ hn
        · rw [h1,h2]; exact hlo
        · rw [h1,h2]; exact hhi

/-- The free prime r and shifted power y satisfy y ≥ r². Its multiplicative
contribution lies between (r+1)/r and r/(r−1). -/
private lemma free_bounds {A B C r y L D : ℕ} (hr : 2 ≤ r) (hy : r*r ≤ y)
    (hc : 0 < C) (hld : L ≤ D)
    (h : A*r*((y-1)*L) = B*(r-1)*(y*D) + C*r*(r-1)) :
    B*(r-1) < A*r ∧ (A*(r+1))*L ≤ B*r*D + C := by
  have hr1 : 0 < r-1 := by omega
  have hpos : 0 < r := by omega
  have hpos' : 0 < y := (Nat.mul_pos hpos hpos).trans_le hy
  have hhi : B*(r-1) < A*r := by
    by_contra! hu
    have hl := Nat.mul_le_mul hu (Nat.mul_le_mul (Nat.sub_le y 1) hld)
    have := Nat.mul_pos (Nat.mul_pos hc hpos) hr1
    omega
  refine ⟨hhi, ?_⟩
  have hsmall : (r+1)*(r-1)*y ≤ r*r*(y-1) := by
    have hm : (r+1)*(r-1)+1 = r*r := by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ r)]
    linarith only [hy, congrArg (fun z => z*y) hm,
      congrArg (fun z => r*r*z) (Nat.sub_add_cancel hpos')]
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hr1 hpos')
  have hu := Nat.mul_le_mul_left (A*L) hsmall
  have hh := congrArg (fun z => z*r) h
  have hc' : C*r*r*(r-1) ≤ C*y*(r-1) := by
    rw [mul_assoc C r r]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hy)
  linarith only [hu,hh,hc']

private lemma lower_r {C r b X Y : ℕ} (hb : b ≤ r) (hc : C < X)
    (hu : X*(r+1) ≤ Y*r + C) :
    X < Y ∧ max b ((X-C-1)/(Y-X)+1) ≤ r := by
  have hxy : X < Y := by
    by_contra! hle
    linarith only [Nat.mul_le_mul_right r hle, hu, hc]
  refine ⟨hxy, max_le hb ?_⟩
  apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
  have h : X ≤ r*(Y-X) + C := by
    linarith only [hu, congrArg (fun z => r*z) (Nat.sub_add_cancel hxy.le)]
  omega

private lemma cover_false {C b r : ℕ} (hc : 0 < C) (f : ℕ → ℕ)
    (hb : b ≤ r) (hr : r.Prime) (ho : r % 2 = 1)
    (gr : good f (r,r^3)) (k A B : ℕ) (l : Box) (g : ∀ z ∈ l, good f z)
    (h : A*r*((f r-1)*low (actual f l)) =
          B*(r-1)*(f r*den (actual f l)) + C*r*(r-1)) :
    cover C b k A B l ≠ true := by
  induction k generalizing A B l with
  | zero => simp [cover]
  | succ k ih =>
    have hr' : r*r ≤ f r := by
      rw [← pow_two]
      exact (Nat.pow_le_pow_right hr.pos (by decide : 2 ≤ 3)).trans (below gr)
    obtain ⟨hh,hu⟩ := free_bounds hr.two_le hr' hc (bounds g).2.1 h
    have ht := transfer g hu
    have hi (hab : A < B) : r ≤ (B-1)/(B-A) := by
      apply (Nat.le_div_iff_mul_le (by omega)).mpr
      have : r * (B-A) < B := by
        linarith only [hh, congrArg (fun z => r*z) (Nat.sub_add_cancel hab.le),
          congrArg (fun z => B*z) (Nat.sub_add_cancel hr.pos)]
      omega
    rw [cover.eq_def]
    dsimp only
    by_cases hcx : A * low l ≤ C
    · simp [hcx]
    have hr1 := hr.pos
    have he : (A * low l) * (r+1) ≤ (B * den l)*r + C := by linarith only [ht]
    obtain ⟨hxy,hlo⟩ := lower_r hb (lt_of_not_ge hcx) he
    rw [if_neg hcx, if_neg (not_le.mpr hxy), if_neg (fun hbad => hbad.2.not_ge (hlo.trans (hi hbad.1)))]
    generalize hi_def : (B-1)/(B-A) = u at hi ⊢
    split
    · rename_i hclose
      have hu' := hi hclose.1
      have hclose' := hclose.2
      have hur : u - (if u%2 = 0 then 1 else 0) = r := by split <;> omega
      rw [hur, if_neg (not_lt.mpr hlo)]
      have hperm := put_perm r (r^3) l
      obtain ⟨h1,h2⟩ := perm_actual (f := f) hperm
      apply finish_false _ _ _ f
      · intro z hz
        rcases List.mem_cons.mp (hperm.mem_iff.mp hz) with rfl | hw
        · exact gr
        · exact g _ hw
      · rw [h1,h2]; exact h.le
      · rw [h1,h2,mul_one,mul_one]
        have hc' := Nat.mul_pos (Nat.mul_pos hc hr.pos) (by have := hr.two_le; omega : 0 < r-1)
        exact lt_of_lt_of_eq (Nat.lt_add_of_pos_right hc') h.symm
    · intro hw
      cases l with
      | nil => contradiction
      | cons z l =>
        obtain ⟨p,t⟩ := z
        obtain ⟨hz,hl⟩ := List.forall_mem_cons.mp g
        obtain ⟨hy,hn⟩ := (Bool.and_eq_true _ _).mp hw
        change A*r*((f r-1)*((f p-1) * low (actual f l))) =
          B*(r-1)*(f r * (f p * den (actual f l))) + C*r*(r-1) at h
        by_cases ht' : f p = t
        · apply ih _ _ l hl _ hy
          rw [ht'] at h
          linarith only [h]
        · apply ih _ _ _ (raise hz ht' hl) _ hn
          obtain ⟨h1,h2⟩ := perm_actual (f := f) (put_perm p (t*p^2) l)
          rw [h1,h2]
          exact h

private def power (n p : ℕ) := p ^ (n.factorization p + 1)

private lemma geometric {n p : ℕ} (hp : p.Prime) :
    power n p - 1 = sigma 1 (p ^ n.factorization p) * (p-1) := by
  have h := geom_sum_mul_add (p-1) (n.factorization p+1)
  rw [Nat.sub_add_cancel (show 1 ≤ p from hp.pos)] at h
  rw [power, sigma_one_apply_prime_pow hp, ← h, Nat.add_sub_cancel]

private lemma sig_prod {n : ℕ} (hn : 0 < n) :
    sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) := by
  rw [isMultiplicative_sigma.multiplicative_factorization _ hn.ne']
  simp [Finsupp.prod, Nat.support_factorization]

private lemma equation {n : ℕ} (hn : 0 < n) (hs : 3*sigma 1 n = 4*n+5) :
    let R := ∏ p ∈ n.primeFactors, p
    let Q := ∏ p ∈ n.primeFactors, (p-1)
    3*R * (∏ p ∈ n.primeFactors, (power n p - 1)) =
      4*Q * (∏ p ∈ n.primeFactors, power n p) + 5*R*Q := by
  intro R Q
  have h1 : (∏ p ∈ n.primeFactors, power n p) = n*R := by
    simp only [power, pow_succ, prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn.ne']
    rfl
  have h2 : (∏ p ∈ n.primeFactors, (power n p - 1)) = sigma 1 n*Q := by
    calc _ = ∏ p ∈ n.primeFactors, (sigma 1 (p ^ n.factorization p) * (p-1)) :=
              prod_congr rfl (fun p hp => geometric (Nat.prime_of_mem_primeFactors hp))
         _ = _ := by rw [prod_mul_distrib, ← sig_prod hn]
  rw [h1,h2]
  linarith only [congrArg (fun z => R*Q*z) hs]

private lemma even_power {n : ℕ} (hn : 0 < n) (hsq : IsSquare n) (p : ℕ) :
    Even (n.factorization p) := by
  obtain ⟨x,rfl⟩ := hsq
  have hx : x ≠ 0 := by intro hz; simp [hz] at hn
  rw [Nat.factorization_mul hx hx, Finsupp.add_apply]
  exact ⟨_, rfl⟩

private lemma initial_good {n p : ℕ} (hn : 0 < n) (hsq : IsSquare n)
    (hp : p ∈ n.primeFactors) : good (power n) (p,p^3) := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have he : 0 < n.factorization p := Nat.pos_of_ne_zero
    (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hp))
  obtain ⟨j,hj⟩ := even_power hn hsq p
  refine ⟨hpr.two_le, hpr.two_le.trans (Nat.le_self_pow (by decide : 3 ≠ 0) _), j-1, ?_⟩
  change power n p = p^3 * (p^2)^(j-1)
  rw [power, ← pow_mul, ← pow_add, show n.factorization p + 1 = 3 + 2*(j-1) by omega]

private lemma start_good {n : ℕ} (hn : 0 < n) (hsq : IsSquare n)
    {s : List ℕ} (sub : s.toFinset ⊆ n.primeFactors) :
    ∀ z ∈ start s, good (power n) z := by
  intro z hz
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
  exact initial_good hn hsq (sub (List.mem_toFinset.mpr (List.mem_reverse.mp hp)))

private lemma list_actual (n : ℕ) (s : List ℕ) (hs : s.Nodup) :
    let l := s.reverse.map (fun p => (p,p^3))
    low (actual (power n) l) = (∏ p ∈ s.toFinset, (power n p - 1)) ∧
    den (actual (power n) l) = ∏ p ∈ s.toFinset, power n p := by
  intro l
  have h := perm_actual (f := power n) ((s.reverse_perm).map (fun p => (p,p^3)))
  rw [show low (actual (power n) l) = _ from h.1, show den (actual (power n) l) = _ from h.2,
    List.prod_toFinset _ hs, List.prod_toFinset _ hs]
  clear h l hs
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons p s ih =>
    obtain ⟨h1,h2⟩ := ih
    change (power n p - 1) * _ = (power n p - 1) * _ ∧ power n p * _ = power n p * _
    exact ⟨congrArg (_ * ·) h1, congrArg (_ * ·) h2⟩

private lemma test_false {n r : ℕ} (hn : 0 < n) (hs : 3*sigma 1 n = 4*n+5) (hsq : IsSquare n)
    (s : List ℕ) (hd : s.Nodup) (hset : insert r s.toFinset = n.primeFactors)
    (hnr : r ∉ s.toFinset) (hb : s.headD 0 + 1 ≤ r)
    (ho : r % 2 = 1) : test s ≠ true := by
  let R := s.prod
  let Q := (s.map (· - 1)).prod
  let l := start s
  have hrp : r ∈ n.primeFactors := by rw [← hset]; exact mem_insert_self _ _
  have hr := Nat.prime_of_mem_primeFactors hrp
  have sub : s.toFinset ⊆ n.primeFactors := by rw [← hset]; exact subset_insert _ _
  have hR : (∏ p ∈ s.toFinset, p) = R := by simpa [R] using List.prod_toFinset id hd
  have hQ : (∏ p ∈ s.toFinset, (p-1)) = Q := List.prod_toFinset _ hd
  have hR0 : 0 < R := hR ▸ prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (sub hp)).pos)
  have hQ0 : 0 < Q := hQ ▸ prod_pos (fun p hp => Nat.sub_pos_of_lt
    (Nat.prime_of_mem_primeFactors (sub hp)).one_lt)
  apply cover_false (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 5) hR0) hQ0) (power n)
    hb hr ho (initial_good hn hsq hrp) 24 (3*R) (4*Q) l (start_good hn hsq sub)
  have h := equation hn hs
  dsimp only at h
  rw [← hset, prod_insert hnr, prod_insert hnr, prod_insert hnr, prod_insert hnr, hR, hQ] at h
  obtain ⟨hl,hu⟩ := list_actual n s hd
  change 3*R*r*((power n r-1)*low (actual (power n) l)) =
    4*Q*(r-1)*(power n r*den (actual (power n) l)) + 5*R*Q*r*(r-1)
  rw [show low (actual (power n) l) = _ from hl, show den (actual (power n) l) = _ from hu]
  linarith only [h]

/-- Geometric upper bound on a remaining set, using only its least possible prime. -/
private lemma cost {p : ℕ} (hp : 2 ≤ p) {u : Finset ℕ} (hu : ∀ q ∈ u, p ≤ q) :
    (∏ q ∈ u, q) * (p-1)^u.card ≤ (∏ q ∈ u, (q-1)) * p^u.card := by
  rw [← prod_const, ← prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro q hq
  have hh := hu q hq
  linarith only [hh, congrArg (fun z => q*z) (Nat.sub_add_cancel (by omega : 1 ≤ p)),
    congrArg (fun z => z*p) (Nat.sub_add_cancel (by omega : 1 ≤ q))]

/-- An unchosen prime contributes at least one to the abundancy.
For the upper bound on the tail, discard the numerator corrections. -/
private lemma prefix_bounds {n p d : ℕ} (hn : 0 < n) (hs : 3*sigma 1 n = 4*n+5)
    (s : List ℕ) (u : Finset ℕ) (hd : s.Nodup) (hp : 2 ≤ p)
    (hset : s.toFinset ∪ u = n.primeFactors) (hcard : u.card = d+1)
    (hsm : ∀ q ∈ s, q < p) (hu : ∀ q ∈ u, p ≤ q) :
    let X := 3 * s.prod * low (actual (power n) (start s))
    let Y := 4 * (s.map (· - 1)).prod * den (actual (power n) (start s))
    X ≤ Y + 5*s.prod*(s.map (· - 1)).prod ∧ Y * (p-1)^(d+1) < X * p^(d+1) := by
  intro X Y
  let C := 5*s.prod*(s.map (· - 1)).prod
  let a := ∏ q ∈ u, q
  let b := ∏ q ∈ u, (q-1)
  let L := ∏ q ∈ u, (power n q-1)
  let D := ∏ q ∈ u, power n q
  have hdis : Disjoint s.toFinset u := by
    apply disjoint_left.mpr
    intro q h1 h2
    exact (hsm q (List.mem_toFinset.mp h1)).not_ge (hu q h2)
  have h1 := equation hn hs
  dsimp only at h1
  have hR : (∏ q ∈ s.toFinset, q) = s.prod := by simpa using List.prod_toFinset id hd
  rw [← hset, prod_union hdis, prod_union hdis, prod_union hdis, prod_union hdis,
    hR, List.prod_toFinset (fun q => q-1) hd] at h1
  obtain ⟨hl,hd'⟩ := list_actual n s hd
  have h : X*(a*L) = Y*(b*D) + C*(a*b) := by
    dsimp only [X,Y,C,start,a,b,L,D]
    rw [show low (actual (power n) _) = _ from hl, show den (actual (power n) _) = _ from hd']
    linarith only [h1]
  have huq (q : ℕ) (hq : q ∈ u) : q ≤ power n q := by
    exact Nat.le_self_pow (Nat.succ_ne_zero _) _
  have ha : 0 < a := prod_pos (fun q hq => lt_of_lt_of_le (by omega) (hu q hq))
  have hb : 0 < b := prod_pos (fun q hq => Nat.sub_pos_of_lt (lt_of_lt_of_le (by omega) (hu q hq)))
  have hspos : 0 < s.prod := by
    rw [← hR]
    exact prod_pos (fun q hq => (Nat.prime_of_mem_primeFactors
      (show q ∈ n.primeFactors by rw [← hset]; exact mem_union_left _ hq)).pos)
  have hqpos : 0 < (s.map (· - 1)).prod := by
    rw [← List.prod_toFinset _ hd]
    exact prod_pos (fun q hq => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors
      (show q ∈ n.primeFactors by rw [← hset]; exact mem_union_left _ hq)).one_lt)
  have hc : 0 < C := Nat.mul_pos (Nat.mul_pos (by decide) hspos) hqpos
  have had : a ≤ D := prod_le_prod (fun _ _ => Nat.zero_le _) huq
  have hld : L ≤ D := prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.sub_le _ _)
  have hba : b*D ≤ a*L := by
    dsimp only [a,b,L,D]
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro q hq
    have hq' := hu q hq
    have hq'' := huq q hq
    linarith only [hq'', congrArg (fun z => z*power n q) (Nat.sub_add_cancel (by omega : 1 ≤ q)),
      congrArg (fun z => q*z) (Nat.sub_add_cancel (by omega : 1 ≤ power n q))]
  have hpos := Nat.mul_pos hb (ha.trans_le had)
  constructor
  · change X ≤ Y+C
    apply Nat.le_of_mul_le_mul_right _ hpos
    linarith only [h, Nat.mul_le_mul_left X hba, Nat.mul_le_mul_left (C*b) had]
  · apply Nat.lt_of_mul_lt_mul_right (a := b*D)
    have he : Y*(b*D) < X*(a*D) := by
      linarith only [h, Nat.mul_pos hc (Nat.mul_pos ha hb), Nat.mul_le_mul_left (X*a) hld]
    have he' : a*(p-1)^(d+1) ≤ b*p^(d+1) := by simpa only [hcard] using cost hp hu
    have hpo : 0 < (p-1)^(d+1) := pow_pos (by omega) _
    linarith only [Nat.mul_lt_mul_of_pos_right he hpo, Nat.mul_le_mul_left (X*D) he']

private lemma scan_false {n : ℕ} (hn : 0 < n) (hs : 3*sigma 1 n = 4*n+5) (hsq : IsSquare n)
    (ho : ∀ q ∈ n.primeFactors, q % 2 = 1)
    (k d p : ℕ) (s : List ℕ) (u : Finset ℕ) (hd : s.Nodup) (hp : 2 ≤ p)
    (hset : s.toFinset ∪ u = n.primeFactors) (hcard : u.card = d+1)
    (hsm : ∀ q ∈ s, q < p) (hu : ∀ q ∈ u, p ≤ q) :
    ¬ ∀ i : ℕ, i < 4 → scan i k d p (3*s.prod) (4*(s.map (· - 1)).prod) s = true := by
  induction k generalizing d p s u with
  | zero =>
    obtain ⟨hlo,hhi⟩ := prefix_bounds hn hs s u hd hp hset hcard hsm hu
    intro hw
    have hh := hw 0 (by decide)
    rw [scan] at hh
    have sub : s.toFinset ⊆ n.primeFactors := by rw [← hset]; exact subset_union_left
    exact finish_false _ _ _ (power n) _ _ _ _ (start_good hn hsq sub) hlo hhi hh
  | succ k ih =>
    have subt : s.toFinset ⊆ n.primeFactors := by rw [← hset]; exact subset_union_left
    have he := upper (start_good hn hsq subt) (prefix_bounds hn hs s u hd hp hset hcard hsm hu).2
    intro hw
    have sub : u ⊆ n.primeFactors := by rw [← hset]; exact subset_union_right
    cases d with
    | zero =>
      obtain ⟨r,rfl⟩ := card_eq_one.mp hcard
      have hr : r ∈ ({r} : Finset ℕ) := mem_singleton_self r
      have hpr := hu r hr
      have htest := hw (s.sum / 2 % 4) (Nat.mod_lt _ (by decide))
      rw [scan.eq_def] at htest
      simp only [not_le.mpr he, if_false, if_true] at htest
      apply test_false hn hs hsq s hd _ _ _ (ho r (sub hr)) htest
      · rw [← hset, union_comm, singleton_union]
      · intro hr'
        exact (hsm r (List.mem_toFinset.mp hr')).not_ge hpr
      · cases s with
        | nil => simp only [List.headD_nil]; omega
        | cons q s =>
          have hq := hsm q (List.mem_cons_self ..)
          exact Nat.le_trans hq hpr
    | succ d =>
      have hstep (i : ℕ) (hi : i < 4) :
          (skip p || scan i k d (p+1) (3*s.prod*p)
            (4*(s.map (· - 1)).prod*(p-1)) (p::s)) = true ∧
          scan i k (d+1) (p+1) (3*s.prod) (4*(s.map (· - 1)).prod) s = true := by
        have hhere := hw i hi
        rw [scan.eq_def] at hhere
        simp only [not_le.mpr he, if_false, Bool.and_eq_true] at hhere
        exact hhere
      by_cases hpu : p ∈ u
      · have hprime := Nat.prime_of_mem_primeFactors (sub hpu)
        have hs' : p ∉ s := fun hps => (hsm p hps).false
        have hd' := List.nodup_cons.mpr (And.intro hs' hd)
        have hset' : (p::s).toFinset ∪ u.erase p = n.primeFactors := by
          rw [List.toFinset_cons, ← hset]
          ext q
          simp only [mem_union, mem_insert, mem_erase]
          by_cases hq : q = p
          · simp [hq,hpu]
          · simp [hq]
        have hc : (u.erase p).card = d+1 := by rw [card_erase_of_mem hpu, hcard]; omega
        have hsm' : ∀ q ∈ p::s, q < p+1 := by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hqs
          · exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (hsm _ hqs)
        have hu' : ∀ q ∈ u.erase p, p+1 ≤ q := by
          intro q hq
          obtain ⟨hne,hm⟩ := mem_erase.mp hq
          exact Nat.lt_of_le_of_ne (hu _ hm) (Ne.symm hne)
        apply ih d (p+1) (p::s) (u.erase p) hd' (by omega) hset' hc hsm' hu'
        intro i hi
        have hpos := (Bool.or_eq_true _ _).mp (hstep i hi).1
        have hinc := hpos.resolve_left (keep_prime hprime)
        simpa only [List.prod_cons, List.map_cons, mul_comm, mul_assoc, mul_left_comm] using hinc
      · apply ih (d+1) (p+1) s u hd (by omega) hset hcard _ _ (fun i hi => (hstep i hi).2)
        · exact fun q hq => Nat.lt_succ_of_lt (hsm q hq)
        · intro q hq
          exact Nat.lt_of_le_of_ne (hu _ hq) (fun heq => hpu (heq ▸ hq))

private lemma excluded {m : ℕ} (ho : Odd m) (hsq : IsSquare m) (hs : 3*sigma 1 m = 4*m+5)
    {k d p : ℕ} (cert : complete k d p) (hp : 2 ≤ p) (hmin : p ≤ m.minFac) :
    m.primeFactors.card ≠ d+1 := by
  intro hc
  have hm : 0 < m := by obtain ⟨a,ha⟩ := ho; omega
  have hod (q : ℕ) (hq : q ∈ m.primeFactors) : q % 2 = 1 :=
    Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq))
  apply scan_false hm hs hsq hod k d p [] m.primeFactors (by simp) hp
    (by simp) hc (by simp) _ cert
  intro q hq
  exact hmin.trans (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hq).two_le
    (Nat.dvd_of_mem_primeFactors hq))

/-- Support bounds using the smallest possible odd prime. -/
theorem support {m : ℕ} (ho : Odd m) (hc : 3 ≤ m.primeFactors.card)
    (hsq : IsSquare m) (hs : 3*sigma 1 m = 4*m+5) (h5 : 5 ≤ m.minFac) :
    5 ≤ m.primeFactors.card ∧
    (11 ≤ m.minFac → 7 ≤ m.primeFactors.card) ∧
    (13 ≤ m.minFac → 8 ≤ m.primeFactors.card) ∧
    (17 ≤ m.minFac → 9 ≤ m.primeFactors.card) ∧
    (19 ≤ m.minFac → 11 ≤ m.primeFactors.card) := by
  have h5c : 5 ≤ m.primeFactors.card := by
    have := excluded ho hsq hs cert3 (by decide) h5
    have := excluded ho hsq hs cert4 (by decide) h5
    omega
  have h7c (h : 11 ≤ m.minFac) : 7 ≤ m.primeFactors.card := by
    have := excluded ho hsq hs cert5 (by decide) h
    have := excluded ho hsq hs cert6 (by decide) h
    omega
  have h8c (h : 13 ≤ m.minFac) : 8 ≤ m.primeFactors.card := by
    have := excluded ho hsq hs cert7 (by decide) h
    have := h7c (by omega)
    omega
  have h9c (h : 17 ≤ m.minFac) : 9 ≤ m.primeFactors.card := by
    have := excluded ho hsq hs cert8 (by decide) h
    have := h8c (by omega)
    omega
  refine ⟨h5c,h7c,h8c,h9c,?_⟩
  intro h
  have := excluded ho hsq hs cert9 (by decide) h
  have := excluded ho hsq hs cert10 (by decide) h
  have := h9c (by omega)
  omega

/-- Every divisor of σ(m) admits −5 as a square. -/
private lemma jacobi {m d : ℕ} (hsq : IsSquare m) (hs : 3*sigma 1 m = 4*m+5)
    (hd : d ∣ sigma 1 m) : jacobiSym (-5) d ≠ -1 := by
  intro h
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one h
  obtain ⟨r,rfl⟩ := hsq
  refine ⟨(2:ZMod d)*r, ?_⟩
  have hdiv : d ∣ 4*(r*r)+5 := hs ▸ dvd_mul_of_dvd_right hd 3
  have hz := (ZMod.natCast_eq_zero_iff _ d).mpr hdiv
  push_cast at hz ⊢
  linear_combination -hz

private lemma block {m p : ℕ} (hm : 0 < m) (hp : p.Prime) :
    sigma 1 (p ^ m.factorization p) ∣ sigma 1 m := by
  have he := (isMultiplicative_sigma (k := 1)).map_mul_of_coprime
    ((Nat.coprime_ordCompl hp hm.ne').pow_left (m.factorization p))
  rw [Nat.ordProj_mul_ordCompl_eq_self] at he
  rw [he]
  exact dvd_mul_right _ _

/-- The first five positive even valuations of 5 all fail the Jacobi test.
For valuations 4 and 8 take the factors 11 and 19, respectively. -/
private lemma first_power {m : ℕ} (hm : 0 < m) (h1 : m ≠ 1) (hsq : IsSquare m)
    (hs : 3*sigma 1 m = 4*m+5) :
    (m.minFac = 5 → 12 ≤ m.factorization 5) ∧
    (m.minFac = 7 → 4 ≤ m.factorization 7) ∧
    (m.minFac = 11 → 4 ≤ m.factorization 11) := by
  have hp := Nat.minFac_prime h1
  have hm' : m.minFac ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,Nat.minFac_dvd m,hm.ne'⟩
  have he : 0 < m.factorization m.minFac := Nat.pos_of_ne_zero
    (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hm'))
  obtain ⟨j,hj⟩ := even_power hm hsq m.minFac
  have hb := block hm hp
  rw [sigma_one_apply_prime_pow hp,hj] at hb
  have hu (d : ℕ) (hd : d ∣ ∑ i ∈ range (j+j+1), m.minFac^i) :
      jacobiSym (-5) d ≠ -1 := jacobi hsq hs (hd.trans hb)
  have h19 (hd : 19 ∣ ∑ i ∈ range (j+j+1), m.minFac^i) : False := hu 19 hd (by norm_num)
  refine ⟨?_,?_,?_⟩
  · intro h5
    rw [h5] at hj hu h19
    rw [h5] at he
    by_contra! hsmall
    have hjlo : 1 ≤ j := by omega
    have hjhi : j ≤ 5 := by omega
    interval_cases j
    · exact hu 31 (by decide) (by norm_num)
    · exact hu 11 (by decide) (by norm_num)
    · have hx := hu 19531 (by decide)
      rw [jacobiSym.mod_right _ (by decide : Odd 19531)] at hx
      exact hx (by norm_num)
    · exact h19 (by decide)
    · have hx := hu 12207031 (by decide)
      rw [jacobiSym.mod_right _ (by decide : Odd 12207031)] at hx
      exact hx (by norm_num)
  · intro h7
    rw [h7] at he hj h19
    by_contra! hsmall
    have hj1 : j = 1 := by omega
    subst j
    exact h19 (by decide)
  · intro h11
    rw [h11] at he hj h19
    by_contra! hsmall
    have hj1 : j = 1 := by omega
    subst j
    exact h19 (by decide)

/-- The least odd prime is 5. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → IsSquare m → m.minFac = 5 → 5 ≤ m.primeFactors.card →
    12 ≤ m.factorization 5 → (∀ d : ℕ, d ∣ sigma 1 m → jacobiSym (-5) d ≠ -1) →
    3*sigma 1 m ≠ 4*m+5

/-- The least odd prime is 7. -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → IsSquare m → m.minFac = 7 → 5 ≤ m.primeFactors.card →
    4 ≤ m.factorization 7 → (∀ d : ℕ, d ∣ sigma 1 m → jacobiSym (-5) d ≠ -1) →
    3*sigma 1 m ≠ 4*m+5

/-- The odd cofactor is coprime to 210. -/
def H3 : Prop :=
  ∀ m : ℕ, Odd m → IsSquare m → 11 ≤ m.minFac → 7 ≤ m.primeFactors.card →
    (m.minFac = 11 → 4 ≤ m.factorization 11) →
    (13 ≤ m.minFac → 8 ≤ m.primeFactors.card) →
    (17 ≤ m.minFac → 9 ≤ m.primeFactors.card) →
    (19 ≤ m.minFac → 11 ≤ m.primeFactors.card) →
    (∀ d : ℕ, d ∣ sigma 1 m → jacobiSym (-5) d ≠ -1) →
    3*sigma 1 m ≠ 4*m+5

open OMA.R_OeisA76495_conjecture_R2_H3_R1 in
theorem main : H1 → H2 → H3 → OMA.R_OeisA76495_conjecture_R2_H3_R1_H1_R1.H2 := by
  intro h1 h2 h3 n he hc hod hmod h3n _ hs
  obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp he
  have ho : Odd m := Nat.odd_iff.mpr (by omega)
  have hm : 0 < m := by omega
  have h1m : m ≠ 1 := by
    intro heq
    subst m
    norm_num at hc
  have h2m : 2 ∉ m.primeFactors := fun h => ho.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors h)
  rw [Nat.primeFactors_mul (by decide) hm.ne', Nat.prime_two.primeFactors,
    singleton_union, card_insert_of_notMem h2m] at hc
  rw [sigma_two_mul ho] at hs hod
  have hs' : 3*sigma 1 m = 4*m+5 := by omega
  have hsq := square_of_odd_sigma m ho (Nat.odd_mul.mp hod).2
  have hp := Nat.minFac_prime h1m
  have h5 : 5 ≤ m.minFac := by
    have hh := Nat.minFac_dvd m
    have hpo := Nat.odd_iff.mp (ho.of_dvd_nat hh)
    have hne : m.minFac ≠ 3 := by
      intro h
      rw [h] at hh
      exact h3n (dvd_mul_of_dvd_right hh 2)
    have := hp.two_le
    omega
  obtain ⟨hc5,hc7,hc8,hc9,hc11⟩ := support ho (by omega) hsq hs' h5
  obtain ⟨h5p,h7p,h11p⟩ := first_power hm h1m hsq hs'
  have hj (d : ℕ) (hd : d ∣ sigma 1 m) := jacobi hsq hs' hd
  by_cases h : m.minFac = 5
  · exact h1 m ho hsq h hc5 (h5p h) hj hs'
  by_cases h' : m.minFac = 7
  · exact h2 m ho hsq h' hc5 (h7p h') hj hs'
  have hl : 11 ≤ m.minFac := by
    by_contra! hbad
    generalize m.minFac = p at h5 h h' hp hbad
    interval_cases p <;> norm_num at hp <;> omega
  exact h3 m ho hsq hl (hc7 hl) h11p hc8 hc9 hc11 hj hs'
end OMA.R_OeisA76495_conjecture_R2_H3_R1_H1_R1_H2_R1
