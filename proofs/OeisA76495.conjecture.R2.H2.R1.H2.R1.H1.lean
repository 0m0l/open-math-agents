import OMAReductions.R_OeisA76495_conjecture_R2_H2_R1_H2_R1

/-
# No odd nine-prime solution to σ(n) = 3n + 5

This addresses the nine-prime step of A076495. The parent reduction already
bounds the largest prime by 4000. To avoid looping over large exponent boxes,
keep the largest prime symbolic as long as possible, bounding it by the two
extrema of the current box. Each remaining prime p has a lower bound t on
p^(v_p+1). Branch on the smallest such t. The exact branch means that the
local divisor sum (t−1)/(p−1) must have gcd dividing 5 with the product of
the eight smaller primes. The other branch raises t to p*t. All leaf
inequalities and support enumeration are checked by the kernel.

Credit: @para1lel
-/

namespace NineOdd

open Finset ArithmeticFunction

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

/-- Eliminate a box once the ninth prime is known. Conditional on all of
its exact entries x, the identity is A ∏ (x−1) = B ∏ x + C. -/
private def finish (R C : ℕ) : ℕ → ℕ → ℕ → Box → Bool
  | 0, _, _, _ => false
  | k+1, A, B, l =>
    if A ≤ B then true else if B * den l + C < A * low l then true else
    match l with
    | [] => decide (A ≠ B + C)
    | (p,t) :: w =>
      (decide (¬ Nat.gcd R ((t-1)/(p-1)) ∣ 5) || finish R C k (A*(t-1)) (B*t) w) &&
        finish R C k A B (put p (t*p) w)

/-- Keep the ninth prime symbolic until its range contains at most one odd integer. -/
private def cover (R C b : ℕ) : ℕ → ℕ → ℕ → Box → Bool
  | 0, _, _, _ => false
  | k+1, A, B, l =>
    let hi := if A < B then min 3999 ((B-1)/(B-A)) else 3999
    if hi < b then true else
    let X := A * low l
    let Y := B * den l
    if X ≤ C then false else if Y ≤ X then true else
    let lo := max b ((X-C-1)/(Y-X)+1)
    if hi < lo then true else if hi ≤ lo+1 then
      let r := hi - (if hi%2 = 0 then 1 else 0)
      if r ≤ 13 then false else if r < lo ∨ Nat.gcd r 15015 ≠ 1 then true else
      finish R (C*r*(r-1)) 72 (A*r) (B*(r-1)) (put r (r*r) l)
    else
      match l with
      | [] => false
      | (p,t) :: w =>
        (decide (¬ Nat.gcd R ((t-1)/(p-1)) ∣ 5) || cover R C b k (A*(t-1)) (B*t) w) &&
          cover R C b k A B (put p (t*p) w)

private def test (s : List ℕ) : Bool :=
  let R := s.prod
  let Q := (s.map (· - 1)).prod
  cover R (5*R*Q) (s.headD 0 + 1) 72 R (3*Q) (s.reverse.map (fun p => (p,p*p)))

/-- Prefixes are accumulated in decreasing order. The unresolved d+1 primes
are all at least p, so a geometric upper bound prunes whole subtrees. -/
private def scan (i : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _, _, _ => false
  | k+1, d, p, A, B, s =>
    if A * p^(d+1) ≤ B * (p-1)^(d+1) then true else
    match d with
    | 0 => if s.sum % 7 = i then test s else true
    | j+1 =>
      (decide (¬ p.Prime) || scan i k j (p+1) (A*p) (B*(p-1)) (p::s)) &&
        scan i k (j+1) (p+1) A B s

-- Separate proof terms keep the peak kernel memory per computation small.
set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem cert0 : scan 0 80 8 3 1 3 [] = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem cert1 : scan 1 80 8 3 1 3 [] = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem cert2 : scan 2 80 8 3 1 3 [] = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem cert3 : scan 3 80 8 3 1 3 [] = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem cert4 : scan 4 80 8 3 1 3 [] = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem cert5 : scan 5 80 8 3 1 3 [] = true := by decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
private theorem cert6 : scan 6 80 8 3 1 3 [] = true := by decide +kernel

private theorem certificate (i : ℕ) (h : i < 7) : scan i 80 8 3 1 3 [] = true := by
  interval_cases i
  · exact cert0
  · exact cert1
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5
  · exact cert6

/-- Replace lower bounds with actual shifted prime powers. -/
private def actual (f : ℕ → ℕ) (l : Box) : Box := l.map fun z => (z.1, f z.1)

private def good (R : ℕ) (f : ℕ → ℕ) (z : ℕ × ℕ) : Prop :=
  2 ≤ z.1 ∧ 2 ≤ z.2 ∧ (∃ j : ℕ, f z.1 = z.2 * z.1^j) ∧
  Nat.gcd R ((f z.1 - 1)/(z.1 - 1)) ∣ 5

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

private lemma below {R p t : ℕ} {f : ℕ → ℕ} (h : good R f (p,t)) : t ≤ f p := by
  obtain ⟨hp, _, ⟨j,hj⟩, _⟩ := h
  change 2 ≤ p at hp
  change f p = t * p^j at hj
  rw [hj]
  exact Nat.le_mul_of_pos_right t (pow_pos (by omega) _)

private lemma raise {R p t : ℕ} {f : ℕ → ℕ} {w : Box}
    (h : good R f (p,t)) (ht : f p ≠ t) (hw : ∀ z ∈ w, good R f z) :
    ∀ z ∈ put p (t*p) w, good R f z := by
  intro z hz
  rcases List.mem_cons.mp ((put_perm _ _ _).mem_iff.mp hz) with rfl | hzw
  · obtain ⟨hp,ht2,⟨j,hj⟩,hd⟩ := h
    change 2 ≤ p at hp
    change 2 ≤ t at ht2
    change f p = t * p^j at hj
    refine ⟨hp, ht2.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < p)), ?_, hd⟩
    cases j with
    | zero => exact False.elim (ht (by simpa using hj))
    | succ j => exact ⟨j, by simpa [pow_succ', mul_assoc] using hj⟩
  · exact hw _ hzw

private lemma bounds {R : ℕ} {f : ℕ → ℕ} {l : Box} (g : ∀ z ∈ l, good R f z) :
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

private lemma transfer {R : ℕ} {f : ℕ → ℕ} {l : Box} (g : ∀ z ∈ l, good R f z)
    {A B C : ℕ} (h : A * low (actual f l) ≤ B * den (actual f l) + C) :
    A * low l ≤ B * den l + C := by
  obtain ⟨hp,_,hle,hlo⟩ := bounds g
  apply Nat.le_of_mul_le_mul_right _ hp
  linarith only [Nat.mul_le_mul_right (den l) h, Nat.mul_le_mul_left A hlo,
    Nat.mul_le_mul_left C hle]

private lemma finish_false {R C : ℕ} (hc : 0 < C) (f : ℕ → ℕ) (k A B : ℕ) (l : Box)
    (g : ∀ z ∈ l, good R f z)
    (h : A * low (actual f l) = B * den (actual f l) + C) :
    finish R C k A B l ≠ true := by
  induction k generalizing A B l with
  | zero => simp [finish]
  | succ k ih =>
    have ha : ¬ A ≤ B := by
      intro hh
      have := Nat.mul_le_mul hh (bounds g).2.1
      omega
    have he := transfer g h.le
    rw [finish.eq_def]
    simp only [ha, if_false, not_lt.mpr he]
    intro hw
    cases l with
    | nil =>
      change decide (A ≠ B + C) = true at hw
      exact (of_decide_eq_true hw) (by simpa [actual, low, den] using h)
    | cons z l =>
      obtain ⟨p,t⟩ := z
      obtain ⟨hz,hl⟩ := List.forall_mem_cons.mp g
      obtain ⟨hy,hn⟩ := (Bool.and_eq_true _ _).mp hw
      change A * ((f p-1) * low (actual f l)) = B * (f p * den (actual f l)) + C at h
      by_cases ht : f p = t
      · rcases (Bool.or_eq_true _ _).mp hy with hbad | hsub
        · exact (of_decide_eq_true hbad) (by simpa only [ht] using hz.2.2.2)
        · apply ih _ _ l hl _ hsub
          simpa only [ht, mul_assoc] using h
      · apply ih _ _ _ (raise hz ht hl) _ hn
        obtain ⟨h1,h2⟩ := perm_actual (f := f) (put_perm p (t*p) l)
        rw [h1,h2]
        exact h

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

private lemma upper_r {A B r : ℕ} (hcap : r ≤ 3999) (hr : r.Prime) (hh : B*(r-1) < A*r) :
    r ≤ (if A < B then min 3999 ((B-1)/(B-A)) else 3999) := by
  split
  · rename_i hab
    apply le_min hcap
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    have : r * (B-A) < B := by
      linarith only [hh, congrArg (fun z => r*z) (Nat.sub_add_cancel hab.le),
        congrArg (fun z => B*z) (Nat.sub_add_cancel hr.pos)]
    omega
  · exact hcap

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

private lemma high_coprime {r : ℕ} (hr : r.Prime) (h13 : 13 < r) : Nat.gcd r 15015 = 1 := by
  have h (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 13) : r.Coprime j :=
    hr.coprime_iff_not_dvd.mpr fun hd => (show j < r by omega).not_ge (Nat.le_of_dvd hj hd)
  exact ((((h 3 (by decide) (by decide)).mul_right (h 5 (by decide) (by decide))).mul_right
    (h 7 (by decide) (by decide))).mul_right (h 11 (by decide) (by decide))).mul_right
    (h 13 (by decide) (by decide))

private lemma cover_false {R C b r : ℕ} (hc : 0 < C) (f : ℕ → ℕ)
    (hb : b ≤ r) (hr : r.Prime) (ho : r % 2 = 1) (hcap : r ≤ 3999)
    (gr : good R f (r,r*r)) (k A B : ℕ) (l : Box) (g : ∀ z ∈ l, good R f z)
    (h : A*r*((f r-1)*low (actual f l)) =
          B*(r-1)*(f r*den (actual f l)) + C*r*(r-1)) :
    cover R C b k A B l ≠ true := by
  induction k generalizing A B l with
  | zero => simp [cover]
  | succ k ih =>
    obtain ⟨hh,hu⟩ := free_bounds hr.two_le (below gr) hc (bounds g).2.1 h
    have ht := transfer g hu
    have hi := upper_r hcap hr hh
    rw [cover.eq_def]
    simp only [not_lt.mpr (hb.trans hi), if_false]
    by_cases hcx : A * low l ≤ C
    · simp [hcx]
    have hr1 := hr.pos
    have he : (A * low l) * (r+1) ≤ (B * den l)*r + C := by linarith only [ht]
    obtain ⟨hxy,hlo⟩ := lower_r hb (lt_of_not_ge hcx) he
    rw [if_neg hcx, if_neg (not_le.mpr hxy), if_neg (not_lt.mpr (hlo.trans hi))]
    generalize hi_def : (if A < B then min 3999 ((B-1)/(B-A)) else 3999) = u at hi ⊢
    split
    · rename_i hclose
      have hr' : u - (if u%2 = 0 then 1 else 0) = r := by split <;> omega
      rw [hr']
      by_cases h13 : r ≤ 13
      · simp [h13]
      rw [if_neg h13, if_neg (by simp [not_lt.mpr hlo, high_coprime hr (by omega)])]
      have hperm := put_perm r (r*r) l
      apply finish_false (Nat.mul_pos (Nat.mul_pos hc hr.pos) (by omega : 0 < r-1)) f
      · intro z hz
        rcases List.mem_cons.mp (hperm.mem_iff.mp hz) with rfl | hw
        · exact gr
        · exact g _ hw
      · obtain ⟨h1,h2⟩ := perm_actual (f := f) hperm
        rw [h1,h2]
        exact h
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
        · rcases (Bool.or_eq_true _ _).mp hy with hbad | hsub
          · exact (of_decide_eq_true hbad) (by simpa only [ht'] using hz.2.2.2)
          · apply ih _ _ l hl _ hsub
            rw [ht'] at h
            linarith only [h]
        · apply ih _ _ _ (raise hz ht' hl) _ hn
          obtain ⟨h1,h2⟩ := perm_actual (f := f) (put_perm p (t*p) l)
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

private lemma equation {n : ℕ} (hn : 0 < n) (hs : sigma 1 n = 3*n+5) :
    let R := ∏ p ∈ n.primeFactors, p
    let Q := ∏ p ∈ n.primeFactors, (p-1)
    R * (∏ p ∈ n.primeFactors, (power n p - 1)) =
      3*Q * (∏ p ∈ n.primeFactors, power n p) + 5*R*Q := by
  intro R Q
  have h1 : (∏ p ∈ n.primeFactors, power n p) = n*R := by
    simp only [power, pow_succ, prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn.ne']
    rfl
  have h2 : (∏ p ∈ n.primeFactors, (power n p - 1)) = (3*n+5)*Q := by
    calc _ = ∏ p ∈ n.primeFactors, (sigma 1 (p ^ n.factorization p) * (p-1)) :=
              prod_congr rfl (fun p hp => geometric (Nat.prime_of_mem_primeFactors hp))
         _ = _ := by rw [prod_mul_distrib, ← sig_prod hn, hs]
  rw [h1,h2]
  ring

private lemma radical {n : ℕ} (hn : 0 < n) (hs : sigma 1 n = 3*n+5) :
    3 * (∏ p ∈ n.primeFactors, (p-1)) < ∏ p ∈ n.primeFactors, p := by
  have h1 : 0 < ∏ p ∈ n.primeFactors, p :=
    prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have h2 : 0 < ∏ p ∈ n.primeFactors, (p-1) := prod_pos (fun p hp =>
    Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt)
  have h := equation hn hs
  have hu : (∏ p ∈ n.primeFactors, (power n p - 1)) ≤ ∏ p ∈ n.primeFactors, power n p :=
    prod_le_prod (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.sub_le _ _)
  by_contra! hle
  have := Nat.mul_le_mul hle hu
  have := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 5) h1) h2
  dsimp only at h
  omega

private lemma initial_good {n R p : ℕ} (hn : 0 < n) (hs : sigma 1 n = 3*n+5)
    (hR : R ∣ n) (hp : p ∈ n.primeFactors) : good R (power n) (p,p*p) := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hp2 := hpr.two_le
  have he : 0 < n.factorization p := Nat.pos_of_ne_zero
    (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hp))
  refine ⟨hp2, hp2.trans (Nat.le_mul_of_pos_right p hpr.pos), ⟨n.factorization p - 1, ?_⟩, ?_⟩
  · change power n p = p*p * p^(n.factorization p - 1)
    rw [power, ← pow_two, ← pow_add, show n.factorization p + 1 = 2 + (n.factorization p - 1) by omega]
  · change Nat.gcd R ((power n p - 1)/(p-1)) ∣ 5
    rw [geometric hpr, Nat.mul_div_cancel _ (by omega : 0 < p-1)]
    have hd : sigma 1 (p ^ n.factorization p) ∣ sigma 1 n := by
      rw [sig_prod hn]
      exact dvd_prod_of_mem _ hp
    rw [hs] at hd
    exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right ((Nat.gcd_dvd_left _ _).trans hR) 3)).mpr
      ((Nat.gcd_dvd_right _ _).trans hd)

private lemma list_actual (n : ℕ) (s : List ℕ) (hs : s.Nodup) :
    let l := s.reverse.map (fun p => (p,p*p))
    low (actual (power n) l) = (∏ p ∈ s.toFinset, (power n p - 1)) ∧
    den (actual (power n) l) = ∏ p ∈ s.toFinset, power n p := by
  intro l
  have h := perm_actual (f := power n) ((s.reverse_perm).map (fun p => (p,p*p)))
  rw [show low (actual (power n) l) = _ from h.1, show den (actual (power n) l) = _ from h.2,
    List.prod_toFinset _ hs, List.prod_toFinset _ hs]
  clear h l hs
  induction s with
  | nil => exact ⟨rfl,rfl⟩
  | cons p s ih =>
    obtain ⟨h1,h2⟩ := ih
    change (power n p - 1) * _ = (power n p - 1) * _ ∧ power n p * _ = power n p * _
    exact ⟨congrArg (_ * ·) h1, congrArg (_ * ·) h2⟩

private lemma test_false {n r : ℕ} (hn : 0 < n) (hs : sigma 1 n = 3*n+5)
    (s : List ℕ) (hd : s.Nodup) (hset : insert r s.toFinset = n.primeFactors)
    (hnr : r ∉ s.toFinset) (hb : s.headD 0 + 1 ≤ r)
    (ho : r % 2 = 1) (hcap : r ≤ 3999) : test s ≠ true := by
  let R := s.prod
  let Q := (s.map (· - 1)).prod
  let l := s.reverse.map fun p => (p,p*p)
  have hrp : r ∈ n.primeFactors := by rw [← hset]; exact mem_insert_self _ _
  have hr := Nat.prime_of_mem_primeFactors hrp
  have sub : s.toFinset ⊆ n.primeFactors := by rw [← hset]; exact subset_insert _ _
  have hR : (∏ p ∈ s.toFinset, p) = R := by simpa [R] using List.prod_toFinset id hd
  have hQ : (∏ p ∈ s.toFinset, (p-1)) = Q := List.prod_toFinset _ hd
  have hR0 : 0 < R := hR ▸ prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (sub hp)).pos)
  have hQ0 : 0 < Q := hQ ▸ prod_pos (fun p hp => Nat.sub_pos_of_lt
    (Nat.prime_of_mem_primeFactors (sub hp)).one_lt)
  have hdiv : R ∣ n := by
    rw [← hR]
    exact (prod_dvd_prod_of_subset _ _ (fun p => p) sub).trans (Nat.prod_primeFactors_dvd n)
  have hv : ∀ z ∈ l, good R (power n) z := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    exact initial_good hn hs hdiv (sub (List.mem_toFinset.mpr (List.mem_reverse.mp hp)))
  apply cover_false (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 5) hR0) hQ0) (power n)
    hb hr ho hcap (initial_good hn hs hdiv hrp) 72 R (3*Q) l hv
  have h := equation hn hs
  dsimp only at h
  rw [← hset, prod_insert hnr, prod_insert hnr, prod_insert hnr, prod_insert hnr, hR, hQ] at h
  obtain ⟨hl,hu⟩ := list_actual n s hd
  change R*r*((power n r-1)*low (actual (power n) l)) =
    3*Q*(r-1)*(power n r*den (actual (power n) l)) + 5*R*Q*r*(r-1)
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

private lemma room {n p d : ℕ} (hn : 0 < n) (hs : sigma 1 n = 3*n+5)
    (s : List ℕ) (u : Finset ℕ) (hd : s.Nodup) (hp : 2 ≤ p)
    (hset : s.toFinset ∪ u = n.primeFactors) (hcard : u.card = d+1)
    (hsm : ∀ q ∈ s, q < p) (hu : ∀ q ∈ u, p ≤ q) :
    3*(s.map (· - 1)).prod*(p-1)^(d+1) < s.prod*p^(d+1) := by
  have hdis : Disjoint s.toFinset u := by
    apply disjoint_left.mpr
    intro q h1 h2
    exact (hsm q (List.mem_toFinset.mp h1)).not_ge (hu q h2)
  have h1 := radical hn hs
  have h2 := cost hp hu
  have hR : (∏ q ∈ s.toFinset, q) = s.prod := by simpa using List.prod_toFinset id hd
  rw [← hset, prod_union hdis, prod_union hdis, hR, List.prod_toFinset _ hd] at h1
  rw [hcard] at h2
  have hpo : 0 < (p-1)^(d+1) := pow_pos (by omega) _
  apply Nat.lt_of_mul_lt_mul_right (a := ∏ q ∈ u, (q-1))
  linarith only [Nat.mul_lt_mul_of_pos_right h1 hpo, Nat.mul_le_mul_left s.prod h2]

private lemma scan_false {n : ℕ} (hn : 0 < n) (hs : sigma 1 n = 3*n+5)
    (ho : ∀ q ∈ n.primeFactors, q % 2 = 1) (hcap : ∀ q ∈ n.primeFactors, q < 4000)
    (k d p : ℕ) (s : List ℕ) (u : Finset ℕ) (hd : s.Nodup) (hp : 2 ≤ p)
    (hset : s.toFinset ∪ u = n.primeFactors) (hcard : u.card = d+1)
    (hsm : ∀ q ∈ s, q < p) (hu : ∀ q ∈ u, p ≤ q) :
    ¬ ∀ i : ℕ, i < 7 → scan i k d p s.prod (3*(s.map (· - 1)).prod) s = true := by
  induction k generalizing d p s u with
  | zero => intro hw; have hh := hw 0 (by decide); contradiction
  | succ k ih =>
    have he := room hn hs s u hd hp hset hcard hsm hu
    intro hw
    have sub : u ⊆ n.primeFactors := by rw [← hset]; exact subset_union_right
    cases d with
    | zero =>
      obtain ⟨r,rfl⟩ := card_eq_one.mp hcard
      have hr : r ∈ ({r} : Finset ℕ) := mem_singleton_self r
      have hpr := hu r hr
      have htest := hw (s.sum % 7) (Nat.mod_lt _ (by decide))
      rw [scan.eq_def] at htest
      simp only [not_le.mpr he, if_false, if_true] at htest
      apply test_false hn hs s hd _ _ _ (ho r (sub hr)) (by have := hcap r (sub hr); omega) htest
      · rw [← hset, union_comm, singleton_union]
      · intro hr'
        exact (hsm r (List.mem_toFinset.mp hr')).not_ge hpr
      · cases s with
        | nil => simp only [List.headD_nil]; omega
        | cons q s =>
          have hq := hsm q (List.mem_cons_self ..)
          exact Nat.le_trans hq hpr
    | succ d =>
      have hstep (i : ℕ) (hi : i < 7) :
          (decide (¬ p.Prime) || scan i k d (p+1) (s.prod*p)
            (3*(s.map (· - 1)).prod*(p-1)) (p::s)) = true ∧
          scan i k (d+1) (p+1) s.prod (3*(s.map (· - 1)).prod) s = true := by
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
        have hinc := hpos.resolve_left (by simpa using hprime)
        simpa only [List.prod_cons, List.map_cons, mul_comm, mul_assoc, mul_left_comm] using hinc
      · apply ih (d+1) (p+1) s u hd (by omega) hset hcard _ _ (fun i hi => (hstep i hi).2)
        · exact fun q hq => Nat.lt_succ_of_lt (hsm q hq)
        · intro q hq
          exact Nat.lt_of_le_of_ne (hu _ hq) (fun heq => hpu (heq ▸ hq))

end NineOdd

open ArithmeticFunction NineOdd

theorem OMA.solution : OMA.R_OeisA76495_conjecture_R2_H2_R1_H2_R1.H1 := by
  intro n hodd hc _ hcap _ hs
  have hn : 0 < n := by obtain ⟨k,hk⟩ := hodd; omega
  have ho (p : ℕ) (hp : p ∈ n.primeFactors) : p % 2 = 1 :=
    Nat.odd_iff.mp (Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors hp))
  apply scan_false hn hs ho hcap 80 8 3 [] n.primeFactors (by simp) (by decide)
    (by simp) hc (by simp) _ certificate
  intro p hp
  have := ho p hp
  have := (Nat.prime_of_mem_primeFactors hp).two_le
  omega
