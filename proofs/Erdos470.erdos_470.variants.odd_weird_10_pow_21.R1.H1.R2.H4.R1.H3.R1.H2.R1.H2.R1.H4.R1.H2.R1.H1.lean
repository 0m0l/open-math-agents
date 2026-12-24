import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1
/-!
For a prefix M and k+1 remaining primes, omit the largest prime q and keep
one copy of each of the other k. Their product P satisfies P ≤ t^k whenever
M t^(k+1) ≥ 10^21: use either q ≤ t or M P q ≤ n. Bernoulli's inequality
then bounds the divisor sum of M P from below without enumerating primes.
-/

open ArithmeticFunction

private lemma tangent (p t : ℕ) (hp : 0 < p) (ht : 0 < t) :
    (t+1)^(t+1) * p^t ≤ t^t * (p+1)^(t+1) := by
  have pp : (0 : ℚ) < p := by exact_mod_cast hp
  have tt : (0 : ℚ) < t := by exact_mod_cast ht
  have h := one_add_mul_sub_le_pow (a := (t : ℚ) * (p+1 : ℚ) / ((t+1 : ℚ) * p))
    (by have : (0 : ℚ) < (t : ℚ) * (p+1 : ℚ) / ((t+1 : ℚ) * p) := by positivity
        linarith) (t+1)
  push_cast at h
  rw [show (1 : ℚ) + (t+1 : ℚ) * ((t : ℚ) * (p+1 : ℚ) / ((t+1 : ℚ)*p) - 1) = t / (p : ℚ) by
    field_simp; ring, div_pow, mul_pow, mul_pow, div_le_div_iff₀ (by positivity) (by positivity),
    pow_succ (p : ℚ), pow_succ (t : ℚ)] at h
  have h' : (t+1 : ℚ)^(t+1) * (p : ℚ)^t ≤ (t : ℚ)^t * (p+1 : ℚ)^(t+1) := by
    apply le_of_mul_le_mul_right _ (show (0 : ℚ) < (t : ℚ)*p by positivity)
    convert h using 1 <;> ring
  exact_mod_cast h'

private lemma productBound (l : List ℕ) (t : ℕ) (ht : 0 < t)
    (hp : ∀ p ∈ l, 0 < p) (cap : l.prod ≤ t^l.length) :
    (t+1)^l.length * l.prod ≤ t^l.length * (l.map (· + 1)).prod := by
  have bound (u : List ℕ) (pos : ∀ p ∈ u, 0 < p) :
      (t+1)^(u.length*(t+1)) * u.prod^t ≤ t^(u.length*t) * (u.map (· + 1)).prod^(t+1) := by
    induction u with
    | nil => simp
    | cons p u ih =>
      simp only [List.prod_cons, List.map_cons, List.length_cons, mul_pow]
      rw [Nat.succ_mul u.length, Nat.succ_mul u.length t]
      simpa only [mul_assoc, mul_left_comm, mul_comm, pow_add] using Nat.mul_le_mul
        (ih fun x hx => pos x (by simp [hx])) (tangent p t (pos p (by simp)) ht)
  apply le_of_pow_le_pow_left₀ (n := t+1) (by omega) (Nat.zero_le _)
  rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]
  calc
    _ = ((t+1)^(l.length*(t+1)) * l.prod^t) * l.prod := by rw [mul_assoc, ← pow_succ]
    _ ≤ _ := Nat.mul_le_mul (bound l hp) cap
    _ = _ := by rw [mul_right_comm, ← pow_add, Nat.mul_succ]

private lemma primeSigma {p : ℕ} (pp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_one_apply, pp.divisors]
  simp [pp.ne_one.symm, add_comm]

private lemma tailSigma (M : ℕ) (l : List ℕ) (hs : l.Pairwise (· < ·))
    (hp : ∀ p ∈ l, p.Prime ∧ p.Coprime M) :
    sigma 1 (M * l.prod) = sigma 1 M * (l.map (· + 1)).prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    obtain ⟨lt, sorted⟩ := List.pairwise_cons.mp hs
    obtain ⟨pp, cp⟩ := hp p (by simp)
    have rest : ∀ q ∈ l, q.Prime ∧ q.Coprime M := fun q h => hp q (by simp [h])
    have co : p.Coprime (M * l.prod) := cp.mul_right (Nat.coprime_list_prod_right_iff.mpr
      fun q h => (Nat.coprime_primes pp (rest q h).1).mpr (lt q h).ne)
    rw [List.prod_cons, List.map_cons, List.prod_cons, mul_left_comm,
      isMultiplicative_sigma.map_mul_of_coprime co, primeSigma pp, ih sorted rest, mul_left_comm]

private lemma excludeTail {n : ℕ} (nz : 0 < n) (hn : n < 10^21)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) (M t k : ℕ) (mp : 0 < M) (tp : 0 < t)
    (big : 10^21 ≤ M * t^(k+1)) (ab : 2*M*t^k ≤ sigma 1 M * (t+1)^k)
    (ps : List ℕ) (len : ps.length = k+1) (ord : ps.Pairwise (· < ·))
    (pr : ∀ p ∈ ps, p.Prime ∧ p.Coprime M) (div : M * ps.prod ∣ n) : False := by
  induction ps using List.reverseRecOn with
  | nil => simp at len
  | append_singleton l q =>
    simp at len
    subst k
    obtain ⟨hs,_,last⟩ := List.pairwise_append.mp ord
    have hp : ∀ p ∈ l, p.Prime ∧ p.Coprime M := fun p h => pr p (by simp [h])
    have pos : ∀ p ∈ l, 0 < p := fun p h => (hp p h).1.pos
    have lp := List.prod_pos pos
    rw [List.prod_append, List.prod_singleton, ← mul_assoc] at div
    have lim := Nat.le_of_dvd nz div
    have hdef := hd _ (Nat.mem_properDivisors.mpr ⟨dvd_trans (dvd_mul_right _ q) div,
      lt_of_lt_of_le (lt_mul_of_one_lt_right (by positivity) (pr q (by simp)).1.one_lt) lim⟩)
    have cap : l.prod ≤ t^l.length := by
      by_cases h : q ≤ t
      · exact List.prod_le_pow_card l t (fun p hmem => (last p hmem q (by simp)).le.trans h)
      · by_contra! bad
        rw [pow_succ t, ← mul_assoc] at big
        exact hn.not_ge (big.trans ((Nat.mul_le_mul (Nat.mul_le_mul_left M bad.le)
          (le_of_not_ge h)).trans lim))
    have enough : 2 * (M*l.prod) ≤ sigma 1 (M*l.prod) := by
      rw [tailSigma M l hs hp]
      apply Nat.le_of_mul_le_mul_right _ (pow_pos tp l.length)
      calc
        _ = (2*M*t^l.length) * l.prod := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_right _ ab
        _ = sigma 1 M * ((t+1)^l.length * l.prod) := by rw [mul_assoc]
        _ ≤ _ := Nat.mul_le_mul_left _ (productBound l t tp pos cap)
        _ = _ := by ac_rfl
    unfold Nat.Deficient at hdef
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at enough
    omega

private lemma nextPrime {n : ℕ} (nz : 0 < n) (hn : n < 10^21)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient) (p : ℕ) (pp : p.Prime)
    (low : 9 ≤ p) (high : p < 15) (l : List ℕ) (len : l.length = 9)
    (ord : l.Pairwise (· < ·)) (pr : ∀ x ∈ l, x.Prime ∧ p < x)
    (div : 3^4 * 7 * p * l.prod ∣ n) : False := by
  have cases : p = 11 ∨ p = 13 := by interval_cases p <;> first | omega | exact absurd pp (by decide)
  have sigmaM : sigma 1 (3^4 * 7 * p) = 121 * 8 * (p+1) := by
    have co : Nat.Coprime (3^4 * 7) p := by rcases cases with rfl|rfl <;> decide
    rw [isMultiplicative_sigma.map_mul_of_coprime co, primeSigma pp,
      isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^4) 7),
      primeSigma (by decide : Nat.Prime 7), sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    norm_num [Finset.sum_range_succ]
  refine excludeTail nz hn hd (3^4 * 7 * p) 84 8 (by positivity) (by decide) ?_ ?_ l len ord ?_ div
  · rcases cases with rfl|rfl <;> decide
  · rw [sigmaM]; rcases cases with rfl|rfl <;> decide
  · intro x hx
    obtain ⟨px,lt⟩ := pr x hx
    have cop (y : ℕ) (hy : 0 < y) (small : y < x) : x.Coprime y :=
      px.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hy small)
    exact ⟨px, (((cop 3 (by decide) (by omega)).pow_right 4).mul_right
      (cop 7 (by decide) (by omega))).mul_right (cop p pp.pos lt)⟩

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro small xs ys fit ordered n hn hw hd
  obtain ⟨fx,fy,fl⟩ := fit
  simp only [List.forall₂_cons_left_iff, List.forall₂_nil_left_iff, Prod.exists,
    true_implies, Bool.false_eq_true, false_implies, and_true] at fx
  obtain ⟨a,b,us,⟨_,rfl,_,rfl⟩,⟨c,e,vs,⟨_,rfl,he⟩,rfl,rfl⟩,rfl⟩ := fx
  have dvd : (ys.map Prod.fst).prod ∣ (ys.map fun x => x.1 ^ x.2).prod := by
    suffices ∀ k : ℕ, (ys.foldr (fun x rest p => p ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)) (fun _ : ℕ => True)) k →
        (ys.map Prod.fst).prod ∣ (ys.map fun x => x.1 ^ x.2).prod from this 9 fy
    clear * - ys
    induction ys with
    | nil => simp
    | cons x xs ih =>
      intro k hh
      simp only [List.map_cons, List.prod_cons]
      exact Nat.mul_dvd_mul (dvd_pow_self _ hh.2.2.2.2.1.ne') (ih _ hh.2.2.2.2.2)
  have div : (3^4 * 7^e) * (ys.map Prod.fst).prod ∣ n := by
    change _ ∣ 3^4 * (7^e * (ys.map fun x => x.1 ^ x.2).prod)
    rw [← mul_assoc]
    exact Nat.mul_dvd_mul_left _ dvd
  have ord : (ys.map Prod.fst).Pairwise (· < ·) :=
    List.pairwise_map.mpr (List.pairwise_append.mp ordered.2).2.1
  have primes : ∀ p ∈ ys.map Prod.fst, Nat.Prime p ∧ 7 < p := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact ⟨ordered.1 x (by simp [hx]), (List.pairwise_append.mp ordered.2).2.2 (7,e) (by simp) x hx⟩
  by_cases h : e = 1
  · subst e
    cases ys with
    | nil => contradiction
    | cons y zs =>
      obtain ⟨p,r⟩ := y
      change 9 ≤ p ∧ _ at fy
      by_cases high : 15 ≤ p
      · refine small [(3,4),(7,1)] ((p,r)::zs) ⟨?_, ⟨high,fy.2⟩,fl⟩ ordered hn hw hd
        simp [List.forall₂_cons_left_iff, List.forall₂_nil_left_iff]
        decide
      · rw [List.map_cons, List.prod_cons, pow_one, ← mul_assoc] at div
        obtain ⟨lt,sorted⟩ := List.pairwise_cons.mp ord
        refine nextPrime hw.pos hn hd p fy.2.2.1 fy.1 (by omega) (zs.map Prod.fst) ?_ sorted ?_ div
        · rw [List.length_map]; exact Nat.succ.inj fl
        · exact fun x hx => ⟨(primes x (List.mem_cons_of_mem _ hx)).1, lt x hx⟩
  · refine excludeTail hw.pos hn hd (3^4 * 7^2) 60 9 (by decide) (by decide) (by decide)
      ?_ (ys.map Prod.fst) (by rw [List.length_map]; exact fl) ord ?_ ?_
    · rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^4) (7^2)),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 7)]
      norm_num [Finset.sum_range_succ]
    · intro p hp
      obtain ⟨pp,gt⟩ := primes p hp
      exact ⟨pp, ((pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).pow_right 4).mul_right
        ((pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) gt)).pow_right 2)⟩
    · exact dvd_trans (Nat.mul_dvd_mul (Nat.mul_dvd_mul_left _ (pow_dvd_pow _ (by omega))) (dvd_refl _)) div
