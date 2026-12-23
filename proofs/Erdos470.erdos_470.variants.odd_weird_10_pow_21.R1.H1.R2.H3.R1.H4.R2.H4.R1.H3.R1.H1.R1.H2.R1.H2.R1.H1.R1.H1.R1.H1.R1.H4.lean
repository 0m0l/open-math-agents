import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p * p ^ e := by
  suffices h : sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) by rw [pow_succ'] at h; omega
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    simp only [sigmaPE]
    have h1 : (sigmaPE p e + p ^ (e + 1)) * (p - 1) + 1 =
        (sigmaPE p e * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by ring
    rw [h1, ih]
    have h2 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h2, show 1 + (p - 1) = p by omega, ← pow_succ]

private lemma sigmaPE_mul_sub_lt_of_le {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < p ^ e * b := by
  have h1 := sigmaPE_mul_sub_lt (by omega : 1 ≤ p) e
  have h2 : (b - 1) * p ≤ b * (p - 1) := by
    have ha : (b - 1) * p + p = b * p := by
      have : b - 1 + 1 = b := by omega
      calc (b - 1) * p + p = (b - 1 + 1) * p := by ring
        _ = b * p := by rw [this]
    have hc : b * (p - 1) + b = b * p := by
      have : p - 1 + 1 = p := by omega
      calc b * (p - 1) + b = b * (p - 1 + 1) := by ring
        _ = b * p := by rw [this]
    omega
  have h3 : (sigmaPE p e * (b - 1)) * p < (p ^ e * b) * p := by
    calc (sigmaPE p e * (b - 1)) * p = sigmaPE p e * ((b - 1) * p) := by ring
      _ ≤ sigmaPE p e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = b * (sigmaPE p e * (p - 1)) := by ring
      _ < b * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = (p ^ e * b) * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma coprime_prod_prime_pow {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hl : ∀ x ∈ l, x.1.Prime ∧ p < x.1) :
    Nat.Coprime p (l.map fun (q, e) => q ^ e).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd := hl hd (List.mem_cons_self ..)
    have hcop_hd : Nat.Coprime p (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd.1).mpr (by omega)).pow_right hd.2
    exact hcop_hd.mul_right (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private lemma sum_divisors_eq_prod_sigmaPE : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod.divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hprimes (p, e) (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl_primes : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (tl.map fun (q, k) => q ^ k).prod :=
      (coprime_prod_prime_pow hp fun x hx => ⟨htl_primes x hx, hpw'.1 x hx⟩).pow_left e
    rw [sum_divisors_mul_coprime hcop, Nat.sum_divisors_prime_pow hp, ← sigmaPE_eq_sum,
      sum_divisors_eq_prod_sigmaPE tl htl_primes hpw'.2]

private lemma f2_append {α β : Type*} {R : α → β → Prop} :
    ∀ {l1 l2 : List α} {m1 m2 : List β}, List.Forall₂ R l1 m1 → List.Forall₂ R l2 m2 →
      List.Forall₂ R (l1 ++ l2) (m1 ++ m2)
  | [], _, [], _, .nil, h2 => h2
  | _ :: _, _, _ :: _, _, .cons h h1, h2 => .cons h (f2_append h1 h2)

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
  rintro ⟨_, _, _, h23, h29, h31⟩ xs ys ⟨hslots, hys, hlen⟩ hsort n hlt hweird hdef
  rcases ys with _ | ⟨y0, ys1⟩
  · simp at hlen
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ at hys
  rcases hys with ⟨hy0_lo, _, hy0_p, hy0_odd, hy0_e, hys1⟩
  by_cases hle36 : y0.1 ≤ 36
  · have hcases : y0.1 = 23 ∨ y0.1 = 29 ∨ y0.1 = 31 := by
      clear * - hy0_lo hle36 hy0_p
      interval_cases h : y0.1 <;> (try norm_num at hy0_p) <;> (try omega)
    rcases hcases with heq | heq | heq
    · have hxs' : List.Forall₂ (fun s x => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
          ([(3, 2, false), (11, 1, false), (19, 1, false)] ++ [(23, 1, false)]) (xs ++ [y0]) :=
        f2_append hslots ( List.Forall₂.cons ⟨hy0_p, heq.symm, hy0_e, fun h => by cases h⟩ List.Forall₂.nil)
      have hys1' : ys1.foldr (fun x rest cutoff => cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)) (fun _ => True) 25 := by
        simpa [heq] using hys1
      have hlen' : ys1.length = 5 := by simp at hlen; omega
      have happ : (xs ++ [y0]) ++ ys1 = xs ++ y0 :: ys1 := by simp
      exact h23 (xs ++ [y0]) ys1 ⟨hxs', hys1', hlen'⟩ (by simpa [happ] using hsort)
        (by simpa [n, happ] using hlt) (by simpa [n, happ] using hweird) (by simpa [n, happ] using hdef)
    · have hxs' : List.Forall₂ (fun s x => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
          ([(3, 2, false), (11, 1, false), (19, 1, false)] ++ [(29, 1, false)]) (xs ++ [y0]) :=
        f2_append hslots ( List.Forall₂.cons ⟨hy0_p, heq.symm, hy0_e, fun h => by cases h⟩ List.Forall₂.nil)
      have hys1' : ys1.foldr (fun x rest cutoff => cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)) (fun _ => True) 31 := by
        simpa [heq] using hys1
      have hlen' : ys1.length = 5 := by simp at hlen; omega
      have happ : (xs ++ [y0]) ++ ys1 = xs ++ y0 :: ys1 := by simp
      exact h29 (xs ++ [y0]) ys1 ⟨hxs', hys1', hlen'⟩ (by simpa [happ] using hsort)
        (by simpa [n, happ] using hlt) (by simpa [n, happ] using hweird) (by simpa [n, happ] using hdef)
    · have hxs' : List.Forall₂ (fun s x => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
          ([(3, 2, false), (11, 1, false), (19, 1, false)] ++ [(31, 1, false)]) (xs ++ [y0]) :=
        f2_append hslots ( List.Forall₂.cons ⟨hy0_p, heq.symm, hy0_e, fun h => by cases h⟩ List.Forall₂.nil)
      have hys1' : ys1.foldr (fun x rest cutoff => cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2)) (fun _ => True) 33 := by
        simpa [heq] using hys1
      have hlen' : ys1.length = 5 := by simp at hlen; omega
      have happ : (xs ++ [y0]) ++ ys1 = xs ++ y0 :: ys1 := by simp
      exact h31 (xs ++ [y0]) ys1 ⟨hxs', hys1', hlen'⟩ (by simpa [happ] using hsort)
        (by simpa [n, happ] using hlt) (by simpa [n, happ] using hweird) (by simpa [n, happ] using hdef)
  · rcases List.forall₂_cons_left_iff.mp hslots with ⟨⟨p3', e3⟩, xs1, h3, hslots1, rfl⟩
    rcases List.forall₂_cons_left_iff.mp hslots1 with ⟨⟨p11', e11⟩, xs2, h11, hslots2, rfl⟩
    rcases List.forall₂_cons_left_iff.mp hslots2 with ⟨⟨p19', e19⟩, xs3, h19, hslots3, rfl⟩
    rcases List.forall₂_nil_left_iff.mp hslots3 with rfl
    rcases h3 with ⟨_, rfl, _, _⟩
    rcases h11 with ⟨_, rfl, _, _⟩
    rcases h19 with ⟨_, rfl, _, _⟩
    rcases ys1 with _ | ⟨⟨q1, b1⟩, _ | ⟨⟨q2, b2⟩, _ | ⟨⟨q3, b3⟩, _ | ⟨⟨q4, b4⟩, _ | ⟨⟨q5, b5⟩, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
    rcases y0 with ⟨q0, b0⟩
    simp only [List.foldr] at hys1
    rcases hys1 with ⟨h01, _, hq1_p, _, _, h12, _, hq2_p, _, _, h23', _, hq3_p, _, _, h34, _, hq4_p, _, _, h45, _, hq5_p, _, _, _⟩
    have hq0_ge : 37 ≤ q0 := by omega
    have hq1_ge : 41 ≤ q1 := by
      by_contra hlt1
      have h1 : 39 ≤ q1 := by omega
      have h2 : q1 ≤ 40 := by omega
      clear * - hq1_p h1 h2; interval_cases q1 <;> norm_num at hq1_p
    have hq2_ge : 43 ≤ q2 := by omega
    have hq3_ge : 47 ≤ q3 := by
      by_contra hlt3
      have h1 : 45 ≤ q3 := by omega
      have h2 : q3 ≤ 46 := by omega
      clear * - hq3_p h1 h2; interval_cases q3 <;> norm_num at hq3_p
    have hq4_ge : 53 ≤ q4 := by
      by_contra hlt4
      have h1 : 49 ≤ q4 := by omega
      have h2 : q4 ≤ 52 := by omega
      clear * - hq4_p h1 h2; interval_cases q4 <;> norm_num at hq4_p
    have hq5_ge : 59 ≤ q5 := by
      by_contra hlt5
      have h1 : 55 ≤ q5 := by omega
      have h2 : q5 ≤ 58 := by omega
      clear * - hq5_p h1 h2; interval_cases q5 <;> norm_num at hq5_p
    -- n already bound
    have hn_pos : 0 < n := by
      dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      have := pow_pos (by decide : 0 < 3) e3
      have := pow_pos (by decide : 0 < 11) e11
      have := pow_pos (by decide : 0 < 19) e19
      have := pow_pos hy0_p.pos b0
      have := pow_pos hq1_p.pos b1
      have := pow_pos hq2_p.pos b2
      have := pow_pos hq3_p.pos b3
      have := pow_pos hq4_p.pos b4
      have := pow_pos hq5_p.pos b5
      positivity
    have hAb : 2 * n < ∑ d ∈ n.divisors, d := by
      have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
        rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
      have : n < ∑ d ∈ n.properDivisors, d := hweird.1
      omega
    have hsig : ∑ d ∈ n.divisors, d =
        sigmaPE 3 e3 * sigmaPE 11 e11 * sigmaPE 19 e19 * sigmaPE q0 b0 * sigmaPE q1 b1 *
        sigmaPE q2 b2 * sigmaPE q3 b3 * sigmaPE q4 b4 * sigmaPE q5 b5 := by
      rw [sum_divisors_eq_prod_sigmaPE _ hsort.1 hsort.2]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have hn_eq : n = 3 ^ e3 * 11 ^ e11 * 19 ^ e19 * q0 ^ b0 * q1 ^ b1 * q2 ^ b2 * q3 ^ b3 * q4 ^ b4 * q5 ^ b5 := by
      dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]; ring
    have r1 := sigmaPE_mul_sub_lt_of_le (b := 3) (by decide) le_rfl e3
    have r2 := sigmaPE_mul_sub_lt_of_le (b := 11) (by decide) le_rfl e11
    have r3 := sigmaPE_mul_sub_lt_of_le (b := 19) (by decide) le_rfl e19
    have r4 := sigmaPE_mul_sub_lt_of_le (b := 37) (by decide) hq0_ge b0
    have r5 := sigmaPE_mul_sub_lt_of_le (b := 41) (by decide) hq1_ge b1
    have r6 := sigmaPE_mul_sub_lt_of_le (b := 43) (by decide) hq2_ge b2
    have r7 := sigmaPE_mul_sub_lt_of_le (b := 47) (by decide) hq3_ge b3
    have r8 := sigmaPE_mul_sub_lt_of_le (b := 53) (by decide) hq4_ge b4
    have r9 := sigmaPE_mul_sub_lt_of_le (b := 59) (by decide) hq5_ge b5
    have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt
      (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt r1 r2) r3) r4) r5) r6) r7) r8) r9
    have hconst : 3 * 11 * 19 * 37 * 41 * 43 * 47 * 53 * 59 ≤
        2 * (2 * 10 * 18 * 36 * 40 * 42 * 46 * 52 * 58) := by norm_num
    have hlt_all : (∑ d ∈ n.divisors, d) * (2 * 10 * 18 * 36 * 40 * 42 * 46 * 52 * 58) <
        (2 * n) * (2 * 10 * 18 * 36 * 40 * 42 * 46 * 52 * 58) := by
      calc (∑ d ∈ n.divisors, d) * (2 * 10 * 18 * 36 * 40 * 42 * 46 * 52 * 58)
          = ((((((((sigmaPE 3 e3 * 2) * (sigmaPE 11 e11 * 10)) * (sigmaPE 19 e19 * 18)) *
              (sigmaPE q0 b0 * 36)) * (sigmaPE q1 b1 * 40)) * (sigmaPE q2 b2 * 42)) *
              (sigmaPE q3 b3 * 46)) * (sigmaPE q4 b4 * 52)) * (sigmaPE q5 b5 * 58) := by rw [hsig]; ring
        _ < ((((((((3 ^ e3 * 3) * (11 ^ e11 * 11)) * (19 ^ e19 * 19)) *
              (q0 ^ b0 * 37)) * (q1 ^ b1 * 41)) * (q2 ^ b2 * 43)) *
              (q3 ^ b3 * 47)) * (q4 ^ b4 * 53)) * (q5 ^ b5 * 59) := hm
        _ = n * (3 * 11 * 19 * 37 * 41 * 43 * 47 * 53 * 59) := by rw [hn_eq]; ring
        _ ≤ n * (2 * (2 * 10 * 18 * 36 * 40 * 42 * 46 * 52 * 58)) := Nat.mul_le_mul_left _ hconst
        _ = (2 * n) * (2 * 10 * 18 * 36 * 40 * 42 * 46 * 52 * 58) := by ring
    have := Nat.lt_of_mul_lt_mul_right hlt_all
    omega
