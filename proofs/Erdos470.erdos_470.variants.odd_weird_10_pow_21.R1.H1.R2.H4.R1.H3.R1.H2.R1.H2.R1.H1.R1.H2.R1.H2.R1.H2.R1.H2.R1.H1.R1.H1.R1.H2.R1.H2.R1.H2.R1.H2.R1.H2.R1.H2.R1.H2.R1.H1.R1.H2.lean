import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1
-- Credit: @survexman
-- H2 := ∀ ys : List (ℕ × ℕ), ys.length = 6 → (∀ y ∈ ys, y.1.Prime ∧ 99 ≤ y.1 ∧ 0 < y.2) →     (∃ y ∈ ys, 2 ≤ y.2) → ys.Pairwise (fun x y => x.1 < y.1) →     2641665 * (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod < 10 ^ 21 →     ∑ d ∈ (2641665 * (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod).divisors, d ≠       2 * (2641665 * (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod) + 30

/-!
Square-factor case. With `P = ∏ qᵢ^aᵢ` and some `aⱼ ≥ 2`, `P ≥ 99·∏ qᵢ`, so the size bound
`2641665·P < 10²¹` forces the fourth smallest prime `q₄ ≤ 157`. For `q ≤ 157` and `a ≥ 1`,
`σ(q^a)/q^a ≥ (q+1)/q ≥ 158/157`, hence `157⁴·σ(P) ≥ 158⁴·P`, which contradicts the linear
equation `5160960·σ(P) = 2·2641665·P + 30` since `5160960·158⁴ > 5283330·157⁴`. No search.
-/

namespace E470H2

def sPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sPE p e + p ^ (e + 1)

lemma sPE_eq_sum (p e : ℕ) : sPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sPE]
  | succ e ih => rw [sPE, Finset.sum_range_succ, ih]

lemma sPE_ge (p e : ℕ) : p ^ e ≤ sPE p e := by
  cases e with
  | zero => simp [sPE]
  | succ e => simp only [sPE]; exact Nat.le_add_left _ _

lemma sPE_mul (p e : ℕ) (he : 0 < e) : (p + 1) * p ^ e ≤ p * sPE p e := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have h := sPE_ge p k
  simp only [sPE]
  have : p * p ^ k = p ^ (k + 1) := by rw [pow_succ']
  nlinarith

lemma sPE_ratio {p e : ℕ} (hp : 0 < p) (hp157 : p ≤ 157) (he : 0 < e) :
    158 * p ^ e ≤ 157 * sPE p e := by
  have h := sPE_mul p e he
  have a : p * p ^ e ≤ 157 * p ^ e := Nat.mul_le_mul_right _ hp157
  have h2 : p * (158 * p ^ e) ≤ p * (157 * sPE p e) := by nlinarith
  exact Nat.le_of_mul_le_mul_left h2 hp

lemma sum_div_mul {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

lemma coprime_list {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hl : ∀ x ∈ l, x.1.Prime ∧ p < x.1) :
    Nat.Coprime p (l.map fun x => x.1 ^ x.2).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd := hl hd (List.mem_cons_self ..)
    have hcop : Nat.Coprime p (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd.1).mpr (by omega)).pow_right hd.2
    exact hcop.mul_right (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

lemma sum_div_list : ∀ (l : List (ℕ × ℕ)), (∀ x ∈ l, x.1.Prime) →
    l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod.divisors, d =
      (l.map fun (x : ℕ × ℕ) => sPE x.1 x.2).prod
  | [], _, _ => by simp
  | x :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : x.1.Prime := hprimes x (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl : ∀ y ∈ tl, y.1.Prime := fun y hy => hprimes y (List.mem_cons_of_mem _ hy)
    have hcop : Nat.Coprime (x.1 ^ x.2) (tl.map fun y => y.1 ^ y.2).prod :=
      (coprime_list hp fun y hy => ⟨htl y hy, hpw'.1 y hy⟩).pow_left x.2
    rw [sum_div_mul hcop, Nat.sum_divisors_prime_pow hp, ← sPE_eq_sum,
      sum_div_list tl htl hpw'.2]

lemma pow_ge_self {p e : ℕ} (hp : 0 < p) (he : 0 < e) : p ≤ p ^ e := by
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ e := Nat.pow_le_pow_right hp he

lemma pow_ge_sq {p e : ℕ} (hp : 99 ≤ p) (he : 2 ≤ e) : 99 * p ≤ p ^ e := by
  calc 99 * p ≤ p * p := Nat.mul_le_mul_right _ hp
    _ = p ^ 2 := (sq p).symm
    _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he

theorem h2_proof : ∀ ys : List (ℕ × ℕ), ys.length = 6 →
    (∀ y ∈ ys, y.1.Prime ∧ 99 ≤ y.1 ∧ 0 < y.2) →
    (∃ y ∈ ys, 2 ≤ y.2) → ys.Pairwise (fun x y => x.1 < y.1) →
    2641665 * (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod < 10 ^ 21 →
    ∑ d ∈ (2641665 * (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod).divisors, d ≠
      2 * (2641665 * (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod) + 30 := by
  intro ys hlen hys hsq hpw hlt
  have hbase_pp : (([(3,1),(5,1),(13,1),(19,1),(23,1),(31,1)] : List (ℕ × ℕ)).map
      fun x => x.1 ^ x.2).prod = 2641665 := by decide
  have hbase_ps : (([(3,1),(5,1),(13,1),(19,1),(23,1),(31,1)] : List (ℕ × ℕ)).map
      fun x => sPE x.1 x.2).prod = 5160960 := by decide
  have hprimes : ∀ x ∈ ([(3,1),(5,1),(13,1),(19,1),(23,1),(31,1)] : List (ℕ × ℕ)) ++ ys,
      x.1.Prime := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    · exact (hys x hx).1
  have hpair : (([(3,1),(5,1),(13,1),(19,1),(23,1),(31,1)] : List (ℕ × ℕ)) ++ ys).Pairwise
      (fun x y => x.1 < y.1) := by
    refine List.pairwise_append.2 ⟨by decide, hpw, ?_⟩
    intro a ha b hb
    have hb99 := (hys b hb).2.1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  have key : ∑ d ∈ (2641665 * (ys.map fun (x : ℕ × ℕ) => x.1 ^ x.2).prod).divisors, d =
      5160960 * (ys.map fun x => sPE x.1 x.2).prod := by
    have := sum_div_list _ hprimes hpair
    rw [List.map_append, List.prod_append, hbase_pp, List.map_append, List.prod_append,
      hbase_ps] at this
    exact this
  rw [key]
  intro hcon
  match ys, hlen, hys, hsq, hpw, hlt, hcon with
  | [(p0, e0), (p1, e1), (p2, e2), (p3, e3), (p4, e4), (p5, e5)], _, hys, hsq, hpw, hlt, hcon =>
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hcon hlt
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hys
    obtain ⟨⟨_, h0, f0⟩, ⟨_, h1, f1⟩, ⟨_, h2, f2⟩, ⟨_, h3, f3⟩, ⟨_, h4, f4⟩, ⟨_, h5, f5⟩⟩ := hys
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff,
      implies_true] at hpw
    obtain ⟨⟨l01, l02, l03, l04, l05⟩, ⟨l12, l13, l14, l15⟩, ⟨l23, l24, l25⟩, ⟨l34, l35⟩, l45⟩ :=
      hpw
    have g0 := pow_ge_self (p := p0) (by omega) f0
    have g1 := pow_ge_self (p := p1) (by omega) f1
    have g2 := pow_ge_self (p := p2) (by omega) f2
    have g3 := pow_ge_self (p := p3) (by omega) f3
    have g4 := pow_ge_self (p := p4) (by omega) f4
    have g5 := pow_ge_self (p := p5) (by omega) f5
    -- some square factor
    have hM : 99 * (p0 * (p1 * (p2 * (p3 * (p4 * p5))))) ≤
        p0 ^ e0 * (p1 ^ e1 * (p2 ^ e2 * (p3 ^ e3 * (p4 ^ e4 * p5 ^ e5)))) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left] at hsq
      rcases hsq with s | s | s | s | s | s
      · have := pow_ge_sq h0 s
        calc 99 * (p0 * (p1 * (p2 * (p3 * (p4 * p5))))) =
              (99 * p0) * (p1 * (p2 * (p3 * (p4 * p5)))) := by ring
          _ ≤ _ := by gcongr
      · have := pow_ge_sq h1 s
        calc 99 * (p0 * (p1 * (p2 * (p3 * (p4 * p5))))) =
              p0 * ((99 * p1) * (p2 * (p3 * (p4 * p5)))) := by ring
          _ ≤ _ := by gcongr
      · have := pow_ge_sq h2 s
        calc 99 * (p0 * (p1 * (p2 * (p3 * (p4 * p5))))) =
              p0 * (p1 * ((99 * p2) * (p3 * (p4 * p5)))) := by ring
          _ ≤ _ := by gcongr
      · have := pow_ge_sq h3 s
        calc 99 * (p0 * (p1 * (p2 * (p3 * (p4 * p5))))) =
              p0 * (p1 * (p2 * ((99 * p3) * (p4 * p5)))) := by ring
          _ ≤ _ := by gcongr
      · have := pow_ge_sq h4 s
        calc 99 * (p0 * (p1 * (p2 * (p3 * (p4 * p5))))) =
              p0 * (p1 * (p2 * (p3 * ((99 * p4) * p5)))) := by ring
          _ ≤ _ := by gcongr
      · have := pow_ge_sq h5 s
        calc 99 * (p0 * (p1 * (p2 * (p3 * (p4 * p5))))) =
              p0 * (p1 * (p2 * (p3 * (p4 * (99 * p5))))) := by ring
          _ ≤ _ := by gcongr
    -- the fourth prime is at most 157
    have hp3 : p3 ≤ 157 := by
      by_contra hc
      push Not at hc
      have hlow : 99 * 99 * 99 * 158 * 158 * 158 ≤ p0 * (p1 * (p2 * (p3 * (p4 * p5)))) := by
        calc 99 * 99 * 99 * 158 * 158 * 158 = 99 * (99 * (99 * (158 * (158 * 158)))) := by
              ring
          _ ≤ _ := by gcongr <;> omega
      have hY := (Nat.mul_le_mul_left 99 hlow).trans hM
      exact absurd ((Nat.mul_le_mul_left 2641665 hY).trans_lt hlt) (by norm_num)
    have r0 := sPE_ratio (p := p0) (lt_of_lt_of_le (by norm_num) h0) (l03.le.trans hp3) f0
    have r1 := sPE_ratio (p := p1) (lt_of_lt_of_le (by norm_num) h1) (l13.le.trans hp3) f1
    have r2 := sPE_ratio (p := p2) (lt_of_lt_of_le (by norm_num) h2) (l23.le.trans hp3) f2
    have r3 := sPE_ratio (p := p3) (lt_of_lt_of_le (by norm_num) h3) (hp3) f3
    have r4 := sPE_ge p4 e4
    have r5 := sPE_ge p5 e5
    have hR : 158 ^ 4 * (p0 ^ e0 * (p1 ^ e1 * (p2 ^ e2 * (p3 ^ e3 * (p4 ^ e4 * p5 ^ e5))))) ≤
        157 ^ 4 * (sPE p0 e0 * (sPE p1 e1 * (sPE p2 e2 * (sPE p3 e3 *
          (sPE p4 e4 * sPE p5 e5))))) := by
      calc 158 ^ 4 * (p0 ^ e0 * (p1 ^ e1 * (p2 ^ e2 * (p3 ^ e3 * (p4 ^ e4 * p5 ^ e5)))))
          = (158 * p0 ^ e0) * ((158 * p1 ^ e1) * ((158 * p2 ^ e2) * ((158 * p3 ^ e3) *
              (p4 ^ e4 * p5 ^ e5)))) := by ring
        _ ≤ (157 * sPE p0 e0) * ((157 * sPE p1 e1) * ((157 * sPE p2 e2) * ((157 * sPE p3 e3) *
              (sPE p4 e4 * sPE p5 e5)))) := by gcongr
        _ = _ := by ring
    have hY : 0 < p0 ^ e0 * (p1 ^ e1 * (p2 ^ e2 * (p3 ^ e3 * (p4 ^ e4 * p5 ^ e5)))) :=
      Nat.mul_pos (pow_pos (lt_of_lt_of_le (by norm_num) h0) _) (Nat.mul_pos (pow_pos (lt_of_lt_of_le (by norm_num) h1) _) (Nat.mul_pos (pow_pos (lt_of_lt_of_le (by norm_num) h2) _)
        (Nat.mul_pos (pow_pos (lt_of_lt_of_le (by norm_num) h3) _) (Nat.mul_pos (pow_pos (lt_of_lt_of_le (by norm_num) h4) _) (pow_pos (lt_of_lt_of_le (by norm_num) h5) _)))))
    rw [show (158:ℕ) ^ 4 = 623201296 by norm_num, show (157:ℕ) ^ 4 = 607573201 by norm_num] at hR
    clear * - hR hcon hY
    generalize p0 ^ e0 * (p1 ^ e1 * (p2 ^ e2 * (p3 ^ e3 * (p4 ^ e4 * p5 ^ e5)))) = Y at *
    generalize sPE p0 e0 * (sPE p1 e1 * (sPE p2 e2 * (sPE p3 e3 *
          (sPE p4 e4 * sPE p5 e5)))) = X at *
    linarith

end E470H2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := E470H2.h2_proof
