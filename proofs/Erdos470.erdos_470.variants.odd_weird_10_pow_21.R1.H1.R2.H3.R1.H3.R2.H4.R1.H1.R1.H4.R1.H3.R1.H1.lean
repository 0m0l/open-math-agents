import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H3.R1
-- Credit: @para1lel
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   (closes [(3, 2, true), (5, 1, true), (7, 1, true)] 105 5 (10 ^ 21)) →   ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →     3 ∣ n → n.primeFactors.card = 8 → 5 ∣ n → 2 ≤ n.factorization 3 → n.factorization 3 < 22 →     n.factorization 3 % 4 ≠ 3 → 7 ∣ n → n.Pseudoperfect

-- A larger initial valuation would put 945, 1575 or 2205 in the proper
-- divisors. Each is abundant. For the next prime p, deficiency of 315*p
-- forces 624*(p+1) < 630*p and hence p ≥ 105.
namespace OddCutoffOneHundredFive

-- Divisor-sum multiplicativity adapted from @adammcarter and @bdolan02.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H4.R1.H3.R2.H4.R1.H3.lean (via LTS Wiki)

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma deficiency_bound {m : ℕ} (h0 : 0 < m) (hd : m.Deficient) :
    ∑ d ∈ m.divisors, d < 2 * m := by
  rw [← Nat.insert_self_properDivisors h0.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  have h : ∑ d ∈ m.properDivisors, d < m := hd
  omega


-- Sorted product and strict ordering adapted from the following proofs.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H2.R1.H1.lean#L290-L293 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c09ffbc500fa8680d3ab452df2485ec9079f6324/reductions/Erdos470.erdos_470.parts.i.R3.H2.R1.lean#L247-L271 (via LTS Wiki)
private def Good (p e : ℕ) : Prop := p.Prime ∧ Odd p ∧ 0 < e

private lemma jump {u v : ℕ} (hu : Odd u) (hv : Odd v) (hlt : u < v) : u+2 ≤ v := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hv
  omega

set_option maxHeartbeats 2000000 in
private lemma decompose {n : ℕ} (ho : Odd n) (h3 : 3 ∣ n) (hc : n.primeFactors.card = 8)
    (h5 : 5 ∣ n) (h7 : 7 ∣ n) (h6 : 2 ≤ n.factorization 3) :
    ∃ e a b p q r s t i j k l h : ℕ,
      2 ≤ e ∧ 1 ≤ a ∧ 1 ≤ b ∧ Good p i ∧ Good q j ∧ Good r k ∧ Good s l ∧ Good t h ∧
      9 ≤ p ∧ p+2 ≤ q ∧ q+2 ≤ r ∧ r+2 ≤ s ∧ s+2 ≤ t ∧
      n = 3^e * 5^a * 7^b * (p^i*q^j*r^k*s^l*t^h) := by
  have hn : n ≠ 0 := by obtain ⟨u,hu⟩ := ho; omega
  let L := n.primeFactors.sort (· ≤ ·)
  have hlen : L.length = 8 := (Finset.length_sort _).trans hc
  have hord : L.Pairwise (· < ·) := by
    have hle : L.Pairwise (· ≤ ·) := Finset.pairwise_sort n.primeFactors (· ≤ ·)
    have hnd : L.Nodup := Finset.sort_nodup _ _
    exact (List.pairwise_and_iff.mpr ⟨hle,hnd⟩).imp fun {_ _} ⟨h₁,h₂⟩ => lt_of_le_of_ne h₁ h₂
  have hprod : (L.map fun x => x^n.factorization x).prod = n := by
    rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
    exact (Nat.prod_primeFactors_pow_factorization hn).symm
  have hmem (u : ℕ) (h : u ∈ L) : Good u (n.factorization u) := by
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp ((Finset.mem_sort _).mp h)
    exact ⟨hp,ho.of_dvd_nat hd,hp.factorization_pos_of_dvd hn hd⟩
  have h3m : 3 ∈ L := (Finset.mem_sort _).mpr (Nat.mem_primeFactors.mpr ⟨by decide,h3,hn⟩)
  have h5m : 5 ∈ L := (Finset.mem_sort _).mpr (Nat.mem_primeFactors.mpr ⟨by decide,h5,hn⟩)
  have h7m : 7 ∈ L := (Finset.mem_sort _).mpr (Nat.mem_primeFactors.mpr ⟨by decide,h7,hn⟩)
  rcases hL : L with _ | ⟨u,_ | ⟨v,_ | ⟨z,_ | ⟨p,_ | ⟨q,_ | ⟨r,_ | ⟨s,_ | ⟨t,_ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [hL] at hlen
  rw [hL] at hord hprod h3m h5m h7m hmem
  simp only [List.pairwise_cons, List.forall_mem_cons,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hord
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h3m h5m h7m
  have hu := hmem u (by simp)
  have hv := hmem v (by simp)
  have hu3 : u = 3 := by
    have := hu.1.two_le
    obtain ⟨w,hw⟩ := hu.2.1
    omega
  subst u
  have hv5 : v = 5 := by
    obtain ⟨w,hw⟩ := hv.2.1
    omega
  subst v
  have hz := hmem z (by simp)
  have hz7 : z = 7 := by
    obtain ⟨w,hw⟩ := hz.2.1
    omega
  subst z
  have hp := (hmem p (by simp))
  have hq := (hmem q (by simp))
  have hr := (hmem r (by simp))
  have hs := (hmem s (by simp))
  have ht := (hmem t (by simp))
  refine ⟨_,_,_,p,q,r,s,t,_,_,_,_,_,h6,hv.2.2,hz.2.2,hp,hq,hr,hs,ht,
    jump hz.2.1 hp.2.1 (by omega),jump hp.2.1 hq.2.1 (by omega),jump hq.2.1 hr.2.1 (by omega),
    jump hr.2.1 hs.2.1 (by omega),jump hs.2.1 ht.2.1 (by omega),?_⟩
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hprod
  exact hprod.symm.trans (by ring)

private lemma initial_bounds {n e a b p q r s t i j k l h : ℕ}
    (he : 2 ≤ e) (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : p.Prime) (hp0 : 9 ≤ p)
    (hpq : p+2 ≤ q) (hqr : q+2 ≤ r) (hrs : r+2 ≤ s) (hst : s+2 ≤ t)
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hl : 0 < l) (hh : 0 < h)
    (hn : n = 3^e * 5^a * 7^b * (p^i*q^j*r^k*s^l*t^h))
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient) :
    e = 2 ∧ a = 1 ∧ b = 1 ∧ 105 ≤ p := by
  let m := 3^e * 5^a * 7^b * p^i
  have hpos : 0 < m := by unfold m; positivity
  have hn' : n = m * (q^j*r^k*s^l*t^h) := hn.trans (by unfold m; ring)
  have hlt : m < n := by
    rw [hn']
    have hmore : 1 < q^j*r^k*s^l*t^h := by
      have hq : 1 < q^j := (show 1 < q by omega).trans_le (Nat.le_self_pow hj.ne' _)
      have hr : 1 ≤ r^k := (show 1 ≤ r by omega).trans (Nat.le_self_pow hk.ne' _)
      have hs : 1 ≤ s^l := (show 1 ≤ s by omega).trans (Nat.le_self_pow hl.ne' _)
      have ht : 1 ≤ t^h := (show 1 ≤ t by omega).trans (Nat.le_self_pow hh.ne' _)
      exact lt_of_lt_of_le hq ((Nat.le_mul_of_pos_right _ hr).trans
        ((Nat.le_mul_of_pos_right _ hs).trans (Nat.le_mul_of_pos_right _ ht)))
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hmore hpos
  have deficient {d : ℕ} (hd : d ∣ m) : (∑ u ∈ d.divisors, u) < 2 * d := by
    apply deficiency_bound (Nat.pos_of_dvd_of_pos hd hpos)
    exact hdef d (Nat.mem_properDivisors.mpr ⟨hd.trans (hn' ▸ dvd_mul_right _ _),
      (Nat.le_of_dvd hpos hd).trans_lt hlt⟩)
  have check (u v w : ℕ) (hu : u ≤ e) (hv : v ≤ a) (hw : w ≤ b) :
      (∑ d ∈ (3^u).divisors, d) * (∑ d ∈ (5^v).divisors, d) *
        (∑ d ∈ (7^w).divisors, d) < 2 * (3^u * 5^v * 7^w) := by
    have hmn : 3^u * 5^v * 7^w ∣ m := dvd_mul_of_dvd_left (Nat.mul_dvd_mul (Nat.mul_dvd_mul
      (Nat.pow_dvd_pow 3 hu) (Nat.pow_dvd_pow 5 hv)) (Nat.pow_dvd_pow 7 hw)) _
    have hbound := deficient hmn
    have h35 : Nat.Coprime (3^u) (5^v) := (by decide : Nat.Coprime 3 5).pow_left u |>.pow_right v
    have h357 : Nat.Coprime (3^u * 5^v) (7^w) :=
      (((by decide : Nat.Coprime 3 7).pow_left u).mul_left
         ((by decide : Nat.Coprime 5 7).pow_left v)).pow_right w
    rw [sum_divisors_mul_coprime h357, sum_divisors_mul_coprime h35] at hbound
    exact hbound
  have s3 (u : ℕ) := Nat.sum_divisors_prime_pow (by decide : Nat.Prime 3) (f := fun x => x) (k := u)
  have s5 (u : ℕ) := Nat.sum_divisors_prime_pow (by decide : Nat.Prime 5) (f := fun x => x) (k := u)
  have s7 (u : ℕ) := Nat.sum_divisors_prime_pow (by decide : Nat.Prime 7) (f := fun x => x) (k := u)
  refine ⟨?_,?_,?_,?_⟩
  · by_contra! h'
    have hbad := check 3 1 1 (by omega) ha hb
    rw [s3,s5,s7] at hbad
    norm_num [Finset.sum_range_succ] at hbad
  · by_contra! h'
    have hbad := check 2 2 1 he (by omega) hb
    rw [s3,s5,s7] at hbad
    norm_num [Finset.sum_range_succ] at hbad
  · by_contra! h'
    have hbad := check 2 1 2 he ha (by omega)
    rw [s3,s5,s7] at hbad
    norm_num [Finset.sum_range_succ] at hbad
  · have hdp : 3^2 * 5^1 * 7^1 * p^1 ∣ m := Nat.mul_dvd_mul (Nat.mul_dvd_mul (Nat.mul_dvd_mul
        (Nat.pow_dvd_pow 3 he) (Nat.pow_dvd_pow 5 ha)) (Nat.pow_dvd_pow 7 hb))
        (Nat.pow_dvd_pow p hi)
    have hbd := deficient hdp
    have hcp : Nat.Coprime (3^2 * 5^1 * 7^1) (p^1) := by
      apply Nat.Coprime.pow_right
      apply Nat.Coprime.mul_left
      · apply Nat.Coprime.mul_left <;> apply Nat.Coprime.pow_left <;>
          apply Nat.Coprime.symm <;> apply hp.coprime_iff_not_dvd.mpr <;>
          intro hdiv <;> have := Nat.le_of_dvd (by decide) hdiv <;> omega
      · apply Nat.Coprime.pow_left
        apply Nat.Coprime.symm
        exact hp.coprime_iff_not_dvd.mpr (fun h => (by omega : 7 < p).not_ge
          (Nat.le_of_dvd (by decide) h))
    rw [sum_divisors_mul_coprime hcp,
      sum_divisors_mul_coprime (by decide : Nat.Coprime (3^2 * 5^1) (7^1)),
      sum_divisors_mul_coprime (by decide : Nat.Coprime (3^2) (5^1)),
      s3,s5,s7,Nat.sum_divisors_prime_pow hp] at hbd
    norm_num [Finset.sum_range_succ] at hbd
    omega

end OddCutoffOneHundredFive

open OddCutoffOneHundredFive

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
  intro h105 n hnmax ho hab hdef h3 hcard h5 h6 _ _ h7
  by_contra hnot
  have hw : n.Weird := ⟨hab,hnot⟩
  obtain ⟨e,a,b,p,q,r,s,t,i,j,k,l,h,he,ha,hb,⟨hp,hpo,hi⟩,⟨hq,hqo,hj⟩,
    ⟨hr,hro,hk⟩,⟨hs,hso,hl⟩,⟨ht,hto,hh⟩,hp0,hpq,hqr,hrs,hst,hn⟩ := decompose ho h3 hcard h5 h7 h6
  obtain ⟨rfl,rfl,rfl,hp105⟩ := initial_bounds he ha hb hp hp0 hpq hqr hrs hst hi hj hk hl hh hn hdef
  let L : List (ℕ × ℕ) := [(3,2),(5,1),(7,1),(p,i),(q,j),(r,k),(s,l),(t,h)]
  have hgood : (∀ x ∈ L, x.1.Prime) ∧ L.Pairwise (fun x y => x.1 < y.1) := by
    constructor
    · intro x hx
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        first | exact (by decide : Nat.Prime 7) | exact hp | exact hq | exact hr | exact hs | exact ht | exact (by decide : Nat.Prime 5) | decide
    · simp [L]; omega
  let M : ℕ := (L.map fun (p,e) => p^e).prod
  have hprod : M = n := by
    rw [hn]
    simp only [M, L, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  have htail : p + 2 ≤ q ∧ 2 < q ∧ q.Prime ∧ Odd q ∧ 0 < j ∧
      q + 2 ≤ r ∧ 2 < r ∧ r.Prime ∧ Odd r ∧ 0 < k ∧
      r + 2 ≤ s ∧ 2 < s ∧ s.Prime ∧ Odd s ∧ 0 < l ∧
      s + 2 ≤ t ∧ 2 < t ∧ t.Prime ∧ Odd t ∧ 0 < h ∧ True :=
    ⟨hpq,by omega,hq,hqo,hj,hqr,by omega,hr,hro,hk,hrs,by omega,hs,hso,hl,hst,by omega,ht,hto,hh,trivial⟩
  have H := h105 [(3,2),(5,1),(7,1)] [(p,i),(q,j),(r,k),(s,l),(t,h)]
    ⟨.cons (by decide) (.cons (by decide) (.cons (by decide) .nil)),
      ⟨hp105,by exact (by omega : 2 < p),hp,hpo,hi,htail⟩, rfl⟩ hgood
  dsimp only at H
  change (M < 10^21 → M.Weird → (∀ d ∈ M.properDivisors, d.Deficient) → False) at H
  rw [hprod] at H
  exact H hnmax hw hdef

