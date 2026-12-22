import OMAStatements.S_arxiv_2007_08565

/-!
The complement polynomial multiplies under series composition. Its positive coefficients
form an interval, so adjacent log-concavity gives the nonnegative order-two Toeplitz minors
needed for convolution. Subdividing an edge only contributes powers of X+2. For a series
of cycle blocks and bridges the polynomial is a product of powers of X+1 and X+2.
These results leave two parallel operations in reduced presentations.
-/

open OMA.S_arxiv_2007_08565
namespace OMA.R_arxiv_2007_08565_R1

open Polynomial

theorem series_product (a b : Network) :
    complementPolynomial (.series a b) = complementPolynomial a * complementPolynomial b := by
  simp only [complementPolynomial,ratioCounts,finiteRatioCount,seriesCounts]
  ring

/-- A nonempty series path, indexed by its number of edges minus one. -/
private def path : ℕ → Network
  | 0 => .edge
  | n+1 => .series (path n) .edge

private theorem path_ratios (n : ℕ) :
    ratioCounts (path n) =
      ⟨(X+2)^n,0,(X+2)^n⟩ := by
  induction n with
  | zero => simp [path,ratioCounts]
  | succ n ih =>
    simp only [path,ratioCounts,ih,seriesCounts,finiteRatioCount,pow_succ]
    congr 1 <;> ring

theorem cycle_polynomial (m n : ℕ) :
    complementPolynomial (.parallel (path m) (path n)) =
      (X+2)^(m+n+1)*(X+1) := by
  simp only [complementPolynomial,ratioCounts,path_ratios,seriesCounts,reverseRatio,finiteRatioCount,
    pow_succ,pow_add]
  ring

private def RatioOrdered (p : ℕ[X]) := ∀ i j : ℕ, i ≤ j →
  p.coeff i * p.coeff (j+1) ≤ p.coeff (i+1) * p.coeff j

private theorem ordered_one : RatioOrdered 1 := by
  intro i j _
  simp [coeff_one]

private theorem ordered_linear {p : ℕ[X]} (hp : RatioOrdered p) (a : ℕ) :
    RatioOrdered (p*(X+C a)) := by
  let c := p.coeff
  have cz : (p*(X+C a)).coeff 0 = c 0*a := by simp [c,mul_add]
  have cs (n : ℕ) : (p*(X+C a)).coeff (n+1) = c n+c (n+1)*a := by
    simp [c,mul_add,coeff_mul_X]
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hij
  · exact le_of_eq (Nat.mul_comm ..)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
  cases i with
  | zero =>
    simp only [cz,cs]
    have h := Nat.mul_le_mul_right (a^2) (hp 0 (j+1) (by omega))
    change (c 0*c (j+1+1))*a^2 ≤ (c (0+1)*c (j+1))*a^2 at h
    nlinarith only [h,Nat.zero_le (c 0*c j),Nat.zero_le (c 1*c j*a)]
  | succ i =>
    simp only [cs]
    have h₁ := hp i j (by omega)
    have h₂ := Nat.mul_le_mul_right (a^2) (hp (i+1) (j+1) (by omega))
    have h₃ := Nat.mul_le_mul_right a ((hp i (j+1) (by omega)).trans (hp (i+1) j (by omega)))
    change c i*c (j+1) ≤ c (i+1)*c j at h₁
    change (c (i+1)*c (j+1+1))*a^2 ≤ (c (i+1+1)*c (j+1))*a^2 at h₂
    change c i*c (j+1+1)*a ≤ c (i+1+1)*c j*a at h₃
    nlinarith only [h₁,h₂,h₃]

theorem factored_logconcave (m n : ℕ) :
    RatioOrdered (((X+2)^m*(X+1)^n) : ℕ[X]) := by
  have two (j : ℕ) : RatioOrdered ((X+2)^j) := by
    induction j with
    | zero => simpa using ordered_one
    | succ j ih => simpa [pow_succ] using ordered_linear ih 2
  induction n with
  | zero => simpa using two m
  | succ n ih => simpa [pow_succ, ←mul_assoc] using ordered_linear ih 1

/-- Series compositions of edges and cycles, allowing arbitrarily long paths on both sides of a cycle. -/
private inductive Cactus : Network → Prop
  | edge : Cactus .edge
  | cycle (m n) : Cactus (.parallel (path m) (path n))
  | series {a b} : Cactus a → Cactus b → Cactus (.series a b)

theorem cactus_polynomial {G : Network} (h : Cactus G) :
    ∃ m n : ℕ, complementPolynomial G = (X+2)^m*(X+1)^n := by
  induction h with
  | edge => exact ⟨1,0,by simp [complementPolynomial,ratioCounts,finiteRatioCount]; ring⟩
  | cycle m n => exact ⟨m+n+1,1,by simpa using cycle_polynomial m n⟩
  | series ha hb ih₁ ih₂ =>
    obtain ⟨m,n,hm⟩ := ih₁
    obtain ⟨r,s,hr⟩ := ih₂
    exact ⟨m+r,n+s,by rw [series_product,hm,hr,pow_add,pow_add]; ring⟩

theorem cactus_logconcave {G : Network} (h : Cactus G) (i : ℕ) (hi : 0 < i) :
    (complementPolynomial G).coeff (i-1) * (complementPolynomial G).coeff (i+1) ≤
      (complementPolynomial G).coeff i ^ 2 := by
  obtain ⟨m,n,hm⟩ := cactus_polynomial h
  rw [hm]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  simpa [pow_two] using factored_logconcave m n k (k+1) (by omega)

/-- Lower coefficients outside the support are interpreted as zero. -/
private def entry (p : ℕ[X]) (i j : ℕ) : ℕ := if i ≤ j then p.coeff (j-i) else 0

private def PositiveMinors (p : ℕ[X]) := ∀ i j k l : ℕ, i ≤ j → k ≤ l →
  entry p i l * entry p j k ≤ entry p i k * entry p j l

private theorem mix (a b c d : ℕ) (hab : b ≤ a) (hcd : d ≤ c) :
    a*d+b*c ≤ a*c+b*d := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hcd
  nlinarith only [Nat.zero_le (r*s)]

private theorem sum_minor (a b c d : ℕ → ℕ) (n : ℕ)
    (hab : ∀ i j, i ≤ j → a j*b i ≤ a i*b j)
    (hcd : ∀ i j, i ≤ j → c j*d i ≤ c i*d j) :
    (∑ i ∈ Finset.range n, a i*d i)*(∑ i ∈ Finset.range n, b i*c i) ≤
    (∑ i ∈ Finset.range n, a i*c i)*(∑ i ∈ Finset.range n, b i*d i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have mixed := Finset.sum_le_sum (s := Finset.range n) (fun i hi =>
      mix _ _ _ _ (hab i n (Finset.mem_range.mp hi).le) (hcd i n (Finset.mem_range.mp hi).le))
    have cross :
        (∑ i ∈ Finset.range n, a i*d i)*(b n*c n) + (∑ i ∈ Finset.range n, b i*c i)*(a n*d n) ≤
        (∑ i ∈ Finset.range n, a i*c i)*(b n*d n) + (∑ i ∈ Finset.range n, b i*d i)*(a n*c n) := by
      simp only [Finset.sum_mul, ←Finset.sum_add_distrib]
      convert! mixed using 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring
    simp only [Finset.sum_range_succ]
    nlinarith only [ih,cross]

private theorem entry_zero_mul (p q : ℕ[X]) (c N : ℕ) (hc : c ≤ N) :
    entry (p*q) 0 c = ∑ t ∈ Finset.range (N+1), entry p 0 t * entry q t c := by
  have h : ∑ t ∈ Finset.range (N+1), entry p 0 t * entry q t c =
      ∑ t ∈ Finset.range (c+1), entry p 0 t * entry q t c := by
    symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro t _ ht
    have htc : ¬t ≤ c := by simpa [Finset.mem_range] using ht
    simp [entry,htc]
  rw [h]
  simp only [entry, Nat.zero_le, if_true, Nat.sub_zero, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro t ht
  simp [show t ≤ c by exact Nat.le_of_lt_succ (Finset.mem_range.mp ht)]

private theorem entry_mul (p q : ℕ[X]) (N r c : ℕ) (hc : c ≤ N) :
    entry (p*q) r c = ∑ t ∈ Finset.range (N+1), entry p r t * entry q t c := by
  induction N generalizing r c with
  | zero =>
    have := Nat.eq_zero_of_le_zero hc; subst c
    cases r <;> simp [entry]
  | succ N ih =>
    cases r with
    | zero => exact entry_zero_mul p q c _ hc
    | succ r =>
      have shift (s : ℕ[X]) (i j : ℕ) : entry s (i+1) (j+1) = entry s i j := by simp [entry]
      cases c with
      | zero =>
        rw [Finset.sum_range_succ']
        simp [entry]
      | succ c =>
        rw [shift,Finset.sum_range_succ']
        simp only [shift,show entry p (r+1) 0 = 0 by simp [entry],zero_mul,add_zero]
        exact ih r c (by omega)

private theorem product_minors {p q : ℕ[X]} (hp : PositiveMinors p) (hq : PositiveMinors q) :
    PositiveMinors (p*q) := by
  intro i j k l hij hkl
  rw [entry_mul p q l i l le_rfl,entry_mul p q l j k hkl,
    entry_mul p q l i k hkl,entry_mul p q l j l le_rfl]
  exact sum_minor (entry p i) (entry p j) (fun t => entry q t k) (fun t => entry q t l) _
    (fun a b hab => hp i j a b hij hab) (fun a b hab => by
      simpa only [Nat.mul_comm] using hq a b k l hab hkl)

private theorem offset_inequality {p : ℕ[X]} (hp : RatioOrdered p) (r a b : ℕ) (hab : a+r ≤ b) :
    p.coeff a*p.coeff (b+r) ≤ p.coeff (a+r)*p.coeff b := by
  induction r generalizing a b with
  | zero => simp
  | succ r ih =>
    have step := hp a (b+r) (by omega)
    exact step.trans (by simpa only [show a+1+r = a+(r+1) by omega] using ih (a+1) b (by omega))

private theorem all_minors {p : ℕ[X]} (hp : RatioOrdered p) : PositiveMinors p := by
  intro i j k l hij hkl
  by_cases hjk : j ≤ k
  · simp only [entry,if_pos (hij.trans (hjk.trans hkl)),if_pos hjk,if_pos (hij.trans hjk),
      if_pos (hjk.trans hkl)]
    rcases le_total (j-i) (l-k) with h | h
    · have v := offset_inequality hp (j-i) (k-j) (l-j) (by omega)
      simpa only [show l-j+(j-i) = l-i by omega,show k-j+(j-i) = k-i by omega,
        Nat.mul_comm (p.coeff (k-j))] using v
    · have v := offset_inequality hp (l-k) (k-j) (k-i) (by omega)
      simpa only [show k-i+(l-k) = l-i by omega, show k-j+(l-k) = l-j by omega,
        Nat.mul_comm (p.coeff (k-j)),Nat.mul_comm (p.coeff (l-j))] using v
  · simp [entry,hjk]

private theorem ordered_of_minors {p : ℕ[X]} (h : PositiveMinors p) : RatioOrdered p := by
  intro i j hij
  have v := h 0 1 (i+1) (j+1) (by omega) (by omega)
  simpa [entry,Nat.mul_comm] using v

theorem series_ordered {a b : Network} (ha : RatioOrdered (complementPolynomial a))
    (hb : RatioOrdered (complementPolynomial b)) : RatioOrdered (complementPolynomial (.series a b)) := by
  rw [series_product]
  exact ordered_of_minors (product_minors (all_minors ha) (all_minors hb))

private def Solid (n : ℕ) (p : ℕ[X]) : Prop :=
  ∃ l ≤ n, ∀ i, 0 < p.coeff i ↔ l ≤ i ∧ i ≤ n
private def OptionalSolid (n : ℕ) (p : ℕ[X]) := p = 0 ∨ Solid n p

private theorem solid_mul {m n : ℕ} {p q : ℕ[X]} (hp : Solid m p) (hq : Solid n q) :
    Solid (m+n) (p*q) := by
  obtain ⟨a,ha,A⟩ := hp
  obtain ⟨b,hb,B⟩ := hq
  refine ⟨a+b,by omega,fun i => ?_⟩
  rw [coeff_mul,Finset.sum_pos_iff]
  constructor
  · rintro ⟨⟨j,k⟩, hjk, h⟩
    have hj : 0 < p.coeff j := Nat.pos_of_ne_zero fun e => by simp [e] at h
    have hk : 0 < q.coeff k := Nat.pos_of_ne_zero fun e => by simp [e] at h
    have := (A j).mp hj
    have := (B k).mp hk
    have : j+k = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hjk
    omega
  · rintro ⟨hi,hi'⟩
    let j := max a (i-n)
    have hj : a ≤ j ∧ j ≤ m := by dsimp [j]; omega
    have hk : b ≤ i-j ∧ i-j ≤ n := by dsimp [j]; omega
    refine ⟨(j,i-j),?_,Nat.mul_pos ((A j).mpr hj) ((B _).mpr hk)⟩
    apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
    change j+(i-j) = i
    dsimp [j]; omega

private theorem solid_add {m n : ℕ} {p q : ℕ[X]} (hp : Solid m p) (hq : Solid n q)
    (h : m ≤ n) (h' : n ≤ m+1) : Solid n (p+q) := by
  obtain ⟨a,ha,A⟩ := hp
  obtain ⟨b,hb,B⟩ := hq
  refine ⟨min a b,by omega,fun i => ?_⟩
  rw [coeff_add, Nat.add_pos_iff_pos_or_pos,A,B]
  omega

private theorem opt_mul {m n : ℕ} {p q : ℕ[X]} (hp : OptionalSolid m p) (hq : OptionalSolid n q) :
    OptionalSolid (m+n) (p*q) := by
  rcases hp with rfl | h
  · exact Or.inl (zero_mul _)
  rcases hq with rfl | h'
  · exact Or.inl (mul_zero _)
  exact Or.inr (solid_mul h h')

private theorem opt_add {n : ℕ} {p q : ℕ[X]} (hp : OptionalSolid n p) (hq : OptionalSolid n q) :
    OptionalSolid n (p+q) := by
  rcases hp with rfl | h
  · simpa using hq
  rcases hq with rfl | h'
  · rw [add_zero]; exact Or.inr h
  exact Or.inr (solid_add h h' le_rfl (by omega))

private theorem lower_add {n : ℕ} {p q : ℕ[X]} (hp : OptionalSolid n p) (hq : Solid (n+1) q) :
    Solid (n+1) (p+q) := by
  rcases hp with rfl | h
  · simpa using hq
  exact solid_add h hq (by omega) le_rfl

private theorem one_interval : Solid 0 1 := by
  refine ⟨0,le_rfl,fun i => ?_⟩
  cases i <;> simp [coeff_one]
private theorem var_interval : Solid 1 X := by
  refine ⟨1,le_rfl,fun i => ?_⟩
  simp [coeff_X]
  split <;> omega
private theorem plus_interval : Solid 1 (X+1) := by
  rw [add_comm]
  exact solid_add one_interval var_interval (by decide) le_rfl

private def Good (n : ℕ) (a : RatioCounts) :=
  OptionalSolid n a.zeroRatio ∧ OptionalSolid n a.pole ∧ Solid n a.nonzeroRatio

private theorem good_reverse {n : ℕ} {a : RatioCounts} (h : Good n a) : Good n (reverseRatio a) :=
  ⟨h.2.1,h.1,h.2.2⟩

private theorem good_finite {n : ℕ} {a : RatioCounts} (h : Good n a) :
    Solid (n+1) (finiteRatioCount a) := by
  apply lower_add h.1
  simpa only [Nat.add_comm 1] using solid_mul plus_interval h.2.2

private theorem good_series {m n : ℕ} {a b : RatioCounts} (ha : Good m a) (hb : Good n b) :
    Good (m+n+1) (seriesCounts a b) := by
  have prod := solid_mul ha.2.2 hb.2.2
  constructor
  · apply Or.inr
    apply lower_add (opt_mul ha.1 hb.1)
    simpa only [mul_assoc,Nat.add_comm 1] using solid_mul plus_interval prod
  constructor
  · apply opt_add
    · simpa only [Nat.add_assoc] using opt_mul ha.2.1 (Or.inr (good_finite hb))
    · simpa only [Nat.add_right_comm m 1 n] using opt_mul (Or.inr (good_finite ha)) hb.2.1
  · apply lower_add (opt_add (opt_mul ha.1 (Or.inr hb.2.2)) (opt_mul (Or.inr ha.2.2) hb.1))
    simpa only [mul_assoc,Nat.add_comm 1] using solid_mul var_interval prod

private theorem all_good (G : Network) : ∃ n, Good n (ratioCounts G) := by
  induction G with
  | edge => exact ⟨0,Or.inr one_interval,Or.inl rfl,one_interval⟩
  | series a b ha hb =>
    obtain ⟨m,A⟩ := ha
    obtain ⟨n,B⟩ := hb
    exact ⟨_,good_series A B⟩
  | parallel a b ha hb =>
    obtain ⟨m,A⟩ := ha
    obtain ⟨n,B⟩ := hb
    exact ⟨_,good_reverse (good_series (good_reverse A) (good_reverse B))⟩

private def Adjacent (p : ℕ[X]) :=
  ∀ i : ℕ, 0 < i → i < p.natDegree → p.coeff (i-1)*p.coeff (i+1) ≤ p.coeff i ^ 2

private theorem adjacent_of_ordered {p : ℕ[X]} (h : RatioOrdered p) : Adjacent p := by
  intro i hi _
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi)
  simpa [pow_two] using h i (i+1) (by omega)

private theorem ordered_of_adjacent {n : ℕ} {p : ℕ[X]} (hs : Solid n p) (h : Adjacent p) :
    RatioOrdered p := by
  obtain ⟨l,_,hl⟩ := hs
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => exact le_of_eq (Nat.mul_comm ..)
  | succ j hij ih =>
    by_cases h0 : p.coeff i = 0
    · simp [h0]
    by_cases hN : p.coeff (j+1+1) = 0
    · simp [hN]
    have lo := (hl i).mp (Nat.pos_of_ne_zero h0)
    have hi := (hl _).mp (Nat.pos_of_ne_zero hN)
    have hj := (hl j).mpr ⟨by omega,by omega⟩
    have deg := le_natDegree_of_ne_zero hN
    have mid := h (j+1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel, pow_two] at mid
    apply (mul_le_mul_iff_left₀ hj).mp
    have m := Nat.mul_le_mul_left (p.coeff i) mid
    have k := Nat.mul_le_mul_right (p.coeff (j+1)) ih
    nlinarith only [m,k]

private theorem network_ordered {G : Network} (h : Adjacent (complementPolynomial G)) :
    RatioOrdered (complementPolynomial G) := by
  obtain ⟨n,hn⟩ := all_good G
  exact ordered_of_adjacent (good_finite hn) h

private noncomputable def scaleCounts (w : ℕ[X]) (a : RatioCounts) : RatioCounts :=
  ⟨w*a.zeroRatio,w*a.pole,w*a.nonzeroRatio⟩

private theorem finite_scaled (s : ℕ[X]) (a : RatioCounts) :
    finiteRatioCount (scaleCounts s a) = s * finiteRatioCount a := by
  simp [finiteRatioCount,scaleCounts]; ring

private theorem series_scaled (s t : ℕ[X]) (a b : RatioCounts) :
    seriesCounts (scaleCounts s a) (scaleCounts t b) = scaleCounts (s*t) (seriesCounts a b) := by
  simp only [seriesCounts,finiteRatioCount,scaleCounts]
  congr 1 <;> ring

/-- A reduced presentation has no pair of single edges joined in series anywhere in its tree. -/
private inductive Reduced : Network → Prop
  | edge : Reduced .edge
  | series {a b} : Reduced a → Reduced b → (a ≠ .edge ∨ b ≠ .edge) → Reduced (.series a b)
  | parallel {a b} : Reduced a → Reduced b → Reduced (.parallel a b)

private theorem compress (g : Network) : ∃ g' k, Reduced g' ∧
    ratioCounts g = scaleCounts ((X+2)^k) (ratioCounts g') := by
  induction g with
  | edge => exact ⟨.edge,0,Reduced.edge,by simp [scaleCounts,ratioCounts]⟩
  | series a b ha hb =>
    obtain ⟨u,m,hu,A⟩ := ha
    obtain ⟨v,n,hv,B⟩ := hb
    by_cases huv : u = .edge ∧ v = .edge
    · obtain ⟨rfl,rfl⟩ := huv
      refine ⟨.edge,m+n+1,Reduced.edge,?_⟩
      simp only [ratioCounts,A,B,series_scaled,pow_succ,pow_add,seriesCounts,finiteRatioCount,scaleCounts]
      congr 1 <;> ring
    · exact ⟨.series u v,m+n,Reduced.series hu hv (by tauto),
        by simp only [ratioCounts,A,B,series_scaled,pow_add]⟩
  | parallel a b ha hb =>
    obtain ⟨u,m,hu,A⟩ := ha
    obtain ⟨v,n,hv,B⟩ := hb
    refine ⟨.parallel u v,m+n,Reduced.parallel hu hv,?_⟩
    have rev (s : ℕ[X]) (a : RatioCounts) :
        reverseRatio (scaleCounts s a) = scaleCounts s (reverseRatio a) := rfl
    simp only [ratioCounts,A,B,rev,series_scaled,pow_add]

private theorem restore_order {a b : Network} {k : ℕ}
    (heq : ratioCounts a = scaleCounts ((X+2)^k) (ratioCounts b))
    (hb : RatioOrdered (complementPolynomial b)) : RatioOrdered (complementPolynomial a) := by
  have aux (n : ℕ) : RatioOrdered (((X+2)^n)*complementPolynomial b) := by
    induction n with
    | zero => simpa using hb
    | succ n ih =>
      have step := ordered_linear ih 2
      change RatioOrdered (((X+2)^n * complementPolynomial b) * (X+2)) at step
      rw [pow_succ,mul_right_comm]
      exact step
  change RatioOrdered (finiteRatioCount (ratioCounts a))
  rw [heq,finite_scaled]
  exact aux k

/-- The parallel polynomial written in terms of the two child networks alone. -/
private noncomputable def parallelWeight (a b : RatioCounts) : ℕ[X] :=
  a.pole * finiteRatioCount b + finiteRatioCount a * b.pole +
  (X+1) * (a.zeroRatio*b.nonzeroRatio + a.nonzeroRatio*b.zeroRatio + X*a.nonzeroRatio*b.nonzeroRatio)

theorem parallel_weight (a b : Network) :
    complementPolynomial (.parallel a b) = parallelWeight (ratioCounts a) (ratioCounts b) := by
  simp only [complementPolynomial,ratioCounts,reverseRatio,seriesCounts,finiteRatioCount,parallelWeight]
  ring

private theorem edge_left (b : Network) :
    complementPolynomial (.parallel .edge b) =
      (X+1)*complementPolynomial b + (X+2)*(ratioCounts b).pole := by
  rw [parallel_weight]
  simp only [ratioCounts,parallelWeight,complementPolynomial,finiteRatioCount]
  ring

private theorem edge_right (a : Network) :
    complementPolynomial (.parallel a .edge) =
      (X+1)*complementPolynomial a + (X+2)*(ratioCounts a).pole := by
  rw [parallel_weight]
  simp only [ratioCounts,parallelWeight,complementPolynomial,finiteRatioCount]
  ring

private def core : Network → Prop := Network.rec (motive := fun _ => Prop) True
    (fun a b A B => A ∧ B ∧ (a ≠ .edge ∨ b ≠ .edge)) (fun _ _ A B => A ∧ B)
private theorem core_of_reduced {g : Network} (h : Reduced g) : core g := by
  induction h with
  | edge => trivial
  | series _ _ h A B => exact ⟨A,B,h⟩
  | parallel _ _ A B => exact ⟨A,B⟩

/-- The coefficient inequality for the factors contributed by bridges and cycles. -/
def H1 : Prop := ∀ m n : ℕ, let p : ℕ[X] := (X+2)^m*(X+1)^n
  ∀ i : ℕ, 0 < i → i < p.natDegree → p.coeff (i-1)*p.coeff (i+1) ≤ p.coeff i ^ 2

/-- A single edge added in parallel to a composite network with no two-edge subdivisions. -/
def H2 : Prop :=
  let core : Network → Prop := Network.rec (motive := fun _ => Prop) True
    (fun a b A B => A ∧ B ∧ (a ≠ .edge ∨ b ≠ .edge)) (fun _ _ A B => A ∧ B)
  let lc : ℕ[X] → Prop := fun p => ∀ i : ℕ, 0 < i → i < p.natDegree →
    p.coeff (i-1)*p.coeff (i+1) ≤ p.coeff i ^ 2
  ∀ b : Network, core b → b ≠ .edge → lc (complementPolynomial b) →
    lc ((X+1)*complementPolynomial b + (X+2)*(ratioCounts b).pole)

/-- The explicit parallel polynomial when both branches are composite and have no two-edge subdivisions. -/
def H3 : Prop :=
  let core : Network → Prop := Network.rec (motive := fun _ => Prop) True
    (fun a b A B => A ∧ B ∧ (a ≠ .edge ∨ b ≠ .edge)) (fun _ _ A B => A ∧ B)
  let lc : ℕ[X] → Prop := fun p => ∀ i : ℕ, 0 < i → i < p.natDegree →
    p.coeff (i-1)*p.coeff (i+1) ≤ p.coeff i ^ 2
  ∀ a b : Network, core a → core b → a ≠ .edge → b ≠ .edge →
    lc (complementPolynomial a) → lc (complementPolynomial b) →
    let u := ratioCounts a
    let v := ratioCounts b
    lc (u.pole * finiteRatioCount v + finiteRatioCount u * v.pole +
      (X+1) * (u.zeroRatio*v.nonzeroRatio + u.nonzeroRatio*v.zeroRatio + X*u.nonzeroRatio*v.nonzeroRatio))

theorem factored_case : H1 := fun m n => adjacent_of_ordered (factored_logconcave m n)

private theorem cactus_case (h : H1) {G : Network} (hg : Cactus G) : Adjacent (complementPolynomial G) := by
  obtain ⟨m,n,eqn⟩ := cactus_polynomial hg
  rw [eqn]
  exact h m n

private theorem reduced_case (h₁ : H1) (h₂ : H2) (h₃ : H3)
    (g : Network) (hr : Reduced g) : RatioOrdered (complementPolynomial g) := by
  induction hr with
  | edge => exact network_ordered (cactus_case h₁ Cactus.edge)
  | series _ _ _ A B => exact series_ordered A B
  | @parallel a b ha hb A B =>
    apply network_ordered
    by_cases hc : Cactus (.parallel a b)
    · exact cactus_case h₁ hc
    by_cases hax : a = .edge
    · subst a
      have hb' : b ≠ .edge := by
        rintro rfl
        exact hc (Cactus.cycle 0 0)
      rw [edge_left]
      exact h₂ b (core_of_reduced hb) hb' (adjacent_of_ordered B)
    by_cases hbx : b = .edge
    · subst b
      rw [edge_right]
      exact h₂ a (core_of_reduced ha) hax (adjacent_of_ordered A)
    rw [parallel_weight]
    exact h₃ a b (core_of_reduced ha) (core_of_reduced hb) hax hbx (adjacent_of_ordered A) (adjacent_of_ordered B)

theorem reduced_main (h₁ : H1) (h₂ : H2) (h₃ : H3) (g : Network) :
    Adjacent (complementPolynomial g) := by
  obtain ⟨u,k,hu,hscale⟩ := compress g
  exact adjacent_of_ordered (restore_order hscale (reduced_case h₁ h₂ h₃ u hu))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2007_08565.main := reduced_main

end OMA.R_arxiv_2007_08565_R1
