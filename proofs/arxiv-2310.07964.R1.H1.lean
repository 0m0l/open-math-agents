import OMAReductions.R_arxiv_2310_07964_R1

-- Credit: @dynamicwebpaige

/-!
# Proof of `arxiv-2310.07964.R1.H1` (Solymosi 2009 `4/3` Sum-Product Theorem)

We prove `OMA.R_arxiv_2310_07964_R1.H1`: for every `ε > 2 / 3`, there exists `c > 0` such that
every nonempty finite set `A` of strictly positive integers satisfies
`c * |A|^(2 - ε) ≤ |A + A| + |A * A|`.

The proof follows Solymosi's (2009) multiplicative-energy and dyadic sector-disjointness argument:
1. Express the multiplicative energy `E_×(A)` as the sum of squares of ray multiplicities over
   rational slopes in `A × A`, and apply Cauchy-Schwarz to get
   `|A|^4 ≤ |A * A| * ∑_s r(s)^2`.
2. Decompose the slopes into dyadic shells `L_j = {s | 2^j ≤ r(s) < 2^(j+1)}` for
   `0 ≤ j ≤ Nat.log 2 |A|`, giving `∑_s r(s)^2 ≤ 4 * ∑_j |L_j| * 4^j`.
3. Order each shell `L_j` by increasing slope. Adjacent ray sumsets `P(s_i) + P(s_{i+1})` are
   injective images inside `(A + A) × (A + A)` lying in pairwise disjoint open angular sectors
   `(s_i, s_{i+1})`, yielding `|L_j| * 4^j ≤ 2 * |A + A|^2`.
4. Combine to obtain `|A|^4 ≤ 8 * (Nat.log 2 |A| + 1) * |A + A|^2 * |A * A|`, absorb the
   logarithmic factor into `|A|^(3 * (ε - 2 / 3))` via Bernoulli's inequality, and take cube roots.
-/

namespace OMAProof.SolymosiSumProduct

open Pointwise

private def slope (p : ℤ × ℤ) : ℚ := (p.2 : ℚ) / (p.1 : ℚ)

private def raySlice (A : Finset ℤ) (s : ℚ) : Finset (ℤ × ℤ) :=
  (A ×ˢ A).filter (fun p => slope p = s)

private def rayCount (A : Finset ℤ) (s : ℚ) : ℕ := (raySlice A s).card

private def slopes (A : Finset ℤ) : Finset ℚ := (A ×ˢ A).image slope

private def prodSlice (A : Finset ℤ) (q : ℤ) : Finset (ℤ × ℤ) :=
  (A ×ˢ A).filter (fun p => p.1 * p.2 = q)

private def prodCount (A : Finset ℤ) (q : ℤ) : ℕ := (prodSlice A q).card

private def dyadicShell (A : Finset ℤ) (j : ℕ) : Finset ℚ :=
  (slopes A).filter (fun s => Nat.log 2 (rayCount A s) = j)

private lemma slope_eq_iff {a b c d : ℤ} (ha : 0 < a) (hc : 0 < c) :
    slope (a, b) = slope (c, d) ↔ a * d = c * b := by
  have haq : (a : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt ha
  have hcq : (c : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hc
  simp only [slope]
  rw [div_eq_div_iff haq hcq]
  constructor
  · intro h
    have h' : ((b * c : ℤ) : ℚ) = ((d * a : ℤ) : ℚ) := by
      push_cast
      exact h
    have hz : b * c = d * a := by exact_mod_cast h'
    calc a * d = d * a := mul_comm a d
      _ = b * c := hz.symm
      _ = c * b := mul_comm b c
  · intro h
    have hz : b * c = d * a := by
      calc b * c = c * b := mul_comm b c
        _ = a * d := h.symm
        _ = d * a := mul_comm a d
    have h' : ((b * c : ℤ) : ℚ) = ((d * a : ℤ) : ℚ) := by exact_mod_cast hz
    simpa using h'

private lemma sum_rayCount_sq_eq_sum_prodCount_sq {A : Finset ℤ} (hApos : ∀ a ∈ A, 0 < a) :
    ∑ s ∈ slopes A, (rayCount A s) ^ 2 = ∑ q ∈ A * A, (prodCount A q) ^ 2 := by
  let Qslope : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun pq => slope pq.1 = slope pq.2)
  let Qprod : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun pq => pq.1.1 * pq.1.2 = pq.2.1 * pq.2.2)
  have hQslope_eq : Qslope = (slopes A).biUnion (fun s => raySlice A s ×ˢ raySlice A s) := by
    ext pq
    simp only [Qslope, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_product, raySlice,
      slopes, Finset.mem_image]
    constructor
    · rintro ⟨⟨hp, hq⟩, hEq⟩
      refine ⟨slope pq.1, ⟨pq.1, hp, rfl⟩, ⟨hp, rfl⟩, ⟨hq, hEq.symm⟩⟩
    · rintro ⟨s, _, ⟨hp, hs1⟩, ⟨hq, hs2⟩⟩
      exact ⟨⟨hp, hq⟩, hs1.trans hs2.symm⟩
  have hQslope_disj : Set.PairwiseDisjoint (slopes A : Set ℚ)
      (fun s => raySlice A s ×ˢ raySlice A s) := by
    intro s₁ _ s₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro pq h1 h2
    have hs1 : slope pq.1 = s₁ := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
    have hs2 : slope pq.1 = s₂ := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
    exact hne (hs1.symm.trans hs2)
  have hQslope_card : Qslope.card = ∑ s ∈ slopes A, (rayCount A s) ^ 2 := by
    rw [hQslope_eq, Finset.card_biUnion hQslope_disj]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Finset.card_product, sq, rayCount]
  have hQprod_eq : Qprod = (A * A).biUnion (fun q => prodSlice A q ×ˢ prodSlice A q) := by
    ext pq
    simp only [Qprod, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_product, prodSlice]
    constructor
    · rintro ⟨⟨hp, hq⟩, hEq⟩
      exact ⟨pq.1.1 * pq.1.2, Finset.mul_mem_mul hp.1 hp.2, ⟨hp, rfl⟩, ⟨hq, hEq.symm⟩⟩
    · rintro ⟨q, _, ⟨hp, hq1⟩, ⟨hq, hq2⟩⟩
      exact ⟨⟨hp, hq⟩, hq1.trans hq2.symm⟩
  have hQprod_disj : Set.PairwiseDisjoint ((A * A : Finset ℤ) : Set ℤ)
      (fun q => prodSlice A q ×ˢ prodSlice A q) := by
    intro q₁ _ q₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro pq h1 h2
    have h1' : pq.1.1 * pq.1.2 = q₁ := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
    have h2' : pq.1.1 * pq.1.2 = q₂ := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
    exact hne (h1'.symm.trans h2')
  have hQprod_card : Qprod.card = ∑ q ∈ A * A, (prodCount A q) ^ 2 := by
    rw [hQprod_eq, Finset.card_biUnion hQprod_disj]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [Finset.card_product, sq, prodCount]
  have hbij : Qslope.card = Qprod.card := by
    refine Finset.card_bij (fun pq _ => ((pq.1.1, pq.2.2), (pq.2.1, pq.1.2))) ?_ ?_ ?_
    · intro pq hpq
      simp only [Qslope, Qprod, Finset.mem_filter, Finset.mem_product] at hpq ⊢
      rcases hpq with ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, hEq⟩
      refine ⟨⟨⟨ha, hd⟩, ⟨hc, hb⟩⟩, ?_⟩
      exact (slope_eq_iff (hApos _ ha) (hApos _ hc)).mp hEq
    · intro pq₁ _ pq₂ _ hEq
      rcases pq₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩
      rcases pq₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
      simp only [Prod.mk.injEq] at hEq ⊢
      exact ⟨⟨hEq.1.1, hEq.2.2⟩, ⟨hEq.2.1, hEq.1.2⟩⟩
    · intro xy hxy
      rcases xy with ⟨⟨a, d⟩, ⟨c, b⟩⟩
      simp only [Qslope, Qprod, Finset.mem_filter, Finset.mem_product] at hxy ⊢
      rcases hxy with ⟨⟨⟨ha, hd⟩, ⟨hc, hb⟩⟩, hEq⟩
      refine ⟨((a, b), (c, d)), ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, ?_⟩, rfl⟩
      exact (slope_eq_iff (hApos _ ha) (hApos _ hc)).mpr hEq
  rw [← hQslope_card, hbij, hQprod_card]

private lemma sum_prodCount (A : Finset ℤ) :
    ∑ q ∈ A * A, prodCount A q = A.card ^ 2 := by
  have hpart : A ×ˢ A = (A * A).biUnion (prodSlice A) := by
    ext p
    simp only [Finset.mem_product, Finset.mem_biUnion, prodSlice, Finset.mem_filter]
    constructor
    · intro hp
      exact ⟨p.1 * p.2, Finset.mul_mem_mul hp.1 hp.2, ⟨hp, rfl⟩⟩
    · rintro ⟨_, _, hp, _⟩
      exact hp
  have hdisj : Set.PairwiseDisjoint ((A * A : Finset ℤ) : Set ℤ) (prodSlice A) := by
    intro q₁ _ q₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hcard : (A ×ˢ A).card = ∑ q ∈ A * A, prodCount A q := by
    rw [hpart, Finset.card_biUnion hdisj]
    rfl
  rw [← hcard, Finset.card_product, sq]

private lemma card_pow_four_le_card_mul_energy {A : Finset ℤ} (hApos : ∀ a ∈ A, 0 < a) :
    (A.card : ℝ) ^ 4 ≤ ((A * A).card : ℝ) * ∑ s ∈ slopes A, ((rayCount A s : ℝ) ^ 2) := by
  have hcs : (∑ q ∈ A * A, (prodCount A q : ℝ)) ^ 2 ≤
      ((A * A).card : ℝ) * ∑ q ∈ A * A, (prodCount A q : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hsum : ∑ q ∈ A * A, (prodCount A q : ℝ) = (A.card : ℝ) ^ 2 := by
    exact_mod_cast sum_prodCount A
  have henergy : ∑ q ∈ A * A, (prodCount A q : ℝ) ^ 2 =
      ∑ s ∈ slopes A, (rayCount A s : ℝ) ^ 2 := by
    exact_mod_cast (sum_rayCount_sq_eq_sum_prodCount_sq hApos).symm
  rw [hsum, henergy] at hcs
  have hpow : ((A.card : ℝ) ^ 2) ^ 2 = (A.card : ℝ) ^ 4 := by ring
  linarith

private lemma rayCount_pos {A : Finset ℤ} {s : ℚ} (hs : s ∈ slopes A) :
    1 ≤ rayCount A s := by
  rcases Finset.mem_image.mp hs with ⟨p, hp, rfl⟩
  have hmem : p ∈ raySlice A (slope p) := Finset.mem_filter.mpr ⟨hp, rfl⟩
  exact Finset.Nonempty.card_pos ⟨p, hmem⟩

private lemma rayCount_le_card {A : Finset ℤ} (hApos : ∀ a ∈ A, 0 < a) (s : ℚ) :
    rayCount A s ≤ A.card := by
  refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
  · intro p hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  · intro p hp q hq hfsteq
    have hpA : p.1 ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    have hp_slope : (p.2 : ℚ) / (p.1 : ℚ) = s := (Finset.mem_filter.mp hp).2
    have hq_slope : (q.2 : ℚ) / (q.1 : ℚ) = s := (Finset.mem_filter.mp hq).2
    have hp1q : (p.1 : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (hApos p.1 hpA)
    have hp2q : (p.2 : ℚ) = s * (p.1 : ℚ) := (div_eq_iff hp1q).mp hp_slope
    have hq1q : (q.1 : ℚ) ≠ 0 := by
      rw [← hfsteq]
      exact hp1q
    have hq2q : (q.2 : ℚ) = s * (q.1 : ℚ) := (div_eq_iff hq1q).mp hq_slope
    have h2q : (p.2 : ℚ) = (q.2 : ℚ) := by
      rw [hp2q, hq2q, hfsteq]
    have h2 : p.2 = q.2 := by exact_mod_cast h2q
    exact Prod.ext hfsteq h2

private lemma energy_le_dyadic_sum {A : Finset ℤ} (hApos : ∀ a ∈ A, 0 < a) :
    ∑ s ∈ slopes A, (rayCount A s) ^ 2 ≤
      4 * ∑ j ∈ Finset.range (Nat.log 2 A.card + 1), (dyadicShell A j).card * 4 ^ j := by
  let J : ℕ := Nat.log 2 A.card
  have hpart : slopes A = (Finset.range (J + 1)).biUnion (dyadicShell A) := by
    ext s
    simp only [Finset.mem_biUnion, Finset.mem_range, dyadicShell, Finset.mem_filter]
    constructor
    · intro hs
      have hle : rayCount A s ≤ A.card := rayCount_le_card hApos s
      have hlog : Nat.log 2 (rayCount A s) ≤ J := Nat.log_mono_right hle
      exact ⟨Nat.log 2 (rayCount A s), Nat.lt_succ_of_le hlog, hs, rfl⟩
    · rintro ⟨_, _, hs, _⟩
      exact hs
  have hdisj : Set.PairwiseDisjoint (Finset.range (J + 1) : Set ℕ) (dyadicShell A) := by
    intro j₁ _ j₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro s h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hpart, Finset.sum_biUnion hdisj, Finset.mul_sum]
  refine Finset.sum_le_sum (fun j _ => ?_)
  have hterm : ∀ s ∈ dyadicShell A j, (rayCount A s) ^ 2 ≤ 4 * 4 ^ j := by
    intro s hs
    have hj : Nat.log 2 (rayCount A s) = j := (Finset.mem_filter.mp hs).2
    have hlt : rayCount A s < 2 ^ (j + 1) := by
      rw [← hj]
      exact Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (rayCount A s)
    have hpow : (2 ^ (j + 1)) ^ 2 = 4 * 4 ^ j := by
      calc (2 ^ (j + 1)) ^ 2 = (2 * 2 ^ j) ^ 2 := by rw [pow_succ' 2 j]
        _ = 4 * (2 ^ j) ^ 2 := by ring
        _ = 4 * 4 ^ j := by
          rw [← pow_mul, mul_comm j 2, pow_mul]
          norm_num
    calc (rayCount A s) ^ 2 ≤ (2 ^ (j + 1)) ^ 2 := Nat.pow_le_pow_left (Nat.le_of_lt hlt) 2
      _ = 4 * 4 ^ j := hpow
  calc ∑ s ∈ dyadicShell A j, (rayCount A s) ^ 2
      ≤ ∑ _s ∈ dyadicShell A j, (4 * 4 ^ j) := Finset.sum_le_sum hterm
    _ = (dyadicShell A j).card * (4 * 4 ^ j) := by simp
    _ = 4 * ((dyadicShell A j).card * 4 ^ j) := by ring

private lemma pair_add_injOn {A : Finset ℤ} (hApos : ∀ a ∈ A, 0 < a) {s₁ s₂ : ℚ} (hs : s₁ < s₂) :
    Set.InjOn (fun pq : (ℤ × ℤ) × (ℤ × ℤ) => (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2))
      (raySlice A s₁ ×ˢ raySlice A s₂ : Finset ((ℤ × ℤ) × (ℤ × ℤ))) := by
  intro pq₁ hpq₁ pq₂ hpq₂ hEq
  rcases pq₁ with ⟨⟨x₁, y₁⟩, ⟨u₁, v₁⟩⟩
  rcases pq₂ with ⟨⟨x₂, y₂⟩, ⟨u₂, v₂⟩⟩
  simp only [Finset.mem_coe, Finset.mem_product, raySlice, Finset.mem_filter] at hpq₁ hpq₂
  simp only [Prod.mk.injEq] at hEq
  have hx₁0 : (x₁ : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (hApos x₁ hpq₁.1.1.1)
  have hu₁0 : (u₁ : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (hApos u₁ hpq₁.2.1.1)
  have hx₂0 : (x₂ : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (hApos x₂ hpq₂.1.1.1)
  have hu₂0 : (u₂ : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt (hApos u₂ hpq₂.2.1.1)
  have hy₁ : (y₁ : ℚ) = s₁ * (x₁ : ℚ) := (div_eq_iff hx₁0).mp hpq₁.1.2
  have hv₁ : (v₁ : ℚ) = s₂ * (u₁ : ℚ) := (div_eq_iff hu₁0).mp hpq₁.2.2
  have hy₂ : (y₂ : ℚ) = s₁ * (x₂ : ℚ) := (div_eq_iff hx₂0).mp hpq₂.1.2
  have hv₂ : (v₂ : ℚ) = s₂ * (u₂ : ℚ) := (div_eq_iff hu₂0).mp hpq₂.2.2
  have hsum1 : (x₁ : ℚ) + (u₁ : ℚ) = (x₂ : ℚ) + (u₂ : ℚ) := by exact_mod_cast hEq.1
  have hsum2 : (y₁ : ℚ) + (v₁ : ℚ) = (y₂ : ℚ) + (v₂ : ℚ) := by exact_mod_cast hEq.2
  have hdiff : (s₂ - s₁) * (u₁ : ℚ) = (s₂ - s₁) * (u₂ : ℚ) := by
    linear_combination hsum2 - s₁ * hsum1 - hy₁ - hv₁ + hy₂ + hv₂
  have hne : s₂ - s₁ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hs)
  have huq : (u₁ : ℚ) = (u₂ : ℚ) := mul_left_cancel₀ hne hdiff
  have hxq : (x₁ : ℚ) = (x₂ : ℚ) := by linarith
  have hyq : (y₁ : ℚ) = (y₂ : ℚ) := by rw [hy₁, hy₂, hxq]
  have hvq : (v₁ : ℚ) = (v₂ : ℚ) := by rw [hv₁, hv₂, huq]
  have hx : x₁ = x₂ := by exact_mod_cast hxq
  have hy : y₁ = y₂ := by exact_mod_cast hyq
  have hu : u₁ = u₂ := by exact_mod_cast huq
  have hv : v₁ = v₂ := by exact_mod_cast hvq
  simp [hx, hy, hu, hv]

private lemma slope_pair_add_bounds {A : Finset ℤ} (hApos : ∀ a ∈ A, 0 < a) {s₁ s₂ : ℚ}
    (hs : s₁ < s₂) {p q : ℤ × ℤ} (hp : p ∈ raySlice A s₁) (hq : q ∈ raySlice A s₂) :
    s₁ < slope (p.1 + q.1, p.2 + q.2) ∧ slope (p.1 + q.1, p.2 + q.2) < s₂ := by
  simp only [raySlice, Finset.mem_filter, Finset.mem_product] at hp hq
  have hp1pos : (0 : ℚ) < (p.1 : ℚ) := by exact_mod_cast hApos p.1 hp.1.1
  have hq1pos : (0 : ℚ) < (q.1 : ℚ) := by exact_mod_cast hApos q.1 hq.1.1
  have hsumpos : (0 : ℚ) < (p.1 : ℚ) + (q.1 : ℚ) := add_pos hp1pos hq1pos
  have hp2 : (p.2 : ℚ) = s₁ * (p.1 : ℚ) := (div_eq_iff (ne_of_gt hp1pos)).mp hp.2
  have hq2 : (q.2 : ℚ) = s₂ * (q.1 : ℚ) := (div_eq_iff (ne_of_gt hq1pos)).mp hq.2
  simp only [slope]
  push_cast
  rw [hp2, hq2, lt_div_iff₀ hsumpos, div_lt_iff₀ hsumpos]
  constructor <;> nlinarith

private lemma dyadicShell_bound {A : Finset ℤ} (hAne : A.Nonempty) (hApos : ∀ a ∈ A, 0 < a)
    (j : ℕ) : (dyadicShell A j).card * 4 ^ j ≤ 2 * (A + A).card ^ 2 := by
  let L : Finset ℚ := dyadicShell A j
  let k : ℕ := L.card
  change k * 4 ^ j ≤ 2 * (A + A).card ^ 2
  by_cases hk0 : k = 0
  · simp [hk0]
  by_cases hk1 : k = 1
  · have hLne : L.Nonempty := Finset.card_pos.mp (by omega)
    rcases hLne with ⟨s, hs⟩
    have hs_slopes : s ∈ slopes A := (Finset.mem_filter.mp hs).1
    have hj : Nat.log 2 (rayCount A s) = j := (Finset.mem_filter.mp hs).2
    have hrpos : rayCount A s ≠ 0 := Nat.ne_of_gt (rayCount_pos hs_slopes)
    have h2j : 2 ^ j ≤ rayCount A s := by
      rw [← hj]
      exact Nat.pow_log_le_self 2 hrpos
    have hle : 2 ^ j ≤ (A + A).card :=
      le_trans h2j (le_trans (rayCount_le_card hApos s)
        (OMA.R_arxiv_2310_07964_R1.card_le_card_add_self hAne))
    have h4 : 4 ^ j = (2 ^ j) ^ 2 := by
      rw [← pow_mul, mul_comm j 2, pow_mul]
      norm_num
    have hsq : 4 ^ j ≤ (A + A).card ^ 2 := by
      rw [h4]
      exact Nat.pow_le_pow_left hle 2
    rw [hk1, one_mul]
    omega
  · have hk2 : 2 ≤ k := by omega
    let m : ℕ := k - 1
    have hm : L.card = m + 1 := by omega
    let e : Fin (m + 1) ↪o ℚ := L.orderEmbOfFin hm
    let Q : Fin m → Finset (ℤ × ℤ) := fun i =>
      (raySlice A (e i.castSucc) ×ˢ raySlice A (e i.succ)).image
        (fun pq => (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2))
    have hQ_sub : ∀ i : Fin m, Q i ⊆ (A + A) ×ˢ (A + A) := by
      intro i r hr
      rcases Finset.mem_image.mp hr with ⟨⟨p, q⟩, hpq, rfl⟩
      rcases Finset.mem_product.mp hpq with ⟨hp, hq⟩
      have hpA := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      have hqA := Finset.mem_product.mp (Finset.mem_filter.mp hq).1
      exact Finset.mem_product.mpr ⟨Finset.add_mem_add hpA.1 hqA.1, Finset.add_mem_add hpA.2 hqA.2⟩
    have hQ_bounds : ∀ (i : Fin m) {r : ℤ × ℤ}, r ∈ Q i →
        e i.castSucc < slope r ∧ slope r < e i.succ := by
      intro i r hr
      rcases Finset.mem_image.mp hr with ⟨⟨p, q⟩, hpq, rfl⟩
      rcases Finset.mem_product.mp hpq with ⟨hp, hq⟩
      have hlt : e i.castSucc < e i.succ := e.strictMono Fin.castSucc_lt_succ
      exact slope_pair_add_bounds hApos hlt hp hq
    have hQ_disj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin m)) : Set (Fin m)) Q := by
      intro i₁ _ i₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro r hr₁ hr₂
      have hb₁ := hQ_bounds i₁ hr₁
      have hb₂ := hQ_bounds i₂ hr₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hstep : i₁.succ ≤ i₂.castSucc := by
          change i₁.val + 1 ≤ i₂.val
          exact hlt
        have he : e i₁.succ ≤ e i₂.castSucc := e.monotone hstep
        linarith
      · have hstep : i₂.succ ≤ i₁.castSucc := by
          change i₂.val + 1 ≤ i₁.val
          exact hgt
        have he : e i₂.succ ≤ e i₁.castSucc := e.monotone hstep
        linarith
    have hQ_card : ∀ i : Fin m, 4 ^ j ≤ (Q i).card := by
      intro i
      have hlt : e i.castSucc < e i.succ := e.strictMono Fin.castSucc_lt_succ
      have hinj := pair_add_injOn hApos hlt
      have hcard : (Q i).card = rayCount A (e i.castSucc) * rayCount A (e i.succ) := by
        rw [Finset.card_image_of_injOn hinj, Finset.card_product]
        rfl
      have hmem1 : e i.castSucc ∈ L := Finset.orderEmbOfFin_mem L hm i.castSucc
      have hmem2 : e i.succ ∈ L := Finset.orderEmbOfFin_mem L hm i.succ
      have h1 : 2 ^ j ≤ rayCount A (e i.castSucc) := by
        have hslopes : e i.castSucc ∈ slopes A := (Finset.mem_filter.mp hmem1).1
        have hj : Nat.log 2 (rayCount A (e i.castSucc)) = j := (Finset.mem_filter.mp hmem1).2
        rw [← hj]
        exact Nat.pow_log_le_self 2 (Nat.ne_of_gt (rayCount_pos hslopes))
      have h2 : 2 ^ j ≤ rayCount A (e i.succ) := by
        have hslopes : e i.succ ∈ slopes A := (Finset.mem_filter.mp hmem2).1
        have hj : Nat.log 2 (rayCount A (e i.succ)) = j := (Finset.mem_filter.mp hmem2).2
        rw [← hj]
        exact Nat.pow_log_le_self 2 (Nat.ne_of_gt (rayCount_pos hslopes))
      have h4 : 4 ^ j = 2 ^ j * 2 ^ j := by
        rw [← mul_pow]
        norm_num
      rw [hcard, h4]
      exact Nat.mul_le_mul h1 h2
    have hunion_sub : (Finset.univ : Finset (Fin m)).biUnion Q ⊆ (A + A) ×ˢ (A + A) := by
      intro r hr
      rcases Finset.mem_biUnion.mp hr with ⟨i, _, hri⟩
      exact hQ_sub i hri
    have hm_bound : m * 4 ^ j ≤ (A + A).card ^ 2 := by
      calc m * 4 ^ j = ∑ _i : Fin m, 4 ^ j := by simp
        _ ≤ ∑ i : Fin m, (Q i).card := Finset.sum_le_sum (fun i _ => hQ_card i)
        _ = ((Finset.univ : Finset (Fin m)).biUnion Q).card :=
          (Finset.card_biUnion hQ_disj).symm
        _ ≤ ((A + A) ×ˢ (A + A)).card := Finset.card_le_card hunion_sub
        _ = (A + A).card ^ 2 := by rw [Finset.card_product, sq]
    have hk_le_2m : k ≤ 2 * m := by omega
    calc k * 4 ^ j ≤ (2 * m) * 4 ^ j := Nat.mul_le_mul_right (4 ^ j) hk_le_2m
      _ = 2 * (m * 4 ^ j) := by ring
      _ ≤ 2 * (A + A).card ^ 2 := Nat.mul_le_mul_left 2 hm_bound

private lemma solymosi_main_ineq {A : Finset ℤ} (hAne : A.Nonempty) (hApos : ∀ a ∈ A, 0 < a) :
    (A.card : ℝ) ^ 4 ≤
      8 * ((Nat.log 2 A.card : ℝ) + 1) * (((A + A).card : ℝ) + (A * A).card) ^ 3 := by
  have henergy_nat : ∑ s ∈ slopes A, (rayCount A s) ^ 2 ≤
      8 * (Nat.log 2 A.card + 1) * (A + A).card ^ 2 := by
    calc ∑ s ∈ slopes A, (rayCount A s) ^ 2
        ≤ 4 * ∑ j ∈ Finset.range (Nat.log 2 A.card + 1), (dyadicShell A j).card * 4 ^ j :=
          energy_le_dyadic_sum hApos
      _ ≤ 4 * ∑ _j ∈ Finset.range (Nat.log 2 A.card + 1), (2 * (A + A).card ^ 2) :=
          Nat.mul_le_mul_left 4 (Finset.sum_le_sum (fun j _ => dyadicShell_bound hAne hApos j))
      _ = 8 * (Nat.log 2 A.card + 1) * (A + A).card ^ 2 := by
          simp
          ring
  have henergy_real : ∑ s ∈ slopes A, (rayCount A s : ℝ) ^ 2 ≤
      8 * ((Nat.log 2 A.card : ℝ) + 1) * ((A + A).card : ℝ) ^ 2 := by
    exact_mod_cast henergy_nat
  have hcs := card_pow_four_le_card_mul_energy hApos
  have hprod_bound : (A.card : ℝ) ^ 4 ≤
      8 * ((Nat.log 2 A.card : ℝ) + 1) * ((A + A).card : ℝ) ^ 2 * ((A * A).card : ℝ) := by
    calc (A.card : ℝ) ^ 4
        ≤ ((A * A).card : ℝ) * ∑ s ∈ slopes A, (rayCount A s : ℝ) ^ 2 := hcs
      _ ≤ ((A * A).card : ℝ) * (8 * ((Nat.log 2 A.card : ℝ) + 1) * ((A + A).card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left henergy_real (Nat.cast_nonneg _)
      _ = 8 * ((Nat.log 2 A.card : ℝ) + 1) * ((A + A).card : ℝ) ^ 2 * ((A * A).card : ℝ) := by
          ring
  have hcube : ((A + A).card : ℝ) ^ 2 * ((A * A).card : ℝ) ≤
      (((A + A).card : ℝ) + ((A * A).card : ℝ)) ^ 3 := by
    have hx : (0 : ℝ) ≤ ((A + A).card : ℝ) := Nat.cast_nonneg _
    have hy : (0 : ℝ) ≤ ((A * A).card : ℝ) := Nat.cast_nonneg _
    have hdiff : (((A + A).card : ℝ) + ((A * A).card : ℝ)) ^ 3 -
        ((A + A).card : ℝ) ^ 2 * ((A * A).card : ℝ) =
        ((A + A).card : ℝ) ^ 3 + 2 * ((A + A).card : ℝ) ^ 2 * ((A * A).card : ℝ) +
          3 * ((A + A).card : ℝ) * ((A * A).card : ℝ) ^ 2 + ((A * A).card : ℝ) ^ 3 := by
      ring
    have hnonneg : (0 : ℝ) ≤ ((A + A).card : ℝ) ^ 3 +
        2 * ((A + A).card : ℝ) ^ 2 * ((A * A).card : ℝ) +
        3 * ((A + A).card : ℝ) * ((A * A).card : ℝ) ^ 2 + ((A * A).card : ℝ) ^ 3 := by
      positivity
    linarith
  have hlog_nonneg : (0 : ℝ) ≤ 8 * ((Nat.log 2 A.card : ℝ) + 1) := by positivity
  calc (A.card : ℝ) ^ 4
      ≤ 8 * ((Nat.log 2 A.card : ℝ) + 1) * (((A + A).card : ℝ) ^ 2 * ((A * A).card : ℝ)) := by
        linarith
    _ ≤ 8 * ((Nat.log 2 A.card : ℝ) + 1) * (((A + A).card : ℝ) + ((A * A).card : ℝ)) ^ 3 :=
        mul_le_mul_of_nonneg_left hcube hlog_nonneg

private lemma log_bound_mul_rpow (α : ℝ) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      8 * ((Nat.log 2 n : ℝ) + 1) ≤ C * (n : ℝ) ^ α := by
  have h2gt1 : (1 : ℝ) < (2 : ℝ) ^ α := Real.one_lt_rpow (by norm_num) hα
  let t : ℝ := (2 : ℝ) ^ α - 1
  have ht : 0 < t := sub_pos.mpr h2gt1
  refine ⟨8 * (1 / t + 1), by positivity, fun n hn => ?_⟩
  let m : ℕ := Nat.log 2 n
  have hpow_le : 2 ^ m ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hbern : 1 + (m : ℝ) * t ≤ (1 + t) ^ m := one_add_mul_le_pow (by linarith) m
  have h1t : 1 + t = (2 : ℝ) ^ α := by simp [t]
  have hrpow_eq : ((2 : ℝ) ^ α) ^ m = ((2 ^ m : ℕ) : ℝ) ^ α := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm α (m : ℝ),
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
    push_cast
    rfl
  have h2m_le : ((2 ^ m : ℕ) : ℝ) ^ α ≤ (n : ℝ) ^ α :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hpow_le) (le_of_lt hα)
  have hlin : 1 + (m : ℝ) * t ≤ (n : ℝ) ^ α := by
    calc 1 + (m : ℝ) * t ≤ (1 + t) ^ m := hbern
      _ = ((2 : ℝ) ^ α) ^ m := by rw [h1t]
      _ = ((2 ^ m : ℕ) : ℝ) ^ α := hrpow_eq
      _ ≤ (n : ℝ) ^ α := h2m_le
  have hstep : (m : ℝ) + 1 ≤ (1 / t + 1) * (1 + (m : ℝ) * t) := by
    have htid : (1 / t + 1) * (1 + (m : ℝ) * t) = (m : ℝ) + 1 + 1 / t + (m : ℝ) * t := by
      field_simp
      ring
    have h1t_pos : (0 : ℝ) < 1 / t := by positivity
    have hmt_nonneg : (0 : ℝ) ≤ (m : ℝ) * t := mul_nonneg (Nat.cast_nonneg m) (le_of_lt ht)
    linarith
  calc 8 * ((m : ℝ) + 1)
      ≤ 8 * ((1 / t + 1) * (1 + (m : ℝ) * t)) := by linarith
    _ ≤ 8 * ((1 / t + 1) * (n : ℝ) ^ α) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlin (by positivity)) (by norm_num)
    _ = 8 * (1 / t + 1) * (n : ℝ) ^ α := by ring

private theorem solymosi_four_thirds : OMA.R_arxiv_2310_07964_R1.H1 := by
  intro ε hε
  let α : ℝ := 3 * (ε - 2 / 3)
  have hα : 0 < α := by dsimp [α]; linarith
  rcases log_bound_mul_rpow α hα with ⟨C, hC, hlog⟩
  let d : ℝ := C ^ (1 / 3 : ℝ)
  have hd : 0 < d := Real.rpow_pos_of_pos hC _
  have hd3 : d ^ 3 = C := by
    dsimp [d]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hC)]
    norm_num
  let c : ℝ := d⁻¹
  have hc : 0 < c := inv_pos.mpr hd
  have hc3C : c ^ 3 * C = 1 := by
    rw [← hd3]
    dsimp [c]
    rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hd), one_pow]
  refine ⟨c, hc, fun A hAne hApos => ?_⟩
  let S : ℝ := ((A + A).card : ℝ) + ((A * A).card : ℝ)
  have hS_nonneg : 0 ≤ S := by positivity
  have hn_ge1 : 1 ≤ A.card := Finset.Nonempty.card_pos hAne
  have hn_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hn_ge1
  have hmain := solymosi_main_ineq hAne hApos
  have hlogA := hlog A.card hn_ge1
  have hS3_nonneg : 0 ≤ S ^ 3 := by positivity
  have hfour : (A.card : ℝ) ^ 4 ≤ (C * (A.card : ℝ) ^ α) * S ^ 3 := by
    calc (A.card : ℝ) ^ 4
        ≤ 8 * ((Nat.log 2 A.card : ℝ) + 1) * S ^ 3 := hmain
      _ ≤ (C * (A.card : ℝ) ^ α) * S ^ 3 :=
          mul_le_mul_of_nonneg_right hlogA hS3_nonneg
  have hfactor_pos : 0 < C * (A.card : ℝ) ^ α := mul_pos hC (Real.rpow_pos_of_pos hn_pos α)
  have hlhs_mul : (C * (A.card : ℝ) ^ α) * (c * (A.card : ℝ) ^ (2 - ε)) ^ 3 = (A.card : ℝ) ^ 4 := by
    have hpow3 : ((A.card : ℝ) ^ (2 - ε)) ^ 3 = (A.card : ℝ) ^ (3 * (2 - ε)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
      ring_nf
    have hpow_add : (A.card : ℝ) ^ α * (A.card : ℝ) ^ (3 * (2 - ε)) = (A.card : ℝ) ^ 4 := by
      rw [← Real.rpow_add hn_pos]
      have hexp : α + 3 * (2 - ε) = (4 : ℕ) := by
        dsimp [α]
        norm_num
        ring
      rw [hexp, Real.rpow_natCast]
    calc (C * (A.card : ℝ) ^ α) * (c * (A.card : ℝ) ^ (2 - ε)) ^ 3
        = (C * (A.card : ℝ) ^ α) * (c ^ 3 * (A.card : ℝ) ^ (3 * (2 - ε))) := by
          rw [mul_pow, hpow3]
      _ = (c ^ 3 * C) * ((A.card : ℝ) ^ α * (A.card : ℝ) ^ (3 * (2 - ε))) := by ring
      _ = 1 * (A.card : ℝ) ^ 4 := by rw [hc3C, hpow_add]
      _ = (A.card : ℝ) ^ 4 := one_mul _
  have hcube_le : (c * (A.card : ℝ) ^ (2 - ε)) ^ 3 ≤ S ^ 3 := by
    refine le_of_mul_le_mul_left ?_ hfactor_pos
    rw [hlhs_mul]
    exact hfour
  exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hS_nonneg hcube_le

end OMAProof.SolymosiSumProduct

theorem OMA.solution : OMA.R_arxiv_2310_07964_R1.H1 :=
  OMAProof.SolymosiSumProduct.solymosi_four_thirds
