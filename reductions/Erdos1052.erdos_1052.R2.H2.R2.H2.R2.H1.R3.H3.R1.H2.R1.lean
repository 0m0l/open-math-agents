import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3_H3_R1

/-!
# A cutoff at the smaller fork prime

The normalized product over the full support approaches one at a large fork.
Split it at the smaller fork prime and apply a uniform gap to the lower part.
-/

open scoped BigOperators

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3_H3_R1_H2_R1

private theorem factor_ge_one (s : ℕ) : (1 : ℚ) ≤ 1 + (s : ℚ)⁻¹ := by
  have h : 0 ≤ (s : ℚ)⁻¹ := by positivity
  linarith

private theorem product_ge_one (T : Finset ℕ) :
    (1 : ℚ) ≤ ∏ s ∈ T, (1 + (s : ℚ)⁻¹) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert s T hs ih =>
    rw [Finset.prod_insert hs]
    simpa only [one_mul] using
      (mul_le_mul (factor_ge_one s) ih zero_le_one
        (zero_le_one.trans (factor_ge_one s)))

private theorem erase_product {T : Finset ℕ} {s : ℕ} (hs : s ∈ T) (f : ℕ → ℚ) :
    (∏ x ∈ T, f x) = f s * ∏ x ∈ T.erase s, f x := by
  calc
    (∏ x ∈ T, f x) = ∏ x ∈ insert s (T.erase s), f x :=
      congrArg (fun V : Finset ℕ => ∏ x ∈ V, f x) (Finset.insert_erase hs).symm
    _ = _ := Finset.prod_insert (by simp)

private theorem bounded_gap (k : ℕ) {A : ℚ} (hA : 0 < A) :
    ∃ d : ℚ, 0 < d ∧
      ∀ T : Finset ℕ, T.card ≤ k →
        A * (∏ s ∈ T, (1 + (s : ℚ)⁻¹)) < 1 →
        A * (∏ s ∈ T, (1 + (s : ℚ)⁻¹)) ≤ 1 - d := by
  induction k generalizing A with
  | zero =>
    by_cases h : A < 1
    · refine ⟨1 - A, sub_pos.mpr h, ?_⟩
      intro T hT _
      have he : T = ∅ := Finset.card_eq_zero.mp (by omega)
      subst T
      simp
    · refine ⟨1, zero_lt_one, ?_⟩
      intro T hT hlt
      have he : T = ∅ := Finset.card_eq_zero.mp (by omega)
      subst T
      exact False.elim (h (by simpa using hlt))
  | succ k ih =>
    obtain ⟨d, hd, hgap⟩ := ih hA
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / d)
    let P := fun (s : ℕ) (g : ℚ) =>
      ∀ T : Finset ℕ, T.card ≤ k →
        (A * (1 + (s : ℚ)⁻¹)) * (∏ x ∈ T, (1 + (x : ℚ)⁻¹)) < 1 →
        (A * (1 + (s : ℚ)⁻¹)) * (∏ x ∈ T, (1 + (x : ℚ)⁻¹)) ≤ 1 - g
    have oneGap (s : ℕ) : ∃ g : ℚ, 0 < g ∧ P s g :=
      ih (mul_pos hA (zero_lt_one.trans_le (factor_ge_one s)))
    have weaken (s : ℕ) {g j : ℚ} (hle : g ≤ j) (hj : P s j) : P s g := by
      intro T hcard hlt
      exact (hj T hcard hlt).trans (by linarith)
    have finiteGap (n : ℕ) : ∃ g : ℚ, 0 < g ∧ ∀ s ≤ n, P s g := by
      induction n with
      | zero =>
        obtain ⟨g, hg, h⟩ := oneGap 0
        refine ⟨g, hg, ?_⟩
        intro s hs
        have he : s = 0 := by omega
        simpa only [he] using h
      | succ n hn =>
        obtain ⟨g, hg, h⟩ := hn
        obtain ⟨j, hj, hlast⟩ := oneGap (n + 1)
        refine ⟨min g j, lt_min hg hj, ?_⟩
        intro s hs
        by_cases hsn : s ≤ n
        · exact weaken s (min_le_left g j) (h s hsn)
        · have he : s = n + 1 := by omega
          subst s
          exact weaken _ (min_le_right g j) hlast
    obtain ⟨g, hg, hfinite⟩ := finiteGap N
    refine ⟨min (d / 2) g, lt_min (by positivity) hg, ?_⟩
    intro T hT hlt
    have hhalf : min (d / 2) g ≤ d / 2 := min_le_left _ _
    by_cases hTk : T.card ≤ k
    · exact (hgap T hTk hlt).trans (by linarith only [hd, hhalf])
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
    let U := T.erase s
    have hUk : U.card ≤ k := by
      have he : U.card + 1 = T.card := Finset.card_erase_add_one hs
      omega
    let X := A * (∏ x ∈ U, (1 + (x : ℚ)⁻¹))
    by_cases hsN : s ≤ N
    · rw [erase_product hs (fun x => 1 + (x : ℚ)⁻¹), ← mul_assoc] at hlt ⊢
      exact (hfinite s hsN U hUk hlt).trans
        (sub_le_sub_left (min_le_right (d / 2) g) 1)
    · have hsplit :
          A * (∏ x ∈ T, (1 + (x : ℚ)⁻¹)) = X * (1 + (s : ℚ)⁻¹) := by
        rw [erase_product hs (fun x => 1 + (x : ℚ)⁻¹)]
        dsimp only [X, U]
        ring
      rw [hsplit] at hlt ⊢
      have hX : 0 ≤ X :=
        mul_nonneg hA.le (zero_le_one.trans (product_ge_one U))
      have hXle : X ≤ X * (1 + (s : ℚ)⁻¹) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (factor_ge_one s) hX
      have hXlt := hXle.trans_lt hlt
      have hXgap : X ≤ 1 - d := hgap U hUk hXlt
      have hsQ : 0 < (s : ℚ) := by exact_mod_cast (show 0 < s by omega)
      have hNs : (N : ℚ) < (s : ℚ) := by exact_mod_cast (show N < s by omega)
      have hsd := (div_lt_iff₀ hd).mp (hN.trans hNs)
      have hinv : (s : ℚ)⁻¹ ≤ d / 2 := by
        rw [← one_div]
        apply (div_le_iff₀ hsQ).2
        nlinarith only [hsd]
      have hmul : X * (s : ℚ)⁻¹ ≤ (s : ℚ)⁻¹ := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hXlt.le (show 0 ≤ (s : ℚ)⁻¹ by positivity)
      nlinarith only [hXgap, hmul, hinv, hhalf]

private theorem core_product {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ s ∈ (2 ^ a * c).primeFactors, (1 + s ^ (2 ^ a * c).factorization s)) =
      (2 ^ a + 1) * ∏ s ∈ c.primeFactors, (1 + s ^ c.factorization s) := by
  have hmem (n s : ℕ) : s ∈ n.primeFactors ↔ n.factorization s ≠ 0 := by
    simpa only [Nat.support_factorization] using
      (Finsupp.mem_support_iff : s ∈ n.factorization.support ↔ n.factorization s ≠ 0)
  have hnot : 2 ∉ c.primeFactors := by
    intro h
    have hd : 2 ∣ c := Nat.dvd_of_mem_primeFactors h
    obtain ⟨j, hj⟩ := hc
    omega
  have hc0 : c.factorization 2 = 0 := by
    by_contra h
    exact hnot ((hmem c 2).2 h)
  have hf : (2 ^ a * c).factorization = a • Finsupp.single 2 1 + c.factorization := by
    rw [Nat.factorization_mul (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) hc.pos.ne',
      Nat.factorization_pow, Nat.prime_two.factorization]
  have hf2 : (2 ^ a * c).factorization 2 = a := by
    rw [hf]
    simp [hc0]
  have hfne (s : ℕ) (hs : s ≠ 2) :
      (2 ^ a * c).factorization s = c.factorization s := by
    rw [hf]
    simp [hs]
  have hset : (2 ^ a * c).primeFactors = insert 2 c.primeFactors := by
    ext s
    by_cases he : s = 2
    · subst s
      exact iff_of_true ((hmem _ _).2 (by rw [hf2]; exact ha.ne'))
        (Finset.mem_insert_self _ _)
    · rw [hmem, hfne s he, ← hmem]
      simp [he]
  have hprod :
      (∏ s ∈ c.primeFactors, (1 + s ^ (2 ^ a * c).factorization s)) =
        ∏ s ∈ c.primeFactors, (1 + s ^ c.factorization s) := by
    apply Finset.prod_congr rfl
    intro s hs
    have hn : s ≠ 2 := by
      rintro rfl
      exact hnot hs
    rw [hfne s hn]
  rw [hset, Finset.prod_insert hnot, hf2, hprod, Nat.add_comm 1 (2 ^ a)]

private theorem normalized_balance {a c : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c) (hpos : ∀ s ∈ S, 0 < s)
    (bal : (∏ s ∈ (2 ^ a * c).primeFactors, (1 + s ^ (2 ^ a * c).factorization s)) *
        (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * (∏ s ∈ S, s)) :
    ((↑(∏ s ∈ c.primeFactors, (1 + s ^ c.factorization s)) : ℚ) / (2 * (c : ℚ))) *
        (∏ s ∈ S, (1 + (s : ℚ)⁻¹)) = (2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1) := by
  let C : ℕ := ∏ s ∈ c.primeFactors, (1 + s ^ c.factorization s)
  let F : ℚ := ∏ s ∈ S, (1 + (s : ℚ)⁻¹)
  change (C : ℚ) / (2 * (c : ℚ)) * F = _
  rw [core_product ha hc] at bal
  change (2 ^ a + 1) * C * (∏ s ∈ S, (1 + s)) = _ at bal
  have h := congrArg (fun n : ℕ => (n : ℚ)) bal
  push_cast at h
  have hf : F * (∏ s ∈ S, (s : ℚ)) = ∏ s ∈ S, (1 + (s : ℚ)) := by
    dsimp only [F]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro s hs
    have hsQ : (s : ℚ) ≠ 0 := by exact_mod_cast (hpos s hs).ne'
    rw [add_mul, one_mul, inv_mul_cancel₀ hsQ, add_comm]
  rw [← hf] at h
  have hprod : 0 < ∏ s ∈ S, (s : ℚ) := Finset.prod_pos fun s hs => by
    exact_mod_cast hpos s hs
  have hcancel :
      ((2 : ℚ) ^ a + 1) * (C : ℚ) * F = 2 * ((2 : ℚ) ^ a * (c : ℚ)) := by
    apply mul_right_cancel₀ hprod.ne'
    simpa only [mul_assoc] using h
  have hcQ : 0 < (c : ℚ) := by exact_mod_cast hc.pos
  have hden : (2 * (c : ℚ)) ≠ 0 := by positivity
  have hseed : ((2 : ℚ) ^ a + 1) ≠ 0 := by positivity
  calc
    _ = ((C : ℚ) * F) / (2 * (c : ℚ)) := by ring
    _ = _ := (div_eq_div_iff hden hseed).2 (by linear_combination hcancel)

/-- The number of support primes below the smaller fork prime is uniformly bounded. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ s ∈ b.primeFactors, (1+s^b.factorization s)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬s ∣ b) →
      u * (∏ s ∈ S, (1+s)) = (2*b) * (∏ s ∈ S, s) →
      ∀ t ∈ S, t ∣ 2^a+1 → 3*t ≤ 2^a+1 →
        ∀ q ∈ S, Relation.ReflTransGen
          (fun x y : ℕ => y ∈ S ∧ ∃ e : ℕ, 1+x = 2^e*y) t q →
        ∀ p ∈ S, ∀ r ∈ S, p ≠ r → p*r ∣ 1+q →
          (S.filter (fun s => s < min p r)).card ≤ K

/-- The product above the cutoff tends uniformly to one as the cutoff grows. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ s ∈ c.primeFactors, 2 ≤ c.factorization s) →
    ∀ ε : ℚ, 0 < ε → ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ s ∈ b.primeFactors, (1+s^b.factorization s)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ s ∈ S, s.Prime ∧ ¬s ∣ b) →
      u * (∏ s ∈ S, (1+s)) = (2*b) * (∏ s ∈ S, s) →
      ∀ t ∈ S, t ∣ 2^a+1 → 3*t ≤ 2^a+1 →
        ∀ q ∈ S, Relation.ReflTransGen
          (fun x y : ℕ => y ∈ S ∧ ∃ e : ℕ, 1+x = 2^e*y) t q →
        ∀ p ∈ S, ∀ r ∈ S, p ≠ r → p*r ∣ 1+q →
          B < min p r →
          (∏ s ∈ S.filter (fun s => min p r ≤ s), (1 + (s : ℚ)⁻¹)) ≤ 1 + ε

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3_H3_R1.H2 := by
  intro countBound tailBound c hc hcPow
  obtain ⟨K, hK⟩ := countBound c hc hcPow
  let C : ℕ := ∏ s ∈ c.primeFactors, (1 + s ^ c.factorization s)
  let A : ℚ := (C : ℚ) / (2 * (c : ℚ))
  have hC : 0 < C := Finset.prod_pos fun s hs => by positivity
  have hCq : 0 < (C : ℚ) := by exact_mod_cast hC
  have hcq : 0 < (c : ℚ) := by exact_mod_cast hc.pos
  have hA : 0 < A := div_pos hCq (by positivity)
  obtain ⟨δ, hδ, hgap⟩ := bounded_gap K hA
  let ε : ℚ := δ / 3
  have hε : 0 < ε := by dsimp only [ε]; positivity
  obtain ⟨B, hB⟩ := tailBound c hc hcPow ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨max B N, ?_⟩
  intro a S b u ha hcard hsub hs bal dyadic t ht htdiv hproper q hq path
    p hp r hr hpr hdvd
  let m := min p r
  change m ≤ max B N
  by_contra hn
  have hm : max B N < m := Nat.lt_of_not_ge hn
  have hmB : B < m := (le_max_left B N).trans_lt hm
  have hmN : (N : ℚ) < (m : ℚ) := by
    exact_mod_cast ((le_max_right B N).trans_lt hm)
  have hsize (s : ℕ) (hsS : s ∈ S) : 3 ≤ s := (Finset.mem_Icc.mp (hsub hsS)).1
  have hpos (s : ℕ) (hsS : s ∈ S) : 0 < s := by
    have := hsize s hsS
    omega
  have hodd (s : ℕ) (hsS : s ∈ S) : ¬ 2 ∣ s := by
    intro hd
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hs s hsS).1).mp hd
    have := hsize s hsS
    omega
  have descends : ∀ {v : ℕ}, Relation.ReflTransGen dyadic t v → v ∈ S ∧ v ≤ t := by
    intro v hv
    induction hv with
    | refl => exact ⟨ht, le_rfl⟩
    | @tail x y _ step ih =>
      obtain ⟨hy, e, he⟩ := step
      have he0 : e ≠ 0 := by
        intro hz
        have hxodd := hodd x ih.1
        have hyodd := hodd y hy
        simp only [hz, pow_zero, one_mul] at he
        omega
      have hpow : 2 ≤ (2 : ℕ)^e :=
        Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ e by omega)
      have hxy : 2*y ≤ 1+x := by
        rw [he]
        exact Nat.mul_le_mul_right y hpow
      have hy3 := hsize y hy
      exact ⟨hy, (show y ≤ x by omega).trans ih.2⟩
  have hfork : p*r ≤ 1+q := Nat.le_of_dvd (by omega) hdvd
  have hpq : p ≤ q := by
    have hmultip := Nat.mul_le_mul_left p (hsize r hr)
    have hp3 := hsize p hp
    omega
  have hseed : m ≤ 2^a+1 := by
    have hmt : m ≤ t := (min_le_left p r).trans (hpq.trans (descends path).2)
    omega
  have hseedQ : (m : ℚ) ≤ (2 : ℚ)^a+1 := by exact_mod_cast hseed

  let f : ℕ → ℚ := fun s => 1 + (s : ℚ)⁻¹
  let L := S.filter (fun s => s < m)
  let U := S.filter (fun s => m ≤ s)
  let X := A * (∏ s ∈ L, f s)
  let Y := ∏ s ∈ U, f s
  let Z := (2 : ℚ)^a / ((2 : ℚ)^a+1)
  have hLS : L ⊆ S := by
    intro s hl
    exact (Finset.mem_filter.mp hl).1
  have hSU : S \ L = U := by
    ext s
    simp only [L, U, Finset.mem_sdiff, Finset.mem_filter]
    constructor
    · rintro ⟨hsS, hnL⟩
      exact ⟨hsS, Nat.le_of_not_gt (fun h => hnL ⟨hsS, h⟩)⟩
    · rintro ⟨hsS, hms⟩
      exact ⟨hsS, fun h => (Nat.not_lt_of_ge hms) h.2⟩
  have hsplit : (∏ s ∈ S, f s) = (∏ s ∈ U, f s) * (∏ s ∈ L, f s) := by
    rw [← hSU]
    exact (Finset.prod_sdiff hLS).symm
  have hnorm := normalized_balance (show 0 < a by omega) hc hpos bal
  change A * (∏ s ∈ S, f s) = Z at hnorm
  rw [hsplit] at hnorm
  have hXY : X * Y = Z := by
    calc
      X * Y = A * ((∏ s ∈ U, f s) * (∏ s ∈ L, f s)) := by
        dsimp only [X, Y]
        ring
      _ = Z := hnorm

  have hden : 0 < (2 : ℚ)^a+1 := by positivity
  have hZlt : Z < 1 := (div_lt_iff₀ hden).2 (by linarith)
  have hX0 : 0 ≤ X := mul_nonneg hA.le (zero_le_one.trans (product_ge_one L))
  have hY1 : 1 ≤ Y := product_ge_one U
  have hXle : X ≤ X * Y := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hY1 hX0
  have hXlt : X < 1 := hXle.trans_lt (hXY ▸ hZlt)
  have hLcard : L.card ≤ K :=
    hK a S ha hcard hsub hs bal t ht htdiv hproper q hq path p hp r hr hpr hdvd
  have hXgap : X ≤ 1 - δ := hgap L hLcard hXlt
  have hYup : Y ≤ 1 + ε :=
    hB a S ha hcard hsub hs bal t ht htdiv hproper q hq path p hp r hr hpr hdvd hmB
  have hXε : X * ε ≤ ε := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hXlt.le hε.le
  have hZup : Z ≤ 1 - δ + ε := by
    calc
      Z = X * Y := hXY.symm
      _ ≤ X * (1 + ε) := mul_le_mul_of_nonneg_left hYup hX0
      _ ≤ 1 - δ + ε := by nlinarith only [hXgap, hXε]

  have hZeq : 1 - Z = ((2 : ℚ)^a+1)⁻¹ := by
    dsimp only [Z]
    field_simp [hden.ne'] <;> ring
  have hZloss : 1 - Z ≤ ε := by
    rw [hZeq, ← one_div]
    apply (div_le_iff₀ hden).2
    have hlarge : 1 / ε < (2 : ℚ)^a+1 := (hN.trans hmN).trans_le hseedQ
    simpa only [mul_comm] using ((div_lt_iff₀ hε).1 hlarge).le
  dsimp only [ε] at hZup hZloss
  linarith only [hδ, hZup, hZloss]

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H1_R3_H3_R1_H2_R1
