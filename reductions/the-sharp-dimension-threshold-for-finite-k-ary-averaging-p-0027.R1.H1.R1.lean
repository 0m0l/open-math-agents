import OMAReductions.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1

-- Reduction the-sharp-dimension-threshold-for-finite-k-ary-averaging-p-0027.R1.H1.R1 of step
-- R1.H1 (sufficiency at and above the threshold m(k)).
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here, with no gaps: for every k >= 1 and m >= 0, if n = k^m then every x in Q^n is
-- mixable (theorem mixable_pow), with no condition on G(v). A block of k^(m+1) entries is split
-- into k disjoint blocks of k^m entries; each is made constant (its own mean) by induction (theorem
-- blocks_mix), then k^m moves, each taking one entry from every block, make the whole block equal
-- to its mean (theorems tuple_mix, block_mix). Also m(2) = 4 (theorem threshold_two).
-- What is left of R1.H1, split by k:
-- H1: k = 2 and n >= 5 not a power of 2 (the source README credits the binary case to Coviello
--     Gonzalez and Chrobak, arXiv:1806.08875; it is not formalized here).
-- H2: k >= 3 and n >= m(k) not a power of k.

namespace OMA.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1_H1_R1

open OMA.S_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027

/-- `k = 2`, `n ≥ 5` not a power of `2`: if `rad (G v)` divides `2`, then `x` is mixable. -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → (∀ m : ℕ, n ≠ 2 ^ m) →
    ∀ x : Fin n → ℚ, (∃ i j, x i ≠ x j) → ∀ v : Fin n → ℤ, IsPrimitiveVector x v →
      rad (G v) ∣ 2 → Mixable 2 x

/-- `k ≥ 3`, `n ≥ m(k)` not a power of `k`: if `rad (G v)` divides `k`, then `x` is mixable. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ n : ℕ, k + Sk k + 1 - delta k ≤ n → (∀ m : ℕ, n ≠ k ^ m) →
    ∀ x : Fin n → ℚ, (∃ i j, x i ≠ x j) → ∀ v : Fin n → ℤ, IsPrimitiveVector x v →
      rad (G v) ∣ k → Mixable k x

/-- `k` pairwise disjoint blocks of equal size, block `r` constant `c r`: moves taking one entry
from each block make every entry of the union equal to `(∑ r, c r) / k`, the rest unchanged. -/
theorem tuple_mix {n k : ℕ} (N : ℕ) :
    ∀ (A : Fin k → Finset (Fin n)) (y : Fin n → ℚ) (c : Fin k → ℚ),
    (∀ r, (A r).card = N) → (∀ r s, r ≠ s → Disjoint (A r) (A s)) → (∀ r, ∀ i ∈ A r, y i = c r) →
    ∃ z, Relation.ReflTransGen (Move k) y z ∧
      (∀ l ∈ Finset.univ.biUnion A, z l = (∑ r, c r) / k) ∧
      (∀ l, l ∉ Finset.univ.biUnion A → z l = y l) := by
  induction N with
  | zero =>
    intro A y c hA _ _
    have hA0 : ∀ r, A r = ∅ := fun r => Finset.card_eq_zero.mp (hA r)
    refine ⟨y, Relation.ReflTransGen.refl, ?_, fun _ _ => rfl⟩
    intro l hl
    obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hl
    rw [hA0 r] at hr
    exact absurd hr (Finset.notMem_empty l)
  | succ N ih =>
    intro A y c hA hdis hy
    have hne : ∀ r, (A r).Nonempty := fun r => Finset.card_pos.mp (by rw [hA r]; omega)
    let f : Fin k → Fin n := fun r => (hne r).choose
    have hf : ∀ r, f r ∈ A r := fun r => (hne r).choose_spec
    have hfinj : Function.Injective f := by
      intro r s hrs
      by_contra h
      exact Finset.disjoint_left.mp (hdis r s h) (hf r) (hrs ▸ hf s)
    let S : Finset (Fin n) := Finset.univ.image f
    have hS : S.card = k := by
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    have hsumS : ∑ j ∈ S, y j = ∑ r, c r := by
      rw [Finset.sum_image (fun r _ s _ h => hfinj h)]
      exact Finset.sum_congr rfl (fun r _ => hy r (f r) (hf r))
    let y1 : Fin n → ℚ := fun l => if l ∈ S then (∑ j ∈ S, y j) / k else y l
    have hmove : Move k y y1 := ⟨S, hS, rfl⟩
    have hy1in : ∀ l ∈ S, y1 l = (∑ r, c r) / k := by
      intro l hl; simp only [y1, hl, ↓reduceIte, hsumS]
    have hy1out : ∀ l, l ∉ S → y1 l = y l := by
      intro l hl; simp only [y1, hl, ↓reduceIte]
    let A' : Fin k → Finset (Fin n) := fun r => (A r).erase (f r)
    have hA' : ∀ r, (A' r).card = N := by
      intro r; simp only [A']; rw [Finset.card_erase_of_mem (hf r), hA r]; omega
    have hdis' : ∀ r s, r ≠ s → Disjoint (A' r) (A' s) := fun r s h =>
      Finset.disjoint_of_subset_left (Finset.erase_subset _ _)
        (Finset.disjoint_of_subset_right (Finset.erase_subset _ _) (hdis r s h))
    have hnotS : ∀ r, ∀ l ∈ A' r, l ∉ S := by
      intro r l hl hlS
      obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hlS
      rw [Finset.mem_erase] at hl
      by_cases hrs : r = s
      · subst hrs; exact hl.1 rfl
      · exact Finset.disjoint_left.mp (hdis r s hrs) hl.2 (hf s)
    obtain ⟨z, hz, hzin, hzout⟩ := ih A' y1 c hA' hdis'
      (fun r l hl => by rw [hy1out l (hnotS r l hl)]; exact hy r l (Finset.mem_of_mem_erase hl))
    refine ⟨z, Relation.ReflTransGen.head hmove hz, ?_, ?_⟩
    · intro l hl
      by_cases hl' : l ∈ Finset.univ.biUnion A'
      · exact hzin l hl'
      · rw [hzout l hl']
        apply hy1in
        obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp hl
        by_cases hlr : l = f r
        · exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hlr.symm⟩
        · exact (hl' (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _,
            show l ∈ A' r from Finset.mem_erase.mpr ⟨hlr, hr⟩⟩)).elim
    · intro l hl
      have hl1 : l ∉ Finset.univ.biUnion A' := fun h => by
        obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp h
        exact hl (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, Finset.mem_of_mem_erase hr⟩)
      rw [hzout l hl1]
      apply hy1out
      intro hlS
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hlS
      exact hl (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hf r⟩)

/-- Given a block mixer for size `M`, a set `T` of `j * M` entries splits into `j` disjoint blocks
of size `M`, each made constant (its own mean), with the rest unchanged. -/
theorem blocks_mix {n k M : ℕ}
    (hmix : ∀ (T : Finset (Fin n)) (x : Fin n → ℚ), T.card = M →
      ∃ y, Relation.ReflTransGen (Move k) x y ∧ (∀ i ∈ T, y i = (∑ j ∈ T, x j) / M) ∧
        (∀ i, i ∉ T → y i = x i)) (j : ℕ) :
    ∀ (T : Finset (Fin n)) (x : Fin n → ℚ), T.card = j * M →
      ∃ (A : Fin j → Finset (Fin n)) (y : Fin n → ℚ), Relation.ReflTransGen (Move k) x y ∧
        (∀ r, (A r).card = M) ∧ (∀ r s, r ≠ s → Disjoint (A r) (A s)) ∧
        Finset.univ.biUnion A = T ∧ (∀ r, ∀ i ∈ A r, y i = (∑ l ∈ A r, x l) / M) ∧
        (∀ i, i ∉ T → y i = x i) := by
  induction j with
  | zero =>
    intro T x hT
    rw [zero_mul, Finset.card_eq_zero] at hT
    subst hT
    refine ⟨fun r => r.elim0, x, Relation.ReflTransGen.refl, fun r => r.elim0,
      fun r => r.elim0, ?_, fun r => r.elim0, fun _ _ => rfl⟩
    ext l; simp
  | succ j ih =>
    intro T x hT
    obtain ⟨A0, hA0T, hA0⟩ := Finset.exists_subset_card_eq (s := T) (n := M)
      (by rw [hT, Nat.succ_mul]; omega)
    obtain ⟨x1, h1, h1in, h1out⟩ := hmix A0 x hA0
    have hT' : (T \ A0).card = j * M := by
      rw [Finset.card_sdiff_of_subset hA0T, hT, hA0, Nat.succ_mul]; omega
    obtain ⟨A', y, h2, hA'c, hA'd, hA'U, hA'in, hA'out⟩ := ih (T \ A0) x1 hT'
    have hA'sub : ∀ r, A' r ⊆ T \ A0 := fun r l hl =>
      hA'U ▸ Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hl⟩
    refine ⟨Fin.cons A0 A', y, h1.trans h2, ?_, ?_, ?_, ?_, ?_⟩
    · intro r
      refine Fin.cases ?_ (fun r => ?_) r
      · simpa using hA0
      · simpa using hA'c r
    · intro r s hrs
      have key : ∀ r : Fin j, Disjoint A0 (A' r) := fun r =>
        Finset.disjoint_of_subset_right (hA'sub r) Finset.disjoint_sdiff
      induction r using Fin.cases with
      | zero =>
        induction s using Fin.cases with
        | zero => exact absurd rfl hrs
        | succ s => simpa using key s
      | succ r =>
        induction s using Fin.cases with
        | zero => simpa using (key r).symm
        | succ s =>
          simp only [Fin.cons_succ]
          exact hA'd r s (fun h => hrs (h ▸ rfl))
    · ext l
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨r, _, hr⟩
        induction r using Fin.cases with
        | zero => exact hA0T (by simpa using hr)
        | succ r => exact Finset.sdiff_subset (hA'sub r (by simpa using hr))
      · intro hl
        by_cases hl0 : l ∈ A0
        · exact ⟨0, Finset.mem_univ _, by simpa using hl0⟩
        · have : l ∈ Finset.univ.biUnion A' := hA'U ▸ Finset.mem_sdiff.mpr ⟨hl, hl0⟩
          obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp this
          exact ⟨r.succ, Finset.mem_univ _, by simpa using hr⟩
    · intro r
      induction r using Fin.cases with
      | zero =>
        intro i hi
        simp only [Fin.cons_zero] at hi ⊢
        rw [hA'out i (fun h => (Finset.mem_sdiff.mp h).2 hi), h1in i hi]
      | succ r =>
        intro i hi
        simp only [Fin.cons_succ] at hi ⊢
        rw [hA'in r i hi]
        congr 1
        exact Finset.sum_congr rfl (fun l hl => h1out l (Finset.mem_sdiff.mp (hA'sub r hl)).2)
    · intro i hi
      rw [hA'out i (fun h => hi (Finset.sdiff_subset h)), h1out i (fun h => hi (hA0T h))]

/-- `k`-ary averaging makes every entry of a block of size `k ^ m` equal to the block's mean and
leaves the rest unchanged. -/
theorem block_mix {k : ℕ} (hk : 0 < k) (m : ℕ) : ∀ {n : ℕ} (T : Finset (Fin n)) (x : Fin n → ℚ),
    T.card = k ^ m →
    ∃ y, Relation.ReflTransGen (Move k) x y ∧ (∀ i ∈ T, y i = (∑ j ∈ T, x j) / (k ^ m : ℕ)) ∧
      (∀ i, i ∉ T → y i = x i) := by
  induction m with
  | zero =>
    intro n T x hT
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (by simpa using hT)
    refine ⟨x, Relation.ReflTransGen.refl, ?_, fun _ _ => rfl⟩
    intro i hi
    rw [Finset.mem_singleton] at hi
    subst hi
    simp
  | succ m ih =>
    intro n T x hT
    obtain ⟨A, y, h1, hAc, hAd, hAU, hAin, hAout⟩ :=
      blocks_mix (fun T x hT => ih T x hT) k T x (by rw [hT, pow_succ, mul_comm])
    obtain ⟨z, h2, h2in, h2out⟩ := tuple_mix (k ^ m) A y (fun r => (∑ l ∈ A r, x l) / (k ^ m : ℕ))
      hAc hAd hAin
    refine ⟨z, h1.trans h2, ?_, ?_⟩
    · intro i hi
      rw [h2in i (hAU ▸ hi), ← hAU, Finset.sum_biUnion (fun r _ s _ h => hAd r s h),
        ← Finset.sum_div, pow_succ]
      have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
      have hkm : ((k ^ m : ℕ) : ℚ) ≠ 0 := by positivity
      push_cast
      field_simp
    · intro i hi
      rw [h2out i (hAU ▸ hi), hAout i hi]

/-- For `k`-ary averaging (`k ≥ 1`), every vector of length a power of `k` is mixable. -/
theorem mixable_pow {k : ℕ} (hk : 0 < k) (m : ℕ) (x : Fin (k ^ m) → ℚ) : Mixable k x := by
  obtain ⟨y, hy, hyin, _⟩ := block_mix hk m (Finset.univ : Finset (Fin (k ^ m))) x (by simp)
  exact ⟨y, hy, fun i j => by rw [hyin i (Finset.mem_univ _), hyin j (Finset.mem_univ _)]⟩

/-- The threshold for `k = 2` is `4`. -/
theorem threshold_two : 2 + Sk 2 + 1 - delta 2 = 4 := by
  have hS : Sk 2 = 2 := by
    unfold Sk
    rw [Nat.Prime.primeFactors Nat.prime_two, Finset.sup_singleton,
      Nat.Prime.factorization_self Nat.prime_two]
    norm_num
  have hd : delta 2 = 1 := by
    unfold delta
    split_ifs with h
    · rfl
    · exact absurd ⟨2, Nat.prime_two, rfl⟩ h
  rw [hS, hd]

theorem main :
    H1 → H2 → OMA.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1.H1 := by
  intro h1 h2 k hk n hn x hx v hv hrad
  by_cases hp : ∃ m, n = k ^ m
  · obtain ⟨m, rfl⟩ := hp
    exact mixable_pow (by omega) m x
  · rcases (show k = 2 ∨ 3 ≤ k by omega) with rfl | hk3
    · rw [threshold_two] at hn
      have h4 : n ≠ 4 := fun h => hp ⟨2, h⟩
      exact h1 n (by omega) (fun m hm => hp ⟨m, hm⟩) x hx v hv hrad
    · exact h2 k hk3 n hn (fun m hm => hp ⟨m, hm⟩) x hx v hv hrad

end OMA.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1_H1_R1
