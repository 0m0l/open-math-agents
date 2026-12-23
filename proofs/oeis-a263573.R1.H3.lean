import OMAReductions.R_oeis_a263573_R1

-- Credit: @dzako, Codex with gpt-6-astra and gpt-6.1-terra.
-- Finite certificates exhaust products of the first eleven primorials below the bound.
-- Every arithmetic row is checked by kernel reduction.

namespace AreaCertificate


open Finset

noncomputable def prim (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, Nat.nth Nat.Prime i

set_option maxRecDepth 100000 in
lemma nth13 : Nat.nth Nat.Prime 5 = 13 := by
  have h := Nat.nth_count (p := Nat.Prime) (show Nat.Prime 13 by norm_num)
  have hc : Nat.count Nat.Prime 13 = 5 := by decide
  simpa only [hc] using h

set_option maxRecDepth 100000 in
lemma nth17 : Nat.nth Nat.Prime 6 = 17 := by
  have h := Nat.nth_count (p := Nat.Prime) (show Nat.Prime 17 by norm_num)
  have hc : Nat.count Nat.Prime 17 = 6 := by decide
  simpa only [hc] using h

set_option maxRecDepth 100000 in
lemma nth19 : Nat.nth Nat.Prime 7 = 19 := by
  have h := Nat.nth_count (p := Nat.Prime) (show Nat.Prime 19 by norm_num)
  have hc : Nat.count Nat.Prime 19 = 7 := by decide
  simpa only [hc] using h

set_option maxRecDepth 100000 in
lemma nth23 : Nat.nth Nat.Prime 8 = 23 := by
  have h := Nat.nth_count (p := Nat.Prime) (show Nat.Prime 23 by norm_num)
  have hc : Nat.count Nat.Prime 23 = 8 := by decide
  simpa only [hc] using h

set_option maxRecDepth 100000 in
lemma nth29 : Nat.nth Nat.Prime 9 = 29 := by
  have h := Nat.nth_count (p := Nat.Prime) (show Nat.Prime 29 by norm_num)
  have hc : Nat.count Nat.Prime 29 = 9 := by decide
  simpa only [hc] using h

set_option maxRecDepth 100000 in
lemma nth31 : Nat.nth Nat.Prime 10 = 31 := by
  have h := Nat.nth_count (p := Nat.Prime) (show Nat.Prime 31 by norm_num)
  have hc : Nat.count Nat.Prime 31 = 10 := by decide
  simpa only [hc] using h

set_option maxRecDepth 100000 in
lemma nth37 : Nat.nth Nat.Prime 11 = 37 := by
  have h := Nat.nth_count (p := Nat.Prime) (show Nat.Prime 37 by norm_num)
  have hc : Nat.count Nat.Prime 37 = 11 := by decide
  simpa only [hc] using h

set_option maxRecDepth 100000 in
lemma prim_twelve : prim 12 = 7420738134810 := by
  norm_num [prim, Finset.prod_range_succ, nth13, nth17, nth19, nth23, nth29, nth31, nth37]

set_option maxRecDepth 100000 in
lemma prim_pos (k : ℕ) : 0 < prim k := by
  unfold prim
  apply Finset.prod_pos
  intro i hi
  exact (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i).pos

set_option maxRecDepth 100000 in
lemma prim_mono : Monotone prim := by
  intro a b hab
  unfold prim
  apply Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_mono hab)
  intro i hi hnot
  exact (Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i).pos

set_option maxRecDepth 100000 in
lemma factor_le_product (s : Finset ℕ) (k : ℕ) (hk : k ∈ s) :
    prim k ≤ ∏ j ∈ s, prim j := Finset.single_le_prod' (fun i hi => prim_pos i) hk

set_option maxRecDepth 100000 in
lemma bounded_support (s : Finset ℕ) (hs : 0 ∉ s)
    (bound : (∏ j ∈ s, prim j) ≤ 401120980260) : s ⊆ Finset.Icc 1 11 := by
  intro k hk
  have hkpos : 1 ≤ k := by
    have : k ≠ 0 := by intro h; exact hs (h ▸ hk)
    omega
  have hkbound : k ≤ 11 := by
    by_contra hn
    have h12 : 12 ≤ k := by omega
    have := (prim_mono h12).trans ((factor_le_product s k hk).trans bound)
    rw [prim_twelve] at this
    omega
  exact Finset.mem_Icc.mpr ⟨hkpos, hkbound⟩

set_option maxRecDepth 100000 in
lemma finite_candidates (s : Finset ℕ) (hs : 0 ∉ s)
    (bound : (∏ j ∈ s, prim j) ≤ 401120980260) :
    (∏ j ∈ s, prim j) ∈ (Finset.Icc 1 11).powerset.image (fun t => ∏ j ∈ t, prim j) := by
  apply Finset.mem_image.mpr
  exact ⟨s, Finset.mem_powerset.mpr (bounded_support s hs bound), rfl⟩

def subproducts : List ℕ → List ℕ
  | [] => [1]
  | q :: qs => subproducts qs ++ (subproducts qs).map (q * ·)

set_option maxRecDepth 100000 in
lemma product_mem_subproducts (l : List ℕ) (s : Finset ℕ) (h : ∀ i ∈ s, i ∈ l) :
    (∏ i ∈ s, prim i) ∈ subproducts (l.map prim) := by
  induction l generalizing s with
  | nil =>
    have he : s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      simpa using h i hi
    simp [he, subproducts]
  | cons a l ih =>
    by_cases ha : a ∈ s
    · have htail : ∀ i ∈ s.erase a, i ∈ l := by
        intro i hi
        have hi' := Finset.mem_erase.mp hi
        have hl := h i hi'.2
        simp only [List.mem_cons] at hl
        exact hl.resolve_left hi'.1
      have ht := ih (s.erase a) htail
      have hp : (∏ i ∈ s, prim i) = prim a * ∏ i ∈ s.erase a, prim i := by
        rw [Finset.mul_prod_erase _ _ ha]
      simp only [List.map_cons, subproducts, List.mem_append, List.mem_map]
      exact Or.inr ⟨_, ht, hp.symm⟩
    · have htail : ∀ i ∈ s, i ∈ l := by
        intro i hi
        have hl := h i hi
        simp only [List.mem_cons] at hl
        have hne : a ≠ i := by intro e; exact ha (e ▸ hi)
        exact hl.resolve_left (Ne.symm hne)
      simp only [List.map_cons, subproducts, List.mem_append]
      exact Or.inl (ih s htail)

set_option maxRecDepth 100000 in
lemma explicit_factors : ([1,2,3,4,5,6,7,8,9,10,11] : List ℕ).map prim =
  [2,6,30,210,2310,30030,510510,9699690,223092870,6469693230,200560490130] := by
  norm_num [prim, Finset.prod_range_succ, nth13, nth17, nth19, nth23, nth29, nth31, nth37]

set_option maxRecDepth 100000 in
lemma bounded_subproducts (s : Finset ℕ) (hs : 0 ∉ s)
    (bound : (∏ j ∈ s, prim j) ≤ 401120980260) :
    (∏ j ∈ s, prim j) ∈ subproducts
      [2,6,30,210,2310,30030,510510,9699690,223092870,6469693230,200560490130] := by
  have hsub := bounded_support s hs bound
  have hm := product_mem_subproducts [1,2,3,4,5,6,7,8,9,10,11] s (by
    intro i hi
    rcases Finset.mem_Icc.mp (hsub hi) with ⟨hl, hu⟩
    interval_cases i <;> simp)
  rw [explicit_factors] at hm
  exact hm

def smallDivisors (q : ℕ) : List ℕ :=
  (List.range (q + 1)).filter fun d => decide (0 < d ∧ q % d = 0)

def allDivisors : List ℕ → List ℕ
  | [] => [1]
  | q :: qs => (smallDivisors q).flatMap fun a => (allDivisors qs).map (a * ·)

set_option maxRecDepth 100000 in
theorem mem_smallDivisors {q d : ℕ} (hq : 0 < q) (hd : d ∣ q) :
    d ∈ smallDivisors q := by
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd hq
  have hle : d ≤ q := Nat.le_of_dvd hq hd
  simp only [smallDivisors, List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨by omega, hpos, Nat.mod_eq_zero_of_dvd hd⟩

set_option maxRecDepth 100000 in
theorem mem_allDivisors {qs : List ℕ} (hp : ∀ q ∈ qs, 0 < q) {d : ℕ}
    (hd : d ∣ qs.prod) : d ∈ allDivisors qs := by
  induction qs generalizing d with
  | nil =>
    have : d = 1 := Nat.dvd_one.mp hd
    simp [allDivisors, this]
  | cons q qs ih =>
    obtain ⟨a, b, ha, hb, hab⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    have haq : a ∈ smallDivisors q := mem_smallDivisors (hp q (by simp)) ha
    have hbq : b ∈ allDivisors qs := ih (fun r hr => hp r (by simp [hr])) hb
    simp only [allDivisors, List.mem_flatMap, List.mem_map]
    exact ⟨a, haq, b, hbq, hab.symm⟩

def areaCheck (qs : List ℕ) : Bool :=
  (allDivisors qs).any fun a =>
    let b := qs.prod / a
    decide (0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧
      Nat.sqrt (a ^ 2 + b ^ 2) ^ 2 = a ^ 2 + b ^ 2)

set_option maxRecDepth 100000 in
theorem areaCheck_of_witness {qs : List ℕ} (hp : ∀ q ∈ qs, 0 < q)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hpy : a ^ 2 + b ^ 2 = c ^ 2)
    (hc : Nat.Coprime a b) (heq : qs.prod = a * b) : areaCheck qs = true := by
  have hmem : a ∈ allDivisors qs := mem_allDivisors hp (heq ▸ dvd_mul_right a b)
  have hdiv : qs.prod / a = b := by rw [heq, Nat.mul_div_right _ ha]
  apply List.any_eq_true.mpr
  refine ⟨a, hmem, ?_⟩
  simp only [hdiv, decide_eq_true_eq]
  refine ⟨ha, hb, hc, ?_⟩
  rw [hpy, Nat.sqrt_eq']


def expectedAreas : Finset ℕ := {6, 30, 60, 180, 210, 2310, 4620, 60060, 510510, 10810800, 116396280, 200560490130, 401120980260}

def fl (n : ℕ) : List ℕ := [2,3,5,7,11,13,17,19,23,29,31].map fun p => Nat.gcd (2 * n) (p ^ 40)

def validN (n : ℕ) : Bool :=
  decide ((∀ q ∈ fl n, 0 < q) ∧ (fl n).prod = 2 * n ∧
    (n ∈ expectedAreas ∨ areaCheck (fl n) = false))

def boundedProducts : List ℕ :=
  (subproducts [2,6,30,210,2310,30030,510510,9699690,223092870,6469693230,200560490130]).filter
    fun n => decide (n ≤ 401120980260)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 100000 in
theorem allValid : boundedProducts.all validN = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem nth_from_bounded_certificate (S : Set ℕ) (bound value index : ℕ)
    (listed : Finset ℕ)
    (hcert : ∀ x ≤ bound, x ∈ S ↔ x ∈ listed)
    (hvalue : value ∈ listed) (hbound : value ≤ bound)
    (hcount : (listed.filter fun x => x < value).card = index) :
    Nat.nth (fun x => x ∈ S) index = value := by
  classical
  have hmem : value ∈ S := (hcert value hbound).mpr hvalue
  have hc : Nat.count (fun x => x ∈ S) value = index := by
    rw [Nat.count_eq_card_filter_range]
    have heq : (Finset.range value).filter (fun x => x ∈ S) =
        listed.filter (fun x => x < value) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hx, hxs⟩
        exact ⟨(hcert x (by omega)).mp hxs, hx⟩
      · rintro ⟨hx, hlt⟩
        exact ⟨hlt, (hcert x (by omega)).mpr hx⟩
    rw [heq, hcount]
  rw [← hc]
  exact Nat.nth_count hmem


set_option maxRecDepth 100000 in
theorem listed_is_source (n : ℕ) (hn : n ∈ expectedAreas) :
    n ∈ OMA.S_oeis_a263573.S := by
  simp only [expectedAreas, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change OMA.S_oeis_a263573.IsArea _ ∧ OMA.S_oeis_a263573.IsPrimorialProd _
    constructor
    · exact ⟨3, 4, 5, by decide +kernel⟩
    · refine ⟨({2} : Finset ℕ), by decide, ?_⟩
      norm_num [Finset.prod_range_succ, nth13, nth17, nth19, nth23, nth29, nth31, nth37]
  · change OMA.S_oeis_a263573.IsArea _ ∧ OMA.S_oeis_a263573.IsPrimorialProd _
    constructor
    · exact ⟨5, 12, 13, by decide +kernel⟩
    · refine ⟨({3} : Finset ℕ), by decide, ?_⟩
      norm_num [Finset.prod_range_succ, nth13, nth17, nth19, nth23, nth29, nth31, nth37]
  · change OMA.S_oeis_a263573.IsArea _ ∧ OMA.S_oeis_a263573.IsPrimorialProd _
    constructor
    · exact ⟨8, 15, 17, by decide +kernel⟩
    · refine ⟨({1, 3} : Finset ℕ), by decide, ?_⟩
      norm_num [Finset.prod_range_succ, nth13, nth17, nth19, nth23, nth29, nth31, nth37]
  · change OMA.S_oeis_a263573.IsArea _ ∧ OMA.S_oeis_a263573.IsPrimorialProd _
    constructor
    · exact ⟨9, 40, 41, by decide +kernel⟩
    · refine ⟨({2, 3} : Finset ℕ), by decide, ?_⟩
      norm_num [Finset.prod_range_succ, nth13, nth17, nth19, nth23, nth29, nth31, nth37]
  · change OMA.S_oeis_a263573.IsArea _ ∧ OMA.S_oeis_a263573.IsPrimorialProd _
    constructor
    · exact ⟨12, 35, 37, by decide +kernel⟩
    · refine ⟨({4} : Finset ℕ), by decide, ?_⟩
      norm_num [Finset.prod_range_succ, nth13, nth17, nth19, nth23, nth29, nth31, nth37]
  · change OMA.S_oeis_a263573.IsArea _ ∧ OMA.S_oeis_a263573.IsPrimorialProd _
    constructor
    · exact ⟨21, 220, 221, by decide +kernel⟩
    · refine ⟨({5} : Finset ℕ), by decide, ?_⟩
      norm_num [Finset.prod_range_succ, nth13, nth17, nth19, nth23, nth29, nth31, nth37]
  · change OMA.S_oeis_a263573.IsArea _ ∧ OMA.S_oeis_a263573.IsPrimorialProd _
    constructor
    · exact ⟨88, 105, 137, by decide +kernel⟩
    · refine ⟨({1, 5} : Finset ℕ), by decide, ?_⟩
      norm_num [Finset.prod_range_succ, nth13, nth17, nth19, nth23, nth29, nth31, nth37]
  · change OMA.S_oeis_a263573.IsArea _ ∧ OMA.S_oeis_a263573.IsPrimorialProd _
    constructor
    · exact ⟨231, 520, 569, by decide +kernel⟩
    · refine ⟨({1, 6} : Finset ℕ), by decide, ?_⟩
      norm_num [Finset.prod_range_succ, nth13, nth17, nth19, nth23, nth29, nth31, nth37]
  · change OMA.S_oeis_a263573.IsArea _ ∧ OMA.S_oeis_a263573.IsPrimorialProd _
    constructor
    · exact ⟨715, 1428, 1597, by decide +kernel⟩
    · refine ⟨({7} : Finset ℕ), by decide, ?_⟩
      norm_num [Finset.prod_range_succ, nth13, nth17, nth19, nth23, nth29, nth31, nth37]
  · change OMA.S_oeis_a263573.IsArea _ ∧ OMA.S_oeis_a263573.IsPrimorialProd _
    constructor
    · exact ⟨351, 61600, 61601, by decide +kernel⟩
    · refine ⟨({1, 2, 3, 6} : Finset ℕ), by decide, ?_⟩
      norm_num [Finset.prod_range_succ, nth13, nth17, nth19, nth23, nth29, nth31, nth37]
  · change OMA.S_oeis_a263573.IsArea _ ∧ OMA.S_oeis_a263573.IsPrimorialProd _
    constructor
    · exact ⟨9945, 23408, 25433, by decide +kernel⟩
    · refine ⟨({1, 2, 8} : Finset ℕ), by decide, ?_⟩
      norm_num [Finset.prod_range_succ, nth13, nth17, nth19, nth23, nth29, nth31, nth37]
  · change OMA.S_oeis_a263573.IsArea _ ∧ OMA.S_oeis_a263573.IsPrimorialProd _
    constructor
    · exact ⟨168245, 2384148, 2390077, by decide +kernel⟩
    · refine ⟨({11} : Finset ℕ), by decide, ?_⟩
      norm_num [Finset.prod_range_succ, nth13, nth17, nth19, nth23, nth29, nth31, nth37]
  · change OMA.S_oeis_a263573.IsArea _ ∧ OMA.S_oeis_a263573.IsPrimorialProd _
    constructor
    · exact ⟨108680, 7381689, 7382489, by decide +kernel⟩
    · refine ⟨({1, 11} : Finset ℕ), by decide, ?_⟩
      norm_num [Finset.prod_range_succ, nth13, nth17, nth19, nth23, nth29, nth31, nth37]

set_option maxRecDepth 100000 in
theorem exact_bounded (n : ℕ) (hbound : n ≤ 401120980260) :
    n ∈ OMA.S_oeis_a263573.S ↔ n ∈ expectedAreas := by
  constructor
  · rintro ⟨⟨a, b, c, ha, hb, hpy, hcop, hab⟩, s, hs, heq⟩
    have hsub : n ∈ subproducts
        [2,6,30,210,2310,30030,510510,9699690,223092870,6469693230,200560490130] :=
      heq ▸ bounded_subproducts s hs (heq ▸ hbound)
    have hv := of_decide_eq_true
      (List.all_eq_true.mp allValid n (List.mem_filter.mpr ⟨hsub, by simpa using hbound⟩))
    rcases hv.2.2 with h | h
    · exact h
    · simp [areaCheck_of_witness hv.1 ha hb hpy hcop (hv.2.1.trans hab)] at h
  · exact listed_is_source n

end AreaCertificate

theorem OMA.solution : OMA.R_oeis_a263573_R1.H3 :=
  AreaCertificate.nth_from_bounded_certificate _ _ _ _ _ AreaCertificate.exact_bounded
    (by decide) le_rfl (by decide)
