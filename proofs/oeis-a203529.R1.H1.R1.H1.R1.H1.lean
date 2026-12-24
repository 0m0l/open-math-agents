import OMAReductions.R_oeis_a203529_R1_H1_R1_H1_R1

namespace OMA.P_oeis_a203529_R1_H1_R1_H1_R1_H1

open Finset

/-! ## Part 1: Exact sum-of-quotients and pair-count identities -/

private theorem two_mul_sum_div (N q : ℕ) (hq : 0 < q) :
    2 * (∑ j ∈ range N, j / q) = q * (N / q) * (N / q - 1) + 2 * (N % q) * (N / q) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hdm := Nat.div_add_mod n q
    have hmlt := Nat.mod_lt n hq
    by_cases h : n % q + 1 < q
    · have hdiv : (n + 1) / q = n / q := by
        have h1 : n + 1 = q * (n / q) + (n % q + 1) := by omega
        rw [h1, Nat.mul_add_div hq, Nat.div_eq_of_lt h, add_zero]
      have hmod : (n + 1) % q = n % q + 1 := by
        have h1 : n + 1 = q * (n / q) + (n % q + 1) := by omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
      rw [hdiv, hmod]
      ring
    · have hmod_eq : n % q + 1 = q := by omega
      have hdiv : (n + 1) / q = n / q + 1 := by
        have h1 : n + 1 = q * (n / q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        rw [h1, Nat.mul_div_right _ hq]
      have hmod : (n + 1) % q = 0 := by
        have h1 : n + 1 = q * (n / q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        rw [h1, Nat.mul_mod_right]
      rw [hdiv, hmod]
      cases hm : n / q with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        nlinarith

private theorem sum_div4_upper_int (N : ℕ) :
    8 * ((∑ j ∈ range N, j / 4 : ℕ) : ℤ) ≤ (N : ℤ) ^ 2 - 4 * (N : ℤ) + 4 := by
  have h := two_mul_sum_div N 4 (by decide)
  have hdm := Nat.div_add_mod N 4
  have hmlt := Nat.mod_lt N (by decide : 0 < 4)
  cases hm : N / 4 with
  | zero =>
    rw [hm] at h hdm
    simp only [mul_zero, zero_mul, add_zero] at h
    have hsum : ∑ j ∈ range N, j / 4 = 0 := by omega
    rw [hsum]
    simp only [Nat.cast_zero, mul_zero]
    nlinarith [sq_nonneg ((N : ℤ) - 2)]
  | succ m =>
    rw [hm] at h hdm
    simp only [Nat.add_sub_cancel] at h
    have hZ : 2 * ((∑ j ∈ range N, j / 4 : ℕ) : ℤ) =
        4 * ((m : ℤ) + 1) * (m : ℤ) + 2 * ((N % 4 : ℕ) : ℤ) * ((m : ℤ) + 1) := by
      exact_mod_cast h
    have hNZ : (N : ℤ) = 4 * ((m : ℤ) + 1) + ((N % 4 : ℕ) : ℤ) := by
      exact_mod_cast hdm.symm
    nlinarith [sq_nonneg (((N % 4 : ℕ) : ℤ) - 2)]

private theorem sum_div8_upper_int (N : ℕ) :
    16 * ((∑ j ∈ range N, j / 8 : ℕ) : ℤ) ≤ (N : ℤ) ^ 2 - 8 * (N : ℤ) + 16 := by
  have h := two_mul_sum_div N 8 (by decide)
  have hdm := Nat.div_add_mod N 8
  have hmlt := Nat.mod_lt N (by decide : 0 < 8)
  cases hm : N / 8 with
  | zero =>
    rw [hm] at h hdm
    simp only [mul_zero, zero_mul, add_zero] at h
    have hsum : ∑ j ∈ range N, j / 8 = 0 := by omega
    rw [hsum]
    simp only [Nat.cast_zero, mul_zero]
    nlinarith [sq_nonneg ((N : ℤ) - 4)]
  | succ m =>
    rw [hm] at h hdm
    simp only [Nat.add_sub_cancel] at h
    have hZ : 2 * ((∑ j ∈ range N, j / 8 : ℕ) : ℤ) =
        8 * ((m : ℤ) + 1) * (m : ℤ) + 2 * ((N % 8 : ℕ) : ℤ) * ((m : ℤ) + 1) := by
      exact_mod_cast h
    have hNZ : (N : ℤ) = 8 * ((m : ℤ) + 1) + ((N % 8 : ℕ) : ℤ) := by
      exact_mod_cast hdm.symm
    nlinarith [sq_nonneg (((N % 8 : ℕ) : ℤ) - 4)]

private theorem card_double_pairs (q : ℕ) (s : Finset ℕ) :
    ((s ×ˢ s).filter fun z => q ∣ z.2 + z.1).card =
      2 * ((s ×ˢ s).filter fun z => z.2 < z.1 ∧ q ∣ z.2 + z.1).card +
        (s.filter fun x => q ∣ x + x).card := by
  let L := (s ×ˢ s).filter fun z => z.2 < z.1 ∧ q ∣ z.2 + z.1
  let U := (s ×ˢ s).filter fun z => z.1 < z.2 ∧ q ∣ z.2 + z.1
  let E := (s ×ˢ s).filter fun z => z.1 = z.2 ∧ q ∣ z.2 + z.1
  have hU : U = L.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [U, L, mem_filter, mem_product, mem_image, Prod.exists, Prod.swap_prod_mk,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hlt, hd⟩
      exact ⟨b, a, ⟨⟨hb, ha⟩, hlt, by simpa [Nat.add_comm] using hd⟩, rfl, rfl⟩
    · rintro ⟨_, _, ⟨⟨hb, ha⟩, hlt, hd⟩, rfl, rfl⟩
      exact ⟨⟨ha, hb⟩, hlt, by simpa [Nat.add_comm] using hd⟩
  have hE : E = (s.filter fun x => q ∣ x + x).image (fun x => (x, x)) := by
    ext ⟨a, b⟩
    simp only [E, mem_filter, mem_product, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, _⟩, rfl, hd⟩
      exact ⟨a, ⟨ha, hd⟩, rfl, rfl⟩
    · rintro ⟨x, ⟨hx, hd⟩, rfl, rfl⟩
      exact ⟨⟨hx, hx⟩, rfl, hd⟩
  have hLU : Disjoint L U := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ ha hb
    have ht := (mem_filter.mp ha).2.1
    have hu := (mem_filter.mp hb).2.1
    omega
  have hLUE : Disjoint (L ∪ U) E := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ hab he
    have hEq := (mem_filter.mp he).2.1
    rcases mem_union.mp hab with h | h
    · have ht := (mem_filter.mp h).2.1
      omega
    · have ht := (mem_filter.mp h).2.1
      omega
  have hsplit : ((s ×ˢ s).filter fun z => q ∣ z.2 + z.1) = (L ∪ U) ∪ E := by
    ext ⟨a, b⟩
    simp only [L, U, E, mem_union, mem_filter, mem_product]
    constructor
    · rintro ⟨hab, hd⟩
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact Or.inl (Or.inr ⟨hab, hlt, hd⟩)
      · exact Or.inr ⟨hab, rfl, hd⟩
      · exact Or.inl (Or.inl ⟨hab, hgt, hd⟩)
    · rintro ((⟨hab, _, hd⟩ | ⟨hab, _, hd⟩) | ⟨hab, _, hd⟩) <;> exact ⟨hab, hd⟩
  have hcardU : U.card = L.card := by
    rw [hU, Finset.card_image_of_injective _ Prod.swap_injective]
  have hcardE : E.card = (s.filter fun x => q ∣ x + x).card := by
    rw [hE, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
  rw [hsplit, Finset.card_union_of_disjoint hLUE, Finset.card_union_of_disjoint hLU,
    hcardU, hcardE, two_mul]

private theorem card_eq_sum_mod (q : ℕ) (hq : 0 < q) (s : Finset ℕ) :
    s.card = ∑ r ∈ range q, (s.filter fun a => a % q = r).card := by
  have hpart : s = (range q).biUnion (fun r => s.filter fun a => a % q = r) := by
    ext a
    simp only [mem_biUnion, mem_range, mem_filter]
    constructor
    · intro ha
      exact ⟨a % q, Nat.mod_lt a hq, ha, rfl⟩
    · rintro ⟨_, _, ha, _⟩
      exact ha
  have hdisj : Set.PairwiseDisjoint (↑(range q) : Set ℕ) (fun r => s.filter fun a => a % q = r) := by
    intro r1 _ r2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro a h1 h2
    have e1 := (mem_filter.mp h1).2
    have e2 := (mem_filter.mp h2).2
    exact hne (e1.symm.trans e2)
  conv_lhs => rw [hpart]
  exact Finset.card_biUnion hdisj

private theorem card_prod_dvd_eq_sum_mod (q : ℕ) (hq : 0 < q) (s : Finset ℕ) :
    ((s ×ˢ s).filter fun z => q ∣ z.2 + z.1).card =
      ∑ r ∈ range q,
        (s.filter fun a => a % q = r).card *
          (s.filter fun b => b % q = (q - r) % q).card := by
  have hpart :
      ((s ×ˢ s).filter fun z => q ∣ z.2 + z.1) =
        (range q).biUnion (fun r =>
          (s.filter fun a => a % q = r) ×ˢ (s.filter fun b => b % q = (q - r) % q)) := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_product, mem_biUnion, mem_range]
    constructor
    · rintro ⟨⟨ha, hb⟩, hd⟩
      refine ⟨a % q, Nat.mod_lt a hq, ⟨ha, rfl⟩, ⟨hb, ?_⟩⟩
      have h0 : (b + a) % q = 0 := Nat.mod_eq_zero_of_dvd hd
      have h1 : b % q < q := Nat.mod_lt b hq
      have h2 : a % q < q := Nat.mod_lt a hq
      have h3 : (b % q + a % q) % q = 0 := by rwa [← Nat.add_mod]
      by_cases ha0 : a % q = 0
      · rw [ha0] at h3 ⊢
        simp only [Nat.sub_zero, Nat.mod_self]
        rw [add_zero, Nat.mod_eq_of_lt h1] at h3
        exact h3
      · have hsub : (q - a % q) % q = q - a % q := Nat.mod_eq_of_lt (by omega)
        rw [hsub]
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h3
        have hk1 : k = 1 := by
          rcases k with _ | _ | k
          · simp at hk; omega
          · rfl
          · have : q * (k + 1 + 1) = q * k + 2 * q := by ring
            omega
        rw [hk1, mul_one] at hk
        omega
    · rintro ⟨r, hr, ⟨ha, hma⟩, ⟨hb, hmb⟩⟩
      refine ⟨⟨ha, hb⟩, Nat.dvd_of_mod_eq_zero ?_⟩
      rw [Nat.add_mod, hma, hmb]
      by_cases hr0 : r = 0
      · subst hr0
        simp
      · have hsub : (q - r) % q = q - r := Nat.mod_eq_of_lt (by omega)
        rw [hsub, show q - r + r = q by omega, Nat.mod_self]
  have hdisj : Set.PairwiseDisjoint (↑(range q) : Set ℕ)
      (fun r => (s.filter fun a => a % q = r) ×ˢ (s.filter fun b => b % q = (q - r) % q)) := by
    intro r1 _ r2 _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    have e1 := (mem_filter.mp (mem_product.mp h1).1).2
    have e2 := (mem_filter.mp (mem_product.mp h2).1).2
    exact hne (e1.symm.trans e2)
  rw [hpart, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun r _ => Finset.card_product _ _

private theorem mul_pred_add_self (n : ℕ) : n * (n - 1) + n = n * n := by
  cases n with
  | zero => rfl
  | succ m => simp only [Nat.add_sub_cancel]; ring

private theorem card_self_double_4 (s : Finset ℕ) :
    (s.filter fun x => 4 ∣ x + x).card =
      (s.filter fun a => a % 4 = 0).card + (s.filter fun a => a % 4 = 2).card := by
  have hu : (s.filter fun x => 4 ∣ x + x) =
      (s.filter fun a => a % 4 = 0) ∪ (s.filter fun a => a % 4 = 2) := by
    ext x
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hx, hd⟩
      have h0 : (x + x) % 4 = 0 := Nat.mod_eq_zero_of_dvd hd
      by_cases h : x % 4 = 0
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, by omega⟩
    · rintro (⟨hx, h⟩ | ⟨hx, h⟩) <;> exact ⟨hx, Nat.dvd_of_mod_eq_zero (by omega)⟩
  have hdisj : Disjoint (s.filter fun a => a % 4 = 0) (s.filter fun a => a % 4 = 2) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have e1 := (mem_filter.mp h1).2
    have e2 := (mem_filter.mp h2).2
    omega
  rw [hu, Finset.card_union_of_disjoint hdisj]

private theorem card_self_double_8 (s : Finset ℕ) :
    (s.filter fun x => 8 ∣ x + x).card =
      (s.filter fun a => a % 8 = 0).card + (s.filter fun a => a % 8 = 4).card := by
  have hu : (s.filter fun x => 8 ∣ x + x) =
      (s.filter fun a => a % 8 = 0) ∪ (s.filter fun a => a % 8 = 4) := by
    ext x
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hx, hd⟩
      have h0 : (x + x) % 8 = 0 := Nat.mod_eq_zero_of_dvd hd
      by_cases h : x % 8 = 0
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, by omega⟩
    · rintro (⟨hx, h⟩ | ⟨hx, h⟩) <;> exact ⟨hx, Nat.dvd_of_mod_eq_zero (by omega)⟩
  have hdisj : Disjoint (s.filter fun a => a % 8 = 0) (s.filter fun a => a % 8 = 4) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have e1 := (mem_filter.mp h1).2
    have e2 := (mem_filter.mp h2).2
    omega
  rw [hu, Finset.card_union_of_disjoint hdisj]

private theorem two_mul_pairs_4 (s : Finset ℕ) :
    let c := fun r => (s.filter fun a => a % 4 = r).card
    2 * ((s ×ˢ s).filter fun z => z.2 < z.1 ∧ 4 ∣ z.2 + z.1).card =
      c 0 * (c 0 - 1) + c 2 * (c 2 - 1) + 2 * c 1 * c 3 := by
  intro c
  have h1 := card_double_pairs 4 s
  have h2 := card_prod_dvd_eq_sum_mod 4 (by decide) s
  have h3 := card_self_double_4 s
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h2
  norm_num at h2
  change ((s ×ˢ s).filter fun z => 4 ∣ z.2 + z.1).card =
      c 0 * c 0 + c 1 * c 3 + c 2 * c 2 + c 3 * c 1 at h2
  change (s.filter fun x => 4 ∣ x + x).card = c 0 + c 2 at h3
  have hm0 := mul_pred_add_self (c 0)
  have hm2 := mul_pred_add_self (c 2)
  have hcomm : c 3 * c 1 = c 1 * c 3 := Nat.mul_comm _ _
  have hassoc : 2 * c 1 * c 3 = 2 * (c 1 * c 3) := by ring
  omega

private theorem two_mul_pairs_8 (s : Finset ℕ) :
    let c := fun r => (s.filter fun a => a % 8 = r).card
    2 * ((s ×ˢ s).filter fun z => z.2 < z.1 ∧ 8 ∣ z.2 + z.1).card =
      c 0 * (c 0 - 1) + c 4 * (c 4 - 1) + 2 * (c 1 * c 7 + c 2 * c 6 + c 3 * c 5) := by
  intro c
  have h1 := card_double_pairs 8 s
  have h2 := card_prod_dvd_eq_sum_mod 8 (by decide) s
  have h3 := card_self_double_8 s
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h2
  norm_num at h2
  change ((s ×ˢ s).filter fun z => 8 ∣ z.2 + z.1).card =
      c 0 * c 0 + c 1 * c 7 + c 2 * c 6 + c 3 * c 5 + c 4 * c 4 +
        c 5 * c 3 + c 6 * c 2 + c 7 * c 1 at h2
  change (s.filter fun x => 8 ∣ x + x).card = c 0 + c 4 at h3
  have hm0 := mul_pred_add_self (c 0)
  have hm4 := mul_pred_add_self (c 4)
  have hc53 : c 5 * c 3 = c 3 * c 5 := Nat.mul_comm _ _
  have hc62 : c 6 * c 2 = c 2 * c 6 := Nat.mul_comm _ _
  have hc71 : c 7 * c 1 = c 1 * c 7 := Nat.mul_comm _ _
  omega

private theorem two_mul_pairs_4_int (s : Finset ℕ) :
    let c := fun r => ((s.filter fun a => a % 4 = r).card : ℤ)
    2 * (((s ×ˢ s).filter fun z => z.2 < z.1 ∧ 4 ∣ z.2 + z.1).card : ℤ) =
      c 0 * c 0 - c 0 + (c 2 * c 2 - c 2) + 2 * c 1 * c 3 := by
  intro c
  have h := two_mul_pairs_4 s
  dsimp only at h
  have hm0 := mul_pred_add_self ((s.filter fun a => a % 4 = 0).card)
  have hm2 := mul_pred_add_self ((s.filter fun a => a % 4 = 2).card)
  have hZ := congrArg (fun n : ℕ => (n : ℤ)) h
  have h0Z := congrArg (fun n : ℕ => (n : ℤ)) hm0
  have h2Z := congrArg (fun n : ℕ => (n : ℤ)) hm2
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hZ h0Z h2Z
  dsimp only [c]
  linarith

private theorem two_mul_pairs_8_int (s : Finset ℕ) :
    let c := fun r => ((s.filter fun a => a % 8 = r).card : ℤ)
    2 * (((s ×ˢ s).filter fun z => z.2 < z.1 ∧ 8 ∣ z.2 + z.1).card : ℤ) =
      c 0 * c 0 - c 0 + (c 4 * c 4 - c 4) + 2 * (c 1 * c 7 + c 2 * c 6 + c 3 * c 5) := by
  intro c
  have h := two_mul_pairs_8 s
  dsimp only at h
  have hm0 := mul_pred_add_self ((s.filter fun a => a % 8 = 0).card)
  have hm4 := mul_pred_add_self ((s.filter fun a => a % 8 = 4).card)
  have hZ := congrArg (fun n : ℕ => (n : ℤ)) h
  have h0Z := congrArg (fun n : ℕ => (n : ℤ)) hm0
  have h4Z := congrArg (fun n : ℕ => (n : ℤ)) hm4
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hZ h0Z h4Z
  dsimp only [c]
  linarith

/-! ## Part 2: Residue-class counts and monotone interval criterion -/

private theorem Icc_succ_eq (x : ℕ) : Icc 1 (x + 1) = insert (x + 1) (Icc 1 x) := by
  ext a
  simp only [mem_Icc, mem_insert]
  omega

private theorem notMem_Icc_succ (x : ℕ) : x + 1 ∉ Icc 1 x := by
  simp only [mem_Icc]
  omega

private theorem card_Icc_mod (x q r : ℕ) (hq : 0 < q) (hr : r < q) :
    ((Icc 1 x).filter fun a => a % q = r).card =
      x / q + if 1 ≤ r ∧ r ≤ x % q then 1 else 0 := by
  induction x with
  | zero =>
    have h1 : Icc 1 0 = ∅ := by decide
    rw [h1, Finset.filter_empty, Finset.card_empty, Nat.zero_div, Nat.zero_add]
    split_ifs with h
    · exfalso; rw [Nat.zero_mod] at h; omega
    · rfl
  | succ n ih =>
    rw [Icc_succ_eq, Finset.filter_insert]
    have hnot : n + 1 ∉ (Icc 1 n).filter (fun a => a % q = r) :=
      fun h => notMem_Icc_succ n (mem_filter.mp h).1
    have hdm := Nat.div_add_mod n q
    have hmlt := Nat.mod_lt n hq
    by_cases hwrap : n % q + 1 < q
    · have hdiv : (n + 1) / q = n / q := by
        have h1 : n + 1 = q * (n / q) + (n % q + 1) := by omega
        rw [h1, Nat.mul_add_div hq, Nat.div_eq_of_lt hwrap, add_zero]
      have hmod : (n + 1) % q = n % q + 1 := by
        have h1 : n + 1 = q * (n / q) + (n % q + 1) := by omega
        rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hwrap]
      by_cases h1 : (n + 1) % q = r
      · rw [if_pos h1, Finset.card_insert_of_notMem hnot, ih, hdiv, hmod]
        split_ifs <;> omega
      · rw [if_neg h1, ih, hdiv, hmod]
        split_ifs <;> omega
    · have hmod_eq : n % q + 1 = q := by omega
      have hdiv : (n + 1) / q = n / q + 1 := by
        have h1 : n + 1 = q * (n / q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        rw [h1, Nat.mul_div_right _ hq]
      have hmod : (n + 1) % q = 0 := by
        have h1 : n + 1 = q * (n / q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
        rw [h1, Nat.mul_mod_right]
      by_cases h1 : (n + 1) % q = r
      · rw [if_pos h1, Finset.card_insert_of_notMem hnot, ih, hdiv, hmod]
        split_ifs <;> omega
      · rw [if_neg h1, ih, hdiv, hmod]
        split_ifs <;> omega

private def piMod (x q r : ℕ) : ℕ :=
  ((Icc 1 x).filter fun a => a.Prime ∧ a % q = r).card

private def piAll (x : ℕ) : ℕ :=
  ((Icc 1 x).filter Nat.Prime).card

private theorem nonprime_mod_add_piMod (x q r : ℕ) :
    (((Icc 1 x).filter fun a => ¬ a.Prime).filter fun a => a % q = r).card + piMod x q r =
      ((Icc 1 x).filter fun a => a % q = r).card := by
  have h1 : (((Icc 1 x).filter fun a => ¬ a.Prime).filter fun a => a % q = r) =
      ((Icc 1 x).filter fun a => a % q = r).filter fun a => ¬ a.Prime := by
    ext a; simp only [mem_filter]; tauto
  have h2 : ((Icc 1 x).filter fun a => a.Prime ∧ a % q = r) =
      ((Icc 1 x).filter fun a => a % q = r).filter fun a => a.Prime := by
    ext a; simp only [mem_filter]; tauto
  unfold piMod
  rw [h1, h2, Nat.add_comm]
  exact Finset.card_filter_add_card_filter_not Nat.Prime

private theorem piMod_even_zero {x q r : ℕ} (hq : q = 4 ∨ q = 8)
    (hr : r = 0 ∨ r = 4 ∨ r = 6) : piMod x q r = 0 := by
  unfold piMod
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _ ⟨hp, hmod⟩
  have h2 : 2 ∣ a := Nat.dvd_of_mod_eq_zero (by rcases hq with rfl | rfl <;> rcases hr with rfl | rfl | rfl <;> omega)
  rcases (Nat.dvd_prime hp).mp h2 with h | h
  · omega
  · subst h
    rcases hq with rfl | rfl <;> rcases hr with rfl | rfl | rfl <;> omega

private theorem piMod_two {x q : ℕ} (hx : 2 ≤ x) (hq : q = 4 ∨ q = 8) :
    piMod x q 2 = 1 := by
  unfold piMod
  have heq : ((Icc 1 x).filter fun a => a.Prime ∧ a % q = 2) = {2} := by
    ext a
    simp only [mem_filter, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨_, hp, hmod⟩
      have h2 : 2 ∣ a := Nat.dvd_of_mod_eq_zero (by rcases hq with rfl | rfl <;> omega)
      rcases (Nat.dvd_prime hp).mp h2 with h | h
      · omega
      · exact h.symm
    · rintro rfl
      refine ⟨⟨by decide, hx⟩, Nat.prime_two, ?_⟩
      rcases hq with rfl | rfl <;> decide
  rw [heq, Finset.card_singleton]

private theorem piAll_eq_one_add_odd8 {x : ℕ} (hx : 2 ≤ x) :
    piAll x = 1 + piMod x 8 1 + piMod x 8 3 + piMod x 8 5 + piMod x 8 7 := by
  unfold piAll
  have h := card_eq_sum_mod 8 (by decide) ((Icc 1 x).filter Nat.Prime)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at h
  have hfilt : ∀ r, (((Icc 1 x).filter Nat.Prime).filter fun a => a % 8 = r).card = piMod x 8 r := by
    intro r
    unfold piMod
    congr 1
    ext a
    simp only [mem_filter]
    tauto
  simp only [hfilt] at h
  rw [piMod_even_zero (Or.inr rfl) (Or.inl rfl),
    piMod_two hx (Or.inr rfl),
    piMod_even_zero (Or.inr rfl) (Or.inr (Or.inl rfl)),
    piMod_even_zero (Or.inr rfl) (Or.inr (Or.inr rfl))] at h
  omega

private theorem piMod4_1_eq (x : ℕ) : piMod x 4 1 = piMod x 8 1 + piMod x 8 5 := by
  unfold piMod
  have hu : ((Icc 1 x).filter fun a => a.Prime ∧ a % 4 = 1) =
      ((Icc 1 x).filter fun a => a.Prime ∧ a % 8 = 1) ∪
      ((Icc 1 x).filter fun a => a.Prime ∧ a % 8 = 5) := by
    ext a
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨ha, hp, hm⟩
      by_cases h : a % 8 = 1
      · exact Or.inl ⟨ha, hp, h⟩
      · exact Or.inr ⟨ha, hp, by omega⟩
    · rintro (⟨ha, hp, hm⟩ | ⟨ha, hp, hm⟩) <;> exact ⟨ha, hp, by omega⟩
  have hdisj : Disjoint ((Icc 1 x).filter fun a => a.Prime ∧ a % 8 = 1)
      ((Icc 1 x).filter fun a => a.Prime ∧ a % 8 = 5) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    have e1 := (mem_filter.mp h1).2.2
    have e2 := (mem_filter.mp h2).2.2
    omega
  rw [hu, Finset.card_union_of_disjoint hdisj]

private theorem piMod4_3_eq (x : ℕ) : piMod x 4 3 = piMod x 8 3 + piMod x 8 7 := by
  unfold piMod
  have hu : ((Icc 1 x).filter fun a => a.Prime ∧ a % 4 = 3) =
      ((Icc 1 x).filter fun a => a.Prime ∧ a % 8 = 3) ∪
      ((Icc 1 x).filter fun a => a.Prime ∧ a % 8 = 7) := by
    ext a
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨ha, hp, hm⟩
      by_cases h : a % 8 = 3
      · exact Or.inl ⟨ha, hp, h⟩
      · exact Or.inr ⟨ha, hp, by omega⟩
    · rintro (⟨ha, hp, hm⟩ | ⟨ha, hp, hm⟩) <;> exact ⟨ha, hp, by omega⟩
  have hdisj : Disjoint ((Icc 1 x).filter fun a => a.Prime ∧ a % 8 = 3)
      ((Icc 1 x).filter fun a => a.Prime ∧ a % 8 = 7) := by
    rw [Finset.disjoint_left]
    intro a h1 h2
    have e1 := (mem_filter.mp h1).2.2
    have e2 := (mem_filter.mp h2).2.2
    omega
  rw [hu, Finset.card_union_of_disjoint hdisj]

private theorem piMod_mono {a x q r : ℕ} (hax : a ≤ x) : piMod a q r ≤ piMod x q r := by
  unfold piMod
  apply Finset.card_le_card
  intro n hn
  simp only [mem_filter, mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, hn.1.2.trans hax⟩, hn.2⟩

private theorem piAll_mono {x b : ℕ} (hxb : x ≤ b) : piAll x ≤ piAll b := by
  unfold piAll
  apply Finset.card_le_card
  intro n hn
  simp only [mem_filter, mem_Icc] at hn ⊢
  exact ⟨⟨hn.1.1, hn.1.2.trans hxb⟩, hn.2⟩

private theorem card_nonprime_add_piAll (x : ℕ) :
    ((Icc 1 x).filter fun a => ¬ a.Prime).card + piAll x = x := by
  unfold piAll
  have h := Finset.card_filter_add_card_filter_not Nat.Prime (s := Icc 1 x)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  omega

private theorem interval_ok_4 {a b L U x : ℕ}
    (ha2 : 2 ≤ a) (hax : a ≤ x) (hxb : x ≤ b)
    (hL2 : 2 ≤ L)
    (hL1 : L ≤ piMod a 8 1) (hL3 : L ≤ piMod a 8 3)
    (hL5 : L ≤ piMod a 8 5) (hL7 : L ≤ piMod a 8 7)
    (hU : piAll b ≤ U)
    (hIneq4 : U * U + 4 * U + 4 ≤ 8 * (a / 4) + 8 * (2 * L - 1) ^ 2) :
    let s := (Icc 1 x).filter fun a => ¬ a.Prime
    (∑ j ∈ range s.card, j / 4) ≤
      ((s ×ˢ s).filter fun z => z.2 < z.1 ∧ 4 ∣ z.2 + z.1).card := by
  intro s
  have hx2 : 2 ≤ x := ha2.trans hax
  have hp1 : L ≤ piMod x 8 1 := hL1.trans (piMod_mono hax)
  have hp3 : L ≤ piMod x 8 3 := hL3.trans (piMod_mono hax)
  have hp5 : L ≤ piMod x 8 5 := hL5.trans (piMod_mono hax)
  have hp7 : L ≤ piMod x 8 7 := hL7.trans (piMod_mono hax)
  have hpiU : piAll x ≤ U := (piAll_mono hxb).trans hU
  have hpiLo : 1 + 4 * L ≤ piAll x := by
    rw [piAll_eq_one_add_odd8 hx2]; omega
  have hNs : s.card + piAll x = x := card_nonprime_add_piAll x
  set k : ℤ := ((x / 4 : ℕ) : ℤ)
  set t : ℤ := ((x % 4 : ℕ) : ℤ)
  have hxt : (x : ℤ) = 4 * k + t := by dsimp only [k, t]; exact_mod_cast (Nat.div_add_mod x 4).symm
  have ht : 0 ≤ t ∧ t ≤ 3 := by
    dsimp only [t]; have := Nat.mod_lt x (by decide : 0 < 4); omega
  set c0 : ℤ := ((s.filter fun a => a % 4 = 0).card : ℤ)
  set c1 : ℤ := ((s.filter fun a => a % 4 = 1).card : ℤ)
  set c2 : ℤ := ((s.filter fun a => a % 4 = 2).card : ℤ)
  set c3 : ℤ := ((s.filter fun a => a % 4 = 3).card : ℤ)
  set d0 : ℤ := k - c0
  set d1 : ℤ := k - c1
  set d2 : ℤ := k - c2
  set d3 : ℤ := k - c3
  set T : ℤ := 4 * k - (s.card : ℤ)
  have hNsum : (s.card : ℤ) = c0 + c1 + c2 + c3 := by
    have h := card_eq_sum_mod 4 (by decide) s
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at h
    dsimp only [c0, c1, c2, c3]
    exact_mod_cast h
  have hTsum : T = d0 + d1 + d2 + d3 := by dsimp only [T, d0, d1, d2, d3]; linarith
  have hTbounds : 0 ≤ T ∧ T ≤ (U : ℤ) := by
    have hNsZ : (s.card : ℤ) + (piAll x : ℤ) = (x : ℤ) := by exact_mod_cast hNs
    dsimp only [T]
    omega
  have hc_eq : ∀ r < 4, ((s.filter fun a => a % 4 = r).card : ℤ) + (piMod x 4 r : ℤ) =
      k + (if 1 ≤ r ∧ r ≤ x % 4 then 1 else 0) := by
    intro r hr
    have h1 := nonprime_mod_add_piMod x 4 r
    have h2 := card_Icc_mod x 4 r (by decide) hr
    rw [h2] at h1
    dsimp only [s, k]
    split_ifs at h1 ⊢ <;> exact_mod_cast h1
  have hd0 : d0 = 0 := by
    have h := hc_eq 0 (by decide)
    rw [piMod_even_zero (Or.inl rfl) (Or.inl rfl)] at h
    simp at h
    dsimp only [d0, c0]; linarith
  have hd0z : d0 ^ 2 + d0 = 0 := by rw [hd0]; norm_num
  have hd2 : d2 = 0 ∨ d2 = 1 := by
    have h := hc_eq 2 (by decide)
    rw [piMod_two hx2 (Or.inl rfl)] at h
    dsimp only [d2, c2]
    split_ifs at h <;> [left; right] <;> omega
  have hd1 : (2 * (L : ℤ) - 1) ≤ d1 := by
    have h := hc_eq 1 (by decide)
    have hp41 : 2 * L ≤ piMod x 4 1 := by rw [piMod4_1_eq]; omega
    dsimp only [d1, c1]
    split_ifs at h <;> omega
  have hd3 : (2 * (L : ℤ) - 1) ≤ d3 := by
    have h := hc_eq 3 (by decide)
    have hp43 : 2 * L ≤ piMod x 4 3 := by rw [piMod4_3_eq]; omega
    dsimp only [d3, c3]
    split_ifs at h <;> omega
  have hka : ((a / 4 : ℕ) : ℤ) ≤ k := by dsimp only [k]; exact_mod_cast Nat.div_le_div_right hax
  have hRHS := two_mul_pairs_4_int s
  dsimp only at hRHS
  have hLHS := sum_div4_upper_int s.card
  have hId : 8 * (((s ×ˢ s).filter fun z => z.2 < z.1 ∧ 4 ∣ z.2 + z.1).card : ℤ) -
      ((s.card : ℤ) ^ 2 - 4 * (s.card : ℤ) + 4) =
      8 * k + 4 * (d0 ^ 2 + d0 + d2 ^ 2 + d2 + 2 * d1 * d3) - T ^ 2 - 4 * T - 4 := by
    have hc0' : c0 = k - d0 := by dsimp only [d0]; ring
    have hc1' : c1 = k - d1 := by dsimp only [d1]; ring
    have hc2' : c2 = k - d2 := by dsimp only [d2]; ring
    have hc3' : c3 = k - d3 := by dsimp only [d3]; ring
    have hN' : (s.card : ℤ) = 4 * k - T := by dsimp only [T]; ring
    have hR4 : 2 * (((s ×ˢ s).filter fun z => z.2 < z.1 ∧ 4 ∣ z.2 + z.1).card : ℤ) =
        c0 * c0 - c0 + (c2 * c2 - c2) + 2 * c1 * c3 := by dsimp only [c0, c1, c2, c3]; exact hRHS
    have h8 : 8 * (((s ×ˢ s).filter fun z => z.2 < z.1 ∧ 4 ∣ z.2 + z.1).card : ℤ) =
        4 * (c0 * c0 - c0 + (c2 * c2 - c2) + 2 * c1 * c3) := by linarith
    rw [h8, hc0', hc1', hc2', hc3', hN', hTsum]
    ring
  have hIneq4Z : (U : ℤ) ^ 2 + 4 * (U : ℤ) + 4 ≤
      8 * ((a / 4 : ℕ) : ℤ) + 8 * (2 * (L : ℤ) - 1) ^ 2 := by
    have h2L : 1 ≤ 2 * L := by omega
    have hcast : (((2 * L - 1) ^ 2 : ℕ) : ℤ) = (2 * (L : ℤ) - 1) ^ 2 := by
      rw [Nat.cast_pow, Nat.cast_sub h2L, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have h0 : ((U * U + 4 * U + 4 : ℕ) : ℤ) ≤ ((8 * (a / 4) + 8 * (2 * L - 1) ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast hIneq4
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hcast] at h0
    rw [sq]
    linarith
  have hd2nn : 0 ≤ d2 ^ 2 + d2 := by rcases hd2 with h | h <;> rw [h] <;> norm_num
  have h2Lpos : (0 : ℤ) ≤ 2 * (L : ℤ) - 1 := by omega
  have hprod : (2 * (L : ℤ) - 1) ^ 2 ≤ d1 * d3 := by
    rw [sq]; exact mul_le_mul hd1 hd3 h2Lpos (by linarith)
  have hTsq : T ^ 2 + 4 * T ≤ (U : ℤ) ^ 2 + 4 * (U : ℤ) := by
    have h1 : T * T ≤ (U : ℤ) * (U : ℤ) := mul_le_mul hTbounds.2 hTbounds.2 hTbounds.1 (by omega)
    rw [sq, sq]; linarith
  have hfinal : 8 * ((∑ j ∈ range s.card, j / 4 : ℕ) : ℤ) ≤
      8 * (((s ×ˢ s).filter fun z => z.2 < z.1 ∧ 4 ∣ z.2 + z.1).card : ℤ) := by
    linarith
  omega

private theorem interval_ok_8 {a b L U x : ℕ}
    (ha2 : 2 ≤ a) (hax : a ≤ x) (hxb : x ≤ b)
    (hL2 : 2 ≤ L)
    (hL1 : L ≤ piMod a 8 1) (hL3 : L ≤ piMod a 8 3)
    (hL5 : L ≤ piMod a 8 5) (hL7 : L ≤ piMod a 8 7)
    (hU : piAll b ≤ U)
    (hIneq8 : U * U + 8 * U + 32 ≤ 48 * (a / 8) + 32 * (L - 1) ^ 2) :
    let s := (Icc 1 x).filter fun a => ¬ a.Prime
    (∑ j ∈ range s.card, j / 8) ≤
      ((s ×ˢ s).filter fun z => z.2 < z.1 ∧ 8 ∣ z.2 + z.1).card := by
  intro s
  have hx2 : 2 ≤ x := ha2.trans hax
  have hp1 : L ≤ piMod x 8 1 := hL1.trans (piMod_mono hax)
  have hp3 : L ≤ piMod x 8 3 := hL3.trans (piMod_mono hax)
  have hp5 : L ≤ piMod x 8 5 := hL5.trans (piMod_mono hax)
  have hp7 : L ≤ piMod x 8 7 := hL7.trans (piMod_mono hax)
  have hpiU : piAll x ≤ U := (piAll_mono hxb).trans hU
  have hpiLo : 1 + 4 * L ≤ piAll x := by
    rw [piAll_eq_one_add_odd8 hx2]; omega
  have hNs : s.card + piAll x = x := card_nonprime_add_piAll x
  set k : ℤ := ((x / 8 : ℕ) : ℤ)
  set t : ℤ := ((x % 8 : ℕ) : ℤ)
  have hxt : (x : ℤ) = 8 * k + t := by dsimp only [k, t]; exact_mod_cast (Nat.div_add_mod x 8).symm
  have ht : 0 ≤ t ∧ t ≤ 7 := by
    dsimp only [t]; have := Nat.mod_lt x (by decide : 0 < 8); omega
  set c0 : ℤ := ((s.filter fun a => a % 8 = 0).card : ℤ)
  set c1 : ℤ := ((s.filter fun a => a % 8 = 1).card : ℤ)
  set c2 : ℤ := ((s.filter fun a => a % 8 = 2).card : ℤ)
  set c3 : ℤ := ((s.filter fun a => a % 8 = 3).card : ℤ)
  set c4 : ℤ := ((s.filter fun a => a % 8 = 4).card : ℤ)
  set c5 : ℤ := ((s.filter fun a => a % 8 = 5).card : ℤ)
  set c6 : ℤ := ((s.filter fun a => a % 8 = 6).card : ℤ)
  set c7 : ℤ := ((s.filter fun a => a % 8 = 7).card : ℤ)
  set d0 : ℤ := k - c0
  set d1 : ℤ := k - c1
  set d2 : ℤ := k - c2
  set d3 : ℤ := k - c3
  set d4 : ℤ := k - c4
  set d5 : ℤ := k - c5
  set d6 : ℤ := k - c6
  set d7 : ℤ := k - c7
  set T : ℤ := 8 * k - (s.card : ℤ)
  have hNsum : (s.card : ℤ) = c0 + c1 + c2 + c3 + c4 + c5 + c6 + c7 := by
    have h := card_eq_sum_mod 8 (by decide) s
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at h
    dsimp only [c0, c1, c2, c3, c4, c5, c6, c7]
    exact_mod_cast h
  have hTsum : T = d0 + d1 + d2 + d3 + d4 + d5 + d6 + d7 := by
    dsimp only [T, d0, d1, d2, d3, d4, d5, d6, d7]; linarith
  have hTbounds : 0 ≤ T ∧ T ≤ (U : ℤ) := by
    have hNsZ : (s.card : ℤ) + (piAll x : ℤ) = (x : ℤ) := by exact_mod_cast hNs
    dsimp only [T]
    omega
  have hc_eq : ∀ r < 8, ((s.filter fun a => a % 8 = r).card : ℤ) + (piMod x 8 r : ℤ) =
      k + (if 1 ≤ r ∧ r ≤ x % 8 then 1 else 0) := by
    intro r hr
    have h1 := nonprime_mod_add_piMod x 8 r
    have h2 := card_Icc_mod x 8 r (by decide) hr
    rw [h2] at h1
    dsimp only [s, k]
    split_ifs at h1 ⊢ <;> exact_mod_cast h1
  have hd0 : d0 = 0 := by
    have h := hc_eq 0 (by decide)
    rw [piMod_even_zero (Or.inr rfl) (Or.inl rfl)] at h
    simp at h; dsimp only [d0, c0]; linarith
  have hd0z : d0 ^ 2 + d0 = 0 := by rw [hd0]; norm_num
  have hd2 : d2 = 0 ∨ d2 = 1 := by
    have h := hc_eq 2 (by decide)
    rw [piMod_two hx2 (Or.inr rfl)] at h
    dsimp only [d2, c2]; split_ifs at h <;> [left; right] <;> omega
  have hd4 : d4 = -1 ∨ d4 = 0 := by
    have h := hc_eq 4 (by decide)
    rw [piMod_even_zero (Or.inr rfl) (Or.inr (Or.inl rfl))] at h
    dsimp only [d4, c4]; split_ifs at h <;> [left; right] <;> omega
  have hd6 : d6 = -1 ∨ d6 = 0 := by
    have h := hc_eq 6 (by decide)
    rw [piMod_even_zero (Or.inr rfl) (Or.inr (Or.inr rfl))] at h
    dsimp only [d6, c6]; split_ifs at h <;> [left; right] <;> omega
  have hd1 : ((L : ℤ) - 1) ≤ d1 := by
    have h := hc_eq 1 (by decide); dsimp only [d1, c1]; split_ifs at h <;> omega
  have hd3 : ((L : ℤ) - 1) ≤ d3 := by
    have h := hc_eq 3 (by decide); dsimp only [d3, c3]; split_ifs at h <;> omega
  have hd5 : ((L : ℤ) - 1) ≤ d5 := by
    have h := hc_eq 5 (by decide); dsimp only [d5, c5]; split_ifs at h <;> omega
  have hd7 : ((L : ℤ) - 1) ≤ d7 := by
    have h := hc_eq 7 (by decide); dsimp only [d7, c7]; split_ifs at h <;> omega
  have hka : ((a / 8 : ℕ) : ℤ) ≤ k := by dsimp only [k]; exact_mod_cast Nat.div_le_div_right hax
  have hRHS := two_mul_pairs_8_int s
  dsimp only at hRHS
  have hLHS := sum_div8_upper_int s.card
  have hId : 16 * (((s ×ˢ s).filter fun z => z.2 < z.1 ∧ 8 ∣ z.2 + z.1).card : ℤ) -
      ((s.card : ℤ) ^ 2 - 8 * (s.card : ℤ) + 16) =
      48 * k + 8 * (d0 ^ 2 + d0 + d4 ^ 2 + d4 + 2 * (d1 * d7 + d2 * d6 + d3 * d5)) -
        T ^ 2 - 8 * T - 16 := by
    have hc0' : c0 = k - d0 := by dsimp only [d0]; ring
    have hc1' : c1 = k - d1 := by dsimp only [d1]; ring
    have hc2' : c2 = k - d2 := by dsimp only [d2]; ring
    have hc3' : c3 = k - d3 := by dsimp only [d3]; ring
    have hc4' : c4 = k - d4 := by dsimp only [d4]; ring
    have hc5' : c5 = k - d5 := by dsimp only [d5]; ring
    have hc6' : c6 = k - d6 := by dsimp only [d6]; ring
    have hc7' : c7 = k - d7 := by dsimp only [d7]; ring
    have hN' : (s.card : ℤ) = 8 * k - T := by dsimp only [T]; ring
    have hR8 : 2 * (((s ×ˢ s).filter fun z => z.2 < z.1 ∧ 8 ∣ z.2 + z.1).card : ℤ) =
        c0 * c0 - c0 + (c4 * c4 - c4) + 2 * (c1 * c7 + c2 * c6 + c3 * c5) := by
      dsimp only [c0, c1, c2, c3, c4, c5, c6, c7]; exact hRHS
    have h16 : 16 * (((s ×ˢ s).filter fun z => z.2 < z.1 ∧ 8 ∣ z.2 + z.1).card : ℤ) =
        8 * (c0 * c0 - c0 + (c4 * c4 - c4) + 2 * (c1 * c7 + c2 * c6 + c3 * c5)) := by linarith
    rw [h16, hc0', hc1', hc2', hc3', hc4', hc5', hc6', hc7', hN', hTsum]
    ring
  have hIneq8Z : (U : ℤ) ^ 2 + 8 * (U : ℤ) + 32 ≤
      48 * ((a / 8 : ℕ) : ℤ) + 32 * ((L : ℤ) - 1) ^ 2 := by
    have hL1' : 1 ≤ L := by omega
    have hcast : (((L - 1) ^ 2 : ℕ) : ℤ) = ((L : ℤ) - 1) ^ 2 := by
      rw [Nat.cast_pow, Nat.cast_sub hL1', Nat.cast_one]
    have h0 : ((U * U + 8 * U + 32 : ℕ) : ℤ) ≤ ((48 * (a / 8) + 32 * (L - 1) ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast hIneq8
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hcast] at h0
    rw [sq]
    linarith
  have hd4z : d4 ^ 2 + d4 = 0 := by rcases hd4 with h | h <;> rw [h] <;> norm_num
  have hd26 : -1 ≤ d2 * d6 := by
    rcases hd2 with h2 | h2 <;> rcases hd6 with h6 | h6 <;> rw [h2, h6] <;> norm_num
  have hLpos : (0 : ℤ) ≤ (L : ℤ) - 1 := by omega
  have hp17 : ((L : ℤ) - 1) ^ 2 ≤ d1 * d7 := by
    rw [sq]; exact mul_le_mul hd1 hd7 hLpos (by linarith)
  have hp35 : ((L : ℤ) - 1) ^ 2 ≤ d3 * d5 := by
    rw [sq]; exact mul_le_mul hd3 hd5 hLpos (by linarith)
  have hTsq : T ^ 2 + 8 * T ≤ (U : ℤ) ^ 2 + 8 * (U : ℤ) := by
    have h1 : T * T ≤ (U : ℤ) * (U : ℤ) := mul_le_mul hTbounds.2 hTbounds.2 hTbounds.1 (by omega)
    rw [sq, sq]; linarith
  have hfinal : 16 * ((∑ j ∈ range s.card, j / 8 : ℕ) : ℤ) ≤
      16 * (((s ×ˢ s).filter fun z => z.2 < z.1 ∧ 8 ∣ z.2 + z.1).card : ℤ) := by
    linarith
  omega

private theorem interval_ok {a b L U x q : ℕ}
    (ha2 : 2 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) (hq : q = 4 ∨ q = 8)
    (hL2 : 2 ≤ L)
    (hL1 : L ≤ piMod a 8 1) (hL3 : L ≤ piMod a 8 3)
    (hL5 : L ≤ piMod a 8 5) (hL7 : L ≤ piMod a 8 7)
    (hU : piAll b ≤ U)
    (hIneq8 : U * U + 8 * U + 32 ≤ 48 * (a / 8) + 32 * (L - 1) ^ 2)
    (hIneq4 : U * U + 4 * U + 4 ≤ 8 * (a / 4) + 8 * (2 * L - 1) ^ 2) :
    let s := (Icc 1 x).filter fun a => ¬ a.Prime
    (∑ j ∈ range s.card, j / q) ≤
      ((s ×ˢ s).filter fun z => z.2 < z.1 ∧ q ∣ z.2 + z.1).card := by
  rcases hq with rfl | rfl
  · exact interval_ok_4 ha2 hax hxb hL2 hL1 hL3 hL5 hL7 hU hIneq4
  · exact interval_ok_8 ha2 hax hxb hL2 hL1 hL3 hL5 hL7 hU hIneq8

/-! ## Part 3: Fast primality kernel via `P251` and wheel-30 prime counting -/

private def P251List : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
   89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
   173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251]

private def P251 : ℕ :=
  2142211030596954829077687840936890443696006219720306937141491956029938345596023438417506691441147341

private theorem P251_eq_prod : P251 = P251List.prod := by decide +kernel

private theorem P251List_bounds : ∀ q ∈ P251List, 0 < q ∧ q ≤ 251 := by decide +kernel

private theorem P251_dvd_of_prime :
    ∀ p : Fin 257, p.1.Prime → 7 ≤ p.1 → p.1 ∣ P251 := by
  decide +kernel

private theorem prime_dvd_list_prod {p : ℕ} (hp : p.Prime) :
    ∀ l : List ℕ, p ∣ l.prod → ∃ q ∈ l, p ∣ q
  | [], h => by
    simp only [List.prod_nil] at h
    exact absurd (Nat.le_of_dvd (by decide) h) (by have := hp.two_le; omega)
  | a :: l, h => by
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with ha | hl
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨q, hq, hd⟩ := prime_dvd_list_prod hp l hl
      exact ⟨q, List.mem_cons_of_mem a hq, hd⟩

private def gcdFuel : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | k + 1, a, b => if b == 0 then a else gcdFuel k b (a % b)

private theorem gcdFuel_eq_gcd :
    ∀ m a b : ℕ, b ≤ a → a < 2 ^ m → gcdFuel (2 * m + 1) a b = Nat.gcd a b := by
  intro m
  induction m with
  | zero =>
    intro a b hba ha
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0 hb0
    rfl
  | succ m ih =>
    intro a b hba ha
    have h2 : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [h2]
    unfold gcdFuel
    by_cases hb0 : b = 0
    · subst hb0
      simp
    · simp only [beq_iff_eq, hb0, ↓reduceIte]
      unfold gcdFuel
      by_cases hab0 : a % b = 0
      · simp only [beq_iff_eq, hab0, ↓reduceIte]
        rw [Nat.gcd_comm a b, Nat.gcd_rec, hab0, Nat.gcd_zero_left]
      · simp only [beq_iff_eq, hab0, ↓reduceIte]
        have hlt : a % b < 2 ^ m := by
          have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ']
          by_cases h2b : 2 * b ≤ a
          · have := Nat.mod_lt a (Nat.pos_of_ne_zero hb0)
            omega
          · have hsub : a % b = a - b := by
              rw [Nat.mod_eq_sub_mod hba, Nat.mod_eq_of_lt (by omega)]
            omega
        have hle : b % (a % b) ≤ a % b := (Nat.mod_lt b (Nat.pos_of_ne_zero hab0)).le
        rw [ih (a % b) (b % (a % b)) hle hlt]
        rw [Nat.gcd_comm (a % b) (b % (a % b)), ← Nat.gcd_rec (a % b) b,
          ← Nat.gcd_rec b a, Nat.gcd_comm]

private theorem isPrimeHigh_iff {n : ℕ}
    (hlo : 251 < n) (hhi : n < 66049)
    (h2 : n % 2 ≠ 0) (h3 : n % 3 ≠ 0) (h5 : n % 5 ≠ 0) :
    (gcdFuel 35 n (P251 % n) == 1) = true ↔ n.Prime := by
  have hn_pos : 0 < n := by omega
  have hmod_le : P251 % n ≤ n := (Nat.mod_lt P251 hn_pos).le
  have hlt17 : n < 2 ^ 17 := by omega
  have hgf : gcdFuel 35 n (P251 % n) = Nat.gcd P251 n := by
    have h1 := gcdFuel_eq_gcd 17 n (P251 % n) hmod_le hlt17
    rw [h1, Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
  rw [beq_iff_eq, hgf]
  constructor
  · intro hgcd
    by_contra hnp
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ n := Nat.minFac_dvd n
    have hsq : p ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hp_lt : p < 257 := by nlinarith
    have hp2 : p ≠ 2 := fun h => h2 (Nat.mod_eq_zero_of_dvd (h ▸ hpd))
    have hp3 : p ≠ 3 := fun h => h3 (Nat.mod_eq_zero_of_dvd (h ▸ hpd))
    have hp5 : p ≠ 5 := fun h => h5 (Nat.mod_eq_zero_of_dvd (h ▸ hpd))
    have hp7 : 7 ≤ p := by
      have := hp.two_le
      have h4 : p ≠ 4 := fun h => by rw [h] at hp; exact absurd hp (by decide)
      have h6 : p ≠ 6 := fun h => by rw [h] at hp; exact absurd hp (by decide)
      omega
    have hP : p ∣ P251 := P251_dvd_of_prime ⟨p, hp_lt⟩ hp hp7
    have hd1 : p ∣ 1 := hgcd ▸ Nat.dvd_gcd hP hpd
    exact absurd (Nat.le_of_dvd (by decide) hd1) (by have := hp.two_le; omega)
  · intro hp
    have hndvd : ¬ n ∣ P251 := by
      intro hd
      rw [P251_eq_prod] at hd
      obtain ⟨q, hq, hnq⟩ := prime_dvd_list_prod hp P251List hd
      obtain ⟨hq0, hq251⟩ := P251List_bounds q hq
      have := Nat.le_of_dvd hq0 hnq
      omega
    exact ((hp.coprime_iff_not_dvd.mpr hndvd).symm)

private structure P4 where
  p1 : ℕ
  p3 : ℕ
  p5 : ℕ
  p7 : ℕ
deriving DecidableEq

private def pi4 (x : ℕ) : P4 :=
  ⟨piMod x 8 1, piMod x 8 3, piMod x 8 5, piMod x 8 7⟩

private def addOne (n : ℕ) (acc : P4) : P4 :=
  if gcdFuel 35 n (P251 % n) == 1 then
    if n % 8 == 1 then ⟨acc.p1 + 1, acc.p3, acc.p5, acc.p7⟩
    else if n % 8 == 3 then ⟨acc.p1, acc.p3 + 1, acc.p5, acc.p7⟩
    else if n % 8 == 5 then ⟨acc.p1, acc.p3, acc.p5 + 1, acc.p7⟩
    else ⟨acc.p1, acc.p3, acc.p5, acc.p7 + 1⟩
  else acc

private theorem addOne_spec {n : ℕ} (acc : P4)
    (hlo : 251 < n) (hhi : n < 66049)
    (h2 : n % 2 ≠ 0) (h3 : n % 3 ≠ 0) (h5 : n % 5 ≠ 0) :
    (addOne n acc).p1 = acc.p1 + (if n.Prime ∧ n % 8 = 1 then 1 else 0) ∧
    (addOne n acc).p3 = acc.p3 + (if n.Prime ∧ n % 8 = 3 then 1 else 0) ∧
    (addOne n acc).p5 = acc.p5 + (if n.Prime ∧ n % 8 = 5 then 1 else 0) ∧
    (addOne n acc).p7 = acc.p7 + (if n.Prime ∧ n % 8 = 7 then 1 else 0) := by
  have hiff := isPrimeHigh_iff hlo hhi h2 h3 h5
  unfold addOne
  by_cases hp : n.Prime
  · have htrue : (gcdFuel 35 n (P251 % n) == 1) = true := hiff.mpr hp
    simp only [htrue, ↓reduceIte, hp, true_and]
    have hm : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
    rcases hm with h | h | h | h <;> simp [h]
  · have hfalse : (gcdFuel 35 n (P251 % n) == 1) = false := by
      cases hc : (gcdFuel 35 n (P251 % n) == 1)
      · rfl
      · exact absurd (hiff.mp hc) hp
    simp [hfalse, hp]

private def stepBlock30 (k : ℕ) (acc : P4) : P4 :=
  let b := 30 * k
  addOne (b + 29) (addOne (b + 23) (addOne (b + 19) (addOne (b + 17)
    (addOne (b + 13) (addOne (b + 11) (addOne (b + 7) (addOne (b + 1) acc)))))))

private def runBlocks : ℕ → ℕ → P4 → P4
  | 0, _, acc => acc
  | cnt + 1, k, acc => runBlocks cnt (k + 1) (stepBlock30 k acc)

private theorem piMod_succ (x r : ℕ) :
    piMod (x + 1) 8 r = piMod x 8 r + if (x + 1).Prime ∧ (x + 1) % 8 = r then 1 else 0 := by
  unfold piMod
  rw [Icc_succ_eq, Finset.filter_insert]
  have hnot : x + 1 ∉ (Icc 1 x).filter (fun a => a.Prime ∧ a % 8 = r) :=
    fun h => notMem_Icc_succ x (mem_filter.mp h).1
  split_ifs with h
  · rw [Finset.card_insert_of_notMem hnot]
  · rw [add_zero]

private theorem not_prime_of_mod235 {m : ℕ} (hm : 5 < m)
    (hd : m % 2 = 0 ∨ m % 3 = 0 ∨ m % 5 = 0) : ¬ m.Prime := by
  intro hp
  rcases hd with h | h | h
  · rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with e | e <;> omega
  · rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with e | e <;> omega
  · rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with e | e <;> omega

private theorem piMod_skip {x r : ℕ} (hx : 5 < x + 1)
    (hd : (x + 1) % 2 = 0 ∨ (x + 1) % 3 = 0 ∨ (x + 1) % 5 = 0) :
    piMod (x + 1) 8 r = piMod x 8 r := by
  rw [piMod_succ, if_neg (fun h => not_prime_of_mod235 hx hd h.1), add_zero]

private theorem piMod_step {m n r : ℕ} (h : m = n + 1) :
    piMod m 8 r = piMod n 8 r + if m.Prime ∧ m % 8 = r then 1 else 0 := by
  subst h; exact piMod_succ n r

private theorem piMod_skip_eq {m n r : ℕ} (h : m = n + 1) (hm : 5 < m)
    (hd : m % 2 = 0 ∨ m % 3 = 0 ∨ m % 5 = 0) :
    piMod m 8 r = piMod n 8 r := by
  subst h; exact piMod_skip hm hd

private theorem piMod_block30 {k r : ℕ} (hk : 13 ≤ k) :
    piMod (30 * (k + 1)) 8 r =
      piMod (30 * k) 8 r +
      (if (30 * k + 1).Prime ∧ (30 * k + 1) % 8 = r then 1 else 0) +
      (if (30 * k + 7).Prime ∧ (30 * k + 7) % 8 = r then 1 else 0) +
      (if (30 * k + 11).Prime ∧ (30 * k + 11) % 8 = r then 1 else 0) +
      (if (30 * k + 13).Prime ∧ (30 * k + 13) % 8 = r then 1 else 0) +
      (if (30 * k + 17).Prime ∧ (30 * k + 17) % 8 = r then 1 else 0) +
      (if (30 * k + 19).Prime ∧ (30 * k + 19) % 8 = r then 1 else 0) +
      (if (30 * k + 23).Prime ∧ (30 * k + 23) % 8 = r then 1 else 0) +
      (if (30 * k + 29).Prime ∧ (30 * k + 29) % 8 = r then 1 else 0) := by
  rw [piMod_skip_eq (n := 30 * k + 29) (by omega) (by omega) (Or.inl (by omega))]
  rw [piMod_step (n := 30 * k + 28) (by omega)]
  rw [piMod_skip_eq (n := 30 * k + 27) (by omega) (by omega) (Or.inl (by omega))]
  rw [piMod_skip_eq (n := 30 * k + 26) (by omega) (by omega) (Or.inr (Or.inl (by omega)))]
  rw [piMod_skip_eq (n := 30 * k + 25) (by omega) (by omega) (Or.inl (by omega))]
  rw [piMod_skip_eq (n := 30 * k + 24) (by omega) (by omega) (Or.inr (Or.inr (by omega)))]
  rw [piMod_skip_eq (n := 30 * k + 23) (by omega) (by omega) (Or.inl (by omega))]
  rw [piMod_step (n := 30 * k + 22) (by omega)]
  rw [piMod_skip_eq (n := 30 * k + 21) (by omega) (by omega) (Or.inl (by omega))]
  rw [piMod_skip_eq (n := 30 * k + 20) (by omega) (by omega) (Or.inr (Or.inl (by omega)))]
  rw [piMod_skip_eq (n := 30 * k + 19) (by omega) (by omega) (Or.inl (by omega))]
  rw [piMod_step (n := 30 * k + 18) (by omega)]
  rw [piMod_skip_eq (n := 30 * k + 17) (by omega) (by omega) (Or.inl (by omega))]
  rw [piMod_step (n := 30 * k + 16) (by omega)]
  rw [piMod_skip_eq (n := 30 * k + 15) (by omega) (by omega) (Or.inl (by omega))]
  rw [piMod_skip_eq (n := 30 * k + 14) (by omega) (by omega) (Or.inr (Or.inl (by omega)))]
  rw [piMod_skip_eq (n := 30 * k + 13) (by omega) (by omega) (Or.inl (by omega))]
  rw [piMod_step (n := 30 * k + 12) (by omega)]
  rw [piMod_skip_eq (n := 30 * k + 11) (by omega) (by omega) (Or.inl (by omega))]
  rw [piMod_step (n := 30 * k + 10) (by omega)]
  rw [piMod_skip_eq (n := 30 * k + 9) (by omega) (by omega) (Or.inl (by omega))]
  rw [piMod_skip_eq (n := 30 * k + 8) (by omega) (by omega) (Or.inr (Or.inl (by omega)))]
  rw [piMod_skip_eq (n := 30 * k + 7) (by omega) (by omega) (Or.inl (by omega))]
  rw [piMod_step (n := 30 * k + 6) (by omega)]
  rw [piMod_skip_eq (n := 30 * k + 5) (by omega) (by omega) (Or.inl (by omega))]
  rw [piMod_skip_eq (n := 30 * k + 4) (by omega) (by omega) (Or.inr (Or.inr (by omega)))]
  rw [piMod_skip_eq (n := 30 * k + 3) (by omega) (by omega) (Or.inl (by omega))]
  rw [piMod_skip_eq (n := 30 * k + 2) (by omega) (by omega) (Or.inr (Or.inl (by omega)))]
  rw [piMod_skip_eq (n := 30 * k + 1) (by omega) (by omega) (Or.inl (by omega))]
  rw [piMod_step (n := 30 * k) (by omega)]

private theorem stepBlock30_eq {k : ℕ} (hk1 : 13 ≤ k) (hk2 : k < 2185) :
    stepBlock30 k (pi4 (30 * k)) = pi4 (30 * (k + 1)) := by
  unfold stepBlock30
  dsimp only
  set v0 := pi4 (30 * k)
  set v1 := addOne (30 * k + 1) v0
  set v2 := addOne (30 * k + 7) v1
  set v3 := addOne (30 * k + 11) v2
  set v4 := addOne (30 * k + 13) v3
  set v5 := addOne (30 * k + 17) v4
  set v6 := addOne (30 * k + 19) v5
  set v7 := addOne (30 * k + 23) v6
  set v8 := addOne (30 * k + 29) v7
  have s1 := addOne_spec v0 (by omega : 251 < 30 * k + 1) (by omega) (by omega) (by omega) (by omega)
  have s7 := addOne_spec v1 (by omega : 251 < 30 * k + 7) (by omega) (by omega) (by omega) (by omega)
  have s11 := addOne_spec v2 (by omega : 251 < 30 * k + 11) (by omega) (by omega) (by omega) (by omega)
  have s13 := addOne_spec v3 (by omega : 251 < 30 * k + 13) (by omega) (by omega) (by omega) (by omega)
  have s17 := addOne_spec v4 (by omega : 251 < 30 * k + 17) (by omega) (by omega) (by omega) (by omega)
  have s19 := addOne_spec v5 (by omega : 251 < 30 * k + 19) (by omega) (by omega) (by omega) (by omega)
  have s23 := addOne_spec v6 (by omega : 251 < 30 * k + 23) (by omega) (by omega) (by omega) (by omega)
  have s29 := addOne_spec v7 (by omega : 251 < 30 * k + 29) (by omega) (by omega) (by omega) (by omega)
  change v8 = pi4 (30 * (k + 1))
  cases hv8 : v8 with
  | mk a1 a3 a5 a7 =>
    have h29' : a1 = v7.p1 + (if (30 * k + 29).Prime ∧ (30 * k + 29) % 8 = 1 then 1 else 0) ∧
        a3 = v7.p3 + (if (30 * k + 29).Prime ∧ (30 * k + 29) % 8 = 3 then 1 else 0) ∧
        a5 = v7.p5 + (if (30 * k + 29).Prime ∧ (30 * k + 29) % 8 = 5 then 1 else 0) ∧
        a7 = v7.p7 + (if (30 * k + 29).Prime ∧ (30 * k + 29) % 8 = 7 then 1 else 0) := by
      simpa [v8, hv8] using s29
    change v1.p1 = _ ∧ v1.p3 = _ ∧ v1.p5 = _ ∧ v1.p7 = _ at s1
    change v2.p1 = _ ∧ v2.p3 = _ ∧ v2.p5 = _ ∧ v2.p7 = _ at s7
    change v3.p1 = _ ∧ v3.p3 = _ ∧ v3.p5 = _ ∧ v3.p7 = _ at s11
    change v4.p1 = _ ∧ v4.p3 = _ ∧ v4.p5 = _ ∧ v4.p7 = _ at s13
    change v5.p1 = _ ∧ v5.p3 = _ ∧ v5.p5 = _ ∧ v5.p7 = _ at s17
    change v6.p1 = _ ∧ v6.p3 = _ ∧ v6.p5 = _ ∧ v6.p7 = _ at s19
    change v7.p1 = _ ∧ v7.p3 = _ ∧ v7.p5 = _ ∧ v7.p7 = _ at s23
    change P4.mk a1 a3 a5 a7 = P4.mk (piMod (30 * (k + 1)) 8 1) (piMod (30 * (k + 1)) 8 3)
      (piMod (30 * (k + 1)) 8 5) (piMod (30 * (k + 1)) 8 7)
    congr 1
    · rw [piMod_block30 hk1, h29'.1, s23.1, s19.1, s17.1, s13.1, s11.1, s7.1, s1.1]; rfl
    · rw [piMod_block30 hk1, h29'.2.1, s23.2.1, s19.2.1, s17.2.1, s13.2.1, s11.2.1, s7.2.1, s1.2.1]; rfl
    · rw [piMod_block30 hk1, h29'.2.2.1, s23.2.2.1, s19.2.2.1, s17.2.2.1, s13.2.2.1, s11.2.2.1, s7.2.2.1, s1.2.2.1]; rfl
    · rw [piMod_block30 hk1, h29'.2.2.2, s23.2.2.2, s19.2.2.2, s17.2.2.2, s13.2.2.2, s11.2.2.2, s7.2.2.2, s1.2.2.2]; rfl

private theorem runBlocks_eq : ∀ cnt k : ℕ, 13 ≤ k → k + cnt ≤ 2185 →
    runBlocks cnt k (pi4 (30 * k)) = pi4 (30 * (k + cnt)) := by
  intro cnt
  induction cnt with
  | zero =>
    intro k _ _
    simp [runBlocks]
  | succ c ih =>
    intro k hk1 hk2
    unfold runBlocks
    rw [stepBlock30_eq hk1 (by omega)]
    have h := ih (k + 1) (by omega) (by omega)
    rwa [show k + 1 + c = k + (c + 1) by omega] at h

/-! ## Part 4: Exact base case `x < 390` and `pi4 390` -/

private def isPrimeSmall (n : ℕ) : Bool :=
  decide (2 ≤ n) &&
    ([2, 3, 5, 7, 11, 13, 17, 19] : List ℕ).all (fun p => decide (n < p * p) || (n % p != 0))

private theorem isPrimeSmall_iff :
    ∀ n : Fin 391, (isPrimeSmall n.1 = true) ↔ n.1.Prime := by
  decide +kernel

private def countSmallP4 : ℕ → P4
  | 0 => ⟨0, 0, 0, 0⟩
  | n + 1 =>
    let acc := countSmallP4 n
    if isPrimeSmall (n + 1) then
      if (n + 1) % 8 == 1 then ⟨acc.p1 + 1, acc.p3, acc.p5, acc.p7⟩
      else if (n + 1) % 8 == 3 then ⟨acc.p1, acc.p3 + 1, acc.p5, acc.p7⟩
      else if (n + 1) % 8 == 5 then ⟨acc.p1, acc.p3, acc.p5 + 1, acc.p7⟩
      else if (n + 1) % 8 == 7 then ⟨acc.p1, acc.p3, acc.p5, acc.p7 + 1⟩
      else acc
    else acc

private theorem countSmallP4_eq : ∀ n : ℕ, n ≤ 390 → countSmallP4 n = pi4 n := by
  intro n
  induction n with
  | zero =>
    intro _
    simp [countSmallP4, pi4, piMod]
  | succ m ih =>
    intro hm
    have hprev := ih (by omega)
    have hiff := isPrimeSmall_iff ⟨m + 1, by omega⟩
    dsimp only [countSmallP4]
    rw [hprev]
    by_cases hp : (m + 1).Prime
    · have ht : isPrimeSmall (m + 1) = true := hiff.mpr hp
      simp only [ht, ↓reduceIte, pi4]
      by_cases h1 : (m + 1) % 8 = 1
      · simp only [beq_iff_eq, h1, ↓reduceIte, piMod_succ, hp, true_and]
        congr 1 <;> simp [h1]
      · by_cases h3 : (m + 1) % 8 = 3
        · simp only [beq_iff_eq, h1, h3, ↓reduceIte, piMod_succ, hp, true_and]
          congr 1 <;> simp [h3]
        · by_cases h5 : (m + 1) % 8 = 5
          · simp only [beq_iff_eq, h1, h3, h5, ↓reduceIte, piMod_succ, hp, true_and]
            congr 1 <;> simp [h5]
          · by_cases h7 : (m + 1) % 8 = 7
            · simp only [beq_iff_eq, h1, h3, h5, h7, ↓reduceIte, piMod_succ, hp, true_and]
              congr 1 <;> simp [h7]
            · simp only [beq_iff_eq, h1, h3, h5, h7, ↓reduceIte, piMod_succ, hp, true_and]
              congr 1 <;> simp [h1, h3, h5, h7]
    · have hf : isPrimeSmall (m + 1) = false := by
        cases hc : isPrimeSmall (m + 1)
        · rfl
        · exact absurd (hiff.mp hc) hp
      simp only [hf, Bool.false_eq_true, ↓reduceIte, pi4, piMod_succ, hp, false_and, add_zero]

private theorem pi4_390 : pi4 390 = ⟨15, 20, 21, 20⟩ := by
  rw [← countSmallP4_eq 390 le_rfl]
  decide +kernel

private structure Cnt where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ
  c7 : ℕ

private def cntStep (x : ℕ) (s : Cnt) : Cnt :=
  if isPrimeSmall x then s
  else
    match x % 8 with
    | 0 => ⟨s.c0 + 1, s.c1, s.c2, s.c3, s.c4, s.c5, s.c6, s.c7⟩
    | 1 => ⟨s.c0, s.c1 + 1, s.c2, s.c3, s.c4, s.c5, s.c6, s.c7⟩
    | 2 => ⟨s.c0, s.c1, s.c2 + 1, s.c3, s.c4, s.c5, s.c6, s.c7⟩
    | 3 => ⟨s.c0, s.c1, s.c2, s.c3 + 1, s.c4, s.c5, s.c6, s.c7⟩
    | 4 => ⟨s.c0, s.c1, s.c2, s.c3, s.c4 + 1, s.c5, s.c6, s.c7⟩
    | 5 => ⟨s.c0, s.c1, s.c2, s.c3, s.c4, s.c5 + 1, s.c6, s.c7⟩
    | 6 => ⟨s.c0, s.c1, s.c2, s.c3, s.c4, s.c5, s.c6 + 1, s.c7⟩
    | _ => ⟨s.c0, s.c1, s.c2, s.c3, s.c4, s.c5, s.c6, s.c7 + 1⟩

private def cntAt : ℕ → Cnt
  | 0 => ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  | x + 1 => cntStep (x + 1) (cntAt x)

private def cntFrom (x : ℕ) (s : Cnt) : ℕ → Cnt
  | 0 => s
  | k + 1 => cntFrom (x + 1) (cntStep (x + 1) s) k

private theorem cntFrom_cntAt (k : ℕ) : ∀ x : ℕ, cntFrom x (cntAt x) k = cntAt (x + k) := by
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    change cntFrom (x + 1) (cntAt (x + 1)) k = cntAt (x + (k + 1))
    rw [ih (x + 1)]
    congr 1; omega

private def okState (s : Cnt) : Bool :=
  let n := s.c0 + s.c1 + s.c2 + s.c3 + s.c4 + s.c5 + s.c6 + s.c7
  let d0 := s.c0 + s.c4
  let d1 := s.c1 + s.c5
  let d2 := s.c2 + s.c6
  let d3 := s.c3 + s.c7
  let m4 := n / 4
  let u4 := n % 4
  let lhs4 := 4 * m4 * (m4 - 1) + 2 * u4 * m4
  let rhs4 := d0 * (d0 - 1) + d2 * (d2 - 1) + 2 * d1 * d3
  let m8 := n / 8
  let u8 := n % 8
  let lhs8 := 8 * m8 * (m8 - 1) + 2 * u8 * m8
  let rhs8 := s.c0 * (s.c0 - 1) + s.c4 * (s.c4 - 1) +
    2 * (s.c1 * s.c7 + s.c2 * s.c6 + s.c3 * s.c5)
  decide (lhs4 ≤ rhs4) && decide (lhs8 ≤ rhs8)

private def checkAllSmall : ℕ → ℕ → Cnt → Bool
  | 0, _, _ => true
  | fuel + 1, x, s => okState s && checkAllSmall fuel (x + 1) (cntStep (x + 1) s)

private theorem checkAllSmall_sound : ∀ fuel x s,
    checkAllSmall fuel x s = true → ∀ k < fuel, okState (cntFrom x s k) = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ k hk; omega
  | succ f ih =>
    intro x s h k hk
    unfold checkAllSmall at h
    rw [Bool.and_eq_true] at h
    cases k with
    | zero => exact h.1
    | succ k' => exact ih (x + 1) (cntStep (x + 1) s) h.2 k' (by omega)

private theorem checkAllSmall_390 :
    checkAllSmall 390 0 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ = true := by
  decide +kernel

private def npMod8 (x r : ℕ) : ℕ :=
  (((Icc 1 x).filter fun a => ¬ a.Prime).filter fun a => a % 8 = r).card

private theorem npMod8_succ (x r : ℕ) :
    npMod8 (x + 1) r = npMod8 x r + if ¬ (x + 1).Prime ∧ (x + 1) % 8 = r then 1 else 0 := by
  have heq : ∀ y, npMod8 y r = ((Icc 1 y).filter fun a => ¬ a.Prime ∧ a % 8 = r).card := by
    intro y; unfold npMod8; congr 1; ext a; simp only [mem_filter]; tauto
  rw [heq (x + 1), heq x, Icc_succ_eq, Finset.filter_insert]
  have hnot : x + 1 ∉ (Icc 1 x).filter (fun a => ¬ a.Prime ∧ a % 8 = r) :=
    fun h => notMem_Icc_succ x (mem_filter.mp h).1
  split_ifs with h
  · rw [Finset.card_insert_of_notMem hnot]
  · rw [add_zero]

private theorem cntAt_spec : ∀ x : ℕ, x ≤ 390 →
    (cntAt x).c0 = npMod8 x 0 ∧ (cntAt x).c1 = npMod8 x 1 ∧
    (cntAt x).c2 = npMod8 x 2 ∧ (cntAt x).c3 = npMod8 x 3 ∧
    (cntAt x).c4 = npMod8 x 4 ∧ (cntAt x).c5 = npMod8 x 5 ∧
    (cntAt x).c6 = npMod8 x 6 ∧ (cntAt x).c7 = npMod8 x 7 := by
  intro x
  induction x with
  | zero =>
    intro _
    simp [cntAt, npMod8]
  | succ m ih =>
    intro hm
    obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := ih (by omega)
    have hiff := isPrimeSmall_iff ⟨m + 1, by omega⟩
    dsimp only [cntAt, cntStep]
    by_cases hp : (m + 1).Prime
    · have ht : isPrimeSmall (m + 1) = true := hiff.mpr hp
      simp only [ht, ↓reduceIte, npMod8_succ, hp, not_true_eq_false, false_and, add_zero]
      exact ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩
    · have hf : isPrimeSmall (m + 1) = false := by
        cases hc : isPrimeSmall (m + 1)
        · rfl
        · exact absurd (hiff.mp hc) hp
      simp only [hf, Bool.false_eq_true, ↓reduceIte, npMod8_succ, hp, not_false_eq_true, true_and]
      have hmod : (m + 1) % 8 < 8 := Nat.mod_lt _ (by decide)
      interval_cases h : (m + 1) % 8 <;>
        simp [h, e0, e1, e2, e3, e4, e5, e6, e7]

private theorem small_ok {x q : ℕ} (hx : x < 390) (hq : q = 4 ∨ q = 8) :
    let s := (Icc 1 x).filter fun a => ¬ a.Prime
    (∑ j ∈ range s.card, j / q) ≤
      ((s ×ˢ s).filter fun z => z.2 < z.1 ∧ q ∣ z.2 + z.1).card := by
  intro s
  have hok : okState (cntAt x) = true := by
    have h := checkAllSmall_sound 390 0 ⟨0, 0, 0, 0, 0, 0, 0, 0⟩ checkAllSmall_390 x hx
    rwa [show (⟨0, 0, 0, 0, 0, 0, 0, 0⟩ : Cnt) = cntAt 0 from rfl, cntFrom_cntAt, Nat.zero_add] at h
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := cntAt_spec x (by omega)
  have hscard : s.card = npMod8 x 0 + npMod8 x 1 + npMod8 x 2 + npMod8 x 3 +
      npMod8 x 4 + npMod8 x 5 + npMod8 x 6 + npMod8 x 7 := by
    have h := card_eq_sum_mod 8 (by decide) s
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one] at h
    exact h
  unfold okState at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rw [e0, e1, e2, e3, e4, e5, e6, e7] at hok
  have hsplit4 : ∀ r < 4, (s.filter fun a => a % 4 = r).card = npMod8 x r + npMod8 x (r + 4) := by
    intro r hr
    unfold npMod8
    have hu : (s.filter fun a => a % 4 = r) =
        (s.filter fun a => a % 8 = r) ∪ (s.filter fun a => a % 8 = r + 4) := by
      ext a
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨ha, hm⟩
        by_cases h8 : a % 8 = r
        · exact Or.inl ⟨ha, h8⟩
        · exact Or.inr ⟨ha, by omega⟩
      · rintro (⟨ha, hm⟩ | ⟨ha, hm⟩) <;> exact ⟨ha, by omega⟩
    have hdisj : Disjoint (s.filter fun a => a % 8 = r) (s.filter fun a => a % 8 = r + 4) := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      have a1 := (mem_filter.mp h1).2
      have a2 := (mem_filter.mp h2).2
      omega
    rw [hu, Finset.card_union_of_disjoint hdisj]
  rcases hq with rfl | rfl
  · have hL := two_mul_sum_div s.card 4 (by decide)
    have hR := two_mul_pairs_4 s
    have h4 := hok.1
    rw [← hscard] at h4
    have hs0 := hsplit4 0 (by decide)
    have hs1 := hsplit4 1 (by decide)
    have hs2 := hsplit4 2 (by decide)
    have hs3 := hsplit4 3 (by decide)
    norm_num at hs0 hs1 hs2 hs3
    rw [← hs0, ← hs1, ← hs2, ← hs3] at h4
    change 2 * ((s ×ˢ s).filter fun z => z.2 < z.1 ∧ 4 ∣ z.2 + z.1).card = _ at hR
    rw [← hL, ← hR] at h4
    omega
  · have hL := two_mul_sum_div s.card 8 (by decide)
    have hR := two_mul_pairs_8 s
    have h8 := hok.2
    rw [← hscard] at h8
    dsimp only [npMod8] at h8
    change 2 * ((s ×ˢ s).filter fun z => z.2 < z.1 ∧ 8 ∣ z.2 + z.1).card = _ at hR
    rw [← hL, ← hR] at h8
    omega

/-! ## Part 5: 21 kernel-verified wheel-30 block transitions covering `[390, 65550]` -/

private theorem chk_01 : runBlocks 1 13 ⟨15, 20, 21, 20⟩ = ⟨17, 21, 22, 20⟩ := by decide +kernel
private theorem chk_02 : runBlocks 2 14 ⟨17, 21, 22, 20⟩ = ⟨20, 23, 24, 24⟩ := by decide +kernel
private theorem chk_03 : runBlocks 4 16 ⟨20, 23, 24, 24⟩ = ⟨24, 30, 27, 27⟩ := by decide +kernel
private theorem chk_04 : runBlocks 5 20 ⟨24, 30, 27, 27⟩ = ⟨28, 36, 34, 33⟩ := by decide +kernel
private theorem chk_05 : runBlocks 6 25 ⟨28, 36, 34, 33⟩ = ⟨34, 42, 41, 40⟩ := by decide +kernel
private theorem chk_06 : runBlocks 8 31 ⟨34, 42, 41, 40⟩ = ⟨43, 49, 50, 49⟩ := by decide +kernel
private theorem chk_07 : runBlocks 12 39 ⟨43, 49, 50, 49⟩ = ⟨55, 61, 61, 63⟩ := by decide +kernel
private theorem chk_08 : runBlocks 17 51 ⟨55, 61, 61, 63⟩ = ⟨69, 80, 80, 79⟩ := by decide +kernel
private theorem chk_09 : runBlocks 21 68 ⟨69, 80, 80, 79⟩ = ⟨90, 98, 99, 98⟩ := by decide +kernel
private theorem chk_10 : runBlocks 32 89 ⟨90, 98, 99, 98⟩ = ⟨120, 130, 129, 127⟩ := by decide +kernel
private theorem chk_11 : runBlocks 48 121 ⟨120, 130, 129, 127⟩ = ⟨162, 172, 169, 173⟩ := by decide +kernel
private theorem chk_12 : runBlocks 70 169 ⟨162, 172, 169, 173⟩ = ⟨218, 230, 231, 236⟩ := by decide +kernel
private theorem chk_13 : runBlocks 96 239 ⟨218, 230, 231, 236⟩ = ⟨296, 311, 315, 310⟩ := by decide +kernel
private theorem chk_14 : runBlocks 141 335 ⟨296, 311, 315, 310⟩ = ⟨407, 421, 423, 423⟩ := by decide +kernel
private theorem chk_15 : runBlocks 203 476 ⟨407, 421, 423, 423⟩ = ⟨567, 579, 580, 575⟩ := by decide +kernel
private theorem chk_16 : runBlocks 306 679 ⟨567, 579, 580, 575⟩ = ⟨787, 807, 805, 807⟩ := by decide +kernel
private theorem chk_17 : runBlocks 215 985 ⟨787, 807, 805, 807⟩ = ⟨937, 965, 959, 962⟩ := by decide +kernel
private theorem chk_18 : runBlocks 219 1200 ⟨937, 965, 959, 962⟩ = ⟨1090, 1122, 1117, 1121⟩ := by decide +kernel
private theorem chk_19 : runBlocks 311 1419 ⟨1090, 1122, 1117, 1121⟩ = ⟨1299, 1335, 1335, 1340⟩ := by decide +kernel
private theorem chk_20 : runBlocks 314 1730 ⟨1299, 1335, 1335, 1340⟩ = ⟨1525, 1540, 1554, 1548⟩ := by decide +kernel
private theorem chk_21 : runBlocks 141 2044 ⟨1525, 1540, 1554, 1548⟩ = ⟨1615, 1636, 1643, 1650⟩ := by decide +kernel

private theorem pi4_step {a b k cnt : ℕ} {v1 v2 : P4}
    (hprev : pi4 a = v1) (hrun : runBlocks cnt k v1 = v2)
    (ha : a = 30 * k) (hb : b = 30 * (k + cnt))
    (hk1 : 13 ≤ k) (hk2 : k + cnt ≤ 2185) :
    pi4 b = v2 := by
  rw [hb, ← runBlocks_eq cnt k hk1 hk2, ← ha, hprev, hrun]

private theorem interval_from_pi4 {a b x q L U : ℕ} {va vb : P4}
    (hva : pi4 a = va) (hvb : pi4 b = vb)
    (ha2 : 2 ≤ a) (hax : a ≤ x) (hxb : x ≤ b) (hq : q = 4 ∨ q = 8)
    (hL2 : 2 ≤ L)
    (hL : L ≤ va.p1 ∧ L ≤ va.p3 ∧ L ≤ va.p5 ∧ L ≤ va.p7)
    (hU : 1 + vb.p1 + vb.p3 + vb.p5 + vb.p7 ≤ U)
    (hIneq8 : U * U + 8 * U + 32 ≤ 48 * (a / 8) + 32 * (L - 1) ^ 2)
    (hIneq4 : U * U + 4 * U + 4 ≤ 8 * (a / 4) + 8 * (2 * L - 1) ^ 2) :
    let s := (Icc 1 x).filter fun a => ¬ a.Prime
    (∑ j ∈ range s.card, j / q) ≤
      ((s ×ˢ s).filter fun z => z.2 < z.1 ∧ q ∣ z.2 + z.1).card := by
  have hp1 : piMod a 8 1 = va.p1 := congrArg P4.p1 hva
  have hp3 : piMod a 8 3 = va.p3 := congrArg P4.p3 hva
  have hp5 : piMod a 8 5 = va.p5 := congrArg P4.p5 hva
  have hp7 : piMod a 8 7 = va.p7 := congrArg P4.p7 hva
  have hbp1 : piMod b 8 1 = vb.p1 := congrArg P4.p1 hvb
  have hbp3 : piMod b 8 3 = vb.p3 := congrArg P4.p3 hvb
  have hbp5 : piMod b 8 5 = vb.p5 := congrArg P4.p5 hvb
  have hbp7 : piMod b 8 7 = vb.p7 := congrArg P4.p7 hvb
  have hpiB : piAll b = 1 + vb.p1 + vb.p3 + vb.p5 + vb.p7 := by
    rw [piAll_eq_one_add_odd8 (ha2.trans (hax.trans hxb)), hbp1, hbp3, hbp5, hbp7]
  exact interval_ok ha2 hax hxb hq hL2 (hp1 ▸ hL.1) (hp3 ▸ hL.2.1) (hp5 ▸ hL.2.2.1)
    (hp7 ▸ hL.2.2.2) (hpiB ▸ hU) hIneq8 hIneq4

private theorem main_H1 : OMA.R_oeis_a203529_R1_H1_R1_H1_R1.H1 := by
  have p00 : pi4 390 = ⟨15, 20, 21, 20⟩ := pi4_390
  have p01 : pi4 420 = ⟨17, 21, 22, 20⟩ := pi4_step p00 chk_01 rfl rfl (by decide) (by decide)
  have p02 : pi4 480 = ⟨20, 23, 24, 24⟩ := pi4_step p01 chk_02 rfl rfl (by decide) (by decide)
  have p03 : pi4 600 = ⟨24, 30, 27, 27⟩ := pi4_step p02 chk_03 rfl rfl (by decide) (by decide)
  have p04 : pi4 750 = ⟨28, 36, 34, 33⟩ := pi4_step p03 chk_04 rfl rfl (by decide) (by decide)
  have p05 : pi4 930 = ⟨34, 42, 41, 40⟩ := pi4_step p04 chk_05 rfl rfl (by decide) (by decide)
  have p06 : pi4 1170 = ⟨43, 49, 50, 49⟩ := pi4_step p05 chk_06 rfl rfl (by decide) (by decide)
  have p07 : pi4 1530 = ⟨55, 61, 61, 63⟩ := pi4_step p06 chk_07 rfl rfl (by decide) (by decide)
  have p08 : pi4 2040 = ⟨69, 80, 80, 79⟩ := pi4_step p07 chk_08 rfl rfl (by decide) (by decide)
  have p09 : pi4 2670 = ⟨90, 98, 99, 98⟩ := pi4_step p08 chk_09 rfl rfl (by decide) (by decide)
  have p10 : pi4 3630 = ⟨120, 130, 129, 127⟩ := pi4_step p09 chk_10 rfl rfl (by decide) (by decide)
  have p11 : pi4 5070 = ⟨162, 172, 169, 173⟩ := pi4_step p10 chk_11 rfl rfl (by decide) (by decide)
  have p12 : pi4 7170 = ⟨218, 230, 231, 236⟩ := pi4_step p11 chk_12 rfl rfl (by decide) (by decide)
  have p13 : pi4 10050 = ⟨296, 311, 315, 310⟩ := pi4_step p12 chk_13 rfl rfl (by decide) (by decide)
  have p14 : pi4 14280 = ⟨407, 421, 423, 423⟩ := pi4_step p13 chk_14 rfl rfl (by decide) (by decide)
  have p15 : pi4 20370 = ⟨567, 579, 580, 575⟩ := pi4_step p14 chk_15 rfl rfl (by decide) (by decide)
  have p16 : pi4 29550 = ⟨787, 807, 805, 807⟩ := pi4_step p15 chk_16 rfl rfl (by decide) (by decide)
  have p17 : pi4 36000 = ⟨937, 965, 959, 962⟩ := pi4_step p16 chk_17 rfl rfl (by decide) (by decide)
  have p18 : pi4 42570 = ⟨1090, 1122, 1117, 1121⟩ := pi4_step p17 chk_18 rfl rfl (by decide) (by decide)
  have p19 : pi4 51900 = ⟨1299, 1335, 1335, 1340⟩ := pi4_step p18 chk_19 rfl rfl (by decide) (by decide)
  have p20 : pi4 61320 = ⟨1525, 1540, 1554, 1548⟩ := pi4_step p19 chk_20 rfl rfl (by decide) (by decide)
  have p21 : pi4 65550 = ⟨1615, 1636, 1643, 1650⟩ := pi4_step p20 chk_21 rfl rfl (by decide) (by decide)
  intro x q hx hq
  by_cases h00 : x < 390
  · exact small_ok h00 hq
  by_cases h01 : x ≤ 420
  · exact interval_from_pi4 (L := 15) (U := 81) p00 p01 (by decide) (by omega) h01 hq (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h02 : x ≤ 480
  · exact interval_from_pi4 (L := 17) (U := 92) p01 p02 (by decide) (by omega) h02 hq (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h03 : x ≤ 600
  · exact interval_from_pi4 (L := 20) (U := 109) p02 p03 (by decide) (by omega) h03 hq (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h04 : x ≤ 750
  · exact interval_from_pi4 (L := 24) (U := 132) p03 p04 (by decide) (by omega) h04 hq (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h05 : x ≤ 930
  · exact interval_from_pi4 (L := 28) (U := 158) p04 p05 (by decide) (by omega) h05 hq (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h06 : x ≤ 1170
  · exact interval_from_pi4 (L := 34) (U := 192) p05 p06 (by decide) (by omega) h06 hq (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h07 : x ≤ 1530
  · exact interval_from_pi4 (L := 43) (U := 241) p06 p07 (by decide) (by omega) h07 hq (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h08 : x ≤ 2040
  · exact interval_from_pi4 (L := 55) (U := 309) p07 p08 (by decide) (by omega) h08 hq (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h09 : x ≤ 2670
  · exact interval_from_pi4 (L := 69) (U := 386) p08 p09 (by decide) (by omega) h09 hq (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h10 : x ≤ 3630
  · exact interval_from_pi4 (L := 90) (U := 507) p09 p10 (by decide) (by omega) h10 hq (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h11 : x ≤ 5070
  · exact interval_from_pi4 (L := 120) (U := 677) p10 p11 (by decide) (by omega) h11 hq (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h12 : x ≤ 7170
  · exact interval_from_pi4 (L := 162) (U := 916) p11 p12 (by decide) (by omega) h12 hq (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h13 : x ≤ 10050
  · exact interval_from_pi4 (L := 218) (U := 1233) p12 p13 (by decide) (by omega) h13 hq (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h14 : x ≤ 14280
  · exact interval_from_pi4 (L := 296) (U := 1675) p13 p14 (by decide) (by omega) h14 hq (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h15 : x ≤ 20370
  · exact interval_from_pi4 (L := 407) (U := 2302) p14 p15 (by decide) (by omega) h15 hq (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h16 : x ≤ 29550
  · exact interval_from_pi4 (L := 567) (U := 3207) p15 p16 (by decide) (by omega) h16 hq (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h17 : x ≤ 36000
  · exact interval_from_pi4 (L := 787) (U := 3824) p16 p17 (by decide) (by omega) h17 hq (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h18 : x ≤ 42570
  · exact interval_from_pi4 (L := 937) (U := 4451) p17 p18 (by decide) (by omega) h18 hq (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h19 : x ≤ 51900
  · exact interval_from_pi4 (L := 1090) (U := 5310) p18 p19 (by decide) (by omega) h19 hq (by decide) (by decide) (by decide) (by decide) (by decide)
  by_cases h20 : x ≤ 61320
  · exact interval_from_pi4 (L := 1299) (U := 6168) p19 p20 (by decide) (by omega) h20 hq (by decide) (by decide) (by decide) (by decide) (by decide)
  exact interval_from_pi4 (L := 1525) (U := 6545) p20 p21 (by decide) (by omega) (by omega) hq (by decide) (by decide) (by decide) (by decide) (by decide)

end OMA.P_oeis_a203529_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a203529_R1_H1_R1_H1_R1.H1 :=
  OMA.P_oeis_a203529_R1_H1_R1_H1_R1_H1.main_H1
