import OMAStatements.S_oeis_a187235

open Equiv Equiv.Perm Finset Polynomial Nat MulAction Subgroup

namespace A187235

noncomputable def cycles {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) : ℕ :=
  OMA.S_oeis_a187235.cycleCount σ

abbrev orb {α : Type*} [DecidableEq α] (σ : Perm α) : Setoid α :=
  orbitRel (zpowers σ) α

abbrev Place (n : ℕ) : Type := OMA.S_oeis_a187235.Placement n

abbrev keeps (n : ℕ) (σ : Perm (Fin (2 * n + 1))) : Prop :=
  OMA.S_oeis_a187235.ParityPreserving n σ

/-! ### Diagonal lengths -/

def q4 (n d : ℕ) : ℕ := min (d + 1) (2 * n - 1 - d)

def rowLo (n d : ℕ) : ℕ := d - min d (n - 1)

lemma q35 {n d : ℕ} (hn : 1 ≤ n) (hd : d < n) : q4 n d = d + 1 := by
  have hle : d + 1 ≤ 2 * n - 1 - d := by omega
  simp [q4, min_eq_left hle]

lemma q32 {n d : ℕ} (hn : 1 ≤ n) (hdn : n ≤ d) (hd : d < 2 * n - 1) :
    q4 n d = 2 * n - 1 - d := by
  have hle : 2 * n - 1 - d ≤ d + 1 := by omega
  simp [q4, min_eq_right hle]



lemma q158 (n d i : ℕ) (hn : 1 ≤ n) (hd : d < 2 * n - 1) (hi : i < q4 n d) :
    rowLo n d + i < n := by
  unfold rowLo
  by_cases h : d ≤ n - 1
  · rw [q35 hn (by omega)] at hi
    rw [min_eq_left h]
    omega
  · rw [q32 hn (by omega) hd] at hi
    rw [min_eq_right (show n - 1 ≤ d by omega)]
    omega

lemma q159 (n d i : ℕ) (hn : 1 ≤ n) (hd : d < 2 * n - 1) (hi : i < q4 n d) :
    d - (rowLo n d + i) < n := by
  unfold rowLo
  by_cases h : d ≤ n - 1
  · rw [q35 hn (by omega)] at hi
    rw [min_eq_left h]
    omega
  · rw [q32 hn (by omega) hd] at hi
    rw [min_eq_right (show n - 1 ≤ d by omega)]
    omega

lemma q116 (n d i : ℕ) (hn : 1 ≤ n) (hd : d < 2 * n - 1) (hi : i < q4 n d) :
    rowLo n d + i + (d - (rowLo n d + i)) = d := by
  unfold rowLo
  by_cases h : d ≤ n - 1
  · rw [q35 hn (by omega)] at hi
    rw [min_eq_left h]
    omega
  · rw [q32 hn (by omega) hd] at hi
    rw [min_eq_right (show n - 1 ≤ d by omega)]
    omega

def squareOf {n : ℕ} (d : Fin (2 * n - 1)) (i : Fin (q4 n d.val)) : Fin n × Fin n :=
  have hn : 1 ≤ n := by have := d.isLt; omega
  (⟨rowLo n d.val + i.val, q158 n d.val i.val hn d.isLt i.isLt⟩,
    ⟨d.val - (rowLo n d.val + i.val), q159 n d.val i.val hn d.isLt i.isLt⟩)

lemma q36 {n : ℕ} (d : Fin (2 * n - 1)) (i : Fin (q4 n d.val)) :
    (squareOf d i).1.val + (squareOf d i).2.val = d.val := by
  have hn : 1 ≤ n := by have := d.isLt; omega
  simp only [squareOf, Fin.val_mk]
  exact q116 n d.val i.val hn d.isLt i.isLt


lemma q144 (n r c : ℕ) (hr : r < n) (hc : c < n) :
    r - rowLo n (r + c) < q4 n (r + c) := by
  have hd : r + c < 2 * n - 1 := by omega
  have hn : 1 ≤ n := by omega
  unfold rowLo
  by_cases h : r + c ≤ n - 1
  · rw [q35 hn (by omega), min_eq_left h]
    omega
  · rw [q32 hn (by omega) hd, min_eq_right (show n - 1 ≤ r + c by omega)]
    omega

lemma q138 (n d i : ℕ) (hn : 1 ≤ n) (hd : d < 2 * n - 1) (hi : i < q4 n d) :
    rowLo n d + i - rowLo n (rowLo n d + i + (d - (rowLo n d + i))) = i := by
  have hsum := q116 n d i hn hd hi
  unfold rowLo at hsum ⊢
  by_cases h : d ≤ n - 1
  · rw [q35 hn (by omega)] at hi
    rw [min_eq_left h] at hsum ⊢
    omega
  · rw [q32 hn (by omega) hd] at hi
    rw [min_eq_right (show n - 1 ≤ d by omega)] at hsum ⊢
    omega

lemma q164 (n r c : ℕ) (hr : r < n) (hc : c < n) :
    rowLo n (r + c) + (r - rowLo n (r + c)) = r := by
  have hd : r + c < 2 * n - 1 := by omega
  unfold rowLo
  by_cases h : r + c ≤ n - 1
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right (show n - 1 ≤ r + c by omega)]
    omega

lemma q165 (n r c : ℕ) (hr : r < n) (hc : c < n) :
    r + c - (rowLo n (r + c) + (r - rowLo n (r + c))) = c := by
  have hd : r + c < 2 * n - 1 := by omega
  unfold rowLo
  by_cases h : r + c ≤ n - 1
  · rw [min_eq_left h]
    omega
  · rw [min_eq_right (show n - 1 ≤ r + c by omega)]
    omega

def q63 {n : ℕ} (s : Fin n × Fin n) :
    Fin (q4 n (s.1.val + s.2.val)) :=
  ⟨s.1.val - rowLo n (s.1.val + s.2.val), q144 n s.1.val s.2.val s.1.isLt s.2.isLt⟩

lemma q96 {n : ℕ} (d : Fin (2 * n - 1)) (i : Fin (q4 n d.val)) :
    (q63 (squareOf d i)).val = i.val := by
  have hn : 1 ≤ n := by have := d.isLt; omega
  simp only [q63, squareOf, Fin.val_mk]
  exact q138 n d.val i.val hn d.isLt i.isLt


lemma q41 (c : ℕ) : (1 + C c * X : ℕ[X]).natDegree ≤ 1 := by
  calc
    (1 + C c * X).natDegree ≤ max (1 : ℕ[X]).natDegree (C c * X).natDegree := natDegree_add_le _ _
    _ ≤ 1 := by
      apply max_le
      · simp
      · exact (natDegree_C_mul_le c X).trans (by simp)

lemma q98 (c : ℕ) : reflect 1 (1 + C c * X : ℕ[X]) = X + C c := by
  ext i
  rw [coeff_reflect, coeff_add, coeff_add, coeff_one, coeff_C_mul, coeff_X, coeff_X, coeff_C]
  by_cases h1 : i = 1
  · subst h1
    simp [revAt_le (Nat.le_refl 1)]
  · by_cases h0 : i = 0
    · subst h0
      simp [revAt_zero]
    · have hgt : 1 < i := by omega
      have hne : 1 ≠ i := by omega
      simp [revAt_eq_self_of_lt hgt, h0, hne]

lemma q27 {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) :
    (∏ i ∈ s, (1 + C (f i) * X : ℕ[X])).natDegree ≤ s.card := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha]
    refine natDegree_mul_le.trans ?_
    calc
      (1 + C (f a) * X).natDegree + (∏ i ∈ s, (1 + C (f i) * X : ℕ[X])).natDegree
        ≤ 1 + s.card := Nat.add_le_add (q41 (f a)) ih
      _ = s.card + 1 := by omega

lemma q97 {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) :
    reflect s.card (∏ i ∈ s, (1 + C (f i) * X : ℕ[X])) =
      ∏ i ∈ s, (X + C (f i)) := by
  induction s using Finset.induction with
  | empty => simp [reflect_one]
  | insert a s ha ih =>
    rw [card_insert_of_notMem ha, add_comm, prod_insert ha, prod_insert ha,
      reflect_mul _ _ (q41 (f a)) (q27 s f),
      q98, ih]

lemma q45 (p : ℕ[X]) (a k : ℕ) :
    ((1 + C a * X) * p).coeff k =
      p.coeff k + a * (if k = 0 then 0 else p.coeff (k - 1)) := by
  have hmul : (1 + C a * X) * p = p + C a * (X * p) := by
    rw [add_mul, one_mul, mul_assoc]
  rw [hmul, coeff_add, coeff_C_mul]
  cases k with
  | zero => simp [coeff_X_mul_zero]
  | succ k => simp [coeff_X_mul, Nat.add_sub_cancel]

lemma q101 {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ) (k : ℕ) :
    (∏ i ∈ s, (1 + C (f i) * X : ℕ[X])).coeff k =
      ∑ t ∈ s.powersetCard k, ∏ i ∈ t, f i := by
  induction s using Finset.induction generalizing k with
  | empty =>
    cases k with
    | zero => simp [powersetCard_zero]
    | succ k =>
      have hempty : (∅ : Finset ι).card < k + 1 := by simp
      simp [powersetCard_eq_empty.mpr hempty, coeff_one]
  | insert a s ha ih =>
    rw [prod_insert ha]
    cases k with
    | zero =>
      rw [q45, if_pos rfl, mul_zero, add_zero, ih, powersetCard_zero]
      simp
    | succ k =>
      rw [q45, if_neg (Nat.succ_ne_zero k), Nat.succ_sub_one, ih, ih,
        powersetCard_succ_insert ha]
      have hdis : Disjoint (s.powersetCard (k + 1)) ((s.powersetCard k).image (insert a)) := by
        rw [disjoint_left]
        intro t ht him
        obtain ⟨u, hu, rfl⟩ := mem_image.mp him
        exact ha ((mem_powersetCard.mp ht).1 (mem_insert_self a u))
      rw [sum_union hdis]
      have hinj : Set.InjOn (insert a) (s.powersetCard k : Set (Finset ι)) := by
        intro u hu v hv heq
        have hau : a ∉ u := notMem_mono (mem_powersetCard.mp hu).1 ha
        have hav : a ∉ v := notMem_mono (mem_powersetCard.mp hv).1 ha
        apply congrArg (erase · a) at heq
        simpa [erase_insert hau, erase_insert hav] using heq
      rw [sum_image hinj]
      have hprod : ∀ u ∈ s.powersetCard k, ∏ i ∈ insert a u, f i = f a * ∏ i ∈ u, f i := by
        intro u hu
        exact prod_insert (notMem_mono (mem_powersetCard.mp hu).1 ha)
      rw [sum_congr rfl hprod, mul_sum, add_comm]

noncomputable def q37 (m : ℕ) : ℕ[X] := ∏ j ∈ range m, (X + C j)

lemma q104 (p : ℕ[X]) (a k : ℕ) :
    ((X + C a) * p).coeff k =
      (if k = 0 then 0 else p.coeff (k - 1)) + a * p.coeff k := by
  rw [add_mul, coeff_add, coeff_C_mul]
  cases k with
  | zero => simp [coeff_X_mul_zero]
  | succ k => simp [coeff_X_mul]

lemma q139 (m k : ℕ) : (q37 m).coeff k = stirlingFirst m k := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero => simp [q37, stirlingFirst]
    | succ k => simp [q37, stirlingFirst, coeff_one]
  | succ m ih =>
    have hr : q37 (m + 1) = (X + C m) * q37 m := by
      rw [q37, q37, prod_range_succ, mul_comm]
    rw [hr, q104]
    cases k with
    | zero =>
      rw [if_pos rfl, zero_add, ih, stirlingFirst_succ_zero]
      cases m with
      | zero => simp [stirlingFirst]
      | succ m => simp [stirlingFirst_succ_zero]
    | succ k =>
      rw [if_neg (Nat.succ_ne_zero k), Nat.succ_sub_one, ih, ih, stirlingFirst_succ_succ]
      ac_rfl

lemma q75 (m : ℕ) (hm : 1 ≤ m) :
    q37 m = X * ∏ k ∈ range (m - 1), (X + C (k + 1)) := by
  rw [show m = (m - 1) + 1 by omega, q37, prod_range_succ', mul_comm]
  simp

noncomputable def q30 (m : ℕ) : ℕ[X] := ∏ k ∈ range m, (1 + C (k + 1) * X)

lemma q79 (m : ℕ) :
    reflect m (q30 m) = ∏ k ∈ range m, (X + C (k + 1)) := by
  simpa [q30] using q97 (range m) (fun k => k + 1)

lemma q145 (n : ℕ) (hn : 1 ≤ n) :
    range (2 * n - 1) = range n ∪ (range (n - 1)).image (fun i => i + n) := by
  ext d
  simp only [mem_union, mem_range, mem_image]
  constructor
  · intro hd
    by_cases h : d < n
    · exact Or.inl h
    · exact Or.inr ⟨d - n, by omega, by omega⟩
  · rintro (hd | ⟨i, hi, rfl⟩) <;> omega

lemma q110 (n : ℕ) :
    Disjoint (range n) ((range (n - 1)).image (fun i => i + n)) := by
  rw [disjoint_left]
  intro d hd him
  simp only [mem_range, mem_image] at hd him
  obtain ⟨i, hi, rfl⟩ := him
  omega

lemma q131 (n : ℕ) (hn : 1 ≤ n) :
    (∏ d ∈ range (2 * n - 1), (1 + C (q4 n d) * X : ℕ[X])) =
      q30 n * q30 (n - 1) := by
  rw [q145 n hn, prod_union (q110 n)]
  have hlow : ∏ d ∈ range n, (1 + C (q4 n d) * X : ℕ[X]) = q30 n := by
    unfold q30
    refine prod_congr rfl fun d hd => ?_
    rw [q35 hn (mem_range.mp hd)]
  have hhigh : ∏ d ∈ (range (n - 1)).image (fun i => i + n),
      (1 + C (q4 n d) * X : ℕ[X]) = q30 (n - 1) := by
    rw [prod_image (fun i hi j hj heq => by
      have hi' : i < n - 1 := mem_range.mp hi
      have hj' : j < n - 1 := mem_range.mp hj
      omega)]
    unfold q30
    refine prod_nbij' (fun i => n - 2 - i) (fun i => n - 2 - i)
      (fun i hi => by
        have hi' : i < n - 1 := mem_range.mp hi
        simp only [mem_range]
        omega)
      (fun i hi => by
        have hi' : i < n - 1 := mem_range.mp hi
        simp only [mem_range]
        omega)
      (fun i hi => by
        have hi' : i < n - 1 := mem_range.mp hi
        omega)
      (fun i hi => by
        have hi' : i < n - 1 := mem_range.mp hi
        omega)
      (fun i hi => by
        have hi' : i < n - 1 := mem_range.mp hi
        have hlen : q4 n (i + n) = n - 1 - i := by
          have hlt : i + n < 2 * n - 1 := by omega
          rw [q32 hn (by omega) hlt]
          omega
        have hnat : n - 1 - i = n - 2 - i + 1 := by omega
        rw [hlen, hnat])
  rw [hlow, hhigh]

lemma q91 (n : ℕ) (hn : 1 ≤ n) :
    (∏ d ∈ range (2 * n - 1), (1 + C (q4 n d) * X : ℕ[X])).coeff n =
      (q37 (n + 1) * q37 n).coeff (n + 1) := by
  rw [q131 n hn]
  have hp : reflect n (q30 n) = ∏ k ∈ range n, (X + C (k + 1)) := q79 n
  have hq : reflect (n - 1) (q30 (n - 1)) =
      ∏ k ∈ range (n - 1), (X + C (k + 1)) := q79 (n - 1)
  have hdeg1 : (q30 n).natDegree ≤ n := by
    simpa [q30] using q27 (range n) (fun k => k + 1)
  have hdeg2 : (q30 (n - 1)).natDegree ≤ n - 1 := by
    simpa [q30] using q27 (range (n - 1)) (fun k => k + 1)
  have href : reflect (n + (n - 1)) (q30 n * q30 (n - 1)) =
      reflect n (q30 n) * reflect (n - 1) (q30 (n - 1)) :=
    reflect_mul _ _ hdeg1 hdeg2
  have hsum : n + (n - 1) = 2 * n - 1 := by omega
  rw [q75 (n + 1) (by omega), q75 n hn, Nat.add_sub_cancel]
  have hmul : (X * ∏ k ∈ range n, (X + C (k + 1))) *
      (X * ∏ k ∈ range (n - 1), (X + C (k + 1))) =
      X ^ 2 * (reflect n (q30 n) * reflect (n - 1) (q30 (n - 1))) := by
    rw [hp, hq]
    ring
  rw [hmul, ← href, hsum]
  have hidx : n + 1 = (n - 1) + 2 := by omega
  rw [hidx, coeff_X_pow_mul]
  have hle : n - 1 ≤ 2 * n - 1 := by omega
  rw [coeff_reflect, revAt_le hle]
  congr 1
  omega

/-! ### Placements -/

def diagOf (n : ℕ) (s : Fin n × Fin n) : Fin (2 * n - 1) :=
  ⟨s.1.val + s.2.val, by
    have := s.1.isLt
    have := s.2.isLt
    omega⟩

lemma q48 (n : ℕ) (s : Fin n × Fin n) :
    (diagOf n s).val = s.1.val + s.2.val := rfl

def q23 (n : ℕ) : Type :=
  Σ s : {s : Finset (Fin (2 * n - 1)) // s.card = n},
    ∀ d : s.1, Fin (q4 n d.1.val)

def q17 {n : ℕ} (p : q23 n) : Finset (Fin n × Fin n) :=
  p.1.1.attach.image (fun d => squareOf d.1 (p.2 d))

lemma q127 {n : ℕ} (p : q23 n) : (q17 p).card = n := by
  have hinj : Set.InjOn (fun d : p.1.1 => squareOf d.1 (p.2 d)) (p.1.1.attach : Set _) := by
    intro d _ e _ heq
    have hs := congrArg (fun s : Fin n × Fin n => s.1.val + s.2.val) heq
    simp only [q36] at hs
    ext
    exact hs
  rw [q17, Finset.card_image_of_injOn hinj, card_attach]
  exact p.1.2

lemma q99 {n : ℕ} (p : q23 n) :
    OMA.S_oeis_a187235.Nonattacking n (q17 p) := by
  intro s hs t ht hne hsum
  rw [q17, mem_image] at hs ht
  obtain ⟨d, hd, rfl⟩ := hs
  obtain ⟨e, he, rfl⟩ := ht
  have hde : d.1.val = e.1.val := by
    simpa [q36] using hsum
  have : d = e := Subtype.ext (Fin.ext hde)
  cases this
  exact hne rfl


def q26 {n : ℕ} (S : Place n) : Finset (Fin (2 * n - 1)) :=
  S.1.image (diagOf n)

lemma q140 {n : ℕ} (S : Place n) : (q26 S).card = n := by
  have hinj : Set.InjOn (diagOf n) (S.1 : Set _) := by
    intro a ha b hb hab
    have hsum : a.1.val + a.2.val = b.1.val + b.2.val := by
      simpa [diagOf, Fin.ext_iff] using hab
    by_cases hne : a = b
    · exact hne
    · exact absurd hsum (S.2.2 a ha b hb hne)
  rw [q26, Finset.card_image_of_injOn hinj]
  exact S.2.1

lemma q52 {n : ℕ} (S : Place n) (d : Fin (2 * n - 1)) (hd : d ∈ q26 S) :
    ∃! s, s ∈ S.1 ∧ diagOf n s = d := by
  rw [q26, mem_image] at hd
  obtain ⟨s, hs, hsdi⟩ := hd
  refine ⟨s, ⟨hs, hsdi⟩, ?_⟩
  intro t ht
  have hsum : t.1.val + t.2.val = s.1.val + s.2.val := by
    have h1 := congrArg Fin.val ht.2
    have h2 := congrArg Fin.val hsdi
    simp only [q48] at h1 h2
    omega
  by_cases hne : t = s
  · exact hne
  · exact absurd hsum (S.2.2 t ht.1 s hs hne)

def q2 {n : ℕ} (S : Place n) (d : {d : Fin (2 * n - 1) // d ∈ q26 S}) :
    Fin n × Fin n :=
  S.1.choose (fun s => diagOf n s = d.1) (q52 S d.1 d.2)

lemma q33 {n : ℕ} (S : Place n)
    (d : {d : Fin (2 * n - 1) // d ∈ q26 S}) :
    q2 S d ∈ S.1 ∧ diagOf n (q2 S d) = d.1 :=
  S.1.choose_spec (fun s => diagOf n s = d.1) (q52 S d.1 d.2)

lemma q54 {n : ℕ} (S : Place n)
    (d : {d : Fin (2 * n - 1) // d ∈ q26 S})
    {s : Fin n × Fin n} (hs : s ∈ S.1) (hd : diagOf n s = d.1) :
    s = q2 S d := by
  have huniq := q52 S d.1 d.2
  have hmem := q33 S d
  exact huniq.unique ⟨hs, hd⟩ hmem

def q55 {n : ℕ} (S : Place n) (d : {d : Fin (2 * n - 1) // d ∈ q26 S}) :
    Fin (q4 n d.1.val) :=
  let s := q2 S d
  have hsum : s.1.val + s.2.val = d.1.val := by
    simpa [diagOf] using congrArg Fin.val (q33 S d).2
  Fin.cast (congrArg (q4 n) hsum) (q63 s)

def q76 {n : ℕ} (S : Place n) : q23 n :=
  ⟨⟨q26 S, q140 S⟩, fun d => q55 S d⟩

def q39 {n : ℕ} (p : q23 n) : Place n :=
  ⟨q17 p, q127 p, q99 p⟩

lemma q56 {n : ℕ} (S : Place n)
    (d : {d : Fin (2 * n - 1) // d ∈ q26 S}) :
    (q55 S d).val = (q63 (q2 S d)).val := by
  simp only [q55, q63, Fin.val_cast, Fin.val_mk]

lemma q57 {n : ℕ} (S : Place n)
    (d : {d : Fin (2 * n - 1) // d ∈ q26 S}) :
    squareOf d.1 (q55 S d) = q2 S d := by
  have hsum : (q2 S d).1.val + (q2 S d).2.val = d.1.val := by
    simpa [q48] using congrArg Fin.val (q33 S d).2
  apply Prod.ext
  · apply Fin.ext
    simp only [squareOf, Fin.val_mk]
    rw [q56]
    simp only [q63, Fin.val_mk]
    rw [hsum]
    have hr := q164 n (q2 S d).1.val (q2 S d).2.val
      (q2 S d).1.isLt (q2 S d).2.isLt
    rw [hsum] at hr
    exact hr
  · apply Fin.ext
    simp only [squareOf, Fin.val_mk]
    rw [q56]
    simp only [q63, Fin.val_mk]
    rw [hsum]
    have hc := q165 n (q2 S d).1.val (q2 S d).2.val
      (q2 S d).1.isLt (q2 S d).2.isLt
    rw [hsum] at hc
    exact hc

lemma q141 {n : ℕ} (S : Place n) : q17 (q76 S) = S.1 := by
  ext x
  constructor
  · intro hx
    rw [q17, q76, mem_image] at hx
    obtain ⟨d, _, rfl⟩ := hx
    rw [q57]
    exact (q33 S d).1
  · intro hx
    let d : {d : Fin (2 * n - 1) // d ∈ q26 S} :=
      ⟨diagOf n x, by rw [q26]; exact mem_image.mpr ⟨x, hx, rfl⟩⟩
    have hxeq : x = q2 S d := q54 S d hx rfl
    rw [q17, q76]
    refine mem_image.mpr ⟨d, mem_attach _ d, ?_⟩
    rw [q57]
    exact hxeq.symm

lemma q132 {n : ℕ} (p : q23 n) : q26 (q39 p) = p.1.1 := by
  ext d
  constructor
  · intro hd
    unfold q26 at hd
    change d ∈ (q17 p).image (diagOf n) at hd
    rw [mem_image] at hd
    obtain ⟨s, hs, rfl⟩ := hd
    unfold q17 at hs
    rw [mem_image] at hs
    obtain ⟨e, _, rfl⟩ := hs
    have hval : (diagOf n (squareOf e.1 (p.2 e))).val = e.1.val := by
      simp [q48, q36]
    have : diagOf n (squareOf e.1 (p.2 e)) = e.1 := Fin.ext hval
    simpa [this] using (show e.1 ∈ p.1.1 from e.2)
  · intro hd
    unfold q26
    change d ∈ (q17 p).image (diagOf n)
    rw [mem_image]
    refine ⟨squareOf d (p.2 ⟨d, hd⟩), ?_, ?_⟩
    · unfold q17
      rw [mem_image]
      exact ⟨⟨d, hd⟩, mem_attach _ _, rfl⟩
    · apply Fin.ext
      simp [q48, q36]

lemma q117 {n : ℕ} (S : Place n) : q39 (q76 S) = S := by
  apply Subtype.ext
  simpa [q39] using q141 S

lemma q111 {n : ℕ} (p : q23 n) (d : p.1.1)
    (e : {x : Fin (2 * n - 1) // x ∈ q26 (q39 p)}) (hde : e.1 = d.1) :
    (q55 (q39 p) e).val = (p.2 d).val := by
  rw [q56]
  have hchosen : q2 (q39 p) e = squareOf d.1 (p.2 d) :=
    (q54 (q39 p) e (by
      change squareOf d.1 (p.2 d) ∈ q17 p
      unfold q17
      exact mem_image.mpr ⟨d, mem_attach _ d, rfl⟩) (by
      apply Fin.ext
      simp [q48, q36, hde])).symm
  rw [hchosen]
  exact q96 d.1 (p.2 d)

lemma q142 {n : ℕ}
    {s t : {u : Finset (Fin (2 * n - 1)) // u.card = n}} (h : s = t)
    (f : ∀ d : s.1, Fin (q4 n d.1.val))
    (d : {d : Fin (2 * n - 1) // d ∈ t.1}) :
    (Eq.rec (motive := fun x _ => ∀ e : x.1, Fin (q4 n e.1.val)) f h d).val =
      (f ⟨d.1, (congrArg Subtype.val h).symm ▸ d.2⟩).val := by
  subst h
  rfl

lemma q112 {n : ℕ} (p : q23 n) : q76 (q39 p) = p := by
  have hsub : (q76 (q39 p)).1 = p.1 := Subtype.ext (q132 p)
  apply Sigma.eq hsub
  funext d
  apply Fin.ext
  rw [q142 hsub (q76 (q39 p)).2]
  apply q111
  rfl

def q150 (n : ℕ) : Place n ≃ q23 n where
  toFun := q76
  invFun := q39
  left_inv := q117
  right_inv := q112

lemma q105 (n : ℕ) :
    ∑ s : {s : Finset (Fin (2 * n - 1)) // s.card = n}, ∏ d ∈ s.1, q4 n d.val =
      (∏ d ∈ range (2 * n - 1), (1 + C (q4 n d) * X : ℕ[X])).coeff n := by
  have hfin : (∏ i : Fin (2 * n - 1), (1 + C (q4 n i.val) * X : ℕ[X])).coeff n =
      ∑ t ∈ (univ : Finset (Fin (2 * n - 1))).powersetCard n, ∏ i ∈ t, q4 n i.val := by
    simpa using q101 (univ : Finset (Fin (2 * n - 1)))
      (fun i => q4 n i.val) n
  have hrange : ∏ i : Fin (2 * n - 1), (1 + C (q4 n i.val) * X : ℕ[X]) =
      ∏ d ∈ range (2 * n - 1), (1 + C (q4 n d) * X : ℕ[X]) := by
    simpa using Fin.prod_univ_eq_prod_range (fun i => (1 + C (q4 n i) * X : ℕ[X])) (2 * n - 1)
  rw [← hrange, hfin]
  classical
  let e : {s : Finset (Fin (2 * n - 1)) // s.card = n} ≃
      {s : Finset (Fin (2 * n - 1)) // s ∈ univ.powersetCard n} :=
    Equiv.subtypeEquivRight fun s => by
      simpa [Finset.mem_powersetCard_univ] using (Iff.rfl (s.card = n))
  rw [Fintype.sum_equiv e
    (fun s : {s : Finset (Fin (2 * n - 1)) // s.card = n} => ∏ d ∈ s.1, q4 n d.val)
    (fun s : {s : Finset (Fin (2 * n - 1)) // s ∈ univ.powersetCard n} =>
      ∏ d ∈ s.1, q4 n d.val)
    (fun s => by rfl)]
  exact Finset.sum_coe_sort ((univ : Finset (Fin (2 * n - 1))).powersetCard n)
    (fun t => ∏ d ∈ t, q4 n d.val)

lemma q118 (n : ℕ) :
    Nat.card (q23 n) =
      (∏ d ∈ range (2 * n - 1), (1 + C (q4 n d) * X : ℕ[X])).coeff n := by
  unfold q23
  rw [Nat.card_sigma]
  refine Eq.trans ?_ (q105 n)
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Nat.card_pi]
  simp only [Nat.card_fin]
  exact Finset.prod_coe_sort s.1 (fun i => q4 n i.val)

lemma q151 (n : ℕ) :
    Nat.card (Place n) =
      (∏ d ∈ range (2 * n - 1), (1 + C (q4 n d) * X : ℕ[X])).coeff n := by
  rw [Nat.card_congr (q150 n), q118]

/-! ### Cycles -/

lemma q0 {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) (a b : α) :
    orbitRel (zpowers σ) α a b ↔ σ.SameCycle a b := by
  rw [orbitRel_apply, mem_orbit_iff]
  constructor
  · rintro ⟨g, hg⟩
    rw [subgroup_smul_def, Perm.smul_def] at hg
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp g.2
    exact SameCycle.symm ⟨k, by rw [hk]; exact hg⟩
  · intro h
    obtain ⟨k, hk⟩ := h.symm
    refine ⟨⟨σ ^ k, zpow_mem_zpowers σ k⟩, ?_⟩
    rw [subgroup_smul_def, Perm.smul_def]
    exact hk

lemma cycles_eq_quot {α : Type*} [Fintype α] [DecidableEq α] (σ : Perm α) :
    cycles σ = Nat.card (Quotient (orb σ)) := rfl

lemma q152 {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (σ : Perm α) :
    0 < cycles σ := by
  rw [cycles_eq_quot]
  refine Nat.card_pos_iff.mpr ⟨?_, inferInstance⟩
  obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨Quotient.mk (orb σ) a⟩

lemma q160 {m : ℕ} (σ : Perm (Fin m)) : cycles σ ≤ m := by
  rw [cycles_eq_quot]
  simpa [Nat.card_fin] using
    Nat.card_le_card_of_surjective (Quotient.mk (orb σ)) Quotient.mk_surjective

abbrev up {m : ℕ} (i : Fin m) : Fin (m + 1) := i.castSucc

abbrev down {m : ℕ} (x : Fin (m + 1)) (hx : x ≠ Fin.last m) : Fin m := x.castPred hx

def q3 {m : ℕ} (τ : Perm (Fin m)) : Perm (Fin (m + 1)) where
  toFun x := if hx : x = Fin.last m then Fin.last m else up (τ (down x hx))
  invFun x := if hx : x = Fin.last m then Fin.last m else up (τ.symm (down x hx))
  left_inv x := by
    by_cases hx : x = Fin.last m
    · simp [hx]
    · have hy : up (τ (down x hx)) ≠ Fin.last m := Fin.castSucc_ne_last _
      simp [hx, hy, up, down, Fin.castPred_castSucc, Fin.castSucc_castPred,
        Equiv.symm_apply_apply]
  right_inv x := by
    by_cases hx : x = Fin.last m
    · simp [hx]
    · have hy : up (τ.symm (down x hx)) ≠ Fin.last m := Fin.castSucc_ne_last _
      simp [hx, hy, up, down, Fin.castPred_castSucc, Fin.castSucc_castPred,
        Equiv.apply_symm_apply]

lemma q58 {m : ℕ} (τ : Perm (Fin m)) :
    q3 τ (Fin.last m) = Fin.last m := by
  simp [q3]

lemma q92 {m : ℕ} (τ : Perm (Fin m)) (i : Fin m) :
    q3 τ (up i) = up (τ i) := by
  have hne : up i ≠ Fin.last m := Fin.castSucc_ne_last i
  simp [q3, hne, up, down, Fin.castPred_castSucc]

lemma q86 {m : ℕ} (τ : Perm (Fin m)) (k : ℕ) (a : Fin m) :
    ((q3 τ) ^ k) (up a) = up ((τ ^ k) a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [_root_.pow_succ', Perm.mul_apply, ih, q92, _root_.pow_succ', Perm.mul_apply]

lemma q146 {m : ℕ} (τ : Perm (Fin m)) :
    (q3 τ).symm = q3 τ.symm := by
  ext x
  by_cases hx : x = Fin.last m
  · simp [hx, q3]
  · simp [hx, q3, Fin.castSucc_ne_last]

lemma q53 {m : ℕ} (τ : Perm (Fin m)) (k : ℤ) (a : Fin m) :
    ((q3 τ) ^ k) (up a) = up ((τ ^ k) a) := by
  cases k with
  | ofNat k =>
    simpa [zpow_ofNat] using q86 τ k a
  | negSucc k =>
    simp only [zpow_negSucc, ← inv_pow, q146]
    exact q86 τ.symm (k + 1) a

lemma q80 {m : ℕ} (τ : Perm (Fin m)) (a b : Fin m) :
    (q3 τ).SameCycle (up a) (up b) ↔ τ.SameCycle a b := by
  constructor
  · rintro ⟨k, hk⟩
    rw [q53] at hk
    exact ⟨k, Fin.castSucc_injective m (by simpa [up] using hk)⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [q53, hk]⟩

lemma q81 {m : ℕ} (τ : Perm (Fin m)) (a : Fin m) :
    ¬ (q3 τ).SameCycle (up a) (Fin.last m) := by
  rintro ⟨k, hk⟩
  rw [q53] at hk
  exact Fin.castSucc_ne_last ((τ ^ k) a) (by simpa [up] using hk)

lemma q68 {m : ℕ} (τ : Perm (Fin m)) {a b : Fin (m + 1)}
    (h : (q3 τ).SameCycle a b) :
    a = Fin.last m ↔ b = Fin.last m := by
  constructor
  · intro ha
    by_contra hb
    have hb' : b = up (down b hb) := (Fin.castSucc_castPred b hb).symm
    rw [ha, hb'] at h
    exact q81 τ (down b hb) h.symm
  · intro hb
    by_contra ha
    have ha' : a = up (down a ha) := (Fin.castSucc_castPred a ha).symm
    rw [hb, ha'] at h
    exact q81 τ (down a ha) h

lemma q113 {m : ℕ} (τ : Perm (Fin m)) {a b : Fin (m + 1)}
    (ha : a ≠ Fin.last m) (hb : b ≠ Fin.last m)
    (h : (q3 τ).SameCycle a b) :
    τ.SameCycle (down a ha) (down b hb) := by
  have ha' : a = up (down a ha) := (Fin.castSucc_castPred a ha).symm
  have hb' : b = up (down b hb) := (Fin.castSucc_castPred b hb).symm
  rw [ha', hb'] at h
  exact (q80 τ _ _).mp h

def q73 {m : ℕ} (τ : Perm (Fin m)) :
    Quotient (orb (q3 τ)) → Quotient (orb τ) ⊕ Unit :=
  Quotient.lift
    (fun x => if hx : x = Fin.last m then Sum.inr ()
      else Sum.inl (Quotient.mk (orb τ) (down x hx)))
    (fun a b h => by
      have hsc : (q3 τ).SameCycle a b := (q0 _ a b).mp h
      by_cases ha : a = Fin.last m
      · have hb : b = Fin.last m := (q68 τ hsc).mp ha
        simp [ha, hb]
      · have hb : b ≠ Fin.last m := fun hb => ha ((q68 τ hsc).mpr hb)
        simp [ha, hb]
        apply Quotient.sound
        exact (q0 τ _ _).mpr (q113 τ ha hb hsc))

def q59 {m : ℕ} (τ : Perm (Fin m)) :
    Quotient (orb τ) ⊕ Unit → Quotient (orb (q3 τ))
  | Sum.inl q =>
      Quotient.lift (fun i => Quotient.mk (orb (q3 τ)) (up i))
        (fun a b h => by
          apply Quotient.sound
          exact (q0 _ _ _).mpr
            ((q80 τ a b).mpr ((q0 τ a b).mp h))) q
  | Sum.inr _ => Quotient.mk (orb (q3 τ)) (Fin.last m)

lemma q93 {m : ℕ} (τ : Perm (Fin m)) :
    q73 τ (Quotient.mk _ (Fin.last m)) = Sum.inr () := by
  simp [q73]

lemma q100 {m : ℕ} (τ : Perm (Fin m)) (i : Fin m) :
    q73 τ (Quotient.mk _ (up i)) = Sum.inl (Quotient.mk _ i) := by
  have hne : up i ≠ Fin.last m := Fin.castSucc_ne_last i
  simp [q73, hne, up, down, Fin.castPred_castSucc]

lemma q94 {m : ℕ} (τ : Perm (Fin m)) (i : Fin m) :
    q59 τ (Sum.inl (Quotient.mk _ i)) = Quotient.mk _ (up i) := by
  simp [q59]

def q153 {m : ℕ} (τ : Perm (Fin m)) :
    Quotient (orb (q3 τ)) ≃ Quotient (orb τ) ⊕ Unit where
  toFun := q73 τ
  invFun := q59 τ
  left_inv q := by
    refine Quotient.inductionOn q ?_
    intro x
    by_cases hx : x = Fin.last m
    · subst hx
      simp [q93, q59]
    · rw [show x = up (down x hx) from (Fin.castSucc_castPred x hx).symm,
        q100, q94]
  right_inv s := by
    cases s with
    | inl q =>
      refine Quotient.inductionOn q ?_
      intro i
      simp [q94, q100]
    | inr u =>
      cases u
      simp [q59, q93]

lemma q69 {m : ℕ} (τ : Perm (Fin m)) :
    cycles (q3 τ) = cycles τ + 1 := by
  rw [cycles_eq_quot, cycles_eq_quot, Nat.card_congr (q153 τ), Nat.card_sum]
  rw [Nat.card_unique (α := Unit)]

def insertTo {m : ℕ} (τ : Perm (Fin m)) (i : Fin m) (x : Fin (m + 1)) : Fin (m + 1) :=
  if hx : x = Fin.last m then up (τ i)
  else if down x hx = i then Fin.last m
  else up (τ (down x hx))

lemma q20 {m : ℕ} (τ : Perm (Fin m)) (i : Fin m) :
    insertTo τ i (Fin.last m) = up (τ i) := by
  simp [insertTo]

lemma q14 {m : ℕ} (τ : Perm (Fin m)) (i : Fin m) :
    insertTo τ i (up i) = Fin.last m := by
  have hne : up i ≠ Fin.last m := Fin.castSucc_ne_last i
  simp [insertTo, hne, up, down, Fin.castPred_castSucc]

lemma q18 {m : ℕ} (τ : Perm (Fin m)) (i j : Fin m) (hj : j ≠ i) :
    insertTo τ i (up j) = up (τ j) := by
  have hne : up j ≠ Fin.last m := Fin.castSucc_ne_last j
  simp [insertTo, hne, up, down, Fin.castPred_castSucc, hj]

lemma q87 {m : ℕ} (τ : Perm (Fin m)) (i : Fin m) (x : Fin (m + 1)) :
    insertTo τ.symm (τ i) (insertTo τ i x) = x := by
  by_cases hx : x = Fin.last m
  · simp [hx, q20, q14, Equiv.symm_apply_apply]
  · by_cases hxi : down x hx = i
    · have hxeq : x = up i := by
        simpa [up] using (Fin.castPred_eq_iff_eq_castSucc x hx i).mp hxi
      simp [hxeq, q14, q20, Equiv.symm_apply_apply]
    · have hxeq : x = up (down x hx) := (Fin.castSucc_castPred x hx).symm
      have hne : down x hx ≠ i := hxi
      rw [hxeq, q18 τ i _ hne]
      have hτ : τ (down x hx) ≠ τ i := fun h => hne ((Equiv.injective τ) h)
      rw [q18 τ.symm (τ i) _ hτ, Equiv.symm_apply_apply]

def insert {m : ℕ} (τ : Perm (Fin m)) (i : Fin m) : Perm (Fin (m + 1)) where
  toFun := insertTo τ i
  invFun := insertTo τ.symm (τ i)
  left_inv := q87 τ i
  right_inv x := by simpa [Equiv.symm_apply_apply] using q87 τ.symm (τ i) x

lemma q6 {m : ℕ} (τ : Perm (Fin m)) (i : Fin m) (x : Fin (m + 1)) :
    insert τ i x = insertTo τ i x := rfl

def erase {m : ℕ} (i : Fin m) (x : Fin (m + 1)) : Fin m :=
  if hx : x = Fin.last m then i else down x hx

lemma q128 {m : ℕ} (τ : Perm (Fin m)) (i : Fin m) (x : Fin (m + 1)) :
    τ.SameCycle (erase i x) (erase i (insert τ i x)) := by
  rw [q6]
  by_cases hx : x = Fin.last m
  · subst hx
    have hne : up (τ i) ≠ Fin.last m := Fin.castSucc_ne_last _
    have h1 : erase i (Fin.last m) = i := by simp [erase]
    have h2 : erase i (insertTo τ i (Fin.last m)) = τ i := by
      rw [q20]
      simp [erase, hne, down, up, Fin.castPred_castSucc]
    rw [h1, h2]
    exact ⟨1, by rw [_root_.zpow_one]⟩
  · by_cases hxi : down x hx = i
    · have h1 : erase i x = i := by simp [erase, hx, hxi]
      have h2 : erase i (insertTo τ i x) = i := by simp [erase, hx, insertTo, hxi]
      rw [h1, h2]
    · have hne : up (τ (down x hx)) ≠ Fin.last m := Fin.castSucc_ne_last _
      have h1 : erase i x = down x hx := by simp [erase, hx]
      have h2 : erase i (insertTo τ i x) = τ (down x hx) := by
        simp [erase, hx, insertTo, hxi, hne, down, up, Fin.castPred_castSucc]
      rw [h1, h2]
      exact ⟨1, by rw [_root_.zpow_one]⟩

lemma q161 {m : ℕ} (τ : Perm (Fin m)) (i : Fin m) (k : ℕ) (x : Fin (m + 1)) :
    τ.SameCycle (erase i x) (erase i (((insert τ i) ^ k) x)) := by
  induction k with
  | zero => exact SameCycle.refl _ _
  | succ k ih =>
    rw [_root_.pow_succ', Perm.mul_apply]
    exact ih.trans (q128 τ i _)

lemma q106 {m : ℕ} (τ : Perm (Fin m)) (i : Fin m) {x y : Fin (m + 1)}
    (h : (insert τ i).SameCycle x y) :
    τ.SameCycle (erase i x) (erase i y) := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  rw [← hk]
  exact q161 τ i k x

lemma q147 {m : ℕ} (τ : Perm (Fin m)) (i j : Fin m) :
    (insert τ i).SameCycle (up j) (up (τ j)) := by
  by_cases hj : j = i
  · subst hj
    refine ⟨(2 : ℤ), ?_⟩
    simp [zpow_ofNat, pow_two, Perm.mul_apply, q6, q14, q20]
  · refine ⟨(1 : ℤ), ?_⟩
    simp [zpow_one, q6, q18 τ i j hj]

lemma q119 {m : ℕ} (τ : Perm (Fin m)) (i : Fin m) (k : ℕ) (j : Fin m) :
    (insert τ i).SameCycle (up j) (up ((τ ^ k) j)) := by
  induction k with
  | zero => exact SameCycle.refl _ _
  | succ k ih =>
    apply ih.trans
    simpa [_root_.pow_succ', Perm.mul_apply] using q147 τ i ((τ ^ k) j)

lemma q129 {m : ℕ} (τ : Perm (Fin m)) (i a b : Fin m)
    (h : τ.SameCycle a b) : (insert τ i).SameCycle (up a) (up b) := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  rw [← hk]
  exact q119 τ i k a

lemma q107 {m : ℕ} (τ : Perm (Fin m)) (i : Fin m) (x : Fin (m + 1)) :
    (insert τ i).SameCycle x (up (erase i x)) := by
  by_cases hx : x = Fin.last m
  · rw [hx]
    simp [erase]
    exact (show (insert τ i).SameCycle (up i) (Fin.last m) from
      ⟨1, by simp [zpow_one, q6, q14]⟩).symm
  · simp [erase, hx, down, Fin.castSucc_castPred]
    exact SameCycle.refl _ _

def q120 {m : ℕ} (τ : Perm (Fin m)) (i : Fin m) :
    Quotient (orb (insert τ i)) → Quotient (orb τ) :=
  Quotient.lift (fun x => Quotient.mk (orb τ) (erase i x))
    (fun a b h => by
      apply Quotient.sound
      exact (q0 τ _ _).mpr
        (q106 τ i ((q0 _ a b).mp h)))

def q102 {m : ℕ} (τ : Perm (Fin m)) (i : Fin m) :
    Quotient (orb τ) → Quotient (orb (insert τ i)) :=
  Quotient.lift (fun j => Quotient.mk (orb (insert τ i)) (up j))
    (fun a b h => by
      apply Quotient.sound
      exact (q0 _ _ _).mpr
        (q129 τ i a b ((q0 τ a b).mp h)))

def q154 {m : ℕ} (τ : Perm (Fin m)) (i : Fin m) :
    Quotient (orb (insert τ i)) ≃ Quotient (orb τ) where
  toFun := q120 τ i
  invFun := q102 τ i
  left_inv q := by
    refine Quotient.inductionOn q ?_
    intro x
    have hsame := q107 τ i x
    simp [q120, q102]
    apply Quotient.sound
    exact (q0 _ _ _).mpr hsame.symm
  right_inv q := by
    refine Quotient.inductionOn q ?_
    intro j
    simp [q120, q102, erase, Fin.castSucc_ne_last, down, up, Fin.castPred_castSucc]

lemma q88 {m : ℕ} (τ : Perm (Fin m)) (i : Fin m) :
    cycles (insert τ i) = cycles τ := by
  rw [cycles_eq_quot, cycles_eq_quot, Nat.card_congr (q154 τ i)]

def q42 {m : ℕ} (σ : Perm (Fin (m + 1))) (hσ : σ (Fin.last m) = Fin.last m)
    (j : Fin m) : Fin m :=
  down (σ (up j)) (by
    intro h
    exact Fin.castSucc_ne_last j (σ.injective (h.trans hσ.symm)))

lemma q155 {m : ℕ} (σ : Perm (Fin (m + 1))) (hσ : σ (Fin.last m) = Fin.last m) :
    σ.symm (Fin.last m) = Fin.last m := by
  simpa using (congrArg σ.symm hσ).symm

def q60 {m : ℕ} (σ : Perm (Fin (m + 1))) (hσ : σ (Fin.last m) = Fin.last m) :
    Perm (Fin m) where
  toFun := q42 σ hσ
  invFun := q42 σ.symm (q155 σ hσ)
  left_inv j := by
    simp [q42, up, down, Fin.castPred_castSucc, Fin.castSucc_castPred,
      Equiv.symm_apply_apply]
  right_inv j := by
    simp [q42, up, down, Fin.castPred_castSucc, Fin.castSucc_castPred,
      Equiv.apply_symm_apply]

lemma q121 {m : ℕ} (τ : Perm (Fin m)) :
    q60 (q3 τ) (q58 τ) = τ := by
  ext j
  simp [q60, q42, q92, up, down, Fin.castPred_castSucc]

lemma q77 {m : ℕ} (σ : Perm (Fin (m + 1)))
    (hσ : σ (Fin.last m) = Fin.last m) :
    q3 (q60 σ hσ) = σ := by
  ext x
  by_cases hx : x = Fin.last m
  · simp [hx, q58, hσ]
  · simp [q3, hx, q60, q42, Fin.castSucc_castPred]

lemma q49 {m : ℕ} (σ : Perm (Fin (m + 1))) (hσ : σ (Fin.last m) ≠ Fin.last m) :
    σ.symm (Fin.last m) ≠ Fin.last m := by
  intro h
  exact hσ (by simpa using (congrArg σ h).symm)

def q12 {m : ℕ} (σ : Perm (Fin (m + 1))) (hσ : σ (Fin.last m) ≠ Fin.last m) : Fin m :=
  down (σ.symm (Fin.last m)) (q49 σ hσ)

def deletedTo {m : ℕ} (σ : Perm (Fin (m + 1))) (hσ : σ (Fin.last m) ≠ Fin.last m)
    (j : Fin m) : Fin m :=
  if hj : σ (up j) = Fin.last m then down (σ (Fin.last m)) hσ
  else down (σ (up j)) hj

lemma q82 {m : ℕ} (σ : Perm (Fin (m + 1))) (hσ : σ (Fin.last m) ≠ Fin.last m)
    (j : Fin m) :
    deletedTo σ.symm (q49 σ hσ) (deletedTo σ hσ j) = j := by
  by_cases hj : σ (up j) = Fin.last m
  · have hpred : σ.symm (Fin.last m) = up j := by
      simpa using (congrArg σ.symm hj).symm
    have hp : σ.symm (up (down (σ (Fin.last m)) hσ)) = Fin.last m := by
      simp [up, down, Fin.castSucc_castPred, Equiv.symm_apply_apply]
    simp [deletedTo, hj, hp, hpred, up, down, Fin.castPred_castSucc]
  · have hp : σ.symm (up (down (σ (up j)) hj)) = up j := by
      simp [up, down, Fin.castSucc_castPred, Equiv.symm_apply_apply]
    have hne : up j ≠ Fin.last m := Fin.castSucc_ne_last j
    simp [deletedTo, hj, hp, hne, up, down, Fin.castPred_castSucc]

lemma q122 {m : ℕ} (σ : Perm (Fin (m + 1))) (hσ : σ (Fin.last m) ≠ Fin.last m)
    (j : Fin m) :
    deletedTo σ hσ (deletedTo σ.symm (q49 σ hσ) j) = j := by
  have hσ' : σ.symm.symm (Fin.last m) ≠ Fin.last m := by simpa using hσ
  have h := q82 σ.symm (q49 σ hσ) j
  simpa [Equiv.symm_symm, hσ'] using h

def deleted {m : ℕ} (σ : Perm (Fin (m + 1))) (hσ : σ (Fin.last m) ≠ Fin.last m) :
    Perm (Fin m) where
  toFun := deletedTo σ hσ
  invFun := deletedTo σ.symm (q49 σ hσ)
  left_inv := q82 σ hσ
  right_inv := q122 σ hσ

lemma q133 {m : ℕ} (σ : Perm (Fin (m + 1))) (hσ : σ (Fin.last m) ≠ Fin.last m)
    (j : Fin m) : deleted σ hσ j = deletedTo σ hσ j := rfl

lemma q143 {m : ℕ} (σ : Perm (Fin (m + 1))) (hσ : σ (Fin.last m) ≠ Fin.last m)
    (j : Fin m) (hj : σ (up j) ≠ Fin.last m) :
    deletedTo σ hσ j = down (σ (up j)) hj := by
  unfold deletedTo
  rw [dif_neg hj]

lemma q148 {m : ℕ} (τ : Perm (Fin m)) (i : Fin m) :
    q12 (insert τ i) (by
      rw [q6, q20]
      exact Fin.castSucc_ne_last _) = i := by
  have happ : insert τ i (up i) = Fin.last m := by
    rw [q6]
    exact q14 τ i
  have h : (insert τ i).symm (Fin.last m) = up i := by
    simpa using (congrArg (insert τ i).symm happ).symm
  simp [q12, h, up, down, Fin.castPred_castSucc]

lemma q130 {m : ℕ} (τ : Perm (Fin m)) (i : Fin m) :
    deleted (insert τ i) (by
      rw [q6, q20]
      exact Fin.castSucc_ne_last _) = τ := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [deleted, deletedTo, q6, q14, q20, up, down,
      Fin.castPred_castSucc]
  · have hne : insert τ i (up j) ≠ Fin.last m := by
      rw [q6, q18 τ i j hj]
      exact Fin.castSucc_ne_last _
    simp [deleted, deletedTo, hne, q6, q18 τ i j hj, up, down,
      Fin.castPred_castSucc]

lemma q83 {m : ℕ} (σ : Perm (Fin (m + 1))) (hσ : σ (Fin.last m) ≠ Fin.last m) :
    insert (deleted σ hσ) (q12 σ hσ) = σ := by
  apply Equiv.ext
  intro x
  by_cases hx : x = Fin.last m
  · subst hx
    rw [q6, q20]
    have hpred : up (q12 σ hσ) = σ.symm (Fin.last m) := by
      simp [q12, up, down, Fin.castSucc_castPred]
    have hback : σ (up (q12 σ hσ)) = Fin.last m := by
      simpa using congrArg σ hpred
    have hdel : deleted σ hσ (q12 σ hσ) = down (σ (Fin.last m)) hσ := by
      simp [deleted, deletedTo, hback]
    rw [hdel]
    exact Fin.castSucc_castPred (σ (Fin.last m)) hσ
  · by_cases hxi : down x hx = q12 σ hσ
    · have hxeq : x = up (q12 σ hσ) := by
        simpa [up] using (Fin.castPred_eq_iff_eq_castSucc x hx _).mp hxi
      rw [hxeq, q6, q14]
      have hpred : σ.symm (Fin.last m) = up (q12 σ hσ) := by
        simp [q12, up, down, Fin.castSucc_castPred]
      have h := congrArg σ hpred
      rw [Equiv.apply_symm_apply] at h
      exact h
    · have hxeq : x = up (down x hx) := (Fin.castSucc_castPred x hx).symm
      have hne : down x hx ≠ q12 σ hσ := hxi
      rw [hxeq, q6, q18 _ _ _ hne]
      have hσj : σ (up (down x hx)) ≠ Fin.last m := by
        intro h
        have hsym : σ.symm (Fin.last m) = up (down x hx) := by
          simpa using (congrArg σ.symm h).symm
        have heq : down x hx = q12 σ hσ := by
          apply Fin.ext
          simp [q12, down, up, Fin.coe_castPred, hsym]
        exact hne heq
      rw [q133, q143 σ hσ (down x hx) hσj]
      exact Fin.castSucc_castPred (σ (up (down x hx))) hσj

def Cyc (m k : ℕ) : Type := {σ : Perm (Fin m) // cycles σ = k}

lemma q51 (σ : Perm (Fin 0)) : cycles σ = 0 := by
  rw [cycles_eq_quot]
  refine Nat.card_eq_zero.mpr (Or.inl ⟨fun q => ?_⟩)
  exact Quotient.recOnSubsingleton q (fun x => Fin.elim0 x)

lemma q134 : Nat.card (Cyc 0 0) = 1 := by
  have hcard : Nat.card (Perm (Fin 0)) = 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    simp
  let e : Cyc 0 0 ≃ Perm (Fin 0) :=
    { toFun := fun σ => σ.1
      invFun := fun σ => ⟨σ, q51 σ⟩
      left_inv := fun σ => Subtype.ext rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, hcard]

lemma q135 (k : ℕ) : Nat.card (Cyc 0 (k + 1)) = 0 := by
  rw [Nat.card_eq_zero]
  refine Or.inl ⟨fun σ => ?_⟩
  have h0 := q51 σ.1
  have h1 := σ.2
  omega

lemma q136 (m : ℕ) : Nat.card (Cyc (m + 1) 0) = 0 := by
  rw [Nat.card_eq_zero]
  refine Or.inl ⟨fun σ => ?_⟩
  have hpos := q152 σ.1
  have h0 := σ.2
  omega

def cycTo {m k : ℕ} (σ : Cyc (m + 1) (k + 1)) :
    Cyc m k ⊕ (Fin m × Cyc m (k + 1)) :=
  if h : σ.1 (Fin.last m) = Fin.last m then
    Sum.inl ⟨q60 σ.1 h, by
      have he := q69 (q60 σ.1 h)
      rw [q77 σ.1 h] at he
      have hk := σ.2
      omega⟩
  else
    Sum.inr ⟨q12 σ.1 h, ⟨deleted σ.1 h, by
      have he := q88 (deleted σ.1 h) (q12 σ.1 h)
      rw [q83 σ.1 h] at he
      have hk := σ.2
      omega⟩⟩

def q103 {m k : ℕ} :
    Cyc m k ⊕ (Fin m × Cyc m (k + 1)) → Cyc (m + 1) (k + 1)
  | Sum.inl τ => ⟨q3 τ.1, by
      have he := q69 τ.1
      have hk := τ.2
      omega⟩
  | Sum.inr p => ⟨insert p.2.1 p.1, by
      have he := q88 p.2.1 p.1
      have hk := p.2.2
      omega⟩

def q166 {m k : ℕ} : Cyc (m + 1) (k + 1) ≃ Cyc m k ⊕ (Fin m × Cyc m (k + 1)) where
  toFun := cycTo
  invFun := q103
  left_inv σ := by
    apply Subtype.ext
    by_cases h : σ.1 (Fin.last m) = Fin.last m
    · simp only [cycTo, q103, h, dif_pos h]
      exact q77 σ.1 h
    · simp only [cycTo, q103, h, dif_neg h]
      exact q83 σ.1 h
  right_inv s := by
    cases s with
    | inl τ =>
      unfold q103 cycTo
      rw [dif_pos (q58 τ.1)]
      exact congrArg Sum.inl (Subtype.ext (q121 τ.1))
    | inr p =>
      unfold q103 cycTo
      have hne : insert p.2.1 p.1 (Fin.last m) ≠ Fin.last m := by
        rw [q6, q20]
        exact Fin.castSucc_ne_last _
      rw [dif_neg hne]
      refine congrArg Sum.inr (Prod.ext (q148 p.2.1 p.1) (Subtype.ext ?_))
      exact q130 p.2.1 p.1

lemma q64 (m k : ℕ) : Finite (Cyc m k) :=
  Finite.of_injective (fun σ : Cyc m k => σ.1) fun a b h => Subtype.ext h

lemma q167 (m k : ℕ) :
    Nat.card (Cyc (m + 1) (k + 1)) =
      Nat.card (Cyc m k) + m * Nat.card (Cyc m (k + 1)) := by
  letI := q64 m k
  letI := q64 m (k + 1)
  rw [Nat.card_congr (q166 (m := m) (k := k)), Nat.card_sum, Nat.card_prod, Nat.card_fin]

lemma q156 (m k : ℕ) : Nat.card (Cyc m k) = stirlingFirst m k := by
  induction m generalizing k with
  | zero =>
    cases k with
    | zero =>
      simpa using q134
    | succ k =>
      rw [q135, stirlingFirst_zero_succ]
  | succ m ih =>
    cases k with
    | zero =>
      rw [q136, stirlingFirst_succ_zero]
    | succ k =>
      rw [q167 m k, ih k, ih (k + 1), stirlingFirst_succ_succ]
      ac_rfl

/-! ### Parity -/

def q1 {n : ℕ} (i : Fin (n + 1)) : Fin (2 * n + 1) :=
  ⟨2 * i.val, by have := i.isLt; omega⟩

def q7 {n : ℕ} (j : Fin n) : Fin (2 * n + 1) :=
  ⟨2 * j.val + 1, by have := j.isLt; omega⟩

lemma q28 {n : ℕ} (i : Fin (n + 1)) : (q1 i).val % 2 = 0 := by
  simp [q1, Nat.mul_mod_right]

lemma q31 {n : ℕ} (j : Fin n) : (q7 j).val % 2 = 1 := by
  simp [q7, Nat.add_mod, Nat.mul_mod_right]

def q10 {n : ℕ} (x : Fin (2 * n + 1)) (hx : x.val % 2 = 0) : Fin (n + 1) :=
  ⟨x.val / 2, by
    have hxlt := x.isLt
    have hmod : x.val % 2 + 2 * (x.val / 2) = x.val := Nat.mod_add_div x.val 2
    omega⟩

def q21 {n : ℕ} (x : Fin (2 * n + 1)) (hx : x.val % 2 = 1) : Fin n :=
  ⟨x.val / 2, by
    have hxlt := x.isLt
    have hmod : x.val % 2 + 2 * (x.val / 2) = x.val := Nat.mod_add_div x.val 2
    omega⟩

lemma q15 {n : ℕ} {x : Fin (2 * n + 1)} (hx : x.val % 2 ≠ 0) : x.val % 2 = 1 := by
  cases Nat.mod_two_eq_zero_or_one x.val with
  | inl h => exact (hx h).elim
  | inr h => exact h

lemma q47 {n : ℕ} (i : Fin (n + 1)) (hx : (q1 i).val % 2 = 0) :
    q10 (q1 i) hx = i := by
  apply Fin.ext
  simp [q10, q1]

lemma q61 {n : ℕ} (j : Fin n) (hx : (q7 j).val % 2 = 1) :
    q21 (q7 j) hx = j := by
  apply Fin.ext
  simp [q21, q7]
  omega

lemma q8 {n : ℕ} (x : Fin (2 * n + 1)) (hx : x.val % 2 = 0) :
    q1 (q10 x hx) = x := by
  apply Fin.ext
  simp [q1, q10]
  exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hx)

lemma q11 {n : ℕ} (x : Fin (2 * n + 1)) (hx : x.val % 2 = 1) :
    q7 (q21 x hx) = x := by
  apply Fin.ext
  simp [q7, q21]
  have hmod : x.val % 2 + 2 * (x.val / 2) = x.val := Nat.mod_add_div x.val 2
  omega

def combineTo {n : ℕ} (σe : Perm (Fin (n + 1))) (σo : Perm (Fin n))
    (x : Fin (2 * n + 1)) : Fin (2 * n + 1) :=
  if hx : x.val % 2 = 0 then q1 (σe (q10 x hx))
  else q7 (σo (q21 x (q15 hx)))

lemma q40 {n : ℕ} (σe : Perm (Fin (n + 1))) (σo : Perm (Fin n)) (i : Fin (n + 1)) :
    combineTo σe σo (q1 i) = q1 (σe i) := by
  have hx : (q1 i).val % 2 = 0 := q28 i
  simp [combineTo, hx, q47]

lemma q44 {n : ℕ} (σe : Perm (Fin (n + 1))) (σo : Perm (Fin n)) (j : Fin n) :
    combineTo σe σo (q7 j) = q7 (σo j) := by
  have hx : (q7 j).val % 2 ≠ 0 := by simp [q31]
  simp [combineTo, hx, q61]

def combine {n : ℕ} (σe : Perm (Fin (n + 1))) (σo : Perm (Fin n)) :
    Perm (Fin (2 * n + 1)) where
  toFun := combineTo σe σo
  invFun := combineTo σe.symm σo.symm
  left_inv x := by
    by_cases hx : x.val % 2 = 0
    · rw [show combineTo σe σo x = q1 (σe (q10 x hx)) by simp [combineTo, hx]]
      rw [q40, Equiv.symm_apply_apply, q8]
    · have ho : x.val % 2 = 1 := q15 hx
      rw [show combineTo σe σo x = q7 (σo (q21 x ho)) by simp [combineTo, hx]]
      rw [q44, Equiv.symm_apply_apply, q11]
  right_inv x := by
    by_cases hx : x.val % 2 = 0
    · rw [show combineTo σe.symm σo.symm x = q1 (σe.symm (q10 x hx)) by simp [combineTo, hx]]
      rw [q40, Equiv.apply_symm_apply, q8]
    · have ho : x.val % 2 = 1 := q15 hx
      rw [show combineTo σe.symm σo.symm x = q7 (σo.symm (q21 x ho)) by simp [combineTo, hx]]
      rw [q44, Equiv.apply_symm_apply, q11]

lemma q25 {n : ℕ} (σe : Perm (Fin (n + 1))) (σo : Perm (Fin n))
    (x : Fin (2 * n + 1)) : combine σe σo x = combineTo σe σo x := rfl

lemma q16 {n : ℕ} (σe : Perm (Fin (n + 1))) (σo : Perm (Fin n)) :
    keeps n (combine σe σo) := by
  intro x
  by_cases hx : x.val % 2 = 0
  · rw [q25, show combineTo σe σo x = q1 (σe (q10 x hx)) by simp [combineTo, hx]]
    simp [q28, hx]
  · have ho : x.val % 2 = 1 := q15 hx
    rw [q25, show combineTo σe σo x = q7 (σo (q21 x ho)) by simp [combineTo, hx]]
    simp [q31, ho]

lemma q34 {n : ℕ} {σ : Perm (Fin (2 * n + 1))} (hσ : keeps n σ) : keeps n σ.symm := by
  intro i
  have h := hσ (σ.symm i)
  simpa using h.symm

lemma q123 {n : ℕ} {σ : Perm (Fin (2 * n + 1))} (hσ : keeps n σ) (k : ℕ)
    (x : Fin (2 * n + 1)) : ((σ ^ k) x).val % 2 = x.val % 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [_root_.pow_succ', Perm.mul_apply, hσ, ih]

lemma q108 {n : ℕ} {σ : Perm (Fin (2 * n + 1))} (hσ : keeps n σ) (k : ℤ)
    (x : Fin (2 * n + 1)) : ((σ ^ k) x).val % 2 = x.val % 2 := by
  cases k with
  | ofNat k =>
    simpa [zpow_ofNat] using q123 hσ k x
  | negSucc k =>
    simp only [zpow_negSucc, ← inv_pow]
    exact q123 (q34 hσ) (k + 1) x


lemma q70 {n : ℕ} (σe : Perm (Fin (n + 1))) (σo : Perm (Fin n)) (k : ℕ)
    (i : Fin (n + 1)) :
    ((combine σe σo) ^ k) (q1 i) = q1 ((σe ^ k) i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [_root_.pow_succ', Perm.mul_apply, ih, q25, q40, _root_.pow_succ',
      Perm.mul_apply]

lemma q78 {n : ℕ} (σe : Perm (Fin (n + 1))) (σo : Perm (Fin n)) (k : ℕ)
    (j : Fin n) :
    ((combine σe σo) ^ k) (q7 j) = q7 ((σo ^ k) j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [_root_.pow_succ', Perm.mul_apply, ih, q25, q44, _root_.pow_succ',
      Perm.mul_apply]

lemma q65 {n : ℕ} (σe : Perm (Fin (n + 1))) (σo : Perm (Fin n)) (k : ℤ)
    (i : Fin (n + 1)) :
    ((combine σe σo) ^ k) (q1 i) = q1 ((σe ^ k) i) := by
  cases k with
  | ofNat k =>
    simpa [zpow_ofNat] using q70 σe σo k i
  | negSucc k =>
    simp only [zpow_negSucc, ← inv_pow]
    exact q70 σe.symm σo.symm (k + 1) i

lemma q71 {n : ℕ} (σe : Perm (Fin (n + 1))) (σo : Perm (Fin n)) (k : ℤ)
    (j : Fin n) :
    ((combine σe σo) ^ k) (q7 j) = q7 ((σo ^ k) j) := by
  cases k with
  | ofNat k =>
    simpa [zpow_ofNat] using q78 σe σo k j
  | negSucc k =>
    simp only [zpow_negSucc, ← inv_pow]
    exact q78 σe.symm σo.symm (k + 1) j

lemma q66 {n : ℕ} (σe : Perm (Fin (n + 1))) (σo : Perm (Fin n))
    (a b : Fin (n + 1)) :
    (combine σe σo).SameCycle (q1 a) (q1 b) ↔ σe.SameCycle a b := by
  constructor
  · rintro ⟨k, hk⟩
    rw [q65] at hk
    refine ⟨k, ?_⟩
    apply Fin.ext
    have hval := congrArg Fin.val hk
    simpa [q1] using hval
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [q65, hk]⟩

lemma q72 {n : ℕ} (σe : Perm (Fin (n + 1))) (σo : Perm (Fin n)) (a b : Fin n) :
    (combine σe σo).SameCycle (q7 a) (q7 b) ↔ σo.SameCycle a b := by
  constructor
  · rintro ⟨k, hk⟩
    rw [q71] at hk
    refine ⟨k, ?_⟩
    apply Fin.ext
    have hval := congrArg Fin.val hk
    simp [q7] at hval
    omega
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [q71, hk]⟩


def q43 {n : ℕ} (σ : Perm (Fin (2 * n + 1))) (hσ : keeps n σ) (i : Fin (n + 1)) :
    Fin (n + 1) :=
  q10 (σ (q1 i)) (by
    have h := hσ (q1 i)
    simpa [q28] using h)

def oddTo {n : ℕ} (σ : Perm (Fin (2 * n + 1))) (hσ : keeps n σ) (j : Fin n) : Fin n :=
  q21 (σ (q7 j)) (by
    have h := hσ (q7 j)
    simpa [q31] using h)

lemma q109 {n : ℕ} (σ : Perm (Fin (2 * n + 1))) (hσ : keeps n σ) (i : Fin (n + 1)) :
    (q43 σ hσ i).val = (σ (q1 i)).val / 2 := by
  simp [q43, q10]

def q50 {n : ℕ} (σ : Perm (Fin (2 * n + 1))) (hσ : keeps n σ) : Perm (Fin (n + 1)) where
  toFun := q43 σ hσ
  invFun := q43 σ.symm (q34 hσ)
  left_inv i := by
    apply Fin.ext
    have hx : (σ (q1 i)).val % 2 = 0 := by
      simpa [q28] using hσ (q1 i)
    have he : q43 σ hσ i = q10 (σ (q1 i)) hx := by
      apply Fin.ext
      simp [q43, q10]
    rw [q109, he, q8, Equiv.symm_apply_apply]
    simp [q1]
  right_inv i := by
    apply Fin.ext
    have hx : (σ.symm (q1 i)).val % 2 = 0 := by
      simpa [q28] using q34 hσ (q1 i)
    have he : q43 σ.symm (q34 hσ) i = q10 (σ.symm (q1 i)) hx := by
      apply Fin.ext
      simp [q43, q10]
    rw [q109, he, q8, Equiv.apply_symm_apply]
    simp [q1]

lemma q124 {n : ℕ} (σ : Perm (Fin (2 * n + 1))) (hσ : keeps n σ) (j : Fin n) :
    (oddTo σ hσ j).val = (σ (q7 j)).val / 2 := by
  simp [oddTo, q21]

def q67 {n : ℕ} (σ : Perm (Fin (2 * n + 1))) (hσ : keeps n σ) : Perm (Fin n) where
  toFun := oddTo σ hσ
  invFun := oddTo σ.symm (q34 hσ)
  left_inv j := by
    apply Fin.ext
    have hx : (σ (q7 j)).val % 2 = 1 := by
      simpa [q31] using hσ (q7 j)
    have he : oddTo σ hσ j = q21 (σ (q7 j)) hx := by
      apply Fin.ext
      simp [oddTo, q21]
    rw [q124, he, q11, Equiv.symm_apply_apply]
    simp [q7]
    omega
  right_inv j := by
    apply Fin.ext
    have hx : (σ.symm (q7 j)).val % 2 = 1 := by
      simpa [q31] using q34 hσ (q7 j)
    have he : oddTo σ.symm (q34 hσ) j = q21 (σ.symm (q7 j)) hx := by
      apply Fin.ext
      simp [oddTo, q21]
    rw [q124, he, q11, Equiv.apply_symm_apply]
    simp [q7]
    omega

lemma q114 {n : ℕ} (σe : Perm (Fin (n + 1))) (σo : Perm (Fin n)) :
    q50 (combine σe σo) (q16 σe σo) = σe := by
  apply Equiv.ext
  intro i
  change q43 (combine σe σo) (q16 σe σo) i = σe i
  have he : q43 (combine σe σo) (q16 σe σo) i =
      q10 (q1 (σe i)) (q28 (σe i)) := by
    apply Fin.ext
    simp [q43, q10, q25, q40]
  rw [he]
  exact q47 (σe i) (q28 (σe i))

lemma q125 {n : ℕ} (σe : Perm (Fin (n + 1))) (σo : Perm (Fin n)) :
    q67 (combine σe σo) (q16 σe σo) = σo := by
  apply Equiv.ext
  intro j
  change oddTo (combine σe σo) (q16 σe σo) j = σo j
  have he : oddTo (combine σe σo) (q16 σe σo) j =
      q21 (q7 (σo j)) (q31 (σo j)) := by
    apply Fin.ext
    simp [oddTo, q21, q25, q44]
  rw [he]
  exact q61 (σo j) (q31 (σo j))

lemma q126 {n : ℕ} (σ : Perm (Fin (2 * n + 1))) (hσ : keeps n σ) :
    combine (q50 σ hσ) (q67 σ hσ) = σ := by
  apply Equiv.ext
  intro x
  rw [q25]
  by_cases hx : x.val % 2 = 0
  · have hto : combineTo (q50 σ hσ) (q67 σ hσ) x =
        q1 ((q50 σ hσ) (q10 x hx)) := by
      simp [combineTo, hx]
    rw [hto]
    change q1 (q43 σ hσ (q10 x hx)) = σ x
    have hσx : (σ (q1 (q10 x hx))).val % 2 = 0 := by
      rw [q8]
      exact (hσ x).trans hx
    have he : q43 σ hσ (q10 x hx) =
        q10 (σ (q1 (q10 x hx))) hσx := by
      apply Fin.ext
      simp [q43, q10]
    rw [he, q8, q8]
  · have ho : x.val % 2 = 1 := q15 hx
    have hto : combineTo (q50 σ hσ) (q67 σ hσ) x =
        q7 ((q67 σ hσ) (q21 x ho)) := by
      simp [combineTo, hx]
    rw [hto]
    change q7 (oddTo σ hσ (q21 x ho)) = σ x
    have hσx : (σ (q7 (q21 x ho))).val % 2 = 1 := by
      rw [q11]
      exact (hσ x).trans ho
    have he : oddTo σ hσ (q21 x ho) =
        q21 (σ (q7 (q21 x ho))) hσx := by
      apply Fin.ext
      simp [oddTo, q21]
    rw [he, q11, q11]

def q74 {n : ℕ} (σe : Perm (Fin (n + 1))) (σo : Perm (Fin n)) :
    Quotient (orb (combine σe σo)) → Quotient (orb σe) ⊕ Quotient (orb σo) :=
  Quotient.lift
    (fun x => if hx : x.val % 2 = 0 then Sum.inl (Quotient.mk (orb σe) (q10 x hx))
      else Sum.inr (Quotient.mk (orb σo) (q21 x (q15 hx))))
    (fun a b h => by
      have hsc : (combine σe σo).SameCycle a b := (q0 _ a b).mp h
      by_cases ha : a.val % 2 = 0
      · have hb : b.val % 2 = 0 := by
          obtain ⟨k, hk⟩ := hsc
          have hp := q108 (q16 σe σo) k a
          have hp' := congrArg (fun y : Fin (2 * n + 1) => y.val % 2) hk
          exact (hp'.symm.trans hp).trans ha
        have hdown : σe.SameCycle (q10 a ha) (q10 b hb) := by
          have ha' := (q8 a ha).symm
          have hb' := (q8 b hb).symm
          rw [ha', hb'] at hsc
          exact (q66 σe σo _ _).mp hsc
        simp [ha, hb]
        apply Quotient.sound
        exact (q0 σe _ _).mpr hdown
      · have hoa : a.val % 2 = 1 := q15 ha
        have hb : b.val % 2 ≠ 0 := by
          intro hb0
          obtain ⟨k, hk⟩ := hsc
          have hp := q108 (q16 σe σo) k a
          have hp' := congrArg (fun y : Fin (2 * n + 1) => y.val % 2) hk
          exact ha ((hp'.symm.trans hp).symm.trans hb0)
        have hob : b.val % 2 = 1 := q15 hb
        have hdown : σo.SameCycle (q21 a hoa) (q21 b hob) := by
          have ha' := (q11 a hoa).symm
          have hb' := (q11 b hob).symm
          rw [ha', hb'] at hsc
          exact (q72 σe σo _ _).mp hsc
        simp [ha, hb]
        apply Quotient.sound
        exact (q0 σo _ _).mpr hdown)

def q62 {n : ℕ} (σe : Perm (Fin (n + 1))) (σo : Perm (Fin n)) :
    Quotient (orb σe) ⊕ Quotient (orb σo) → Quotient (orb (combine σe σo))
  | Sum.inl q =>
      Quotient.lift (fun i => Quotient.mk (orb (combine σe σo)) (q1 i))
        (fun a b h => by
          apply Quotient.sound
          exact (q0 _ _ _).mpr
            ((q66 σe σo a b).mpr ((q0 σe a b).mp h))) q
  | Sum.inr q =>
      Quotient.lift (fun j => Quotient.mk (orb (combine σe σo)) (q7 j))
        (fun a b h => by
          apply Quotient.sound
          exact (q0 _ _ _).mpr
            ((q72 σe σo a b).mpr ((q0 σo a b).mp h))) q

lemma q89 {n : ℕ} (σe : Perm (Fin (n + 1))) (σo : Perm (Fin n)) (i : Fin (n + 1)) :
    q74 σe σo (Quotient.mk _ (q1 i)) = Sum.inl (Quotient.mk _ i) := by
  have hx : (q1 i).val % 2 = 0 := q28 i
  simp [q74, hx, q47]

lemma q95 {n : ℕ} (σe : Perm (Fin (n + 1))) (σo : Perm (Fin n)) (j : Fin n) :
    q74 σe σo (Quotient.mk _ (q7 j)) = Sum.inr (Quotient.mk _ j) := by
  have hx : (q7 j).val % 2 ≠ 0 := by simp [q31]
  simp [q74, hx, q61]

lemma q84 {n : ℕ} (σe : Perm (Fin (n + 1))) (σo : Perm (Fin n)) (i : Fin (n + 1)) :
    q62 σe σo (Sum.inl (Quotient.mk _ i)) = Quotient.mk _ (q1 i) := by
  simp [q62]

lemma q90 {n : ℕ} (σe : Perm (Fin (n + 1))) (σo : Perm (Fin n)) (j : Fin n) :
    q62 σe σo (Sum.inr (Quotient.mk _ j)) = Quotient.mk _ (q7 j) := by
  simp [q62]

def q157 {n : ℕ} (σe : Perm (Fin (n + 1))) (σo : Perm (Fin n)) :
    Quotient (orb (combine σe σo)) ≃ Quotient (orb σe) ⊕ Quotient (orb σo) where
  toFun := q74 σe σo
  invFun := q62 σe σo
  left_inv q := by
    refine Quotient.inductionOn q ?_
    intro x
    by_cases hx : x.val % 2 = 0
    · rw [show x = q1 (q10 x hx) from (q8 x hx).symm]
      rw [q89, q84]
    · have ho : x.val % 2 = 1 := q15 hx
      rw [show x = q7 (q21 x ho) from (q11 x ho).symm]
      rw [q95, q90]
  right_inv s := by
    cases s with
    | inl q =>
      refine Quotient.inductionOn q ?_
      intro i
      rw [q84, q89]
    | inr q =>
      refine Quotient.inductionOn q ?_
      intro j
      rw [q90, q95]

lemma q85 {n : ℕ} (σe : Perm (Fin (n + 1))) (σo : Perm (Fin n)) :
    cycles (combine σe σo) = cycles σe + cycles σo := by
  rw [cycles_eq_quot, cycles_eq_quot, cycles_eq_quot, Nat.card_congr (q157 σe σo),
    Nat.card_sum]

abbrev Good (n : ℕ) :=
  {σ : Perm (Fin (2 * n + 1)) // keeps n σ ∧ cycles σ = n + 1}

def q149 (n : ℕ) :
    {p : Perm (Fin (n + 1)) × Perm (Fin n) // cycles p.1 + cycles p.2 = n + 1} ≃ Good n where
  toFun p := ⟨combine p.1.1 p.1.2, q16 p.1.1 p.1.2, by
    rw [q85]
    exact p.2⟩
  invFun σ := ⟨(q50 σ.1 σ.2.1, q67 σ.1 σ.2.1), by
    have h := q85 (q50 σ.1 σ.2.1) (q67 σ.1 σ.2.1)
    rw [q126 σ.1 σ.2.1] at h
    rw [← h]
    exact σ.2.2⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · exact q114 p.1.1 p.1.2
    · exact q125 p.1.1 p.1.2
  right_inv σ := by
    apply Subtype.ext
    exact q126 σ.1 σ.2.1

lemma q137 {n : ℕ} {k₁ k₂ : Fin (n + 2)}
    {σe₁ : Cyc (n + 1) k₁.val} {σo₁ : Cyc n (n + 1 - k₁.val)}
    {σe₂ : Cyc (n + 1) k₂.val} {σo₂ : Cyc n (n + 1 - k₂.val)}
    (hk : k₁ = k₂) (he : σe₁.1 = σe₂.1) (ho : σo₁.1 = σo₂.1) :
    (⟨k₁, σe₁, σo₁⟩ :
        Σ k : Fin (n + 2), Cyc (n + 1) k.val × Cyc n (n + 1 - k.val)) =
      ⟨k₂, σe₂, σo₂⟩ := by
  subst hk
  exact congrArg (Sigma.mk k₁) (Prod.ext (Subtype.ext he) (Subtype.ext ho))

noncomputable def q162 (n : ℕ) :
    (Σ k : Fin (n + 2), Cyc (n + 1) k.val × Cyc n (n + 1 - k.val)) ≃
      {p : Perm (Fin (n + 1)) × Perm (Fin n) // cycles p.1 + cycles p.2 = n + 1} where
  toFun := fun ⟨k, σe, σo⟩ => ⟨(σe.1, σo.1), by
    rw [σe.2, σo.2]
    omega⟩
  invFun p :=
    ⟨⟨cycles p.1.1, by
        have hle := q160 p.1.1
        omega⟩,
      ⟨p.1.1, rfl⟩,
      ⟨p.1.2, show cycles p.1.2 = n + 1 - cycles p.1.1 from by
        have hsum := p.2
        omega⟩⟩
  left_inv := fun ⟨k, σe, σo⟩ => by
    apply q137
    · apply Fin.ext
      exact σe.2
    · rfl
    · rfl
  right_inv p := by
    apply Subtype.ext
    rfl

lemma q115 (n : ℕ) :
    (q37 (n + 1) * q37 n).coeff (n + 1) =
      ∑ k ∈ range (n + 2), stirlingFirst (n + 1) k * stirlingFirst n (n + 1 - k) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
      (fun ij => (q37 (n + 1)).coeff ij.1 * (q37 n).coeff ij.2) (n + 1)]
  refine sum_congr rfl fun k _ => ?_
  simp [q139]

lemma q163 (n : ℕ) :
    Nat.card (Good n) =
      ∑ k ∈ range (n + 2), stirlingFirst (n + 1) k * stirlingFirst n (n + 1 - k) := by
  rw [← Nat.card_congr (q149 n), ← Nat.card_congr (q162 n)]
  haveI : ∀ k : Fin (n + 2), Finite (Cyc (n + 1) k.val × Cyc n (n + 1 - k.val)) := by
    intro k
    haveI := q64 (n + 1) k.val
    haveI := q64 n (n + 1 - k.val)
    infer_instance
  rw [Nat.card_sigma]
  simp_rw [Nat.card_prod, q156]
  simpa using Fin.sum_univ_eq_sum_range
    (fun k => stirlingFirst (n + 1) k * stirlingFirst n (n + 1 - k)) (n + 2)

lemma main_card (n : ℕ) (hn : 1 ≤ n) :
    Nat.card (Place n) =
      Nat.card {σ : Perm (Fin (2 * n + 1)) // keeps n σ ∧ cycles σ = n + 1} := by
  rw [q151, q91 n hn, q115]
  exact (q163 n).symm

end A187235

theorem OMA.solution : type_of% @OMA.S_oeis_a187235.main := by
  intro n hn
  exact A187235.main_card n hn

