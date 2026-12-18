import OMAStatements.S_mo_59855

namespace OMA.Minors59855

open MvPolynomial
open scoped BigOperators Matrix
open OMA.S_mo_59855

noncomputable section

private def A : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => if i.val = 0 ∧ j.val = 1 then -1 else 0

private def C : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => if i.val = 0 ∧ j.val = 2 ∨ i.val = 1 ∧ j.val = 0 then 1 else 0

private def D : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => if i.val = 2 ∧ j.val = 0 then -1 else 0

private abbrev Col := Fin 3 ⊕ Fin 3
private def M : Matrix (Fin 3) Col S := Block A 0 C D
private def J : Ideal S := MinorIdeal A 0 C D

private def k₁ : Fin 4 →₀ ℕ :=
  Finsupp.single 0 1 + Finsupp.single 2 1 + Finsupp.single 3 1

private def k₂ : Fin 4 →₀ ℕ :=
  Finsupp.single 1 1 + Finsupp.single 2 2

private abbrev x : S := X 0
private abbrev y : S := X 1
private abbrev z : S := X 2
private abbrev w : S := X 3

private def cols (a b c : Col) : Fin 3 → Col := ![a, b, c]
private def minor (a b c : Col) : S := (M.submatrix id (cols a b c)).det

private lemma columns (e : Fin 3 → Col) : cols (e 0) (e 1) (e 2) = e := by
  funext i
  fin_cases i <;> rfl

private lemma member_of_minor (a b c : Col) : minor a b c ∈ J :=
  Ideal.subset_span ⟨cols a b c, rfl⟩

private lemma M_entries (i : Fin 3) (j : Col) : (M i j).IsHomogeneous 1 := by
  have h {r : ℂ} (j : Fin 4) : (MvPolynomial.C r * X j : S).IsHomogeneous 1 :=
    (isHomogeneous_C (Fin 4) r).mul (isHomogeneous_X ℂ j)
  cases j with
  | inl j =>
    have hi : (if i = j then x else 0).IsHomogeneous 1 := by
      split
      · exact isHomogeneous_X ℂ _
      · exact isHomogeneous_zero (Fin 4) ℂ 1
    exact (hi.sub (h 2)).sub (h 3)
  | inr j =>
    have hi : (if i = j then y else 0).IsHomogeneous 1 := by
      split
      · exact isHomogeneous_X ℂ _
      · exact isHomogeneous_zero (Fin 4) ℂ 1
    exact (hi.sub (h 2)).sub (h 3)

private lemma one_minor_homogeneous (e : Fin 3 → Col) :
    ((M.submatrix id e).det).IsHomogeneous 3 := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, id_eq]
  have h (a b c : Fin 3) : (M 0 (e a) * M 1 (e b) * M 2 (e c)).IsHomogeneous 3 :=
    ((M_entries 0 (e a)).mul (M_entries 1 (e b))).mul (M_entries 2 (e c))
  exact (((((h 0 1 2).sub (h 0 2 1)).sub (h 1 0 2)).add (h 1 2 0)).add
    (h 2 0 1)).sub (h 2 1 0)

private lemma mul_coeff_at_degree {f : S} (hf : f.IsHomogeneous 3) (p : S)
    {k : Fin 4 →₀ ℕ} (hk : k.degree = 3) :
    coeff k (p * f) = coeff 0 p * coeff k f := by
  rw [coeff_mul]
  refine Finset.sum_eq_single (0, k) ?_ ?_
  · rintro ⟨a, b⟩ hab hne
    rcases eq_or_ne (coeff b f) 0 with h | h
    · simp [h]
    · have hb : b.degree = 3 := by
        rw [Finsupp.degree_eq_weight_one]
        exact hf h
      have hs : a + b = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have hd : a.degree + b.degree = k.degree := by
        exact ((Finsupp.degree : (Fin 4 →₀ ℕ) →+ ℕ).map_add a b).symm.trans
          (congrArg Finsupp.degree hs)
      have ha : a = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
      have hk' : b = k := by simpa [ha] using hs
      exact (hne (by simp [ha, hk'])).elim
  · simp

private abbrev Entry := Option (Fin 4 × ℤ)

private def entry (i : Fin 3) (j : Col) : Entry :=
  match j with
  | .inl j =>
    if i.val = j.val then some (0, 1)
    else if i.val = 0 ∧ j.val = 1 then some (2, 1) else none
  | .inr j =>
    if i.val = j.val then some (1, 1)
    else if i.val = 0 ∧ j.val = 2 ∨ i.val = 1 ∧ j.val = 0 then some (2, -1)
    else if i.val = 2 ∧ j.val = 0 then some (3, 1) else none

private def realize : Entry → S
  | none => 0
  | some (i, c) => monomial (Finsupp.single i 1) (c : ℂ)

private lemma realize_one (i : Fin 4) : realize (some (i, 1)) = (X i : S) := by
  simp [realize, MvPolynomial.X]

private lemma realize_neg_one (i : Fin 4) : realize (some (i, -1)) = -(X i : S) := by
  simp [realize, MvPolynomial.X, map_neg]

private lemma realize_none : realize none = 0 := rfl

private lemma realizes_matrix (i : Fin 3) (j : Col) : M i j = realize (entry i j) := by
  rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    norm_num [M, A, C, D, Block, entry, realize_one, realize_neg_one, realize_none, Fin.ext_iff, Fin.val_natCast,
      -Fin.val_eq_zero_iff]

private lemma c0 (a b c : Col) : cols a b c 0 = a := rfl
private lemma c1 (a b c : Col) : cols a b c 1 = b := rfl
private lemma c2 (a b c : Col) : cols a b c 2 = c := rfl

private lemma minor_expands (a b c : Col) :
    minor a b c =
      realize (entry 0 a) * realize (entry 1 b) * realize (entry 2 c) -
      realize (entry 0 a) * realize (entry 1 c) * realize (entry 2 b) -
      realize (entry 0 b) * realize (entry 1 a) * realize (entry 2 c) +
      realize (entry 0 b) * realize (entry 1 c) * realize (entry 2 a) +
      realize (entry 0 c) * realize (entry 1 a) * realize (entry 2 b) -
      realize (entry 0 c) * realize (entry 1 b) * realize (entry 2 a) := by
  rw [minor, Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, id_eq, c0, c1, c2, realizes_matrix]

private def termScore (d : Fin 4 → ℕ) (a b c : Entry) : ℤ :=
  match a, b, c with
  | some (i, k), some (j, l), some (s, r) =>
    if ∀ q : Fin 4, d q = (if i = q then 1 else 0) + (if j = q then 1 else 0) +
        (if s = q then 1 else 0) then k * l * r else 0
  | _, _, _ => 0

private lemma term_coefficient (d : Fin 4 →₀ ℕ) (a b c : Entry) :
    coeff d (realize a * realize b * realize c) = (termScore d a b c : ℂ) := by
  cases a with
  | none => simp [realize, termScore]
  | some a =>
    cases b with
    | none => simp [realize, termScore]
    | some b =>
      cases c with
      | none => simp [realize, termScore]
      | some c =>
        obtain ⟨i, k⟩ := a
        obtain ⟨j, l⟩ := b
        obtain ⟨s, r⟩ := c
        have hd : Finsupp.single i 1 + Finsupp.single j 1 + Finsupp.single s 1 = d ↔
            ∀ q : Fin 4, d q = (if i = q then 1 else 0) + (if j = q then 1 else 0) +
              (if s = q then 1 else 0) := by
          simp only [Finsupp.ext_iff, Finsupp.add_apply, Finsupp.single_apply]
          exact forall_congr' fun _ => eq_comm
        simp only [realize, termScore, monomial_mul, coeff_monomial, hd]
        split <;> simp_all

private def detScore (d : Fin 4 → ℕ) (a b c : Col) : ℤ :=
  termScore d (entry 0 a) (entry 1 b) (entry 2 c) -
  termScore d (entry 0 a) (entry 1 c) (entry 2 b) -
  termScore d (entry 0 b) (entry 1 a) (entry 2 c) +
  termScore d (entry 0 b) (entry 1 c) (entry 2 a) +
  termScore d (entry 0 c) (entry 1 a) (entry 2 b) -
  termScore d (entry 0 c) (entry 1 b) (entry 2 a)

private lemma minor_coefficient (d : Fin 4 →₀ ℕ) (a b c : Col) :
    coeff d (minor a b c) = (detScore d a b c : ℂ) := by
  rw [minor_expands]
  simp only [coeff_add, coeff_sub, term_coefficient, detScore, Int.cast_add, Int.cast_sub]

private def key₁ (i : Fin 4) : ℕ := if i.val = 1 then 0 else 1
private def key₂ (i : Fin 4) : ℕ := if i.val = 1 then 1 else if i.val = 2 then 2 else 0

private lemma as_key₁ : (k₁ : Fin 4 → ℕ) = key₁ := by
  funext i
  fin_cases i <;>
    norm_num [key₁, k₁, Finsupp.single_apply, Fin.ext_iff, Fin.val_natCast, -Fin.val_eq_zero_iff]

private lemma as_key₂ : (k₂ : Fin 4 → ℕ) = key₂ := by
  funext i
  fin_cases i <;>
    norm_num [key₂, k₂, Finsupp.single_apply, Fin.ext_iff, Fin.val_natCast, -Fin.val_eq_zero_iff]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma equal_scores : ∀ a b c : Col, detScore key₁ a b c = detScore key₂ a b c := by
  decide

private lemma minor_equal_coeff (a b c : Col) :
    coeff k₁ (minor a b c) = coeff k₂ (minor a b c) := by
  rw [minor_coefficient, minor_coefficient, as_key₁, as_key₂, equal_scores]

private lemma ideal_equal_coeff {p : S} (hp : p ∈ J) :
    ∀ r : S, coeff k₁ (r * p) = coeff k₂ (r * p) := by
  change p ∈ Ideal.span (Set.range fun e : Fin 3 → Col => (M.submatrix id e).det) at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨e, rfl⟩ := hp
    intro r
    rw [mul_coeff_at_degree (one_minor_homogeneous e) r (by simp [k₁, map_add]),
      mul_coeff_at_degree (one_minor_homogeneous e) r (by simp [k₂, map_add])]
    rw [← columns e]
    exact congrArg (fun t => coeff 0 r * t) (minor_equal_coeff _ _ _)
  | zero => simp
  | add p q _ _ hp hq => intro r; simp [mul_add, hp r, hq r]
  | smul a p _ hp => intro r; simpa [smul_eq_mul, mul_assoc] using hp (r * a)

private def witness : S := x * z * w

private lemma witness_not_mem : witness ∉ J := by
  intro h
  have he := ideal_equal_coeff h 1
  have hne : k₁ ≠ k₂ := by
    intro heq
    have hh := congrArg (fun q : Fin 4 →₀ ℕ => (q : Fin 4 → ℕ)) heq
    rw [as_key₁, as_key₂] at hh
    have hh' : key₁ 0 = key₂ 0 := congrFun hh 0
    norm_num [key₁, key₂] at hh'
  have hw : witness = monomial k₁ (1 : ℂ) := by
    simp [witness, k₁, MvPolynomial.X, monomial_mul]
  simpa [hw, coeff_monomial, hne] using he

private lemma minor_023 : minor (.inl 0) (.inl 2) (.inr 0) = x * x * z := by
  norm_num [minor_expands, entry, realize_one, realize_neg_one, realize_none, Fin.val_natCast]
  <;> ring

private lemma minor_035 : minor (.inl 0) (.inr 0) (.inr 2) = -(x * y * z) := by
  norm_num [minor_expands, entry, realize_one, realize_neg_one, realize_none, Fin.val_natCast]
  <;> ring

private lemma minor_235 : minor (.inl 2) (.inr 0) (.inr 2) = -(x * z * z) := by
  norm_num [minor_expands, entry, realize_one, realize_neg_one, realize_none, Fin.val_natCast]
  <;> ring

private lemma minor_134 : minor (.inl 1) (.inr 0) (.inr 1) = -(y * z * w) := by
  norm_num [minor_expands, entry, realize_one, realize_neg_one, realize_none, Fin.val_natCast]
  <;> ring

private lemma minor_045 : minor (.inl 0) (.inr 1) (.inr 2) = x * y * y := by
  norm_num [minor_expands, entry, realize_one, realize_neg_one, realize_none, Fin.val_natCast]
  <;> ring

private lemma minor_135 :
    minor (.inl 1) (.inr 0) (.inr 2) = -(y * z * z + x * y * y + witness) := by
  norm_num [minor_expands, entry, realize_one, realize_neg_one, realize_none, Fin.val_natCast, witness]
  <;> ring

private lemma product_mem (i : Fin 4) : X i * witness ∈ J := by
  have h1 : x * x * z ∈ J := minor_023 ▸ member_of_minor _ _ _
  have h2 : x * y * z ∈ J := J.neg_mem_iff.mp (minor_035 ▸ member_of_minor _ _ _)
  have h3 : x * z * z ∈ J := J.neg_mem_iff.mp (minor_235 ▸ member_of_minor _ _ _)
  have h4 : y * z * w ∈ J := J.neg_mem_iff.mp (minor_134 ▸ member_of_minor _ _ _)
  have h5 : x * y * y ∈ J := minor_045 ▸ member_of_minor _ _ _
  have h6 : y * z * z + x * y * y + witness ∈ J :=
    J.neg_mem_iff.mp (minor_135 ▸ member_of_minor _ _ _)
  have h7 : y * z * z + witness ∈ J := by
    convert J.sub_mem h6 h5 using 1
    ring
  fin_cases i
  · change x * witness ∈ J
    convert J.mul_mem_left w h1 using 1
    unfold witness
    ring
  · change y * witness ∈ J
    convert J.mul_mem_left w h2 using 1
    unfold witness
    ring
  · change z * witness ∈ J
    convert J.mul_mem_left w h3 using 1
    unfold witness
    ring
  · change w * witness ∈ J
    convert J.sub_mem (J.mul_mem_left w h7) (J.mul_mem_left z h4) using 1
    unfold witness
    ring

private def cocycle : Finset (Fin 4) → K := fun _ => algebraMap S K witness

private lemma is_cycle : CechCycle J 3 1 cocycle := by
  constructor
  · intro t ht
    obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp ht
    refine ⟨1, X i * witness, product_mem i, ?_, ?_⟩
    · have hw : witness.IsHomogeneous 3 :=
        ((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 2)).mul (isHomogeneous_X ℂ 3)
      simpa using (isHomogeneous_X ℂ i).mul hw
    · have hne : algebraMap S K (X i) ≠ 0 :=
        by simpa using (IsFractionRing.injective S K).ne (X_ne_zero i)
      simp only [Finset.prod_singleton, pow_one, map_mul, cocycle]
      exact (div_eq_iff hne).2 (mul_comm _ _)
  · intro t ht
    have ht' : t.card = 2 := ht
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp ht'
    rcases lt_or_gt_of_ne hab with h | h
    · simp [CechD, cocycle, Finset.sum_insert, Finset.filter_insert, Finset.filter_singleton, hab, h, not_lt_of_ge h.le]
    · simp [CechD, cocycle, Finset.sum_insert, Finset.filter_insert, Finset.filter_singleton, hab, h, not_lt_of_ge h.le]

private lemma not_boundary : ¬ CechBoundary J 3 1 cocycle := by
  intro h
  simp only [CechBoundary, one_ne_zero, if_false, Nat.sub_self] at h
  obtain ⟨u, hu, hu'⟩ := h
  have he := hu' ({0} : Finset (Fin 4)) (by simp)
  have he' : u ∅ = algebraMap S K witness := by simpa [CechD, cocycle] using he
  obtain ⟨k, b, hb, _, hfrac⟩ := hu ∅ (by simp)
  have hh : b = witness := (IsFractionRing.injective S K) (by
    simpa [he'] using hfrac)
  exact witness_not_mem (hh ▸ hb)

end

end OMA.Minors59855

open OMA.Minors59855 OMA.S_mo_59855 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_59855.main) := by
  intro h
  have hr := h 3 (by decide) A 0 C D
  exact not_boundary (hr.1 1 (by decide) 3 (by norm_num) cocycle is_cycle)
