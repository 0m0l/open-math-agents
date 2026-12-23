import OMAStatements.S_arxiv_2301_12484
open AddMonoidAlgebra (induction_linear liftNCRingHom liftNCRingHom_single)
open Equiv (ofBijective prod_comp refl sum_comp)
open Fin (castSucc ext_iff lt_def sum_univ_succ val val_castSucc val_last val_rev val_succ val_zero)
open Finset (HasAntidiagonal Ici Iic Iio Ioi card_bij card_le_card le_sup mem_Iic mem_Iio mem_Ioi mem_erase mem_image mem_image_of_mem mem_insert mem_insert_of_mem mem_insert_self mem_map mem_of_mem_erase mem_product mem_singleton mem_union mul_sum prod_const_one prod_empty prod_eq_zero prod_insert prod_ite prod_ne_zero_iff prod_pow_eq_pow_sum range_zero single_le_sum subset_univ sum_add_distrib sum_bij sum_comm sum_congr sum_eq_single sum_eq_zero sum_filter sum_image sum_insert sum_map sum_mul sum_range_id sum_range_succ sum_sub_distrib sum_subset)
open Fintype (prod_sum_type sum_equiv sum_prod_type)
open Function (Injective comp_apply update update_of_ne)
open HahnSeries (SummableFamily coeff_eq_zero_of_lt_orderTop coeff_single_mul coeff_single_of_ne coeff_sum embDomain_of_notMem_range le_orderTop_iff_forall min_orderTop_le_orderTop_add ofPowerSeries ofPowerSeries_apply ofPowerSeries_apply_coeff of_symm_smul_of_eq_mul orderTop_add_le_mul orderTop_le_of_coeff_ne_zero orderTop_mul orderTop_ne_top orderTop_neg orderTop_one orderTop_single_le orderTop_zero)
open Int (natCast_nonneg toNat_of_nonneg)
open Matrix (det det_apply det_mul det_mul_column det_transpose diagonal diagonal_mul fromBlocks mulVec mul_apply of_apply submatrix_apply transpose_apply vecMul vecMul_apply_eq_sum vecMul_vecMul)
open Nat (cast_ofNat cast_one cast_sub cast_sum cast_zero choose_one_right le_succ lt_succ_of_le mul_succ sub_le)
open Polynomial (coe_mul coeff_coe degree_lt_iff_coeff_zero revAt_le)
open PowerSeries (coeff_expand coeff_expand_mul coeff_map coeff_mk coeff_monomial_same coeff_mul coeff_one map mk monomial_eq_C_mul_X_pow monomial_zero_eq_C_apply rescale_X)
open WithTop (coe_add coe_le_coe coe_lt_coe coe_zero ne_top_iff_exists top_ne_coe)
/- Primc's type D partition identity, via the moment recurrence and determinant
   method of Yao, arXiv:2612.01028. Cauchy–Binet lemmas adapted from OMA.P_mo_324744
   (proofs/mo-324744.lean, lines 340–478, commit 0b8b2cf95134ba80ad68fb567f97de47e692f89a).
   The coefficient quotient and period decomposition reuse the companion type A work. -/
namespace OMA.CMPP
noncomputable section
open Classical BigOperators
inductive Family where
  | typeA
  | typeD
  deriving DecidableEq
def rowGap (kind : Family) (n : ℕ) : ℕ :=
  if kind = .typeA then 2 * n - 1 else 2 * n - 2
def Zaa {n : ℕ} (k : Fin (n + 1) → ℕ) : ℕ := ∑ i, k i
def Zab {n : ℕ} (k : Fin (n + 1) → ℕ) (i : Fin (n + 1)) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), k j
def Zac {n : ℕ} (kind : Family) (k : Fin (n + 1) → ℕ)
    (r : Fin (rowGap kind n + 1)) : ℕ :=
  if r.val = 0 then k 0
  else if kind = .typeD ∧ r.val = rowGap kind n then k (Fin.last n)
  else if h : r.val % 2 = 1 ∧ (r.val + 1) / 2 < n + 1 then
    k ⟨(r.val + 1) / 2, h.2⟩
  else 0
abbrev Cell (d : ℕ) := Fin (d + 1) × ℤ
abbrev Zad (d : ℕ) := ℤ × Fin (d + 1)
def Zae {d : ℕ} (c : Cell d) : Prop :=
  -1 ≤ c.2 ∧ c.2 % 2 = (c.1.val : ℤ) % 2
def path {d : ℕ} (p : Fin (d + 1) → ℤ) : Prop :=
  (∀ r, Zae (r, p r)) ∧
    ∀ r s, r.val + 1 = s.val → |p r - p s| = 1
def Zaf {d : ℕ} (c : Cell d) : Zad d :=
  ((c.2 - c.1.val - 2) / 2, c.1)
def Zag {d : ℕ} (i : Zad d) : ℤ := i.1 + i.2.val
def cellOf {d : ℕ} (i : Zad d) : Cell d := (i.2, i.1 + Zag i + 2)
def within {d : ℕ} (i j : Zad d) : Prop :=
  j.1 ≤ i.1 ∧ Zag i ≤ Zag j
def nested {d : ℕ} (s : Finset (Zad d)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, within i j ∨ within j i
theorem Zah {d : ℕ} (i : Zad d) : Zaf (cellOf i) = i := by
  rcases i with ⟨a, r⟩
  simp only [Zaf, cellOf, Zag, Prod.mk.injEq, and_true]
  omega
theorem Zai {d : ℕ} (c : Cell d) (hc : Zae c) :
    cellOf (Zaf c) = c := by
  rcases c with ⟨r, j⟩
  simp only [Zae] at hc
  simp only [cellOf, Zaf, Zag, Prod.mk.injEq, true_and]
  omega
theorem Zaj {d : ℕ} (a b : Cell d) (ha : Zae a) (hb : Zae b) :
    (within (Zaf a) (Zaf b) ∨ within (Zaf b) (Zaf a)) ↔
      |a.2 - b.2| ≤ |(a.1.val : ℤ) - b.1.val| := by
  simp only [Zae] at ha hb
  simp only [within, Zaf, Zag]
  rcases le_total a.2 b.2 with hj | hj <;> rcases le_total a.1.val b.1.val with hr | hr
  · rw [abs_of_nonpos (by omega : a.2 - b.2 ≤ 0),
      abs_of_nonpos (by omega : (a.1.val : ℤ) - b.1.val ≤ 0)]
    omega
  · rw [abs_of_nonpos (by omega : a.2 - b.2 ≤ 0),
      abs_of_nonneg (by omega : 0 ≤ (a.1.val : ℤ) - b.1.val)]
    omega
  · rw [abs_of_nonneg (by omega : 0 ≤ a.2 - b.2),
      abs_of_nonpos (by omega : (a.1.val : ℤ) - b.1.val ≤ 0)]
    omega
  · rw [abs_of_nonneg (by omega : 0 ≤ a.2 - b.2),
      abs_of_nonneg (by omega : 0 ≤ (a.1.val : ℤ) - b.1.val)]
    omega
theorem Zak {d : ℕ} {p : Fin (d + 1) → ℤ} (hp : path p)
    (r s : Fin (d + 1)) : |p r - p s| ≤ |(r.val : ℤ) - s.val| := by
  have forward (m : ℕ) (r s : Fin (d + 1)) (hs : s.val = m) (hle : r.val ≤ s.val) :
      |p r - p s| ≤ (s.val : ℤ) - r.val := by
    induction m generalizing r s with
    | zero =>
      have he : r = s := Fin.ext (by omega)
      simp [he]
    | succ m ih =>
      by_cases he : r = s
      · simp [he]
      let t : Fin (d + 1) := ⟨m, by have := s.isLt; omega⟩
      have hne : r.val ≠ s.val := fun h => he (Fin.ext h)
      have hrt : r.val ≤ t.val := by dsimp [t]; omega
      have ht : t.val + 1 = s.val := by dsimp [t]; omega
      calc
        |p r - p s| = |p r - p t + (p t - p s)| := by
          congr 1
          ring
        _ ≤ |p r - p t| + |p t - p s| := abs_add_le _ _
        _ ≤ (s.val : ℤ) - r.val := by
          have hi := ih r t rfl hrt
          rw [hp.2 t s ht]
          omega
  rcases le_total r.val s.val with h | h
  · rw [abs_of_nonpos (by omega : (r.val : ℤ) - s.val ≤ 0)]
    have := forward s.val r s rfl h
    omega
  · rw [abs_sub_comm (p r) (p s), abs_of_nonneg (by omega : 0 ≤ (r.val : ℤ) - s.val)]
    exact forward r.val s r rfl h
theorem Zal {d : ℕ} (cells : Finset (Cell d))
    (ha : ∀ c ∈ cells, Zae c)
    (hc : ∀ a ∈ cells, ∀ b ∈ cells, |a.2 - b.2| ≤ |(a.1.val : ℤ) - b.1.val|) :
    ∃ p, path p ∧ ∀ c ∈ cells, p c.1 = c.2 := by
  by_cases hnon : cells.Nonempty
  · let upper (r : Fin (d + 1)) (c : Cell d) := c.2 + |(r.val : ℤ) - c.1.val|
    let p (r : Fin (d + 1)) := (cells.image (upper r)).min' (hnon.image _)
    have below (r : Fin (d + 1)) (c : Cell d) (hmem : c ∈ cells) : p r ≤ upper r c :=
      Finset.min'_le _ _ (mem_image_of_mem _ hmem)
    have attains (r : Fin (d + 1)) : ∃ c ∈ cells, upper r c = p r :=
      mem_image.mp (Finset.min'_mem _ (hnon.image _))
    have par (r : Fin (d + 1)) : Zae (r, p r) := by
      obtain ⟨c, hm, hp⟩ := attains r
      have h := ha c hm
      simp only [Zae] at h ⊢
      rw [← hp]
      dsimp only [upper]
      rcases le_total c.1.val r.val with hl | hl
      · rw [abs_of_nonneg (by omega : 0 ≤ (r.val : ℤ) - c.1.val)]
        omega
      · rw [abs_of_nonpos (by omega : (r.val : ℤ) - c.1.val ≤ 0)]
        omega
    refine ⟨p, ⟨par, ?_⟩, ?_⟩
    · intro r s hrs
      have move (c : Cell d) : |upper r c - upper s c| ≤ 1 := by
        dsimp only [upper]
        rw [abs_le]
        by_cases hle : c.1.val ≤ r.val
        · rw [abs_of_nonneg (by omega : 0 ≤ (r.val : ℤ) - c.1.val),
            abs_of_nonneg (by omega : 0 ≤ (s.val : ℤ) - c.1.val)]
          omega
        · rw [abs_of_nonpos (by omega : (r.val : ℤ) - c.1.val ≤ 0),
            abs_of_nonpos (by omega : (s.val : ℤ) - c.1.val ≤ 0)]
          omega
      obtain ⟨a, ha', heqa⟩ := attains r
      obtain ⟨b, hb', heqb⟩ := attains s
      have har := below s a ha'
      have hbr := below r b hb'
      have had := (abs_le.mp (move a)).1
      have hbd := (abs_le.mp (move b)).2
      have hpr := (par r).2
      have hps := (par s).2
      change (p r) % 2 = (r.val : ℤ) % 2 at hpr
      change (p s) % 2 = (s.val : ℤ) % 2 at hps
      rcases le_total (p r) (p s) with hle | hle
      · rw [abs_of_nonpos (by omega : p r - p s ≤ 0)]
        omega
      · rw [abs_of_nonneg (by omega : 0 ≤ p r - p s)]
        omega
    · intro c hm
      have hh := below c.1 c hm
      have hupper : upper c.1 c = c.2 := by simp [upper]
      rw [hupper] at hh
      obtain ⟨b, hb, hp⟩ := attains c.1
      have hdiff := (abs_le.mp (hc c hm b hb)).2
      have hge : c.2 ≤ upper c.1 b := by
        dsimp only [upper]
        omega
      exact le_antisymm hh (hp ▸ hge)
  · have hempty := Finset.not_nonempty_iff_eq_empty.mp hnon
    refine ⟨fun r => (r.val : ℤ), ⟨fun r => ⟨?_, rfl⟩, ?_⟩, ?_⟩
    · change -1 ≤ (r.val : ℤ)
      omega
    · intro r s hrs
      rw [abs_of_nonpos (by omega : (r.val : ℤ) - s.val ≤ 0)]
      omega
    · simp [hempty]
theorem Zam {d H : ℕ} (entry : Cell d → ℕ) :
    (∀ p, path p → (∑ r, entry (r, p r)) ≤ H) ↔
      ∀ s : Finset (Zad d), nested s → (∀ i ∈ s, Zae (cellOf i)) →
        (∑ i ∈ s, entry (cellOf i)) ≤ H := by
  have sum_on_path (p : Fin (d + 1) → ℤ) (hp : path p) :
      (∑ x ∈ Finset.univ.image (fun r => Zaf (r, p r)), entry (cellOf x)) =
        ∑ r, entry (r, p r) := by
    rw [sum_image]
    · exact sum_congr rfl (fun r _ => congrArg entry (Zai _ (hp.1 r)))
    · intro r _ s _ hrs
      exact congrArg Prod.snd hrs
  constructor
  · intro h s hn ha
    let cells := s.image cellOf
    have ha' : ∀ c ∈ cells, Zae c := by
      intro c hc
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hc
      exact ha i hi
    have hc : ∀ a ∈ cells, ∀ b ∈ cells, |a.2 - b.2| ≤ |(a.1.val : ℤ) - b.1.val| := by
      intro a ha₁ b hb₁
      obtain ⟨i, hi, rfl⟩ := mem_image.mp ha₁
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hb₁
      apply (Zaj _ _ (ha i hi) (ha j hj)).1
      simpa only [Zah] using hn i hi j hj
    obtain ⟨p, hp, he⟩ := Zal cells ha' hc
    have hsub : s ⊆ Finset.univ.image (fun r => Zaf (r, p r)) := by
      intro i hi
      have hpi := he (cellOf i) (mem_image_of_mem cellOf hi)
      refine mem_image.mpr ⟨(cellOf i).1, Finset.mem_univ _, ?_⟩
      rw [hpi]
      exact Zah i
    calc
      (∑ i ∈ s, entry (cellOf i)) ≤
          ∑ i ∈ Finset.univ.image (fun r => Zaf (r, p r)), entry (cellOf i) :=
        Finset.sum_le_sum_of_subset hsub
      _ = ∑ r, entry (r, p r) := sum_on_path p hp
      _ ≤ H := h p hp
  · intro h p hp
    rw [← sum_on_path p hp]
    apply h
    · intro i hi j hj
      obtain ⟨r, _, rfl⟩ := mem_image.mp hi
      obtain ⟨s, _, rfl⟩ := mem_image.mp hj
      exact (Zaj _ _ (hp.1 r) (hp.1 s)).2 (Zak hp r s)
    · intro i hi
      obtain ⟨r, _, rfl⟩ := mem_image.mp hi
      rw [Zai _ (hp.1 r)]
      exact hp.1 r
abbrev Zan (d N : ℕ) := Fin (d + 1) → Fin N → Fin (N + 1)
def weight {d N : ℕ} (f : Zan d N) : ℕ :=
  ∑ r, ∑ j, (j.val + 1) * (f r j).val
def Zao {d N : ℕ} (boundary : Fin (d + 1) → ℕ) (f : Zan d N)
    (c : Cell d) : ℕ :=
  if c.2 ≤ 0 then boundary c.1
  else if h : c.2.toNat - 1 < N then (f c.1 ⟨c.2.toNat - 1, h⟩).val
  else 0
def Zap {d N : ℕ} (H : ℕ) (boundary : Fin (d + 1) → ℕ) (f : Zan d N) : Prop :=
  weight f = N ∧ (∀ r j, r.val % 2 ≠ (j.val + 1) % 2 → (f r j).val = 0) ∧
    ∀ p, path p → (∑ r, Zao boundary f (r, p r)) ≤ H
def Zaq {n : ℕ} (kind : Family) (k : Fin (n + 1) → ℕ) (N : ℕ) : ℕ :=
  Nat.card {f : Zan (rowGap kind n) N // Zap (Zaa k) (Zac kind k) f}
open OMA.S_arxiv_2301_12484 (Row boundary entry admissible partitionCount) in
theorem Zar {n : ℕ} (hn : 2 ≤ n) (k : Fin (n + 1) → ℕ) (N : ℕ) :
    partitionCount k N = Zaq .typeD k N := by
  let d := rowGap .typeD n
  have hd : 2 * n - 1 = d + 1 := by dsimp [d, rowGap]; omega
  let e : Row n ≃ Fin (d + 1) := finCongr hd
  have v₁ (r : Row n) : (e r).val = r.val := rfl
  have v₂ (r : Fin (d + 1)) : (e.symm r).val = r.val := rfl
  let E : OMA.S_arxiv_2301_12484.Frequencies n N ≃ Zan d N :=
    { toFun := fun f r => f (e.symm r)
      invFun := fun f r => f (e r)
      left_inv := fun f => funext fun r => congrArg f (e.symm_apply_apply r)
      right_inv := fun f => funext fun r => congrArg f (e.apply_symm_apply r) }
  have boundary_eq (r : Row n) :
      Zac .typeD k (e r) = boundary k r := by
    have ht : r.val = rowGap .typeD n ↔ r.val + 2 = 2 * n := by simp [rowGap]; omega
    have hvalid : (r.val + 1) / 2 < n + 1 := by have := r.isLt; omega
    simp only [Zac, boundary, v₁, true_and, ht, hvalid, and_true]
    split_ifs <;> rfl
  have entry_eq (f : OMA.S_arxiv_2301_12484.Frequencies n N)
      (r : Row n) (x : ℕ) :
      Zao (Zac .typeD k) (E f) (e r, (x : ℤ) - 1) =
        entry k f r x := by
    have hx : (x : ℤ) - 1 ≤ 0 ↔ x ≤ 1 := by omega
    have hix : ((x : ℤ) - 1).toNat - 1 = x - 2 := by omega
    simp only [Zao, entry, hx, hix, boundary_eq]
    split_ifs with _ h
    · rfl
    · have he : E f (e r) = f r := congrArg f (e.symm_apply_apply r)
      rw [he]
    · rfl
  have par (i x : ℕ) : ((x : ℤ) - 1) % 2 = (i : ℤ) % 2 ↔ (i + x) % 2 = 1 := by omega
  have step (x y : ℕ) : |((x : ℤ) - 1) - ((y : ℤ) - 1)| = 1 ↔
      y = x + 1 ∨ x = y + 1 := by
    rcases le_total x y with h | h
    · rw [abs_of_nonpos (by omega : (x : ℤ) - 1 - ((y : ℤ) - 1) ≤ 0)]
      omega
    · rw [abs_of_nonneg (by omega : 0 ≤ (x : ℤ) - 1 - ((y : ℤ) - 1))]
      omega
  have matched (f : OMA.S_arxiv_2301_12484.Frequencies n N) :
      ((∑ r, ∑ c, (c.val + 1) * (f r c).val) = N ∧ admissible k f) ↔
        Zap (Zaa k) (Zac .typeD k) (E f) := by
    have hweight : (∑ r, ∑ c, (c.val + 1) * (f r c).val) = weight (E f) := by
      exact sum_equiv e _ _ (fun r => by simp [E, e.symm_apply_apply])
    rw [hweight]
    constructor
    · rintro ⟨hw, hpar, hp⟩
      refine ⟨hw, fun r c hr => hpar (e.symm r) c (by rw [v₂]; exact hr), ?_⟩
      intro p hp'
      let x (r : Row n) := (p (e r) + 1).toNat
      have hx (r : Row n) : (x r : ℤ) - 1 = p (e r) := by
        have h := (hp'.1 (e r)).1
        change -1 ≤ p (e r) at h
        dsimp only [x]
        rw [toNat_of_nonneg (by omega)]
        omega
      have hx₁ (r : Row n) : (r.val + x r) % 2 = 1 := by
        apply (par r.val (x r)).mp
        rw [hx, ← v₁ r]
        exact (hp'.1 (e r)).2
      have hx₂ (r t : Row n) (hrt : t.val = r.val + 1) :
          x t = x r + 1 ∨ x r = x t + 1 := by
        apply (step _ _).mp
        rw [hx, hx]
        exact hp'.2 (e r) (e t) (by rw [v₁, v₁, hrt])
      have sum_eq : (∑ r, entry k f r (x r)) =
          ∑ r, Zao (Zac .typeD k) (E f) (r, p r) :=
        sum_equiv e _ _ (fun r => by rw [← hx r, entry_eq])
      rw [← sum_eq]
      exact hp x hx₁ hx₂
    · rintro ⟨hw, hpar, hp⟩
      refine ⟨hw, fun r c hr => ?_, ?_⟩
      · have h := hpar (e r) c (by rwa [v₁])
        change (f (e.symm (e r)) c).val = 0 at h
        simpa only [e.symm_apply_apply] using h
      · intro x hx₁ hx₂
        let p (r : Fin (d + 1)) := (x (e.symm r) : ℤ) - 1
        have hp' : path p := by
          constructor
          · intro r
            change -1 ≤ p r ∧ p r % 2 = (r.val : ℤ) % 2
            exact ⟨by dsimp [p]; omega, by rw [← v₂ r]; exact (par _ _).mpr (hx₁ (e.symm r))⟩
          · intro r t hrt
            exact (step _ _).mpr (hx₂ (e.symm r) (e.symm t) (by rw [v₂, v₂, ← hrt]))
        have sum_eq : (∑ r, entry k f r (x r)) =
            ∑ r, Zao (Zac .typeD k) (E f) (r, p r) := by
          apply sum_equiv e _ _
          intro r
          simp only [p, e.symm_apply_apply, entry_eq]
        rw [sum_eq]
        exact hp p hp'
  unfold partitionCount Zaq
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact E.subtypeEquiv (fun f => by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using matched f)
abbrev Zas := LaurentSeries ℚ
def scale (d : ℕ) : ℕ := 24 * d
def qInt (s : ℕ) (e : ℤ) : Zas := HahnSeries.single ((s : ℤ) * e) 1
theorem Zat (s : ℕ) : qInt s 0 = 1 := by
  simp [qInt, HahnSeries.single_zero_one]
theorem Zau (s : ℕ) (e f : ℤ) : qInt s (e + f) = qInt s e * qInt s f := by
  simp [qInt, HahnSeries.single_mul_single, mul_add]
theorem Zav (s : ℕ) (e : ℤ) :
    (qInt s e).orderTop = (((s : ℤ) * e : ℤ) : WithTop ℤ) := by
  exact HahnSeries.orderTop_single one_ne_zero
theorem Zaw (s : ℕ) (e : ℤ) : qInt s e ≠ 0 := by
  intro he
  have h := Zav s e
  rw [he, orderTop_zero] at h
  exact top_ne_coe h
theorem Zax (s : ℕ) (e : ℤ) (n : ℕ) : (qInt s e) ^ n = qInt s (e * n) := by
  induction n with
  | zero => simp [Zat]
  | succ n ih => rw [pow_succ, ih, ← Zau, Nat.cast_succ, mul_add, mul_one]
theorem Zay {s : ℕ} (hs : 0 < s) {e : ℤ} (he : 0 < e) :
    (1 - qInt s e).orderTop = 0 := by
  rw [HahnSeries.orderTop_sub, orderTop_one]
  rw [orderTop_one, Zav]
  exact_mod_cast mul_pos (Int.natCast_pos.mpr hs) he
theorem Zaz {s : ℕ} (hs : 0 < s) {e : ℤ} (he : 0 < e) :
    1 - qInt s e ≠ 0 := by
  intro h
  simpa [h] using Zay hs he
theorem ZaA {f : Zas} (h : f.orderTop = 0) : (f⁻¹).orderTop = 0 := by
  have hf : f ≠ 0 := by
    intro hzero
    rw [hzero, orderTop_zero] at h
    exact top_ne_coe h
  calc
    (f⁻¹).orderTop = f.orderTop + (f⁻¹).orderTop := by rw [h, zero_add]
    _ = (f * f⁻¹).orderTop := (orderTop_mul f f⁻¹).symm
    _ = 0 := by rw [mul_inv_cancel₀ hf, orderTop_one]
theorem ZaB {f : Zas} (h : f.orderTop = 0) (j : ℕ) : (f ^ j).orderTop = 0 := by
  induction j with
  | zero => rw [pow_zero, orderTop_one]
  | succ j ih => rw [pow_succ, orderTop_mul, ih, h, zero_add]
theorem ZaC {ι : Type} (S : Finset ι) (f : ι → Zas) (a : WithTop ℤ)
    (h : ∀ i ∈ S, a ≤ (f i).orderTop) : a ≤ (∑ i ∈ S, f i).orderTop := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi]
    refine le_trans (le_min (h i (mem_insert_self _ _)) (ih ?_))
      min_orderTop_le_orderTop_add
    exact fun t ht => h t (mem_insert_of_mem ht)
def qRat (s : ℕ) (e : ℚ) : Zas := HahnSeries.single ⌊(s : ℚ) * e⌋ 1
def ZaD {R : Type} [CommRing R] (factor : ℕ → PowerSeries R) : PowerSeries R :=
  mk fun N => PowerSeries.coeff N (∏ j ∈ Finset.range (N + 1), factor j)
def ZaE (s a step M : ℕ) : PowerSeries ℚ :=
  ∏ j ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries ℚ) ^ (s * (a + step * j)))
def ZaF (s a step : ℕ) : PowerSeries ℚ :=
  ZaD (fun j => 1 - PowerSeries.X ^ (s * (a + step * j)))
def ZaG (s a step : ℕ) : Zas :=
  (ZaF s a step : PowerSeries ℚ)
theorem ZaH {n k : ℕ} (h : n < k) (f : PowerSeries ℚ) :
    PowerSeries.coeff n (f * (1 - PowerSeries.X ^ k)) = PowerSeries.coeff n f := by
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', if_neg (not_le.mpr h), sub_zero]
theorem ZaI {s a step n M : ℕ} (hs : 0 < s) (hstep : 0 < step)
    (hM : n + 1 ≤ M) :
    PowerSeries.coeff n (ZaE s a step M) = PowerSeries.coeff n (ZaF s a step) := by
  induction M with
  | zero => omega
  | succ M ih =>
    by_cases h : n + 1 ≤ M
    · have hh : n < s * (a + step * M) := by
        have h₁ := Nat.le_mul_of_pos_left M hstep
        have h₂ := Nat.le_mul_of_pos_left (a + step * M) hs
        omega
      rw [show ZaE s a step (M + 1) = ZaE s a step M *
          (1 - PowerSeries.X ^ (s * (a + step * M))) from Finset.prod_range_succ _ _,
        ZaH hh, ih h]
    · have h' : M = n := by omega
      subst M
      simp only [ZaF, ZaD, coeff_mk, ZaE]
theorem ZaJ {s a step : ℕ} (hs : 0 < s) (hstep : 0 < step) :
    ZaF s a step = (1 - PowerSeries.X ^ (s * a)) * ZaF s (a + step) step := by
  have hsplit (M : ℕ) : ZaE s a step (M + 1) =
      (1 - PowerSeries.X ^ (s * a)) * ZaE s (a + step) step M := by
    unfold ZaE
    rw [Finset.prod_range_succ', mul_comm]
    simp [Nat.mul_add, Nat.add_assoc, Nat.add_comm]
  apply PowerSeries.ext
  intro n
  rw [← ZaI (M := n + 1 + 1) hs hstep (by omega), hsplit,
    coeff_mul, coeff_mul]
  refine sum_congr rfl fun ij hij => ?_
  have h : ij.2 ≤ n := by have := HasAntidiagonal.mem_antidiagonal.mp hij; omega
  rw [ZaI hs hstep (by omega : ij.2 + 1 ≤ n + 1)]
theorem ZaK {s a step : ℕ} (hs : 0 < s) (hstep : 0 < step) :
    ZaG s a step = (1 - qInt s a) * ZaG s (a + step) step := by
  let φ := ofPowerSeries ℤ ℚ
  change φ (ZaF s a step) = _
  rw [ZaJ hs hstep, map_mul, map_sub, map_one]
  have h : φ (PowerSeries.X ^ (s * a)) = qInt s a := by
    dsimp only [φ]
    rw [HahnSeries.ofPowerSeries_X_pow, qInt, Nat.cast_mul]
  rw [h]
  rfl
theorem ZaL {s a step : ℕ} (hs : 0 < s) (ha : 0 < a) : ZaG s a step ≠ 0 := by
  intro hz
  have hz₀ := congrArg (fun f : Zas => f.coeff 0) hz
  change (ofPowerSeries ℤ ℚ (ZaF s a step)).coeff (↑(0 : ℕ) : ℤ) = _ at hz₀
  rw [ofPowerSeries_apply_coeff, HahnSeries.coeff_zero] at hz₀
  have hp : s * a ≠ 0 := mul_ne_zero (Nat.ne_of_gt hs) (Nat.ne_of_gt ha)
  simp [ZaF, ZaD, Finset.range_one, hp, Ne.symm hp] at hz₀
def ZaM (s a step : ℕ) : Zas :=
  ZaG s a step * ZaG s (step - a) step
def ZaN (s : ℕ) (count : ℕ → ℕ) : Zas :=
  ((mk fun m => if s ∣ m then (count (m / s) : ℚ) else 0) : PowerSeries ℚ)
def ZaO (n m : ℕ) : Finset (Fin n → Fin m) :=
  Finset.univ.filter StrictMono
lemma ZaP {n m : ℕ} {α : Type*} [AddCommMonoid α]
    (F : (Fin n → Fin m) → α) (hzero : ∀ f : Fin n → Fin m, ¬ Injective f → F f = 0) :
    ∑ f : Fin n → Fin m, F f =
      ∑ c ∈ ZaO n m, ∑ τ : Equiv.Perm (Fin n), F (c ∘ τ) := by
  have h1 : ∑ f : Fin n → Fin m, F f =
      ∑ f ∈ Finset.univ.filter Injective, F f := by
    rw [sum_filter]
    apply sum_congr rfl
    intro f _
    by_cases hf : Injective f
    · simp [hf]
    · simp [hf, hzero f hf]
  rw [h1, ← Finset.sum_product']
  symm
  apply sum_bij (fun (p : (Fin n → Fin m) × Equiv.Perm (Fin n)) _ => p.1 ∘ p.2)
  · intro ⟨c, τ⟩ hp
    rw [mem_product, ZaO, Finset.mem_filter] at hp
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hp.1.2.injective.comp τ.injective⟩
  · intro ⟨c₁, τ₁⟩ h1 ⟨c₂, τ₂⟩ h2 heq
    rw [mem_product, ZaO, Finset.mem_filter] at h1 h2
    dsimp only at h1 h2 heq
    have hrange : Set.range c₁ = Set.range c₂ := by
      have hr : Set.range (c₁ ∘ τ₁) = Set.range (c₂ ∘ τ₂) := congrArg Set.range heq
      rwa [Set.range_comp, Equiv.range_eq_univ, Set.image_univ,
        Set.range_comp, Equiv.range_eq_univ, Set.image_univ] at hr
    have hc_eq : c₁ = c₂ := by
      have haux : ∀ k : ℕ, ∀ i : Fin n, i.val = k → c₁ i = c₂ i := by
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          intro i hik
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hmem : c₁ i ∈ Set.range c₂ := by rw [← hrange]; exact ⟨i, rfl⟩
            rcases hmem with ⟨j, hj⟩
            have hji : j < i := by
              by_contra hge
              have hle : i ≤ j := le_of_not_gt hge
              have := h2.1.2.monotone hle
              rw [hj] at this
              exact not_lt_of_ge this hlt
            have heqj := ih j.val (by show j.val < k; have : j.val < i.val := hji; omega) j rfl
            rw [← heqj] at hj
            exact ne_of_lt hji (h1.1.2.injective hj)
          · have hmem : c₂ i ∈ Set.range c₁ := by rw [hrange]; exact ⟨i, rfl⟩
            rcases hmem with ⟨j, hj⟩
            have hji : j < i := by
              by_contra hge
              have hle : i ≤ j := le_of_not_gt hge
              have := h1.1.2.monotone hle
              rw [hj] at this
              exact not_lt_of_ge this hgt
            have heqj := ih j.val (by show j.val < k; have : j.val < i.val := hji; omega) j rfl
            rw [heqj] at hj
            exact ne_of_lt hji (h2.1.2.injective hj)
      ext i
      exact congrArg val (haux i.val i rfl)
    subst hc_eq
    have hτ_eq : τ₁ = τ₂ := by
      ext i
      exact congrArg val (h1.1.2.injective (congrFun heq i))
    subst hτ_eq
    rfl
  · intro f hf
    rw [Finset.mem_filter] at hf
    have hcard : (Finset.univ.image f).card = n := by
      rw [Finset.card_image_of_injective _ hf.2, Finset.card_fin]
    let e := (Finset.univ.image f).orderEmbOfFin hcard
    let c : Fin n → Fin m := fun i => e i
    have hc : StrictMono c := e.strictMono
    have hmem_img : ∀ i : Fin n, ∃ j : Fin n, c j = f i := by
      intro i
      have hfi : f i ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_coe.mpr (mem_image_of_mem f (Finset.mem_univ i))
      exact hfi
    let τ_fun : Fin n → Fin n := fun i => Classical.choose (hmem_img i)
    have hτ_spec : ∀ i : Fin n, c (τ_fun i) = f i := fun i => Classical.choose_spec (hmem_img i)
    have hτ_inj : Injective τ_fun := by
      intro i j hij
      apply hf.2
      rw [← hτ_spec i, ← hτ_spec j, hij]
    let τ : Equiv.Perm (Fin n) := ofBijective τ_fun (Finite.injective_iff_bijective.mp hτ_inj)
    refine ⟨(c, τ), ?_, ?_⟩
    · rw [mem_product, ZaO, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, hc⟩, Finset.mem_univ _⟩
    · ext i
      exact congrArg val (hτ_spec i)
  · intro _ _
    rfl
lemma ZaQ {n m : ℕ} {S : Type*} [CommRing S]
    (A : Matrix (Fin n) (Fin m) S) (B : Matrix (Fin m) (Fin n) S) :
    (A * B).det = ∑ c ∈ ZaO n m, (A.submatrix id c).det * (B.submatrix c id).det := by
  rw [det_apply]
  have h1 :
      ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, (A * B) (σ i) i =
      ∑ f : Fin n → Fin m, (∏ i : Fin n, B (f i) i) * (A.submatrix id f).det := by
    simp_rw [mul_apply, Fintype.prod_sum, Finset.smul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro f _
    simp_rw [Finset.prod_mul_distrib]
    have hpull :
        ∑ σ : Equiv.Perm (Fin n),
          Equiv.Perm.sign σ • ((∏ i : Fin n, A (σ i) (f i)) * (∏ i : Fin n, B (f i) i)) =
        (∏ i : Fin n, B (f i) i) * (A.submatrix id f).det := by
      rw [det_apply, mul_sum]
      apply sum_congr rfl
      intro σ _
      simp only [submatrix_apply, id_eq, Units.smul_def, zsmul_eq_mul]
      ring
    exact hpull
  rw [h1]
  rw [ZaP (fun f => (∏ i : Fin n, B (f i) i) * (A.submatrix id f).det)]
  · apply sum_congr rfl
    intro c _
    rw [det_apply (M := B.submatrix c id), mul_sum]
    apply sum_congr rfl
    intro τ _
    have hsub : A.submatrix id (c ∘ τ) = (A.submatrix id c).submatrix id τ := rfl
    rw [hsub, Matrix.det_permute']
    simp only [comp_apply, submatrix_apply, id_eq, Units.smul_def, zsmul_eq_mul]
    ring
  · intro f hnot
    have hex : ∃ i j : Fin n, i ≠ j ∧ f i = f j := by
      by_contra hno
      apply hnot
      intro i j hij
      by_contra hne
      exact hno ⟨i, j, hne, hij⟩
    rcases hex with ⟨i, j, hne, hfij⟩
    have hdet0 : (A.submatrix id f).det = 0 := by
      apply Matrix.det_zero_of_column_eq hne
      intro r
      simp [hfij]
    rw [hdet0, mul_zero]
abbrev State (H d : ℕ) := {h : Fin d → Fin (H + 1) // Antitone h}
abbrev ZaR (H N : ℕ) := {f : Fin H → Fin N // StrictMono f}
theorem ZaS {ι : Type*} {m : ℕ} {p : (ι → Fin m) → Prop} {a b : Subtype p}
    (h : ∀ i, (a.val i).val = (b.val i).val) : a = b :=
  Subtype.ext (funext fun i => Fin.ext (h i))
noncomputable instance (H d : ℕ) : Fintype (State H d) := Fintype.ofFinite _
noncomputable instance (H d : ℕ) : Fintype (ZaR H d) := Fintype.ofFinite _
def ZaT {H d : ℕ} (h : State H d) (r : ℕ) : ℕ :=
  if hr : r < d then (h.1 ⟨r, hr⟩).val else 0
theorem ZaU {H d : ℕ} (h : State H d) (r : Fin d) : ZaT h r.val = (h.val r).val := by
  simp only [ZaT, dif_pos r.isLt]
theorem ZaV {H d : ℕ} (h : State H d) {r : ℕ} (hr : d ≤ r) : ZaT h r = 0 :=
  dif_neg (not_lt_of_ge hr)
theorem ZaW {H d : ℕ} (h : State H d) (r : ℕ) : ZaT h r ≤ H := by
  by_cases hr : r < d
  · exact (dif_pos hr : ZaT h r = _).trans_le (Nat.le_of_lt_succ (h.val ⟨r, hr⟩).isLt)
  · rw [ZaV h (le_of_not_gt hr)]
    exact Nat.zero_le _
theorem ZaX {H d : ℕ} (h : State H d) : Antitone (ZaT h) := by
  intro a b hab
  by_cases hb : b < d
  · have ha : a < d := hab.trans_lt hb
    simp only [ZaT, dif_pos ha, dif_pos hb]
    exact h.prop (show (⟨a, ha⟩ : Fin d) ≤ ⟨b, hb⟩ from hab)
  · rw [ZaV h (le_of_not_gt hb)]
    exact Nat.zero_le _
def ZaY {H d : ℕ} (h : State H d) (i : Fin H) : ℕ :=
  (Finset.univ.filter fun j : Fin d => i.val < (h.1 j).val).card
theorem ZaZ {H d : ℕ} (h : State H d) (i : Fin H) : ZaY h i ≤ d := by
  simpa [ZaY] using (Finset.card_filter_le Finset.univ (fun j : Fin d => i.val < (h.1 j).val))
theorem Zba {H d : ℕ} (h : State H d) : Antitone (ZaY h) := by
  intro i j hij
  apply card_le_card
  intro r hr
  have hm := (Finset.mem_filter.mp hr).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt hij hm⟩
theorem Zbb {d : ℕ} (P : Fin d → Prop) [DecidablePred P]
    (down : ∀ i j, i ≤ j → P j → P i) (r : Fin d) :
    r.val < (Finset.univ.filter P).card ↔ P r := by
  by_cases hr : P r
  · have hsub : Iic r ⊆ Finset.univ.filter P := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, down j r (mem_Iic.mp hj) hr⟩
    have hcard := card_le_card hsub
    rw [Fin.card_Iic] at hcard
    exact iff_of_true (by omega) hr
  · have hsub : Finset.univ.filter P ⊆ Iio r := by
      intro j hj
      exact mem_Iio.mpr (lt_of_not_ge fun h => hr (down r j h (Finset.mem_filter.mp hj).2))
    have hcard := card_le_card hsub
    rw [Fin.card_Iio] at hcard
    exact iff_of_false (by omega) hr
theorem Zbc {a b d : ℕ} (ha : a ≤ d) (hb : b ≤ d)
    (h : ∀ r : Fin d, r.val < a ↔ r.val < b) : a = b := by
  by_contra hab
  rcases lt_or_gt_of_ne hab with hab | hab
  · exact (Nat.lt_irrefl a) ((h ⟨a, by omega⟩).mpr hab)
  · exact (Nat.lt_irrefl b) ((h ⟨b, by omega⟩).mp hab)
theorem Zbd {H d : ℕ} (h : State H d) (i : Fin H) (j : Fin d) :
    j.val < ZaY h i ↔ i.val < (h.1 j).val :=
  Zbb (fun r => i.val < (h.1 r).val)
    (fun _ _ hij hlt => lt_of_lt_of_le hlt (h.2 hij)) j
def Zbe {H d : ℕ} (h : State H d) : ZaR H (H + d) :=
  ⟨fun i => ⟨ZaY h i.rev + i.val, by have := ZaZ h i.rev; omega⟩,
    fun i j hij => by
      have hrev : j.rev ≤ i.rev := Fin.rev_le_rev.mpr hij.le
      have hconj := Zba h hrev
      change ZaY h i.rev + i.val < ZaY h j.rev + j.val
      exact Nat.add_lt_add_of_le_of_lt hconj hij⟩
theorem Zbf {H d : ℕ} (f : ZaR H (H + d)) :
    Monotone (fun i => (f.1 i).val - i.val) := by
  cases H with
  | zero => intro i; exact Fin.elim0 i
  | succ H =>
    apply Fin.monotone_iff_le_succ.mpr
    intro i
    have h := f.2 (Fin.castSucc_lt_succ (i := i))
    change (f.1 i.castSucc).val < (f.1 i.succ).val at h
    change (f.1 i.castSucc).val - i.val ≤ (f.1 i.succ).val - (i.val + 1)
    omega
theorem Zbg {H d : ℕ} (f : ZaR H (H + d)) (i : Fin H) :
    i.val ≤ (f.1 i).val := by
  have hs : (Iio i).image f.1 ⊆ Iio (f.1 i) := by
    intro j hj
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hj
    exact mem_Iio.mpr (f.2 (mem_Iio.mp hl))
  have hc := card_le_card hs
  rwa [Finset.card_image_of_injective _ f.2.injective, Fin.card_Iio, Fin.card_Iio] at hc
theorem Zbh {H d : ℕ} (f : ZaR H (H + d)) (i : Fin H) :
    (f.1 i).val - i.val ≤ d := by
  let last : Fin H := ⟨H - 1, by have := i.isLt; omega⟩
  have hil : i ≤ last := by change i.val ≤ H - 1; have := i.isLt; omega
  have hmono := Zbf f hil
  have hf := (f.1 last).isLt
  change (f.1 i).val - i.val ≤ (f.1 last).val - (H - 1) at hmono
  have hi := i.isLt
  omega
theorem Zbi {H d : ℕ} :
    Function.Bijective (@Zbe H d) := by
  constructor
  · intro h g he
    have hparts (i : Fin H) : ZaY h i = ZaY g i := by
      have hh := congrArg (fun I : ZaR H (H + d) => (I.1 i.rev).val) he
      simp only [Zbe, Fin.rev_rev] at hh
      omega
    apply ZaS
    intro j
    apply Zbc (d := H) (by have := (h.1 j).isLt; omega)
      (by have := (g.1 j).isLt; omega)
    intro i
    rw [← Zbd, ← Zbd, hparts]
  · intro f
    let a (i : Fin H) := (f.1 i.rev).val - i.rev.val
    have ha : Antitone a := fun _ _ h => Zbf f (Fin.rev_le_rev.mpr h)
    let g (j : Fin d) := (Finset.univ.filter fun i : Fin H => j.val < a i).card
    have hmax (j : Fin d) : g j ≤ H := by simpa [g] using
      (Finset.card_filter_le Finset.univ (fun i : Fin H => j.val < a i))
    let h : State H d := ⟨fun j => ⟨g j, by have := hmax j; omega⟩, fun j l hjl => by
      change g l ≤ g j
      apply card_le_card
      intro i hi
      have hh := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt hjl hh⟩⟩
    have hparts (i : Fin H) : ZaY h i = a i := by
      apply Zbc (ZaZ h i) (Zbh f i.rev)
      intro j
      rw [Zbd]
      exact Zbb (fun l => j.val < a l) (fun _ _ hij hlt => lt_of_lt_of_le hlt (ha hij)) i
    refine ⟨h, Subtype.ext (funext fun i => Fin.ext ?_)⟩
    change ZaY h i.rev + i.val = (f.1 i).val
    rw [hparts]
    simp only [a, Fin.rev_rev, Nat.sub_add_cancel (Zbg f i)]
def Zbj {H d : ℕ} (I : ZaR H (H + d)) : Finset (Fin (H + d)) :=
  Finset.univ \ Finset.univ.image I.1
def Zbk {H d : ℕ} (I : ZaR H (H + d)) : Fin d ↪o Fin (H + d) :=
  (Zbj I).orderEmbOfFin (by
    rw [Zbj, Finset.card_sdiff_of_subset (subset_univ _),
      Finset.card_image_of_injective _ I.2.injective, Finset.card_univ, Finset.card_univ,
      Fintype.card_fin, Fintype.card_fin]
    omega)
def Zbl {H d : ℕ} (h g : State H d) : Prop :=
  ∀ r : Fin d, ZaT h (r.val + 1) ≤ ZaT g r.val
def Zbm {H d : ℕ} (h g : State H d) (r : Fin d) : ℕ :=
  ZaT g r.val - max (ZaT h (r.val + 1)) (ZaT g (r.val + 1))
def Zbn {H d : ℕ} (h g : State H d) : ℕ :=
  H - max (ZaT h 0) (ZaT g 0)
def Zbo {H d : ℕ} (s : ℕ) (y : Zas) : Matrix (State H d) (State H d) Zas :=
  fun h g => if Zbl h g then
    y ^ (∑ r, Zbm h g r) * qInt s (∑ r : Fin d, (r.val + 1) * Zbm h g r) *
      (∑ z ∈ Finset.range (Zbn h g + 1), y ^ z)
  else 0
def Zbp {H d : ℕ} (h : State H d) (f : ℕ → ℕ) (r : ℕ) : ℕ :=
  (Finset.Icc r d).sup fun i => ZaT h i + ∑ j ∈ Finset.Icc r i, f j
theorem Zbq {H d : ℕ} (h : State H d) (f : ℕ → ℕ) :
    Zbp h f (d + 1) = 0 := by
  simp [Zbp, Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self d)]
theorem Zbr {H d : ℕ} (h : State H d) (f : ℕ → ℕ) {r : ℕ} (hr : r ≤ d) :
    Zbp h f r = f r + max (ZaT h r) (Zbp h f (r + 1)) := by
  have hsplit (i : ℕ) (hi : r ≤ i) :
      (∑ j ∈ Finset.Icc r i, f j) = f r + ∑ j ∈ Finset.Icc (r + 1) i, f j := by
    have he : Finset.Icc r i = insert r (Finset.Icc (r + 1) i) := by
      ext j
      simp only [Finset.mem_Icc, mem_insert]
      omega
    rw [he, sum_insert (by simp)]
  have hs : ZaT h r + f r ≤ Zbp h f r := by
    have ht := le_sup (f := fun i => ZaT h i + ∑ j ∈ Finset.Icc r i, f j)
      (Finset.mem_Icc.mpr ⟨le_rfl, hr⟩)
    simpa only [Zbp, Finset.Icc_self, Finset.sum_singleton] using ht
  have ht : Zbp h f (r + 1) ≤ Zbp h f r - f r := by
    apply Finset.sup_le
    intro i hi
    have hik := Finset.mem_Icc.mp hi
    have hb := le_sup (f := fun i => ZaT h i + ∑ j ∈ Finset.Icc r i, f j)
      (Finset.mem_Icc.mpr ⟨(le_succ r).trans hik.1, hik.2⟩)
    change _ ≤ Zbp h f r at hb
    rw [hsplit i ((le_succ r).trans hik.1)] at hb
    omega
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    have hik := Finset.mem_Icc.mp hi
    rw [hsplit i hik.1]
    by_cases heq : i = r
    · subst i
      rw [Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self r), Finset.sum_empty, add_zero, add_comm]
      exact Nat.add_le_add_left (le_max_left _ _) _
    · have hmem : i ∈ Finset.Icc (r + 1) d := Finset.mem_Icc.mpr ⟨by omega, hik.2⟩
      have hb : ZaT h i + (∑ j ∈ Finset.Icc (r + 1) i, f j) ≤ Zbp h f (r + 1) :=
        le_sup (f := fun i => ZaT h i + ∑ j ∈ Finset.Icc (r + 1) i, f j) hmem
      have hm := le_max_right (ZaT h r) (Zbp h f (r + 1))
      omega
  · rw [← max_add_add_left]
    exact max_le (by omega) (by omega)
theorem Zbs {H d : ℕ} (h g : State H d)
    (f : ℕ → ℕ) (_hf : ∀ r, d < r → f r = 0) :
    (Zbl h g ∧ (∀ r : Fin d, f (r.val + 1) = Zbm h g r) ∧
      f 0 ≤ Zbn h g) ↔
    (∀ r ≤ d, ZaT h r + (∑ i ∈ Finset.range (r + 1), f i) ≤ H) ∧
      ∀ r : Fin d, ZaT g r.val =
        (Finset.Icc (r.val + 1) d).sup fun i =>
          ZaT h i + ∑ j ∈ Finset.Icc (r.val + 1) i, f j := by
  have hbase : ZaT g d = Zbp h f (d + 1) := by
    rw [ZaV g le_rfl, Zbq]
  have hmax (r : ℕ) : max (ZaT h r) (ZaT g r) ≤ H :=
    max_le (ZaW h r) (ZaW g r)
  have hz : Zbp h f 0 = f 0 + max (ZaT h 0) (Zbp h f 1) :=
    Zbr h f (Nat.zero_le d)
  constructor
  · rintro ⟨hv, hfreq, hcap⟩
    have hg (r : ℕ) (hr : r ≤ d) : ZaT g r = Zbp h f (r + 1) := by
      induction hr using Nat.decreasingInduction with
      | self => exact hbase
      | of_succ r hr ih =>
        let i : Fin d := ⟨r, hr⟩
        have hk : ZaT h (r + 1) ≤ ZaT g r := hv i
        have hs : f (r + 1) = ZaT g r - max (ZaT h (r + 1)) (ZaT g (r + 1)) :=
          hfreq i
        have hm : max (ZaT h (r + 1)) (ZaT g (r + 1)) ≤ ZaT g r :=
          max_le hk (ZaX g (le_succ r))
        rw [Zbr h f hr, ← ih, hs, Nat.sub_add_cancel hm]
    have hb : Zbp h f 0 ≤ H := by
      rw [hz, ← hg 0 (Nat.zero_le d)]
      have hh := hmax 0
      change f 0 ≤ H - max (ZaT h 0) (ZaT g 0) at hcap
      omega
    refine ⟨fun r hr => ?_, fun r => hg r.val (Nat.le_of_lt r.isLt)⟩
    have hsup : ZaT h r + (∑ i ∈ Finset.Icc 0 r, f i) ≤ Zbp h f 0 :=
      le_sup (f := fun i => ZaT h i + ∑ j ∈ Finset.Icc 0 i, f j)
        (Finset.mem_Icc.mpr ⟨Nat.zero_le r, hr⟩)
    simpa only [Nat.range_succ_eq_Icc_zero] using hsup.trans hb
  · rintro ⟨hcap, hfreq⟩
    have hg (r : ℕ) (hr : r ≤ d) : ZaT g r = Zbp h f (r + 1) := by
      rcases hr.eq_or_lt with rfl | hr
      · exact hbase
      · exact hfreq ⟨r, hr⟩
    have hh (r : Fin d) : ZaT g r.val = f (r.val + 1) +
        max (ZaT h (r.val + 1)) (ZaT g (r.val + 1)) := by
      rw [hg r.val (Nat.le_of_lt r.isLt), Zbr h f (Nat.succ_le_of_lt r.isLt),
        ← hg (r.val + 1) (Nat.succ_le_of_lt r.isLt)]
    refine ⟨fun r => ?_, fun r => ?_, ?_⟩
    · rw [hh r]
      exact (le_max_left _ _).trans (Nat.le_add_left _ _)
    · rw [Zbm, hh r, Nat.add_sub_cancel_right]
    · have hb : Zbp h f 0 ≤ H := by
        apply Finset.sup_le
        intro r hr
        simpa only [Nat.range_succ_eq_Icc_zero] using hcap r (Finset.mem_Icc.mp hr).2
      rw [hz, ← hg 0 (Nat.zero_le d)] at hb
      exact Nat.le_sub_of_add_le hb
def Zbt {H d : ℕ} (h : State H d) : State H d :=
  ⟨fun i => ⟨ZaT h (i.val + 1), lt_succ_of_le (ZaW h _)⟩,
    fun _ _ hle => ZaX h (Nat.succ_le_succ hle)⟩
theorem Zbu {H d : ℕ} (h : State H d) (i : ℕ) :
    ZaT (Zbt h) i = ZaT h (i + 1) := by
  by_cases hi : i < d
  · exact ZaU _ ⟨i, hi⟩
  · rw [ZaV _ (by omega), ZaV _ (by omega)]
theorem Zbv {H d : ℕ} {h g : State H d}
    (hf : (∑ r, Zbm h g r) = 0) (r : Fin d) : Zbm h g r = 0 := by
  have hle : Zbm h g r ≤ ∑ t, Zbm h g t :=
    single_le_sum (fun (t : Fin d) _ => Nat.zero_le (Zbm h g t)) (Finset.mem_univ r)
  exact Nat.eq_zero_of_le_zero (hf ▸ hle)
theorem Zbw {H d : ℕ} (h g : State H d) :
    (Zbl h g ∧ (∑ r, Zbm h g r) = 0) ↔ g = Zbt h := by
  constructor
  · intro ⟨hv, hf⟩
    have hi := ((Zbs h g (fun _ => 0) (by simp)).mp
      ⟨hv, fun r => (Zbv hf r).symm, Nat.zero_le _⟩).2
    apply ZaS
    intro r
    rw [← ZaU g r, ← ZaU (Zbt h) r, Zbu, hi]
    simp only [Finset.sum_const_zero, add_zero]
    refine le_antisymm (Finset.sup_le fun j hj => ZaX h (Finset.mem_Icc.mp hj).1) ?_
    exact le_sup (Finset.mem_Icc.mpr ⟨le_rfl, Nat.succ_le_of_lt r.isLt⟩)
  · rintro rfl
    refine ⟨fun r => ?_, sum_eq_zero fun r _ => ?_⟩
    · rw [Zbu]
    · rw [Zbm, Zbu, Zbu,
        max_eq_left (ZaX h (le_succ _)), Nat.sub_self]
def Zbx (s a : ℕ) : ℤ := (s : ℤ) * (2 * (a : ℤ) + 2)
theorem Zby (s : ℕ) : Monotone (Zbx s) := by
  intro a b hab
  have hab' : (a : ℤ) ≤ b := by exact_mod_cast hab
  exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
theorem Zbz {H d s : ℕ} (a : ℤ) (h g : State H d) :
    Zbo s (qInt s (2 * a + 2)) h g = if Zbl h g then
      ∑ z ∈ Finset.range (Zbn h g + 1),
        qInt s ((2 * a + 2) * ((∑ r, Zbm h g r) + z : ℕ) +
          (∑ r : Fin d, (r.val + 1) * Zbm h g r : ℕ))
      else 0 := by
  rw [Zbo]
  split_ifs
  · rw [mul_sum]
    apply sum_congr rfl
    intro z _
    rw [Zax, Zax, ← Zau, ← Zau]
    congr 1
    push_cast <;> ring
  · rfl
theorem ZbA {H d s : ℕ} (a : ℕ) (h g : State H d) :
    Zbo s (qInt s (2 * (a : ℤ) + 2)) h g = if Zbl h g then
      ∑ z ∈ Finset.range (Zbn h g + 1),
        qInt s ((2 * (a : ℤ) + 2) * ((∑ r, Zbm h g r) + z : ℕ) +
          (∑ r : Fin d, (r.val + 1) * Zbm h g r : ℕ))
      else 0 :=
  Zbz a h g
theorem ZbB {H d s : ℕ} (a : ℕ) (h g : State H d) :
    0 ≤ (Zbo s (qInt s (2 * (a : ℤ) + 2)) h g).orderTop := by
  rw [ZbA]
  split_ifs
  · apply ZaC
    intro z _
    rw [Zav, ← coe_zero, coe_le_coe]
    positivity
  · simp
theorem ZbC {s a u v : ℕ} (hu : 0 < u) :
    ((Zbx s a : ℤ) : WithTop ℤ) ≤
      (qInt s ((2 * (a : ℤ) + 2) * u + v)).orderTop := by
  rw [Zbx, Zav, coe_le_coe]
  have h : (1 : ℤ) ≤ u := by exact_mod_cast hu
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hb : (0 : ℤ) ≤ 2 * (a : ℤ) + 2 := by positivity
  have hw : (0 : ℤ) ≤ v := natCast_nonneg _
  calc
    _ = (2 * (a : ℤ) + 2) * 1 := (mul_one _).symm
    _ ≤ (2 * (a : ℤ) + 2) * u := mul_le_mul_of_nonneg_left h hb
    _ ≤ _ := le_add_of_nonneg_right hw
theorem ZbD {H d s : ℕ} (a : ℕ) (h g : State H d) :
    ((Zbx s a : ℤ) : WithTop ℤ) ≤
      (Zbo s (qInt s (2 * (a : ℤ) + 2)) h g - if g = Zbt h then 1 else 0).orderTop := by
  rw [ZbA]
  by_cases hv : Zbl h g
  · rw [if_pos hv]
    by_cases hf : (∑ r, Zbm h g r) = 0
    · have hz : (∑ r : Fin d, (r.val + 1) * Zbm h g r) = 0 :=
        sum_eq_zero fun r _ => by rw [Zbv hf r, mul_zero]
      rw [if_pos ((Zbw h g).mp ⟨hv, hf⟩), Finset.sum_range_succ']
      have h0 : (qInt s ((2 * (a : ℤ) + 2) * ((∑ r, Zbm h g r) + 0 : ℕ) +
          (∑ r : Fin d, (r.val + 1) * Zbm h g r : ℕ))) = 1 := by simp [hf, hz, Zat]
      rw [h0, add_sub_cancel_right]
      apply ZaC
      intro z _
      exact ZbC (by omega : 0 < (∑ r, Zbm h g r) + (z + 1))
    · have hg : g ≠ Zbt h := fun heq => hf ((Zbw h g).mpr heq).2
      rw [if_neg hg, sub_zero]
      apply ZaC
      intro z _
      exact ZbC (by omega : 0 < (∑ r, Zbm h g r) + z)
  · have hg : g ≠ Zbt h := fun heq => hv ((Zbw h g).mpr heq).1
    simp [hv, hg]
theorem ZbE {H d s : ℕ} (a : ℕ) (h : State H d) :
    ((Zbx s a : ℤ) : WithTop ℤ) ≤
      ((∑ g, Zbo s (qInt s (2 * (a : ℤ) + 2)) h g) - 1).orderTop := by
  have hsum : (∑ g : State H d, if g = Zbt h then (1 : Zas) else 0) = 1 := by simp
  rw [← hsum, ← sum_sub_distrib]
  exact ZaC _ _ _ (fun g _ => ZbD a h g)
theorem ZbF {ι : Type} [Fintype ι] (T v w : ι → Zas) (B : WithTop ℤ)
    (hT : ∀ i, 0 ≤ (T i).orderTop) (hv : ∀ i, B ≤ (v i - w i).orderTop) :
    B ≤ ((∑ i, T i * v i) - ∑ i, T i * w i).orderTop := by
  rw [← sum_sub_distrib]
  apply ZaC
  intro i _
  rw [← mul_sub, orderTop_mul]
  simpa only [zero_add] using add_le_add (hT i) (hv i)
def ZbG {H d : ℕ} (s : ℕ) (a : ℕ) : ℕ → State H d → Zas
  | 0 => fun _ => 1
  | l + 1 => fun h =>
      ∑ g, Zbo s (qInt s (2 * (a : ℤ) + 2)) h g * ZbG s (a + 1) l g
theorem ZbH {H d : ℕ} (s a l : ℕ) (h : State H d) :
    ((Zbx s a : ℤ) : WithTop ℤ) ≤ (ZbG s a l h - 1).orderTop := by
  induction l generalizing a h with
  | zero => simp [ZbG]
  | succ l ih =>
    let T (g : State H d) := Zbo s (qInt s (2 * (a : ℤ) + 2)) h g
    let B : WithTop ℤ := (Zbx s a : ℤ)
    let v := ZbG (H := H) (d := d) s (a + 1) l
    have h₁ : B ≤ ((∑ g, T g * v g) - ∑ g, T g * 1).orderTop :=
      ZbF T v (fun _ => 1) B (ZbB a h)
        (fun g => le_trans (coe_le_coe.mpr (Zby s a.le_succ)) (ih (a + 1) g))
    have h₂ : B ≤ ((∑ g, T g) - 1).orderTop := ZbE a h
    change B ≤ ((∑ g, T g * v g) - 1).orderTop
    rw [show ((∑ g, T g * v g) - 1) =
        ((∑ g, T g * v g) - ∑ g, T g * 1) + ((∑ g, T g) - 1) by simp only [mul_one]; ring]
    exact (le_min h₁ h₂).trans min_orderTop_le_orderTop_add
theorem ZbI {H d : ℕ} (s a l m : ℕ) (h : State H d) :
    ((Zbx s (a + l) : ℤ) : WithTop ℤ) ≤
      (ZbG s a (l + m) h - ZbG s a l h).orderTop := by
  induction l generalizing a h with
  | zero => simpa only [Nat.zero_add, Nat.add_zero, ZbG] using ZbH s a m h
  | succ l ih =>
    rw [show l + 1 + m = (l + m) + 1 by omega, ZbG, ZbG, show a + (l + 1) = a + 1 + l by omega]
    exact ZbF _ _ _ _ (ZbB a h) (ih (a + 1))
theorem ZbJ {H d : ℕ} (s a l : ℕ) (h : State H d) {j : ℤ} (hj : j < 0) :
    (ZbG s a l h).coeff j = 0 := by
  have hbound : 0 ≤ Zbx s a := by unfold Zbx; positivity
  have hv := coeff_eq_zero_of_lt_orderTop
    ((coe_lt_coe.mpr (lt_of_lt_of_le hj hbound)).trans_le (ZbH s a l h))
  have h₁ : (1 : Zas).coeff j = 0 := by
    apply coeff_eq_zero_of_lt_orderTop
    rw [orderTop_one, ← coe_zero, coe_lt_coe]
    exact hj
  simpa only [HahnSeries.coeff_sub, h₁, sub_zero] using hv
def tail {H d : ℕ} (s a : ℕ) (h : State H d) : Zas :=
  ((mk fun N => (ZbG s a (N + 1) h).coeff N) : PowerSeries ℚ)
theorem ZbK {H d : ℕ} (s a : ℕ) (h : State H d) (N : ℕ) :
    (tail s a h).coeff N = (ZbG s a (N + 1) h).coeff N := by
  change (ofPowerSeries ℤ ℚ (mk _)).coeff (↑N : ℤ) = _
  rw [ofPowerSeries_apply_coeff, coeff_mk]
theorem ZbL {H d : ℕ} (s a : ℕ) (h : State H d) {j : ℤ} (hj : j < 0) :
    (tail s a h).coeff j = 0 := by
  change (ofPowerSeries ℤ ℚ (mk _)).coeff j = 0
  rw [ofPowerSeries_apply]
  apply embDomain_of_notMem_range
  rintro ⟨N, hN⟩
  change (N : ℤ) = j at hN
  omega
theorem ZbM {s : ℕ} (hs : 0 < s) (a N : ℕ) :
    (N : ℤ) < Zbx s (a + (N + 1)) := by
  have hs' : (1 : ℤ) ≤ s := by exact_mod_cast hs
  unfold Zbx
  refine (show (N : ℤ) < 2 * ((a + (N + 1) : ℕ) : ℤ) + 2 by omega).trans_le ?_
  exact le_mul_of_one_le_left (by positivity) hs'
theorem ZbN {H d s : ℕ} (hs : 0 < s) (a l : ℕ) (h : State H d) :
    ((Zbx s (a + l) : ℤ) : WithTop ℤ) ≤ (tail s a h - ZbG s a l h).orderTop := by
  apply le_orderTop_iff_forall.mpr
  intro j hj
  rw [HahnSeries.coeff_sub, sub_eq_zero]
  by_cases hj' : 0 ≤ j
  · lift j to ℕ using hj'
    rw [ZbK]
    by_cases hl : l ≤ j + 1
    · let m := j + 1 - l
      have hlen : l + m = j + 1 := Nat.add_sub_cancel' hl
      have hv := coeff_eq_zero_of_lt_orderTop (hj.trans_le (ZbI s a l m h))
      rwa [hlen, HahnSeries.coeff_sub, sub_eq_zero] at hv
    · let m := l - (j + 1)
      have hlen : j + 1 + m = l := Nat.add_sub_cancel' (by omega)
      have hb := coe_lt_coe.mpr (ZbM hs a j)
      have hv := coeff_eq_zero_of_lt_orderTop
        (hb.trans_le (ZbI s a (j + 1) m h))
      rw [hlen, HahnSeries.coeff_sub, sub_eq_zero] at hv
      exact hv.symm
  · rw [ZbL s a h (lt_of_not_ge hj'), ZbJ s a l h (lt_of_not_ge hj')]
def ZbO {H d : ℕ} (v : ℕ → State H d → Zas) : Prop :=
  ∀ N : ℤ, ∃ A : ℕ, ∀ a ≥ A, ∀ h, ∀ j ≤ N, (v a h - 1).coeff j = 0
theorem ZbP {H d s : ℕ} (v : ℕ → State H d → Zas)
    (hv : ∀ a h, v a h = ∑ g, Zbo s (qInt s (2 * (a : ℤ) + 2)) h g * v (a + 1) g)
    (a l : ℕ) (B : WithTop ℤ) (hend : ∀ g, B ≤ (v (a + l) g - 1).orderTop) (h : State H d) :
    B ≤ (v a h - ZbG s a l h).orderTop := by
  induction l generalizing a h with
  | zero => simpa only [Nat.add_zero, ZbG] using hend h
  | succ l ih =>
    rw [hv a h, ZbG]
    refine ZbF _ _ _ _ (ZbB a h) (fun g => ih (a + 1) ?_ g)
    simpa only [show a + 1 + l = a + (l + 1) by omega] using hend
theorem ZbQ {H d s : ℕ} (hs : 0 < s) (v : ℕ → State H d → Zas)
    (hv : ∀ a h, v a h = ∑ g, Zbo s (qInt s (2 * (a : ℤ) + 2)) h g * v (a + 1) g)
    (hzero : ZbO v) : ∀ a h, v a h = tail s a h := by
  intro a h
  ext j
  obtain ⟨A, hA⟩ := hzero j
  let l := A + j.toNat + 1
  have hend (g : State H d) : (((j + 1 : ℤ)) : WithTop ℤ) ≤ (v (a + l) g - 1).orderTop := by
    apply le_orderTop_iff_forall.mpr
    intro k hk
    have hk' := coe_lt_coe.mp hk
    exact hA _ (by dsimp [l]; omega) g k (by omega)
  have h₁ := coeff_eq_zero_of_lt_orderTop
    ((coe_lt_coe.mpr (Int.lt_add_one_iff.mpr (le_refl j))).trans_le
      (ZbP v hv a l _ hend h))
  have hj : j < Zbx s (a + l) :=
    (show j ≤ (j.toNat : ℤ) by omega).trans_lt ((ZbM hs a j.toNat).trans_le
      (Zby s (by dsimp [l]; omega : a + (j.toNat + 1) ≤ a + l)))
  have h₂ := coeff_eq_zero_of_lt_orderTop
    ((coe_lt_coe.mpr hj).trans_le (ZbN hs a l h))
  rw [HahnSeries.coeff_sub, sub_eq_zero] at h₁ h₂
  exact h₁.trans h₂.symm
def newton (s a : ℕ) : Polynomial Zas :=
  ∏ j ∈ Finset.range a, (1 - Polynomial.C (qInt s j) * Polynomial.X)
def ZbR (s : ℕ) : ℕ → Polynomial Zas
  | 0 => 1
  | a + 1 => newton s (a + 1) - newton s a
def phi {H d : ℕ} (s : ℕ) (g : State H d) : Matrix (Fin H) (Fin (H + d)) Zas :=
  fun i j => ((Polynomial.X ^ i.val) * ZbR s (ZaY g i.rev)).coeff j.val
def ZbS {H d : ℕ} (s : ℕ) : Matrix (State H d) (State H d) Zas :=
  fun h g => qInt s (-(H : ℤ) * d.choose 2) * (Matrix.submatrix (phi s g) id (Zbe h).1).det
def ZbT (s : ℕ) (y : Zas) (r : ℕ) : Polynomial Zas :=
  let X := (Polynomial.X : Polynomial Zas)
  Polynomial.C (qInt s r) *
    (X ^ (r + 1) + (if r = 0 then 0 else Polynomial.C y * X ^ (r - 1)) -
      Polynomial.C (1 + y) * X ^ r)
def ZbU (H d s : ℕ) : Polynomial Zas := Polynomial.X ^ H * newton s d
def ZbV (H d s : ℕ) (y : Zas) (r : ℕ) : Polynomial Zas :=
  let p := ZbT s y r
  let Zlk := ZbU H d s
  p - Polynomial.C (p.coeff (H + d) / Zlk.coeff (H + d)) * Zlk
theorem ZbW {s : ℕ} (y : Zas) {r i : ℕ} (hi : r + 1 < i) :
    (ZbT s y r).coeff i = 0 := by
  have h₁ : i ≠ r + 1 := by omega
  have h₂ : i ≠ r - 1 := by omega
  have h₃ : i ≠ r := by omega
  rw [ZbT, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_add]
  split_ifs <;> simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg h₁,
    if_neg h₂, if_neg h₃, Polynomial.coeff_zero, mul_zero, add_zero, sub_zero]
theorem ZbX (s : ℕ) (y : Zas) (r : ℕ) :
    (ZbT s y r).coeff (r + 1) = qInt s r := by
  have h₂ : r + 1 ≠ r - 1 := by omega
  have h₃ : r + 1 ≠ r := by omega
  rw [ZbT, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_add]
  split_ifs <;> simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self,
    Polynomial.coeff_X_pow, if_neg h₂, if_neg h₃, Polynomial.coeff_zero, mul_zero,
    add_zero, sub_zero, mul_one]
def ZbY (H d s : ℕ) (y : Zas) : Matrix (Fin (H + d)) (Fin (H + d)) Zas :=
  fun i r => (ZbV H d s y r.val).coeff i.val
def ZbZ {H d : ℕ} (K : Matrix (Fin (H + d)) (Fin (H + d)) Zas) :
    Matrix (State H d) (State H d) Zas :=
  fun h g => (K.submatrix (Zbe h).1 (Zbe g).1).det
def gauge {H d : ℕ} (s : ℕ) (y : Zas) : Matrix (State H d) (State H d) Zas :=
  (((-1 : Zas) ^ H) * qInt s (-(H.choose 2 : ℤ))) • ZbZ (ZbY H d s y)
def Zca {ι : Type} (f : ι → Zas)
    (hb : Set.IsPWO (⋃ i, (f i).support))
    (hf : ∀ e, {i | (f i).coeff e ≠ 0}.Finite) : Zas :=
  (SummableFamily.mk f hb hf).hsum
def Zcb (s : ℕ) (a : ℤ) (l : ℕ) : Zas :=
  ∏ j ∈ Finset.range l, (1 - qInt s (a + j))
theorem Zcc (s : ℕ) (a : ℤ) (l : ℕ) :
    Zcb s a (l + 1) = Zcb s a l * (1 - qInt s (a + l)) :=
  Finset.prod_range_succ _ _
theorem Zcd (s : ℕ) (a : ℤ) (l : ℕ) :
    Zcb s a (l + 1) = (1 - qInt s a) * Zcb s (a + 1) l := by
  unfold Zcb
  rw [Finset.prod_range_succ']
  simp [Nat.cast_add, add_comm, add_left_comm, mul_comm]
theorem Zce (s : ℕ) (a : ℤ) (u v : ℕ) :
    Zcb s a (u + v) = Zcb s a u * Zcb s (a + u) v := by
  simp [Zcb, Finset.prod_range_add, Nat.cast_add, add_assoc]
theorem Zcf (s : ℕ) (a : ℤ) (l : ℕ) :
    Zcb s (a + 1) l * (1 - qInt s a) =
      Zcb s a l * (1 - qInt s (a + l)) := by
  rw [mul_comm, ← Zcd, Zcc]
theorem Zcg {s : ℕ} (hs : 0 < s) {a : ℤ} (ha : 0 < a) (l : ℕ) :
    (Zcb s a l).orderTop = 0 := by
  induction l with
  | zero => simp [Zcb]
  | succ l ih => rw [Zcc, orderTop_mul, ih,
      Zay hs (by omega), zero_add]
theorem Zch {s : ℕ} (hs : 0 < s) {a : ℤ} (ha : 0 < a) (l : ℕ) :
    Zcb s a l ≠ 0 := by
  intro hz
  have h := Zcg hs ha l
  rw [hz, orderTop_zero] at h
  exact top_ne_coe h
theorem Zci (s : ℕ) (e : ℤ) :
    1 - qInt s e = -qInt s e * (1 - qInt s (-e)) := by
  have h : qInt s e * qInt s (-e) = 1 := by rw [← Zau, add_neg_cancel, Zat]
  rw [neg_mul, mul_sub, mul_one, h]
  ring
theorem Zcj (s : ℕ) (a : ℤ) (l : ℕ) :
    Zcb s a l = (-1 : Zas) ^ l * qInt s ((l : ℤ) * a + l.choose 2) *
      Zcb s (1 - a - l) l := by
  induction l with
  | zero => simp [Zcb, Zat]
  | succ l ih =>
    have hrev : Zcb s (1 - a - (l + 1 : ℕ)) (l + 1) =
        (1 - qInt s (-(a + l))) * Zcb s (1 - a - l) l := by
      rw [Zcd]
      push_cast
      ring_nf
    rw [Zcc, ih, Zci s (a + l), hrev]
    rw [Nat.choose_succ_succ' l 1, choose_one_right, pow_succ]
    push_cast
    rw [show (((l : ℤ) + 1) * a + ((l : ℤ) + l.choose 2)) =
      (l * a + l.choose 2) + (a + l) by ring]
    rw [Zau s ((l : ℤ) * a + l.choose 2) (a + l)]
    ring
theorem Zck (s d : ℕ) : (newton s d).natDegree ≤ d := by
  unfold newton
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hf (j : ℕ) : (1 - Polynomial.C (qInt s j) * Polynomial.X).natDegree ≤ 1 := by
    refine Polynomial.natDegree_sub_le _ _ |>.trans (max_le (by simp) ?_)
    simpa using (Polynomial.natDegree_C_mul_le (qInt s j) (Polynomial.X : Polynomial Zas))
  simpa using (Finset.sum_le_sum fun j (_ : j ∈ Finset.range d) => hf j)
theorem Zcl (s d : ℕ) : newton s (d + 1) =
    newton s d * (1 - Polynomial.C (qInt s d) * Polynomial.X) :=
  Finset.prod_range_succ _ _
theorem Zcm (s d : ℕ) :
    (newton s d).coeff d = (-1 : Zas) ^ d * qInt s (d.choose 2) := by
  induction d with
  | zero => simp [newton, Zat]
  | succ d ih =>
    have hz : (newton s d).coeff (d + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (Zck s d) (Nat.lt_succ_self d))
    rw [Zcl, mul_sub, mul_one, Polynomial.coeff_sub, ← mul_assoc,
      Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, hz, ih, pow_succ, Nat.choose_succ_succ d 1,
      choose_one_right, Nat.cast_add, Zau]
    ring
theorem Zcn (s a : ℕ) : (ZbR s a).natDegree ≤ a := by
  cases a with
  | zero => simp [ZbR]
  | succ a =>
    simpa [ZbR] using Polynomial.natDegree_sub_le_of_le (Zck s (a + 1))
      ((Zck s a).trans a.le_succ)
theorem Zco (s a : ℕ) :
    (ZbR s a).coeff a = (-1 : Zas) ^ a * qInt s (a.choose 2) := by
  cases a with
  | zero => simp [ZbR, Zat]
  | succ a =>
    rw [ZbR, Polynomial.coeff_sub, Zcm,
      Polynomial.coeff_eq_zero_of_natDegree_lt ((Zck s a).trans_lt a.lt_succ_self), sub_zero]
section GaugeProof
open Polynomial
abbrev LP := Polynomial Zas
def rowF (s i a : ℕ) : LP := X ^ i * ZbR s a
def remOp (H d s : ℕ) : LP →ₗ[Zas] LP where
  toFun p := p - C (p.coeff (H + d) / (ZbU H d s).coeff (H + d)) *
    ZbU H d s
  map_add' p q := by
    simp only [coeff_add, add_div, map_add, add_mul]
    ring
  map_smul' c p := by
    simp only [RingHom.id_apply, smul_eq_C_mul, coeff_C_mul, mul_div_assoc, map_mul]
    ring
def rawOp (s : ℕ) (y : Zas) : LP →ₗ[Zas] LP where
  toFun p := let z := p.comp (C (qInt s 1) * X)
    (X - C (1 + y)) * z + C y * z.divX
  map_add' p q := by simp only [add_comp, divX_add, mul_add]; ring
  map_smul' c p := by
    simp only [RingHom.id_apply, smul_eq_C_mul, C_mul_comp, divX_C_mul]
    ring
theorem Zcp (s r : ℕ) : qInt s 1 ^ r = qInt s r := by
  rw [Zax, one_mul]
theorem Zcq (s a : ℕ) : ZbR s (a + 1) =
    -(C (qInt s a) * X * newton s a) := by
  rw [ZbR, Zcl]
  ring
theorem Zcr (s a : ℕ) : ∑ b ∈ Finset.range (a + 1), ZbR s b = newton s a := by
  induction a with
  | zero => simp [ZbR, newton]
  | succ a ih => rw [sum_range_succ, ih, ZbR]; ring
theorem Zcs (s : ℕ) (y : Zas) (r : ℕ) :
    rawOp s y (X ^ r) = ZbT s y r := by
  simp only [rawOp, LinearMap.coe_mk, AddHom.coe_mk, X_pow_comp, mul_pow, ← map_pow,
    Zcp, divX_C_mul, divX_X_pow, mul_ite, mul_zero, ZbT]
  split_ifs <;> ring
theorem Zct (s a : ℕ) :
    (1 - X) * (newton s a).comp (C (qInt s 1) * X) = newton s (a + 1) := by
  induction a with
  | zero => simp [newton, Zat]
  | succ a ih =>
    rw [Zcl s a, mul_comp, ← mul_assoc, ih, Zcl s (a + 1)]
    simp only [sub_comp, one_comp, C_mul_comp, X_comp, ← mul_assoc, ← map_mul, ← Zau]
    rw [show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by push_cast; rfl]
theorem Zcu (s r a : ℕ) (y : Zas) :
    rawOp s y (rowF s r (a + 1)) = C (-qInt s r) *
      (rowF s r (a + 2) + C (y * qInt s (a + 1)) * X ^ r * newton s (a + 1)) := by
  let z := -(C (qInt s r * qInt s (a + 1)) * X ^ r *
    (newton s a).comp (C (qInt s 1) * X))
  have hc : (rowF s r (a + 1)).comp (C (qInt s 1) * X) = X * z := by
    simp only [rowF, Zcq, mul_comp, neg_comp, C_comp, X_comp, X_pow_comp,
      mul_pow, ← map_pow, Zcp, z, map_mul]
    rw [Zau]
    simp only [map_mul]
    ring
  have hdiv : (X * z).divX = z := by
    ext j
    rw [coeff_divX, coeff_X_mul]
  have hz : (1 - X) * z = -(C (qInt s r * qInt s (a + 1)) * X ^ r * newton s (a + 1)) := by
    rw [show (1 - X) * z = -(C (qInt s r * qInt s (a + 1)) * X ^ r *
      ((1 - X) * (newton s a).comp (C (qInt s 1) * X))) by dsimp [z]; ring, Zct]
  change (X - C (1 + y)) * _ + C y * _ = _
  rw [hc, hdiv, show (X - C (1 + y)) * (X * z) + C y * z =
    (1 - X) * z * (C y - X) by simp only [map_add, map_one]; ring, hz]
  simp only [rowF, Zcq, map_mul, map_neg, Nat.cast_succ]
  ring
theorem Zcv {H d s : ℕ} (y : Zas) (g : State H d)
    (i : Fin H) (j : Fin (H + d)) :
    (phi s g * (ZbY H d s y).transpose) i j =
      (remOp H d s (rawOp s y (rowF s i.val (ZaY g i.rev)))).coeff j.val := by
  let p := rowF s i.val (ZaY g i.rev)
  have hp : p.natDegree < H + d := by
    apply lt_of_le_of_lt (natDegree_mul_le_of_le (natDegree_X_pow _).le (Zcn _ _))
    have := ZaZ g i.rev
    have := i.isLt
    omega
  have hx (r : ℕ) : remOp H d s (rawOp s y (X ^ r)) = ZbV H d s y r := by
    rw [Zcs]
    rfl
  change (∑ r : Fin (H + d), p.coeff r.val *
    (ZbV H d s y r.val).coeff j.val) = (remOp H d s (rawOp s y p)).coeff j.val
  rw [Fin.sum_univ_eq_sum_range (fun r => p.coeff r * (ZbV H d s y r).coeff j.val)]
  conv_rhs => rw [p.as_sum_range_C_mul_X_pow' hp]
  simp only [← smul_eq_C_mul, map_sum, map_smul, finsetSum_coeff, coeff_smul, hx, smul_eq_mul]
def rowAct (s : ℕ) (y : Zas) (i a : ℕ) : LP :=
  if a = 0 then C (1 + y) * X ^ i - X ^ (i + 1) -
    (if i = 0 then 0 else C y * X ^ (i - 1))
  else rowF s i (a + 1) + C (y * qInt s a) * X ^ i * newton s a
theorem Zcw (s : ℕ) (y : Zas) (i a : ℕ) :
    rawOp s y (rowF s i a) = C (-qInt s i) * rowAct s y i a := by
  cases a with
  | zero =>
    simp only [rowF, ZbR, mul_one, Zcs, rowAct, if_true, map_neg]
    dsimp only [ZbT]
    ring
  | succ a => simpa only [rowAct, Nat.succ_ne_zero, if_false, Nat.cast_succ] using Zcu s i a y
def Zcx {H N : ℕ} (I : Fin H → Fin N) (F : Fin H → LP) : Zas :=
  (Matrix.of fun i j => (F i).coeff (I j).val).det
theorem Zcy {H d : ℕ} (K : Matrix (Fin (H + d)) (Fin (H + d)) Zas)
    (A : Matrix (Fin H) (Fin (H + d)) Zas) (h : State H d) :
    ((A * K.transpose).submatrix id (Zbe h).val).det =
      ∑ g, ZbZ K h g * (A.submatrix id (Zbe g).val).det := by
  let I := (Zbe h).val
  rw [show (A * K.transpose).submatrix id I = A * K.transpose.submatrix id I by rfl,
    ZaQ]
  let e := ofBijective (@Zbe H d) Zbi
  refine sum_bij (fun f hf => e.symm ⟨f, (Finset.mem_filter.mp hf).2⟩) ?_ ?_ ?_ ?_
  · simp
  · intro a ha b hb heq
    exact congrArg Subtype.val (e.symm.injective heq)
  · intro g _
    exact ⟨(Zbe g).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Zbe g).prop⟩,
      e.symm_apply_apply g⟩
  · intro f hf
    have he : (Zbe (e.symm ⟨f, (Finset.mem_filter.mp hf).2⟩)).val = f :=
      congrArg Subtype.val (e.apply_symm_apply ⟨f, (Finset.mem_filter.mp hf).2⟩)
    rw [show (K.transpose.submatrix id I).submatrix f id =
      (K.submatrix I f).transpose by rfl, det_transpose, ZbZ, he, mul_comm]
theorem Zcz {H d s : ℕ} (y : Zas) (h g : State H d) :
    (gauge s y * ZbS s : Matrix (State H d) (State H d) Zas) h g = qInt s (-(H : ℤ) * d.choose 2) *
      Zcx (Zbe h).val
        (fun i : Fin H => remOp H d s (rowAct s y i.val (ZaY g i.rev))) := by
  let K := ZbY H d s y
  let I := (Zbe h).val
  let F (i : Fin H) := remOp H d s (rowAct s y i.val (ZaY g i.rev))
  have he : ((phi s g * K.transpose).submatrix id I) =
      Matrix.of (fun i j => -qInt s i.val * (F i).coeff (I j).val) := by
    ext i j
    simp only [submatrix_apply, of_apply, id_eq, K, Zcv, Zcw,
      ← smul_eq_C_mul, map_smul, coeff_smul, smul_eq_mul, F]
  have hdet : ((phi s g * K.transpose).submatrix id I).det =
      ((∏ i : Fin H, -qInt s i.val) * Zcx I F) := by
    rw [he, Zcx, ← det_mul_column]
    rfl
  have hp : (∏ i : Fin H, -qInt s i.val) = (-1 : Zas) ^ H * qInt s (H.choose 2) := by
    have hq (u : ℕ) : (∏ i ∈ Finset.range u, qInt s (i : ℤ)) = qInt s (u.choose 2) := by
      induction u with
      | zero => simp [Zat]
      | succ u hu =>
        rw [Finset.prod_range_succ, hu, ← Zau, Nat.choose_succ_succ, choose_one_right]
        push_cast
        congr 1
        omega
    rw [show (fun i : Fin H => -qInt s i.val) = (fun i => (-1 : Zas) * qInt s i.val) by
      funext i; simp]
    simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Fin.prod_univ_eq_prod_range (fun j => qInt s (j : ℤ)), hq]
  have hc : ((-1 : Zas) ^ H * qInt s (-(H.choose 2 : ℤ))) *
      ((-1 : Zas) ^ H * qInt s (H.choose 2)) = 1 := by
    rw [mul_mul_mul_comm, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul,
      ← Zau, neg_add_cancel, Zat]
  calc
    _ = qInt s (-(H : ℤ) * d.choose 2) *
        (((-1 : Zas) ^ H * qInt s (-(H.choose 2 : ℤ))) *
          ((phi s g * K.transpose).submatrix id I).det) := by
      rw [Zcy]
      simp only [mul_apply, gauge, Matrix.smul_apply, smul_eq_mul, ZbS,
        mul_sum, K]
      apply sum_congr rfl
      intro l _
      ring
    _ = _ := by rw [hdet, hp, ← mul_assoc _ _ (Zcx I F), hc, one_mul]
def retain {α : Type} [Fintype α] (p : α → Prop) : Finset α :=
  @Finset.filter α p (Classical.decPred p) Finset.univ
theorem ZcA {α : Type} [Fintype α] (p : α → Prop) (a : α) :
    a ∈ retain p ↔ p a := by simp [retain]
def rowAlt {H N : ℕ} (I : Fin H → Fin N) (L : LP →ₗ[Zas] LP) :
    LP [⋀^Fin H]→ₗ[Zas] Zas :=
  Matrix.detRowAlternating.compLinearMap
    (LinearMap.pi fun j => (Polynomial.lcoeff Zas (I j).val).comp L)
theorem ZcB {H N : ℕ} (I : Fin H → Fin N) (L : LP →ₗ[Zas] LP)
    (F : Fin H → LP) : rowAlt I L F = Zcx I (fun i => L (F i)) := rfl
theorem ZcC {H : ℕ} {α : Type} [Fintype α]
    (A : LP [⋀^Fin H]→ₗ[Zas] Zas) (D : Fin H → Finset α) (F : Fin H → α → LP) :
    A (fun i => ∑ a ∈ D i, F i a) =
      ∑ b ∈ retain (fun b : Fin H → α => ∀ i, b i ∈ D i), A (fun i => F i (b i)) := by
  change A.toMultilinearMap _ = _
  rw [MultilinearMap.map_sum_finset]
  rw [show Fintype.piFinset D = retain (fun b : Fin H → α => ∀ i, b i ∈ D i) by
    ext b; simp [ZcA]]
  rfl
theorem ZcD {H : ℕ} {α : Type} [Fintype α] [LinearOrder α]
    (A : LP [⋀^Fin H]→ₗ[Zas] Zas) (D : Fin H → Finset α) (F : Fin H → α → LP)
    (hcancel : ∀ i j : Fin H, i.val + 1 = j.val → ∀ c ∈ D i,
      F i c ≠ 0 → ∃ t : Zas, (∑ b ∈ (D j).filter (· < c), F j b) = t • F i c) :
    (∑ b ∈ retain (fun b : Fin H → α => ∀ i, b i ∈ D i), A (fun i => F i (b i))) =
      ∑ b ∈ retain (fun b : Fin H → α => (∀ i, b i ∈ D i) ∧ Monotone b),
        A (fun i => F i (b i)) := by
  let S (k : ℕ) := Finset.univ.filter fun b : Fin H → α => (∀ i, b i ∈ D i) ∧
    ∀ i j : Fin H, i.val + 1 = j.val → j.val < k → b i ≤ b j
  let V (b : Fin H → α) := A (fun i => F i (b i))
  have hS (k : ℕ) (b : Fin H → α) :
      b ∈ S k ↔ (∀ i, b i ∈ D i) ∧ ∀ i j : Fin H, i.val + 1 = j.val → j.val < k → b i ≤ b j := by
    simp [S]
  have hb0 : S 0 = retain (fun b : Fin H → α => ∀ i, b i ∈ D i) := by ext b; simp [S, ZcA]
  have hbH : S H = retain (fun b : Fin H → α => (∀ i, b i ∈ D i) ∧ Monotone b) := by
    ext b
    rw [hS, ZcA]
    simp only [and_congr_right_iff]
    intro _
    constructor
    · intro hb
      cases H with
      | zero => intro i; exact Fin.elim0 i
      | succ H => exact Fin.monotone_iff_le_succ.mpr fun i => hb i.castSucc i.succ rfl i.succ.isLt
    · intro hb i j hij _
      exact hb (show i ≤ j from by change i.val ≤ j.val; omega)
  rw [← hb0, ← hbH]
  change ∑ b ∈ S 0, V b = ∑ b ∈ S H, V b
  have step : ∀ k ≤ H, (∑ b ∈ S 0, V b) = ∑ b ∈ S k, V b := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [ih (Nat.le_of_succ_le hk)]
      by_cases hk0 : k = 0
      · subst k
        congr 1
        ext b
        rw [hS, hS]
        exact ⟨fun hb => ⟨hb.1, fun i j hij hj => by omega⟩,
          fun hb => ⟨hb.1, fun i j hij hj => by omega⟩⟩
      let i : Fin H := ⟨k - 1, by omega⟩
      let j : Fin H := ⟨k, by omega⟩
      have hij : i.val + 1 = j.val := by change k - 1 + 1 = k; omega
      have hne : i ≠ j := fun h => by rw [h] at hij; omega
      have he : S (k + 1) = (S k).filter fun b => b i ≤ b j := by
        ext b
        rw [hS (k + 1) b, Finset.mem_filter, hS k b]
        refine ⟨fun hb => ⟨⟨hb.1, fun p q hp hq => hb.2 p q hp (by omega)⟩,
          hb.2 i j hij (Nat.lt_succ_self k)⟩, ?_⟩
        intro hb
        refine ⟨hb.1.1, fun p q hp hq => ?_⟩
        by_cases hl : q.val < k
        · exact hb.1.2 p q hp hl
        · have hq' : q = j := Fin.ext (by change q.val = k; omega)
          have hp' : p = i := Fin.ext (by change p.val = k - 1; omega)
          simpa only [hp', hq'] using hb.2
      let T := (S k).filter fun b => b j < b i
      have hsum : ∑ b ∈ T, V b = 0 := by
        let tag (b : Fin H → α) := update b j (b i)
        rw [← Finset.sum_fiberwise_of_maps_to (t := T.image tag)
          (fun b hb => mem_image_of_mem tag hb)]
        apply sum_eq_zero
        intro t ht
        obtain ⟨b, hb, rfl⟩ := mem_image.mp ht
        have hdom := (hS k b).mp (Finset.mem_filter.mp hb).1
        have hmem (c : α) (hc : c ∈ D j) (hlt : c < b i) : update b j c ∈ T := by
          refine Finset.mem_filter.mpr ⟨(hS _ _).mpr ⟨fun p => ?_, fun p q hp hq => ?_⟩, ?_⟩
          · by_cases hp : p = j
            · subst p; simpa using hc
            · simpa [update_of_ne hp] using hdom.1 p
          · have hpj : p ≠ j := fun he => by subst p; change k + 1 = q.val at hp; omega
            have hqj : q ≠ j := fun he => by subst q; exact (Nat.lt_irrefl k) hq
            simpa [update_of_ne hpj, update_of_ne hqj] using hdom.2 p q hp hq
          · simpa [update_of_ne hne] using hlt
        have htag (c : α) : tag (update b j c) = tag b := by
          funext p
          by_cases hp : p = j <;> simp [tag, hp, update_of_ne hne]
        have hfib : (T.filter fun a => tag a = tag b) =
            ((D j).filter (· < b i)).image (update b j) := by
          ext a
          rw [Finset.mem_filter, mem_image]
          constructor
          · rintro ⟨ha, he⟩
            have heq : update b j (a j) = a := by
              funext p
              by_cases hp : p = j
              · subst p; simp
              · simpa [tag, update_of_ne hp] using (congrFun he p).symm
            have hi' : a i = b i := by
              simpa [tag, update_of_ne hne] using congrFun he i
            have had := (hS k a).mp (Finset.mem_filter.mp ha).1
            exact ⟨a j, Finset.mem_filter.mpr ⟨had.1 j, hi' ▸ (Finset.mem_filter.mp ha).2⟩, heq⟩
          · rintro ⟨c, hc, rfl⟩
            exact ⟨hmem c (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hc).2, htag c⟩
        rw [hfib, sum_image]
        · let R (p : Fin H) := F p (b p)
          have huv (c : α) : V (update b j c) = A (update R j (F j c)) := by
            unfold V
            apply congrArg (fun rows => A rows)
            funext p
            by_cases hp : p = j
            · subst p; simp
            · simp [R, update_of_ne hp]
          simp_rw [huv]
          rw [← A.map_update_sum]
          by_cases hR : F i (b i) = 0
          · let G := update R j (∑ a ∈ (D j).filter (· < b i), F j a)
            have hG : G i = 0 := by simp [G, R, update_of_ne hne, hR]
            change A G = 0
            rw [← Function.update_eq_self i G, hG]
            exact A.toMultilinearMap.map_update_zero G i
          · obtain ⟨u, hu⟩ := hcancel i j hij (b i) (hdom.1 i) hR
            rw [hu, A.map_update_smul]
            suffices A (update R j (F i (b i))) = 0 by simp [this]
            apply A.map_eq_zero_of_eq _ (i := i) (j := j) _ hne
            simp [R, update_of_ne hne]
        · intro p _ q _ hh
          simpa using congrFun hh j
      rw [he]
      have hs := Finset.sum_filter_add_sum_filter_not (s := S k) (fun b => b i ≤ b j) V
      rw [show (S k).filter (fun b => ¬ b i ≤ b j) = T by simp [T, not_le]] at hs
      rw [hsum, add_zero] at hs
      exact hs.symm
  exact step H le_rfl
def geom (y : Zas) (v : ℕ) : Zas := ∑ r ∈ Finset.range (v + 1), y ^ r
theorem ZcE (y : Zas) (v : ℕ) (hv : 0 < v) :
    geom y (v + 1) = (1 + y) * geom y v - y * geom y (v - 1) := by
  have hrec (w : ℕ) : geom y (w + 1) = geom y w + y ^ (w + 1) :=
    sum_range_succ _ _
  have hv' := hrec (v - 1)
  rw [Nat.sub_add_cancel hv] at hv'
  rw [hrec, pow_succ]
  linear_combination -y * hv'
def ZcF {H : ℕ} (i : Fin H) : Fin (H + 1) :=
  ⟨i.val - 1, by have := i.isLt; omega⟩
def mix {H : ℕ} (z : ℕ) (y : Zas) : Matrix (Fin H) (Fin (H + 1)) Zas :=
  fun i j => if i.val < z then
    (if j = i.castSucc then 1 + y else 0) - (if j = i.succ then 1 else 0) -
      (if 0 < i.val then if j = ZcF i then y else 0 else 0)
  else if j = i.succ then 1 else 0
def mixCof {H : ℕ} (z : ℕ) (y : Zas) (v : Fin (H + 1)) : Zas :=
  (-1) ^ v.val * ((mix z y).submatrix id v.succAbove).det
theorem ZcG {H : ℕ} (z : ℕ) (y : Zas) (i : Fin H) :
    ∑ j : Fin (H + 1), mix z y i j * mixCof z y j = 0 := by
  let M : Matrix (Fin (H + 1)) (Fin (H + 1)) Zas := Matrix.of fun p =>
    Fin.cases (mix z y i) (mix z y) p
  have hM : M.det = 0 := Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm
    (show M 0 = M i.succ from rfl)
  rw [Matrix.det_succ_row_zero] at hM
  change (∑ j : Fin (H + 1), (-1 : Zas) ^ j.val * mix z y i j *
    ((mix z y).submatrix id j.succAbove).det) = 0 at hM
  simpa only [mixCof, mul_left_comm, mul_assoc] using hM
theorem ZcH {H : ℕ} (z : ℕ) (y : Zas) (hz : z ≤ H) :
    mixCof z y (0 : Fin (H + 1)) = (-1) ^ z := by
  rw [mixCof, val_zero, pow_zero, one_mul, Fin.succAbove_zero, Matrix.det_of_isLowerTriangular]
  · have hdiag (i : Fin H) :
        ((mix z y).submatrix id Fin.succ) i i = if i.val < z then -1 else 1 := by
      have hn : i.succ ≠ i.castSucc := by intro h; have := congrArg val h; simp at this
      have hp : i.succ ≠ ZcF i := by
        intro h
        have he := congrArg val h
        change i.val + 1 = i.val - 1 at he
        omega
      simp [submatrix_apply, mix, hn, hp]
    simp_rw [hdiag]
    rw [prod_ite, Finset.prod_const, prod_const_one, mul_one]
    congr 1
    apply Eq.trans (b := (Finset.range z).card) _ (Finset.card_range z)
    apply card_bij (fun i _ => i.val)
    · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i _ j _ h; exact Fin.ext h
    · intro a ha
      have hh := Finset.mem_range.mp ha
      exact ⟨⟨a, hh.trans_le hz⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩, rfl⟩
  · intro i j hij
    have hij' : i.val < j.val := hij
    have h1 : j.succ ≠ i.castSucc := by intro h; have := congrArg val h; simp at this; omega
    have h2 : j.succ ≠ i.succ := by intro h; have := congrArg val h; simp at this; omega
    have h3 : j.succ ≠ ZcF i := by
      intro he
      have := congrArg val he
      change j.val + 1 = i.val - 1 at this
      omega
    simp [mix, submatrix_apply, h1, h2, h3]
theorem ZcI {H : ℕ} (z : ℕ) (y : Zas) (i : Fin H) :
    mixCof z y i.succ = if i.val < z then
      (1 + y) * mixCof z y i.castSucc -
        (if 0 < i.val then y * mixCof z y (ZcF i) else 0)
      else 0 := by
  have h := ZcG z y i
  by_cases hi : i.val < z
  · rw [if_pos hi]
    by_cases hpos : 0 < i.val <;>
      simp [mix, hi, hpos, sub_mul, sum_sub_distrib, ite_mul] at h ⊢ <;>
      linear_combination -h
  · simpa [mix, hi, ite_mul] using h
theorem ZcJ {H : ℕ} (z : ℕ) (y : Zas) (hz : z ≤ H) (v : Fin (H + 1)) :
    mixCof z y v = if v.val ≤ z then (-1) ^ z * geom y v.val else 0 := by
  have hh (k : ℕ) (hk : k < H + 1) :
      mixCof z y (⟨k, hk⟩ : Fin (H + 1)) =
        if k ≤ z then (-1) ^ z * geom y k else 0 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => simpa [geom] using ZcH z y hz
      | succ k =>
        let i : Fin H := ⟨k, by omega⟩
        change mixCof z y i.succ = _
        rw [ZcI]
        by_cases hkz : k < z
        · rw [if_pos (show i.val < z from hkz), if_pos (Nat.succ_le_of_lt hkz)]
          have hs : mixCof z y i.castSucc = (-1 : Zas) ^ z * geom y k := by
            rw [show i.castSucc = ⟨k, by omega⟩ by apply Fin.ext; rfl]
            simpa only [if_pos hkz.le] using ih k (Nat.lt_succ_self k) (by omega)
          rw [hs]
          by_cases hk0 : 0 < k
          · have hp : mixCof z y (ZcF i) = (-1 : Zas) ^ z * geom y (k - 1) := by
              rw [show ZcF i = ⟨k - 1, by omega⟩ by apply Fin.ext; rfl]
              simpa only [if_pos (show k - 1 ≤ z by omega)] using ih (k - 1) (by omega) (by omega)
            rw [if_pos (show 0 < i.val from hk0), hp, ZcE y k hk0]
            ring
          · have : k = 0 := by omega
            subst k
            simp [i, geom, sum_range_succ] <;> ring
        · simp [i, hkz, show ¬ k + 1 ≤ z by omega]
  exact hh v.val v.isLt
def parts {H d : ℕ} (h : State H d) (i : Fin H) : ℕ := ZaY h i.rev
theorem ZcK {H d : ℕ} (h : State H d) : Monotone (parts h) :=
  fun _ _ hle => Zba h (Fin.rev_le_rev.mpr hle)
theorem ZcL {H d : ℕ} (h : State H d) (i : Fin H) : parts h i ≤ d :=
  ZaZ h i.rev
theorem ZcM {H d : ℕ} (h : State H d) (i : Fin H) (r : ℕ) :
    r < parts h i ↔ i.rev.val < ZaT h r := by
  by_cases hr : r < d
  · simpa only [parts, ZaU h (⟨r, hr⟩ : Fin d)] using Zbd h i.rev ⟨r, hr⟩
  · rw [ZaV h (by omega)]
    exact iff_of_false (not_lt_of_ge ((ZcL h i).trans (by omega))) (Nat.not_lt_zero _)
theorem ZcN {H d : ℕ} (h : State H d) (i : Fin H) :
    parts h i = 0 ↔ i.val < H - ZaT h 0 := by
  have h := ZcM h i 0
  rw [val_rev] at h
  have hi := i.isLt
  omega
theorem ZcO {H d : ℕ} (h g : State H d) :
    Zbl h g ↔ ∀ i : Fin H, parts h i ≤ parts g i + 1 := by
  constructor
  · intro hs i
    by_contra! hi
    have hr : parts g i < d := by have := ZcL h i; omega
    let r : Fin d := ⟨parts g i, hr⟩
    have h₁ := (ZcM h i (r.val + 1)).mp hi
    have h₂ := (ZcM g i r.val).mpr (lt_of_lt_of_le h₁ (hs r))
    exact (Nat.lt_irrefl _) h₂
  · intro hs r
    by_contra! hr
    let j : Fin H := ⟨ZaT g r.val, hr.trans_le (ZaW h _)⟩
    have h₁ : r.val + 1 < parts h j.rev := (ZcM _ _ _).mpr (by simpa [j] using hr)
    have h₂ : parts g j.rev ≤ r.val := by
      by_contra! he
      have hh := (ZcM g j.rev r.val).mp he
      simpa [j] using hh
    have := hs j.rev
    omega
theorem ZcP {H : ℕ} (a : ℕ) (ha : a ≤ H) :
    (Finset.univ.filter fun i : Fin H => i.rev.val < a).card = a := by
  apply Eq.trans (b := (Finset.range a).card) _ (Finset.card_range a)
  apply card_bij (fun i _ => i.rev.val)
  · intro i hi
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  · intro i _ j _ he
    exact Fin.rev_injective (Fin.ext he)
  · intro u hu
    have h := Finset.mem_range.mp hu
    let i : Fin H := ⟨u, h.trans_le ha⟩
    exact ⟨i.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [i] using h⟩, by simp [i]⟩
theorem ZcQ {H d : ℕ} {h g : State H d} (hv : Zbl h g) (r : Fin d) :
    (Finset.univ.filter fun i : Fin H => parts g i = r.val + 1 ∧ parts h i ≤ parts g i).card =
      Zbm h g r := by
  let L := ZaT g r.val
  let U := max (ZaT h (r.val + 1)) (ZaT g (r.val + 1))
  let P := Finset.univ.filter fun i : Fin H => i.rev.val < L
  let Q := Finset.univ.filter fun i : Fin H => i.rev.val < U
  have hUL : U ≤ L := max_le (hv r) (ZaX g (by omega))
  have hQP : Q ⊆ P := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hi).2).trans_le hUL⟩
  have he : (Finset.univ.filter fun i : Fin H => parts g i = r.val + 1 ∧ parts h i ≤ parts g i) = P \ Q := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, P, Q, L, U, lt_max_iff,
      ← ZcM h, ← ZcM g]
    omega
  rw [he, Finset.card_sdiff_of_subset hQP, ZcP L (ZaW g _),
    ZcP U (max_le (ZaW h _) (ZaW g _))]
  rfl
theorem ZcR {H d : ℕ} : Injective (@parts H d) := by
  intro h g he
  apply Zbi.injective
  apply ZaS
  intro i
  change parts h i + i.val = parts g i + i.val
  rw [he]
theorem ZcS {H d : ℕ} (b : Fin H → ℕ) (hb : Monotone b) (hd : ∀ i, b i ≤ d) :
    ∃ h : State H d, parts h = b := by
  let I : ZaR H (H + d) := ⟨fun i => ⟨b i + i.val, by have := hd i; have := i.isLt; omega⟩,
    fun i j hij => Nat.add_lt_add_of_le_of_lt (hb hij.le) hij⟩
  obtain ⟨h, hh⟩ := Zbi.surjective I
  refine ⟨h, funext fun i => ?_⟩
  have hci := congrArg (fun J : ZaR H (H + d) => (J.val i).val) hh
  change parts h i + i.val = b i + i.val at hci
  omega
theorem ZcT {H : ℕ} (F : (Fin H → Fin (H + 1)) → Zas) :
    (∑ c ∈ ZaO H (H + 1), F c) = ∑ v : Fin (H + 1), F v.succAbove := by
  have hI : Injective (Fin.succAbove (n := H)) := by
    intro p q hpq
    by_contra hne
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
    exact (Fin.succAbove_ne p i) ((congrFun hpq i).trans hi)
  have he : ZaO H (H + 1) = Finset.univ.image Fin.succAbove := by
    ext f
    simp only [ZaO, Finset.mem_filter, Finset.mem_univ, true_and, mem_image]
    constructor
    · intro hf
      let I : ZaR H (H + 1) := ⟨f, hf⟩
      let P (i : Fin H) : Prop := (f i).val - i.val = 0
      let v : Fin (H + 1) := ⟨(Finset.univ.filter P).card, by
        have hc := Finset.card_filter_le Finset.univ P
        rw [Finset.card_univ, Fintype.card_fin] at hc
        omega⟩
      refine ⟨v, funext fun i => ?_⟩
      have hv : i.val < v.val ↔ P i := Zbb P (fun a b hab hb => by
        have he := Zbf I hab
        change (f a).val - a.val ≤ (f b).val - b.val at he
        unfold P at hb ⊢
        omega) i
      have hl := Zbg I i
      have hu := Zbh I i
      change i.val ≤ (f i).val at hl
      change (f i).val - i.val ≤ 1 at hu
      by_cases hi : i.val < v.val
      · rw [Fin.succAbove_of_castSucc_lt _ _ hi]
        have h := hv.mp hi
        apply Fin.ext
        change (f i).val - i.val = 0 at h
        change i.val = (f i).val
        omega
      · rw [Fin.succAbove_of_le_castSucc _ _ (Nat.le_of_not_gt hi)]
        have h := mt hv.mpr hi
        apply Fin.ext
        change (f i).val - i.val ≠ 0 at h
        change i.val + 1 = (f i).val
        omega
    · rintro ⟨v, rfl⟩
      exact Fin.strictMono_succAbove v
  rw [he, sum_image (hI.injOn)]
theorem ZcU {H : ℕ} (a b : ℕ) (hb : b ≤ H) :
    (Finset.univ.filter fun i : Fin H => a ≤ i.val ∧ i.val < b).card = b - a := by
  apply Eq.trans (b := (Finset.Ico a b).card) _ (Nat.card_Ico a b)
  apply card_bij (fun i _ => i.val)
  · intro i hi; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hi).2
  · intro i _ j _ h; exact Fin.ext h
  · intro i hi
    obtain ⟨ha, hh⟩ := Finset.mem_Ico.mp hi
    exact ⟨⟨i, hh.trans_le hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hh⟩, rfl⟩
theorem ZcV {H N : ℕ} (I : Fin H → Fin N) (L : LP →ₗ[Zas] LP)
    (s z : ℕ) (hz : z ≤ H) (y : Zas) (R : Fin H → LP)
    (hR : ∀ i : Fin H, i.val < z → R i = rowAct s y i.val 0) :
    rowAlt I L R =
      ∑ v ∈ Finset.univ.filter (fun v : Fin (H + 1) => v.val ≤ z), geom y v.val *
        rowAlt I L (fun i => if i.val < z then rowF s i.val (if i.val < v.val then 0 else 1) else R i) := by
  let P (j : Fin (H + 1)) : LP :=
    if h : j.val ≤ z then X ^ j.val else R (j.pred (fun hj => by subst j; simp at h))
  let A := mix (H := H) z y
  let B : Matrix (Fin (H + 1)) (Fin H) Zas :=
    Matrix.of fun i j => (L (P i)).coeff (I j).val
  have hterm (j : Fin (H + 1)) (a : Zas) :
      (∑ l : Fin (H + 1), (if l = j then a else 0) • P l) = a • P j := by
    simp only [ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hm (i : Fin H) : (∑ j : Fin (H + 1), A i j • P j) = R i := by
    by_cases hi : i.val < z
    · rw [hR i hi]
      have hcc : i.castSucc.val ≤ z := hi.le
      have hss : i.succ.val ≤ z := Nat.succ_le_of_lt hi
      have hpp : (ZcF i).val ≤ z := by change i.val - 1 ≤ z; omega
      by_cases hp : i.val = 0
      · have hh : ¬ 0 < i.val := by omega
        simp only [A, mix, if_pos hi, if_neg hh, sub_smul, zero_smul, sum_sub_distrib,
          Finset.sum_const_zero, sub_zero, hterm]
        simp [P, hi, hcc, hss, rowAct, hp, smul_eq_C_mul, show z ≠ 0 by omega]
      · have hh : 0 < i.val := by omega
        simp only [A, mix, if_pos hi, if_pos hh, sub_smul, sum_sub_distrib, hterm]
        simp [P, hi.le, hi, rowAct, hp, ZcF, smul_eq_C_mul, show i.val ≤ z + 1 by omega]
    · have hss : ¬ i.succ.val ≤ z := by change ¬ i.val + 1 ≤ z; omega
      simp only [A, mix, if_neg hi, hterm, one_smul]
      simp [P, hi, hss]
  have hM : (Matrix.of fun i j => (L (R i)).coeff (I j).val) = A * B := by
    ext i j
    rw [of_apply, mul_apply, ← hm i]
    simp only [map_sum, map_smul, finsetSum_coeff, coeff_smul, smul_eq_mul, B, of_apply]
  conv_lhs => rw [ZcB, Zcx, hM, ZaQ, ZcT]
  rw [sum_filter]
  apply sum_congr rfl
  intro v _
  let b := v.val
  have hcof : (-1 : Zas) ^ b * (A.submatrix id v.succAbove).det =
      if b ≤ z then (-1) ^ z * geom y b else 0 := ZcJ z y hz v
  have hn (a : ℕ) : (-1 : Zas) ^ a * (-1) ^ a = 1 := by
    rw [← mul_pow, neg_mul_neg, mul_one, one_pow]
  have hdet : (A.submatrix id v.succAbove).det =
      (-1 : Zas) ^ b * (if b ≤ z then (-1) ^ z * geom y b else 0) := by
    rw [← hcof, ← mul_assoc, hn, one_mul]
  rw [hdet]
  by_cases hv : b ≤ z
  · rw [if_pos hv, if_pos hv]
    let F (i : Fin H) := if i.val < z then rowF s i.val (if i.val < b then 0 else 1) else R i
    let c (i : Fin H) : Zas := if b ≤ i.val ∧ i.val < z then -1 else 1
    have hP (i : Fin H) : P (v.succAbove i) = c i • F i := by
      by_cases hi : i.val < b
      · have hz' := hi.trans_le hv
        rw [Fin.succAbove_of_castSucc_lt _ _ hi]
        simp [P, F, c, hi, hz', hz'.le, not_le_of_gt hi, rowF, ZbR]
      · rw [Fin.succAbove_of_le_castSucc _ _ (Nat.le_of_not_gt hi)]
        by_cases hz' : i.val < z
        · have hsz : i.val + 1 ≤ z := hz'
          simp [P, F, c, hi, Nat.le_of_not_gt hi, hz', hsz, rowF, Zcq, Zat, newton, pow_succ] <;> ring
        · have hsz : ¬ i.val + 1 ≤ z := by omega
          simp [P, F, c, hz', hsz]
    have hB : (B.submatrix v.succAbove id).det = rowAlt I L (fun i => c i • F i) := by
      rw [ZcB, Zcx]
      simp_rw [← hP]
      rfl
    have hc : (∏ i : Fin H, c i) = (-1) ^ (z - b) := by
      simp only [c, prod_ite, Finset.prod_const, prod_const_one, one_pow, mul_one,
        ZcU b z hz]
    rw [hB, (rowAlt I L).map_smul_univ, hc]
    have he : (-1 : Zas) ^ b * (-1) ^ z * (-1) ^ (z - b) = 1 := by
      rw [← pow_add, ← pow_add, show b + z + (z - b) = z + z by omega, pow_add, hn]
    change _ = geom y b * rowAlt I L F
    simp only [smul_eq_mul]
    rw [show (-1 : Zas) ^ b * ((-1) ^ z * geom y b) *
      ((-1) ^ (z - b) * rowAlt I L F) =
      ((-1 : Zas) ^ b * (-1) ^ z * (-1) ^ (z - b)) * (geom y b * rowAlt I L F) by ring,
      he, one_mul]
  · simp [b] at hv
    simp [b, not_le_of_gt hv]
def ZcW {H d : ℕ} (g : State H d) (i : Fin H) : Fin (d + 2) :=
  ⟨parts g i + 1, by have := ZcL g i; omega⟩
def ZcX (d : ℕ) (i v : ℕ) : Fin (d + 2) :=
  ⟨if i < v then 0 else 1, by split_ifs <;> omega⟩
def ZcY {H d : ℕ} (g : State H d) (v : ℕ) (i : Fin H) : Finset (Fin (d + 2)) :=
  if parts g i = 0 then {ZcX d i.val v} else Iic (ZcW g i)
def ZcZ {H d : ℕ} (s : ℕ) (y : Zas) (g : State H d) (i : Fin H) (b : Fin (d + 2)) :
    Zas := if parts g i = 0 ∨ b = ZcW g i then 1 else y * qInt s (parts g i)
def Zda {H d : ℕ} (s : ℕ) (y : Zas) (g : State H d) (i : Fin H) (b : Fin (d + 2)) :
    LP := ZcZ s y g i b • rowF s i.val b.val
theorem Zdb {H d : ℕ} (g : State H d) (v : ℕ) (i : Fin H) (b : Fin (d + 2))
    (hb : b ∈ ZcY g v i) : b ≤ ZcW g i := by
  by_cases ha : parts g i = 0
  · rw [ZcY, if_pos ha, mem_singleton] at hb
    subst b
    change (if i.val < v then 0 else 1) ≤ parts g i + 1
    split_ifs <;> omega
  · simpa [ZcY, ha] using hb
theorem Zdc {M : ℕ} (s i : ℕ) (c : Fin M) :
    ∑ b ∈ Iio c, rowF s i b.val = X ^ i * ∑ k ∈ Finset.range c.val, ZbR s k := by
  simp only [rowF, mul_sum]
  apply sum_bij (fun b _ => b.val)
  · intro b hb
    have hh : b < c := mem_Iio.mp hb
    exact Finset.mem_range.mpr hh
  · intro a _ b _ h; exact Fin.ext h
  · intro a ha
    have h := Finset.mem_range.mp ha
    exact ⟨⟨a, h.trans c.isLt⟩, mem_Iio.mpr h, rfl⟩
  · intros; rfl
theorem Zdd {H d : ℕ} (s : ℕ) (y : Zas) (g : State H d)
    (i : Fin H) (c : Fin (d + 2)) (ha : parts g i ≠ 0) (hc : c ≤ ZcW g i) :
    (∑ b ∈ Iio c, Zda s y g i b) =
      (y * qInt s (parts g i)) • (X ^ i.val * ∑ k ∈ Finset.range c.val, ZbR s k) := by
  rw [← Zdc, Finset.smul_sum]
  apply sum_congr rfl
  intro b hb
  have hn := ne_of_lt ((mem_Iio.mp hb).trans_le hc)
  simp [Zda, ZcZ, ha, hn]
theorem Zde {H d : ℕ} (s : ℕ) (y : Zas) (g : State H d) (v : ℕ) (i : Fin H) :
    (∑ b ∈ ZcY g v i, Zda s y g i b) =
      if parts g i = 0 then rowF s i.val (if i.val < v then 0 else 1)
      else rowAct s y i.val (parts g i) := by
  by_cases ha : parts g i = 0
  · simp [ZcY, ha, Zda, ZcZ, ZcX]
  · have he : Iic (ZcW g i) = insert (ZcW g i) (Iio (ZcW g i)) := by
      ext b; simp [le_iff_eq_or_lt]
    rw [ZcY, if_neg ha, he, sum_insert (by simp), Zdd s y g i _ ha le_rfl]
    simp only [Zda, ZcZ, or_true, if_true, one_smul, rowAct, if_neg ha,
      ZcW, Zcr, smul_eq_C_mul, mul_assoc]
theorem Zdf {H d : ℕ} (s : ℕ) (y : Zas) (g : State H d) (v : ℕ)
    (i j : Fin H) (hij : i.val + 1 = j.val) (c : Fin (d + 2))
    (hc : c ∈ ZcY g v i) (hF : Zda s y g i c ≠ 0) :
    ∃ t : Zas, (∑ b ∈ (ZcY g v j).filter (· < c), Zda s y g j b) =
      t • Zda s y g i c := by
  have hle := ZcK g (show i ≤ j from by change i.val ≤ j.val; omega)
  by_cases ha : parts g j = 0
  · have hi : parts g i = 0 := by omega
    have he : c = ZcX d i.val v := by simpa [ZcY, hi] using hc
    have h := show ZcX d i.val v ≤ ZcX d j.val v by
      change (if i.val < v then 0 else 1) ≤ (if j.val < v then 0 else 1)
      split_ifs <;> omega
    refine ⟨0, ?_⟩
    rw [zero_smul, ZcY, if_pos ha]
    apply sum_eq_zero
    intro b hb
    simp only [Finset.mem_filter, mem_singleton, he] at hb
    exact (not_lt_of_ge h (hb.1 ▸ hb.2)).elim
  · have hcap : c ≤ ZcW g j := (Zdb g v i c hc).trans
      (show ZcW g i ≤ ZcW g j from by change parts g i + 1 ≤ parts g j + 1; omega)
    have he : (ZcY g v j).filter (· < c) = Iio c := by
      ext b
      simp only [ZcY, if_neg ha, Finset.mem_filter, mem_Iic, mem_Iio]
      exact ⟨And.right, fun hb => ⟨hb.le.trans hcap, hb⟩⟩
    rw [he, Zdd s y g j c ha hcap]
    by_cases hc0 : c.val = 0
    · exact ⟨0, by simp [hc0]⟩
    · let r := c.val - 1
      have hr : c.val = r + 1 := by unfold r; omega
      let u := -ZcZ s y g i c * qInt s r
      have hp : Zda s y g i c = u • (X ^ j.val * newton s r) := by
        simp only [Zda, rowF, hr, Zcq, u, smul_eq_C_mul, map_neg, map_mul, ← hij, pow_succ]
        ring
      have hu : u ≠ 0 := by intro he; exact hF (by simp [hp, he])
      refine ⟨y * qInt s (parts g j) / u, ?_⟩
      rw [hp, smul_smul, div_mul_cancel₀ _ hu, hr, Zcr]
theorem Zdg {H d N : ℕ} (I : Fin H → Fin N) (L : LP →ₗ[Zas] LP)
    (s : ℕ) (y : Zas) (g : State H d) (v : ℕ) :
    rowAlt I L (fun i => if parts g i = 0 then rowF s i.val (if i.val < v then 0 else 1)
        else rowAct s y i.val (parts g i)) =
      ∑ b ∈ retain (fun b : Fin H → Fin (d + 2) =>
        (∀ i, b i ∈ ZcY g v i) ∧ Monotone b),
        (∏ i : Fin H, ZcZ s y g i (b i)) * rowAlt I L (fun i => rowF s i.val (b i).val) := by
  simp_rw [← Zde s y g v]
  refine (ZcC (rowAlt I L) (ZcY g v) (Zda s y g)).trans ?_
  refine (ZcD (rowAlt I L) (ZcY g v) (Zda s y g) (Zdf s y g v)).trans ?_
  apply sum_congr rfl
  intro b _
  simp only [Zda, AlternatingMap.map_smul_univ, smul_eq_mul]
def shapeB {H d : ℕ} (h : State H d) (i : Fin H) : Fin (d + 2) :=
  ⟨parts h i, by have := ZcL h i; omega⟩
def zeros {H d : ℕ} (h : State H d) : ℕ := H - ZaT h 0
theorem Zdh {H d : ℕ} (h g : State H d) (v : ℕ) (hv : v ≤ zeros g) :
    (∀ i, shapeB h i ∈ ZcY g v i) ↔ Zbl h g ∧ v = min (zeros g) (zeros h) := by
  constructor
  · intro hb
    have hs : Zbl h g := (ZcO h g).mpr fun i =>
      Zdb g v i (shapeB h i) (hb i)
    refine ⟨hs, Zbc (d := H) (hv.trans (sub_le ..))
      ((min_le_left _ _).trans (sub_le ..)) fun i => ?_⟩
    rw [lt_min_iff]
    by_cases hi : i.val < zeros g
    · have ha := (ZcN g i).2 hi
      have he : shapeB h i = ZcX d i.val v := by simpa [ZcY, ha] using hb i
      have hh := congrArg val he
      change parts h i = (if i.val < v then 0 else 1) at hh
      rw [and_iff_right hi]
      change i.val < v ↔ i.val < H - ZaT h 0
      rw [← ZcN h i, hh]
      split_ifs <;> simp_all
    · exact iff_of_false (fun hp => hi (hp.trans_le hv)) (fun hp => hi hp.1)
  · rintro ⟨hs, rfl⟩ i
    have hb := (ZcO h g).mp hs i
    by_cases ha : parts g i = 0
    · rw [ZcY, if_pos ha, mem_singleton]
      apply Fin.ext
      change parts h i = (if i.val < min (zeros g) (zeros h) then 0 else 1)
      have hgi := (ZcN g i).mp ha
      by_cases hi : i.val < min (zeros g) (zeros h)
      · rw [if_pos hi]
        exact (ZcN h i).mpr ((lt_min_iff.mp hi).2)
      · rw [if_neg hi]
        have hneq : parts h i ≠ 0 := fun h0 => hi (lt_min_iff.mpr ⟨hgi, (ZcN h i).mp h0⟩)
        omega
    · rw [ZcY, if_neg ha, mem_Iic]
      exact hb
theorem Zdi {α : Type*} (s : ℕ) (T : Finset α) (f : α → ℤ) :
    (∏ a ∈ T, qInt s (f a)) = qInt s (∑ a ∈ T, f a) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [Zat]
  | @insert a S ha ih => rw [prod_insert ha, sum_insert ha, ih, Zau]
def Zdj {H d : ℕ} (s : ℕ) (y : Zas) (h g : State H d) : Zas :=
  y ^ (∑ r, Zbm h g r) *
    qInt s (∑ r : Fin d, (r.val + 1) * Zbm h g r)
theorem Zdk {H d : ℕ} (s : ℕ) (y : Zas) (h g : State H d)
    (hv : Zbl h g) :
    (∏ i : Fin H, ZcZ s y g i (shapeB h i)) = Zdj s y h g := by
  let T := Finset.univ.filter (fun i : Fin H => 0 < parts g i ∧ parts h i ≤ parts g i)
  let S := (Finset.univ : Finset (Fin d)).image (fun r => r.val + 1)
  have hW (i : Fin H) : ZcZ s y g i (shapeB h i) =
      if 0 < parts g i ∧ parts h i ≤ parts g i then y * qInt s (parts g i) else 1 := by
    by_cases ha : parts g i = 0
    · simp [ZcZ, ha]
    · by_cases hb : parts h i ≤ parts g i
      · have hn : shapeB h i ≠ ZcW g i := by
          intro he
          have hh := congrArg val he
          change parts h i = parts g i + 1 at hh
          omega
        simp [ZcZ, ha, hn, hb, Nat.pos_of_ne_zero ha]
      · have he : shapeB h i = ZcW g i := Fin.ext (by
          have := (ZcO h g).mp hv i
          change parts h i = parts g i + 1
          omega)
        simp [ZcZ, he, hb]
  have hmap (i : Fin H) (hi : i ∈ T) : parts g i ∈ S := by
    have hi' := (Finset.mem_filter.mp hi).2.1
    let r : Fin d := ⟨parts g i - 1, by have := ZcL g i; omega⟩
    exact mem_image.mpr ⟨r, Finset.mem_univ _, by change parts g i - 1 + 1 = parts g i; omega⟩
  have hb (r : Fin d) : (T.filter fun i => parts g i = r.val + 1).card = Zbm h g r := by
    rw [← ZcQ hv r]
    congr 1
    ext i
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  simp_rw [hW]
  rw [← Finset.prod_filter, ← Finset.prod_fiberwise_of_maps_to' (s := T) (t := S) hmap
    (fun a => y * qInt s a)]
  simp only [Finset.prod_const]
  rw [show S = Finset.univ.image (fun r : Fin d => r.val + 1) from rfl,
    Finset.prod_image (fun a _ b _ he => Fin.ext (by omega))]
  simp_rw [hb, mul_pow, Zax]
  rw [Finset.prod_mul_distrib, prod_pow_eq_pow_sum, Zdi, Zdj]
  congr 1
theorem Zdl (H d s : ℕ) : remOp H d s (ZbU H d s) = 0 := by
  have hn : (ZbU H d s).coeff (H + d) ≠ 0 := by
    rw [ZbU, Nat.add_comm H d, Polynomial.coeff_X_pow_mul, Zcm]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Zaw _ _)
  change ZbU H d s - C (_ / _) * ZbU H d s = 0
  rw [div_self hn, map_one, one_mul, sub_self]
theorem Zdm {H d s : ℕ} (I : Fin H → Fin (H + d))
    (b : Fin H → Fin (d + 2)) (hm : Monotone b)
    (hb : ∃ i : Fin H, d < (b i).val) :
    rowAlt I (remOp H d s) (fun i => rowF s i.val (b i).val) = 0 := by
  obtain ⟨i, hi⟩ := hb
  let j : Fin H := ⟨H - 1, by have := i.isLt; omega⟩
  have hij : i ≤ j := by change i.val ≤ H - 1; have := i.isLt; omega
  have hmono : (b i).val ≤ (b j).val := hm hij
  have hb' := (b j).isLt
  have he : (b j).val = d + 1 := by omega
  have hj : j.val + 1 = H := by change H - 1 + 1 = H; have := i.isLt; omega
  have hrow : rowF s j.val (b j).val = (-qInt s d) • ZbU H d s := by
    simp only [rowF, he, Zcq, ZbU, ← hj, pow_succ, smul_eq_C_mul, map_neg]
    ring
  rw [ZcB, Zcx]
  apply Matrix.det_eq_zero_of_row_eq_zero j
  intro t
  simp [hrow, Zdl]
theorem Zdn {H d s : ℕ} (I : Fin H → Fin (H + d))
    (y : Zas) (g : State H d) (v : ℕ) (hv : v ≤ zeros g) :
    (∑ b ∈ retain (fun b : Fin H → Fin (d + 2) =>
      (∀ i, b i ∈ ZcY g v i) ∧ Monotone b),
      (∏ i : Fin H, ZcZ s y g i (b i)) *
        rowAlt I (remOp H d s) (fun i => rowF s i.val (b i).val)) =
      ∑ h : State H d, if Zbl h g ∧ v = min (zeros g) (zeros h) then
        Zdj s y h g * rowAlt I (remOp H d s) (fun i => rowF s i.val (parts h i)) else 0 := by
  let S := retain fun b : Fin H → Fin (d + 2) =>
    (∀ i, b i ∈ ZcY g v i) ∧ Monotone b
  let T := S.filter fun b => ∀ i, (b i).val ≤ d
  let U := (Finset.univ : Finset (State H d)).filter fun h => Zbl h g ∧ v = min (zeros g) (zeros h)
  let F (b : Fin H → Fin (d + 2)) := (∏ i : Fin H, ZcZ s y g i (b i)) *
    rowAlt I (remOp H d s) (fun i => rowF s i.val (b i).val)
  have hT : T = U.image shapeB := by
    ext b
    simp only [T, S, U, Finset.mem_filter, ZcA, Finset.mem_univ, true_and, mem_image]
    constructor
    · intro ⟨⟨hc, hm⟩, hb⟩
      have hmono : Monotone (fun i => (b i).val) := fun i j hij => hm hij
      obtain ⟨h, he⟩ := ZcS (fun i => (b i).val) hmono hb
      have hb' : shapeB h = b := funext fun i => Fin.ext (congrFun he i)
      exact ⟨h, (Zdh h g v hv).mp (hb' ▸ hc), hb'⟩
    · rintro ⟨h, hh, rfl⟩
      exact ⟨⟨(Zdh h g v hv).mpr hh, ZcK h⟩, ZcL h⟩
  have hI : Injective (shapeB : State H d → Fin H → Fin (d + 2)) := by
    intro h h' hh
    exact ZcR (funext fun i => congrArg val (congrFun hh i))
  change (∑ b ∈ S, F b) = _
  have hsub : T ⊆ S := Finset.filter_subset _ _
  rw [← sum_subset hsub, hT, sum_image hI.injOn]
  · unfold U
    rw [sum_filter]
    apply sum_congr rfl
    intro h _
    by_cases hval : Zbl h g ∧ v = min (zeros g) (zeros h)
    · simp only [if_pos hval]
      exact congrArg (fun a : Zas => a * rowAlt I (remOp H d s)
        (fun i => rowF s i.val (parts h i))) (Zdk s y h g hval.1)
    · simp [hval]
  · intro b hb hn
    have hh : ∃ i : Fin H, d < (b i).val := by
      contrapose! hn
      exact Finset.mem_filter.mpr ⟨hb, hn⟩
    simp only [F, Zdm I b ((ZcA _ _).mp hb).2 hh, mul_zero]
def Zdo {H d : ℕ} (g : State H d) : Finset (Fin (H + 1)) :=
  Finset.univ.filter fun v => v.val ≤ zeros g
theorem Zdp {H d s : ℕ} (y : Zas) (h g : State H d) (m : Zas) :
    (∑ v ∈ Zdo g, geom y v.val *
      (if Zbl h g ∧ v.val = min (zeros g) (zeros h) then
        Zdj s y h g * m else 0)) = Zbo s y h g * m := by
  by_cases hv : Zbl h g
  · have hc : min (zeros g) (zeros h) = Zbn h g := by
      unfold zeros Zbn
      omega
    let u : Fin (H + 1) := ⟨min (zeros g) (zeros h), lt_succ_of_le
      ((min_le_left _ _).trans (sub_le H (ZaT g 0)))⟩
    have hu : u ∈ Zdo g := Finset.mem_filter.mpr ⟨Finset.mem_univ _, min_le_left _ _⟩
    have hu' (v : Fin (H + 1)) : v.val = min (zeros g) (zeros h) ↔ v = u :=
      ⟨fun he => Fin.ext (show v.val = u.val from he), fun he => congrArg val he⟩
    simp only [hv, true_and, hu', mul_ite, mul_zero, Finset.sum_ite_eq', if_pos hu, Zbo, if_true]
    change geom y (min (zeros g) (zeros h)) * (Zdj s y h g * m) = _
    rw [hc]
    unfold geom Zdj
    ring
  · simp [hv, Zbo]
theorem Zdq {H d s : ℕ} (I : Fin H → Fin (H + d))
    (y : Zas) (g : State H d) :
    rowAlt I (remOp H d s) (fun i => rowAct s y i.val (parts g i)) =
      ∑ h : State H d, Zbo s y h g * rowAlt I (remOp H d s) (fun i => rowF s i.val (parts h i)) := by
  let A := rowAlt I (remOp H d s)
  let R (i : Fin H) := rowAct s y i.val (parts g i)
  let V (v : Fin (H + 1)) (i : Fin H) :=
    if i.val < zeros g then rowF s i.val (if i.val < v.val then 0 else 1) else R i
  let M (h : State H d) := A (fun i => rowF s i.val (parts h i))
  let Q (v : Fin (H + 1)) (h : State H d) :=
    if Zbl h g ∧ v.val = min (zeros g) (zeros h) then Zdj s y h g * M h else 0
  change A R = ∑ h : State H d, Zbo s y h g * M h
  have h0 : A R = ∑ v ∈ Zdo g, geom y v.val * A (V v) :=
    ZcV I (remOp H d s) s (zeros g) (sub_le H (ZaT g 0)) y R
      (fun i hi => by dsimp only [R]; rw [(ZcN g i).mpr hi])
  have h1 (v : Fin (H + 1)) (hv : v ∈ Zdo g) : A (V v) = ∑ h : State H d, Q v h := by
    have he : V v = (fun i => if parts g i = 0 then rowF s i.val (if i.val < v.val then 0 else 1)
        else R i) := by
      funext i
      have hi : parts g i = 0 ↔ i.val < zeros g := ZcN g i
      simp only [V, hi]
    rw [he]
    exact (Zdg I (remOp H d s) s y g v.val).trans
      (Zdn I y g v.val (Finset.mem_filter.mp hv).2)
  calc
    A R = ∑ v ∈ Zdo g, geom y v.val * A (V v) := h0
    _ = ∑ v ∈ Zdo g, geom y v.val * ∑ h : State H d, Q v h :=
      sum_congr rfl fun v hv => congrArg (geom y v.val * ·) (h1 v hv)
    _ = ∑ h : State H d, ∑ v ∈ Zdo g, geom y v.val * Q v h := by
      simp_rw [mul_sum]
      rw [sum_comm]
    _ = _ := sum_congr rfl fun h _ => Zdp y h g (M h)
theorem Zdr {H d s : ℕ} (h : State H d) (i : Fin H) :
    remOp H d s (rowF s i.val (parts h i)) = rowF s i.val (parts h i) := by
  let p := rowF s i.val (parts h i)
  have hp : p.natDegree < H + d := by
    apply (natDegree_mul_le_of_le (natDegree_X_pow _).le (Zcn _ _)).trans_lt
    have := ZcL h i
    have := i.isLt
    omega
  change p - C (p.coeff (H + d) / _) * _ = p
  rw [coeff_eq_zero_of_natDegree_lt hp]
  simp
theorem Zds {H d s : ℕ} (_hs : 0 < s) (y : Zas) :
    gauge (H := H) (d := d) s y * ZbS s = ZbS s * Zbo s y := by
  ext h g : 1
  let I := (Zbe h).val
  rw [Zcz]
  change qInt s (-(H : ℤ) * d.choose 2) *
    rowAlt I (remOp H d s) (fun i => rowAct s y i.val (parts g i)) = _
  rw [Zdq, mul_sum, mul_apply]
  apply sum_congr rfl
  intro j _
  rw [ZcB]
  simp_rw [Zdr]
  change _ * (_ * (Matrix.submatrix (phi s j) id I).det) =
    _ * (Matrix.submatrix (phi s j) id I).det * _
  ring
end GaugeProof
theorem Zdt {H d s : ℕ} (g : State H d) (i : Fin H) (j : Fin (H + d))
    (h : (Zbe g).val i < j) : phi s g i j = 0 := by
  have hj : ZaY g i.rev + i.val < j.val := h
  rw [phi, Polynomial.coeff_X_pow_mul', if_pos (by omega)]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt ((Zcn _ _).trans_lt (by omega))
theorem Zdu {H d s : ℕ} (g : State H d) (i : Fin H) :
    phi s g i ((Zbe g).val i) ≠ 0 := by
  change ((Polynomial.X ^ i.val) * ZbR s (ZaY g i.rev)).coeff
    (ZaY g i.rev + i.val) ≠ 0
  rw [Polynomial.coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel_right, Zco]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Zaw _ _)
theorem Zdv {H d s : ℕ} (h g : State H d) (i : Fin H)
    (hi : (Zbe g).val i < (Zbe h).val i) : ZbS s h g = 0 := by
  have hdet : ((phi s g).submatrix id (Zbe h).val).det = 0 := by
    rw [det_apply]
    apply sum_eq_zero
    intro σ _
    have hp : ∃ j, i ≤ j ∧ σ j ≤ i := by
      by_contra! hp
      have hsubset : (Ici i).image σ ⊆ Ioi i := by
        intro j hj
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hj
        exact mem_Ioi.mpr (hp k (Finset.mem_Ici.mp hk))
      have hcard := card_le_card hsubset
      rw [Finset.card_image_of_injective _ σ.injective] at hcard
      have hlt : Ioi i ⊂ Ici i := by
        apply Finset.ssubset_iff_subset_ne.mpr
        exact ⟨Finset.Ioi_subset_Ici_self, fun heq => by
          have hm : i ∈ Ici i := Finset.mem_Ici.mpr le_rfl
          exact (lt_irrefl i) (mem_Ioi.mp (heq ▸ hm : i ∈ Ioi i))⟩
      exact (not_le_of_gt (Finset.card_lt_card hlt)) hcard
    obtain ⟨j, hij, hji⟩ := hp
    have hz : ((phi s g).submatrix id (Zbe h).val) (σ j) j = 0 := by
      exact Zdt g (σ j) _ (lt_of_le_of_lt ((Zbe g).prop.monotone hji)
        (lt_of_lt_of_le hi ((Zbe h).prop.monotone hij)))
    have hpzero : (∏ k : Fin H, ((phi s g).submatrix id (Zbe h).val) (σ k) k) = 0 :=
      prod_eq_zero (Finset.mem_univ j) hz
    rw [hpzero, smul_zero]
  simp [ZbS, hdet]
theorem Zdw {H d s : ℕ} (h : State H d) : ZbS s h h ≠ 0 := by
  let B := (phi s h).submatrix id (Zbe h).val
  have htri : B.IsLowerTriangular := by
    intro i j hij
    exact Zdt h i _ ((Zbe h).prop hij)
  change qInt s (-(H : ℤ) * d.choose 2) * B.det ≠ 0
  rw [B.det_of_isLowerTriangular htri]
  exact mul_ne_zero (Zaw _ _) (prod_ne_zero_iff.mpr
    (fun i _ => Zdu h i))
theorem Zdx {H d s : ℕ} (_hs : 0 < s) :
    (ZbS (H := H) (d := d) s).det ≠ 0 := by
  rw [det_apply, sum_eq_single (1 : Equiv.Perm (State H d))]
  · simp only [Equiv.Perm.sign_one, Equiv.Perm.one_apply, one_smul]
    exact prod_ne_zero_iff.mpr (fun h _ => Zdw h)
  · intro σ _ hσ
    suffices ∃ g i, (Zbe g).val i < (Zbe (σ g)).val i from by
      obtain ⟨g, i, hi⟩ := this
      have hz : (∏ a : State H d, ZbS s (σ a) a) = 0 :=
        prod_eq_zero (Finset.mem_univ g) (Zdv (s := s) (σ g) g i hi)
      rw [hz, smul_zero]
    by_contra! h
    obtain ⟨g, hg⟩ : ∃ g, σ g ≠ g := by
      by_contra! hfix
      exact hσ (Equiv.ext hfix)
    have hne : (Zbe (σ g)).val ≠ (Zbe g).val :=
      fun heq => hg (Zbi.injective (Subtype.ext heq))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    let w (a : State H d) := ((Zbe a).val i).val
    have hle (a : State H d) : w (σ a) ≤ w a := h a i
    have hlt : w (σ g) < w g := lt_of_le_of_ne (hle g) (fun heq => hi (Fin.ext heq))
    exact (ne_of_lt (Finset.sum_lt_sum (fun a _ => hle a) ⟨g, Finset.mem_univ g, hlt⟩))
      (sum_comp σ w)
  · simp
theorem Zdy {H d s : ℕ} (hs : 0 < s) :
    IsUnit (ZbS (H := H) (d := d) s).det :=
  isUnit_iff_ne_zero.mpr (Zdx hs)
theorem Zdz {H d s : ℕ} (hs : 0 < s) (y : Zas) :
    Zbo (H := H) (d := d) s y * (ZbS s)⁻¹ = (ZbS s)⁻¹ * gauge s y := by
  let B := ZbS (H := H) (d := d) s
  let K := gauge (H := H) (d := d) s y
  let T := Zbo (H := H) (d := d) s y
  change T * B⁻¹ = B⁻¹ * K
  calc
    _ = B⁻¹ * (B * T) * B⁻¹ := by rw [Matrix.nonsing_inv_mul_cancel_left _ _ (Zdy hs)]
    _ = B⁻¹ * (K * B) * B⁻¹ := by rw [Zds hs]
    _ = _ := by rw [← Matrix.mul_assoc B⁻¹ K B, Matrix.mul_nonsing_inv_cancel_right _ _ (Zdy hs)]
theorem ZdA (s d : ℕ) (a : ℤ) :
    (newton s d).eval (qInt s a) = Zcb s a d := by
  change Polynomial.evalRingHom (qInt s a) (newton s d) = _
  simp [newton, Zcb, ← Zau, add_comm]
theorem ZdB (s d : ℕ) (a : ℤ) :
    (∑ i ∈ Finset.range (d + 1), (newton s d).coeff i * qInt s (a * i)) = Zcb s a d := by
  simp_rw [← Zax]
  rw [← ZdA, Polynomial.eval_eq_sum_range' (lt_succ_of_le (Zck s d))]
def point (s α j : ℕ) : Zas := qInt s (-(j : ℤ)) + qInt s (α + j : ℕ)
theorem ZdC (s α j : ℕ) :
    point s α j - point s α 0 =
      qInt s (-(j : ℤ)) * (1 - qInt s j) * (1 - qInt s (α + j : ℕ)) := by
  have h₁ : qInt s (-(j : ℤ)) * qInt s j = 1 := by rw [← Zau, neg_add_cancel, Zat]
  have h₂ : qInt s (-(j : ℤ)) * qInt s (α + j : ℕ) = qInt s α := by
    rw [← Zau, Nat.cast_add]
    congr 1
    ring
  calc
    _ = (qInt s (-(j : ℤ)) - 1) * (1 - qInt s (α + j : ℕ)) := by
      rw [sub_mul, mul_sub, mul_one, h₂, one_mul]
      simp only [point, Nat.add_zero, cast_zero, neg_zero, Zat]
      ring
    _ = _ := by
      congr 1
      rw [mul_sub, mul_one, h₁]
theorem ZdD (s α a b : ℕ) :
    point s α b - point s α a =
      qInt s (-(b : ℤ)) * (1 - qInt s ((b : ℤ) - a)) * (1 - qInt s (α + a + b : ℕ)) := by
  have h₁ : qInt s (-(b : ℤ)) * qInt s ((b : ℤ) - a) = qInt s (-(a : ℤ)) := by
    rw [← Zau]; congr 1; ring
  have h₂ : qInt s (-(b : ℤ)) * qInt s (α + a + b : ℕ) = qInt s (α + a : ℕ) := by
    rw [← Zau]; congr 1; push_cast; ring
  have h₃ : qInt s (-(a : ℤ)) * qInt s (α + a + b : ℕ) = qInt s (α + b : ℕ) := by
    rw [← Zau]; congr 1; push_cast; ring
  calc
    _ = (qInt s (-(b : ℤ)) - qInt s (-(a : ℤ))) * (1 - qInt s (α + a + b : ℕ)) := by
      rw [sub_mul, mul_sub, mul_sub, mul_one, mul_one, h₂, h₃]
      simp only [point]
      ring
    _ = _ := by
      congr 1
      rw [mul_sub, mul_one, h₁]
theorem ZdE (s α a : ℕ) : point s (α + 2) a = qInt s 1 * point s α (a + 1) := by
  simp only [point, mul_add, ← Zau]
  push_cast
  ring_nf
def ZdF (s α j r : ℕ) : Zas :=
  ∑ u ∈ Finset.range (r + 1), qInt s ((α : ℤ) * u + (2 * (u : ℤ) - r) * j)
theorem ZdG {s α j r : ℕ} (hs : 0 < s) (hα : 0 < α) :
    ZdF s α j r =
      (qInt s (-(r : ℤ) * j) - qInt s ((r + 1 : ℤ) * α + (r + 2 : ℤ) * j)) /
        (1 - qInt s (α + 2 * j : ℕ)) := by
  have hx := Zaz hs (e := (α + 2 * j : ℕ)) (by exact_mod_cast
    (show 0 < α + 2 * j by omega))
  apply (eq_div_iff hx).mpr
  have hsums : ZdF s α j r =
      qInt s (-(r : ℤ) * j) * ∑ l ∈ Finset.range (r + 1), (qInt s (α + 2 * j : ℕ)) ^ l := by
    rw [ZdF, mul_sum]
    apply sum_congr rfl
    intro l _
    rw [Zax, ← Zau]
    congr 1
    push_cast
    ring
  have geom (x : Zas) (n : ℕ) : (∑ l ∈ Finset.range n, x ^ l) * (1 - x) = 1 - x ^ n := by
    rw [show 1 - x = -(x - 1) by ring, mul_neg, geom_sum_mul]
    ring
  rw [hsums, mul_assoc, geom]
  rw [mul_sub, mul_one, Zax, ← Zau]
  congr 2
  push_cast
  ring
theorem ZdH (s α j r : ℕ) :
    ZdF s (α + 2) j r = qInt s r * ZdF s α (j + 1) r := by
  unfold ZdF
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← Zau]
  congr 1
  push_cast
  ring
theorem ZdI (s α j r : ℕ) :
    point s α j * ZdF s α j r = ZdF s α j (r + 1) +
      (if r = 0 then 0 else qInt s α * ZdF s α j (r - 1)) := by
  cases r with
  | zero => simp [point, ZdF, Zat, sum_range_succ]
  | succ r =>
    rw [if_neg (Nat.succ_ne_zero _), Nat.succ_sub_one, point, add_mul]
    unfold ZdF
    rw [sum_range_succ (n := r + 1 + 1), mul_sum, mul_sum, mul_sum]
    have left : (∑ i ∈ Finset.range (r + 1 + 1),
        qInt s (-(j : ℤ)) * qInt s ((α : ℤ) * i + (2 * (i : ℤ) - (r + 1 : ℕ)) * j)) =
        ∑ i ∈ Finset.range (r + 1 + 1), qInt s ((α : ℤ) * i + (2 * (i : ℤ) - (r + 1 + 1 : ℕ)) * j) := by
      apply sum_congr rfl
      intro i _
      rw [← Zau]
      congr 1
      push_cast
      ring
    have right (i : ℕ) :
        qInt s (α + j : ℕ) * qInt s ((α : ℤ) * i + (2 * (i : ℤ) - (r + 1 : ℕ)) * j) =
          qInt s α * qInt s ((α : ℤ) * i + (2 * (i : ℤ) - r) * j) := by
      rw [← Zau, ← Zau]
      congr 1
      push_cast
      ring
    rw [left, sum_range_succ (n := r + 1)]
    simp_rw [right]
    have last : qInt s α * qInt s ((α : ℤ) * (r + 1 : ℕ) + (2 * (r + 1 : ℕ) - (r : ℤ)) * j) =
        qInt s ((α : ℤ) * (r + 1 + 1 : ℕ) + (2 * (r + 1 + 1 : ℕ) - (r + 1 + 1 : ℕ)) * j) := by
      rw [← Zau]
      congr 1
      push_cast
      ring
    rw [sum_range_succ (fun i => qInt s α *
      qInt s ((α : ℤ) * i + (2 * (i : ℤ) - r) * j)) (r + 1), last]
    ring
theorem ZdJ {H d s α j : ℕ} (hs : 0 < s) (hα : 0 < α) :
    (∑ i ∈ Finset.range (d + 1), (newton s d).coeff i * ZdF s α j (H + i)) =
      (qInt s (-(H : ℤ) * j) * Zcb s (-(j : ℤ)) d -
        qInt s ((H + 1 : ℤ) * α + (H + 2 : ℤ) * j) * Zcb s (α + j : ℕ) d) /
        (1 - qInt s (α + 2 * j : ℕ)) := by
  have ex₁ (i : ℕ) : -(↑(H + i) : ℤ) * j = -(H : ℤ) * j + (-(j : ℤ)) * i := by
    push_cast
    ring
  have ex₂ (i : ℕ) : ((↑(H + i) : ℤ) + 1) * α + ((↑(H + i) : ℤ) + 2) * j =
      ((H + 1 : ℤ) * α + (H + 2 : ℤ) * j) + (↑(α + j) : ℤ) * i := by
    push_cast
    ring
  have fac₁ (i : ℕ) := Zau s (-(H : ℤ) * j) (-(j : ℤ) * i)
  have fac₂ (i : ℕ) := Zau s ((H + 1 : ℤ) * α + (H + 2 : ℤ) * j) ((↑(α + j) : ℤ) * i)
  simp_rw [ZdG hs hα, ← mul_div_assoc, mul_sub, ex₁, ex₂, fac₁, fac₂]
  rw [← Finset.sum_div, sum_sub_distrib]
  have fact (a b : ℤ) :
      (∑ i ∈ Finset.range (d + 1), (newton s d).coeff i * (qInt s a * qInt s (b * i))) =
        qInt s a * Zcb s b d := by
    rw [← ZdB, mul_sum]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [fact, fact]
theorem ZdK {s α j r : ℕ} :
    (((s : ℤ) * (-(r : ℤ) * j) : ℤ) : WithTop ℤ) ≤ (ZdF s α j r).orderTop := by
  apply ZaC
  intro u _
  rw [Zav, coe_le_coe]
  apply mul_le_mul_of_nonneg_left _ (natCast_nonneg s)
  have h : (0 : ℤ) ≤ ((α : ℤ) + 2 * j) * u := by positivity
  linarith
def ZdL (H d α a l : ℕ) : ℤ :=
  (α : ℤ) * (H + 1) * l + (H + 1 : ℤ) * (d * l ^ 2 + 2 * a * l) +
    (a + d * l).choose 2 - a.choose 2
def ZdM (H d s α a l : ℕ) : Zas :=
  let j := a + d * l
  (-1 : Zas) ^ (d * l) * qInt s (ZdL H d α a l) *
    ((1 - qInt s (α + 2 * j : ℕ)) / (1 - qInt s (α + 2 * a : ℕ))) *
    (Zcb s (α + a : ℕ) (d * l) / Zcb s (a + 1 : ℕ) (d * l))
theorem ZdN (a b : ℕ) : (a + b).choose 2 = a.choose 2 + a * b + b.choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.add_succ, Nat.choose_succ_succ (a + b) 1, Nat.choose_succ_succ b 1,
      choose_one_right, choose_one_right, mul_succ, ih]
    simp only [show Nat.succ 1 = 2 by rfl]
    omega
theorem ZdO (d : ℕ) : 2 * (d.choose 2 : ℤ) = (d : ℤ) * (d - 1) := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [Nat.choose_succ_succ d 1, choose_one_right]
    push_cast
    nlinarith
theorem ZdP (H d α a l : ℕ) :
    ZdL H d α a (l + 1) = ZdL H d α a l +
      ((H + 1 : ℤ) * (α + d) + (2 * H + 2 + d : ℤ) * (a + d * l) + d.choose 2) := by
  unfold ZdL
  rw [show a + d * (l + 1) = a + d * l + d by ring, ZdN]
  push_cast
  ring
theorem ZdQ {H d s α a l : ℕ} (hs : 0 < s) (hα : 0 < α) :
    let j := a + d * l
    ZdM H d s α a (l + 1) =
      ZdM H d s α a l *
        ((-1 : Zas) ^ d * qInt s
          ((H + 1 : ℤ) * (α + d) + (2 * H + 2 + d : ℤ) * j + d.choose 2)) *
        ((1 - qInt s (α + 2 * (j + d) : ℕ)) / (1 - qInt s (α + 2 * j : ℕ))) *
        (Zcb s (α + j : ℕ) d / Zcb s (j + 1 : ℕ) d) := by
  dsimp only
  rw [ZdM, ZdP, Zau, mul_succ, pow_add, Zce,
    Zce, ZdM]
  have ex₁ : ((↑(α + a) : ℤ) + (↑(d * l) : ℤ)) = (↑(α + (a + d * l)) : ℤ) := by
    push_cast
    ring
  have ex₂ : ((↑(a + 1) : ℤ) + (↑(d * l) : ℤ)) = (↑(a + d * l + 1) : ℤ) := by
    push_cast
    ring
  rw [ex₁, ex₂]
  have h₁ : 1 - qInt s (α + 2 * a : ℕ) ≠ 0 := Zaz hs (by omega)
  have h₂ : 1 - qInt s (α + 2 * (a + d * l) : ℕ) ≠ 0 := Zaz hs (by omega)
  have h₃ := Zch hs (a := (a + 1 : ℕ)) (by omega) (d * l)
  have h₄ := Zch hs (a := (a + d * l + 1 : ℕ)) (by omega) d
  simp only [Nat.cast_add, Nat.cast_mul] at h₁ h₂ h₃ h₄ ⊢
  field_simp [h₁, h₂, h₃, h₄]
  ring
theorem ZdR (H d α a l : ℕ) :
    ZdL H d (α + 2) a l + (d * l : ℕ) = ZdL H d α (a + 1) l := by
  unfold ZdL
  rw [show a + 1 + d * l = a + d * l + 1 by ring, Nat.choose_succ_succ' (a + d * l) 1,
    Nat.choose_succ_succ' a 1, choose_one_right, choose_one_right]
  push_cast
  ring
theorem ZdS {H d s α a l : ℕ} (hs : 0 < s) :
    ZdM H d s (α + 2) a l * (point s α (a + 1) - point s α 0) =
      ZdM H d s α (a + 1) l * (point s α (a + d * l + 1) - point s α 0) := by
  let L := d * l
  let j := a + L
  have eqExp : ZdL H d (α + 2) a l - (a + 1 : ℕ) =
      ZdL H d α (a + 1) l - (j + 1 : ℕ) := by
    have h := ZdR H d α a l
    dsimp [j, L]
    push_cast at h ⊢
    omega
  have ha : Zcb s (a + 1 : ℕ) L ≠ 0 := Zch hs (by omega) L
  have hb : Zcb s (a + 2 : ℕ) L ≠ 0 := Zch hs (by omega) L
  have hden : (1 - qInt s (a + 1 : ℕ)) / Zcb s (a + 1 : ℕ) L =
      (1 - qInt s (j + 1 : ℕ)) / Zcb s (a + 2 : ℕ) L := by
    have h := Zcf s (a + 1 : ℕ) L
    rw [show (↑(a + 1) : ℤ) + 1 = ↑(a + 2) by omega,
      show (↑(a + 1) : ℤ) + L = ↑(j + 1) by dsimp [j]; omega] at h
    field_simp [ha, hb]
    simpa only [mul_comm] using h
  have hnum : Zcb s (α + a + 2 : ℕ) L * (1 - qInt s (α + (a + 1) : ℕ)) =
      Zcb s (α + (a + 1) : ℕ) L * (1 - qInt s (α + (j + 1) : ℕ)) := by
    have h := Zcf s (α + (a + 1) : ℕ) L
    dsimp [j]
    push_cast at h ⊢
    ring_nf at h ⊢
    exact h
  have hscale := congrArg (qInt s) eqExp
  simp only [sub_eq_add_neg, Zau s (ZdL H d (α + 2) a l),
    Zau s (ZdL H d α (a + 1) l)] at hscale
  let common := ((-1 : Zas) ^ L) *
    (qInt s (ZdL H d (α + 2) a l) * qInt s (-(a + 1 : ℕ) : ℤ)) *
      ((1 - qInt s (α + 2 * (j + 1) : ℕ)) / (1 - qInt s (α + 2 * (a + 1) : ℕ)))
  calc
    _ = common * (Zcb s (α + a + 2 : ℕ) L * (1 - qInt s (α + (a + 1) : ℕ))) *
        ((1 - qInt s (a + 1 : ℕ)) / Zcb s (a + 1 : ℕ) L) := by
      rw [ZdM, ZdC]
      dsimp [common, j, L]
      push_cast
      ring
    _ = common * (Zcb s (α + (a + 1) : ℕ) L * (1 - qInt s (α + (j + 1) : ℕ))) *
        ((1 - qInt s (j + 1 : ℕ)) / Zcb s (a + 2 : ℕ) L) := by rw [hnum, hden]
    _ = _ := by
      rw [ZdM, ZdC]
      dsimp only [common]
      rw [hscale]
      dsimp [j, L]
      push_cast
      ring
theorem ZdT (H d α a l m : ℕ) :
    ZdL H d α a l + ZdL H d α (a + d * l) m = ZdL H d α a (l + m) := by
  unfold ZdL
  rw [show a + d * (l + m) = a + d * l + d * m by ring]
  push_cast
  ring
theorem ZdU {H d s α a l m : ℕ} (hs : 0 < s) (hα : 0 < α) :
    ZdM H d s α a l * ZdM H d s α (a + d * l) m = ZdM H d s α a (l + m) := by
  dsimp only [ZdM]
  rw [← ZdT, Zau s (ZdL H d α a l)]
  simp only [Nat.mul_add d l m, pow_add]
  rw [Zce, Zce, show a + (d * l + d * m) = a + d * l + d * m by ring]
  have h₁ : 1 - qInt s (α + 2 * a : ℕ) ≠ 0 := Zaz hs (by omega)
  have h₂ : 1 - qInt s (α + 2 * (a + d * l) : ℕ) ≠ 0 := Zaz hs (by omega)
  have h₃ := Zch hs (a := (a + 1 : ℕ)) (by omega) (d * l)
  have h₄ := Zch hs (a := (a + d * l + 1 : ℕ)) (by omega) (d * m)
  have hx : (↑(α + a) : ℤ) + ↑(d * l) = ↑(α + (a + d * l)) := by push_cast; ring
  have hy : (↑(a + 1) : ℤ) + ↑(d * l) = ↑(a + d * l + 1) := by push_cast; ring
  rw [hx, hy]
  field_simp [h₁, h₂, h₃, h₄]
theorem ZdV {H d s α a l : ℕ} (hs : 0 < s) (hα : 0 < α) :
    ZdM H d s α a l ≠ 0 := by
  unfold ZdM
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Zaw _ _)) ?_) ?_
  · exact div_ne_zero (Zaz hs (by omega)) (Zaz hs (by omega))
  · exact div_ne_zero (Zch hs (by omega) _) (Zch hs (by omega) _)
theorem ZdW {H d s α a l : ℕ} (hs : 0 < s) (hα : 0 < α) :
    (ZdM H d s α a l).orderTop = (((s : ℤ) * ZdL H d α a l : ℤ) : WithTop ℤ) := by
  have hi (j : ℕ) : (1 - qInt s (α + 2 * j : ℕ)).orderTop = 0 :=
    Zay hs (by exact_mod_cast (show 0 < α + 2 * j by omega))
  have hn : (Zcb s (α + a : ℕ) (d * l)).orderTop = 0 :=
    Zcg hs (by exact_mod_cast (show 0 < α + a by omega)) _
  have hd : (Zcb s (a + 1 : ℕ) (d * l)).orderTop = 0 :=
    Zcg hs (by exact_mod_cast Nat.succ_pos a) _
  unfold ZdM
  simp only [div_eq_mul_inv, orderTop_mul, Zav, hi, hn, ZaA (hi a),
    ZaA hd, ZaB (by rw [orderTop_neg, orderTop_one])]
  simp
def ZdX (H d s α a r l : ℕ) : Zas :=
  ZdM H d s α a l * ZdF s α (a + d * l) r
def ZdY (d a r : ℕ) : ℤ := (d : ℤ) * ((r : ℤ) + 1)^2 + r * a
theorem ZdZ (H d α a l : ℕ) :
    (d : ℤ) * (l : ℤ)^2 ≤ ZdL H d α a l := by
  have hc : a.choose 2 ≤ (a + d * l).choose 2 := Nat.choose_le_choose 2 (Nat.le_add_right _ _)
  have hc' : (a.choose 2 : ℤ) ≤ (a + d * l).choose 2 := by exact_mod_cast hc
  have hd : (0 : ℤ) ≤ (d : ℤ) * (l : ℤ)^2 := by positivity
  have h₁ : (d : ℤ) * (l : ℤ)^2 ≤ (H + 1 : ℤ) * ((d : ℤ) * (l : ℤ)^2) :=
    le_mul_of_one_le_left hd (by omega)
  have h₂ : (0 : ℤ) ≤ (H + 1 : ℤ) * (2 * (a : ℤ) * l) := by positivity
  have h₃ : (0 : ℤ) ≤ (α : ℤ) * (H + 1) * l := by positivity
  unfold ZdL
  linarith
theorem Zea {H d α a r : ℕ} (hd : 0 < d) (l : ℕ) :
    (l : ℤ) - ZdY d a r ≤ ZdL H d α a l - (r : ℤ) * (a + d * l : ℕ) := by
  have h₁ : (l : ℤ) ≤ (l : ℤ)^2 - (r : ℤ) * l + ((r : ℤ) + 1)^2 := by
    have hh : (0 : ℤ) ≤ (l : ℤ) * ((r : ℤ) + 1) := by positivity
    nlinarith [sq_nonneg ((l : ℤ) - ((r : ℤ) + 1))]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (natCast_nonneg d)
  have h₃ : (l : ℤ) ≤ (d : ℤ) * l :=
    le_mul_of_one_le_left (natCast_nonneg l) (by omega)
  have h₄ := ZdZ H d α a l
  unfold ZdY
  push_cast
  linarith
theorem Zeb {H d s α a r : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) (l : ℕ) :
    ((((s : ℤ) * ((l : ℤ) - ZdY d a r)) : ℤ) : WithTop ℤ) ≤
      (ZdX H d s α a r l).orderTop := by
  rw [ZdX, orderTop_mul, ZdW hs hα]
  refine le_trans ?_ (add_le_add_right ZdK _)
  rw [← coe_add, coe_le_coe, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by simpa [neg_mul, sub_eq_add_neg] using
    (Zea (H := H) (α := α) (a := a) (r := r) hd l)) (natCast_nonneg s)
theorem Zec {H d s α a r : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) :
    Set.IsPWO (⋃ l : ℕ, (ZdX H d s α a r l).support) ∧
      ∀ e, {l : ℕ | (ZdX H d s α a r l).coeff e ≠ 0}.Finite := by
  let C := ZdY d a r
  have low {e : ℤ} {l : ℕ} (he : (ZdX H d s α a r l).coeff e ≠ 0) :
      (s : ℤ) * ((l : ℤ) - C) ≤ e := by
    exact_mod_cast (le_trans (Zeb hd hs hα l)
      (orderTop_le_of_coeff_ne_zero he))
  refine ⟨BddBelow.isWF ⟨-(s : ℤ) * C, ?_⟩ |>.isPWO, ?_⟩
  · intro e he
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp he
    have h₁ := low (show (ZdX H d s α a r l).coeff e ≠ 0 from hl)
    have h₂ : (0 : ℤ) ≤ (s : ℤ) * l := by positivity
    change -(s : ℤ) * C ≤ e
    linarith
  · intro e
    refine (Set.finite_Iic (e + (s : ℤ) * C).toNat).subset ?_
    intro l hl
    have h₁ := low hl
    have h₂ : (l : ℤ) ≤ (s : ℤ) * l :=
      le_mul_of_one_le_left (natCast_nonneg l) (by omega)
    have h₃ : (l : ℤ) ≤ e + (s : ℤ) * C := by linarith
    change l ≤ (e + (s : ℤ) * C).toNat
    omega
def Zed (H d s α a r : ℕ) (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) :
    SummableFamily ℤ ℚ ℕ :=
  SummableFamily.mk (ZdX H d s α a r)
    (Zec hd hs hα).1 (Zec hd hs hα).2
def moment (H d s α a r : ℕ) (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) : Zas :=
  (Zed H d s α a r hd hs hα).hsum
def Zee (H d s α : ℕ) (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) :
    Matrix (Fin d) (Fin (H + d)) Zas :=
  fun a r => moment H d s α a.val r.val hd hs hα
def Zef (H d s α j : ℕ) : Zas :=
  qInt s (-(H + d : ℤ) * j) * Zcb s ((j : ℤ) + 1 - d) d /
    (1 - qInt s (α + 2 * j : ℕ))
def Zeg (H d s α a l : ℕ) : Zas :=
  ZdM H d s α a l * Zef H d s α (a + d * l)
theorem Zeh {H d s α a : ℕ} (ha : a < d) : Zef H d s α a = 0 := by
  have h : Zcb s ((a : ℤ) + 1 - d) d = 0 := by
    apply prod_eq_zero (i := d - 1 - a) (Finset.mem_range.mpr (by omega))
    rw [show (a : ℤ) + 1 - d + (↑(d - 1 - a) : ℤ) = 0 by omega, Zat, sub_self]
  simp [Zef, h]
theorem Zei (H d s α j : ℕ) :
    Zef H d s α j =
      ((-1 : Zas) ^ d * qInt s (-(d.choose 2 : ℤ)) *
        (qInt s (-(H : ℤ) * j) * Zcb s (-(j : ℤ)) d)) / (1 - qInt s (α + 2 * j : ℕ)) := by
  rw [Zef, Zcj s _ d]
  rw [show 1 - ((j : ℤ) + 1 - d) - d = -(j : ℤ) by ring]
  have hexp : -(d.choose 2 : ℤ) + -(H : ℤ) * j =
      -(H + d : ℤ) * j + ((d : ℤ) * ((j : ℤ) + 1 - d) + d.choose 2) := by
    nlinarith [ZdO d]
  rw [div_eq_mul_inv, div_eq_mul_inv]
  calc
    _ = (-1 : Zas) ^ d *
        (qInt s (-(H + d : ℤ) * j) * qInt s ((d : ℤ) * ((j : ℤ) + 1 - d) + d.choose 2)) *
          Zcb s (-(j : ℤ)) d * (1 - qInt s (α + 2 * j : ℕ))⁻¹ := by ring
    _ = _ := by rw [← Zau, ← hexp, Zau]; ring
theorem Zej {H d s α a l : ℕ} (hs : 0 < s) (hα : 0 < α) :
    let j := a + d * l
    Zeg H d s α a (l + 1) =
      ZdM H d s α a l *
        (((-1 : Zas) ^ d * qInt s (-(d.choose 2 : ℤ)) *
          (qInt s ((H + 1 : ℤ) * α + (H + 2 : ℤ) * j) * Zcb s (α + j : ℕ) d)) /
            (1 - qInt s (α + 2 * j : ℕ))) := by
  dsimp only
  let j := a + d * l
  have hj : a + d * (l + 1) = j + d := by dsimp [j]; ring
  rw [Zeg, hj, ZdQ hs hα]
  change _ = ZdM H d s α a l *
    (((-1 : Zas) ^ d * qInt s (-(d.choose 2 : ℤ)) *
      (qInt s ((H + 1 : ℤ) * α + (H + 2 : ℤ) * j) * Zcb s (α + j : ℕ) d)) /
        (1 - qInt s (α + 2 * j : ℕ)))
  rw [Zef, show (↑(j + d) : ℤ) + 1 - d = (↑(j + 1) : ℤ) by omega]
  have hexp : -(d.choose 2 : ℤ) + ((H + 1 : ℤ) * α + (H + 2 : ℤ) * j) =
      ((H + 1 : ℤ) * (α + d) + (2 * H + 2 + d : ℤ) * j + d.choose 2) +
        (-(H + d : ℤ) * (↑(j + d) : ℤ)) := by
    push_cast
    nlinarith [ZdO d]
  have h₁ : 1 - qInt s (α + 2 * j : ℕ) ≠ 0 := Zaz hs (by omega)
  have h₂ : 1 - qInt s (α + 2 * (j + d) : ℕ) ≠ 0 := Zaz hs (by omega)
  have h₃ := Zch hs (a := (j + 1 : ℕ)) (by omega) d
  have hmon : qInt s (-(d.choose 2 : ℤ)) * qInt s ((H + 1 : ℤ) * α + (H + 2 : ℤ) * j) =
      qInt s ((H + 1 : ℤ) * (α + d) + (2 * H + 2 + d : ℤ) * j + d.choose 2) *
        qInt s (-(H + d : ℤ) * (↑(j + d) : ℤ)) := by
    simp only [← Zau, hexp]
  calc
    _ = (ZdM H d s α a l * ((-1 : Zas) ^ d) *
        (qInt s ((H + 1 : ℤ) * (α + d) + (2 * H + 2 + d : ℤ) * j + d.choose 2) *
          qInt s (-(H + d : ℤ) * (↑(j + d) : ℤ)))) * Zcb s (α + j : ℕ) d /
          (1 - qInt s (α + 2 * j : ℕ)) := by
      simp only [j] at h₁ h₂ h₃ ⊢
      field_simp [h₁, h₂, h₃]
    _ = _ := by rw [← hmon]; ring
theorem Zek {H d s α a : ℕ} (hs : 0 < s) (hα : 0 < α) (l : ℕ) :
    ((-1 : Zas) ^ d * qInt s (-(d.choose 2 : ℤ))) *
        (∑ i ∈ Finset.range (d + 1), (newton s d).coeff i * ZdX H d s α a (H + i) l) =
      Zeg H d s α a l - Zeg H d s α a (l + 1) := by
  have hf : (∑ i ∈ Finset.range (d + 1), (newton s d).coeff i * ZdX H d s α a (H + i) l) =
      ZdM H d s α a l *
        ∑ i ∈ Finset.range (d + 1), (newton s d).coeff i * ZdF s α (a + d * l) (H + i) := by
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ => by unfold ZdX; ring)
  rw [hf, ZdJ hs hα, Zej hs hα, Zeg,
    Zei]
  simp only [div_eq_mul_inv]
  ring
theorem Zel {H d s α a : ℕ} (ha : a < d) (hs : 0 < s) (hα : 0 < α)
    (l : ℕ) : (((s : ℤ) * ((l : ℤ) - ZdY d a (H + d)) : ℤ) : WithTop ℤ) ≤
      (Zeg H d s α a l).orderTop := by
  by_cases hl : l = 0
  · subst l
    simp [Zeg, Zeh ha]
  have hx : (0 : ℤ) < (↑(a + d * l) : ℤ) + 1 - d := by
    have hm : d ≤ d * l := Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero hl)
    omega
  have hy : (0 : ℤ) < (↑(α + 2 * (a + d * l)) : ℤ) := by omega
  rw [Zeg, Zef, div_eq_mul_inv, orderTop_mul,
    orderTop_mul, orderTop_mul, ZdW hs hα, Zav,
    Zcg hs hx, ZaA (Zay hs hy), add_zero, add_zero,
    ← coe_add, coe_le_coe, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (natCast_nonneg s)
  have h := Zea (H := H) (α := α) (a := a) (r := H + d) (Nat.zero_lt_of_lt ha) l
  simpa only [Nat.cast_add, sub_eq_add_neg, neg_mul] using h
theorem Zem {H d s α : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) (a : Fin d) :
    (∑ i ∈ Finset.range (d + 1), (newton s d).coeff i *
      moment H d s α a.val (H + i) hd hs hα) = 0 := by
  let c := ((-1 : Zas) ^ d) * qInt s (-(d.choose 2 : ℤ))
  let f : SummableFamily ℤ ℚ ℕ :=
    ∑ i ∈ Finset.range (d + 1),
      (c * (newton s d).coeff i) • Zed H d s α a.val (H + i) hd hs hα
  have hsum : f.hsum = c * ∑ i ∈ Finset.range (d + 1), (newton s d).coeff i *
      moment H d s α a.val (H + i) hd hs hα := by
    let linearSum : SummableFamily ℤ ℚ ℕ →ₗ[Zas] Zas := SummableFamily.lsum
    change linearSum f = _
    dsimp only [f]
    rw [map_sum, mul_sum]
    apply sum_congr rfl
    intro i _
    change ((c * (newton s d).coeff i) • Zed H d s α a.val (H + i) hd hs hα).hsum = _
    rw [SummableFamily.hsum_smul, mul_assoc]
    rfl
  have hterm (l : ℕ) : f l = Zeg H d s α a.val l - Zeg H d s α a.val (l + 1) := by
    let evaluate : SummableFamily ℤ ℚ ℕ →+ Zas :=
      { toFun := fun v => v l, map_zero' := rfl, map_add' := fun _ _ => rfl }
    change evaluate f = _
    dsimp only [f]
    rw [map_sum, ← Zek hs hα l, mul_sum]
    apply sum_congr rfl
    intro i _
    change (((c * (newton s d).coeff i) • Zed H d s α a.val (H + i) hd hs hα) l) = _
    rw [SummableFamily.smul_apply, of_symm_smul_of_eq_mul]
    change (c * (newton s d).coeff i) * ZdX H d s α a.val (H + i) l = _
    rw [mul_assoc]
  have hzero : f.hsum = 0 := by
    ext e
    let C := ZdY d a.val (H + d)
    let N : ℕ := (e + (s : ℤ) * C).toNat + 1
    have vanish (l : ℕ) (hl : N ≤ l) : (Zeg H d s α a.val l).coeff e = 0 := by
      apply coeff_eq_zero_of_lt_orderTop
      refine lt_of_lt_of_le ?_ (Zel a.isLt hs hα l)
      rw [coe_lt_coe]
      have h₁ : (l : ℤ) ≤ (s : ℤ) * l := le_mul_of_one_le_left (natCast_nonneg l) (by omega)
      have h₂ : e + (s : ℤ) * C < l := by dsimp [N] at hl; omega
      change e < (s : ℤ) * ((l : ℤ) - C)
      linarith
    have hfin : {l | (f l).coeff e ≠ 0} ⊆ (Finset.range N : Set ℕ) := by
      intro l hl
      by_contra h
      have hN : N ≤ l := by simpa using h
      apply hl
      rw [hterm, HahnSeries.coeff_sub, vanish l hN, vanish (l + 1) (by omega), sub_self]
    rw [SummableFamily.coeff_hsum_eq_sum_of_subset hfin, HahnSeries.coeff_zero]
    simp only [hterm, HahnSeries.coeff_sub]
    have htel (g : ℕ → ℚ) (m : ℕ) : (∑ l ∈ Finset.range m, (g l - g (l + 1))) = g 0 - g m := by
      induction m with
      | zero => simp
      | succ m ih => rw [sum_range_succ, ih]; ring
    rw [htel (fun l => (Zeg H d s α a.val l).coeff e) N, vanish N le_rfl]
    simp [Zeg, Zeh a.isLt]
  have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (Zaw _ _)
  exact (mul_eq_zero.mp (hsum.symm.trans hzero)).resolve_left hc
theorem Zen {H d s α a r l : ℕ} (hs : 0 < s) :
    (point s α (a + 1) - point s α 0) * ZdX H d s (α + 2) a r l =
      qInt s r * (point s α (a + d * l + 1) - point s α 0) * ZdX H d s α (a + 1) r l := by
  unfold ZdX
  rw [ZdH, show a + 1 + d * l = a + d * l + 1 by ring]
  linear_combination (qInt s r * ZdF s α (a + d * l + 1) r) *
    (ZdS (H := H) (d := d) (α := α) (a := a) (l := l) hs)
def Zeo {d : ℕ} (hd : 0 < d) (a : Fin d) : Fin d :=
  if h : a.val + 1 < d then ⟨a.val + 1, h⟩ else ⟨0, hd⟩
def Zep (H d s α : ℕ) (a : Fin d) : Zas :=
  (point s α (a.val + 1) - point s α 0) *
    if a.val + 1 < d then 1 else ZdM H d s α 0 1
theorem Zeq {H d s α : ℕ} (hs : 0 < s) (hα : 0 < α) (a : Fin d) :
    Zep H d s α a ≠ 0 := by
  rw [Zep, ZdC]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (Zaw _ _) ?_) ?_) ?_
  · exact Zaz hs (by omega)
  · exact Zaz hs (by omega)
  · split_ifs
    · exact one_ne_zero
    · exact ZdV hs hα
def Zer (H d s α a r : ℕ) (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) :
    SummableFamily ℤ ℚ ℕ :=
  qInt s r • (Zed H d s α a (r + 1) hd hs hα +
    (if r = 0 then 0 else qInt s α • Zed H d s α a (r - 1) hd hs hα) -
    (1 + qInt s α) • Zed H d s α a r hd hs hα)
theorem Zes {H d s α a r : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α)
    (l : ℕ) : Zer H d s α a r hd hs hα l =
      qInt s r * (point s α (a + d * l) - point s α 0) * ZdX H d s α a r l := by
  have hpoint : point s α 0 = 1 + qInt s α := by simp [point, Zat]
  unfold Zer
  rw [hpoint]
  have hv (r : ℕ) : Zed H d s α a r hd hs hα l = ZdX H d s α a r l := rfl
  have eval (x : Zas) (f : SummableFamily ℤ ℚ ℕ) : (x • f) l = x * f l :=
    of_symm_smul_of_eq_mul
  have sub (f g : SummableFamily ℤ ℚ ℕ) : (f - g) l = f l - g l := rfl
  simp only [eval, sub, SummableFamily.add_apply, hv]
  have hrec := ZdI s α (a + d * l) r
  by_cases h : r = 0
  · simp only [if_pos h, SummableFamily.zero_apply, add_zero] at hrec ⊢
    simp only [ZdX]
    linear_combination -(qInt s r * ZdM H d s α a l) * hrec
  · simp only [if_neg h, eval, hv] at hrec ⊢
    simp only [ZdX]
    linear_combination -(qInt s r * ZdM H d s α a l) * hrec
theorem Zet {f g : SummableFamily ℤ ℚ ℕ}
    (h : ∀ l : ℕ, f l = g (l + 1)) : g.hsum = g 0 + f.hsum := by
  ext e
  obtain ⟨M, hM⟩ := (g.finite_co_support e).bddAbove
  have hg : {l | (g l).coeff e ≠ 0} ⊆ (Finset.range (M + 1) : Set ℕ) := by
    intro l hl
    exact Finset.mem_range.mpr (lt_succ_of_le (hM hl))
  have hf : {l | (f l).coeff e ≠ 0} ⊆ (Finset.range M : Set ℕ) := by
    intro l hl
    change (f l).coeff e ≠ 0 at hl
    rw [h] at hl
    exact Finset.mem_range.mpr (hM hl)
  rw [HahnSeries.coeff_add, SummableFamily.coeff_hsum_eq_sum_of_subset hg,
    SummableFamily.coeff_hsum_eq_sum_of_subset hf, Finset.sum_range_succ', add_comm]
  congr 1
  exact sum_congr rfl (fun l _ => by rw [h])
theorem Zeu {f g : SummableFamily ℤ ℚ ℕ}
    (hz : g 0 = 0) (h : ∀ l : ℕ, f l = g (l + 1)) : f.hsum = g.hsum := by
  rw [Zet h, hz, zero_add]
theorem Zev {H d s α r : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) (a : Fin d) :
    Zep H d s α a * moment H d s (α + 2) a.val r hd hs (by omega) =
      (Zer H d s α (Zeo hd a).val r hd hs hα).hsum := by
  let f := Zep H d s α a • Zed H d s (α + 2) a.val r hd hs (by omega)
  have hf (l : ℕ) : f l = Zep H d s α a * ZdX H d s (α + 2) a.val r l := rfl
  change _ = _
  rw [moment, ← SummableFamily.hsum_smul]
  change f.hsum = _
  by_cases h : a.val + 1 < d
  · congr 1
    apply SummableFamily.ext
    intro l
    rw [hf, Zep, if_pos h, mul_one, Zen hs, Zes]
    simp only [Zeo, dif_pos h]
    rw [show a.val + 1 + d * l = a.val + d * l + 1 by omega]
  · have ha : a.val + 1 = d := by have := a.isLt; omega
    apply Zeu
    · rw [Zes]
      simp [Zeo, h]
    · intro l
      rw [hf, Zep, if_neg h, mul_right_comm, Zen hs, Zes]
      have hb := ZdU (H := H) (d := d) (a := 0) (l := 1) (m := l) hs hα
      have hj : a.val + d * l + 1 = 0 + d * (l + 1) := by
        rw [show a.val + d * l + 1 = a.val + 1 + d * l by omega, ha]
        ring
      have hh : ((Zeo hd a).val : ℕ) = 0 := by simp [Zeo, h]
      rw [hh, hj, ha]
      simp only [ZdX, mul_one, zero_add] at hb ⊢
      rw [Nat.add_comm l 1, ← hb]
      ring
theorem Zew (H d s : ℕ) :
    (ZbU H d s).coeff (H + d) = (-1 : Zas) ^ d * qInt s (d.choose 2) := by
  rw [ZbU, Nat.add_comm H d, Polynomial.coeff_X_pow_mul, Zcm]
theorem Zex {H d s : ℕ} (y : Zas) {r : ℕ} (hr : r < H + d) :
    (ZbV H d s y r).degree < (H + d : ℕ) := by
  apply (degree_lt_iff_coeff_zero _ (H + d)).mpr
  intro i hi
  dsimp only [ZbV]
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  by_cases h : i = H + d
  · subst i
    have htop : (ZbU H d s).coeff (H + d) ≠ 0 := by
      rw [Zew]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Zaw _ _)
    rw [div_mul_cancel₀ _ htop, sub_self]
  · have h₁ : (ZbT s y r).coeff i = 0 := by
      have h₁ : r + 1 ≠ i := by omega
      have h₂ : r - 1 ≠ i := by omega
      have h₃ : r ≠ i := by omega
      rw [ZbT, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_add]
      split_ifs <;> simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm h₁),
        if_neg (Ne.symm h₂), if_neg (Ne.symm h₃), Polynomial.coeff_zero, mul_zero, add_zero, sub_zero]
    have h₂ : (ZbU H d s).coeff i = 0 := by
      have hi' : H ≤ i := by omega
      rw [ZbU, Polynomial.coeff_X_pow_mul', if_pos hi']
      exact Polynomial.coeff_eq_zero_of_natDegree_lt ((Zck s d).trans_lt (by omega))
    rw [h₁, h₂, mul_zero, sub_zero]
def Zey (u : ℕ → Zas) : Polynomial Zas →ₗ[Zas] Zas :=
  Polynomial.lsum fun i => LinearMap.mulRight Zas (u i)
theorem Zez (u : ℕ → Zas) {n : ℕ} (p : Polynomial Zas)
    (hp : p.degree < n) : Zey u p = ∑ i : Fin n, p.coeff i.val * u i.val :=
  (Polynomial.sum_fin _ (fun _ => zero_mul _) hp).symm
theorem ZeA (u : ℕ → Zas) (c : Zas) (n : ℕ) :
    Zey u (Polynomial.C c * Polynomial.X ^ n) = c * u n := by
  rw [Polynomial.C_mul_X_pow_eq_monomial]
  simp [Zey, Polynomial.lsum_apply, Polynomial.sum_monomial_index]
def ZeB (H d s α : ℕ) (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) (a : Fin d) :
    Polynomial Zas →ₗ[Zas] Zas :=
  Zey fun r => moment H d s α a.val r hd hs hα
theorem ZeC {H d s α : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) (a : Fin d)
    (r : ℕ) (c : Zas) :
    ZeB H d s α hd hs hα a (Polynomial.monomial r c) =
      c * moment H d s α a.val r hd hs hα := by
  simp [ZeB, Zey, Polynomial.lsum_apply, Polynomial.sum_monomial_index]
theorem ZeD {H d s α : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) (a : Fin d)
    (r : ℕ) (c : Zas) :
    ZeB H d s α hd hs hα a (Polynomial.C c * Polynomial.X ^ r) =
      c * moment H d s α a.val r hd hs hα := by
  rw [Polynomial.C_mul_X_pow_eq_monomial, ZeC]
theorem ZeE {H d s α : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) (a : Fin d)
    (c : Zas) (p : Polynomial Zas) :
    ZeB H d s α hd hs hα a (Polynomial.C c * p) =
      c * ZeB H d s α hd hs hα a p := by
  rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
theorem ZeF {H d s α : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) (a : Fin d) :
    ZeB H d s α hd hs hα a (ZbU H d s) = 0 := by
  have hx := Polynomial.as_sum_range_C_mul_X_pow' _ (lt_succ_of_le (Zck s d))
  rw [ZbU, hx, mul_sum, map_sum, ← Zem hd hs hα a]
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm, ← pow_add, ZeD]
theorem ZeG {H d s α : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) (a : Fin d)
    (r : ℕ) (y : Zas) :
    ZeB H d s α hd hs hα a (ZbV H d s y r) =
      ZeB H d s α hd hs hα a (ZbT s y r) := by
  simp only [ZbV, map_sub, ZeE, ZeF, mul_zero, sub_zero]
theorem ZeH {H d s α : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α)
    (a : Fin d) (r : ℕ) :
    ZeB H d s α hd hs hα a (ZbT s (qInt s α) r) =
      (Zer H d s α a.val r hd hs hα).hsum := by
  unfold ZbT Zer
  rw [ZeE, map_sub, map_add, SummableFamily.hsum_smul,
    SummableFamily.hsum_sub, SummableFamily.hsum_add,
    SummableFamily.hsum_smul]
  have hp (u : ℕ) : ZeB H d s α hd hs hα a (Polynomial.X ^ u) =
      moment H d s α a.val u hd hs hα := by
    rw [show (Polynomial.X : Polynomial Zas) ^ u = Polynomial.C 1 * Polynomial.X ^ u by simp,
      ZeD, one_mul]
  rw [ZeE, hp, hp]
  split_ifs <;> simp [hp, moment, ZeE, SummableFamily.hsum_smul,
    of_symm_smul_of_eq_mul]
theorem ZeI {H d s α : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) :
    diagonal (Zep H d s α) * Zee H d s (α + 2) hd hs (by omega) =
      (Zee H d s α hd hs hα).submatrix (Zeo hd) id * ZbY H d s (qInt s α) := by
  apply Matrix.ext
  intro a r
  rw [diagonal_mul, mul_apply]
  change Zep H d s α a * moment H d s (α + 2) a.val r.val hd hs (by omega) = _
  rw [Zev hd hs hα a, ← ZeH hd hs hα,
    ← ZeG hd hs hα]
  let p := ZbV H d s (qInt s α) r.val
  have hp := Zex (s := s) (qInt s α) r.isLt
  have heval : ZeB H d s α hd hs hα (Zeo hd a) p =
      ∑ i : Fin (H + d), p.coeff i.val * moment H d s α (Zeo hd a).val i.val hd hs hα := by
    unfold ZeB
    exact Zez _ _ hp
  rw [heval]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)
def ZeJ {d : ℕ} (x : Fin d → Zas) : Zas :=
  ∏ i : Fin d, ∏ j ∈ Finset.univ.filter (i < ·), (x j - x i)
theorem ZeK {d : ℕ} (x : Fin (d + 1) → Zas) :
    ZeJ x = (∏ i : Fin d, (x i.succ - x 0)) * ZeJ (fun i => x i.succ) := by
  unfold ZeJ
  simp_rw [Finset.prod_filter]
  rw [Fin.prod_univ_succ]
  congr 1
  · rw [Fin.prod_univ_succ]
    simp
  · apply Finset.prod_congr rfl
    intro i _
    rw [Fin.prod_univ_succ]
    simp
theorem ZeL {d : ℕ} (x : Fin (d + 1) → Zas) :
    ZeJ x = ZeJ (fun i => x i.castSucc) * ∏ i : Fin d, (x (Fin.last d) - x i.castSucc) := by
  unfold ZeJ
  simp_rw [Finset.prod_filter]
  rw [Fin.prod_univ_castSucc, show (∏ j : Fin (d + 1),
        (if Fin.last d < j then x j - x (Fin.last d) else 1)) = 1 from
      Finset.prod_eq_one (fun j _ => if_neg (not_lt_of_ge (Fin.le_last j))), mul_one,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fin.prod_univ_castSucc]
  simp
theorem ZeM {d : ℕ} (x : Fin d → Zas) (c : Zas) :
    ZeJ (fun i => c * x i) = c ^ d.choose 2 * ZeJ x := by
  induction d with
  | zero => simp [ZeJ]
  | succ d ih =>
    rw [ZeK, ZeK x, ih]
    simp_rw [← mul_sub, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [Nat.choose_succ_succ d 1, choose_one_right, pow_add]
    ring
theorem ZeN (d s α : ℕ) :
    ZeJ (fun a : Fin d => point s (α + 2) a.val) *
      (∏ a : Fin d, (point s α (a.val + 1) - point s α 0)) =
    ZeJ (fun a : Fin d => point s α a.val) * qInt s (d.choose 2 : ℕ) *
      (∏ a : Fin d, (point s α d - point s α a.val)) := by
  let x (a : Fin (d + 1)) := point s α a.val
  have hv := (ZeK x).symm.trans (ZeL x)
  simp only [x, val_zero, val_succ, val_castSucc, val_last] at hv
  simp_rw [ZdE, ZeM, Zax, one_mul]
  linear_combination qInt s (d.choose 2 : ℕ) * hv
theorem ZeO {H d s α : ℕ} (hd : 0 < d) :
    (∏ a, Zep H d s α a) =
      (∏ a : Fin d, (point s α (a.val + 1) - point s α 0)) * ZdM H d s α 0 1 := by
  unfold Zep
  rw [Finset.prod_mul_distrib]
  congr 1
  cases d with
  | zero => omega
  | succ d =>
    rw [Fin.prod_univ_castSucc]
    have h (a : Fin d) : a.val + 1 < d + 1 := Nat.succ_lt_succ a.isLt
    simp [h]
def ZeP (d s α : ℕ) : Zas :=
  ∏ a ∈ Finset.range (d + 1), (ZaG s (α + d + a) 2)⁻¹
theorem ZeQ {d s α : ℕ} (hs : 0 < s) :
    ZeP d s α = ZeP d s (α + 2) *
      ∏ a ∈ Finset.range (d + 1), (1 - qInt s (α + d + a : ℕ))⁻¹ := by
  unfold ZeP
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  rw [ZaK hs (by decide), mul_inv_rev, show α + d + a + 2 = α + 2 + d + a by omega]
def ZeR (d s α : ℕ) : Zas :=
  ZeP d s α / ZeJ (fun a : Fin d => point s α a.val)
theorem ZeS {d s α : ℕ} (hs : 0 < s) (hα : 0 < α) : ZeR d s α ≠ 0 := by
  unfold ZeR ZeP ZeJ
  apply div_ne_zero
  · exact prod_ne_zero_iff.mpr fun a _ => inv_ne_zero (ZaL hs (by omega))
  · refine prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j hj => ?_
    have hij := (Finset.mem_filter.mp hj).2
    rw [ZdD]
    exact mul_ne_zero (mul_ne_zero (Zaw _ _) (Zaz hs (by omega)))
      (Zaz hs (by omega))
theorem ZeT {d s α : ℕ} (hs : 0 < s) (hα : 0 < α) :
    ZeJ (fun a : Fin d => point s α a.val) ≠ 0 := by
  intro h
  apply ZeS (d := d) hs hα
  simp [ZeR, h]
theorem ZeU (d s α : ℕ) :
    (∏ a : Fin d, (point s α d - point s α a.val)) =
      qInt s (-(d : ℤ) * d) * Zcb s 1 d * Zcb s (α + d : ℕ) d := by
  have h₁ : (∏ a : Fin d, (1 - qInt s ((d : ℤ) - a.val))) = Zcb s 1 d := by
    rw [Fin.prod_univ_eq_prod_range (fun a : ℕ => 1 - qInt s ((d : ℤ) - a)) d,
      ← Finset.prod_range_reflect, Zcb]
    apply Finset.prod_congr rfl
    intro a ha
    have h := Finset.mem_range.mp ha
    rw [show (d : ℤ) - (↑(d - 1 - a) : ℤ) = 1 + a by omega]
  have h₂ : (∏ a : Fin d, (1 - qInt s (α + a.val + d : ℕ))) = Zcb s (α + d : ℕ) d := by
    rw [Fin.prod_univ_eq_prod_range (fun a : ℕ => 1 - qInt s (α + a + d : ℕ)) d]
    simp [Zcb, Nat.cast_add, add_comm, add_left_comm, add_assoc]
  simp_rw [ZdD, Finset.prod_mul_distrib]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Zax, h₁, h₂]
def stack {H d : ℕ} (F : Matrix (Fin H) (Fin (H + d)) Zas)
    (G : Matrix (Fin d) (Fin (H + d)) Zas) : Matrix (Fin (H + d)) (Fin (H + d)) Zas :=
  (Matrix.fromRows F G).submatrix finSumFinEquiv.symm id
def ZeV {H N : ℕ} (f : Fin H → Fin N) : Matrix (Fin H) (Fin N) Zas :=
  Matrix.of fun i j => if f i = j then 1 else 0
theorem ZeW {H d : ℕ} (F : Matrix (Fin H) (Fin (H + d)) Zas)
    (M : Matrix (Fin d) (Fin (H + d)) Zas) (K : Matrix (Fin (H + d)) (Fin (H + d)) Zas) :
    stack F M * K = stack (F * K) (M * K) := by
  apply Matrix.ext
  intro i j
  simp only [mul_apply, stack, submatrix_apply, id_eq]
  cases h : (finSumFinEquiv.symm i : Fin H ⊕ Fin d) <;> simp [h, mul_apply]
theorem ZeX {H N : ℕ} (f : Fin H → Fin N) (K : Matrix (Fin N) (Fin N) Zas) :
    ZeV f * K = K.submatrix f id := by
  apply Matrix.ext
  intro i j
  simp [ZeV, mul_apply, submatrix_apply]
theorem ZeY {H d : ℕ} (F : Matrix (Fin H) (Fin (H + d)) Zas)
    (M : Matrix (Fin d) (Fin (H + d)) Zas) :
    (stack F M).det = ∑ f : Fin H → Fin (H + d),
      (∏ i, F i (f i)) * (stack (ZeV f) M).det := by
  let e : Fin H ⊕ Fin d ≃ Fin (H + d) := finSumFinEquiv
  have hdet (G : Matrix (Fin H) (Fin (H + d)) Zas) :
      (stack G M).det = ∑ σ : Equiv.Perm (Fin (H + d)),
        ((Equiv.Perm.sign σ : ℤ) : Zas) *
          ((∏ i : Fin H, G i (σ (e (Sum.inl i)))) *
            (∏ j : Fin d, M j (σ (e (Sum.inr j))))) := by
    rw [← det_transpose, Matrix.det_apply']
    apply sum_congr rfl
    intro σ _
    rw [← prod_comp e, prod_sum_type]
    simp [transpose_apply, stack, e]
  simp_rw [hdet, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  let g (i : Fin H) := σ (e (Sum.inl i))
  have hprod (f : Fin H → Fin (H + d)) :
      (∏ i, ZeV f i (g i)) = if f = g then 1 else 0 := by
    by_cases h : f = g
    · subst f
      simp [ZeV]
    · rw [if_neg h]
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      apply prod_eq_zero (Finset.mem_univ i)
      exact if_neg hi
  change _ = ∑ f : Fin H → Fin (H + d), (∏ i, F i (f i)) *
    (((Equiv.Perm.sign σ : ℤ) : Zas) *
      ((∏ i, ZeV f i (g i)) * (∏ j : Fin d, M j (σ (e (Sum.inr j))))))
  simp_rw [hprod]
  rw [sum_eq_single g]
  · simp [g, mul_assoc, mul_left_comm, mul_comm]
  · intro f _ hf
    simp [hf]
  · simp
theorem ZeZ {H d : ℕ} (f : Fin H → Fin (H + d))
    (M : Matrix (Fin d) (Fin (H + d)) Zas) (σ : Equiv.Perm (Fin H)) :
    (stack (ZeV (f ∘ σ)) M).det =
      ((Equiv.Perm.sign σ : ℤ) : Zas) * (stack (ZeV f) M).det := by
  let e : Fin H ⊕ Fin d ≃ Fin (H + d) := finSumFinEquiv
  let π := e.permCongr (σ.sumCongr (refl (Fin d)))
  have heq : stack (ZeV (f ∘ σ)) M = (stack (ZeV f) M).submatrix π id := by
    apply Matrix.ext
    intro i j
    rcases e.surjective i with ⟨i, rfl⟩
    cases i <;> simp [π, stack, e, ZeV, Equiv.permCongr_apply, Equiv.Perm.sumCongr]
  rw [heq, Matrix.det_permute]
  dsimp only [π]
  rw [Equiv.Perm.sign_permCongr]
  rw [Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_refl, mul_one]
theorem Zfa {H d : ℕ} (F : Matrix (Fin H) (Fin (H + d)) Zas)
    (M : Matrix (Fin d) (Fin (H + d)) Zas) :
    (stack F M).det = ∑ h : State H d, (F.submatrix id (Zbe h).val).det *
      (stack (ZeV (Zbe h).val) M).det := by
  rw [ZeY, ZaP]
  · let e := ofBijective (@Zbe H d) Zbi
    refine sum_bij (fun f hf => e.symm ⟨f, (Finset.mem_filter.mp hf).2⟩) ?_ ?_ ?_ ?_
    · simp
    · intro a ha b hb heq
      exact congrArg Subtype.val (e.symm.injective heq)
    · intro h _
      refine ⟨(Zbe h).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Zbe h).prop⟩, ?_⟩
      exact e.symm_apply_apply h
    · intro f hf
      have hfe : (Zbe (e.symm ⟨f, (Finset.mem_filter.mp hf).2⟩)).val = f :=
        congrArg Subtype.val (e.apply_symm_apply ⟨f, (Finset.mem_filter.mp hf).2⟩)
      have hF : (F.submatrix id f).det = ∑ σ : Equiv.Perm (Fin H),
          ((Equiv.Perm.sign σ : ℤ) : Zas) * ∏ i, F i (f (σ i)) := by
        rw [← det_transpose, Matrix.det_apply']
        rfl
      rw [hfe, hF, sum_mul]
      simp_rw [ZeZ, comp_apply]
      apply sum_congr rfl
      intro σ _
      ring
  · intro f hf
    obtain ⟨i, j, hij, heq⟩ : ∃ i j, i ≠ j ∧ f i = f j := by
      contrapose! hf
      exact fun i j h => by by_contra hne; exact hf i j hne h
    have hz : (stack (ZeV f) M).det = 0 := by
      let e : Fin H ⊕ Fin d ≃ Fin (H + d) := finSumFinEquiv
      apply Matrix.det_zero_of_row_eq (i := e (Sum.inl i)) (j := e (Sum.inl j))
        (e.injective.ne (Sum.inl_injective.ne hij))
      funext k
      simp [stack, e, ZeV, heq]
    rw [hz, mul_zero]
theorem Zfb {H d : ℕ} (I : ZaR H (H + d)) (x : Fin (H + d)) :
    x ∈ Set.range (Zbk I) ↔ x ∉ Set.range I.val := by
  unfold Zbk
  rw [Finset.range_orderEmbOfFin]
  simp [Zbj, mem_image, Set.mem_range]
def Zfc {H d : ℕ} (I : ZaR H (H + d)) : Fin H ⊕ Fin d ≃ Fin (H + d) :=
  ofBijective (Sum.elim I.val (Zbk I)) (by
    constructor
    · intro x y h
      cases x with
      | inl i =>
        cases y with
        | inl j => exact congrArg Sum.inl (I.prop.injective h)
        | inr j =>
          exact False.elim ((Zfb I _).mp ⟨j, h.symm⟩ ⟨i, rfl⟩)
      | inr i =>
        cases y with
        | inl j =>
          exact False.elim ((Zfb I _).mp ⟨i, rfl⟩ ⟨j, h.symm⟩)
        | inr j => exact congrArg Sum.inr ((Zbk I).injective h)
    · intro x
      by_cases hx : x ∈ Set.range I.val
      · obtain ⟨i, hi⟩ := hx
        exact ⟨Sum.inl i, hi⟩
      · obtain ⟨j, hj⟩ := (Zfb I _).mpr hx
        exact ⟨Sum.inr j, hj⟩)
theorem Zfd {H d : ℕ} (I : ZaR H (H + d)) (i : Fin H) :
    Zfc I (Sum.inl i) = I.val i := rfl
theorem Zfe {H d : ℕ} (I : ZaR H (H + d)) (i : Fin d) :
    Zfc I (Sum.inr i) = Zbk I i := rfl
theorem Zff {H d : ℕ} (I : ZaR H (H + d)) (i : Fin H) :
    (∑ j : Fin d, if Zbk I j < I.val i then 1 else 0) = (I.val i).val - i.val := by
  have hcount {N : ℕ} (j : Fin N) : (∑ k : Fin N, if k < j then 1 else 0) = j.val := by
    rw [Finset.sum_boole, Finset.filter_gt_eq_Iio]
    exact Fin.card_Iio j
  let w (j : Fin (H + d)) : ℕ := if j < I.val i then 1 else 0
  have hleft (j : Fin H) : w (Zfc I (Sum.inl j)) = if j < i then 1 else 0 := by
    dsimp only [w]
    rw [Zfd]
    exact if_congr I.prop.lt_iff_lt rfl rfl
  have hright (j : Fin d) : w (Zfc I (Sum.inr j)) =
      if Zbk I j < I.val i then 1 else 0 := rfl
  have h := sum_comp (Zfc I) w
  rw [Fintype.sum_sum_type] at h
  simp_rw [hleft, hright] at h
  have hs : i.val + (∑ j : Fin d, if Zbk I j < I.val i then 1 else 0) =
      (I.val i).val := by
    rw [← hcount i, h]
    exact hcount (I.val i)
  rw [← hs, Nat.add_sub_cancel_left]
theorem Zfg {H d : ℕ} (h : State H d) :
    Equiv.Perm.sign (finSumFinEquiv.symm.trans (Zfc (Zbe h))) =
      (-1 : ℤˣ) ^ (∑ i : Fin H, ZaY h i) := by
  let I := Zbe h
  let e : Fin H ⊕ Fin d ≃ Fin (H + d) := finSumFinEquiv
  let σ : Equiv.Perm (Fin (H + d)) := e.symm.trans (Zfc I)
  let p (a b : Fin (H + d)) : ℤˣ := if σ a < σ b then 1 else -1
  have hl (i : Fin H) : σ (e (Sum.inl i)) = I.val i := by simp [σ, Zfd]
  have hr (j : Fin d) : σ (e (Sum.inr j)) = Zbk I j := by simp [σ, Zfe]
  have e_left_lt_right (i : Fin H) (j : Fin d) : e (Sum.inl i) < e (Sum.inr j) := by
    change i.val < H + j.val
    have := i.isLt
    omega
  have hright (j : Fin d) : (∏ b ∈ Ioi (e (Sum.inr j)), p (e (Sum.inr j)) b) = 1 := by
    apply Finset.prod_eq_one
    intro b hb
    have hlt := mem_Ioi.mp hb
    obtain ⟨b, rfl⟩ := e.surjective b
    cases b with
    | inl i => exact (not_lt_of_gt (e_left_lt_right i j) hlt).elim
    | inr k =>
      dsimp only [p]
      rw [hr, hr, if_pos ((Zbk I).strictMono (by exact Nat.lt_of_add_lt_add_left hlt))]
  have hleft (i : Fin H) : (∏ b ∈ Ioi (e (Sum.inl i)), p (e (Sum.inl i)) b) =
      (-1 : ℤˣ) ^ ZaY h i.rev := by
    let R : Fin d → Fin (H + d) := fun j => e (Sum.inr j)
    have hR : Injective R := e.injective.comp Sum.inr_injective
    have hsubset : Finset.univ.image R ⊆ Ioi (e (Sum.inl i)) := by
      intro b hb
      obtain ⟨j, _, rfl⟩ := mem_image.mp hb
      exact mem_Ioi.mpr (e_left_lt_right i j)
    rw [← Finset.prod_subset hsubset, Finset.prod_image (fun _ _ _ _ heq => hR heq)]
    · have hp (j : Fin d) : p (e (Sum.inl i)) (R j) =
          (-1 : ℤˣ) ^ (if Zbk I j < I.val i then (1 : ℕ) else 0) := by
        have hne : Zbk I j ≠ I.val i :=
          fun h => (Zfb I _).mp ⟨j, rfl⟩ ⟨i, h.symm⟩
        change p (e (Sum.inl i)) (e (Sum.inr j)) = _
        dsimp only [p]
        rw [hl, hr]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [hlt, hlt.not_gt]
        · simp [hgt, hgt.not_gt]
      simp_rw [hp, prod_pow_eq_pow_sum, Zff]
      congr 1
      change ZaY h i.rev + i.val - i.val = _
      omega
    · intro b hb hnot
      have hlt := mem_Ioi.mp hb
      obtain ⟨b, rfl⟩ := e.surjective b
      cases b with
      | inl j =>
        dsimp only [p]
        rw [hl, hl, if_pos (I.prop (by exact hlt))]
      | inr j => exact (hnot (mem_image_of_mem R (Finset.mem_univ j))).elim
  change σ.sign = _
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi, ← prod_comp e, prod_sum_type]
  change (∏ i : Fin H, ∏ b ∈ Ioi (e (Sum.inl i)), p (e (Sum.inl i)) b) *
    (∏ j : Fin d, ∏ b ∈ Ioi (e (Sum.inr j)), p (e (Sum.inr j)) b) = _
  simp_rw [hleft, hright, prod_const_one, mul_one, prod_pow_eq_pow_sum]
  exact congrArg (fun m => (-1 : ℤˣ) ^ m) (sum_comp Fin.revPerm (ZaY h))
def Zfh {H d : ℕ} (h : State H d) : Zas :=
  (-1 : Zas) ^ (∑ i : Fin H, ZaY h i)
def Zfi {H d : ℕ} (M : Matrix (Fin d) (Fin (H + d)) Zas) : State H d → Zas :=
  fun h => Zfh h * (M.submatrix id (Zbk (Zbe h))).det
theorem Zfj {H d : ℕ} (h : State H d) (M : Matrix (Fin d) (Fin (H + d)) Zas) :
    (stack (ZeV (Zbe h).val) M).det = Zfi M h := by
  let e : Fin H ⊕ Fin d ≃ Fin (H + d) := finSumFinEquiv
  let I := Zbe h
  let σ : Equiv.Perm (Fin (H + d)) := e.symm.trans (Zfc I)
  let S := stack (ZeV I.val) M
  let D := M.submatrix id (Zbk I)
  let C := M.submatrix id I.val
  have hσ (a : Fin H ⊕ Fin d) : σ (e a) = Zfc I a := by simp [σ]
  have hB : (S.submatrix id σ).submatrix e e = fromBlocks 1 0 C D := by
    apply Matrix.ext
    intro x y
    simp only [submatrix_apply, id_eq, S, stack, show finSumFinEquiv.symm (e x) = x
      from e.symm_apply_apply x, hσ]
    cases x <;> cases y <;> simp only [Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, C, D, submatrix_apply, id_eq, Zfd, Zfe,
      ZeV, of_apply, Matrix.one_apply, I.prop.injective.eq_iff, Matrix.zero_apply]
    exact if_neg fun heq => ((Zfb I _).mp ⟨_, heq.symm⟩ ⟨_, rfl⟩)
  have hdet : Zfh h * S.det = D.det := by
    have hsign : ((Equiv.Perm.sign σ : ℤ) : Zas) = Zfh h := by
      rw [show σ.sign = _ from Zfg h]
      simp [Zfh]
    rw [← hsign, ← Matrix.det_permute', ← Matrix.det_submatrix_equiv_self e, hB,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  have hsq : Zfh h * Zfh h = 1 := by
    simp only [Zfh, ← mul_pow, neg_mul_neg, one_mul, one_pow]
  change S.det = Zfh h * D.det
  rw [← hdet, ← mul_assoc, hsq, one_mul]
theorem Zfk {H d : ℕ} (F : Matrix (Fin H) (Fin (H + d)) Zas)
    (M : Matrix (Fin d) (Fin (H + d)) Zas) :
    (stack F M).det = ∑ h : State H d,
      (F.submatrix id (Zbe h).val).det * Zfi M h := by
  rw [Zfa]
  simp_rw [Zfj]
def Zfl (H d s α : ℕ) (hd : 0 < d) (hs : 0 < s) (hα : 0 < α)
    (h : State H d) : Zas :=
  ZeR d s α * Zfi (Zee H d s α hd hs hα) h
theorem Zfm {H d : ℕ} (F : Matrix (Fin H) (Fin (H + d)) Zas)
    (M : Matrix (Fin d) (Fin (H + d)) Zas) (ρ : Fin d → Zas) :
    (stack F (diagonal ρ * M)).det = (∏ a, ρ a) * (stack F M).det := by
  let e : Fin H ⊕ Fin d ≃ Fin (H + d) := finSumFinEquiv
  let w (i : Fin (H + d)) : Zas := Sum.elim (fun _ => 1) ρ (e.symm i)
  have heq : stack F (diagonal ρ * M) = diagonal w * stack F M := by
    apply Matrix.ext
    intro i j
    obtain ⟨i, rfl⟩ := e.surjective i
    cases i <;> simp [stack, w, diagonal_mul, e]
  rw [heq, det_mul, Matrix.det_diagonal, ← prod_comp e, prod_sum_type]
  simp [w]
theorem Zfn {d : ℕ} (hd : 0 < d) (a : Fin d) :
    Zeo hd a = finRotate d a := by
  cases d with
  | zero => exact (Nat.lt_irrefl 0 hd).elim
  | succ n =>
    by_cases h : a.val < n
    · have ha : a = ⟨a.val, h.trans_le n.le_succ⟩ := Fin.ext rfl
      conv_rhs => arg 2; rw [ha]
      rw [finRotate_of_lt h]
      unfold Zeo
      rw [dif_pos (Nat.succ_lt_succ h)]
    · have ha : a = Fin.last n := Fin.ext (by
        have := a.isLt
        simp only [val_last]
        omega)
      subst a
      rw [finRotate_last]
      simp [Zeo, val_last]
theorem Zfo {H d : ℕ} (hd : 0 < d)
    (F : Matrix (Fin H) (Fin (H + d)) Zas) (M : Matrix (Fin d) (Fin (H + d)) Zas) :
    (stack F (M.submatrix (Zeo hd) id)).det =
      (-1 : Zas) ^ (d - 1) * (stack F M).det := by
  let e : Fin H ⊕ Fin d ≃ Fin (H + d) := finSumFinEquiv
  let σ := e.permCongr (Equiv.Perm.sumCongr (refl (Fin H)) (finRotate d))
  have heq : stack F (M.submatrix (Zeo hd) id) = (stack F M).submatrix σ id := by
    apply Matrix.ext
    intro i j
    obtain ⟨i, rfl⟩ := e.surjective i
    cases i <;> simp [stack, σ, e, Equiv.permCongr_apply, Equiv.Perm.sumCongr, Zfn]
  rw [heq, Matrix.det_permute]
  dsimp only [σ]
  rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_refl, one_mul,
    sign_finRotate]
  simp
theorem Zfp {H d : ℕ} (hd : 0 < d)
    (K : Matrix (Fin (H + d)) (Fin (H + d)) Zas)
    (M M' : Matrix (Fin d) (Fin (H + d)) Zas) (ρ : Fin d → Zas)
    (hstep : diagonal ρ * M' = M.submatrix (Zeo hd) id * K) :
    (∏ a, ρ a) • (ZbZ K).mulVec (Zfi M') =
      (((-1 : Zas) ^ (d - 1)) * K.det) • Zfi M := by
  funext h
  let F := K.submatrix (Zbe h).val id
  let S := ZeV (Zbe h).val
  change (∏ a, ρ a) * (∑ g : State H d, (F.submatrix id (Zbe g).val).det *
    Zfi M' g) =
      (((-1 : Zas) ^ (d - 1)) * K.det) * Zfi M h
  rw [← Zfk, ← Zfm, hstep, ← Zfj h M]
  change (stack (K.submatrix (Zbe h).val id) (M.submatrix (Zeo hd) id * K)).det =
    (((-1 : Zas) ^ (d - 1)) * K.det) * (stack S M).det
  rw [← ZeX, ← ZeW, det_mul, Zfo hd]
  ring
theorem Zfq {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) Zas)
    (hcorner : M (Fin.last n) (Fin.last n) ≠ 0) :
    M.det = M (Fin.last n) (Fin.last n) *
      (Matrix.of fun i j : Fin n => M i.castSucc j.castSucc -
        M i.castSucc (Fin.last n) * (M (Fin.last n) j.castSucc / M (Fin.last n) (Fin.last n))).det := by
  let e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
  let a := M (Fin.last n) (Fin.last n)
  let A := M.submatrix castSucc castSucc
  let B : Matrix (Fin n) (Fin 1) Zas := Matrix.of fun i _ => M i.castSucc (Fin.last n)
  let C : Matrix (Fin 1) (Fin n) Zas := Matrix.of fun _ j => M (Fin.last n) j.castSucc
  let D : Matrix (Fin 1) (Fin 1) Zas := Matrix.of fun _ _ => a
  let Dinv : Matrix (Fin 1) (Fin 1) Zas := Matrix.of fun _ _ => a⁻¹
  have h₁ (i : Fin n) : e (Sum.inl i) = i.castSucc := rfl
  have h₂ (i : Fin 1) : e (Sum.inr i) = Fin.last n := by
    have : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  have hblocks : M.submatrix e e = fromBlocks A B C D := by
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;> simp [A, B, C, D, a, h₁, h₂, submatrix_apply, fromBlocks]
  have ha : a ≠ 0 := hcorner
  letI : Invertible D :=
    ⟨Dinv, by
      apply Matrix.ext
      intro i j
      have hij : i = j := Subsingleton.elim _ _
      rw [mul_apply, Fin.sum_univ_one, Matrix.one_apply, if_pos hij]
      exact inv_mul_cancel₀ ha, by
      apply Matrix.ext
      intro i j
      have hij : i = j := Subsingleton.elim _ _
      rw [mul_apply, Fin.sum_univ_one, Matrix.one_apply, if_pos hij]
      exact mul_inv_cancel₀ ha⟩
  rw [← Matrix.det_submatrix_equiv_self e M, hblocks, Matrix.det_fromBlocks₂₂, Matrix.det_fin_one]
  congr 1
  apply congrArg det
  apply Matrix.ext
  intro i j
  rw [show ⅟D = Dinv by rfl]
  simp [A, B, C, Dinv, a, mul_apply, Fin.sum_univ_one, div_eq_mul_inv,
    mul_assoc, mul_comm, mul_left_comm]
theorem Zfr {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) Zas)
    (weights : Fin (n + 1) → Zas) (h₀ : weights 0 = 1)
    (hzero : ∀ j : Fin n, (∑ i, weights i * M i j.castSucc) = 0) :
    M.det = (-1 : Zas) ^ n * (∑ i, weights i * M i (Fin.last n)) *
      (M.submatrix Fin.succ castSucc).det := by
  let W := M.updateRow 0 (∑ i, weights i • M i)
  have hW : W.det = M.det := by rw [show W = _ by rfl, Matrix.det_updateRow_sum, h₀, one_smul]
  have hrow (j : Fin (n + 1)) : W 0 j = ∑ i, weights i * M i j := by
    simp [W, Matrix.updateRow_self, Finset.sum_apply, Pi.smul_apply]
  have hsub : W.submatrix Fin.succ castSucc = M.submatrix Fin.succ castSucc := by
    apply Matrix.ext
    intro i j
    simp [W, submatrix_apply, Matrix.updateRow_ne, Fin.succ_ne_zero]
  rw [← hW, Matrix.det_succ_row_zero, sum_eq_single (Fin.last n)]
  · rw [val_last, Fin.succAbove_last, hsub, hrow]
  · intro j _ hne
    have hj : j.val < n := by
      by_contra hh
      have hval : j.val = n := by have := j.isLt; omega
      exact hne (Fin.ext (by simpa only [val_last] using hval))
    let i : Fin n := ⟨j.val, hj⟩
    have hei : i.castSucc = j := Fin.ext rfl
    rw [hrow, ← hei, hzero i, mul_zero, zero_mul]
  · simp
theorem Zfs {H d s α : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) :
    (ZbY H d s (qInt s α)).det =
      (-1 : Zas) ^ (H + 1) *
        qInt s ((α : ℤ) * (H + 1) + (H + d).choose 2 - d.choose 2) *
        Zcb s (α + 1 : ℕ) (d - 1) := by
  let n := H + d
  let y := qInt s α
  let u (r : ℕ) := ZdF s α 0 r
  let J := Zey u
  let P := ZbU H d s
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) Zas := fun i j =>
    if j.val < n then (ZbT s y j.val).coeff i.val else P.coeff i.val
  have hJ (c : Zas) (r : ℕ) : J (Polynomial.C c * Polynomial.X ^ r) = c * u r :=
    ZeA u c r
  have hX (r : ℕ) : J (Polynomial.X ^ r) = u r := by simpa using hJ 1 r
  have hC (c : Zas) (p : Polynomial Zas) : J (Polynomial.C c * p) = c * J p := by
    rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
  have hraw (r : ℕ) : J (ZbT s y r) = 0 := by
    rw [ZbT, hC, map_sub, map_add, hX, hJ]
    apply mul_eq_zero_of_right
    rw [sub_eq_zero]
    have hrec := ZdI s α 0 r
    have hp : point s α 0 = 1 + y := by simp [point, Zat, y]
    rw [hp] at hrec
    by_cases hr : r = 0
    · simpa only [hr, if_true, map_zero, u] using hrec.symm
    · simpa only [if_neg hr, hJ, u, y] using hrec.symm
  have hP : J P = -(qInt s ((H + 1 : ℤ) * α) * Zcb s (α + 1 : ℕ) (d - 1)) := by
    have hp := Polynomial.as_sum_range_C_mul_X_pow' _ (lt_succ_of_le (Zck s d))
    have hsum : J P = ∑ i ∈ Finset.range (d + 1), (newton s d).coeff i * u (H + i) := by
      dsimp only [P, ZbU]
      conv_lhs => rw [hp, mul_sum, map_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_left_comm, ← pow_add, hJ]
    have hzero : Zcb s 0 d = 0 := by
      cases d with
      | zero => omega
      | succ d => simp [Zcd, Zat]
    have hshift : Zcb s (α : ℤ) d = (1 - qInt s α) * Zcb s (α + 1 : ℕ) (d - 1) := by
      conv_lhs => arg 3; rw [show d = d - 1 + 1 by omega]
      rw [Zcd, Nat.cast_add, cast_one]
    rw [hsum]
    dsimp only [u]
    rw [ZdJ hs hα]
    simp only [cast_zero, Int.mul_zero, mul_zero, add_zero, neg_zero, Zat,
      hzero, zero_sub, Nat.mul_zero, Nat.add_zero, hshift]
    have hnon : (1 - qInt s α) ≠ 0 := Zaz hs (by omega)
    field_simp [hnon] <;> ring
  have hrel : (P.coeff n) = (-1 : Zas) ^ d * qInt s (d.choose 2) := Zew H d s
  have hCorner : P.coeff n ≠ 0 := by
    rw [hrel]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (Zaw _ _)
  have hM (i : Fin (n + 1)) (j : Fin n) :
      M i j.castSucc = (ZbT s y j.val).coeff i.val := if_pos j.isLt
  have hLast (i : Fin (n + 1)) : M i (Fin.last n) = P.coeff i.val := if_neg (lt_irrefl _)
  have hdet₁ : M.det = P.coeff n * (ZbY H d s y).det := by
    rw [Zfq _ (by simpa [hLast] using hCorner), hLast, val_last]
    congr 1
    apply congrArg det
    apply Matrix.ext
    intro i j
    simp only [of_apply, hLast, hM, val_last, val_castSucc, ZbY,
      ZbV, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    ring
  have hdet₂ : M.det = (-1 : Zas) ^ n * J P * qInt s (n.choose 2) := by
    have hu₀ : u 0 = 1 := by simp [u, ZdF, Zat]
    have hf (p : Polynomial Zas) (hp : p.degree < (n + 1 : ℕ)) :
        (∑ i : Fin (n + 1), u i.val * p.coeff i.val) = J p := by
      rw [Zez u p hp]
      exact sum_congr rfl (fun _ _ => mul_comm _ _)
    have hz (j : Fin n) : (∑ i : Fin (n + 1), u i.val * M i j.castSucc) = 0 := by
      simp only [hM]
      rw [hf, hraw]
      exact (degree_lt_iff_coeff_zero _ (n + 1)).mpr fun i hi =>
        ZbW y (by have := j.isLt; omega)
    rw [Zfr M (fun i => u i.val) hu₀ hz, show (∑ i : Fin (n + 1), u i.val * M i (Fin.last n)) = J P by
      simp only [hLast]
      apply hf
      apply (degree_lt_iff_coeff_zero _ (n + 1)).mpr
      intro i hi
      dsimp only [P, ZbU]
      rw [Polynomial.coeff_X_pow_mul', if_pos (by dsimp [n] at hi; omega)]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt ((Zck s d).trans_lt (by dsimp [n] at hi; omega))]
    have htri : (M.submatrix Fin.succ castSucc).IsUpperTriangular := by
      intro i j hij
      rw [submatrix_apply, hM]
      exact ZbW y (Nat.succ_lt_succ hij)
    rw [Matrix.det_of_isUpperTriangular htri]
    simp only [submatrix_apply, hM, val_succ, ZbX]
    have powSum {ι : Type} (S : Finset ι) (w : ι → ℤ) :
        (∏ i ∈ S, qInt s (w i)) = qInt s (∑ i ∈ S, w i) := by
      induction S using Finset.induction_on with
      | empty => simp [Zat]
      | @insert i S hi ih => rw [prod_insert hi, sum_insert hi, ih, Zau]
    have hSum : (∑ i : Fin n, i.val) = n.choose 2 := by
      calc
        _ = ∑ i ∈ Finset.range n, i := Fin.sum_univ_eq_sum_range (fun i : ℕ => i) n
        _ = _ := by rw [sum_range_id, Nat.choose_two_right]
    rw [powSum, ← cast_sum, hSum]
  apply mul_left_cancel₀ hCorner
  rw [← hdet₁, hdet₂, hP, hrel]
  have hsign : (-1 : Zas) ^ n = (-1) ^ d * (-1) ^ H := by rw [← pow_add]; simp [n, Nat.add_comm]
  have hexp : qInt s ((α : ℤ) * (H + 1)) * qInt s (n.choose 2) =
      qInt s (d.choose 2) * qInt s ((α : ℤ) * (H + 1) + (H + d).choose 2 - d.choose 2) := by
    simp only [← Zau]
    congr 1
    dsimp [n]
    ring
  rw [hsign, pow_succ, show (H + 1 : ℤ) * α = (α : ℤ) * (H + 1) by ring]
  linear_combination -((-1 : Zas) ^ d * (-1 : Zas) ^ H * Zcb s (α + 1 : ℕ) (d - 1)) * hexp
theorem Zft {H d s α : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) :
    ZeR d s α * ∏ a, Zep H d s α a =
      ZeR d s (α + 2) * (-1 : Zas) ^ d *
        qInt s ((α + d : ℤ) * (H + 1) - d) * Zcb s (α + 1 : ℕ) (d - 1) := by
  let U := ZeP d s α
  let U' := ZeP d s (α + 2)
  let D := ZeJ (fun a : Fin d => point s α a.val)
  let D' := ZeJ (fun a : Fin d => point s (α + 2) a.val)
  let V := ∏ a : Fin d, (point s α (a.val + 1) - point s α 0)
  let V' := ∏ a : Fin d, (point s α d - point s α a.val)
  let Q := Zcb s (α + d : ℕ) (d + 1)
  let w := ZdM H d s α 0 1
  let E : ℤ := ((α + d : ℤ) * (H + 1) - d)
  let e : ℤ := ((α + d : ℤ) * (H + 1) + d.choose 2)
  let B := qInt s (d.choose 2 : ℕ)
  have hU : U = U' * Q⁻¹ := by
    dsimp only [U, U', Q]
    rw [ZeQ hs, Finset.prod_inv_distrib, Zcb]
    simp only [Nat.cast_add]
  have hV : V / D = B * V' / D' := by
    apply (div_eq_div_iff (ZeT hs hα)
      (ZeT hs (show 0 < α + 2 by omega))).2
    have h : D' * V = D * B * V' := ZeN d s α
    linear_combination h
  have he : ZdL H d α 0 1 = e := by simp [ZdL, e]; ring
  have hw : w = (-1 : Zas) ^ d * qInt s e * ((1 - qInt s (α + 2 * d : ℕ)) /
      (1 - qInt s α)) * (Zcb s (α : ℤ) d / Zcb s 1 d) := by
    simp only [w, ZdM, Nat.mul_one, Nat.zero_add, Nat.mul_zero, Nat.add_zero, cast_one, he]
  have hpow : B * qInt s e * qInt s (-(d : ℤ) * d) = qInt s E := by
    dsimp only [B]
    rw [← Zau, ← Zau]
    congr 1
    dsimp [e, E]
    nlinarith [ZdO d]
  have hcancel : B * V' * w / Q = (-1 : Zas) ^ d * qInt s E * Zcb s (α + 1 : ℕ) (d - 1) := by
    dsimp only [V', Q]
    rw [ZeU, hw, Zcc]
    have hs₁ (α : ℕ) (h : 0 < α) : 1 - qInt s α ≠ 0 := Zaz hs (by exact_mod_cast h)
    have hs₂ : Zcb s 1 d ≠ 0 := Zch hs (by omega) d
    have hs₃ : Zcb s (α + d : ℕ) d ≠ 0 := Zch hs (by omega) d
    have hinner : Zcb s (α : ℤ) d =
        (1 - qInt s α) * Zcb s (α + 1 : ℕ) (d - 1) := by
      conv_lhs => arg 3; rw [show d = d - 1 + 1 by omega]
      rw [Zcd, Nat.cast_add, cast_one]
    rw [hinner]
    simp only [Nat.cast_add, Nat.cast_mul] at hs₃ ⊢
    rw [show (α : ℤ) + d + d = (α : ℤ) + 2 * d by ring, ← hpow]
    have hF : 1 - qInt s ((α : ℤ) + 2 * d) ≠ 0 := Zaz hs (by omega)
    field_simp [hs₁ α hα, hF, hs₂, hs₃] <;> ring
  rw [ZeO hd]
  change (U / D) * (V * w) = U' / D' * (-1 : Zas) ^ d * qInt s E * _
  calc
    _ = U * (V / D) * w := by ring
    _ = (U' / D') * (B * V' * w / Q) := by rw [hU, hV]; ring
    _ = _ := by rw [hcancel]; ring
theorem Zfu {H d s α : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) :
    Zfl H d s α hd hs hα =
      (gauge s (qInt s α)).mulVec (Zfl H d s (α + 2) hd hs (by omega)) := by
  let K := ZbY H d s (qInt s α)
  let ρ := Zep H d s α
  let γ := (-1 : Zas) ^ H * qInt s (-(H.choose 2 : ℤ))
  let M := Zee H d s α hd hs hα
  let M' := Zee H d s (α + 2) hd hs (by omega)
  let P := ∏ a, ρ a
  have hP : P ≠ 0 := prod_ne_zero_iff.mpr fun a _ => Zeq hs hα a
  have hstep := Zfp hd K M M' ρ (ZeI hd hs hα)
  let D := (-1 : Zas) ^ (d - 1) * K.det
  have hnorm : ZeR d s α * P = γ * ZeR d s (α + 2) * D := by
    have hsign : (-1 : Zas) ^ H * (-1 : Zas) ^ (d - 1) * (-1 : Zas) ^ (H + 1) = (-1) ^ d := by
      rw [← pow_add, ← pow_add, show H + (d - 1) + (H + 1) = d + 2 * H by omega, pow_add, pow_mul]
      norm_num
    have hexp : -(H.choose 2 : ℤ) + ((α : ℤ) * (H + 1) + (H + d).choose 2 - d.choose 2) =
        ((α + d : ℤ) * (H + 1) - d) := by rw [ZdN H d]; push_cast; ring
    have hq := Zau s (-(H.choose 2 : ℤ))
      ((α : ℤ) * (H + 1) + (H + d).choose 2 - d.choose 2)
    rw [hexp] at hq
    dsimp only [P, ρ, D, K, γ]
    rw [Zft hd hs hα, Zfs hd hs hα]
    rw [← hsign, hq]
    ring
  change ZeR d s α • Zfi M =
    (γ • ZbZ K).mulVec (ZeR d s (α + 2) • Zfi M')
  rw [Matrix.smul_mulVec, Matrix.mulVec_smul]
  funext h
  change ZeR d s α * Zfi M h =
    γ * (ZeR d s (α + 2) * (ZbZ K).mulVec (Zfi M') h)
  have hm : P * (ZbZ K).mulVec (Zfi M') h = D * Zfi M h := by
    exact congrFun hstep h
  apply mul_left_cancel₀ hP
  calc
    _ = (ZeR d s α * P) * Zfi M h := by ring
    _ = _ := by rw [hnorm, ← mul_assoc γ, mul_assoc (γ * ZeR d s (α + 2)), ← hm]; ring
def Near (f : ℕ → Zas) (x : Zas) : Prop :=
  ∀ B : ℤ, ∀ᶠ a in Filter.atTop, (B : WithTop ℤ) ≤ (f a - x).orderTop
theorem Zfv (a : Zas) : Near (fun _ => a) a := by
  intro B
  exact Filter.Eventually.of_forall fun _ => by simp
theorem Zfw (x : Zas) : ∃ b : ℤ, (b : WithTop ℤ) ≤ x.orderTop := by
  by_cases h : x = 0
  · exact ⟨0, by simp [h]⟩
  · obtain ⟨b, hb⟩ := ne_top_iff_exists.mp (orderTop_ne_top.mpr h)
    exact ⟨b, hb.le⟩
theorem Zfx {f : ℕ → Zas} {x : Zas} (hf : Near f x) :
    ∃ b : ℤ, ∀ᶠ a in Filter.atTop, (b : WithTop ℤ) ≤ (f a).orderTop := by
  obtain ⟨b, hb⟩ := Zfw x
  refine ⟨b, ?_⟩
  filter_upwards [hf b] with a ha
  rw [← sub_add_cancel (f a) x]
  exact (le_min ha hb).trans min_orderTop_le_orderTop_add
theorem Zfy {f g : ℕ → Zas} {x y : Zas} (hf : Near f x) (hg : Near g y) :
    Near (fun a => f a + g a) (x + y) := by
  intro B
  filter_upwards [hf B, hg B] with a ha hb
  rw [add_sub_add_comm]
  exact (le_min ha hb).trans min_orderTop_le_orderTop_add
theorem Zfz {f g : ℕ → Zas} {x y : Zas} (hf : Near f x) (hg : Near g y) :
    Near (fun a => f a * g a) (x * y) := by
  obtain ⟨c, hc⟩ := Zfw x
  obtain ⟨d, hd⟩ := Zfx hg
  intro B
  filter_upwards [hf (B - d), hg (B - c), hd] with a ha hb he
  have h₁ := (add_le_add ha he).trans
    (orderTop_add_le_mul (x := f a - x) (y := g a))
  have h₂ := (add_le_add hc hb).trans
    (orderTop_add_le_mul (x := x) (y := g a - y))
  rw [← coe_add, sub_add_cancel] at h₁
  rw [← coe_add, show c + (B - c) = B by ring] at h₂
  rw [show f a * g a - x * y = (f a - x) * g a + x * (g a - y) by ring]
  exact (le_min h₁ h₂).trans min_orderTop_le_orderTop_add
theorem ZfA {x : Zas} {u : ℤ} (hx : x ≠ 0) (hu : x.orderTop = u) :
    (x⁻¹).orderTop = ((-u : ℤ) : WithTop ℤ) := by
  obtain ⟨v, hv⟩ := ne_top_iff_exists.mp (orderTop_ne_top.mpr (inv_ne_zero hx))
  have hh := orderTop_mul x x⁻¹
  rw [mul_inv_cancel₀ hx, orderTop_one, hu, ← hv, ← coe_add] at hh
  have hsum : (0 : ℤ) = u + v := WithTop.coe_injective hh
  rw [← hv, show v = -u by omega]
theorem ZfB {f : ℕ → Zas} {x : Zas} (hf : Near f x) (hx : x ≠ 0) :
    Near (fun a => (f a)⁻¹) x⁻¹ := by
  obtain ⟨u, hu⟩ := ne_top_iff_exists.mp (orderTop_ne_top.mpr hx)
  intro B
  filter_upwards [hf (u + 1), hf (B + 2 * u)] with a h₁ h₂
  have hh : (f a).orderTop = (u : WithTop ℤ) := by
    rw [show f a = x + (f a - x) by ring]
    refine (HahnSeries.orderTop_add_eq_left ?_).trans hu.symm
    rw [← hu]
    exact (coe_lt_coe.mpr (by omega : u < u + 1)).trans_le h₁
  have hn : f a ≠ 0 := orderTop_ne_top.mp (hh.trans_ne WithTop.coe_ne_top)
  rw [show (f a)⁻¹ - x⁻¹ = -(f a - x) * (f a)⁻¹ * x⁻¹ by
    field_simp [hx, hn]; ring, orderTop_mul, orderTop_mul, orderTop_neg,
    ZfA hn hh, ZfA hx hu.symm]
  have h₃ := add_le_add_right (add_le_add_right h₂ ((-u : ℤ) : WithTop ℤ)) ((-u : ℤ) : WithTop ℤ)
  rw [← coe_add, ← coe_add, show -u + (-u + (B + 2 * u)) = B by ring] at h₃
  simpa only [add_comm, add_assoc, add_left_comm] using h₃
theorem ZfC {ι : Type*} (S : Finset ι) (f : ι → ℕ → Zas) (x : ι → Zas)
    (h : ∀ i ∈ S, Near (f i) (x i)) : Near (fun a => ∑ i ∈ S, f i a) (∑ i ∈ S, x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Zfv 0
  | @insert t S ht ih =>
    simp only [sum_insert ht]
    exact Zfy (h t (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))
theorem ZfD {ι : Type*} (S : Finset ι) (f : ι → ℕ → Zas) (x : ι → Zas)
    (h : ∀ i ∈ S, Near (f i) (x i)) : Near (fun a => ∏ i ∈ S, f i a) (∏ i ∈ S, x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Zfv 1
  | @insert t S ht ih =>
    simp only [prod_insert ht]
    exact Zfz (h t (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))
theorem ZfE {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℕ → Matrix ι ι Zas} {A : Matrix ι ι Zas}
    (h : ∀ i j, Near (fun a => M a i j) (A i j)) : Near (fun a => (M a).det) A.det := by
  simp_rw [Matrix.det_apply']
  exact ZfC _ _ _ fun π _ =>
    Zfz (Zfv _) (ZfD _ _ _ fun j _ => h (π j) j)
theorem ZfF {f : ℕ → Zas} {x : Zas} (hf : Near f x) :
    Near (fun a => f (a + 1)) x := by
  intro B
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hf B)
  exact Filter.eventually_atTop.mpr ⟨N, fun a ha => hN (a + 1) (by omega)⟩
theorem ZfG {f : ℕ → Zas} {x y : Zas} (hx : Near f x) (hy : Near f y) : x = y := by
  by_contra hne
  obtain ⟨u, hu⟩ := ne_top_iff_exists.mp (orderTop_ne_top.mpr (sub_ne_zero.mpr hne))
  have he : ∀ᶠ a : ℕ in Filter.atTop, ((u + 1 : ℤ) : WithTop ℤ) ≤ (x - y).orderTop := by
    filter_upwards [hx (u + 1), hy (u + 1)] with a ha hb
    have hh : ((u + 1 : ℤ) : WithTop ℤ) ≤ (-(f a - x)).orderTop := by
      rwa [orderTop_neg]
    rw [show x - y = -(f a - x) + (f a - y) by ring]
    exact (le_min hh hb).trans min_orderTop_le_orderTop_add
  have hh := he.exists
  obtain ⟨a, ha⟩ := hh
  rw [← hu, coe_le_coe] at ha
  omega
theorem ZfH {s : ℕ} (hs : 0 < s) (C B : ℤ) :
    ∀ᶠ a : ℕ in Filter.atTop, (B : WithTop ℤ) ≤
      (((s : ℤ) * (2 * (a : ℤ) + 2 - C) : ℤ) : WithTop ℤ) := by
  refine Filter.eventually_atTop.mpr ⟨(max B 0 + C).toNat, fun a ha => ?_⟩
  have hA : max B 0 + C ≤ (a : ℤ) := by omega
  rw [coe_le_coe]
  exact (show B ≤ 2 * (a : ℤ) + 2 - C by omega).trans
    (le_mul_of_one_le_left (by omega) (by exact_mod_cast hs))
theorem ZfI {f : ℕ → Zas} {x : Zas} (hf : Near f x) :
    Near (fun a => -f a) (-x) := by
  intro B
  filter_upwards [hf B] with a ha
  rw [show -f a - -x = -(f a - x) by ring, orderTop_neg]
  exact ha
theorem ZfJ {s : ℕ} (hs : 0 < s) {f : ℕ → Zas} {x : Zas} (C : ℤ)
    (h : ∀ a : ℕ, ((((s : ℤ) * (2 * (a : ℤ) + 2 - C)) : ℤ) : WithTop ℤ) ≤ (f a - x).orderTop) :
    Near f x := by
  intro B
  filter_upwards [ZfH hs C B] with a ha
  exact ha.trans (h a)
theorem ZfK {H d s α a r l : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α)
    (hl : 0 < l) :
    ((((s : ℤ) * ((α : ℤ) - ZdY d a r)) : ℤ) : WithTop ℤ) ≤
      (ZdX H d s α a r l).orderTop := by
  rw [ZdX, orderTop_mul, ZdW hs hα]
  refine le_trans ?_ (add_le_add_right ZdK _)
  rw [← coe_add, coe_le_coe, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (natCast_nonneg s)
  have hloss := Zea (H := H) (α := 0) (a := a) (r := r) hd l
  have he : ZdL H d α a l = ZdL H d 0 a l + (α : ℤ) * (H + 1) * l := by
    unfold ZdL; push_cast; ring
  rw [he]
  have ha : (α : ℤ) ≤ (α : ℤ) * (H + 1) * l :=
    (le_mul_of_one_le_right (by positivity) (by omega)).trans
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hl))
  linarith
theorem ZfL {H d s α a r : ℕ} (hd : 0 < d) (hs : 0 < s) (hα : 0 < α) :
    ((((s : ℤ) * ((α : ℤ) - ZdY d a r)) : ℤ) : WithTop ℤ) ≤
      (moment H d s α a r hd hs hα - ZdX H d s α a r 0).orderTop := by
  rw [le_orderTop_iff_forall]
  intro z hz
  rw [moment, HahnSeries.coeff_sub, SummableFamily.coeff_hsum]
  rw [finsum_eq_single _ 0]
  · exact sub_self _
  · intro l hl
    exact coeff_eq_zero_of_lt_orderTop
      (hz.trans_le (ZfK hd hs hα (Nat.pos_of_ne_zero hl)))
theorem ZfM {H d s α a r : ℕ} (hs : 0 < s) (hα : 0 < α) :
    ((((s : ℤ) * ((α : ℤ) - ZdY d a r)) : ℤ) : WithTop ℤ) ≤
      (ZdX H d s α a r 0 - qInt s (-(r : ℤ) * a)).orderTop := by
  have hn : 1 - qInt s (α + 2 * a : ℕ) ≠ 0 := Zaz hs (by exact_mod_cast
    (show 0 < α + 2 * a by omega))
  push_cast at hn
  have hw : ZdM H d s α a 0 = 1 := by
    simp [ZdM, ZdL, Zcb, Zat, hn]
  rw [ZdX, hw, one_mul]
  simp only [Nat.mul_zero, Nat.add_zero, ZdF]
  rw [Finset.sum_range_succ']
  simp only [cast_zero, mul_zero, zero_sub, zero_add, add_sub_cancel_right]
  apply ZaC
  intro b _
  rw [Zav, coe_le_coe]
  apply mul_le_mul_of_nonneg_left _ (natCast_nonneg s)
  have h₁ : (0 : ℤ) ≤ (α : ℤ) * b := by positivity
  have h₂ : (0 : ℤ) ≤ (2 * ((b : ℤ) + 1)) * a := by positivity
  have h₃ : (0 : ℤ) ≤ (d : ℤ) * ((r : ℤ) + 1)^2 := by positivity
  simp only [ZdY, Nat.cast_succ]
  linarith
theorem ZfN {H d s : ℕ} (hd : 0 < d) (hs : 0 < s) (a r : ℕ) :
    Near (fun u => moment H d s (2 * u + 2) a r hd hs (by omega)) (qInt s (-(r : ℤ) * a)) := by
  apply ZfJ hs (ZdY d a r)
  intro u
  have hα : 0 < 2 * u + 2 := by omega
  rw [show moment H d s (2 * u + 2) a r hd hs hα - qInt s (-(r : ℤ) * a) =
    (moment H d s (2 * u + 2) a r hd hs (by omega) - ZdX H d s (2 * u + 2) a r 0) +
    (ZdX H d s (2 * u + 2) a r 0 - qInt s (-(r : ℤ) * a)) by ring]
  simpa only [Nat.cast_add, Nat.cast_mul, cast_ofNat] using
    (le_min (ZfL (H := H) (a := a) (r := r) hd hs hα)
      (ZfM (H := H) (d := d) (a := a) (r := r) hs hα)).trans
      min_orderTop_le_orderTop_add
theorem ZfO (s a step : ℕ) :
    ((↑(s * a : ℕ) : ℤ) : WithTop ℤ) ≤ (ZaG s a step - 1).orderTop := by
  have hf (n M : ℕ) (hn : n < s * a) :
      PowerSeries.coeff n (ZaE s a step M) = PowerSeries.coeff n 1 := by
    induction M with
    | zero => simp [ZaE]
    | succ M ih =>
      unfold ZaE at *
      rw [Finset.prod_range_succ, ZaH _ _, ih]
      exact hn.trans_le (Nat.mul_le_mul_left s (Nat.le_add_right _ _))
  rw [le_orderTop_iff_forall]
  intro z hz
  rw [HahnSeries.coeff_sub, sub_eq_zero]
  by_cases hi : z < 0
  · have hh (p : PowerSeries ℚ) : (ofPowerSeries ℤ ℚ p).coeff z = 0 := by
      rw [ofPowerSeries_apply]
      apply embDomain_of_notMem_range
      rintro ⟨n, hn⟩
      change (n : ℤ) = z at hn
      omega
    simpa only [ZaG, map_one] using (hh (ZaF s a step)).trans (hh 1).symm
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
    conv_rhs => rw [← (ofPowerSeries ℤ ℚ).map_one]
    change (ofPowerSeries ℤ ℚ (ZaF s a step)).coeff (n : ℤ) =
      (ofPowerSeries ℤ ℚ 1).coeff (n : ℤ)
    rw [ofPowerSeries_apply_coeff, ofPowerSeries_apply_coeff]
    rw [ZaF, ZaD, coeff_mk]
    exact hf n (n + 1) (by exact_mod_cast (coe_lt_coe.mp hz))
theorem ZfP {s : ℕ} (hs : 0 < s) (shift step : ℕ) :
    Near (fun u => ZaG s (2 * u + 2 + shift) step) 1 := by
  apply ZfJ hs 0
  intro a
  refine (coe_le_coe.mpr ?_).trans (ZfO s _ _)
  push_cast
  exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
theorem ZfQ {s : ℕ} (hs : 0 < s) (a : ℕ) :
    Near (fun u => point s (2 * u + 2) a) (qInt s (-(a : ℤ))) := by
  apply ZfJ hs 0
  intro u
  rw [point, add_sub_cancel_left, Zav, coe_le_coe]
  push_cast
  exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
def ZfR (s a : ℕ) : Zas := qInt s (-(a : ℤ))
theorem ZfS {d s : ℕ} (hs : 0 < s) :
    ZeJ (fun i : Fin d => ZfR s i.val) ≠ 0 := by
  unfold ZeJ
  refine prod_ne_zero_iff.mpr fun i _ => prod_ne_zero_iff.mpr fun j hj => ?_
  have hj' : i.val < j.val := (Finset.mem_filter.mp hj).2
  intro hf
  have he := congrArg HahnSeries.orderTop (sub_eq_zero.mp hf)
  simp only [ZfR, Zav, WithTop.coe_inj] at he
  have hn : (s : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hs)
  have := mul_left_cancel₀ hn he
  omega
theorem ZfT {d s : ℕ} (hs : 0 < s) :
    Near (fun a => ZeR d s (2 * a + 2))
      (ZeJ (fun i : Fin d => ZfR s i.val))⁻¹ := by
  unfold ZeR
  simp only [div_eq_mul_inv]
  rw [← one_mul ((ZeJ (fun i : Fin d => ZfR s i.val))⁻¹)]
  apply Zfz
  · unfold ZeP
    simpa only [Nat.add_assoc, prod_const_one] using ZfD (Finset.range (d + 1))
      (fun r a => (ZaG s (2 * a + 2 + (d + r)) 2)⁻¹) (fun _ => 1)
      (fun r _ => by simpa only [inv_one] using ZfB (ZfP hs (d + r) 2) one_ne_zero)
  · apply ZfB _ (ZfS hs)
    unfold ZeJ
    refine ZfD _ _ _ fun i _ => ZfD _ _ _ fun j _ => ?_
    simpa only [sub_eq_add_neg, ZfR] using Zfy (ZfQ hs j.val) (ZfI (ZfQ hs i.val))
def ZfU (H d s : ℕ) : Matrix (Fin d) (Fin (H + d)) Zas :=
  fun i j => (ZfR s i.val) ^ j.val
def ZfV (H d s : ℕ) (h : State H d) : Zas :=
  (ZeJ (fun i : Fin d => ZfR s i.val))⁻¹ * Zfi (ZfU H d s) h
theorem ZfW {H d s : ℕ} (hd : 0 < d) (hs : 0 < s) (h : State H d) :
    Near (fun a => Zfl H d s (2 * a + 2) hd hs (by omega) h) (ZfV H d s h) := by
  unfold Zfl ZfV Zfi
  apply Zfz (ZfT hs)
  apply Zfz (Zfv _)
  apply ZfE
  intro a r
  let j := (Zbk (Zbe h) r).val
  have he : ZfR s a.val ^ j = qInt s (-(j : ℤ) * a.val) := by
    unfold ZfR
    rw [Zax]
    congr 1
    ring
  change Near (fun u => moment H d s (2 * u + 2) a.val j hd hs (by omega)) (ZfR s a.val ^ j)
  rw [he]
  exact ZfN hd hs a.val j
def ZfX (H d : ℕ) : State H d :=
  ⟨fun _ => ⟨H, Nat.lt_succ_self _⟩, fun _ _ _ => le_rfl⟩
theorem ZfY {H d : ℕ} (i : Fin H) : ZaY (ZfX H d) i = d := by
  simp [ZaY, ZfX, i.isLt]
theorem ZfZ {H d : ℕ} (i : Fin H) :
    ((Zbe (ZfX H d)).val i).val = d + i.val := by
  change ZaY (ZfX H d) i.rev + i.val = _
  rw [ZfY]
theorem Zga {H d s : ℕ} (g : State H d) :
    ZbS s (ZfX H d) g = if g = ZfX H d then (-1 : Zas) ^ (H * d) else 0 := by
  by_cases hg : g = ZfX H d
  · subst g
    rw [if_pos rfl, ZbS, Matrix.det_of_isLowerTriangular]
    · have hd (i : Fin H) : (phi s (ZfX H d)) i ((Zbe (ZfX H d)).val i) =
          (-1 : Zas) ^ d * qInt s (d.choose 2) := by
        rw [phi, ZfZ, ZfY, Polynomial.coeff_X_pow_mul, Zco]
      simp_rw [submatrix_apply, id_eq, hd, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [mul_pow, Zax, ← pow_mul, mul_left_comm, ← Zau, mul_comm d H]
      have he : -(H : ℤ) * d.choose 2 + (d.choose 2 : ℤ) * H = 0 := by ring
      rw [he, Zat, mul_one]
    · intro i j hij
      apply Zdt
      change ((Zbe (ZfX H d)).val i).val < ((Zbe (ZfX H d)).val j).val
      rw [ZfZ, ZfZ]
      exact Nat.add_lt_add_left (show i.val < j.val from hij) d
  · rw [if_neg hg]
    have hex : ∃ i : Fin H, parts g i < d := by
      by_contra! hh
      apply hg
      apply ZcR
      funext i
      change parts g i = ZaY (ZfX H d) i.rev
      rw [ZfY]
      exact le_antisymm (ZcL g i) (hh i)
    obtain ⟨i, hi⟩ := hex
    apply Zdv (i := i)
    change parts g i + i.val < ((Zbe (ZfX H d)).val i).val
    rw [ZfZ]
    omega
theorem Zgb {H d : ℕ} :
    Zbk (Zbe (ZfX H d)) =
      Fin.castLEOrderEmb (Nat.le_add_left d H) := by
  unfold Zbk
  symm
  apply Finset.orderEmbOfFin_unique'
  intro a
  rw [Zbj, Finset.mem_sdiff]
  refine ⟨Finset.mem_univ _, ?_⟩
  intro hh
  obtain ⟨b, _, hb⟩ := mem_image.mp hh
  have he := congrArg val hb
  rw [ZfZ] at he
  change d + b.val = a.val at he
  have := a.isLt
  omega
theorem Zgc {H d s : ℕ} (hs : 0 < s) :
    ZfV H d s (ZfX H d) = (-1 : Zas) ^ (H * d) := by
  unfold ZfV Zfi Zfh
  rw [Zgb]
  have he : (ZfU H d s).submatrix id (Fin.castLEOrderEmb (Nat.le_add_left d H)) =
      Matrix.vandermonde (fun i : Fin d => ZfR s i.val) := rfl
  rw [he, Matrix.det_vandermonde]
  have hprod : (∏ i : Fin d, ∏ j ∈ Ioi i, (ZfR s j.val - ZfR s i.val)) =
      ZeJ (fun i : Fin d => ZfR s i.val) := by
    unfold ZeJ
    congr 1
    funext i
    rw [show Ioi i = Finset.univ.filter (i < ·) by ext j; simp]
  rw [hprod, mul_left_comm, inv_mul_cancel₀ (ZfS hs), mul_one]
  simp [ZfY, Finset.sum_const, nsmul_eq_mul]
def Zgd (H d s : ℕ) (hd : 0 < d) (hs : 0 < s) (a : ℕ) : State H d → Zas :=
  ((ZbS s)⁻¹).mulVec (Zfl H d s (2 * a + 2) hd hs (by omega))
theorem Zge {H d s : ℕ} (hd : 0 < d) (hs : 0 < s) (a : ℕ) :
    Zgd H d s hd hs a = (Zbo s (qInt s (2 * (a : ℤ) + 2))).mulVec
      (Zgd H d s hd hs (a + 1)) := by
  let B := ZbS (H := H) (d := d) s
  change B⁻¹.mulVec (Zfl H d s (2 * a + 2) hd hs (by omega)) =
    (Zbo s (qInt s (2 * (a : ℤ) + 2))).mulVec
      (B⁻¹.mulVec (Zfl H d s (2 * (a + 1) + 2) hd hs (by omega)))
  rw [Zfu hd hs (show 0 < 2 * a + 2 by omega), Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, ← Zdz hs]
  have h : Zfl H d s (2 * a + 2 + 2) hd hs (by omega) =
      Zfl H d s (2 * (a + 1) + 2) hd hs (by omega) := by congr 1
  rw [h]
  simp only [Nat.cast_add, Nat.cast_mul, cast_ofNat, B]
theorem Zgf {f : ℕ → Zas} {x : Zas} (h : Near f x) (n : ℕ) :
    Near (fun a => f a ^ n) (x ^ n) := by
  induction n with
  | zero => simpa using Zfv 1
  | succ n ih => simpa only [pow_succ] using Zfz ih h
theorem Zgg {s : ℕ} (hs : 0 < s) :
    Near (fun a : ℕ => qInt s (2 * (a : ℤ) + 2)) 0 := by
  apply ZfJ hs 0
  intro a
  simp only [sub_zero, Zav, le_refl]
theorem Zgh {H d s : ℕ} (hs : 0 < s) (h g : State H d) :
    Near (fun a : ℕ => Zbo s (qInt s (2 * (a : ℤ) + 2)) h g) (Zbo s 0 h g) := by
  by_cases hv : Zbl h g
  · simp only [Zbo, if_pos hv]
    refine Zfz (Zfz (Zgf (Zgg hs) _) (Zfv _))
      (ZfC _ _ _ fun j _ => Zgf (Zgg hs) j)
  · simpa only [Zbo, if_neg hv] using Zfv 0
theorem Zgi {H d : ℕ} (s : ℕ) (h g : State H d) :
    Zbo s 0 h g = if g = Zbt h then 1 else 0 := by
  have hs : (∑ r ∈ Finset.range (Zbn h g + 1), (0 : Zas) ^ r) = 1 := by
    rw [sum_eq_single 0]
    · simp
    · intro i _ hi
      exact zero_pow hi
    · simp
  by_cases hv : Zbl h g
  · by_cases hsum : ∑ r, Zbm h g r = 0
    · have he := (Zbw h g).mp ⟨hv, hsum⟩
      rw [if_pos he]
      simp only [Zbo, if_pos hv, hsum, pow_zero, one_mul, hs, mul_one,
        Zbv hsum, cast_zero, mul_zero, Finset.sum_const_zero, Zat]
    · have hne : g ≠ Zbt h := fun he => hsum ((Zbw h g).mpr he).2
      simp [Zbo, hv, hne, zero_pow hsum]
  · have hne : g ≠ Zbt h := fun he => hv ((Zbw h g).mpr he).1
    simp [Zbo, hv, hne]
theorem Zgj {ι κ : Type*} [Fintype κ] {F : ℕ → Matrix ι κ Zas}
    {T : Matrix ι κ Zas} {v : ℕ → κ → Zas} {w : κ → Zas}
    (hF : ∀ i j, Near (fun a => F a i j) (T i j)) (hv : ∀ j, Near (fun a => v a j) (w j))
    (i : ι) : Near (fun a => (F a).mulVec (v a) i) (T.mulVec w i) := by
  simp only [mulVec, dotProduct]
  exact ZfC _ _ _ fun j _ => Zfz (hF i j) (hv j)
theorem Zgk {H d : ℕ} (s : ℕ) (v : State H d → Zas)
    (hv : v = (Zbo s 0).mulVec v) (h g : State H d) : v h = v g := by
  let z : State H d → State H d := Zbt
  have he (h' : State H d) : v h' = v (z h') := by
    have hh := congrFun hv h'
    simpa only [mulVec, dotProduct, Zgi, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, z] using hh
  have hz (k : ℕ) (h' : State H d) (i : ℕ) : ZaT (z^[k] h') i = ZaT h' (i + k) := by
    induction k generalizing i with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', show z = @Zbt H d from rfl,
        Zbu, ← show z = @Zbt H d from rfl, ih]; congr 1; omega
  have hi (k : ℕ) (h' : State H d) : v h' = v (z^[k] h') := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (he _)
  have hfin : z^[d] h = z^[d] g := by
    apply ZaS
    intro i
    rw [← ZaU (z^[d] h) i, ← ZaU (z^[d] g) i, hz, hz,
      ZaV _ (by omega), ZaV _ (by omega)]
  exact (hi d h).trans ((congrArg v hfin).trans (hi d g).symm)
theorem Zgl {H d s : ℕ} (hs : 0 < s) :
    ((ZbS s)⁻¹).mulVec (ZfV H d s) (ZfX H d) = 1 := by
  let B := ZbS (H := H) (d := d) s
  let v := B⁻¹.mulVec (ZfV H d s)
  have hB : IsUnit B.det := Zdy hs
  have he : B.mulVec v = ZfV H d s := by
    rw [show v = B⁻¹.mulVec (ZfV H d s) from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hB, Matrix.one_mulVec]
  have ht := congrFun he (ZfX H d)
  change ((B.mulVec v) (ZfX H d)) = _ at ht
  simp only [mulVec, dotProduct, B, Zga, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Zgc hs] at ht
  have hn : (-1 : Zas) ^ (H * d) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  apply mul_left_cancel₀ hn
  exact ht.trans (mul_one _).symm
theorem Zgm {H d s : ℕ} (hd : 0 < d) (hs : 0 < s) :
    ZbO (fun a => ((ZbS s)⁻¹).mulVec
      (Zfl H d s (2 * a + 2) hd hs (by omega))) := by
  let B := ZbS (H := H) (d := d) s
  let v := B⁻¹.mulVec (ZfV H d s)
  let u := Zgd H d s hd hs
  have hu (h : State H d) : Near (fun a => u a h) (v h) :=
    Zgj (F := fun _ => B⁻¹) (fun _ _ => Zfv _)
      (ZfW hd hs) h
  have hv : v = (Zbo s 0).mulVec v := by
    funext h
    apply ZfG (hu h)
    have hh := Zgj (F := fun a => Zbo s (qInt s (2 * (a : ℤ) + 2)))
      (Zgh hs) (v := fun a => u (a + 1)) (fun j => ZfF (hu j)) h
    change Near (fun a => (Zbo s (qInt s (2 * (a : ℤ) + 2))).mulVec
      (Zgd H d s hd hs (a + 1)) h) _ at hh
    simpa only [← Zge hd hs] using hh
  have hv₁ (h : State H d) : v h = 1 :=
    (Zgk s v hv h (ZfX H d)).trans (Zgl hs)
  change ZbO u
  intro N
  have he : ∀ᶠ a : ℕ in Filter.atTop, ∀ h : State H d,
      ((N + 1 : ℤ) : WithTop ℤ) ≤ (u a h - 1).orderTop :=
    Filter.eventually_all.mpr fun h => by simpa only [hv₁ h] using hu h (N + 1)
  obtain ⟨A, hA⟩ := Filter.eventually_atTop.mp he
  exact ⟨A, fun a ha h j hj => coeff_eq_zero_of_lt_orderTop
    ((coe_lt_coe.mpr (by omega : j < N + 1)).trans_le (hA a ha h))⟩
theorem Zgn {H d s : ℕ} (hd : 0 < d) (hs : 0 < s) (a : ℕ) :
    (tail s a : State H d → Zas) = ((ZbS s)⁻¹).mulVec
      (Zfl H d s (2 * a + 2) hd hs (by omega)) := by
  exact funext fun h => (ZbQ hs (Zgd H d s hd hs)
    (fun j g => congrFun (Zge hd hs j) g) (Zgm hd hs) a h).symm
abbrev Zgo (d : ℕ) := Fin (d + 2) × Fin (d + 1)
def Zgp {d : ℕ} (c : Zgo d) : Zad d := (-(c.1.val : ℤ) - 1, c.2)
def Zgq {H d : ℕ} (boundary : Fin (d + 1) → ℕ)
    (f : Zgo d → Fin (H + 1)) (c : Zgo d) : ℕ :=
  let label := (cellOf (Zgp c)).2
  if 0 < label then (f c).val else if -1 ≤ label then boundary c.2 else 0
def Zgr (d : ℕ) : Finset (Finset (Zgo d)) :=
  (Finset.univ : Finset (Zgo d)).powerset.filter fun C =>
    ∀ a ∈ C, ∀ b ∈ C, within (Zgp a) (Zgp b) ∨
      within (Zgp b) (Zgp a)
def Zgs {H d : ℕ} (s : ℕ) (boundary : Fin (d + 1) → ℕ) (h : State H d) : Zas :=
  ∑ f : Zgo d → Fin (H + 1),
    if (∀ c, (cellOf (Zgp c)).2 ≤ 0 → (f c).val = 0) ∧
       (∀ C ∈ Zgr d, (∑ c ∈ C, Zgq boundary f c) ≤ H) ∧
       (∀ r : Fin d, ZaT h r.val =
         ((Zgr d).filter fun C => ∀ c ∈ C, (r.val : ℤ) ≤ Zag (Zgp c)).sup
           fun C => ∑ c ∈ C, Zgq boundary f c) then
      qInt s (∑ c, (cellOf (Zgp c)).2.toNat * (f c).val : ℕ)
    else 0
def Zgt {n : ℕ} (kind : Family) (k : Fin (n + 1) → ℕ) (s : ℕ) :
    State (Zaa k) (rowGap kind n) → Zas := Zgs s (Zac kind k)
def Zgu (d : ℕ) (a : ℤ) : Finset (Zad d) :=
  Finset.univ.image (fun r : Fin (d + 1) => (a, r))
theorem Zgv {d : ℕ} (a : ℤ) (i : Zad d) : i ∈ Zgu d a ↔ i.1 = a := by
  constructor
  · rintro hi
    obtain ⟨r, _, rfl⟩ := mem_image.mp hi
    rfl
  · intro hi
    exact mem_image.mpr ⟨i.2, Finset.mem_univ _, Prod.ext hi.symm rfl⟩
def Zgw {d : ℕ} (S : Finset (Zad d)) (b : ℤ) : Finset (Finset (Zad d)) :=
  S.powerset.filter (fun C => nested C ∧ ∀ i ∈ C, b ≤ Zag i)
theorem Zgx {d : ℕ} (S : Finset (Zad d)) (b : ℤ) (C : Finset (Zad d)) :
    C ∈ Zgw S b ↔ C ⊆ S ∧ nested C ∧ ∀ i ∈ C, b ≤ Zag i := by
  simp only [Zgw, Finset.mem_filter, Finset.mem_powerset]
def Zgy {d : ℕ} (S : Finset (Zad d)) (e : Zad d → ℕ) (b : ℤ) : ℕ :=
  (Zgw S b).sup (fun C => ∑ i ∈ C, e i)
theorem Zgz {d : ℕ} (S : Finset (Zad d)) (e : Zad d → ℕ) (b : ℤ) :
    ∃ C ∈ Zgw S b, Zgy S e b = ∑ i ∈ C, e i := by
  refine Finset.exists_mem_eq_sup _ ⟨∅, ?_⟩ _
  rw [Zgx]
  simp [nested]
theorem ZgA {d : ℕ} (S : Finset (Zad d)) (e : Zad d → ℕ) (b : ℤ)
    (h : ∀ i ∈ S, Zag i < b) : Zgy S e b = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro C hC
  have hc := (Zgx S b C).mp hC
  have he : C = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi =>
    (not_le_of_gt (h i (hc.1 hi))) (hc.2.2 i hi)
  simp [he]
theorem ZgB {d : ℕ} (S : Finset (Zad d)) (e : Zad d → ℕ) (a : ℤ)
    (hold : ∀ i ∈ S, i.1 < a) (r : Fin (d + 1)) :
    Zgy (S ∪ Zgu d a) e (a + r.val) =
      e (a, r) + max (Zgy S e (a + r.val)) (Zgy (S ∪ Zgu d a) e (a + r.val + 1)) := by
  let T := S ∪ Zgu d a
  let p : Zad d := (a, r)
  let b : ℤ := a + r.val
  have hp : p ∈ T := Finset.mem_union_right _ ((Zgv a p).mpr rfl)
  have hleft (q : Zad d) (hq : q ∈ T) : q.1 ≤ a := by
    rcases mem_union.mp hq with hq | hq
    · exact (hold q hq).le
    · rw [(Zgv a q).mp hq]
  change Zgy T e b = e p + max (Zgy S e b) (Zgy T e (b + 1))
  refine le_antisymm (Finset.sup_le fun C hc => ?_) ?_
  · obtain ⟨hsub, hn, hr⟩ := (Zgx T b C).mp hc
    let A := C.erase p
    have hAc : A ⊆ C := Finset.erase_subset p C
    have hstrength (q : Zad d) (hq : q ∈ A) (hqa : q.1 = a) : b + 1 ≤ Zag q := by
      have h := hr q (hAc hq)
      have hneq : q.2.val ≠ r.val := by
        intro he
        apply (mem_erase.mp hq).1
        exact Prod.ext hqa (Fin.ext he)
      change a + r.val ≤ q.1 + q.2.val at h
      change a + r.val + 1 ≤ q.1 + q.2.val
      omega
    have hsum : (∑ i ∈ C, e i) ≤ e p + ∑ i ∈ A, e i := by
      by_cases hpC : p ∈ C
      · have hh := Finset.sum_erase_add C e hpC
        change (∑ i ∈ A, e i) + e p = _ at hh
        omega
      · have he : A = C := Finset.erase_eq_of_notMem hpC
        rw [he]
        omega
    apply hsum.trans
    apply Nat.add_le_add_left
    by_cases he : ∃ q ∈ A, q.1 = a
    · obtain ⟨q, hq, hqa⟩ := he
      apply le_max_of_le_right
      apply le_sup (f := fun C => ∑ i ∈ C, e i)
      refine (Zgx T (b + 1) A).mpr ⟨hAc.trans hsub,
        fun i hi j hj => hn i (hAc hi) j (hAc hj), ?_⟩
      intro x hx
      by_cases hxa : x.1 = a
      · exact hstrength x hx hxa
      · rcases hn x (hAc hx) q (hAc hq) with h | h
        · exact False.elim (hxa ((hleft x (hsub (hAc hx))).antisymm (hqa ▸ h.1)))
        · exact (hstrength q hq hqa).trans h.2
    · apply le_max_of_le_left
      apply le_sup (f := fun C => ∑ i ∈ C, e i)
      refine (Zgx S b A).mpr ⟨?_, fun i hi j hj => hn i (hAc hi) j (hAc hj),
        fun i hi => hr i (hAc hi)⟩
      intro i hi
      rcases mem_union.mp (hsub (hAc hi)) with h | h
      · exact h
      · exact (he ⟨i, hi, (Zgv a i).mp h⟩).elim
  · have insert_bound (C : Finset (Zad d)) (hC : C ∈ Zgw T b) (hpC : p ∉ C) :
        e p + ∑ i ∈ C, e i ≤ Zgy T e b := by
      obtain ⟨hsub, hn, hr⟩ := (Zgx T b C).mp hC
      have hwithin (q : Zad d) (hq : q ∈ C) : within p q := ⟨hleft q (hsub hq), hr q hq⟩
      have hmem : insert p C ∈ Zgw T b := by
        apply (Zgx T b _).mpr
        refine ⟨Finset.insert_subset_iff.mpr ⟨hp, hsub⟩, ?_, ?_⟩
        · intro i hi j hj
          rw [mem_insert] at hi hj
          rcases hi with rfl | hi <;> rcases hj with rfl | hj
          · exact Or.inl ⟨le_rfl, le_rfl⟩
          · exact Or.inl (hwithin j hj)
          · exact Or.inr (hwithin i hi)
          · exact hn i hi j hj
        · intro i hi
          rcases mem_insert.mp hi with rfl | hi
          · exact le_rfl
          · exact hr i hi
      simpa only [sum_insert hpC, Zgy] using
        (le_sup (f := fun C => ∑ i ∈ C, e i) hmem : (∑ i ∈ insert p C, e i) ≤ Zgy T e b)
    rw [← max_add_add_left]
    apply max_le
    · obtain ⟨C, hC, hc⟩ := Zgz S e b
      obtain ⟨hsub, hn, hr⟩ := (Zgx S b C).mp hC
      rw [hc]
      exact insert_bound C ((Zgx T b C).mpr
        ⟨hsub.trans Finset.subset_union_left, hn, hr⟩) (fun h => (lt_irrefl a) (hold p (hsub h)))
    · obtain ⟨C, hC, hc⟩ := Zgz T e (b + 1)
      obtain ⟨hsub, hn, hr⟩ := (Zgx T (b + 1) C).mp hC
      rw [hc]
      exact insert_bound C ((Zgx T b C).mpr
        ⟨hsub, hn, fun i hi => (le_add_of_nonneg_right (by decide : (0 : ℤ) ≤ 1)).trans (hr i hi)⟩)
        (fun h => by have hh := hr p h; change b + 1 ≤ b at hh; omega)
def ZgC {d : ℕ} (e : Zad d → ℕ) (a : ℤ) (r : ℕ) : ℕ :=
  if h : r ≤ d then e (a, ⟨r, lt_succ_of_le h⟩) else 0
theorem ZgD {H d : ℕ} (S : Finset (Zad d)) (e : Zad d → ℕ) (a : ℤ)
    (hold : ∀ i ∈ S, i.1 < a) (h : State H d)
    (hh : ∀ r : Fin d, ZaT h r.val = Zgy S e (a + r.val))
    (r : ℕ) (hr : r ≤ d + 1) :
    Zgy (S ∪ Zgu d a) e (a + r) = Zbp h (ZgC e a) r := by
  have hprev (j : ℕ) : ZaT h j = Zgy S e (a + j) := by
    by_cases hj : j < d
    · exact hh ⟨j, hj⟩
    · rw [ZaV h (Nat.le_of_not_gt hj)]
      symm
      apply ZgA
      intro i hi
      have hi' := hold i hi
      have hlen := i.2.isLt
      change i.1 + i.2.val < a + j
      omega
  induction hr using Nat.decreasingInduction with
  | self =>
    rw [Zbq]
    apply ZgA
    intro i hi
    have hlen := i.2.isLt
    have hle : i.1 ≤ a := by
      rcases mem_union.mp hi with hi | hi
      · exact (hold i hi).le
      · exact ((Zgv a i).mp hi).le
    change i.1 + i.2.val < a + (d + 1 : ℕ)
    omega
  | of_succ r hr ih =>
    have hrd : r ≤ d := Nat.le_of_lt_succ hr
    have he := ZgB S e a hold (⟨r, hr⟩ : Fin (d + 1))
    change Zgy (S ∪ Zgu d a) e (a + r) =
        e (a, ⟨r, hr⟩) + max (Zgy S e (a + r)) (Zgy (S ∪ Zgu d a) e (a + r + 1)) at he
    rw [he, Zbr h (ZgC e a) hrd, hprev r, ZgC, dif_pos hrd]
    simp only [Nat.cast_add, cast_one, ← add_assoc] at ih
    rw [ih]
def ZgE {d : ℕ} (S : Finset (Zad d)) (e : Zad d → ℕ) (H : ℕ) : Prop :=
  ∀ C ⊆ S, nested C → (∑ i ∈ C, e i) ≤ H
theorem ZgF {d H : ℕ} {S : Finset (Zad d)} {e : Zad d → ℕ}
    (h : ZgE S e H) (b : ℤ) : Zgy S e b ≤ H := by
  apply Finset.sup_le
  intro C hC
  obtain ⟨hsub, hn, _⟩ := (Zgx S b C).mp hC
  exact h C hsub hn
theorem ZgG {d H : ℕ} {S : Finset (Zad d)} {e : Zad d → ℕ}
    (a : ℤ) (hold : ∀ i ∈ S, i.1 < a) (hb : ZgE S e H) :
    ZgE (S ∪ Zgu d a) e H ↔ Zgy (S ∪ Zgu d a) e a ≤ H := by
  constructor
  · intro h
    exact ZgF h a
  · intro h C hsub hn
    by_cases hex : ∃ i ∈ C, i.1 = a
    · obtain ⟨i, hi, ha⟩ := hex
      have hright (j : Zad d) (hj : j ∈ C) : a ≤ Zag j := by
        rcases mem_union.mp (hsub hj) with hj' | hj'
        · have hi' : a ≤ Zag i := by unfold Zag; rw [ha]; omega
          rcases hn i hi j hj with h | h
          · exact hi'.trans h.2
          · exact False.elim ((not_le_of_gt (hold j hj')) (ha ▸ h.1))
        · unfold Zag
          rw [(Zgv a j).mp hj']
          omega
      have hm := (Zgx (S ∪ Zgu d a) a C).mpr ⟨hsub, hn, hright⟩
      exact (le_sup (f := fun C => ∑ i ∈ C, e i) hm).trans h
    · apply hb C _ hn
      intro i hi
      rcases mem_union.mp (hsub hi) with hh | hh
      · exact hh
      · exact (hex ⟨i, hi, (Zgv a i).mp hh⟩).elim
theorem ZgH {H d : ℕ} (S : Finset (Zad d)) (e : Zad d → ℕ) (a : ℤ)
    (hold : ∀ i ∈ S, i.1 < a) (hb : ZgE S e H) (h g : State H d)
    (hh : ∀ r : Fin d, ZaT h r.val = Zgy S e (a + r.val)) :
    (Zbl h g ∧ (∀ r : Fin d, ZgC e a (r.val + 1) = Zbm h g r) ∧
      ZgC e a 0 ≤ Zbn h g) ↔
    ZgE (S ∪ Zgu d a) e H ∧
      ∀ r : Fin d, ZaT g r.val = Zgy (S ∪ Zgu d a) e (a + r.val + 1) := by
  rw [Zbs h g _ (fun r hr => dif_neg (not_le_of_gt hr)), ZgG a hold hb]
  have hzero := ZgD S e a hold h hh 0 (Nat.zero_le _)
  rw [cast_zero, add_zero] at hzero
  rw [hzero]
  have hstep (r : Fin d) : Zgy (S ∪ Zgu d a) e (a + r.val + 1) =
      Zbp h (ZgC e a) (r.val + 1) := by
    simpa only [Nat.cast_add, cast_one, add_assoc] using
      ZgD S e a hold h hh (r.val + 1) (Nat.succ_le_succ r.isLt.le)
  simp_rw [hstep]
  unfold Zbp
  rw [Finset.sup_le_iff]
  simp only [Finset.mem_Icc, Nat.zero_le, true_and, Nat.range_succ_eq_Icc_zero]
abbrev Column (H d : ℕ) := Fin (d + 1) → Fin (H + 1)
def ZgI {H K d : ℕ} (h g : State H d) (f : Column K d) : Prop :=
  Zbl h g ∧ (∀ r : Fin d, (f r.succ).val = Zbm h g r) ∧ (f 0).val ≤ Zbn h g
def ZgJ {H d : ℕ} (a : ℕ) (f : Column H d) : ℕ :=
  ∑ r : Fin (d + 1), (2 * a + 2 + r.val) * (f r).val
theorem ZgK {H K d : ℕ} (h g g' : State H d) (f : Column K d)
    (h₁ : ZgI h g f) (h₂ : ZgI h g' f) : g = g' := by
  let z (r : ℕ) := if hr : r ≤ d then (f ⟨r, lt_succ_of_le hr⟩).val else 0
  have hz (r : ℕ) (hr : d < r) : z r = 0 := dif_neg (not_le_of_gt hr)
  have hg (g : State H d) (hleg : ZgI h g f) :=
    have hp (i : Fin d) : z (i.val + 1) = Zbm h g i :=
      (show z (i.val + 1) = (f i.succ).val from dif_pos i.isLt).trans (hleg.2.1 i)
    have h0 : z 0 ≤ Zbn h g := by
      dsimp only [z]
      rw [dif_pos (Nat.zero_le d)]
      rw [show (⟨0, lt_succ_of_le (Nat.zero_le d)⟩ : Fin (d + 1)) = 0 by exact Fin.ext rfl]
      exact hleg.2.2
    ((Zbs h g z hz).mp ⟨hleg.1, hp, h0⟩).2
  apply ZaS
  intro i
  rw [← ZaU, ← ZaU, hg g h₁ i, hg g' h₂ i]
def ZgL {K d : ℕ} (a : ℤ) (f : Column K d) : ℤ :=
  ∑ r : Fin (d + 1), (2 * a + 2 + r.val) * (f r).val
theorem ZgM {H K d s : ℕ} (hK : H ≤ K) (a : ℤ) (h g : State H d) :
    Zbo s (qInt s (2 * a + 2)) h g =
      ∑ f : Column K d, if ZgI h g f then qInt s (ZgL a f) else 0 := by
  rw [Zbz, ← sum_filter]
  by_cases hv : Zbl h g
  · rw [if_pos hv]
    let F (z : ℕ) (hz : z ∈ Finset.range (Zbn h g + 1)) : Column K d :=
      Fin.cases ⟨z, by
        have h₁ := Finset.mem_range.mp hz
        have h₂ : Zbn h g ≤ H := sub_le ..
        omega⟩ (fun i => ⟨Zbm h g i, by
          have h₁ := ZaW g i.val
          simp only [Zbm]
          omega⟩)
    refine sum_bij F ?_ ?_ ?_ ?_
    · intro z hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, fun r => rfl, ?_⟩
      exact Nat.le_of_lt_succ (Finset.mem_range.mp hz)
    · intro z hz z' hz' he
      exact congrArg (fun f : Column K d => (f 0).val) he
    · intro f hf
      have hh := (Finset.mem_filter.mp hf).2
      refine ⟨(f 0).val, Finset.mem_range.mpr (lt_succ_of_le hh.2.2), ?_⟩
      funext r
      induction r using Fin.cases with
      | zero => apply Fin.ext; rfl
      | succ r => exact Fin.ext (hh.2.1 r).symm
    · intro z hz
      congr 1
      rw [ZgL, sum_univ_succ]
      simp only [F, Fin.cases_zero, Fin.cases_succ, val_zero, Nat.add_zero, val_succ,
        Nat.cast_add, Nat.cast_mul, cast_sum, cast_ofNat, cast_zero, add_zero]
      simp_rw [add_mul, sum_add_distrib, ← mul_sum]
      push_cast
      ring
  · rw [if_neg hv]
    symm
    apply sum_eq_zero
    intro f hf
    exact (hv ((Finset.mem_filter.mp hf).2.1)).elim
theorem ZgN {H d s : ℕ} (a : ℤ) (h g : State H d) :
    Zbo s (qInt s (2 * a + 2)) h g =
      ∑ f : Column H d, if ZgI h g f then qInt s (ZgL a f) else 0 :=
  ZgM le_rfl a h g
theorem ZgO {H d s : ℕ} (a : ℕ) (h g : State H d) :
    Zbo s (qInt s (2 * (a : ℤ) + 2)) h g =
      ∑ f : Column H d, if ZgI h g f then qInt s (ZgJ a f) else 0 := by
  rw [ZgN]
  simp only [ZgL, ZgJ, cast_sum, Nat.cast_mul, Nat.cast_add, cast_ofNat]
theorem ZgP {H K d : ℕ} {h g : State H d} {f : Column K d} (l : ℕ)
    (hh : ∀ r < l, ZaT h r = H) (hv : ZgI h g f) (r : Fin (d + 1))
    (hr : r.val < l) : (f r).val = 0 := by
  induction r using Fin.cases with
  | zero =>
    have h0 : ZaT h 0 = H := hh 0 hr
    have hh' := hv.2.2
    rw [Zbn, h0, max_eq_left (ZaW g 0), Nat.sub_self] at hh'
    exact Nat.le_zero.mp hh'
  | succ i =>
    rw [hv.2.1 i, Zbm, hh (i.val + 1) (by simpa only [val_succ] using hr),
      max_eq_left (ZaW g _)]
    exact Nat.sub_eq_zero_of_le (ZaW g _)
theorem ZgQ {d : ℕ} (S : Finset (Zad d)) (e f : Zad d → ℕ)
    (h : ∀ i ∈ S, e i = f i) (b : ℤ) : Zgy S e b = Zgy S f b := by
  unfold Zgy
  apply Finset.sup_congr rfl
  intro C hC
  exact sum_congr rfl fun i hi => h i (((Zgx S b C).mp hC).1 hi)
theorem ZgR {d H : ℕ} (S : Finset (Zad d)) (e f : Zad d → ℕ)
    (h : ∀ i ∈ S, e i = f i) : ZgE S e H ↔ ZgE S f H := by
  constructor <;> intro hb C hC hn
  · rw [← sum_congr (f := e) rfl (fun i hi => h i (hC hi))]
    exact hb C hC hn
  · rw [sum_congr (g := f) rfl (fun i hi => h i (hC hi))]
    exact hb C hC hn
theorem ZgS {d : ℕ} (S : Finset (Zad d)) (e : Zad d → ℕ) :
    Antitone (Zgy S e) := by
  intro a b hab
  apply Finset.sup_le
  intro C hC
  have hh := (Zgx S b C).mp hC
  exact le_sup (f := fun C => ∑ i ∈ C, e i)
    ((Zgx S a C).mpr ⟨hh.1, hh.2.1, fun i hi => hab.trans (hh.2.2 i hi)⟩)
theorem ZgT {d : ℕ} (S : Finset (Zad d)) (e : Zad d → ℕ)
    (p : Zad d) (hp : p ∉ S)
    (hc : ∀ i ∈ S, e i ≠ 0 → within p i) (b : ℤ) :
    Zgy (insert p S) e b = Zgy S e b + if b ≤ Zag p then e p else 0 := by
  apply le_antisymm
  · apply Finset.sup_le
    intro C hC
    obtain ⟨hs, hn, hr⟩ := (Zgx (insert p S) b C).mp hC
    by_cases h : p ∈ C
    · have hd : C.erase p ∈ Zgw S b := by
        refine (Zgx S b _).mpr ⟨?_, ?_, ?_⟩
        · intro i hi
          have hg := mem_erase.mp hi
          exact (mem_insert.mp (hs hg.2)).resolve_left hg.1
        · exact fun i hi j hj => hn i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)
        · exact fun i hi => hr i (mem_of_mem_erase hi)
      rw [if_pos (hr p h), ← Finset.sum_erase_add C e h]
      exact Nat.add_le_add_right (le_sup (f := fun D => ∑ i ∈ D, e i) hd) _
    · have hs' : C ⊆ S := fun i hi => (mem_insert.mp (hs hi)).resolve_left (fun hg => h (hg ▸ hi))
      exact (le_sup (f := fun D => ∑ i ∈ D, e i) ((Zgx S b C).mpr
        ⟨hs', hn, hr⟩)).trans (Nat.le_add_right _ _)
  · obtain ⟨C, hC, hsum⟩ := Zgz S e b
    obtain ⟨hs, hn, hr⟩ := (Zgx S b C).mp hC
    rw [hsum]
    by_cases h : b ≤ Zag p
    · let D := C.filter fun i => e i ≠ 0
      have hd : D ⊆ C := Finset.filter_subset _ _
      have he (i : Zad d) (hi : i ∈ D) : within p i :=
        hc i (hs (hd hi)) (Finset.mem_filter.mp hi).2
      have hmem : insert p D ∈ Zgw (insert p S) b := by
        refine (Zgx _ b _).mpr ⟨Finset.insert_subset_insert p (hd.trans hs), ?_, ?_⟩
        · intro i hi j hj
          rcases mem_insert.mp hi with hip | hiD <;> rcases mem_insert.mp hj with hjp | hjD
          · subst i; subst j; exact Or.inl ⟨le_rfl, le_rfl⟩
          · subst i; exact Or.inl (he _ hjD)
          · subst j; exact Or.inr (he _ hiD)
          · exact hn _ (hd hiD) _ (hd hjD)
        · intro i hi
          rcases mem_insert.mp hi with rfl | hi
          · exact h
          · exact hr _ (hd hi)
      have hd' : (∑ i ∈ D, e i) = ∑ i ∈ C, e i := by
        dsimp only [D]
        rw [sum_filter]
        apply sum_congr rfl
        intro i _
        by_cases hh : e i = 0 <;> simp [hh]
      have hh := le_sup (f := fun D => ∑ i ∈ D, e i) hmem
      rw [sum_insert (fun hm => hp (hs (hd hm))), hd', add_comm] at hh
      exact (if_pos h).symm ▸ hh
    · rw [if_neg h, add_zero]
      exact le_sup (f := fun D => ∑ i ∈ D, e i)
        ((Zgx _ b C).mpr ⟨hs.trans (Finset.subset_insert p S), hn, hr⟩)
theorem ZgU {d H : ℕ} {S : Finset (Zad d)} {e : Zad d → ℕ}
    (he : ∀ b : ℤ, Zgy S e b ≤ H) : ZgE S e H := by
  intro C hs hn
  by_cases h : C.Nonempty
  · let D := C.image Zag
    have hd : D.Nonempty := h.image _
    let b := D.min' hd
    exact (le_sup (f := fun D => ∑ i ∈ D, e i)
      ((Zgx S b C).mpr ⟨hs, hn,
        fun i hi => Finset.min'_le D _ (mem_image_of_mem _ hi)⟩)).trans (he _)
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]
theorem ZgV {d H : ℕ} {S : Finset (Zad d)} {e : Zad d → ℕ}
    (p : Zad d) (hp : p ∉ S) (hc : ∀ i ∈ S, e i ≠ 0 → within p i) :
    ZgE (insert p S) e (H + e p) ↔ ZgE S e H := by
  constructor
  · intro hb
    apply ZgU
    intro b
    let b' := min b (Zag p)
    have hh := ZgF hb b'
    rw [ZgT S e p hp hc, if_pos (min_le_right _ _)] at hh
    exact (ZgS S e (min_le_left _ _)).trans (Nat.le_of_add_le_add_right hh)
  · intro hb
    apply ZgU
    intro b
    rw [ZgT S e p hp hc]
    exact Nat.add_le_add (ZgF hb b) (by split_ifs <;> omega)
def ZgW {d H : ℕ} (S : Finset (Zad d)) (e : Zad d → ℕ) (a : ℤ)
    (h : ZgE S e H) : State H d :=
  ⟨fun r => ⟨Zgy S e (a + r.val), lt_succ_of_le (ZgF h _)⟩,
    fun i j hij => ZgS S e (show a + (i.val : ℤ) ≤ a + j.val from by
      have hle : i.val ≤ j.val := hij
      omega)⟩
theorem ZgX {d H : ℕ} (S : Finset (Zad d)) (e : Zad d → ℕ) (a : ℤ)
    (h : ZgE S e H) (i : Fin d) :
    ZaT (ZgW S e a h) i.val = Zgy S e (a + i.val) := by
  rw [ZaU]
  rfl
def ZgY {d H : ℕ} (a : ℤ) (e : Zad d → ℕ) (f : Column H d) (i : Zad d) : ℕ :=
  if i.1 = a then (f i.2).val else e i
def ZgZ (d : ℕ) (a : ℕ) : ℕ → Finset (Zad d) → Finset (Zad d)
  | 0, S => S
  | n + 1, S => ZgZ d (a + 1) n (S ∪ Zgu d a)
def Zha {d H : ℕ} (a : ℕ) : (n : ℕ) → (Zad d → ℕ) → (Fin n → Column H d) →
    Zad d → ℕ
  | 0, e, _ => e
  | n + 1, e, f => Zha (a + 1) n (ZgY a e (f 0)) (fun j => f j.succ)
theorem Zhb {d : ℕ} (a l : ℕ) (S : Finset (Zad d)) :
    S ⊆ ZgZ d a l S := by
  induction l generalizing a S with
  | zero => exact fun _ h => h
  | succ l ih => exact Finset.subset_union_left.trans (ih (a + 1) _)
theorem Zhc {d H : ℕ} (a l : ℕ) (e : Zad d → ℕ) (f : Fin l → Column H d)
    (i : Zad d) (hi : i.1 < a) : Zha a l e f i = e i := by
  induction l generalizing a e with
  | zero => rfl
  | succ l ih =>
    rw [Zha, ih (a + 1) (ZgY a e (f 0)) (fun j => f j.succ)
      (lt_of_lt_of_le hi (by exact_mod_cast le_succ a))]
    simp [ZgY, ne_of_lt hi]
def Zhd {d H : ℕ} (a l : ℕ) (f : Fin l → Column H d) : ℕ :=
  ∑ j : Fin l, ZgJ (a + j.val) (f j)
theorem Zhe {d H l : ℕ} (a : ℕ) (g : Column H d) (f : Fin l → Column H d) :
    Zhd a (l + 1) (Fin.cons g f) = ZgJ a g + Zhd (a + 1) l f := by
  unfold Zhd
  rw [sum_univ_succ]
  simp only [val_zero, add_zero, Fin.cons_zero, val_succ, Fin.cons_succ]
  congr 1
  exact sum_congr rfl fun i _ => by congr 1; omega
theorem Zhf {d H K : ℕ} (a : ℤ) (S : Finset (Zad d)) (e : Zad d → ℕ)
    (hb : ZgE S e H) (hold : ∀ i ∈ S, i.1 < a) (h g : State H d)
    (hh : ∀ r : Fin d, ZaT h r.val = Zgy S e (a + r.val)) (f : Column K d) :
    ZgI h g f ↔ ZgE (S ∪ Zgu d a) (ZgY a e f) H ∧
      ∀ r : Fin d, ZaT g r.val = Zgy (S ∪ Zgu d a) (ZgY a e f) (a + r.val + 1) := by
  have he (i : Zad d) (hi : i ∈ S) : e i = ZgY a e f i := by
    simp [ZgY, ne_of_lt (hold i hi)]
  have hbb := (ZgR S _ _ he).mp hb
  have hhh (r : Fin d) : ZaT h r.val = Zgy S (ZgY a e f) (a + r.val) :=
    (hh r).trans (ZgQ S _ _ he _)
  have hc (r : Fin (d + 1)) : ZgC (ZgY a e f) a r.val = (f r).val := by
    simp [ZgC, ZgY, Nat.le_of_lt_succ r.isLt]
  have hr (r : Fin d) : ZgC (ZgY a e f) a (r.val + 1) = (f r.succ).val := hc r.succ
  have h0 : ZgC (ZgY a e f) a 0 = (f 0).val := by
    simpa only [val_zero] using hc (0 : Fin (d + 1))
  simpa only [ZgI, hr, h0] using
    ZgH S (ZgY a e f) a hold hbb h g hhh
theorem Zhg {H d : ℕ} (s a l : ℕ) (S : Finset (Zad d)) (e : Zad d → ℕ)
    (hold : ∀ i ∈ S, i.1 < a) (hb : ZgE S e H) (h : State H d)
    (hh : ∀ r : Fin d, ZaT h r.val = Zgy S e ((a : ℤ) + r.val)) :
    ZbG s a l h =
      ∑ f : Fin l → Column H d, if ZgE (ZgZ d a l S) (Zha a l e f) H
        then qInt s (Zhd a l f) else 0 := by
  induction l generalizing a S e h with
  | zero =>
    rw [Fintype.sum_unique]
    simp [ZbG, ZgZ, Zha, Zhd, hb, Zat]
  | succ l ih =>
    rw [ZbG]
    simp_rw [ZgO, sum_mul]
    rw [sum_comm]
    let W (f : Fin (l + 1) → Column H d) :=
      if ZgE (ZgZ d a (l + 1) S) (Zha a (l + 1) e f) H then
        qInt s (Zhd a (l + 1) f) else 0
    have he : (∑ f : Fin (l + 1) → Column H d, W f) =
        ∑ z : Column H d, ∑ f : Fin l → Column H d, W (Fin.cons z f) := by
      calc
        _ = ∑ p : Column H d × (Fin l → Column H d), W (Fin.cons p.1 p.2) :=
          (sum_equiv (Fin.consEquiv (fun _ : Fin (l + 1) => Column H d)) _ W (fun _ => rfl)).symm
        _ = _ := sum_prod_type (fun p : Column H d × (Fin l → Column H d) => W (Fin.cons p.1 p.2))
    change _ = ∑ f, W f
    rw [he]
    apply sum_congr rfl
    intro z _
    let S' := S ∪ Zgu d a
    let e' := ZgY a e z
    have hleft (i : Zad d) (hi : i ∈ S') : i.1 < (a + 1 : ℕ) := by
      rcases mem_union.mp hi with hi | hi
      · have h := hold i hi
        push_cast
        omega
      · have h := (Zgv a i).mp hi
        push_cast
        omega
    have hleg (g : State H d) := Zhf (a : ℤ) S e hb hold h g hh z
    by_cases hb' : ZgE S' e' H
    · let g := ZgW S' e' ((a + 1 : ℕ) : ℤ) hb'
      have hg' (r : Fin d) : ZaT g r.val = Zgy S' e' ((a + 1 : ℕ) + (r.val : ℤ)) :=
        ZgX _ _ _ _ _
      have hg : ZgI h g z := (hleg g).mpr ⟨hb', fun r => by
        simpa only [Nat.cast_add, cast_one, add_right_comm] using hg' r⟩
      rw [sum_eq_single g]
      · rw [if_pos hg, ih (a + 1) S' e' hleft hb' g hg']
        rw [mul_sum]
        apply sum_congr rfl
        intro f _
        simp only [W, ZgZ, Zha, Fin.cons_zero, Fin.cons_succ, Zhe,
          Nat.cast_add, Zau, S', e']
        split_ifs <;> simp
      · intro g' _ hne
        have hn : ¬ ZgI h g' z := fun hg' => hne (ZgK h g' g z hg' hg)
        simp [hn]
      · simp
    · have hl : (∑ g : State H d, (if ZgI h g z then qInt s (ZgJ a z) else 0) *
        ZbG s (a + 1) l g) = 0 := by
        apply sum_eq_zero
        intro g _
        have hn : ¬ ZgI h g z := fun hg => hb' ((hleg g).mp hg).1
        simp [hn]
      rw [hl]
      symm
      apply sum_eq_zero
      intro f _
      have hn : ¬ ZgE (ZgZ d (a + 1) l S') (Zha (a + 1) l e' f) H := by
        intro hbad
        apply hb'
        apply (ZgR S' e' (Zha (a + 1) l e' f)
          (fun i hi => (Zhc (a + 1) l e' f i (hleft i hi)).symm)).mpr
        exact fun C hC hn => hbad C (hC.trans (Zhb (a + 1) l S')) hn
      simpa only [W, ZgZ, Zha, Fin.cons_zero, Fin.cons_succ, S', e', if_neg hn]
theorem Zhh {d : ℕ} (a l : ℕ) (S : Finset (Zad d)) (i : Zad d) :
    i ∈ ZgZ d a l S ↔ i ∈ S ∨ (a : ℤ) ≤ i.1 ∧ i.1 < (a : ℤ) + l := by
  induction l generalizing a S with
  | zero => simp [ZgZ]
  | succ l ih =>
    have h : (i.1 = (a : ℤ) ∨ ((a + 1 : ℕ) : ℤ) ≤ i.1 ∧ i.1 < ((a + 1 : ℕ) : ℤ) + l) ↔
        (a : ℤ) ≤ i.1 ∧ i.1 < (a : ℤ) + (l + 1 : ℕ) := by
      push_cast
      omega
    rw [ZgZ, ih, mem_union, Zgv, or_assoc, h]
theorem Zhi {d H : ℕ} (a l : ℕ) (e : Zad d → ℕ) (f : Fin l → Column H d)
    (i : Zad d) (ha : (a : ℤ) ≤ i.1) (hl : i.1 < (a : ℤ) + l) :
    Zha a l e f i = (f ⟨(i.1 - a).toNat, by omega⟩ i.2).val := by
  induction l generalizing a e with
  | zero => omega
  | succ l ih =>
    by_cases he : i.1 = a
    · have hn : i.1 < (a + 1 : ℕ) := by push_cast; omega
      rw [Zha, Zhc (a + 1) l (ZgY a e (f 0)) (fun j => f j.succ) i hn]
      have he' : (⟨(i.1 - a).toNat, by omega⟩ : Fin (l + 1)) = 0 := Fin.ext (by dsimp; omega)
      simp [ZgY, he, he']
    · have h₁ : ((a + 1 : ℕ) : ℤ) ≤ i.1 := by push_cast; omega
      have h₂ : i.1 < ((a + 1 : ℕ) : ℤ) + l := by push_cast; omega
      have hs := ih (a + 1) (ZgY a e (f 0)) (fun j => f j.succ) h₁ h₂
      rw [Zha, hs]
      congr 3
      apply Fin.ext
      change (i.1 - ((a + 1 : ℕ) : ℤ)).toNat + 1 = (i.1 - (a : ℤ)).toNat
      push_cast at *
      omega
def Zhj (d : ℕ) : Zgo d ↪ Zad d where
  toFun := Zgp
  inj' := by
    intro p q he
    apply Prod.ext
    · apply Fin.ext
      have h := congrArg Prod.fst he
      change -(p.1.val : ℤ) - 1 = -(q.1.val : ℤ) - 1 at h
      omega
    · exact congrArg (fun i : Zad d => i.2) he
def Zhk (d : ℕ) : Finset (Zad d) :=
  Finset.univ.map (Zhj d)
theorem Zhl {d : ℕ} (i : Zad d) :
    i ∈ Zhk d ↔ -((d + 2 : ℕ) : ℤ) ≤ i.1 ∧ i.1 < 0 := by
  constructor
  · intro hi
    obtain ⟨c, _, hc⟩ := mem_map.mp hi
    rw [← hc]
    change -((d + 2 : ℕ) : ℤ) ≤ -(c.1.val : ℤ) - 1 ∧ -(c.1.val : ℤ) - 1 < 0
    have := c.1.isLt
    omega
  · rintro ⟨h₁, h₂⟩
    let c : Zgo d := (⟨(-i.1 - 1).toNat, by omega⟩, i.2)
    refine mem_map.mpr ⟨c, Finset.mem_univ _, Prod.ext ?_ rfl⟩
    change -((((-i.1 - 1).toNat) : ℕ) : ℤ) - 1 = i.1
    omega
def Zhm {H d : ℕ} (boundary : Fin (d + 1) → ℕ)
    (f : Zgo d → Fin (H + 1)) (i : Zad d) : ℕ :=
  if hi : (-i.1 - 1).toNat < d + 2 then Zgq boundary f (⟨(-i.1 - 1).toNat, hi⟩, i.2) else 0
theorem Zhn {H d : ℕ} (boundary : Fin (d + 1) → ℕ) (f : Zgo d → Fin (H + 1))
    (c : Zgo d) : Zhm boundary f (Zhj d c) = Zgq boundary f c := by
  have h : (-(Zhj d c).1 - 1).toNat = c.1.val := by
    change (- (-(c.1.val : ℤ) - 1) - 1).toNat = c.1.val
    omega
  have hc : (-(Zhj d c).1 - 1).toNat < d + 2 := h ▸ c.1.isLt
  rw [Zhm, dif_pos hc]
  congr 1
  apply Prod.ext
  · exact Fin.ext h
  · rfl
theorem Zho {d : ℕ} (C : Finset (Zgo d)) :
    C ∈ Zgr d ↔ nested (C.map (Zhj d)) := by
  simp only [Zgr, Finset.mem_filter, Finset.mem_powerset, subset_univ, true_and]
  constructor
  · intro h i hi j hj
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hi
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hj
    exact h p hp q hq
  · intro h p hp q hq
    exact h _ (Finset.mem_map_of_mem (Zhj d) hp) _ (Finset.mem_map_of_mem (Zhj d) hq)
theorem Zhp {d : ℕ} {C : Finset (Zad d)} (hC : C ⊆ Zhk d) :
    (C.preimage (Zhj d) (Zhj d).injective.injOn).map (Zhj d) = C := by
  ext i
  rw [mem_map]
  exact ⟨fun ⟨c, hc, he⟩ => he ▸ Finset.mem_preimage.mp hc, fun hi => by
    obtain ⟨c, _, hc⟩ := mem_map.mp (hC hi)
    exact ⟨c, Finset.mem_preimage.mpr (hc.symm ▸ hi), hc⟩⟩
theorem Zhq {H d : ℕ} (boundary : Fin (d + 1) → ℕ)
    (f : Zgo d → Fin (H + 1)) :
    ZgE (Zhk d) (Zhm boundary f) H ↔
      ∀ C ∈ Zgr d, (∑ i ∈ C, Zgq boundary f i) ≤ H := by
  constructor
  · intro h C hC
    have hn := (Zho C).mp hC
    have hh := h (C.map (Zhj d)) (Finset.map_subset_map.mpr (subset_univ C)) hn
    simpa only [sum_map, Zhn] using hh
  · intro h C hC hn
    let D := C.preimage (Zhj d) (Zhj d).injective.injOn
    have hD : D.map (Zhj d) = C := Zhp hC
    rw [← hD, sum_map]
    simp_rw [Zhn]
    exact h D ((Zho D).mpr (hD ▸ hn))
theorem Zhr {H d : ℕ} (boundary : Fin (d + 1) → ℕ)
    (f : Zgo d → Fin (H + 1)) (b : ℤ) :
    Zgy (Zhk d) (Zhm boundary f) b =
      ((Zgr d).filter fun C => ∀ i ∈ C, b ≤ Zag (Zgp i)).sup
        (fun C => ∑ i ∈ C, Zgq boundary f i) := by
  let B := (Zgr d).filter fun C => ∀ i ∈ C, b ≤ Zag (Zgp i)
  let e := Zhm boundary f
  change Zgy (Zhk d) e b = B.sup _
  have hm (D : Finset (Zgo d)) :
      D ∈ B ↔ D.map (Zhj d) ∈ Zgw (Zhk d) b := by
    rw [Zgx, Zhk, Finset.map_subset_map]
    simp only [B, Finset.mem_filter, Zho, subset_univ, true_and, Finset.forall_mem_map]
    rfl
  refine le_antisymm (Finset.sup_le fun C hC => ?_) (Finset.sup_le fun C hC => ?_)
  · let D := C.preimage (Zhj d) (Zhj d).injective.injOn
    have hD : D.map (Zhj d) = C := Zhp ((Zgx _ _ _).mp hC).1
    rw [← hD, sum_map]
    simp_rw [e, Zhn]
    exact le_sup (f := fun C => ∑ i ∈ C, Zgq boundary f i) ((hm D).mpr (hD ▸ hC))
  · have h := le_sup (f := fun C => ∑ i ∈ C, e i) ((hm C).mp hC)
    simpa only [sum_map, e, Zhn, Zgy] using h
abbrev Zhs {H d : ℕ} (f : Zgo d → Fin (H + 1)) : Prop :=
  ∀ c, (cellOf (Zgp c)).2 ≤ 0 → (f c).val = 0
def Zht {H d : ℕ} (f : Zgo d → Fin (H + 1)) : ℕ :=
  ∑ c, (cellOf (Zgp c)).2.toNat * (f c).val
theorem Zhu {H d : ℕ} (s l : ℕ) (boundary : Fin (d + 1) → ℕ) :
    (∑ h : State H d, Zgs s boundary h * ZbG s 0 l h) =
      ∑ f : Zgo d → Fin (H + 1), ∑ g : Fin l → Column H d,
        if Zhs f ∧
          ZgE (ZgZ d 0 l (Zhk d)) (Zha 0 l (Zhm boundary f) g) H then
          qInt s (Zht f + Zhd 0 l g : ℕ) else 0 := by
  simp_rw [Zgs, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  let S := Zhk d
  let e := Zhm boundary f
  let G (h : State H d) := ∀ r : Fin d, ZaT h r.val = Zgy S e (r.val : ℤ)
  have hold (i : Zad d) (hi : i ∈ S) : i.1 < (0 : ℕ) := (Zhl i).mp hi |>.2
  have hfilter (h : State H d) : (∀ r : Fin d, ZaT h r.val =
      ((Zgr d).filter fun C => ∀ c ∈ C, (r.val : ℤ) ≤ Zag (Zgp c)).sup
        fun C => ∑ c ∈ C, Zgq boundary f c) ↔ G h := by
    unfold G
    simp only [S, e, Zhr]
  change (∑ h : State H d, (if Zhs f ∧
    (∀ C ∈ Zgr d, (∑ c ∈ C, Zgq boundary f c) ≤ H) ∧ _ then
      qInt s (Zht f) else 0) * ZbG s 0 l h) = _
  simp_rw [← Zhq, hfilter]
  by_cases hc : Zhs f
  · have hc' (P : Prop) : Zhs f ∧ P ↔ P := and_iff_right hc
    by_cases hb : ZgE S e H
    · let h := ZgW S e 0 hb
      have hs (r : Fin d) : ZaT h r.val = Zgy S e (r.val : ℤ) := by
        simpa only [zero_add] using ZgX S e 0 hb r
      have he (g : State H d) : G g ↔ g = h := by
        constructor
        · intro hg
          apply ZaS
          intro r
          rw [← ZaU, ← ZaU, hg r, hs r]
        · rintro rfl
          exact hs
      change (∑ g : State H d, (if Zhs f ∧ ZgE S e H ∧ G g then _ else _) * _) = _
      simp only [hc', hb, true_and, he, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have hself (r : Fin d) : ZaT h r.val = Zgy S e (((0 : ℕ) : ℤ) + r.val) := by
        simpa only [cast_zero, zero_add] using hs r
      rw [Zhg s 0 l S e hold hb h hself, mul_sum]
      apply sum_congr rfl
      intro g _
      rw [Nat.cast_add, Zau]
      split_ifs <;> simp
    · have hneg (g : Fin l → Column H d) :
          ¬ ZgE (ZgZ d 0 l S) (Zha 0 l e g) H := by
        intro hh
        apply hb
        apply (ZgR S _ _ (fun i hi => (Zhc 0 l e g i (hold i hi)).symm)).mpr
        exact fun C hC hN => hh C (hC.trans (Zhb ..)) hN
      change (∑ h : State H d, (if Zhs f ∧ ZgE S e H ∧ G h then _ else _) * _) =
        ∑ g : Fin l → Column H d, if Zhs f ∧ ZgE (ZgZ d 0 l S) (Zha 0 l e g) H
          then _ else _
      simp [hc', hb, hneg]
  · have hh (P : Prop) : ¬ (Zhs f ∧ P) := fun h => hc h.1
    simp only [if_neg (hh _), zero_mul, Finset.sum_const_zero]
abbrev Zhv (d l : ℕ) := Zgo d ⊕ (Fin l × Fin (d + 1))
abbrev Grid (H d l : ℕ) := (Zgo d → Fin (H + 1)) × (Fin l → Column H d)
def Zhw {d l : ℕ} : Zhv d l → Zad d
  | .inl c => Zgp c
  | .inr c => (c.1.val, c.2)
def Zhx {H d l : ℕ} (f : Grid H d l) : Zhv d l → Fin (H + 1)
  | .inl c => f.1 c
  | .inr c => f.2 c.1 c.2
def Zhy {d l : ℕ} (c : Zhv d l) : ℤ := (cellOf (Zhw c)).2
def Zhz {H d l : ℕ} (b : Fin (d + 1) → ℕ) (f : Grid H d l) : Zad d → ℕ :=
  Zha 0 l (Zhm b f.1) f.2
def ZhA (d l : ℕ) : Finset (Zad d) := ZgZ d 0 l (Zhk d)
def ZhB {H d l : ℕ} (f : Grid H d l) : ℕ := Zht f.1 + Zhd 0 l f.2
def ZhC {H d l : ℕ} (b : Fin (d + 1) → ℕ) (f : Grid H d l) : Prop :=
  Zhs f.1 ∧ ZgE (ZhA d l) (Zhz b f) H
theorem ZhD {d l : ℕ} : Injective (@Zhw d l) := by
  rintro (p | p) (q | q) he
  · exact congrArg Sum.inl ((Zhj d).injective he)
  · have hh := congrArg Prod.fst he
    change -(p.1.val : ℤ) - 1 = (q.1.val : ℤ) at hh
    omega
  · have hh := congrArg Prod.fst he
    change (p.1.val : ℤ) = -(q.1.val : ℤ) - 1 at hh
    omega
  · have h := congrArg Prod.fst he
    have hh := congrArg (fun z : Zad d => z.2) he
    change (p.1.val : ℤ) = (q.1.val : ℤ) at h
    exact congrArg Sum.inr (Prod.ext (Fin.ext (by omega)) hh)
theorem ZhE {d l : ℕ} (i : Zad d) :
    i ∈ ZhA d l ↔ i ∈ Set.range (@Zhw d l) := by
  simp only [ZhA, Zhh, cast_zero, zero_add]
  constructor
  · rintro (h | ⟨ha, hl⟩)
    · obtain ⟨c, _, rfl⟩ := mem_map.mp h
      exact ⟨Sum.inl c, rfl⟩
    · exact ⟨Sum.inr (⟨i.1.toNat, by omega⟩, i.2), Prod.ext (toNat_of_nonneg ha) rfl⟩
  · rintro ⟨c | c, rfl⟩
    · exact Or.inl (Finset.mem_map_of_mem (Zhj d) (Finset.mem_univ _))
    · right
      change (0 : ℤ) ≤ c.1.val ∧ (c.1.val : ℤ) < l
      exact ⟨natCast_nonneg _, by exact_mod_cast c.1.isLt⟩
theorem ZhF {d l : ℕ} (i : Zad d) (h : -1 ≤ (cellOf i).2)
    (ht : (cellOf i).2 ≤ l) : i ∈ ZhA d l := by
  rw [ZhA, Zhh, Zhl]
  have hd := i.2.isLt
  simp only [cellOf, Zag] at h ht
  push_cast
  omega
theorem ZhG {d : ℕ} (i : Zad d) :
    (cellOf i).2 % 2 = (i.2.val : ℤ) % 2 := by
  simp only [cellOf, Zag]
  omega
theorem ZhH {H d l : ℕ} (b : Fin (d + 1) → ℕ) (f : Grid H d l) (c : Zhv d l) :
    Zhz b f (Zhw c) =
      if 0 < Zhy c then (Zhx f c).val
      else if -1 ≤ Zhy c then b (Zhw c).2 else 0 := by
  cases c with
  | inl c =>
    change Zha 0 l (Zhm b f.1) f.2 (Zhj d c) = _
    rw [Zhc _ _ _ _ _ (by change -(c.1.val : ℤ) - 1 < 0; omega), Zhn]
    rfl
  | inr c =>
    have hp : 0 < Zhy (Sum.inr c : Zhv d l) := by
      change 0 < (c.1.val : ℤ) + ((c.1.val : ℤ) + c.2.val) + 2
      omega
    rw [if_pos hp]
    change Zha 0 l (Zhm b f.1) f.2 (Zhw (Sum.inr c : Zhv d l)) = _
    rw [Zhi (ha := by change (0 : ℤ) ≤ c.1.val; positivity)
      (hl := by simpa [Zhw] using (show (c.1.val : ℤ) < l by exact_mod_cast c.1.isLt))]
    simp [Zhw, Zhx]
theorem ZhI {H d l : ℕ} (f : Grid H d l) :
    ZhB f = ∑ c : Zhv d l, (Zhy c).toNat * (Zhx f c).val := by
  rw [Fintype.sum_sum_type, sum_prod_type (fun c : Fin l × Fin (d + 1) =>
    (Zhy (Sum.inr c : Zhv d l)).toNat * (Zhx f (Sum.inr c)).val)]
  change Zht f.1 + (∑ i : Fin l, ZgJ (0 + i.val) (f.2 i)) =
    Zht f.1 + ∑ i : Fin l, ∑ j : Fin (d + 1),
      (Zhy (Sum.inr (i, j) : Zhv d l)).toNat * (f.2 i j).val
  congr 1
  apply sum_congr rfl
  intro i _
  unfold ZgJ
  apply sum_congr rfl
  intro j _
  congr 1
  change 2 * (0 + i.val) + 2 + j.val =
    ((i.val : ℤ) + ((i.val : ℤ) + j.val) + 2).toNat
  omega
theorem ZhJ {H d l : ℕ} (f : Grid H d l) :
    Zhs f.1 ↔ ∀ c, Zhy c ≤ 0 → (Zhx f c).val = 0 := by
  refine ⟨fun h c hc => ?_, fun h c hc => h (Sum.inl c) hc⟩
  cases c with
  | inl c => exact h c hc
  | inr c =>
    change (c.1.val : ℤ) + ((c.1.val : ℤ) + c.2.val) + 2 ≤ 0 at hc
    omega
abbrev Port (d N : ℕ) := Fin (d + 1) × Fin N
def ZhK {d N : ℕ} (p : Port d N) : Cell d := (p.1, (p.2.val : ℤ) + 1)
def ZhL {d N : ℕ} (p : Port d N) : Prop := p.1.val % 2 = (p.2.val + 1) % 2
def ZhM {d l : ℕ} (N : ℕ) (c : Zhv d l) : Prop :=
  0 < Zhy c ∧ Zhy c ≤ N
def toPort {d l N : ℕ} (c : Zhv d l) (h : ZhM N c) : Port d N :=
  ((Zhw c).2, ⟨(Zhy c).toNat - 1, by have := h.1; have := h.2; omega⟩)
theorem ZhN {d l N : ℕ} (c : Zhv d l) (h : ZhM N c) :
    ZhK (toPort c h) = cellOf (Zhw c) := by
  apply Prod.ext
  · rfl
  · change (((Zhy c).toNat - 1 : ℕ) : ℤ) + 1 = Zhy c
    have := h.1
    omega
theorem ZhO {d N : ℕ} (p : Port d N) : ZhL p ↔ Zae (ZhK p) := by
  unfold ZhL Zae ZhK
  simp only
  have hp : -1 ≤ (p.2.val : ℤ) + 1 := by omega
  simp only [hp, true_and]
  omega
theorem ZhP {d l N : ℕ} (c : Zhv d l) (h : ZhM N c) :
    ZhL (toPort c h) := by
  rw [ZhO, ZhN]
  exact ⟨by have := h.1; change -1 ≤ Zhy c; omega, ZhG _⟩
theorem ZhQ {d l N : ℕ} (c c' : Zhv d l) (h : ZhM N c) (h' : ZhM N c')
    (he : toPort c h = toPort c' h') : c = c' := by
  apply ZhD
  have hh := congrArg ZhK he
  rw [ZhN, ZhN] at hh
  exact (Zah _).symm.trans ((congrArg Zaf hh).trans (Zah _))
theorem ZhR {d l N : ℕ} (hl : N ≤ l) (p : Port d N) (hp : ZhL p) :
    ∃ (c : Zhv d l) (hc : ZhM N c), toPort c hc = p := by
  let i := Zaf (ZhK p)
  have hi : cellOf i = ZhK p := Zai _ ((ZhO p).mp hp)
  have hlabel : (cellOf i).2 = (p.2.val : ℤ) + 1 := congrArg Prod.snd hi
  have hN : (p.2.val : ℤ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt p.2.isLt
  have hgrid : i ∈ ZhA d l :=
    ZhF i (by rw [hlabel]; omega) (by rw [hlabel]; omega)
  obtain ⟨c, hc⟩ := (ZhE i).mp hgrid
  have h' : ZhM N c := by unfold ZhM Zhy; rw [hc, hlabel]; omega
  refine ⟨c, h', ?_⟩
  have he : ZhK (toPort c h') = ZhK p := (ZhN c h').trans (hc ▸ hi)
  apply Prod.ext
  · exact congrArg (fun z : Cell d => z.1) he
  · apply Fin.ext
    have hh := congrArg (fun z : Cell d => z.2) he
    change ((toPort c h').2.val : ℤ) + 1 = (p.2.val : ℤ) + 1 at hh
    omega
theorem ZhS {H d l : ℕ} (f : Grid H d l) (c : Zhv d l) (hc : 0 < Zhy c) :
    (Zhx f c).val ≤ ZhB f := by
  rw [ZhI]
  exact (Nat.le_mul_of_pos_left _ (by omega)).trans
    (single_le_sum (fun i _ => Nat.zero_le ((Zhy i).toNat * (Zhx f i).val)) (Finset.mem_univ c))
theorem ZhT {H d l N : ℕ} (f : Grid H d l) (hw : ZhB f = N)
    (h : Zhs f.1) (c : Zhv d l) (hc : ¬ZhM N c) : (Zhx f c).val = 0 := by
  by_cases ht : 0 < Zhy c
  · have hn : (N : ℤ) < Zhy c := by unfold ZhM at hc; omega
    by_contra hm
    have hw' : (Zhy c).toNat * (Zhx f c).val ≤ N := by
      rw [← hw, ZhI]
      exact single_le_sum (fun i _ => Nat.zero_le ((Zhy i).toNat * (Zhx f i).val))
        (Finset.mem_univ c)
    have he := Nat.le_mul_of_pos_right (Zhy c).toNat (Nat.pos_of_ne_zero hm)
    omega
  · exact (ZhJ f).mp h c (le_of_not_gt ht)
theorem ZhU {H d l N : ℕ} (hl : N ≤ l) (F : Grid H d l) (f : Zan d N)
    (hF : ∀ c, ¬ ZhM N c → (Zhx F c).val = 0) (hf : ∀ p : Port d N,
      ¬ ZhL p → (f p.1 p.2).val = 0)
    (he : ∀ c (h : ZhM N c), (Zhx F c).val = (f (toPort c h).1 (toPort c h).2).val) :
    ZhB F = weight f := by
  rw [ZhI, weight, ← sum_prod_type (fun p : Port d N => (p.2.val + 1) * (f p.1 p.2).val)]
  have hX : retain (@ZhM d l N) ⊆ Finset.univ := subset_univ _
  have hY : retain (@ZhL d N) ⊆ Finset.univ := subset_univ _
  rw [← sum_subset hX, ← sum_subset hY]
  · refine sum_bij (fun c hc => toPort c ((ZcA _ _).mp hc)) ?_ ?_ ?_ ?_
    · intro c hc
      exact (ZcA _ _).mpr (ZhP c ((ZcA _ _).mp hc))
    · intro c hc c' hc' he
      exact ZhQ c c' _ _ he
    · intro p hp
      obtain ⟨c, hc, he⟩ := ZhR hl p ((ZcA _ _).mp hp)
      exact ⟨c, (ZcA _ _).mpr hc, he⟩
    · intro c hc
      let h := (ZcA _ _).mp hc
      rw [he c h]
      congr 1
      change (Zhy c).toNat = ((Zhy c).toNat - 1) + 1
      have ht := h.1
      omega
  · intro p _ hp
    rw [hf p (fun h => hp ((ZcA _ _).mpr h)), mul_zero]
  · intro c _ hc
    rw [hF c (fun h => hc ((ZcA _ _).mpr h)), mul_zero]
theorem ZhV {d N : ℕ} (b : Fin (d + 1) → ℕ) (f : Zan d N) (p : Port d N) :
    Zao b f (ZhK p) = (f p.1 p.2).val := by
  have hp : (p.2.val : ℤ) + 1 > 0 := by omega
  have h : (((p.2.val : ℤ) + 1).toNat - 1) = p.2.val := by omega
  unfold Zao ZhK
  dsimp only
  rw [if_neg (not_le_of_gt hp), dif_pos (h ▸ p.2.isLt)]
  exact congrArg (fun j : Fin N => (f p.1 j).val) (Fin.ext h)
theorem ZhW {d N : ℕ} (b : Fin (d + 1) → ℕ) (f : Zan d N) (i : Zad d)
    (hi : (N : ℤ) < (cellOf i).2) : Zao b f (cellOf i) = 0 := by
  have hn : ¬ (cellOf i).2 ≤ 0 := by omega
  have hp : ¬ (cellOf i).2.toNat - 1 < N := by omega
  simp only [Zao, if_neg hn, dif_neg hp]
theorem ZhX {H d l N : ℕ} (b : Fin (d + 1) → ℕ) (F : Grid H d l) (f : Zan d N)
    (hl : N ≤ l) (hF : ∀ c, ¬ ZhM N c → (Zhx F c).val = 0)
    (he : ∀ c (h : ZhM N c), (Zhx F c).val = (f (toPort c h).1 (toPort c h).2).val) :
    ZgE (ZhA d l) (Zhz b F) H ↔
      ∀ p, path p → (∑ r, Zao b f (r, p r)) ≤ H := by
  have ha (i : Zad d) (hi : i ∈ ZhA d l) (hu : Zae (cellOf i)) :
      Zhz b F i = Zao b f (cellOf i) := by
    obtain ⟨c, rfl⟩ := (ZhE i).mp hi
    rw [ZhH]
    by_cases hp : 0 < Zhy c
    · by_cases hc : ZhM N c
      · rw [if_pos hp, ← ZhN c hc, ZhV]
        exact he c hc
      · rw [if_pos hp, hF c hc, ZhW]
        unfold ZhM at hc
        change (N : ℤ) < Zhy c
        omega
    · rw [if_neg hp, if_pos (show -1 ≤ Zhy c from hu.1)]
      exact (if_pos (not_lt.mp hp) : Zao b f (cellOf (Zhw c)) = _).symm
  have hz (i : Zad d) (hi : i ∈ ZhA d l) (hu : ¬ Zae (cellOf i)) : Zhz b F i = 0 := by
    obtain ⟨c, rfl⟩ := (ZhE i).mp hi
    rw [ZhH]
    have hb : ¬ -1 ≤ Zhy c := fun h => hu ⟨h, ZhG _⟩
    simp only [if_neg hb, if_neg (show ¬ 0 < Zhy c by omega)]
  have hbig (i : Zad d) (hi : i ∉ ZhA d l) (hu : Zae (cellOf i)) :
      Zao b f (cellOf i) = 0 := by
    apply ZhW
    by_contra! h
    exact hi (ZhF i hu.1 (h.trans (by exact_mod_cast hl)))
  rw [Zam]
  constructor
  · intro h C hn hc
    let D := C ∩ ZhA d l
    have hDC : D ⊆ C := Finset.inter_subset_left
    have hD' : D ⊆ ZhA d l := Finset.inter_subset_right
    have hh := h D hD' (fun i hi j hj => hn i (hDC hi) j (hDC hj))
    have heq : (∑ i ∈ D, Zhz b F i) = ∑ i ∈ D, Zao b f (cellOf i) :=
      sum_congr rfl fun i hi => ha i (hD' hi) (hc i (hDC hi))
    rw [← sum_subset hDC]
    · exact heq ▸ hh
    · intro i hi him
      exact hbig i (fun hii => him (Finset.mem_inter.mpr ⟨hi, hii⟩)) (hc _ hi)
  · intro h C hC hn
    let D := C.filter fun i => Zae (cellOf i)
    have hDC : D ⊆ C := Finset.filter_subset _ _
    have hD (i : Zad d) (hi : i ∈ D) := (Finset.mem_filter.mp hi).2
    have hh := h D (fun i hi j hj => hn i (hDC hi) j (hDC hj)) hD
    have heq : (∑ i ∈ D, Zhz b F i) = ∑ i ∈ D, Zao b f (cellOf i) :=
      sum_congr rfl fun i hi => ha i (hC (hDC hi)) (hD _ hi)
    rw [← sum_subset hDC]
    · exact heq.symm ▸ hh
    · intro i hi hni
      exact hz i (hC hi) (fun hpi => hni (Finset.mem_filter.mpr ⟨hi, hpi⟩))
abbrev ArrOf (H d N : ℕ) (b : Fin (d + 1) → ℕ) :=
  {f : Zan d N // Zap H b f}
abbrev GridOf (H d l N : ℕ) (b : Fin (d + 1) → ℕ) :=
  {f : Grid H d l // ZhC b f ∧ ZhB f = N}
def ZhY {d l N : ℕ} (hl : N ≤ l) (p : Port d N) (hp : ZhL p) : Zhv d l :=
  (ZhR hl p hp).choose
theorem ZhZ {d l N : ℕ} (hl : N ≤ l) (p : Port d N) (hp : ZhL p) :
    ∃ h : ZhM N (ZhY hl p hp), toPort (ZhY hl p hp) h = p :=
  (ZhR hl p hp).choose_spec
def Zia {H d l N : ℕ} {b : Fin (d + 1) → ℕ} (hl : N ≤ l) (F : GridOf H d l N b) :
    Zan d N := fun i j =>
  if hp : ZhL (i, j) then
    ⟨(Zhx F.val (ZhY hl (i, j) hp)).val, by
      obtain ⟨h, _⟩ := ZhZ hl (i, j) hp
      exact lt_succ_of_le ((ZhS F.val _ h.1).trans F.prop.2.le)⟩
  else 0
theorem Zib {H d l N : ℕ} {b : Fin (d + 1) → ℕ} (hl : N ≤ l) (F : GridOf H d l N b)
    (c : Zhv d l) (hc : ZhM N c) :
    (Zia hl F (toPort c hc).1 (toPort c hc).2).val = (Zhx F.val c).val := by
  let p := toPort c hc
  have hp : ZhL p := ZhP c hc
  obtain ⟨h, he⟩ := ZhZ hl p hp
  have hh := ZhQ (ZhY hl p hp) c h hc he
  change (Zia hl F p.1 p.2).val = _
  rw [Zia, dif_pos hp]
  change (Zhx F.val (ZhY hl p hp)).val = _
  rw [hh]
theorem Zic {H d l N : ℕ} {b : Fin (d + 1) → ℕ} (hl : N ≤ l) (F : GridOf H d l N b)
    (p : Port d N) (hp : ¬ ZhL p) :
    (Zia hl F p.1 p.2).val = 0 := by
  unfold Zia
  rw [dif_neg hp]
  rfl
theorem Zid {H d l N : ℕ} {b : Fin (d + 1) → ℕ} (hl : N ≤ l) (F : GridOf H d l N b) :
    Zap H b (Zia hl F) := by
  have off := ZhT F.val F.prop.2 F.prop.1.1
  have good (c) (hc : ZhM N c) := (Zib hl F c hc).symm
  exact ⟨(ZhU hl F.val (Zia hl F) off (Zic hl F) good).symm.trans F.prop.2,
    fun i j hp => Zic hl F (i, j) hp,
    (ZhX b F.val (Zia hl F) hl off good).mp F.prop.1.2⟩
theorem Zie {H d N : ℕ} {b : Fin (d + 1) → ℕ} (f : ArrOf H d N b)
    (p : Port d N) (hp : ZhL p) : (f.val p.1 p.2).val ≤ H := by
  let i := Zaf (ZhK p)
  have he : cellOf i = ZhK p := Zai _ ((ZhO p).mp hp)
  have ht := (Zam (Zao b f.val)).mp f.prop.2.2 {i}
    (by intro a ha b hb; simp only [mem_singleton] at ha hb; subst a; subst b; exact Or.inl ⟨le_rfl, le_rfl⟩)
    (by intro x hx; rw [mem_singleton.mp hx, he]; exact (ZhO p).mp hp)
  simpa only [Finset.sum_singleton, he, ZhV] using ht
def Zif {H d l N : ℕ} {b : Fin (d + 1) → ℕ} (f : ArrOf H d N b)
    (c : Zhv d l) : Fin (H + 1) :=
  if hc : ZhM N c then
    ⟨(f.val (toPort c hc).1 (toPort c hc).2).val,
      lt_succ_of_le (Zie f _ (ZhP c hc))⟩
  else 0
def Zig {H d l N : ℕ} {b : Fin (d + 1) → ℕ} (f : ArrOf H d N b) : Grid H d l :=
  (fun c => Zif (l := l) f (Sum.inl c), fun i j => Zif f (Sum.inr (i, j)))
theorem Zih {H d l N : ℕ} {b : Fin (d + 1) → ℕ} (f : ArrOf H d N b) (c : Zhv d l) :
    Zhx (Zig f) c = Zif f c := by cases c <;> rfl
theorem Zii {H d l N : ℕ} {b : Fin (d + 1) → ℕ} (f : ArrOf H d N b)
    (c : Zhv d l) (hc : ZhM N c) :
    (Zhx (Zig f) c).val = (f.val (toPort c hc).1 (toPort c hc).2).val := by
  rw [Zih, Zif, dif_pos hc]
theorem Zij {H d l N : ℕ} {b : Fin (d + 1) → ℕ} (f : ArrOf H d N b)
    (c : Zhv d l) (hc : ¬ ZhM N c) : (Zhx (Zig f) c).val = 0 := by
  rw [Zih, Zif, dif_neg hc]
  rfl
theorem Zik {H d l N : ℕ} {b : Fin (d + 1) → ℕ} (hl : N ≤ l) (f : ArrOf H d N b) :
    ZhC b (Zig (l := l) f) ∧ ZhB (Zig (l := l) f) = N := by
  refine ⟨⟨(ZhJ _).mpr (fun c hc => Zij f c (fun h => (not_lt_of_ge hc) h.1)), ?_⟩, ?_⟩
  · exact (ZhX b (Zig f) f.val hl (Zij f) (Zii f)).mpr f.prop.2.2
  · exact (ZhU hl (Zig f) f.val (Zij f) (fun p hp => f.prop.2.1 p.1 p.2 hp)
      (Zii f)).trans f.prop.1
theorem Zil {H d l : ℕ} : Injective (@Zhx H d l) := by
  intro F G he
  apply Prod.ext
  · exact funext fun c => congrFun he (Sum.inl c)
  · exact funext fun i => funext fun j => congrFun he (Sum.inr (i, j))
def Zim {H d l N : ℕ} (b : Fin (d + 1) → ℕ) (hl : N ≤ l) :
    GridOf H d l N b ≃ ArrOf H d N b where
  toFun F := ⟨Zia hl F, Zid hl F⟩
  invFun f := ⟨Zig f, Zik hl f⟩
  left_inv F := by
    apply Subtype.ext
    apply Zil
    funext c
    apply Fin.ext
    change (Zhx (Zig ⟨Zia hl F, Zid hl F⟩) c).val = (Zhx F.val c).val
    by_cases h : ZhM N c
    · exact (Zii _ c h).trans (Zib hl F c h)
    · exact (Zij _ c h).trans (ZhT F.val F.prop.2 F.prop.1.1 c h).symm
  right_inv f := by
    apply Subtype.ext
    funext i j
    apply Fin.ext
    let F : GridOf H d l N b := ⟨Zig f, Zik hl f⟩
    let p : Port d N := (i, j)
    change (Zia hl F p.1 p.2).val = _
    by_cases hp : ZhL p
    · obtain ⟨c, hc, he⟩ := ZhR hl p hp
      have hh := (Zib hl F c hc).trans (Zii f c hc)
      rw [he] at hh
      exact hh
    · exact (Zic hl F p hp).trans (f.prop.2.1 i j hp).symm
theorem Zin {H d : ℕ} (s : ℕ) (b : Fin (d + 1) → ℕ) (h : State H d) :
    0 ≤ (Zgs s b h).orderTop := by
  unfold Zgs
  apply ZaC
  intro f _
  split_ifs
  · rw [Zav, ← coe_zero, coe_le_coe]
    positivity
  · simp
def Zio {H d : ℕ} (s l : ℕ) (b : Fin (d + 1) → ℕ) : Zas :=
  ∑ g : Grid H d l, if ZhC b g then qInt s (ZhB g) else 0
theorem Zip {H d : ℕ} (s l : ℕ) (b : Fin (d + 1) → ℕ) :
    (∑ h : State H d, Zgs s b h * ZbG s 0 l h) = Zio (H := H) s l b := by
  unfold Zio
  rw [sum_prod_type, Zhu]
  apply sum_congr rfl
  intro f _
  apply sum_congr rfl
  intro g _
  by_cases h : ZhC b (f, g) <;>
    simp only [ZhC, ZhA, Zhz, ZhB] at h ⊢ <;> simp only [h, if_true, if_false]
theorem Ziq {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∑ x, if p x then (1 : ℚ) else 0) = (Nat.card {x // p x} : ℚ) := by
  rw [← sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
set_option maxHeartbeats 1000000 in
theorem Zir {H d s l : ℕ} (hs : 0 < s) (b : Fin (d + 1) → ℕ) (N : ℕ) :
    (Zio (H := H) s l b).coeff ((s : ℤ) * N) = (Nat.card (GridOf H d l N b) : ℚ) := by
  rw [Zio, coeff_sum]
  have hn : (s : ℤ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hs
  calc
    _ = ∑ f : Grid H d l, if ZhC b f ∧ ZhB f = N then (1 : ℚ) else 0 := by
      apply sum_congr rfl
      intro f _
      by_cases hf : ZhC b f
      · have he : (s : ℤ) * N = (s : ℤ) * ZhB f ↔ ZhB f = N := by
          constructor
          · intro h
            have h' := mul_left_cancel₀ hn h
            exact_mod_cast h'.symm
          · intro h
            rw [h]
        simp only [hf, if_true, true_and, qInt, HahnSeries.coeff_single, he]
      · simp [hf]
    _ = _ := Ziq (fun f : Grid H d l => ZhC b f ∧ ZhB f = N)
theorem Zis {H d s l : ℕ} (b : Fin (d + 1) → ℕ) (z : ℤ)
    (hz : ∀ N : ℕ, z ≠ (s : ℤ) * N) : (Zio (H := H) s l b).coeff z = 0 := by
  rw [Zio, coeff_sum]
  apply sum_eq_zero
  intro f _
  by_cases hf : ZhC b f
  · simp only [if_pos hf, qInt, coeff_single_of_ne (hz _)]
  · simp [hf]
theorem Zit {H d s : ℕ} (hs : 0 < s) (b : Fin (d + 1) → ℕ) :
    ZaN s (fun N => Nat.card (ArrOf H d N b)) =
      ∑ h : State H d, Zgs s b h * tail s 0 h := by
  apply HahnSeries.ext
  funext z
  let l := z.toNat + 1
  have hsmall : z < Zbx s l :=
    (show z ≤ (z.toNat : ℤ) by omega).trans_lt (by
      simpa only [zero_add, l] using ZbM hs 0 z.toNat)
  have ht := ZbF (ι := State H d) (Zgs s b) (tail s 0) (ZbG s 0 l)
    (Zbx s l) (Zin s b)
    (fun h => by simpa only [zero_add] using ZbN hs 0 l h)
  have hcoeff := coeff_eq_zero_of_lt_orderTop ((coe_lt_coe.mpr hsmall).trans_le ht)
  rw [HahnSeries.coeff_sub, sub_eq_zero, Zip] at hcoeff
  rw [hcoeff]
  by_cases hz : z < 0
  · have hw : (ZaN s (fun N => Nat.card (ArrOf H d N b))).coeff z = 0 := by
      change (ofPowerSeries ℤ ℚ _).coeff z = 0
      rw [ofPowerSeries_apply]
      apply embDomain_of_notMem_range
      rintro ⟨N, hN⟩
      change (N : ℤ) = z at hN
      omega
    rw [hw, Zis b z (fun n => ne_of_lt (hz.trans_le (by positivity)))]
  · obtain ⟨M, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hz)
    have hl : l = M + 1 := by simp [l]
    change (ofPowerSeries ℤ ℚ (mk fun m =>
      if s ∣ m then (Nat.card (ArrOf H d (m / s) b) : ℚ) else 0)).coeff (M : ℤ) = _
    rw [ofPowerSeries_apply_coeff, coeff_mk]
    by_cases hdiv : s ∣ M
    · obtain ⟨N, rfl⟩ := hdiv
      rw [if_pos (dvd_mul_right s N), Nat.mul_div_cancel_left N hs, Nat.cast_mul, Zir hs b N]
      have hN : N ≤ l := (Nat.le_mul_of_pos_left N hs).trans (by rw [hl]; omega)
      rw [Nat.card_congr (Zim b hN)]
    · rw [if_neg hdiv, Zis b (M : ℤ)]
      intro N hN
      exact hdiv ⟨N, by exact_mod_cast hN⟩
theorem Ziu {n : ℕ} (kind : Family) (hn : 0 < rowGap kind n)
    (k : Fin (n + 1) → ℕ) (s : ℕ) (hs : 0 < s) :
    ZaN s (Zaq kind k) = ∑ h, Zgt kind k s h * tail s 0 h := by
  exact Zit hs (Zac kind k)
def Ziv {N : ℕ} (m : ℤ) : Fin N → Zas :=
  fun r => if (r.val : ℤ) = m then 1 else 0
def rowU {N : ℕ} (s : ℕ) (R m : ℤ) : Fin N → Zas :=
  if R = -1 then Ziv m - qInt s 1 • Ziv (m + 1)
  else fun r => (∏ j ∈ Finset.range R.toNat, (1 - (PowerSeries.X : PowerSeries Zas) *
    PowerSeries.C (qInt s (-(j : ℤ))))) |> fun p =>
      if m ≤ (r.val : ℤ) then PowerSeries.coeff ((r.val : ℤ) - m).toNat (PowerSeries.invOfUnit p 1)
      else 0
section Reflected
open PowerSeries (C rescale invOfUnit constantCoeff)
def rf (s : ℕ) (e : ℤ) : PowerSeries Zas :=
  1 - C (qInt s e) * PowerSeries.X
def rd (s : ℕ) (R : ℤ) (n : ℕ) : PowerSeries Zas :=
  ∏ j ∈ Finset.range n, rf s (-R - j)
def rk (s : ℕ) (R : ℤ) : PowerSeries Zas :=
  if R = -1 then rf s 1 else invOfUnit (rd s 0 R.toNat) 1
def rg (s : ℕ) (R : ℤ) (m : ℕ) : PowerSeries Zas :=
  PowerSeries.X ^ m * rk s R
theorem Ziw (s : ℕ) (R : ℤ) (n : ℕ) :
    constantCoeff (rd s R n) = 1 := by simp [rd, rf]
theorem rd_inv (s : ℕ) (R : ℤ) (n : ℕ) :
    rd s R n * invOfUnit (rd s R n) 1 = 1 :=
  PowerSeries.mul_invOfUnit _ _ (Ziw s R n)
theorem Zix (s : ℕ) (b e : ℤ) :
    rescale (qInt s b) (rf s e) = rf s (b + e) := by
  have hc : rescale (qInt s b) (C (qInt s e)) = C (qInt s e) := by
    ext n
    cases n <;> simp
  rw [rf, map_sub, map_one, map_mul, hc, rescale_X, ← mul_assoc, ← map_mul,
    ← Zau, add_comm e, rf]
theorem Ziy (s n : ℕ) :
    rescale (qInt s 1) (rd s 0 (n + 1)) = rf s 1 * rd s 0 n := by
  unfold rd
  rw [Finset.prod_range_succ', map_mul, map_prod]
  simp only [Zix, cast_zero, sub_zero, neg_zero, zero_sub, add_zero]
  rw [mul_comm _ (rf s 1)]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  push_cast
  ring
theorem Ziz (s : ℕ) {R : ℤ} (h : 1 ≤ R) :
    rf s 1 * rf s (2 - R) * rescale (qInt s 1) (rk s R) = rk s (R - 2) := by
  have hi := congrArg (rescale (qInt s 1)) (rd_inv s 0 R.toNat)
  rw [map_mul, map_one] at hi
  by_cases hR : R = 1
  · subst R
    change rf s 1 * rf s 1 * rescale (qInt s 1) (invOfUnit (rd s 0 1) 1) = rf s 1
    rw [show (1 : ℤ).toNat = 0 + 1 by decide, Ziy] at hi
    rw [show rd s 0 0 = 1 by simp [rd], mul_one] at hi
    rw [mul_assoc, hi, mul_one]
  · have hn : 2 ≤ R := by omega
    have ht : R.toNat = (R - 2).toNat + 1 + 1 := by omega
    have he : 2 - R = -((R - 2).toNat : ℤ) := by omega
    have hd : rd s 0 ((R - 2).toNat + 1) = rd s 0 (R - 2).toNat * rf s (2 - R) := by
      rw [rd, Finset.prod_range_succ, he]
      simp [rd]
    rw [rk, rk, if_neg (by omega), if_neg (by omega)]
    rw [ht, Ziy, hd] at hi
    have hu := rd_inv s 0 (R - 2).toNat
    calc
      _ = invOfUnit (rd s 0 (R - 2).toNat) 1 *
          ((rf s 1 * (rd s 0 (R - 2).toNat * rf s (2 - R))) *
          rescale (qInt s 1) (invOfUnit (rd s 0 R.toNat) 1)) := by
            calc
              _ = 1 * (rf s 1 * rf s (2 - R) * _) := (one_mul _).symm
              _ = _ := by rw [← hu]; ring
      _ = _ := by rw [← ht] at hi; rw [hi, mul_one]
theorem ZiA {N : ℕ} (s : ℕ) (R : ℤ) (m : ℕ) (r : Fin N) :
    rowU s R (m : ℤ) r = PowerSeries.coeff r.val (rg s R m) := by
  rw [rowU, rg, rk]
  by_cases hR : R = -1
  · rw [if_pos hR, if_pos hR]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Ziv, rf, mul_sub, mul_one,
      map_sub, PowerSeries.coeff_X_pow]
    rw [show PowerSeries.X ^ m * (C (qInt s 1) * PowerSeries.X) =
      C (qInt s 1) * PowerSeries.X ^ (m + 1) by rw [pow_succ]; ring]
    have he : ((r.val : ℤ) = (m : ℤ) + 1) ↔ r.val = m + 1 := by omega
    simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, Nat.cast_inj, he]
  · rw [if_neg hR, if_neg hR, PowerSeries.coeff_X_pow_mul']
    have hd : (∏ j ∈ Finset.range R.toNat,
        (1 - (PowerSeries.X : PowerSeries Zas) * C (qInt s (-(j : ℤ))))) =
        rd s 0 R.toNat := by simp [rd, rf, mul_comm]
    rw [hd]
    simp only [Nat.cast_le, show ((r.val : ℤ) - m).toNat = r.val - m by omega]
theorem ZiB (R m : ℤ) (ss : ℕ) (hR : 1 ≤ R) (hm : 0 < m) :
    C (qInt ss (-1)) * (rf ss 1 * rf ss (2 - R)) *
      rescale (qInt ss 1) (rg ss R m.toNat) =
    C (qInt ss (m - 1)) * (PowerSeries.X * rg ss (R - 2) (m - 1).toNat) := by
  rw [rg, rg, map_mul, map_pow, rescale_X, mul_pow, ← map_pow, Zax,
    one_mul]
  have hc : (m.toNat : ℤ) = m := toNat_of_nonneg hm.le
  have hn : (m - 1).toNat + 1 = m.toNat := by omega
  rw [hc]
  have he : C (qInt ss (-1)) * C (qInt ss m) = C (qInt ss (m - 1)) := by
    rw [← map_mul, ← Zau, show -1 + m = m - 1 by omega]
  calc
    _ = (C (qInt ss (-1)) * C (qInt ss m)) * (PowerSeries.X ^ m.toNat *
        (rf ss 1 * rf ss (2 - R) * rescale (qInt ss 1) (rk ss R))) := by ring
    _ = _ := by rw [he, Ziz ss hR, ← hn, pow_succ]; ring
theorem ZiC (s : ℕ) (R : ℤ) (r : ℕ) (f : PowerSeries Zas)
    (hf : PowerSeries.coeff 0 f = 0) :
    PowerSeries.coeff (r + 1)
      (C (qInt s (-1)) * (rf s 1 * rf s (2 - R)) * rescale (qInt s 1) f) =
    qInt s r * (PowerSeries.coeff (r + 1) f +
      (if r = 0 then 0 else qInt s (1 - R) * PowerSeries.coeff (r - 1) f) -
      (1 + qInt s (1 - R)) * PowerSeries.coeff r f) := by
  let g := rescale (qInt s 1) f
  have hu : qInt s (2 - R) = qInt s 1 * qInt s (1 - R) := by
    rw [← Zau]; congr 1; ring
  rw [show C (qInt s (-1)) * (rf s 1 * rf s (2 - R)) * g =
      C (qInt s (-1)) * g -
        C (1 + qInt s (1 - R)) * (PowerSeries.X * g) +
        C (qInt s (2 - R)) * (PowerSeries.X ^ 2 * g) by
        dsimp [rf]
        rw [map_add, map_one, hu, map_mul]
        have he : qInt s (-1) * qInt s 1 = 1 := by rw [← Zau]; simp [Zat]
        have he' : C (qInt s (-1)) * C (qInt s 1) = 1 := by rw [← map_mul, he, map_one]
        calc
          _ = C (qInt s (-1)) * g -
              C (qInt s (-1)) * C (qInt s 1) *
                (1 + C (qInt s (1 - R))) * (PowerSeries.X * g) +
              C (qInt s (-1)) * C (qInt s 1) *
                (C (qInt s 1) * C (qInt s (1 - R))) * (PowerSeries.X ^ 2 * g) := by ring
          _ = _ := by rw [he', one_mul, one_mul]]
  have hx : PowerSeries.coeff (r + 1) (PowerSeries.X * g) = PowerSeries.coeff r g := by
    simpa only [pow_one] using PowerSeries.coeff_X_pow_mul g 1 r
  rw [map_add, map_sub]
  simp only [PowerSeries.coeff_C_mul, hx, PowerSeries.coeff_X_pow_mul', g,
    PowerSeries.coeff_rescale, Zax, one_mul]
  have hq : qInt s (-1) * qInt s ((r + 1 : ℕ) : ℤ) = qInt s r := by
    rw [← Zau]; congr 1; push_cast; ring
  rw [← mul_assoc, hq]
  by_cases h : r = 0
  · subst r
    simp [hf]
  · rw [if_neg h, if_pos (show 2 ≤ r + 1 by omega)]
    have he : qInt s (2 - R) * qInt s ((r + 1 - 2 : ℕ) : ℤ) =
        qInt s r * qInt s (1 - R) := by
      rw [← Zau, ← Zau]; congr 1; omega
    rw [← mul_assoc (qInt s (2 - R)), he, show r + 1 - 2 = r - 1 by omega]
    ring
theorem ZiD (H d s : ℕ) (R m : ℤ) (hR : 1 ≤ R) (hm : 0 < m)
    (r : ℕ) (hrN : r < H + d) :
    (∑ i : Fin (H + d + 1), rowU s R m i *
      (ZbT s (qInt s (1 - R)) r).coeff i.val) =
      qInt s (m - 1) * PowerSeries.coeff r (rg s (R - 2) (m - 1).toNat) := by
  have hm' : (m.toNat : ℤ) = m := toNat_of_nonneg hm.le
  let f := rg s R m.toNat
  have hr := congrArg (PowerSeries.coeff (r + 1)) (ZiB R m s hR hm)
  have h0 : PowerSeries.coeff 0 f = 0 := by
    simp [f, rg, PowerSeries.coeff_X_pow_mul', show ¬ m.toNat ≤ 0 by omega]
  change PowerSeries.coeff (r + 1)
    (C (qInt s (-1)) * (rf s 1 * rf s (2 - R)) * rescale (qInt s 1) f) = _ at hr
  have hx : PowerSeries.coeff (r + 1) (PowerSeries.X * rg s (R - 2) (m - 1).toNat) =
      PowerSeries.coeff r (rg s (R - 2) (m - 1).toNat) := by
    simpa only [pow_one] using PowerSeries.coeff_X_pow_mul (rg s (R - 2) (m - 1).toNat) 1 r
  rw [ZiC s R r f h0, PowerSeries.coeff_C_mul, hx] at hr
  let W (p : Polynomial Zas) := ∑ i : Fin (H + d + 1),
      PowerSeries.coeff i.val f * p.coeff i.val
  have hwC (a : Zas) (p : Polynomial Zas) : W (Polynomial.C a * p) = a * W p := by
    simp only [W, Polynomial.coeff_C_mul, mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have hwA (p q : Polynomial Zas) : W (p + q) = W p + W q := by
    simp only [W, Polynomial.coeff_add, mul_add, sum_add_distrib]
  have hwS (p q : Polynomial Zas) : W (p - q) = W p - W q := by
    simp only [W, Polynomial.coeff_sub, mul_sub, sum_sub_distrib]
  have hwX (i : ℕ) (hi : i < H + d + 1) :
      W (Polynomial.X ^ i) = PowerSeries.coeff i f := by
    unfold W
    simp only [Polynomial.coeff_X_pow]
    rw [sum_eq_single (⟨i, hi⟩ : Fin (H + d + 1))]
    · simp
    · intro j _ hj
      rw [if_neg (fun he => hj (Fin.ext he)), mul_zero]
    · simp
  have heval (i : Fin (H + d + 1)) : rowU s R m i = PowerSeries.coeff i.val f := by
    rw [← hm']
    exact ZiA s R m.toNat i
  simp_rw [heval]
  change W _ = _
  rw [ZbT, hwC, hwS, hwA, hwX _ (by omega), hwC, hwX _ (by omega)]
  by_cases he : r = 0
  · rw [if_pos he, show W 0 = 0 by simp [W]]
    simpa only [if_pos he] using hr
  · rw [if_neg he, hwC, hwX _ (by omega)]
    simpa only [if_neg he] using hr
def rpoly (s : ℕ) (a : ℕ → ℤ) (n : ℕ) : Polynomial Zas :=
  ∏ j ∈ Finset.range n, (1 - Polynomial.C (qInt s (a j)) * Polynomial.X)
theorem ZiE (c : Zas) :
    (1 - Polynomial.C c * Polynomial.X).natDegree ≤ 1 :=
  Polynomial.natDegree_sub_le_of_le (p := (1 : Polynomial Zas))
    (q := Polynomial.C c * Polynomial.X) (m := 1) (n := 1)
    (by rw [Polynomial.natDegree_one]; omega)
    ((Polynomial.natDegree_C_mul_le _ _).trans_eq Polynomial.natDegree_X)
theorem ZiF (s : ℕ) (a : ℕ → ℤ) (n : ℕ) :
    (rpoly s a n).natDegree ≤ n := by
  induction n with
  | zero => simp [rpoly]
  | succ n ih =>
    unfold rpoly
    rw [Finset.prod_range_succ]
    exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add ih (ZiE _))
theorem ZiG (s : ℕ) (a : ℕ → ℤ) (n : ℕ) :
    (rpoly s a n).reflect n =
      Polynomial.C ((-1 : Zas) ^ n * qInt s (∑ j ∈ Finset.range n, a j)) *
      rpoly s (fun j => -a j) n := by
  have hp (e : ℤ) : (1 - Polynomial.C (qInt s e) * Polynomial.X).reflect 1 =
      Polynomial.C (-qInt s e) * (1 - Polynomial.C (qInt s (-e)) * Polynomial.X) := by
    simp only [Polynomial.reflect_sub, Polynomial.reflect_C_mul, Polynomial.reflect_one_X]
    rw [show (1 : Polynomial Zas).reflect 1 = Polynomial.X by
      simpa using (Polynomial.reflect_C (1 : Zas) 1)]
    have he : -qInt s e * qInt s (-e) = -1 := by rw [neg_mul, ← Zau]; simp [Zat]
    rw [mul_sub, mul_one, ← mul_assoc, ← map_mul, he]
    simp only [map_neg, map_one, neg_one_mul]
    ring
  induction n with
  | zero => simp [rpoly, Zat]
  | succ n ih =>
    have h (b : ℕ → ℤ) : rpoly s b (n + 1) =
        rpoly s b n * (1 - Polynomial.C (qInt s (b n)) * Polynomial.X) := by
      simp only [rpoly, Finset.prod_range_succ]
    rw [h a, h (fun j => -a j), Polynomial.reflect_mul _ _ (ZiF s a n)
      (ZiE _), ih, hp, sum_range_succ, Zau, pow_succ]
    simp only [map_mul, map_neg, map_one]
    ring
theorem ZiH (s : ℕ) (a : ℕ → ℤ) (n : ℕ) :
    (↑(rpoly s a n) : PowerSeries Zas) = ∏ j ∈ Finset.range n, rf s (a j) := by
  have hs (p q : Polynomial Zas) : (↑(p - q) : PowerSeries Zas) = p - (q : PowerSeries Zas) := by
    ext n
    simp only [coeff_coe, map_sub, Polynomial.coeff_sub]
  induction n with
  | zero => simp [rpoly]
  | succ n ih =>
    rw [show rpoly s a (n + 1) =
      rpoly s a n * (1 - Polynomial.C (qInt s (a n)) * Polynomial.X) by
        simp only [rpoly, Finset.prod_range_succ],
      coe_mul, ih, Finset.prod_range_succ]
    simp only [rf, hs, Polynomial.coe_one, coe_mul, Polynomial.coe_C, Polynomial.coe_X]
theorem ZiI (H d s : ℕ) :
    (↑((ZbU H d s).reflect (H + d)) : PowerSeries Zas) =
      C ((-1 : Zas) ^ d * qInt s (d.choose 2 : ℤ)) * rd s 0 d := by
  unfold ZbU
  rw [Polynomial.reflect_mul _ _ (by simp) (Zck _ _),
    Polynomial.reflect_monomial, revAt_le (Nat.le_refl H), Nat.sub_self, pow_zero, one_mul]
  change (↑((rpoly s (fun j => (j : ℤ)) d).reflect d) : PowerSeries Zas) = _
  rw [ZiG]
  have hs : (∑ j ∈ Finset.range d, (j : ℤ)) = (d.choose 2 : ℤ) := by
    rw [← cast_sum, sum_range_id, Nat.choose_two_right]
  simp [hs, ZiH, rd]
theorem ZiJ (s R L : ℕ) :
    rd s 0 (R + L) = rd s 0 R * rd s (R : ℤ) L := by
  simp only [rd, Finset.prod_range_add]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  congr 1
  push_cast
  ring
theorem ZiK (s R L i : ℕ) (hi : i ≤ L) :
    PowerSeries.coeff (L - i) (rd s (R : ℤ) L) =
      ((-1 : Zas) ^ L *
        qInt s (-(R : ℤ) * L - L.choose 2 + (2 * (R : ℤ) + L - 1) * i)) *
        PowerSeries.coeff i (rd s (R : ℤ) L) := by
  let a (j : ℕ) := -(R : ℤ) - j
  let b := 2 * (R : ℤ) + L - 1
  have hr : (↑(rpoly s a L) : PowerSeries Zas) = rd s R L := ZiH s a L
  have hb : (↑(rpoly s (fun j => -a j) L) : PowerSeries Zas) =
      rescale (qInt s b) (rd s R L) := by
    rw [ZiH, ← Finset.prod_range_reflect (fun j => rf s (-a j)) L, rd, map_prod]
    apply Finset.prod_congr rfl
    intro j hj
    rw [Zix, show b + (-(R : ℤ) - j) = -a (L - 1 - j) by
      dsimp [b, a]
      have hj' := Finset.mem_range.mp hj
      push_cast [cast_sub (show L - 1 ≥ j by omega), cast_sub (show L ≥ 1 by omega)]
      ring]
  have he := congrArg (fun p : Polynomial Zas => p.coeff i) (ZiG s a L)
  change ((rpoly s a L).reflect L).coeff i = _ at he
  rw [Polynomial.coeff_reflect, revAt_le hi, Polynomial.coeff_C_mul] at he
  rw [← coeff_coe (rpoly s a L) (L - i),
    ← coeff_coe (rpoly s (fun j => -a j) L) i] at he
  rw [hr, hb, PowerSeries.coeff_rescale, Zax] at he
  have hsum : (∑ j ∈ Finset.range L, a j) = -(R : ℤ) * L - L.choose 2 := by
    have h : (∑ j ∈ Finset.range L, (j : ℤ)) = (L.choose 2 : ℤ) := by
      rw [← cast_sum, sum_range_id, Nat.choose_two_right]
    simp [a, sum_sub_distrib, h, nsmul_eq_mul, mul_comm]
  rw [hsum, ← mul_assoc, mul_assoc ((-1 : Zas) ^ L), ← Zau] at he
  exact he
theorem ZiL (H d s R : ℕ) (hR : R ≤ d) (m : ℤ) (hm : 0 ≤ m) :
    (∑ i : Fin (H + d + 1),
      rowU s (R : ℤ) m i * (ZbU H d s).coeff i.val) =
      ((-1 : Zas) ^ d * qInt s (d.choose 2 : ℤ)) *
        PowerSeries.coeff (H + d) (PowerSeries.X ^ m.toNat * rd s R (d - R)) := by
  let N := H + d
  let f := rg s R m.toNat
  let p := ZbU H d s
  let c := (-1 : Zas) ^ d * qInt s (d.choose 2 : ℤ)
  have hm' : (m.toNat : ℤ) = m := toNat_of_nonneg hm
  have heval (i : Fin (N + 1)) : rowU s R m i = PowerSeries.coeff i.val f := by
    rw [← hm']
    exact ZiA s R m.toNat i
  simp_rw [heval]
  change (∑ i : Fin (N + 1), PowerSeries.coeff i.val f * p.coeff i.val) = _
  calc
    _ = PowerSeries.coeff N (f * (↑(p.reflect N) : PowerSeries Zas)) := by
      rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
        (fun j => PowerSeries.coeff j.1 f * PowerSeries.coeff j.2 (↑(p.reflect N) : PowerSeries Zas)),
        Fin.sum_univ_eq_sum_range (fun i : ℕ => PowerSeries.coeff i f * p.coeff i)]
      apply sum_congr rfl
      intro i hi
      have hi' : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [coeff_coe, Polynomial.coeff_reflect, revAt_le (sub_le _ _),
        Nat.sub_sub_self hi']
    _ = _ := by
      rw [show (↑(p.reflect N) : PowerSeries Zas) = C c * rd s 0 d from ZiI H d s]
      have hp : rd s 0 d = rd s 0 R * rd s R (d - R) := by
        conv_lhs => rw [← Nat.add_sub_of_le hR]
        exact ZiJ s R (d - R)
      have hi : invOfUnit (rd s 0 R) 1 * rd s 0 R = 1 := by rw [mul_comm, rd_inv]
      dsimp [f, rg, rk]
      rw [hp]
      rw [show PowerSeries.X ^ m.toNat * invOfUnit (rd s 0 R) 1 *
          (C c * (rd s 0 R * rd s R (d - R))) =
          C c * ((PowerSeries.X ^ m.toNat * rd s R (d - R)) *
            (invOfUnit (rd s 0 R) 1 * rd s 0 R)) by ring,
        hi, mul_one, PowerSeries.coeff_C_mul]
def ZiM (H d : ℕ) (R : ℤ) : ℤ := 2 * (H : ℤ) + d + R
def rAlpha (H d s : ℕ) (R m : ℤ) : Zas :=
  (-1) ^ ((d : ℤ) - R).toNat * qInt s (((d + R - 1) * (2 * m - ZiM H d R)) / 2)
theorem ZiN (s R L n : ℕ) (h : L < n) :
    PowerSeries.coeff n (rd s (R : ℤ) L) = 0 := by
  have he : (↑(rpoly s (fun j => -(R : ℤ) - j) L) : PowerSeries Zas) = rd s R L :=
    ZiH _ _ _
  rw [← he, coeff_coe]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt ((ZiF _ _ _).trans_lt h)
theorem ZiO (H d s R : ℕ) (hR : R ≤ d) (m : ℤ)
    (hm : 0 ≤ m) (hm' : m ≤ ZiM H d R) :
    PowerSeries.coeff (H + d) (PowerSeries.X ^ m.toNat * rd s R (d - R)) =
      rAlpha H d s R m *
        PowerSeries.coeff (H + d)
          (PowerSeries.X ^ (ZiM H d R - m).toNat * rd s R (d - R)) := by
  let N := H + d
  let L := d - R
  let c := ZiM H d R
  have hc : c = (N : ℤ) + N - L := by dsimp [c, N, L, ZiM]; omega
  change PowerSeries.coeff N (PowerSeries.X ^ m.toNat * rd s R L) =
    rAlpha H d s R m * PowerSeries.coeff N (PowerSeries.X ^ (c - m).toNat * rd s R L)
  simp only [PowerSeries.coeff_X_pow_mul']
  by_cases h₁ : m.toNat ≤ N
  · rw [if_pos h₁]
    by_cases h₂ : (c - m).toNat ≤ N
    · rw [if_pos h₂]
      let i := N - m.toNat
      have hi : i ≤ L := by dsimp [i]; omega
      have he : N - (c - m).toNat = L - i := by dsimp [i]; omega
      rw [he, ZiK s R L i hi]
      have hL : (L : ℤ) = (d : ℤ) - R := by dsimp [L]; omega
      have hI : (i : ℤ) = (N : ℤ) - m := by dsimp [i]; omega
      have h2 := ZdO L
      let v : ℤ := -(R : ℤ) * L - L.choose 2 + (2 * (R : ℤ) + L - 1) * i
      let u : ℤ := (d + R - 1) * (2 * m - c)
      have hv : 2 * v = -u := by
        dsimp [v, u]
        rw [hI, hc]
        nlinarith only [hL, h2, congrArg (fun x : ℤ => x * (2 * m - (N : ℤ) - N + L)) hL]
      have hu : u / 2 + v = 0 := by omega
      have hp : ((d : ℤ) - R).toNat = L := by omega
      change _ = ((-1 : Zas) ^ ((d : ℤ) - R).toNat * qInt s (u / 2)) *
        (((-1 : Zas) ^ L * qInt s v) * PowerSeries.coeff i (rd s R L))
      rw [hp, ← mul_assoc, mul_mul_mul_comm, ← Zau, hu, Zat, mul_one,
        ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    · rw [if_neg h₂, mul_zero, ZiN s R L _ (by omega)]
  · rw [if_neg h₁]
    by_cases h₂ : (c - m).toNat ≤ N
    · rw [if_pos h₂, ZiN s R L _ (by omega), mul_zero]
    · rw [if_neg h₂, mul_zero]
theorem ZiP (H d s : ℕ) (R m : ℤ)
    (hR : 0 ≤ R ∧ R ≤ (d : ℤ)) (hm : 0 ≤ m ∧ m ≤ ZiM H d R) :
    (∑ i : Fin (H + d + 1),
      (rowU s R m i - rAlpha H d s R m * rowU s R (ZiM H d R - m) i) *
      (ZbU H d s).coeff i.val) = 0 := by
  rw [← toNat_of_nonneg hR.1] at hm ⊢
  have h : R.toNat ≤ d := by omega
  simp_rw [sub_mul, sum_sub_distrib, mul_assoc (rAlpha H d s _ _), ← mul_sum,
    ZiL H d s _ h _ hm.1]
  rw [ZiL H d s _ h _ (by omega)]
  rw [ZiO H d s _ h _ hm.1 hm.2]
  ring
theorem ZiQ (H d s : ℕ) (R m : ℤ) (hR : R ≤ (d : ℤ)) :
    rAlpha H d s R m * qInt s (ZiM H d R - m - 1) =
      qInt s (m - 1) * rAlpha H d s (R - 2) (m - 1) := by
  let w := 2 * m - ZiM H d R
  have hw : 2 * (m - 1) - ZiM H d (R - 2) = w := by dsimp [w, ZiM]; ring
  have hp : ((d : ℤ) - (R - 2)).toNat = ((d : ℤ) - R).toNat + 2 := by omega
  have he : ((d + R - 1) * w) / 2 + (ZiM H d R - m - 1) =
      (m - 1) + ((d + (R - 2) - 1) * w) / 2 := by
    rw [show (d + (R - 2) - 1) * w = (d + R - 1) * w - 2 * w by ring]
    dsimp [w]
    omega
  unfold rAlpha
  rw [hw, hp, pow_add, neg_one_sq, mul_one, mul_assoc, ← Zau, he, Zau]
  ring
theorem ZiR {N s : ℕ} (R m : ℤ) (i : Fin N) :
    rowU s R m i.castSucc = rowU s R m i := by
  by_cases h : R = -1 <;> simp only [rowU, h, if_true, if_false, Pi.smul_apply,
    Pi.sub_apply, Ziv, val_castSucc]
end Reflected
def ZiS (H d s : ℕ) (R m : ℤ) : Fin (H + d) → Zas :=
  rowU s R m - rAlpha H d s R m • rowU s R (ZiM H d R - m)
theorem ZiT {H d s : ℕ} (_hs : 0 < s) (R m : ℤ)
    (hR : 1 ≤ R ∧ R ≤ (d : ℤ)) (hm : 0 < m ∧ m < 2 * (H : ℤ) + d + R) :
    vecMul (ZiS H d s R m) (ZbY H d s (qInt s (1 - R))) =
      qInt s (m - 1) • ZiS H d s (R - 2) (m - 1) := by
  funext r
  let N := H + d
  let c := ZiM H d R
  let y := qInt s (1 - R)
  let u (i : Fin (N + 1)) := rowU s R m i - rAlpha H d s R m * rowU s R (c - m) i
  let p := ZbU H d s
  let P := ZbT s y r.val
  let B := ZbV H d s y r.val
  let a := P.coeff N / p.coeff N
  have hc : 0 < c - m := by dsimp [c, ZiM]; omega
  have hp := ZiP H d s R m ⟨by omega, hR.2⟩
    ⟨hm.1.le, by dsimp [ZiM]; omega⟩
  have hz : B.coeff N = 0 :=
    (degree_lt_iff_coeff_zero _ _).mp (Zex y r.isLt) N le_rfl
  have hu (i : Fin N) : u i.castSucc = ZiS H d s R m i := by
    simp only [u, c, ZiS, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ZiR]
  rw [vecMul_apply_eq_sum]
  simp_rw [← hu]
  change (∑ i : Fin N, u i.castSucc * B.coeff i.val) = _
  have h : (∑ i : Fin (N + 1), u i * B.coeff i.val) =
      ∑ i : Fin N, u i.castSucc * B.coeff i.val := by
    rw [Fin.sum_univ_castSucc]
    simp [hz]
  rw [← h]
  have ht (i : ℕ) : B.coeff i = P.coeff i - a * p.coeff i := by
    change (P - Polynomial.C a * p).coeff i = _
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  simp_rw [ht, mul_sub, sum_sub_distrib, mul_left_comm _ a, ← mul_sum]
  change (∑ i : Fin (N + 1), u i * P.coeff i.val) -
    a * (∑ i : Fin (N + 1), u i * p.coeff i.val) = _
  rw [hp, mul_zero, sub_zero]
  simp only [u, sub_mul, sum_sub_distrib, mul_assoc (rAlpha H d s _ _), ← mul_sum, P, y]
  rw [ZiD H d s R m hR.1 hm.1 r.val r.isLt,
    ZiD H d s R (c - m) hR.1 hc r.val r.isLt, ← mul_assoc, ZiQ H d s R m hR.2]
  have hc' : ZiM H d (R - 2) - (m - 1) = c - m - 1 := by dsimp [c, ZiM]; ring
  have hm' : ((m - 1).toNat : ℤ) = m - 1 := by omega
  have hm'' : ((c - m - 1).toNat : ℤ) = c - m - 1 := by omega
  simp only [ZiS, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hc']
  rw [show rowU s (R - 2) (m - 1) r =
    PowerSeries.coeff r.val (rg s (R - 2) (m - 1).toNat) from
      hm' ▸ ZiA s (R - 2) (m - 1).toNat r,
    show rowU s (R - 2) (c - m - 1) r =
    PowerSeries.coeff r.val (rg s (R - 2) (c - m - 1).toNat) from
      hm'' ▸ ZiA s (R - 2) (c - m - 1).toNat r]
  ring
def ZiU {H d : ℕ} (h : State H d) (i : Fin d) : ℕ :=
  i.val + (H - (h.val i).val)
theorem ZiV {H d : ℕ} (h : State H d) (i : Fin d) :
    (Zbk (Zbe h) i).val = ZiU h i := by
  let e : Fin d ↪o Fin (H + d) := OrderEmbedding.ofStrictMono
    (fun j => ⟨ZiU h j, by unfold ZiU; have := j.isLt; omega⟩)
    (fun a b hab => by
      have hh : (h.val b).val ≤ (h.val a).val := h.prop hab.le
      exact Nat.add_lt_add_of_lt_of_le hab (Nat.sub_le_sub_left hh H))
  have he : Zbk (Zbe h) = e := by
    unfold Zbk
    symm
    apply Finset.orderEmbOfFin_unique'
    intro j
    rw [Zbj, Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hj
    obtain ⟨k, _, hk⟩ := mem_image.mp hj
    have hv : ZaY h k.rev + k.val = ZiU h j := congrArg val hk
    have hh : (h.val j).val ≤ H := by have := (h.val j).isLt; omega
    have hr := val_rev k
    have hconj := Zbd h k.rev j
    unfold ZiU at hv
    omega
  rw [he]
  rfl
def ZiW {H d : ℕ} (h : State H d) (R c : ℕ) : State (H + c) d := by
  refine ⟨fun j => ⟨ZaT h j.val + if j.val < R then c else 0, ?_⟩, ?_⟩
  · have hj := (h.val j).isLt
    simp only [ZaT, dif_pos j.isLt]
    change (h.val j).val + _ < _
    split_ifs <;> omega
  · intro i j hij
    have hji : (h.val j).val ≤ (h.val i).val := h.prop hij
    change ZaT h j.val + (if j.val < R then c else 0) ≤
      ZaT h i.val + (if i.val < R then c else 0)
    have hij' : i.val ≤ j.val := hij
    simp only [ZaT, dif_pos i.isLt, dif_pos j.isLt]
    change (h.val j).val + (if j.val < R then c else 0) ≤
      (h.val i).val + (if i.val < R then c else 0)
    split_ifs <;> omega
def ZiX {H d : ℕ} (β : State H d → Zas) (R c : ℕ) : State (H + c) d → Zas :=
  fun g => ∑ h, if ZiW h R c = g then β h else 0
def ZiY {H d : ℕ} (F : Matrix (Fin H) (Fin (H + d)) Zas) : State H d → Zas :=
  fun h => (F.submatrix id (Zbe h).1).det
def ZiZ {H d : ℕ} (F : Matrix (Fin H) (Fin (H + d)) Zas) (s R c : ℕ) :
    Matrix (Fin (H + c)) (Fin (H + c + d)) Zas := fun i j =>
  if hi : i.val < c then rowU s R (R + i.val : ℕ) j
  else if hj : c ≤ j.val then F ⟨i.val - c, by omega⟩ ⟨j.val - c, by omega⟩
  else 0
def Zja (s R m : ℕ) : Polynomial Zas →ₗ[Zas] Zas :=
  Zey (fun i => PowerSeries.coeff i (rg s R m))
theorem Zjb {N s R m : ℕ} (p : Polynomial Zas) (hp : p.degree < N) :
    Zja s R m p = ∑ i : Fin N, rowU s (R : ℤ) (m : ℤ) i * p.coeff i.val := by
  unfold Zja
  rw [Zez _ p hp]
  exact sum_congr rfl (fun i _ => by rw [ZiA, mul_comm])
theorem Zjc (s R m k : ℕ) :
    Zja s R m (Polynomial.X ^ k * newton s R) =
      if m = k + R then (-1 : Zas) ^ R * qInt s (R.choose 2 : ℤ) else 0 := by
  have hp : (ZbU k R s).degree < ((k + R + 1 : ℕ) : WithBot ℕ) := by
    apply (degree_lt_iff_coeff_zero _ _).mpr
    intro i hi
    have hk : k ≤ i := by omega
    rw [ZbU, Polynomial.coeff_X_pow_mul', if_pos hk]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt ((Zck s R).trans_lt (by omega))
  change Zja s R m (ZbU k R s) = _
  rw [Zjb _ hp, ZiL k R s R le_rfl (m : ℤ) (by positivity)]
  simp only [Nat.sub_self, rd, range_zero, prod_empty, mul_one, Int.toNat_natCast,
    PowerSeries.coeff_X_pow]
  by_cases h : m = k + R
  · simp only [if_pos h, if_pos h.symm, mul_one]
  · simp only [if_neg h, if_neg (Ne.symm h), mul_zero]
theorem Zjd (s R m k : ℕ) (p : Polynomial Zas)
    (hm : m < k + R) : Zja s R m (Polynomial.X ^ k * newton s R * p) = 0 := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  rw [mul_sum, map_sum]
  apply sum_eq_zero
  intro i _
  rw [show Polynomial.X ^ k * newton s R * (Polynomial.C (p.coeff i) * Polynomial.X ^ i) =
      Polynomial.C (p.coeff i) * (Polynomial.X ^ (k + i) * newton s R) by rw [pow_add]; ring,
    ← Polynomial.smul_eq_C_mul, map_smul, Zjc, if_neg (by omega), smul_zero]
theorem Zje (s R m j a : ℕ) (ha : R < a) (hm : m < j + 1 + R) :
    Zja s R m (Polynomial.X ^ j * ZbR s a) = 0 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = R + b + 1 := ⟨a - R - 1, by omega⟩
  rw [Zcq]
  let Q : Polynomial Zas := ∏ l ∈ Finset.range b,
    (1 - Polynomial.C (qInt s (R + l : ℕ)) * Polynomial.X)
  have hQ : newton s (R + b) = newton s R * Q := by
    simp only [newton, Q, Finset.prod_range_add]
  rw [hQ, show Polynomial.X ^ j *
      -(Polynomial.C (qInt s (R + b : ℕ)) * Polynomial.X * (newton s R * Q)) =
      Polynomial.X ^ (j + 1) * newton s R * (-Polynomial.C (qInt s (R + b : ℕ)) * Q) by
        rw [pow_succ]; ring]
  exact Zjd _ _ _ _ _ hm
theorem Zjf {H d s : ℕ} (F : Matrix (Fin H) (Fin (H + d)) Zas)
    (g : State H d) :
    vecMul (ZiY F) (ZbS s) g =
      qInt s (-(H : ℤ) * d.choose 2) * (F * (phi s g).transpose).det := by
  rw [vecMul_apply_eq_sum, ZaQ, mul_sum]
  symm
  let e := ofBijective (@Zbe H d) Zbi
  refine sum_bij (fun f hf => e.symm ⟨f, (Finset.mem_filter.mp hf).2⟩) ?_ ?_ ?_ ?_
  · simp
  · intro a ha b hb he
    exact congrArg Subtype.val (e.symm.injective he)
  · intro h _
    exact ⟨(Zbe h).val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Zbe h).prop⟩,
      e.symm_apply_apply h⟩
  · intro f hf
    have he : (Zbe (e.symm ⟨f, (Finset.mem_filter.mp hf).2⟩)).val = f :=
      congrArg Subtype.val (e.apply_symm_apply ⟨f, (Finset.mem_filter.mp hf).2⟩)
    rw [show ((phi s g).transpose.submatrix f id) =
      ((phi s g).submatrix id f).transpose by rfl, det_transpose, ZiY, ZbS, he]
    ring
theorem Zjg {H d : ℕ} (h : State H d) (R c : ℕ) (j : Fin d) :
    ((ZiW h R c).val j).val = (h.val j).val + if j.val < R then c else 0 := by
  simp [ZiW, ZaT, dif_pos j.isLt]
theorem Zjh {H d : ℕ} (R c : ℕ) :
    Injective (fun h : State H d => ZiW h R c) := by
  intro h g he
  apply ZaS
  intro j
  have hh := congrArg (fun h : State (H + c) d => (h.val j).val) he
  simpa only [Zjg, Nat.add_right_cancel_iff] using hh
theorem Zji {H d R c : ℕ} (hR : R ≤ d) (h : State H d)
    (hh : ∀ j : Fin d, j.val < R → (h.val j).val = H) (i : Fin (H + c)) :
    parts (ZiW h R c) i = if hi : c ≤ i.val then parts h ⟨i.val - c, by have := i.isLt; omega⟩ else R := by
  have hi := i.isLt
  unfold parts
  split_ifs with hci
  · apply Zbc (d := d) (ZaZ _ _) (ZaZ _ _)
    intro j
    rw [Zbd, Zbd, Zjg]
    have hz : i.rev.val = (⟨i.val - c, by omega⟩ : Fin H).rev.val := by
      rw [val_rev, val_rev]
      change H + c - (i.val + 1) = H - (i.val - c + 1)
      omega
    rw [hz]
    by_cases hj : j.val < R
    · rw [if_pos hj, hh j hj]
      exact iff_of_true (by have := (⟨i.val - c, by omega⟩ : Fin H).rev.isLt; omega)
        (⟨i.val - c, by omega⟩ : Fin H).rev.isLt
    · simp [hj]
  · apply Zbc (d := d) (ZaZ _ _) hR
    intro j
    rw [Zbd, Zjg]
    by_cases hj : j.val < R
    · rw [if_pos hj, hh j hj]
      exact iff_of_true i.rev.isLt hj
    · rw [if_neg hj, Nat.add_zero]
      have hrev : H ≤ i.rev.val := by rw [val_rev]; omega
      have hj' := (h.val j).isLt
      exact iff_of_false (by omega) hj
theorem Zjj {H d R c : ℕ} (g : State (H + c) d)
    (hg : ∀ i : Fin (H + c), R ≤ parts g i)
    (hg' : ∀ i : Fin (H + c), i.val < c → parts g i = R) :
    ∃ h : State H d, (∀ j : Fin d, j.val < R → (h.val j).val = H) ∧ ZiW h R c = g := by
  have h₁ (j : Fin d) (hj : j.val < R) : (g.val j).val = H + c := by
    apply Zbc (d := H + c) (by have := (g.val j).isLt; omega) le_rfl
    intro i
    have h := hg i.rev
    change R ≤ ZaY g i.rev.rev at h
    rw [Fin.rev_rev] at h
    exact iff_of_true ((Zbd g i j).mp (hj.trans_le h)) i.isLt
  have h₂ (j : Fin d) (hj : R ≤ j.val) : (g.val j).val ≤ H := by
    by_contra! hh
    let i : Fin (H + c) := ⟨H, by have := (g.val j).isLt; omega⟩
    have hi : i.rev.val < c := by
      change H + c - (H + 1) < c
      have := i.isLt
      change H < H + c at this
      omega
    have hc := hg' i.rev hi
    change ZaY g i.rev.rev = R at hc
    rw [Fin.rev_rev] at hc
    have h := (Zbd g i j).mpr hh
    omega
  let h : State H d := ⟨fun j => ⟨min H (g.val j).val, by omega⟩,
    fun i j hij => min_le_min_left H (g.prop hij)⟩
  refine ⟨h, fun j hj => by change min H (g.val j).val = H; rw [h₁ j hj]; omega, ?_⟩
  apply ZaS
  intro j
  rw [Zjg]
  change min H (g.val j).val + (if j.val < R then c else 0) = _
  by_cases hj : j.val < R
  · rw [if_pos hj, h₁ j hj]; omega
  · rw [if_neg hj, add_zero, min_eq_right (h₂ j (Nat.le_of_not_gt hj))]
theorem Zjk {N s R m : ℕ} (i : Fin N) (hi : i.val < m) :
    rowU s (R : ℤ) (m : ℤ) i = 0 := by
  rw [ZiA, rg, PowerSeries.coeff_X_pow_mul', if_neg (not_le_of_gt hi)]
theorem Zjl {N s R m : ℕ} (i : Fin N) (hi : i.val = m) :
    rowU s (R : ℤ) (m : ℤ) i = 1 := by
  rw [ZiA, rg, hi, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, rk, if_neg (by omega),
    PowerSeries.constantCoeff_invOfUnit]
  rfl
theorem Zjm {H d s R c : ℕ} {F : Matrix (Fin H) (Fin (H + d)) Zas}
    (hF : ∀ i j, j.val < R → F i j = 0)
    (i : Fin (H + c)) (j : Fin (H + c + d)) (hj : j.val < R) : ZiZ F s R c i j = 0 := by
  unfold ZiZ
  split_ifs with hi hc
  · exact Zjk j (by omega)
  · exact hF _ _ (by dsimp; omega)
  · rfl
theorem Zjn {H d s R c : ℕ} (F : Matrix (Fin H) (Fin (H + d)) Zas)
    (g : State (H + c) d) (i j : Fin (H + c)) (hi : i.val < c) :
    (ZiZ F s R c * (phi s g).transpose) i j =
      Zja s R (R + i.val) (Polynomial.X ^ j.val * ZbR s (parts g j)) := by
  let p : Polynomial Zas := Polynomial.X ^ j.val * ZbR s (parts g j)
  have hp : p.degree < ((H + c + d : ℕ) : WithBot ℕ) := by
    apply Polynomial.degree_le_natDegree.trans_lt
    apply WithBot.coe_lt_coe.mpr
    apply Polynomial.natDegree_mul_le.trans_lt
    rw [Polynomial.natDegree_X_pow]
    have := j.isLt
    have := ZcL g j
    have := Zcn s (parts g j)
    change j.val + (ZbR s (parts g j)).natDegree < H + c + d
    omega
  rw [Zjb _ hp, mul_apply]
  simp only [ZiZ, dif_pos hi, transpose_apply]
  rfl
theorem Zjo {H d s R c : ℕ} {F : Matrix (Fin H) (Fin (H + d)) Zas}
    (hF : ∀ i j, j.val < R → F i j = 0) (g : State (H + c) d)
    (hb : ¬(∀ i, R ≤ parts g i) ∨ ¬(∀ i : Fin (H + c), i.val < c → parts g i ≤ R)) :
    (ZiZ F s R c * (phi s g).transpose).det = 0 := by
  let M := ZiZ F s R c * (phi s g).transpose
  rcases hb with h | h
  · push Not at h
    obtain ⟨i, hi⟩ := h
    let j : Fin (H + c) := ⟨0, by have := i.isLt; omega⟩
    have hlow : parts g j < R := (ZcK g (show j ≤ i from Nat.zero_le i.val)).trans_lt hi
    apply Matrix.det_eq_zero_of_column_eq_zero j
    intro i
    rw [mul_apply]
    apply sum_eq_zero
    intro k _
    by_cases hk : k.val < R
    · rw [Zjm hF i k hk, zero_mul]
    · rw [transpose_apply, Zdt g j k (by change parts g j + 0 < k.val; omega),
        mul_zero]
  · push Not at h
    obtain ⟨j, hj, hR⟩ := h
    have hc : 0 < c := by omega
    have hn : c ≤ H + c := by omega
    rw [Matrix.det_apply']
    apply sum_eq_zero
    intro σ _
    have hex : ∃ k : Fin (H + c), c - 1 ≤ k.val ∧ (σ k).val < c := by
      by_contra! hh
      let f (i : Fin c) : Fin (c - 1) :=
        ⟨(σ.symm (Fin.castLE hn i)).val, by
          apply Nat.lt_of_not_ge
          intro hi
          have h' := hh _ hi
          rw [Equiv.apply_symm_apply] at h'
          exact (not_le_of_gt i.isLt) h'⟩
      have hfin := Fintype.card_le_of_injective f (fun i j he => by
        have h' : Fin.castLE hn i = Fin.castLE hn j :=
          σ.symm.injective (Fin.ext (congrArg (fun k : Fin (c - 1) => k.val) he))
        exact Fin.ext (congrArg (fun k : Fin (H + c) => k.val) h'))
      simp only [Fintype.card_fin] at hfin
      omega
    obtain ⟨k, hk, hi⟩ := hex
    have hg : R < parts g k := hR.trans_le (ZcK g (by show j.val ≤ k.val; omega))
    have hz : M (σ k) k = 0 := by
      rw [show M (σ k) k = _ from Zjn F g (σ k) k hi,
        Zje s R (R + (σ k).val) k.val (parts g k) hg (by omega)]
    rw [prod_eq_zero (f := fun i => M (σ i) i) (Finset.mem_univ k) hz, mul_zero]
theorem Zjp {H d s R c : ℕ} {F : Matrix (Fin H) (Fin (H + d)) Zas}
    (hR : R ≤ d) (hF : ∀ i j, j.val < R → F i j = 0) (h : State H d)
    (hh : ∀ i : Fin d, i.val < R → (h.val i).val = H) :
    (ZiZ F s R c * (phi s (ZiW h R c)).transpose).det =
      ((-1 : Zas) ^ (c * R) * qInt s ((c : ℤ) * R.choose 2)) * (F * (phi s h).transpose).det := by
  let g := ZiW h R c
  let K := ZiZ F s R c * (phi s g).transpose
  let L := F * (phi s h).transpose
  let e : Fin c ⊕ Fin H ≃ Fin (H + c) := finSumFinEquiv.trans (finCongr (Nat.add_comm c H))
  let f : Fin c ⊕ Fin (H + d) ≃ Fin (H + c + d) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let l (i : Fin c) := e (Sum.inl i)
  let r (i : Fin H) := e (Sum.inr i)
  have hl (i : Fin c) : (l i).val = i.val := rfl
  have hr (i : Fin H) : (r i).val = c + i.val := rfl
  have hfl (i : Fin c) : (f (Sum.inl i)).val = i.val := rfl
  have hfr (i : Fin (H + d)) : (f (Sum.inr i)).val = c + i.val := rfl
  have hleft (j : Fin c) : parts g (l j) = R := by
    rw [Zji hR h hh, dif_neg (by rw [hl]; exact Nat.not_le_of_lt j.isLt)]
  have hright (j : Fin H) : parts g (r j) = parts h j := by
    rw [Zji hR h hh, dif_pos (by rw [hr]; omega)]
    congr 1
    apply Fin.ext
    change (r j).val - c = j.val
    rw [hr]
    omega
  have hsmall (j : Fin c) (k : Fin (H + c + d)) (hk : R + j.val < k.val) :
      phi s g (l j) k = 0 := by
    apply Zdt
    change parts g (l j) + (l j).val < k.val
    rw [hleft, hl]
    exact hk
  have hshift (i : Fin H) (j : Fin (H + d)) :
      phi s g (r i) (f (Sum.inr j)) = phi s h i j := by
    unfold phi
    change ((Polynomial.X : Polynomial Zas) ^ (r i).val * ZbR s (parts g (r i))).coeff
      (f (Sum.inr j)).val = _
    rw [hright, hr, hfr, pow_add, mul_assoc, Nat.add_comm c j.val, Polynomial.coeff_X_pow_mul]
    rfl
  have hFst (i : Fin H) (j : Fin c) : ZiZ F s R c (r i) (f (Sum.inl j)) = 0 := by
    unfold ZiZ
    rw [dif_neg (by rw [hr]; omega), dif_neg (by rw [hfl]; exact Nat.not_le_of_lt j.isLt)]
  have hFsh (i : Fin H) (j : Fin (H + d)) : ZiZ F s R c (r i) (f (Sum.inr j)) = F i j := by
    unfold ZiZ
    rw [dif_neg (by rw [hr]; omega), dif_pos (by rw [hfr]; omega)]
    congr 2 <;> simp [hr, hfr]
  have h21 (i : Fin H) (j : Fin c) : K (r i) (l j) = 0 := by
    simp only [K, mul_apply, transpose_apply]
    apply sum_eq_zero
    intro k _
    by_cases hk : k.val < R + c
    · have hi : ¬(r i).val < c := by rw [hr]; omega
      unfold ZiZ
      rw [dif_neg hi]
      split_ifs with h
      · rw [hF _ _ (by dsimp; omega), zero_mul]
      · rw [zero_mul]
    · rw [hsmall j k (by have := j.isLt; omega), mul_zero]
  have h22 (i j : Fin H) : K (r i) (r j) = L i j := by
    simp only [K, L, mul_apply, transpose_apply]
    rw [← sum_comp f, Fintype.sum_sum_type]
    simp only [comp_apply, hFst, zero_mul, Finset.sum_const_zero, zero_add, hFsh, hshift]
  let A := K.submatrix l l
  let B := K.submatrix l r
  have htri : A.IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    change K (l i) (l j) = 0
    simp only [K, mul_apply, transpose_apply]
    apply sum_eq_zero
    intro k _
    by_cases hk : k.val < R + i.val
    · rw [ZiZ, dif_pos (by rw [hl]; exact i.isLt), Zjk k (by rwa [hl]), zero_mul]
    · rw [hsmall j k (by change j.val < i.val at hij; omega), mul_zero]
  have hdiag (i : Fin c) : A i i = (-1 : Zas) ^ R * qInt s (R.choose 2 : ℤ) := by
    let p : Fin (H + c + d) := ⟨R + i.val, by have := i.isLt; omega⟩
    change K (l i) (l i) = _
    simp only [K, mul_apply, transpose_apply]
    rw [sum_eq_single p]
    · rw [ZiZ, dif_pos (by rw [hl]; exact i.isLt), Zjl p (by rw [hl]), one_mul]
      unfold phi
      change ((Polynomial.X : Polynomial Zas) ^ (l i).val * ZbR s (parts g (l i))).coeff p.val = _
      rw [hleft, hl, show p.val = R + i.val from rfl, Polynomial.coeff_X_pow_mul, Zco]
    · intro k _ hk
      rcases lt_or_gt_of_ne (fun he : k.val = p.val => hk (Fin.ext he)) with hv | hv
      · rw [ZiZ, dif_pos (by rw [hl]; exact i.isLt), Zjk k (by rwa [hl]), zero_mul]
      · rw [hsmall i k hv, mul_zero]
    · simp
  have he : K.submatrix e e = fromBlocks A B 0 L := by
    apply Matrix.ext
    intro i j
    cases i <;> cases j
    · rfl
    · rfl
    · exact h21 _ _
    · exact h22 _ _
  change K.det = _
  rw [← Matrix.det_submatrix_equiv_self e, he, Matrix.det_fromBlocks_zero₂₁,
    A.det_of_isUpperTriangular htri]
  simp_rw [hdiag]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul, Zax]
  dsimp only [L]
  ring
theorem Zjq {H d s : ℕ} (hs : 0 < s) (R c : ℕ) (hR : R ≤ d)
    (β : State H d → Zas) (F : Matrix (Fin H) (Fin (H + d)) Zas) (γ : Zas)
    (hb : ∀ h, β h ≠ 0 → ∀ j : Fin d, j.val < R → ZaT h j.val = H)
    (hF : ∀ (i : Fin H) (j : Fin (H + d)), j.val < R → F i j = 0)
    (hβ : vecMul β (ZbS (H := H) (d := d) s)⁻¹ = γ • ZiY F) :
    vecMul (ZiX β R c) (ZbS (H := H + c) (d := d) s)⁻¹ =
      (γ * ((-1 : Zas) ^ (c * R)) * qInt s ((c : ℤ) * ((d.choose 2 : ℤ) - R.choose 2))) •
        ZiY (ZiZ F s R c) := by
  let B := ZbS (H := H) (d := d) s
  let C := ZbS (H := H + c) (d := d) s
  let a := (-1 : Zas) ^ (c * R)
  let p := (c : ℤ) * ((d.choose 2 : ℤ) - R.choose 2)
  let G := ZiZ F s R c
  have hB : IsUnit B.det := Zdy hs
  have hC : IsUnit C.det := Zdy hs
  have hp := congrArg (fun v => vecMul v B) hβ
  change vecMul (vecMul β B⁻¹) B = vecMul (γ • ZiY F) B at hp
  rw [vecMul_vecMul, Matrix.nonsing_inv_mul B hB, Matrix.vecMul_one, Matrix.smul_vecMul] at hp
  have hold (h : State H d) : β h =
      γ * (qInt s (-(H : ℤ) * d.choose 2) * (F * (phi s h).transpose).det) := by
    simpa only [Pi.smul_apply, smul_eq_mul, B, Zjf] using congrFun hp h
  have hnew : ZiX β R c = (γ * a * qInt s p) • vecMul (ZiY G) C := by
    funext g
    simp only [Pi.smul_apply, smul_eq_mul, G, C, Zjf]
    by_cases hg : (∀ i, R ≤ parts g i) ∧ (∀ i : Fin (H + c), i.val < c → parts g i ≤ R)
    · obtain ⟨h, hh, he⟩ := Zjj g hg.1 (fun i hi => (hg.2 i hi).antisymm (hg.1 i))
      subst g
      unfold ZiX
      rw [sum_eq_single h]
      · rw [if_pos rfl, hold, Zjp hR hF h hh]
        have ht : a * a = 1 := by simp [a, ← mul_pow]
        have hq : qInt s p * qInt s (-(H + c : ℤ) * d.choose 2) *
            qInt s ((c : ℤ) * R.choose 2) = qInt s (-(H : ℤ) * d.choose 2) := by
          rw [← Zau, ← Zau]
          congr 1
          dsimp [p]
          ring
        calc
          _ = γ * (a * a) * (qInt s p * qInt s (-(H + c : ℤ) * d.choose 2) *
              qInt s ((c : ℤ) * R.choose 2)) * (F * (phi s h).transpose).det := by rw [ht, hq]; ring
          _ = _ := by dsimp [a]; ring
      · intro k _ hk
        exact if_neg (fun he => hk (Zjh R c he))
      · simp
    · rw [Zjo hF g (not_and_or.mp hg), mul_zero, mul_zero]
      unfold ZiX
      apply sum_eq_zero
      intro h _
      by_cases he : ZiW h R c = g
      · rw [if_pos he]
        by_contra! hz
        have hh (j : Fin d) (hj : j.val < R) : (h.val j).val = H := by
          simpa only [ZaT, dif_pos j.isLt] using hb h hz j hj
        apply hg
        rw [← he]
        refine ⟨?_, ?_⟩
        · intro i
          rw [Zji hR h hh]
          split_ifs with hi
          · by_contra! hbad
            let j : Fin d := ⟨parts h ⟨i.val - c, by have := i.isLt; omega⟩, by omega⟩
            have hj : j.val < R := hbad
            have hx := (Zbd h (⟨i.val - c, by have := i.isLt; omega⟩ : Fin H).rev j).mpr
              (by rw [hh j hj]; exact Fin.isLt _)
            exact (lt_irrefl _) hx
          · exact le_rfl
        · intro i hi
          rw [Zji hR h hh, dif_neg (not_le_of_gt hi)]
      · exact if_neg he
  change vecMul (ZiX β R c) C⁻¹ = (γ * a * qInt s p) • ZiY G
  rw [hnew, Matrix.smul_vecMul, vecMul_vecMul, Matrix.mul_nonsing_inv C hC, Matrix.vecMul_one]
theorem Zjr {H d : ℕ} (F : Matrix (Fin H) (Fin (H + d)) Zas)
    (s : ℕ) (y : Zas) :
    vecMul (ZiY F) (gauge s y) =
      (((-1 : Zas) ^ H) * qInt s (-(H.choose 2 : ℤ))) •
        ZiY (F * ZbY H d s y) := by
  funext h
  rw [vecMul_apply_eq_sum]
  change (∑ g : State H d, ZiY F g *
      (((-1 : Zas) ^ H) * qInt s (-(H.choose 2 : ℤ)) * ZbZ (ZbY H d s y) g h)) = _
  have he : F * ZbY H d s y = F * (ZbY H d s y).transpose.transpose := by rw [Matrix.transpose_transpose]
  simp only [Pi.smul_apply, smul_eq_mul, ZiY]
  rw [he, Zcy, mul_sum]
  apply sum_congr rfl
  intro g _
  have hc : ZbZ (ZbY H d s y) g h = ZbZ (ZbY H d s y).transpose h g := by
    unfold ZbZ
    rw [show (ZbY H d s y).transpose.submatrix (Zbe h).val (Zbe g).val =
        ((ZbY H d s y).submatrix (Zbe g).val (Zbe h).val).transpose from rfl,
      det_transpose]
  rw [hc]
  ring
theorem Zjs {H d s : ℕ} (hs : 0 < s) (y γ : Zas)
    (β : State H d → Zas) (F : Matrix (Fin H) (Fin (H + d)) Zas)
    (hβ : vecMul β (ZbS s)⁻¹ = γ • ZiY F) :
    vecMul (vecMul β (Zbo s y)) (ZbS s)⁻¹ =
      (γ * ((-1 : Zas) ^ H) * qInt s (-(H.choose 2 : ℤ))) •
        ZiY (F * ZbY H d s y) := by
  rw [vecMul_vecMul, Zdz hs, ← vecMul_vecMul, hβ, Matrix.smul_vecMul,
    Zjr, smul_smul, mul_assoc]
theorem Zjt {d H : ℕ} {S : Finset (Zad d)} {e : Zad d → ℕ}
    (p : Zad d) (hp : p ∉ S) (hc : ∀ i ∈ S, e i ≠ 0 → within p i)
    (hb : ZgE S e H) (a : ℤ) (R : ℕ) (hr : Zag p = a + R - 1) :
    ZgW (insert p S) e a ((ZgV p hp hc).mpr hb) =
      ZiW (ZgW S e a hb) R (e p) := by
  apply ZaS
  intro j
  rw [Zjg]
  change Zgy (insert p S) e (a + j.val) =
    Zgy S e (a + j.val) + if j.val < R then e p else 0
  rw [ZgT S e p hp hc]
  exact congrArg (Zgy S e (a + j.val) + ·) (if_congr (by rw [hr]; omega) rfl rfl)
def Zju {H d : ℕ} (s : ℕ) (S : Finset (Zad d)) (e : Zad d → ℕ)
    (a w : ℤ) (P : Prop) (h : State H d) : Zas :=
  if hP : P ∧ ZgE S e H then
    if ZgW S e a hP.2 = h then qInt s w else 0
  else 0
def Zjv {d : ℕ} {ι : Type} [Fintype ι] (s H : ℕ) (S : Finset (Zad d))
    (a : ℤ) (e : ι → Zad d → ℕ) (w : ι → ℤ) (P : ι → Prop) (h : State H d) : Zas :=
  ∑ x, Zju s S (e x) a (w x) (P x) h
theorem Zjw {H d : ℕ} {S : Finset (Zad d)} {e : Zad d → ℕ}
    {a : ℤ} (hb : ZgE S e H) (g : State H d) :
    ZgW S e a hb = g ↔ ∀ j : Fin d, ZaT g j.val = Zgy S e (a + j.val) := by
  constructor
  · rintro rfl
    exact ZgX S e a hb
  · intro he
    apply ZaS
    intro j
    exact (he j).symm.trans (ZaU g j)
theorem Zjx {H d s : ℕ} {ι κ : Type} [Fintype ι]
    (S : Finset (Zad d)) (e : ι → Zad d → ℕ) (a : ℤ) (w : ι → ℤ) (P : ι → Prop)
    (T : Matrix (State H d) κ Zas) (g : κ) :
    vecMul (Zjv s H S a e w P) T g =
      ∑ x, if hx : P x ∧ ZgE S (e x) H then
        qInt s (w x) * T (ZgW S (e x) a hx.2) g else 0 := by
  rw [vecMul_apply_eq_sum]
  simp_rw [Zjv, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases hx : P x ∧ ZgE S (e x) H
  · simp only [Zju, dif_pos hx, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  · simp [Zju, hx]
theorem Zjy {H d s : ℕ} {S T : Finset (Zad d)} {e f : Zad d → ℕ}
    (a w : ℤ) (P : Prop) (h : State H d) (he : ∀ b, Zgy S e b = Zgy T f b) :
    Zju s S e a w P h = Zju s T f a w P h := by
  have hh : ZgE S e H ↔ ZgE T f H :=
    ⟨fun h => ZgU fun b => he b ▸ ZgF h b,
     fun h => ZgU fun b => (he b).symm ▸ ZgF h b⟩
  by_cases hs : P ∧ ZgE S e H
  · have ht : P ∧ ZgE T f H := ⟨hs.1, hh.mp hs.2⟩
    simp only [Zju, dif_pos hs, dif_pos ht, Zjw, he]
  · simp [Zju, ← hh, hs]
theorem Zjz {d : ℕ} {S T : Finset (Zad d)} (hS : S ⊆ T)
    (e : Zad d → ℕ) (he : ∀ i ∈ T, i ∉ S → e i = 0) (b : ℤ) :
    Zgy T e b = Zgy S e b := by
  apply le_antisymm
  · apply Finset.sup_le
    intro C hC
    obtain ⟨hCT, hn, hr⟩ := (Zgx T b C).mp hC
    let A := C ∩ S
    have hAC : A ⊆ C := Finset.inter_subset_left
    have hA : A ∈ Zgw S b := (Zgx S b A).mpr
      ⟨Finset.inter_subset_right, fun i hi j hj => hn i (hAC hi) j (hAC hj), fun i hi => hr i (hAC hi)⟩
    rw [← sum_subset hAC (fun i hi hni => he i (hCT hi) fun hs => hni (Finset.mem_inter.mpr ⟨hi, hs⟩))]
    exact le_sup (f := fun C => ∑ i ∈ C, e i) hA
  · apply Finset.sup_le
    intro C hC
    obtain ⟨hCS, hn, hr⟩ := (Zgx S b C).mp hC
    exact le_sup (f := fun C => ∑ i ∈ C, e i) ((Zgx T b C).mpr ⟨hCS.trans hS, hn, hr⟩)
theorem ZjA {H d : ℕ} {ι : Type} [Fintype ι] (s : ℕ)
    (S : Finset (Zad d)) (e : ι → Zad d → ℕ) (a : ℤ) (w : ι → ℤ) (P : ι → Prop)
    (p : Zad d) (hp : p ∉ S) (R c : ℕ) (hr : Zag p = a + R - 1)
    (hc : ∀ x, P x → e x p = c ∧ ∀ i ∈ S, e x i ≠ 0 → within p i) :
    ZiX (Zjv s H S a e w P) R c = Zjv s (H + c) (insert p S) a e w P := by
  let v := Zjv s H S a e w P
  let T : Matrix (State H d) (State (H + c) d) Zas :=
    fun h g => if ZiW h R c = g then 1 else 0
  funext g
  have hT : ZiX v R c g = vecMul v T g := by
    rw [vecMul_apply_eq_sum]
    simp only [ZiX, T, mul_ite, mul_one, mul_zero]
  change ZiX v R c g = _
  rw [hT, Zjx]
  apply sum_congr rfl
  intro x _
  by_cases hx : P x
  · obtain ⟨he, h⟩ := hc x hx
    subst c
    have hB := ZgV (H := H) p hp h
    by_cases hs : ZgE S (e x) H
    · have ht := hB.mpr hs
      simp only [Zju, dif_pos (And.intro hx hs), dif_pos (And.intro hx ht), T,
        Zjt p hp h hs a R hr, mul_ite, mul_one, mul_zero]
    · have ht := mt hB.mp hs
      simp [Zju, hx, hs, ht]
  · simp [Zju, hx]
theorem ZjB {H d s : ℕ} {ι : Type} [Fintype ι]
    (S : Finset (Zad d)) (e : ι → Zad d → ℕ) (a : ℤ) (w : ι → ℤ) (P : ι → Prop)
    (h : State H d) (hh : Zjv s H S a e w P h ≠ 0) :
    ∃ x, P x ∧ ∃ hb : ZgE S (e x) H, ZgW S (e x) a hb = h := by
  by_contra! hn
  apply hh
  apply sum_eq_zero
  intro x _
  unfold Zju
  split_ifs with ht he
  · exact (hn x ht.1 ht.2 he).elim
  · rfl
  · rfl
theorem ZjC {H K d s : ℕ} {ι : Type} [Fintype ι]
    (hK : H ≤ K) (S : Finset (Zad d)) (e : ι → Zad d → ℕ) (a : ℤ) (w : ι → ℤ)
    (P : ι → Prop) (hold : ∀ i ∈ S, i.1 < a) (l : ℕ)
    (hsat : ∀ x, P x → ∀ hb : ZgE S (e x) H,
      ∀ r < l, ZaT (ZgW S (e x) a hb) r = H) :
    vecMul (Zjv s H S a e w P) (Zbo s (qInt s (2 * a + 2))) =
      Zjv s H (S ∪ Zgu d a) (a + 1)
        (fun x : ι × Column K d => ZgY a (e x.1) x.2)
        (fun x => w x.1 + ZgL a x.2)
        (fun x => P x.1 ∧ ∀ r : Fin (d + 1), r.val < l → (x.2 r).val = 0) := by
  funext g
  rw [Zjx]
  unfold Zjv
  rw [sum_prod_type]
  apply sum_congr rfl
  intro x _
  dsimp only
  by_cases hx : P x ∧ ZgE S (e x) H
  · let h := ZgW S (e x) a hx.2
    rw [dif_pos hx, ZgM hK, mul_sum]
    apply sum_congr rfl
    intro z _
    let S' := S ∪ Zgu d a
    let e' := ZgY a (e x) z
    have hleg : ZgI h g z ↔ ∃ hb : ZgE S' e' H, ZgW S' e' (a + 1) hb = g := by
      rw [Zhf a S (e x) hx.2 hold h g (ZgX S (e x) a hx.2)]
      constructor
      · intro ⟨hb, hg⟩
        exact ⟨hb, (Zjw hb g).mpr (fun r => by simpa [add_right_comm] using hg r)⟩
      · rintro ⟨hb, rfl⟩
        exact ⟨hb, fun r => by simpa [add_right_comm] using ZgX S' e' (a + 1) hb r⟩
    change qInt s (w x) * (if ZgI h g z then qInt s (ZgL a z) else 0) = _
    by_cases hz : ZgI h g z
    · obtain ⟨hb, hg⟩ := hleg.mp hz
      have hc := ZgP l (hsat x hx.1 hx.2) hz
      rw [if_pos hz, Zju, dif_pos ⟨⟨hx.1, hc⟩, hb⟩, if_pos hg, Zau]
    · rw [if_neg hz, mul_zero, Zju]
      split_ifs with hb hg
      · exact (hz (hleg.mpr ⟨hb.2, hg⟩)).elim
      · rfl
      · rfl
  · rw [dif_neg hx]
    symm
    apply sum_eq_zero
    intro z _
    have hE : ∀ i ∈ S, e x i = ZgY a (e x) z i := fun i hi => by
      simp [ZgY, (hold i hi).ne]
    unfold Zju
    split_ifs with hh
    · exact (hx ⟨hh.1.1, (ZgR S _ _ hE).mpr
        (fun C hC hn => hh.2 C (hC.trans Finset.subset_union_left) hn)⟩).elim
    · rfl
    · rfl
theorem ZjD {H d s : ℕ} {ι : Type} [Fintype ι]
    (S : Finset (Zad d)) (e : ι → Zad d → ℕ) (a : ℤ) (w : ι → ℤ) (P : ι → Prop)
    (g : State H d) : Zjv s H S a e w P g =
      ∑ x : {x // P x}, Zju s S (e x) a (w x) True g := by
  have he (x : ι) : Zju s S (e x) a (w x) (P x) g =
      if P x then Zju s S (e x) a (w x) True g else 0 := by
    by_cases hx : P x <;> simp [Zju, hx]
  simp_rw [Zjv, he]
  rw [← sum_filter]
  exact Finset.sum_subtype _ (by simp) _
theorem ZjE {H d s : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {S T : Finset (Zad d)} {e : ι → Zad d → ℕ} {f : κ → Zad d → ℕ}
    {a : ℤ} {w : ι → ℤ} {v : κ → ℤ} {P : ι → Prop} {Q : κ → Prop}
    (E : {x // P x} ≃ {y // Q y}) (hw : ∀ x : {x // P x}, w x = v (E x))
    (he : ∀ (x : {x // P x}) b, Zgy S (e x) b = Zgy T (f (E x)) b) :
    Zjv s H S a e w P = Zjv s H T a f v Q := by
  funext g
  rw [ZjD, ZjD]
  exact sum_equiv E _ _ fun x => by
    rw [← hw x]
    exact Zjy a (w x) True g (he x)
abbrev ZjF (K d : ℕ) := Zgo d → Fin (K + 1)
def ZjG (d u : ℕ) : Finset (Zad d) :=
  (Zhk d).filter fun i => i.1 < -(u : ℤ)
theorem ZjH {d u : ℕ} (i : Zad d) :
    i ∈ ZjG d u ↔ -((d + 2 : ℕ) : ℤ) ≤ i.1 ∧ i.1 < -(u : ℤ) := by
  simp only [ZjG, Finset.mem_filter, Zhl]
  omega
theorem ZjI {d u : ℕ} (hu : u < d + 2) :
    ZjG d u = ZjG d (u + 1) ∪ Zgu d (-(u : ℤ) - 1) := by
  ext i
  simp only [ZjH, mem_union, Zgv, Nat.cast_add, cast_one]
  omega
theorem ZjJ {d : ℕ} (c : Zgo d) :
    (cellOf (Zgp c)).2 = (c.2.val : ℤ) - 2 * c.1.val := by
  unfold Zgp cellOf Zag
  dsimp only
  omega
def ZjK {K d : ℕ} (u : ℕ) (f : ZjF K d) : Prop :=
  Zhs f ∧ ∀ c : Zgo d, c.1.val < u → (f c).val = 0
def negVec {K d : ℕ} (s H u : ℕ) (b : Fin (d + 1) → ℕ) : State H d → Zas :=
  Zjv s H (ZjG d u) (-(u : ℤ)) (@Zhm K d b)
    (fun f => (Zht f : ℤ)) (ZjK u)
theorem ZjL {K d s : ℕ} (b : Fin (d + 1) → ℕ) :
    negVec (K := K) s K 0 b = Zgs s b := by
  have hS : ZjG d 0 = Zhk d := by
    ext i
    simp only [ZjH, Zhl, cast_zero, neg_zero]
  funext h
  simp only [negVec, Zjv, Zgs, hS, cast_zero, neg_zero]
  apply sum_congr rfl
  intro f _
  have hc : ZjK 0 f ↔ Zhs f := by simp [ZjK]
  simp only [Zju, ← Zhq, ← Zhr, hc]
  by_cases hf : Zhs f ∧ ZgE (Zhk d) (Zhm b f) K
  · rw [dif_pos hf]
    have he : ∀ c : Zgo d, (cellOf (Zgp c)).2 ≤ 0 → (f c).val = 0 := hf.1
    simp only [Zjw, zero_add, eq_true he, hf.2, true_and, Zht]
  · rw [dif_neg hf]
    split_ifs with he
    · exact (hf ⟨he.1, he.2.1⟩).elim
    · rfl
def ZjM {K d : ℕ} (i : Fin (d + 2)) (x : ZjF K d × Column K d) : ZjF K d :=
  fun c => if c.1 = i then x.2 c.2 else x.1 c
def ZjN {K d : ℕ} (i : Fin (d + 2)) (f : ZjF K d) : ZjF K d :=
  fun c => if c.1 = i then 0 else f c
def ZjO {K d : ℕ} (i : Fin (d + 2)) :
    {x : ZjF K d × Column K d // ZjK (i.val + 1) x.1 ∧
       ∀ r : Fin (d + 1), r.val < 2 * i.val + 1 → (x.2 r).val = 0} ≃
    {f : ZjF K d // ZjK i.val f} := by
  refine { toFun := ?_, invFun := ?_, left_inv := ?_, right_inv := ?_ }
  · intro x
    refine ⟨ZjM i x.val, ⟨?_, ?_⟩⟩
    · intro c hc
      rw [ZjJ] at hc
      by_cases he : c.1 = i
      · rw [ZjM, if_pos he]
        exact x.2.2 c.2 (by have := congrArg val he; omega)
      · exact (congrArg val (if_neg he)).trans (x.2.1.1 c (by rwa [ZjJ]))
    · intro c hc
      have he : c.1 ≠ i := fun h => (Nat.ne_of_lt hc) (congrArg val h)
      rw [ZjM, if_neg he]
      exact x.2.1.2 c (by omega)
  · intro f
    refine ⟨(ZjN i f.val, fun r => f.val (i, r)), ⟨⟨?_, ?_⟩, ?_⟩⟩
    · intro c hc
      by_cases he : c.1 = i <;> simp [ZjN, he, f.2.1 c hc]
    · intro c hc
      change (ZjN i f.val c).val = 0
      by_cases he : c.1 = i
      · simp [ZjN, he]
      · rw [ZjN, if_neg he]
        exact f.2.2 c (by have hn : c.1.val ≠ i.val := fun h => he (Fin.ext h); omega)
    · intro r hr
      exact f.2.1 (i, r) (by rw [ZjJ]; dsimp; omega)
  · intro x
    apply Subtype.ext
    apply Prod.ext
    · funext c
      change ZjN i (ZjM i x.val) c = x.val.1 c
      by_cases he : c.1 = i
      · simpa [ZjN, he] using (Fin.ext (x.2.1.2 c (by rw [he]; omega))).symm
      · simp [ZjN, ZjM, he]
    · funext r
      change ZjM i x.val (i, r) = x.val.2 r
      simp [ZjM]
  · intro f
    apply Subtype.ext
    funext c
    obtain ⟨j,r⟩ := c
    change ZjM i (ZjN i f.val, fun r => f.val (i, r)) (j, r) = f.val (j, r)
    by_cases he : j = i <;> simp [ZjM, ZjN, he]
theorem ZjP {K d : ℕ} (i : Fin (d + 2)) (x : ZjF K d × Column K d)
    (hx : ZjK (i.val + 1) x.1) (hz : ∀ r : Fin (d + 1), r.val < 2 * i.val + 1 → (x.2 r).val = 0) :
    (Zht (ZjM i x) : ℤ) = (Zht x.1 : ℤ) + ZgL (-(i.val : ℤ) - 1) x.2 := by
  have hw (c : Zgo d) :
      ((cellOf (Zgp c)).2.toNat : ℤ) * ((ZjM i x c).val : ℤ) =
        ((cellOf (Zgp c)).2.toNat : ℤ) * ((x.1 c).val : ℤ) +
          if c.1 = i then ((c.2.val : ℤ) - 2 * i.val) * (x.2 c.2).val else 0 := by
    by_cases hc : c.1 = i
    · have hf := hx.2 c (by rw [hc]; omega)
      simp only [ZjM, hf, cast_zero, mul_zero, zero_add, ZjJ, hc, if_true]
      by_cases hr : c.2.val < 2 * i.val + 1
      · simp [hz c.2 hr]
      · rw [toNat_of_nonneg (by omega)]
    · simp [ZjM, hc]
  simp only [Zht, cast_sum, Nat.cast_mul, hw, sum_add_distrib, ZgL]
  congr 1
  rw [sum_prod_type, sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  apply sum_congr rfl
  intro r _
  ring
def negMid {K d : ℕ} (s H u : ℕ) (b : Fin (d + 1) → ℕ) (p : Zad d) :
    State H d → Zas :=
  Zjv s H ((ZjG d u).erase p) (-(u : ℤ)) (@Zhm K d b)
    (fun f => (Zht f : ℤ)) (ZjK u)
theorem ZjQ {H K d s v : ℕ} (hK : H ≤ K) (hv : v < d + 2)
    (b : Fin (d + 1) → ℕ) (p : Zad d) (hp : p.1 = -(v : ℤ) - 1) (hn : (cellOf p).2 ≤ 0)
    (hz : ∀ c : Zgo d, c.1.val = v → Zgp c ≠ p →
      -1 ≤ (cellOf (Zgp c)).2 → (cellOf (Zgp c)).2 ≤ 0 → b c.2 = 0)
    (hsat : ∀ f : ZjF K d, ZjK (v + 1) f →
      ∀ hb : ZgE (ZjG d (v + 1)) (Zhm b f) H,
      ∀ r < 2 * v + 1, ZaT (ZgW _ _ (-((v + 1 : ℕ) : ℤ)) hb) r = H) :
    vecMul (negVec (K := K) s H (v + 1) b) (Zbo s (qInt s (-(2 * (v : ℤ))))) =
      negMid (K := K) s H v b p := by
  let i : Fin (d + 2) := ⟨v, hv⟩
  let a : ℤ := -(v : ℤ) - 1
  have ha : -((v + 1 : ℕ) : ℤ) = a := by dsimp [a]; omega
  have hy : -(2 * (v : ℤ)) = 2 * a + 2 := by dsimp [a]; ring
  have hsat' : ∀ f : ZjF K d, ZjK (v + 1) f →
      ∀ hb : ZgE (ZjG d (v + 1)) (Zhm b f) H,
      ∀ r < 2 * v + 1, ZaT (ZgW _ _ a hb) r = H := ha ▸ hsat
  rw [negVec, ha, hy, ZjC hK _ _ _ _ _
    (fun j hj => by rw [← ha]; exact ((ZjH j).mp hj).2) _ hsat', ← ZjI hv]
  rw [show a + 1 = -(v : ℤ) by dsimp [a]; ring, negMid]
  apply ZjE (ZjO i)
  · intro x
    exact (ZjP i x.val x.2.1 x.2.2).symm
  · intro x t
    let e := ZgY a (Zhm b x.val.1) x.val.2
    change Zgy (ZjG d v) e t =
      Zgy ((ZjG d v).erase p) (Zhm b (ZjM i x.val)) t
    have he : ∀ j ∈ ZjG d v, j ∉ (ZjG d v).erase p → e j = 0 := by
      intro j hj hne
      have h : j = p := by by_contra hn; exact hne (mem_erase.mpr ⟨hn, hj⟩)
      subst j
      dsimp only [e, ZgY]
      rw [if_pos hp]
      apply x.2.2
      change p.2.val < 2 * v + 1
      change p.1 + (p.1 + (p.2.val : ℤ)) + 2 ≤ 0 at hn
      omega
    rw [Zjz (Finset.erase_subset p _) e he]
    apply ZgQ
    intro j hj
    have hm := (Finset.mem_filter.mp (mem_of_mem_erase hj)).1
    obtain ⟨c, _, rfl⟩ := mem_map.mp hm
    have hne : Zgp c ≠ p := (mem_erase.mp hj).1
    simp only [e, ZgY, Zhn]
    by_cases hc : c.1 = i
    · have hv' : c.1.val = v := congrArg val hc
      have hc' : (Zhj d c).1 = a := by change -(c.1.val : ℤ) - 1 = a; simp [a, hv']
      rw [if_pos hc', show (Zhj d c).2 = c.2 from rfl]
      by_cases hl : 0 < (cellOf (Zgp c)).2
      · simp [Zgq, hl, ZjM, hc]
      · have hb : (x.val.2 c.2).val = 0 := x.2.2 c.2 (by
          rw [ZjJ] at hl
          change c.2.val < 2 * v + 1
          omega)
        by_cases hh : -1 ≤ (cellOf (Zgp c)).2
        · simp [Zgq, hl, hh, hz c hv' hne hh (not_lt.mp hl), hb]
        · simp [Zgq, hl, hh, hb]
    · have hc' : (Zhj d c).1 ≠ a := by
        intro he
        apply hc
        apply Fin.ext
        change -(c.1.val : ℤ) - 1 = -(v : ℤ) - 1 at he
        change c.1.val = v
        omega
      simp [hc', Zgq, ZjM, hc]
theorem ZjR {H K d s v R c : ℕ} (b : Fin (d + 1) → ℕ) (p : Zad d)
    (hp : p ∈ ZjG d v) (hr : Zag p = -(v : ℤ) + R - 1)
    (hc : ∀ f : ZjF K d, ZjK v f → Zhm b f p = c ∧
      ∀ i ∈ (ZjG d v).erase p, Zhm b f i ≠ 0 → within p i) :
    ZiX (negMid (K := K) s H v b p) R c = negVec (K := K) s (H + c) v b := by
  unfold negMid negVec
  rw [ZjA s _ _ _ _ _ p (Finset.notMem_erase p _) R c hr hc, Finset.insert_erase hp]
theorem ZjS {n : ℕ} (hn : 2 ≤ n) : rowGap .typeD n + 2 = 2 * n := by
  simp [rowGap]
  omega
def ZjT {n : ℕ} (hn : 2 ≤ n) (i : Fin (n + 1)) : Zgo (rowGap .typeD n) :=
  (⟨if i.val = n then n - 1 else i.val, by
    have hi := i.isLt
    have hd := ZjS hn
    split_ifs <;> omega⟩,
   ⟨if i.val = 0 then 0 else if i.val = n then rowGap .typeD n else 2 * i.val - 1, by
    have hi := i.isLt
    have hd := ZjS hn
    split_ifs <;> omega⟩)
abbrev ZjU {n : ℕ} (hn : 2 ≤ n) (i : Fin (n + 1)) : Zad (rowGap .typeD n) :=
  Zgp (ZjT hn i)
theorem ZjV {n : ℕ} (hn : 2 ≤ n) (i : Fin (n + 1)) :
    (ZjU hn i).2.val = if i.val = 0 then 0 else if i.val = n then rowGap .typeD n else 2 * i.val - 1 := rfl
theorem ZjW {n : ℕ} (hn : 2 ≤ n) (i : Fin (n + 1)) :
    (ZjU hn i).1 = if i.val = n then -(n : ℤ) else -(i.val : ℤ) - 1 := by
  have hd := ZjS hn
  change -((if i.val = n then n - 1 else i.val : ℕ) : ℤ) - 1 = _
  split_ifs <;> omega
theorem ZjX {n : ℕ} (hn : 2 ≤ n) (i : Fin (n + 1)) :
    Zag (ZjU hn i) = if i.val = 0 then -1 else (i.val : ℤ) - 2 := by
  have hd := ZjS hn
  simp only [Zag, ZjW, ZjV]
  split_ifs <;> omega
theorem ZjY {n : ℕ} (hn : 2 ≤ n) (i : Fin (n + 1)) :
    -1 ≤ (cellOf (ZjU hn i)).2 ∧ (cellOf (ZjU hn i)).2 ≤ 0 := by
  simp only [cellOf, ZjW, ZjX]
  split_ifs <;> omega
theorem ZjZ {n u : ℕ} (hn : 2 ≤ n) (hu : u < n) (i : Fin (n + 1)) :
    ZjU hn i ∈ ZjG (rowGap .typeD n) u ↔ u ≤ i.val := by
  have hd := ZjS hn
  have hi := i.isLt
  simp only [ZjH, ZjW]
  split_ifs <;> omega
theorem Zka {n : ℕ} (hn : 2 ≤ n) {i j : Fin (n + 1)} (hij : i ≤ j) :
    within (ZjU hn i) (ZjU hn j) := by
  have hi := i.isLt
  have hj := j.isLt
  change i.val ≤ j.val at hij
  simp only [within, ZjW, ZjX]
  split_ifs <;> omega
theorem Zkb {n : ℕ} (hn : 2 ≤ n) : Injective (ZjU hn) := by
  intro i j he
  apply Fin.ext
  have hd := ZjS hn
  have hh := congrArg (fun p : Zad (rowGap .typeD n) => p.2.val) he
  rw [ZjV, ZjV] at hh
  split_ifs at hh <;> omega
theorem Zkc {n K : ℕ} (hn : 2 ≤ n) (k : Fin (n + 1) → ℕ)
    (f : ZjF K (rowGap .typeD n)) (i : Fin (n + 1)) :
    Zhm (Zac .typeD k) f (ZjU hn i) = k i := by
  have h := ZjY hn i
  change Zhm _ f (Zhj _ (ZjT hn i)) = _
  rw [Zhn]
  unfold Zgq
  rw [if_neg (not_lt.mpr h.2), if_pos h.1]
  change Zac .typeD k (ZjU hn i).2 = k i
  have hd := ZjS hn
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · have he : i = 0 := Fin.ext h0
    rw [Zac, if_pos (by simp [ZjV, h0]), he]
  · by_cases hN : i.val = n
    · have hR : (ZjU hn i).2.val = rowGap .typeD n := by rw [ZjV, if_neg h0, if_pos hN]
      rw [Zac, if_neg (by rw [hR]; omega), if_pos ⟨rfl,hR⟩]
      exact congrArg k (Fin.ext hN.symm)
    · have hR : (ZjU hn i).2.val = 2 * i.val - 1 := by simp [ZjV, h0, hN]
      rw [Zac, if_neg (by rw [hR]; omega), if_neg (by rw [hR]; rintro ⟨_, h⟩; omega),
        dif_pos (by rw [hR]; omega)]
      congr 1
      apply Fin.ext
      dsimp only
      omega
theorem Zkd {n : ℕ} (hn : 2 ≤ n) (k : Fin (n + 1) → ℕ)
    (c : Zgo (rowGap .typeD n)) (hl : -1 ≤ (cellOf (Zgp c)).2)
    (hh : (cellOf (Zgp c)).2 ≤ 0) (hb : Zac .typeD k c.2 ≠ 0) :
    ∃ i, ZjU hn i = Zgp c := by
  have hd := ZjS hn
  have hr := c.2.isLt
  obtain ⟨i, he⟩ : ∃ i, (ZjU hn i).2.val = c.2.val := by
    by_cases h0 : c.2.val = 0
    · exact ⟨0, by simp [ZjV, h0]⟩
    by_cases hN : c.2.val = rowGap .typeD n
    · exact ⟨Fin.last n, by simp [ZjV, hN, show n ≠ 0 by omega]⟩
    have hO : c.2.val % 2 = 1 ∧ (c.2.val + 1) / 2 < n + 1 := by
      by_contra h
      apply hb
      rw [Zac, if_neg h0, if_neg (fun he => hN he.2), dif_neg h]
    let i : Fin (n + 1) := ⟨(c.2.val + 1) / 2, hO.2⟩
    refine ⟨i, ?_⟩
    rw [ZjV, if_neg (by dsimp [i]; omega), if_neg (by dsimp [i]; omega)]
    dsimp [i]
    omega
  have hh' := ZjY hn i
  change (ZjU hn i).2.val = (Zgp c).2.val at he
  simp only [cellOf, Zag] at hl hh hh'
  exact ⟨i, Prod.ext (by omega) (Fin.ext he)⟩
theorem Zke {n K : ℕ} (hn : 2 ≤ n) (k : Fin (n + 1) → ℕ)
    (f : ZjF K (rowGap .typeD n)) {p : Zad (rowGap .typeD n)}
    (hp : p ∈ Zhk _) (hl : (cellOf p).2 ≤ 0)
    (he : Zhm (Zac .typeD k) f p ≠ 0) : ∃ i, ZjU hn i = p := by
  obtain ⟨c, _, rfl⟩ := mem_map.mp hp
  change (cellOf (Zgp c)).2 ≤ 0 at hl
  rw [Zhn] at he
  by_cases hh : -1 ≤ (cellOf (Zgp c)).2
  · exact Zkd hn k c hh hl (by simpa [Zgq, not_lt.mpr hl, hh] using he)
  · simp [Zgq, not_lt.mpr hl, hh] at he
def Zkf {n : ℕ} (k : Fin (n + 1) → ℕ) (u : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i.val < u), k i
def Zkg {n : ℕ} (k : Fin (n + 1) → ℕ) (u : ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => u ≤ i.val), k i
theorem Zkh {n : ℕ} (k : Fin (n + 1) → ℕ) (u : ℕ) :
    Zkf k u + Zkg k u = Zaa k := by
  simpa only [Zkf, Zkg, Zaa, not_lt] using
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (n + 1) => i.val < u) k
theorem Zki {n : ℕ} (k : Fin (n + 1) → ℕ) (u : Fin (n + 1)) :
    Zkf k (u.val + 1) = Zkf k u.val + k u := by
  let U := Finset.univ.filter fun i : Fin (n + 1) => i.val < u.val
  have h : Finset.univ.filter (fun i : Fin (n + 1) => i.val < u.val + 1) = insert u U := by
    ext i
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, mem_insert]
    rw [show i = u ↔ i.val = u.val from ⟨congrArg val, Fin.ext⟩]
    omega
  rw [Zkf, h, sum_insert (show u ∉ U by simp [U]), add_comm]
  rfl
theorem Zkj {n : ℕ} (k : Fin (n + 1) → ℕ) (u : Fin (n + 1)) :
    Zkg k (u.val + 1) + k u = Zkg k u.val := by
  have h := Zki k u
  have h₁ := Zkh k u.val
  have h₂ := Zkh k (u.val + 1)
  omega
theorem Zkk {n : ℕ} (k : Fin (n + 1) → ℕ) :
    Zkg k n = k (Fin.last n) := by
  rw [Zkg, sum_eq_single (Fin.last n)]
  · intro i hi hne
    have h := (Finset.mem_filter.mp hi).2
    exact (hne (Fin.ext (by have := i.isLt; change i.val = n; omega))).elim
  · simp
theorem Zkl {n K u : ℕ} (hn : 2 ≤ n) (k : Fin (n + 1) → ℕ)
    (f : ZjF K (rowGap .typeD n)) (S : Finset (Zad (rowGap .typeD n))) (b : ℤ)
    (hs : ∀ i : Fin (n + 1), u ≤ i.val → ZjU hn i ∈ S ∧ b ≤ Zag (ZjU hn i)) :
    Zkg k u ≤ Zgy S (Zhm (Zac .typeD k) f) b := by
  let E : Fin (n + 1) ↪ Zad (rowGap .typeD n) := ⟨ZjU hn, Zkb hn⟩
  let C := (Finset.univ.filter fun i : Fin (n + 1) => u ≤ i.val).map E
  have hm (p : Zad (rowGap .typeD n)) (hp : p ∈ C) : p ∈ S ∧ b ≤ Zag p := by
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hp
    exact hs i (Finset.mem_filter.mp hi).2
  have hc : C ∈ Zgw S b := by
    refine (Zgx S b C).mpr ⟨fun p hp => (hm p hp).1, ?_, fun p hp => (hm p hp).2⟩
    intro p hp q hq
    obtain ⟨i, _, rfl⟩ := mem_map.mp hp
    obtain ⟨j, _, rfl⟩ := mem_map.mp hq
    exact (le_total i j).imp (Zka hn) (Zka hn)
  have hh := le_sup (f := fun A => ∑ p ∈ A, Zhm (Zac .typeD k) f p) hc
  simpa only [C, sum_map, show ∀ i, E i = ZjU hn i from fun _ => rfl,
    Zkc, Zkg, Zgy] using hh
abbrev Zkm {n : ℕ} (s : ℕ) (k : Fin (n + 1) → ℕ) (u : ℕ) :=
  negVec (K := Zaa k) s (Zkg k u) u (Zac .typeD k)
abbrev dMid {n : ℕ} (s H : ℕ) (hn : 2 ≤ n) (k : Fin (n + 1) → ℕ) (v : Fin (n + 1)) :=
  negMid (K := Zaa k) s H v.val (Zac .typeD k) (ZjU hn v)
theorem Zkn {n s : ℕ} (hn : 2 ≤ n) (k : Fin (n + 1) → ℕ) (v : Fin (n + 1))
    (hv : v.val + 1 < n) :
    vecMul (Zkm s k (v.val + 1)) (Zbo s (qInt s (-(2 * (v.val : ℤ))))) =
      dMid s (Zkg k (v.val + 1)) hn k v := by
  have hd := ZjS hn
  have hk : Zkg k (v.val + 1) ≤ Zaa k := by have := Zkh k (v.val + 1); omega
  apply ZjQ hk (by omega)
  · rw [ZjW, if_neg (by omega)]
  · exact (ZjY hn v).2
  · intro c hc hne hl hh
    by_contra hb
    obtain ⟨i, he⟩ := Zkd hn k c hl hh hb
    have h := congrArg Prod.fst he
    change (ZjU hn i).1 = -(c.1.val : ℤ) - 1 at h
    rw [ZjW, hc] at h
    have hi : i = v := Fin.ext (by split_ifs at h <;> omega)
    exact hne (hi ▸ he.symm)
  · intro f _ hb r hr
    rw [ZaT, dif_pos (by omega)]
    change Zgy _ _ _ = _
    apply le_antisymm (ZgF hb _)
    apply Zkl hn k
    intro i hi
    refine ⟨(ZjZ hn hv i).mpr hi, ?_⟩
    rw [ZjX, if_neg (by omega)]
    change -((v.val + 1 : ℕ) : ℤ) + (r : ℤ) ≤ (i.val : ℤ) - 2
    omega
theorem Zko {n H s : ℕ} (hn : 2 ≤ n) (k : Fin (n + 1) → ℕ) (v : Fin (n + 1))
    (hv : v.val < n) :
    ZiX (dMid s H hn k v) (2 * v.val - 1) (k v) =
      negVec (K := Zaa k) s (H + k v) v.val (Zac .typeD k) := by
  apply ZjR
  · exact (ZjZ hn hv v).mpr le_rfl
  · rw [ZjX]
    split_ifs <;> omega
  · intro f _
    refine ⟨Zkc hn k f v, ?_⟩
    intro p hp he
    have hm := mem_of_mem_erase hp
    by_cases hl : (cellOf p).2 ≤ 0
    · obtain ⟨i, rfl⟩ := Zke hn k f (Finset.mem_filter.mp hm).1 hl he
      exact Zka hn ((ZjZ hn hv i).mp hm)
    · have h := ((ZjH p).mp hm).2
      change ¬ p.1 + Zag p + 2 ≤ 0 at hl
      simp only [within, ZjW, if_neg (by omega : v.val ≠ n), ZjX]
      split_ifs <;> omega
theorem Zkp {n s : ℕ} (hn : 2 ≤ n) (k : Fin (n + 1) → ℕ) (v : Fin (n + 1))
    (hv : v.val < n) (h : State (Zkg k (v.val + 1)) (rowGap .typeD n))
    (hh : dMid s (Zkg k (v.val + 1)) hn k v h ≠ 0)
    (r : Fin (rowGap .typeD n)) (hr : r.val < 2 * v.val - 1) : ZaT h r.val = Zkg k (v.val + 1) := by
  unfold dMid negMid at hh
  obtain ⟨f, _, hb, rfl⟩ := ZjB _ _ _ _ _ _ hh
  rw [ZgX]
  apply le_antisymm (ZgF hb _)
  apply Zkl hn k
  intro i hi
  refine ⟨mem_erase.mpr ⟨fun he => ?_, (ZjZ hn hv i).mpr (by omega)⟩, ?_⟩
  · have he' := congrArg val (Zkb hn he)
    omega
  · rw [ZjX, if_neg (by omega)]
    omega
theorem Zkq {n s : ℕ} (hn : 2 ≤ n) (k : Fin (n + 1) → ℕ) (v : Fin (n + 1))
    (hv : v.val = n - 1) (g : State (k (Fin.last n)) (rowGap .typeD n)) :
    dMid s (k (Fin.last n)) hn k v g = if g = ZfX _ _ then 1 else 0 := by
  let d := rowGap .typeD n
  let S := (ZjG d v.val).erase (ZjU hn v)
  let p := ZjU hn (Fin.last n)
  let e := @Zhm (Zaa k) d (Zac .typeD k)
  have hd := ZjS hn
  have hvn : v.val < n := by omega
  have hp : p ∈ S := mem_erase.mpr ⟨fun h => by
    have hh := congrArg val (Zkb hn h)
    change n = v.val at hh
    omega, (ZjZ hn hvn _).mpr (by change v.val ≤ n; omega)⟩
  have hlargest (f : ZjF (Zaa k) d) (b : ℤ) :
      Zgy S (e f) b = if b ≤ Zag p then k (Fin.last n) else 0 := by
    rw [Zjz (Finset.singleton_subset_iff.mpr hp) (e f) (fun q hq hne => ?_)]
    · rw [show ({p} : Finset (Zad d)) = insert p ∅ from rfl,
        ZgT _ _ _ (by simp) (by simp), ZgA _ _ _ (by simp), zero_add,
        show e f p = k (Fin.last n) from Zkc hn k f (Fin.last n)]
    · by_contra hq'
      have hm := mem_of_mem_erase hq
      have hl := ((ZjH q).mp hm).2
      have hlen := q.2.isLt
      have hnon : (cellOf q).2 ≤ 0 := by change q.1 + (q.1 + (q.2.val : ℤ)) + 2 ≤ 0; omega
      obtain ⟨i, rfl⟩ := Zke hn k f (Finset.mem_filter.mp hm).1 hnon hq'
      have hi := (ZjZ hn hvn i).mp hm
      have hne' : i ≠ v := fun h => (mem_erase.mp hq).1 (congrArg (ZjU hn) h)
      have he : i = Fin.last n := by
        apply Fin.ext
        change i.val = n
        have hi' := i.isLt
        have hne' : i.val ≠ v.val := fun h => hne' (Fin.ext h)
        omega
      exact hne (mem_singleton.mpr (congrArg (ZjU hn) he))
  have hclean (f : ZjF (Zaa k) d) : ZjK v.val f ↔ f = 0 := by
    constructor
    · intro hf
      funext c
      apply Fin.ext
      change (f c).val = 0
      by_cases hc : c.1.val < v.val
      · exact hf.2 c hc
      · apply hf.1
        rw [ZjJ]
        have := c.2.isLt
        omega
    · rintro rfl
      simp [ZjK, Zhs]
  change Zjv s _ S _ e _ _ g = _
  rw [Zjv, sum_eq_single 0]
  · have hb : ZgE S (e 0) (k (Fin.last n)) := ZgU fun b => by
      rw [hlargest]
      split_ifs <;> omega
    have hg : ZgW S (e 0) (-(v.val : ℤ)) hb = ZfX _ d := by
      apply ZaS
      intro r
      change Zgy _ _ (-(v.val : ℤ) + r.val) = _
      rw [hlargest, if_pos (by dsimp [p]; rw [ZjX]; simp; have := r.isLt; omega)]
      rfl
    unfold Zju
    rw [dif_pos ⟨(hclean _).mpr rfl, hb⟩, hg]
    have hw : Zht (0 : ZjF (Zaa k) d) = 0 := by simp [Zht]
    rw [hw, cast_zero, Zat]
    simp only [d, eq_comm]
  · intro f _ hf
    exact dif_neg (fun h => hf ((hclean f).mp h.1))
  · simp
theorem Zkr {N s : ℕ} (R m : ℤ) (j : Fin N) (hj : (j.val : ℤ) < m) :
    rowU s R m j = 0 := by
  by_cases hR : R = -1
  · simp [rowU, hR, Ziv, ne_of_lt hj, show (j.val : ℤ) ≠ m + 1 by omega]
  · simp [rowU, hR, not_le_of_gt hj]
theorem Zks {N M s : ℕ} (R m : ℤ) (c : ℕ) (j : Fin M)
    (hj : c ≤ j.val) (hN : j.val - c < N) :
    rowU s R (m + c) j = rowU s R m (⟨j.val - c, hN⟩ : Fin N) := by
  have hc : ((j.val - c : ℕ) : ℤ) = (j.val : ℤ) - c := Int.ofNat_sub hj
  by_cases hR : R = -1
  · have h₁ : (j.val : ℤ) = m + c ↔ (j.val : ℤ) - c = m := by omega
    have h₂ : (j.val : ℤ) = m + c + 1 ↔ (j.val : ℤ) - c = m + 1 := by omega
    simp only [rowU, if_pos hR, Pi.sub_apply, Pi.smul_apply, Ziv, Fin.val_mk, hc, h₁, h₂]
  · have hh : m + c ≤ (j.val : ℤ) ↔ m ≤ (j.val : ℤ) - c := by omega
    have he : (j.val : ℤ) - (m + c) = (j.val : ℤ) - c - m := by ring
    simp only [rowU, if_neg hR, Fin.val_mk, hc, hh, he]
theorem Zkt {N s : ℕ} (m : ℤ) (j : Fin N) :
    rowU s 0 m j = Ziv m j := by
  have h : PowerSeries.invOfUnit (1 : PowerSeries Zas) 1 = 1 := by
    simpa using PowerSeries.invOfUnit_mul (1 : PowerSeries Zas) 1 (by simp)
  simp only [rowU, Ziv, if_neg (by omega : (0 : ℤ) ≠ -1), Int.toNat_zero, range_zero,
    prod_empty, h, coeff_one]
  split_ifs <;> first | rfl | omega
theorem Zku {H d s : ℕ} (R m : ℤ) (j : Fin (H + d))
    (hj : (j.val : ℤ) < ZiM H d R - m) : ZiS H d s R m j = rowU s R m j := by
  simp [ZiS, Pi.sub_apply, Pi.smul_apply, Zkr _ _ j hj]
theorem Zkv {H d s : ℕ} (R m : ℤ) (c : ℕ) (j : Fin (H + c + d))
    (hj : c ≤ j.val) :
    ZiS (H + c) d s R (m + c) j =
      ZiS H d s R m ⟨j.val - c, by have := j.isLt; omega⟩ := by
  have hC : ZiM (H + c) d R = ZiM H d R + 2 * c := by simp only [ZiM, Nat.cast_add]; ring
  have he : 2 * (m + c) - ZiM (H + c) d R = 2 * m - ZiM H d R := by rw [hC]; ring
  have hR : ZiM (H + c) d R - (m + c) = ZiM H d R - m + c := by rw [hC]; ring
  simp only [ZiS, Pi.sub_apply, Pi.smul_apply, hR,
    Zks (N := H + d) R _ c j hj (by have := j.isLt; omega),
    rAlpha, he]
theorem Zkw {H d : ℕ} (F : Matrix (Fin H) (Fin (H + d)) Zas)
    (v : Fin H → Zas) :
    ZiY (fun i j => v i * F i j) = (∏ i, v i) • ZiY F := by
  have h : (fun i j => v i * F i j) = diagonal v * F := by
    funext i j
    exact (diagonal_mul v F i j).symm
  funext g
  simp only [ZiY, Pi.smul_apply, smul_eq_mul]
  rw [h, show (diagonal v * F).submatrix id (Zbe g).val =
    diagonal v * F.submatrix id (Zbe g).val by ext; simp [diagonal_mul],
    det_mul, Matrix.det_diagonal]
def scanR (u : ℕ) : ℤ := 2 * (u : ℤ) - 1
def Zkx (u i t : ℕ) : ℤ := (t : ℤ) + i + u - 1
def Zky {H d : ℕ} (s u : ℕ) (tag : ℕ → ℕ) : Matrix (Fin H) (Fin (H + d)) Zas :=
  fun t r => if tag t.val = 0 then Ziv t.val r else
    ZiS H d s (scanR u) (Zkx u (tag t.val) t.val) r
def Zkz (d u i : ℕ) : ℤ := (d.choose 2 : ℤ) - (i - 1).choose 2 - (u : ℤ) * (i - 1 : ℕ) - u.choose 2
def ZkA (d s u i : ℕ) : Zas :=
  (-1 : Zas) ^ (i - 1 + u) * qInt s (Zkz d u i)
def ZkB (H d s u : ℕ) (tag : ℕ → ℕ) : Zas := ∏ t : Fin H, ZkA d s u (tag t.val)
theorem ZkC (d s v i : ℕ) (hi : 0 < i) :
    ZkA d s (v + 1) i * ((-1 : Zas) * qInt s ((i : ℤ) + v - 1)) = ZkA d s v i := by
  have hc : ((v + 1).choose 2 : ℤ) = (v.choose 2 : ℤ) + v := by simp [ZdN]
  have he : Zkz d (v + 1) i + ((i : ℤ) + v - 1) = Zkz d v i := by
    unfold Zkz
    rw [hc, Nat.cast_add, cast_one, Int.ofNat_sub (by omega : 1 ≤ i)]
    ring
  unfold ZkA
  rw [show i - 1 + (v + 1) = i - 1 + v + 1 by omega, pow_succ]
  calc
    _ = (-1 : Zas) ^ (i - 1 + v) * (qInt s (Zkz d (v + 1) i) * qInt s ((i : ℤ) + v - 1)) := by ring
    _ = _ := by rw [← Zau, he]
theorem ZkD (d s v : ℕ) :
    ZkA d s v v = (-1 : Zas) ^ (2 * v - 1) *
      qInt s ((d.choose 2 : ℤ) - (2 * v - 1).choose 2) := by
  have h : 2 * v - 1 = v - 1 + v := by omega
  unfold ZkA Zkz
  rw [h, ZdN]
  push_cast
  congr 2
  ring
theorem ZkE {H d s : ℕ} (hs : 0 < s) (v : ℕ) (tag : ℕ → ℕ)
    (hR : 2 * v + 1 ≤ d) (ht : ∀ t < H, v + 1 ≤ tag t ∧ tag t + v ≤ d) :
    Zky (H := H) (d := d) s (v + 1) tag * ZbY H d s (qInt s (-(2 * (v : ℤ)))) =
      fun t r => qInt s (Zkx (v + 1) (tag t.val) t.val - 1) * Zky s v tag t r := by
  apply Matrix.ext
  intro t j
  obtain ⟨hl, hh⟩ := ht t.val t.isLt
  let R := scanR (v + 1)
  let m := Zkx (v + 1) (tag t.val) t.val
  have hRv : 1 ≤ R ∧ R ≤ (d : ℤ) := by dsimp [R, scanR]; omega
  have hm : 0 < m ∧ m < 2 * (H : ℤ) + d + R := by
    dsimp [m, R, Zkx, scanR]
    have := t.isLt
    omega
  have hY : 1 - R = -(2 * (v : ℤ)) := by dsimp [R, scanR]; omega
  have hRa : R - 2 = scanR v := by dsimp [R, scanR]; omega
  have hma : m - 1 = Zkx v (tag t.val) t.val := by dsimp [m, Zkx]; omega
  have h0 : tag t.val ≠ 0 := by omega
  change vecMul (fun r => Zky s (v + 1) tag t r) (ZbY H d s (qInt s (-(2 * (v : ℤ))))) j = _
  simp only [Zky, if_neg h0]
  have ht' := congrFun (ZiT hs R m hRv hm) j
  rw [hY, hRa, Pi.smul_apply, smul_eq_mul, hma] at ht'
  change vecMul (ZiS H d s R m) _ j =
    qInt s (m - 1) * ZiS H d s (scanR v) (Zkx v (tag t.val) t.val) j
  rw [hma]
  exact ht'
theorem ZkF (H d s v : ℕ) (tag : ℕ → ℕ) (ht : ∀ t < H, 0 < tag t) :
    (ZkB H d s (v + 1) tag * ((-1 : Zas) ^ H) * qInt s (-(H.choose 2 : ℤ))) *
      (∏ t : Fin H, qInt s (Zkx (v + 1) (tag t.val) t.val - 1)) = ZkB H d s v tag := by
  let a (t : Fin H) := ZkA d s (v + 1) (tag t.val)
  let b (t : Fin H) := (-1 : Zas) * qInt s (-(t.val : ℤ))
  let f (t : Fin H) := Zkx (v + 1) (tag t.val) t.val - 1
  have hb : (∏ t : Fin H, b t) = (-1 : Zas) ^ H * qInt s (-(H.choose 2 : ℤ)) := by
    dsimp [b]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Zdi, Finset.sum_neg_distrib, ← cast_sum, Fin.sum_univ_eq_sum_range (fun i : ℕ => i),
      sum_range_id, Nat.choose_two_right]
  calc
    _ = ∏ t : Fin H, (a t * b t) * qInt s (f t) := by
      simp only [Finset.prod_mul_distrib, hb, ZkB, a, f]
      ring
    _ = _ := by
      apply Finset.prod_congr rfl
      intro t _
      have he : -(t.val : ℤ) + f t = (tag t.val : ℤ) + v - 1 := by dsimp [f, Zkx]; push_cast; ring
      calc
        _ = a t * ((-1 : Zas) * (qInt s (-(t.val : ℤ)) * qInt s (f t))) := by dsimp [b]; ring
        _ = _ := by rw [← Zau, he]; exact ZkC d s v _ (ht t.val t.isLt)
theorem ZkG {H d s v : ℕ} {tag : ℕ → ℕ}
    (ht : ∀ t < H, v + 1 ≤ tag t ∧ tag t + v ≤ d + 1) (i : Fin H) (j : Fin (H + d))
    (hj : j.val < 2 * v - 1) : Zky (H := H) (d := d) s v tag i j = 0 := by
  obtain ⟨hl, hh⟩ := ht i.val i.isLt
  rw [Zky, if_neg (by omega), Zku, Zkr]
  all_goals
    simp only [Zkx, scanR, ZiM]
    have := i.isLt
    omega
theorem ZkH {H d s v c : ℕ} (tag tag' : ℕ → ℕ)
    (ht : ∀ t < H, v + 1 ≤ tag t ∧ tag t + v ≤ d + 1)
    (hnew : ∀ t < c, tag' t = v) (hold : ∀ t < H, tag' (c + t) = tag t) :
    ZiZ (H := H) (d := d) (Zky s v tag) s (2 * v - 1) c = Zky s v tag' := by
  apply Matrix.ext
  intro i j
  by_cases hi : i.val < c
  · rw [ZiZ, dif_pos hi, Zky, hnew i.val hi]
    by_cases hv : v = 0
    · simp [hv, Zkt]
    · have hR : ((2 * v - 1 : ℕ) : ℤ) = scanR v := by unfold scanR; omega
      have hm : ((2 * v - 1 + i.val : ℕ) : ℤ) = Zkx v v i.val := by unfold Zkx; omega
      rw [if_neg hv, ← hR, ← hm, Zku]
      simp only [ZiM]
      have := j.isLt
      omega
  · have hi' : i.val - c < H := by have := i.isLt; omega
    obtain ⟨hl, hh⟩ := ht _ hi'
    have he : c + (i.val - c) = i.val := by omega
    have htag : tag' i.val = tag (i.val - c) := by simpa only [he] using hold (i.val - c) hi'
    have hn : tag (i.val - c) ≠ 0 := by omega
    let m := Zkx v (tag (i.val - c)) (i.val - c)
    have hm : Zkx v (tag (i.val - c)) i.val = m + c := by dsimp [m, Zkx]; omega
    rw [ZiZ, dif_neg hi, Zky, htag, if_neg hn, hm]
    by_cases hj : c ≤ j.val
    · rw [dif_pos hj, Zkv _ _ c j hj, Zky, if_neg hn]
    · rw [dif_neg hj]
      symm
      rw [Zku, Zkr]
      all_goals simp only [m, scanR, Zkx, ZiM, Nat.cast_add]; have := i.isLt; omega
theorem ZkI {S : Type*} [CommMonoid S] {H c : ℕ} (f : Fin (H + c) → S) :
    (∏ i, f i) = (∏ i : Fin c, f ⟨i.val, by have := i.isLt; omega⟩) *
      ∏ i : Fin H, f ⟨c + i.val, by have := i.isLt; omega⟩ := by
  let E : Fin c ⊕ Fin H ≃ Fin (H + c) := finSumFinEquiv.trans (finCongr (Nat.add_comm c H))
  rw [← prod_comp E, prod_sum_type]
  rfl
theorem ZkJ (H d s v c : ℕ) (tag tag' : ℕ → ℕ)
    (hnew : ∀ t < c, tag' t = v) (hold : ∀ t < H, tag' (c + t) = tag t) :
    ZkB (H + c) d s v tag' = ZkB H d s v tag * (-1 : Zas) ^ (c * (2 * v - 1)) *
      qInt s ((c : ℤ) * ((d.choose 2 : ℤ) - (2 * v - 1).choose 2)) := by
  unfold ZkB
  rw [ZkI]
  simp only [hnew _ (Fin.isLt _), hold _ (Fin.isLt _), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ZkD, mul_pow, ← pow_mul, Zax, Nat.mul_comm (2 * v - 1) c]
  ring
theorem ZkK {n : ℕ} (k : Fin (n + 1) → ℕ) : Monotone (Zkf k) := by
  intro u v huv
  apply Finset.sum_le_sum_of_subset
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact hi.trans_le huv
def ZkL {n : ℕ} (k : Fin (n + 1) → ℕ) (p : Σ i : Fin (n + 1), Fin (k i)) :
    Fin (Zaa k) := ⟨Zkf k p.1.val + p.2.val, by
  have h₁ := Zki k p.1
  have h₂ := Zkh k (p.1.val + 1)
  have h₃ := p.2.isLt
  omega⟩
theorem ZkM {n : ℕ} (k : Fin (n + 1) → ℕ) : Injective (ZkL k) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ he
  have h := congrArg val he
  change Zkf k i.val + a.val = Zkf k j.val + b.val at h
  have hi : i = j := by
    apply Fin.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm := ZkK k (show i.val + 1 ≤ j.val by omega)
      rw [Zki] at hm
      have := a.isLt
      omega
    · have hm := ZkK k (show j.val + 1 ≤ i.val by omega)
      rw [Zki] at hm
      have := b.isLt
      omega
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext (by omega))
def ZkN {n : ℕ} (k : Fin (n + 1) → ℕ) :
    (Σ i : Fin (n + 1), Fin (k i)) ≃ Fin (Zaa k) :=
  ofBijective (ZkL k) ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨ZkM k, by
      calc
        Fintype.card (Σ i : Fin (n + 1), Fin (k i)) = ∑ i, k i := by simp only [Fintype.card_sigma, Fintype.card_fin]
        _ = Fintype.card (Fin (Zaa k)) := (Fintype.card_fin _).symm⟩)
def rowTag {n : ℕ} (k : Fin (n + 1) → ℕ) (p : ℕ) : ℕ :=
  if hp : p < Zaa k then ((ZkN k).symm ⟨p, hp⟩).1.val else 0
theorem ZkO {n : ℕ} (k : Fin (n + 1) → ℕ) (p : ℕ) (hp : p < Zaa k) :
    rowTag k p ≤ n ∧ Zkf k (rowTag k p) ≤ p ∧ p < Zkf k (rowTag k p + 1) := by
  let z := (ZkN k).symm ⟨p,hp⟩
  have h := congrArg val ((ZkN k).apply_symm_apply ⟨p,hp⟩)
  change Zkf k z.1.val + z.2.val = p at h
  rw [rowTag, dif_pos hp]
  change z.1.val ≤ n ∧ Zkf k z.1.val ≤ p ∧ p < Zkf k (z.1.val + 1)
  rw [Zki]
  have h₁ := z.1.isLt
  have h₂ := z.2.isLt
  omega
theorem ZkP {n : ℕ} (k : Fin (n + 1) → ℕ) (i : Fin (n + 1)) (p : ℕ)
    (hl : Zkf k i.val ≤ p) (hh : p < Zkf k i.val + k i) : rowTag k p = i.val := by
  have hp : p < Zaa k := by have := Zkh k (i.val + 1); rw [Zki] at this; omega
  let j : Fin (k i) := ⟨p - Zkf k i.val, by omega⟩
  have he : ZkN k ⟨i, j⟩ = ⟨p, hp⟩ := by
    apply Fin.ext
    change Zkf k i.val + (p - Zkf k i.val) = p
    omega
  rw [rowTag, dif_pos hp, ← he, Equiv.symm_apply_apply]
abbrev ZkQ {n : ℕ} (k : Fin (n + 1) → ℕ) (u t : ℕ) : ℕ := rowTag k (Zkf k u + t)
theorem ZkR {n : ℕ} (k : Fin (n + 1) → ℕ) (u t : ℕ) (ht : t < Zkg k u) :
    u ≤ ZkQ k u t ∧ ZkQ k u t ≤ n := by
  let p := Zkf k u + t
  have hp : p < Zaa k := by dsimp [p]; have := Zkh k u; omega
  obtain ⟨hu, _, hi⟩ := ZkO k p hp
  change u ≤ rowTag k p ∧ rowTag k p ≤ n
  refine ⟨?_, hu⟩
  by_contra! h
  have hm := ZkK k (show rowTag k p + 1 ≤ u by omega)
  have hp' : Zkf k u ≤ p := Nat.le_add_right _ _
  exact (not_lt_of_ge (hm.trans hp')) hi
theorem ZkS {n : ℕ} (k : Fin (n + 1) → ℕ) (v : Fin (n + 1)) (t : ℕ) (ht : t < k v) :
    ZkQ k v.val t = v.val := ZkP k v _ (by omega) (by omega)
theorem ZkT {n : ℕ} (k : Fin (n + 1) → ℕ) (v : Fin (n + 1)) (t : ℕ) :
    ZkQ k v.val (k v + t) = ZkQ k (v.val + 1) t := by
  simp only [ZkQ, Zki, add_assoc]
theorem ZkU {H d s R : ℕ} (g : State H d) :
    ZiY (fun i j => rowU s (R : ℤ) (d + i.val : ℕ) j) g =
      if g = ZfX H d then 1 else 0 := by
  let M : Matrix (Fin H) (Fin H) Zas := fun i j =>
    rowU s (R : ℤ) (d + i.val : ℕ) ((Zbe g).val j)
  change M.det = _
  by_cases hg : g = ZfX H d
  · subst g
    rw [if_pos rfl, Matrix.det_of_isUpperTriangular]
    · exact Finset.prod_eq_one fun i _ => Zjl _ (ZfZ i)
    · intro i j hj
      change j.val < i.val at hj
      apply Zjk
      rw [ZfZ]
      omega
  · have hi (i : Fin H) : ((Zbe g).val i).val ≤ d + i.val := by
      change ZaY g i.rev + i.val ≤ _
      exact Nat.add_le_add_right (ZaZ g i.rev) _
    obtain ⟨i, he⟩ : ∃ i : Fin H, ((Zbe g).val i).val < d + i.val := by
      by_contra! hh
      apply hg
      apply Zbi.injective
      apply ZaS
      intro i
      rw [ZfZ]
      exact (hi i).antisymm (hh i)
    rw [if_neg hg, det_apply]
    apply sum_eq_zero
    intro σ _
    obtain ⟨j, hj⟩ : ∃ j, ((Zbe g).val j).val < d + (σ j).val := by
      by_contra! h
      have hl (j : Fin H) : (σ j).val ≤ j.val := by have := h j; have := hi j; omega
      have ht : (σ i).val < i.val := by have := h i; omega
      exact (ne_of_lt (Finset.sum_lt_sum (fun j _ => hl j) ⟨i, Finset.mem_univ i, ht⟩))
        (sum_comp σ (fun j : Fin H => j.val))
    rw [prod_eq_zero (f := fun i => M (σ i) i) (Finset.mem_univ j) (Zjk _ hj), smul_zero]
theorem ZkV {H d s R : ℕ} (hs : 0 < s) (hd : Even d) :
    vecMul (fun g : State H d => if g = ZfX H d then (1 : Zas) else 0) (ZbS s)⁻¹ =
      ZiY (fun i j => rowU s (R : ℤ) (d + i.val : ℕ) j) := by
  let v (g : State H d) : Zas := if g = ZfX H d then 1 else 0
  let B := ZbS (H := H) (d := d) s
  have hb : vecMul v B = v := by
    funext g
    rw [vecMul_apply_eq_sum]
    simp only [v, B, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Zga, (hd.mul_left H).neg_one_pow]
  change vecMul v B⁻¹ = _
  calc
    _ = vecMul (vecMul v B) B⁻¹ := by rw [hb]
    _ = v := by rw [vecMul_vecMul, Matrix.mul_nonsing_inv _ (Zdy hs), Matrix.vecMul_one]
    _ = _ := funext fun g => (ZkU g).symm
def ZkW {n : ℕ} (kind : Family) (s : ℕ) (k : Fin (n + 1) → ℕ) :
    Matrix (Fin (Zaa k)) (Fin (Zaa k + rowGap kind n)) Zas :=
  fun t r => if t.val < k 0 then Ziv t.val r else
    ∑ i : Fin (n + 1), if 0 < i.val ∧ Zab k i ≤ t.val ∧
        t.val < Zab k i + k i then
      ZiS (Zaa k) (rowGap kind n) s (-1) ((t.val : ℤ) + i.val - 1) r
    else 0
def ZkX {n : ℕ} (d s : ℕ) (k : Fin (n + 1) → ℕ) : Zas :=
  (-1 : Zas) ^ (∑ i : Fin (n + 1), (i.val - 1) * k i) *
    qInt s ((Zaa k : ℤ) * d.choose 2 -
      ∑ i : Fin (n + 1), ((i.val - 1).choose 2 : ℤ) * k i)
def ZkY (kind : Family) (n : ℕ) : Prop :=
  if kind = .typeA then 1 ≤ n else 2 ≤ n
theorem ZkZ {n : ℕ} (k : Fin (n + 1) → ℕ) : Zkf k 0 = 0 := by simp [Zkf]
theorem Zla {n : ℕ} (k : Fin (n + 1) → ℕ) : Zkg k 0 = Zaa k := by
  simp [Zkg, Zaa]
theorem Zlb {n s : ℕ} (k : Fin (n + 1) → ℕ) :
    Zky (H := Zaa k) (d := rowGap .typeD n) s 0 (ZkQ k 0) = ZkW .typeD s k := by
  apply Matrix.ext
  intro t r
  let z := (ZkN k).symm t
  let i := z.1
  have h := congrArg val ((ZkN k).apply_symm_apply t)
  change Zkf k i.val + z.2.val = t.val at h
  have hlt : z.2.val < k i := z.2.isLt
  have hl : Zkf k i.val ≤ t.val := by omega
  have hh : t.val < Zkf k i.val + k i := by omega
  have htag := ZkP k i t.val hl hh
  have h0 : t.val < k 0 ↔ i.val = 0 := by
    constructor
    · intro ht
      have he := ZkP k 0 t.val (by simp [ZkZ]) (by simpa [ZkZ] using ht)
      exact htag.symm.trans he
    · intro hi
      have hi' : i = 0 := Fin.ext hi
      simpa [hi', ZkZ] using hh
  rw [Zky, ZkQ, ZkZ, zero_add, htag, ZkW]
  by_cases hi : i.val = 0
  · rw [if_pos hi, if_pos (h0.mpr hi)]
  · rw [if_neg hi, if_neg (mt h0.mp hi), sum_eq_single i]
    · rw [if_pos ⟨Nat.pos_of_ne_zero hi, hl, hh⟩]
      simp [scanR, Zkx]
    · intro j _ hji
      apply if_neg
      rintro ⟨_, hjl, hjr⟩
      exact hji (Fin.ext ((ZkP k j t.val hjl hjr).symm.trans htag))
    · simp
theorem Zlc {n d s : ℕ} (k : Fin (n + 1) → ℕ) :
    ZkB (Zaa k) d s 0 (ZkQ k 0) = ZkX d s k := by
  have htag (i : Fin (n + 1)) (j : Fin (k i)) : ZkQ k 0 ((ZkN k ⟨i, j⟩).val) = i.val := by
    change rowTag k (Zkf k 0 + (Zkf k i.val + j.val)) = i.val
    rw [ZkZ, zero_add]
    exact ZkP k i _ (by omega) (by have := j.isLt; omega)
  have hp (i : Fin (n + 1)) : ZkA d s 0 i.val ^ k i =
      (-1 : Zas) ^ ((i.val - 1) * k i) * qInt s (((d.choose 2 : ℤ) - (i.val - 1).choose 2) * k i) := by
    rw [ZkA, Zkz, show (0 : ℕ).choose 2 = 0 by decide]
    simp only [Nat.add_zero, cast_zero, zero_mul, sub_zero, mul_pow, ← pow_mul, Zax]
  unfold ZkB
  rw [← prod_comp (ZkN k), Fintype.prod_sigma]
  simp only [comp_apply, htag, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hp]
  rw [Finset.prod_mul_distrib, prod_pow_eq_pow_sum, Zdi, ZkX]
  congr 2
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, ← cast_sum, Zaa]
  ring
def Zld {n : ℕ} (s : ℕ) (k : Fin (n + 1) → ℕ) (u : ℕ) : Prop :=
  vecMul (Zkm s k u) (ZbS s)⁻¹ =
    ZkB (Zkg k u) (rowGap .typeD n) s u (ZkQ k u) • ZiY (Zky s u (ZkQ k u))
theorem Zle {n H s : ℕ} (hn : 2 ≤ n) (hs : 0 < s) (k : Fin (n + 1) → ℕ)
    (v : Fin (n + 1)) (hv : v.val < n) (hH : Zkg k (v.val + 1) = H) (tag : ℕ → ℕ)
    (ht : ∀ t < H, v.val + 1 ≤ tag t ∧ tag t + v.val ≤ rowGap .typeD n + 1)
    (ho : ∀ t < H, tag t = ZkQ k (v.val + 1) t)
    (h : vecMul (dMid s H hn k v) (ZbS s)⁻¹ =
      ZkB H (rowGap .typeD n) s v.val tag • ZiY (Zky s v.val tag)) :
    Zld s k v.val := by
  subst H
  let H := Zkg k (v.val + 1)
  let d := rowGap .typeD n
  let c := k v
  let tag' := ZkQ k v.val
  have hd := ZjS hn
  have hnew : ∀ t < c, tag' t = v.val := ZkS k v
  have hold : ∀ t < H, tag' (c + t) = tag t := fun t h => (ZkT k v t).trans (ho t h).symm
  have hi := Zjq hs (2 * v.val - 1) c (by omega)
    (dMid s H hn k v) (Zky s v.val tag) (ZkB H d s v.val tag)
    (Zkp hn k v hv) (ZkG ht) h
  rw [Zko hn k v hv, ← ZkJ H d s v.val c tag tag' hnew hold,
    ZkH tag tag' ht hnew hold] at hi
  have hL : H + c = Zkg k v.val := Zkj k v
  rw [hL] at hi
  exact hi
theorem Zlf {n s : ℕ} (hn : 2 ≤ n) (hs : 0 < s) (k : Fin (n + 1) → ℕ)
    (v : Fin (n + 1)) (hv : v.val + 1 < n) (h : Zld s k (v.val + 1)) :
    Zld s k v.val := by
  let H := Zkg k (v.val + 1)
  let d := rowGap .typeD n
  let tag := ZkQ k (v.val + 1)
  have hd := ZjS hn
  have ht (t : ℕ) (hh : t < H) : v.val + 1 ≤ tag t ∧ tag t + v.val ≤ d := by
    obtain ⟨h₁, h₂⟩ := ZkR k (v.val + 1) t hh
    exact ⟨h₁, by change ZkQ k (v.val + 1) t + v.val ≤ rowGap .typeD n; omega⟩
  apply Zle hn hs k v (by omega) (H := H) rfl tag
    (fun t hh => ⟨(ht t hh).1, (ht t hh).2.trans (le_succ _)⟩) (fun _ _ => rfl)
  have hb := Zjs hs (qInt s (-(2 * (v.val : ℤ))))
    (ZkB H d s (v.val + 1) tag) (Zkm s k (v.val + 1)) (Zky s (v.val + 1) tag) h
  rw [Zkn hn k v hv, ZkE hs v.val tag (by omega) ht, Zkw,
    smul_smul, ZkF H d s v.val tag (fun t hh => by have := (ht t hh).1; omega)] at hb
  exact hb
theorem Zlg {n s : ℕ} (hn : 2 ≤ n) (hs : 0 < s) (k : Fin (n + 1) → ℕ) :
    Zld s k (n - 1) := by
  let v : Fin (n + 1) := ⟨n - 1, by omega⟩
  let H := k (Fin.last n)
  let d := rowGap .typeD n
  let R := 2 * v.val - 1
  have hv : v.val = n - 1 := rfl
  have hvn : v.val < n := by omega
  have hu : v.val + 1 = n := by omega
  have hd := ZjS hn
  have hd' : d = v.val + v.val := by dsimp [d]; omega
  have hH : Zkg k (v.val + 1) = H := by rw [hu, Zkk]
  have htag (t : ℕ) (ht : t < H) : n = ZkQ k (v.val + 1) t := by
    have h : t < Zkg k (v.val + 1) := hH ▸ ht
    obtain ⟨hl, hh⟩ := ZkR k (v.val + 1) t h
    omega
  change Zld s k v.val
  apply Zle hn hs k v hvn hH (fun _ => n) (fun _ _ => by
    change v.val + 1 ≤ n ∧ n + v.val ≤ rowGap .typeD n + 1
    omega) htag
  have hF : Zky (H := H) (d := d) s v.val (fun _ => n) =
      fun i j => rowU s (R : ℤ) (d + i.val : ℕ) j := by
    apply Matrix.ext
    intro i j
    rw [Zky, if_neg (by omega : n ≠ 0)]
    have hR : scanR v.val = (R : ℤ) := by dsimp [scanR, R]; omega
    have hm : Zkx v.val n i.val = ((d + i.val : ℕ) : ℤ) := by dsimp [Zkx]; omega
    rw [hR, hm, Zku]
    simp only [ZiM, Nat.cast_add]
    have hi := i.isLt
    have hj := j.isLt
    dsimp only [R]
    omega
  have he : dMid s H hn k v = (fun g => if g = ZfX H d then 1 else 0) :=
    funext (Zkq hn k v hv)
  have hB := ZkV (H := H) (R := R) hs (show Even d from ⟨v.val, hd'⟩)
  rw [he, hF, hB]
  have hexp : Zkz d v.val n = 0 := by
    unfold Zkz
    rw [← hv, hd', ZdN]
    push_cast
    ring
  have hγ : ZkA d s v.val n = 1 := by
    unfold ZkA
    rw [(show Even (n - 1 + v.val) from ⟨v.val, by omega⟩).neg_one_pow, hexp, Zat, one_mul]
  simp [ZkB, hγ, d]
theorem Zlh {n s : ℕ} (hn : 2 ≤ n) (hs : 0 < s) (k : Fin (n + 1) → ℕ) :
    vecMul (Zgt .typeD k s) (ZbS s)⁻¹ =
      ZkX (rowGap .typeD n) s k • ZiY (ZkW .typeD s k) := by
  have h (u : ℕ) (hu : u ≤ n - 1) : Zld s k u := by
    induction hu using Nat.decreasingInduction with
    | self => exact Zlg hn hs k
    | of_succ u hu ih => exact Zlf hn hs k ⟨u, by omega⟩ (by dsimp; omega) ih
  have h₀ := h 0 (Nat.zero_le _)
  unfold Zld Zkm at h₀
  rw [Zla, ZjL, Zlc, Zlb] at h₀
  exact h₀
theorem Zli {n : ℕ} (kind : Family) (k : Fin (n + 1) → ℕ)
    (hd : 0 < rowGap kind n)
    (hframe : let s := scale (rowGap kind n)
      vecMul (Zgt kind k s) (ZbS s)⁻¹ =
        ZkX (rowGap kind n) s k • ZiY (ZkW kind s k)) :
    let d := rowGap kind n
    let s := scale d
    ZaN s (Zaq kind k) =
      ZkX d s k * ZeR d s 2 *
        (stack (ZkW kind s k) (Zee (Zaa k) d s 2 hd (by
          unfold s scale
          omega) (by decide))).det := by
  dsimp only at hframe ⊢
  let d := rowGap kind n
  let s := scale d
  have hs : 0 < s := by unfold s scale; omega
  let F := ZkW kind s k
  let M := Zee (Zaa k) d s 2 hd hs (by decide)
  let β := Zgt kind k s
  let γ := ZkX d s k
  let δ := ZeR d s 2
  change ZaN s (Zaq kind k) = γ * δ * (stack F M).det
  rw [Ziu kind hd k s hs]
  change dotProduct β (tail s 0) = _
  rw [Zgn hd hs, Matrix.dotProduct_mulVec, hframe]
  change dotProduct (γ • ZiY F) (δ • Zfi M) = _
  rw [smul_dotProduct, dotProduct_smul]
  change γ * (δ * (∑ h, (F.submatrix id (Zbe h).val).det * Zfi M h)) = _
  rw [← Zfk F M, mul_assoc]
def Zlj {n : ℕ} (k : Fin (n + 1) → ℕ) (i : Fin n) : ℕ :=
  (∑ j : Fin (n + 1), if i.val < j.val then k j else 0) + (n - i.val)
def Zlk {n : ℕ} (kind : Family) (k : Fin (n + 1) → ℕ) : ℕ :=
  2 * n + 2 * Zaa k + if kind = .typeA then 1 else 0
def Zll {n : ℕ} (kind : Family) (k : Fin (n + 1) → ℕ) (i : Fin n) : ℚ :=
  (Zlj k i : ℚ) - if kind = .typeD then 1 / 2 else 0
def Zlm {n : ℕ} {S : Type} [CommMonoid S] (f : Fin n → Fin n → S) : S :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (i < ·), f i j
def Zln {n : ℕ} (kind : Family) (s : ℕ) (k : Fin (n + 1) → ℕ) : Zas :=
  let m := Zlk kind k
  ZaG s m m ^ n *
    (if kind = .typeA then ∏ i : Fin n, ZaM s (Zlj k i) m else 1) *
    Zlm (fun i j => ZaM s (Zlj k i - Zlj k j) m *
      ZaM s (Zlj k i + Zlj k j - if kind = .typeD then 1 else 0) m)
def Zlo (kind : Family) (s n : ℕ) : Zas :=
  if kind = .typeA then ZaG s 1 1 ^ n
  else ZaG s 2 2 * ZaG s 1 1 ^ (n - 1)
def Zlp (d : ℕ) {n : ℕ} (j : Fin n) (r : ℤ) : ℤ :=
  (d : ℤ) * (r * (r - 1) / 2) + j.val * r
theorem Zlq (r : ℤ) : 0 ≤ r * (r - 1) / 2 := by
  apply Int.ediv_nonneg _ (by decide)
  by_cases h : r ≤ 0
  · exact mul_nonneg_of_nonpos_of_nonpos h (by omega)
  · exact mul_nonneg (by omega) (by omega)
theorem Zlr {d n : ℕ} (j : Fin n) (hj : j.val ≤ d) (r : ℤ) :
    0 ≤ Zlp d j r := by
  unfold Zlp
  by_cases hr : 0 ≤ r
  · exact add_nonneg (mul_nonneg (by positivity) (Zlq r))
      (mul_nonneg (by positivity) hr)
  · have hr' : r ≤ -1 := by omega
    have hc : -r ≤ r * (r - 1) / 2 := by
      apply (Int.le_ediv_iff_mul_le (by decide : (0 : ℤ) < 2)).mpr
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (show r ≤ 0 by omega) (show r + 1 ≤ 0 by omega)]
    have hJ : (j.val : ℤ) ≤ d := by exact_mod_cast hj
    calc
      (0 : ℤ) ≤ ((d : ℤ) - j.val) * (-r) := mul_nonneg (sub_nonneg.mpr hJ) (by omega)
      _ = (d : ℤ) * (-r) + j.val * r := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hc (natCast_nonneg d)) le_rfl
theorem Zls {d n : ℕ} (hd : 0 < d) (j : Fin n) (r T : ℤ) :
    (2 * T + 1) * |r| ≤ 2 * Zlp d j r + (T + j.val + 1)^2 + 1 := by
  have hd' : (1 : ℤ) ≤ d := by exact_mod_cast hd
  have hq := Zlq r
  have hdiv := Int.mul_ediv_add_emod (r * (r - 1)) 2
  have hrem := Int.emod_lt_of_pos (r * (r - 1)) (by decide : (0 : ℤ) < 2)
  have hmod : (r * (r - 1)) % 2 ≤ 1 := by omega
  have hmul : r * (r - 1) / 2 ≤ (d : ℤ) * (r * (r - 1) / 2) :=
    le_mul_of_one_le_left hq hd'
  have hJ : 0 ≤ (j.val : ℤ) * (r + |r|) := mul_nonneg (by positivity) (by linarith [neg_abs_le r])
  have hm := le_abs_self r
  have hs := sq_nonneg (|r| - (T + j.val + 1))
  have hsq : |r| ^ 2 = r ^ 2 := sq_abs r
  unfold Zlp
  nlinarith only [hdiv, hmod, hmul, hm, hJ, hs, hsq]
theorem Zlt {d n : ℕ} (hd : 0 < d) (j : Fin n) (m : ℤ) :
    {r : ℤ | Zlp d j r = m}.Finite := by
  let B := 2 * m + ((j.val : ℤ) + 1)^2 + 1
  apply (Set.finite_Icc (-B) B).subset
  intro r hr
  change Zlp d j r = m at hr
  apply abs_le.mp
  have hh := Zls hd j r 0
  simpa only [B, zero_add, mul_zero, one_mul, hr] using hh
def Zlu (d : ℕ) {n : ℕ} (j : Fin n) (r : ℤ) : ℤ :=
  (d : ℤ) * r + j.val + 1 - n
theorem Zlv {s m d n : ℕ} (hs : 0 < s) (hm : 0 < m) (hd : 0 < d)
    (j : Fin n) (hj : j.val ≤ d) (x : ℚ) :
    ∃ C : ℤ, ∀ r w : ℤ, |w| ≤ (d : ℤ) * |r| + |(j.val : ℤ) + 1 - n| + 1 →
      |r| - C ≤ (s : ℤ) * ((m : ℤ) * Zlp d j r) + ⌊(s : ℚ) * (x * w)⌋ := by
  let A := ⌈|(s : ℚ) * x|⌉
  let B := |(j.val : ℤ) + 1 - n| + 1
  let T := A * d + 1
  let C := (T + j.val + 1)^2 + 1 + A * B
  refine ⟨C, fun r w hw => ?_⟩
  have ha : |(s : ℚ) * x| ≤ (A : ℚ) := Int.le_ceil _
  have hA : (0 : ℚ) ≤ A := (abs_nonneg _).trans ha
  have hw' : |w| ≤ (d : ℤ) * |r| + B := by unfold B; linarith
  have hb : |(w : ℚ)| ≤ (↑((d : ℤ) * |r| + B) : ℚ) := by exact_mod_cast hw'
  have hprod : |((s : ℚ) * x) * w| ≤ (A : ℚ) * (↑((d : ℤ) * |r| + B) : ℚ) := by
    rw [abs_mul]
    exact mul_le_mul ha hb (abs_nonneg _) hA
  have hf : -(A * ((d : ℤ) * |r| + B)) ≤ ⌊(s : ℚ) * (x * w)⌋ := by
    apply Int.le_floor.mpr
    push_cast
    rw [← mul_assoc]
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_abs, Int.cast_natCast] using
      (neg_le_neg hprod).trans (neg_abs_le _)
  have hg := Zls hd j r T
  have hdg := Zlr j hj r
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  have hs' : (1 : ℤ) ≤ s := by exact_mod_cast hs
  have hscale : Zlp d j r ≤ (s : ℤ) * ((m : ℤ) * Zlp d j r) :=
    (le_mul_of_one_le_left hdg hm').trans (le_mul_of_one_le_left (mul_nonneg (by positivity) hdg) hs')
  change (2 * (A * d + 1) + 1) * |r| ≤
    2 * Zlp d j r + (T + j.val + 1)^2 + 1 at hg
  dsimp only [C]
  nlinarith only [hg, hscale, hf, abs_nonneg r, sq_nonneg (T + j.val + 1)]
def Zlw (kind : Family) (r : ℤ) : ℚ :=
  if kind = .typeA ∧ r % 2 = 1 then -1 else 1
def Zlx {n : ℕ} (kind : Family) (s : ℕ) (k : Fin (n + 1) → ℕ) (i j : Fin n)
    (r : ℤ) : Zas :=
  let d := rowGap kind n
  let e := Zlu d j r
  let x := Zll kind k i
  HahnSeries.C (Zlw kind r) * qInt s ((Zlk kind k : ℤ) * Zlp d j r) *
    (qRat s (x * e) + if kind = .typeA then -qRat s (x * (1 - e : ℤ)) else qRat s (x * (-e)))
theorem Zly {n s : ℕ} (kind : Family) (hn : ZkY kind n) (hs : 0 < s)
    (k : Fin (n + 1) → ℕ) (i j : Fin n) :
    Set.IsPWO (⋃ r : ℤ, (Zlx kind s k i j r).support) ∧
      ∀ e, {r : ℤ | (Zlx kind s k i j r).coeff e ≠ 0}.Finite := by
  let d := rowGap kind n
  let m := Zlk kind k
  let x := Zll kind k i
  let e := Zlu d j
  let e' (r : ℤ) := if kind = .typeA then 1 - e r else -e r
  let E (u : ℤ → ℤ) (r : ℤ) := (s : ℤ) * ((m : ℤ) * Zlp d j r) + ⌊(s : ℚ) * (x * u r)⌋
  have hn' : 0 < n := by cases kind <;> simp [ZkY] at hn <;> omega
  have hd : 0 < d := by cases kind <;> simp [d, rowGap, ZkY] at hn ⊢ <;> omega
  have hm : 0 < m := by unfold m Zlk; omega
  have hj : j.val ≤ d := by
    have := j.isLt
    cases kind <;> simp [d, rowGap, ZkY] at hn ⊢ <;> omega
  obtain ⟨C, hC⟩ := Zlv hs hm hd j hj x
  have he (r : ℤ) : |e r| ≤ (d : ℤ) * |r| + |(j.val : ℤ) + 1 - n| := by
    rw [show e r = (d : ℤ) * r + ((j.val : ℤ) + 1 - n) by dsimp [e, Zlu]; ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (natCast_nonneg d)])
  have he' (r : ℤ) : |e' r| ≤ (d : ℤ) * |r| + |(j.val : ℤ) + 1 - n| + 1 := by
    by_cases hk : kind = .typeA
    · simp only [e', if_pos hk]
      have h := abs_add_le (1 : ℤ) (-e r)
      rw [abs_one, abs_neg, ← sub_eq_add_neg] at h
      linarith only [h, he r]
    · simp only [e', if_neg hk, abs_neg]
      linarith [he r]
  have hsplit (r : ℤ) : Zlx kind s k i j r =
      HahnSeries.single (E e r) (Zlw kind r) +
        HahnSeries.single (E e' r) (if kind = .typeA then -Zlw kind r else Zlw kind r) := by
    by_cases hk : kind = .typeA <;>
      simp only [Zlx, qInt, qRat, HahnSeries.C_apply, hk, if_true, if_false, E, e', e, d, m, x,
        mul_add, HahnSeries.single_mul_single, Int.cast_neg, mul_neg, HahnSeries.single_neg, zero_add, mul_one]
  have hlow (r z : ℤ) (hz : (Zlx kind s k i j r).coeff z ≠ 0) : |r| - C ≤ z := by
    by_contra! h
    have h₁ : |r| - C ≤ E e r := hC r (e r) (by linarith [he r])
    have h₂ : |r| - C ≤ E e' r := hC r (e' r) (he' r)
    apply hz
    rw [hsplit, HahnSeries.coeff_add, coeff_single_of_ne (ne_of_lt (h.trans_le h₁)),
      coeff_single_of_ne (ne_of_lt (h.trans_le h₂)), add_zero]
  refine ⟨BddBelow.isWF ⟨-C, ?_⟩ |>.isPWO, ?_⟩
  · intro z hz
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hz
    have h := hlow r z hr
    linarith [abs_nonneg r]
  · intro z
    apply (Set.finite_Icc (-(z + C)) (z + C)).subset
    intro r hr
    exact abs_le.mp (by have h := hlow r z hr; linarith)
def Zlz {n s : ℕ} (kind : Family) (hn : ZkY kind n) (hs : 0 < s)
    (k : Fin (n + 1) → ℕ) : Zas :=
  (∏ i : Fin n, qRat s (Zll kind k i * (n - i.val - 1 : ℕ))) *
    (Matrix.of fun i j : Fin n => Zca (Zlx kind s k i j)
      (Zly kind hn hs k i j).1 (Zly kind hn hs k i j).2).det
def ZlA (kind : Family) : Zas := if kind = .typeA then 2 else 4
abbrev ZlB (n : ℕ) := AddMonoidAlgebra ℚ (Fin n → ℤ)
instance laurentCoeff_isDomain (n : ℕ) : IsDomain (ZlB n) := by
  unfold ZlB
  infer_instance
def ZlC {n : ℕ} (e : Fin n → ℤ) : ZlB n := AddMonoidAlgebra.single e 1
theorem ZlD (n : ℕ) : ZlC (0 : Fin n → ℤ) = 1 := rfl
theorem ZlE {n : ℕ} (e f : Fin n → ℤ) :
    ZlC (e + f) = ZlC e * ZlC f := by
  simp [ZlC]
def ZlF {n : ℕ} (i : Fin n) (v : Fin n → ℤ) : (Fin n → ℤ) →+ (Fin n → ℤ) where
  toFun e := e - e i • v
  map_zero' := by simp
  map_add' e f := by
    funext j
    simp [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul]
    ring
def ZlG {n : ℕ} (i : Fin n) (v : Fin n → ℤ) : ZlB n →ₐ[ℚ] ZlB n :=
  AddMonoidAlgebra.mapDomainAlgHom ℚ ℚ (ZlF i v)
theorem ZlH {n : ℕ} (i : Fin n) (v e : Fin n → ℤ) (c : ℚ) :
    ZlG i v (AddMonoidAlgebra.single e c) =
      AddMonoidAlgebra.single (ZlF i v e) c := by
  simp [ZlG, AddMonoidAlgebra.mapDomainAlgHom_apply]
theorem ZlI {n : ℕ} (v : Fin n → ℤ) (m : ℤ) :
    ZlC v - 1 ∣ ZlC (m • v) - 1 := by
  have step (a b : Fin n → ℤ) (ha : ZlC v - 1 ∣ ZlC a - 1)
      (hb : ZlC v - 1 ∣ ZlC b - 1) :
      ZlC v - 1 ∣ ZlC (a + b) - 1 := by
    rw [ZlE, show ZlC a * ZlC b - 1 =
        (ZlC a - 1) * ZlC b + (ZlC b - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left ha _) hb
  have hneg : ZlC v - 1 ∣ ZlC (-v) - 1 := by
    refine ⟨-ZlC (-v), ?_⟩
    have hprod : ZlC v * ZlC (-v) = 1 := by
      rw [← ZlE, add_neg_cancel, ZlD]
    rw [mul_neg, sub_mul, hprod, one_mul, neg_sub]
  induction m using Int.induction_on with
  | zero => simp [ZlD]
  | succ i ih =>
    simp only [add_zsmul, one_zsmul]
    exact step _ _ ih dvd_rfl
  | pred i ih =>
    rw [show (-(i : ℤ) - 1) • v = (-(i : ℤ)) • v + -v by rw [sub_zsmul, one_zsmul]]
    exact step _ _ ih hneg
theorem ZlJ {n : ℕ} (i : Fin n) (v : Fin n → ℤ)
    (f : ZlB n) (hf : ZlG i v f = 0) : 1 - ZlC v ∣ f := by
  suffices h : ZlC v - 1 ∣ f - ZlG i v f from by
    rw [hf, sub_zero] at h
    simpa only [neg_sub] using h.neg_left
  clear hf
  induction f using induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, add_sub_add_comm]
    exact dvd_add hf hg
  | single e c =>
    rw [ZlH]
    have he : ZlF i v e + e i • v = e := sub_add_cancel _ _
    rw [← show AddMonoidAlgebra.single (ZlF i v e) c * (ZlC (e i • v) - 1) =
        AddMonoidAlgebra.single e c - AddMonoidAlgebra.single (ZlF i v e) c by
      rw [mul_sub, mul_one, ZlC, AddMonoidAlgebra.single_mul_single, he, mul_one]]
    exact dvd_mul_of_dvd_right (ZlI v (e i)) _
theorem ZlK (n : ℕ) :
    Injective (@ZlC n) := AddMonoidAlgebra.of_injective
theorem ZlL {n : ℕ} (i : Fin n) (v w : Fin n → ℤ)
    (h : ZlF i v w ≠ 0) : ZlG i v (1 - ZlC w) ≠ 0 := by
  rw [map_sub, map_one, ZlC, ZlH]
  change 1 - ZlC (ZlF i v w) ≠ 0
  intro he
  exact h (ZlK n ((sub_eq_zero.mp he).symm))
theorem ZlM {n : ℕ} {ι : Type} (S : Finset ι)
    (i : ι → Fin n) (v : ι → Fin n → ℤ) (f : ZlB n)
    (hf : ∀ a ∈ S, ZlG (i a) (v a) f = 0)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ZlF (i a) (v a) (v b) ≠ 0) :
    (∏ a ∈ S, (1 - ZlC (v a))) ∣ f := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a S ha ih =>
    obtain ⟨g, hg⟩ := ZlJ (i a) (v a) f (hf a (mem_insert_self _ _))
    have hgzero (b : ι) (hb : b ∈ S) : ZlG (i b) (v b) g = 0 := by
      have hzero := hf b (mem_insert_of_mem hb)
      rw [hg, map_mul] at hzero
      exact (mul_eq_zero.mp hzero).resolve_left (ZlL _ _ _
        (hsep b (mem_insert_of_mem hb) a (mem_insert_self _ _)
          (fun h => ha (h ▸ hb))))
    obtain ⟨p, hp⟩ := ih g hgzero
      (fun b hb c hc => hsep b (mem_insert_of_mem hb) c (mem_insert_of_mem hc))
    exact ⟨p, by rw [prod_insert ha, hg, hp, mul_assoc]⟩
theorem ZlN {R : Type} [CommRing R] (c : R) (f : PowerSeries R)
    (hf : ∀ i, c ∣ PowerSeries.coeff i f) : PowerSeries.C c ∣ f := by
  classical
  refine ⟨mk fun i => (hf i).choose, ?_⟩
  ext i
  rw [PowerSeries.coeff_C_mul, coeff_mk]
  exact (hf i).choose_spec
def xPower {n : ℕ} (i : Fin n) (e : ℤ) : ZlB n := ZlC (Pi.single i e)
def ZlO {n : ℕ} (kind : Family) : PowerSeries (ZlB n) :=
  let d := rowGap kind n
  let f : Matrix (Fin n) (Fin n) (PowerSeries (ZlB n)) := fun i j =>
    mk fun N => ∑ᶠ r : ℤ, if Zlp d j r = N then
      (algebraMap ℚ (ZlB n) (Zlw kind r)) *
      (xPower i (Zlu d j r) + if kind = .typeA then -xPower i (1 - Zlu d j r)
        else xPower i (-Zlu d j r)) else 0
  (∏ i : Fin n, PowerSeries.C (xPower i ((n : ℤ) - i.val - 1))) * f.det
def ZlP {R : Type} [CommRing R] (x xinv : R) : PowerSeries R :=
  ZaD (fun j => 1 - PowerSeries.C x * PowerSeries.X ^ j) *
  ZaD (fun j => 1 - PowerSeries.C xinv * PowerSeries.X ^ (j + 1))
def ZlQ (n : ℕ) (kind : Family) : PowerSeries (ZlB n) :=
  (if kind = .typeA then ∏ i : Fin n, ZlP (xPower i 1) (xPower i (-1)) else 1) *
    Zlm (fun i j =>
      ZlP (xPower i 1 * xPower j (-1)) (xPower i (-1) * xPower j 1) *
      ZlP (xPower i 1 * xPower j 1) (xPower i (-1) * xPower j (-1)))
section GradedEval
abbrev Ex (n : ℕ) := Fin n → ℤ
abbrev PS (n : ℕ) := PowerSeries (ZlB n)
abbrev LS (n : ℕ) := LaurentSeries (ZlB n)
def grade {n : ℕ} (w : Ex n →+ ℤ) : ZlB n →+* LS n :=
  liftNCRingHom (HahnSeries.C.comp AddMonoidAlgebra.singleZeroRingHom) {
    toFun e := HahnSeries.single (w e.toAdd) (ZlC e.toAdd)
    map_one' := by change HahnSeries.single (w 0) (ZlC 0) = 1; simp [ZlD]
    map_mul' e f := by
      change HahnSeries.single (w (e.toAdd + f.toAdd)) (ZlC (e.toAdd + f.toAdd)) = _
      rw [map_add, ZlE, HahnSeries.single_mul_single] } (fun _ _ => Commute.all _ _)
theorem ZlR {n : ℕ} (w : Ex n →+ ℤ) (e : Ex n) (c : ℚ) :
    grade w (AddMonoidAlgebra.single e c) = HahnSeries.single (w e) (AddMonoidAlgebra.single e c) := by
  rw [grade, liftNCRingHom_single]
  change HahnSeries.single (0 : ℤ) (AddMonoidAlgebra.single 0 c) *
    HahnSeries.single (w e) (AddMonoidAlgebra.single e 1) = _
  rw [HahnSeries.single_mul_single, zero_add, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
theorem ZlS {n : ℕ} (w : Ex n →+ ℤ) (f : ZlB n) (u : ℤ) (e : Ex n) :
    ((grade w f).coeff u).coeff e = if u = w e then f.coeff e else 0 := by
  induction f using induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg]
    split_ifs <;> simp
  | single d c =>
    rw [ZlR]
    by_cases h : d = e
    · subst d
      by_cases he : u = w e <;> simp [he, HahnSeries.coeff_single, AddMonoidAlgebra.coeff_single]
    · by_cases he : u = w d <;> simp [he, h, HahnSeries.coeff_single, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply]
def tmono {n : ℕ} (u : ℤ) : LS n := HahnSeries.single u 1
def ZlT {n : ℕ} (m : ℤ) (w : Ex n →+ ℤ) (f : PS n) (a : ℕ) : LS n :=
  tmono (m * a) * grade w (PowerSeries.coeff a f)
theorem ZlU {n : ℕ} (m : ℤ) (w : Ex n →+ ℤ)
    (f : PS n) (a : ℕ) (u : ℤ) (e : Ex n) :
    ((ZlT m w f a).coeff u).coeff e =
      if u = m * a + w e then (PowerSeries.coeff a f).coeff e else 0 := by
  rw [ZlT, tmono, coeff_single_mul, one_mul, ZlS]
  simp only [sub_eq_iff_eq_add, add_comm (w e)]
def ZlV {n : ℕ} (m : ℤ) (w : Ex n →+ ℤ) (f : PS n) (B : ℤ) : Prop :=
  ∀ a : ℕ, (((a : ℤ) - B : ℤ) : WithTop ℤ) ≤ (ZlT m w f a).orderTop
def ZlW {n : ℕ} {m : ℤ} {w : Ex n →+ ℤ} {f : PS n} {B : ℤ}
    (h : ZlV m w f B) : SummableFamily ℤ (ZlB n) ℕ where
  toFun := ZlT m w f
  isPWO_iUnion_support' := by
    refine BddBelow.isWF ⟨-B, fun u hu => ?_⟩ |>.isPWO
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hu
    have hh := (h a).trans (orderTop_le_of_coeff_ne_zero ha)
    have hh' : (a : ℤ) - B ≤ u := coe_le_coe.mp hh
    omega
  finite_co_support' u := by
    apply Set.Finite.to_subtype
    apply (Set.finite_Iic (u + B).toNat).subset
    intro a ha
    have hh := (h a).trans (orderTop_le_of_coeff_ne_zero ha)
    have hh' : (a : ℤ) - B ≤ u := coe_le_coe.mp hh
    change a ≤ (u + B).toNat
    omega
def ZlX {n : ℕ} {m : ℤ} {w : Ex n →+ ℤ} {f : PS n} {B : ℤ}
    (h : ZlV m w f B) : LS n := (ZlW h).hsum
def ZlY {n : ℕ} (e : Ex n) : ZlB n →+ ℚ where
  toFun f := f.coeff e
  map_zero' := rfl
  map_add' _ _ := by simp
theorem ZlZ {n : ℕ} {m : ℤ} {w : Ex n →+ ℤ} {f : PS n} {B : ℤ}
    (h : ZlV m w f B) (a : ℤ) (e : Ex n) (hm : m ≠ 0) :
    ((ZlX h).coeff (m * a + w e)).coeff e =
      if a < 0 then 0 else (PowerSeries.coeff a.toNat f).coeff e := by
  let u := m * a + w e
  let S := insert a.toNat ((ZlW h).finite_co_support u).toFinset
  have hS : {b : ℕ | (ZlW h b).coeff u ≠ 0} ⊆ ↑S := by
    intro b hb
    apply mem_insert_of_mem
    exact ((ZlW h).finite_co_support u).mem_toFinset.mpr hb
  change ZlY e ((ZlW h).hsum.coeff u) = _
  rw [SummableFamily.coeff_hsum_eq_sum_of_subset hS, map_sum]
  change (∑ b ∈ S, ((ZlT m w f b).coeff u).coeff e) = _
  simp_rw [ZlU]
  have hb (b : ℕ) : u = m * b + w e ↔ a = b := by
    simp only [u, add_left_inj]
    exact ⟨mul_left_cancel₀ hm, congrArg (m * ·)⟩
  simp_rw [hb]
  split_ifs with ha
  · apply sum_eq_zero
    intro b _
    exact if_neg (by omega)
  · rw [sum_eq_single a.toNat, if_pos (toNat_of_nonneg (by omega)).symm]
    · intro b _ hb
      exact if_neg fun he => hb (by omega)
    · intro hs
      exact (hs (mem_insert_self _ _)).elim
theorem Zma {n : ℕ} {m : ℤ} {w : Ex n →+ ℤ} {f g : PS n} {B C : ℤ}
    (hf : ZlV m w f B) (hg : ZlV m w g C)
    (hm : m ≠ 0) (h : ZlX hf = ZlX hg) : f = g := by
  apply PowerSeries.ext
  intro a
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro e
  have hh := congrArg (fun z : LS n => (z.coeff (m * (a : ℤ) + w e)).coeff e) h
  simpa only [ZlZ _ _ _ hm, if_neg (not_lt_of_ge (natCast_nonneg a)),
    Int.toNat_natCast] using hh
def Zmb {n : ℕ} (i : Fin n) (sgn : ℤ) : Ex n →+ ℤ where
  toFun e := sgn * e i
  map_add' e f := by simp only [Pi.add_apply, mul_add]
  map_zero' := mul_zero _
theorem Zmc {n : ℕ} (f : PS n)
    (h : ∀ i : Fin n, ∃ B C, ∃ hm : ZlV 2 (Zmb i (-1)) f B,
      ∃ hp : ZlV 2 (Zmb i 1) f C, ZlX hm = ZlX hp) :
    ∃ s : PowerSeries ℚ, f = map (algebraMap ℚ (ZlB n)) s := by
  have hz : ∀ e : Ex n, e ≠ 0 → ∀ a, (PowerSeries.coeff a f).coeff e = 0 := by
    intro e he a
    by_contra ha
    have hex : ∃ a, (PowerSeries.coeff a f).coeff e ≠ 0 := ⟨a, ha⟩
    let k := Nat.find hex
    obtain ⟨i, hi⟩ : ∃ i, e i ≠ 0 := by
      by_contra! hn
      exact he (funext hn)
    obtain ⟨B, C, hm, hp, hmp⟩ := h i
    let v (b : ℤ) := if b < 0 then 0 else (PowerSeries.coeff b.toNat f).coeff e
    have hv₀ : v k ≠ 0 := by simpa [v] using Nat.find_spec hex
    have hv_lt (b : ℤ) (hb : b < k) : v b = 0 := by
      unfold v
      split_ifs with hneg
      · rfl
      · by_contra hne
        have := Nat.find_min' hex (m := b.toNat) hne
        omega
    have hv (b : ℤ) : v b = v (b - e i) := by
      have heq := congrArg (fun z : LS n => (z.coeff (2 * b + Zmb i (-1) e)).coeff e) hmp
      rw [ZlZ hm b e (by decide)] at heq
      have hu : 2 * b + Zmb i (-1) e = 2 * (b - e i) + Zmb i 1 e := by
        change 2 * b + (-1) * e i = 2 * (b - e i) + 1 * e i
        ring
      rw [hu, ZlZ hp _ _ (by decide)] at heq
      exact heq
    apply hv₀
    rcases lt_or_gt_of_ne hi with hi | hi
    · have hstep := hv ((k : ℤ) + e i)
      rw [add_sub_cancel_right] at hstep
      exact hstep.symm.trans (hv_lt _ (by omega))
    · exact (hv k).trans (hv_lt _ (by omega))
  refine ⟨mk fun a => (PowerSeries.coeff a f).coeff 0, ?_⟩
  apply PowerSeries.ext
  intro a
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro e
  rw [coeff_map, coeff_mk]
  change (PowerSeries.coeff a f).coeff e =
    (AddMonoidAlgebra.single 0 ((PowerSeries.coeff a f).coeff 0)).coeff e
  by_cases he : e = 0
  · subst e; simp
  · simp [hz e he a, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, he, Ne.symm he]
theorem Zmd {n : ℕ} (m : ℤ) (w : Ex n →+ ℤ) (f g : PS n) (a : ℕ) :
    ZlT m w (f * g) a = ∑ p ∈ HasAntidiagonal.antidiagonal a,
      ZlT m w f p.1 * ZlT m w g p.2 := by
  simp only [ZlT, coeff_mul, map_sum, mul_sum]
  apply sum_congr rfl
  intro p hp
  have he : p.1 + p.2 = a := HasAntidiagonal.mem_antidiagonal.mp hp
  have ht : tmono (n := n) (m * a) = tmono (m * p.1) * tmono (m * p.2) := by
    rw [tmono, tmono, tmono, HahnSeries.single_mul_single, one_mul, ← mul_add, ← Nat.cast_add, he]
  rw [ht, map_mul]
  ring
theorem Zme {n : ℕ} {m : ℤ} {w : Ex n →+ ℤ} {f g : PS n} {B C : ℤ}
    (hf : ZlV m w f B) (hg : ZlV m w g C) (a b : ℕ) :
    ((((a : ℤ) + b - (B + C)) : ℤ) : WithTop ℤ) ≤
      (ZlT m w f a * ZlT m w g b).orderTop := by
  rw [show (a : ℤ) + b - (B + C) = ((a : ℤ) - B) + ((b : ℤ) - C) by ring, coe_add]
  exact (add_le_add (hf a) (hg b)).trans orderTop_add_le_mul
theorem Zmf {n : ℕ} {m : ℤ} {w : Ex n →+ ℤ} {f g : PS n} {B C : ℤ}
    (hf : ZlV m w f B) (hg : ZlV m w g C) :
    ZlV m w (f * g) (B + C) := by
  intro a
  rw [le_orderTop_iff_forall, Zmd]
  intro u hu
  rw [coeff_sum]
  apply sum_eq_zero
  intro p hp
  apply coeff_eq_zero_of_lt_orderTop
  have he := HasAntidiagonal.mem_antidiagonal.mp hp
  have hh := Zme hf hg p.1 p.2
  rw [← Nat.cast_add, he] at hh
  exact hu.trans_le hh
theorem Zmg {n : ℕ} {m : ℤ} {w : Ex n →+ ℤ} {f g : PS n} {B C D : ℤ}
    (hf : ZlV m w f B) (hg : ZlV m w g C)
    (hh : ZlV m w (f * g) D) : ZlX hh = ZlX hf * ZlX hg := by
  have he : ZlX hh = ZlX (Zmf hf hg) := rfl
  rw [he]
  unfold ZlX
  rw [← SummableFamily.hsum_mul]
  apply HahnSeries.ext
  funext u
  let M := (u + B + C).toNat + 1
  let R := Finset.range M
  let S := (R ×ˢ R).filter (fun p => p.1 + p.2 < M)
  have hcut (a : ℕ) (ha : (((a : ℤ) - (B + C) : ℤ) : WithTop ℤ) ≤ u) : a ∈ R := by
    have ha' := coe_le_coe.mp ha
    apply Finset.mem_range.mpr
    change a < (u + B + C).toNat + 1
    omega
  have hR : {a | ((ZlW (Zmf hf hg)) a).coeff u ≠ 0} ⊆ ↑R := by
    intro a ha
    exact hcut a ((Zmf hf hg a).trans (orderTop_le_of_coeff_ne_zero ha))
  have hS : {a | (((ZlW hf).mul (ZlW hg)) a).coeff u ≠ 0} ⊆ ↑S := by
    intro p hp
    have ho := (Zme hf hg p.1 p.2).trans (orderTop_le_of_coeff_ne_zero hp)
    have hp' := hcut (p.1 + p.2) (by simpa only [Nat.cast_add] using ho)
    have hz : p.1 + p.2 < M := Finset.mem_range.mp hp'
    exact Finset.mem_filter.mpr ⟨mem_product.mpr
      ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, hz⟩
  rw [SummableFamily.coeff_hsum_eq_sum_of_subset hR,
    SummableFamily.coeff_hsum_eq_sum_of_subset hS]
  change (∑ a ∈ R, (ZlT m w (f * g) a).coeff u) =
    ∑ p ∈ S, (ZlT m w f p.1 * ZlT m w g p.2).coeff u
  simp_rw [Zmd, coeff_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (s := S) (t := R) (g := fun p => p.1 + p.2)
    (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)]
  apply sum_congr rfl
  intro a ha
  congr 1
  ext p
  simp only [S, Finset.mem_filter, mem_product, HasAntidiagonal.mem_antidiagonal, R, Finset.mem_range] at ha ⊢
  omega
theorem Zmh {n : ℕ} (m : ℤ) (w : Ex n →+ ℤ) (f g : PS n) (a : ℕ) :
    ZlT m w (f + g) a = ZlT m w f a + ZlT m w g a := by
  simp [ZlT, mul_add]
theorem Zmi {n : ℕ} {m : ℤ} {w : Ex n →+ ℤ} {f g : PS n} {B C : ℤ}
    (hf : ZlV m w f B) (hg : ZlV m w g C) :
    ZlV m w (f + g) (max B C) := by
  intro a
  rw [Zmh]
  apply le_trans _ min_orderTop_le_orderTop_add
  refine le_min ((coe_le_coe.mpr ?_).trans (hf a)) ((coe_le_coe.mpr ?_).trans (hg a))
  · omega
  · omega
theorem Zmj {n : ℕ} {m : ℤ} {w : Ex n →+ ℤ} {f : PS n} {B : ℤ}
    (hf : ZlV m w f B) : ZlV m w (-f) B := by
  intro a
  simpa [ZlT] using hf a
theorem Zmk {n : ℕ} {m : ℤ} {w : Ex n →+ ℤ} {f g : PS n} {B C D : ℤ}
    (hf : ZlV m w f B) (hg : ZlV m w g C) (hh : ZlV m w (f + g) D) :
    ZlX hh = ZlX hf + ZlX hg := by
  unfold ZlX
  rw [← SummableFamily.hsum_add]
  congr 1
  exact SummableFamily.ext fun a => Zmh m w f g a
theorem Zml {n : ℕ} (m : ℤ) (w : Ex n →+ ℤ) (a : ℕ) (c : ZlB n) :
    ∃ B, ZlV m w (PowerSeries.monomial a c) B := by
  let x := tmono (n := n) (m * a) * grade w c
  by_cases h : x = 0
  · refine ⟨0, fun b => ?_⟩
    by_cases hb : b = a
    · subst b; simp [ZlT, show tmono (m * ↑a) * grade w c = 0 from h]
    · simp [ZlT, PowerSeries.coeff_monomial, hb]
  · obtain ⟨v, hv⟩ := ne_top_iff_exists.mp (orderTop_ne_top.mpr h)
    refine ⟨(a : ℤ) - v, fun b => ?_⟩
    by_cases hb : b = a
    · subst b
      simpa only [ZlT, coeff_monomial_same, sub_sub_cancel] using hv.le
    · simp [ZlT, PowerSeries.coeff_monomial, hb]
theorem Zmm {n : ℕ} {m : ℤ} {w : Ex n →+ ℤ} {a : ℕ} {c : ZlB n}
    {B : ℤ} (h : ZlV m w (PowerSeries.monomial a c) B) :
    ZlX h = tmono (m * a) * grade w c := by
  unfold ZlX
  rw [← SummableFamily.hsum_single a (tmono (m * a) * grade w c)]
  congr 1
  apply SummableFamily.ext
  intro b
  change ZlT m w (PowerSeries.monomial a c) b =
    Pi.single (M := fun _ : ℕ => LS n) a (tmono (m * a) * grade w c) b
  by_cases hb : b = a
  · subst b; simp [ZlT]
  · simp [ZlT, PowerSeries.coeff_monomial, hb]
theorem Zmn {n : ℕ} (w : Ex n →+ ℤ) : Injective (grade w) := by
  intro f g h
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro e
  have he := congrArg (fun z : LS n => (z.coeff (w e)).coeff e) h
  simpa only [ZlS, if_true] using he
theorem Zmo {n : ℕ} {m : ℤ} {w : Ex n →+ ℤ} {f : PS n} {B : ℤ}
    (c : ZlB n) (hc : c ≠ 0) (h : ZlV m w (PowerSeries.C c * f) B) :
    ∃ D, ZlV m w f D := by
  have hgc : grade w c ≠ 0 := by
    rw [← map_zero (grade w)]
    exact (Zmn w).ne hc
  obtain ⟨k, hk⟩ := ne_top_iff_exists.mp (orderTop_ne_top.mpr hgc)
  refine ⟨B + k, fun a => ?_⟩
  let v := ZlT m w f a
  by_cases hv : v = 0
  · change _ ≤ v.orderTop
    simp [hv]
  · obtain ⟨u, hu⟩ := ne_top_iff_exists.mp (orderTop_ne_top.mpr hv)
    have he : ZlT m w (PowerSeries.C c * f) a = grade w c * v := by
      simp only [ZlT, PowerSeries.coeff_C_mul, map_mul, v]
      ring
    have hh := h a
    rw [he, orderTop_mul, ← hk, ← hu, ← coe_add, coe_le_coe] at hh
    change _ ≤ v.orderTop
    rw [← hu, coe_le_coe]
    omega
theorem Zmp {n : ℕ} {m : ℤ} {w : Ex n →+ ℤ} {U f : PS n} {B : ℤ}
    (hU : ZlV m w U 0) (hU0 : PowerSeries.coeff 0 U = 1)
    (h : ZlV m w (U * f) B) : ZlV m w f B := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    rw [le_orderTop_iff_forall]
    intro u hu
    have hz := coeff_eq_zero_of_lt_orderTop (hu.trans_le (h a))
    rw [Zmd, coeff_sum] at hz
    let S := HasAntidiagonal.antidiagonal a
    have hm : (0, a) ∈ S := HasAntidiagonal.mem_antidiagonal.mpr (zero_add _)
    have ht : ZlT m w U 0 = 1 := by simp [ZlT, hU0, tmono]
    have hsum : (∑ p ∈ S.erase (0, a), (ZlT m w U p.1 * ZlT m w f p.2).coeff u) = 0 := by
      apply sum_eq_zero
      intro p hp
      obtain ⟨hn, hs⟩ := mem_erase.mp hp
      have hsum := HasAntidiagonal.mem_antidiagonal.mp hs
      have hb : p.2 < a := by
        by_contra! hb
        apply hn
        ext <;> omega
      have hl := add_le_add (hU p.1) (ih p.2 hb)
      simp only [sub_zero, ← coe_add] at hl
      rw [show (p.1 : ℤ) + ((p.2 : ℤ) - B) = (a : ℤ) - B by
        rw [← add_sub_assoc, ← Nat.cast_add, hsum]] at hl
      exact coeff_eq_zero_of_lt_orderTop (hu.trans_le (hl.trans orderTop_add_le_mul))
    rw [← Finset.sum_erase_add _ _ hm, hsum, zero_add, ht, one_mul] at hz
    exact hz
theorem Zmq {n : ℕ} {F W U : PS n} {D : ZlB n}
    (hD : D ≠ 0) (hF : PowerSeries.C D ∣ F) (hW : W = PowerSeries.C D * U)
    (hU0 : PowerSeries.coeff 0 U = 1) (hW0 : W ≠ 0)
    (hU : ∀ i : Fin n, ZlV 2 (Zmb i (-1)) U 0 ∧
      ZlV 2 (Zmb i 1) U 0)
    (hshift : ∀ i : Fin n, ∃ a b c d : ℤ,
      ∃ FL : ZlV 2 (Zmb i (-1)) F a,
      ∃ FR : ZlV 2 (Zmb i 1) F b,
      ∃ WL : ZlV 2 (Zmb i (-1)) W c,
      ∃ WR : ZlV 2 (Zmb i 1) W d,
      ∃ k : LS n, k ≠ 0 ∧ ZlX FR = k * ZlX FL ∧ ZlX WR = k * ZlX WL) :
    ∃ scalar : PowerSeries ℚ, F = map (algebraMap ℚ (ZlB n)) scalar * W := by
  obtain ⟨G, hg⟩ := hF
  let f := U.invOfUnit 1 * G
  have hf : U * f = G := by
    rw [show U * f = (U * U.invOfUnit 1) * G by simp [f, mul_assoc],
      PowerSeries.mul_invOfUnit _ _ (by simpa only [Units.val_one, PowerSeries.coeff_zero_eq_constantCoeff_apply] using hU0), one_mul]
  have hF' : F = f * W := by rw [hW, hg, ← hf]; ring
  suffices hs : ∃ s, f = map (algebraMap ℚ (ZlB n)) s by
    obtain ⟨s, hs⟩ := hs
    exact ⟨s, hF'.trans (congrArg (· * W) hs)⟩
  apply Zmc
  intro i
  obtain ⟨a, b, c, d, FL, FR, WL, WR, k, hk, hFK, hWK⟩ := hshift i
  obtain ⟨B, hB⟩ := Zmo D hD (hg ▸ FL)
  obtain ⟨C, hC⟩ := Zmo D hD (hg ▸ FR)
  let fL := Zmp (hU i).1 hU0 (hf.symm ▸ hB)
  let fR := Zmp (hU i).2 hU0 (hf.symm ▸ hC)
  refine ⟨B, C, fL, fR, ?_⟩
  have hFL : ZlX FL = ZlX fL * ZlX WL := by
    cases hF'
    exact Zmg fL WL FL
  have hFR : ZlX FR = ZlX fR * ZlX WR := by
    cases hF'
    exact Zmg fR WR FR
  have hWR : ZlX WR ≠ 0 := by
    intro he
    have h0 : ZlV 2 (Zmb i 1) 0 0 := by intro a; simp [ZlT]
    have hE : ZlX h0 = 0 := by
      unfold ZlX
      rw [← SummableFamily.hsum_zero]
      congr 1
      exact SummableFamily.ext fun a => by change ZlT _ _ 0 a = 0; simp [ZlT]
    exact hW0 (Zma WR h0 (by decide) (he.trans hE.symm))
  apply mul_right_cancel₀ hWR
  rw [← hFR, hFK, hFL, hWK]
  ring
end GradedEval
abbrev Zmr (ι : Type*) := SummableFamily ℤ ℚ ι
theorem Zms (A B z : ℤ) (hA : 1 ≤ A) :
    |z| - (|B| + 1)^2 ≤ A*z^2 + B*z := by
  have h := neg_abs_le (B*z)
  rw [abs_mul] at h
  have h₁ := mul_nonneg (abs_nonneg z) (show 0 ≤ |B| + 1 by positivity)
  have h₂ := sq_nonneg (|z| - (|B| + 1))
  have h₃ := sq_abs z
  have h₄ := mul_nonneg (sub_nonneg.mpr hA) (sq_nonneg z)
  nlinarith only [h, h₁, h₂, h₃, h₄]
def Zmt {ι : Type*} (A B : ℤ) (hA : 1 ≤ A) (p : ι ↪ ℤ) : Zmr ι := by
  let f (i : ι) := qInt 1 (A*(p i)^2 + B*p i)
  let C := (|B| + 1)^2
  have hl {i : ι} {z : ℤ} (hz : (f i).coeff z ≠ 0) : |p i| - C ≤ z := by
    have h := orderTop_le_of_coeff_ne_zero hz
    change (qInt 1 (A*(p i)^2 + B*p i)).orderTop ≤ z at h
    rw [Zav, cast_one, one_mul] at h
    exact (Zms A B (p i) hA).trans (coe_le_coe.mp h)
  refine ⟨f, (BddBelow.isWF ⟨-C, ?_⟩).isPWO, ?_⟩
  · intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    simpa only [zero_sub] using (sub_le_sub_right (abs_nonneg (p i)) C).trans (hl hi)
  · intro z
    refine ((Set.finite_Icc (-(z + C)) (z + C)).preimage p.injective.injOn).subset ?_
    intro i hi
    exact abs_le.mp (by have h := hl hi; omega)
theorem Zmu {ι : Type*} (A B : ℤ) (hA : 1 ≤ A) (p : ι ↪ ℤ) (i : ι) :
    Zmt A B hA p i = qInt 1 (A*(p i)^2 + B*p i) := rfl
def Zmv (d b : ℕ) (hd : 0 < d) : ℤ ↪ ℤ where
  toFun := fun l => (b : ℤ) + d*l
  inj' := fun l m h => mul_left_cancel₀ (by exact_mod_cast (Nat.ne_of_gt hd) : (d : ℤ) ≠ 0)
    (add_left_cancel h)
def Zmw (d b : ℕ) (hd : 0 < d) : ℕ ↪ ℤ where
  toFun := fun l => Zmv d b hd l
  inj' := fun _ _ h => Int.ofNat_inj.mp ((Zmv d b hd).injective h)
def gaussD (d M : ℕ) (h z : ℤ) : Zas :=
  qInt 1 (24*(M : ℤ)*z^2 - 12*(d : ℤ)*h*z) + qInt 1 (24*(M : ℤ)*z^2 + 12*(d : ℤ)*h*z)
def Zmx {ι : Type*} (d M : ℕ) (h : ℤ) (hM : 0 < M) (p : ι ↪ ℤ) : Zmr ι :=
  Zmt (24*(M : ℤ)) (-(12*(d : ℤ)*h)) (by omega) p +
    Zmt (24*(M : ℤ)) (12*(d : ℤ)*h) (by omega) p
theorem Zmy {ι : Type*} (d M : ℕ) (h : ℤ) (hM : 0 < M) (p : ι ↪ ℤ) (i : ι) :
    Zmx d M h hM p i = gaussD d M h (p i) := by
  simp only [Zmx, SummableFamily.add_apply, Zmu, gaussD, neg_mul, ← sub_eq_add_neg]
def gaussR (d M b : ℕ) (h : ℤ) (hd : 0 < d) (hM : 0 < M) : Zas :=
  (Zmx d M h hM (Zmw d b hd)).hsum + if b = d then 1 else 0
def Zmz (d M b : ℕ) : Zas :=
  qInt 1 (36*(d : ℤ)*b - 24*(M : ℤ)*(b : ℤ)^2) /
    ((1 - qInt (scale d) b) * (1 - qInt (scale d) (2*(b : ℤ))))
theorem ZmA {s l : ℕ} {a : ℤ} (hs : 0 < s) (ha : 0 < a) :
    Zcb s (a + 1) l / Zcb s a l = (1 - qInt s (a + l)) / (1 - qInt s a) := by
  apply (div_eq_div_iff (Zch hs ha _) (Zaz hs ha)).mpr
  rw [Zcf, mul_comm]
theorem ZmB {H d s a r l : ℕ} (hs : 0 < s) (hd : Even d) :
    let j := a + d*l
    ZdX H d s 2 a r l =
      qInt s (ZdL H d 2 a l) * (1 - qInt s (j + 1 : ℕ)) *
        (qInt s (-(r : ℤ) * j) - qInt s ((r + 1 : ℤ)*2 + (r + 2 : ℤ)*j)) /
        ((1 - qInt s (a + 1 : ℕ)) * (1 - qInt s (2 + 2*a : ℕ))) := by
  dsimp only
  let b : ℤ := (a + 1 : ℕ)
  let j := a + d*l
  have hb : 0 < b := by dsimp [b]; omega
  have hQ := ZmA (a := b) (l := d*l) hs hb
  have h₁ : b + 1 = ((2 + a : ℕ) : ℤ) := by dsimp [b]; omega
  have h₂ : b + (d*l : ℕ) = (j + 1 : ℕ) := by dsimp [b, j]; omega
  rw [h₁, h₂] at hQ
  rw [ZdX, ZdM, (hd.mul_right l).neg_one_pow, one_mul, hQ,
    ZdG hs (show 0 < 2 by decide)]
  let y := 1 - qInt s (2 + 2*j : ℕ)
  have hy : y ≠ 0 := Zaz hs (by omega)
  have he (x p v u w : Zas) : x*(y/p)*(v/u)*(w/y) = x*v*w/(u*p) := by
    simp only [div_eq_mul_inv, mul_inv_rev]
    calc
      _ = (y*y⁻¹)*(x*v*w*(p⁻¹*u⁻¹)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hy, one_mul]
  exact he _ _ _ _ _
theorem ZmC {H d n a l : ℕ} (hd : d + 2 = 2*n) :
    let b := (a : ℤ) + 1
    let z := b + (d : ℤ)*l
    (scale d : ℤ)*ZdL H d 2 a l = 24*(H + n : ℤ)*(z^2 - b^2) - 36*(d : ℤ)*(z - b) := by
  dsimp only
  have hDn : (d : ℤ) = 2*(n : ℤ) - 2 := by omega
  have hc (x : ℕ) : 24*(d : ℤ)*(x.choose 2 : ℤ) = 12*(d : ℤ)*((x : ℤ)*(x - 1)) := by
    rw [← ZdO]
    ring
  simp only [scale, ZdL, Nat.cast_mul, cast_ofNat, Nat.cast_add, cast_one, mul_add, mul_sub, hc]
  rw [hDn]
  ring
theorem ZmD (s : ℕ) (e : ℤ) : qInt s e = qInt 1 ((s : ℤ)*e) := by simp [qInt]
theorem ZmE {u v x y c g₁ g₂ g₃ g₄ : ℤ} (h₁ : u + x = c + g₁) (h₂ : u + v + y = c + g₂)
    (h₃ : u + v + x = c + g₃) (h₄ : u + y = c + g₄) :
    qInt 1 u * (1 - qInt 1 v) * (qInt 1 x - qInt 1 y) =
      qInt 1 c * ((qInt 1 g₁ + qInt 1 g₂) - (qInt 1 g₃ + qInt 1 g₄)) := by
  have e (a b : ℤ) : qInt 1 a * qInt 1 b = qInt 1 (a + b) := (Zau 1 a b).symm
  have h : qInt 1 u * (1 - qInt 1 v) * (qInt 1 x - qInt 1 y) =
      (qInt 1 u * qInt 1 x + qInt 1 u * qInt 1 v * qInt 1 y) -
        (qInt 1 u * qInt 1 v * qInt 1 x + qInt 1 u * qInt 1 y) := by ring
  rw [h]
  simp only [e]
  rw [h₁, h₂, h₃, h₄]
  simp only [Zau]
  ring
theorem ZmF {H n a r l : ℕ} (hn : 2 ≤ n) :
    let d := rowGap .typeD n
    let M := H + n
    let z := (a : ℤ) + 1 + (d : ℤ)*l
    ZdX H d (scale d) 2 a r l =
      (Zmz d M (a + 1) * qInt (scale d) r) *
        (gaussD d M (2*(r : ℤ) + 3) z - gaussD d M (2*(r : ℤ) + 1) z) := by
  let d := rowGap .typeD n
  let s := scale d
  let M := H + n
  let j := a + d*l
  let b : ℤ := (a : ℤ) + 1
  let z := b + (d : ℤ)*l
  have hd := ZjS hn
  have hs : 0 < s := by dsimp [s, scale, d]; omega
  have he : Even d := ⟨n - 1, by dsimp [d]; omega⟩
  let C := (1 - qInt s b) * (1 - qInt s (2*b))
  change ZdX H d s 2 a r l = (Zmz d M (a + 1) * qInt s r) * _
  rw [ZmB hs he]
  unfold Zmz
  have hb : ((a + 1 : ℕ) : ℤ) = b := by simp [b]
  have hz : ((j + 1 : ℕ) : ℤ) = z := by simp [j, z, b]; ring
  have hbb : ((2 + 2*a : ℕ) : ℤ) = 2*b := by dsimp [b]; omega
  have hj : (j : ℤ) = z - 1 := by omega
  simp only [hb, hbb, ← show s = scale d from rfl]
  change (qInt s (ZdL H d 2 a l) * (1 - qInt s (j + 1 : ℕ)) * _) / C =
    (qInt 1 (36*(d : ℤ)*b - 24*(M : ℤ)*b^2) / C * qInt s r) * _
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  congr 1
  have hr := ZmC (H := H) (a := a) (l := l) hd
  change (s : ℤ)*ZdL H d 2 a l = 24*(M : ℤ)*(z^2 - b^2) - 36*(d : ℤ)*(z - b) at hr
  have hS : (s : ℤ) = 24*(d : ℤ) := by simp [s, scale]
  rw [ZmD s, ZmD s, ZmD s, ZmD s, ZmD s, hr, hz,
    ← Zau, gaussD, gaussD]
  apply ZmE <;> rw [hj, hS] <;> ring
theorem ZmG {H n a r : ℕ} (hn : 2 ≤ n) (hd : 0 < rowGap .typeD n) :
    let d := rowGap .typeD n
    let M := H + n
    let s := scale d
    moment H d s 2 a r hd (by unfold s scale; omega) (by decide) =
      (Zmz d M (a + 1) * qInt s r) *
        (gaussR d M (a + 1) (2*(r : ℤ) + 3) hd (by omega) - gaussR d M (a + 1) (2*(r : ℤ) + 1) hd (by omega)) := by
  dsimp only
  let d := rowGap .typeD n
  let M := H + n
  let s := scale d
  let b := a + 1
  let p := Zmw d b hd
  let C := Zmz d M b * qInt s r
  let F := Zmx d M (2*(r : ℤ) + 3) (by dsimp [M]; omega) p
  let G := Zmx d M (2*(r : ℤ) + 1) (by dsimp [M]; omega) p
  have hs : 0 < s := by dsimp [s, scale]; omega
  have hf : Zed H d s 2 a r hd hs (by decide) = C • (F - G) := by
    apply SummableFamily.ext
    intro l
    have he : (C • (F - G)) l = C * (F l - G l) := of_symm_smul_of_eq_mul
    rw [he]
    change ZdX H d s 2 a r l = _
    simp only [F, G, Zmy]
    simpa [C, p, Zmw, Zmv, b, Nat.cast_add, cast_one] using
      (ZmF (H := H) (a := a) (r := r) (l := l) hn)
  change (Zed H d s 2 a r hd hs (by decide)).hsum =
    C * ((F.hsum + if b = d then 1 else 0) - (G.hsum + if b = d then 1 else 0))
  rw [hf, SummableFamily.hsum_smul, SummableFamily.hsum_sub]
  ring
def gaussP (d M : ℕ) (h z : ℤ) : Zas := qInt 1 (24*(M : ℤ)*z^2 - 12*(d : ℤ)*h*z)
theorem ZmH {a b c : ℤ} (h : a + b = c) : qInt 1 a * qInt 1 b = qInt 1 c := by
  rw [← Zau, h]
theorem ZmI (c : Zas) (F : SummableFamily ℤ ℚ ℕ) (l : ℕ) : (c • F) l = c * F l :=
  of_symm_smul_of_eq_mul
theorem ZmJ {d M b : ℕ} (h : ℤ) (hd : 0 < d) (hM : 0 < M) (hb : b ≤ d) :
    gaussR d M b h hd hM = qInt 1 (12*(d : ℤ)^2*(2*M - h)) * gaussR d M b (4*M - h) hd hM +
      if b < d then gaussP d M h b - gaussP d M h ((d : ℤ) - b) else 0 := by
  let c := qInt 1 (12*(d : ℤ)^2*(2*M - h))
  let p := Zmw d b hd
  let G (B : ℤ) := Zmt (24*(M : ℤ)) B (by omega) p
  have hp (l : ℕ) : (p l : ℤ) = b + d*l := rfl
  have e1 : c * (G (-(12*(d : ℤ)*(4*M - h)))).hsum = gaussP d M h ((d : ℤ) - b) + (G (12*(d : ℤ)*h)).hsum := by
    rw [← SummableFamily.hsum_smul]
    refine Zet (f := G (12*(d : ℤ)*h)) (fun l => ?_) |>.trans ?_
    · rw [ZmI]
      simp only [G, Zmu, hp, c]
      exact (ZmH (by push_cast; ring)).symm
    · rw [ZmI]
      congr 1
      simp only [G, Zmu, hp, c, gaussP]
      exact ZmH (by push_cast; ring)
  have e2 : (G (-(12*(d : ℤ)*h))).hsum = gaussP d M h b + c * (G (12*(d : ℤ)*(4*M - h))).hsum := by
    rw [← SummableFamily.hsum_smul]
    refine Zet (f := c • G (12*(d : ℤ)*(4*M - h))) (fun l => ?_) |>.trans ?_
    · rw [ZmI]
      simp only [G, Zmu, hp, c]
      exact ZmH (by push_cast; ring)
    · simp only [G, Zmu, hp, gaussP]
      congr 2 <;> push_cast <;> ring
  have hR (h' : ℤ) : gaussR d M b h' hd hM = (G (-(12*(d : ℤ)*h'))).hsum + (G (12*(d : ℤ)*h')).hsum +
      if b = d then 1 else 0 := by
    simp only [gaussR, Zmx, SummableFamily.hsum_add, G, p]
  rw [hR, hR, mul_add, mul_add, e1, e2]
  split_ifs with h1 h2 h2
  · omega
  · have e3 : gaussP d M h b = c := by simp only [gaussP, h1, c]; congr 1; ring
    have e4 : gaussP d M h ((d : ℤ) - b) = 1 := by simp [gaussP, h1, Zat]
    rw [e3, e4]; ring
  · ring
  · omega
theorem ZmK {H d : ℕ} (F : Matrix (Fin H) (Fin (H + d)) Zas)
    (G : Matrix (Fin d) (Fin (H + d)) Zas) (i j : Fin (H + d)) :
    stack F G i j = if h : i.val < H then F ⟨i, h⟩ j else G ⟨i - H, by omega⟩ j := by
  induction i using Fin.addCases with
  | left i => simp [stack, finSumFinEquiv_symm_apply_castAdd, i.isLt]
  | right i => simp [stack, finSumFinEquiv_symm_apply_natAdd]
theorem ZmL {m : ℕ} (K : ℕ) (hK : K ≤ m) (f : ℕ → ℕ → Zas) :
    (Matrix.of fun y τ : Fin (m + 1) => if y.val = K then 1 else f y τ).det = (-1) ^ K *
      (Matrix.of fun x r : Fin m => f (if x.val < K then x else x + 1) (r + 1) -
        f (if x.val < K then x else x + 1) r).det := by
  set B := Matrix.of fun y τ : Fin (m + 1) => if y.val = K then 1 else f y τ
  let B' : Matrix (Fin (m + 1)) (Fin (m + 1)) Zas := Matrix.of fun y τ =>
    Fin.cases (B y 0) (fun j => B y j.succ - B y j.castSucc) τ
  have h1 : B.det = B'.det := Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => 1) (fun i => rfl)
    (fun i j => by simp [B'])
  rw [h1, Matrix.det_succ_row B' ⟨K, by omega⟩, sum_univ_succ, sum_eq_zero (fun j _ => by
    simp [B', B])]
  simp only [B', B, val_zero, Fin.cases_zero, of_apply, if_true, mul_one, add_zero,
    Fin.succAbove_zero]
  congr 2
  ext x r : 1
  simp only [submatrix_apply, of_apply, Fin.cases_succ, Fin.succAbove, lt_def,
    val_castSucc, val_succ]
  split_ifs <;> first | rfl | (exfalso; simp only [val_castSucc, val_succ] at *; omega)
theorem ZmM {N : ℕ} (s : ℕ) (m : ℤ) (r : Fin N) :
    qInt s (-(r.val : ℤ)) * rowU s (-1) m r =
      qInt s (-m) * ((if (r.val : ℤ) + 1 = m + 1 then 1 else 0) -
        (if (r.val : ℤ) = m + 1 then 1 else 0)) := by
  simp only [rowU, if_true, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Ziv,
    add_left_inj, mul_sub]
  split_ifs with h h' <;> simp only [mul_zero, mul_one, ← Zau] <;>
    first | rfl | (exfalso; omega) | (congr 2 <;> omega)
def ZmN (s : ℕ) (d M σ τ : ℤ) : Zas :=
  (if τ = σ then 1 else 0) +
    qInt s ((d - 1) * (2*M - 2*τ - 1)) * (if τ = 2*M - 1 - σ then 1 else 0)
theorem ZmO (K j s : ℕ) (σ : ℤ) (r : Fin (K + (2*j+2))) :
    let M : ℤ := K + (j : ℤ) + 2
    qInt s (-(r.val : ℤ)) * ZiS K (2*j+2) s (-1) (σ-1) r =
      qInt s (1-σ) * (ZmN s (j+2) M σ (r.val+1) - ZmN s (j+2) M σ r.val) := by
  intro M
  have hα : rAlpha K (2*j+2) s (-1) (σ-1) = -qInt s ((j : ℤ)*(2*σ-2*M+1)) := by
    unfold rAlpha ZiM
    push_cast
    rw [show (2*(j : ℤ)+2 - -1).toNat = 2*(j+1)+1 by omega, pow_succ, pow_mul]
    norm_num
    congr 2
    unfold M
    rw [show (2*(j : ℤ)+2 + -1 - 1) * (2*(σ-1) - (2*K + (2*j+2) + -1)) =
      (j * (2*σ-2*((K : ℤ)+j+2)+1))*2 by ring, Int.mul_ediv_cancel _ (by decide : (2 : ℤ) ≠ 0)]
  have hC : ZiM K (2*j+2) (-1) - (σ-1) = 2*M-1-σ-1 := by
    unfold ZiM M
    push_cast
    ring
  have aux (τ : ℤ) :
      qInt s ((j : ℤ)*(2*σ-2*M+1)) * qInt s (-(2*M-1-σ-1)) *
          (if τ = 2*M-1-σ then 1 else 0) =
        qInt s (1-σ) * (qInt s ((j+2-1)*(2*M-2*τ-1)) *
          (if τ = 2*M-1-σ then 1 else 0)) := by
    split
    · subst τ
      rw [mul_one, mul_one, ← Zau, ← Zau]
      congr 1
      ring
    · simp
  rw [ZiS, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hα, hC, mul_sub,
    mul_left_comm _ (-_), ZmM, ZmM]
  simp only [ZmN, sub_add_cancel, neg_sub] at aux ⊢
  linear_combination aux (r.val+1) - aux r.val
theorem ZmP {m : ℕ} (B : Matrix (Fin m) (Fin m) Zas)
    (p : Fin m → Fin m) (c : Fin m → Zas) (hp : ∀ j, c j ≠ 0 → p j < j) :
    (Matrix.of fun i j => B i j - c j * B i (p j)).det = B.det := by
  let C : Matrix (Fin m) (Fin m) Zas :=
    1 - Matrix.of fun i j => if i = p j then c j else 0
  have h : C.IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    by_cases hc : c j = 0
    · simp [C, hji.ne', hc]
    · simp [C, hji.ne', ((hp j hc).trans hji).ne']
  have diag (i : Fin m) : C i i = 1 := by
    by_cases hc : c i = 0
    · simp [C, hc]
    · simp [C, (hp i hc).ne']
  have eq : (Matrix.of fun i j => B i j - c j * B i (p j)) = B * C := by
    unfold C
    rw [Matrix.mul_sub, Matrix.mul_one]
    ext i j : 1
    simp [mul_apply, mul_ite, mul_comm]
  rw [eq, det_mul, Matrix.det_of_isUpperTriangular h]
  simp [diag]
theorem ZmQ (s : ℕ) (d M σ τ : ℤ) (hσ : σ < M) (hτ : M ≤ τ) :
    ZmN s d M σ τ - qInt s ((d-1)*(2*M-2*τ-1)) *
      ZmN s d M σ (2*M-1-τ) = 0 := by
  have a : τ ≠ σ := by omega
  have b : 2*M-1-τ ≠ 2*M-1-σ := by omega
  have e : 2*M-1-τ = σ ↔ τ = 2*M-1-σ := by omega
  simp [ZmN, a, b, e]
def ZmR (s : ℕ) (n M : ℤ) (f : ℤ → Zas) (τ : ℤ) : Zas :=
  if τ < M then f τ else f τ - qInt s ((n-1)*(2*M-2*τ-1)) * f (2*M-1-τ)
theorem ZmS {m : ℕ} (s : ℕ) (n : ℤ) (M : ℕ) (hm : m ≤ 2*M)
    (B : Fin m → ℤ → Zas) :
    (Matrix.of fun i (j : Fin m) => ZmR s n M (B i) j.val).det =
      (Matrix.of fun i (j : Fin m) => B i j.val).det := by
  let p : Fin m → Fin m := fun j =>
    if h : j.val < M then j else ⟨2*M-1-j.val, by omega⟩
  let c : Fin m → Zas := fun j =>
    if j.val < M then 0 else qInt s ((n-1)*(2*(M : ℤ)-2*j.val-1))
  have hp (j : Fin m) (hj : c j ≠ 0) : p j < j := by
    have h : ¬ j.val < M := fun h => hj (if_pos h)
    simp only [p, dif_neg h, lt_def]
    omega
  rw [← ZmP (Matrix.of fun i (j : Fin m) => B i j.val) p c hp]
  congr 1
  ext i j : 1
  by_cases h : j.val < M
  · simp [ZmR, c, h]
  · have hj : ((p j).val : ℤ) = 2*M-1-(j.val : ℤ) := by
      simp only [p, dif_neg h]
      omega
    simp [ZmR, c, h, hj]
theorem ZmT (s : ℕ) (n M σ τ : ℤ) (hσ : σ < M) (a : Zas) :
    ZmR s n M (fun t => a * ZmN s n M σ t) τ = if τ = σ then a else 0 := by
  unfold ZmR
  split
  · have h : τ ≠ 2*M-1-σ := by omega
    simp [ZmN, h, mul_ite]
  · rw [mul_left_comm _ a, ← mul_sub, ZmQ s n M σ τ hσ (by omega),
      if_neg (by omega : τ ≠ σ), mul_zero]
theorem ZmU {d M b n : ℕ} (hd : 0 < d) (hM : 0 < M) (hb : b ≤ d)
    (hn : d + 2 = 2*n) (a : Zas) (τ : ℤ) :
    ZmR (scale d) n M (fun t => a * gaussR d M b (2*t+1) hd hM) τ =
      a * (if τ < M then gaussR d M b (2*τ+1) hd hM else
        if b < d then gaussP d M (2*τ+1) b - gaussP d M (2*τ+1) ((d : ℤ)-b) else 0) := by
  unfold ZmR
  split
  · rfl
  · have e : (n : ℤ) * 2 = d + 2 := by omega
    rw [mul_left_comm _ a, ← mul_sub, ZmD,
      show (scale d : ℤ) * ((n-1)*(2*M-2*τ-1)) = 12*(d : ℤ)^2*(2*M-(2*τ+1)) by
        unfold scale
        push_cast
        linear_combination 12*(d : ℤ)*(2*M-2*τ-1) * e,
      show 2*(2*(M : ℤ)-1-τ)+1 = 4*M-(2*τ+1) by ring,
      ZmJ (2*τ+1) hd hM hb, add_sub_cancel_left]
def ZmV {n : ℕ} (k : Fin (n + 1) → ℕ) (m : ℕ) : State (Zaa k) m :=
  ⟨fun j => ⟨Zkg k (j.val+1), by have := Zkh k (j.val+1); omega⟩,
    fun i j hij => by
      change Zkg k (j.val+1) ≤ Zkg k (i.val+1)
      have := ZkK k (show i.val+1 ≤ j.val+1 by omega)
      have := Zkh k (i.val+1)
      have := Zkh k (j.val+1)
      omega⟩
theorem ZmW {n m : ℕ} (k : Fin (n+1) → ℕ) (hm : n ≤ m)
    (i : Fin (Zaa k)) : ZaY (ZmV k m) i.rev = rowTag k i.val := by
  obtain ⟨h, hl, hr⟩ := ZkO k i.val i.isLt
  apply Zbc (ZaZ _ _) (h.trans hm)
  intro j
  rw [Zbd, val_rev]
  change Zaa k - (i.val + 1) < Zkg k (j.val+1) ↔ _
  have := Zkh k (j.val+1)
  constructor
  · intro hj
    by_contra! he
    have := ZkK k (show rowTag k i.val+1 ≤ j.val+1 by omega)
    omega
  · intro hj
    have := ZkK k (show j.val+1 ≤ rowTag k i.val from hj)
    omega
def dOmit {n : ℕ} (k : Fin (n+1) → ℕ) (j : ℕ) := j + Zkf k (j+1)
theorem ZmX {n : ℕ} (k : Fin (n+1) → ℕ) (j : Fin n) :
    dOmit k j.val + Zlj k j = Zaa k + n := by
  have h := Zkh k (j.val+1)
  unfold Zkg at h
  rw [sum_filter] at h
  unfold dOmit Zlj
  simp only [Nat.succ_le_iff] at h
  omega
theorem ZmY {n : ℕ} (k : Fin (n+1) → ℕ) (j : ℕ) (hj : n ≤ j) :
    dOmit k j = Zaa k + j := by
  have h : Zkf k (j+1) = Zaa k := by
    unfold Zkf Zaa
    rw [Finset.filter_true_of_mem (fun i _ => by omega)]
  rw [dOmit, h, add_comm]
theorem ZmZ {H d : ℕ} (P : Matrix (Fin H) (Fin H) Zas)
    (F : Matrix (Fin H) (Fin (H+d)) Zas) (G : Matrix (Fin d) (Fin (H+d)) Zas) :
    (stack (P * F) G).det = P.det * (stack F G).det := by
  rw [Zfk, Zfk, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [show (P * F).submatrix id (Zbe i).val =
    P * F.submatrix id (Zbe i).val by rfl, det_mul, mul_assoc]
theorem Zna {n m : ℕ} (k : Fin (n+1) → ℕ) (hm : n ≤ m)
    (a : ℕ → Zas) (B : Fin m → ℕ → Zas) :
    (stack (fun i j => if j.val = rowTag k i.val + i.val then a i.val else 0)
      (fun i j => B i j.val) (H := Zaa k)).det =
      (∏ i : Fin (Zaa k), a i.val) *
        ((-1) ^ (∑ i : Fin (Zaa k), rowTag k i.val) *
          (Matrix.of fun i j : Fin m => B i (dOmit k j.val)).det) := by
  let h := ZmV k m
  have hs : Zfh h = (-1) ^ (∑ i : Fin (Zaa k), rowTag k i.val) := by
    rw [Zfh, ← sum_comp Fin.revPerm]
    simp only [Fin.revPerm_apply, h, ZmW k hm]
  have hc (j : Fin m) : (Zbk (Zbe h) j).val = dOmit k j.val := by
    rw [ZiV]
    change j.val + (Zaa k - Zkg k (j.val+1)) = j.val + Zkf k (j.val+1)
    have := Zkh k (j.val+1)
    omega
  let F : Matrix (Fin (Zaa k)) (Fin (Zaa k + m)) Zas :=
    fun i j => if j.val = rowTag k i.val + i.val then a i.val else 0
  let P := diagonal (fun i : Fin (Zaa k) => a i.val)
  have he : F = P * ZeV (Zbe h).val := by
    apply Matrix.ext
    intro i j
    simp [P, diagonal_mul, F, ZeV, h, Zbe, ext_iff, ZmW k hm, mul_ite, eq_comm]
  let G : Matrix (Fin m) (Fin (Zaa k + m)) Zas := fun i j => B i j.val
  change (stack F G).det = _
  rw [he, ZmZ, Zfj, Zfi, hs]
  simp only [P, Matrix.det_diagonal]
  congr 3
  ext i j : 1
  exact congrArg (B i) (hc j)
def dPivot {n : ℕ} (k : Fin (n+1) → ℕ) (i : ℕ) : ℤ := (rowTag k i : ℤ) + i
def dFrame {n : ℕ} (k : Fin (n+1) → ℕ) (s : ℕ) :
    Matrix (Fin (Zaa k)) (Fin (Zaa k + rowGap .typeD n)) Zas :=
  fun i => ZiS (Zaa k) (rowGap .typeD n) s (-1) (dPivot k i.val - 1)
theorem Znb {n s : ℕ} (k : Fin (n+1) → ℕ)
    (G : Matrix (Fin (rowGap .typeD n)) (Fin (Zaa k + rowGap .typeD n)) Zas) :
    (stack (dFrame k s) G).det =
      (-qInt s 1) ^ k 0 * (stack (ZkW .typeD s k) G).det := by
  let H := Zaa k
  let F := ZkW .typeD s k
  let v (i : Fin H) : Zas := if i.val < k 0 then -qInt s 1 else 1
  let T : Matrix (Fin H) (Fin H) Zas := Matrix.of fun i j =>
    if hi : 0 < i.val ∧ i.val < k 0 then
      if (⟨i.val-1, by omega⟩ : Fin H) = j then 1 else 0 else 0
  let P := diagonal v + T
  have ht (i j : Fin H) (h : i ≤ j) : T i j = 0 := by
    simp only [T, of_apply, ext_iff]
    split_ifs <;> first | rfl | (exfalso; omega)
  have hp : P.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    simp [P, hij.ne, ht i j hij.le]
  have hc : k 0 ≤ H := single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
  have hdet : P.det = (-qInt s 1) ^ k 0 := by
    rw [P.det_of_isLowerTriangular hp]
    have hcard := ZcU 0 _ hc
    simp only [zero_le, true_and, Nat.sub_zero] at hcard
    simp only [P, Matrix.add_apply, ht _ _ le_rfl, add_zero, Matrix.diagonal_apply_eq, v,
      prod_ite, Finset.prod_const, one_pow, mul_one, hcard]
  have hF (i : Fin H) (hi : i.val < k 0) (j : Fin (H + rowGap .typeD n)) :
      F i j = Ziv i.val j := if_pos hi
  have he : dFrame k s = P * F := by
    apply Matrix.ext
    intro i j
    change _ = ((diagonal v + T) * F) i j
    rw [Matrix.add_mul, Matrix.add_apply, diagonal_mul]
    by_cases hi : i.val < k 0
    · have h₀ := ZkP k 0 i.val (by simp [ZkZ]) (by simpa [ZkZ] using hi)
      have hv : dPivot k i.val = i.val := by simp [dPivot, h₀]
      have hm : (T * F) i j = Ziv ((i.val : ℤ)-1) j := by
        by_cases h : 0 < i.val
        · let p : Fin H := ⟨i.val-1, by omega⟩
          have h' : (p.val : ℤ) = i.val - (1 : ℤ) := by dsimp [p]; omega
          rw [← h', ← hF p (by dsimp [p]; omega)]
          simp [mul_apply, T, hi, h, p]
        · have hz : (j.val : ℤ) ≠ (i.val : ℤ)-1 := by omega
          simp [mul_apply, T, h, Ziv, hz]
      unfold dFrame
      rw [hv, Zku _ _ j (by unfold ZiM; omega), hm, hF i hi]
      simp [v, hi, rowU, sub_eq_add_neg, add_comm]
    · have hn : rowTag k i.val ≠ 0 := by
        intro h
        have hr := (ZkO k i.val i.isLt).2.2
        rw [h, show 0 + 1 = (0 : Fin (n+1)).val + 1 by rfl, Zki, val_zero, ZkZ] at hr
        exact hi (by simpa using hr)
      have hm : (T * F) i j = 0 := by simp [mul_apply, T, hi]
      rw [hm, add_zero, show v i = 1 from if_neg hi, one_mul]
      unfold F
      rw [← Zlb]
      simp [Zky, ZkQ, ZkZ, hn, scanR, Zkx, dFrame, dPivot, add_comm]
  rw [he, ZmZ, hdet]
theorem Znc {d n : ℕ} (hn : 2 ≤ n) (hd : d + 2 = 2*n)
    (K s : ℕ) (σ : ℤ) (r : Fin (K+d)) :
    qInt s (-(r.val : ℤ)) * ZiS K d s (-1) (σ-1) r =
      qInt s (1-σ) * (ZmN s n (K+n : ℕ) σ (r.val+1) - ZmN s n (K+n : ℕ) σ r.val) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j+2 := ⟨n-2, by omega⟩
  obtain rfl : d = 2*j+2 := by omega
  simpa only [Nat.cast_add, cast_ofNat, ← add_assoc] using ZmO K j s σ r
def Znd {n : ℕ} (k : Fin (n+1) → ℕ) (hn : 2 ≤ n) (y : ℕ) (τ : ℤ) : Zas :=
  let d := rowGap .typeD n
  let K := Zaa k
  let M := K+n
  let s := scale d
  if y < K then qInt s (1-dPivot k y) * ZmN s n M (dPivot k y) τ
  else Zmz d M (y-K) * gaussR d M (y-K) (2*τ+1)
    (by have := ZjS hn; dsimp [d]; omega) (by dsimp [M]; omega)
def Zne {n : ℕ} (k : Fin (n+1) → ℕ) (hn : 2 ≤ n) :
    Matrix (Fin (Zaa k + rowGap .typeD n + 1))
      (Fin (Zaa k + rowGap .typeD n + 1)) Zas :=
  fun y τ => if y.val = Zaa k then 1 else Znd k hn y.val τ.val
def dScale (K d : ℕ) : Zas :=
  (-1)^K * (∏ r : Fin (K+d), qInt (scale d) (-(r.val : ℤ)))
theorem Znf {n : ℕ} (k : Fin (n+1) → ℕ) (hn : 2 ≤ n) (hd : 0 < rowGap .typeD n) :
    let d := rowGap .typeD n
    let s := scale d
    let K := Zaa k
    (Zne k hn).det = dScale K d * (-qInt s 1) ^ k 0 *
      (stack (ZkW .typeD s k) (Zee K d s 2 hd (by unfold s scale; omega) (by decide))).det := by
  let d := rowGap .typeD n
  let K := Zaa k
  let s := scale d
  let G := Zee K d s 2 hd (by unfold s scale d; omega) (by decide)
  let C := stack (dFrame k s) G
  let f (y τ : ℕ) := Znd k hn y τ
  let v (r : Fin (K+d)) := qInt s (-(r.val : ℤ))
  have he (x r : Fin (K+d)) :
      f (if x.val < K then x.val else x.val + 1) (r.val + 1) -
        f (if x.val < K then x.val else x.val + 1) r.val = v r * C x r := by
    unfold C
    rw [ZmK]
    by_cases h : x.val < K
    · unfold K at h
      simp only [K, h, if_true, dif_pos, f, Znd, Nat.cast_add, cast_one, ← mul_sub]
      exact (Znc hn (ZjS hn) K s (dPivot k x.val) r).symm
    · have hh : ¬ x.val + 1 < K := by omega
      have hsub : x.val + 1 - K = x.val - K + 1 := by omega
      unfold K at h hh hsub
      simp only [K, if_neg h, dif_neg h, f, Znd, if_neg hh, hsub, Nat.cast_add, cast_one,
        show 2*((r.val : ℤ)+1)+1 = 2*r.val+3 by ring, G, Zee, s, d]
      rw [ZmG hn hd]
      have hv : v r * qInt s r.val = 1 := by unfold v; rw [← Zau, neg_add_cancel, Zat]
      rw [← mul_assoc (v r), ← mul_assoc (v r), mul_right_comm (v r), hv, one_mul, mul_sub]
  refine (ZmL (m := K+d) K (by omega) f).trans ?_
  simp_rw [he]
  rw [Matrix.det_mul_row]
  change (-1)^K * ((∏ r, v r) * (stack (dFrame k s) G).det) = _
  rw [Znb]
  simp only [dScale, v, K, d, s, G, mul_assoc]
def dEntry {d M : ℕ} (n : ℕ) (hd : 0 < d) (hM : 0 < M) (b τ : ℕ) : Zas :=
  if b = 0 then
    if τ < M then 1 else 1 - qInt (scale d) (((n : ℤ)-1)*(2*M-2*τ-1))
  else if τ < M then gaussR d M b (2*(τ : ℤ)+1) hd hM
  else if b < d then gaussP d M (2*(τ : ℤ)+1) b - gaussP d M (2*(τ : ℤ)+1) ((d : ℤ)-b) else 0
def Zng {n : ℕ} (k : Fin (n+1) → ℕ) (hn : 2 ≤ n) (hd : 0 < rowGap .typeD n) :
    Matrix (Fin (rowGap .typeD n+1)) (Fin (rowGap .typeD n+1)) Zas :=
  Matrix.of fun i j => dEntry n hd (show 0 < Zaa k+n by omega) i.val (dOmit k j.val)
def Znh {n : ℕ} (k : Fin (n+1) → ℕ) (d : ℕ) : Zas :=
  (∏ i : Fin (Zaa k), qInt (scale d) (1-dPivot k i.val)) *
    ((-1) ^ (∑ i : Fin (Zaa k), rowTag k i.val) *
      ∏ a : Fin d, Zmz d (Zaa k+n) (a.val+1))
theorem Zni {n : ℕ} (k : Fin (n+1) → ℕ) (hn : 2 ≤ n) (hd : 0 < rowGap .typeD n) :
    (Zne k hn).det = Znh k (rowGap .typeD n) * (Zng k hn hd).det := by
  let K := Zaa k
  let d := rowGap .typeD n
  let M := K+n
  let s := scale d
  have hM : 0 < M := by dsimp [M]; omega
  have hdn : d+2 = 2*n := ZjS hn
  let a (i : ℕ) := qInt s (1-dPivot k i)
  let g (i : Fin (d+1)) : Zas := if i.val = 0 then 1 else Zmz d M i.val
  let B (i : Fin (d+1)) (τ : ℕ) := g i * dEntry n hd hM i.val τ
  let A (i : Fin (K+d+1)) (τ : ℤ) :=
    if i.val = K then (1 : Zas) else Znd k hn i.val τ
  let F : Matrix (Fin K) (Fin (K+(d+1))) Zas :=
    fun i j => if j.val = rowTag k i.val + i.val then a i.val else 0
  let G : Matrix (Fin (d+1)) (Fin (K+(d+1))) Zas := fun i j => B i j.val
  have hf : (Matrix.of fun i (j : Fin (K+d+1)) => ZmR s n M (A i) j.val) = stack F G := by
    apply Matrix.ext
    intro i j
    rw [of_apply, ZmK]
    by_cases hi : i.val < K
    · rw [dif_pos hi]
      have hp : dPivot k i.val < M := by
        have := (ZkO k i.val hi).1
        unfold dPivot M K
        unfold K at hi
        omega
      have hA : A i = fun τ => a i.val * ZmN s n M (dPivot k i.val) τ := by
        funext τ
        unfold A
        rw [if_neg hi.ne, Znd, if_pos hi]
      rw [hA, ZmT _ _ _ _ _ hp]
      simp only [F, dPivot, ← Nat.cast_add, Nat.cast_inj]
    · rw [dif_neg hi]
      let b : Fin (d+1) := ⟨i.val-K, by omega⟩
      change _ = B b j.val
      by_cases he : i.val = K
      · have hb : b.val = 0 := by dsimp [b]; omega
        simp only [A, he, if_true, ZmR, B, g, hb, dEntry, s, Int.ofNat_lt, mul_one, one_mul]
        simp [d]
      · have hb : b.val ≠ 0 := by dsimp [b]; omega
        have hA : A i = fun τ => Zmz d M b.val * gaussR d M b.val (2*τ+1) hd hM := by
          funext τ
          unfold A
          rw [if_neg he, Znd, if_neg hi]
        rw [hA, ZmU hd hM (show b.val ≤ d by omega) hdn]
        simp only [B, g, dEntry, if_neg hb, Int.ofNat_lt]
  have he : (Zne k hn).det = (stack F G).det :=
    (ZmS s n M (by unfold M; omega) A).symm.trans (congrArg det hf)
  refine he.trans ((Zna k (m := d+1) (by omega) a B).trans ?_)
  have hg : (∏ i, g i) = ∏ a : Fin d, Zmz d M (a.val+1) := by
    rw [Fin.prod_univ_succ]
    simp [g]
  have hB : (Matrix.of fun i j : Fin (d+1) => B i (dOmit k j.val)).det =
      (∏ i, g i) * (Zng k hn hd).det := det_mul_column g (Zng k hn hd)
  rw [hB, hg]
  simp only [Znh, a, s, M, K, d, mul_assoc]
def Znj {n : ℕ} (k : Fin (n+1) → ℕ) (d : ℕ) : ℤ :=
  ((Zaa k : ℤ)+1)*d.choose 2 + (Zaa k : ℤ)*d -
    ∑ i : Fin (n+1), (i.val.choose 2 : ℤ)*k i
theorem Znk {n : ℕ} (k : Fin (n+1) → ℕ) :
    (∑ i : Fin (Zaa k), rowTag k i.val) = ∑ i : Fin (n+1), i.val*k i := by
  have ht (i : Fin (n+1)) (j : Fin (k i)) : rowTag k (ZkN k ⟨i,j⟩).val = i.val := by
    change rowTag k (Zkf k i.val + j.val) = i.val
    exact ZkP k i _ (by omega) (by have := j.isLt; omega)
  rw [← sum_comp (ZkN k), Fintype.sum_sigma]
  simp [ht, mul_comm]
theorem Znl {n : ℕ} (k : Fin (n+1) → ℕ) :
    (-1 : Zas) ^ (∑ i : Fin (n+1), (i.val-1)*k i) * (-1) ^ (∑ i : Fin (n+1), i.val*k i) =
      (-1) ^ Zaa k * (-1) ^ k 0 := by
  have he : (∑ i : Fin (n+1), i.val*k i) =
      (∑ i : Fin (n+1), (i.val-1)*k i) + ∑ i : Fin n, k i.succ := by
    rw [sum_univ_succ, sum_univ_succ (f := fun i : Fin (n+1) => (i.val-1)*k i)]
    simp [add_mul, sum_add_distrib]
  rw [he, pow_add, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul,
    Zaa, sum_univ_succ, pow_add, mul_right_comm, ← mul_pow]
  simp
theorem Znm {n : ℕ} (k : Fin (n+1) → ℕ) (d : ℕ) :
    (Zaa k : ℤ)*d.choose 2 - (∑ i : Fin (n+1), ((i.val-1).choose 2 : ℤ)*k i) +
      (∑ i : Fin (Zaa k), (1-dPivot k i.val)) =
    (∑ r : Fin (Zaa k+d), -(r.val : ℤ)) + 1*k 0 + Znj k d := by
  have hc (m : ℕ) : (∑ i : Fin m, (i.val : ℤ)) = m.choose 2 := by
    rw [← cast_sum, Fin.sum_univ_eq_sum_range (fun i : ℕ => i), sum_range_id, Nat.choose_two_right]
  have he : (∑ i : Fin (n+1), ((i.val-1).choose 2 : ℤ)*k i) +
      ((∑ i : Fin (n+1), i.val*k i : ℕ) : ℤ) + k 0 =
      (∑ i : Fin (n+1), (i.val.choose 2 : ℤ)*k i) + Zaa k := by
    unfold Zaa
    simp only [sum_univ_succ, val_zero, val_succ, Nat.add_sub_cancel, Nat.zero_sub,
      Nat.choose_succ_succ, choose_one_right, Nat.choose_zero_succ, Nat.cast_add, cast_zero,
      cast_sum, Nat.cast_mul, zero_mul, add_mul, one_mul, sum_add_distrib]
    ring
  simp only [dPivot, sum_sub_distrib, sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Finset.sum_neg_distrib, hc, ← cast_sum, Znk, Znj]
  have h := ZdO (Zaa k + d)
  rw [Nat.cast_add] at h
  linarith only [he, h, ZdO (Zaa k), ZdO d]
theorem Znn {n : ℕ} (k : Fin (n+1) → ℕ) (d : ℕ) :
    let s := scale d
    let K := Zaa k
    ZkX d s k * Znh k d =
      dScale K d * (-qInt s 1) ^ k 0 *
        (qInt s (Znj k d) * ∏ a : Fin d, Zmz d (K+n) (a.val+1)) := by
  dsimp only [ZkX, Znh, dScale]
  rw [Zdi, Zdi, Znk, neg_eq_neg_one_mul (qInt _ _), mul_pow, Zax]
  have h := congrArg (qInt (scale d)) (Znm k d)
  rw [Zau, Zau, Zau] at h
  have hs := congrArg₂ (· * ·) (Znl k) h
  linear_combination (∏ a : Fin d, Zmz d (Zaa k+n) (a.val+1)) * hs
theorem Zno {n : ℕ} (k : Fin (n+1) → ℕ) (hn : 2 ≤ n) (hd : 0 < rowGap .typeD n) :
    let K := Zaa k
    let d := rowGap .typeD n
    let s := scale d
    ZaN s (Zaq .typeD k) =
      qInt s (Znj k d) * ZeR d s 2 *
        (∏ a : Fin d, Zmz d (K+n) (a.val+1)) * (Zng k hn hd).det := by
  let K := Zaa k
  let d := rowGap .typeD n
  let s := scale d
  have hs : 0 < s := by unfold s scale d; omega
  have hz : dScale K d * (-qInt s 1) ^ k 0 ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (prod_ne_zero_iff.mpr fun _ _ => Zaw _ _)) (pow_ne_zero _ (neg_ne_zero.mpr (Zaw _ _)))
  dsimp only
  rw [Zli .typeD k hd (Zlh hn hs k)]
  apply mul_left_cancel₀ hz
  rw [mul_left_comm _ (ZkX _ _ _ * _), ← Znf k hn hd,
    Zni k hn hd, mul_mul_mul_comm, Znn]
  dsimp only [K, s, d]
  ring
def dMix {d : ℕ} (n : ℕ) (A : Matrix (Fin (d+1)) (Fin (d+1)) Zas) :
    Matrix (Fin (d+1)) (Fin (d+1)) Zas :=
  fun i j => A i j + if 0 < i.val ∧ i.val+1 < n then A ⟨d-i.val, by omega⟩ j else 0
theorem Znp {d n : ℕ} (hd : d+2 = 2*n) (A : Matrix (Fin (d+1)) (Fin (d+1)) Zas) :
    (dMix n A).det = A.det := by
  let T : Matrix (Fin (d+1)) (Fin (d+1)) Zas := Matrix.of fun i j =>
    if 0 < i.val ∧ i.val+1 < n then if (⟨d-i.val, by omega⟩ : Fin (d+1)) = j then 1 else 0 else 0
  have h (i j : Fin (d+1)) (hij : j ≤ i) : T i j = 0 := by
    simp only [T, of_apply, ext_iff]
    split_ifs <;> first | rfl | (exfalso; omega)
  have hu : (1+T).IsUpperTriangular := by
    intro i j hij
    change j < i at hij
    simp [hij.ne', h _ _ hij.le]
  have he : dMix n A = (1+T) * A := by
    rw [Matrix.add_mul, Matrix.one_mul]
    ext i j : 1
    by_cases hi : 0 < i.val ∧ i.val+1 < n <;> simp only [dMix, Matrix.add_apply, mul_apply,
      T, of_apply, hi, ite_false] <;> simp
  rw [he, det_mul, Matrix.det_of_isUpperTriangular hu]
  simp [h _ _ le_rfl]
def dTop {n : ℕ} (k : Fin (n+1) → ℕ) (hn : 2 ≤ n) (hd : 0 < rowGap .typeD n) :
    Matrix (Fin n) (Fin n) Zas :=
  Matrix.of fun i j =>
    let d := rowGap .typeD n
    let R (b : ℕ) := gaussR d (Zaa k+n) b (2*(dOmit k j.val : ℤ)+1) hd (by omega)
    R (if i.val = 0 then d else i.val) +
      if 0 < i.val ∧ i.val+1 < n then R (d-i.val) else 0
def Znq (n d M : ℕ) : Matrix (Fin (n-1)) (Fin (n-1)) Zas :=
  Matrix.of fun i j =>
    let h := 2*((M : ℤ)+j.val)+1
    if n+i.val = d then 1 - qInt (scale d) (((n : ℤ)-1)*(2*M-2*(M+j.val)-1))
    else gaussP d M h ((n : ℤ)+i.val) - gaussP d M h ((d : ℤ)-(n+i.val))
theorem Znr {n d M : ℕ} (hd : 0 < d) (hM : 0 < M) (hdn : d+2 = 2*n)
    (b τ : ℕ) (hb : 0 < b) (hb' : b < n) (hτ : M ≤ τ) :
    dEntry n hd hM b τ + (if 0 < b ∧ b+1 < n then dEntry n hd hM (d-b) τ else 0) = 0 := by
  have h₁ : b < d := by omega
  have h₂ : d-b < d := by omega
  have h₃ : d-b ≠ 0 := by omega
  simp only [dEntry, if_neg hb.ne', if_neg h₃, if_neg (not_lt.mpr hτ), if_pos h₁, if_pos h₂,
    cast_sub h₁.le, sub_sub_cancel]
  split
  · ring
  · rw [show (d : ℤ)-b = b by omega, sub_self, add_zero]
set_option maxHeartbeats 600000 in
theorem Zns {n : ℕ} (k : Fin (n+1) → ℕ) (hn : 2 ≤ n) (hd : 0 < rowGap .typeD n) :
    (Zng k hn hd).det = -((dTop k hn hd).det *
      (Znq n (rowGap .typeD n) (Zaa k+n)).det) := by
  let d := rowGap .typeD n
  let M := Zaa k + n
  have hM : 0 < M := by unfold M; omega
  have hdn : d+2 = 2*n := ZjS hn
  let σ := Equiv.swap (0 : Fin (d+1)) (Fin.last d)
  let A := (dMix n (Zng k hn hd)).submatrix σ id
  let e : Fin n ⊕ Fin (n-1) ≃ Fin (d+1) := finSumFinEquiv.trans (finCongr (by omega))
  let L (i : Fin n) := e (Sum.inl i)
  let R (i : Fin (n-1)) := e (Sum.inr i)
  have hl (i : Fin n) : (L i).val = i.val := rfl
  have hr (i : Fin (n-1)) : (R i).val = n+i.val := rfl
  have hlo (i : Fin n) : dOmit k (L i).val < M := by
    rw [hl]
    have := ZmX k i
    unfold Zlj at this
    unfold M
    omega
  have hhi (j : Fin (n-1)) : dOmit k (R j).val = M + j.val := by
    rw [hr, ZmY k _ (by omega), ← add_assoc]
  have hu (i : Fin n) (j : Fin (d+1)) :
      A (L i) j = dEntry n hd hM (if i.val = 0 then d else i.val) (dOmit k j.val) +
        if 0 < i.val ∧ i.val+1 < n then dEntry n hd hM (d-i.val) (dOmit k j.val) else 0 := by
    have hne : L i ≠ Fin.last d := by rw [Ne, ext_iff, hl, val_last]; omega
    have hz : L i = 0 ↔ i.val = 0 := by rw [ext_iff, hl, val_zero]
    simp only [A, submatrix_apply, id_eq, σ, Equiv.swap_apply_def, hz, if_neg hne]
    by_cases hi : i.val = 0
    · simp only [hi, if_true, dMix, Zng, of_apply, val_last,
        if_neg (by omega : ¬ (0 < d ∧ d+1 < n)), lt_self_iff_false, false_and, if_false]
    · simp only [if_neg hi, dMix, Zng, of_apply, hl, d, M]
  have h11 (i j : Fin n) : A (L i) (L j) = dTop k hn hd i j := by
    rw [hu]
    have hp : (if i.val = 0 then d else i.val) ≠ 0 := by split <;> omega
    have hq : d-i.val ≠ 0 := by omega
    simp only [dEntry, if_neg hp, if_neg hq, if_pos (hlo j)]
    simp only [hl, dTop, of_apply, d, M]
  have h12 (i : Fin n) (j : Fin (n-1)) : A (L i) (R j) = 0 := by
    rw [hu, hhi]
    by_cases hi : i.val = 0
    · simp only [hi, if_true, dEntry, if_neg (show d ≠ 0 by omega),
        if_neg (show ¬ M+j.val < M by omega), if_neg (show ¬ d < rowGap .typeD n by unfold d; omega), lt_self_iff_false, false_and, if_false, add_zero]
    · rw [if_neg hi]
      exact Znr hd hM hdn _ _ (by omega) i.isLt (by omega)
  have h22 (i j : Fin (n-1)) : A (R i) (R j) = Znq n d M i j := by
    have hz : R i ≠ 0 := by rw [Ne, ext_iff, hr, val_zero]; omega
    have he : R i = Fin.last d ↔ n+i.val = d := by rw [ext_iff, hr, val_last]
    simp only [A, submatrix_apply, id_eq, σ, Equiv.swap_apply_def, if_neg hz, he]
    by_cases hi : n+i.val = d
    · simp only [if_pos hi, dMix, Zng, of_apply, val_zero, lt_self_iff_false,
        false_and, if_false, add_zero, dEntry, if_true, Znq, hhi, M, d, if_neg (show ¬ Zaa k+n+j.val < Zaa k+n by omega),
        Nat.cast_add]
    · simp only [if_neg hi, dMix, Zng, of_apply, hr i, dEntry, Znq, hhi,
        if_neg (by omega : ¬ (0 < n+i.val ∧ n+i.val+1 < n)), add_zero,
        if_neg (by omega : n+i.val ≠ 0), if_neg (show ¬ M+j.val < Zaa k+n by unfold M; omega),
        if_pos (show n+i.val < rowGap .typeD n by unfold d at *; omega), Nat.cast_add]
      rfl
  have he : A.submatrix e e =
      fromBlocks (dTop k hn hd) 0 (A.submatrix R L) (Znq n d M) := by
    apply Matrix.ext
    intro i j
    cases i <;> cases j
    · exact h11 _ _
    · exact h12 _ _
    · rfl
    · exact h22 _ _
  have ha : A.det = - (Zng k hn hd).det := by
    unfold A σ
    rw [Matrix.det_permute, Znp hdn, Equiv.Perm.sign_swap (by
      rw [Ne, ext_iff, val_zero, val_last]; omega)]
    simp
  rw [← Matrix.det_submatrix_equiv_self e, he, Matrix.det_fromBlocks_zero₁₂] at ha
  exact (neg_eq_iff_eq_neg.mp ha.symm)
theorem Znt (d b : ℕ) (hd : 0 < d) (l : ℤ) :
    Zmv d b hd l = (b : ℤ)+d*l := rfl
theorem Znu (d b : ℕ) (hd : 0 < d) (l : ℕ) :
    Zmw d b hd l = (b : ℤ)+d*l := rfl
theorem Znv (f : Zmr ℤ) (g h : Zmr ℕ)
    (hg : ∀ l : ℕ, f l = g l) (hh : ∀ l : ℕ, f (Int.negSucc l) = h l) :
    f.hsum = g.hsum + h.hsum := by
  let p : ℕ ↪ ℤ := ⟨Int.ofNat, Int.ofNat_injective⟩
  let q : ℕ ↪ ℤ := ⟨Int.negSucc, fun _ _ he => Int.negSucc.inj he⟩
  have he : f = g.embDomain p + h.embDomain q := by
    apply SummableFamily.ext
    intro r
    rw [SummableFamily.add_apply]
    cases r with
    | ofNat l =>
      change f l = g.embDomain p (p l) + h.embDomain q (p l)
      rw [SummableFamily.embDomain_image,
        SummableFamily.embDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h), add_zero, hg]
    | negSucc l =>
      change f (Int.negSucc l) = g.embDomain p (q l) + h.embDomain q (q l)
      rw [SummableFamily.embDomain_image,
        SummableFamily.embDomain_of_notMem_range _ _ (by rintro ⟨_, h⟩; cases h), zero_add, hh]
  rw [he, SummableFamily.hsum_add, SummableFamily.hsum_embDomain,
    SummableFamily.hsum_embDomain]
theorem Znw {d M j : ℕ} (h : ℤ) (hd : 0 < d) (hM : 0 < M) (hj : j < d) :
    (Zmx d M h hM (Zmv d j hd)).hsum =
      if j = 0 then 2 * gaussR d M d h hd hM else
        gaussR d M j h hd hM + gaussR d M (d-j) h hd hM := by
  let F (b : ℕ) := Zmx d M h hM (Zmw d b hd)
  rw [Znv _ (F j) (F (d-j)) (fun l => by simp only [F, Zmy]; rfl)
    (fun l => by
      simp only [F, Zmy]
      have he : Zmv d j hd (Int.negSucc l) = -Zmw d (d-j) hd l := by
        simp [Znu, Znt, cast_sub hj.le, Int.negSucc_eq]
        ring
      rw [he, gaussD, gaussD, neg_sq, mul_neg, sub_neg_eq_add, ← sub_eq_add_neg, add_comm])]
  by_cases hz : j = 0
  · subst j
    have he : (F 0).hsum = F 0 0 + (F d).hsum := by
      apply Zet
      intro l
      simp only [F, Zmy]
      congr 1
      simp [Znu]
      ring
    have h0 : F 0 0 = 2 := by
      simp [F, Zmy, Zmw, Zmv, gaussD, Zat]
      norm_num
    rw [he, h0, Nat.sub_zero, if_pos rfl, gaussR, if_pos rfl]
    unfold F
    ring
  · simp [F, gaussR, hz, hj.ne, show d-j ≠ d by omega]
theorem Znx {d M j : ℕ} (hd : 0 < d) (hM : 0 < M) (h : ℤ) (F : Zmr ℤ)
    (c : Zas) (he : ∀ r, let z := (j : ℤ) + d*r
      c * F r = gaussP d M h z + gaussP d M h (d-z)) :
    c * F.hsum = (Zmx d M h hM (Zmv d j hd)).hsum := by
  let p := Zmv d j hd
  let G (B : ℤ) := Zmt (24*(M : ℤ)) B (by omega) p
  let e : ℤ ≃ ℤ := Equiv.addRight 1
  have hf : c • F = G (-(12*(d : ℤ)*h)) +
      SummableFamily.Equiv e (G (12*(d : ℤ)*h)) := by
    apply SummableFamily.ext
    intro r
    have hs : (c • F) r = c * F r := of_symm_smul_of_eq_mul
    rw [hs, he, SummableFamily.add_apply]
    change _ = G _ r + G _ (r-1)
    simp only [G, Zmu, gaussP, p, Znt]
    congr 2 <;> ring
  rw [← SummableFamily.hsum_smul, hf, SummableFamily.hsum_add,
    SummableFamily.hsum_equiv, Zmx, SummableFamily.hsum_add]
theorem qRat_D (d H : ℕ) (z : ℤ) :
    qRat (scale d) (((H : ℚ)-1/2)*z) = qInt 1 (12*(d : ℤ)*(2*H-1)*z) := by
  have he : (scale d : ℚ) * (((H : ℚ)-1/2)*z) = ((12*(d : ℤ)*(2*H-1)*z : ℤ) : ℚ) := by
    unfold scale
    push_cast
    ring
  simp only [qRat, qInt, he, Int.floor_intCast, cast_one, one_mul]
def Zny (d M j : ℕ) := qInt 1 (24*(M : ℤ)*((j : ℤ)^2-d*j))
def Znz (d n H : ℕ) := qInt 1 (12*(d : ℤ)*(2*H-1)*(n-1))
theorem ZnA {n : ℕ} (k : Fin (n+1) → ℕ) (hn : 2 ≤ n) (i j : Fin n) (r : ℤ) :
    let d := rowGap .typeD n
    let M := Zaa k+n
    let z := (j.val : ℤ)+d*r
    let h := 2*(dOmit k i.val : ℤ)+1
    Zny d M j.val * Znz d n (Zlj k i) * Zlx .typeD (scale d) k i j r =
      gaussP d M h z + gaussP d M h (d-z) := by
  let d := rowGap .typeD n
  let M := Zaa k+n
  have hm : Zlk .typeD k = 2*M := by simp [Zlk, M]; omega
  have hu : (dOmit k i.val : ℤ) = M - (Zlj k i : ℤ) := by
    have := ZmX k i
    unfold M
    omega
  have hd : (d : ℤ) = 2*(n : ℤ)-2 := by have := ZjS hn; unfold d; omega
  have hq := Int.mul_ediv_cancel' (Int.even_mul_pred_self r).two_dvd
  dsimp only
  simp only [Zlx, Zlw, Zll, show Family.typeD ≠ .typeA by decide,
    false_and, if_false, if_true, map_one, one_mul, hm, ← Int.cast_neg, qRat_D, hu, Zny, Znz,
    gaussP, ← show d = rowGap .typeD n from rfl, ← show M = Zaa k+n from rfl]
  rw [ZmD (scale d)]
  rw [mul_add, mul_add]
  simp only [← Zau, Zlp, Zlu, scale]
  congr 2 <;> push_cast <;> rw [hd] <;>
    linear_combination (24*(2*(n : ℤ)-2)^2*(M : ℤ)) * hq
def dEnd {n : ℕ} (i : Fin n) : Zas :=
  (if i.val = 0 then 2 else 1) * (if i.val+1 = n then 2 else 1)
theorem ZnB {n : ℕ} (hn : 2 ≤ n) : (∏ i : Fin n, dEnd i) = 4 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨n-1, by omega⟩
  have ha (i : Fin n) : i.val = 0 ↔ i = a := by rw [ext_iff]
  have hb (i : Fin n) : i.val+1 = n ↔ i = b := by rw [ext_iff]; dsimp [b]; omega
  simp only [dEnd, ha, hb, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  norm_num
theorem ZnC {n : ℕ} (k : Fin (n+1) → ℕ) (hn : 2 ≤ n) (hd : 0 < rowGap .typeD n)
    (i j : Fin n) :
    let d := rowGap .typeD n
    let M := Zaa k+n
    let s := scale d
    let h := Zly .typeD (by simpa [ZkY] using hn)
      (show 0 < s by unfold s scale d; omega) k i j
    dEnd j * dTop k hn hd j i = Zny d M j.val * Znz d n (Zlj k i) *
      Zca (Zlx .typeD s k i j) h.1 h.2 := by
  let d := rowGap .typeD n
  let M := Zaa k+n
  have hdn : d+2 = 2*n := ZjS hn
  have hj : j.val < d := by omega
  let H := 2*(dOmit k i.val : ℤ)+1
  let h := Zly .typeD (by simpa [ZkY] using hn)
      (show 0 < scale d by unfold scale d; omega) k i j
  let F : Zmr ℤ := ⟨Zlx .typeD (scale d) k i j, h.1, h.2⟩
  let c := Zny d M j.val * Znz d n (Zlj k i)
  change _ = c * F.hsum
  rw [Znx (j := j.val) hd (show 0 < M by unfold M; omega) H F c (ZnA k hn i j),
    Znw _ hd _ hj]
  simp only [dTop, of_apply, dEnd, H, M]
  by_cases h0 : j.val = 0
  · simp only [if_pos h0, if_neg (show j.val+1 ≠ n by omega), if_neg (show ¬(0 < j.val ∧ j.val+1 < n) by omega),
      mul_one, add_zero]
  by_cases h1 : j.val+1 = n
  · have he : rowGap .typeD n - j.val = j.val := by unfold d at *; omega
    simp only [if_neg h0, if_pos h1, if_neg (show ¬(0 < j.val ∧ j.val+1 < n) by omega),
      one_mul, add_zero, he, two_mul]
  · simp only [if_neg h0, if_neg h1, if_pos (show 0 < j.val ∧ j.val+1 < n by omega), one_mul]
def ZnD {n : ℕ} (k : Fin (n+1) → ℕ) (d : ℕ) (i : Fin n) :=
  qInt 1 (12*(d : ℤ)*(2*Zlj k i-1)*i.val)
theorem ZnE {n : ℕ} (k : Fin (n+1) → ℕ) (hn : 2 ≤ n) (hd : 0 < rowGap .typeD n) :
    let d := rowGap .typeD n
    let s := scale d
    4 * (dTop k hn hd).det =
      (∏ j : Fin n, Zny d (Zaa k+n) j.val) * (∏ i : Fin n, ZnD k d i) *
      Zlz (s := s) .typeD (by simpa [ZkY] using hn) (by unfold s scale; omega) k := by
  let d := rowGap .typeD n
  let s := scale d
  have hr : ZkY .typeD n := by simpa [ZkY] using hn
  have hs : 0 < s := by unfold s scale d; omega
  let A := Matrix.of fun i j : Fin n => Zca (Zlx .typeD s k i j)
    (Zly .typeD hr hs k i j).1 (Zly .typeD hr hs k i j).2
  let v (j : Fin n) := Zny d (Zaa k+n) j.val
  let w (i : Fin n) := Znz d n (Zlj k i)
  let z (i : Fin n) := qRat s (Zll .typeD k i * (n-i.val-1 : ℕ))
  have hw (i : Fin n) : w i = ZnD k d i * z i := by
    have he : ((n-i.val-1 : ℕ) : ℤ) = (n : ℤ)-i.val-1 := by omega
    unfold w Znz ZnD z s Zll
    rw [if_pos rfl, show ((n-i.val-1 : ℕ) : ℚ) = (((n-i.val-1 : ℕ) : ℤ) : ℚ) by simp, qRat_D, ← Zau, he]
    congr 1
    ring
  have he : (Matrix.of fun i j => dEnd i * dTop k hn hd i j) =
      Matrix.of fun i j => v i * (w j * A.transpose i j) := by
    apply Matrix.ext
    intro i j
    rw [of_apply, of_apply, ← mul_assoc]
    exact ZnC k hn hd j i
  change _ = (∏ j, v j) * (∏ i, ZnD k d i) * ((∏ i, z i) * A.det)
  rw [← ZnB hn, ← det_mul_column, he]
  refine (det_mul_column v (Matrix.of fun i j => w j * A.transpose i j)).trans ?_
  rw [Matrix.det_mul_row, det_transpose]
  simp_rw [hw]
  rw [Finset.prod_mul_distrib]
  ring
open Polynomial Polynomial.Chebyshev in
theorem ZnF (i : ℕ) :
    (S Zas i).Monic ∧ (S Zas i).natDegree = i := by
  induction i using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more i h g =>
    rw [Nat.cast_add, cast_ofNat, S_add_two, ← cast_one (R := ℤ), ← Nat.cast_add]
    have hm := monic_X.mul g.1
    have he : (X * S Zas (i+1 : ℕ)).natDegree = i+2 := by
      rw [natDegree_mul monic_X.ne_zero g.1.ne_zero, natDegree_X, g.2]
      omega
    have hl : (S Zas i).natDegree < (X * S Zas (i+1 : ℕ)).natDegree := by rw [he, h.2]; omega
    exact ⟨hm.sub_of_left (degree_lt_degree hl), (natDegree_sub_eq_left_of_natDegree_lt hl).trans he⟩
def dX (y : ℤ) := qInt 1 (-y) + qInt 1 y
open Polynomial Polynomial.Chebyshev in
theorem ZnG (y : ℤ) (i : ℕ) :
    (qInt 1 (-y) - qInt 1 y) * (S Zas i).eval (dX y) =
    qInt 1 (-y*(i+1)) - qInt 1 (y*(i+1)) := by
  have h : qInt 1 (-y) * qInt 1 y = 1 := by rw [← Zau, neg_add_cancel, Zat]
  have he (r : ℕ) : qInt 1 (-y*(r+1)) - qInt 1 (y*(r+1)) =
      qInt 1 (-y)^(r+1) - qInt 1 y^(r+1) := by rw [Zax, Zax]; push_cast; rfl
  rw [he]
  induction i using Nat.twoStepInduction with
  | zero => simp
  | one => simp [dX]; ring
  | more i hi hj =>
    rw [Nat.cast_add, cast_ofNat, S_add_two, ← cast_one (R := ℤ), ← Nat.cast_add,
      eval_sub, eval_mul, eval_X, mul_sub, mul_left_comm, hi, hj]
    unfold dX
    rw [pow_succ _ (i+2), pow_succ _ (i+2), pow_succ _ (i+1), pow_succ _ (i+1)]
    linear_combination (qInt 1 (-y)^(i+1) - qInt 1 y^(i+1)) * h
def dY (d j : ℕ) : ℤ := 12*(d : ℤ)*(2*j+1)
def ZnH (d M i : ℕ) := qInt 1 (24*(M : ℤ)*((i : ℤ)+1)^2 - 6*M*(d : ℤ)^2)
def ZnI (n d j : ℕ) := qInt 1 (-(n : ℤ)*dY d j) * (1-qInt 1 (2*dY d j))
open Polynomial in
theorem ZnJ (n d j i : ℕ) :
    ZnI n d j * (Chebyshev.S Zas i).eval (dX (dY d j)) =
      qInt 1 (((1 : ℤ)-n)*dY d j) *
        (qInt 1 (-dY d j*(i+1)) - qInt 1 (dY d j*(i+1))) := by
  rw [← ZnG, ← mul_assoc]
  congr 1
  rw [ZnI, mul_sub, mul_one, mul_sub, ← Zau, ← Zau, ← Zau]
  congr 2 <;> ring
open Polynomial in
theorem ZnK {n d : ℕ} (hd : d+2 = 2*n) (M : ℕ) (i j : Fin (n-1)) :
    Znq n d M i j =
      ((if i.val+2 = n then -1 else 1) * ZnH d M i.val) *
        (ZnI n d j.val * (Chebyshev.S Zas i.val).eval (dX (dY d j.val))) := by
  have he : (d : ℤ) = 2*(n : ℤ)-2 := by omega
  rw [Znq, of_apply, ZnJ, ZnH, dY]
  by_cases h : i.val+2 = n
  · rw [if_pos h, if_pos (show n+i.val = d by omega), ZmD, scale, neg_one_mul,
      neg_mul, ← mul_assoc (qInt 1 _), ← Zau, mul_sub (qInt 1 _), ← Zau, ← Zau, neg_sub,
      ← Zat 1]
    push_cast
    rw [he, show (i.val : ℤ) = (n : ℤ)-2 by omega]
    congr 2 <;> ring
  · rw [if_neg h, if_neg (show n+i.val ≠ d by omega), one_mul, ← mul_assoc, ← Zau,
      mul_sub, ← Zau, ← Zau, gaussP, gaussP, he]
    congr 2 <;> ring
def dSmall (n d : ℕ) :=
  (∏ j : Fin (n-1), ZnI n d j.val) * ZeJ (fun j : Fin (n-1) => dX (dY d j.val))
open Polynomial in
theorem ZnL {n d : ℕ} (hn : 2 ≤ n) (hd : d+2 = 2*n) (M : ℕ) :
    (Znq n d M).det = -((∏ i : Fin (n-1), ZnH d M i.val) * dSmall n d) := by
  let v (j : Fin (n-1)) := dX (dY d j.val)
  let P (i : Fin (n-1)) := Chebyshev.S Zas i.val
  let C := Matrix.of fun i j => (P j).eval (v i)
  let w (j : Fin (n-1)) := ZnI n d j.val
  let u (i : Fin (n-1)) : Zas := if i.val+2 = n then -1 else 1
  let a : Fin (n-1) := ⟨n-2, by omega⟩
  have hu : (∏ i, u i) = -1 := by
    have he (i : Fin (n-1)) : i.val+2 = n ↔ i = a := by rw [ext_iff]; dsimp [a]; omega
    simp only [u, he, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  have hc : C.det = ZeJ v := by
    rw [show C.det = (Matrix.vandermonde v).det from
      (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v P
        (fun i => (ZnF i.val).2) (fun i => (ZnF i.val).1)).symm, Matrix.det_vandermonde]
    have he (i : Fin (n-1)) : Ioi i = Finset.univ.filter (i < ·) := by ext; simp
    simp only [he, ZeJ]
  let r (i : Fin (n-1)) := u i * ZnH d M i.val
  have he : Znq n d M = Matrix.of fun i j => r i * (w j * C.transpose i j) :=
    Matrix.ext (ZnK hd M)
  rw [he]
  refine (det_mul_column r (Matrix.of fun i j => w j * C.transpose i j)).trans ?_
  rw [Matrix.det_mul_row, det_transpose, hc]
  unfold r
  rw [Finset.prod_mul_distrib, hu, neg_one_mul, neg_mul]
  rfl
def dPack (s a m : ℕ) := ∏ i ∈ Finset.range m, Zcb s 1 (a+1+2*i)
def dUnit (s a i : ℕ) :=
  Zcb s (1+i) a * (1-qInt s (a+1+2*(i : ℤ)))
theorem ZnM (s a m : ℕ) :
    (∏ i : Fin m, dUnit s a i.val) * ZeJ (fun i : Fin m => point s (a+1) i.val) =
    qInt s (∑ i : Fin m, -(i.val : ℤ)*i.val) * dPack s a m := by
  induction m with
  | zero => simp [ZeJ, dPack, Zat]
  | succ m ih =>
    have he : dUnit s a m * (Zcb s 1 m * Zcb s (a+1+m : ℕ) m) =
        Zcb s 1 (a+1+2*m) := by
      rw [show a+1+2*m = m+a+m+1 by omega, Zcc, Zce,
        Zce, dUnit, show (1 : ℤ)+(m+a : ℕ) = (a+1+m : ℕ) by omega,
        show (1 : ℤ)+(m+a+m : ℕ) = a+1+2*(m : ℤ) by omega]
      ring
    rw [Fin.prod_univ_castSucc, ZeL, Fin.sum_univ_castSucc, Zau]
    simp only [val_castSucc, val_last, ZeU]
    rw [show dPack s a (m+1) = dPack s a m * Zcb s 1 (a+1+2*m) from Finset.prod_range_succ _ _,
      ← he]
    rw [mul_mul_mul_comm, ih]
    ring
def dDen (s d : ℕ) :=
  ∏ a : Fin d, ((1 - qInt s (a.val+1 : ℕ)) * (1 - qInt s (2*((a.val+1 : ℕ) : ℤ))))
theorem ZnN (s d : ℕ) :
    dDen s d * ZeJ (fun i : Fin d => point s 2 i.val) =
      qInt s (∑ i : Fin d, -(i.val : ℤ)*i.val) * dPack s 1 d := by
  rw [← ZnM]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp [dUnit, Zcb, add_comm, mul_add]
def ZnO (n d : ℕ) : ℤ :=
  (∑ j : Fin (n-1), -(n : ℤ)*dY d j.val) + (-12*(d : ℤ))*(n-1).choose 2 +
    (scale d : ℤ)*(∑ i : Fin (n-1), -(i.val : ℤ)*i.val)
theorem ZnP (n d : ℕ) :
    dSmall n d = qInt 1 (ZnO n d) * dPack (scale d) 0 (n-1) := by
  have hx (i : ℕ) : dX (dY d i) = qInt 1 (-12*(d : ℤ)) * point (scale d) 1 i := by
    rw [dX, dY, point, mul_add (qInt 1 _), ZmD (scale d), ZmD (scale d),
      ← Zau, ← Zau, scale]
    congr 2 <;> push_cast <;> ring
  have hu (i : ℕ) : 1-qInt 1 (2*dY d i) = dUnit (scale d) 0 i := by
    simp only [dUnit, Zcb, range_zero, prod_empty, one_mul]
    rw [ZmD (scale d), dY, scale]
    congr 2
    push_cast
    ring
  unfold dSmall ZnI ZnO
  simp_rw [hx, hu]
  rw [ZeM, Finset.prod_mul_distrib, Zdi, mul_mul_mul_comm, ZnM,
    Zax, ZmD (scale d), ← Zau, ← mul_assoc, ← Zau]
theorem ZnQ {R : Type*} [CommMonoid R] (f : ℕ → R) (m : ℕ) :
    (∏ j ∈ Finset.range (2*m), f j) = ∏ i ∈ Finset.range m, (f (2*i) * f (2*i+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [mul_succ, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ, ih, mul_assoc]
theorem ZnR {s : ℕ} (hs : 0 < s) (a : ℕ) :
    ZaG s a 2 * ZaG s (a+1) 2 = ZaG s a 1 := by
  have hp : ZaF s a 1 = ZaF s a 2 * ZaF s (a+1) 2 := by
    have h (m : ℕ) : ZaE s a 1 (2*m) =
        ZaE s a 2 m * ZaE s (a+1) 2 m := by
      unfold ZaE
      rw [ZnQ, Finset.prod_mul_distrib]
      simp only [one_mul, show ∀ i, a+(2*i+1) = a+1+2*i by intro i; omega]
    apply PowerSeries.ext
    intro l
    rw [← ZaI hs (by decide) (show l+1 ≤ 2*(l+1) by omega), h,
      coeff_mul, coeff_mul]
    refine sum_congr rfl fun ij hij => ?_
    have h := HasAntidiagonal.mem_antidiagonal.mp hij
    rw [ZaI hs (by decide) (by omega), ZaI hs (by decide) (by omega)]
  unfold ZaG
  rw [hp, map_mul]
theorem ZnS {s : ℕ} (hs : 0 < s) (m : ℕ) :
    Zcb s 1 m * ZaG s (1+m) 1 = ZaG s 1 1 := by
  induction m with
  | zero => simp [Zcb]
  | succ m ih =>
    rw [Zcc, mul_assoc, ← ih]
    congr 1
    rw [ZaK (a := 1+m) hs (by decide)]
    simp [add_assoc]
theorem ZnT {s : ℕ} (hs : 0 < s) (m : ℕ) :
    dPack s 1 m * ZaG s (2+2*m) 2 = dPack s 0 m * ZaG s 2 2 := by
  induction m with
  | zero => simp [dPack]
  | succ m ih =>
    unfold dPack at *
    rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_right_comm _ _ (ZaG s 2 2),
      ← ih, ZaK (a := 2+2*m) hs (by decide), mul_succ,
      show 1+1+2*m = 0+1+2*m+1 by omega, Zcc,
      show (1 : ℤ)+(0+1+2*m : ℕ) = (2+2*m : ℕ) by omega, ← Nat.add_assoc 2 (2*m) 2]
    ring
theorem ZnU {s : ℕ} (hs : 0 < s) (m : ℕ) :
    dPack s 1 (2*m) =
      dPack s 0 m * (ZaG s 2 2 * ZaG s 1 1 ^ m) * ZeP (2*m) s 2 := by
  let f (a : ℕ) := ZaG s (2+2*m+a) 2
  have he : ZeP (2*m) s 2 = (∏ a ∈ Finset.range (2*m+1), f a)⁻¹ := by
    simp [ZeP, f]
  have hz : (∏ a ∈ Finset.range (2*m+1), f a) ≠ 0 :=
    prod_ne_zero_iff.mpr fun a _ => ZaL hs (by omega)
  have hx (i : ℕ) : Zcb s 1 (1+1+2*(m+i)) * (f (2*i+1) * f (2*i+1+1)) = ZaG s 1 1 := by
    unfold f
    rw [← Nat.add_assoc _ (2*i+1) 1, ZnR hs,
      show 2+2*m+(2*i+1) = 1+(1+1+2*(m+i)) by omega, ZnS hs]
  rw [he, ← div_eq_mul_inv, eq_div_iff hz, Finset.prod_range_succ', ZnQ, mul_comm _ (f 0)]
  have hsplit : dPack s 1 (2*m) = dPack s 1 m *
      ∏ i ∈ Finset.range m, Zcb s 1 (1+1+2*(m+i)) := by
    unfold dPack
    rw [two_mul, Finset.prod_range_add]
  rw [hsplit, mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  simp only [hx, Finset.prod_const, Finset.card_range, show f 0 = ZaG s (2+2*m) 2 from rfl,
    ZnT hs, mul_assoc]
theorem ZnV {n : ℕ} (k : Fin (n+1) → ℕ) :
    (∑ i : Fin n, (Zlj k i : ℤ)*i.val) =
      (∑ j : Fin (n+1), (j.val.choose 2 : ℤ)*k j) +
      ∑ i : Fin n, ((n : ℤ)-i.val)*i.val := by
  have h (j : Fin (n+1)) : (∑ i : Fin n, if i.val < j.val then i.val else 0) = j.val.choose 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < j.val then i else 0), ← sum_filter]
    have hr : (Finset.range n).filter (fun i => i < j.val) = Finset.range j.val := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hr, sum_range_id, Nat.choose_two_right]
  simp only [Zlj, Nat.cast_add, cast_sub (Fin.isLt _).le, add_mul, sum_add_distrib]
  congr 1
  simp only [cast_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← h, cast_sum, sum_mul]
  apply sum_congr rfl
  intro i _
  split <;> simp [mul_comm]
theorem dQuad (m : ℕ) (f : ℤ → ℤ) (a b c : ℤ) (h : ∀ x, f x = a*x^2+b*x+c) :
    6*(∑ i : Fin m, f i.val) =
      (m : ℤ)*((m-1)*(2*m-1)*a+3*(m-1)*b+6*c) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [val_castSucc, val_last, ih, Nat.cast_add, cast_one, h m]
    ring
def ZnW (d M : ℕ) : ℤ :=
  ∑ a : Fin d, (36*(d : ℤ)*(a.val+1) - 24*(M : ℤ)*((a.val : ℤ)+1)^2)
def ZnX (n d M : ℕ) : ℤ :=
  (∑ a : Fin n, 24*(M : ℤ)*((a.val : ℤ)^2-d*a.val)) +
    ∑ a : Fin (n-1), (24*(M : ℤ)*((a.val : ℤ)+1)^2 - 6*M*(d : ℤ)^2)
def ZnY {n : ℕ} (k : Fin (n+1) → ℕ) (d : ℕ) : ℤ :=
  ∑ i : Fin n, 12*(d : ℤ)*(2*Zlj k i-1)*i.val
def ZnZ (d : ℕ) : ℤ := (scale d : ℤ) * ∑ i : Fin d, -(i.val : ℤ)*i.val
theorem Zoa {n : ℕ} (k : Fin (n+1) → ℕ) (d : ℕ) :
    (scale d : ℤ)*Znj k d + ZnY k d =
      24*(d : ℤ)*(((Zaa k : ℤ)+1)*d.choose 2 + (Zaa k : ℤ)*d) +
        12*(d : ℤ)*(2*(∑ i : Fin n, ((n : ℤ)-i.val)*i.val) - ∑ i : Fin n, (i.val : ℤ)) := by
  simp only [ZnY, Znj, scale, Nat.cast_mul, cast_ofNat, mul_assoc, sub_mul, one_mul,
    ← mul_sum, sum_sub_distrib, ZnV]
  ring
set_option maxHeartbeats 800000 in
theorem Zob {n d : ℕ} (k : Fin (n+1) → ℕ) (hn : 2 ≤ n) (hd : d+2 = 2*n) :
    let M := Zaa k+n
    (scale d : ℤ)*Znj k d + ZnY k d + ZnW d M +
      ZnX n d M + ZnO n d = ZnZ d := by
  let M := Zaa k+n
  have h₁ := dQuad n (fun x => ((n : ℤ)-x)*x) (-1) n 0 (by intro; ring)
  have h₂ := dQuad n (fun x => x) 0 1 0 (by intro; ring)
  have h₃ := dQuad d (fun x => 36*d*(x+1)-24*M*(x+1)^2) (-24*M) (36*d-48*M) (36*d-24*M)
    (by intro; ring)
  have h₄ := dQuad n (fun x => 24*M*(x^2-d*x)) (24*M) (-24*M*d) 0 (by intro; ring)
  have h₅ := dQuad (n-1) (fun x => 24*M*(x+1)^2-6*M*(d : ℤ)^2)
    (24*M) (48*M) (24*M-6*M*(d : ℤ)^2) (by intro; ring)
  have h₆ := dQuad (n-1) (fun x => -(n : ℤ)*(12*d*(2*x+1))) 0 (-24*n*d) (-12*n*d) (by intro; ring)
  have h₇ := dQuad (n-1) (fun x => -x*x) (-1) 0 0 (by intro; ring)
  have h₈ := dQuad d (fun x => -x*x) (-1) 0 0 (by intro; ring)
  have h₉ := ZdO (n-1)
  have h₀ := ZdO d
  dsimp only
  rw [Zoa]
  have e : (d : ℤ) = 2*(n : ℤ)-2 := by omega
  let D := 2*(n : ℤ)-2
  simp only [M, ZnW, ZnX, ZnO, dY, ZnZ, scale, Nat.cast_mul, cast_ofNat,
    cast_sub (show 1 ≤ n by omega), Nat.cast_add, cast_one, e] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₀ ⊢
  apply mul_left_cancel₀ (show (6 : ℤ) ≠ 0 by decide)
  linear_combination 12*D*(2*h₁-h₂) + h₃ + h₄ + h₅ + h₆ + 24*D*(h₇-h₈) -
    36*D*h₉ + 72*D*((Zaa k : ℤ)+1)*h₀
theorem Zoc {n d : ℕ} (k : Fin (n+1) → ℕ) (hn : 2 ≤ n) (hd : d+2 = 2*n) :
    let M := Zaa k+n
    let s := scale d
    qInt s (Znj k d) * ZeR d s 2 *
      (∏ a : Fin d, Zmz d M (a.val+1)) * (∏ i : Fin n, ZnD k d i) *
      ((∏ i : Fin n, Zny d M i.val) * ∏ i : Fin (n-1), ZnH d M i.val) *
      dSmall n d * Zlo .typeD s n = 1 := by
  intro M s
  have hs : 0 < s := by unfold s scale; omega
  have hg : (∏ a : Fin d, Zmz d M (a.val+1)) = qInt 1 (ZnW d M) / dDen s d := by
    unfold Zmz
    rw [Finset.prod_div_distrib, Zdi]
    simp only [ZnW, dDen, Nat.cast_add, cast_one, s]
  have hp : dPack s 1 d = dPack s 0 (n-1) * Zlo .typeD s n * ZeP d s 2 := by
    rw [show d = 2*(n-1) by omega]
    exact ZnU hs (n-1)
  have hz : dDen s d ≠ 0 := prod_ne_zero_iff.mpr fun i _ =>
    mul_ne_zero (Zaz hs (by omega)) (Zaz hs (by omega))
  let V := ZeJ (fun i : Fin d => point s 2 i.val)
  have hv : V ≠ 0 := ZeT hs (by decide)
  rw [hg, ZnP]
  unfold ZnD Zny ZnH
  rw [Zdi, Zdi, Zdi, ← Zau]
  change qInt s _ * (ZeP d s 2 / V) * _ * qInt 1 (ZnY k d) *
    qInt 1 (ZnX n d M) * _ * _ = _
  calc
    _ = (qInt s (Znj k d) * qInt 1 (ZnY k d) * qInt 1 (ZnW d M) *
          qInt 1 (ZnX n d M) * qInt 1 (ZnO n d)) *
          (dPack s 0 (n-1) * Zlo .typeD s n * ZeP d s 2) /
          (dDen s d * V) := by unfold s; ring
    _ = 1 := by
      apply (div_eq_one_iff_eq (mul_ne_zero hz hv)).mpr
      unfold V
      rw [← hp, ZnN, ZmD s, ZmD s, ← Zau, ← Zau, ← Zau, ← Zau]
      exact congrArg (fun x => qInt 1 x * dPack s 1 d) (Zob k hn hd)
theorem bilateral_reduction_D {n : ℕ} (hn : 2 ≤ n) (k : Fin (n+1) → ℕ) (hd : 0 < rowGap .typeD n) :
    let s := scale (rowGap .typeD n)
    ZaN s (Zaq .typeD k) * (ZlA .typeD * Zlo .typeD s n) =
      Zlz (s := s) .typeD (by simpa [ZkY] using hn) (by unfold s scale; omega) k := by
  let d := rowGap .typeD n
  let s := scale d
  let M := Zaa k+n
  let A := Zlz (s := s) .typeD (by simpa [ZkY] using hn) (by unfold s scale d; omega) k
  have he := Zoc k hn (ZjS hn)
  have ht := ZnE k hn hd
  change _ * (ZlA .typeD * Zlo .typeD s n) = A
  rw [Zno k hn hd, Zns k hn hd, ZnL hn (ZjS hn),
    show ZlA .typeD = 4 by simp [ZlA]]
  calc
    _ = (qInt s (Znj k d) * ZeR d s 2 *
        (∏ a : Fin d, Zmz d M (a.val+1))) *
        (4 * (dTop k hn hd).det) * (∏ i : Fin (n-1), ZnH d M i.val) *
        dSmall n d * Zlo .typeD s n := by unfold s M d; ring
    _ = A := by
      rw [ht]
      dsimp only [A, s, M, d] at *
      linear_combination (Zlz (s := scale (rowGap .typeD n)) .typeD
        (by simpa [ZkY] using hn) (by unfold scale; omega) k) * he
theorem array_product_D_of_affine {n : ℕ} (hn : 2 ≤ n) (k : Fin (n+1) → ℕ) (hd : 0 < rowGap .typeD n)
    (h : let s := scale (rowGap .typeD n)
      Zlz (s := s) .typeD (by simpa [ZkY] using hn) (by unfold s scale; omega) k =
        ZlA .typeD * Zln .typeD s k) :
    let s := scale (rowGap .typeD n)
    ZaN s (Zaq .typeD k) * Zlo .typeD s n = Zln .typeD s k := by
  have hc : ZlA .typeD ≠ 0 := by
    have h : (HahnSeries.C (4 : ℚ) : Zas) ≠ 0 := by
      intro he
      have hx := congrArg (fun f : Zas => f.coeff 0) he
      change (HahnSeries.single (0 : ℤ) (4 : ℚ)).coeff 0 = (0 : Zas).coeff 0 at hx
      rw [HahnSeries.coeff_single_same, HahnSeries.coeff_zero] at hx
      norm_num at hx
    simpa [ZlA] using h
  dsimp only
  apply mul_left_cancel₀ hc
  rw [mul_left_comm]
  exact (bilateral_reduction_D hn k hd).trans h
abbrev DR (n : ℕ) := (Fin n × Fin n) × ℤ
def dRoots (n : ℕ) : Finset (DR n) :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)) ×ˢ {-1, 1}
def dv {n : ℕ} (a : DR n) : Ex n :=
  Pi.single a.1.1 1 + Pi.single a.1.2 a.2
theorem dmem {n : ℕ} (i j : Fin n) (s : ℤ) :
    ((i,j),s) ∈ dRoots n ↔ i < j ∧ (s = -1 ∨ s = 1) := by simp [dRoots]
theorem dprod {n : ℕ} {M : Type} [CommMonoid M] (f : DR n → M) :
    ∏ a ∈ dRoots n, f a = Zlm (fun i j => f ((i,j),-1) * f ((i,j),1)) := by
  rw [dRoots, Finset.prod_product, Finset.prod_filter, Fintype.prod_prod_type]
  simp [Zlm, Finset.prod_filter]
theorem dv_sep {n : ℕ} (a : DR n) (ha : a ∈ dRoots n)
    (b : DR n) (hb : b ∈ dRoots n) (hne : a ≠ b) :
    ZlF a.1.1 (dv a) (dv b) ≠ 0 := by
  obtain ⟨⟨i,j⟩,s⟩ := a
  obtain ⟨⟨k,l⟩,t⟩ := b
  rw [dmem] at ha hb
  intro h
  have he := sub_eq_zero.mp (show dv ((k,l),t) - dv ((k,l),t) i • dv ((i,j),s) = 0 from h)
  have hk := congrFun he k
  have hj := congrFun he j
  simp only [dv, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, Pi.single_apply] at hk hj
  by_cases e : i = k
  · subst k
    by_cases e : j = l
    · subst l
      simp [ha.1.ne,ha.1.ne'] at hj
      exact hne (by rw [hj])
    · simp [ha.1.ne',hb.1.ne,e] at hj
      omega
  · by_cases ek : k = j
    · subst k
      simp [ha.1.ne,ha.1.ne',hb.1.ne,(ha.1.trans hb.1).ne] at hk
    · simp [e,Ne.symm e,ek,hb.1.ne] at hk
def dBase (n : ℕ) := ∏ a ∈ dRoots n, (1 - ZlC (dv a))
theorem Zod (n : ℕ) : dBase n ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  rintro ⟨⟨i,j⟩,s⟩ ha h
  rw [dmem] at ha
  have he := congrFun (ZlK n (sub_eq_zero.mp h).symm) i
  simp [dv, ha.1.ne] at he
def Zoe {n : ℕ} (i j : Fin n) : PS n :=
  let d := rowGap .typeD n
  mk fun N => ∑ᶠ r : ℤ, if Zlp d j r = N then
    xPower i (Zlu d j r) + xPower i (-Zlu d j r) else 0
theorem Zof (n : ℕ) :
    ZlO (n := n) .typeD =
      (∏ i : Fin n, PowerSeries.C (xPower i ((n : ℤ) - i.val - 1))) *
      (Matrix.of (@Zoe n)).det := by
  simp only [ZlO, Zlw, show Family.typeD ≠ .typeA by decide, false_and, if_false, map_one, one_mul]
  rfl
theorem Zog {n : ℕ} (i j : Fin n) (hd : 0 < rowGap .typeD n) (a : ℕ) :
    let d := rowGap .typeD n
    PowerSeries.coeff a (Zoe i j) =
      ∑ r ∈ (Zlt hd j a).toFinset,
        (xPower i (Zlu d j r) + xPower i (-Zlu d j r)) := by
  dsimp [Zoe]
  rw [coeff_mk, finsum_eq_sum_of_support_subset _ (s := (Zlt hd j a).toFinset)]
  · apply sum_congr rfl
    exact fun r hr => if_pos (((Zlt hd j a).mem_toFinset).mp hr)
  · intro r hr
    apply ((Zlt hd j a).mem_toFinset).mpr
    exact of_not_not fun h => hr (if_neg h)
theorem Zoh {n : ℕ} {i j : Fin n} (h : i < j) (s e : ℤ) :
    let P := ZlG i (dv ((i,j),s))
    P (xPower i e) = P (xPower j (-(e*s))) := by
  dsimp only [xPower, ZlC]
  rw [ZlH, ZlH]
  congr 1
  change (Pi.single i e : Ex n) - _ = (Pi.single j (-(e*s)) : Ex n) - _
  funext k
  by_cases hi : k = i
  · subst k; simp [dv, h.ne]
  by_cases hj : k = j
  · subst k; simp [dv, h.ne, h.ne']
  simp [dv, h.ne, hi, hj]
theorem Zoi {n : ℕ} (hn : 2 ≤ n) :
    PowerSeries.C (dBase n) ∣ ZlO (n := n) .typeD := by
  have hd : 0 < rowGap .typeD n := by simp [rowGap]; omega
  apply ZlN
  intro a
  refine ZlM _ (fun x : DR n => x.1.1) dv _ ?_ dv_sep
  rintro ⟨⟨i,j⟩,s⟩ ha
  rw [dmem] at ha
  let P := (ZlG i (dv ((i,j),s))).toRingHom
  change P (PowerSeries.coeff a _) = 0
  rw [← coeff_map, Zof, map_mul, RingHom.map_det,
    Matrix.det_zero_of_row_eq ha.1.ne, mul_zero, map_zero]
  funext k
  apply PowerSeries.ext
  intro b
  change PowerSeries.coeff b (map P (Zoe i k)) =
    PowerSeries.coeff b (map P (Zoe j k))
  rw [coeff_map, coeff_map, Zog _ _ hd, Zog _ _ hd,
    map_sum, map_sum]
  apply sum_congr rfl
  intro r _
  dsimp only [P, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [map_add, map_add, Zoh ha.1, Zoh ha.1]
  rcases ha.2 with rfl|rfl <;> simp [add_comm]
def dSn {n : ℕ} (u : ℤ) (v : Ex n) : LS n :=
  HahnSeries.single u (ZlC v)
theorem Zoj {n : ℕ} (u t : ℤ) (v w : Ex n) :
    dSn u v * dSn t w = dSn (u+t) (v+w) := by
  rw [dSn, dSn, dSn, HahnSeries.single_mul_single, ZlE]
theorem dSn_ne {n : ℕ} (u : ℤ) (v : Ex n) : dSn u v ≠ 0 := by
  have h : dSn u v * dSn (-u) (-v) = 1 := by
    rw [Zoj, add_neg_cancel, add_neg_cancel]; rfl
  exact left_ne_zero_of_mul_eq_one h
theorem dOne {n : ℕ} (w : Ex n →+ ℤ) : ZlV 2 w 1 0 := by
  intro a
  by_cases h : a = 0
  · subst a; simp [ZlT,tmono]
  · simp [ZlT,coeff_one,h]
theorem Zok {n : ℕ} {w : Ex n →+ ℤ} {f g : PS n} {B C : ℤ}
    (hf : ZlV 2 w f B) (hg : ZlV 2 w g C) (h : f = g) :
    ZlX hf = ZlX hg := by subst g; rfl
theorem Zol {n : ℕ} (w : Ex n →+ ℤ) :
    ZlX (dOne w) = 1 := by
  have h := dOne w
  rw [← map_one (PowerSeries.C (R := ZlB n)), ← monomial_zero_eq_C_apply] at h
  rw [Zok _ h (by simp [monomial_zero_eq_C_apply]), Zmm]
  simp [tmono]
theorem Zom {n : ℕ} {w : Ex n →+ ℤ} {ι : Type} {s : Finset ι}
    {f : ι → PS n} (h : ∀ a ∈ s, ZlV 2 w (f a) 0) :
    ZlV 2 w (∏ a ∈ s, f a) 0 := by
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact dOne w
  | insert a s ha ih =>
    rw [prod_insert ha]
    simpa using Zmf (h a (mem_insert_self _ _))
      (ih fun b hb => h b (mem_insert_of_mem hb))
def dFac {n : ℕ} (v : Ex n) (j : ℕ) : PS n :=
  1 - PowerSeries.C (ZlC v) * PowerSeries.X ^ (j+1)
def dTail {n : ℕ} (v : Ex n) := ZaD (dFac v)
def dCut {n : ℕ} (v : Ex n) (N : ℕ) := ∏ j ∈ Finset.range N, dFac v j
theorem Zon {n : ℕ} (v : Ex n) (a N : ℕ) (h : a ≤ N) :
    PowerSeries.coeff a (dCut v N) = PowerSeries.coeff a (dTail v) := by
  have step (k : ℕ) (hk : a ≤ k) :
      PowerSeries.coeff a (dCut v (k+1)) = PowerSeries.coeff a (dCut v k) := by
    rw [dCut, Finset.prod_range_succ, dFac, mul_sub, mul_one, ← mul_assoc, map_sub,
      PowerSeries.coeff_mul_X_pow', if_neg (by omega), sub_zero]; rfl
  induction N, h using Nat.le_induction with
  | base => rw [dTail, ZaD, coeff_mk]; exact (step a le_rfl).symm
  | succ k hk ih => exact (step k hk).trans ih
theorem Zoo {n : ℕ} (v : Ex n) : PowerSeries.coeff 0 (dTail v) = 1 := by
  rw [← Zon v 0 0 le_rfl]; simp [dCut]
theorem dTheta {n : ℕ} (v : Ex n) :
    ZlP (ZlC v) (ZlC (-v)) =
      PowerSeries.C (1 - ZlC v) * (dTail v * dTail (-v)) := by
  rw [← mul_assoc, ZlP]
  congr 1
  apply PowerSeries.ext
  intro a
  rw [ZaD, coeff_mk, Finset.prod_range_succ', pow_zero, mul_one, mul_comm,
    ← map_one (PowerSeries.C (R := ZlB n)), ← map_sub, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_C_mul, ← Zon v a a le_rfl]
  rfl
theorem Zop {n : ℕ} {v : Ex n} {w : Ex n →+ ℤ} (h : -1 ≤ w v) (j : ℕ) :
    ZlV 2 w (dFac v j) 0 := by
  rw [dFac, sub_eq_add_neg, ← monomial_eq_C_mul_X_pow]
  suffices hb : ZlV 2 w (PowerSeries.monomial (j+1) (ZlC v)) 0 by
    simpa using Zmi (dOne w) (Zmj hb)
  intro a
  by_cases e : a = j+1
  · subst a
    simp only [ZlT, coeff_monomial_same, ZlC, ZlR, tmono,
      HahnSeries.single_mul_single]
    exact (coe_le_coe.mpr (by omega : (↑(j+1 : ℕ) : ℤ)-0 ≤ 2*↑(j+1 : ℕ)+w v)).trans
      orderTop_single_le
  simp [ZlT, PowerSeries.coeff_monomial, e]
theorem Zoq {n : ℕ} {v : Ex n} {w : Ex n →+ ℤ} (h : -1 ≤ w v) (N : ℕ) :
    ZlV 2 w (dCut v N) 0 := Zom fun j _ => Zop h j
theorem Zor {n : ℕ} {v : Ex n} {w : Ex n →+ ℤ} (h : -1 ≤ w v) :
    ZlV 2 w (dTail v) 0 := by
  intro a
  unfold ZlT
  rw [← Zon v a a le_rfl]
  exact Zoq h a a
theorem Zos {n : ℕ} {v : Ex n} {w : Ex n →+ ℤ} {B : ℤ} {j : ℕ}
    (h : ZlV 2 w (PowerSeries.C (ZlC v) * PowerSeries.X ^ j) B) :
    ZlX h = dSn (2*j+w v) v := by
  rw [← monomial_eq_C_mul_X_pow] at h
  rw [Zok _ h (monomial_eq_C_mul_X_pow _ _).symm, Zmm, tmono, ZlC, ZlR, HahnSeries.single_mul_single,
    one_mul]; rfl
theorem Zot {n : ℕ} {v : Ex n} {w : Ex n →+ ℤ} (h : -1 ≤ w v) (j : ℕ) :
    ZlX (Zop h j) = 1 - dSn (2*(j+1 : ℕ)+w v) v := by
  have hb := Zop h j
  have hm : ZlV 2 w (PowerSeries.C (ZlC v) * PowerSeries.X ^ (j+1)) 0 := by
    have := Zmi (dOne w) (Zmj hb)
    simpa [dFac] using this
  have he : ZlV 2 w (dFac v j + PowerSeries.C (ZlC v) * PowerSeries.X ^ (j+1)) 0 :=
    Zmi hb hm
  apply eq_sub_of_add_eq
  rw [← Zos hm, ← Zmk hb hm he]
  rw [Zok he (dOne w) (by simp [dFac]), Zol]
theorem Zou {n : ℕ} {v : Ex n} {w : Ex n →+ ℤ} (h : -1 ≤ w v) (N : ℕ) :
    ZlX (Zoq h N) = ∏ j ∈ Finset.range N, (1 - dSn (2*(j+1 : ℕ)+w v) v) := by
  induction N with
  | zero => rw [range_zero, prod_empty]; rw [Zok _ (dOne w) (by simp [dCut]), Zol]
  | succ N ih =>
    have he : dCut v (N+1) = dCut v N * dFac v N := Finset.prod_range_succ _ _
    have ha := Zoq h (N+1)
    rw [Finset.prod_range_succ, ← ih, ← Zot h]
    rw [he] at ha
    rw [Zok _ ha he, Zmg (Zoq h N) (Zop h N) ha]
theorem Zov {n : ℕ} {v : Ex n} {w : Ex n →+ ℤ} (h : -1 ≤ w v)
    (N : ℕ) (u : ℤ) (hu : u ≤ N) :
    (ZlX (Zor h)).coeff u = (ZlX (Zoq h N)).coeff u := by
  unfold ZlX
  rw [SummableFamily.coeff_hsum, SummableFamily.coeff_hsum]
  apply finsum_congr
  intro a
  change (ZlT 2 w (dTail v) a).coeff u = (ZlT 2 w (dCut v N) a).coeff u
  by_cases ha : a ≤ N
  · rw [ZlT, ZlT, Zon v a N ha]
  have hu' : (u : WithTop ℤ) < ↑((a : ℤ)-0) := coe_lt_coe.mpr (by omega)
  rw [coeff_eq_zero_of_lt_orderTop (hu'.trans_le (Zor h a)),
    coeff_eq_zero_of_lt_orderTop (hu'.trans_le (Zoq h N a))]
theorem Zow {n : ℕ} {v : Ex n} {w z : Ex n →+ ℤ}
    (h : -1 ≤ w v) (g : -1 ≤ z v) (e : w v = z v) :
    ZlX (Zor h) = ZlX (Zor g) := by
  ext u : 2
  rw [Zov h u.toNat u (by omega), Zov g u.toNat u (by omega),
    Zou h, Zou g, e]
theorem Zox {n : ℕ} {v : Ex n} {w z : Ex n →+ ℤ}
    (h : -1 ≤ w v) (g : -1 ≤ z v) (e : w v = -1) (e' : z v = 1) :
    ZlX (Zor h) = (1 - dSn 1 v) * ZlX (Zor g) := by
  ext u : 2
  let N := u.toNat
  have hc : ZlX (Zoq h (N+1)) = (1 - dSn 1 v) * ZlX (Zoq g N) := by
    rw [Zou h, Zou g, Finset.prod_range_succ', mul_comm]
    congr 1
    · rw [show 2*↑(0+1 : ℕ)+w v = 1 by omega]
    · apply Finset.prod_congr rfl
      intro j _
      rw [show 2*↑(j+1+1 : ℕ)+w v = 2*↑(j+1 : ℕ)+z v by omega]
  rw [Zov h (N+1) u (by unfold N; omega), hc]
  simp only [sub_mul, one_mul, HahnSeries.coeff_sub, dSn, coeff_single_mul]
  rw [Zov g N u (by unfold N; omega), Zov g N (u-1) (by unfold N; omega)]
def dS {n : ℕ} (i : Fin n) (f : PS n) (k : LS n) : Prop :=
  ∃ B C, ∃ l : ZlV 2 (Zmb i (-1)) f B,
    ∃ r : ZlV 2 (Zmb i 1) f C, ZlX r = k * ZlX l
theorem dS_mul {n : ℕ} {i : Fin n} {f g : PS n} {k t : LS n}
    (hf : dS i f k) (hg : dS i g t) : dS i (f*g) (k*t) := by
  obtain ⟨_,_,l,r,e⟩ := hf
  obtain ⟨_,_,a,b,u⟩ := hg
  refine ⟨_,_,Zmf l a, Zmf r b, ?_⟩
  rw [Zmg r b, Zmg l a, e, u]; ring
theorem Zoy {n : ℕ} {i : Fin n} {ι : Type} {s : Finset ι}
    {f : ι → PS n} {k : ι → LS n} (h : ∀ a ∈ s, dS i (f a) (k a)) :
    dS i (∏ a ∈ s, f a) (∏ a ∈ s, k a) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    exact ⟨_,_,dOne _, dOne _, by rw [Zol, Zol, one_mul]⟩
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact dS_mul (h a (mem_insert_self _ _)) (ih fun b hb => h b (mem_insert_of_mem hb))
theorem Zoz {n : ℕ} {w : Ex n →+ ℤ} (x : ZlB n) :
    ∃ B, ∃ h : ZlV 2 w (PowerSeries.C x) B, ZlX h = grade w x := by
  rw [← monomial_zero_eq_C_apply]
  obtain ⟨B,h⟩ := Zml 2 w 0 x
  exact ⟨_,h, by rw [Zmm]; simp [tmono]⟩
def dTh {n : ℕ} (v : Ex n) := ZlP (ZlC v) (ZlC (-v))
theorem ZoA {n : ℕ} {v : Ex n} {w : Ex n →+ ℤ}
    (h : -1 ≤ w v) (g : -1 ≤ w (-v)) :
    ∃ B, ∃ b : ZlV 2 w (dTh v) B, ZlX b =
      (1 - dSn (w v) v) * (ZlX (Zor h) * ZlX (Zor g)) := by
  rw [dTh, dTheta]
  obtain ⟨_,a,e⟩ := Zoz (w := w) (1-ZlC v)
  have b := Zor h
  have c := Zor g
  refine ⟨_, Zmf a (Zmf b c), ?_⟩
  rw [Zmg a (Zmf b c), Zmg b c, e, map_sub, map_one,
    ZlC, ZlR]; rfl
theorem ZoB {n : ℕ} {v : Ex n} {w z : Ex n →+ ℤ}
    (h : w v = -1) (g : z v = 1) :
    ∃ B C, ∃ l : ZlV 2 w (dTh v) B, ∃ r : ZlV 2 z (dTh v) C,
      ZlX r = -dSn 1 (-v) * ZlX l := by
  have h' : w (-v) = 1 := by rw [map_neg,h]; decide
  have g' : z (-v) = -1 := by rw [map_neg,g]
  obtain ⟨_,l,hl⟩ := ZoA (v := v) (w := w) (by omega) (by omega)
  obtain ⟨_,r,hr⟩ := ZoA (v := v) (w := z) (by omega) (by omega)
  refine ⟨_,_,l,r,?_⟩
  have hu : dSn 1 (-v) * dSn (-1) v = 1 := by rw [Zoj, neg_add_cancel]; rfl
  have he : -dSn 1 (-v) * (1 - dSn (-1) v) = 1 - dSn 1 (-v) := by
    linear_combination hu
  rw [hl,hr,show dSn (w v) v = dSn (-1) v by rw [h], show dSn (z v) v = dSn 1 v by rw [g],Zox (by omega) (by omega) h g, Zox (by omega) (by omega) g' h',
    ← mul_assoc (-dSn 1 (-v)), he]
  ring
theorem ZoC {n : ℕ} (i : Fin n) (v : Ex n) (h : -1 ≤ v i ∧ v i ≤ 1) :
    dS i (dTh v) (if v i = 1 then -dSn 1 (-v) else if v i = -1 then -dSn (-1) v else 1) := by
  let w := Zmb i (-1)
  let z := Zmb i 1
  have hw : w v = -v i := by simp [w,Zmb]
  have hz : z v = v i := by simp [z,Zmb]
  split_ifs with h1 h2
  · exact ZoB (w := w) (z := z) (by omega) (by omega)
  · obtain ⟨_,_,r,l,e⟩ := ZoB (w := z) (z := w) (v := v) (by omega) (by omega)
    refine ⟨_,_,l,r,?_⟩
    have hu : dSn (-1) v * dSn 1 (-v) = 1 := by rw [Zoj, add_neg_cancel]; rfl
    rw [e]
    linear_combination -ZlX r * hu
  · have hw' : w (-v) = 0 := by rw [map_neg]; omega
    have hz' : z (-v) = 0 := by rw [map_neg]; omega
    obtain ⟨_,l,hl⟩ := ZoA (v := v) (w := w) (by omega) (by omega)
    obtain ⟨_,r,hr⟩ := ZoA (v := v) (w := z) (by omega) (by omega)
    refine ⟨_,_,l,r,?_⟩
    rw [one_mul,hl,hr,Zow (w := w) (z := z) (v := v) (by omega) (by omega) (by omega),
      Zow (w := w) (z := z) (v := -v) (by omega) (by omega) (by omega),
      show dSn (w v) v = dSn (z v) v by congr 1; omega]
def dU (n : ℕ) := ∏ a ∈ dRoots n, (dTail (dv a) * dTail (-dv a))
theorem ZoD (n : ℕ) : PowerSeries.coeff 0 (dU n) = 1 := by
  have hz (v : Ex n) : PowerSeries.constantCoeff (dTail v) = 1 := by simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using Zoo v
  simp [dU,hz]
theorem ZoE {n : ℕ} (i : Fin n) (s : ℤ) (hs : s = -1 ∨ s = 1) :
    ZlV 2 (Zmb i s) (dU n) 0 := by
  apply Zom
  rintro ⟨⟨j,k⟩,t⟩ ha
  rw [dmem] at ha
  have h : -1 ≤ Zmb i s (dv ((j,k),t)) ∧ Zmb i s (dv ((j,k),t)) ≤ 1 := by
    simp only [Zmb, AddMonoidHom.coe_mk, ZeroHom.coe_mk, dv, Pi.add_apply, Pi.single_apply]
    rcases hs with rfl|rfl <;> split_ifs <;> omega
  simpa using Zmf (Zor h.1)
    (Zor (v := -dv ((j,k),t)) (w := Zmb i s) (by rw [map_neg]; omega))
theorem dWprod (n : ℕ) :
    ZlQ n .typeD = ∏ a ∈ dRoots n, dTh (dv a) := by
  rw [dprod]
  simp only [ZlQ, show Family.typeD ≠ .typeA by decide, if_false, one_mul, dTh, dv,
    neg_add, ← Pi.single_neg, neg_neg, ZlE, xPower]
theorem ZoF (n : ℕ) : ZlQ n .typeD = PowerSeries.C (dBase n) * dU n := by
  rw [dWprod, dBase, map_prod, dU, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ => dTheta (dv a)
theorem dPair {n : ℕ} (i a b : Fin n) (h : a < b) :
    dS i (dTh (dv ((a,b),-1)) * dTh (dv ((a,b),1)))
      ((if i = a then dSn 2 (Pi.single i (-2)) else 1) *
        (if i = b then dSn 0 (Pi.single i (-2)) else 1)) := by
  have h1 := ZoC i (dv ((a,b),-1)) (by simp [dv,Pi.single_apply]; split_ifs <;> omega)
  have h2 := ZoC i (dv ((a,b),1)) (by simp [dv,Pi.single_apply]; split_ifs <;> omega)
  have he := dS_mul h1 h2
  by_cases e : i = a
  · subst a
    simp only [dv, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h.ne, add_zero, if_true,
      if_neg h.ne, mul_one, show ∀ x y : LS n, -x * -y = x * y by intros; ring, Zoj] at he ⊢
    convert he using 2
    · decide
    funext k
    simp [Pi.single_apply]; split_ifs <;> omega
  by_cases f : i = b
  · subst b
    simp only [dv, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne e, zero_add, if_true,
      if_neg e, one_mul, show (-1 : ℤ) ≠ 1 by decide, if_false, show ∀ x y : LS n, -x * -y = x * y by intros; ring, Zoj] at he ⊢
    convert he using 2
    · decide
    funext k
    simp [Pi.single_apply]; split_ifs <;> omega
  simpa [dv, e, f] using he
theorem dPairs {n : ℕ} {M : Type} [CommMonoid M] (i : Fin n) (x y : M) :
    Zlm (fun a b => (if i = a then x else 1) * (if i = b then y else 1)) =
      x ^ (n-1-i.val) * y ^ i.val := by
  simp only [Zlm, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_filter,
    Finset.mem_univ, true_and]
  simp only [Finset.prod_const, ite_pow, one_pow, Finset.prod_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.prod_filter]
  have hi : Finset.univ.filter (· < i) = Iio i := by ext; simp
  have hj : Finset.univ.filter (i < ·) = Ioi i := by ext; simp
  simp [hi,hj,Fin.card_Iio,Fin.card_Ioi]
theorem ZoG {n : ℕ} (i : Fin n) (u e : ℤ) (m : ℕ) :
    dSn u (Pi.single i e) ^ m = dSn (m*u) (Pi.single i (m*e)) := by
  induction m with
  | zero => simp [dSn, ZlD]
  | succ m ih => rw [pow_succ, ih, Zoj, ← Pi.single_add]; push_cast; simp [add_mul]
def dRatio {n : ℕ} (i : Fin n) :=
  dSn (2*((n : ℤ)-i.val-1)) (Pi.single i (-(rowGap .typeD n : ℤ)))
theorem ZoH {n : ℕ} (i : Fin n) :
    dS i (ZlQ n .typeD) (dRatio i) := by
  have he : dRatio i = dSn 2 (Pi.single i (-2)) ^ (n-1-i.val) *
      dSn 0 (Pi.single i (-2)) ^ i.val := by
    rw [dRatio,ZoG,ZoG,Zoj,← Pi.single_add]
    congr 1
    · omega
    · congr 1; simp [rowGap]; omega
  rw [dWprod,dprod,he,← dPairs i]
  exact Zoy fun a _ => Zoy fun b hb => dPair i a b (Finset.mem_filter.mp hb).2
def dRay {n d : ℕ} (hd : 0 < d) (j : Fin n) (v : ℤ → Ex n) : PS n :=
  mk fun a => ∑ r ∈ (Zlt hd j a).toFinset, ZlC (v r)
theorem ZoI {n d : ℕ} (hd : 0 < d) (j : Fin n) (v : ℤ → Ex n)
    (m : ℤ) (w : Ex n →+ ℤ) (a : ℕ) (u : ℤ) :
    (ZlT m w (dRay hd j v) a).coeff u =
      ∑ r ∈ (Zlt hd j a).toFinset,
        (dSn (m * Zlp d j r + w (v r)) (v r)).coeff u := by
  simp only [ZlT, dRay, coeff_mk, map_sum, mul_sum, coeff_sum]
  apply sum_congr rfl
  intro r hr
  have he : Zlp d j r = a := (Zlt hd j a).mem_toFinset.mp hr
  rw [he,ZlC,ZlR,tmono,HahnSeries.single_mul_single,one_mul]; rfl
theorem ZoJ {n d : ℕ} {hd : 0 < d} {j : Fin n} {v : ℤ → Ex n}
    {m B : ℤ} {w : Ex n →+ ℤ} (hj : j.val ≤ d)
    (h : ∀ r, Zlp d j r - B ≤ m * Zlp d j r + w (v r)) :
    ∃ b : ZlV m w (dRay hd j v) B, ∀ u : ℤ, (ZlX b).coeff u =
      ∑ᶠ r : ℤ, (dSn (m * Zlp d j r + w (v r)) (v r)).coeff u := by
  have b : ZlV m w (dRay hd j v) B := by
    intro a
    rw [le_orderTop_iff_forall]
    intro u hu
    rw [ZoI]
    apply sum_eq_zero
    intro r hr
    have he : Zlp d j r = a := (Zlt hd j a).mem_toFinset.mp hr
    rw [← he] at hu
    exact coeff_single_of_ne (ne_of_lt ((coe_lt_coe.mp hu).trans_le (h r)))
  refine ⟨b, fun u => ?_⟩
  let S := Finset.range ((u+B).toNat+1)
  let F := fun r => (dSn (m * Zlp d j r + w (v r)) (v r)).coeff u
  have hs : {a | (ZlW b a).coeff u ≠ 0} ⊆ ↑S := by
    intro a ha
    have ht := coe_le_coe.mp ((b a).trans (orderTop_le_of_coeff_ne_zero ha))
    apply Finset.mem_range.mpr
    omega
  have hf (a : ℕ) : Function.HasFiniteSupport (fun r => if Zlp d j r = a then F r else 0) := by
    apply (Zlt hd j a).subset
    exact fun r hr => of_not_not fun e => hr (if_neg e)
  unfold ZlX
  rw [SummableFamily.coeff_hsum_eq_sum_of_subset hs]
  trans ∑ a ∈ S, ∑ᶠ r : ℤ, if Zlp d j r = a then F r else 0
  · apply sum_congr rfl
    intro a _
    change (ZlT m w (dRay hd j v) a).coeff u = _
    rw [ZoI, finsum_eq_sum_of_support_subset _ (s := (Zlt hd j a).toFinset)]
    · exact sum_congr rfl fun r hr => (if_pos ((Zlt hd j a).mem_toFinset.mp hr)).symm
    exact fun r hr => (Zlt hd j a).mem_toFinset.mpr (of_not_not fun e => hr (if_neg e))
  rw [sum_finsum_comm _ _ (fun a _ => hf a)]
  apply finsum_congr
  intro r
  have hn := Zlr j hj r
  have he (a : ℕ) : Zlp d j r = a ↔ (Zlp d j r).toNat = a := by omega
  simp only [he, Finset.sum_ite_eq, S, Finset.mem_range]
  split
  · rfl
  · exact (coeff_single_of_ne (show u ≠ m * Zlp d j r + w (v r) by
      have := h r; omega)).symm
theorem ZoK {n d : ℕ} {hd : 0 < d} {j : Fin n} {v : ℤ → Ex n}
    (i : Fin n) (hj : j.val ≤ d) (B : ℤ) (hv : ∀ r, |v r i| ≤ Zlp d j r + B)
    (e : ℤ ≃ ℤ) (p : Ex n)
    (hp : ∀ r, v r = p + v (e r))
    (ht : ∀ r, 2 * Zlp d j r + v r i = 2 * Zlp d j (e r) - v (e r) i) :
    dS i (dRay hd j v) (dSn 0 p) := by
  have hb (r : ℤ) := abs_le.mp (hv r)
  obtain ⟨l,hl⟩ := ZoJ (hd := hd) (v := v) (B := B) (m := 2) (w := Zmb i (-1)) hj
    (fun r => by simp [Zmb]; have := hb r; omega)
  obtain ⟨a,ha⟩ := ZoJ (hd := hd) (v := v) (B := B) (m := 2) (w := Zmb i 1) hj
    (fun r => by simp [Zmb]; have := hb r; omega)
  refine ⟨_,_,l,a,?_⟩
  ext u : 2
  rw [ha, dSn, coeff_single_mul, sub_zero, hl, mul_finsum]
  apply finsum_eq_of_bijective e e.bijective
  intro r
  simp only [Zmb, AddMonoidHom.coe_mk, ZeroHom.coe_mk, one_mul, neg_one_mul, ← sub_eq_add_neg, ht]
  rw [dSn,dSn,HahnSeries.coeff_single,HahnSeries.coeff_single]
  split_ifs
  · rw [← ZlE, ← hp]
  · rw [mul_zero]
theorem ZoL {n d : ℕ} (hd : 0 < d) (i a j : Fin n) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    ∃ B, ∀ r, |(Pi.single a (s*Zlu d j r) : Ex n) i| ≤ Zlp d j r + B := by
  refine ⟨((d : ℤ)+j.val+1)^2+1+|((j.val : ℤ)+1-n)|, fun r => ?_⟩
  have he : |Zlu d j r| ≤ (d : ℤ) * |r| + |(j.val : ℤ) + 1 - n| := by
    rw [show Zlu d j r = (d : ℤ) * r + ((j.val : ℤ) + 1 - n) by unfold Zlu; ring]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg (natCast_nonneg d)])
  have h : |(Pi.single a (s*Zlu d j r) : Ex n) i| ≤ |Zlu d j r| := by
    by_cases e : i = a <;> rcases hs with rfl|rfl <;> simp [e]
  linarith only [h, he, Zls hd j r d, abs_nonneg r, sq_nonneg ((d : ℤ)+j.val+1)]
theorem ZoM {n d : ℕ} (hd : (d : ℤ) = 2*n-2) (j : Fin n) (s r : ℤ)
    (hs : s = 1 ∨ s = -1) :
    2 * Zlp d j r + s * Zlu d j r =
      2 * Zlp d j (r+s) - s * Zlu d j (r+s) := by
  have h := Int.mul_ediv_cancel' (Int.even_mul_pred_self r).two_dvd
  have g := Int.mul_ediv_cancel' (Int.even_mul_pred_self (r+s)).two_dvd
  unfold Zlp Zlu
  rw [hd]
  rcases hs with rfl|rfl <;> linear_combination (2*(n : ℤ)-2) * h - (2*(n : ℤ)-2) * g
theorem dRayS {n d : ℕ} (hd : 0 < d) (hd' : (d : ℤ) = 2*n-2)
    (i a j : Fin n) (s : ℤ) (hs : s = 1 ∨ s = -1) :
    dS i (dRay hd j (fun r => Pi.single a (s * Zlu d j r)))
      (if i = a then dSn 0 (Pi.single i (-(d : ℤ))) else 1) := by
  obtain ⟨B,hB⟩ := ZoL hd i a j s hs
  have hj : j.val ≤ d := by omega
  split_ifs with e
  · subst a
    apply ZoK i hj B hB (Equiv.addRight s)
    · intro r
      simp only [Equiv.coe_addRight, ← Pi.single_add]
      congr 1
      unfold Zlu
      rcases hs with rfl|rfl <;> ring
    · intro r
      simp only [Pi.single_eq_same, Equiv.coe_addRight]
      exact ZoM hd' j s r hs
  · exact ZoK i hj B hB (refl _) 0 (by simp) (by simp [e])
theorem dS_add {n : ℕ} {i : Fin n} {f g : PS n} {k : LS n}
    (hf : dS i f k) (hg : dS i g k) : dS i (f+g) k := by
  obtain ⟨_,_,l,r,e⟩ := hf
  obtain ⟨_,_,a,b,u⟩ := hg
  refine ⟨_,_,Zmi l a, Zmi r b, ?_⟩
  rw [Zmk r b, Zmk l a, e, u, mul_add]
theorem dS_sum {n : ℕ} {i : Fin n} {ι : Type} {s : Finset ι}
    {f : ι → PS n} {k : LS n} (h : ∀ a ∈ s, dS i (f a) k) :
    dS i (∑ a ∈ s, f a) k := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, ← map_zero (PowerSeries.C (R := ZlB n))]
    obtain ⟨_,l,e⟩ := Zoz (w := Zmb i (-1)) 0
    obtain ⟨_,r,u⟩ := Zoz (w := Zmb i 1) 0
    exact ⟨_,_,l,r, by rw [e,u,map_zero,map_zero,mul_zero]⟩
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact dS_add (h a (mem_insert_self _ _)) (ih fun b hb => h b (mem_insert_of_mem hb))
theorem dS_det {n : ℕ} {i : Fin n} {A : Matrix (Fin n) (Fin n) (PS n)} {k : Fin n → LS n}
    (h : ∀ a j, dS i (A a j) (k a)) : dS i A.det (∏ a, k a) := by
  rw [Matrix.det_apply']
  apply dS_sum
  intro σ _
  have hc (z : ℤ) : dS i (z : PS n) 1 := by
    rw [← map_intCast (PowerSeries.C (R := ZlB n))]
    obtain ⟨_,l,e⟩ := Zoz (w := Zmb i (-1)) z
    obtain ⟨_,r,u⟩ := Zoz (w := Zmb i 1) z
    exact ⟨_,_,l,r,by rw [e,u,map_intCast,map_intCast,one_mul]⟩
  have hp := Zoy (s := Finset.univ) (fun j _ => h (σ j) j)
  rw [prod_comp σ k] at hp
  simpa only [one_mul] using dS_mul (hc (Equiv.Perm.sign σ)) hp
theorem ZoN {n : ℕ} (hn : 2 ≤ n) (i a j : Fin n) :
    dS i (Zoe a j) (if i = a then dSn 0 (Pi.single i (-(rowGap .typeD n : ℤ))) else 1) := by
  let d := rowGap .typeD n
  have hd : 0 < d := by simp [d,rowGap]; omega
  have hd' : (d : ℤ) = 2*n-2 := by simp [d,rowGap]; omega
  let F (s : ℤ) := dRay hd j (fun r => Pi.single a (s * Zlu d j r))
  have he : Zoe a j = F 1 + F (-1) := by
    apply PowerSeries.ext
    intro b
    rw [Zog _ _ hd,map_add]
    simp only [F,dRay,coeff_mk, sum_add_distrib, xPower, one_mul,neg_one_mul]
    rfl
  rw [he]
  exact dS_add (dRayS hd hd' i a j 1 (Or.inl rfl)) (dRayS hd hd' i a j (-1) (Or.inr rfl))
theorem ZoO {n : ℕ} (i a : Fin n) (e : ℤ) :
    dS i (PowerSeries.C (xPower a e)) (if i = a then dSn (2*e) 0 else 1) := by
  obtain ⟨_,l,hl⟩ := Zoz (w := Zmb i (-1)) (xPower a e)
  obtain ⟨_,r,hr⟩ := Zoz (w := Zmb i 1) (xPower a e)
  refine ⟨_,_,l,r,?_⟩
  rw [hl,hr,xPower,ZlC,ZlR,ZlR]
  change dSn (Zmb i 1 (Pi.single a e)) (Pi.single a e) =
    _ * dSn (Zmb i (-1) (Pi.single a e)) (Pi.single a e)
  by_cases h : i = a
  · subst a
    simp [Zoj, Zmb, show 2*e+-e = e by ring]
  · simp [Zmb,h]
theorem ZoP {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    dS i (ZlO .typeD) (dRatio i) := by
  have hf := dS_det (A := Matrix.of (@Zoe n))
    (k := fun a => if i = a then dSn 0 (Pi.single i (-(rowGap .typeD n : ℤ))) else 1)
    (fun a j => ZoN hn i a j)
  have hg := Zoy (s := Finset.univ) (fun a _ => ZoO i a ((n : ℤ)-a.val-1))
  rw [Zof]
  simpa only [Finset.prod_ite_eq, Finset.mem_univ, if_true, Zoj, zero_add, add_zero, dRatio]
    using dS_mul hg hf
theorem affine_factorization_D {n : ℕ} (hn : 2 ≤ n) :
    ∃ scalar : PowerSeries ℚ, ZlO (n := n) .typeD =
      map (algebraMap ℚ (ZlB n)) scalar * ZlQ n .typeD := by
  have hw : ZlQ n .typeD ≠ 0 := by
    intro he
    have h := congrArg (PowerSeries.coeff 0) he
    rw [ZoF, PowerSeries.coeff_C_mul,ZoD,mul_one,map_zero] at h
    exact Zod n h
  refine Zmq (Zod n) (Zoi hn) (ZoF n) (ZoD n) hw
    (fun i => ⟨ZoE i _ (Or.inl rfl),ZoE i _ (Or.inr rfl)⟩) ?_
  intro i
  obtain ⟨_,_,l,r,e⟩ := ZoP hn i
  obtain ⟨_,_,a,b,h⟩ := ZoH i
  exact ⟨_,_,_,_,l,r,a,b,dRatio i,dSn_ne _ _,e,h⟩
section DZero
open Finset
open PowerSeries (coeff X)
def ZoQ (d : ℕ) := Ideal.Quotient.mk (Ideal.span {(X : PowerSeries ℚ) ^ (d + 1)})
theorem ZoR {d : ℕ} {f g : PowerSeries ℚ} :
    ZoQ d f = ZoQ d g ↔ ∀ i ≤ d, coeff i f = coeff i g := by
  simp only [ZoQ, Ideal.Quotient.eq, Ideal.mem_span_singleton,
    PowerSeries.X_pow_dvd_iff, Nat.lt_succ_iff, map_sub, sub_eq_zero]
theorem ZoS {s m b : ℕ} (hs : 0 < s) (hm : 0 < m) (hb : 0 < b) :
    (∏ a ∈ range m, ZaG s (b*a+1) (b*m)) = ZaG s 1 b := by
  have hf (N : ℕ) : (∏ a ∈ range m, ZaE s (b*a+1) (b*m) N) =
      ZaE s 1 b (m*N) := by
    induction N with
    | zero => simp [ZaE]
    | succ N ih =>
      unfold ZaE at *
      simp only [prod_range_succ _ N, prod_mul_distrib, ih, mul_succ m N,
        prod_range_add _ (m*N) m]
      congr 1
      apply prod_congr rfl
      intro a _
      rw [show b*a+1+b*m*N = 1+b*(m*N+a) by ring]
  unfold ZaG
  rw [← map_prod]
  congr 1
  apply PowerSeries.ext
  intro l
  suffices h : ZoQ l (∏ a ∈ range m, ZaF s (b*a+1) (b*m)) =
      ZoQ l (ZaF s 1 b) from ZoR.mp h l le_rfl
  have he (a : ℕ) : ZoQ l (ZaF s (b*a+1) (b*m)) =
      ZoQ l (ZaE s (b*a+1) (b*m) (l+1)) :=
    ZoR.mpr fun _ hi => (ZaI hs (Nat.mul_pos hb hm) (Nat.succ_le_succ hi)).symm
  simp only [map_prod, he]
  rw [← map_prod, hf]
  exact ZoR.mpr fun _ hi => ZaI hs hb
    ((Nat.succ_le_succ hi).trans (Nat.le_mul_of_pos_left _ hm))
theorem ZoT {n : ℕ} (f : ℕ → Zas) (i : Fin n) :
    (∏ j ∈ univ.filter (i < ·),
      f (n-i.val-(n-j.val)) * f (n-i.val+(n-j.val)-1)) =
    ∏ a ∈ range (2*(n-i.val-1)), f (a+1) := by
  let h := n-i.val-1
  rw [prod_mul_distrib,two_mul,prod_range_add]
  congr 1
  · refine prod_bij (fun j _ => j.val-i.val-1) ?_ ?_ ?_ ?_
    · simp only [mem_filter, mem_univ, true_and, mem_range, lt_def]; omega
    · simp only [mem_filter, mem_univ, true_and, lt_def]; intros; apply Fin.ext; omega
    · intro a ha
      simp at ha
      exact ⟨⟨i.val+1+a, by omega⟩, by simp only [mem_filter, mem_univ, true_and, lt_def]; omega, by simp; omega⟩
    · simp only [mem_filter, mem_univ, true_and, lt_def]; intros; congr 1; omega
  · refine prod_bij (fun j _ => n-j.val-1) ?_ ?_ ?_ ?_
    · simp only [mem_filter, mem_univ, true_and, mem_range, lt_def]; omega
    · simp only [mem_filter, mem_univ, true_and, lt_def]; intros; apply Fin.ext; omega
    · intro a ha
      simp at ha
      exact ⟨⟨n-a-1, by omega⟩, by simp only [mem_filter, mem_univ, true_and, lt_def]; omega, by simp; omega⟩
    · simp only [mem_filter, mem_univ, true_and, lt_def]; intros; congr 1; omega
theorem ZoU {n : ℕ} (P : ℕ → Zas) (i : Fin n) :
    P (2*n) * ((∏ a ∈ range (2*(n-i.val-1)), P (a+1)) *
      ∏ a ∈ range (2*(n-i.rev.val-1)), P (2*n-(a+1))) * P (2*i.rev.val+1) =
      ∏ a ∈ range (2*n), P (a+1) := by
  let h := 2*(n-i.val-1)
  have e : 2*(n-i.rev.val-1) = 2*i.val := by simp only [val_rev]; omega
  rw [e, ← prod_range_reflect (fun a => P (2*n-(a+1))) (2*i.val)]
  have r : (∏ a ∈ range (2*i.val), P (2*n-(2*i.val-1-a+1))) =
      ∏ a ∈ range (2*i.val), P (h+1+a+1) := by
    apply prod_congr rfl
    intro a ha
    simp only [mem_range] at ha
    congr 1; unfold h; omega
  have t := prod_range_add (fun a => P (a+1)) (h+1) (2*i.val)
  rw [prod_range_succ _ h] at t
  have t' := prod_range_succ (fun a => P (a+1)) (h+1+2*i.val)
  rw [t, show h+1+2*i.val+1 = 2*n by unfold h; omega] at t'
  rw [r, t', show 2*i.rev.val = h by simp only [val_rev]; unfold h; omega]
  unfold h
  ring
theorem level_zero_factors_D {n s : ℕ} (hn : 2 ≤ n) (hs : 0 < s) :
    Zln .typeD s (fun _ : Fin (n+1) => 0) = Zlo .typeD s n := by
  let P := fun a => ZaG s a (2*n)
  have hp : (∏ a ∈ range (2*n), P (a+1)) = ZaG s 1 1 := by
    simpa [P] using ZoS hs (show 0 < 2*n by omega) (show 0 < 1 by decide)
  have ho : (∏ i : Fin n, P (2*i.rev.val+1)) = ZaG s 1 2 := by
    simp only [← Fin.revPerm_apply]
    rw [prod_comp Fin.revPerm (fun i : Fin n => P (2*i.val+1)),
      Fin.prod_univ_eq_prod_range (fun a => P (2*a+1))]
    exact ZoS hs (by omega) (by decide)
  have hx := prod_congr (show (univ : Finset (Fin n)) = univ from rfl) (fun i _ => ZoU P i)
  simp only [prod_mul_distrib, prod_const,card_univ,Fintype.card_fin,ho,hp] at hx
  apply mul_right_cancel₀ (ZaL (s := s) (step := 2) (a := 1) hs (by decide))
  simp only [Zln, Zlo, Zlm, if_true,
    show Family.typeD ≠ .typeA by decide, if_false, Zlj,
    ite_self, sum_const_zero, zero_add, Zlk, Zaa, mul_zero, add_zero, mul_one]
  simp_rw [ZoT (fun a => ZaM s a (2*n))]
  simp only [ZaM,prod_mul_distrib]
  rw [← prod_comp Fin.revPerm (fun i : Fin n => ∏ a ∈ range (2*(n-i.val-1)), ZaG s (2*n-(a+1)) (2*n))]
  refine hx.trans ?_
  rw [← Nat.sub_add_cancel (show 1 ≤ n by omega), pow_succ]
  have h := ZnR hs 1
  rw [Nat.add_sub_cancel, h.symm]
  ring
end DZero
theorem ZoV (d N : ℕ) :
    Nat.card (ArrOf 0 d N 0) = if N = 0 then 1 else 0 := by
  by_cases h : N = 0
  · subst N
    have hc : Zap 0 (0 : Fin (d+1) → ℕ) (0 : Zan d 0) := by
      simp [Zap,weight,Zao]
    letI : Unique (ArrOf 0 d 0 0) :=
      ⟨⟨⟨0,hc⟩⟩,fun f => Subtype.ext (Subsingleton.elim _ _)⟩
    simp
  · haveI : IsEmpty (ArrOf 0 d N 0) := by
      constructor
      intro f
      have he : f.val = 0 := by
        funext i j
        apply Fin.ext
        by_cases e : ZhL (i,j)
        · exact Nat.eq_zero_of_le_zero (Zie f _ e)
        exact f.prop.2.1 i j e
      exact h (by simpa [weight,he] using f.prop.1.symm)
    simp [h]
theorem dWeighted_zero (n : ℕ) {s : ℕ} (hs : 0 < s) :
    ZaN s (Zaq .typeD (fun _ : Fin (n+1) => 0)) = 1 := by
  unfold ZaN
  rw [← map_one (ofPowerSeries ℤ ℚ)]
  congr 1
  apply PowerSeries.ext
  intro m
  have he (N : ℕ) : Zaq .typeD (fun _ : Fin (n+1) => 0) N = if N = 0 then 1 else 0 := by
    have hz : Zac .typeD (fun _ : Fin (n+1) => 0) = 0 := by funext i; simp [Zac]
    rw [Zaq,hz,show Zaa (fun _ : Fin (n+1) => 0) = 0 by simp [Zaa]]
    exact ZoV _ _
  rw [coeff_mk, he, coeff_one]
  by_cases hu : s ∣ m
  · obtain ⟨k,rfl⟩ := hu
    simp [Nat.mul_div_cancel_left _ hs, hs.ne']
  · simp [hu, show m ≠ 0 by rintro rfl; simp at hu]
def ZoW {n : ℕ} (k : Fin (n + 1) → ℕ) (d : ℕ) : ℕ :=
  let m := Zlk .typeD k
  (if d % m = 0 then n else 0) +
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·),
      let a := Zlj k i - Zlj k j
      let b := Zlj k i + Zlj k j - 1
      (if d % m = a then 1 else 0) + (if d % m = m - a then 1 else 0) +
      (if d % m = b then 1 else 0) + (if d % m = m - b then 1 else 0)
def ZoX {n : ℕ} (k : Fin (n + 1) → ℕ) (d : ℕ) : ℤ :=
  (n : ℤ) - 1 + (if d % 2 = 0 then 1 else 0) - (ZoW k d : ℤ)
theorem ZoY {n : ℕ} (k : Fin (n + 1) → ℕ) :
    Function.Periodic (ZoX k) (2 * n + 2 * ∑ i, k i) := by
  intro d
  have hm : Zlk .typeD k = 2 * n + 2 * ∑ i, k i := by simp [Zlk, Zaa]
  have hd : (d + (2 * n + 2 * ∑ i, k i)) % Zlk .typeD k = d % Zlk .typeD k := by
    rw [← hm, Nat.add_mod_right]
  have hp : (d + (2 * n + 2 * ∑ i, k i)) % 2 = d % 2 := by omega
  simp only [ZoX, ZoW, hd, hp]
section DBridge
open Finset
open PowerSeries (coeff X expand)
open OMA.S_arxiv_2301_12484 (factors generatingSection partitionCount)
theorem ZoZ {s m : ℕ} (hs : 0 < s) (hm : 0 < m) (a : ℕ) :
    expand s hs.ne' (ZaF 1 a m) = ZaF s a m := by
  apply PowerSeries.ext
  intro i
  have h : ZaE s a m (i+1) = expand s hs.ne' (ZaE 1 a m (i+1)) := by
    simp only [ZaE,map_prod,map_sub,map_one,map_pow,PowerSeries.expand_X,pow_mul,one_mul]
  rw [← ZaI hs hm (le_refl (i+1)),h,coeff_expand,coeff_expand,
    ZaI one_pos hm (Nat.succ_le_succ (Nat.div_le_self i s))]
def dEuler (N : ℕ) (f : ℕ → ℕ) : PowerSeries ℚ :=
  ∏ d ∈ Icc 1 N, (1-X^d)^f d
theorem Zpa (N : ℕ) (f g : ℕ → ℕ) :
    dEuler N (fun d => f d + g d) = dEuler N f * dEuler N g := by
  simp only [dEuler,pow_add,prod_mul_distrib]
theorem dAP (N : ℕ) {a m : ℕ} (ha : 0 < a) (ham : a ≤ m) :
    ZoQ N (ZaF 1 a m) =
      ZoQ N (dEuler N (fun d => if d%m = a%m then 1 else 0)) := by
  let Q := ZoQ N
  have h : Q (ZaF 1 a m) = Q (ZaE 1 a m (N+1)) :=
    ZoR.mpr fun i hi => (ZaI one_pos (ha.trans_le ham) (Nat.succ_le_succ hi)).symm
  rw [h,ZaE,dEuler,map_prod,map_prod]
  simp only [one_mul,pow_ite, pow_zero,pow_one,apply_ite (ZoQ N),map_one]
  rw [← prod_filter, ← prod_subset (filter_subset (fun j => a+m*j ≤ N) (range (N+1))) (f := fun j => Q (1-X^(a+m*j))) ?_]
  · refine prod_bij (fun j _ => a+m*j) ?_ ?_ ?_ (by intros; rfl)
    · intro j hj
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,(mem_filter.mp hj).2⟩, by simp⟩
    · intro j _ l _ e
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (Nat.add_left_cancel e)
    · intro d hd
      obtain ⟨hd,he⟩ := mem_filter.mp hd
      rw [mem_Icc] at hd
      have hm : 0 < m := by omega
      have hr := Nat.mod_add_div d m
      obtain ⟨j,hj⟩ : ∃ j, a + m*j = d := by
        rcases ham.eq_or_lt with e|e
        · subst a
          rw [Nat.mod_self] at he
          rw [he,zero_add] at hr
          cases h : d/m with
          | zero => rw [h,mul_zero] at hr; omega
          | succ j => exact ⟨j,by rw [h,mul_succ,add_comm] at hr; exact hr⟩
        · rw [Nat.mod_eq_of_lt e] at he
          exact ⟨d/m, by rwa [he] at hr⟩
      exact ⟨j,mem_filter.mpr ⟨mem_range.mpr (by have := Nat.le_mul_of_pos_left j hm; omega),by omega⟩,hj⟩
  · intro j hj he
    have hu : N < a+m*j := lt_of_not_ge fun h => he (mem_filter.mpr ⟨hj,h⟩)
    rw [← map_one Q]
    apply ZoR.mpr
    intro i hi
    rw [map_sub,PowerSeries.coeff_X_pow,if_neg (by omega),sub_zero]
theorem Zpb {ι : Type} (N : ℕ) (s : Finset ι) (f : ι → ℕ → ℕ) :
    dEuler N (fun d => ∑ a ∈ s, f a d) = ∏ a ∈ s, dEuler N (f a) := by
  simp only [dEuler]
  rw [prod_comm]; simp [prod_pow_eq_pow_sum]
theorem Zpc (N : ℕ) (f : ℕ → ℕ) : IsUnit (dEuler N f) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  have he : PowerSeries.constantCoeff (dEuler N f) = 1 := by
    rw [dEuler,map_prod]
    apply prod_eq_one
    intro d hd
    have hd' := (mem_Icc.mp hd).1
    simp [show d ≠ 0 by omega]
  rw [he]; exact isUnit_one
theorem Zpd (N m n : ℕ) :
    dEuler N (fun d => if d%m = 0 then n else 0) =
      dEuler N (fun d => if d%m = 0 then 1 else 0) ^ n := by
  rw [dEuler,dEuler,← prod_pow]
  apply prod_congr rfl
  intro d _
  split <;> simp
theorem Zpe {n : ℕ} (k : Fin (n+1) → ℕ) {i j : Fin n} (h : i < j) :
    0 < Zlj k i - Zlj k j ∧ Zlj k i - Zlj k j < Zlk .typeD k ∧
    0 < Zlj k i + Zlj k j - 1 ∧ Zlj k i + Zlj k j - 1 < Zlk .typeD k := by
  have h₁ : (∑ l : Fin (n+1), if j.val < l.val then k l else 0) ≤
      ∑ l : Fin (n+1), if i.val < l.val then k l else 0 := by
    apply sum_le_sum
    intro l _
    split_ifs <;> omega
  have h₂ : (∑ l : Fin (n+1), if i.val < l.val then k l else 0) ≤ Zaa k :=
    sum_le_sum fun l _ => by split <;> omega
  simp only [Zlj,Zlk]; omega
def dNumer {n : ℕ} (k : Fin (n+1) → ℕ) :=
  let m := Zlk .typeD k
  let P := fun a => ZaF 1 a m
  let T := fun a => P a * P (m-a)
  P m ^ n * Zlm (fun i j =>
    T (Zlj k i - Zlj k j) * T (Zlj k i + Zlj k j - 1))
theorem Zpf {n : ℕ} (hn : 2 ≤ n) (k : Fin (n+1) → ℕ) (N : ℕ) :
    ZoQ N (dNumer k) = ZoQ N (dEuler N (ZoW k)) := by
  let m := Zlk .typeD k
  let P := fun a => ZaF 1 a m
  let Q := ZoQ N
  have hm : 0 < m := by unfold m Zlk; omega
  have ht (a : ℕ) (ha : 0 < a) (hb : a < m) :
      Q (P a) * Q (P (m-a)) =
      Q (dEuler N (fun d => (if d%m = a then 1 else 0) + (if d%m = m-a then 1 else 0))) := by
    rw [Zpa,map_mul]
    simp only [Q,P,dAP N ha hb.le, dAP N (show 0 < m-a by omega) (show m-a ≤ m by omega),
      Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt (show m-a < m by omega)]
  have he : Q (P m) = Q (dEuler N (fun d => if d%m = 0 then 1 else 0)) := by
    simpa only [Nat.mod_self] using dAP N hm le_rfl
  unfold ZoW
  simp only [dNumer,Zlm, Zpa, Zpb,
    map_mul,map_pow,map_prod]
  congr 1
  · rw [Zpd, map_pow]; exact congrArg (· ^ n) he
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j hj
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Zpe k (mem_filter.mp hj).2
  have u := ht _ h₁ h₂
  have v := ht _ h₃ h₄
  simp only [Zpa, map_mul,Q,P,m] at u v
  rw [u,v]
  ring
def Zpg (n d : ℕ) := (if d%2 = 0 then 1 else 0) + (n-1)
theorem dDenQ (n N : ℕ) :
    ZoQ N (ZaF 1 2 2 * ZaF 1 1 1 ^ (n-1)) =
      ZoQ N (dEuler N (Zpg n)) := by
  have h := Zpd N 1 (n-1)
  simp only [Nat.mod_one, if_true] at h
  unfold Zpg
  rw [Zpa,h,map_mul,map_pow, dAP N (by decide : 0 < 2) le_rfl,dAP N one_pos le_rfl]
  simp only [Nat.mod_one, if_true,Nat.mod_self,map_mul,map_pow]
def dGen {n : ℕ} (k : Fin (n+1) → ℕ) := mk fun i => (Zaq .typeD k i : ℚ)
theorem Zph {n s : ℕ} (hn : 2 ≤ n) (hs : 0 < s) (k : Fin (n+1) → ℕ)
    (h : ZaN s (Zaq .typeD k) * Zlo .typeD s n =
           Zln .typeD s k) :
    dGen k * (ZaF 1 2 2 * ZaF 1 1 1 ^ (n-1)) = dNumer k := by
  let φ := ofPowerSeries ℤ ℚ
  let E := expand (R := ℚ) s hs.ne'
  have hw : φ (E (dGen k)) = ZaN s (Zaq .typeD k) := by
    congr 1
    apply PowerSeries.ext
    intro a
    simp only [E,dGen,coeff_expand,coeff_mk]
  have hm : 0 < Zlk .typeD k := by unfold Zlk; omega
  have he (a b : PowerSeries ℚ) (heq : φ (E a) = φ (E b)) : a = b := by
    have hu := HahnSeries.ofPowerSeries_injective heq
    apply PowerSeries.ext
    intro i
    simpa only [E,coeff_expand_mul] using congrArg (coeff (s*i)) hu
  apply he
  simp only [E, dNumer, Zlm,map_mul,map_prod,map_pow,ZoZ hs hm,
    ZoZ hs (by decide : 0 < 2),ZoZ hs one_pos]
  rw [hw]
  simpa only [Zln, Zlo, ZaM, Zlm,ZaG,
    show Family.typeD ≠ .typeA by decide,if_false,if_true,mul_one] using h
def dCast : Polynomial ℤ →+* PowerSeries ℚ :=
  (map (Int.castRingHom ℚ)).comp Polynomial.coeToPowerSeries.ringHom
theorem Zpi (p : Polynomial ℤ) (i : ℕ) :
    coeff i (dCast p) = (p.coeff i : ℚ) := by
  simp [dCast, coeff_coe]
theorem Zpj (N : ℕ) (f : ℕ → ℕ) : dCast (factors N f) = dEuler N f := by
  have h : dCast Polynomial.X = X := by simp [dCast]
  simp only [factors, dEuler, map_prod,map_pow,map_sub,map_one,h]
theorem Zpk {n : ℕ} (hn : 2 ≤ n) (k : Fin (n+1) → ℕ) (N : ℕ) :
    ZoQ N (dCast (generatingSection k N)) = ZoQ N (dGen k) := by
  apply ZoR.mpr
  intro i hi
  rw [Zpi,dGen,coeff_mk,generatingSection,Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial,sum_ite_eq',mem_range,Nat.lt_succ_iff,if_pos hi,
    Int.cast_natCast,Zar hn]
theorem dClear {n : ℕ} (hn : 2 ≤ n) (k : Fin (n+1) → ℕ) (N : ℕ)
    (h : dGen k * (ZaF 1 2 2 * ZaF 1 1 1 ^ (n-1)) = dNumer k) :
    ZoQ N (dGen k) * ZoQ N (dEuler N (fun d => (ZoX k d).toNat)) =
      ZoQ N (dEuler N (fun d => (-ZoX k d).toNat)) := by
  let A := ZoW k
  let D := Zpg n
  let P := fun d => (ZoX k d).toNat
  let M := fun d => (-ZoX k d).toNat
  have he : (fun d => P d + A d) = fun d => D d + M d := by
    funext d
    unfold P M A D ZoX Zpg
    split_ifs <;> omega
  have hu := congrArg (ZoQ N) h
  rw [map_mul, dDenQ,Zpf hn] at hu
  have hx : dEuler N P * dEuler N A = dEuler N D * dEuler N M := by
    rw [← Zpa,← Zpa,he]
  apply ((Zpc N A).map (ZoQ N)).mul_right_cancel
  rw [mul_assoc,← map_mul,hx,map_mul,← mul_assoc,hu,mul_comm]
theorem typeD_bridge {n : ℕ} (hn : 2 ≤ n) (k : Fin (n + 1) → ℕ) (N : ℕ)
    (h : let s := scale (rowGap .typeD n)
         ZaN s (Zaq .typeD k) * Zlo .typeD s n =
           Zln .typeD s k) :
    (OMA.S_arxiv_2301_12484.generatingSection k N *
      OMA.S_arxiv_2301_12484.factors N (fun d => (ZoX k d).toNat)).coeff N =
      (OMA.S_arxiv_2301_12484.factors N (fun d => (-(ZoX k d)).toNat)).coeff N := by
  have hs : 0 < scale (rowGap .typeD n) := by simp [scale,rowGap]; omega
  have he := dClear hn k N (Zph hn hs k h)
  rw [← Zpk hn,← Zpj,← Zpj,← map_mul,← map_mul] at he
  have hc := ZoR.mp he N le_rfl
  rw [Zpi,Zpi] at hc
  exact_mod_cast hc
end DBridge
section DSpec
def dAug {n : ℕ} : ZlB n →+* ℚ :=
  liftNCRingHom (RingHom.id ℚ) 1 (fun _ _ => Commute.all _ _)
theorem Zpl {n : ℕ} (e : Ex n) (c : ℚ) :
    dAug (AddMonoidAlgebra.single e c) = c := by
  simp [dAug,liftNCRingHom_single]
def Zpm {n : ℕ} : LS n →+* Zas where
  toFun x := x.map dAug
  map_one' := HahnSeries.map_one dAug.toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul dAug.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' _ _ := HahnSeries.map_add dAug.toAddMonoidHom
theorem Zpn {n : ℕ} (u : ℤ) (v : Ex n) :
    Zpm (dSn u v) = qInt 1 u := by
  ext t
  change dAug ((dSn u v).coeff t) = _
  simp [dSn,qInt,HahnSeries.coeff_single,apply_ite dAug,ZlC,Zpl]
def dSpec {n : ℕ} (m : ℤ) (w : Ex n →+ ℤ) (f : PS n) (x : Zas) :=
  ∃ B, ∃ h : ZlV m w f B, Zpm (ZlX h) = x
variable {n : ℕ} {m : ℤ} {w : Ex n →+ ℤ} {f g : PS n} {x y : Zas}
theorem Zpo (h : dSpec m w f x) (k : dSpec m w f y) : x = y := by
  obtain ⟨_,a,rfl⟩ := h
  obtain ⟨_,b,rfl⟩ := k
  rfl
theorem Zpp (h : dSpec m w f x) (k : dSpec m w g y) :
    dSpec m w (f*g) (x*y) := by
  obtain ⟨_,a,rfl⟩ := h
  obtain ⟨_,b,rfl⟩ := k
  exact ⟨_,Zmf a b,by rw [Zmg a b,map_mul]⟩
theorem Zpq (h : dSpec m w f x) (k : dSpec m w g y) :
    dSpec m w (f+g) (x+y) := by
  obtain ⟨_,a,rfl⟩ := h
  obtain ⟨_,b,rfl⟩ := k
  exact ⟨_,Zmi a b,by rw [Zmk a b,map_add]⟩
theorem Zpr (c : ZlB n) :
    dSpec m w (PowerSeries.C c) (Zpm (grade w c)) := by
  rw [← monomial_zero_eq_C_apply]
  obtain ⟨_,h⟩ := Zml m w 0 c
  exact ⟨_,h,by rw [Zmm]; simp [tmono]⟩
theorem Zps (v : Ex n) :
    dSpec m w (PowerSeries.C (ZlC v)) (qInt 1 (w v)) := by
  have h := Zpr (m := m) (w := w) (ZlC v)
  rw [ZlC,ZlR] at h
  rw [← Zpn _ v]
  exact h
theorem Zpt {ι : Type} {s : Finset ι} {F : ι → PS n} {X : ι → Zas}
    (h : ∀ i ∈ s, dSpec m w (F i) (X i)) : dSpec m w (∏ i ∈ s, F i) (∏ i ∈ s, X i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [prod_empty,map_one] using Zpr (m := m) (w := w) 1
  | insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha]
    exact Zpp (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))
theorem Zpu {ι : Type} {s : Finset ι} {F : ι → PS n} {X : ι → Zas}
    (h : ∀ i ∈ s, dSpec m w (F i) (X i)) : dSpec m w (∑ i ∈ s, F i) (∑ i ∈ s, X i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,map_zero] using Zpr (m := m) (w := w) 0
  | insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact Zpq (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi))
theorem Zpv {A : Matrix (Fin n) (Fin n) (PS n)} {B : Matrix (Fin n) (Fin n) Zas}
    (h : ∀ i j, dSpec m w (A i j) (B i j)) : dSpec m w A.det B.det := by
  rw [Matrix.det_apply',Matrix.det_apply']
  apply Zpu
  intro σ _
  apply Zpp
  · simpa only [map_intCast] using Zpr (m := m) (w := w) ((Equiv.Perm.sign σ : ℤ) : ZlB n)
  exact Zpt fun j _ => h _ _
def Zpw (k : Fin (n+1) → ℕ) : Ex n →+ ℤ where
  toFun e := ∑ i, 12*(rowGap .typeD n : ℤ)*(2*Zlj k i-1)*e i
  map_zero' := by simp
  map_add' a b := by simp [mul_add,sum_add_distrib]
theorem Zpx (k : Fin (n+1) → ℕ) (i : Fin n) (e : ℤ) :
    Zpw k (Pi.single i e) = 12*(rowGap .typeD n : ℤ)*(2*Zlj k i-1)*e := by
  simp [Zpw,Pi.single_apply,mul_ite]
theorem Zpy {d : ℕ} (hd : 0 < d) (i j : Fin n) (hj : j.val ≤ d)
    (hm : 2 ≤ m) (c : ℤ) (hw : ∀ e, w (Pi.single i e) = c*e)
    (v : ℤ → ℤ) (hv : ∀ r, |v r| = |Zlu d j r|) :
    let E := fun r => m * Zlp d j r + c*v r
    ∃ x, dSpec m w (dRay hd j (fun r => Pi.single i (v r))) x ∧
      ∀ u : ℤ, Function.HasFiniteSupport (fun r => (qInt 1 (E r)).coeff u) ∧
        x.coeff u = ∑ᶠ r, (qInt 1 (E r)).coeff u := by
  let T := |c| * d
  let B := (T+j.val+1)^2+1+|c| *|(j.val : ℤ)+1-n|
  have hb (r : ℤ) : Zlp d j r - B ≤ m*Zlp d j r + w (Pi.single i (v r)) := by
    have he : |v r| ≤ (d : ℤ) * |r| + |(j.val : ℤ)+1-n| := by
      rw [hv,show Zlu d j r = (d : ℤ)*r+((j.val : ℤ)+1-n) by unfold Zlu; ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_of_nonneg (natCast_nonneg d)])
    have hc := (neg_abs_le (c*v r))
    rw [abs_mul] at hc
    have hu := mul_le_mul_of_nonneg_left he (abs_nonneg c)
    rw [mul_add,← mul_assoc] at hu
    have hg := Zls hd j r T
    rw [hw]
    unfold B
    change |c| *|v r| ≤ T*|r| + _ at hu
    linarith only [hc,hu,hg,abs_nonneg r,sq_nonneg (T+j.val+1),
      mul_le_mul_of_nonneg_right hm (Zlr j hj r)]
  obtain ⟨b,hb'⟩ := ZoJ (hd := hd) (v := fun r => Pi.single i (v r)) hj hb
  refine ⟨_,⟨_,b,rfl⟩,fun u => ?_⟩
  let E := fun r => m * Zlp d j r + c*v r
  have hfin : {r | u = E r}.Finite := by
    let A := 2*(u+B)+((j.val : ℤ)+1)^2+1
    apply (Set.finite_Icc (-A) A).subset
    intro r hr
    have h := hb r
    rw [hw] at h
    change u = m * Zlp d j r + c*v r at hr
    apply abs_le.mp
    unfold A
    have hg := Zls hd j r 0
    simp only [zero_add,mul_zero,one_mul] at hg
    omega
  constructor
  · apply hfin.subset
    intro r hr
    by_contra h
    exact hr (coeff_single_of_ne (by simpa only [cast_one,one_mul, Set.mem_ofPred_eq,E] using h))
  change dAug ((ZlX b).coeff u) = _
  rw [hb',map_finsum]
  · apply finsum_congr
    intro r
    rw [hw]
    exact congrArg (fun f : Zas => f.coeff u) (Zpn _ _)
  apply hfin.subset
  intro r hr
  by_contra h
  apply hr
  dsimp only
  rw [hw]
  exact coeff_single_of_ne h
theorem Zpz (hn : 2 ≤ n) (k : Fin (n+1) → ℕ) (i j : Fin n) :
    let d := rowGap .typeD n
    let s := scale d
    let h := Zly .typeD (by simpa [ZkY] using hn) (s := s)
      (by simp [s,d,scale,rowGap]; omega) k i j
    dSpec (↑s * Zlk .typeD k) (Zpw k) (Zoe i j)
      (Zca (Zlx .typeD s k i j) h.1 h.2) := by
  let d := rowGap .typeD n
  have hd : 0 < d := by simp [d,rowGap]; omega
  have hj : j.val ≤ d := by simp [d,rowGap]; omega
  have hm : 2 ≤ (scale d : ℤ)*Zlk .typeD k := by
    have ha : (2 : ℤ) ≤ scale d := by unfold scale; omega
    exact ha.trans (le_mul_of_one_le_right (by omega) (by unfold Zlk; omega))
  let e := Zlu d j
  obtain ⟨x,hx,ux⟩ := Zpy hd i j hj hm _ (Zpx k i) e (fun _ => rfl)
  obtain ⟨y,hy,uy⟩ := Zpy hd i j hj hm _ (Zpx k i) (fun r => -e r) (fun _ => abs_neg _)
  have he : Zoe i j = dRay hd j (fun r => Pi.single i (e r)) +
      dRay hd j (fun r => Pi.single i (-e r)) := by
    apply PowerSeries.ext
    intro a
    rw [Zog _ _ hd,map_add]
    simp only [dRay,coeff_mk,sum_add_distrib,xPower,e,d]
  dsimp only
  rw [he]
  convert Zpq hx hy using 1
  symm
  ext u : 2
  rw [HahnSeries.coeff_add, (ux u).2, (uy u).2, ← finsum_add_distrib (ux u).1 (uy u).1,
    Zca,SummableFamily.coeff_hsum]
  apply finsum_congr
  intro r
  change _ = (Zlx .typeD (scale d) k i j r).coeff u
  simp only [Zlx,Zlw,Zll,show Family.typeD ≠ .typeA by decide,
    false_and,if_false,if_true,map_one,one_mul,← Int.cast_neg, qRat_D,mul_add,
    qInt,HahnSeries.single_mul_single, HahnSeries.coeff_add,cast_one,e,d,mul_assoc]
theorem ZpA (hn : 2 ≤ n) (k : Fin (n+1) → ℕ) :
    let d := rowGap .typeD n
    let s := scale d
    dSpec (↑s * Zlk .typeD k) (Zpw k) (ZlO .typeD)
      (Zlz (s := s) .typeD (by simpa [ZkY] using hn)
        (by simp [s,d,scale,rowGap]; omega) k) := by
  dsimp only [Zlz]
  rw [Zof]
  apply Zpp
  · apply Zpt
    intro i _
    rw [Zll,if_pos rfl, show ((n-i.val-1 : ℕ) : ℚ) = (((n-i.val-1 : ℕ) : ℤ) : ℚ) by simp,
      qRat_D,show ((n-i.val-1 : ℕ) : ℤ) = (n : ℤ)-i.val-1 by omega, ← Zpx]
    exact Zps _
  exact Zpv fun i j => Zpz hn k i j
theorem ZpB : dSpec m w 1 1 := by simpa using Zpr (m := m) (w := w) 1
theorem ZpC (h : dSpec m w f x) (k : dSpec m w g y) :
    dSpec m w (f-g) (x-y) := by
  have t : dSpec m w (-1) (-1) := by simpa using Zpr (m := m) (w := w) (-1)
  simpa only [neg_one_mul,sub_eq_add_neg] using Zpq h (Zpp t k)
theorem ZpD (v : Ex n) (j : ℕ) :
    dSpec m w (dFac v j) (1-qInt 1 (m*(j+1 : ℕ)+w v)) := by
  rw [dFac, ← monomial_eq_C_mul_X_pow]
  apply ZpC ZpB
  obtain ⟨_,h⟩ := Zml m w (j+1) (ZlC v)
  refine ⟨_,h,?_⟩
  rw [Zmm,ZlC,ZlR,tmono,HahnSeries.single_mul_single,one_mul]
  exact Zpn _ _
theorem ZpE {v : Ex n} (hm : 1 ≤ m) (hv : 1 ≤ m+w v) (N : ℕ) :
    ZlV m w (dCut v N) 0 := by
  have h1 : ZlV m w 1 0 := by
    intro a
    by_cases h : a = 0
    · subst a; simp [ZlT,tmono]
    · simp [ZlT,coeff_one,h]
  induction N with
  | zero => simpa [dCut] using h1
  | succ j ih =>
    have hh : ZlV m w (PowerSeries.monomial (j+1) (ZlC v)) 0 := by
      intro a
      by_cases e : a = j+1
      · subst a
        simp only [ZlT, coeff_monomial_same, ZlC, ZlR, tmono,
          HahnSeries.single_mul_single]
        refine (coe_le_coe.mpr ?_).trans orderTop_single_le
        push_cast
        linarith [mul_le_mul_of_nonneg_right hm (natCast_nonneg j)]
      simp [ZlT, PowerSeries.coeff_monomial, e]
    rw [show dCut v (j+1) = dCut v j * dFac v j from Finset.prod_range_succ _ _,
      dFac,← monomial_eq_C_mul_X_pow,sub_eq_add_neg]
    simpa using Zmf ih (Zmi h1 (Zmj hh))
theorem ZpF {p q : PowerSeries ℚ} {u : ℤ}
    (h : PowerSeries.coeff u.toNat p = PowerSeries.coeff u.toNat q) :
    (ofPowerSeries ℤ ℚ p).coeff u = (ofPowerSeries ℤ ℚ q).coeff u := by
  by_cases hu : 0 ≤ u
  · rw [← toNat_of_nonneg hu, ofPowerSeries_apply_coeff,ofPowerSeries_apply_coeff,h]
  have hz (f : PowerSeries ℚ) : (ofPowerSeries ℤ ℚ f).coeff u = 0 := by
    rw [ofPowerSeries_apply]
    apply embDomain_of_notMem_range
    rintro ⟨N,hN⟩
    change (N : ℤ) = u at hN
    omega
  rw [hz,hz]
theorem ZpG {v : Ex n} {s a b : ℕ} (hs : 0 < s) (ha : 0 < a) (hb : 0 < b)
    (hv : (s : ℤ)*b + w v = (s : ℤ)*a) :
    dSpec (↑s*b) w (dTail v) (ZaG s a b) := by
  have hm : (1 : ℤ) ≤ (s : ℤ)*b := by exact_mod_cast Nat.mul_pos hs hb
  have hw : (1 : ℤ) ≤ (s : ℤ)*b+w v := by rw [hv]; exact_mod_cast Nat.mul_pos hs ha
  have h : ZlV (↑s*b) w (dTail v) 0 := by
    intro j
    unfold ZlT
    rw [← Zon v j j le_rfl]
    exact ZpE hm hw j j
  refine ⟨_,h,?_⟩
  ext u : 2
  let N := u.toNat+1
  have hN := ZpE hm hw N
  have he : (ZlX h).coeff u = (ZlX hN).coeff u := by
    unfold ZlX
    rw [SummableFamily.coeff_hsum,SummableFamily.coeff_hsum]
    apply finsum_congr
    intro j
    change (ZlT _ w (dTail v) j).coeff u = (ZlT _ w (dCut v N) j).coeff u
    by_cases e : j ≤ N
    · rw [ZlT,ZlT,Zon v j N e]
    have hu : (u : WithTop ℤ) < ↑((j : ℤ)-0) := coe_lt_coe.mpr (by unfold N at e; omega)
    rw [coeff_eq_zero_of_lt_orderTop (hu.trans_le (h j)),
      coeff_eq_zero_of_lt_orderTop (hu.trans_le (hN j))]
  have hc : dSpec (↑s*b) w (dCut v N) (ofPowerSeries ℤ ℚ (ZaE s a b N)) := by
    rw [ZaE,map_prod]
    apply Zpt
    intro j _
    rw [map_sub,map_one,HahnSeries.ofPowerSeries_X_pow]
    convert ZpD (m := ↑s*b) (w := w) v j using 1
    simp only [qInt,cast_one,one_mul]
    rw [show ((s*(a+b*j) : ℕ) : ℤ) = (s : ℤ)*b*↑(j+1 : ℕ)+w v by push_cast; linear_combination -hv]
  change dAug ((ZlX h).coeff u) = _
  rw [he]
  change (Zpm (ZlX hN)).coeff u = _
  rw [Zpo ⟨_,hN,rfl⟩ hc]
  exact ZpF (ZaI hs hb le_rfl)
theorem ZpH {v : Ex n} {s a b : ℕ} (hs : 0 < s) (ha : 0 < a) (hb : a < b)
    (hv : w v = (s : ℤ)*a) :
    dSpec (↑s*b) w (dTh v) (ZaM s a b) := by
  have hm := ha.trans hb
  have h₁ := ZpG (w := w) (v := v) hs (show 0 < a+b by omega) hm
    (by rw [hv,Nat.cast_add];ring)
  have h₂ := ZpG (w := w) (v := -v) hs (show 0 < b-a by omega) hm
    (by rw [map_neg,hv,cast_sub hb.le];ring)
  have h₃ := Zps (m := (s : ℤ)*b) (w := w) v
  rw [hv,show qInt 1 ((s : ℤ)*a) = qInt s a by simp [qInt]] at h₃
  rw [dTh,dTheta,map_sub,map_one,ZaM,ZaK (a := a) hs hm,mul_assoc]
  exact Zpp (ZpC ZpB h₃) (Zpp h₁ h₂)
def dWeyl {n : ℕ} (k : Fin (n+1) → ℕ) (s : ℕ) :=
  let b := Zlk .typeD k
  Zlm (fun i j => ZaM s (Zlj k i-Zlj k j) b *
    ZaM s (Zlj k i+Zlj k j-1) b)
theorem ZpI (hn : 2 ≤ n) (k : Fin (n+1) → ℕ) :
    let s := scale (rowGap .typeD n)
    dSpec (↑s*Zlk .typeD k) (Zpw k) (ZlQ n .typeD) (dWeyl k s) := by
  let s := scale (rowGap .typeD n)
  have hs : 0 < s := by simp [s,scale,rowGap]; omega
  have he : ZlQ n .typeD =
      Zlm (fun i j => dTh (dv ((i,j),-1)) * dTh (dv ((i,j),1))) := by
    simp only [ZlQ,show Family.typeD ≠ .typeA by decide,if_false,one_mul,
      dTh,dv,neg_add,← Pi.single_neg,neg_neg,ZlE,xPower]
  rw [he]
  apply Zpt
  intro i _
  apply Zpt
  intro j hj
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Zpe k (Finset.mem_filter.mp hj).2
  apply Zpp
  · apply ZpH hs h₁ h₂
    simp only [dv,map_add,Zpx,cast_sub (show Zlj k j ≤ Zlj k i by omega),s,scale]
    push_cast; ring
  · apply ZpH hs h₃ h₄
    simp only [dv,map_add,Zpx,cast_sub (show 1 ≤ Zlj k i+Zlj k j by omega),s,scale]
    push_cast; ring
def dSubst {M : ℕ} (hM : 0 < M) : PowerSeries ℚ →+* Zas :=
  (ofPowerSeries ℤ ℚ).comp (PowerSeries.expand M hM.ne').toRingHom
theorem ZpJ {M : ℕ} (hM : 0 < M) : Injective (dSubst hM) := by
  intro a b h
  have he : PowerSeries.expand M hM.ne' a = PowerSeries.expand M hM.ne' b :=
    HahnSeries.ofPowerSeries_injective h
  apply PowerSeries.ext
  intro i
  simpa only [coeff_expand_mul] using congrArg (PowerSeries.coeff (M*i)) he
theorem ZpK {M : ℕ} (hM : 0 < M) (p : PowerSeries ℚ) :
    dSpec M w (map (algebraMap ℚ (ZlB n)) p) (dSubst hM p) := by
  let F := map (algebraMap ℚ (ZlB n)) p
  have h (a : ℕ) : ZlT M w F a =
      HahnSeries.single (↑(M*a : ℕ) : ℤ)
        (AddMonoidAlgebra.single 0 (PowerSeries.coeff a p)) := by
    rw [ZlT, show PowerSeries.coeff a F =
      AddMonoidAlgebra.single 0 (PowerSeries.coeff a p) by unfold F; rw [coeff_map]; rfl,
      tmono,ZlR,HahnSeries.single_mul_single, map_zero, add_zero,one_mul,Nat.cast_mul]
  have b : ZlV M w F 0 := by
    intro a
    rw [h]
    exact (coe_le_coe.mpr (by have := Nat.le_mul_of_pos_left a hM; omega :
      (a : ℤ)-0 ≤ ↑(M*a : ℕ))).trans orderTop_single_le
  refine ⟨_,b,?_⟩
  ext u : 2
  change dAug ((ZlX b).coeff u) =
    (ofPowerSeries ℤ ℚ (PowerSeries.expand M hM.ne' p)).coeff u
  unfold ZlX
  rw [SummableFamily.coeff_hsum]
  by_cases hu : ∃ a : ℕ, u = ↑(M*a : ℕ)
  · obtain ⟨a,rfl⟩ := hu
    rw [ofPowerSeries_apply_coeff,coeff_expand_mul,finsum_eq_single _ a]
    · change dAug ((ZlT M w F a).coeff _) = _
      rw [h,HahnSeries.coeff_single_same,Zpl]
    · intro j hj
      change (ZlT M w F j).coeff _ = _
      rw [h]
      exact coeff_single_of_ne (by exact_mod_cast
        (show M*a ≠ M*j from fun e => hj (Nat.eq_of_mul_eq_mul_left hM e).symm))
  have hz : ∀ a : ℕ, (ZlW b a).coeff u = 0 := by
    intro a
    change (ZlT M w F a).coeff u = 0
    rw [h]
    exact coeff_single_of_ne (fun e => hu ⟨a,e⟩)
  simp only [hz,finsum_zero,map_zero]
  by_cases e : 0 ≤ u
  · have hd : ¬M ∣ u.toNat := by
      rintro ⟨a,ha⟩
      exact hu ⟨a,by rw [← ha,toNat_of_nonneg e]⟩
    rw [← toNat_of_nonneg e,ofPowerSeries_apply_coeff,coeff_expand,if_neg hd]
  symm
  rw [ofPowerSeries_apply]
  apply embDomain_of_notMem_range
  rintro ⟨a,ha⟩
  change (a : ℤ) = u at ha
  omega
def ZpL (n : ℕ) : PowerSeries ℚ := 4 * ZaF 1 1 1 ^ n
theorem ZpM {s b : ℕ} (hs : 0 < s) (hb : 0 < b) (n : ℕ) :
    dSubst (Nat.mul_pos hs hb) (ZpL n) = ZlA .typeD * ZaG s b b ^ n := by
  have he : dSubst (Nat.mul_pos hs hb) (ZaF 1 1 1) = ZaG s b b := by
    change ofPowerSeries ℤ ℚ
      (PowerSeries.expand (s*b) (Nat.mul_pos hs hb).ne' (ZaF 1 1 1)) = _
    rw [ZoZ (Nat.mul_pos hs hb) one_pos]
    have h : ∀ j : ℕ, s*b*(1+1*j) = s*(b+b*j) := by intro j; ring
    simp only [ZaG,ZaF,h]
  rw [ZpL,map_mul,map_pow,he,map_ofNat]
  simp [ZlA]
theorem ZpN (s : ℕ) (k : Fin (n+1) → ℕ) :
    Zln .typeD s k = ZaG s (Zlk .typeD k) (Zlk .typeD k) ^ n *
      dWeyl k s := by
  simp [Zln,dWeyl]
theorem dMW (hn : 2 ≤ n) (k : Fin (n+1) → ℕ) :
    0 < scale (rowGap .typeD n) * Zlk .typeD k :=
  Nat.mul_pos (by simp [scale,rowGap]; omega) (by unfold Zlk; omega)
theorem dApply (hn : 2 ≤ n) (k : Fin (n+1) → ℕ) {p : PowerSeries ℚ}
    (h : ZlO (n := n) .typeD =
      map (algebraMap ℚ (ZlB n)) p * ZlQ n .typeD) :
    let s := scale (rowGap .typeD n)
    Zlz (s := s) .typeD (by simpa [ZkY] using hn) (by simp [s,scale,rowGap]; omega) k =
      dSubst (dMW hn k) p * dWeyl k s := by
  have hf := ZpA hn k
  rw [h] at hf
  have hp := ZpK (w := Zpw k) (dMW hn k) p
  rw [Nat.cast_mul] at hp
  exact Zpo hf (Zpp hp (ZpI hn k))
end DSpec
theorem affine_evaluation_D {n : ℕ} (hn : 2 ≤ n) (k : Fin (n+1) → ℕ)
    (hd : 0 < rowGap .typeD n) :
    let s := scale (rowGap .typeD n)
    Zlz (s := s) .typeD (by simpa [ZkY] using hn) (by unfold s scale; omega) k =
      ZlA .typeD * Zln .typeD s k := by
  let s := scale (rowGap .typeD n)
  have hs : 0 < s := by unfold s scale; omega
  let z := fun _ : Fin (n+1) => 0
  obtain ⟨p,hp⟩ := affine_factorization_D hn
  have he : dSubst (dMW hn z) p * dWeyl z s = ZlA .typeD * Zln .typeD s z := by
    rw [← dApply hn z hp,← bilateral_reduction_D hn z hd,dWeighted_zero n hs,one_mul]
    rw [level_zero_factors_D hn hs]
  have hw : dWeyl z s ≠ 0 := by
    intro h
    have h₀ := level_zero_factors_D hn hs
    change Zln .typeD s z = _ at h₀
    rw [ZpN,h,mul_zero] at h₀
    exact (show Zlo .typeD s n ≠ 0 by
      simp only [Zlo,show Family.typeD ≠ .typeA by decide,if_false]
      exact mul_ne_zero (ZaL hs (by decide))
        (pow_ne_zero _ (ZaL hs one_pos))) h₀.symm
  have hm (a : Fin (n+1) → ℕ) : 0 < Zlk .typeD a := by unfold Zlk; omega
  have hp' : p = ZpL n := by
    apply ZpJ (dMW hn z)
    apply mul_right_cancel₀ hw
    rw [he, ZpN, ZpM hs (hm z), mul_assoc]
  dsimp only
  rw [dApply hn k hp,hp',ZpN,ZpM hs (hm k),mul_assoc]
theorem typeD : type_of% @OMA.S_arxiv_2301_12484.main := by
  intro n k hn _
  refine ⟨ZoX k, ZoY k, fun N => typeD_bridge hn k N ?_⟩
  have hd : 0 < rowGap .typeD n := by simp [rowGap]; omega
  exact array_product_D_of_affine hn k hd (affine_evaluation_D hn k hd)
end
end OMA.CMPP
theorem OMA.solution : type_of% @OMA.S_arxiv_2301_12484.main := OMA.CMPP.typeD
