import OMAReductions.R_arxiv_2604_01061_R1

/-!
# Planar edge-isoperimetric inequality for hyperplane arrangements in general position

Proves `OMA.R_arxiv_2604_01061_R1.H1` (the `d = 2` case of `arXiv:2604.01061`):
for `n` lines in general position in the plane and any subset `selected` of at most
half the chambers with `|selected| = 1 + k + k(k-1)/2` (`k >= 1`), the edge boundary
satisfies `boundaryCard >= 1 + k`, equivalently `2 * |selected| <= m * (m - 1) + 2`.

Proof outline:
1. If `m >= n`, the upper bound `2 * |chambers| <= n^2 + n + 2` immediately yields
   `2 * |selected| <= m * (m - 1) + 2`.
2. If `m < n`, parameterize each line `i` by its `n - 1` distinct intersections with the
   other lines, giving `n` intervals and adjacent chamber pairs `segChamber i r true/false`.
3. Define the line score `score T i` counting sign transitions along both sides of line `i`
   plus boundary rays on line `i`. An explicit bijection proves `sum_i score T i = 2 * m`.
4. Every line with an interior edge of `T` that is not all-interior has `score T i >= 2`.
   Since any two lines intersect, at least one of `selected` or `chambers \ selected` has
   no all-interior line; replace `selected` by that side `T` (preserving `m` and increasing size).
5. Decompose `T` into connected components `K` of the chamber graph. Each component `K`
   has `m_K <= m < n`, no all-interior line, and `M = L_I(K)` of size `<= m_K`.
   - If `|M| <= m_K - 1`, injection into the `M`-arrangement gives `2 * |K| <= m_K * (m_K - 1) + 2`.
   - If `|M| = m_K`, every line outside `M` has zero score and zero boundary edges of `K`,
     and picking `i0` outside `M` (which is all-exterior) excludes `m_K + 1` chambers of the
     `M`-arrangement via a generic line-segment walk, giving `2 * |K| <= m_K * (m_K - 1)`.
6. Superadditivity of `x * (x - 1) + 2` over connected components completes the proof.
-/

namespace OMA.P_arxiv_2604_01061_R1_H1

open OMA.S_arxiv_2604_01061
open scoped BigOperators

section Algebra

lemma binomialSum_two (k : ℝ) : binomialSum k 2 = 1 + k := by
  simp [binomialSum, realChoose, Finset.sum_range_succ]

lemma binomialSum_three (k : ℝ) : binomialSum k 3 = 1 + k + k * (k - 1) / 2 := by
  simp [binomialSum, realChoose, Finset.sum_range_succ, Finset.prod_range_succ, Nat.factorial]

lemma boundary_of_nat_bound {S_card m : ℕ} {k : ℝ} (hk : (2 : ℝ) - 1 ≤ k)
    (hcard : (S_card : ℝ) = binomialSum k (2 + 1))
    (hbound : 2 * S_card ≤ m * (m - 1) + 2) :
    binomialSum k 2 ≤ (m : ℝ) := by
  rw [binomialSum_two]
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hS3 : (S_card : ℝ) = 1 + k + k * (k - 1) / 2 := by
    simpa using hcard.trans (binomialSum_three k)
  have hSge2 : (2 : ℝ) ≤ (S_card : ℝ) := by nlinarith
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    rw [hm_eq] at hbound
    have : (S_card : ℝ) ≤ 1 := by exact_mod_cast (show S_card ≤ 1 by omega)
    linarith
  have hboundR : (2 : ℝ) * (S_card : ℝ) ≤ (m : ℝ) * ((m : ℝ) - 1) + 2 := by
    have h1 : ((2 * S_card : ℕ) : ℝ) ≤ ((m * (m - 1) + 2 : ℕ) : ℝ) := by exact_mod_cast hbound
    push_cast [Nat.cast_sub hm1] at h1
    linarith
  nlinarith

lemma superadd_quad {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℕ)
    (hf : ∀ x ∈ s, 1 ≤ f x) :
    ∑ x ∈ s, (f x * (f x - 1) + 2) ≤ (∑ x ∈ s, f x) * ((∑ x ∈ s, f x) - 1) + 2 := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t ha ht ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have hfa : 1 ≤ f a := hf a (Finset.mem_cons_self a t)
    have hft : ∀ x ∈ t, 1 ≤ f x := fun x hx => hf x (Finset.mem_cons.mpr (Or.inr hx))
    have ih' := ih hft
    obtain ⟨b, hb⟩ := ht
    have hsum_pos : 1 ≤ ∑ x ∈ t, f x :=
      (hft b hb).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hb)
    set A := f a
    set B := ∑ x ∈ t, f x
    have hmul : A * (A - 1) + B * (B - 1) + 2 ≤ (A + B) * (A + B - 1) := by
      have h1 : A = (A - 1) + 1 := by omega
      have h2 : B = (B - 1) + 1 := by omega
      have h3 : A + B - 1 = (A - 1) + (B - 1) + 1 := by omega
      rw [h3]
      zify [hfa, hsum_pos]
      nlinarith
    omega

end Algebra

section Geometry2D

variable {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)

def aff (i : Fin n) (x : Fin 2 → ℝ) : ℝ :=
  affineForm normal offset i x

lemma aff_eq (i : Fin n) (x : Fin 2 → ℝ) :
    aff normal offset i x = normal i 0 * x 0 + normal i 1 * x 1 - offset i := by
  simp [aff, affineForm, Fin.sum_univ_two]

def det2 (i j : Fin n) : ℝ :=
  normal i 0 * normal j 1 - normal j 0 * normal i 1

def r2 (i : Fin n) : ℝ :=
  normal i 0 ^ 2 + normal i 1 ^ 2

lemma normal_ne_zero (hgp : GeneralPosition normal offset) (i : Fin n) :
    normal i ≠ 0 := by
  intro h0
  have hli := hgp.1 {i} (by simp)
  exact hli.ne_zero (⟨i, Finset.mem_singleton_self i⟩ : {x // x ∈ ({i} : Finset (Fin n))}) h0

lemma r2_pos (hgp : GeneralPosition normal offset) (i : Fin n) :
    0 < r2 normal i := by
  have hne := normal_ne_zero normal offset hgp i
  have hne' : normal i 0 ≠ 0 ∨ normal i 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    ext k
    fin_cases k
    · exact h.1
    · exact h.2
  unfold r2
  rcases hne' with h0 | h1
  · linarith [sq_pos_of_ne_zero h0, sq_nonneg (normal i 1)]
  · linarith [sq_nonneg (normal i 0), sq_pos_of_ne_zero h1]

lemma det2_ne_zero (hgp : GeneralPosition normal offset) {i j : Fin n} (hij : i ≠ j) :
    det2 normal i j ≠ 0 := by
  intro hdet
  have hli := hgp.1 {i, j} (by rw [Finset.card_pair hij])
  have hi_ne : normal i 0 ≠ 0 ∨ normal i 1 ≠ 0 := by
    have hr := r2_pos normal offset hgp i
    unfold r2 at hr
    by_contra h
    push Not at h
    rw [h.1, h.2] at hr
    norm_num at hr
  let si : {x : Fin n // x ∈ ({i, j} : Finset (Fin n))} := ⟨i, by simp⟩
  let sj : {x : Fin n // x ∈ ({i, j} : Finset (Fin n))} := ⟨j, by simp⟩
  have hsij : si ≠ sj := fun h => hij (congrArg Subtype.val h)
  have hpair := linearIndependent_iff'.mp hli {si, sj}
  rcases hi_ne with h0 | h1
  · have hlin : normal j 0 • normal i + (-normal i 0) • normal j = 0 := by
      ext k
      fin_cases k
      · simp; ring
      · simp [det2] at hdet ⊢; linarith
    have hcoeff := hpair (fun x => if x = si then normal j 0 else -normal i 0) (by
      rw [Finset.sum_pair hsij]
      simpa [si, sj, hij.symm] using hlin) sj (by simp)
    simp [hsij.symm] at hcoeff
    exact h0 hcoeff
  · have hlin : normal j 1 • normal i + (-normal i 1) • normal j = 0 := by
      ext k
      fin_cases k
      · simp [det2] at hdet ⊢; linarith
      · simp; ring
    have hcoeff := hpair (fun x => if x = si then normal j 1 else -normal i 1) (by
      rw [Finset.sum_pair hsij]
      simpa [si, sj, hij.symm] using hlin) sj (by simp)
    simp [hsij.symm] at hcoeff
    exact h1 hcoeff

noncomputable def p0 (i : Fin n) : Fin 2 → ℝ :=
  ![offset i * normal i 0 / r2 normal i, offset i * normal i 1 / r2 normal i]

def dir (i : Fin n) : Fin 2 → ℝ :=
  ![-normal i 1, normal i 0]

def nrm (i : Fin n) : Fin 2 → ℝ :=
  ![normal i 0, normal i 1]

noncomputable def linePt (i : Fin n) (t : ℝ) : Fin 2 → ℝ :=
  fun k => p0 normal offset i k + t * dir normal i k

lemma aff_linePt_self (hgp : GeneralPosition normal offset) (i : Fin n) (t : ℝ) :
    aff normal offset i (linePt normal offset i t) = 0 := by
  have hr : r2 normal i ≠ 0 := (r2_pos normal offset hgp i).ne'
  rw [aff_eq]
  simp only [linePt, p0, dir, Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold r2 at hr ⊢
  field_simp [hr]
  ring

lemma aff_linePt_other (i j : Fin n) (t : ℝ) :
    aff normal offset j (linePt normal offset i t) =
      det2 normal i j * t + aff normal offset j (p0 normal offset i) := by
  rw [aff_eq, aff_eq]
  simp only [linePt, dir, det2, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

noncomputable def interT (i j : Fin n) : ℝ :=
  -aff normal offset j (p0 normal offset i) / det2 normal i j

lemma aff_linePt_eq_det_mul (hgp : GeneralPosition normal offset) {i j : Fin n} (hij : i ≠ j)
    (t : ℝ) :
    aff normal offset j (linePt normal offset i t) = det2 normal i j * (t - interT normal offset i j) := by
  have hd : det2 normal i j ≠ 0 := det2_ne_zero normal offset hgp hij
  rw [aff_linePt_other]
  unfold interT
  field_simp [hd]
  ring

lemma aff_linePt_interT (hgp : GeneralPosition normal offset) {i j : Fin n} (hij : i ≠ j) :
    aff normal offset j (linePt normal offset i (interT normal offset i j)) = 0 := by
  rw [aff_linePt_eq_det_mul normal offset hgp hij, sub_self, mul_zero]

lemma eq_of_aff_zero_pair (hgp : GeneralPosition normal offset) {i j : Fin n} (hij : i ≠ j)
    {x y : Fin 2 → ℝ} (hix : aff normal offset i x = 0) (hjx : aff normal offset j x = 0)
    (hiy : aff normal offset i y = 0) (hjy : aff normal offset j y = 0) :
    x = y := by
  rw [aff_eq] at hix hjx hiy hjy
  have hd : det2 normal i j ≠ 0 := det2_ne_zero normal offset hgp hij
  unfold det2 at hd
  ext k
  fin_cases k
  · change x 0 = y 0
    have h : (normal i 0 * normal j 1 - normal j 0 * normal i 1) * (x 0 - y 0) = 0 := by
      linear_combination normal j 1 * (hix - hiy) - normal i 1 * (hjx - hjy)
    have h0 := (mul_eq_zero.mp h).resolve_left hd
    linarith
  · change x 1 = y 1
    have h : (normal i 0 * normal j 1 - normal j 0 * normal i 1) * (x 1 - y 1) = 0 := by
      linear_combination normal i 0 * (hjx - hjy) - normal j 0 * (hix - hiy)
    have h1 := (mul_eq_zero.mp h).resolve_left hd
    linarith

lemma linePt_interT_symm (hgp : GeneralPosition normal offset) {i j : Fin n} (hij : i ≠ j) :
    linePt normal offset i (interT normal offset i j) =
      linePt normal offset j (interT normal offset j i) := by
  apply eq_of_aff_zero_pair normal offset hgp hij
  · exact aff_linePt_self normal offset hgp i _
  · exact aff_linePt_interT normal offset hgp hij
  · exact aff_linePt_interT normal offset hgp hij.symm
  · exact aff_linePt_self normal offset hgp j _

lemma eq_linePt_of_aff_zero (hgp : GeneralPosition normal offset) (i : Fin n)
    {x : Fin 2 → ℝ} (hx : aff normal offset i x = 0) :
    ∃ t : ℝ, x = linePt normal offset i t := by
  have hr : r2 normal i ≠ 0 := (r2_pos normal offset hgp i).ne'
  let t : ℝ := (-normal i 1 * (x 0 - p0 normal offset i 0) +
      normal i 0 * (x 1 - p0 normal offset i 1)) / r2 normal i
  refine ⟨t, ?_⟩
  rw [aff_eq] at hx
  have hp0_eq : linePt normal offset i 0 = p0 normal offset i := by
    ext k; simp [linePt]
  have hp0 : aff normal offset i (p0 normal offset i) = 0 := by
    rw [← hp0_eq]
    exact aff_linePt_self normal offset hgp i 0
  rw [aff_eq] at hp0
  ext k
  fin_cases k
  · change x 0 = linePt normal offset i t 0
    simp only [linePt, dir, Matrix.cons_val_zero, t]
    unfold r2 at hr ⊢
    field_simp [hr]
    linear_combination normal i 0 * (hx - hp0)
  · change x 1 = linePt normal offset i t 1
    simp only [linePt, dir, Matrix.cons_val_one, Matrix.cons_val_zero, t]
    unfold r2 at hr ⊢
    field_simp [hr]
    linear_combination normal i 1 * (hx - hp0)

lemma interT_inj (hgp : GeneralPosition normal offset) (i : Fin n) :
    Set.InjOn (interT normal offset i) ((Finset.univ.erase i : Finset (Fin n)) : Set (Fin n)) := by
  intro j₁ hj₁ j₂ hj₂ heq
  have h1i : j₁ ≠ i := (Finset.mem_erase.mp hj₁).1
  have h2i : j₂ ≠ i := (Finset.mem_erase.mp hj₂).1
  by_contra h12
  have hcard : ({i, j₁, j₂} : Finset (Fin n)).card = 2 + 1 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h12]
    simp [h1i.symm, h2i.symm]
  apply hgp.2 {i, j₁, j₂} hcard
  refine ⟨linePt normal offset i (interT normal offset i j₁), ?_⟩
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with hk | hk | hk
  · rw [hk]; exact aff_linePt_self normal offset hgp i _
  · rw [hk]; exact aff_linePt_interT normal offset hgp h1i.symm
  · rw [hk, heq]; exact aff_linePt_interT normal offset hgp h2i.symm

lemma aff_add_smul_nrm (i j : Fin n) (x : Fin 2 → ℝ) (ε : ℝ) :
    aff normal offset j (fun k => x k + ε * nrm normal i k) =
      aff normal offset j x + ε * (normal j 0 * normal i 0 + normal j 1 * normal i 1) := by
  rw [aff_eq, aff_eq]
  simp only [nrm, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma aff_add_smul_nrm_self (i : Fin n) (x : Fin 2 → ℝ) (ε : ℝ) :
    aff normal offset i (fun k => x k + ε * nrm normal i k) =
      aff normal offset i x + ε * r2 normal i := by
  rw [aff_add_smul_nrm]
  unfold r2
  ring

lemma exists_perturb_from_line (hgp : GeneralPosition normal offset) (i : Fin n) (t : ℝ)
    (ht : ∀ j : Fin n, j ≠ i → aff normal offset j (linePt normal offset i t) ≠ 0)
    (b : Bool) :
    ∃ x : Fin 2 → ℝ, ∀ j : Fin n,
      if (if j = i then b else decide (0 < aff normal offset j (linePt normal offset i t)))
      then 0 < aff normal offset j x else aff normal offset j x < 0 := by
  let S : Finset (Fin n) := Finset.univ.erase i
  let bound (j : Fin n) : ℝ :=
    |aff normal offset j (linePt normal offset i t)| /
      (|normal j 0 * normal i 0 + normal j 1 * normal i 1| + 1)
  have hbound_pos : ∀ j ∈ S, 0 < bound j := by
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    exact div_pos (abs_pos.mpr (ht j hji)) (by linarith [abs_nonneg (normal j 0 * normal i 0 + normal j 1 * normal i 1)])
  let ε : ℝ :=
    if hS : S.Nonempty then (S.image bound).min' (hS.image bound) / 2 else 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    split_ifs with hS
    · have hmem := Finset.min'_mem (S.image bound) (hS.image bound)
      rcases Finset.mem_image.mp hmem with ⟨j, hj, hj_eq⟩
      linarith [hbound_pos j hj]
    · norm_num
  let sgn : ℝ := if b then 1 else -1
  refine ⟨fun k => linePt normal offset i t k + (sgn * ε) * nrm normal i k, ?_⟩
  intro j
  by_cases hji : j = i
  · subst hji
    rw [if_pos rfl, aff_add_smul_nrm_self, aff_linePt_self normal offset hgp j t, zero_add]
    have hr := r2_pos normal offset hgp j
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, sgn]
      nlinarith
    · simp only [↓reduceIte, sgn]
      nlinarith
  · rw [if_neg hji, aff_add_smul_nrm]
    have hjS : j ∈ S := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩
    have hε_lt : ε < bound j := by
      have hS : S.Nonempty := ⟨j, hjS⟩
      dsimp only [ε]
      rw [dif_pos hS]
      have hle : (S.image bound).min' (hS.image bound) ≤ bound j :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem bound hjS)
      linarith [hbound_pos j hjS]
    have hden_pos : 0 < |normal j 0 * normal i 0 + normal j 1 * normal i 1| + 1 := by
      linarith [abs_nonneg (normal j 0 * normal i 0 + normal j 1 * normal i 1)]
    have hmul_lt : ε * |normal j 0 * normal i 0 + normal j 1 * normal i 1| <
        |aff normal offset j (linePt normal offset i t)| := by
      have h1 : ε * (|normal j 0 * normal i 0 + normal j 1 * normal i 1| + 1) <
          |aff normal offset j (linePt normal offset i t)| := by
        exact (lt_div_iff₀ hden_pos).mp hε_lt
      nlinarith
    have hsgn_abs : |sgn * ε * (normal j 0 * normal i 0 + normal j 1 * normal i 1)| =
        ε * |normal j 0 * normal i 0 + normal j 1 * normal i 1| := by
      have hs1 : |sgn| = 1 := by cases b <;> simp [sgn]
      rw [abs_mul, abs_mul, hs1, one_mul, abs_of_pos hε_pos]
    have hle_abs := le_abs_self (sgn * ε * (normal j 0 * normal i 0 + normal j 1 * normal i 1))
    have hneg_abs := neg_abs_le (sgn * ε * (normal j 0 * normal i 0 + normal j 1 * normal i 1))
    by_cases hpos : 0 < aff normal offset j (linePt normal offset i t)
    · simp only [hpos, decide_true, ↓reduceIte]
      rw [abs_of_pos hpos] at hmul_lt
      linarith
    · have hneg : aff normal offset j (linePt normal offset i t) < 0 :=
        lt_of_le_of_ne (not_lt.mp hpos) (ht j hji)
      simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [abs_of_neg hneg] at hmul_lt
      linarith

end Geometry2D

section LineIntervals

variable {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)

noncomputable def interSet (i : Fin n) : Finset ℝ :=
  (Finset.univ.erase i).image (interT normal offset i)

lemma interSet_card (hgp : GeneralPosition normal offset) (i : Fin n) :
    (interSet normal offset i).card = n - 1 := by
  unfold interSet
  rw [Finset.card_image_of_injOn (interT_inj normal offset hgp i),
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]

noncomputable def tIso (hgp : GeneralPosition normal offset) (i : Fin n) :
    Fin (n - 1) ≃o interSet normal offset i :=
  (interSet normal offset i).orderIsoOfFin (interSet_card normal offset hgp i)

noncomputable def tVal (hgp : GeneralPosition normal offset) (i : Fin n) (r : Fin (n - 1)) : ℝ :=
  (tIso normal offset hgp i r).1

lemma tVal_strictMono (hgp : GeneralPosition normal offset) (i : Fin n) :
    StrictMono (tVal normal offset hgp i) :=
  fun _ _ h => (tIso normal offset hgp i).strictMono h

lemma tVal_mem (hgp : GeneralPosition normal offset) (i : Fin n) (r : Fin (n - 1)) :
    tVal normal offset hgp i r ∈ interSet normal offset i :=
  (tIso normal offset hgp i r).2

noncomputable def crossLine (hgp : GeneralPosition normal offset) (i : Fin n) (r : Fin (n - 1)) : Fin n :=
  Classical.choose (Finset.mem_image.mp (tVal_mem normal offset hgp i r))

lemma crossLine_ne (hgp : GeneralPosition normal offset) (i : Fin n) (r : Fin (n - 1)) :
    crossLine normal offset hgp i r ≠ i :=
  (Finset.mem_erase.mp (Classical.choose_spec (Finset.mem_image.mp (tVal_mem normal offset hgp i r))).1).1

lemma interT_crossLine (hgp : GeneralPosition normal offset) (i : Fin n) (r : Fin (n - 1)) :
    interT normal offset i (crossLine normal offset hgp i r) = tVal normal offset hgp i r :=
  (Classical.choose_spec (Finset.mem_image.mp (tVal_mem normal offset hgp i r))).2

noncomputable def crossIdx (hgp : GeneralPosition normal offset) (i : Fin n) {j : Fin n}
    (hij : j ≠ i) : Fin (n - 1) :=
  (tIso normal offset hgp i).symm ⟨interT normal offset i j,
    Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ j⟩, rfl⟩⟩

lemma tVal_crossIdx (hgp : GeneralPosition normal offset) (i : Fin n) {j : Fin n} (hij : j ≠ i) :
    tVal normal offset hgp i (crossIdx normal offset hgp i hij) = interT normal offset i j := by
  unfold tVal crossIdx
  simp

lemma crossLine_crossIdx (hgp : GeneralPosition normal offset) (i : Fin n) {j : Fin n} (hij : j ≠ i) :
    crossLine normal offset hgp i (crossIdx normal offset hgp i hij) = j := by
  apply interT_inj normal offset hgp i
  · exact Finset.mem_erase.mpr ⟨crossLine_ne normal offset hgp i _, Finset.mem_univ _⟩
  · exact Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩
  · rw [interT_crossLine, tVal_crossIdx]

lemma crossIdx_crossLine (hgp : GeneralPosition normal offset) (i : Fin n) (r : Fin (n - 1)) :
    crossIdx normal offset hgp i (crossLine_ne normal offset hgp i r) = r := by
  apply (tVal_strictMono normal offset hgp i).injective
  rw [tVal_crossIdx, interT_crossLine]

noncomputable def midT (hgp : GeneralPosition normal offset) (i : Fin n) (r : Fin n) : ℝ :=
  if h0 : n ≤ 1 then 0
  else if hr0 : r.val = 0 then tVal normal offset hgp i ⟨0, by omega⟩ - 1
  else if hrl : r.val = n - 1 then tVal normal offset hgp i ⟨n - 2, by omega⟩ + 1
  else (tVal normal offset hgp i ⟨r.val - 1, by omega⟩ + tVal normal offset hgp i ⟨r.val, by omega⟩) / 2

lemma tVal_lt_midT_iff (hgp : GeneralPosition normal offset) (i : Fin n)
    (r' : Fin (n - 1)) (r : Fin n) :
    tVal normal offset hgp i r' < midT normal offset hgp i r ↔ r'.val < r.val := by
  have hn2 : ¬ n ≤ 1 := by have := r'.isLt; omega
  have hsm := tVal_strictMono normal offset hgp i
  unfold midT
  rw [dif_neg hn2]
  split_ifs with hr0 hrl
  · constructor
    · intro hlt
      have h0le : tVal normal offset hgp i ⟨0, by omega⟩ ≤ tVal normal offset hgp i r' :=
        hsm.monotone (show (⟨0, by omega⟩ : Fin (n - 1)) ≤ r' from Nat.zero_le _)
      linarith
    · intro h; omega
  · constructor
    · intro _; omega
    · intro _
      have hle : tVal normal offset hgp i r' ≤ tVal normal offset hgp i ⟨n - 2, by omega⟩ :=
        hsm.monotone (show r' ≤ ⟨n - 2, by omega⟩ by change r'.val ≤ n - 2; omega)
      linarith
  · have hstep : tVal normal offset hgp i ⟨r.val - 1, by omega⟩ <
        tVal normal offset hgp i ⟨r.val, by omega⟩ :=
      hsm (show (⟨r.val - 1, by omega⟩ : Fin (n - 1)) < ⟨r.val, by omega⟩ by
        change r.val - 1 < r.val; omega)
    constructor
    · intro hlt
      by_contra hge
      have hle : tVal normal offset hgp i ⟨r.val, by omega⟩ ≤ tVal normal offset hgp i r' :=
        hsm.monotone (show (⟨r.val, by omega⟩ : Fin (n - 1)) ≤ r' by
          change r.val ≤ r'.val; omega)
      linarith
    · intro hlt
      have hle : tVal normal offset hgp i r' ≤ tVal normal offset hgp i ⟨r.val - 1, by omega⟩ :=
        hsm.monotone (show r' ≤ ⟨r.val - 1, by omega⟩ by change r'.val ≤ r.val - 1; omega)
      linarith

lemma midT_ne_interT (hgp : GeneralPosition normal offset) (i : Fin n) (r : Fin n)
    {j : Fin n} (hij : j ≠ i) :
    midT normal offset hgp i r ≠ interT normal offset i j := by
  intro heq
  let s := crossIdx normal offset hgp i hij
  have hs : interT normal offset i j = tVal normal offset hgp i s :=
    (tVal_crossIdx normal offset hgp i hij).symm
  rw [hs] at heq
  have hiff := tVal_lt_midT_iff normal offset hgp i s r
  rw [heq] at hiff
  have hsge : r.val ≤ s.val := by
    by_contra hlt
    exact (lt_irrefl _) (hiff.mpr (by omega))
  have hn2 : ¬ n ≤ 1 := by omega
  have hsm := tVal_strictMono normal offset hgp i
  unfold midT at heq
  rw [dif_neg hn2] at heq
  split_ifs at heq with hr0 hrl
  · have hle : tVal normal offset hgp i ⟨0, by omega⟩ ≤ tVal normal offset hgp i s :=
      hsm.monotone (show (⟨0, by omega⟩ : Fin (n - 1)) ≤ s by change 0 ≤ s.val; omega)
    linarith
  · have hlt : s.val < r.val := by omega
    have hthis := (tVal_lt_midT_iff normal offset hgp i s r).mpr hlt
    unfold midT at hthis
    rw [dif_neg hn2, dif_neg hr0, dif_pos hrl] at hthis
    linarith
  · have hstep : tVal normal offset hgp i ⟨r.val - 1, by omega⟩ <
        tVal normal offset hgp i ⟨r.val, by omega⟩ :=
      hsm (show (⟨r.val - 1, by omega⟩ : Fin (n - 1)) < ⟨r.val, by omega⟩ by
        change r.val - 1 < r.val; omega)
    have hle : tVal normal offset hgp i ⟨r.val, by omega⟩ ≤ tVal normal offset hgp i s :=
      hsm.monotone (show (⟨r.val, by omega⟩ : Fin (n - 1)) ≤ s by change r.val ≤ s.val; omega)
    linarith

lemma aff_midT_ne_zero (hgp : GeneralPosition normal offset) (i : Fin n) (r : Fin n)
    {j : Fin n} (hij : j ≠ i) :
    aff normal offset j (linePt normal offset i (midT normal offset hgp i r)) ≠ 0 := by
  rw [aff_linePt_eq_det_mul normal offset hgp hij.symm]
  exact mul_ne_zero (det2_ne_zero normal offset hgp hij.symm)
    (sub_ne_zero.mpr (midT_ne_interT normal offset hgp i r hij))

noncomputable def segChamber (hgp : GeneralPosition normal offset) (i : Fin n) (r : Fin n)
    (b : Bool) : Fin n → Bool :=
  fun j => if j = i then b else decide (0 < aff normal offset j (linePt normal offset i (midT normal offset hgp i r)))

lemma segChamber_mem (hgp : GeneralPosition normal offset) (i : Fin n) (r : Fin n) (b : Bool) :
    segChamber normal offset hgp i r b ∈ chambers normal offset := by
  classical
  unfold chambers
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, ?_⟩
  exact exists_perturb_from_line normal offset hgp i (midT normal offset hgp i r)
    (fun j hj => aff_midT_ne_zero normal offset hgp i r hj) b

lemma segChamber_self (hgp : GeneralPosition normal offset) (i : Fin n) (r : Fin n) (b : Bool) :
    segChamber normal offset hgp i r b i = b := by
  simp [segChamber]

lemma segChamber_diff_only (hgp : GeneralPosition normal offset) (i : Fin n) (r : Fin n)
    (b : Bool) :
    ∃! j : Fin n, segChamber normal offset hgp i r b j ≠ segChamber normal offset hgp i r (!b) j := by
  refine ⟨i, by simp [segChamber], ?_⟩
  intro j hj
  by_contra hji
  simp [segChamber, hji] at hj

lemma segChamber_other_eq_iff (hgp : GeneralPosition normal offset) (i : Fin n) (r₁ r₂ : Fin n)
    (b₁ b₂ : Bool) {j : Fin n} (hij : j ≠ i) :
    segChamber normal offset hgp i r₁ b₁ j = segChamber normal offset hgp i r₂ b₂ j ↔
      ((crossIdx normal offset hgp i hij).val < r₁.val ↔
        (crossIdx normal offset hgp i hij).val < r₂.val) := by
  have hd : det2 normal i j ≠ 0 := det2_ne_zero normal offset hgp hij.symm
  have h1 : aff normal offset j (linePt normal offset i (midT normal offset hgp i r₁)) =
      det2 normal i j * (midT normal offset hgp i r₁ - tVal normal offset hgp i (crossIdx normal offset hgp i hij)) := by
    rw [aff_linePt_eq_det_mul normal offset hgp hij.symm, tVal_crossIdx]
  have h2 : aff normal offset j (linePt normal offset i (midT normal offset hgp i r₂)) =
      det2 normal i j * (midT normal offset hgp i r₂ - tVal normal offset hgp i (crossIdx normal offset hgp i hij)) := by
    rw [aff_linePt_eq_det_mul normal offset hgp hij.symm, tVal_crossIdx]
  have hne1 : midT normal offset hgp i r₁ ≠ tVal normal offset hgp i (crossIdx normal offset hgp i hij) := by
    rw [tVal_crossIdx]; exact midT_ne_interT normal offset hgp i r₁ hij
  have hne2 : midT normal offset hgp i r₂ ≠ tVal normal offset hgp i (crossIdx normal offset hgp i hij) := by
    rw [tVal_crossIdx]; exact midT_ne_interT normal offset hgp i r₂ hij
  have hl1 := tVal_lt_midT_iff normal offset hgp i (crossIdx normal offset hgp i hij) r₁
  have hl2 := tVal_lt_midT_iff normal offset hgp i (crossIdx normal offset hgp i hij) r₂
  simp only [segChamber, if_neg hij, decide_eq_decide, h1, h2]
  rcases lt_or_gt_of_ne hd with hdneg | hdpos
  · constructor
    · intro h
      have hpos1 : 0 < det2 normal i j * (midT normal offset hgp i r₁ - tVal normal offset hgp i (crossIdx normal offset hgp i hij)) ↔
          midT normal offset hgp i r₁ < tVal normal offset hgp i (crossIdx normal offset hgp i hij) := by
        constructor
        · intro hp; nlinarith
        · intro hl; nlinarith
      have hpos2 : 0 < det2 normal i j * (midT normal offset hgp i r₂ - tVal normal offset hgp i (crossIdx normal offset hgp i hij)) ↔
          midT normal offset hgp i r₂ < tVal normal offset hgp i (crossIdx normal offset hgp i hij) := by
        constructor
        · intro hp; nlinarith
        · intro hl; nlinarith
      rw [hpos1, hpos2] at h
      constructor
      · intro hlt1
        by_contra hge2
        have hlt2' : midT normal offset hgp i r₂ < tVal normal offset hgp i (crossIdx normal offset hgp i hij) :=
          lt_of_le_of_ne (not_lt.mp (fun h => hge2 (hl2.mp h))) hne2
        have := h.mpr hlt2'
        linarith [hl1.mpr hlt1]
      · intro hlt2
        by_contra hge1
        have hlt1' : midT normal offset hgp i r₁ < tVal normal offset hgp i (crossIdx normal offset hgp i hij) :=
          lt_of_le_of_ne (not_lt.mp (fun h => hge1 (hl1.mp h))) hne1
        have := h.mp hlt1'
        linarith [hl2.mpr hlt2]
    · intro h
      have hpos1 : 0 < det2 normal i j * (midT normal offset hgp i r₁ - tVal normal offset hgp i (crossIdx normal offset hgp i hij)) ↔
          ¬ ((crossIdx normal offset hgp i hij).val < r₁.val) := by
        rw [← hl1]
        constructor
        · intro hp hlt; nlinarith
        · intro hnot
          have hlt : midT normal offset hgp i r₁ < tVal normal offset hgp i (crossIdx normal offset hgp i hij) :=
            lt_of_le_of_ne (not_lt.mp hnot) hne1
          nlinarith
      have hpos2 : 0 < det2 normal i j * (midT normal offset hgp i r₂ - tVal normal offset hgp i (crossIdx normal offset hgp i hij)) ↔
          ¬ ((crossIdx normal offset hgp i hij).val < r₂.val) := by
        rw [← hl2]
        constructor
        · intro hp hlt; nlinarith
        · intro hnot
          have hlt : midT normal offset hgp i r₂ < tVal normal offset hgp i (crossIdx normal offset hgp i hij) :=
            lt_of_le_of_ne (not_lt.mp hnot) hne2
          nlinarith
      rw [hpos1, hpos2, h]
  · have hpos1 : 0 < det2 normal i j * (midT normal offset hgp i r₁ - tVal normal offset hgp i (crossIdx normal offset hgp i hij)) ↔
        (crossIdx normal offset hgp i hij).val < r₁.val := by
      rw [← hl1]
      constructor
      · intro hp; nlinarith
      · intro hl; nlinarith
    have hpos2 : 0 < det2 normal i j * (midT normal offset hgp i r₂ - tVal normal offset hgp i (crossIdx normal offset hgp i hij)) ↔
        (crossIdx normal offset hgp i hij).val < r₂.val := by
      rw [← hl2]
      constructor
      · intro hp; nlinarith
      · intro hl; nlinarith
    rw [hpos1, hpos2]

lemma segChamber_inj (hgp : GeneralPosition normal offset) (i : Fin n) :
    Function.Injective (fun p : Fin n × Bool => segChamber normal offset hgp i p.1 p.2) := by
  rintro ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ heq
  have hb : b₁ = b₂ := by
    have := congrFun heq i
    simpa [segChamber] using this
  subst hb
  suffices hr : r₁ = r₂ by rw [hr]
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · let s : Fin (n - 1) := ⟨r₁.val, by omega⟩
    let j := crossLine normal offset hgp i s
    have hij : j ≠ i := crossLine_ne normal offset hgp i s
    have hEq := congrFun heq j
    have hiff := (segChamber_other_eq_iff normal offset hgp i r₁ r₂ b₁ b₁ hij).mp hEq
    rw [crossIdx_crossLine] at hiff
    have : s.val < r₁.val := hiff.mpr hlt
    dsimp [s] at this
    omega
  · let s : Fin (n - 1) := ⟨r₂.val, by omega⟩
    let j := crossLine normal offset hgp i s
    have hij : j ≠ i := crossLine_ne normal offset hgp i s
    have hEq := congrFun heq j
    have hiff := (segChamber_other_eq_iff normal offset hgp i r₁ r₂ b₁ b₁ hij).mp hEq
    rw [crossIdx_crossLine] at hiff
    have : s.val < r₂.val := hiff.mp hgt
    dsimp [s] at this
    omega

lemma adj_eq_segChamber (hgp : GeneralPosition normal offset)
    {c₁ c₂ : Fin n → Bool} (hc₁ : c₁ ∈ chambers normal offset) (hc₂ : c₂ ∈ chambers normal offset)
    {i : Fin n} (hi1 : c₁ i = true) (hi2 : c₂ i = false)
    (hother : ∀ j : Fin n, j ≠ i → c₁ j = c₂ j) :
    ∃ r : Fin n, c₁ = segChamber normal offset hgp i r true ∧
      c₂ = segChamber normal offset hgp i r false := by
  classical
  obtain ⟨x₁, hx₁⟩ := (Finset.mem_filter.mp hc₁).2
  obtain ⟨x₂, hx₂⟩ := (Finset.mem_filter.mp hc₂).2
  have h1i : 0 < aff normal offset i x₁ := by
    have := hx₁ i; simpa [hi1, aff] using this
  have h2i : aff normal offset i x₂ < 0 := by
    have := hx₂ i; simpa [hi2, aff] using this
  let lam : ℝ := aff normal offset i x₁ / (aff normal offset i x₁ - aff normal offset i x₂)
  have hden : 0 < aff normal offset i x₁ - aff normal offset i x₂ := by linarith
  have hlam0 : 0 < lam := div_pos h1i hden
  have hlam1 : 0 < 1 - lam := by
    have : 1 - lam = (-aff normal offset i x₂) / (aff normal offset i x₁ - aff normal offset i x₂) := by
      unfold lam; field_simp [hden.ne']; ring
    rw [this]
    exact div_pos (by linarith) hden
  let p : Fin 2 → ℝ := fun k => (1 - lam) * x₁ k + lam * x₂ k
  have haff_lin : ∀ j : Fin n,
      aff normal offset j p = (1 - lam) * aff normal offset j x₁ + lam * aff normal offset j x₂ := by
    intro j
    rw [aff_eq, aff_eq, aff_eq]
    simp only [p]
    ring
  have hpi : aff normal offset i p = 0 := by
    rw [haff_lin i]
    unfold lam
    field_simp [hden.ne']
    ring
  obtain ⟨t, hpt⟩ := eq_linePt_of_aff_zero normal offset hgp i hpi
  have hp_sign : ∀ j : Fin n, j ≠ i →
      (if c₁ j then 0 < aff normal offset j (linePt normal offset i t)
       else aff normal offset j (linePt normal offset i t) < 0) := by
    intro j hji
    rw [← hpt, haff_lin j]
    have h1j := hx₁ j
    have h2j := hx₂ j
    rw [← hother j hji] at h2j
    change if c₁ j then 0 < aff normal offset j x₁ else aff normal offset j x₁ < 0 at h1j
    change if c₁ j then 0 < aff normal offset j x₂ else aff normal offset j x₂ < 0 at h2j
    cases hc : c₁ j
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1j h2j ⊢
      nlinarith
    · simp only [hc, ↓reduceIte] at h1j h2j ⊢
      nlinarith
  have ht_ne : ∀ s : Fin (n - 1), tVal normal offset hgp i s ≠ t := by
    intro s heq
    have hji := crossLine_ne normal offset hgp i s
    have h0 : aff normal offset (crossLine normal offset hgp i s) (linePt normal offset i t) = 0 := by
      rw [← heq, ← interT_crossLine normal offset hgp i s]
      exact aff_linePt_interT normal offset hgp hji.symm
    have hs := hp_sign (crossLine normal offset hgp i s) hji
    cases hc : c₁ (crossLine normal offset hgp i s) <;> simp [hc, h0] at hs
  let Slt := Finset.univ.filter (fun s : Fin (n - 1) => tVal normal offset hgp i s < t)
  have hcard_lt : Slt.card < n := by
    have hle : Slt.card ≤ n - 1 := by
      calc Slt.card ≤ (Finset.univ : Finset (Fin (n - 1))).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = n - 1 := Fintype.card_fin _
    have hn1 : 1 ≤ n := Fin.pos i
    omega
  let r : Fin n := ⟨Slt.card, hcard_lt⟩
  have hSlt_eq : ∀ s : Fin (n - 1), tVal normal offset hgp i s < t ↔ s.val < r.val := by
    have hsm := tVal_strictMono normal offset hgp i
    have hdown : ∀ s₁ s₂ : Fin (n - 1), s₁ ≤ s₂ → s₂ ∈ Slt → s₁ ∈ Slt := by
      intro s₁ s₂ hle hs₂
      rw [Finset.mem_filter] at hs₂ ⊢
      exact ⟨Finset.mem_univ _, lt_of_le_of_lt (hsm.monotone hle) hs₂.2⟩
    intro s
    change tVal normal offset hgp i s < t ↔ s.val < Slt.card
    constructor
    · intro hlt
      have hsub : (Finset.univ.filter (fun x : Fin (n - 1) => x.val ≤ s.val)) ⊆ Slt := by
        intro x hx
        exact hdown x s (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      have hcard_le : (Finset.univ.filter (fun x : Fin (n - 1) => x.val ≤ s.val)).card = s.val + 1 := by
        have : (Finset.univ.filter (fun x : Fin (n - 1) => x.val ≤ s.val)) =
            (Finset.range (s.val + 1)).attach.image (fun x => ⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
            Finset.mem_range, Subtype.exists]
          constructor
          · intro hx; exact ⟨x.val, by omega, by simp⟩
          · rintro ⟨a, ha, rfl⟩; dsimp; omega
        rw [this, Finset.card_image_of_injective]
        · simp
        · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
      have := Finset.card_le_card hsub
      omega
    · intro hlt
      by_contra hnot
      have hsub : Slt ⊆ Finset.univ.filter (fun x : Fin (n - 1) => x.val < s.val) := by
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        have hle : tVal normal offset hgp i s ≤ tVal normal offset hgp i x :=
          hsm.monotone (show s ≤ x by change s.val ≤ x.val; omega)
        linarith
      have hcard_lt2 : (Finset.univ.filter (fun x : Fin (n - 1) => x.val < s.val)).card ≤ s.val := by
        have h1 : (Finset.univ.filter (fun x : Fin (n - 1) => x.val < s.val)).image Fin.val ⊆ Finset.range s.val := by
          intro a ha
          rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
        calc (Finset.univ.filter (fun x : Fin (n - 1) => x.val < s.val)).card
            = ((Finset.univ.filter (fun x : Fin (n - 1) => x.val < s.val)).image Fin.val).card :=
              (Finset.card_image_of_injective _ Fin.val_injective).symm
          _ ≤ (Finset.range s.val).card := Finset.card_le_card h1
          _ = s.val := Finset.card_range _
      have := Finset.card_le_card hsub
      omega
  have hc1_eq : c₁ = segChamber normal offset hgp i r true := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [hi1, segChamber]
    · simp only [segChamber, if_neg hji]
      have hsj := hp_sign j hji
      let s := crossIdx normal offset hgp i hji
      have h1 := aff_linePt_eq_det_mul normal offset hgp (Ne.symm hji) t
      have h2 := aff_linePt_eq_det_mul normal offset hgp (Ne.symm hji) (midT normal offset hgp i r)
      rw [← tVal_crossIdx normal offset hgp i hji] at h1 h2
      have hsame_iff : tVal normal offset hgp i s < t ↔ tVal normal offset hgp i s < midT normal offset hgp i r := by
        rw [hSlt_eq s, tVal_lt_midT_iff]
      have hne_t : tVal normal offset hgp i s ≠ t := ht_ne s
      have hne_m : midT normal offset hgp i r ≠ tVal normal offset hgp i s := by
        rw [tVal_crossIdx]; exact midT_ne_interT normal offset hgp i r hji
      have hprod : 0 < (t - tVal normal offset hgp i s) * (midT normal offset hgp i r - tVal normal offset hgp i s) := by
        by_cases hlt : tVal normal offset hgp i s < t
        · have hlt2 := hsame_iff.mp hlt; nlinarith
        · have hgt : t < tVal normal offset hgp i s := lt_of_le_of_ne (not_lt.mp hlt) hne_t.symm
          have hgt2 : midT normal offset hgp i r < tVal normal offset hgp i s :=
            lt_of_le_of_ne (not_lt.mp (fun h => hlt (hsame_iff.mpr h))) hne_m
          nlinarith
      have haff_prod : 0 < aff normal offset j (linePt normal offset i t) *
          aff normal offset j (linePt normal offset i (midT normal offset hgp i r)) := by
        rw [h1, h2]
        have hd2 : 0 < det2 normal i j ^ 2 := sq_pos_of_ne_zero (det2_ne_zero normal offset hgp (Ne.symm hji))
        have : (det2 normal i j * (t - tVal normal offset hgp i s)) *
            (det2 normal i j * (midT normal offset hgp i r - tVal normal offset hgp i s)) =
            det2 normal i j ^ 2 * ((t - tVal normal offset hgp i s) * (midT normal offset hgp i r - tVal normal offset hgp i s)) := by ring
        rw [this]
        exact mul_pos hd2 hprod
      cases hc : c₁ j
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hsj
        symm; rw [decide_eq_false_iff_not]; nlinarith
      · simp only [hc, ↓reduceIte] at hsj
        symm; rw [decide_eq_true_iff]; nlinarith
  refine ⟨r, hc1_eq, ?_⟩
  ext j
  by_cases hji : j = i
  · subst hji; simp [hi2, segChamber]
  · rw [← hother j hji, hc1_eq]; simp [segChamber, hji]

lemma gp_comp_inj {m : ℕ} (hgp : GeneralPosition normal offset)
    (e : Fin m → Fin n) (he : Function.Injective e) :
    GeneralPosition (fun k => normal (e k)) (fun k => offset (e k)) := by
  constructor
  · intro I hI
    have hcard : (I.image e).card ≤ 2 := by
      rw [Finset.card_image_of_injective I he]; exact hI
    have hli := hgp.1 (I.image e) hcard
    let f : {k : Fin m // k ∈ I} → {i : Fin n // i ∈ I.image e} :=
      fun k => ⟨e k.1, Finset.mem_image_of_mem e k.2⟩
    have hf : Function.Injective f := fun a b hab => Subtype.ext (he (congrArg Subtype.val hab))
    exact hli.comp f hf
  · intro I hI ⟨x, hx⟩
    have hcard : (I.image e).card = 2 + 1 := by
      rw [Finset.card_image_of_injective I he]; exact hI
    apply hgp.2 (I.image e) hcard
    refine ⟨x, fun i hi => ?_⟩
    rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩
    exact hx k hk

lemma chambers_card_le (n : ℕ) (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
    (hgp : GeneralPosition normal offset) :
    2 * (chambers normal offset).card ≤ n * n + n + 2 := by
  classical
  induction n with
  | zero =>
    have hle : (chambers normal offset).card ≤ (Finset.univ : Finset (Fin 0 → Bool)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    simp at hle
    omega
  | succ m ih =>
    let normal' : Fin m → Fin 2 → ℝ := fun k => normal k.castSucc
    let offset' : Fin m → ℝ := fun k => offset k.castSucc
    have hgp' : GeneralPosition normal' offset' :=
      gp_comp_inj normal offset hgp Fin.castSucc (Fin.castSucc_injective m)
    let π : (Fin (m + 1) → Bool) → (Fin m → Bool) := fun c k => c k.castSucc
    let C := chambers normal offset
    let C' := chambers normal' offset'
    have hmaps : ∀ c ∈ C, π c ∈ C' := by
      intro c hc
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hc).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, fun k => hx k.castSucc⟩
    let ext (b : Bool) (u : Fin m → Bool) : Fin (m + 1) → Bool :=
      Fin.snoc u b
    have hC_split : C.card = (C.filter (fun c => c (Fin.last m) = true)).card +
        (C.filter (fun c => c (Fin.last m) = false)).card := by
      rw [← Finset.card_filter_add_card_filter_not (s := C) (p := fun c => c (Fin.last m) = true)]
      congr 2; ext c; simp
    let A := (C.filter (fun c => c (Fin.last m) = true)).image π
    let B := (C.filter (fun c => c (Fin.last m) = false)).image π
    have hA_card : A.card = (C.filter (fun c => c (Fin.last m) = true)).card := by
      apply Finset.card_image_of_injOn
      intro c₁ hc₁ c₂ hc₂ hπ
      ext k
      refine Fin.lastCases ?_ (fun j => congrFun hπ j) k
      rw [(Finset.mem_filter.mp hc₁).2, (Finset.mem_filter.mp hc₂).2]
    have hB_card : B.card = (C.filter (fun c => c (Fin.last m) = false)).card := by
      apply Finset.card_image_of_injOn
      intro c₁ hc₁ c₂ hc₂ hπ
      ext k
      refine Fin.lastCases ?_ (fun j => congrFun hπ j) k
      rw [(Finset.mem_filter.mp hc₁).2, (Finset.mem_filter.mp hc₂).2]
    have hAB_sub : A ∪ B ⊆ C' := by
      intro u hu
      rcases Finset.mem_union.mp hu with hA | hB
      · rcases Finset.mem_image.mp hA with ⟨c, hc, rfl⟩
        exact hmaps c (Finset.mem_filter.mp hc).1
      · rcases Finset.mem_image.mp hB with ⟨c, hc, rfl⟩
        exact hmaps c (Finset.mem_filter.mp hc).1
    have hAB_inter : (A ∩ B).card ≤ m + 1 := by
      have hsub : A ∩ B ⊆ Finset.univ.image (fun r : Fin (m + 1) =>
          π (segChamber normal offset hgp (Fin.last m) r true)) := by
        intro u hu
        rcases Finset.mem_inter.mp hu with ⟨hA, hB⟩
        rcases Finset.mem_image.mp hA with ⟨c₁, hc₁, rfl⟩
        rcases Finset.mem_image.mp hB with ⟨c₂, hc₂, hπeq⟩
        have h1m := Finset.mem_filter.mp hc₁
        have h2m := Finset.mem_filter.mp hc₂
        have hoth : ∀ j : Fin (m + 1), j ≠ Fin.last m → c₁ j = c₂ j := by
          intro j hj
          obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
          exact (congrFun hπeq k).symm
        obtain ⟨r, hr1, _⟩ := adj_eq_segChamber normal offset hgp h1m.1 h2m.1 h1m.2 h2m.2 hoth
        exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, by rw [← hr1]⟩
      calc (A ∩ B).card
          ≤ (Finset.univ.image (fun r : Fin (m + 1) =>
              π (segChamber normal offset hgp (Fin.last m) r true))).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin (m + 1))).card := Finset.card_image_le
        _ = m + 1 := Fintype.card_fin _
    have hadd : A.card + B.card = (A ∪ B).card + (A ∩ B).card :=
      (Finset.card_union_add_card_inter A B).symm
    have hC'_le : 2 * C'.card ≤ m * m + m + 2 := ih normal' offset' hgp'
    have hU_le : (A ∪ B).card ≤ C'.card := Finset.card_le_card hAB_sub
    have hC_le : C.card ≤ C'.card + (m + 1) := by omega
    have hmul : (m + 1) * (m + 1) + (m + 1) + 2 = m * m + m + 2 + 2 * (m + 1) := by ring
    change 2 * C.card ≤ (m + 1) * (m + 1) + (m + 1) + 2
    omega

end LineIntervals

section ScoreAndDoubleCount

lemma exists_mem_Ioo_not_mem (a b : ℝ) (hab : a < b) (S : Finset ℝ) :
    ∃ t : ℝ, a < t ∧ t < b ∧ t ∉ S := by
  let f : Fin (S.card + 1) → ℝ := fun k => a + (b - a) / ((k.val : ℝ) + 2)
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ heq
    have h1 : (b - a) / ((k₁.val : ℝ) + 2) = (b - a) / ((k₂.val : ℝ) + 2) := by
      dsimp [f] at heq; linarith
    have hpos1 : (0 : ℝ) < (k₁.val : ℝ) + 2 := by positivity
    have hpos2 : (0 : ℝ) < (k₂.val : ℝ) + 2 := by positivity
    have hmul : (b - a) * ((k₂.val : ℝ) + 2) = (b - a) * ((k₁.val : ℝ) + 2) := by
      field_simp [hpos1.ne', hpos2.ne'] at h1
      linarith
    have hval : (k₂.val : ℝ) = (k₁.val : ℝ) := by
      have hba : b - a ≠ 0 := by linarith
      have := mul_left_cancel₀ hba hmul
      linarith
    exact Fin.ext (by exact_mod_cast hval.symm)
  have hnot_sub : ¬ (Finset.univ.image f ⊆ S) := by
    intro hsub
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin] at hle
    omega
  rw [Finset.not_subset] at hnot_sub
  rcases hnot_sub with ⟨t, ht_img, ht_not⟩
  rcases Finset.mem_image.mp ht_img with ⟨k, _, rfl⟩
  have hpos : (0 : ℝ) < (k.val : ℝ) + 2 := by positivity
  have hge2 : (2 : ℝ) ≤ (k.val : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k.val]
  refine ⟨f k, ?_, ?_, ht_not⟩
  · dsimp [f]; linarith [div_pos (sub_pos.mpr hab) hpos]
  · dsimp [f]
    have hlt : (b - a) / ((k.val : ℝ) + 2) < b - a := by
      rw [div_lt_iff₀ hpos]
      nlinarith
    linarith

def transitions {n : ℕ} (f : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun r : Fin (n - 1) =>
    f ⟨r.val, by omega⟩ ≠ f ⟨r.val + 1, by omega⟩)).card

def lineScore {n : ℕ} (hn : 2 ≤ n) (p q : Fin n → Bool) : ℕ :=
  transitions p + transitions q +
    (if p ⟨0, by omega⟩ ≠ q ⟨0, by omega⟩ then 1 else 0) +
    (if p ⟨n - 1, by omega⟩ ≠ q ⟨n - 1, by omega⟩ then 1 else 0)

lemma exists_transition_between {n : ℕ} (f : Fin n → Bool) {a b : Fin n}
    (hab : a.val ≤ b.val) (hne : f a ≠ f b) :
    ∃ r : Fin (n - 1), a.val ≤ r.val ∧ r.val < b.val ∧
      f ⟨r.val, by omega⟩ ≠ f ⟨r.val + 1, by omega⟩ := by
  suffices h : ∀ d : ℕ, ∀ a b : Fin n, b.val - a.val = d → a.val ≤ b.val → f a ≠ f b →
      ∃ r : Fin (n - 1), a.val ≤ r.val ∧ r.val < b.val ∧
        f ⟨r.val, by omega⟩ ≠ f ⟨r.val + 1, by omega⟩ from
    h (b.val - a.val) a b rfl hab hne
  intro d
  induction d with
  | zero =>
    intro a b hd hle hne
    have : a = b := Fin.ext (by omega)
    exact (hne (congrArg f this)).elim
  | succ d ih =>
    intro a b hd hle hne
    have ha1 : a.val + 1 < n := by omega
    let a' : Fin n := ⟨a.val + 1, ha1⟩
    by_cases hstep : f a ≠ f a'
    · exact ⟨⟨a.val, by omega⟩, le_rfl, by dsimp; omega, hstep⟩
    · push Not at hstep
      have hne' : f a' ≠ f b := by rwa [← hstep]
      obtain ⟨r, hr1, hr2, hr3⟩ := ih a' b (by dsimp [a']; omega) (by dsimp [a']; omega) hne'
      exact ⟨r, by dsimp [a'] at hr1; omega, hr2, hr3⟩

lemma transitions_pos_of_ne {n : ℕ} (f : Fin n → Bool) {a b : Fin n} (hne : f a ≠ f b) :
    1 ≤ transitions f := by
  rcases le_total a.val b.val with hle | hle
  · obtain ⟨r, _, _, hr⟩ := exists_transition_between f hle hne
    exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  · obtain ⟨r, _, _, hr⟩ := exists_transition_between f hle hne.symm
    exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩

lemma transitions_ge_two {n : ℕ} (f : Fin n → Bool) {a b c : Fin n}
    (hab : a.val ≤ b.val) (hbc : b.val ≤ c.val) (h1 : f a ≠ f b) (h2 : f b ≠ f c) :
    2 ≤ transitions f := by
  obtain ⟨r₁, _, hr1b, hne1⟩ := exists_transition_between f hab h1
  obtain ⟨r₂, hr2b, _, hne2⟩ := exists_transition_between f hbc h2
  have hne : r₁ ≠ r₂ := fun h => by subst h; omega
  have hsub : ({r₁, r₂} : Finset (Fin (n - 1))) ⊆
      Finset.univ.filter (fun r : Fin (n - 1) =>
        f ⟨r.val, by omega⟩ ≠ f ⟨r.val + 1, by omega⟩) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne2⟩
  calc 2 = ({r₁, r₂} : Finset (Fin (n - 1))).card := (Finset.card_pair hne).symm
    _ ≤ transitions f := Finset.card_le_card hsub

lemma lineScore_ge_two {n : ℕ} (hn : 2 ≤ n) (p q : Fin n → Bool)
    (hI : ∃ r : Fin n, p r = true ∧ q r = true)
    (hnot : ∃ r : Fin n, ¬ (p r = true ∧ q r = true)) :
    2 ≤ lineScore hn p q := by
  obtain ⟨rI, hpI, hqI⟩ := hI
  by_cases hE : ∃ r : Fin n, p r = false ∧ q r = false
  · obtain ⟨rE, hpE, hqE⟩ := hE
    have hp1 : 1 ≤ transitions p := transitions_pos_of_ne p (a := rI) (b := rE) (by rw [hpI, hpE]; decide)
    have hq1 : 1 ≤ transitions q := transitions_pos_of_ne q (a := rI) (b := rE) (by rw [hqI, hqE]; decide)
    unfold lineScore
    omega
  · push Not at hE
    have hnoE : ∀ r : Fin n, p r = true ∨ q r = true := by
      intro r
      cases hp : p r
      · right; cases hq : q r
        · exact (hE r hp hq).elim
        · rfl
      · left; rfl
    let z0 : Fin n := ⟨0, by omega⟩
    let z1 : Fin n := ⟨n - 1, by omega⟩
    by_cases he0 : p z0 ≠ q z0
    · have htr : 1 ≤ transitions p + transitions q := by
        cases hp0 : p z0
        · have := transitions_pos_of_ne p (show p z0 ≠ p rI by rw [hp0, hpI]; decide); omega
        · have hq0 : q z0 = false := by
            cases hq : q z0
            · rfl
            · exact (he0 (by rw [hp0, hq])).elim
          have := transitions_pos_of_ne q (show q z0 ≠ q rI by rw [hq0, hqI]; decide); omega
      unfold lineScore
      rw [if_pos he0]
      omega
    · by_cases he1 : p z1 ≠ q z1
      · have htr : 1 ≤ transitions p + transitions q := by
          cases hp1 : p z1
          · have := transitions_pos_of_ne p (show p z1 ≠ p rI by rw [hp1, hpI]; decide); omega
          · have hq1 : q z1 = false := by
              cases hq : q z1
              · rfl
              · exact (he1 (by rw [hp1, hq])).elim
            have := transitions_pos_of_ne q (show q z1 ≠ q rI by rw [hq1, hqI]; decide); omega
        unfold lineScore
        rw [if_pos he1]
        omega
      · push Not at he0 he1
        have hp0 : p z0 = true := by
          rcases hnoE z0 with h | h
          · exact h
          · rw [he0, h]
        have hq0 : q z0 = true := by rw [← he0, hp0]
        have hp1 : p z1 = true := by
          rcases hnoE z1 with h | h
          · exact h
          · rw [he1, h]
        have hq1 : q z1 = true := by rw [← he1, hp1]
        obtain ⟨r0, hr0⟩ := hnot
        by_cases hpr0 : p r0 = false
        · have h2 : 2 ≤ transitions p := transitions_ge_two p
            (show z0.val ≤ r0.val by dsimp [z0]; omega)
            (show r0.val ≤ z1.val by dsimp [z1]; omega)
            (by rw [hp0, hpr0]; decide) (by rw [hpr0, hp1]; decide)
          unfold lineScore; omega
        · have hqr0 : q r0 = false := by
            cases hq : q r0
            · rfl
            · exfalso; apply hr0
              cases hp : p r0
              · exact (hpr0 hp).elim
              · exact ⟨rfl, hq⟩
          have h2 : 2 ≤ transitions q := transitions_ge_two q
            (show z0.val ≤ r0.val by dsimp [z0]; omega)
            (show r0.val ≤ z1.val by dsimp [z1]; omega)
            (by rw [hq0, hqr0]; decide) (by rw [hqr0, hq1]; decide)
          unfold lineScore; omega

lemma lineScore_eq_zero_const {n : ℕ} (hn : 2 ≤ n) (p q : Fin n → Bool)
    (h0 : lineScore hn p q = 0) :
    (∀ r : Fin n, p r = p ⟨0, by omega⟩) ∧
    (∀ r : Fin n, q r = p ⟨0, by omega⟩) := by
  unfold lineScore at h0
  have htp : transitions p = 0 := by omega
  have htq : transitions q = 0 := by omega
  have hpq : p ⟨0, by omega⟩ = q ⟨0, by omega⟩ := by
    by_contra hne
    rw [if_pos hne] at h0
    omega
  constructor
  · intro r
    by_contra hne
    have := transitions_pos_of_ne p hne
    omega
  · intro r
    rw [hpq]
    by_contra hne
    have := transitions_pos_of_ne q hne
    omega

section DoubleCounting

variable {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
variable (hgp : GeneralPosition normal offset)

lemma aff_midT_same_sign_as_interT (i : Fin n) (r : Fin (n - 1)) (step : Fin n)
    (hstep : step.val = r.val ∨ step.val = r.val + 1)
    {k : Fin n} (hki : k ≠ i) (hkj : k ≠ crossLine normal offset hgp i r) :
    0 < aff normal offset k (linePt normal offset i (midT normal offset hgp i step)) ↔
      0 < aff normal offset k (linePt normal offset i (tVal normal offset hgp i r)) := by
  let s := crossIdx normal offset hgp i hki
  have hsr : s ≠ r := by
    intro heq
    apply hkj
    rw [← heq, crossLine_crossIdx]
  have hlt_iff : tVal normal offset hgp i s < midT normal offset hgp i step ↔
      tVal normal offset hgp i s < tVal normal offset hgp i r := by
    rw [tVal_lt_midT_iff, (tVal_strictMono normal offset hgp i).lt_iff_lt]
    change s.val < step.val ↔ s.val < r.val
    have : s.val ≠ r.val := Fin.val_ne_of_ne hsr
    rcases hstep with h | h <;> omega
  have h1 := aff_linePt_eq_det_mul normal offset hgp (Ne.symm hki) (midT normal offset hgp i step)
  have h2 := aff_linePt_eq_det_mul normal offset hgp (Ne.symm hki) (tVal normal offset hgp i r)
  rw [← tVal_crossIdx normal offset hgp i hki] at h1 h2
  have hne1 : midT normal offset hgp i step ≠ tVal normal offset hgp i s := by
    rw [tVal_crossIdx]; exact midT_ne_interT normal offset hgp i step hki
  have hne2 : tVal normal offset hgp i r ≠ tVal normal offset hgp i s :=
    fun h => hsr ((tVal_strictMono normal offset hgp i).injective h).symm
  have hd : det2 normal i k ≠ 0 := det2_ne_zero normal offset hgp (Ne.symm hki)
  rw [h1, h2]
  rcases lt_or_gt_of_ne hd with hdneg | hdpos
  · constructor
    · intro h
      have hm : midT normal offset hgp i step < tVal normal offset hgp i s := by nlinarith
      have hr : tVal normal offset hgp i r < tVal normal offset hgp i s :=
        lt_of_le_of_ne (not_lt.mp (fun hlt => by linarith [hlt_iff.mpr hlt])) hne2
      nlinarith
    · intro h
      have hr : tVal normal offset hgp i r < tVal normal offset hgp i s := by nlinarith
      have hm : midT normal offset hgp i step < tVal normal offset hgp i s :=
        lt_of_le_of_ne (not_lt.mp (fun hlt => by linarith [hlt_iff.mp hlt])) hne1
      nlinarith
  · constructor
    · intro h
      have hm : tVal normal offset hgp i s < midT normal offset hgp i step := by nlinarith
      have hr : tVal normal offset hgp i s < tVal normal offset hgp i r := hlt_iff.mp hm
      nlinarith
    · intro h
      have hr : tVal normal offset hgp i s < tVal normal offset hgp i r := by nlinarith
      have hm : tVal normal offset hgp i s < midT normal offset hgp i step := hlt_iff.mpr hr
      nlinarith

lemma segChamber_cross_pair (i : Fin n) (r : Fin (n - 1)) (b : Bool) :
    let j := crossLine normal offset hgp i r
    let hji : j ≠ i := crossLine_ne normal offset hgp i r
    let s := crossIdx normal offset hgp j (Ne.symm hji)
    let s' : Fin n :=
      if segChamber normal offset hgp j ⟨s.val, by omega⟩ true i = b
      then ⟨s.val, by omega⟩ else ⟨s.val + 1, by omega⟩
    ({segChamber normal offset hgp i ⟨r.val, by omega⟩ b,
      segChamber normal offset hgp i ⟨r.val + 1, by omega⟩ b} : Set (Fin n → Bool)) =
    {segChamber normal offset hgp j s' true, segChamber normal offset hgp j s' false} ∧
    segChamber normal offset hgp j s' true i = b := by
  intro j hji s s'
  have hjs_opp : segChamber normal offset hgp j ⟨s.val, by omega⟩ true i ≠
      segChamber normal offset hgp j ⟨s.val + 1, by omega⟩ true i := by
    intro heq
    have hiff := (segChamber_other_eq_iff normal offset hgp j ⟨s.val, by omega⟩
      ⟨s.val + 1, by omega⟩ true true (Ne.symm hji)).mp heq
    change (s.val < s.val ↔ s.val < s.val + 1) at hiff
    omega
  have hs'_sign : segChamber normal offset hgp j s' true i = b := by
    dsimp only [s']
    split_ifs with h
    · exact h
    · cases hb : b <;> cases h0 : segChamber normal offset hgp j ⟨s.val, by omega⟩ true i <;>
        cases h1 : segChamber normal offset hgp j ⟨s.val + 1, by omega⟩ true i <;>
        simp_all
  have hs'_step : s'.val = s.val ∨ s'.val = s.val + 1 := by
    dsimp only [s']; split_ifs <;> simp
  have hpt_eq : linePt normal offset i (tVal normal offset hgp i r) =
      linePt normal offset j (tVal normal offset hgp j s) := by
    rw [← interT_crossLine normal offset hgp i r, tVal_crossIdx]
    exact linePt_interT_symm normal offset hgp (Ne.symm hji)
  have hagree_k : ∀ (step : Fin n) (hst : step.val = r.val ∨ step.val = r.val + 1) (bj : Bool)
      (k : Fin n), k ≠ j →
      segChamber normal offset hgp i step b k = segChamber normal offset hgp j s' bj k := by
    intro step hst bj k hkj
    by_cases hki : k = i
    · subst hki
      rw [segChamber_self]
      have : segChamber normal offset hgp j s' bj k = segChamber normal offset hgp j s' true k := by
        simp [segChamber, Ne.symm hji]
      rw [this, hs'_sign]
    · simp only [segChamber, if_neg hki, if_neg hkj, decide_eq_decide]
      rw [aff_midT_same_sign_as_interT normal offset hgp i r step hst hki hkj, hpt_eq]
      have hne_cross : k ≠ crossLine normal offset hgp j s := by
        rwa [crossLine_crossIdx]
      exact (aff_midT_same_sign_as_interT normal offset hgp j s s' hs'_step hkj hne_cross).symm
  have hu_opp : segChamber normal offset hgp i ⟨r.val, by omega⟩ b j ≠
      segChamber normal offset hgp i ⟨r.val + 1, by omega⟩ b j := by
    intro heq
    have hiff := (segChamber_other_eq_iff normal offset hgp i ⟨r.val, by omega⟩
      ⟨r.val + 1, by omega⟩ b b hji).mp heq
    rw [crossIdx_crossLine] at hiff
    change (r.val < r.val ↔ r.val < r.val + 1) at hiff
    omega
  refine ⟨?_, hs'_sign⟩
  cases h0 : segChamber normal offset hgp i ⟨r.val, by omega⟩ b j
  · have h1 : segChamber normal offset hgp i ⟨r.val + 1, by omega⟩ b j = true := by
      cases hv : segChamber normal offset hgp i ⟨r.val + 1, by omega⟩ b j
      · exact (hu_opp (by rw [h0, hv])).elim
      · rfl
    have eq0 : segChamber normal offset hgp i ⟨r.val, by omega⟩ b =
        segChamber normal offset hgp j s' false := by
      ext k; by_cases hkj : k = j
      · subst hkj; rw [h0, segChamber_self]
      · exact hagree_k ⟨r.val, by omega⟩ (Or.inl rfl) false k hkj
    have eq1 : segChamber normal offset hgp i ⟨r.val + 1, by omega⟩ b =
        segChamber normal offset hgp j s' true := by
      ext k; by_cases hkj : k = j
      · subst hkj; rw [h1, segChamber_self]
      · exact hagree_k ⟨r.val + 1, by omega⟩ (Or.inr rfl) true k hkj
    rw [eq0, eq1, Set.pair_comm]
  · have h1 : segChamber normal offset hgp i ⟨r.val + 1, by omega⟩ b j = false := by
      cases hv : segChamber normal offset hgp i ⟨r.val + 1, by omega⟩ b j
      · rfl
      · exact (hu_opp (by rw [h0, hv])).elim
    have eq0 : segChamber normal offset hgp i ⟨r.val, by omega⟩ b =
        segChamber normal offset hgp j s' true := by
      ext k; by_cases hkj : k = j
      · subst hkj; rw [h0, segChamber_self]
      · exact hagree_k ⟨r.val, by omega⟩ (Or.inl rfl) true k hkj
    have eq1 : segChamber normal offset hgp i ⟨r.val + 1, by omega⟩ b =
        segChamber normal offset hgp j s' false := by
      ext k; by_cases hkj : k = j
      · subst hkj; rw [h1, segChamber_self]
      · exact hagree_k ⟨r.val + 1, by omega⟩ (Or.inr rfl) false k hkj
    rw [eq0, eq1]

noncomputable def inSeg (T : Finset (Fin n → Bool)) (i r : Fin n) (b : Bool) : Bool :=
  by classical exact decide (segChamber normal offset hgp i r b ∈ T)

noncomputable def scoreLine (hn : 2 ≤ n) (T : Finset (Fin n → Bool)) (i : Fin n) : ℕ :=
  lineScore hn (fun r => inSeg normal offset hgp T i r true)
    (fun r => inSeg normal offset hgp T i r false)

lemma boundaryCard_eq_bdrySegs (T : Finset (Fin n → Bool)) (hT : T ⊆ chambers normal offset) :
    boundaryCard (chambers normal offset) T =
      ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p =>
        inSeg normal offset hgp T p.1 p.2 true ≠ inSeg normal offset hgp T p.1 p.2 false)).card := by
  classical
  unfold boundaryCard
  symm
  refine Finset.card_bij
    (fun p _ =>
      if segChamber normal offset hgp p.1 p.2 true ∈ T
      then (segChamber normal offset hgp p.1 p.2 true, segChamber normal offset hgp p.1 p.2 false)
      else (segChamber normal offset hgp p.1 p.2 false, segChamber normal offset hgp p.1 p.2 true))
    ?_ ?_ ?_
  · intro p hp
    have hne := (Finset.mem_filter.mp hp).2
    simp only [inSeg, ne_eq, decide_eq_decide] at hne
    rw [Finset.mem_filter]
    split_ifs with hmem
    · have hnot : segChamber normal offset hgp p.1 p.2 false ∉ T := fun h => hne (iff_of_true hmem h)
      refine ⟨Finset.mem_product.mpr ⟨hmem, Finset.mem_sdiff.mpr ⟨segChamber_mem normal offset hgp p.1 p.2 false, hnot⟩⟩, ?_⟩
      simpa using segChamber_diff_only normal offset hgp p.1 p.2 true
    · have hmem2 : segChamber normal offset hgp p.1 p.2 false ∈ T := by
        by_contra hnot; exact hne (iff_of_false hmem hnot)
      refine ⟨Finset.mem_product.mpr ⟨hmem2, Finset.mem_sdiff.mpr ⟨segChamber_mem normal offset hgp p.1 p.2 true, hmem⟩⟩, ?_⟩
      simpa using segChamber_diff_only normal offset hgp p.1 p.2 false
  · intro p₁ hp₁ p₂ hp₂ heq
    have huniq : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)),
        ∀ j : Fin n,
          (if segChamber normal offset hgp p.1 p.2 true ∈ T
            then (segChamber normal offset hgp p.1 p.2 true, segChamber normal offset hgp p.1 p.2 false)
            else (segChamber normal offset hgp p.1 p.2 false, segChamber normal offset hgp p.1 p.2 true)).1 j ≠
          (if segChamber normal offset hgp p.1 p.2 true ∈ T
            then (segChamber normal offset hgp p.1 p.2 true, segChamber normal offset hgp p.1 p.2 false)
            else (segChamber normal offset hgp p.1 p.2 false, segChamber normal offset hgp p.1 p.2 true)).2 j →
          j = p.1 := by
      intro p _ j hj
      split_ifs at hj
      · exact (segChamber_diff_only normal offset hgp p.1 p.2 true).unique hj (by simp [segChamber])
      · exact (segChamber_diff_only normal offset hgp p.1 p.2 false).unique hj (by simp [segChamber])
    have hp1_diff : (if segChamber normal offset hgp p₁.1 p₁.2 true ∈ T
        then (segChamber normal offset hgp p₁.1 p₁.2 true, segChamber normal offset hgp p₁.1 p₁.2 false)
        else (segChamber normal offset hgp p₁.1 p₁.2 false, segChamber normal offset hgp p₁.1 p₁.2 true)).1 p₁.1 ≠
        (if segChamber normal offset hgp p₁.1 p₁.2 true ∈ T
        then (segChamber normal offset hgp p₁.1 p₁.2 true, segChamber normal offset hgp p₁.1 p₁.2 false)
        else (segChamber normal offset hgp p₁.1 p₁.2 false, segChamber normal offset hgp p₁.1 p₁.2 true)).2 p₁.1 := by
      split_ifs <;> simp [segChamber]
    have h1eq : p₁.1 = p₂.1 := huniq p₂ (Finset.mem_univ _) p₁.1 (heq ▸ hp1_diff)
    rcases p₁ with ⟨i₁, r₁⟩; rcases p₂ with ⟨i₂, r₂⟩
    dsimp only at h1eq; subst h1eq
    dsimp only at heq
    have hset : ({segChamber normal offset hgp i₁ r₁ true, segChamber normal offset hgp i₁ r₁ false} : Set (Fin n → Bool)) =
        {segChamber normal offset hgp i₁ r₂ true, segChamber normal offset hgp i₁ r₂ false} := by
      split_ifs at heq
      · rcases Prod.mk.inj heq with ⟨e1, e2⟩; rw [e1, e2]
      · rcases Prod.mk.inj heq with ⟨e1, e2⟩; rw [e1, e2, Set.pair_comm]
      · rcases Prod.mk.inj heq with ⟨e1, e2⟩; rw [e1, e2, Set.pair_comm]
      · rcases Prod.mk.inj heq with ⟨e1, e2⟩; rw [e1, e2]
    have hmem_t : segChamber normal offset hgp i₁ r₁ true ∈
        ({segChamber normal offset hgp i₁ r₂ true, segChamber normal offset hgp i₁ r₂ false} : Set (Fin n → Bool)) := by
      rw [← hset]; simp
    rcases hmem_t with h | h
    · have := segChamber_inj normal offset hgp i₁ (a₁ := (r₁, true)) (a₂ := (r₂, true)) h
      exact Prod.ext rfl (congrArg Prod.fst this)
    · have := congrFun h i₁; simp [segChamber] at this
  · intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hprod, ⟨i, hi_ne, hi_uniq⟩⟩
    rcases Finset.mem_product.mp hprod with ⟨hq1, hq2⟩
    rcases Finset.mem_sdiff.mp hq2 with ⟨hq2_ch, hq2_not⟩
    have hq1_ch : q.1 ∈ chambers normal offset := hT hq1
    have hother : ∀ j : Fin n, j ≠ i → q.1 j = q.2 j := by
      intro j hji; by_contra hne; exact hji (hi_uniq j hne)
    cases h1i : q.1 i
    · have h2i : q.2 i = true := by
        cases h2 : q.2 i
        · exact (hi_ne (by rw [h1i, h2])).elim
        · rfl
      obtain ⟨r, hr2, hr1⟩ := adj_eq_segChamber normal offset hgp hq2_ch hq1_ch h2i h1i
        (fun j hji => (hother j hji).symm)
      refine ⟨(i, r), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [inSeg, ne_eq, decide_eq_decide]
        rw [← hr1, ← hr2]
        exact fun h => hq2_not (h.mpr hq1)
      · dsimp only
        rw [← hr2, ← hr1, if_neg hq2_not]
    · have h2i : q.2 i = false := by
        cases h2 : q.2 i
        · rfl
        · exact (hi_ne (by rw [h1i, h2])).elim
      obtain ⟨r, hr1, hr2⟩ := adj_eq_segChamber normal offset hgp hq1_ch hq2_ch h1i h2i hother
      refine ⟨(i, r), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [inSeg, ne_eq, decide_eq_decide]
        rw [← hr1, ← hr2]
        exact fun h => hq2_not (h.mp hq1)
      · dsimp only
        rw [← hr1, ← hr2, if_pos hq1]

lemma sum_scoreLine_le_two_mul_boundary (hn : 2 ≤ n) (T : Finset (Fin n → Bool))
    (hT : T ⊆ chambers normal offset) :
    ∑ i : Fin n, scoreLine normal offset hgp hn T i ≤ 2 * boundaryCard (chambers normal offset) T := by
  classical
  let BdrySegs : Finset (Fin n × Fin n) :=
    Finset.univ.filter (fun p =>
      inSeg normal offset hgp T p.1 p.2 true ≠ inSeg normal offset hgp T p.1 p.2 false)
  let BdryEnds : Finset ((Fin n × Fin n) × Bool) := BdrySegs ×ˢ (Finset.univ : Finset Bool)
  have hBdryEnds_card : BdryEnds.card = 2 * boundaryCard (chambers normal offset) T := by
    rw [boundaryCard_eq_bdrySegs normal offset hgp T hT]
    simp only [BdryEnds, BdrySegs, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
  let CrossTags : Finset (Fin n × Fin (n - 1) × Bool) :=
    Finset.univ.filter (fun x =>
      inSeg normal offset hgp T x.1 ⟨x.2.1.val, by omega⟩ x.2.2 ≠
      inSeg normal offset hgp T x.1 ⟨x.2.1.val + 1, by omega⟩ x.2.2)
  let RayTags : Finset (Fin n × Bool) :=
    Finset.univ.filter (fun x =>
      inSeg normal offset hgp T x.1 (if x.2 then ⟨0, by omega⟩ else ⟨n - 1, by omega⟩) true ≠
      inSeg normal offset hgp T x.1 (if x.2 then ⟨0, by omega⟩ else ⟨n - 1, by omega⟩) false)
  let AllTags : Finset ((Fin n × Fin (n - 1) × Bool) ⊕ (Fin n × Bool)) :=
    CrossTags.disjSum RayTags
  have hCross_card : CrossTags.card =
      ∑ i : Fin n, (transitions (fun r => inSeg normal offset hgp T i r true) +
        transitions (fun r => inSeg normal offset hgp T i r false)) := by
    dsimp only [CrossTags]
    rw [Finset.card_filter]
    have hprod : (Finset.univ : Finset (Fin n × Fin (n - 1) × Bool)) =
        (Finset.univ : Finset (Fin n)) ×ˢ ((Finset.univ : Finset (Fin (n - 1))) ×ˢ (Finset.univ : Finset Bool)) := by
      ext ⟨a, b, c⟩; simp
    rw [hprod, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_product, Finset.sum_comm]
    simp only [Fintype.sum_bool, transitions, Finset.card_filter]
  have hRay_card : RayTags.card =
      ∑ i : Fin n,
        ((if inSeg normal offset hgp T i ⟨0, by omega⟩ true ≠ inSeg normal offset hgp T i ⟨0, by omega⟩ false then 1 else 0) +
         (if inSeg normal offset hgp T i ⟨n - 1, by omega⟩ true ≠ inSeg normal offset hgp T i ⟨n - 1, by omega⟩ false then 1 else 0)) := by
    dsimp only [RayTags]
    rw [Finset.card_filter]
    have hprod : (Finset.univ : Finset (Fin n × Bool)) =
        (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset Bool) := by
      ext ⟨a, b⟩; simp
    rw [hprod, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  have hAll_card : AllTags.card = ∑ i : Fin n, scoreLine normal offset hgp hn T i := by
    rw [Finset.card_disjSum, hCross_card, hRay_card, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold scoreLine lineScore
    dsimp only
    omega
  rw [← hAll_card, ← hBdryEnds_card]
  let f : (Fin n × Fin (n - 1) × Bool) ⊕ (Fin n × Bool) → (Fin n × Fin n) × Bool
    | Sum.inl (i, r, b) =>
        let j := crossLine normal offset hgp i r
        let hji : j ≠ i := crossLine_ne normal offset hgp i r
        let s := crossIdx normal offset hgp j (Ne.symm hji)
        if segChamber normal offset hgp j ⟨s.val, by omega⟩ true i = b
        then ((j, ⟨s.val, by omega⟩), true)
        else ((j, ⟨s.val + 1, by omega⟩), false)
    | Sum.inr (i, dir) =>
        if dir then ((i, ⟨0, by omega⟩), false) else ((i, ⟨n - 1, by omega⟩), true)
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro x hx
    rcases x with ⟨i, r, b⟩ | ⟨i, dir⟩
    · have hmem := (Finset.mem_filter.mp (Finset.inl_mem_disjSum.mp hx)).2
      let j := crossLine normal offset hgp i r
      let hji : j ≠ i := crossLine_ne normal offset hgp i r
      let s := crossIdx normal offset hgp j (Ne.symm hji)
      let s' : Fin n :=
        if segChamber normal offset hgp j ⟨s.val, by omega⟩ true i = b
        then ⟨s.val, by omega⟩ else ⟨s.val + 1, by omega⟩
      have hpair := (segChamber_cross_pair normal offset hgp i r b).1
      have hdiff : inSeg normal offset hgp T j s' true ≠ inSeg normal offset hgp T j s' false := by
        intro heq
        simp only [inSeg, ne_eq, decide_eq_decide] at hmem heq
        have h1 : segChamber normal offset hgp i ⟨r.val, by omega⟩ b ∈
            ({segChamber normal offset hgp j s' true, segChamber normal offset hgp j s' false} : Set (Fin n → Bool)) := by
          rw [← hpair]; simp
        have h2 : segChamber normal offset hgp i ⟨r.val + 1, by omega⟩ b ∈
            ({segChamber normal offset hgp j s' true, segChamber normal offset hgp j s' false} : Set (Fin n → Bool)) := by
          rw [← hpair]; simp
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact hmem (by rw [h1, h2])
        · exact hmem (by rw [h1, h2]; exact heq)
        · exact hmem (by rw [h1, h2]; exact heq.symm)
        · exact hmem (by rw [h1, h2])
      dsimp only [f]
      split_ifs with hs0
      · have hs'_eq : s' = ⟨s.val, by omega⟩ := by dsimp only [s']; rw [if_pos hs0]
        rw [hs'_eq] at hdiff
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiff⟩, Finset.mem_univ _⟩
      · have hs'_eq : s' = ⟨s.val + 1, by omega⟩ := by dsimp only [s']; rw [if_neg hs0]
        rw [hs'_eq] at hdiff
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiff⟩, Finset.mem_univ _⟩
    · have hmem := (Finset.mem_filter.mp (Finset.inr_mem_disjSum.mp hx)).2
      dsimp only [f]
      cases dir
      · simp only [Bool.false_eq_true, ↓reduceIte] at hmem ⊢
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, Finset.mem_univ _⟩
      · simp only [↓reduceIte] at hmem ⊢
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩, Finset.mem_univ _⟩
  · intro x₁ _ x₂ _ heq
    rcases x₁ with ⟨i₁, r₁, b₁⟩ | ⟨i₁, dir₁⟩ <;> rcases x₂ with ⟨i₂, r₂, b₂⟩ | ⟨i₂, dir₂⟩
    · dsimp only [f] at heq
      let j₁ := crossLine normal offset hgp i₁ r₁
      let hji₁ : j₁ ≠ i₁ := crossLine_ne normal offset hgp i₁ r₁
      let s₁ := crossIdx normal offset hgp j₁ (Ne.symm hji₁)
      let j₂ := crossLine normal offset hgp i₂ r₂
      let hji₂ : j₂ ≠ i₂ := crossLine_ne normal offset hgp i₂ r₂
      let s₂ := crossIdx normal offset hgp j₂ (Ne.symm hji₂)
      have hsign1 := (segChamber_cross_pair normal offset hgp i₁ r₁ b₁).2
      have hsign2 := (segChamber_cross_pair normal offset hgp i₂ r₂ b₂).2
      split_ifs at heq with hc1 hc2 hc2
      · rcases Prod.mk.inj heq with ⟨hp, _⟩
        rcases Prod.mk.inj hp with ⟨hj_eq, hs_eq⟩
        have hj : j₁ = j₂ := hj_eq
        have hs_val : s₁.val = s₂.val := congrArg (Fin.val (n := n)) hs_eq
        have hi : i₁ = i₂ := by
          have h1 : i₁ = crossLine normal offset hgp j₁ s₁ := (crossLine_crossIdx normal offset hgp j₁ (Ne.symm hji₁)).symm
          have h2 : i₂ = crossLine normal offset hgp j₂ s₂ := (crossLine_crossIdx normal offset hgp j₂ (Ne.symm hji₂)).symm
          rw [h1, h2]
          have : s₁ = s₂ := Fin.ext hs_val
          rw [hj, this]
        subst hi
        have hr : r₁ = r₂ := by
          rw [← crossIdx_crossLine normal offset hgp i₁ r₁, ← crossIdx_crossLine normal offset hgp i₁ r₂]
          congr 1
        subst hr
        have hb : b₁ = b₂ := by
          rw [← hc1, ← hc2]
        rw [hb]
      · cases congrArg Prod.snd heq
      · cases congrArg Prod.snd heq
      · rcases Prod.mk.inj heq with ⟨hp, _⟩
        rcases Prod.mk.inj hp with ⟨hj_eq, hs_eq⟩
        have hj : j₁ = j₂ := hj_eq
        have hs_val : s₁.val = s₂.val := by
          have h := congrArg (Fin.val (n := n)) hs_eq
          change s₁.val + 1 = s₂.val + 1 at h
          omega
        have hi : i₁ = i₂ := by
          have h1 : i₁ = crossLine normal offset hgp j₁ s₁ := (crossLine_crossIdx normal offset hgp j₁ (Ne.symm hji₁)).symm
          have h2 : i₂ = crossLine normal offset hgp j₂ s₂ := (crossLine_crossIdx normal offset hgp j₂ (Ne.symm hji₂)).symm
          rw [h1, h2]
          have : s₁ = s₂ := Fin.ext hs_val
          rw [hj, this]
        subst hi
        have hr : r₁ = r₂ := by
          rw [← crossIdx_crossLine normal offset hgp i₁ r₁, ← crossIdx_crossLine normal offset hgp i₁ r₂]
          congr 1
        subst hr
        have hsb1 : segChamber normal offset hgp j₁ ⟨s₁.val + 1, by omega⟩ true i₁ = b₁ := by
          simpa [j₁, s₁, hc1] using hsign1
        have hsb2 : segChamber normal offset hgp j₁ ⟨s₁.val + 1, by omega⟩ true i₁ = b₂ := by
          simpa [j₂, s₂, hc2] using hsign2
        rw [← hsb1, hsb2]
    · exfalso
      dsimp only [f] at heq
      split_ifs at heq with hc1 hdir2 hdir2
      · cases congrArg Prod.snd heq
      · have hs_eq := congrArg (fun p => p.1.2.val) heq
        dsimp only at hs_eq
        have := (crossIdx normal offset hgp (crossLine normal offset hgp i₁ r₁)
          (Ne.symm (crossLine_ne normal offset hgp i₁ r₁))).isLt
        omega
      · have hs_eq := congrArg (fun p => p.1.2.val) heq
        dsimp only at hs_eq
        omega
      · cases congrArg Prod.snd heq
    · exfalso
      dsimp only [f] at heq
      split_ifs at heq with hdir1 hc2 hc2
      · cases congrArg Prod.snd heq
      · have hs_eq := congrArg (fun p => p.1.2.val) heq
        dsimp only at hs_eq
        omega
      · have hs_eq := congrArg (fun p => p.1.2.val) heq
        dsimp only at hs_eq
        have := (crossIdx normal offset hgp (crossLine normal offset hgp i₂ r₂)
          (Ne.symm (crossLine_ne normal offset hgp i₂ r₂))).isLt
        omega
      · cases congrArg Prod.snd heq
    · dsimp only [f] at heq
      cases dir₁ <;> cases dir₂
      · simp only [Bool.false_eq_true, ↓reduceIte] at heq
        have hi : i₁ = i₂ := congrArg (fun p => p.1.1) heq
        rw [hi]
      · simp only [Bool.false_eq_true, ↓reduceIte] at heq
        cases congrArg Prod.snd heq
      · simp only [Bool.false_eq_true, ↓reduceIte] at heq
        cases congrArg Prod.snd heq
      · simp only [↓reduceIte] at heq
        have hi : i₁ = i₂ := congrArg (fun p => p.1.1) heq
        rw [hi]

lemma not_both_allI (S : Finset (Fin n → Bool)) (i j : Fin n)
    (hI : ∀ r : Fin n, segChamber normal offset hgp i r true ∈ S ∧
      segChamber normal offset hgp i r false ∈ S)
    (hE : ∀ r : Fin n, segChamber normal offset hgp j r true ∉ S ∧
      segChamber normal offset hgp j r false ∉ S) :
    False := by
  by_cases hij : i = j
  · subst hij
    have hn : 0 < n := Fin.pos i
    exact (hE ⟨0, hn⟩).1 (hI ⟨0, hn⟩).1
  · let r := crossIdx normal offset hgp i (Ne.symm hij)
    let j' := crossLine normal offset hgp i r
    have hj' : j' = j := crossLine_crossIdx normal offset hgp i (Ne.symm hij)
    have hE' : ∀ idx : Fin n, segChamber normal offset hgp j' idx true ∉ S ∧
        segChamber normal offset hgp j' idx false ∉ S := hj'.symm ▸ hE
    have hpair := (segChamber_cross_pair normal offset hgp i r true).1
    let hji' : j' ≠ i := crossLine_ne normal offset hgp i r
    let s := crossIdx normal offset hgp j' (Ne.symm hji')
    let s' : Fin n :=
      if segChamber normal offset hgp j' ⟨s.val, by omega⟩ true i = true
      then ⟨s.val, by omega⟩ else ⟨s.val + 1, by omega⟩
    have hmem_pair : segChamber normal offset hgp i ⟨r.val, by omega⟩ true ∈
        ({segChamber normal offset hgp j' s' true, segChamber normal offset hgp j' s' false} : Set (Fin n → Bool)) := by
      have : segChamber normal offset hgp i ⟨r.val, by omega⟩ true ∈
          ({segChamber normal offset hgp i ⟨r.val, by omega⟩ true,
            segChamber normal offset hgp i ⟨r.val + 1, by omega⟩ true} : Set (Fin n → Bool)) := by simp
      rw [hpair] at this
      exact this
    have hin : segChamber normal offset hgp i ⟨r.val, by omega⟩ true ∈ S := (hI ⟨r.val, by omega⟩).1
    rcases hmem_pair with h | h
    · rw [h] at hin; exact (hE' s').1 hin
    · rw [h] at hin; exact (hE' s').2 hin

lemma boundaryCard_sdiff (hgp : GeneralPosition normal offset)
    (S : Finset (Fin n → Bool)) (hS : S ⊆ chambers normal offset) :
    boundaryCard (chambers normal offset) (chambers normal offset \ S) =
      boundaryCard (chambers normal offset) S := by
  classical
  rw [boundaryCard_eq_bdrySegs normal offset hgp _ Finset.sdiff_subset,
      boundaryCard_eq_bdrySegs normal offset hgp S hS]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, inSeg, ne_eq, decide_eq_decide,
    Finset.mem_sdiff, segChamber_mem, true_and]
  by_cases h1 : segChamber normal offset hgp p.1 p.2 true ∈ S <;>
    by_cases h2 : segChamber normal offset hgp p.1 p.2 false ∈ S <;>
    simp [h1, h2]

end DoubleCounting

end ScoreAndDoubleCount

section WalkAndComponents

variable {n : ℕ} (normal : Fin n → Fin 2 → ℝ) (offset : Fin n → ℝ)
variable (hgp : GeneralPosition normal offset)

lemma exists_generic_perturbation (hgp : GeneralPosition normal offset)
    {c d : Fin n → Bool}
    (hcd : c ≠ d) {x y : Fin 2 → ℝ}
    (hx : ∀ i : Fin n, if c i then 0 < affineForm normal offset i x else affineForm normal offset i x < 0)
    (hy : ∀ i : Fin n, if d i then 0 < affineForm normal offset i y else affineForm normal offset i y < 0) :
    ∃ x' : Fin 2 → ℝ,
      (∀ k : Fin n, if c k then 0 < aff normal offset k x' else aff normal offset k x' < 0) ∧
      (∀ i j : Fin n, i ≠ j →
        let q := linePt normal offset i (interT normal offset i j)
        (x' 0 - y 0) * (q 1 - y 1) - (x' 1 - y 1) * (q 0 - y 0) ≠ 0) := by
  classical
  have hxy : x ≠ y := by
    intro heq; subst heq; apply hcd; ext k
    have h1 := hx k; have h2 := hy k
    cases hc1 : c k <;> cases hd1 : d k <;> simp_all <;> linarith
  let u : Fin 2 → ℝ := fun k => x k - y k
  let w : Fin 2 → ℝ := ![-u 1, u 0]
  have hu2 : 0 < u 0 ^ 2 + u 1 ^ 2 := by
    have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
      by_contra h; push Not at h; apply hxy; ext k; fin_cases k
      · change x 0 = y 0; dsimp [u] at h; linarith
      · change x 1 = y 1; dsimp [u] at h; linarith
    rcases hne with h0 | h1
    · linarith [sq_pos_of_ne_zero h0, sq_nonneg (u 1)]
    · linarith [sq_nonneg (u 0), sq_pos_of_ne_zero h1]
  have haff_x_ne : ∀ k : Fin n, aff normal offset k x ≠ 0 := by
    intro k; have hxk := hx k; cases hc1 : c k <;> simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hxk
    · exact hxk.ne
    · exact hxk.ne'
  let bound (k : Fin n) : ℝ :=
    |aff normal offset k x| / (|normal k 0 * w 0 + normal k 1 * w 1| + 1)
  have hbound_pos : ∀ k : Fin n, 0 < bound k := fun k =>
    div_pos (abs_pos.mpr (haff_x_ne k))
      (by linarith [abs_nonneg (normal k 0 * w 0 + normal k 1 * w 1)])
  let ε : ℝ :=
    if hU : (Finset.univ : Finset (Fin n)).Nonempty
    then (Finset.univ.image bound).min' (hU.image bound) / 2
    else 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    split_ifs with hU
    · have hm := Finset.min'_mem (Finset.univ.image bound) (hU.image bound)
      rcases Finset.mem_image.mp hm with ⟨k, _, hk_eq⟩
      linarith [hbound_pos k, hk_eq]
    · norm_num
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2)
  let bad : Finset ℝ := pairs.image (fun p =>
    let q := linePt normal offset p.1 (interT normal offset p.1 p.2);
    (-(u 0 * (q 1 - y 1) - u 1 * (q 0 - y 0))) / (w 0 * (q 1 - y 1) - w 1 * (q 0 - y 0)))
  obtain ⟨s, hs0, hsε, hs_not_bad⟩ := exists_mem_Ioo_not_mem 0 ε hε_pos bad
  let x' : Fin 2 → ℝ := fun k => x k + s * w k
  refine ⟨x', ?_, ?_⟩
  · intro k
    have hlin : aff normal offset k x' = aff normal offset k x + s * (normal k 0 * w 0 + normal k 1 * w 1) := by
      rw [aff_eq, aff_eq]; simp only [x']; ring
    rw [hlin]
    have hU : (Finset.univ : Finset (Fin n)).Nonempty := ⟨k, Finset.mem_univ k⟩
    have hs_lt : s < bound k := by
      have hle : (Finset.univ.image bound).min' (hU.image bound) ≤ bound k :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem bound (Finset.mem_univ k))
      dsimp only [ε] at hsε
      rw [dif_pos hU] at hsε
      linarith [hbound_pos k]
    have hden : 0 < |normal k 0 * w 0 + normal k 1 * w 1| + 1 := by
      linarith [abs_nonneg (normal k 0 * w 0 + normal k 1 * w 1)]
    have hmul : s * |normal k 0 * w 0 + normal k 1 * w 1| < |aff normal offset k x| := by
      have h1 := (lt_div_iff₀ hden).mp hs_lt
      nlinarith
    have habs : |s * (normal k 0 * w 0 + normal k 1 * w 1)| = s * |normal k 0 * w 0 + normal k 1 * w 1| := by
      rw [abs_mul, abs_of_pos hs0]
    have hle1 := le_abs_self (s * (normal k 0 * w 0 + normal k 1 * w 1))
    have hle2 := neg_abs_le (s * (normal k 0 * w 0 + normal k 1 * w 1))
    have hxk := hx k
    change if c k then 0 < aff normal offset k x else aff normal offset k x < 0 at hxk
    cases hc1 : c k
    · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hxk ⊢
      rw [abs_of_neg hxk] at hmul; linarith
    · simp only [hc1, ↓reduceIte] at hxk ⊢
      rw [abs_of_pos hxk] at hmul; linarith
  · intro i j hij q hzero
    have hqy : q ≠ y := by
      intro heq
      have h0 : aff normal offset i q = 0 := aff_linePt_self normal offset hgp i _
      rw [heq] at h0
      have hyi := hy i
      change if d i then 0 < aff normal offset i y else aff normal offset i y < 0 at hyi
      cases hd1 : d i <;> simp [hd1, h0] at hyi
    let v0 := q 0 - y 0
    let v1 := q 1 - y 1
    have hv2 : 0 < v0 ^ 2 + v1 ^ 2 := by
      have hne : v0 ≠ 0 ∨ v1 ≠ 0 := by
        by_contra h; push Not at h; apply hqy; ext k; fin_cases k
        · change q 0 = y 0; dsimp [v0] at h; linarith
        · change q 1 = y 1; dsimp [v1] at h; linarith
      rcases hne with h0 | h1
      · linarith [sq_pos_of_ne_zero h0, sq_nonneg v1]
      · linarith [sq_nonneg v0, sq_pos_of_ne_zero h1]
    have hlin : (x' 0 - y 0) * v1 - (x' 1 - y 1) * v0 =
        (u 0 * v1 - u 1 * v0) + s * (w 0 * v1 - w 1 * v0) := by
      simp only [x', u]; ring
    rw [hlin] at hzero
    by_cases hwv : w 0 * v1 - w 1 * v0 = 0
    · rw [hwv, mul_zero, add_zero] at hzero
      have hid : (u 0 * v1 - u 1 * v0) ^ 2 + (w 0 * v1 - w 1 * v0) ^ 2 =
          (u 0 ^ 2 + u 1 ^ 2) * (v0 ^ 2 + v1 ^ 2) := by
        simp [w]; ring
      rw [hzero, hwv] at hid
      nlinarith [mul_pos hu2 hv2]
    · apply hs_not_bad
      refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, ?_⟩
      dsimp only
      change -(u 0 * v1 - u 1 * v0) / (w 0 * v1 - w 1 * v0) = s
      rw [div_eq_iff hwv]
      linarith

lemma mem_iff_of_no_boundary_sep (K : Finset (Fin n → Bool))
    {c d : Fin n → Bool} (hc : c ∈ chambers normal offset) (hd : d ∈ chambers normal offset)
    (hsep : ∀ j : Fin n, c j ≠ d j →
      ∀ r : Fin n, segChamber normal offset hgp j r true ∈ K ↔
        segChamber normal offset hgp j r false ∈ K) :
    c ∈ K ↔ d ∈ K := by
  classical
  by_cases hcd : c = d
  · rw [hcd]
  obtain ⟨x, hx⟩ := (Finset.mem_filter.mp hc).2
  obtain ⟨y, hy⟩ := (Finset.mem_filter.mp hd).2
  obtain ⟨x', hx', hdet_ne⟩ := exists_generic_perturbation normal offset hgp hcd hx hy
  let γ (t : ℝ) : Fin 2 → ℝ := fun k => (1 - t) * x' k + t * y k
  have hγ_aff : ∀ k : Fin n, ∀ t : ℝ,
      aff normal offset k (γ t) = (1 - t) * aff normal offset k x' + t * aff normal offset k y := by
    intro k t; rw [aff_eq, aff_eq, aff_eq]; simp only [γ]; ring
  let D : Finset (Fin n) := Finset.univ.filter (fun k => c k ≠ d k)
  let root (k : Fin n) : ℝ := aff normal offset k x' / (aff normal offset k x' - aff normal offset k y)
  have hroot_mem : ∀ k ∈ D, 0 < root k ∧ root k < 1 ∧ aff normal offset k (γ (root k)) = 0 := by
    intro k hk
    have hne := (Finset.mem_filter.mp hk).2
    have hxk := hx' k; have hyk := hy k
    change if d k then 0 < aff normal offset k y else aff normal offset k y < 0 at hyk
    cases hc1 : c k <;> cases hd1 : d k
    · exact (hne (by rw [hc1, hd1])).elim
    · simp only [hc1, hd1, Bool.false_eq_true, ↓reduceIte] at hxk hyk
      have hden : aff normal offset k x' - aff normal offset k y < 0 := by linarith
      refine ⟨div_pos_of_neg_of_neg hxk hden, ?_, ?_⟩
      · rw [div_lt_one_of_neg hden]; linarith
      · rw [hγ_aff]; unfold root; field_simp [hden.ne]; ring
    · simp only [hc1, hd1, Bool.false_eq_true, ↓reduceIte] at hxk hyk
      have hden : 0 < aff normal offset k x' - aff normal offset k y := by linarith
      refine ⟨div_pos hxk hden, ?_, ?_⟩
      · rw [div_lt_one hden]; linarith
      · rw [hγ_aff]; unfold root; field_simp [hden.ne']; ring
    · exact (hne (by rw [hc1, hd1])).elim
  have hroot_inj : Set.InjOn root (D : Set (Fin n)) := by
    intro k₁ hk₁ k₂ hk₂ heq
    by_contra h12
    have h01 := (hroot_mem k₁ hk₁).2.2
    have h02 := (hroot_mem k₂ hk₂).2.2
    rw [← heq] at h02
    have hq_eq : γ (root k₁) = linePt normal offset k₁ (interT normal offset k₁ k₂) :=
      eq_of_aff_zero_pair normal offset hgp h12 h01 h02
        (aff_linePt_self normal offset hgp k₁ _) (aff_linePt_interT normal offset hgp h12)
    have hdet := hdet_ne k₁ k₂ h12
    rw [← hq_eq] at hdet
    apply hdet
    simp only [γ]
    ring
  let Rset : Finset ℝ := D.image root
  have hR_card : Rset.card = D.card := Finset.card_image_of_injOn hroot_inj
  let rIso : Fin D.card ≃o Rset := Rset.orderIsoOfFin hR_card
  let rVal (m : Fin D.card) : ℝ := (rIso m).1
  have hrVal_sm : StrictMono rVal := fun _ _ h => rIso.strictMono h
  let rLine (m : Fin D.card) : Fin n := Classical.choose (Finset.mem_image.mp (rIso m).2)
  have hrLine_mem : ∀ m : Fin D.card, rLine m ∈ D := fun m =>
    (Classical.choose_spec (Finset.mem_image.mp (rIso m).2)).1
  have hroot_rLine : ∀ m : Fin D.card, root (rLine m) = rVal m := fun m =>
    (Classical.choose_spec (Finset.mem_image.mp (rIso m).2)).2
  let uPt (m : Fin (D.card + 1)) : ℝ :=
    if h0 : m.val = 0 then 0
    else if hlast : m.val = D.card then 1
    else (rVal ⟨m.val - 1, by omega⟩ + rVal ⟨m.val, by omega⟩) / 2
  have huPt_bounds : ∀ m : Fin (D.card + 1), 0 ≤ uPt m ∧ uPt m ≤ 1 := by
    intro m
    dsimp only [uPt]
    split_ifs with h0 hlast
    · exact ⟨le_rfl, by norm_num⟩
    · exact ⟨by norm_num, le_rfl⟩
    · have h1 := hroot_mem (rLine ⟨m.val - 1, by omega⟩) (hrLine_mem _)
      have h2 := hroot_mem (rLine ⟨m.val, by omega⟩) (hrLine_mem _)
      rw [hroot_rLine] at h1 h2
      constructor <;> linarith
  have hrVal_lt_uPt : ∀ (q : Fin D.card) (m : Fin (D.card + 1)),
      rVal q < uPt m ↔ q.val < m.val := by
    intro q m
    have hq_mem := hroot_mem (rLine q) (hrLine_mem q)
    rw [hroot_rLine] at hq_mem
    dsimp only [uPt]
    split_ifs with h0 hlast
    · constructor
      · intro h; linarith
      · intro h; omega
    · constructor
      · intro _; omega
      · intro _; exact hq_mem.2.1
    · have hstep : rVal ⟨m.val - 1, by omega⟩ < rVal ⟨m.val, by omega⟩ :=
        hrVal_sm (show (⟨m.val - 1, by omega⟩ : Fin D.card) < ⟨m.val, by omega⟩ by
          change m.val - 1 < m.val; omega)
      constructor
      · intro hlt
        by_contra hge
        have hle : rVal ⟨m.val, by omega⟩ ≤ rVal q :=
          hrVal_sm.monotone (show (⟨m.val, by omega⟩ : Fin D.card) ≤ q by change m.val ≤ q.val; omega)
        linarith
      · intro hlt
        have hle : rVal q ≤ rVal ⟨m.val - 1, by omega⟩ :=
          hrVal_sm.monotone (show q ≤ ⟨m.val - 1, by omega⟩ by change q.val ≤ m.val - 1; omega)
        linarith
  have huPt_ne : ∀ (q : Fin D.card) (m : Fin (D.card + 1)), uPt m ≠ rVal q := by
    intro q m heq
    have hq_mem := hroot_mem (rLine q) (hrLine_mem q)
    rw [hroot_rLine] at hq_mem
    dsimp only [uPt] at heq
    split_ifs at heq with h0 hlast
    · linarith
    · linarith
    · have hstep : rVal ⟨m.val - 1, by omega⟩ < rVal ⟨m.val, by omega⟩ :=
        hrVal_sm (show (⟨m.val - 1, by omega⟩ : Fin D.card) < ⟨m.val, by omega⟩ by
          change m.val - 1 < m.val; omega)
      rcases lt_or_ge q.val m.val with hlt | hge
      · have hle : rVal q ≤ rVal ⟨m.val - 1, by omega⟩ :=
          hrVal_sm.monotone (show q ≤ ⟨m.val - 1, by omega⟩ by change q.val ≤ m.val - 1; omega)
        linarith
      · have hle : rVal ⟨m.val, by omega⟩ ≤ rVal q :=
          hrVal_sm.monotone (show (⟨m.val, by omega⟩ : Fin D.card) ≤ q by change m.val ≤ q.val; omega)
        linarith
  have hγ_ne_zero : ∀ (m : Fin (D.card + 1)) (k : Fin n), aff normal offset k (γ (uPt m)) ≠ 0 := by
    intro m k
    by_cases hkD : k ∈ D
    · let q : Fin D.card := rIso.symm ⟨root k, Finset.mem_image_of_mem root hkD⟩
      have hq_eq : rVal q = root k := by simp [rVal, q]
      have hne := huPt_ne q m
      rw [hq_eq] at hne
      rw [hγ_aff]
      have hdiff_ne : aff normal offset k x' - aff normal offset k y ≠ 0 := by
        have hxk := hx' k; have hyk := hy k; have hcd_k := (Finset.mem_filter.mp hkD).2
        change if d k then 0 < aff normal offset k y else aff normal offset k y < 0 at hyk
        cases hc1 : c k <;> cases hd1 : d k <;> simp_all <;> linarith
      have hfac : (1 - uPt m) * aff normal offset k x' + uPt m * aff normal offset k y =
          (aff normal offset k x' - aff normal offset k y) * (root k - uPt m) := by
        unfold root; field_simp [hdiff_ne]; ring
      rw [hfac]
      exact mul_ne_zero hdiff_ne (sub_ne_zero.mpr hne.symm)
    · have hsame : c k = d k := by
        by_contra hne; exact hkD (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
      have hb := huPt_bounds m
      have hxk := hx' k; have hyk := hy k
      rw [← hsame] at hyk
      change if c k then 0 < aff normal offset k y else aff normal offset k y < 0 at hyk
      rw [hγ_aff]
      cases hc1 : c k
      · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hxk hyk
        have hlt : (1 - uPt m) * aff normal offset k x' + uPt m * aff normal offset k y < 0 := by
          rcases eq_or_lt_of_le hb.1 with h0 | hpos
          · rw [← h0]; linarith
          · nlinarith [hb.2]
        exact hlt.ne
      · simp only [hc1, ↓reduceIte] at hxk hyk
        have hgt : 0 < (1 - uPt m) * aff normal offset k x' + uPt m * aff normal offset k y := by
          rcases eq_or_lt_of_le hb.1 with h0 | hpos
          · rw [← h0]; linarith
          · nlinarith [hb.2]
        exact hgt.ne'
  let chAt (m : Fin (D.card + 1)) : Fin n → Bool :=
    fun k => decide (0 < aff normal offset k (γ (uPt m)))
  have hch_mem : ∀ m : Fin (D.card + 1), chAt m ∈ chambers normal offset := by
    intro m
    rw [chambers, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, γ (uPt m), fun k => ?_⟩
    dsimp only [chAt]
    split_ifs with h
    · exact of_decide_eq_true h
    · have hnot : ¬ (0 < aff normal offset k (γ (uPt m))) := by
        intro hpos; exact h (decide_eq_true hpos)
      exact lt_of_le_of_ne (not_lt.mp hnot) (hγ_ne_zero m k)
  have hch_0 : chAt ⟨0, by omega⟩ = c := by
    ext k
    have hγ0 : γ (uPt ⟨0, by omega⟩) = x' := by ext i; simp [γ, uPt]
    dsimp only [chAt]
    rw [hγ0]
    have hxk := hx' k
    cases hc1 : c k <;> simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hxk
    · rw [decide_eq_false_iff_not]; linarith
    · rw [decide_eq_true_iff]; exact hxk
  have hch_last : chAt ⟨D.card, by omega⟩ = d := by
    ext k
    have hγ1 : γ (uPt ⟨D.card, by omega⟩) = y := by
      ext i; simp only [γ, uPt]; split_ifs with h0
      · exfalso
        have hD0 : D = ∅ := Finset.card_eq_zero.mp h0
        apply hcd; ext j; by_contra hne
        have : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
        rw [hD0] at this; exact Finset.notMem_empty j this
      · ring
    dsimp only [chAt]
    rw [hγ1]
    have hyk := hy k
    change if d k then 0 < aff normal offset k y else aff normal offset k y < 0 at hyk
    cases hd1 : d k <;> simp only [hd1, Bool.false_eq_true, ↓reduceIte] at hyk
    · rw [decide_eq_false_iff_not]; linarith
    · rw [decide_eq_true_iff]; exact hyk
  have hstep_iff : ∀ m : Fin D.card,
      chAt ⟨m.val, by omega⟩ ∈ K ↔ chAt ⟨m.val + 1, by omega⟩ ∈ K := by
    intro m
    let j := rLine m
    have hjD : j ∈ D := hrLine_mem m
    have hj_ne : c j ≠ d j := (Finset.mem_filter.mp hjD).2
    have hother : ∀ k : Fin n, k ≠ j → chAt ⟨m.val, by omega⟩ k = chAt ⟨m.val + 1, by omega⟩ k := by
      intro k hkj
      dsimp only [chAt]
      rw [decide_eq_decide]
      by_cases hkD : k ∈ D
      · let q : Fin D.card := rIso.symm ⟨root k, Finset.mem_image_of_mem root hkD⟩
        have hq_eq : rVal q = root k := by simp [rVal, q]
        have hqm : q ≠ m := by
          intro heq; apply hkj
          have hrk : root k = root j := by rw [← hq_eq, heq, ← hroot_rLine]
          exact hroot_inj hkD hjD hrk
        have hiff : rVal q < uPt ⟨m.val, by omega⟩ ↔ rVal q < uPt ⟨m.val + 1, by omega⟩ := by
          rw [hrVal_lt_uPt, hrVal_lt_uPt]
          have : q.val ≠ m.val := Fin.val_ne_of_ne hqm
          dsimp only; omega
        have hne1 := huPt_ne q ⟨m.val, by omega⟩
        have hne2 := huPt_ne q ⟨m.val + 1, by omega⟩
        have hdiff_ne : aff normal offset k x' - aff normal offset k y ≠ 0 := by
          have hxk := hx' k; have hyk := hy k; have hcd_k := (Finset.mem_filter.mp hkD).2
          change if d k then 0 < aff normal offset k y else aff normal offset k y < 0 at hyk
          cases hc1 : c k <;> cases hd1 : d k <;> simp_all <;> linarith
        have hfac (t : ℝ) : aff normal offset k (γ t) =
            (aff normal offset k x' - aff normal offset k y) * (rVal q - t) := by
          rw [hγ_aff, hq_eq]; unfold root; field_simp [hdiff_ne]; ring
        rw [hfac, hfac]
        rcases lt_or_gt_of_ne hdiff_ne with hdn | hdp
        · constructor
          · intro hp
            have hlt : rVal q < uPt ⟨m.val, by omega⟩ := by nlinarith
            have hlt2 := hiff.mp hlt; nlinarith
          · intro hp
            have hlt2 : rVal q < uPt ⟨m.val + 1, by omega⟩ := by nlinarith
            have hlt := hiff.mpr hlt2; nlinarith
        · constructor
          · intro hp
            have hgt : uPt ⟨m.val, by omega⟩ < rVal q := by nlinarith
            have hgt2 : uPt ⟨m.val + 1, by omega⟩ < rVal q :=
              lt_of_le_of_ne (not_lt.mp (fun h => by linarith [hiff.mpr h])) hne2
            nlinarith
          · intro hp
            have hgt2 : uPt ⟨m.val + 1, by omega⟩ < rVal q := by nlinarith
            have hgt : uPt ⟨m.val, by omega⟩ < rVal q :=
              lt_of_le_of_ne (not_lt.mp (fun h => by linarith [hiff.mp h])) hne1
            nlinarith
      · have hsame : c k = d k := by
          by_contra hne; exact hkD (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
        have hxk := hx' k; have hyk := hy k
        rw [← hsame] at hyk
        change if c k then 0 < aff normal offset k y else aff normal offset k y < 0 at hyk
        have hb1 := huPt_bounds ⟨m.val, by omega⟩
        have hb2 := huPt_bounds ⟨m.val + 1, by omega⟩
        rw [hγ_aff, hγ_aff]
        cases hc1 : c k
        · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hxk hyk
          have h1 : (1 - uPt ⟨m.val, by omega⟩) * aff normal offset k x' + uPt ⟨m.val, by omega⟩ * aff normal offset k y < 0 := by
            rcases eq_or_lt_of_le hb1.1 with h0 | hpos
            · rw [← h0]; linarith
            · nlinarith [hb1.2]
          have h2 : (1 - uPt ⟨m.val + 1, by omega⟩) * aff normal offset k x' + uPt ⟨m.val + 1, by omega⟩ * aff normal offset k y < 0 := by
            rcases eq_or_lt_of_le hb2.1 with h0 | hpos
            · rw [← h0]; linarith
            · nlinarith [hb2.2]
          exact iff_of_false (not_lt.mpr h1.le) (not_lt.mpr h2.le)
        · simp only [hc1, ↓reduceIte] at hxk hyk
          have h1 : 0 < (1 - uPt ⟨m.val, by omega⟩) * aff normal offset k x' + uPt ⟨m.val, by omega⟩ * aff normal offset k y := by
            rcases eq_or_lt_of_le hb1.1 with h0 | hpos
            · rw [← h0]; linarith
            · nlinarith [hb1.2]
          have h2 : 0 < (1 - uPt ⟨m.val + 1, by omega⟩) * aff normal offset k x' + uPt ⟨m.val + 1, by omega⟩ * aff normal offset k y := by
            rcases eq_or_lt_of_le hb2.1 with h0 | hpos
            · rw [← h0]; linarith
            · nlinarith [hb2.2]
          exact iff_of_true h1 h2
    by_cases hjeq : chAt ⟨m.val, by omega⟩ j = chAt ⟨m.val + 1, by omega⟩ j
    · have : chAt ⟨m.val, by omega⟩ = chAt ⟨m.val + 1, by omega⟩ := by
        ext k; by_cases hkj : k = j
        · subst hkj; exact hjeq
        · exact hother k hkj
      rw [this]
    · cases hj1 : chAt ⟨m.val, by omega⟩ j
      · have hj2 : chAt ⟨m.val + 1, by omega⟩ j = true := by
          cases h2 : chAt ⟨m.val + 1, by omega⟩ j
          · exact (hjeq (by rw [hj1, h2])).elim
          · rfl
        obtain ⟨r, hr2, hr1⟩ := adj_eq_segChamber normal offset hgp
          (hch_mem ⟨m.val + 1, by omega⟩) (hch_mem ⟨m.val, by omega⟩) hj2 hj1
          (fun k hkj => (hother k hkj).symm)
        rw [hr1, hr2]
        exact (hsep j hj_ne r).symm
      · have hj2 : chAt ⟨m.val + 1, by omega⟩ j = false := by
          cases h2 : chAt ⟨m.val + 1, by omega⟩ j
          · rfl
          · exact (hjeq (by rw [hj1, h2])).elim
        obtain ⟨r, hr1, hr2⟩ := adj_eq_segChamber normal offset hgp
          (hch_mem ⟨m.val, by omega⟩) (hch_mem ⟨m.val + 1, by omega⟩) hj1 hj2 hother
        rw [hr1, hr2]
        exact hsep j hj_ne r
  have hind : ∀ k : ℕ, (hk : k ≤ D.card) →
      chAt ⟨0, by omega⟩ ∈ K ↔ chAt ⟨k, by omega⟩ ∈ K := by
    intro k
    induction k with
    | zero => intro _; exact Iff.rfl
    | succ k ih =>
      intro hk
      exact (ih (by omega)).trans (hstep_iff ⟨k, by omega⟩)
  have hfinal : chAt ⟨0, by omega⟩ ∈ K ↔ chAt ⟨D.card, by omega⟩ ∈ K := hind D.card le_rfl
  exact ⟨fun hcK => hch_last ▸ hfinal.mp (hch_0.symm ▸ hcK),
    fun hdK => hch_0 ▸ hfinal.mpr (hch_last.symm ▸ hdK)⟩

def chamberAdj (u v : Fin n → Bool) : Prop :=
  ∃! i : Fin n, u i ≠ v i

lemma chamberAdj_symm {u v : Fin n → Bool} (h : chamberAdj u v) : chamberAdj v u := by
  rcases h with ⟨i, hi, hu⟩
  exact ⟨i, hi.symm, fun j hj => hu j hj.symm⟩

def reachIn (T : Finset (Fin n → Bool)) (u v : Fin n → Bool) : Prop :=
  Relation.ReflTransGen (fun a b => a ∈ T ∧ b ∈ T ∧ chamberAdj a b) u v

lemma reachIn_symm {T : Finset (Fin n → Bool)} {u v : Fin n → Bool} (h : reachIn T u v) :
    reachIn T v u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.head ⟨hstep.2.1, hstep.1, chamberAdj_symm hstep.2.2⟩ ih

noncomputable def compOf (T : Finset (Fin n → Bool)) (u : Fin n → Bool) : Finset (Fin n → Bool) :=
  by classical exact T.filter (fun v => reachIn T u v)

lemma mem_compOf_self {T : Finset (Fin n → Bool)} {u : Fin n → Bool} (hu : u ∈ T) :
    u ∈ compOf T u := by
  classical
  exact Finset.mem_filter.mpr ⟨hu, Relation.ReflTransGen.refl⟩

lemma compOf_subset (T : Finset (Fin n → Bool)) (u : Fin n → Bool) :
    compOf T u ⊆ T := by
  classical
  exact Finset.filter_subset _ _

lemma compOf_eq_of_mem {T : Finset (Fin n → Bool)} {u v : Fin n → Bool} (hv : v ∈ compOf T u) :
    compOf T u = compOf T v := by
  classical
  have huv : reachIn T u v := (Finset.mem_filter.mp hv).2
  ext w
  simp only [compOf, Finset.mem_filter]
  exact ⟨fun ⟨hw, huw⟩ => ⟨hw, Relation.ReflTransGen.trans (reachIn_symm huv) huw⟩,
    fun ⟨hw, hvw⟩ => ⟨hw, Relation.ReflTransGen.trans huv hvw⟩⟩

lemma compOf_disjoint_of_ne {T : Finset (Fin n → Bool)} {u v : Fin n → Bool}
    (hne : compOf T u ≠ compOf T v) : Disjoint (compOf T u) (compOf T v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  exact hne ((compOf_eq_of_mem hwu).trans (compOf_eq_of_mem hwv).symm)

lemma component_bound (hn : 2 ≤ n) (K : Finset (Fin n → Bool))
    (hK_sub : K ⊆ chambers normal offset) (_hK_ne : K.Nonempty)
    (hK_conn : ∀ u ∈ K, ∀ v ∈ K, reachIn K u v)
    (hK_noAllI : ∀ i : Fin n, ∃ r : Fin n, ¬ (segChamber normal offset hgp i r true ∈ K ∧
      segChamber normal offset hgp i r false ∈ K))
    (hm_lt : boundaryCard (chambers normal offset) K < n) :
    2 * K.card ≤ boundaryCard (chambers normal offset) K *
      (boundaryCard (chambers normal offset) K - 1) + 2 := by
  classical
  set m := boundaryCard (chambers normal offset) K
  let M : Finset (Fin n) := Finset.univ.filter (fun i =>
    ∃ r : Fin n, segChamber normal offset hgp i r true ∈ K ∧
      segChamber normal offset hgp i r false ∈ K)
  have hM_score : ∀ i ∈ M, 2 ≤ scoreLine normal offset hgp hn K i := by
    intro i hi
    have hI := (Finset.mem_filter.mp hi).2
    obtain ⟨rI, hrI1, hrI2⟩ := hI
    obtain ⟨r0, hr0⟩ := hK_noAllI i
    apply lineScore_ge_two hn
    · exact ⟨rI, by simp [inSeg, hrI1], by simp [inSeg, hrI2]⟩
    · refine ⟨r0, ?_⟩
      simp only [inSeg, decide_eq_true_eq]
      exact hr0
  have hsum_le : ∑ i : Fin n, scoreLine normal offset hgp hn K i ≤ 2 * m :=
    sum_scoreLine_le_two_mul_boundary normal offset hgp hn K hK_sub
  have hM_sum : 2 * M.card ≤ ∑ i ∈ M, scoreLine normal offset hgp hn K i := by
    calc 2 * M.card = ∑ _i ∈ M, 2 := by simp [mul_comm]
      _ ≤ ∑ i ∈ M, scoreLine normal offset hgp hn K i := Finset.sum_le_sum hM_score
  have hM_le_all : ∑ i ∈ M, scoreLine normal offset hgp hn K i ≤
      ∑ i : Fin n, scoreLine normal offset hgp hn K i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ M) (fun _ _ _ => Nat.zero_le _)
  have hM_le_m : M.card ≤ m := by omega
  have hagree_outside_M : ∀ u ∈ K, ∀ v ∈ K, ∀ j : Fin n, j ∉ M → u j = v j := by
    intro u hu v hv j hjM
    have hreach := hK_conn u hu v hv
    clear hv
    induction hreach with
    | refl => rfl
    | @tail b c _ hstep ih =>
      rw [ih]
      rcases hstep with ⟨hbK, hcK, ⟨i, hi_ne, hi_uniq⟩⟩
      by_cases hji : j = i
      · exfalso
        subst hji
        apply hjM
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hoth : ∀ k : Fin n, k ≠ j → b k = c k := fun k hkj => by
          by_contra hne; exact hkj (hi_uniq k hne)
        cases hbj : b j
        · have hcj : c j = true := by
            cases hc : c j
            · exact (hi_ne (by rw [hbj, hc])).elim
            · rfl
          obtain ⟨r, hr1, hr2⟩ := adj_eq_segChamber normal offset hgp
            (hK_sub hcK) (hK_sub hbK) hcj hbj (fun k hkj => (hoth k hkj).symm)
          exact ⟨r, hr1 ▸ hcK, hr2 ▸ hbK⟩
        · have hcj : c j = false := by
            cases hc : c j
            · rfl
            · exact (hi_ne (by rw [hbj, hc])).elim
          obtain ⟨r, hr1, hr2⟩ := adj_eq_segChamber normal offset hgp
            (hK_sub hbK) (hK_sub hcK) hbj hcj hoth
          exact ⟨r, hr1 ▸ hbK, hr2 ▸ hcK⟩
      · by_contra hne; exact hji (hi_uniq j hne)
  -- Sub-arrangement on M
  let e : Fin M.card ≃ {i : Fin n // i ∈ M} := (Fintype.equivFinOfCardEq (Fintype.card_coe M)).symm
  let normalM : Fin M.card → Fin 2 → ℝ := fun k => normal (e k).1
  let offsetM : Fin M.card → ℝ := fun k => offset (e k).1
  have he_inj : Function.Injective (fun k : Fin M.card => (e k).1) :=
    fun a b hab => e.injective (Subtype.ext hab)
  have hgpM : GeneralPosition normalM offsetM :=
    gp_comp_inj normal offset hgp (fun k => (e k).1) he_inj
  let projM : (Fin n → Bool) → (Fin M.card → Bool) := fun c k => c (e k).1
  have hproj_inj : Set.InjOn projM (K : Set (Fin n → Bool)) := by
    intro u hu v hv heq
    ext j
    by_cases hjM : j ∈ M
    · have := congrFun heq (e.symm ⟨j, hjM⟩)
      simpa [projM] using this
    · exact hagree_outside_M u hu v hv j hjM
  have hproj_maps : K.image projM ⊆ chambers normalM offsetM := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨c, hcK, rfl⟩
    obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (hK_sub hcK)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, fun k => hx (e k).1⟩
  have hC_M := chambers_card_le M.card normalM offsetM hgpM
  by_cases hlt : M.card < m
  · have hK_le : K.card ≤ (chambers normalM offsetM).card := by
      rw [← Finset.card_image_of_injOn hproj_inj]
      exact Finset.card_le_card hproj_maps
    have h1 : M.card ≤ m - 1 := by omega
    have h2 : M.card * M.card + M.card + 2 ≤ m * (m - 1) + 2 := by
      have hm1 : 1 ≤ m := by omega
      have : (m - 1) * (m - 1) + (m - 1) = m * (m - 1) := by
        zify [hm1]; ring
      nlinarith
    omega
  · have hMeq : M.card = m := by omega
    have houtside_zero : ∀ j : Fin n, j ∉ M → scoreLine normal offset hgp hn K j = 0 := by
      intro j hjM
      have hsplit : ∑ i : Fin n, scoreLine normal offset hgp hn K i =
          (∑ i ∈ M, scoreLine normal offset hgp hn K i) +
          (∑ i ∈ Finset.univ \ M, scoreLine normal offset hgp hn K i) := by
        rw [← Finset.sum_union Finset.disjoint_sdiff]
        congr 1; ext i; simp
      have hrest0 : ∑ i ∈ Finset.univ \ M, scoreLine normal offset hgp hn K i = 0 := by omega
      have hle := Finset.single_le_sum (f := fun i => scoreLine normal offset hgp hn K i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjM⟩)
      omega
    have houtside_allE : ∀ j : Fin n, j ∉ M →
        ∀ r : Fin n, segChamber normal offset hgp j r true ∉ K ∧
          segChamber normal offset hgp j r false ∉ K := by
      intro j hjM
      have hconst := lineScore_eq_zero_const hn _ _ (houtside_zero j hjM)
      have h0false : inSeg normal offset hgp K j ⟨0, by omega⟩ true = false := by
        cases h0 : inSeg normal offset hgp K j ⟨0, by omega⟩ true
        · rfl
        · exfalso
          apply hjM
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ⟨0, by omega⟩, ?_, ?_⟩
          · simpa [inSeg] using h0
          · have hq0 := hconst.2 ⟨0, by omega⟩
            rw [h0] at hq0
            simpa [inSeg] using hq0
      intro r
      have hp := hconst.1 r
      have hq := hconst.2 r
      rw [h0false] at hp hq
      simp only [inSeg, decide_eq_false_iff_not] at hp hq
      exact ⟨hp, hq⟩
    have houtside_no_bdry : ∀ j : Fin n, j ∉ M →
        ∀ r : Fin n, segChamber normal offset hgp j r true ∈ K ↔
          segChamber normal offset hgp j r false ∈ K := by
      intro j hjM r
      exact iff_of_false (houtside_allE j hjM r).1 (houtside_allE j hjM r).2
    -- Pick i0 outside M
    have hM_lt_n : M.card < n := by omega
    obtain ⟨i0, hi0_not⟩ : ∃ i0 : Fin n, i0 ∉ M := by
      by_contra hall
      push Not at hall
      have hMeq_univ : M = Finset.univ := Finset.eq_univ_of_forall hall
      rw [hMeq_univ, Finset.card_univ, Fintype.card_fin] at hM_lt_n
      omega
    -- Exclude M.card + 1 chambers of chambers normalM offsetM along line i0
    let S_M : Finset ℝ := M.image (interT normal offset i0)
    have hSM_card : S_M.card = M.card := by
      apply Finset.card_image_of_injOn
      intro a ha b hb hab
      apply interT_inj normal offset hgp i0
      · exact Finset.mem_erase.mpr ⟨fun h => hi0_not (h ▸ ha), Finset.mem_univ a⟩
      · exact Finset.mem_erase.mpr ⟨fun h => hi0_not (h ▸ hb), Finset.mem_univ b⟩
      · exact hab
    let uIso : Fin M.card ≃o S_M := S_M.orderIsoOfFin hSM_card
    let uVal (q : Fin M.card) : ℝ := (uIso q).1
    have huVal_sm : StrictMono uVal := fun _ _ h => uIso.strictMono h
    have hpick_t : ∀ r : Fin (M.card + 1), ∃ t : ℝ,
        (∀ q : Fin M.card, uVal q < t ↔ q.val < r.val) ∧
        t ∉ interSet normal offset i0 := by
      intro r
      by_cases hM0 : M.card = 0
      · obtain ⟨t, _, _, hnot⟩ := exists_mem_Ioo_not_mem 0 1 (by norm_num) (interSet normal offset i0)
        exact ⟨t, fun q => (Nat.not_lt_zero q.val (hM0 ▸ q.isLt)).elim, hnot⟩
      · by_cases hr0 : r.val = 0
        · obtain ⟨t, _, hlt, hnot⟩ := exists_mem_Ioo_not_mem (uVal ⟨0, by omega⟩ - 1)
            (uVal ⟨0, by omega⟩) (by linarith) (interSet normal offset i0)
          refine ⟨t, fun q => ?_, hnot⟩
          constructor
          · intro hq
            have hle : uVal ⟨0, by omega⟩ ≤ uVal q :=
              huVal_sm.monotone (show (⟨0, by omega⟩ : Fin M.card) ≤ q by change 0 ≤ q.val; omega)
            linarith
          · intro h; omega
        · by_cases hrl : r.val = M.card
          · obtain ⟨t, hgt, _, hnot⟩ := exists_mem_Ioo_not_mem (uVal ⟨M.card - 1, by omega⟩)
              (uVal ⟨M.card - 1, by omega⟩ + 1) (by linarith) (interSet normal offset i0)
            refine ⟨t, fun q => ?_, hnot⟩
            constructor
            · intro _; omega
            · intro _
              have hle : uVal q ≤ uVal ⟨M.card - 1, by omega⟩ :=
                huVal_sm.monotone (show q ≤ ⟨M.card - 1, by omega⟩ by change q.val ≤ M.card - 1; omega)
              linarith
          · have hlt_u : uVal ⟨r.val - 1, by omega⟩ < uVal ⟨r.val, by omega⟩ :=
              huVal_sm (show (⟨r.val - 1, by omega⟩ : Fin M.card) < ⟨r.val, by omega⟩ by
                change r.val - 1 < r.val; omega)
            obtain ⟨t, hgt, hlt, hnot⟩ := exists_mem_Ioo_not_mem (uVal ⟨r.val - 1, by omega⟩)
              (uVal ⟨r.val, by omega⟩) hlt_u (interSet normal offset i0)
            refine ⟨t, fun q => ?_, hnot⟩
            constructor
            · intro hq
              by_contra hge
              have hle : uVal ⟨r.val, by omega⟩ ≤ uVal q :=
                huVal_sm.monotone (show (⟨r.val, by omega⟩ : Fin M.card) ≤ q by change r.val ≤ q.val; omega)
              linarith
            · intro hq
              have hle : uVal q ≤ uVal ⟨r.val - 1, by omega⟩ :=
                huVal_sm.monotone (show q ≤ ⟨r.val - 1, by omega⟩ by change q.val ≤ r.val - 1; omega)
              linarith
    let tPick (r : Fin (M.card + 1)) : ℝ := Classical.choose (hpick_t r)
    have htPick_ord : ∀ r q, uVal q < tPick r ↔ q.val < r.val :=
      fun r => (Classical.choose_spec (hpick_t r)).1
    have htPick_not : ∀ r, tPick r ∉ interSet normal offset i0 :=
      fun r => (Classical.choose_spec (hpick_t r)).2
    have htPick_aff_ne : ∀ (r : Fin (M.card + 1)) (j : Fin n), j ≠ i0 →
        aff normal offset j (linePt normal offset i0 (tPick r)) ≠ 0 := by
      intro r j hji
      rw [aff_linePt_eq_det_mul normal offset hgp (Ne.symm hji)]
      refine mul_ne_zero (det2_ne_zero normal offset hgp (Ne.symm hji)) (sub_ne_zero.mpr ?_)
      intro heq
      apply htPick_not r
      rw [heq]
      exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, rfl⟩
    let dFull (r : Fin (M.card + 1)) (b : Bool) : Fin n → Bool :=
      fun j => if j = i0 then b else decide (0 < aff normal offset j (linePt normal offset i0 (tPick r)))
    have hdFull_mem : ∀ r b, dFull r b ∈ chambers normal offset := by
      intro r b
      rw [chambers, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, exists_perturb_from_line normal offset hgp i0 (tPick r)
        (htPick_aff_ne r) b⟩
    have hdFull_not_K : ∀ r, dFull r true ∉ K := by
      intro r
      obtain ⟨idx, hr1, _⟩ := adj_eq_segChamber normal offset hgp
        (hdFull_mem r true) (hdFull_mem r false)
        (by dsimp only [dFull]; rw [if_pos rfl])
        (by dsimp only [dFull]; rw [if_pos rfl])
        (fun j hji => by dsimp only [dFull]; rw [if_neg hji, if_neg hji])
      rw [hr1]
      exact (houtside_allE i0 hi0_not idx).1
    let τ (r : Fin (M.card + 1)) : Fin M.card → Bool := projM (dFull r true)
    have hτ_mem : ∀ r, τ r ∈ chambers normalM offsetM := by
      intro r
      obtain ⟨x, hx⟩ := (Finset.mem_filter.mp (hdFull_mem r true)).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, fun k => hx (e k).1⟩
    have hτ_inj : Function.Injective τ := by
      intro r₁ r₂ heq
      by_contra hne
      have hstep : ∀ a b : Fin (M.card + 1), a.val < b.val → τ a ≠ τ b := by
        intro a b hab hEq
        let q : Fin M.card := ⟨a.val, by omega⟩
        obtain ⟨j, hjM, hj_eq⟩ := Finset.mem_image.mp (uIso q).2
        have hji0 : j ≠ i0 := fun h => hi0_not (h ▸ hjM)
        let k : Fin M.card := e.symm ⟨j, hjM⟩
        have hek : (e k).1 = j := by simp [k]
        have hjk := congrFun hEq k
        simp only [τ, projM, dFull, hek, if_neg hji0, decide_eq_decide] at hjk
        have h1 := aff_linePt_eq_det_mul normal offset hgp (Ne.symm hji0) (tPick a)
        have h2 := aff_linePt_eq_det_mul normal offset hgp (Ne.symm hji0) (tPick b)
        have hta : ¬ (uVal q < tPick a) := by
          rw [htPick_ord]; dsimp [q]; omega
        have htb : uVal q < tPick b := by
          rw [htPick_ord]; dsimp [q]; exact hab
        have hne_a : tPick a ≠ uVal q := by
          intro h; apply htPick_not a
          rw [h, show uVal q = interT normal offset i0 j from hj_eq.symm]
          exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hji0, Finset.mem_univ j⟩, rfl⟩
        have hta_lt : tPick a < interT normal offset i0 j := by
          rw [hj_eq]; exact lt_of_le_of_ne (not_lt.mp hta) hne_a
        have htb_gt : interT normal offset i0 j < tPick b := by
          rw [hj_eq]; exact htb
        have hd := det2_ne_zero normal offset hgp (Ne.symm hji0)
        rw [h1, h2] at hjk
        rcases lt_or_gt_of_ne hd with hdn | hdp
        · have hp1 : 0 < det2 normal i0 j * (tPick a - interT normal offset i0 j) := by nlinarith
          have hp2 := hjk.mp hp1
          nlinarith
        · have hp2 : 0 < det2 normal i0 j * (tPick b - interT normal offset i0 j) := by nlinarith
          have hp1 := hjk.mpr hp2
          nlinarith
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hstep r₁ r₂ hlt heq
      · exact hstep r₂ r₁ hgt heq.symm
    have hdisj : Disjoint (K.image projM) (Finset.univ.image τ) := by
      rw [Finset.disjoint_left]
      intro u huK huτ
      rcases Finset.mem_image.mp huK with ⟨c, hcK, rfl⟩
      rcases Finset.mem_image.mp huτ with ⟨r, _, hEq⟩
      have hsep : ∀ j : Fin n, c j ≠ dFull r true j →
          ∀ idx : Fin n, segChamber normal offset hgp j idx true ∈ K ↔
            segChamber normal offset hgp j idx false ∈ K := by
        intro j hjne
        have hjnotM : j ∉ M := by
          intro hjM
          apply hjne
          have := congrFun hEq (e.symm ⟨j, hjM⟩)
          simpa [τ, projM] using this.symm
        exact houtside_no_bdry j hjnotM
      have hiff := mem_iff_of_no_boundary_sep normal offset hgp K (hK_sub hcK)
        (hdFull_mem r true) hsep
      exact hdFull_not_K r (hiff.mp hcK)
    have hunion_sub : K.image projM ∪ Finset.univ.image τ ⊆ chambers normalM offsetM := by
      rw [Finset.union_subset_iff]
      refine ⟨hproj_maps, ?_⟩
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨r, _, rfl⟩
      exact hτ_mem r
    have hcard_sum : K.card + (M.card + 1) ≤ (chambers normalM offsetM).card := by
      calc K.card + (M.card + 1)
          = (K.image projM).card + (Finset.univ.image τ).card := by
            rw [Finset.card_image_of_injOn hproj_inj, Finset.card_image_of_injective _ hτ_inj,
              Finset.card_fin]
        _ = (K.image projM ∪ Finset.univ.image τ).card :=
            (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (chambers normalM offsetM).card := Finset.card_le_card hunion_sub
    have h1 : 2 * (K.card + (m + 1)) ≤ m * m + m + 2 := by
      rw [← hMeq]; omega
    have h2 : m * (m - 1) + m = m * m := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      have hle : m ≤ m * m := Nat.le_mul_self m
      omega
    omega

lemma no_allI_bound (hn : 2 ≤ n) (T : Finset (Fin n → Bool))
    (hT_sub : T ⊆ chambers normal offset)
    (hT_noAllI : ∀ i : Fin n, ∃ r : Fin n, ¬ (segChamber normal offset hgp i r true ∈ T ∧
      segChamber normal offset hgp i r false ∈ T))
    (hm_lt : boundaryCard (chambers normal offset) T < n) :
    2 * T.card ≤ boundaryCard (chambers normal offset) T *
      (boundaryCard (chambers normal offset) T - 1) + 2 := by
  classical
  by_cases hTe : T = ∅
  · subst hTe; simp
  have hT_ne : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hTe
  let comps : Finset (Finset (Fin n → Bool)) := T.image (compOf T)
  have hcomps_ne : comps.Nonempty := hT_ne.image (compOf T)
  have hcomps_disj : (comps : Set (Finset (Fin n → Bool))).PairwiseDisjoint id := by
    intro A hA B hB hne
    rcases Finset.mem_image.mp hA with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hB with ⟨v, _, rfl⟩
    exact compOf_disjoint_of_ne hne
  have hcomps_union : comps.biUnion id = T := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, comps, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨u, _, rfl⟩, hx⟩; exact compOf_subset T u hx
    · intro hx; exact ⟨compOf T x, ⟨x, hx, rfl⟩, mem_compOf_self hx⟩
  have hT_card : T.card = ∑ K ∈ comps, K.card := by
    rw [← hcomps_union, Finset.card_biUnion hcomps_disj]; rfl
  let bdrySet (S : Finset (Fin n → Bool)) : Finset ((Fin n → Bool) × (Fin n → Bool)) :=
    (S ×ˢ (chambers normal offset \ S)).filter (fun p => chamberAdj p.1 p.2)
  have hbdry_eq : ∀ S, boundaryCard (chambers normal offset) S = (bdrySet S).card := fun _ => rfl
  have hcomp_bdry_eq : ∀ K ∈ comps,
      bdrySet K = (K ×ˢ (chambers normal offset \ T)).filter (fun p => chamberAdj p.1 p.2) := by
    intro K hK
    rcases Finset.mem_image.mp hK with ⟨u, huT, rfl⟩
    ext ⟨a, b⟩
    simp only [bdrySet, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨ha, hb_ch, hb_notK⟩, hadj⟩
      refine ⟨⟨ha, hb_ch, ?_⟩, hadj⟩
      intro hbT
      apply hb_notK
      have ha_reach : reachIn T u a := (Finset.mem_filter.mp ha).2
      have hab_reach : reachIn T u b :=
        Relation.ReflTransGen.tail ha_reach ⟨compOf_subset T u ha, hbT, hadj⟩
      exact Finset.mem_filter.mpr ⟨hbT, hab_reach⟩
    · rintro ⟨⟨ha, hb_ch, hb_notT⟩, hadj⟩
      exact ⟨⟨ha, hb_ch, fun hbK => hb_notT (compOf_subset T u hbK)⟩, hadj⟩
  have hbdry_disj : (comps : Set (Finset (Fin n → Bool))).PairwiseDisjoint bdrySet := by
    intro A hA B hB hne
    change Disjoint (bdrySet A) (bdrySet B)
    rw [Finset.disjoint_left]
    intro p hpA hpB
    have hdisj := hcomps_disj hA hB hne
    exact Finset.disjoint_left.mp hdisj
      (Finset.mem_product.mp (Finset.mem_filter.mp hpA).1).1
      (Finset.mem_product.mp (Finset.mem_filter.mp hpB).1).1
  have hbdry_union : comps.biUnion bdrySet = bdrySet T := by
    ext ⟨a, b⟩
    simp only [Finset.mem_biUnion]
    constructor
    · rintro ⟨K, hK, hp⟩
      rw [hcomp_bdry_eq K hK] at hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hadj⟩
      rcases Finset.mem_product.mp hprod with ⟨haK, hb⟩
      have haT : a ∈ T := by
        rw [← hcomps_union]; exact Finset.mem_biUnion.mpr ⟨K, hK, haK⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haT, hb⟩, hadj⟩
    · intro hp
      rcases Finset.mem_filter.mp hp with ⟨hprod, hadj⟩
      rcases Finset.mem_product.mp hprod with ⟨haT, hb⟩
      refine ⟨compOf T a, Finset.mem_image_of_mem _ haT, ?_⟩
      rw [hcomp_bdry_eq (compOf T a) (Finset.mem_image_of_mem _ haT)]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_compOf_self haT, hb⟩, hadj⟩
  have hm_sum : boundaryCard (chambers normal offset) T =
      ∑ K ∈ comps, boundaryCard (chambers normal offset) K := by
    simp only [hbdry_eq]
    rw [← hbdry_union, Finset.card_biUnion hbdry_disj]
  have hm_pos : ∀ K ∈ comps, 1 ≤ boundaryCard (chambers normal offset) K := by
    intro K hK
    rcases Finset.mem_image.mp hK with ⟨u, huT, rfl⟩
    by_contra h0
    have hm0 : boundaryCard (chambers normal offset) (compOf T u) = 0 := by omega
    rw [boundaryCard_eq_bdrySegs normal offset hgp _ ((compOf_subset T u).trans hT_sub)] at hm0
    have hno_bdry : ∀ j : Fin n, ∀ r : Fin n,
        segChamber normal offset hgp j r true ∈ compOf T u ↔
          segChamber normal offset hgp j r false ∈ compOf T u := by
      intro j r
      by_contra hne
      have hmem : (j, r) ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p =>
          inSeg normal offset hgp (compOf T u) p.1 p.2 true ≠
          inSeg normal offset hgp (compOf T u) p.1 p.2 false) := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by simp [inSeg, ne_eq, decide_eq_decide, hne]⟩
      have hpos := Finset.card_pos.mpr ⟨(j, r), hmem⟩
      omega
    obtain ⟨r0, hr0⟩ := hT_noAllI ⟨0, by omega⟩
    have hu_in : u ∈ compOf T u := mem_compOf_self huT
    have h1 := (mem_iff_of_no_boundary_sep normal offset hgp (compOf T u)
      (hT_sub huT) (segChamber_mem normal offset hgp ⟨0, by omega⟩ r0 true)
      (fun j _ => hno_bdry j)).mp hu_in
    have h2 := (mem_iff_of_no_boundary_sep normal offset hgp (compOf T u)
      (hT_sub huT) (segChamber_mem normal offset hgp ⟨0, by omega⟩ r0 false)
      (fun j _ => hno_bdry j)).mp hu_in
    exact hr0 ⟨compOf_subset T u h1, compOf_subset T u h2⟩
  have hcomp_each : ∀ K ∈ comps,
      2 * K.card ≤ boundaryCard (chambers normal offset) K *
        (boundaryCard (chambers normal offset) K - 1) + 2 := by
    intro K hK
    rcases Finset.mem_image.mp hK with ⟨u, huT, rfl⟩
    have hK_sub_T : compOf T u ⊆ T := compOf_subset T u
    have hK_conn : ∀ a ∈ compOf T u, ∀ b ∈ compOf T u, reachIn (compOf T u) a b := by
      intro a ha b hb
      have hab : reachIn T a b :=
        Relation.ReflTransGen.trans (reachIn_symm (Finset.mem_filter.mp ha).2) (Finset.mem_filter.mp hb).2
      have hlift : ∀ x y, reachIn T x y → x ∈ compOf T u → reachIn (compOf T u) x y := by
        intro x y hxy hx
        induction hxy with
        | refl => exact Relation.ReflTransGen.refl
        | @tail z y' hxz hzy ih =>
          have hz_in : z ∈ compOf T u := by
            have := Relation.ReflTransGen.trans (Finset.mem_filter.mp hx).2 hxz
            exact Finset.mem_filter.mpr ⟨hzy.1, this⟩
          have hy_in : y' ∈ compOf T u := by
            have := Relation.ReflTransGen.trans (Finset.mem_filter.mp hz_in).2
              (Relation.ReflTransGen.single hzy)
            exact Finset.mem_filter.mpr ⟨hzy.2.1, this⟩
          exact Relation.ReflTransGen.tail ih ⟨hz_in, hy_in, hzy.2.2⟩
      exact hlift a b hab ha
    have hK_noAllI : ∀ i : Fin n, ∃ r : Fin n, ¬ (segChamber normal offset hgp i r true ∈ compOf T u ∧
        segChamber normal offset hgp i r false ∈ compOf T u) := by
      intro i
      obtain ⟨r, hr⟩ := hT_noAllI i
      exact ⟨r, fun ⟨h1, h2⟩ => hr ⟨hK_sub_T h1, hK_sub_T h2⟩⟩
    have hK_m_le : boundaryCard (chambers normal offset) (compOf T u) ≤
        boundaryCard (chambers normal offset) T := by
      rw [hm_sum]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hK
    exact component_bound normal offset hgp hn (compOf T u) (hK_sub_T.trans hT_sub)
      ⟨u, mem_compOf_self huT⟩ hK_conn hK_noAllI (lt_of_le_of_lt hK_m_le hm_lt)
  calc 2 * T.card
      = ∑ K ∈ comps, 2 * K.card := by rw [hT_card, Finset.mul_sum]
    _ ≤ ∑ K ∈ comps, (boundaryCard (chambers normal offset) K *
          (boundaryCard (chambers normal offset) K - 1) + 2) := Finset.sum_le_sum hcomp_each
    _ ≤ (∑ K ∈ comps, boundaryCard (chambers normal offset) K) *
          ((∑ K ∈ comps, boundaryCard (chambers normal offset) K) - 1) + 2 :=
        superadd_quad comps hcomps_ne (fun K => boundaryCard (chambers normal offset) K) hm_pos
    _ = boundaryCard (chambers normal offset) T *
          (boundaryCard (chambers normal offset) T - 1) + 2 := by rw [← hm_sum]

end WalkAndComponents

theorem main_planar : OMA.R_arxiv_2604_01061_R1.H1 := by
  intro n normal offset hgp selected hsub hhalf k hk hcard
  have hS_ge2 : 2 ≤ selected.card := by
    have hS3 : (selected.card : ℝ) = 1 + k + k * (k - 1) / 2 := by
      simpa using hcard.trans (binomialSum_three k)
    have : (2 : ℝ) ≤ (selected.card : ℝ) := by nlinarith
    exact_mod_cast this
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hC := chambers_card_le n normal offset hgp
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> omega
  apply boundary_of_nat_bound hk hcard
  set m := boundaryCard (chambers normal offset) selected
  by_cases hmn : n ≤ m
  · have hC := chambers_card_le n normal offset hgp
    have hquad : n * n + n + 2 ≤ 2 * (m * (m - 1) + 2) := by
      have hm2 : 2 ≤ m := le_trans hn2 hmn
      have : m * (m - 1) + m = m * m := by
        zify [show 1 ≤ m by omega]; ring
      nlinarith
    omega
  · have hm_lt : m < n := by omega
    by_cases hnoAllI : ∀ i : Fin n, ∃ r : Fin n,
        ¬ (segChamber normal offset hgp i r true ∈ selected ∧
           segChamber normal offset hgp i r false ∈ selected)
    · exact no_allI_bound normal offset hgp hn2 selected hsub hnoAllI hm_lt
    · push Not at hnoAllI
      obtain ⟨i0, hi0⟩ := hnoAllI
      let T := chambers normal offset \ selected
      have hT_noAllI : ∀ j : Fin n, ∃ r : Fin n,
          ¬ (segChamber normal offset hgp j r true ∈ T ∧
             segChamber normal offset hgp j r false ∈ T) := by
        intro j
        by_contra hall
        push Not at hall
        have hE : ∀ r : Fin n, segChamber normal offset hgp j r true ∉ selected ∧
            segChamber normal offset hgp j r false ∉ selected := fun r =>
          ⟨(Finset.mem_sdiff.mp (hall r).1).2, (Finset.mem_sdiff.mp (hall r).2).2⟩
        exact not_both_allI normal offset hgp selected i0 j hi0 hE
      have hm_eq : boundaryCard (chambers normal offset) T = m :=
        boundaryCard_sdiff normal offset hgp selected hsub
      have hT_bound := no_allI_bound normal offset hgp hn2 T Finset.sdiff_subset hT_noAllI
        (hm_eq.symm ▸ hm_lt)
      rw [hm_eq] at hT_bound
      have hST : selected.card ≤ T.card := by
        have hcard_sdiff := Finset.card_sdiff_of_subset hsub
        dsimp only [T]
        omega
      omega

end OMA.P_arxiv_2604_01061_R1_H1

theorem OMA.solution : OMA.R_arxiv_2604_01061_R1.H1 :=
  OMA.P_arxiv_2604_01061_R1_H1.main_planar

