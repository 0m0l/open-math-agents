import OMAStatements.S_mo_434336

/-!
# Disproof of MO-434336: No first-order formula defines connected components in R^n

Standalone Lean 4 disproof combining:
1. Cohen-Hormander real quantifier elimination (`IsSignDefinable`),
2. Active-domain collapse for `(R, +, *, -, 0, 1, S)` over finite `S : Finset R`,
3. Sparse base-`(D + 1)` generic order collapse and linear-order Ehrenfeucht-Fraisse game,
4. 3D quadratic two-strand braid encoding parity `Odd S.card` as connectedness in `R^3`.
-/

-- ============================================================
-- Section from MO434336/TarskiQE.lean
-- ============================================================

/-!
# Cohen-Hormander Quantifier Elimination for Real Polynomials

Semantic sign-table invariance for finite families of integer multivariate polynomials over `ℝ`,
yielding quantifier elimination for quantifier-free polynomial sign predicates (`IsSignDefinable`).
-/

namespace MO434336

open Polynomial
noncomputable section

/-- Three-valued sign of a real number. -/
inductive Sign : Type
  | neg
  | zero
  | pos
  deriving DecidableEq

/-- The sign of a real number. -/
def rsign (x : ℝ) : Sign :=
  if x < 0 then .neg else if x = 0 then .zero else .pos

lemma rsign_neg_iff {x : ℝ} : rsign x = .neg ↔ x < 0 := by
  unfold rsign
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1]
  · simp [h1]

lemma rsign_zero_iff {x : ℝ} : rsign x = .zero ↔ x = 0 := by
  unfold rsign
  split_ifs with h1 h2
  · simp [ne_of_lt h1]
  · simp [h2]
  · simp [h2]

lemma rsign_pos_iff {x : ℝ} : rsign x = .pos ↔ 0 < x := by
  unfold rsign
  split_ifs with h1 h2
  · simp [not_lt.mpr (le_of_lt h1)]
  · simp [h2]
  · have hpos : 0 < x := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
    simp [hpos]

lemma rsign_eq_of_neg {x y : ℝ} (h : rsign x = rsign y) : rsign (-x) = rsign (-y) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hy : y < 0 := rsign_neg_iff.mp (h ▸ rsign_neg_iff.mpr hx)
    rw [rsign_pos_iff.mpr (neg_pos.mpr hx), rsign_pos_iff.mpr (neg_pos.mpr hy)]
  · have hy : y = 0 := rsign_zero_iff.mp (h ▸ rsign_zero_iff.mpr rfl)
    rw [hy]
  · have hy : 0 < y := rsign_pos_iff.mp (h ▸ rsign_pos_iff.mpr hx)
    rw [rsign_neg_iff.mpr (neg_lt_zero.mpr hx), rsign_neg_iff.mpr (neg_lt_zero.mpr hy)]

lemma rsign_mul_congr {a a' b b' : ℝ}
    (ha : rsign a = rsign a') (hb : rsign b = rsign b') :
    rsign (a * b) = rsign (a' * b') := by
  rcases lt_trichotomy a 0 with ha1 | rfl | ha1 <;>
  rcases lt_trichotomy b 0 with hb1 | rfl | hb1
  · have ha' := rsign_neg_iff.mp (ha ▸ rsign_neg_iff.mpr ha1)
    have hb' := rsign_neg_iff.mp (hb ▸ rsign_neg_iff.mpr hb1)
    rw [rsign_pos_iff.mpr (mul_pos_of_neg_of_neg ha1 hb1),
        rsign_pos_iff.mpr (mul_pos_of_neg_of_neg ha' hb')]
  · have hb' := rsign_zero_iff.mp (hb ▸ rsign_zero_iff.mpr rfl)
    simp [hb']
  · have ha' := rsign_neg_iff.mp (ha ▸ rsign_neg_iff.mpr ha1)
    have hb' := rsign_pos_iff.mp (hb ▸ rsign_pos_iff.mpr hb1)
    rw [rsign_neg_iff.mpr (mul_neg_of_neg_of_pos ha1 hb1),
        rsign_neg_iff.mpr (mul_neg_of_neg_of_pos ha' hb')]
  · have ha' := rsign_zero_iff.mp (ha ▸ rsign_zero_iff.mpr rfl)
    simp [ha']
  · have ha' := rsign_zero_iff.mp (ha ▸ rsign_zero_iff.mpr rfl)
    simp [ha']
  · have ha' := rsign_zero_iff.mp (ha ▸ rsign_zero_iff.mpr rfl)
    simp [ha']
  · have ha' := rsign_pos_iff.mp (ha ▸ rsign_pos_iff.mpr ha1)
    have hb' := rsign_neg_iff.mp (hb ▸ rsign_neg_iff.mpr hb1)
    rw [rsign_neg_iff.mpr (mul_neg_of_pos_of_neg ha1 hb1),
        rsign_neg_iff.mpr (mul_neg_of_pos_of_neg ha' hb')]
  · have hb' := rsign_zero_iff.mp (hb ▸ rsign_zero_iff.mpr rfl)
    simp [hb']
  · have ha' := rsign_pos_iff.mp (ha ▸ rsign_pos_iff.mpr ha1)
    have hb' := rsign_pos_iff.mp (hb ▸ rsign_pos_iff.mpr hb1)
    rw [rsign_pos_iff.mpr (mul_pos ha1 hb1), rsign_pos_iff.mpr (mul_pos ha' hb')]

lemma rsign_pow_congr {a a' : ℝ} (ha : rsign a = rsign a') (n : ℕ) :
    rsign (a ^ n) = rsign (a' ^ n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact rsign_mul_congr ih ha

lemma rsign_cancel_left {a a' b b' : ℝ} (ha0 : a ≠ 0)
    (ha : rsign a = rsign a') (hab : rsign (a * b) = rsign (a' * b')) :
    rsign b = rsign b' := by
  have ha0' : a' ≠ 0 := by
    intro h0
    apply ha0
    exact rsign_zero_iff.mp (ha.trans (rsign_zero_iff.mpr h0))
  have hinv : rsign a⁻¹ = rsign a'⁻¹ := by
    rcases lt_trichotomy a 0 with hlt | rfl | hgt
    · have hlt' := rsign_neg_iff.mp (ha ▸ rsign_neg_iff.mpr hlt)
      rw [rsign_neg_iff.mpr (inv_lt_zero.mpr hlt), rsign_neg_iff.mpr (inv_lt_zero.mpr hlt')]
    · exact absurd rfl ha0
    · have hgt' := rsign_pos_iff.mp (ha ▸ rsign_pos_iff.mpr hgt)
      rw [rsign_pos_iff.mpr (inv_pos.mpr hgt), rsign_pos_iff.mpr (inv_pos.mpr hgt')]
  have hmul := rsign_mul_congr hinv hab
  rwa [inv_mul_cancel_left₀ ha0, inv_mul_cancel_left₀ ha0'] at hmul

/-! ### Polynomial truncation and symbolic pseudo-remainder -/

section PseudoRem

variable {R : Type*} [CommRing R]

/-- Truncate a polynomial to degree at most `k`. -/
def truncPoly (p : R[X]) (k : ℕ) : R[X] :=
  ∑ i ∈ Finset.range (k + 1), C (p.coeff i) * X ^ i

lemma coeff_truncPoly (p : R[X]) (k i : ℕ) :
    (truncPoly p k).coeff i = if i ≤ k then p.coeff i else 0 := by
  unfold truncPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hi : i ≤ k
  · have hmem : i ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hnot
      exact absurd hmem hnot
  · rw [if_neg hi]
    apply Finset.sum_eq_zero
    intro j hj
    have hlt : j < k + 1 := Finset.mem_range.mp hj
    have hne : i ≠ j := by omega
    simp [hne]

lemma natDegree_truncPoly_le (p : R[X]) (k : ℕ) : (truncPoly p k).natDegree ≤ k := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_truncPoly, if_neg (not_le.mpr hi)]

lemma map_truncPoly_eq {S : Type*} [CommRing S] (φ : R →+* S) (p : R[X]) (k : ℕ)
    (hdeg : (p.map φ).natDegree ≤ k) :
    (truncPoly p k).map φ = p.map φ := by
  ext i
  rw [coeff_map, coeff_truncPoly]
  split_ifs with hi
  · rw [coeff_map]
  · rw [map_zero]
    symm
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (not_le.mp hi))

/-- One step of pseudo-division of `f` by `g` assuming `g.natDegree ≤ k` and `k ≤ f.natDegree`. -/
def pseudoStep (f g : R[X]) (k : ℕ) : R[X] :=
  C (g.coeff k) * f - C (f.coeff f.natDegree) * X ^ (f.natDegree - k) * g

lemma natDegree_pseudoStep_lt (f g : R[X]) (k : ℕ)
    (hk1 : 1 ≤ k) (hg : g.natDegree ≤ k) (hfk : k ≤ f.natDegree) :
    (pseudoStep f g k).natDegree < f.natDegree := by
  have hd_pos : 0 < f.natDegree := lt_of_lt_of_le (by omega) hfk
  by_cases h0 : pseudoStep f g k = 0
  · rw [h0, natDegree_zero]; exact hd_pos
  · rw [Polynomial.natDegree_lt_iff_degree_lt h0, Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    unfold pseudoStep
    rw [coeff_sub, coeff_C_mul, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    by_cases hmk : f.natDegree - k ≤ m
    · rw [if_pos hmk]
      by_cases hmeq : m = f.natDegree
      · subst hmeq
        have hsub : f.natDegree - (f.natDegree - k) = k := by omega
        rw [hsub, mul_comm, sub_self]
      · have hmgt : f.natDegree < m := lt_of_le_of_ne hm (Ne.symm hmeq)
        have hf0 : f.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hmgt
        have hg0 : g.coeff (m - (f.natDegree - k)) = 0 := by
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          omega
        rw [hf0, hg0, mul_zero, mul_zero, sub_self]
    · rw [if_neg hmk]
      have hmgt : f.natDegree < m := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hmgt, mul_zero, mul_zero, sub_self]

/-- Symbolic pseudo-remainder returning `(exponent, remainder)` with `fuel` steps. -/
def pseudoRemAux : ℕ → R[X] → R[X] → ℕ → ℕ × R[X]
  | 0, f, _, _ => (0, f)
  | fuel + 1, f, g, k =>
      if k ≤ f.natDegree ∧ 1 ≤ k then
        let res := pseudoRemAux fuel (pseudoStep f g k) g k
        (res.1 + 1, res.2)
      else
        (0, f)

def pseudoRemPair (f g : R[X]) (k : ℕ) : ℕ × R[X] :=
  pseudoRemAux (f.natDegree + 1) f g k

def pseudoRem (f g : R[X]) (k : ℕ) : R[X] :=
  (pseudoRemPair f g k).2

def pseudoRemExp (f g : R[X]) (k : ℕ) : ℕ :=
  (pseudoRemPair f g k).1

lemma pseudoRemAux_spec (fuel : ℕ) (f g : R[X]) (k : ℕ)
    (hk1 : 1 ≤ k) (hg : g.natDegree ≤ k) (hfuel : f.natDegree < fuel + k) :
    (pseudoRemAux fuel f g k).2.natDegree < k ∧
    ∃ q : R[X],
      C (g.coeff k) ^ (pseudoRemAux fuel f g k).1 * f =
        q * g + (pseudoRemAux fuel f g k).2 := by
  induction fuel generalizing f with
  | zero =>
    simp only [pseudoRemAux, pow_zero, one_mul]
    exact ⟨by omega, 0, by simp⟩
  | succ n ih =>
    unfold pseudoRemAux
    by_cases hfk : k ≤ f.natDegree
    · rw [if_pos ⟨hfk, hk1⟩]
      have hlt : (pseudoStep f g k).natDegree < f.natDegree :=
        natDegree_pseudoStep_lt f g k hk1 hg hfk
      have hfuel' : (pseudoStep f g k).natDegree < n + k := by omega
      obtain ⟨hdeg, q, hq⟩ := ih (pseudoStep f g k) hfuel'
      refine ⟨hdeg, ?_⟩
      refine ⟨q + C (g.coeff k) ^ (pseudoRemAux n (pseudoStep f g k) g k).1 *
        (C (f.coeff f.natDegree) * X ^ (f.natDegree - k)), ?_⟩
      have hstep : C (g.coeff k) * f =
          pseudoStep f g k + C (f.coeff f.natDegree) * X ^ (f.natDegree - k) * g := by
        unfold pseudoStep
        ring
      calc
        C (g.coeff k) ^ ((pseudoRemAux n (pseudoStep f g k) g k).1 + 1) * f
            = C (g.coeff k) ^ (pseudoRemAux n (pseudoStep f g k) g k).1 *
              (C (g.coeff k) * f) := by rw [pow_succ]; ring
        _ = C (g.coeff k) ^ (pseudoRemAux n (pseudoStep f g k) g k).1 *
              pseudoStep f g k +
            C (g.coeff k) ^ (pseudoRemAux n (pseudoStep f g k) g k).1 *
              (C (f.coeff f.natDegree) * X ^ (f.natDegree - k)) * g := by
            rw [hstep]; ring
        _ = (q + C (g.coeff k) ^ (pseudoRemAux n (pseudoStep f g k) g k).1 *
              (C (f.coeff f.natDegree) * X ^ (f.natDegree - k))) * g +
            (pseudoRemAux n (pseudoStep f g k) g k).2 := by
            rw [hq]; ring
    · rw [if_neg (by tauto)]
      dsimp only
      exact ⟨by omega, 0, by simp⟩

lemma natDegree_pseudoRem_lt (f g : R[X]) (k : ℕ) (hk1 : 1 ≤ k) (hg : g.natDegree ≤ k) :
    (pseudoRem f g k).natDegree < k :=
  (pseudoRemAux_spec (f.natDegree + 1) f g k hk1 hg (by omega)).1

lemma pseudoRem_identity (f g : R[X]) (k : ℕ) (hk1 : 1 ≤ k) (hg : g.natDegree ≤ k) :
    ∃ q : R[X],
      C (g.coeff k) ^ (pseudoRemExp f g k) * f = q * g + pseudoRem f g k :=
  (pseudoRemAux_spec (f.natDegree + 1) f g k hk1 hg (by omega)).2

end PseudoRem

/-! ### Univariate real root lists, cells, and sign tables -/

/-- Sorted list of all real roots of all nonzero polynomials in `{P p | p ∈ F}`. -/
def allRoots {α : Type*} (F : Finset α) (P : α → ℝ[X]) : List ℝ :=
  (F.biUnion (fun p => (P p).roots.toFinset)).sort (· ≤ ·)

lemma pairwise_lt_allRoots {α : Type*} (F : Finset α) (P : α → ℝ[X]) :
    (allRoots F P).Pairwise (· < ·) := by
  have hle : (allRoots F P).Pairwise (· ≤ ·) := Finset.pairwise_sort _ (· ≤ ·)
  have hnd : (allRoots F P).Nodup := Finset.sort_nodup _ (· ≤ ·)
  rw [List.pairwise_iff_get] at hle ⊢
  intro i j hij
  have h1 := hle i j hij
  have hne : (allRoots F P).get i ≠ (allRoots F P).get j :=
    fun heq => (ne_of_lt hij) ((List.Nodup.get_inj_iff hnd).mp heq)
  exact lt_of_le_of_ne h1 hne

lemma nodup_allRoots {α : Type*} (F : Finset α) (P : α → ℝ[X]) : (allRoots F P).Nodup :=
  Finset.sort_nodup _ (· ≤ ·)

lemma get_lt_of_val_lt {rs : List ℝ} (hnd : rs.Pairwise (· < ·))
    {i j : Fin rs.length} (hij : i.val < j.val) : rs.get i < rs.get j :=
  List.pairwise_iff_get.mp hnd i j hij

lemma mem_allRoots_iff {α : Type*} (F : Finset α) (P : α → ℝ[X]) (x : ℝ) :
    x ∈ allRoots F P ↔ ∃ p ∈ F, P p ≠ 0 ∧ (P p).eval x = 0 := by
  unfold allRoots
  rw [Finset.mem_sort, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hpF, hx⟩
    rw [Multiset.mem_toFinset] at hx
    have hp0 : P p ≠ 0 := by
      intro h0; rw [h0] at hx; simp at hx
    exact ⟨p, hpF, hp0, (Polynomial.mem_roots hp0).mp hx⟩
  · rintro ⟨p, hpF, hp0, hpx⟩
    exact ⟨p, hpF, Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr hpx)⟩

/-- Number of elements of `rs` strictly less than `x`. -/
def countLt : List ℝ → ℝ → ℕ
  | [], _ => 0
  | a :: t, x => (if a < x then 1 else 0) + countLt t x

/-- Number of elements of `rs` less than or equal to `x`. -/
def countLe : List ℝ → ℝ → ℕ
  | [], _ => 0
  | a :: t, x => (if a ≤ x then 1 else 0) + countLe t x

/-- Cell index of `x : ℝ` relative to a strictly increasing list `rs : List ℝ`.
Even indices `0, 2, ..., 2k` are open intervals; odd indices `1, 3, ..., 2k-1` are roots. -/
def cellIdx (rs : List ℝ) (x : ℝ) : ℕ :=
  countLt rs x + countLe rs x

lemma countLt_le_length (rs : List ℝ) (x : ℝ) : countLt rs x ≤ rs.length := by
  induction rs with
  | nil => simp [countLt]
  | cons a t ih => simp only [countLt, List.length_cons]; split_ifs <;> omega

lemma countLe_le_length (rs : List ℝ) (x : ℝ) : countLe rs x ≤ rs.length := by
  induction rs with
  | nil => simp [countLe]
  | cons a t ih => simp only [countLe, List.length_cons]; split_ifs <;> omega

lemma countLt_le_countLe (rs : List ℝ) (x : ℝ) : countLt rs x ≤ countLe rs x := by
  induction rs with
  | nil => simp [countLt, countLe]
  | cons a t ih =>
    simp only [countLt, countLe]
    split_ifs with h1 h2
    · omega
    · exact absurd (le_of_lt h1) h2
    · omega
    · omega

lemma countLt_eq_zero_of_forall {rs : List ℝ} {x : ℝ} (h : ∀ r ∈ rs, ¬ r < x) :
    countLt rs x = 0 := by
  induction rs with
  | nil => rfl
  | cons a t ih =>
    simp only [countLt, if_neg (h a List.mem_cons_self), zero_add]
    exact ih (fun r hr => h r (List.mem_cons_of_mem a hr))

lemma countLe_eq_zero_of_forall {rs : List ℝ} {x : ℝ} (h : ∀ r ∈ rs, ¬ r ≤ x) :
    countLe rs x = 0 := by
  induction rs with
  | nil => rfl
  | cons a t ih =>
    simp only [countLe, if_neg (h a List.mem_cons_self), zero_add]
    exact ih (fun r hr => h r (List.mem_cons_of_mem a hr))

lemma countLt_eq_length_of_forall {rs : List ℝ} {x : ℝ} (h : ∀ r ∈ rs, r < x) :
    countLt rs x = rs.length := by
  induction rs with
  | nil => rfl
  | cons a t ih =>
    simp only [countLt, if_pos (h a List.mem_cons_self), List.length_cons]
    have := ih (fun r hr => h r (List.mem_cons_of_mem a hr))
    omega

lemma countLe_eq_length_of_forall {rs : List ℝ} {x : ℝ} (h : ∀ r ∈ rs, r ≤ x) :
    countLe rs x = rs.length := by
  induction rs with
  | nil => rfl
  | cons a t ih =>
    simp only [countLe, if_pos (h a List.mem_cons_self), List.length_cons]
    have := ih (fun r hr => h r (List.mem_cons_of_mem a hr))
    omega

lemma countLe_sub_countLt_le_one {rs : List ℝ} (hnd : rs.Pairwise (· < ·)) (x : ℝ) :
    countLe rs x ≤ countLt rs x + 1 := by
  induction rs with
  | nil => simp [countLt, countLe]
  | cons a t ih =>
    rw [List.pairwise_cons] at hnd
    simp only [countLt, countLe]
    by_cases hax : a < x
    · rw [if_pos hax, if_pos (le_of_lt hax)]
      have := ih hnd.2
      omega
    · by_cases haeq : a = x
      · subst haeq
        rw [if_neg (lt_irrefl a), if_pos (le_refl a)]
        rw [countLe_eq_zero_of_forall (fun r hr => not_le.mpr (hnd.1 r hr)),
            countLt_eq_zero_of_forall (fun r hr => not_lt.mpr (le_of_lt (hnd.1 r hr)))]
      · have hxa : x < a := lt_of_le_of_ne (not_lt.mp hax) (Ne.symm haeq)
        rw [if_neg (not_lt.mpr (le_of_lt hxa)), if_neg (not_le.mpr hxa)]
        have := ih hnd.2
        omega

lemma countLt_mono (rs : List ℝ) {x y : ℝ} (hxy : x ≤ y) : countLt rs x ≤ countLt rs y := by
  induction rs with
  | nil => simp [countLt]
  | cons a t ih =>
    simp only [countLt]
    split_ifs with h1 h2
    · omega
    · exact absurd (lt_of_lt_of_le h1 hxy) h2
    · omega
    · omega

lemma countLe_mono (rs : List ℝ) {x y : ℝ} (hxy : x ≤ y) : countLe rs x ≤ countLe rs y := by
  induction rs with
  | nil => simp [countLe]
  | cons a t ih =>
    simp only [countLe]
    split_ifs with h1 h2
    · omega
    · exact absurd (le_trans h1 hxy) h2
    · omega
    · omega

lemma countLe_le_countLt_of_lt (rs : List ℝ) {x y : ℝ} (hxy : x < y) :
    countLe rs x ≤ countLt rs y := by
  induction rs with
  | nil => simp [countLe, countLt]
  | cons a t ih =>
    simp only [countLe, countLt]
    split_ifs with h1 h2
    · omega
    · exact absurd (lt_of_le_of_lt h1 hxy) h2
    · omega
    · omega

lemma countLt_eq_countLe_of_not_mem {rs : List ℝ} {x : ℝ} (hx : x ∉ rs) :
    countLt rs x = countLe rs x := by
  induction rs with
  | nil => rfl
  | cons a t ih =>
    have hne : a ≠ x := fun h => hx (h ▸ List.mem_cons_self)
    have hnt : x ∉ t := fun h => hx (List.mem_cons_of_mem a h)
    simp only [countLt, countLe, ih hnt]
    by_cases hax : a < x
    · rw [if_pos hax, if_pos (le_of_lt hax)]
    · rw [if_neg hax, if_neg (fun hle => hax (lt_of_le_of_ne hle hne))]

lemma countLt_eq_card_fin (rs : List ℝ) (x : ℝ) :
    countLt rs x = (Finset.univ.filter (fun i : Fin rs.length => rs.get i < x)).card := by
  induction rs with
  | nil => simp [countLt]
  | cons a t ih =>
    simp only [countLt]
    symm
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    change (∑ i : Fin (t.length + 1), if (a :: t).get i < x then 1 else 0) = _
    rw [Fin.sum_univ_succ]
    congr 1
    rw [ih, Finset.card_eq_sum_ones, Finset.sum_filter]
    rfl

lemma countLe_eq_card_fin (rs : List ℝ) (x : ℝ) :
    countLe rs x = (Finset.univ.filter (fun i : Fin rs.length => rs.get i ≤ x)).card := by
  induction rs with
  | nil => simp [countLe]
  | cons a t ih =>
    simp only [countLe]
    symm
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    change (∑ i : Fin (t.length + 1), if (a :: t).get i ≤ x then 1 else 0) = _
    rw [Fin.sum_univ_succ]
    congr 1
    rw [ih, Finset.card_eq_sum_ones, Finset.sum_filter]
    rfl

lemma cellIdx_mono (rs : List ℝ) {x y : ℝ} (hxy : x ≤ y) : cellIdx rs x ≤ cellIdx rs y :=
  Nat.add_le_add (countLt_mono rs hxy) (countLe_mono rs hxy)

lemma cellIdx_le_two_mul_length (rs : List ℝ) (x : ℝ) : cellIdx rs x ≤ 2 * rs.length := by
  unfold cellIdx
  have h1 := countLt_le_length rs x
  have h2 := countLe_le_length rs x
  omega

lemma cellIdx_get {rs : List ℝ} (hnd : rs.Pairwise (· < ·)) (j : Fin rs.length) :
    cellIdx rs (rs.get j) = 2 * j.val + 1 := by
  induction rs with
  | nil => exact Fin.elim0 j
  | cons a t ih =>
    rw [List.pairwise_cons] at hnd
    cases j using Fin.cases with
    | zero =>
      change cellIdx (a :: t) a = 2 * 0 + 1
      simp only [cellIdx, countLt, countLe, if_neg (lt_irrefl a), if_pos (le_refl a)]
      rw [countLt_eq_zero_of_forall (fun r hr => not_lt.mpr (le_of_lt (hnd.1 r hr))),
          countLe_eq_zero_of_forall (fun r hr => not_le.mpr (hnd.1 r hr))]
    | succ i =>
      change cellIdx (a :: t) (t.get i) = 2 * (i.val + 1) + 1
      have ha : a < t.get i := hnd.1 (t.get i) (List.get_mem t i)
      simp only [cellIdx, countLt, countLe, if_pos ha, if_pos (le_of_lt ha)]
      have hrec := ih hnd.2 i
      unfold cellIdx at hrec
      omega

lemma countLt_strict_of_mem_between {rs : List ℝ} {x y r : ℝ} (hxy : x ≤ y)
    (hr : r ∈ rs) (h1 : ¬ r < x) (h2 : r < y) :
    countLt rs x < countLt rs y := by
  induction rs with
  | nil => simp at hr
  | cons a t ih =>
    simp only [countLt]
    rcases List.mem_cons.mp hr with rfl | hrt
    · rw [if_neg h1, if_pos h2]
      have := countLt_mono t hxy
      omega
    · have hrec := ih hrt
      split_ifs with ha1 ha2
      · omega
      · exact absurd (lt_of_lt_of_le ha1 hxy) ha2
      · omega
      · omega

lemma countLe_strict_of_mem_between {rs : List ℝ} {x y r : ℝ} (hxy : x ≤ y)
    (hr : r ∈ rs) (h1 : ¬ r ≤ x) (h2 : r ≤ y) :
    countLe rs x < countLe rs y := by
  induction rs with
  | nil => simp at hr
  | cons a t ih =>
    simp only [countLe]
    rcases List.mem_cons.mp hr with rfl | hrt
    · rw [if_neg h1, if_pos h2]
      have := countLe_mono t hxy
      omega
    · have hrec := ih hrt
      split_ifs with ha1 ha2
      · omega
      · exact absurd (le_trans ha1 hxy) ha2
      · omega
      · omega

lemma cellIdx_eq_iff_no_root_between {rs : List ℝ}
    {x y : ℝ} (hxy : x ≤ y) :
    cellIdx rs x = cellIdx rs y ↔
      (x = y ∨ (x < y ∧ ∀ r ∈ rs, ¬ (x ≤ r ∧ r ≤ y))) := by
  constructor
  · intro heq
    by_cases hxyeq : x = y
    · exact Or.inl hxyeq
    · right
      refine ⟨lt_of_le_of_ne hxy hxyeq, ?_⟩
      intro r hr ⟨hxr, hry⟩
      have h1 := countLt_mono rs hxy
      have h2 := countLe_mono rs hxy
      unfold cellIdx at heq
      by_cases hxr_lt : x < r
      · have hstrict := countLe_strict_of_mem_between hxy hr (not_le.mpr hxr_lt) hry
        omega
      · have hreq : r = x := le_antisymm (not_lt.mp hxr_lt) hxr
        subst hreq
        have hstrict := countLt_strict_of_mem_between hxy hr (lt_irrefl r) (lt_of_le_of_ne hxy hxyeq)
        omega
  · rintro (rfl | ⟨hxy', hno⟩)
    · rfl
    · unfold cellIdx
      have h1 : countLt rs x = countLt rs y := by
        rw [countLt_eq_card_fin, countLt_eq_card_fin]
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hlt; exact lt_trans hlt hxy'
        · intro hry; by_contra hnot
          exact hno (rs.get i) (List.get_mem rs i) ⟨not_lt.mp hnot, le_of_lt hry⟩
      have h2 : countLe rs x = countLe rs y := by
        rw [countLe_eq_card_fin, countLe_eq_card_fin]
        congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hle; exact le_trans hle hxy
        · intro hry; by_contra hnot
          exact hno (rs.get i) (List.get_mem rs i) ⟨le_of_lt (not_le.mp hnot), hry⟩
      rw [h1, h2]

lemma cellIdx_odd_iff_mem {rs : List ℝ} (hnd : rs.Pairwise (· < ·)) (x : ℝ) :
    Odd (cellIdx rs x) ↔ x ∈ rs := by
  constructor
  · intro hodd
    by_contra hnot
    have heq := countLt_eq_countLe_of_not_mem hnot
    unfold cellIdx at hodd
    rw [heq] at hodd
    rcases hodd with ⟨k, hk⟩
    omega
  · intro hx
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hx
    rw [cellIdx_get hnd j]
    exact ⟨j.val, rfl⟩

lemma card_fin_lt (n k : ℕ) (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < k)).card = k := by
  have hset : (Finset.univ.filter (fun i : Fin n => i.val < k)).card = (Finset.range k).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi; simp at hi ⊢; exact hi
    · intro i _ j _ hij; exact Fin.ext hij
    · intro j hj; simp at hj; exact ⟨⟨j, by omega⟩, by simp [hj], rfl⟩
  simpa using hset

lemma exists_x_of_cellIdx_le {rs : List ℝ} (hnd : rs.Pairwise (· < ·))
    {c : ℕ} (hc : c ≤ 2 * rs.length) :
    ∃ x : ℝ, cellIdx rs x = c := by
  by_cases hodd : c % 2 = 1
  · have hj : c / 2 < rs.length := by omega
    refine ⟨rs.get ⟨c / 2, hj⟩, ?_⟩
    rw [cellIdx_get hnd ⟨c / 2, hj⟩]
    dsimp only
    omega
  · by_cases h0 : c / 2 = 0
    · by_cases hnil : rs = []
      · refine ⟨0, ?_⟩
        subst hnil
        simp [cellIdx, countLt, countLe]; omega
      · have hpos : 0 < rs.length := List.length_pos_of_ne_nil hnil
        let r0 := rs.get ⟨0, hpos⟩
        refine ⟨r0 - 1, ?_⟩
        have hall : ∀ r ∈ rs, r0 - 1 < r := by
          intro r hr
          obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
          by_cases hi : i.val = 0
          · have : i = ⟨0, hpos⟩ := Fin.ext hi
            rw [this]; linarith
          · have hlt := get_lt_of_val_lt hnd (i := ⟨0, hpos⟩) (j := i) (by dsimp; omega)
            linarith
        unfold cellIdx
        rw [countLt_eq_zero_of_forall (fun r hr => not_lt.mpr (le_of_lt (hall r hr))),
            countLe_eq_zero_of_forall (fun r hr => not_le.mpr (hall r hr))]
        omega
    · by_cases htop : c / 2 = rs.length
      · have hpos : 0 < rs.length := by omega
        let rlast := rs.get ⟨rs.length - 1, by omega⟩
        refine ⟨rlast + 1, ?_⟩
        have hall : ∀ r ∈ rs, r < rlast + 1 := by
          intro r hr
          obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hr
          by_cases hi : i.val = rs.length - 1
          · have : i = ⟨rs.length - 1, by omega⟩ := Fin.ext hi
            rw [this]; linarith
          · have hlt := get_lt_of_val_lt hnd (i := i) (j := ⟨rs.length - 1, by omega⟩) (by dsimp; omega)
            linarith
        unfold cellIdx
        rw [countLt_eq_length_of_forall hall,
            countLe_eq_length_of_forall (fun r hr => le_of_lt (hall r hr))]
        omega
      · let k := c / 2
        have hk1 : k - 1 < rs.length := by omega
        have hk2 : k < rs.length := by omega
        let a := rs.get ⟨k - 1, hk1⟩
        let b := rs.get ⟨k, hk2⟩
        have hab : a < b := get_lt_of_val_lt hnd (i := ⟨k - 1, hk1⟩) (j := ⟨k, hk2⟩) (by dsimp; omega)
        let m := (a + b) / 2
        have ham : a < m := by dsimp only [m]; linarith
        have hmb : m < b := by dsimp only [m]; linarith
        refine ⟨m, ?_⟩
        have hmem : ∀ i : Fin rs.length, rs.get i < m ↔ i.val < k := by
          intro i
          constructor
          · intro hlt
            by_contra hge
            have hle : k ≤ i.val := not_lt.mp hge
            by_cases heq : i.val = k
            · have : i = ⟨k, hk2⟩ := Fin.ext heq; rw [this] at hlt; linarith
            · have hbi := get_lt_of_val_lt hnd (i := ⟨k, hk2⟩) (j := i) (by dsimp; omega)
              linarith
          · intro hi
            by_cases heq : i.val = k - 1
            · have : i = ⟨k - 1, hk1⟩ := Fin.ext heq; rw [this]; exact ham
            · have hia := get_lt_of_val_lt hnd (i := i) (j := ⟨k - 1, hk1⟩) (by dsimp; omega)
              linarith
        have hnotmem : m ∉ rs := by
          intro hmr
          obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmr
          by_cases hik : i.val < k
          · have := (hmem i).mpr hik; linarith
          · by_cases heq : i.val = k
            · have : i = ⟨k, hk2⟩ := Fin.ext heq; rw [this] at hi; linarith
            · have hbi := get_lt_of_val_lt hnd (i := ⟨k, hk2⟩) (j := i) (by dsimp; omega)
              linarith
        have hcnt : countLt rs m = k := by
          rw [countLt_eq_card_fin]
          have hfeq : Finset.univ.filter (fun i : Fin rs.length => rs.get i < m) =
              Finset.univ.filter (fun i : Fin rs.length => i.val < k) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hmem i
          rw [hfeq, card_fin_lt rs.length k (by omega)]
        unfold cellIdx
        rw [← countLt_eq_countLe_of_not_mem hnotmem, hcnt]
        omega

lemma rsign_const_on_cell {α : Type*} {F : Finset α} {P : α → ℝ[X]} {p : α} (hp : p ∈ F)
    {x y : ℝ} (hcell : cellIdx (allRoots F P) x = cellIdx (allRoots F P) y) :
    rsign ((P p).eval x) = rsign ((P p).eval y) := by
  by_cases hp0 : P p = 0
  · rw [hp0]; simp
  · wlog hxy : x ≤ y generalizing x y
    · exact (this hcell.symm (le_of_not_ge hxy)).symm
    rcases (cellIdx_eq_iff_no_root_between hxy).mp hcell with rfl | ⟨_, hno⟩
    · rfl
    · have hnoroot : ∀ z ∈ Set.Icc x y, (P p).eval z ≠ 0 := by
        intro z hz hev
        exact hno z ((mem_allRoots_iff F P z).mpr ⟨p, hp, hp0, hev⟩) hz
      rcases lt_trichotomy ((P p).eval x) 0 with hx | hx | hx
      · have hy : (P p).eval y < 0 := by
          by_contra hge
          have h0 : (0 : ℝ) ∈ Set.Icc ((P p).eval x) ((P p).eval y) := ⟨le_of_lt hx, not_lt.mp hge⟩
          obtain ⟨z, hz, hev⟩ := intermediate_value_Icc hxy (P p).continuous.continuousOn h0
          exact hnoroot z hz hev
        rw [rsign_neg_iff.mpr hx, rsign_neg_iff.mpr hy]
      · exact absurd hx (hnoroot x ⟨le_refl x, hxy⟩)
      · have hy : 0 < (P p).eval y := by
          by_contra hle
          have h0 : (0 : ℝ) ∈ Set.Icc ((P p).eval y) ((P p).eval x) := ⟨not_lt.mp hle, le_of_lt hx⟩
          obtain ⟨z, hz, hev⟩ := intermediate_value_Icc' hxy (P p).continuous.continuousOn h0
          exact hnoroot z hz hev
        rw [rsign_pos_iff.mpr hx, rsign_pos_iff.mpr hy]

/-- Semantic sign-table equivalence of two families of real polynomials indexed by `F`. -/
structure SameSignTable {α : Type*} (F : Finset α) (P Q : α → ℝ[X]) : Prop where
  roots_len : (allRoots F P).length = (allRoots F Q).length
  sign_eq : ∀ x y : ℝ, cellIdx (allRoots F P) x = cellIdx (allRoots F Q) y →
    ∀ p ∈ F, rsign ((P p).eval x) = rsign ((Q p).eval y)

lemma SameSignTable.exists_same_signs {α : Type*} {F : Finset α} {P Q : α → ℝ[X]}
    (h : SameSignTable F P Q) (x : ℝ) :
    ∃ y : ℝ, ∀ p ∈ F, rsign ((P p).eval x) = rsign ((Q p).eval y) := by
  have hc : cellIdx (allRoots F P) x ≤ 2 * (allRoots F Q).length := by
    rw [← h.roots_len]
    exact cellIdx_le_two_mul_length _ x
  obtain ⟨y, hy⟩ := exists_x_of_cellIdx_le (pairwise_lt_allRoots F Q) hc
  exact ⟨y, h.sign_eq x y hy.symm⟩

/-! ### Helper lemmas for univariate real polynomials on open intervals -/

lemma eval_at_pos_inf_sign (p : ℝ[X]) (hdeg : 1 ≤ p.natDegree) :
    ∃ M : ℝ, ∀ x : ℝ, M < x → rsign (p.eval x) = rsign p.leadingCoeff := by
  have hp0 : p ≠ 0 := by intro h0; subst h0; simp at hdeg
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp0
  have hdp : 0 < p.degree := by
    rw [Polynomial.degree_eq_natDegree hp0]
    exact_mod_cast hdeg
  rcases lt_or_gt_of_ne hlc with hneg | hpos
  · have ht := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (-p)
      (by rwa [Polynomial.degree_neg])
      (by rw [Polynomial.leadingCoeff_neg]; linarith)
    rw [Filter.tendsto_atTop_atTop] at ht
    obtain ⟨M, hM⟩ := ht 1
    refine ⟨M, fun x hx => ?_⟩
    have h1 : 1 ≤ (-p).eval x := hM x (le_of_lt hx)
    simp only [eval_neg] at h1
    rw [rsign_neg_iff.mpr (by linarith), rsign_neg_iff.mpr hneg]
  · have ht := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg p hdp (le_of_lt hpos)
    rw [Filter.tendsto_atTop_atTop] at ht
    obtain ⟨M, hM⟩ := ht 1
    refine ⟨M, fun x hx => ?_⟩
    have h1 : 1 ≤ p.eval x := hM x (le_of_lt hx)
    rw [rsign_pos_iff.mpr (by linarith), rsign_pos_iff.mpr hpos]

lemma eval_at_neg_inf_sign (p : ℝ[X]) (hdeg : 1 ≤ p.natDegree) :
    ∃ M : ℝ, ∀ x : ℝ, x < M → rsign (p.eval x) = rsign ((-1 : ℝ) ^ p.natDegree * p.leadingCoeff) := by
  let q : ℝ[X] := p.comp (-X)
  have hnegX : (-X : ℝ[X]).natDegree = 1 := by simp
  have hqdeg : q.natDegree = p.natDegree := by
    change (p.comp (-X)).natDegree = p.natDegree
    rw [Polynomial.natDegree_comp, hnegX, mul_one]
  have hqlc : q.leadingCoeff = (-1 : ℝ) ^ p.natDegree * p.leadingCoeff := by
    have hcomp : q.leadingCoeff = p.leadingCoeff * ((-X : ℝ[X]).leadingCoeff) ^ p.natDegree := by
      have hne : (-X : ℝ[X]).natDegree ≠ 0 := by simp
      simpa [q] using Polynomial.leadingCoeff_comp hne (p := p)
    rw [hcomp, Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_X, mul_comm]
  obtain ⟨M, hM⟩ := eval_at_pos_inf_sign q (hqdeg ▸ hdeg)
  refine ⟨-M, fun x hx => ?_⟩
  have h1 := hM (-x) (by linarith)
  have hev : q.eval (-x) = p.eval x := by simp [q]
  rw [hev, hqlc] at h1
  exact h1

lemma strictMono_or_strictAnti_on_no_deriv_root (p : ℝ[X]) {I : Set ℝ} (hconv : Convex ℝ I)
    (hopen : IsOpen I) (hnd : ∀ x ∈ I, (derivative p).eval x ≠ 0) :
    (∀ x ∈ I, 0 < (derivative p).eval x) ∧ StrictMonoOn (fun x => p.eval x) I ∨
    (∀ x ∈ I, (derivative p).eval x < 0) ∧ StrictAntiOn (fun x => p.eval x) I := by
  by_cases hne : I.Nonempty
  · obtain ⟨x0, hx0⟩ := hne
    have hne0 := hnd x0 hx0
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · right
      have hall : ∀ x ∈ I, (derivative p).eval x < 0 := by
        intro x hx
        by_contra hge
        have hge' : 0 ≤ (derivative p).eval x := not_lt.mp hge
        rcases le_total x0 x with hle | hle
        · have hsub : Set.Icc x0 x ⊆ I := hconv.ordConnected.out hx0 hx
          obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hle (derivative p).continuous.continuousOn
            (⟨le_of_lt hneg, hge'⟩ : (0 : ℝ) ∈ Set.Icc _ _)
          exact hnd c (hsub hc) hce
        · have hsub : Set.Icc x x0 ⊆ I := hconv.ordConnected.out hx hx0
          obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hle (derivative p).continuous.continuousOn
            (⟨le_of_lt hneg, hge'⟩ : (0 : ℝ) ∈ Set.Icc _ _)
          exact hnd c (hsub hc) hce
      refine ⟨hall, strictAntiOn_of_deriv_neg hconv p.continuous.continuousOn ?_⟩
      intro x hx
      rw [hopen.interior_eq] at hx
      rw [(Polynomial.hasDerivAt p x).deriv]
      exact hall x hx
    · left
      have hall : ∀ x ∈ I, 0 < (derivative p).eval x := by
        intro x hx
        by_contra hle
        have hle' : (derivative p).eval x ≤ 0 := not_lt.mp hle
        rcases le_total x0 x with hle0 | hle0
        · have hsub : Set.Icc x0 x ⊆ I := hconv.ordConnected.out hx0 hx
          obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hle0 (derivative p).continuous.continuousOn
            (⟨hle', le_of_lt hpos⟩ : (0 : ℝ) ∈ Set.Icc _ _)
          exact hnd c (hsub hc) hce
        · have hsub : Set.Icc x x0 ⊆ I := hconv.ordConnected.out hx hx0
          obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hle0 (derivative p).continuous.continuousOn
            (⟨hle', le_of_lt hpos⟩ : (0 : ℝ) ∈ Set.Icc _ _)
          exact hnd c (hsub hc) hce
      refine ⟨hall, strictMonoOn_of_deriv_pos hconv p.continuous.continuousOn ?_⟩
      intro x hx
      rw [hopen.interior_eq] at hx
      rw [(Polynomial.hasDerivAt p x).deriv]
      exact hall x hx
  · left
    rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨by simp, by simp [StrictMonoOn]⟩

lemma unique_root_on_interval_of_no_deriv_root (p : ℝ[X]) {I : Set ℝ}
    (hconv : Convex ℝ I) (hopen : IsOpen I) (hnd : ∀ x ∈ I, (derivative p).eval x ≠ 0)
    {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hpa : p.eval a = 0) (hpb : p.eval b = 0) :
    a = b := by
  rcases strictMono_or_strictAnti_on_no_deriv_root p hconv hopen hnd with ⟨_, hmono⟩ | ⟨_, hanti⟩
  · exact hmono.injOn ha hb (hpa.trans hpb.symm)
  · exact hanti.injOn ha hb (hpa.trans hpb.symm)

/-! ### Open intervals determined by a sorted root list -/

/-- The `j`-th open interval (for `0 ≤ j ≤ rs.length`) determined by `rs : List ℝ`. -/
def openInterval (rs : List ℝ) (j : ℕ) : Set ℝ :=
  {x : ℝ | (∀ i : Fin rs.length, i.val < j → rs.get i < x) ∧
           (∀ i : Fin rs.length, j ≤ i.val → x < rs.get i)}

lemma mem_openInterval_iff_cellIdx {rs : List ℝ} (hnd : rs.Pairwise (· < ·))
    {j : ℕ} (hj : j ≤ rs.length) (x : ℝ) :
    x ∈ openInterval rs j ↔ cellIdx rs x = 2 * j := by
  constructor
  · rintro ⟨hleft, hright⟩
    have hnotmem : x ∉ rs := by
      intro hmem
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hmem
      by_cases hij : i.val < j
      · exact lt_irrefl x (hi ▸ hleft i hij)
      · exact lt_irrefl x (hi ▸ hright i (not_lt.mp hij))
    have h1 : countLt rs x = j := by
      rw [countLt_eq_card_fin]
      have hfeq : Finset.univ.filter (fun i : Fin rs.length => rs.get i < x) =
          Finset.univ.filter (fun i : Fin rs.length => i.val < j) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hlt => by by_contra hge; exact lt_asymm hlt (hright i (not_lt.mp hge)), hleft i⟩
      rw [hfeq, card_fin_lt rs.length j hj]
    unfold cellIdx
    rw [← countLt_eq_countLe_of_not_mem hnotmem, h1]
    omega
  · intro hcell
    have hnotodd : ¬ Odd (cellIdx rs x) := by
      rw [hcell]; intro ⟨k, hk⟩; omega
    have hnotmem : x ∉ rs := mt (cellIdx_odd_iff_mem hnd x).mpr hnotodd
    have h1 : countLt rs x = j := by
      have heq := countLt_eq_countLe_of_not_mem hnotmem
      unfold cellIdx at hcell
      omega
    constructor
    · intro i hij
      by_contra hge
      have hxi : x < rs.get i := lt_of_le_of_ne (not_lt.mp hge)
        (fun he => hnotmem (he ▸ List.get_mem rs i))
      have hsub := countLt_mono rs (le_of_lt hxi)
      have hget := cellIdx_get hnd i
      have hle1 := countLt_le_countLe rs (rs.get i)
      have hle2 := countLe_sub_countLt_le_one hnd (rs.get i)
      unfold cellIdx at hget
      omega
    · intro i hij
      by_contra hge
      have hix : rs.get i < x := lt_of_le_of_ne (not_lt.mp hge)
        (fun he => hnotmem (he.symm ▸ List.get_mem rs i))
      have hsub := countLe_le_countLt_of_lt rs hix
      have hget := cellIdx_get hnd i
      have hle1 := countLt_le_countLe rs (rs.get i)
      have hle2 := countLe_sub_countLt_le_one hnd (rs.get i)
      unfold cellIdx at hget
      omega

lemma isOpen_openInterval (rs : List ℝ) (j : ℕ) : IsOpen (openInterval rs j) := by
  have heq : openInterval rs j =
      (⋂ i : {i : Fin rs.length // i.val < j}, Set.Ioi (rs.get i.1)) ∩
      (⋂ i : {i : Fin rs.length // j ≤ i.val}, Set.Iio (rs.get i.1)) := by
    ext x
    simp [openInterval]
  rw [heq]
  exact (isOpen_iInter_of_finite (fun _ => isOpen_Ioi)).inter
    (isOpen_iInter_of_finite (fun _ => isOpen_Iio))

lemma convex_openInterval (rs : List ℝ) (j : ℕ) : Convex ℝ (openInterval rs j) := by
  have heq : openInterval rs j =
      (⋂ i : {i : Fin rs.length // i.val < j}, Set.Ioi (rs.get i.1)) ∩
      (⋂ i : {i : Fin rs.length // j ≤ i.val}, Set.Iio (rs.get i.1)) := by
    ext x
    simp [openInterval]
  rw [heq]
  exact (convex_iInter (fun _ => convex_Ioi _)).inter (convex_iInter (fun _ => convex_Iio _))

/-! ### Endpoint and interval helpers -/

lemma exists_root_in_openInterval_iff {rs : List ℝ} {j : ℕ} (p : ℝ[X])
    (hndp : ∀ x ∈ openInterval rs j, (derivative p).eval x ≠ 0) :
    (∃ x ∈ openInterval rs j, p.eval x = 0) ↔
      (∃ a ∈ openInterval rs j, p.eval a < 0) ∧ (∃ b ∈ openInterval rs j, 0 < p.eval b) := by
  constructor
  · rintro ⟨x0, hx0, hpx0⟩
    have hopen := isOpen_openInterval rs j
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x0 hx0
    have hl : x0 - ε / 2 ∈ openInterval rs j := hball (by
      rw [Metric.mem_ball, Real.dist_eq]; rw [show x0 - ε / 2 - x0 = -(ε / 2) by ring, abs_neg,
        abs_of_pos (half_pos hε)]; linarith)
    have hr : x0 + ε / 2 ∈ openInterval rs j := hball (by
      rw [Metric.mem_ball, Real.dist_eq]; rw [show x0 + ε / 2 - x0 = ε / 2 by ring,
        abs_of_pos (half_pos hε)]; linarith)
    rcases strictMono_or_strictAnti_on_no_deriv_root p (convex_openInterval rs j) hopen hndp with
      ⟨_, hmono⟩ | ⟨_, hanti⟩
    · exact ⟨⟨x0 - ε / 2, hl, hpx0 ▸ hmono hl hx0 (by linarith)⟩,
             ⟨x0 + ε / 2, hr, hpx0 ▸ hmono hx0 hr (by linarith)⟩⟩
    · exact ⟨⟨x0 + ε / 2, hr, hpx0 ▸ hanti hx0 hr (by linarith)⟩,
             ⟨x0 - ε / 2, hl, hpx0 ▸ hanti hl hx0 (by linarith)⟩⟩
  · rintro ⟨⟨a, ha, hpa⟩, ⟨b, hb, hpb⟩⟩
    have hconv := convex_openInterval rs j
    rcases le_total a b with hab | hba
    · obtain ⟨c, hc, hpc⟩ := intermediate_value_Icc hab p.continuous.continuousOn
        (⟨le_of_lt hpa, le_of_lt hpb⟩ : (0 : ℝ) ∈ Set.Icc _ _)
      exact ⟨c, hconv.ordConnected.out ha hb hc, hpc⟩
    · obtain ⟨c, hc, hpc⟩ := intermediate_value_Icc' hba p.continuous.continuousOn
        (⟨le_of_lt hpa, le_of_lt hpb⟩ : (0 : ℝ) ∈ Set.Icc _ _)
      exact ⟨c, hconv.ordConnected.out hb ha hc, hpc⟩

lemma exists_near_left_endpoint {rs : List ℝ} (hnd : rs.Pairwise (· < ·))
    {j : ℕ} (hj : j ≤ rs.length) (h0 : 0 < j) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, δ < ε ∧ rs.get ⟨j - 1, by omega⟩ + δ ∈ openInterval rs j := by
  let L := rs.get ⟨j - 1, by omega⟩
  by_cases htop : j < rs.length
  · let R := rs.get ⟨j, htop⟩
    have hLR : L < R := get_lt_of_val_lt hnd (i := ⟨j - 1, by omega⟩) (j := ⟨j, htop⟩) (by dsimp; omega)
    let δ := min (ε / 2) ((R - L) / 2)
    have hδ0 : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hLR))
    have hδ2 : δ ≤ (R - L) / 2 := min_le_right _ _
    refine ⟨δ, hδ0, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε), ?_, ?_⟩
    · intro i hij
      by_cases hieq : i.val = j - 1
      · have : i = ⟨j - 1, by omega⟩ := Fin.ext hieq; rw [this]; linarith
      · have hlt := get_lt_of_val_lt hnd (i := i) (j := ⟨j - 1, by omega⟩) (by dsimp; omega)
        linarith
    · intro i hij
      by_cases hieq : i.val = j
      · have : i = ⟨j, htop⟩ := Fin.ext hieq; rw [this]; linarith
      · have hlt := get_lt_of_val_lt hnd (i := ⟨j, htop⟩) (j := i) (by dsimp; omega)
        linarith
  · refine ⟨ε / 2, half_pos hε, half_lt_self hε, ?_, ?_⟩
    · intro i hij
      by_cases hieq : i.val = j - 1
      · have : i = ⟨j - 1, by omega⟩ := Fin.ext hieq; rw [this]; linarith
      · have hlt := get_lt_of_val_lt hnd (i := i) (j := ⟨j - 1, by omega⟩) (by dsimp; omega)
        linarith
    · intro i hij; omega

lemma exists_near_right_endpoint {rs : List ℝ} (hnd : rs.Pairwise (· < ·))
    {j : ℕ} (htop : j < rs.length) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, δ < ε ∧ rs.get ⟨j, htop⟩ - δ ∈ openInterval rs j := by
  let R := rs.get ⟨j, htop⟩
  by_cases h0 : 0 < j
  · let L := rs.get ⟨j - 1, by omega⟩
    have hLR : L < R := get_lt_of_val_lt hnd (i := ⟨j - 1, by omega⟩) (j := ⟨j, htop⟩) (by dsimp; omega)
    let δ := min (ε / 2) ((R - L) / 2)
    have hδ0 : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hLR))
    have hδ2 : δ ≤ (R - L) / 2 := min_le_right _ _
    refine ⟨δ, hδ0, lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε), ?_, ?_⟩
    · intro i hij
      by_cases hieq : i.val = j - 1
      · have : i = ⟨j - 1, by omega⟩ := Fin.ext hieq; rw [this]; linarith
      · have hlt := get_lt_of_val_lt hnd (i := i) (j := ⟨j - 1, by omega⟩) (by dsimp; omega)
        linarith
    · intro i hij
      by_cases hieq : i.val = j
      · have : i = ⟨j, htop⟩ := Fin.ext hieq; rw [this]; linarith
      · have hlt := get_lt_of_val_lt hnd (i := ⟨j, htop⟩) (j := i) (by dsimp; omega)
        linarith
  · refine ⟨ε / 2, half_pos hε, half_lt_self hε, ?_, ?_⟩
    · intro i hij; omega
    · intro i hij
      by_cases hieq : i.val = j
      · have : i = ⟨j, htop⟩ := Fin.ext hieq; rw [this]; linarith
      · have hlt := get_lt_of_val_lt hnd (i := ⟨j, htop⟩) (j := i) (by dsimp; omega)
        linarith

lemma Ioo_left_subset_openInterval {rs : List ℝ} (hnd : rs.Pairwise (· < ·))
    {j : ℕ} (hj : j ≤ rs.length) (h0 : 0 < j) {x : ℝ} (hx : x ∈ openInterval rs j) :
    Set.Ioo (rs.get ⟨j - 1, by omega⟩) x ⊆ openInterval rs j := by
  intro z ⟨hz1, hz2⟩
  refine ⟨fun i hij => ?_, fun i hij => lt_trans hz2 (hx.2 i hij)⟩
  by_cases hieq : i.val = j - 1
  · have : i = ⟨j - 1, by omega⟩ := Fin.ext hieq; rw [this]; exact hz1
  · exact lt_trans (get_lt_of_val_lt hnd (i := i) (j := ⟨j - 1, by omega⟩) (by dsimp; omega)) hz1

lemma Ioo_right_subset_openInterval {rs : List ℝ} (hnd : rs.Pairwise (· < ·))
    {j : ℕ} (htop : j < rs.length) {x : ℝ} (hx : x ∈ openInterval rs j) :
    Set.Ioo x (rs.get ⟨j, htop⟩) ⊆ openInterval rs j := by
  intro z ⟨hz1, hz2⟩
  refine ⟨fun i hij => lt_trans (hx.1 i hij) hz1, fun i hij => ?_⟩
  by_cases hieq : i.val = j
  · have : i = ⟨j, htop⟩ := Fin.ext hieq; rw [this]; exact hz2
  · exact lt_trans hz2 (get_lt_of_val_lt hnd (i := ⟨j, htop⟩) (j := i) (by dsimp; omega))

lemma exists_root_in_openInterval_iff_ends {rs : List ℝ} (hnd : rs.Pairwise (· < ·))
    {j : ℕ} (hj : j ≤ rs.length) (p : ℝ[X]) (hdeg : 1 ≤ p.natDegree)
    (hndp : ∀ x ∈ openInterval rs j, (derivative p).eval x ≠ 0) :
    (∃ x ∈ openInterval rs j, p.eval x = 0) ↔
      let sL : Sign :=
        if h0 : 0 < j then rsign (p.eval (rs.get ⟨j - 1, by omega⟩))
        else rsign ((-1 : ℝ) ^ p.natDegree * p.leadingCoeff)
      let sR : Sign :=
        if htop : j < rs.length then rsign (p.eval (rs.get ⟨j, htop⟩))
        else rsign p.leadingCoeff
      (sL = .neg ∧ sR = .pos) ∨ (sL = .pos ∧ sR = .neg) := by
  dsimp only
  have hconv := convex_openInterval rs j
  have hopen := isOpen_openInterval rs j
  let sL : Sign :=
    if h0 : 0 < j then rsign (p.eval (rs.get ⟨j - 1, by omega⟩))
    else rsign ((-1 : ℝ) ^ p.natDegree * p.leadingCoeff)
  let sR : Sign :=
    if htop : j < rs.length then rsign (p.eval (rs.get ⟨j, htop⟩))
    else rsign p.leadingCoeff
  have hL_neg : sL = .neg → ∃ a ∈ openInterval rs j, p.eval a < 0 := by
    intro hs
    by_cases h0 : 0 < j
    · have hpL : p.eval (rs.get ⟨j - 1, by omega⟩) < 0 := by
        simp only [sL, dif_pos h0] at hs; exact rsign_neg_iff.mp hs
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp
        (p.continuous.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hpL))
      obtain ⟨δ, hδ0, hδε, hmemI⟩ := exists_near_left_endpoint hnd hj h0 ε hε
      refine ⟨rs.get ⟨j - 1, by omega⟩ + δ, hmemI, hsub ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ0]; exact hδε
    · simp only [sL, dif_neg h0] at hs
      obtain ⟨M, hM⟩ := eval_at_neg_inf_sign p hdeg
      by_cases hnil : rs = []
      · refine ⟨M - 1, ?_, rsign_neg_iff.mp ((hM (M - 1) (by linarith)).trans hs)⟩
        subst hnil; simp [openInterval]
      · have hpos : 0 < rs.length := List.length_pos_of_ne_nil hnil
        let r0 := rs.get ⟨0, hpos⟩
        refine ⟨min M r0 - 1, ⟨fun i hi => by omega, fun i _ => ?_⟩,
          rsign_neg_iff.mp ((hM _ (by linarith [min_le_left M r0])).trans hs)⟩
        by_cases hi0 : i.val = 0
        · have : i = ⟨0, hpos⟩ := Fin.ext hi0; rw [this]; linarith [min_le_right M r0]
        · have hlt := get_lt_of_val_lt hnd (i := ⟨0, hpos⟩) (j := i) (by dsimp; omega)
          linarith [min_le_right M r0]
  have hL_pos : sL = .pos → ∃ a ∈ openInterval rs j, 0 < p.eval a := by
    intro hs
    by_cases h0 : 0 < j
    · have hpL : 0 < p.eval (rs.get ⟨j - 1, by omega⟩) := by
        simp only [sL, dif_pos h0] at hs; exact rsign_pos_iff.mp hs
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp
        (p.continuous.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hpL))
      obtain ⟨δ, hδ0, hδε, hmemI⟩ := exists_near_left_endpoint hnd hj h0 ε hε
      refine ⟨rs.get ⟨j - 1, by omega⟩ + δ, hmemI, hsub ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ0]; exact hδε
    · simp only [sL, dif_neg h0] at hs
      obtain ⟨M, hM⟩ := eval_at_neg_inf_sign p hdeg
      by_cases hnil : rs = []
      · refine ⟨M - 1, ?_, rsign_pos_iff.mp ((hM (M - 1) (by linarith)).trans hs)⟩
        subst hnil; simp [openInterval]
      · have hpos : 0 < rs.length := List.length_pos_of_ne_nil hnil
        let r0 := rs.get ⟨0, hpos⟩
        refine ⟨min M r0 - 1, ⟨fun i hi => by omega, fun i _ => ?_⟩,
          rsign_pos_iff.mp ((hM _ (by linarith [min_le_left M r0])).trans hs)⟩
        by_cases hi0 : i.val = 0
        · have : i = ⟨0, hpos⟩ := Fin.ext hi0; rw [this]; linarith [min_le_right M r0]
        · have hlt := get_lt_of_val_lt hnd (i := ⟨0, hpos⟩) (j := i) (by dsimp; omega)
          linarith [min_le_right M r0]
  have hR_neg : sR = .neg → ∃ b ∈ openInterval rs j, p.eval b < 0 := by
    intro hs
    by_cases htop : j < rs.length
    · have hpR : p.eval (rs.get ⟨j, htop⟩) < 0 := by
        simp only [sR, dif_pos htop] at hs; exact rsign_neg_iff.mp hs
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp
        (p.continuous.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hpR))
      obtain ⟨δ, hδ0, hδε, hmemI⟩ := exists_near_right_endpoint hnd htop ε hε
      refine ⟨rs.get ⟨j, htop⟩ - δ, hmemI, hsub ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, show rs.get ⟨j, htop⟩ - δ - rs.get ⟨j, htop⟩ = -δ by ring,
          abs_neg, abs_of_pos hδ0]; exact hδε
    · simp only [sR, dif_neg htop] at hs
      obtain ⟨M, hM⟩ := eval_at_pos_inf_sign p hdeg
      by_cases hnil : rs = []
      · refine ⟨M + 1, ?_, rsign_neg_iff.mp ((hM (M + 1) (by linarith)).trans hs)⟩
        subst hnil; simp [openInterval]
      · have hpos : 0 < rs.length := List.length_pos_of_ne_nil hnil
        let rlast := rs.get ⟨rs.length - 1, by omega⟩
        refine ⟨max M rlast + 1, ⟨fun i _ => ?_, fun i hi => by omega⟩,
          rsign_neg_iff.mp ((hM _ (by linarith [le_max_left M rlast])).trans hs)⟩
        by_cases hil : i.val = rs.length - 1
        · have : i = ⟨rs.length - 1, by omega⟩ := Fin.ext hil
          rw [this]; linarith [le_max_right M rlast]
        · have hlt := get_lt_of_val_lt hnd (i := i) (j := ⟨rs.length - 1, by omega⟩) (by dsimp; omega)
          linarith [le_max_right M rlast]
  have hR_pos : sR = .pos → ∃ b ∈ openInterval rs j, 0 < p.eval b := by
    intro hs
    by_cases htop : j < rs.length
    · have hpR : 0 < p.eval (rs.get ⟨j, htop⟩) := by
        simp only [sR, dif_pos htop] at hs; exact rsign_pos_iff.mp hs
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp
        (p.continuous.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hpR))
      obtain ⟨δ, hδ0, hδε, hmemI⟩ := exists_near_right_endpoint hnd htop ε hε
      refine ⟨rs.get ⟨j, htop⟩ - δ, hmemI, hsub ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, show rs.get ⟨j, htop⟩ - δ - rs.get ⟨j, htop⟩ = -δ by ring,
          abs_neg, abs_of_pos hδ0]; exact hδε
    · simp only [sR, dif_neg htop] at hs
      obtain ⟨M, hM⟩ := eval_at_pos_inf_sign p hdeg
      by_cases hnil : rs = []
      · refine ⟨M + 1, ?_, rsign_pos_iff.mp ((hM (M + 1) (by linarith)).trans hs)⟩
        subst hnil; simp [openInterval]
      · have hpos : 0 < rs.length := List.length_pos_of_ne_nil hnil
        let rlast := rs.get ⟨rs.length - 1, by omega⟩
        refine ⟨max M rlast + 1, ⟨fun i _ => ?_, fun i hi => by omega⟩,
          rsign_pos_iff.mp ((hM _ (by linarith [le_max_left M rlast])).trans hs)⟩
        by_cases hil : i.val = rs.length - 1
        · have : i = ⟨rs.length - 1, by omega⟩ := Fin.ext hil
          rw [this]; linarith [le_max_right M rlast]
        · have hlt := get_lt_of_val_lt hnd (i := i) (j := ⟨rs.length - 1, by omega⟩) (by dsimp; omega)
          linarith [le_max_right M rlast]
  have hL_ge_zero_mono : (∀ x ∈ openInterval rs j, 0 < (derivative p).eval x) →
      StrictMonoOn (fun x => p.eval x) (openInterval rs j) →
      (sL = .zero ∨ sL = .pos) → ∀ x ∈ openInterval rs j, 0 < p.eval x := by
    intro hpos hmono hs x hx
    by_cases h0 : 0 < j
    · have hpL : 0 ≤ p.eval (rs.get ⟨j - 1, by omega⟩) := by
        simp only [sL, dif_pos h0] at hs
        rcases hs with h | h
        · exact le_of_eq (rsign_zero_iff.mp h).symm
        · exact le_of_lt (rsign_pos_iff.mp h)
      let L := rs.get ⟨j - 1, by omega⟩
      have hLx : L < x := hx.1 ⟨j - 1, by omega⟩ (by dsimp; omega)
      have hm : StrictMonoOn (fun z => p.eval z) (Set.Icc L x) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc L x) p.continuous.continuousOn
        intro z hz; rw [interior_Icc] at hz
        rw [(Polynomial.hasDerivAt p z).deriv]
        exact hpos z (Ioo_left_subset_openInterval hnd hj h0 hx hz)
      exact lt_of_le_of_lt hpL (hm (Set.left_mem_Icc.mpr (le_of_lt hLx))
        (Set.right_mem_Icc.mpr (le_of_lt hLx)) hLx)
    · simp only [sL, dif_neg h0] at hs
      have hlc0 : (-1 : ℝ) ^ p.natDegree * p.leadingCoeff ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (by norm_num))
          (Polynomial.leadingCoeff_ne_zero.mpr (by intro h; subst h; simp at hdeg))
      have hposL : rsign ((-1 : ℝ) ^ p.natDegree * p.leadingCoeff) = .pos :=
        hs.resolve_left (fun h => hlc0 (rsign_zero_iff.mp h))
      obtain ⟨M, hM⟩ := eval_at_neg_inf_sign p hdeg
      let c := min x M - 1
      have hcx : c < x := by linarith [min_le_left x M]
      have hcI : c ∈ openInterval rs j :=
        ⟨fun i hi => by omega, fun i hi => lt_trans hcx (hx.2 i hi)⟩
      have hpc : 0 < p.eval c := rsign_pos_iff.mp ((hM c (by linarith [min_le_right x M])).trans hposL)
      exact lt_trans hpc (hmono hcI hx hcx)
  have hR_le_zero_mono : (∀ x ∈ openInterval rs j, 0 < (derivative p).eval x) →
      StrictMonoOn (fun x => p.eval x) (openInterval rs j) →
      (sR = .zero ∨ sR = .neg) → ∀ x ∈ openInterval rs j, p.eval x < 0 := by
    intro hpos hmono hs x hx
    by_cases htop : j < rs.length
    · have hpR : p.eval (rs.get ⟨j, htop⟩) ≤ 0 := by
        simp only [sR, dif_pos htop] at hs
        rcases hs with h | h
        · exact le_of_eq (rsign_zero_iff.mp h)
        · exact le_of_lt (rsign_neg_iff.mp h)
      let R := rs.get ⟨j, htop⟩
      have hxR : x < R := hx.2 ⟨j, htop⟩ (by dsimp; omega)
      have hm : StrictMonoOn (fun z => p.eval z) (Set.Icc x R) := by
        apply strictMonoOn_of_deriv_pos (convex_Icc x R) p.continuous.continuousOn
        intro z hz; rw [interior_Icc] at hz
        rw [(Polynomial.hasDerivAt p z).deriv]
        exact hpos z (Ioo_right_subset_openInterval hnd htop hx hz)
      exact lt_of_lt_of_le (hm (Set.left_mem_Icc.mpr (le_of_lt hxR))
        (Set.right_mem_Icc.mpr (le_of_lt hxR)) hxR) hpR
    · simp only [sR, dif_neg htop] at hs
      have hlc0 : p.leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (by intro h; subst h; simp at hdeg)
      have hnegR : rsign p.leadingCoeff = .neg :=
        hs.resolve_left (fun h => hlc0 (rsign_zero_iff.mp h))
      obtain ⟨M, hM⟩ := eval_at_pos_inf_sign p hdeg
      let c := max x M + 1
      have hxc : x < c := by linarith [le_max_left x M]
      have hcI : c ∈ openInterval rs j :=
        ⟨fun i hi => lt_trans (hx.1 i hi) hxc, fun i hi => by omega⟩
      have hpc : p.eval c < 0 := rsign_neg_iff.mp ((hM c (by linarith [le_max_right x M])).trans hnegR)
      exact lt_trans (hmono hx hcI hxc) hpc
  have hL_le_zero_anti : (∀ x ∈ openInterval rs j, (derivative p).eval x < 0) →
      StrictAntiOn (fun x => p.eval x) (openInterval rs j) →
      (sL = .zero ∨ sL = .neg) → ∀ x ∈ openInterval rs j, p.eval x < 0 := by
    intro hneg hanti hs x hx
    by_cases h0 : 0 < j
    · have hpL : p.eval (rs.get ⟨j - 1, by omega⟩) ≤ 0 := by
        simp only [sL, dif_pos h0] at hs
        rcases hs with h | h
        · exact le_of_eq (rsign_zero_iff.mp h)
        · exact le_of_lt (rsign_neg_iff.mp h)
      let L := rs.get ⟨j - 1, by omega⟩
      have hLx : L < x := hx.1 ⟨j - 1, by omega⟩ (by dsimp; omega)
      have ha : StrictAntiOn (fun z => p.eval z) (Set.Icc L x) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc L x) p.continuous.continuousOn
        intro z hz; rw [interior_Icc] at hz
        rw [(Polynomial.hasDerivAt p z).deriv]
        exact hneg z (Ioo_left_subset_openInterval hnd hj h0 hx hz)
      exact lt_of_lt_of_le (ha (Set.left_mem_Icc.mpr (le_of_lt hLx))
        (Set.right_mem_Icc.mpr (le_of_lt hLx)) hLx) hpL
    · simp only [sL, dif_neg h0] at hs
      have hlc0 : (-1 : ℝ) ^ p.natDegree * p.leadingCoeff ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (by norm_num))
          (Polynomial.leadingCoeff_ne_zero.mpr (by intro h; subst h; simp at hdeg))
      have hnegL : rsign ((-1 : ℝ) ^ p.natDegree * p.leadingCoeff) = .neg :=
        hs.resolve_left (fun h => hlc0 (rsign_zero_iff.mp h))
      obtain ⟨M, hM⟩ := eval_at_neg_inf_sign p hdeg
      let c := min x M - 1
      have hcx : c < x := by linarith [min_le_left x M]
      have hcI : c ∈ openInterval rs j :=
        ⟨fun i hi => by omega, fun i hi => lt_trans hcx (hx.2 i hi)⟩
      have hpc : p.eval c < 0 := rsign_neg_iff.mp ((hM c (by linarith [min_le_right x M])).trans hnegL)
      exact lt_trans (hanti hcI hx hcx) hpc
  have hR_ge_zero_anti : (∀ x ∈ openInterval rs j, (derivative p).eval x < 0) →
      StrictAntiOn (fun x => p.eval x) (openInterval rs j) →
      (sR = .zero ∨ sR = .pos) → ∀ x ∈ openInterval rs j, 0 < p.eval x := by
    intro hneg hanti hs x hx
    by_cases htop : j < rs.length
    · have hpR : 0 ≤ p.eval (rs.get ⟨j, htop⟩) := by
        simp only [sR, dif_pos htop] at hs
        rcases hs with h | h
        · exact le_of_eq (rsign_zero_iff.mp h).symm
        · exact le_of_lt (rsign_pos_iff.mp h)
      let R := rs.get ⟨j, htop⟩
      have hxR : x < R := hx.2 ⟨j, htop⟩ (by dsimp; omega)
      have ha : StrictAntiOn (fun z => p.eval z) (Set.Icc x R) := by
        apply strictAntiOn_of_deriv_neg (convex_Icc x R) p.continuous.continuousOn
        intro z hz; rw [interior_Icc] at hz
        rw [(Polynomial.hasDerivAt p z).deriv]
        exact hneg z (Ioo_right_subset_openInterval hnd htop hx hz)
      exact lt_of_le_of_lt hpR (ha (Set.left_mem_Icc.mpr (le_of_lt hxR))
        (Set.right_mem_Icc.mpr (le_of_lt hxR)) hxR)
    · simp only [sR, dif_neg htop] at hs
      have hlc0 : p.leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (by intro h; subst h; simp at hdeg)
      have hposR : rsign p.leadingCoeff = .pos :=
        hs.resolve_left (fun h => hlc0 (rsign_zero_iff.mp h))
      obtain ⟨M, hM⟩ := eval_at_pos_inf_sign p hdeg
      let c := max x M + 1
      have hxc : x < c := by linarith [le_max_left x M]
      have hcI : c ∈ openInterval rs j :=
        ⟨fun i hi => lt_trans (hx.1 i hi) hxc, fun i hi => by omega⟩
      have hpc : 0 < p.eval c := rsign_pos_iff.mp ((hM c (by linarith [le_max_right x M])).trans hposR)
      exact lt_trans hpc (hanti hx hcI hxc)
  rw [exists_root_in_openInterval_iff p hndp]
  change (∃ a ∈ openInterval rs j, p.eval a < 0) ∧ (∃ b ∈ openInterval rs j, 0 < p.eval b) ↔
    (sL = .neg ∧ sR = .pos) ∨ (sL = .pos ∧ sR = .neg)
  constructor
  · rintro ⟨⟨a, haI, hpa⟩, ⟨b, hbI, hpb⟩⟩
    rcases strictMono_or_strictAnti_on_no_deriv_root p hconv hopen hndp with
      ⟨hpos, hmono⟩ | ⟨hneg, hanti⟩
    · left
      refine ⟨?_, ?_⟩
      · cases hsL : sL with
        | neg => rfl
        | zero => exfalso; linarith [hL_ge_zero_mono hpos hmono (Or.inl hsL) a haI]
        | pos => exfalso; linarith [hL_ge_zero_mono hpos hmono (Or.inr hsL) a haI]
      · cases hsR : sR with
        | pos => rfl
        | zero => exfalso; linarith [hR_le_zero_mono hpos hmono (Or.inl hsR) b hbI]
        | neg => exfalso; linarith [hR_le_zero_mono hpos hmono (Or.inr hsR) b hbI]
    · right
      refine ⟨?_, ?_⟩
      · cases hsL : sL with
        | pos => rfl
        | zero => exfalso; linarith [hL_le_zero_anti hneg hanti (Or.inl hsL) b hbI]
        | neg => exfalso; linarith [hL_le_zero_anti hneg hanti (Or.inr hsL) b hbI]
      · cases hsR : sR with
        | neg => rfl
        | zero => exfalso; linarith [hR_ge_zero_anti hneg hanti (Or.inl hsR) a haI]
        | pos => exfalso; linarith [hR_ge_zero_anti hneg hanti (Or.inr hsR) a haI]
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨hL_neg h1, hR_pos h2⟩
    · exact ⟨hR_neg h2, hL_pos h1⟩

/-! ### Main Cohen-Hormander sign-table invariance theorem -/

/-- Agreement of signs of all integer polynomials in `G` at two real tuples `v, w`. -/
def SameSigns {m : ℕ} (G : Finset (MvPolynomial (Fin m) ℤ)) (v w : Fin m → ℝ) : Prop :=
  ∀ g ∈ G, rsign (MvPolynomial.aeval v g) = rsign (MvPolynomial.aeval w g)

/-- Evaluate coefficients of `p : (MvPolynomial (Fin m) ℤ)[X]` at `v : Fin m → ℝ`. -/
def evalPoly {m : ℕ} (v : Fin m → ℝ) (p : (MvPolynomial (Fin m) ℤ)[X]) : ℝ[X] :=
  p.map (MvPolynomial.aeval v).toRingHom

lemma coeff_evalPoly {m : ℕ} (v : Fin m → ℝ) (p : (MvPolynomial (Fin m) ℤ)[X]) (k : ℕ) :
    (evalPoly v p).coeff k = MvPolynomial.aeval v (p.coeff k) := by
  simp [evalPoly]

lemma evalPoly_derivative {m : ℕ} (v : Fin m → ℝ) (p : (MvPolynomial (Fin m) ℤ)[X]) :
    derivative (evalPoly v p) = evalPoly v (derivative p) := by
  simp [evalPoly, Polynomial.derivative_map]

lemma evalPoly_C {m : ℕ} (v : Fin m → ℝ) (c : MvPolynomial (Fin m) ℤ) :
    evalPoly v (C c) = C (MvPolynomial.aeval v c) := by
  simp [evalPoly]

/-- Downward pseudo-remainder closure at degrees `k, k-1, ..., 1`. -/
def closeDown {m : ℕ} (Ftop : Finset (MvPolynomial (Fin m) ℤ)[X]) :
    ℕ → Finset (MvPolynomial (Fin m) ℤ)[X] → Finset (MvPolynomial (Fin m) ℤ)[X]
  | 0, S => S
  | k + 1, S =>
      let S1 := S ∪ Ftop.biUnion (fun f => S.biUnion (fun g =>
        if k + 1 ≤ g.natDegree then {pseudoRem f (truncPoly g (k + 1)) (k + 1)} else ∅))
      closeDown Ftop k S1

lemma subset_closeDown {m : ℕ} (Ftop : Finset (MvPolynomial (Fin m) ℤ)[X])
    (k : ℕ) (S : Finset (MvPolynomial (Fin m) ℤ)[X]) :
    S ⊆ closeDown Ftop k S := by
  induction k generalizing S with
  | zero => exact Finset.Subset.refl _
  | succ n ih =>
    exact Finset.subset_union_left.trans (ih _)

lemma closeDown_mem_or_lt {m : ℕ} (Ftop : Finset (MvPolynomial (Fin m) ℤ)[X])
    (k : ℕ) (S : Finset (MvPolynomial (Fin m) ℤ)[X]) :
    ∀ g ∈ closeDown Ftop k S, g ∈ S ∨ g.natDegree < k := by
  induction k generalizing S with
  | zero =>
    intro g hg
    exact Or.inl hg
  | succ n ih =>
    intro g hg
    rcases ih _ g hg with hg1 | hlt
    · rw [Finset.mem_union] at hg1
      rcases hg1 with hgS | hgnew
      · exact Or.inl hgS
      · right
        simp only [Finset.mem_biUnion] at hgnew
        rcases hgnew with ⟨f, _, g', _, hmem⟩
        split_ifs at hmem with hle
        · rw [Finset.mem_singleton] at hmem
          subst hmem
          exact natDegree_pseudoRem_lt f (truncPoly g' (n + 1)) (n + 1) (by omega)
            (natDegree_truncPoly_le g' (n + 1))
        · simp at hmem
    · exact Or.inr (Nat.lt_succ_of_lt hlt)

lemma closeDown_closed {m : ℕ} (Ftop : Finset (MvPolynomial (Fin m) ℤ)[X])
    (k : ℕ) (S : Finset (MvPolynomial (Fin m) ℤ)[X]) :
    ∀ j, 1 ≤ j → j ≤ k → ∀ f ∈ Ftop, ∀ g ∈ closeDown Ftop k S,
      j ≤ g.natDegree → pseudoRem f (truncPoly g j) j ∈ closeDown Ftop k S := by
  induction k generalizing S with
  | zero => intro j hj1 hj0; omega
  | succ n ih =>
    intro j hj1 hjk f hf g hg hgj
    by_cases hjeq : j = n + 1
    · subst hjeq
      have hg1 : g ∈ S ∪ Ftop.biUnion (fun f' => S.biUnion (fun g' =>
          if n + 1 ≤ g'.natDegree then {pseudoRem f' (truncPoly g' (n + 1)) (n + 1)} else ∅)) := by
        rcases closeDown_mem_or_lt Ftop n _ g hg with hmem | hlt
        · exact hmem
        · omega
      have hgS : g ∈ S := by
        rw [Finset.mem_union] at hg1
        rcases hg1 with hmem | hnew
        · exact hmem
        · simp only [Finset.mem_biUnion] at hnew
          rcases hnew with ⟨f', _, g', _, hmem'⟩
          split_ifs at hmem' with hle
          · rw [Finset.mem_singleton] at hmem'
            subst hmem'
            have hlt := natDegree_pseudoRem_lt f' (truncPoly g' (n + 1)) (n + 1) (by omega)
              (natDegree_truncPoly_le g' (n + 1))
            omega
          · simp at hmem'
      apply subset_closeDown Ftop n
      rw [Finset.mem_union]
      right
      simp only [Finset.mem_biUnion]
      exact ⟨f, hf, g, hgS, by rw [if_pos hgj]; exact Finset.mem_singleton_self _⟩
    · exact ih _ j hj1 (by omega) f hf g hg hgj

/-- Build the degree-`≤ D` auxiliary family `lowClosure D F` from a degree-`≤ D + 1` family `F`. -/
def lowClosure {m : ℕ} (D : ℕ) (F : Finset (MvPolynomial (Fin m) ℤ)[X]) :
    Finset (MvPolynomial (Fin m) ℤ)[X] :=
  let Ftop := F.filter (fun f => f.natDegree = D + 1)
  let S0 : Finset (MvPolynomial (Fin m) ℤ)[X] :=
    (F.filter (fun f => f.natDegree ≤ D)) ∪
    Ftop.image derivative ∪
    Ftop.image (fun f => truncPoly f D) ∪
    Ftop.biUnion (fun f => Ftop.image (fun h =>
      C (h.coeff (D + 1)) * f - C (f.coeff (D + 1)) * h))
  let S1 := closeDown Ftop D S0
  S1 ∪
    S1.biUnion (fun g => (Finset.range (g.natDegree + 1)).image (fun j => C (g.coeff j))) ∪
    Ftop.biUnion (fun f => (Finset.range (D + 2)).image (fun j => C (f.coeff j)))

lemma natDegree_diff_lead_le {R : Type*} [CommRing R] (f h : R[X]) (d : ℕ)
    (hf : f.natDegree ≤ d + 1) (hh : h.natDegree ≤ d + 1) :
    (C (h.coeff (d + 1)) * f - C (f.coeff (d + 1)) * h).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_sub, coeff_C_mul, coeff_C_mul]
  by_cases hieq : i = d + 1
  · subst hieq; ring
  · have higt : d + 1 < i := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf higt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hh higt)]
    ring

lemma lowClosure_natDegree_le {m : ℕ} (D : ℕ) (F : Finset (MvPolynomial (Fin m) ℤ)[X]) :
    ∀ g ∈ lowClosure D F, g.natDegree ≤ D := by
  unfold lowClosure
  intro g hg
  simp only [Finset.mem_union] at hg
  rcases hg with (hg1 | hg2) | hg3
  · rcases closeDown_mem_or_lt _ D _ g hg1 with hS0 | hlt
    · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, Finset.mem_biUnion] at hS0
      rcases hS0 with (((h1 | ⟨f, ⟨_, hf⟩, rfl⟩) | ⟨f, _, rfl⟩) | ⟨f, ⟨_, hf⟩, h, ⟨_, hh⟩, rfl⟩)
      · exact h1.2
      · have := Polynomial.natDegree_derivative_le f; omega
      · exact natDegree_truncPoly_le f D
      · exact natDegree_diff_lead_le f h D (by omega) (by omega)
    · omega
  · simp only [Finset.mem_biUnion, Finset.mem_image] at hg2
    rcases hg2 with ⟨_, _, _, _, rfl⟩
    simp
  · simp only [Finset.mem_biUnion, Finset.mem_image] at hg3
    rcases hg3 with ⟨_, _, _, _, rfl⟩
    simp

/-- Helper: comparing a real number `x` against a root `rs.get k` via `cellIdx`. -/
lemma get_lt_iff_cellIdx {rs : List ℝ} (hnd : rs.Pairwise (· < ·)) (k : Fin rs.length) (x : ℝ) :
    rs.get k < x ↔ 2 * k.val + 1 < cellIdx rs x := by
  constructor
  · intro hlt
    have hle := cellIdx_mono rs (le_of_lt hlt)
    rw [cellIdx_get hnd k] at hle
    by_contra hge
    have heq : cellIdx rs (rs.get k) = cellIdx rs x := by
      rw [cellIdx_get hnd k]; omega
    rcases (cellIdx_eq_iff_no_root_between (le_of_lt hlt)).mp heq with h | ⟨_, hno⟩
    · linarith
    · exact hno (rs.get k) (List.get_mem rs k) ⟨le_refl _, le_of_lt hlt⟩
  · intro hlt
    by_contra hge
    have hle := cellIdx_mono rs (not_lt.mp hge)
    rw [cellIdx_get hnd k] at hle
    omega

lemma get_le_iff_cellIdx {rs : List ℝ} (hnd : rs.Pairwise (· < ·)) (k : Fin rs.length) (x : ℝ) :
    rs.get k ≤ x ↔ 2 * k.val + 1 ≤ cellIdx rs x := by
  constructor
  · intro hle
    have := cellIdx_mono rs hle
    rwa [cellIdx_get hnd k] at this
  · intro hle
    by_contra hgt
    have hlt : x < rs.get k := not_le.mp hgt
    have hle' := cellIdx_mono rs (le_of_lt hlt)
    rw [cellIdx_get hnd k] at hle'
    have heq : cellIdx rs x = cellIdx rs (rs.get k) := by
      rw [cellIdx_get hnd k]; omega
    rcases (cellIdx_eq_iff_no_root_between (le_of_lt hlt)).mp heq with h | ⟨_, hno⟩
    · linarith
    · exact hno (rs.get k) (List.get_mem rs k) ⟨le_of_lt hlt, le_refl _⟩

lemma lt_get_iff_cellIdx {rs : List ℝ} (hnd : rs.Pairwise (· < ·)) (k : Fin rs.length) (x : ℝ) :
    x < rs.get k ↔ cellIdx rs x < 2 * k.val + 1 := by
  rw [← not_le, ← not_le, get_le_iff_cellIdx hnd k x]

lemma eq_get_iff_cellIdx {rs : List ℝ} (hnd : rs.Pairwise (· < ·)) (k : Fin rs.length) (x : ℝ) :
    x = rs.get k ↔ cellIdx rs x = 2 * k.val + 1 := by
  constructor
  · rintro rfl; exact cellIdx_get hnd k
  · intro heq
    have hmem := (cellIdx_odd_iff_mem hnd x).mp ⟨k.val, heq⟩
    obtain ⟨k0, hk0⟩ := List.mem_iff_get.mp hmem
    have hg0 := cellIdx_get hnd k0
    rw [hk0] at hg0
    have : k0 = k := Fin.ext (by omega)
    rw [← hk0, this]

/-- Order-preserving bijection between two strictly increasing lists preserves length and indices. -/
lemma orderIso_list_length_and_get {rs' qs' : List ℝ}
    (hrs'_nd : rs'.Pairwise (· < ·)) (hrs'_nodup : rs'.Nodup)
    (hqs'_nd : qs'.Pairwise (· < ·)) (hqs'_nodup : qs'.Nodup)
    (Φ : {x // x ∈ rs'} → {y // y ∈ qs'})
    (hΦ_lt : ∀ x1 x2 : {x // x ∈ rs'}, x1.1 < x2.1 → (Φ x1).1 < (Φ x2).1)
    (hΦ_surj : Function.Surjective Φ) :
    ∃ hlen' : rs'.length = qs'.length,
      ∀ i : Fin rs'.length,
        (Φ ⟨rs'.get i, List.get_mem rs' i⟩).1 = qs'.get (i.cast hlen') := by
  have hΦ_inj : Function.Injective Φ := by
    intro a b hab
    rcases lt_trichotomy a.1 b.1 with h1 | h2 | h3
    · exfalso; have := hΦ_lt a b h1; rw [hab] at this; exact lt_irrefl _ this
    · exact Subtype.ext h2
    · exfalso; have := hΦ_lt b a h3; rw [hab] at this; exact lt_irrefl _ this
  have hlen' : rs'.length = qs'.length := by
    have hc1 : Fintype.card {x // x ∈ rs'} = rs'.length := by
      rw [← List.toFinset_card_of_nodup hrs'_nodup]
      exact Fintype.card_of_subtype rs'.toFinset (fun x => List.mem_toFinset)
    have hc2 : Fintype.card {y // y ∈ qs'} = qs'.length := by
      rw [← List.toFinset_card_of_nodup hqs'_nodup]
      exact Fintype.card_of_subtype qs'.toFinset (fun y => List.mem_toFinset)
    rw [← hc1, ← hc2]
    exact Fintype.card_of_bijective ⟨hΦ_inj, hΦ_surj⟩
  refine ⟨hlen', ?_⟩
  intro i
  let y := (Φ ⟨rs'.get i, List.get_mem rs' i⟩).1
  have hy_mem : y ∈ qs' := (Φ ⟨rs'.get i, List.get_mem rs' i⟩).2
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp hy_mem
  suffices hji : j.val = i.val by
    have : j = i.cast hlen' := Fin.ext hji
    change y = qs'.get (i.cast hlen')
    rw [← hj, this]
  have hcard_eq :
      (Finset.univ.filter (fun k : Fin rs'.length => k.val < i.val)).card =
      (Finset.univ.filter (fun k : Fin qs'.length => k.val < j.val)).card := by
    have hΦ_idx : ∀ k : Fin rs'.length, ∃ k' : Fin qs'.length,
        qs'.get k' = (Φ ⟨rs'.get k, List.get_mem rs' k⟩).1 :=
      fun k => List.mem_iff_get.mp (Φ ⟨rs'.get k, List.get_mem rs' k⟩).2
    choose idx hidx using hΦ_idx
    refine Finset.card_bij (fun k _ => idx k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      have hlt1 : rs'.get k < rs'.get i := get_lt_of_val_lt hrs'_nd hk
      have hlt2 : (Φ ⟨rs'.get k, List.get_mem rs' k⟩).1 < y := hΦ_lt _ _ hlt1
      rw [← hidx k, ← hj] at hlt2
      by_contra hge
      have hle := not_lt.mp hge
      by_cases heq : j = idx k
      · rw [heq] at hlt2; exact lt_irrefl _ hlt2
      · have := get_lt_of_val_lt hqs'_nd (i := j) (j := idx k)
          (lt_of_le_of_ne hle (fun h => heq (Fin.ext h)))
        linarith
    · intro k1 _ k2 _ heq
      have h1 : (Φ ⟨rs'.get k1, List.get_mem rs' k1⟩).1 =
          (Φ ⟨rs'.get k2, List.get_mem rs' k2⟩).1 := by
        rw [← hidx k1, ← hidx k2, heq]
      have h2 := hΦ_inj (Subtype.ext h1)
      have h3 : rs'.get k1 = rs'.get k2 := congrArg Subtype.val h2
      exact (List.Nodup.get_inj_iff hrs'_nodup).mp h3
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
      obtain ⟨⟨x, hxr'⟩, hxΦ⟩ := hΦ_surj ⟨qs'.get m, List.get_mem qs' m⟩
      obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hxr'
      have hidxk : idx k = m := by
        have : qs'.get (idx k) = qs'.get m := by
          rw [hidx k, congrArg Subtype.val hxΦ]
        exact (List.Nodup.get_inj_iff hqs'_nodup).mp this
      refine ⟨k, ?_, hidxk⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hltm : qs'.get m < qs'.get j := get_lt_of_val_lt hqs'_nd hm
      rw [← hidxk, hidx k, hj] at hltm
      by_contra hge
      by_cases heq : i = k
      · subst heq
        change (Φ ⟨rs'.get i, List.get_mem rs' i⟩).1 < (Φ ⟨rs'.get i, List.get_mem rs' i⟩).1 at hltm
        exact lt_irrefl _ hltm
      · have hltik : rs'.get i < rs'.get k :=
          get_lt_of_val_lt hrs'_nd (lt_of_le_of_ne (not_lt.mp hge) (fun h => heq (Fin.ext h)))
        have := hΦ_lt ⟨rs'.get i, List.get_mem rs' i⟩ ⟨rs'.get k, List.get_mem rs' k⟩ hltik
        linarith
  rw [card_fin_lt rs'.length i.val (le_of_lt i.isLt),
      card_fin_lt qs'.length j.val (le_of_lt j.isLt)] at hcard_eq
  omega

/-- Helper: count elements of `rs ⊆ rs'` satisfying predicate `P`. -/
lemma card_filter_sublist {rs rs' : List ℝ} (hrs_nd : rs.Nodup) (hrs'_nodup : rs'.Nodup)
    (hsub : ∀ r ∈ rs, r ∈ rs') (P : ℝ → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun i : Fin rs.length => P (rs.get i))).card =
    (Finset.univ.filter (fun k : Fin rs'.length => rs'.get k ∈ rs ∧ P (rs'.get k))).card := by
  symm
  refine Finset.card_bij (fun k hk =>
    Classical.choose (List.mem_iff_get.mp (Finset.mem_filter.mp hk).2.1)) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rw [Classical.choose_spec (List.mem_iff_get.mp hk.1)]
    exact hk.2
  · intro k1 hk1 k2 hk2 heq
    have h1 := Classical.choose_spec (List.mem_iff_get.mp (Finset.mem_filter.mp hk1).2.1)
    have h2 := Classical.choose_spec (List.mem_iff_get.mp (Finset.mem_filter.mp hk2).2.1)
    have hget : rs'.get k1 = rs'.get k2 := by rw [← h1, heq, h2]
    exact (List.Nodup.get_inj_iff hrs'_nodup).mp hget
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp (hsub (rs.get i) (List.get_mem rs i))
    have hmemk : rs'.get k ∈ rs := hk.symm ▸ List.get_mem rs i
    refine ⟨k, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hmemk, hk.symm ▸ hi⟩
    · have hsp : rs.get (Classical.choose (List.mem_iff_get.mp hmemk)) = rs'.get k :=
        Classical.choose_spec (List.mem_iff_get.mp hmemk)
      exact (List.Nodup.get_inj_iff hrs_nd).mp (hsp.trans hk)

/-- Helper: if two sublists `rs ⊆ rs'` and `qs ⊆ qs'` correspond index-by-index under `hlen'`,
and `cellIdx rs' x = cellIdx qs' y`, then `cellIdx rs x = cellIdx qs y`. -/
lemma cellIdx_sub_eq_of_corr {rs rs' qs qs' : List ℝ}
    (hrs_nd : rs.Nodup) (hrs'_nd : rs'.Pairwise (· < ·)) (hrs'_nodup : rs'.Nodup)
    (hqs_nd : qs.Nodup) (hqs'_nd : qs'.Pairwise (· < ·)) (hqs'_nodup : qs'.Nodup)
    (hlen' : rs'.length = qs'.length)
    (hsub_r : ∀ r ∈ rs, r ∈ rs') (hsub_q : ∀ q ∈ qs, q ∈ qs')
    (hcorr : ∀ k : Fin rs'.length, rs'.get k ∈ rs ↔ qs'.get (k.cast hlen') ∈ qs)
    {x y : ℝ} (hc' : cellIdx rs' x = cellIdx qs' y) :
    cellIdx rs x = cellIdx qs y := by
  have hlt_corr : ∀ k : Fin rs'.length, rs'.get k < x ↔ qs'.get (k.cast hlen') < y := by
    intro k
    rw [get_lt_iff_cellIdx hrs'_nd k x, get_lt_iff_cellIdx hqs'_nd (k.cast hlen') y, hc']
    rfl
  have hle_corr : ∀ k : Fin rs'.length, rs'.get k ≤ x ↔ qs'.get (k.cast hlen') ≤ y := by
    intro k
    rw [get_le_iff_cellIdx hrs'_nd k x, get_le_iff_cellIdx hqs'_nd (k.cast hlen') y, hc']
    rfl
  have hcnt_lt : countLt rs x = countLt qs y := by
    rw [countLt_eq_card_fin, countLt_eq_card_fin,
        card_filter_sublist hrs_nd hrs'_nodup hsub_r (fun r => r < x),
        card_filter_sublist hqs_nd hqs'_nodup hsub_q (fun q => q < y)]
    refine Finset.card_bij (fun k _ => k.cast hlen') ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ⟨(hcorr k).mp hk.1, (hlt_corr k).mp hk.2⟩
    · intro k1 _ k2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨k.cast hlen'.symm, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hcast : (k.cast hlen'.symm).cast hlen' = k := Fin.ext rfl
      exact ⟨(hcorr (k.cast hlen'.symm)).mpr (hcast.symm ▸ hk.1),
             (hlt_corr (k.cast hlen'.symm)).mpr (hcast.symm ▸ hk.2)⟩
  have hcnt_le : countLe rs x = countLe qs y := by
    rw [countLe_eq_card_fin, countLe_eq_card_fin,
        card_filter_sublist hrs_nd hrs'_nodup hsub_r (fun r => r ≤ x),
        card_filter_sublist hqs_nd hqs'_nodup hsub_q (fun q => q ≤ y)]
    refine Finset.card_bij (fun k _ => k.cast hlen') ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ⟨(hcorr k).mp hk.1, (hle_corr k).mp hk.2⟩
    · intro k1 _ k2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      refine ⟨k.cast hlen'.symm, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hcast : (k.cast hlen'.symm).cast hlen' = k := Fin.ext rfl
      exact ⟨(hcorr (k.cast hlen'.symm)).mpr (hcast.symm ▸ hk.1),
             (hle_corr (k.cast hlen'.symm)).mpr (hcast.symm ▸ hk.2)⟩
  unfold cellIdx
  rw [hcnt_lt, hcnt_le]

/-- Helper: two sublists `rs ⊆ rs'` and `qs ⊆ qs'` matching index-by-index have equal length. -/
lemma length_eq_of_sublist_corr {rs rs' qs qs' : List ℝ}
    (hrs_nodup : rs.Nodup) (hrs'_nodup : rs'.Nodup)
    (hqs_nodup : qs.Nodup) (hqs'_nodup : qs'.Nodup)
    (hlen' : rs'.length = qs'.length)
    (hsub_r : ∀ r ∈ rs, r ∈ rs') (hsub_q : ∀ q ∈ qs, q ∈ qs')
    (hcorr : ∀ k : Fin rs'.length, rs'.get k ∈ rs ↔ qs'.get (k.cast hlen') ∈ qs) :
    rs.length = qs.length := by
  have hc1 : rs.length = (Finset.univ.filter (fun k : Fin rs'.length => rs'.get k ∈ rs)).card := by
    have h1 := card_filter_sublist hrs_nodup hrs'_nodup hsub_r (fun _ => True)
    rw [Finset.filter_true, Finset.card_univ, Fintype.card_fin] at h1
    rw [h1]
    congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
  have hc2 : qs.length = (Finset.univ.filter (fun k : Fin qs'.length => qs'.get k ∈ qs)).card := by
    have h2 := card_filter_sublist hqs_nodup hqs'_nodup hsub_q (fun _ => True)
    rw [Finset.filter_true, Finset.card_univ, Fintype.card_fin] at h2
    rw [h2]
    congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true]
  rw [hc1, hc2]
  refine Finset.card_bij (fun k _ => k.cast hlen') ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact (hcorr k).mp hk
  · intro k1 _ k2 _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨k.cast hlen'.symm, ?_, Fin.ext rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hcast : (k.cast hlen'.symm).cast hlen' = k := Fin.ext rfl
    exact (hcorr (k.cast hlen'.symm)).mpr (hcast.symm ▸ hk)

/-- Helper: `SameSignTable` restricts downward to any subset `Fl ⊆ F'`. -/
lemma SameSignTable.mono {α : Type*} {Fl F' : Finset α} (hFlF' : Fl ⊆ F')
    {P Q : α → ℝ[X]} (hst' : SameSignTable F' P Q) :
    SameSignTable Fl P Q := by
  have hnonzero_iff : ∀ p ∈ Fl, P p ≠ 0 ↔ Q p ≠ 0 := by
    intro p hp
    constructor
    · intro hv0 hw0
      have hinf : ∃ x : ℝ, (P p).eval x ≠ 0 := by
        by_contra hall; push Not at hall
        exact hv0 (Polynomial.funext fun x => by simp [hall x])
      obtain ⟨x, hx⟩ := hinf
      obtain ⟨y, hy⟩ := hst'.exists_same_signs x
      have hs := hy p (hFlF' hp)
      rw [hw0, eval_zero] at hs
      exact hx (rsign_zero_iff.mp (hs.trans (rsign_zero_iff.mpr rfl)))
    · intro hw0 hv0
      have hinf : ∃ y : ℝ, (Q p).eval y ≠ 0 := by
        by_contra hall; push Not at hall
        exact hw0 (Polynomial.funext fun y => by simp [hall y])
      obtain ⟨y, hy⟩ := hinf
      have hc : cellIdx (allRoots F' Q) y ≤ 2 * (allRoots F' P).length := by
        rw [hst'.roots_len]; exact cellIdx_le_two_mul_length _ y
      obtain ⟨x, hx⟩ := exists_x_of_cellIdx_le (pairwise_lt_allRoots F' P) hc
      have hs := hst'.sign_eq x y hx p (hFlF' hp)
      rw [hv0, eval_zero] at hs
      exact hy (rsign_zero_iff.mp (hs.symm.trans (rsign_zero_iff.mpr rfl)))
  have hmem_corr : ∀ k : Fin (allRoots F' P).length,
      (allRoots F' P).get k ∈ allRoots Fl P ↔
      (allRoots F' Q).get (k.cast hst'.roots_len) ∈ allRoots Fl Q := by
    intro k
    have hcellk : cellIdx (allRoots F' P) ((allRoots F' P).get k) =
        cellIdx (allRoots F' Q) ((allRoots F' Q).get (k.cast hst'.roots_len)) := by
      rw [cellIdx_get (pairwise_lt_allRoots F' P) k,
          cellIdx_get (pairwise_lt_allRoots F' Q) (k.cast hst'.roots_len)]; rfl
    rw [mem_allRoots_iff, mem_allRoots_iff]
    constructor
    · rintro ⟨p, hpFl, hp0, hpx⟩
      refine ⟨p, hpFl, (hnonzero_iff p hpFl).mp hp0, ?_⟩
      have hs := hst'.sign_eq _ _ hcellk p (hFlF' hpFl)
      exact rsign_zero_iff.mp (hs.symm.trans (rsign_zero_iff.mpr hpx))
    · rintro ⟨p, hpFl, hp0, hpy⟩
      refine ⟨p, hpFl, (hnonzero_iff p hpFl).mpr hp0, ?_⟩
      have hs := hst'.sign_eq _ _ hcellk p (hFlF' hpFl)
      exact rsign_zero_iff.mp (hs.trans (rsign_zero_iff.mpr hpy))
  have hsub_r : ∀ r ∈ allRoots Fl P, r ∈ allRoots F' P := by
    intro r hr
    obtain ⟨p, hpFl, hp0, hpr⟩ := (mem_allRoots_iff Fl P r).mp hr
    exact (mem_allRoots_iff F' P r).mpr ⟨p, hFlF' hpFl, hp0, hpr⟩
  have hsub_q : ∀ r ∈ allRoots Fl Q, r ∈ allRoots F' Q := by
    intro r hr
    obtain ⟨p, hpFl, hp0, hpr⟩ := (mem_allRoots_iff Fl Q r).mp hr
    exact (mem_allRoots_iff F' Q r).mpr ⟨p, hFlF' hpFl, hp0, hpr⟩
  refine ⟨length_eq_of_sublist_corr (nodup_allRoots Fl P) (nodup_allRoots F' P)
    (nodup_allRoots Fl Q) (nodup_allRoots F' Q) hst'.roots_len hsub_r hsub_q hmem_corr, ?_⟩
  intro x y hcell_xy p hpFl
  have hc' : cellIdx (allRoots F' P) x ≤ 2 * (allRoots F' Q).length := by
    rw [← hst'.roots_len]; exact cellIdx_le_two_mul_length _ x
  obtain ⟨y', hy'⟩ := exists_x_of_cellIdx_le (pairwise_lt_allRoots F' Q) hc'
  have hs1 : rsign ((P p).eval x) = rsign ((Q p).eval y') :=
    hst'.sign_eq x y' hy'.symm p (hFlF' hpFl)
  have hcell_y' : cellIdx (allRoots Fl P) x = cellIdx (allRoots Fl Q) y' :=
    cellIdx_sub_eq_of_corr (nodup_allRoots Fl P) (pairwise_lt_allRoots F' P) (nodup_allRoots F' P)
      (nodup_allRoots Fl Q) (pairwise_lt_allRoots F' Q) (nodup_allRoots F' Q)
      hst'.roots_len hsub_r hsub_q hmem_corr hy'.symm
  rw [hs1]
  exact rsign_const_on_cell hpFl (hcell_y'.symm.trans hcell_xy)

/-! ### Helper lemmas for `lowClosure` membership and top-degree signs -/

lemma lowClosure_mem_sub {m : ℕ} {D : ℕ} {F : Finset (MvPolynomial (Fin m) ℤ)[X]}
    {f : (MvPolynomial (Fin m) ℤ)[X]} (hf : f ∈ F) (hdeg : f.natDegree ≤ D) :
    f ∈ lowClosure D F := by
  unfold lowClosure
  rw [Finset.mem_union, Finset.mem_union]; left; left
  apply subset_closeDown; simp [hf, hdeg]

lemma lowClosure_mem_deriv {m : ℕ} {D : ℕ} {F : Finset (MvPolynomial (Fin m) ℤ)[X]}
    {f : (MvPolynomial (Fin m) ℤ)[X]} (hf : f ∈ F) (hdeg : f.natDegree = D + 1) :
    derivative f ∈ lowClosure D F := by
  unfold lowClosure
  rw [Finset.mem_union, Finset.mem_union]; left; left
  apply subset_closeDown
  simp only [Finset.mem_union, Finset.mem_image]
  left; left; right; exact ⟨f, Finset.mem_filter.mpr ⟨hf, hdeg⟩, rfl⟩

lemma lowClosure_mem_trunc {m : ℕ} {D : ℕ} {F : Finset (MvPolynomial (Fin m) ℤ)[X]}
    {f : (MvPolynomial (Fin m) ℤ)[X]} (hf : f ∈ F) (hdeg : f.natDegree = D + 1) :
    truncPoly f D ∈ lowClosure D F := by
  unfold lowClosure
  rw [Finset.mem_union, Finset.mem_union]; left; left
  apply subset_closeDown
  simp only [Finset.mem_union, Finset.mem_image]
  left; right; exact ⟨f, Finset.mem_filter.mpr ⟨hf, hdeg⟩, rfl⟩

lemma lowClosure_mem_diff {m : ℕ} {D : ℕ} {F : Finset (MvPolynomial (Fin m) ℤ)[X]}
    {f h : (MvPolynomial (Fin m) ℤ)[X]}
    (hf : f ∈ F) (hfdeg : f.natDegree = D + 1)
    (hh : h ∈ F) (hhdeg : h.natDegree = D + 1) :
    C (h.coeff (D + 1)) * f - C (f.coeff (D + 1)) * h ∈ lowClosure D F := by
  unfold lowClosure
  rw [Finset.mem_union, Finset.mem_union]; left; left
  apply subset_closeDown
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
  right; exact ⟨f, Finset.mem_filter.mpr ⟨hf, hfdeg⟩, h, Finset.mem_filter.mpr ⟨hh, hhdeg⟩, rfl⟩

lemma lowClosure_mem_top_coeff {m : ℕ} {D : ℕ} {F : Finset (MvPolynomial (Fin m) ℤ)[X]}
    {f : (MvPolynomial (Fin m) ℤ)[X]} (hf : f ∈ F) (hfdeg : f.natDegree = D + 1)
    {j : ℕ} (hj : j ≤ D + 1) :
    C (f.coeff j) ∈ lowClosure D F := by
  unfold lowClosure
  rw [Finset.mem_union]; right
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
  exact ⟨f, Finset.mem_filter.mpr ⟨hf, hfdeg⟩, j, by omega, rfl⟩

lemma lowClosure_mem_coeff {m : ℕ} {D : ℕ} {F : Finset (MvPolynomial (Fin m) ℤ)[X]}
    {g : (MvPolynomial (Fin m) ℤ)[X]} (hg : g ∈ lowClosure D F) {j : ℕ} (hj : j ≤ g.natDegree) :
    C (g.coeff j) ∈ lowClosure D F := by
  unfold lowClosure at hg ⊢
  simp only [Finset.mem_union] at hg
  rcases hg with (hg1 | hg2) | hg3
  · rw [Finset.mem_union, Finset.mem_union]; left; right
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    exact ⟨g, hg1, j, by omega, rfl⟩
  · simp only [Finset.mem_biUnion, Finset.mem_image] at hg2
    rcases hg2 with ⟨g', hg', k, hk, rfl⟩
    have hj0 : j = 0 := by simp at hj; exact hj
    subst hj0
    rw [Polynomial.coeff_C_zero, Finset.mem_union, Finset.mem_union]; left; right
    simp only [Finset.mem_biUnion, Finset.mem_image]
    exact ⟨g', hg', k, hk, rfl⟩
  · simp only [Finset.mem_biUnion, Finset.mem_image] at hg3
    rcases hg3 with ⟨f', hf', k, hk, rfl⟩
    have hj0 : j = 0 := by simp at hj; exact hj
    subst hj0
    rw [Polynomial.coeff_C_zero, Finset.mem_union]; right
    simp only [Finset.mem_biUnion, Finset.mem_image]
    exact ⟨f', hf', k, hk, rfl⟩

lemma lowClosure_mem_prem {m : ℕ} {D : ℕ} {F : Finset (MvPolynomial (Fin m) ℤ)[X]}
    {f : (MvPolynomial (Fin m) ℤ)[X]} (hf : f ∈ F) (hfdeg : f.natDegree = D + 1)
    {g : (MvPolynomial (Fin m) ℤ)[X]} (hg : g ∈ lowClosure D F)
    {k : ℕ} (hk1 : 1 ≤ k) (hkg : k ≤ g.natDegree) :
    pseudoRem f (truncPoly g k) k ∈ lowClosure D F := by
  have hgD : g.natDegree ≤ D := lowClosure_natDegree_le D F g hg
  unfold lowClosure at hg ⊢
  simp only [Finset.mem_union] at hg
  rcases hg with (hg1 | hg2) | hg3
  · rw [Finset.mem_union, Finset.mem_union]; left; left
    exact closeDown_closed _ D _ k hk1 (by omega) f (Finset.mem_filter.mpr ⟨hf, hfdeg⟩) g hg1 hkg
  · simp only [Finset.mem_biUnion, Finset.mem_image] at hg2
    rcases hg2 with ⟨_, _, _, _, rfl⟩; simp at hkg; omega
  · simp only [Finset.mem_biUnion, Finset.mem_image] at hg3
    rcases hg3 with ⟨_, _, _, _, rfl⟩; simp at hkg; omega

lemma const_sign_of_sameSignTable {m : ℕ} {Fl : Finset (MvPolynomial (Fin m) ℤ)[X]}
    {v w : Fin m → ℝ} (hlow : SameSignTable Fl (evalPoly v) (evalPoly w))
    {c : MvPolynomial (Fin m) ℤ} (hc : C c ∈ Fl) :
    rsign (MvPolynomial.aeval v c) = rsign (MvPolynomial.aeval w c) := by
  obtain ⟨x, hx⟩ := exists_x_of_cellIdx_le (pairwise_lt_allRoots Fl (evalPoly v)) (Nat.zero_le _)
  obtain ⟨y, hy⟩ := exists_x_of_cellIdx_le (pairwise_lt_allRoots Fl (evalPoly w)) (Nat.zero_le _)
  have h1 := hlow.sign_eq x y (hx.trans hy.symm) (C c) hc
  rw [evalPoly_C, evalPoly_C, eval_C, eval_C] at h1
  exact h1

/-- Sign of a top-degree polynomial `f` at every root of `lowClosure D F` agrees at `v` and `w`. -/
lemma top_sign_at_low_root {m : ℕ} (D : ℕ) (F : Finset (MvPolynomial (Fin m) ℤ)[X])
    {v w : Fin m → ℝ} (hlow : SameSignTable (lowClosure D F) (evalPoly v) (evalPoly w))
    {f : (MvPolynomial (Fin m) ℤ)[X]} (hf : f ∈ F) (hfdeg : f.natDegree = D + 1)
    {x y : ℝ} (hx : x ∈ allRoots (lowClosure D F) (evalPoly v))
    (hcell : cellIdx (allRoots (lowClosure D F) (evalPoly v)) x =
             cellIdx (allRoots (lowClosure D F) (evalPoly w)) y) :
    rsign ((evalPoly v f).eval x) = rsign ((evalPoly w f).eval y) := by
  by_cases hlc0 : MvPolynomial.aeval v (f.coeff (D + 1)) = 0
  · have hlcw : MvPolynomial.aeval w (f.coeff (D + 1)) = 0 := by
      have hlc := const_sign_of_sameSignTable hlow (lowClosure_mem_top_coeff hf hfdeg (le_refl _))
      exact rsign_zero_iff.mp (hlc.symm.trans (rsign_zero_iff.mpr hlc0))
    have hdv : (evalPoly v f).natDegree ≤ D := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro i hi; rw [coeff_evalPoly]
      by_cases hie : i = D + 1
      · subst hie; exact hlc0
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    have hdw : (evalPoly w f).natDegree ≤ D := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro i hi; rw [coeff_evalPoly]
      by_cases hie : i = D + 1
      · subst hie; exact hlcw
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
    have heqv : evalPoly v f = evalPoly v (truncPoly f D) := (map_truncPoly_eq _ f D hdv).symm
    have heqw : evalPoly w f = evalPoly w (truncPoly f D) := (map_truncPoly_eq _ f D hdw).symm
    rw [heqv, heqw]
    exact hlow.sign_eq x y hcell (truncPoly f D) (lowClosure_mem_trunc hf hfdeg)
  · obtain ⟨g, hgFl, hpg0, hpgev⟩ := (mem_allRoots_iff _ _ _).mp hx
    let k := (evalPoly v g).natDegree
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      have hEqC := Polynomial.eq_C_of_natDegree_eq_zero hk0'
      rw [hEqC, eval_C] at hpgev
      exact hpg0 (by rw [hEqC, hpgev, map_zero])
    have hkg : k ≤ g.natDegree := Polynomial.natDegree_map_le
    have hgkc_ne : MvPolynomial.aeval v (g.coeff k) ≠ 0 := by
      rw [← coeff_evalPoly]
      exact Polynomial.leadingCoeff_ne_zero.mpr hpg0
    have hgkc_sgn : rsign (MvPolynomial.aeval v (g.coeff k)) =
        rsign (MvPolynomial.aeval w (g.coeff k)) :=
      const_sign_of_sameSignTable hlow (lowClosure_mem_coeff hgFl hkg)
    have hg_w_deg : (evalPoly w g).natDegree ≤ k := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro i hi
      by_cases hig : i ≤ g.natDegree
      · have hs := const_sign_of_sameSignTable hlow (lowClosure_mem_coeff hgFl hig)
        have hv0 : MvPolynomial.aeval v (g.coeff i) = 0 := by
          rw [← coeff_evalPoly]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt hi
        rw [coeff_evalPoly]
        exact rsign_zero_iff.mp (hs.symm.trans (rsign_zero_iff.mpr hv0))
      · rw [coeff_evalPoly, Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hig), map_zero]
    have hgw_root : (evalPoly w g).eval y = 0 := by
      have hgs := hlow.sign_eq x y hcell g hgFl
      exact rsign_zero_iff.mp (hgs.symm.trans (rsign_zero_iff.mpr hpgev))
    let gk := truncPoly g k
    obtain ⟨q, hqid⟩ := pseudoRem_identity f gk k hk1 (natDegree_truncPoly_le g k)
    have hgk_coeff : gk.coeff k = g.coeff k := by simp [gk, coeff_truncPoly]
    rw [hgk_coeff] at hqid
    have hgv_eq : evalPoly v gk = evalPoly v g := map_truncPoly_eq _ g k (le_refl k)
    have hgw_eq : evalPoly w gk = evalPoly w g := map_truncPoly_eq _ g k hg_w_deg
    have hv_id : MvPolynomial.aeval v (g.coeff k) ^ pseudoRemExp f gk k *
        (evalPoly v f).eval x = (evalPoly v (pseudoRem f gk k)).eval x := by
      have hm := congrArg (fun p => (evalPoly v p).eval x) hqid
      simp only [evalPoly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
        Polynomial.map_add, eval_mul, eval_pow, eval_C, eval_add] at hm
      change (MvPolynomial.aeval v) (g.coeff k) ^ pseudoRemExp f gk k * (evalPoly v f).eval x =
        (evalPoly v q).eval x * (evalPoly v gk).eval x +
        (evalPoly v (pseudoRem f gk k)).eval x at hm
      rw [hgv_eq, hpgev, mul_zero, zero_add] at hm
      exact hm
    have hw_id : MvPolynomial.aeval w (g.coeff k) ^ pseudoRemExp f gk k *
        (evalPoly w f).eval y = (evalPoly w (pseudoRem f gk k)).eval y := by
      have hm := congrArg (fun p => (evalPoly w p).eval y) hqid
      simp only [evalPoly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
        Polynomial.map_add, eval_mul, eval_pow, eval_C, eval_add] at hm
      change (MvPolynomial.aeval w) (g.coeff k) ^ pseudoRemExp f gk k * (evalPoly w f).eval y =
        (evalPoly w q).eval y * (evalPoly w gk).eval y +
        (evalPoly w (pseudoRem f gk k)).eval y at hm
      rw [hgw_eq, hgw_root, mul_zero, zero_add] at hm
      exact hm
    have hr_sgn : rsign ((evalPoly v (pseudoRem f gk k)).eval x) =
        rsign ((evalPoly w (pseudoRem f gk k)).eval y) :=
      hlow.sign_eq x y hcell (pseudoRem f gk k) (lowClosure_mem_prem hf hfdeg hgFl hk1 hkg)
    have hpow_sgn : rsign (MvPolynomial.aeval v (g.coeff k) ^ pseudoRemExp f gk k) =
        rsign (MvPolynomial.aeval w (g.coeff k) ^ pseudoRemExp f gk k) :=
      rsign_pow_congr hgkc_sgn _
    have hprod_sgn :
        rsign (MvPolynomial.aeval v (g.coeff k) ^ pseudoRemExp f gk k * (evalPoly v f).eval x) =
        rsign (MvPolynomial.aeval w (g.coeff k) ^ pseudoRemExp f gk k * (evalPoly w f).eval y) := by
      rw [hv_id, hw_id]; exact hr_sgn
    exact rsign_cancel_left (pow_ne_zero _ hgkc_ne) hpow_sgn hprod_sgn

/-- Sign of a polynomial `p` with no roots in `openInterval rs j` is constant on `openInterval rs j`. -/
lemma rsign_const_on_openInterval_of_no_root {rs : List ℝ} {j : ℕ} {p : ℝ[X]}
    (hno : ∀ z ∈ openInterval rs j, p.eval z ≠ 0)
    {a b : ℝ} (ha : a ∈ openInterval rs j) (hb : b ∈ openInterval rs j) :
    rsign (p.eval a) = rsign (p.eval b) := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hb ha (le_of_not_ge hab)).symm
  rcases lt_trichotomy (p.eval a) 0 with h1 | h1 | h1
  · have hb1 : p.eval b < 0 := by
      by_contra hge
      obtain ⟨z, hz, h0⟩ := intermediate_value_Icc hab p.continuous.continuousOn
        (⟨le_of_lt h1, not_lt.mp hge⟩ : (0 : ℝ) ∈ Set.Icc _ _)
      exact hno z ((convex_openInterval rs j).ordConnected.out ha hb hz) h0
    rw [rsign_neg_iff.mpr h1, rsign_neg_iff.mpr hb1]
  · exact absurd h1 (hno a ha)
  · have hb1 : 0 < p.eval b := by
      by_contra hle
      obtain ⟨z, hz, h0⟩ := intermediate_value_Icc' hab p.continuous.continuousOn
        (⟨not_lt.mp hle, le_of_lt h1⟩ : (0 : ℝ) ∈ Set.Icc _ _)
      exact hno z ((convex_openInterval rs j).ordConnected.out ha hb hz) h0
    rw [rsign_pos_iff.mpr h1, rsign_pos_iff.mpr hb1]

/-- Comparing two top-degree polynomials' roots inside an open interval of `lowClosure D F`. -/
lemma top_root_cmp_in_interval {m : ℕ} (D : ℕ) (F : Finset (MvPolynomial (Fin m) ℤ)[X])
    {v w : Fin m → ℝ} (hlow : SameSignTable (lowClosure D F) (evalPoly v) (evalPoly w))
    {f h : (MvPolynomial (Fin m) ℤ)[X]}
    (hf : f ∈ F) (hfdeg : f.natDegree = D + 1) (hflc : MvPolynomial.aeval v (f.coeff (D + 1)) ≠ 0)
    (hh : h ∈ F) (hhdeg : h.natDegree = D + 1)
    {j : ℕ} (hj : j ≤ (allRoots (lowClosure D F) (evalPoly v)).length)
    (hndv : ∀ x ∈ openInterval (allRoots (lowClosure D F) (evalPoly v)) j,
      (derivative (evalPoly v h)).eval x ≠ 0)
    (hndw : ∀ y ∈ openInterval (allRoots (lowClosure D F) (evalPoly w)) j,
      (derivative (evalPoly w h)).eval y ≠ 0)
    {xf xh yf yh : ℝ}
    (hxf : xf ∈ openInterval (allRoots (lowClosure D F) (evalPoly v)) j)
    (hpf : (evalPoly v f).eval xf = 0)
    (hxh : xh ∈ openInterval (allRoots (lowClosure D F) (evalPoly v)) j)
    (hph : (evalPoly v h).eval xh = 0)
    (hyf : yf ∈ openInterval (allRoots (lowClosure D F) (evalPoly w)) j)
    (hqpf : (evalPoly w f).eval yf = 0)
    (hyh : yh ∈ openInterval (allRoots (lowClosure D F) (evalPoly w)) j)
    (hqph : (evalPoly w h).eval yh = 0) :
    (xf < xh ↔ yf < yh) ∧ (xf = xh ↔ yf = yh) := by
  set Fl := lowClosure D F
  set rs := allRoots Fl (evalPoly v)
  set qs := allRoots Fl (evalPoly w)
  have hrs_nd : rs.Pairwise (· < ·) := pairwise_lt_allRoots _ _
  have hqs_nd : qs.Pairwise (· < ·) := pairwise_lt_allRoots _ _
  have hjw : j ≤ qs.length := hlow.roots_len ▸ hj
  let d := C (h.coeff (D + 1)) * f - C (f.coeff (D + 1)) * h
  have hdFl : d ∈ Fl := lowClosure_mem_diff hf hfdeg hh hhdeg
  have hcell_eq : cellIdx rs xf = cellIdx qs yf := by
    rw [(mem_openInterval_iff_cellIdx hrs_nd hj xf).mp hxf,
        (mem_openInterval_iff_cellIdx hqs_nd hjw yf).mp hyf]
  have hd_sgn : rsign ((evalPoly v d).eval xf) = rsign ((evalPoly w d).eval yf) :=
    hlow.sign_eq xf yf hcell_eq d hdFl
  have hdv : (evalPoly v d).eval xf = -(MvPolynomial.aeval v (f.coeff (D + 1))) * (evalPoly v h).eval xf := by
    change ((C (h.coeff (D + 1)) * f - C (f.coeff (D + 1)) * h).map (MvPolynomial.aeval v).toRingHom).eval xf = _
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, eval_sub, eval_mul, eval_C]
    change MvPolynomial.aeval v (h.coeff (D + 1)) * (evalPoly v f).eval xf -
      MvPolynomial.aeval v (f.coeff (D + 1)) * (evalPoly v h).eval xf = _
    rw [hpf]; ring
  have hdw : (evalPoly w d).eval yf = -(MvPolynomial.aeval w (f.coeff (D + 1))) * (evalPoly w h).eval yf := by
    change ((C (h.coeff (D + 1)) * f - C (f.coeff (D + 1)) * h).map (MvPolynomial.aeval w).toRingHom).eval yf = _
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, eval_sub, eval_mul, eval_C]
    change MvPolynomial.aeval w (h.coeff (D + 1)) * (evalPoly w f).eval yf -
      MvPolynomial.aeval w (f.coeff (D + 1)) * (evalPoly w h).eval yf = _
    rw [hqpf]; ring
  rw [hdv, hdw] at hd_sgn
  have hflc_sgn : rsign (-(MvPolynomial.aeval v (f.coeff (D + 1)))) =
      rsign (-(MvPolynomial.aeval w (f.coeff (D + 1)))) :=
    rsign_eq_of_neg (const_sign_of_sameSignTable hlow (lowClosure_mem_top_coeff hf hfdeg (le_refl _)))
  have h_at_f : rsign ((evalPoly v h).eval xf) = rsign ((evalPoly w h).eval yf) :=
    rsign_cancel_left (neg_ne_zero.mpr hflc) hflc_sgn hd_sgn
  have hderiv_sgn : rsign ((derivative (evalPoly v h)).eval xf) =
      rsign ((derivative (evalPoly w h)).eval yf) := by
    rw [evalPoly_derivative, evalPoly_derivative]
    exact hlow.sign_eq xf yf hcell_eq (derivative h) (lowClosure_mem_deriv hh hhdeg)
  rcases strictMono_or_strictAnti_on_no_deriv_root (evalPoly v h) (convex_openInterval rs j)
      (isOpen_openInterval rs j) hndv with
    ⟨hposv, hmonov⟩ | ⟨hnegv, hantiv⟩
  · have hposw_y : 0 < (derivative (evalPoly w h)).eval yf :=
      rsign_pos_iff.mp (hderiv_sgn.symm.trans (rsign_pos_iff.mpr (hposv xf hxf)))
    rcases strictMono_or_strictAnti_on_no_deriv_root (evalPoly w h) (convex_openInterval qs j)
        (isOpen_openInterval qs j) hndw with
      ⟨_, hmonow⟩ | ⟨hnegw, _⟩
    · constructor
      · rw [← hmonov.lt_iff_lt hxf hxh, hph, ← hmonow.lt_iff_lt hyf hyh, hqph,
            ← rsign_neg_iff, ← rsign_neg_iff, h_at_f]
      · constructor
        · intro heq; subst heq
          exact hmonow.injOn hyf hyh (by
            rw [hqph]; exact rsign_zero_iff.mp (h_at_f.symm.trans (rsign_zero_iff.mpr hph)))
        · intro heq; subst heq
          exact hmonov.injOn hxf hxh (by
            rw [hph]; exact rsign_zero_iff.mp (h_at_f.trans (rsign_zero_iff.mpr hqph)))
    · exfalso; linarith [hnegw yf hyf]
  · have hnegw_y : (derivative (evalPoly w h)).eval yf < 0 :=
      rsign_neg_iff.mp (hderiv_sgn.symm.trans (rsign_neg_iff.mpr (hnegv xf hxf)))
    rcases strictMono_or_strictAnti_on_no_deriv_root (evalPoly w h) (convex_openInterval qs j)
        (isOpen_openInterval qs j) hndw with
      ⟨hposw, _⟩ | ⟨_, hantiw⟩
    · exfalso; linarith [hposw yf hyf]
    · constructor
      · constructor
        · intro hlt
          have hpos_v : 0 < (evalPoly v h).eval xf := hph ▸ hantiv hxf hxh hlt
          have hpos_w : 0 < (evalPoly w h).eval yf :=
            rsign_pos_iff.mp (h_at_f.symm.trans (rsign_pos_iff.mpr hpos_v))
          by_contra hge
          rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
          · linarith
          · linarith [hantiw hyh hyf hgt]
        · intro hlt
          have hpos_w : 0 < (evalPoly w h).eval yf := hqph ▸ hantiw hyf hyh hlt
          have hpos_v : 0 < (evalPoly v h).eval xf :=
            rsign_pos_iff.mp (h_at_f.trans (rsign_pos_iff.mpr hpos_w))
          by_contra hge
          rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
          · linarith
          · linarith [hantiv hxh hxf hgt]
      · constructor
        · intro heq; subst heq
          exact hantiw.injOn hyf hyh (by
            rw [hqph]; exact rsign_zero_iff.mp (h_at_f.symm.trans (rsign_zero_iff.mpr hph)))
        · intro heq; subst heq
          exact hantiv.injOn hxf hxh (by
            rw [hph]; exact rsign_zero_iff.mp (h_at_f.trans (rsign_zero_iff.mpr hqph)))

/-- Helper: sign of a top-degree polynomial `f` with no roots in `openInterval rs j` agrees
at `x ∈ openInterval rs j` and `y ∈ openInterval qs j`. -/
lemma top_sign_on_rootfree_interval {m : ℕ} (D : ℕ) (F : Finset (MvPolynomial (Fin m) ℤ)[X])
    {v w : Fin m → ℝ} (hlow : SameSignTable (lowClosure D F) (evalPoly v) (evalPoly w))
    {f : (MvPolynomial (Fin m) ℤ)[X]} (hf : f ∈ F) (hfdeg : f.natDegree = D + 1)
    (hdegv : (evalPoly v f).natDegree = D + 1) (hdegw : (evalPoly w f).natDegree = D + 1)
    (hlcsgn : rsign (evalPoly v f).leadingCoeff = rsign (evalPoly w f).leadingCoeff)
    {j : ℕ} (hj : j ≤ (allRoots (lowClosure D F) (evalPoly v)).length)
    (hndv : ∀ x ∈ openInterval (allRoots (lowClosure D F) (evalPoly v)) j,
      (derivative (evalPoly v f)).eval x ≠ 0)
    (hndw : ∀ y ∈ openInterval (allRoots (lowClosure D F) (evalPoly w)) j,
      (derivative (evalPoly w f)).eval y ≠ 0)
    (hrootv : ¬ ∃ z ∈ openInterval (allRoots (lowClosure D F) (evalPoly v)) j,
      (evalPoly v f).eval z = 0)
    (hrootw : ¬ ∃ z ∈ openInterval (allRoots (lowClosure D F) (evalPoly w)) j,
      (evalPoly w f).eval z = 0)
    {x y : ℝ}
    (hx0I : x ∈ openInterval (allRoots (lowClosure D F) (evalPoly v)) j)
    (hy0I : y ∈ openInterval (allRoots (lowClosure D F) (evalPoly w)) j) :
    rsign ((evalPoly v f).eval x) = rsign ((evalPoly w f).eval y) := by
  set Fl := lowClosure D F
  set rs := allRoots Fl (evalPoly v)
  set qs := allRoots Fl (evalPoly w)
  have hrs_nd : rs.Pairwise (· < ·) := pairwise_lt_allRoots _ _
  have hqs_nd : qs.Pairwise (· < ·) := pairwise_lt_allRoots _ _
  have hjw : j ≤ qs.length := hlow.roots_len ▸ hj
  have hno_v : ∀ z ∈ openInterval rs j, (evalPoly v f).eval z ≠ 0 := fun z hz h0 => hrootv ⟨z, hz, h0⟩
  have hno_w : ∀ z ∈ openInterval qs j, (evalPoly w f).eval z ≠ 0 := fun z hz h0 => hrootw ⟨z, hz, h0⟩
  by_cases h0 : 0 < j
  · have hj1 : j - 1 < rs.length := by omega
    have hj1w : j - 1 < qs.length := by omega
    let Lv := rs.get ⟨j - 1, hj1⟩
    let Lw := qs.get ⟨j - 1, hj1w⟩
    have hL_sgn : rsign ((evalPoly v f).eval Lv) = rsign ((evalPoly w f).eval Lw) :=
      top_sign_at_low_root D F hlow hf hfdeg (List.get_mem rs ⟨j - 1, hj1⟩)
        (by rw [cellIdx_get hrs_nd ⟨j - 1, hj1⟩, cellIdx_get hqs_nd ⟨j - 1, hj1w⟩])
    cases hsLv : rsign ((evalPoly v f).eval Lv) with
    | neg =>
      have hpLv : (evalPoly v f).eval Lv < 0 := rsign_neg_iff.mp hsLv
      have hpLw : (evalPoly w f).eval Lw < 0 := rsign_neg_iff.mp (hL_sgn.symm.trans hsLv)
      obtain ⟨εv, hεv, hsubv⟩ := Metric.mem_nhds_iff.mp
        ((evalPoly v f).continuous.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hpLv))
      obtain ⟨δv, hδv0, hδvε, haI⟩ := exists_near_left_endpoint hrs_nd hj h0 εv hεv
      obtain ⟨εw, hεw, hsubw⟩ := Metric.mem_nhds_iff.mp
        ((evalPoly w f).continuous.continuousAt.preimage_mem_nhds (isOpen_Iio.mem_nhds hpLw))
      obtain ⟨δw, hδw0, hδwε, hbI⟩ := exists_near_left_endpoint hqs_nd hjw h0 εw hεw
      have hav : (evalPoly v f).eval (Lv + δv) < 0 := hsubv (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδv0]; exact hδvε)
      have hbw : (evalPoly w f).eval (Lw + δw) < 0 := hsubw (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδw0]; exact hδwε)
      rw [rsign_const_on_openInterval_of_no_root hno_v hx0I haI,
          rsign_const_on_openInterval_of_no_root hno_w hy0I hbI,
          rsign_neg_iff.mpr hav, rsign_neg_iff.mpr hbw]
    | pos =>
      have hpLv : 0 < (evalPoly v f).eval Lv := rsign_pos_iff.mp hsLv
      have hpLw : 0 < (evalPoly w f).eval Lw := rsign_pos_iff.mp (hL_sgn.symm.trans hsLv)
      obtain ⟨εv, hεv, hsubv⟩ := Metric.mem_nhds_iff.mp
        ((evalPoly v f).continuous.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hpLv))
      obtain ⟨δv, hδv0, hδvε, haI⟩ := exists_near_left_endpoint hrs_nd hj h0 εv hεv
      obtain ⟨εw, hεw, hsubw⟩ := Metric.mem_nhds_iff.mp
        ((evalPoly w f).continuous.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hpLw))
      obtain ⟨δw, hδw0, hδwε, hbI⟩ := exists_near_left_endpoint hqs_nd hjw h0 εw hεw
      have hav : 0 < (evalPoly v f).eval (Lv + δv) := hsubv (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδv0]; exact hδvε)
      have hbw : 0 < (evalPoly w f).eval (Lw + δw) := hsubw (by
        rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδw0]; exact hδwε)
      rw [rsign_const_on_openInterval_of_no_root hno_v hx0I haI,
          rsign_const_on_openInterval_of_no_root hno_w hy0I hbI,
          rsign_pos_iff.mpr hav, rsign_pos_iff.mpr hbw]
    | zero =>
      have hpLv : (evalPoly v f).eval Lv = 0 := rsign_zero_iff.mp hsLv
      have hpLw : (evalPoly w f).eval Lw = 0 := rsign_zero_iff.mp (hL_sgn.symm.trans hsLv)
      have hcell_low : cellIdx rs x = cellIdx qs y := by
        rw [(mem_openInterval_iff_cellIdx hrs_nd hj x).mp hx0I,
            (mem_openInterval_iff_cellIdx hqs_nd hjw y).mp hy0I]
      have hderiv_sgn : rsign ((derivative (evalPoly v f)).eval x) =
          rsign ((derivative (evalPoly w f)).eval y) := by
        rw [evalPoly_derivative, evalPoly_derivative]
        exact hlow.sign_eq x y hcell_low (derivative f) (lowClosure_mem_deriv hf hfdeg)
      have hLvx : Lv < x := hx0I.1 ⟨j - 1, hj1⟩ (by dsimp; omega)
      have hLwy : Lw < y := hy0I.1 ⟨j - 1, hj1w⟩ (by dsimp; omega)
      rcases strictMono_or_strictAnti_on_no_deriv_root (evalPoly v f) (convex_openInterval rs j)
          (isOpen_openInterval rs j) hndv with
        ⟨hposv, _⟩ | ⟨hnegv, _⟩
      · have hposw_y : 0 < (derivative (evalPoly w f)).eval y :=
          rsign_pos_iff.mp (hderiv_sgn.symm.trans (rsign_pos_iff.mpr (hposv x hx0I)))
        rcases strictMono_or_strictAnti_on_no_deriv_root (evalPoly w f) (convex_openInterval qs j)
            (isOpen_openInterval qs j) hndw with
          ⟨hposw, _⟩ | ⟨hnegw, _⟩
        · have hmv : StrictMonoOn (fun z => (evalPoly v f).eval z) (Set.Icc Lv x) := by
            apply strictMonoOn_of_deriv_pos (convex_Icc Lv x) (evalPoly v f).continuous.continuousOn
            intro z hz; rw [interior_Icc] at hz
            rw [(Polynomial.hasDerivAt (evalPoly v f) z).deriv]
            exact hposv z (Ioo_left_subset_openInterval hrs_nd hj h0 hx0I hz)
          have hmw : StrictMonoOn (fun z => (evalPoly w f).eval z) (Set.Icc Lw y) := by
            apply strictMonoOn_of_deriv_pos (convex_Icc Lw y) (evalPoly w f).continuous.continuousOn
            intro z hz; rw [interior_Icc] at hz
            rw [(Polynomial.hasDerivAt (evalPoly w f) z).deriv]
            exact hposw z (Ioo_left_subset_openInterval hqs_nd hjw h0 hy0I hz)
          rw [rsign_pos_iff.mpr (hpLv ▸ hmv (Set.left_mem_Icc.mpr (le_of_lt hLvx))
                (Set.right_mem_Icc.mpr (le_of_lt hLvx)) hLvx),
              rsign_pos_iff.mpr (hpLw ▸ hmw (Set.left_mem_Icc.mpr (le_of_lt hLwy))
                (Set.right_mem_Icc.mpr (le_of_lt hLwy)) hLwy)]
        · exfalso; linarith [hnegw y hy0I]
      · have hnegw_y : (derivative (evalPoly w f)).eval y < 0 :=
          rsign_neg_iff.mp (hderiv_sgn.symm.trans (rsign_neg_iff.mpr (hnegv x hx0I)))
        rcases strictMono_or_strictAnti_on_no_deriv_root (evalPoly w f) (convex_openInterval qs j)
            (isOpen_openInterval qs j) hndw with
          ⟨hposw, _⟩ | ⟨hnegw, _⟩
        · exfalso; linarith [hposw y hy0I]
        · have hav : StrictAntiOn (fun z => (evalPoly v f).eval z) (Set.Icc Lv x) := by
            apply strictAntiOn_of_deriv_neg (convex_Icc Lv x) (evalPoly v f).continuous.continuousOn
            intro z hz; rw [interior_Icc] at hz
            rw [(Polynomial.hasDerivAt (evalPoly v f) z).deriv]
            exact hnegv z (Ioo_left_subset_openInterval hrs_nd hj h0 hx0I hz)
          have haw : StrictAntiOn (fun z => (evalPoly w f).eval z) (Set.Icc Lw y) := by
            apply strictAntiOn_of_deriv_neg (convex_Icc Lw y) (evalPoly w f).continuous.continuousOn
            intro z hz; rw [interior_Icc] at hz
            rw [(Polynomial.hasDerivAt (evalPoly w f) z).deriv]
            exact hnegw z (Ioo_left_subset_openInterval hqs_nd hjw h0 hy0I hz)
          rw [rsign_neg_iff.mpr (hpLv ▸ hav (Set.left_mem_Icc.mpr (le_of_lt hLvx))
                (Set.right_mem_Icc.mpr (le_of_lt hLvx)) hLvx),
              rsign_neg_iff.mpr (hpLw ▸ haw (Set.left_mem_Icc.mpr (le_of_lt hLwy))
                (Set.right_mem_Icc.mpr (le_of_lt hLwy)) hLwy)]
  · have hj0 : j = 0 := by omega
    subst hj0
    obtain ⟨Mv, hMv⟩ := eval_at_neg_inf_sign (evalPoly v f) (by omega)
    obtain ⟨Mw, hMw⟩ := eval_at_neg_inf_sign (evalPoly w f) (by omega)
    let av := min x Mv - 1
    let aw := min y Mw - 1
    have havI : av ∈ openInterval rs 0 :=
      ⟨fun i hi => by omega, fun i hi => lt_trans (by linarith [min_le_left x Mv]) (hx0I.2 i hi)⟩
    have hawI : aw ∈ openInterval qs 0 :=
      ⟨fun i hi => by omega, fun i hi => lt_trans (by linarith [min_le_left y Mw]) (hy0I.2 i hi)⟩
    rw [rsign_const_on_openInterval_of_no_root hno_v hx0I havI,
        rsign_const_on_openInterval_of_no_root hno_w hy0I hawI,
        hMv av (by linarith [min_le_right x Mv]),
        hMw aw (by linarith [min_le_right y Mw]), hdegv, hdegw]
    exact rsign_mul_congr rfl hlcsgn

/-- Predicate for a polynomial in `F` of formal degree `D + 1` whose leading coefficient
does not vanish at `v`. -/
def IsActiveTop {m : ℕ} (D : ℕ) (F : Finset (MvPolynomial (Fin m) ℤ)[X])
    (v : Fin m → ℝ) (f : (MvPolynomial (Fin m) ℤ)[X]) : Prop :=
  f ∈ F ∧ f.natDegree = D + 1 ∧ MvPolynomial.aeval v (f.coeff (D + 1)) ≠ 0

lemma isActiveTop_deg_v {m : ℕ} {D : ℕ} {F : Finset (MvPolynomial (Fin m) ℤ)[X]}
    {v : Fin m → ℝ} {f : (MvPolynomial (Fin m) ℤ)[X]}
    (hf : IsActiveTop D F v f) :
    (evalPoly v f).natDegree = D + 1 := by
  have hle : (evalPoly v f).natDegree ≤ D + 1 := Polynomial.natDegree_map_le.trans (le_of_eq hf.2.1)
  have hge : D + 1 ≤ (evalPoly v f).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [coeff_evalPoly]; exact hf.2.2)
  omega

lemma isActiveTop_deg_w {m : ℕ} {D : ℕ} {F : Finset (MvPolynomial (Fin m) ℤ)[X]}
    {v w : Fin m → ℝ}
    (hlow : SameSignTable (lowClosure D F) (evalPoly v) (evalPoly w))
    {f : (MvPolynomial (Fin m) ℤ)[X]} (hf : IsActiveTop D F v f) :
    (evalPoly w f).natDegree = D + 1 := by
  have hlc := const_sign_of_sameSignTable hlow (lowClosure_mem_top_coeff hf.1 hf.2.1 (le_refl _))
  have hnew : MvPolynomial.aeval w (f.coeff (D + 1)) ≠ 0 := fun h0 =>
    hf.2.2 (rsign_zero_iff.mp (hlc.trans (rsign_zero_iff.mpr h0)))
  have hle : (evalPoly w f).natDegree ≤ D + 1 := Polynomial.natDegree_map_le.trans (le_of_eq hf.2.1)
  have hge : D + 1 ≤ (evalPoly w f).natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rwa [coeff_evalPoly])
  omega

lemma isActiveTop_lc_sgn {m : ℕ} {D : ℕ} {F : Finset (MvPolynomial (Fin m) ℤ)[X]}
    {v w : Fin m → ℝ}
    (hlow : SameSignTable (lowClosure D F) (evalPoly v) (evalPoly w))
    {f : (MvPolynomial (Fin m) ℤ)[X]} (hf : IsActiveTop D F v f) :
    rsign (evalPoly v f).leadingCoeff = rsign (evalPoly w f).leadingCoeff := by
  rw [Polynomial.leadingCoeff, isActiveTop_deg_v hf, coeff_evalPoly,
      Polynomial.leadingCoeff, isActiveTop_deg_w hlow hf, coeff_evalPoly]
  exact const_sign_of_sameSignTable hlow (lowClosure_mem_top_coeff hf.1 hf.2.1 (le_refl _))

lemma isActiveTop_deriv_ne {m : ℕ} {D : ℕ} {F : Finset (MvPolynomial (Fin m) ℤ)[X]}
    {u : Fin m → ℝ} {f : (MvPolynomial (Fin m) ℤ)[X]}
    (hfF : f ∈ F) (hfdeg : f.natDegree = D + 1) (hdeg : (evalPoly u f).natDegree = D + 1)
    {j : ℕ} (hj : j ≤ (allRoots (lowClosure D F) (evalPoly u)).length)
    {x : ℝ} (hx : x ∈ openInterval (allRoots (lowClosure D F) (evalPoly u)) j) :
    (derivative (evalPoly u f)).eval x ≠ 0 := by
  intro hzero
  have hfD : derivative (evalPoly u f) ≠ 0 := by
    intro h0
    have hder : (derivative (evalPoly u f)).coeff D ≠ 0 := by
      rw [Polynomial.coeff_derivative, show D + 1 = (evalPoly u f).natDegree from hdeg.symm]
      have hlc : (evalPoly u f).leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (by intro h; rw [h, natDegree_zero] at hdeg; omega)
      have hcast : ((D : ℝ) + 1) ≠ 0 := by positivity
      exact mul_ne_zero hlc hcast
    rw [h0, coeff_zero] at hder
    exact hder rfl
  have hmem : x ∈ allRoots (lowClosure D F) (evalPoly u) := by
    apply (mem_allRoots_iff _ _ _).mpr
    refine ⟨derivative f, lowClosure_mem_deriv hfF hfdeg, ?_, ?_⟩
    · rwa [← evalPoly_derivative]
    · rwa [← evalPoly_derivative]
  have hnd := pairwise_lt_allRoots (lowClosure D F) (evalPoly u)
  have hodd := (cellIdx_odd_iff_mem hnd x).mpr hmem
  have hev := (mem_openInterval_iff_cellIdx hnd hj x).mp hx
  rw [hev] at hodd
  rcases hodd with ⟨k, hk⟩; omega

lemma isActiveTop_hasRoot_iff {m : ℕ} {D : ℕ} {F : Finset (MvPolynomial (Fin m) ℤ)[X]}
    {v w : Fin m → ℝ}
    (hlow : SameSignTable (lowClosure D F) (evalPoly v) (evalPoly w))
    {f : (MvPolynomial (Fin m) ℤ)[X]} (hf : IsActiveTop D F v f)
    {j : ℕ} (hj : j ≤ (allRoots (lowClosure D F) (evalPoly v)).length) :
    (∃ x ∈ openInterval (allRoots (lowClosure D F) (evalPoly v)) j, (evalPoly v f).eval x = 0) ↔
    (∃ y ∈ openInterval (allRoots (lowClosure D F) (evalPoly w)) j, (evalPoly w f).eval y = 0) := by
  have hrs_nd := pairwise_lt_allRoots (lowClosure D F) (evalPoly v)
  have hqs_nd := pairwise_lt_allRoots (lowClosure D F) (evalPoly w)
  have hlen := hlow.roots_len
  have hjw : j ≤ (allRoots (lowClosure D F) (evalPoly w)).length := hlen ▸ hj
  have hdegv := isActiveTop_deg_v hf
  have hdegw := isActiveTop_deg_w hlow hf
  rw [exists_root_in_openInterval_iff_ends hrs_nd hj (evalPoly v f) (by omega)
        (fun x hx => isActiveTop_deriv_ne hf.1 hf.2.1 hdegv hj hx),
      exists_root_in_openInterval_iff_ends hqs_nd hjw (evalPoly w f) (by omega)
        (fun y hy => isActiveTop_deriv_ne hf.1 hf.2.1 hdegw hjw hy)]
  dsimp only
  have hsL :
      (if h0 : 0 < j then rsign ((evalPoly v f).eval ((allRoots (lowClosure D F) (evalPoly v)).get ⟨j - 1, by omega⟩))
       else rsign ((-1 : ℝ) ^ (evalPoly v f).natDegree * (evalPoly v f).leadingCoeff)) =
      (if h0 : 0 < j then rsign ((evalPoly w f).eval ((allRoots (lowClosure D F) (evalPoly w)).get ⟨j - 1, by omega⟩))
       else rsign ((-1 : ℝ) ^ (evalPoly w f).natDegree * (evalPoly w f).leadingCoeff)) := by
    split_ifs with h0
    · have hj1 : j - 1 < (allRoots (lowClosure D F) (evalPoly v)).length := by omega
      have hj1w : j - 1 < (allRoots (lowClosure D F) (evalPoly w)).length := by omega
      exact top_sign_at_low_root D F hlow hf.1 hf.2.1 (List.get_mem _ ⟨j - 1, hj1⟩)
        (by rw [cellIdx_get hrs_nd ⟨j - 1, hj1⟩, cellIdx_get hqs_nd ⟨j - 1, hj1w⟩])
    · rw [hdegv, hdegw]
      exact rsign_mul_congr rfl (isActiveTop_lc_sgn hlow hf)
  have hsR :
      (if htop : j < (allRoots (lowClosure D F) (evalPoly v)).length then
        rsign ((evalPoly v f).eval ((allRoots (lowClosure D F) (evalPoly v)).get ⟨j, htop⟩))
       else rsign (evalPoly v f).leadingCoeff) =
      (if htop : j < (allRoots (lowClosure D F) (evalPoly w)).length then
        rsign ((evalPoly w f).eval ((allRoots (lowClosure D F) (evalPoly w)).get ⟨j, htop⟩))
       else rsign (evalPoly w f).leadingCoeff) := by
    by_cases htop : j < (allRoots (lowClosure D F) (evalPoly v)).length
    · have htopw : j < (allRoots (lowClosure D F) (evalPoly w)).length := hlen ▸ htop
      rw [dif_pos htop, dif_pos htopw]
      exact top_sign_at_low_root D F hlow hf.1 hf.2.1 (List.get_mem _ ⟨j, htop⟩)
        (by rw [cellIdx_get hrs_nd ⟨j, htop⟩, cellIdx_get hqs_nd ⟨j, htopw⟩])
    · have htopw : ¬ j < (allRoots (lowClosure D F) (evalPoly w)).length := hlen ▸ htop
      rw [dif_neg htop, dif_neg htopw]
      exact isActiveTop_lc_sgn hlow hf
  rw [hsL, hsR]

lemma mem_allRoots_union_iff_v {m : ℕ} (D : ℕ) (F : Finset (MvPolynomial (Fin m) ℤ)[X])
    (hF : ∀ p ∈ F, p.natDegree ≤ D + 1) (v : Fin m → ℝ) (x : ℝ) :
    x ∈ allRoots (F ∪ lowClosure D F) (evalPoly v) ↔
    x ∈ allRoots (lowClosure D F) (evalPoly v) ∨ ∃ f, IsActiveTop D F v f ∧ (evalPoly v f).eval x = 0 := by
  constructor
  · intro hx
    obtain ⟨f, hfU, hp0, hpx⟩ := (mem_allRoots_iff _ _ _).mp hx
    rw [Finset.mem_union] at hfU
    rcases hfU with hfF | hfFl
    · by_cases hdeg : f.natDegree ≤ D
      · left; exact (mem_allRoots_iff _ _ _).mpr ⟨f, lowClosure_mem_sub hfF hdeg, hp0, hpx⟩
      · have hfdeg : f.natDegree = D + 1 := by have := hF f hfF; omega
        by_cases hlc0 : MvPolynomial.aeval v (f.coeff (D + 1)) = 0
        · left
          have hdv : (evalPoly v f).natDegree ≤ D := by
            rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro i hi; rw [coeff_evalPoly]
            by_cases hie : i = D + 1
            · subst hie; exact hlc0
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
          have heqv : evalPoly v f = evalPoly v (truncPoly f D) := (map_truncPoly_eq _ f D hdv).symm
          rw [heqv] at hp0 hpx
          exact (mem_allRoots_iff _ _ _).mpr ⟨truncPoly f D, lowClosure_mem_trunc hfF hfdeg, hp0, hpx⟩
        · right; exact ⟨f, ⟨hfF, hfdeg, hlc0⟩, hpx⟩
    · left; exact (mem_allRoots_iff _ _ _).mpr ⟨f, hfFl, hp0, hpx⟩
  · rintro (hx | ⟨f, hfA, hfx⟩)
    · obtain ⟨g, hgFl, hp0, hpx⟩ := (mem_allRoots_iff _ _ _).mp hx
      exact (mem_allRoots_iff _ _ _).mpr ⟨g, Finset.mem_union_right _ hgFl, hp0, hpx⟩
    · have hp0 : evalPoly v f ≠ 0 := by
        intro h0; have := isActiveTop_deg_v hfA; rw [h0, natDegree_zero] at this; omega
      exact (mem_allRoots_iff _ _ _).mpr ⟨f, Finset.mem_union_left _ hfA.1, hp0, hfx⟩

lemma mem_allRoots_union_iff_w {m : ℕ} (D : ℕ) (F : Finset (MvPolynomial (Fin m) ℤ)[X])
    (hF : ∀ p ∈ F, p.natDegree ≤ D + 1) {v w : Fin m → ℝ}
    (hlow : SameSignTable (lowClosure D F) (evalPoly v) (evalPoly w)) (y : ℝ) :
    y ∈ allRoots (F ∪ lowClosure D F) (evalPoly w) ↔
    y ∈ allRoots (lowClosure D F) (evalPoly w) ∨ ∃ f, IsActiveTop D F v f ∧ (evalPoly w f).eval y = 0 := by
  constructor
  · intro hy
    obtain ⟨f, hfU, hp0, hpy⟩ := (mem_allRoots_iff _ _ _).mp hy
    rw [Finset.mem_union] at hfU
    rcases hfU with hfF | hfFl
    · by_cases hdeg : f.natDegree ≤ D
      · left; exact (mem_allRoots_iff _ _ _).mpr ⟨f, lowClosure_mem_sub hfF hdeg, hp0, hpy⟩
      · have hfdeg : f.natDegree = D + 1 := by have := hF f hfF; omega
        by_cases hlc0 : MvPolynomial.aeval v (f.coeff (D + 1)) = 0
        · left
          have hlcw : MvPolynomial.aeval w (f.coeff (D + 1)) = 0 := by
            have hlc := const_sign_of_sameSignTable hlow (lowClosure_mem_top_coeff hfF hfdeg (le_refl _))
            exact rsign_zero_iff.mp (hlc.symm.trans (rsign_zero_iff.mpr hlc0))
          have hdw : (evalPoly w f).natDegree ≤ D := by
            rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
            intro i hi; rw [coeff_evalPoly]
            by_cases hie : i = D + 1
            · subst hie; exact hlcw
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
          have heqw : evalPoly w f = evalPoly w (truncPoly f D) := (map_truncPoly_eq _ f D hdw).symm
          rw [heqw] at hp0 hpy
          exact (mem_allRoots_iff _ _ _).mpr ⟨truncPoly f D, lowClosure_mem_trunc hfF hfdeg, hp0, hpy⟩
        · right; exact ⟨f, ⟨hfF, hfdeg, hlc0⟩, hpy⟩
    · left; exact (mem_allRoots_iff _ _ _).mpr ⟨f, hfFl, hp0, hpy⟩
  · rintro (hy | ⟨f, hfA, hfy⟩)
    · obtain ⟨g, hgFl, hp0, hpy⟩ := (mem_allRoots_iff _ _ _).mp hy
      exact (mem_allRoots_iff _ _ _).mpr ⟨g, Finset.mem_union_right _ hgFl, hp0, hpy⟩
    · have hp0 : evalPoly w f ≠ 0 := by
        intro h0; have := isActiveTop_deg_w hlow hfA; rw [h0, natDegree_zero] at this; omega
      exact (mem_allRoots_iff _ _ _).mpr ⟨f, Finset.mem_union_left _ hfA.1, hp0, hfy⟩

lemma extend_root_exists_v_to_w {m : ℕ} (D : ℕ) (F : Finset (MvPolynomial (Fin m) ℤ)[X])
    (hF : ∀ p ∈ F, p.natDegree ≤ D + 1) {v w : Fin m → ℝ}
    (hlow : SameSignTable (lowClosure D F) (evalPoly v) (evalPoly w))
    {x : ℝ} (hx : x ∈ allRoots (F ∪ lowClosure D F) (evalPoly v)) :
    ∃ y ∈ allRoots (F ∪ lowClosure D F) (evalPoly w),
      cellIdx (allRoots (lowClosure D F) (evalPoly v)) x =
        cellIdx (allRoots (lowClosure D F) (evalPoly w)) y ∧
      (∀ f, IsActiveTop D F v f → ((evalPoly v f).eval x = 0 ↔ (evalPoly w f).eval y = 0)) := by
  have hrs_nd := pairwise_lt_allRoots (lowClosure D F) (evalPoly v)
  have hqs_nd := pairwise_lt_allRoots (lowClosure D F) (evalPoly w)
  have hlen := hlow.roots_len
  by_cases hxr : x ∈ allRoots (lowClosure D F) (evalPoly v)
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hxr
    let i' : Fin (allRoots (lowClosure D F) (evalPoly w)).length := ⟨i.val, hlen ▸ i.isLt⟩
    let y := (allRoots (lowClosure D F) (evalPoly w)).get i'
    refine ⟨y, (mem_allRoots_union_iff_w D F hF hlow y).mpr (Or.inl (List.get_mem _ _)), ?_, ?_⟩
    · rw [cellIdx_get hrs_nd i, cellIdx_get hqs_nd i']
    · intro f hfA
      have hs := top_sign_at_low_root D F hlow hfA.1 hfA.2.1 (List.get_mem _ i)
        (by rw [cellIdx_get hrs_nd i, cellIdx_get hqs_nd i'])
      rw [← rsign_zero_iff, ← rsign_zero_iff, hs]
  · obtain ⟨f, hfA, hfx⟩ := (mem_allRoots_union_iff_v D F hF v x).mp hx |>.resolve_left hxr
    have hnotodd : ¬ Odd (cellIdx (allRoots (lowClosure D F) (evalPoly v)) x) :=
      mt (cellIdx_odd_iff_mem hrs_nd x).mp hxr
    let j := cellIdx (allRoots (lowClosure D F) (evalPoly v)) x / 2
    have hcell : cellIdx (allRoots (lowClosure D F) (evalPoly v)) x = 2 * j := by
      have : cellIdx (allRoots (lowClosure D F) (evalPoly v)) x % 2 = 0 := by
        by_contra h1; exact hnotodd ⟨cellIdx (allRoots (lowClosure D F) (evalPoly v)) x / 2, by omega⟩
      omega
    have hj : j ≤ (allRoots (lowClosure D F) (evalPoly v)).length := by
      have := cellIdx_le_two_mul_length (allRoots (lowClosure D F) (evalPoly v)) x; omega
    have hjw : j ≤ (allRoots (lowClosure D F) (evalPoly w)).length := hlen ▸ hj
    have hxI : x ∈ openInterval (allRoots (lowClosure D F) (evalPoly v)) j :=
      (mem_openInterval_iff_cellIdx hrs_nd hj x).mpr hcell
    obtain ⟨y, hyI, hfy⟩ := (isActiveTop_hasRoot_iff hlow hfA hj).mp ⟨x, hxI, hfx⟩
    refine ⟨y, (mem_allRoots_union_iff_w D F hF hlow y).mpr (Or.inr ⟨f, hfA, hfy⟩), ?_, ?_⟩
    · rw [hcell, (mem_openInterval_iff_cellIdx hqs_nd hjw y).mp hyI]
    · intro h hhA
      constructor
      · intro hhx
        obtain ⟨yh, hyhI, hhyh⟩ := (isActiveTop_hasRoot_iff hlow hhA hj).mp ⟨x, hxI, hhx⟩
        have heq := (top_root_cmp_in_interval D F hlow hfA.1 hfA.2.1 hfA.2.2 hhA.1 hhA.2.1 hj
          (fun z hz => isActiveTop_deriv_ne hhA.1 hhA.2.1 (isActiveTop_deg_v hhA) hj hz)
          (fun z hz => isActiveTop_deriv_ne hhA.1 hhA.2.1 (isActiveTop_deg_w hlow hhA) hjw hz)
          hxI hfx hxI hhx hyI hfy hyhI hhyh).2.mp rfl
        rwa [heq]
      · intro hhy
        obtain ⟨xh, hxhI, hhxh⟩ := (isActiveTop_hasRoot_iff hlow hhA hj).mpr ⟨y, hyI, hhy⟩
        have heq := (top_root_cmp_in_interval D F hlow hfA.1 hfA.2.1 hfA.2.2 hhA.1 hhA.2.1 hj
          (fun z hz => isActiveTop_deriv_ne hhA.1 hhA.2.1 (isActiveTop_deg_v hhA) hj hz)
          (fun z hz => isActiveTop_deriv_ne hhA.1 hhA.2.1 (isActiveTop_deg_w hlow hhA) hjw hz)
          hxI hfx hxhI hhxh hyI hfy hyI hhy).2.mpr rfl
        rwa [heq]

lemma extend_root_exists_w_to_v {m : ℕ} (D : ℕ) (F : Finset (MvPolynomial (Fin m) ℤ)[X])
    (hF : ∀ p ∈ F, p.natDegree ≤ D + 1) {v w : Fin m → ℝ}
    (hlow : SameSignTable (lowClosure D F) (evalPoly v) (evalPoly w))
    {y : ℝ} (hy : y ∈ allRoots (F ∪ lowClosure D F) (evalPoly w)) :
    ∃ x ∈ allRoots (F ∪ lowClosure D F) (evalPoly v),
      cellIdx (allRoots (lowClosure D F) (evalPoly v)) x =
        cellIdx (allRoots (lowClosure D F) (evalPoly w)) y ∧
      (∀ f, IsActiveTop D F v f → ((evalPoly v f).eval x = 0 ↔ (evalPoly w f).eval y = 0)) := by
  have hrs_nd := pairwise_lt_allRoots (lowClosure D F) (evalPoly v)
  have hqs_nd := pairwise_lt_allRoots (lowClosure D F) (evalPoly w)
  have hlen := hlow.roots_len
  by_cases hyq : y ∈ allRoots (lowClosure D F) (evalPoly w)
  · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hyq
    let i' : Fin (allRoots (lowClosure D F) (evalPoly v)).length := ⟨i.val, hlen.symm ▸ i.isLt⟩
    let x := (allRoots (lowClosure D F) (evalPoly v)).get i'
    refine ⟨x, (mem_allRoots_union_iff_v D F hF v x).mpr (Or.inl (List.get_mem _ _)), ?_, ?_⟩
    · rw [cellIdx_get hrs_nd i', cellIdx_get hqs_nd i]
    · intro f hfA
      have hs := top_sign_at_low_root D F hlow hfA.1 hfA.2.1 (List.get_mem _ i')
        (by rw [cellIdx_get hrs_nd i', cellIdx_get hqs_nd i])
      rw [← rsign_zero_iff, ← rsign_zero_iff, hs]
  · obtain ⟨f, hfA, hfy⟩ := (mem_allRoots_union_iff_w D F hF hlow y).mp hy |>.resolve_left hyq
    have hnotodd : ¬ Odd (cellIdx (allRoots (lowClosure D F) (evalPoly w)) y) :=
      mt (cellIdx_odd_iff_mem hqs_nd y).mp hyq
    let j := cellIdx (allRoots (lowClosure D F) (evalPoly w)) y / 2
    have hcell : cellIdx (allRoots (lowClosure D F) (evalPoly w)) y = 2 * j := by
      have : cellIdx (allRoots (lowClosure D F) (evalPoly w)) y % 2 = 0 := by
        by_contra h1; exact hnotodd ⟨cellIdx (allRoots (lowClosure D F) (evalPoly w)) y / 2, by omega⟩
      omega
    have hjw : j ≤ (allRoots (lowClosure D F) (evalPoly w)).length := by
      have := cellIdx_le_two_mul_length (allRoots (lowClosure D F) (evalPoly w)) y; omega
    have hj : j ≤ (allRoots (lowClosure D F) (evalPoly v)).length := hlen ▸ hjw
    have hyI : y ∈ openInterval (allRoots (lowClosure D F) (evalPoly w)) j :=
      (mem_openInterval_iff_cellIdx hqs_nd hjw y).mpr hcell
    obtain ⟨x, hxI, hfx⟩ := (isActiveTop_hasRoot_iff hlow hfA hj).mpr ⟨y, hyI, hfy⟩
    refine ⟨x, (mem_allRoots_union_iff_v D F hF v x).mpr (Or.inr ⟨f, hfA, hfx⟩), ?_, ?_⟩
    · rw [hcell, (mem_openInterval_iff_cellIdx hrs_nd hj x).mp hxI]
    · intro h hhA
      constructor
      · intro hhx
        obtain ⟨yh, hyhI, hhyh⟩ := (isActiveTop_hasRoot_iff hlow hhA hj).mp ⟨x, hxI, hhx⟩
        have heq := (top_root_cmp_in_interval D F hlow hfA.1 hfA.2.1 hfA.2.2 hhA.1 hhA.2.1 hj
          (fun z hz => isActiveTop_deriv_ne hhA.1 hhA.2.1 (isActiveTop_deg_v hhA) hj hz)
          (fun z hz => isActiveTop_deriv_ne hhA.1 hhA.2.1 (isActiveTop_deg_w hlow hhA) hjw hz)
          hxI hfx hxI hhx hyI hfy hyhI hhyh).2.mp rfl
        rwa [heq]
      · intro hhy
        obtain ⟨xh, hxhI, hhxh⟩ := (isActiveTop_hasRoot_iff hlow hhA hj).mpr ⟨y, hyI, hhy⟩
        have heq := (top_root_cmp_in_interval D F hlow hfA.1 hfA.2.1 hfA.2.2 hhA.1 hhA.2.1 hj
          (fun z hz => isActiveTop_deriv_ne hhA.1 hhA.2.1 (isActiveTop_deg_v hhA) hj hz)
          (fun z hz => isActiveTop_deriv_ne hhA.1 hhA.2.1 (isActiveTop_deg_w hlow hhA) hjw hz)
          hxI hfx hxhI hhxh hyI hfy hyI hhy).2.mpr rfl
        rwa [heq]

lemma extend_root_bijection {m : ℕ} (D : ℕ) (F : Finset (MvPolynomial (Fin m) ℤ)[X])
    (hF : ∀ p ∈ F, p.natDegree ≤ D + 1) {v w : Fin m → ℝ}
    (hlow : SameSignTable (lowClosure D F) (evalPoly v) (evalPoly w)) :
    ∃ (hlen' : (allRoots (F ∪ lowClosure D F) (evalPoly v)).length =
        (allRoots (F ∪ lowClosure D F) (evalPoly w)).length),
      ∀ k : Fin (allRoots (F ∪ lowClosure D F) (evalPoly v)).length,
        cellIdx (allRoots (lowClosure D F) (evalPoly v))
          ((allRoots (F ∪ lowClosure D F) (evalPoly v)).get k) =
        cellIdx (allRoots (lowClosure D F) (evalPoly w))
          ((allRoots (F ∪ lowClosure D F) (evalPoly w)).get (k.cast hlen')) ∧
        (∀ f, IsActiveTop D F v f →
          ((evalPoly v f).eval ((allRoots (F ∪ lowClosure D F) (evalPoly v)).get k) = 0 ↔
           (evalPoly w f).eval ((allRoots (F ∪ lowClosure D F) (evalPoly w)).get (k.cast hlen')) = 0)) := by
  have hrs_nd := pairwise_lt_allRoots (lowClosure D F) (evalPoly v)
  have hqs_nd := pairwise_lt_allRoots (lowClosure D F) (evalPoly w)
  have hrs'_nd := pairwise_lt_allRoots (F ∪ lowClosure D F) (evalPoly v)
  have hqs'_nd := pairwise_lt_allRoots (F ∪ lowClosure D F) (evalPoly w)
  have hlen := hlow.roots_len
  let Φ : {x // x ∈ allRoots (F ∪ lowClosure D F) (evalPoly v)} →
      {y // y ∈ allRoots (F ∪ lowClosure D F) (evalPoly w)} := fun x =>
    ⟨Classical.choose (extend_root_exists_v_to_w D F hF hlow x.2),
      (Classical.choose_spec (extend_root_exists_v_to_w D F hF hlow x.2)).1⟩
  have hΦ_cell : ∀ x : {x // x ∈ allRoots (F ∪ lowClosure D F) (evalPoly v)},
      cellIdx (allRoots (lowClosure D F) (evalPoly v)) x.1 =
      cellIdx (allRoots (lowClosure D F) (evalPoly w)) (Φ x).1 :=
    fun x => (Classical.choose_spec (extend_root_exists_v_to_w D F hF hlow x.2)).2.1
  have hΦ_roots : ∀ x : {x // x ∈ allRoots (F ∪ lowClosure D F) (evalPoly v)},
      ∀ f, IsActiveTop D F v f →
      ((evalPoly v f).eval x.1 = 0 ↔ (evalPoly w f).eval (Φ x).1 = 0) :=
    fun x => (Classical.choose_spec (extend_root_exists_v_to_w D F hF hlow x.2)).2.2
  have hΦ_lt : ∀ x1 x2, x1.1 < x2.1 → (Φ x1).1 < (Φ x2).1 := by
    intro x1 x2 hlt
    have hle : cellIdx (allRoots (lowClosure D F) (evalPoly v)) x1.1 ≤
        cellIdx (allRoots (lowClosure D F) (evalPoly v)) x2.1 := cellIdx_mono _ (le_of_lt hlt)
    rw [hΦ_cell x1, hΦ_cell x2] at hle
    by_cases hce : cellIdx (allRoots (lowClosure D F) (evalPoly w)) (Φ x1).1 <
        cellIdx (allRoots (lowClosure D F) (evalPoly w)) (Φ x2).1
    · by_contra hge
      have := cellIdx_mono (allRoots (lowClosure D F) (evalPoly w)) (not_lt.mp hge)
      omega
    · have hceq : cellIdx (allRoots (lowClosure D F) (evalPoly w)) (Φ x1).1 =
          cellIdx (allRoots (lowClosure D F) (evalPoly w)) (Φ x2).1 := by omega
      have hceqr : cellIdx (allRoots (lowClosure D F) (evalPoly v)) x1.1 =
          cellIdx (allRoots (lowClosure D F) (evalPoly v)) x2.1 := by
        rw [hΦ_cell x1, hΦ_cell x2, hceq]
      have hx1not : x1.1 ∉ allRoots (lowClosure D F) (evalPoly v) := by
        intro hm
        have hm2 : x2.1 ∈ allRoots (lowClosure D F) (evalPoly v) :=
          (cellIdx_odd_iff_mem hrs_nd x2.1).mp (hceqr ▸ (cellIdx_odd_iff_mem hrs_nd x1.1).mpr hm)
        obtain ⟨i1, hi1⟩ := List.mem_iff_get.mp hm
        obtain ⟨i2, hi2⟩ := List.mem_iff_get.mp hm2
        have hget1 := cellIdx_get hrs_nd i1
        have hget2 := cellIdx_get hrs_nd i2
        rw [hi1] at hget1; rw [hi2] at hget2
        have hi : i1 = i2 := Fin.ext (by omega)
        rw [hi, hi2] at hi1; linarith
      have hx2not : x2.1 ∉ allRoots (lowClosure D F) (evalPoly v) := by
        intro hm
        exact hx1not ((cellIdx_odd_iff_mem hrs_nd x1.1).mp
          (hceqr.symm ▸ (cellIdx_odd_iff_mem hrs_nd x2.1).mpr hm))
      let j := cellIdx (allRoots (lowClosure D F) (evalPoly v)) x1.1 / 2
      have hce1 : cellIdx (allRoots (lowClosure D F) (evalPoly v)) x1.1 = 2 * j := by
        have hno : ¬ Odd (cellIdx (allRoots (lowClosure D F) (evalPoly v)) x1.1) :=
          mt (cellIdx_odd_iff_mem hrs_nd x1.1).mp hx1not
        have : cellIdx (allRoots (lowClosure D F) (evalPoly v)) x1.1 % 2 = 0 := by
          by_contra h1; exact hno ⟨cellIdx (allRoots (lowClosure D F) (evalPoly v)) x1.1 / 2, by omega⟩
        omega
      have hj : j ≤ (allRoots (lowClosure D F) (evalPoly v)).length := by
        have := cellIdx_le_two_mul_length (allRoots (lowClosure D F) (evalPoly v)) x1.1; omega
      have hjw : j ≤ (allRoots (lowClosure D F) (evalPoly w)).length := hlen ▸ hj
      have hx1I : x1.1 ∈ openInterval (allRoots (lowClosure D F) (evalPoly v)) j :=
        (mem_openInterval_iff_cellIdx hrs_nd hj x1.1).mpr hce1
      have hx2I : x2.1 ∈ openInterval (allRoots (lowClosure D F) (evalPoly v)) j :=
        (mem_openInterval_iff_cellIdx hrs_nd hj x2.1).mpr (hceqr ▸ hce1)
      have hy1I : (Φ x1).1 ∈ openInterval (allRoots (lowClosure D F) (evalPoly w)) j :=
        (mem_openInterval_iff_cellIdx hqs_nd hjw _).mpr (by rw [← hΦ_cell x1, hce1])
      have hy2I : (Φ x2).1 ∈ openInterval (allRoots (lowClosure D F) (evalPoly w)) j :=
        (mem_openInterval_iff_cellIdx hqs_nd hjw _).mpr (by rw [← hΦ_cell x2, ← hceqr, hce1])
      obtain ⟨f1, hf1A, hf1x⟩ := (mem_allRoots_union_iff_v D F hF v x1.1).mp x1.2 |>.resolve_left hx1not
      obtain ⟨f2, hf2A, hf2x⟩ := (mem_allRoots_union_iff_v D F hF v x2.1).mp x2.2 |>.resolve_left hx2not
      exact (top_root_cmp_in_interval D F hlow hf1A.1 hf1A.2.1 hf1A.2.2 hf2A.1 hf2A.2.1 hj
        (fun z hz => isActiveTop_deriv_ne hf2A.1 hf2A.2.1 (isActiveTop_deg_v hf2A) hj hz)
        (fun z hz => isActiveTop_deriv_ne hf2A.1 hf2A.2.1 (isActiveTop_deg_w hlow hf2A) hjw hz)
        hx1I hf1x hx2I hf2x hy1I ((hΦ_roots x1 f1 hf1A).mp hf1x)
        hy2I ((hΦ_roots x2 f2 hf2A).mp hf2x)).1.mp hlt
  have hΦ_surj : Function.Surjective Φ := by
    intro y
    obtain ⟨x, hxr', hcell, hrt⟩ := extend_root_exists_w_to_v D F hF hlow y.2
    refine ⟨⟨x, hxr'⟩, Subtype.ext ?_⟩
    have hce : cellIdx (allRoots (lowClosure D F) (evalPoly w)) (Φ ⟨x, hxr'⟩).1 =
        cellIdx (allRoots (lowClosure D F) (evalPoly w)) y.1 := by
      rw [← hΦ_cell ⟨x, hxr'⟩, hcell]
    by_cases hyq : y.1 ∈ allRoots (lowClosure D F) (evalPoly w)
    · have hmq : (Φ ⟨x, hxr'⟩).1 ∈ allRoots (lowClosure D F) (evalPoly w) :=
        (cellIdx_odd_iff_mem hqs_nd _).mp (hce.symm ▸ (cellIdx_odd_iff_mem hqs_nd y.1).mpr hyq)
      obtain ⟨i1, hi1⟩ := List.mem_iff_get.mp hmq
      obtain ⟨i2, hi2⟩ := List.mem_iff_get.mp hyq
      have hg1 := cellIdx_get hqs_nd i1
      have hg2 := cellIdx_get hqs_nd i2
      rw [hi1] at hg1; rw [hi2] at hg2
      have hi : i1 = i2 := Fin.ext (by omega)
      rw [← hi1, hi, hi2]
    · obtain ⟨f, hfA, hfy⟩ := (mem_allRoots_union_iff_w D F hF hlow y.1).mp y.2 |>.resolve_left hyq
      have hfx : (evalPoly v f).eval x = 0 := (hrt f hfA).mpr hfy
      have hfy' : (evalPoly w f).eval (Φ ⟨x, hxr'⟩).1 = 0 := (hΦ_roots ⟨x, hxr'⟩ f hfA).mp hfx
      let j := cellIdx (allRoots (lowClosure D F) (evalPoly w)) y.1 / 2
      have hcy : cellIdx (allRoots (lowClosure D F) (evalPoly w)) y.1 = 2 * j := by
        have hno : ¬ Odd (cellIdx (allRoots (lowClosure D F) (evalPoly w)) y.1) :=
          mt (cellIdx_odd_iff_mem hqs_nd y.1).mp hyq
        have : cellIdx (allRoots (lowClosure D F) (evalPoly w)) y.1 % 2 = 0 := by
          by_contra h1; exact hno ⟨cellIdx (allRoots (lowClosure D F) (evalPoly w)) y.1 / 2, by omega⟩
        omega
      have hjw : j ≤ (allRoots (lowClosure D F) (evalPoly w)).length := by
        have := cellIdx_le_two_mul_length (allRoots (lowClosure D F) (evalPoly w)) y.1; omega
      have hyI : y.1 ∈ openInterval (allRoots (lowClosure D F) (evalPoly w)) j :=
        (mem_openInterval_iff_cellIdx hqs_nd hjw y.1).mpr hcy
      have hy'I : (Φ ⟨x, hxr'⟩).1 ∈ openInterval (allRoots (lowClosure D F) (evalPoly w)) j :=
        (mem_openInterval_iff_cellIdx hqs_nd hjw _).mpr (hce.trans hcy)
      exact unique_root_on_interval_of_no_deriv_root (evalPoly w f)
        (convex_openInterval _ j) (isOpen_openInterval _ j)
        (fun z hz => isActiveTop_deriv_ne hfA.1 hfA.2.1 (isActiveTop_deg_w hlow hfA) hjw hz)
        hy'I hyI hfy' hfy
  obtain ⟨hlen', hΦ_get⟩ := orderIso_list_length_and_get hrs'_nd (nodup_allRoots _ _)
    hqs'_nd (nodup_allRoots _ _) Φ hΦ_lt hΦ_surj
  refine ⟨hlen', fun k => ?_⟩
  rw [← hΦ_get k]
  exact ⟨hΦ_cell ⟨_, List.get_mem _ k⟩, hΦ_roots ⟨_, List.get_mem _ k⟩⟩

lemma top_sign_in_interval_with_root {m : ℕ} (D : ℕ) (F : Finset (MvPolynomial (Fin m) ℤ)[X])
    {v w : Fin m → ℝ}
    (hlow : SameSignTable (lowClosure D F) (evalPoly v) (evalPoly w))
    {p : (MvPolynomial (Fin m) ℤ)[X]} (hpA : IsActiveTop D F v p)
    {j : ℕ} (hj : j ≤ (allRoots (lowClosure D F) (evalPoly v)).length)
    {x y xf yf : ℝ}
    (hx0I : x ∈ openInterval (allRoots (lowClosure D F) (evalPoly v)) j)
    (hy0I : y ∈ openInterval (allRoots (lowClosure D F) (evalPoly w)) j)
    (hxfI : xf ∈ openInterval (allRoots (lowClosure D F) (evalPoly v)) j)
    (hyfI : yf ∈ openInterval (allRoots (lowClosure D F) (evalPoly w)) j)
    (hfx : (evalPoly v p).eval xf = 0) (hfy : (evalPoly w p).eval yf = 0)
    (hcell_low : cellIdx (allRoots (lowClosure D F) (evalPoly v)) x =
      cellIdx (allRoots (lowClosure D F) (evalPoly w)) y)
    (hcmp_lt : x < xf ↔ y < yf) (hcmp_eq : x = xf ↔ y = yf) :
    rsign ((evalPoly v p).eval x) = rsign ((evalPoly w p).eval y) := by
  have hjw : j ≤ (allRoots (lowClosure D F) (evalPoly w)).length := hlow.roots_len ▸ hj
  have hderiv_sgn : rsign ((derivative (evalPoly v p)).eval x) =
      rsign ((derivative (evalPoly w p)).eval y) := by
    rw [evalPoly_derivative, evalPoly_derivative]
    exact hlow.sign_eq x y hcell_low (derivative p) (lowClosure_mem_deriv hpA.1 hpA.2.1)
  have hdv : ∀ z ∈ openInterval (allRoots (lowClosure D F) (evalPoly v)) j,
      (derivative (evalPoly v p)).eval z ≠ 0 :=
    fun z hz => isActiveTop_deriv_ne hpA.1 hpA.2.1 (isActiveTop_deg_v hpA) hj hz
  have hdw : ∀ z ∈ openInterval (allRoots (lowClosure D F) (evalPoly w)) j,
      (derivative (evalPoly w p)).eval z ≠ 0 :=
    fun z hz => isActiveTop_deriv_ne hpA.1 hpA.2.1 (isActiveTop_deg_w hlow hpA) hjw hz
  rcases strictMono_or_strictAnti_on_no_deriv_root (evalPoly v p) (convex_openInterval _ j)
      (isOpen_openInterval _ j) hdv with ⟨hposv, hmonov⟩ | ⟨hnegv, hantiv⟩
  · have hposw_y : 0 < (derivative (evalPoly w p)).eval y :=
      rsign_pos_iff.mp (hderiv_sgn.symm.trans (rsign_pos_iff.mpr (hposv x hx0I)))
    rcases strictMono_or_strictAnti_on_no_deriv_root (evalPoly w p) (convex_openInterval _ j)
        (isOpen_openInterval _ j) hdw with ⟨_, hmonow⟩ | ⟨hnegw, _⟩
    · rcases lt_trichotomy x xf with hlt | heq | hgt
      · have hlt' := hcmp_lt.mp hlt
        rw [rsign_neg_iff.mpr (hfx ▸ hmonov hx0I hxfI hlt),
            rsign_neg_iff.mpr (hfy ▸ hmonow hy0I hyfI hlt')]
      · have heq' := hcmp_eq.mp heq
        rw [heq, heq', hfx, hfy]
      · have hgt' : yf < y := by
          rcases lt_trichotomy y yf with h1 | h2 | h3
          · linarith [hcmp_lt.mpr h1]
          · linarith [hcmp_eq.mpr h2]
          · exact h3
        rw [rsign_pos_iff.mpr (hfx ▸ hmonov hxfI hx0I hgt),
            rsign_pos_iff.mpr (hfy ▸ hmonow hyfI hy0I hgt')]
    · exfalso; linarith [hnegw y hy0I]
  · have hnegw_y : (derivative (evalPoly w p)).eval y < 0 :=
      rsign_neg_iff.mp (hderiv_sgn.symm.trans (rsign_neg_iff.mpr (hnegv x hx0I)))
    rcases strictMono_or_strictAnti_on_no_deriv_root (evalPoly w p) (convex_openInterval _ j)
        (isOpen_openInterval _ j) hdw with ⟨hposw, _⟩ | ⟨_, hantiw⟩
    · exfalso; linarith [hposw y hy0I]
    · rcases lt_trichotomy x xf with hlt | heq | hgt
      · have hlt' := hcmp_lt.mp hlt
        rw [rsign_pos_iff.mpr (hfx ▸ hantiv hx0I hxfI hlt),
            rsign_pos_iff.mpr (hfy ▸ hantiw hy0I hyfI hlt')]
      · have heq' := hcmp_eq.mp heq
        rw [heq, heq', hfx, hfy]
      · have hgt' : yf < y := by
          rcases lt_trichotomy y yf with h1 | h2 | h3
          · linarith [hcmp_lt.mpr h1]
          · linarith [hcmp_eq.mpr h2]
          · exact h3
        rw [rsign_neg_iff.mpr (hfx ▸ hantiv hxfI hx0I hgt),
            rsign_neg_iff.mpr (hfy ▸ hantiw hyfI hy0I hgt')]

/-- Extending sign-table equivalence from `lowClosure D F` to `F ∪ lowClosure D F`. -/
lemma extend_sameSignTable_step {m : ℕ} (D : ℕ) (F : Finset (MvPolynomial (Fin m) ℤ)[X])
    (hF : ∀ p ∈ F, p.natDegree ≤ D + 1) (v w : Fin m → ℝ)
    (hlow : SameSignTable (lowClosure D F) (evalPoly v) (evalPoly w)) :
    SameSignTable (F ∪ lowClosure D F) (evalPoly v) (evalPoly w) := by
  have hrs_nd := pairwise_lt_allRoots (lowClosure D F) (evalPoly v)
  have hqs_nd := pairwise_lt_allRoots (lowClosure D F) (evalPoly w)
  have hrs'_nd := pairwise_lt_allRoots (F ∪ lowClosure D F) (evalPoly v)
  have hqs'_nd := pairwise_lt_allRoots (F ∪ lowClosure D F) (evalPoly w)
  obtain ⟨hlen', hcorr⟩ := extend_root_bijection D F hF hlow
  refine ⟨hlen', ?_⟩
  intro x y hcell' p hpU
  have hcell_low : cellIdx (allRoots (lowClosure D F) (evalPoly v)) x =
      cellIdx (allRoots (lowClosure D F) (evalPoly w)) y := by
    apply cellIdx_sub_eq_of_corr (nodup_allRoots _ _) hrs'_nd (nodup_allRoots _ _)
      (nodup_allRoots _ _) hqs'_nd (nodup_allRoots _ _) hlen'
      (fun r hr => (mem_allRoots_union_iff_v D F hF v r).mpr (Or.inl hr))
      (fun q hq => (mem_allRoots_union_iff_w D F hF hlow q).mpr (Or.inl hq))
      (fun k => by
        rw [← cellIdx_odd_iff_mem hrs_nd, ← cellIdx_odd_iff_mem hqs_nd, (hcorr k).1])
      hcell'
  rw [Finset.mem_union] at hpU
  rcases hpU with hpF | hpFl
  · by_cases hdeg : p.natDegree ≤ D
    · exact hlow.sign_eq x y hcell_low p (lowClosure_mem_sub hpF hdeg)
    · have hpdeg : p.natDegree = D + 1 := by have := hF p hpF; omega
      by_cases hlc0 : MvPolynomial.aeval v (p.coeff (D + 1)) = 0
      · have hlcw : MvPolynomial.aeval w (p.coeff (D + 1)) = 0 := by
          have hlc := const_sign_of_sameSignTable hlow (lowClosure_mem_top_coeff hpF hpdeg (le_refl _))
          exact rsign_zero_iff.mp (hlc.symm.trans (rsign_zero_iff.mpr hlc0))
        have hdv : (evalPoly v p).natDegree ≤ D := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro i hi; rw [coeff_evalPoly]
          by_cases hie : i = D + 1
          · subst hie; exact hlc0
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
        have hdw : (evalPoly w p).natDegree ≤ D := by
          rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
          intro i hi; rw [coeff_evalPoly]
          by_cases hie : i = D + 1
          · subst hie; exact hlcw
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
        have heqv : evalPoly v p = evalPoly v (truncPoly p D) := (map_truncPoly_eq _ p D hdv).symm
        have heqw : evalPoly w p = evalPoly w (truncPoly p D) := (map_truncPoly_eq _ p D hdw).symm
        rw [heqv, heqw]
        exact hlow.sign_eq x y hcell_low (truncPoly p D) (lowClosure_mem_trunc hpF hpdeg)
      · have hpA : IsActiveTop D F v p := ⟨hpF, hpdeg, hlc0⟩
        by_cases hx0r : x ∈ allRoots (lowClosure D F) (evalPoly v)
        · exact top_sign_at_low_root D F hlow hpF hpdeg hx0r hcell_low
        · let j := cellIdx (allRoots (lowClosure D F) (evalPoly v)) x / 2
          have hc0 : cellIdx (allRoots (lowClosure D F) (evalPoly v)) x = 2 * j := by
            have hno : ¬ Odd (cellIdx (allRoots (lowClosure D F) (evalPoly v)) x) :=
              mt (cellIdx_odd_iff_mem hrs_nd x).mp hx0r
            have : cellIdx (allRoots (lowClosure D F) (evalPoly v)) x % 2 = 0 := by
              by_contra h1; exact hno ⟨cellIdx (allRoots (lowClosure D F) (evalPoly v)) x / 2, by omega⟩
            omega
          have hj : j ≤ (allRoots (lowClosure D F) (evalPoly v)).length := by
            have := cellIdx_le_two_mul_length (allRoots (lowClosure D F) (evalPoly v)) x; omega
          have hjw : j ≤ (allRoots (lowClosure D F) (evalPoly w)).length := hlow.roots_len ▸ hj
          have hx0I : x ∈ openInterval (allRoots (lowClosure D F) (evalPoly v)) j :=
            (mem_openInterval_iff_cellIdx hrs_nd hj x).mpr hc0
          have hy0I : y ∈ openInterval (allRoots (lowClosure D F) (evalPoly w)) j :=
            (mem_openInterval_iff_cellIdx hqs_nd hjw y).mpr (hcell_low ▸ hc0)
          by_cases hroot : ∃ xf ∈ openInterval (allRoots (lowClosure D F) (evalPoly v)) j,
              (evalPoly v p).eval xf = 0
          · obtain ⟨xf, hxfI, hfx⟩ := hroot
            obtain ⟨yf, hyfI, hfy⟩ := (isActiveTop_hasRoot_iff hlow hpA hj).mp ⟨xf, hxfI, hfx⟩
            have hxf_mem : xf ∈ allRoots (F ∪ lowClosure D F) (evalPoly v) :=
              (mem_allRoots_union_iff_v D F hF v xf).mpr (Or.inr ⟨p, hpA, hfx⟩)
            obtain ⟨kf, hkf⟩ := List.mem_iff_get.mp hxf_mem
            have hkf_y : (allRoots (F ∪ lowClosure D F) (evalPoly w)).get (kf.cast hlen') = yf := by
              have h1 : (allRoots (F ∪ lowClosure D F) (evalPoly w)).get (kf.cast hlen') ∈
                  openInterval (allRoots (lowClosure D F) (evalPoly w)) j := by
                apply (mem_openInterval_iff_cellIdx hqs_nd hjw _).mpr
                rw [← (hcorr kf).1, hkf]
                exact (mem_openInterval_iff_cellIdx hrs_nd hj xf).mp hxfI
              have h2 : (evalPoly w p).eval
                  ((allRoots (F ∪ lowClosure D F) (evalPoly w)).get (kf.cast hlen')) = 0 :=
                ((hcorr kf).2 p hpA).mp (hkf ▸ hfx)
              exact unique_root_on_interval_of_no_deriv_root (evalPoly w p)
                (convex_openInterval _ j) (isOpen_openInterval _ j)
                (fun z hz => isActiveTop_deriv_ne hpF hpdeg (isActiveTop_deg_w hlow hpA) hjw hz)
                h1 hyfI h2 hfy
            have hcmp_lt : x < xf ↔ y < yf := by
              rw [← hkf, ← hkf_y, lt_get_iff_cellIdx hrs'_nd kf x,
                  lt_get_iff_cellIdx hqs'_nd (kf.cast hlen') y, hcell', Fin.val_cast]
            have hcmp_eq : x = xf ↔ y = yf := by
              rw [← hkf, ← hkf_y, eq_get_iff_cellIdx hrs'_nd kf x,
                  eq_get_iff_cellIdx hqs'_nd (kf.cast hlen') y, hcell', Fin.val_cast]
            exact top_sign_in_interval_with_root D F hlow hpA hj hx0I hy0I hxfI hyfI
              hfx hfy hcell_low hcmp_lt hcmp_eq
          · exact top_sign_on_rootfree_interval D F hlow hpF hpdeg
              (isActiveTop_deg_v hpA) (isActiveTop_deg_w hlow hpA) (isActiveTop_lc_sgn hlow hpA) hj
              (fun z hz => isActiveTop_deriv_ne hpF hpdeg (isActiveTop_deg_v hpA) hj hz)
              (fun z hz => isActiveTop_deriv_ne hpF hpdeg (isActiveTop_deg_w hlow hpA) hjw hz)
              hroot (mt (isActiveTop_hasRoot_iff hlow hpA hj).mpr hroot) hx0I hy0I
  · exact hlow.sign_eq x y hcell_low p hpFl

/-- Main Cohen-Hormander theorem (by induction on degree bound `D`). -/
theorem cohen_hormander_deg {m : ℕ} :
    ∀ (D : ℕ) (F : Finset (MvPolynomial (Fin m) ℤ)[X]),
      (∀ p ∈ F, p.natDegree ≤ D) →
      ∃ (F' : Finset (MvPolynomial (Fin m) ℤ)[X]) (G : Finset (MvPolynomial (Fin m) ℤ)),
        F ⊆ F' ∧
        ∀ v w : Fin m → ℝ, SameSigns G v w → SameSignTable F' (evalPoly v) (evalPoly w) := by
  intro D
  induction D with
  | zero =>
    intro F hF
    refine ⟨F, F.image (fun p => p.coeff 0), Finset.Subset.refl _, ?_⟩
    intro v w hG
    have hconst : ∀ p ∈ F, evalPoly v p = C (MvPolynomial.aeval v (p.coeff 0)) ∧
        evalPoly w p = C (MvPolynomial.aeval w (p.coeff 0)) := by
      intro p hp
      have hp0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero (hF p hp)
      have hv0 : (evalPoly v p).natDegree = 0 :=
        Nat.eq_zero_of_le_zero (Polynomial.natDegree_map_le.trans (le_of_eq hp0))
      have hw0 : (evalPoly w p).natDegree = 0 :=
        Nat.eq_zero_of_le_zero (Polynomial.natDegree_map_le.trans (le_of_eq hp0))
      exact ⟨by rw [Polynomial.eq_C_of_natDegree_eq_zero hv0, coeff_evalPoly],
             by rw [Polynomial.eq_C_of_natDegree_eq_zero hw0, coeff_evalPoly]⟩
    have hnil_v : allRoots F (evalPoly v) = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro x hx
      obtain ⟨p, hpF, hq0, hqx⟩ := (mem_allRoots_iff _ _ _).mp hx
      rw [(hconst p hpF).1] at hq0 hqx
      simp only [eval_C] at hqx
      exact hq0 (by rw [hqx, map_zero])
    have hnil_w : allRoots F (evalPoly w) = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro x hx
      obtain ⟨p, hpF, hq0, hqx⟩ := (mem_allRoots_iff _ _ _).mp hx
      rw [(hconst p hpF).2] at hq0 hqx
      simp only [eval_C] at hqx
      exact hq0 (by rw [hqx, map_zero])
    refine ⟨by rw [hnil_v, hnil_w], ?_⟩
    intro x y _ p hpF
    rw [(hconst p hpF).1, (hconst p hpF).2, eval_C, eval_C]
    exact hG (p.coeff 0) (Finset.mem_image_of_mem _ hpF)
  | succ d ih =>
    intro F hF
    let Fl := lowClosure d F
    have hFl : ∀ p ∈ Fl, p.natDegree ≤ d := lowClosure_natDegree_le d F
    obtain ⟨F', G, hFlF', hG⟩ := ih Fl hFl
    refine ⟨F ∪ Fl, G, Finset.subset_union_left, ?_⟩
    intro v w hvw
    exact extend_sameSignTable_step d F hF v w ((hG v w hvw).mono hFlF')

/-! ### Top-level semantic quantifier elimination for real polynomial sign invariants -/

/-- A predicate `P : (Fin m → ℝ) → Prop` is sign-definable (semialgebraic) if it is invariant
under `SameSigns G` for some finite set `G` of integer polynomials. -/
def IsSignDefinable {m : ℕ} (P : (Fin m → ℝ) → Prop) : Prop :=
  ∃ G : Finset (MvPolynomial (Fin m) ℤ),
    ∀ v w : Fin m → ℝ, SameSigns G v w → (P v ↔ P w)

/-- Cohen-Hormander projection theorem: existential quantification over `ℝ` preserves
`IsSignDefinable`. -/
theorem isSignDefinable_exists {m : ℕ} {P : (Fin (m + 1) → ℝ) → Prop}
    (hP : IsSignDefinable P) :
    IsSignDefinable (fun v : Fin m → ℝ => ∃ x : ℝ, P (Fin.cons x v)) := by
  obtain ⟨F0, hF0⟩ := hP
  let F : Finset (MvPolynomial (Fin m) ℤ)[X] := F0.image (MvPolynomial.finSuccEquiv ℤ m)
  let D : ℕ := F.sup Polynomial.natDegree
  have hFdeg : ∀ p ∈ F, p.natDegree ≤ D := fun p hp => Finset.le_sup (f := Polynomial.natDegree) hp
  obtain ⟨F', G, hFF', hG⟩ := cohen_hormander_deg D F hFdeg
  refine ⟨G, ?_⟩
  have heval_cons : ∀ (v : Fin m → ℝ) (x : ℝ) (f : MvPolynomial (Fin (m + 1)) ℤ),
      (evalPoly v (MvPolynomial.finSuccEquiv ℤ m f)).eval x = MvPolynomial.aeval (Fin.cons x v) f := by
    intro v x f
    induction f using MvPolynomial.induction_on with
    | C c => simp [evalPoly]
    | add p q ihp ihq =>
      simp only [map_add, evalPoly, Polynomial.map_add, eval_add]
      exact congrArg₂ (· + ·) ihp ihq
    | mul_X p i ihp =>
      simp only [map_mul, evalPoly, Polynomial.map_mul, eval_mul]
      refine congrArg₂ (· * ·) ihp ?_
      cases i using Fin.cases with
      | zero => simp [MvPolynomial.finSuccEquiv_X_zero]
      | succ j => simp [MvPolynomial.finSuccEquiv_X_succ]
  have hfwd : ∀ v w : Fin m → ℝ, SameSigns G v w →
      (∃ x : ℝ, P (Fin.cons x v)) → (∃ y : ℝ, P (Fin.cons y w)) := by
    intro v w hvw ⟨x, hx⟩
    have hst := hG v w hvw
    obtain ⟨y, hy⟩ := hst.exists_same_signs x
    refine ⟨y, (hF0 (Fin.cons x v) (Fin.cons y w) ?_).mp hx⟩
    intro f hfF0
    have hmem : MvPolynomial.finSuccEquiv ℤ m f ∈ F' :=
      hFF' (Finset.mem_image_of_mem _ hfF0)
    have hs := hy _ hmem
    rwa [heval_cons v x f, heval_cons w y f] at hs
  intro v w hvw
  refine ⟨hfwd v w hvw, hfwd w v (fun g hg => (hvw g hg).symm)⟩

lemma isSignDefinable_not {m : ℕ} {P : (Fin m → ℝ) → Prop} (hP : IsSignDefinable P) :
    IsSignDefinable (fun v => ¬ P v) := by
  obtain ⟨G, hG⟩ := hP
  exact ⟨G, fun v w hvw => not_congr (hG v w hvw)⟩

lemma isSignDefinable_and {m : ℕ} {P Q : (Fin m → ℝ) → Prop}
    (hP : IsSignDefinable P) (hQ : IsSignDefinable Q) :
    IsSignDefinable (fun v => P v ∧ Q v) := by
  obtain ⟨GP, hGP⟩ := hP
  obtain ⟨GQ, hGQ⟩ := hQ
  refine ⟨GP ∪ GQ, fun v w hvw => and_congr ?_ ?_⟩
  · exact hGP v w (fun g hg => hvw g (Finset.mem_union_left _ hg))
  · exact hGQ v w (fun g hg => hvw g (Finset.mem_union_right _ hg))

lemma isSignDefinable_or {m : ℕ} {P Q : (Fin m → ℝ) → Prop}
    (hP : IsSignDefinable P) (hQ : IsSignDefinable Q) :
    IsSignDefinable (fun v => P v ∨ Q v) := by
  obtain ⟨GP, hGP⟩ := hP
  obtain ⟨GQ, hGQ⟩ := hQ
  refine ⟨GP ∪ GQ, fun v w hvw => or_congr ?_ ?_⟩
  · exact hGP v w (fun g hg => hvw g (Finset.mem_union_left _ hg))
  · exact hGQ v w (fun g hg => hvw g (Finset.mem_union_right _ hg))

lemma isSignDefinable_imp {m : ℕ} {P Q : (Fin m → ℝ) → Prop}
    (hP : IsSignDefinable P) (hQ : IsSignDefinable Q) :
    IsSignDefinable (fun v => P v → Q v) := by
  obtain ⟨GP, hGP⟩ := hP
  obtain ⟨GQ, hGQ⟩ := hQ
  refine ⟨GP ∪ GQ, fun v w hvw => imp_congr ?_ ?_⟩
  · exact hGP v w (fun g hg => hvw g (Finset.mem_union_left _ hg))
  · exact hGQ v w (fun g hg => hvw g (Finset.mem_union_right _ hg))

lemma isSignDefinable_forall {m : ℕ} {P : (Fin (m + 1) → ℝ) → Prop}
    (hP : IsSignDefinable P) :
    IsSignDefinable (fun v : Fin m → ℝ => ∀ x : ℝ, P (Fin.cons x v)) := by
  have h1 := isSignDefinable_not (isSignDefinable_exists (isSignDefinable_not hP))
  obtain ⟨G, hG⟩ := h1
  refine ⟨G, fun v w hvw => ?_⟩
  simpa using hG v w hvw

lemma isSignDefinable_eq_zero {m : ℕ} (p : MvPolynomial (Fin m) ℤ) :
    IsSignDefinable (fun v : Fin m → ℝ => MvPolynomial.aeval v p = 0) := by
  refine ⟨{p}, fun v w hvw => ?_⟩
  dsimp only
  have h := hvw p (Finset.mem_singleton_self p)
  rw [← rsign_zero_iff, ← rsign_zero_iff, h]

lemma isSignDefinable_lt_zero {m : ℕ} (p : MvPolynomial (Fin m) ℤ) :
    IsSignDefinable (fun v : Fin m → ℝ => MvPolynomial.aeval v p < 0) := by
  refine ⟨{p}, fun v w hvw => ?_⟩
  dsimp only
  have h := hvw p (Finset.mem_singleton_self p)
  rw [← rsign_neg_iff, ← rsign_neg_iff, h]

lemma isSignDefinable_pos {m : ℕ} (p : MvPolynomial (Fin m) ℤ) :
    IsSignDefinable (fun v : Fin m → ℝ => 0 < MvPolynomial.aeval v p) := by
  refine ⟨{p}, fun v w hvw => ?_⟩
  dsimp only
  have h := hvw p (Finset.mem_singleton_self p)
  rw [← rsign_pos_iff, ← rsign_pos_iff, h]

lemma isSignDefinable_reindex {m n : ℕ} (σ : Fin m → Fin n)
    {P : (Fin m → ℝ) → Prop} (hP : IsSignDefinable P) :
    IsSignDefinable (fun v : Fin n → ℝ => P (v ∘ σ)) := by
  obtain ⟨G, hG⟩ := hP
  refine ⟨G.image (MvPolynomial.rename σ), fun v w hvw => hG (v ∘ σ) (w ∘ σ) ?_⟩
  intro g hg
  have h := hvw (MvPolynomial.rename σ g) (Finset.mem_image_of_mem _ hg)
  simpa [MvPolynomial.aeval_rename] using h

end

end MO434336

-- ============================================================
-- Section from MO434336/ActiveCollapse.lean
-- ============================================================

/-!
# Active-domain collapse for `(ℝ, +, *, -, 0, 1, S)` over finite subsets `S : Finset ℝ`

Every first-order formula in `OMA.S_mo_434336.language 1` (the ring language expanded with a
unary predicate `S`) is uniformly equivalent over all finite sets `S : Finset ℝ` to an
active-domain formula (`ADFormula`) whose quantifiers range solely over `S` and whose atomic
formulas are `IsSignDefinable` (semialgebraic) predicates.
-/

namespace MO434336

open FirstOrder Polynomial
noncomputable section

/-- The ring language expanded by a unary predicate symbol (`SetRelation 1`). -/
abbrev langU : FirstOrder.Language := OMA.S_mo_434336.language 1

/-- Real structure for `langU` interpreting the unary predicate as membership in `S : Finset ℝ`. -/
abbrev realStructU (S : Finset ℝ) : langU.Structure ℝ :=
  OMA.S_mo_434336.realStructure {x : Fin 1 → ℝ | x 0 ∈ S}

/-! ### Helper closure properties of `IsSignDefinable` -/

lemma isSignDefinable_const {m : ℕ} (P : Prop) :
    IsSignDefinable (fun _ : Fin m → ℝ => P) :=
  ⟨∅, fun _ _ _ => Iff.rfl⟩

lemma isSignDefinable_iff {m : ℕ} {P Q : (Fin m → ℝ) → Prop}
    (h : ∀ v, P v ↔ Q v) (hP : IsSignDefinable P) : IsSignDefinable Q := by
  obtain ⟨G, hG⟩ := hP
  exact ⟨G, fun v w hvw => (h v).symm.trans ((hG v w hvw).trans (h w))⟩

lemma isSignDefinable_finset_and {m : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → (Fin m → ℝ) → Prop) (hP : ∀ i ∈ s, IsSignDefinable (P i)) :
    IsSignDefinable (fun v => ∀ i ∈ s, P i v) := by
  induction s using Finset.cons_induction with
  | empty =>
    exact isSignDefinable_iff (fun _ => by simp) (isSignDefinable_const True)
  | cons a t ha ih =>
    have h1 := hP a (Finset.mem_cons_self a t)
    have h2 := ih (fun i hi => hP i (Finset.mem_cons_of_mem hi))
    exact isSignDefinable_iff (fun v => by simp [Finset.mem_cons, forall_eq_or_imp])
      (isSignDefinable_and h1 h2)

lemma isSignDefinable_finset_or {m : ℕ} {ι : Type*} (s : Finset ι)
    (P : ι → (Fin m → ℝ) → Prop) (hP : ∀ i ∈ s, IsSignDefinable (P i)) :
    IsSignDefinable (fun v => ∃ i ∈ s, P i v) := by
  induction s using Finset.cons_induction with
  | empty =>
    exact isSignDefinable_iff (fun _ => by simp) (isSignDefinable_const False)
  | cons a t ha ih =>
    have h1 := hP a (Finset.mem_cons_self a t)
    have h2 := ih (fun i hi => hP i (Finset.mem_cons_of_mem hi))
    exact isSignDefinable_iff (fun v => by simp [Finset.mem_cons, exists_eq_or_imp])
      (isSignDefinable_or h1 h2)

lemma isSignDefinable_forall_fin {m k : ℕ} (P : Fin k → (Fin m → ℝ) → Prop)
    (hP : ∀ i : Fin k, IsSignDefinable (P i)) :
    IsSignDefinable (fun v => ∀ i : Fin k, P i v) :=
  isSignDefinable_iff (fun _ => by simp)
    (isSignDefinable_finset_and Finset.univ P (fun i _ => hP i))

lemma isSignDefinable_exists_fin_idx {m k : ℕ} (P : Fin k → (Fin m → ℝ) → Prop)
    (hP : ∀ i : Fin k, IsSignDefinable (P i)) :
    IsSignDefinable (fun v => ∃ i : Fin k, P i v) :=
  isSignDefinable_iff (fun _ => by simp)
    (isSignDefinable_finset_or Finset.univ P (fun i _ => hP i))

/-- Cyclic permutation moving `Fin.last m` to `0` and shifting `0..m-1` up by 1. -/
def lastToHead (m : ℕ) : Fin (m + 1) → Fin (m + 1) :=
  Fin.lastCases 0 Fin.succ

lemma cons_comp_lastToHead {m : ℕ} (v : Fin m → ℝ) (x : ℝ) :
    Fin.cons x v ∘ lastToHead m = Fin.snoc v x := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [lastToHead]
  · intro j; simp [lastToHead]

lemma isSignDefinable_exists_last {m : ℕ} {P : (Fin (m + 1) → ℝ) → Prop}
    (hP : IsSignDefinable P) :
    IsSignDefinable (fun v : Fin m → ℝ => ∃ x : ℝ, P (Fin.snoc v x)) := by
  have h1 : IsSignDefinable (fun w : Fin (m + 1) → ℝ => P (w ∘ lastToHead m)) :=
    isSignDefinable_reindex (lastToHead m) hP
  have h2 := isSignDefinable_exists h1
  exact isSignDefinable_iff (fun v => exists_congr fun x => by rw [cons_comp_lastToHead]) h2

lemma isSignDefinable_forall_last {m : ℕ} {P : (Fin (m + 1) → ℝ) → Prop}
    (hP : IsSignDefinable P) :
    IsSignDefinable (fun v : Fin m → ℝ => ∀ x : ℝ, P (Fin.snoc v x)) := by
  have h1 := isSignDefinable_not (isSignDefinable_exists_last (isSignDefinable_not hP))
  exact isSignDefinable_iff (fun v => by simp) h1

lemma append_snoc_eq_snoc_append {m k : ℕ} (v : Fin m → ℝ) (r : Fin k → ℝ) (x : ℝ) :
    Fin.append v (Fin.snoc r x) = Fin.snoc (Fin.append v r) x := by
  funext i
  by_cases hi : i.val < m
  · have h1 : i = Fin.castAdd (k + 1) ⟨i.val, hi⟩ := Fin.ext rfl
    have h2 : i = Fin.castSucc (Fin.castAdd k ⟨i.val, hi⟩) := Fin.ext rfl
    conv_lhs => rw [h1, Fin.append_left]
    conv_rhs => rw [h2, Fin.snoc_castSucc, Fin.append_left]
  · by_cases hi2 : i.val < m + k
    · let j : Fin k := ⟨i.val - m, by omega⟩
      have h1 : i = Fin.natAdd m (Fin.castSucc j) := Fin.ext (by dsimp [j]; omega)
      have h2 : i = Fin.castSucc (Fin.natAdd m j) := Fin.ext (by dsimp [j]; omega)
      conv_lhs => rw [h1, Fin.append_right, Fin.snoc_castSucc]
      conv_rhs => rw [h2, Fin.snoc_castSucc, Fin.append_right]
    · have hi_eq : i.val = m + k := by omega
      have h1 : i = Fin.natAdd m (Fin.last k) := Fin.ext (by simp [Fin.natAdd, Fin.last, hi_eq])
      have h2 : i = Fin.last (m + k) := Fin.ext (by simp [Fin.last, hi_eq])
      have hL : Fin.append v (Fin.snoc r x) i = x := by rw [h1, Fin.append_right, Fin.snoc_last]
      have hR : (Fin.snoc (Fin.append v r) x : Fin (m + k + 1) → ℝ) i = x := by
        rw [h2]; exact Fin.snoc_last (α := fun _ => ℝ) x (Fin.append v r)
      exact hL.trans hR.symm

lemma append_zero_eq {m : ℕ} (v : Fin m → ℝ) (r : Fin 0 → ℝ) : Fin.append v r = v := by
  funext i
  have hi : i = Fin.castAdd 0 i := Fin.ext rfl
  conv_lhs => rw [hi, Fin.append_left]

lemma isSignDefinable_exists_append {m : ℕ} :
    ∀ (k : ℕ) {P : (Fin (m + k) → ℝ) → Prop},
      IsSignDefinable P →
      IsSignDefinable (fun v : Fin m → ℝ => ∃ r : Fin k → ℝ, P (Fin.append v r))
  | 0, P, hP => by
    refine isSignDefinable_iff (fun v => ?_) hP
    exact ⟨fun hv => ⟨Fin.elim0, by rwa [append_zero_eq]⟩, fun ⟨r, hr⟩ => by rwa [append_zero_eq] at hr⟩
  | k + 1, P, hP => by
    have h1 := isSignDefinable_exists_last hP
    have h2 := isSignDefinable_exists_append k h1
    refine isSignDefinable_iff (fun v => ?_) h2
    constructor
    · rintro ⟨r, x, hrx⟩
      exact ⟨Fin.snoc r x, by rwa [append_snoc_eq_snoc_append]⟩
    · rintro ⟨r, hr⟩
      refine ⟨Fin.init r, r (Fin.last k), ?_⟩
      rw [← append_snoc_eq_snoc_append, Fin.snoc_init_self]
      exact hr

lemma isSignDefinable_coord_eq {m : ℕ} (i j : Fin m) :
    IsSignDefinable (fun v : Fin m → ℝ => v i = v j) := by
  have h := isSignDefinable_eq_zero (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin m) ℤ)
  exact isSignDefinable_iff (fun v => by simp [sub_eq_zero]) h

lemma isSignDefinable_coord_lt {m : ℕ} (i j : Fin m) :
    IsSignDefinable (fun v : Fin m → ℝ => v i < v j) := by
  have h := isSignDefinable_lt_zero (MvPolynomial.X i - MvPolynomial.X j : MvPolynomial (Fin m) ℤ)
  exact isSignDefinable_iff (fun v => by simp) h

/-! ### Univariate view in the last variable and `IsIthRoot` -/

/-- View `p : MvPolynomial (Fin (n + 1)) ℤ` as a univariate polynomial in its last variable
`Fin.last n` over `MvPolynomial (Fin n) ℤ`. -/
def toUnivarLast (n : ℕ) (p : MvPolynomial (Fin (n + 1)) ℤ) : (MvPolynomial (Fin n) ℤ)[X] :=
  MvPolynomial.finSuccEquiv ℤ n (MvPolynomial.rename (lastToHead n) p)

lemma evalPoly_toUnivarLast {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℤ)
    (u : Fin n → ℝ) (y : ℝ) :
    (evalPoly u (toUnivarLast n p)).eval y = MvPolynomial.aeval (Fin.snoc u y) p := by
  have heval_cons : ∀ (f : MvPolynomial (Fin (n + 1)) ℤ),
      (evalPoly u (MvPolynomial.finSuccEquiv ℤ n f)).eval y = MvPolynomial.aeval (Fin.cons y u) f := by
    intro f
    induction f using MvPolynomial.induction_on with
    | C c => simp [evalPoly]
    | add a b iha ihb =>
      simp only [map_add, evalPoly, Polynomial.map_add, eval_add]
      exact congrArg₂ (· + ·) iha ihb
    | mul_X a i iha =>
      simp only [map_mul, evalPoly, Polynomial.map_mul, eval_mul]
      refine congrArg₂ (· * ·) iha ?_
      cases i using Fin.cases with
      | zero => simp [MvPolynomial.finSuccEquiv_X_zero]
      | succ j => simp [MvPolynomial.finSuccEquiv_X_succ]
  unfold toUnivarLast
  rw [heval_cons, MvPolynomial.aeval_rename, cons_comp_lastToHead]

/-- `IsIthRoot p i u y` asserts that the univariate specialization of `p` at parameters `u`
is nonzero and that `y` is its `i`-th distinct real root (0-indexed). -/
def IsIthRoot {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℤ) (i : ℕ)
    (u : Fin n → ℝ) (y : ℝ) : Prop :=
  (∃ z : ℝ, MvPolynomial.aeval (Fin.snoc u z) p ≠ 0) ∧
  MvPolynomial.aeval (Fin.snoc u y) p = 0 ∧
  ∃ r : Fin i → ℝ,
    (∀ j : Fin i, MvPolynomial.aeval (Fin.snoc u (r j)) p = 0) ∧
    (∀ j : Fin i, r j < y) ∧
    (∀ j₁ j₂ : Fin i, j₁ < j₂ → r j₁ < r j₂) ∧
    (∀ z : ℝ, z < y → MvPolynomial.aeval (Fin.snoc u z) p = 0 → ∃ j : Fin i, z = r j)

lemma isSignDefinable_isIthRoot {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℤ) (i : ℕ) :
    IsSignDefinable (fun w : Fin (n + 1) → ℝ => IsIthRoot p i (Fin.init w) (w (Fin.last n))) := by
  have h1 : IsSignDefinable (fun w : Fin (n + 1) → ℝ =>
      ∃ z : ℝ, MvPolynomial.aeval (Fin.snoc (Fin.init w) z) p ≠ 0) := by
    have hbase := isSignDefinable_exists_last (isSignDefinable_not (isSignDefinable_eq_zero p))
    exact isSignDefinable_iff (fun w => Iff.rfl) (isSignDefinable_reindex Fin.castSucc hbase)
  have h2 : IsSignDefinable (fun w : Fin (n + 1) → ℝ =>
      MvPolynomial.aeval (Fin.snoc (Fin.init w) (w (Fin.last n))) p = 0) :=
    isSignDefinable_iff (fun w => by rw [Fin.snoc_init_self]) (isSignDefinable_eq_zero p)
  have h3 : IsSignDefinable (fun w : Fin (n + 1) → ℝ =>
      ∃ r : Fin i → ℝ,
        (∀ j : Fin i, MvPolynomial.aeval (Fin.snoc (Fin.init w) (r j)) p = 0) ∧
        (∀ j : Fin i, r j < w (Fin.last n)) ∧
        (∀ j₁ j₂ : Fin i, j₁ < j₂ → r j₁ < r j₂) ∧
        (∀ z : ℝ, z < w (Fin.last n) → MvPolynomial.aeval (Fin.snoc (Fin.init w) z) p = 0 →
          ∃ j : Fin i, z = r j)) := by
    let Pbody : (Fin ((n + 1) + i) → ℝ) → Prop := fun wr =>
      (∀ j : Fin i, MvPolynomial.aeval
        (Fin.snoc (fun k : Fin n => wr (Fin.castAdd i (Fin.castSucc k))) (wr (Fin.natAdd (n + 1) j))) p = 0) ∧
      (∀ j : Fin i, wr (Fin.natAdd (n + 1) j) < wr (Fin.castAdd i (Fin.last n))) ∧
      (∀ j₁ j₂ : Fin i, j₁ < j₂ → wr (Fin.natAdd (n + 1) j₁) < wr (Fin.natAdd (n + 1) j₂)) ∧
      (∀ z : ℝ, z < wr (Fin.castAdd i (Fin.last n)) →
        MvPolynomial.aeval (Fin.snoc (fun k : Fin n => wr (Fin.castAdd i (Fin.castSucc k))) z) p = 0 →
        ∃ j : Fin i, z = wr (Fin.natAdd (n + 1) j))
    have hbody : IsSignDefinable Pbody := by
      have ha : IsSignDefinable (fun wr : Fin ((n + 1) + i) → ℝ =>
          ∀ j : Fin i, MvPolynomial.aeval
            (Fin.snoc (fun k : Fin n => wr (Fin.castAdd i (Fin.castSucc k))) (wr (Fin.natAdd (n + 1) j))) p = 0) := by
        refine isSignDefinable_forall_fin _ fun j => ?_
        let σ : Fin (n + 1) → Fin ((n + 1) + i) :=
          Fin.lastCases (Fin.natAdd (n + 1) j) (fun k => Fin.castAdd i (Fin.castSucc k))
        refine isSignDefinable_iff (fun wr => ?_) (isSignDefinable_reindex σ (isSignDefinable_eq_zero p))
        have hvec : wr ∘ σ = Fin.snoc (fun k : Fin n => wr (Fin.castAdd i (Fin.castSucc k)))
            (wr (Fin.natAdd (n + 1) j)) := by
          funext t
          refine Fin.lastCases ?_ ?_ t
          · simp [σ]
          · intro k; simp [σ]
        rw [hvec]
      have hb : IsSignDefinable (fun wr : Fin ((n + 1) + i) → ℝ =>
          ∀ j : Fin i, wr (Fin.natAdd (n + 1) j) < wr (Fin.castAdd i (Fin.last n))) :=
        isSignDefinable_forall_fin _ fun j =>
          isSignDefinable_coord_lt (Fin.natAdd (n + 1) j) (Fin.castAdd i (Fin.last n))
      have hc : IsSignDefinable (fun wr : Fin ((n + 1) + i) → ℝ =>
          ∀ j₁ j₂ : Fin i, j₁ < j₂ → wr (Fin.natAdd (n + 1) j₁) < wr (Fin.natAdd (n + 1) j₂)) :=
        isSignDefinable_forall_fin _ fun j₁ => isSignDefinable_forall_fin _ fun j₂ =>
          isSignDefinable_imp (isSignDefinable_const (j₁ < j₂))
            (isSignDefinable_coord_lt (Fin.natAdd (n + 1) j₁) (Fin.natAdd (n + 1) j₂))
      have hd : IsSignDefinable (fun wr : Fin ((n + 1) + i) → ℝ =>
          ∀ z : ℝ, z < wr (Fin.castAdd i (Fin.last n)) →
            MvPolynomial.aeval (Fin.snoc (fun k : Fin n => wr (Fin.castAdd i (Fin.castSucc k))) z) p = 0 →
            ∃ j : Fin i, z = wr (Fin.natAdd (n + 1) j)) := by
        have hd1 : IsSignDefinable (fun wrz : Fin (((n + 1) + i) + 1) → ℝ =>
            wrz (Fin.last ((n + 1) + i)) < wrz (Fin.castSucc (Fin.castAdd i (Fin.last n)))) :=
          isSignDefinable_coord_lt (Fin.last _) (Fin.castSucc (Fin.castAdd i (Fin.last n)))
        have hd2 : IsSignDefinable (fun wrz : Fin (((n + 1) + i) + 1) → ℝ =>
            MvPolynomial.aeval (Fin.snoc (fun k : Fin n => wrz (Fin.castSucc (Fin.castAdd i (Fin.castSucc k))))
              (wrz (Fin.last ((n + 1) + i)))) p = 0) := by
          let σ : Fin (n + 1) → Fin (((n + 1) + i) + 1) :=
            Fin.lastCases (Fin.last _) (fun k => Fin.castSucc (Fin.castAdd i (Fin.castSucc k)))
          refine isSignDefinable_iff (fun wrz => ?_) (isSignDefinable_reindex σ (isSignDefinable_eq_zero p))
          have hvec : wrz ∘ σ = Fin.snoc (fun k : Fin n => wrz (Fin.castSucc (Fin.castAdd i (Fin.castSucc k))))
              (wrz (Fin.last _)) := by
            funext t
            refine Fin.lastCases ?_ ?_ t
            · simp [σ]
            · intro k; simp [σ]
          rw [hvec]
        have hd3 : IsSignDefinable (fun wrz : Fin (((n + 1) + i) + 1) → ℝ =>
            ∃ j : Fin i, wrz (Fin.last ((n + 1) + i)) = wrz (Fin.castSucc (Fin.natAdd (n + 1) j))) :=
          isSignDefinable_exists_fin_idx _ fun j =>
            isSignDefinable_coord_eq (Fin.last _) (Fin.castSucc (Fin.natAdd (n + 1) j))
        refine isSignDefinable_iff (fun wr => forall_congr' fun z => by
            simp only [Fin.snoc_castSucc, Fin.snoc_last])
          (isSignDefinable_forall_last (isSignDefinable_imp hd1 (isSignDefinable_imp hd2 hd3)))
      exact isSignDefinable_and ha (isSignDefinable_and hb (isSignDefinable_and hc hd))
    refine isSignDefinable_iff (fun w => exists_congr fun r => ?_) (isSignDefinable_exists_append i hbody)
    have hinit : (fun k : Fin n => w (Fin.castSucc k)) = Fin.init w := rfl
    simp only [Pbody, Fin.append_left, Fin.append_right, hinit]
  exact isSignDefinable_and h1 (isSignDefinable_and h2 h3)

lemma isIthRoot_unique {n : ℕ} {p : MvPolynomial (Fin (n + 1)) ℤ} {i : ℕ}
    {u : Fin n → ℝ} {y₁ y₂ : ℝ}
    (h1 : IsIthRoot p i u y₁) (h2 : IsIthRoot p i u y₂) : y₁ = y₂ := by
  have hnotlt : ∀ {a b : ℝ}, IsIthRoot p i u a → IsIthRoot p i u b → ¬ a < b := by
    intro a b ha hb hab
    obtain ⟨_, ha0, ra, hra0, hralt, hramono, _⟩ := ha
    obtain ⟨_, _, rb, _, _, _, hbcov⟩ := hb
    let g : Fin (i + 1) → ℝ := Fin.snoc ra a
    have hg_inj : Function.Injective g := by
      intro x1 x2 hx
      by_contra hne
      have hlt_ord : ∀ c d : Fin (i + 1), c < d → g c < g d := by
        intro c d
        refine Fin.lastCases ?_ (fun d' => ?_) d
        · refine Fin.lastCases (fun hc => absurd hc (lt_irrefl _)) (fun c' _ => ?_) c
          simpa [g] using hralt c'
        · refine Fin.lastCases (fun hc => absurd hc (not_lt_of_ge (Fin.le_last _)))
            (fun c' hc => ?_) c
          have hc' : c' < d' := by simpa using hc
          simpa [g] using hramono c' d' hc'
      rcases lt_trichotomy x1 x2 with hlt | heq | hgt
      · exact ne_of_lt (hlt_ord x1 x2 hlt) hx
      · exact hne heq
      · exact ne_of_gt (hlt_ord x2 x1 hgt) hx
    have hg_mem : ∀ c : Fin (i + 1), ∃ j : Fin i, g c = rb j := by
      intro c
      refine Fin.lastCases ?_ (fun c' => ?_) c
      · simpa [g] using hbcov a hab ha0
      · simpa [g] using hbcov (ra c') (lt_trans (hralt c') hab) (hra0 c')
    let f : Fin (i + 1) → Fin i := fun c => Classical.choose (hg_mem c)
    have hf_inj : Function.Injective f := by
      intro c1 c2 heq
      apply hg_inj
      rw [Classical.choose_spec (hg_mem c1), Classical.choose_spec (hg_mem c2)]
      exact congrArg rb heq
    have hcard := Fintype.card_le_of_injective f hf_inj
    simp only [Fintype.card_fin] at hcard
    omega
  rcases lt_trichotomy y₁ y₂ with hlt | heq | hgt
  · exact absurd hlt (hnotlt h1 h2)
  · exact heq
  · exact absurd hgt (hnotlt h2 h1)

lemma exists_isIthRoot_of_root {n : ℕ} (p : MvPolynomial (Fin (n + 1)) ℤ)
    (u : Fin n → ℝ) (y : ℝ)
    (hne : evalPoly u (toUnivarLast n p) ≠ 0)
    (hy : (evalPoly u (toUnivarLast n p)).eval y = 0) :
    ∃ i < (toUnivarLast n p).natDegree + 1, IsIthRoot p i u y := by
  let q : ℝ[X] := evalPoly u (toUnivarLast n p)
  let Slt : Finset ℝ := q.roots.toFinset.filter (· < y)
  let L : List ℝ := Slt.sort (· ≤ ·)
  have hL_len : L.length < (toUnivarLast n p).natDegree + 1 := by
    have h1 : L.length = Slt.card := Finset.length_sort (· ≤ ·)
    have h2 : Slt.card ≤ q.roots.toFinset.card := Finset.card_le_card (Finset.filter_subset _ _)
    have h3 : q.roots.toFinset.card ≤ q.roots.card := Multiset.toFinset_card_le _
    have h4 : q.roots.card ≤ q.natDegree := Polynomial.card_roots' q
    have h5 : q.natDegree ≤ (toUnivarLast n p).natDegree := Polynomial.natDegree_map_le
    omega
  have hL_pw : L.Pairwise (· < ·) := by
    have hle : L.Pairwise (· ≤ ·) := Finset.pairwise_sort Slt (· ≤ ·)
    have hnd : L.Nodup := Finset.sort_nodup Slt (· ≤ ·)
    rw [List.pairwise_iff_get] at hle ⊢
    intro a b hab
    exact lt_of_le_of_ne (hle a b hab) (fun heq => (ne_of_lt hab) ((List.Nodup.get_inj_iff hnd).mp heq))
  have hne_z : ∃ z : ℝ, MvPolynomial.aeval (Fin.snoc u z) p ≠ 0 := by
    by_contra hall; push Not at hall
    apply hne
    apply Polynomial.funext
    intro z
    rw [evalPoly_toUnivarLast, eval_zero]
    exact hall z
  refine ⟨L.length, hL_len, hne_z, by rwa [← evalPoly_toUnivarLast], fun j => L.get j, ?_, ?_, ?_, ?_⟩
  · intro j
    have hmem : L.get j ∈ Slt := (Finset.mem_sort (· ≤ ·)).mp (List.get_mem L j)
    have hrt : L.get j ∈ q.roots := Multiset.mem_toFinset.mp (Finset.mem_filter.mp hmem).1
    rw [← evalPoly_toUnivarLast]
    exact (Polynomial.mem_roots hne).mp hrt
  · intro j
    have hmem : L.get j ∈ Slt := (Finset.mem_sort (· ≤ ·)).mp (List.get_mem L j)
    exact (Finset.mem_filter.mp hmem).2
  · intro j₁ j₂ hj
    exact List.pairwise_iff_get.mp hL_pw j₁ j₂ hj
  · intro z hz hzp
    have hqz : q.eval z = 0 := by rwa [evalPoly_toUnivarLast]
    have hmemS : z ∈ Slt := Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr hqz), hz⟩
    have hmemL : z ∈ L := (Finset.mem_sort (· ≤ ·)).mpr hmemS
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hmemL
    exact ⟨j, hj.symm⟩

/-! ### Active-domain formulas (`ADFormula`) -/

/-- Active-domain formulas over `(ℝ, S)`: quantifiers range only over `S : Finset ℝ` and
atomic predicates are `IsSignDefinable`. -/
inductive ADFormula : ℕ → Type
  | atom {k : ℕ} (P : (Fin k → ℝ) → Prop) (hP : IsSignDefinable P) : ADFormula k
  | imp {k : ℕ} (φ ψ : ADFormula k) : ADFormula k
  | exS {k : ℕ} (φ : ADFormula (k + 1)) : ADFormula k

/-- Semantics of an active-domain formula relative to `S : Finset ℝ`. -/
def ADFormula.eval {k : ℕ} (S : Finset ℝ) : ADFormula k → (Fin k → ℝ) → Prop
  | .atom P _ => fun v => P v
  | .imp φ ψ => fun v => φ.eval S v → ψ.eval S v
  | .exS φ => fun v => ∃ s ∈ S, φ.eval S (Fin.cons s v)

def ADFormula.falsum {k : ℕ} : ADFormula k :=
  .atom (fun _ => False) (isSignDefinable_const False)

def ADFormula.verum {k : ℕ} : ADFormula k :=
  .atom (fun _ => True) (isSignDefinable_const True)

def ADFormula.not {k : ℕ} (φ : ADFormula k) : ADFormula k :=
  .imp φ ADFormula.falsum

def ADFormula.or {k : ℕ} (φ ψ : ADFormula k) : ADFormula k :=
  .imp (ADFormula.not φ) ψ

def ADFormula.and {k : ℕ} (φ ψ : ADFormula k) : ADFormula k :=
  ADFormula.not (.imp φ (ADFormula.not ψ))

lemma ADFormula.eval_falsum {k : ℕ} (S : Finset ℝ) (v : Fin k → ℝ) :
    ADFormula.falsum.eval S v ↔ False := Iff.rfl

lemma ADFormula.eval_verum {k : ℕ} (S : Finset ℝ) (v : Fin k → ℝ) :
    ADFormula.verum.eval S v ↔ True := Iff.rfl

lemma ADFormula.eval_not {k : ℕ} (S : Finset ℝ) (φ : ADFormula k) (v : Fin k → ℝ) :
    (ADFormula.not φ).eval S v ↔ ¬ φ.eval S v := Iff.rfl

lemma ADFormula.eval_or {k : ℕ} (S : Finset ℝ) (φ ψ : ADFormula k) (v : Fin k → ℝ) :
    (ADFormula.or φ ψ).eval S v ↔ φ.eval S v ∨ ψ.eval S v := by
  simp only [ADFormula.or, ADFormula.eval, ADFormula.eval_not]
  tauto

lemma ADFormula.eval_and {k : ℕ} (S : Finset ℝ) (φ ψ : ADFormula k) (v : Fin k → ℝ) :
    (ADFormula.and φ ψ).eval S v ↔ φ.eval S v ∧ ψ.eval S v := by
  simp only [ADFormula.and, ADFormula.eval, ADFormula.eval_not]
  tauto

/-- Finite disjunction of a list of `ADFormula k`. -/
def ADFormula.listOr {k : ℕ} : List (ADFormula k) → ADFormula k
  | [] => ADFormula.falsum
  | φ :: t => ADFormula.or φ (ADFormula.listOr t)

lemma ADFormula.eval_listOr {k : ℕ} (S : Finset ℝ) (L : List (ADFormula k)) (v : Fin k → ℝ) :
    (ADFormula.listOr L).eval S v ↔ ∃ φ ∈ L, φ.eval S v := by
  induction L with
  | nil => simp [ADFormula.listOr, ADFormula.eval_falsum]
  | cons φ t ih => simp [ADFormula.listOr, ADFormula.eval_or, ih]

/-- Reindex free variables of an `ADFormula`. -/
def ADFormula.reindex {k l : ℕ} (σ : Fin k → Fin l) : ADFormula k → ADFormula l
  | .atom P hP => .atom (fun v => P (v ∘ σ)) (isSignDefinable_reindex σ hP)
  | .imp φ ψ => .imp (φ.reindex σ) (ψ.reindex σ)
  | .exS φ => .exS (φ.reindex (Fin.cases 0 (fun i => Fin.succ (σ i))))

lemma ADFormula.eval_reindex {k l : ℕ} (S : Finset ℝ) (σ : Fin k → Fin l)
    (φ : ADFormula k) : ∀ v : Fin l → ℝ, (φ.reindex σ).eval S v ↔ φ.eval S (v ∘ σ) := by
  induction φ generalizing l with
  | atom P hP => intro v; rfl
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro v; exact imp_congr (ih₁ σ v) (ih₂ σ v)
  | exS φ₁ ih₁ =>
    intro v
    refine exists_congr fun s => and_congr_right fun _ => ?_
    rw [ih₁]
    have hcomp : Fin.cons s v ∘ Fin.cases 0 (fun i => Fin.succ (σ i)) = Fin.cons s (v ∘ σ) := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    rw [hcomp]

/-- Wrap `d` active existential quantifiers over `S` binding the last `d` coordinates of `Fin (m + d)`. -/
def ADFormula.exSMany : ∀ {m : ℕ} (d : ℕ), ADFormula (m + d) → ADFormula m
  | _, 0, ψ => ψ
  | m, d + 1, ψ => ADFormula.exSMany d (ADFormula.exS (ψ.reindex (lastToHead (m + d))))

lemma ADFormula.eval_exSMany {m : ℕ} (S : Finset ℝ) :
    ∀ (d : ℕ) (ψ : ADFormula (m + d)) (v : Fin m → ℝ),
      (ADFormula.exSMany d ψ).eval S v ↔ ∃ s : Fin d → ℝ, (∀ j, s j ∈ S) ∧ ψ.eval S (Fin.append v s)
  | 0, ψ, v => by
    simp only [ADFormula.exSMany]
    constructor
    · intro hv; exact ⟨Fin.elim0, fun j => Fin.elim0 j, by rwa [append_zero_eq]⟩
    · rintro ⟨s, _, hs⟩; rwa [append_zero_eq] at hs
  | d + 1, ψ, v => by
    simp only [ADFormula.exSMany]
    rw [ADFormula.eval_exSMany S d]
    constructor
    · rintro ⟨s, hs, x, hx, hψ⟩
      rw [ADFormula.eval_reindex, cons_comp_lastToHead] at hψ
      refine ⟨Fin.snoc s x, ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simpa using hx
        · simpa using hs j'
      · rwa [append_snoc_eq_snoc_append]
    · rintro ⟨s, hs, hψ⟩
      refine ⟨Fin.init s, fun j => hs (Fin.castSucc j), s (Fin.last d), hs (Fin.last d), ?_⟩
      rw [ADFormula.eval_reindex, cons_comp_lastToHead, ← append_snoc_eq_snoc_append, Fin.snoc_init_self]
      exact hψ

/-- Specialization of an `ADFormula` when `S = ∅`. -/
def ADFormula.evalEmpty {k : ℕ} : ADFormula k → (Fin k → ℝ) → Prop
  | .atom P _ => P
  | .imp φ ψ => fun v => φ.evalEmpty v → ψ.evalEmpty v
  | .exS _ => fun _ => False

lemma ADFormula.isSignDefinable_evalEmpty {k : ℕ} (φ : ADFormula k) :
    IsSignDefinable φ.evalEmpty := by
  induction φ with
  | atom P hP => exact hP
  | imp φ₁ φ₂ ih₁ ih₂ => exact isSignDefinable_imp ih₁ ih₂
  | exS _ _ => exact isSignDefinable_const False

lemma ADFormula.eval_empty_iff {k : ℕ} (φ : ADFormula k) (v : Fin k → ℝ) :
    φ.eval ∅ v ↔ φ.evalEmpty v := by
  induction φ with
  | atom P _ => rfl
  | imp φ₁ φ₂ ih₁ ih₂ => exact imp_congr (ih₁ v) (ih₂ v)
  | exS _ _ => simp [ADFormula.eval, ADFormula.evalEmpty]

/-! ### Substituting a uniquely `IsSignDefinable`-defined real witness into an `ADFormula` -/

/-- Substitute a uniquely defined real variable `y` (specified by `Θ u y`) into the last
variable `Fin.last m` of `φ : ADFormula (m + 1)`. -/
def ADFormula.substUnique {m l : ℕ} (Θ : (Fin l → ℝ) → ℝ → Prop)
    (hΘ : IsSignDefinable (fun w : Fin (l + 1) → ℝ => Θ (Fin.init w) (w (Fin.last l))))
    (σ : Fin m → Fin l) : ADFormula (m + 1) → ADFormula l
  | .atom P hP =>
    .atom (fun u => ∃ y : ℝ, Θ u y ∧ P (Fin.snoc (u ∘ σ) y)) (by
      have hP' : IsSignDefinable (fun w : Fin (l + 1) → ℝ => P (Fin.snoc (Fin.init w ∘ σ) (w (Fin.last l)))) := by
        let τ : Fin (m + 1) → Fin (l + 1) :=
          Fin.lastCases (Fin.last l) (fun i => Fin.castSucc (σ i))
        refine isSignDefinable_iff (fun w => ?_) (isSignDefinable_reindex τ hP)
        have hvec : w ∘ τ = Fin.snoc (Fin.init w ∘ σ) (w (Fin.last l)) := by
          funext t
          refine Fin.lastCases ?_ ?_ t
          · simp [τ]
          · intro i; simp [τ, Fin.init]
        rw [hvec]
      exact isSignDefinable_iff (fun u => exists_congr fun y => by simp [Fin.init_snoc, Fin.snoc_last])
        (isSignDefinable_exists_last (isSignDefinable_and hΘ hP')))
  | .imp φ ψ => .imp (φ.substUnique Θ hΘ σ) (ψ.substUnique Θ hΘ σ)
  | .exS φ =>
    let Θ' : (Fin (l + 1) → ℝ) → ℝ → Prop := fun u' y => Θ (Fin.tail u') y
    have hΘ' : IsSignDefinable (fun w : Fin ((l + 1) + 1) → ℝ =>
        Θ' (Fin.init w) (w (Fin.last (l + 1)))) := by
      let τ : Fin (l + 1) → Fin ((l + 1) + 1) :=
        Fin.lastCases (Fin.last (l + 1)) (fun i => Fin.castSucc (Fin.succ i))
      refine isSignDefinable_iff (fun w => ?_) (isSignDefinable_reindex τ hΘ)
      have h1 : Fin.init (w ∘ τ) = Fin.tail (Fin.init w) := by
        funext i; simp [τ, Fin.init, Fin.tail]
      have h2 : (w ∘ τ) (Fin.last l) = w (Fin.last (l + 1)) := by simp [τ]
      rw [h1, h2]
    .exS (φ.substUnique Θ' hΘ' (Fin.cases 0 (fun i => Fin.succ (σ i))))

lemma ADFormula.eval_substUnique (S : Finset ℝ) :
    ∀ {m : ℕ} (φ : ADFormula (m + 1)) {l : ℕ} (Θ : (Fin l → ℝ) → ℝ → Prop)
      (hΘ : IsSignDefinable (fun w : Fin (l + 1) → ℝ => Θ (Fin.init w) (w (Fin.last l))))
      (_ : ∀ u y₁ y₂, Θ u y₁ → Θ u y₂ → y₁ = y₂)
      (σ : Fin m → Fin l) (u : Fin l → ℝ) (y : ℝ),
      Θ u y → ((φ.substUnique Θ hΘ σ).eval S u ↔ φ.eval S (Fin.snoc (u ∘ σ) y))
  | _, .atom P hP, _, Θ, _, huniq, σ, u, y, hΘy => by
    simp only [ADFormula.substUnique, ADFormula.eval]
    constructor
    · rintro ⟨y', hΘy', hPy'⟩
      rwa [huniq u y' y hΘy' hΘy] at hPy'
    · intro hPy
      exact ⟨y, hΘy, hPy⟩
  | _, .imp φ₁ φ₂, _, Θ, hΘ, huniq, σ, u, y, hΘy => by
    simp only [ADFormula.substUnique, ADFormula.eval]
    exact imp_congr (ADFormula.eval_substUnique S φ₁ Θ hΘ huniq σ u y hΘy)
      (ADFormula.eval_substUnique S φ₂ Θ hΘ huniq σ u y hΘy)
  | _, .exS φ₁, _, Θ, hΘ, huniq, σ, u, y, hΘy => by
    simp only [ADFormula.substUnique, ADFormula.eval]
    refine exists_congr fun s => and_congr_right fun _ => ?_
    let Θ' : (Fin (_ + 1) → ℝ) → ℝ → Prop := fun u' y => Θ (Fin.tail u') y
    have huniq' : ∀ u' y₁ y₂, Θ' u' y₁ → Θ' u' y₂ → y₁ = y₂ :=
      fun u' y₁ y₂ h1 h2 => huniq (Fin.tail u') y₁ y₂ h1 h2
    have hΘy' : Θ' (Fin.cons s u) y := by simpa [Θ'] using hΘy
    rw [ADFormula.eval_substUnique S φ₁ Θ' _ huniq'
      (Fin.cases 0 (fun i => Fin.succ (σ i))) (Fin.cons s u) y hΘy']
    have hvec : Fin.snoc (α := fun _ => ℝ) (Fin.cons s u ∘ Fin.cases 0 (fun i => Fin.succ (σ i))) y =
        Fin.cons s (Fin.snoc (u ∘ σ) y) := by
      funext t
      refine Fin.cases ?_ ?_ t
      · simp
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simp
        · intro k
          rw [Fin.cons_succ, Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
          rfl
    rw [hvec]

/-! ### Sign-control lemma for `ADFormula` in the last variable -/

/-- Every `ADFormula (m + 1)` is controlled in its last variable by a finite family of
integer polynomials parametrized by `v : Fin m → ℝ` and `d` elements of `S`. -/
lemma ADFormula.sign_controlled :
    ∀ {m : ℕ} (φ : ADFormula (m + 1)),
      ∃ (d : ℕ) (F : Finset (MvPolynomial (Fin (m + d + 1)) ℤ)),
        ∀ (S : Finset ℝ), S.Nonempty → ∀ (v : Fin m → ℝ) (x y : ℝ),
          (∀ p ∈ F, ∀ s : Fin d → ℝ, (∀ j, s j ∈ S) →
            rsign (MvPolynomial.aeval (Fin.snoc (Fin.append v s) x) p) =
            rsign (MvPolynomial.aeval (Fin.snoc (Fin.append v s) y) p)) →
          (φ.eval S (Fin.snoc v x) ↔ φ.eval S (Fin.snoc v y))
  | m, .atom P hP => by
    obtain ⟨G, hG⟩ := hP
    refine ⟨0, G, fun S _ v x y hsigns => ?_⟩
    apply hG
    intro g hg
    have h := hsigns g hg Fin.elim0 (fun j => Fin.elim0 j)
    rw [append_zero_eq] at h
    exact h
  | m, .imp φ₁ φ₂ => by
    obtain ⟨d₁, F₁, hF₁⟩ := φ₁.sign_controlled
    obtain ⟨d₂, F₂, hF₂⟩ := φ₂.sign_controlled
    let emb₁ : Fin (m + d₁ + 1) → Fin (m + (d₁ + d₂) + 1) :=
      Fin.lastCases (Fin.last (m + (d₁ + d₂))) (fun i =>
        Fin.castSucc (if h : i.val < m then ⟨i.val, by omega⟩ else ⟨i.val, by omega⟩))
    let emb₂ : Fin (m + d₂ + 1) → Fin (m + (d₁ + d₂) + 1) :=
      Fin.lastCases (Fin.last (m + (d₁ + d₂))) (fun i =>
        Fin.castSucc (if h : i.val < m then ⟨i.val, by omega⟩ else ⟨i.val + d₁, by omega⟩))
    refine ⟨d₁ + d₂, F₁.image (MvPolynomial.rename emb₁) ∪ F₂.image (MvPolynomial.rename emb₂), ?_⟩
    intro S hSne v x y hsigns
    obtain ⟨s₀, hs₀⟩ := hSne
    refine imp_congr (hF₁ S ⟨s₀, hs₀⟩ v x y ?_) (hF₂ S ⟨s₀, hs₀⟩ v x y ?_)
    · intro p hp s₁ hs₁
      let s : Fin (d₁ + d₂) → ℝ := Fin.append s₁ (fun _ => s₀)
      have hs : ∀ j, s j ∈ S := by
        intro j
        by_cases hj : j.val < d₁
        · have hjeq : j = Fin.castAdd d₂ ⟨j.val, hj⟩ := Fin.ext rfl
          rw [hjeq]; dsimp only [s]; rw [Fin.append_left]; exact hs₁ _
        · have hjeq : j = Fin.natAdd d₁ ⟨j.val - d₁, by omega⟩ := Fin.ext (by simp [Fin.natAdd]; omega)
          rw [hjeq]; dsimp only [s]; rw [Fin.append_right]; exact hs₀
      have h := hsigns (MvPolynomial.rename emb₁ p)
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)) s hs
      rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename] at h
      have hvec : ∀ z : ℝ, Fin.snoc (Fin.append v s) z ∘ emb₁ = Fin.snoc (Fin.append v s₁) z := by
        intro z; funext t
        refine Fin.lastCases ?_ (fun i => ?_) t
        · simp [emb₁]
        · simp only [Function.comp_apply, emb₁, Fin.lastCases_castSucc, Fin.snoc_castSucc]
          by_cases hi : i.val < m
          · simp only [hi, ↓reduceDIte]
            have h1 : (⟨i.val, by omega⟩ : Fin (m + (d₁ + d₂))) = Fin.castAdd (d₁ + d₂) ⟨i.val, hi⟩ := Fin.ext rfl
            have h2 : i = Fin.castAdd d₁ ⟨i.val, hi⟩ := Fin.ext rfl
            conv_lhs => rw [h1, Fin.append_left]
            conv_rhs => rw [h2, Fin.append_left]
          · simp only [hi, ↓reduceDIte]
            let j : Fin d₁ := ⟨i.val - m, by omega⟩
            have h1 : (⟨i.val, by omega⟩ : Fin (m + (d₁ + d₂))) = Fin.natAdd m (Fin.castAdd d₂ j) :=
              Fin.ext (by simp [Fin.natAdd, j]; omega)
            have h2 : i = Fin.natAdd m j := Fin.ext (by simp [Fin.natAdd, j]; omega)
            conv_lhs => rw [h1, Fin.append_right]; dsimp only [s]; rw [Fin.append_left]
            conv_rhs => rw [h2, Fin.append_right]
      rwa [hvec x, hvec y] at h
    · intro p hp s₂ hs₂
      let s : Fin (d₁ + d₂) → ℝ := Fin.append (fun _ => s₀) s₂
      have hs : ∀ j, s j ∈ S := by
        intro j
        by_cases hj : j.val < d₁
        · have hjeq : j = Fin.castAdd d₂ ⟨j.val, hj⟩ := Fin.ext rfl
          rw [hjeq]; dsimp only [s]; rw [Fin.append_left]; exact hs₀
        · have hjeq : j = Fin.natAdd d₁ ⟨j.val - d₁, by omega⟩ := Fin.ext (by simp [Fin.natAdd]; omega)
          rw [hjeq]; dsimp only [s]; rw [Fin.append_right]; exact hs₂ _
      have h := hsigns (MvPolynomial.rename emb₂ p)
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)) s hs
      rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename] at h
      have hvec : ∀ z : ℝ, Fin.snoc (Fin.append v s) z ∘ emb₂ = Fin.snoc (Fin.append v s₂) z := by
        intro z; funext t
        refine Fin.lastCases ?_ (fun i => ?_) t
        · simp [emb₂]
        · simp only [Function.comp_apply, emb₂, Fin.lastCases_castSucc, Fin.snoc_castSucc]
          by_cases hi : i.val < m
          · simp only [hi, ↓reduceDIte]
            have h1 : (⟨i.val, by omega⟩ : Fin (m + (d₁ + d₂))) = Fin.castAdd (d₁ + d₂) ⟨i.val, hi⟩ := Fin.ext rfl
            have h2 : i = Fin.castAdd d₂ ⟨i.val, hi⟩ := Fin.ext rfl
            conv_lhs => rw [h1, Fin.append_left]
            conv_rhs => rw [h2, Fin.append_left]
          · simp only [hi, ↓reduceDIte]
            let j : Fin d₂ := ⟨i.val - m, by omega⟩
            have h1 : (⟨i.val + d₁, by omega⟩ : Fin (m + (d₁ + d₂))) = Fin.natAdd m (Fin.natAdd d₁ j) :=
              Fin.ext (by simp [Fin.natAdd, j]; omega)
            have h2 : i = Fin.natAdd m j := Fin.ext (by simp [Fin.natAdd, j]; omega)
            conv_lhs => rw [h1, Fin.append_right]; dsimp only [s]; rw [Fin.append_right]
            conv_rhs => rw [h2, Fin.append_right]
      rwa [hvec x, hvec y] at h
  | m, .exS φ₁ => by
    obtain ⟨d, F, hF⟩ := φ₁.sign_controlled
    let exMap : Fin ((m + 1) + d + 1) → Fin (m + (d + 1) + 1) :=
      Fin.lastCases (Fin.last (m + (d + 1))) (fun i =>
        Fin.castSucc (
          if h0 : i.val = 0 then ⟨m, by omega⟩
          else if hm : i.val < m + 1 then ⟨i.val - 1, by omega⟩
          else ⟨i.val, by omega⟩))
    refine ⟨d + 1, F.image (MvPolynomial.rename exMap), ?_⟩
    intro S hSne v x y hsigns
    simp only [ADFormula.eval]
    refine exists_congr fun s₀ => and_congr_right fun hs₀ => ?_
    have hcons_snoc : ∀ z : ℝ,
        Fin.cons s₀ (Fin.snoc v z) = Fin.snoc (α := fun _ => ℝ) (Fin.cons s₀ v) z := by
      intro z; funext t
      refine Fin.cases ?_ (fun j => ?_) t
      · simp
      · refine Fin.lastCases ?_ ?_ j
        · simp
        · intro r
          rw [Fin.cons_succ, Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc, Fin.cons_succ]
    rw [hcons_snoc x, hcons_snoc y]
    apply hF S hSne (Fin.cons s₀ v) x y
    intro p hp s hs
    let s' : Fin (d + 1) → ℝ := Fin.cons s₀ s
    have hs' : ∀ j, s' j ∈ S := fun j => Fin.cases hs₀ hs j
    have h := hsigns (MvPolynomial.rename exMap p) (Finset.mem_image_of_mem _ hp) s' hs'
    rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename] at h
    have hvec : ∀ z : ℝ, Fin.snoc (Fin.append v s') z ∘ exMap =
        Fin.snoc (Fin.append (Fin.cons s₀ v) s) z := by
      intro z; funext t
      refine Fin.lastCases ?_ (fun i => ?_) t
      · simp [exMap]
      · simp only [Function.comp_apply, exMap, Fin.lastCases_castSucc, Fin.snoc_castSucc]
        by_cases h0 : i.val = 0
        · simp only [h0, ↓reduceDIte]
          have h1 : (⟨m, by omega⟩ : Fin (m + (d + 1))) = Fin.natAdd m 0 := Fin.ext (by simp)
          have h2 : i = Fin.castAdd d 0 := Fin.ext (by simp [h0])
          rw [h1, Fin.append_right, h2, Fin.append_left]
          simp [s']
        · by_cases hm : i.val < m + 1
          · simp only [h0, hm, ↓reduceDIte]
            let j : Fin m := ⟨i.val - 1, by omega⟩
            have h1 : (⟨i.val - 1, by omega⟩ : Fin (m + (d + 1))) = Fin.castAdd (d + 1) j := Fin.ext rfl
            have h2 : i = Fin.castAdd d (Fin.succ j) := Fin.ext (by dsimp [j]; omega)
            rw [h1, Fin.append_left, h2, Fin.append_left]
            simp
          · simp only [h0, hm, ↓reduceDIte]
            let j : Fin d := ⟨i.val - (m + 1), by omega⟩
            have h1 : (⟨i.val, by omega⟩ : Fin (m + (d + 1))) = Fin.natAdd m (Fin.succ j) :=
              Fin.ext (by dsimp [j]; omega)
            have h2 : i = Fin.natAdd (m + 1) j := Fin.ext (by dsimp [j]; omega)
            rw [h1, Fin.append_right, h2, Fin.append_right]
            simp [s']
    rwa [hvec x, hvec y] at h

/-! ### Eliminating a real existential quantifier over `ADFormula` -/

lemma rsign_eq_of_no_root_between (q : ℝ[X]) {a b : ℝ}
    (hno : ∀ z ∈ Set.uIcc a b, q.eval z ≠ 0) :
    rsign (q.eval a) = rsign (q.eval b) := by
  have ha0 : q.eval a ≠ 0 := hno a Set.left_mem_uIcc
  have hb0 : q.eval b ≠ 0 := hno b Set.right_mem_uIcc
  rcases lt_or_gt_of_ne ha0 with ha | ha <;> rcases lt_or_gt_of_ne hb0 with hb | hb
  · rw [rsign_neg_iff.mpr ha, rsign_neg_iff.mpr hb]
  · exfalso
    rcases le_total a b with hab | hba
    · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hab q.continuous.continuousOn
        (⟨le_of_lt ha, le_of_lt hb⟩ : (0 : ℝ) ∈ Set.Icc _ _)
      exact hno z (by rwa [Set.uIcc_of_le hab]) hz0
    · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hba q.continuous.continuousOn
        (⟨le_of_lt ha, le_of_lt hb⟩ : (0 : ℝ) ∈ Set.Icc _ _)
      exact hno z (by rwa [Set.uIcc_of_ge hba]) hz0
  · exfalso
    rcases le_total a b with hab | hba
    · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hab q.continuous.continuousOn
        (⟨le_of_lt hb, le_of_lt ha⟩ : (0 : ℝ) ∈ Set.Icc _ _)
      exact hno z (by rwa [Set.uIcc_of_le hab]) hz0
    · obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hba q.continuous.continuousOn
        (⟨le_of_lt hb, le_of_lt ha⟩ : (0 : ℝ) ∈ Set.Icc _ _)
      exact hno z (by rwa [Set.uIcc_of_ge hba]) hz0
  · rw [rsign_pos_iff.mpr ha, rsign_pos_iff.mpr hb]

/-- Main active-domain projection theorem: existential quantification over `ℝ` preserves
expressibility by an `ADFormula`, uniformly over all `S : Finset ℝ`. -/
theorem ADFormula.exists_exLast {m : ℕ} (φ : ADFormula (m + 1)) :
    ∃ ψ : ADFormula m, ∀ (S : Finset ℝ) (v : Fin m → ℝ),
      ψ.eval S v ↔ ∃ x : ℝ, φ.eval S (Fin.snoc v x) := by
  obtain ⟨d, F, hF⟩ := φ.sign_controlled
  -- Empty-S branch:
  let ψEmpty : ADFormula m :=
    ADFormula.and (ADFormula.not (ADFormula.exS ADFormula.verum))
      (.atom (fun v => ∃ x : ℝ, φ.evalEmpty (Fin.snoc v x))
        (isSignDefinable_exists_last φ.isSignDefinable_evalEmpty))
  -- Witness 1: y = 0
  let Θzero : (Fin m → ℝ) → ℝ → Prop := fun _ y => y = 0
  have hΘzero : IsSignDefinable (fun w : Fin (m + 1) → ℝ => Θzero (Fin.init w) (w (Fin.last m))) :=
    isSignDefinable_iff (fun w => by simp [Θzero]) (isSignDefinable_eq_zero (MvPolynomial.X (Fin.last m)))
  let ψZero : ADFormula m := φ.substUnique Θzero hΘzero id
  -- Witnesses 2, 3, 4: r, r - 1, r + 1 where r is the i-th root of p(v, s, .)
  let mkRootBranch (p : MvPolynomial (Fin (m + d + 1)) ℤ) (i : ℕ) (shift : ℤ) : ADFormula m :=
    let Θ : (Fin (m + d) → ℝ) → ℝ → Prop := fun u y => IsIthRoot p i u (y + (shift : ℝ))
    have hΘ : IsSignDefinable (fun w : Fin (m + d + 1) → ℝ => Θ (Fin.init w) (w (Fin.last (m + d)))) := by
      have hbase := isSignDefinable_isIthRoot p i
      have hinner : IsSignDefinable (fun w : Fin (m + d + 1) → ℝ =>
          ∃ r : ℝ, r - (w (Fin.last (m + d)) + (shift : ℝ)) = 0 ∧
            IsIthRoot p i (Fin.init w) r) := by
        have hq : IsSignDefinable (fun wr : Fin ((m + d + 1) + 1) → ℝ =>
            wr (Fin.last _) - (wr (Fin.castSucc (Fin.last _)) + (shift : ℝ)) = 0) := by
          let qeq : MvPolynomial (Fin ((m + d + 1) + 1)) ℤ :=
            MvPolynomial.X (Fin.last _) - (MvPolynomial.X (Fin.castSucc (Fin.last _)) + MvPolynomial.C shift)
          refine isSignDefinable_iff (fun wr => ?_) (isSignDefinable_eq_zero qeq)
          simp [qeq]
        have hr : IsSignDefinable (fun wr : Fin ((m + d + 1) + 1) → ℝ =>
            IsIthRoot p i (Fin.init (Fin.init wr)) (wr (Fin.last _))) := by
          let τ : Fin (m + d + 1) → Fin ((m + d + 1) + 1) :=
            Fin.lastCases (Fin.last _) (fun j => Fin.castSucc (Fin.castSucc j))
          refine isSignDefinable_iff (fun wr => ?_) (isSignDefinable_reindex τ hbase)
          have h1 : Fin.init (wr ∘ τ) = Fin.init (Fin.init wr) := by
            funext j; simp [τ, Fin.init]
          have h2 : (wr ∘ τ) (Fin.last (m + d)) = wr (Fin.last (m + d + 1)) := by simp [τ]
          rw [h1, h2]
        exact isSignDefinable_iff (fun w => exists_congr fun r => by simp [Fin.init_snoc, Fin.snoc_last])
          (isSignDefinable_exists_last (isSignDefinable_and hq hr))
      refine isSignDefinable_iff (fun w => ?_) hinner
      simp only [Θ, sub_eq_zero, exists_eq_left]
    have hExΘ : IsSignDefinable (fun u : Fin (m + d) → ℝ => ∃ y : ℝ, Θ u y) :=
      isSignDefinable_iff (fun u => exists_congr fun y => by simp [Fin.init_snoc, Fin.snoc_last])
        (isSignDefinable_exists_last hΘ)
    ADFormula.exSMany d (ADFormula.and (.atom _ hExΘ) (φ.substUnique Θ hΘ (Fin.castAdd d)))
  -- Witness 5: midpoint (r1 + r2) / 2 of i1-th root of p1(v, s1, .) and i2-th root of p2(v, s2, .)
  let leftProj : Fin (m + d) → Fin (m + (d + d)) := fun j =>
    if hj : j.val < m then ⟨j.val, by omega⟩ else ⟨j.val, by omega⟩
  let rightProj : Fin (m + d) → Fin (m + (d + d)) := fun j =>
    if hj : j.val < m then ⟨j.val, by omega⟩ else ⟨j.val + d, by omega⟩
  let mkMidBranch (p₁ p₂ : MvPolynomial (Fin (m + d + 1)) ℤ) (i₁ i₂ : ℕ) : ADFormula m :=
    let Θ : (Fin (m + (d + d)) → ℝ) → ℝ → Prop := fun u y =>
      ∃ r₁ r₂ : ℝ, IsIthRoot p₁ i₁ (u ∘ leftProj) r₁ ∧ IsIthRoot p₂ i₂ (u ∘ rightProj) r₂ ∧
        2 * y = r₁ + r₂
    have hΘ : IsSignDefinable (fun w : Fin (m + (d + d) + 1) → ℝ =>
        Θ (Fin.init w) (w (Fin.last (m + (d + d))))) := by
      have h1 : IsSignDefinable (fun w2 : Fin (((m + (d + d) + 1) + 1) + 1) → ℝ =>
          IsIthRoot p₁ i₁ (Fin.init (Fin.init (Fin.init w2)) ∘ leftProj)
            (w2 (Fin.castSucc (Fin.last _)))) := by
        let τ₁ : Fin (m + d + 1) → Fin (((m + (d + d) + 1) + 1) + 1) :=
          Fin.lastCases (Fin.castSucc (Fin.last _)) (fun j => Fin.castSucc (Fin.castSucc (Fin.castSucc (leftProj j))))
        refine isSignDefinable_iff (fun w2 => ?_) (isSignDefinable_reindex τ₁ (isSignDefinable_isIthRoot p₁ i₁))
        have ha : Fin.init (w2 ∘ τ₁) = Fin.init (Fin.init (Fin.init w2)) ∘ leftProj := by
          funext j; simp [τ₁, Fin.init]
        have hb : (w2 ∘ τ₁) (Fin.last (m + d)) = w2 (Fin.castSucc (Fin.last _)) := by simp [τ₁]
        rw [ha, hb]
      have h2 : IsSignDefinable (fun w2 : Fin (((m + (d + d) + 1) + 1) + 1) → ℝ =>
          IsIthRoot p₂ i₂ (Fin.init (Fin.init (Fin.init w2)) ∘ rightProj)
            (w2 (Fin.last _))) := by
        let τ₂ : Fin (m + d + 1) → Fin (((m + (d + d) + 1) + 1) + 1) :=
          Fin.lastCases (Fin.last _) (fun j => Fin.castSucc (Fin.castSucc (Fin.castSucc (rightProj j))))
        refine isSignDefinable_iff (fun w2 => ?_) (isSignDefinable_reindex τ₂ (isSignDefinable_isIthRoot p₂ i₂))
        have ha : Fin.init (w2 ∘ τ₂) = Fin.init (Fin.init (Fin.init w2)) ∘ rightProj := by
          funext j; simp [τ₂, Fin.init]
        have hb : (w2 ∘ τ₂) (Fin.last (m + d)) = w2 (Fin.last _) := by simp [τ₂]
        rw [ha, hb]
      have h3 : IsSignDefinable (fun w2 : Fin (((m + (d + d) + 1) + 1) + 1) → ℝ =>
          2 * w2 (Fin.castSucc (Fin.castSucc (Fin.last (m + (d + d))))) =
            w2 (Fin.castSucc (Fin.last _)) + w2 (Fin.last _)) := by
        let qmid : MvPolynomial (Fin (((m + (d + d) + 1) + 1) + 1)) ℤ :=
          2 * MvPolynomial.X (Fin.castSucc (Fin.castSucc (Fin.last _))) -
            (MvPolynomial.X (Fin.castSucc (Fin.last _)) + MvPolynomial.X (Fin.last _))
        refine isSignDefinable_iff (fun w2 => ?_) (isSignDefinable_eq_zero qmid)
        simp [qmid, sub_eq_zero]
      exact isSignDefinable_iff
        (fun w => exists_congr fun r₁ => exists_congr fun r₂ => by
          simp [Fin.init_snoc, Fin.snoc_castSucc, Fin.snoc_last])
        (isSignDefinable_exists_last (isSignDefinable_exists_last
          (isSignDefinable_and h1 (isSignDefinable_and h2 h3))))
    have hExΘ : IsSignDefinable (fun u : Fin (m + (d + d)) → ℝ => ∃ y : ℝ, Θ u y) :=
      isSignDefinable_iff (fun u => exists_congr fun y => by simp [Fin.init_snoc, Fin.snoc_last])
        (isSignDefinable_exists_last hΘ)
    ADFormula.exSMany (d + d) (ADFormula.and (.atom _ hExΘ) (φ.substUnique Θ hΘ (Fin.castAdd (d + d))))
  -- Assemble finite list of all active branches
  let Flist : List (MvPolynomial (Fin (m + d + 1)) ℤ) := F.toList
  let singleBranches : List (ADFormula m) :=
    Flist.flatMap fun p =>
      (List.range ((toUnivarLast (m + d) p).natDegree + 1)).flatMap fun i =>
        [mkRootBranch p i 0, mkRootBranch p i 1, mkRootBranch p i (-1)]
  let midBranches : List (ADFormula m) :=
    Flist.flatMap fun p₁ =>
      Flist.flatMap fun p₂ =>
        (List.range ((toUnivarLast (m + d) p₁).natDegree + 1)).flatMap fun i₁ =>
          (List.range ((toUnivarLast (m + d) p₂).natDegree + 1)).map fun i₂ =>
            mkMidBranch p₁ p₂ i₁ i₂
  let ψNonempty : ADFormula m :=
    ADFormula.and (ADFormula.exS ADFormula.verum)
      (ADFormula.listOr (ψZero :: (singleBranches ++ midBranches)))
  refine ⟨ADFormula.or ψEmpty ψNonempty, fun S v => ?_⟩
  -- Helper soundness/completeness for mkRootBranch and mkMidBranch
  have hRootBranch_iff : ∀ (p : MvPolynomial (Fin (m + d + 1)) ℤ) (i : ℕ) (shift : ℤ),
      (mkRootBranch p i shift).eval S v ↔
        ∃ s : Fin d → ℝ, (∀ j, s j ∈ S) ∧
          ∃ y : ℝ, IsIthRoot p i (Fin.append v s) (y + (shift : ℝ)) ∧ φ.eval S (Fin.snoc v y) := by
    intro p i shift
    dsimp only [mkRootBranch]
    rw [ADFormula.eval_exSMany]
    refine exists_congr fun s => and_congr_right fun _ => ?_
    rw [ADFormula.eval_and]
    have huniq : ∀ u y₁ y₂, IsIthRoot p i u (y₁ + (shift : ℝ)) →
        IsIthRoot p i u (y₂ + (shift : ℝ)) → y₁ = y₂ := by
      intro u y₁ y₂ h1 h2
      have := isIthRoot_unique h1 h2
      linarith
    constructor
    · rintro ⟨⟨y, hy⟩, hsub⟩
      rw [ADFormula.eval_substUnique S φ _ _ huniq _ _ y hy] at hsub
      have hcomp : Fin.append v s ∘ Fin.castAdd d = v := by funext j; simp
      rw [hcomp] at hsub
      exact ⟨y, hy, hsub⟩
    · rintro ⟨y, hy, hφy⟩
      refine ⟨⟨y, hy⟩, ?_⟩
      rw [ADFormula.eval_substUnique S φ _ _ huniq _ _ y hy]
      have hcomp : Fin.append v s ∘ Fin.castAdd d = v := by funext j; simp
      rwa [hcomp]
  have hMidBranch_iff : ∀ (p₁ p₂ : MvPolynomial (Fin (m + d + 1)) ℤ) (i₁ i₂ : ℕ),
      (mkMidBranch p₁ p₂ i₁ i₂).eval S v ↔
        ∃ s₁ s₂ : Fin d → ℝ, (∀ j, s₁ j ∈ S) ∧ (∀ j, s₂ j ∈ S) ∧
          ∃ r₁ r₂ : ℝ, IsIthRoot p₁ i₁ (Fin.append v s₁) r₁ ∧
            IsIthRoot p₂ i₂ (Fin.append v s₂) r₂ ∧
            φ.eval S (Fin.snoc v ((r₁ + r₂) / 2)) := by
    intro p₁ p₂ i₁ i₂
    dsimp only [mkMidBranch]
    rw [ADFormula.eval_exSMany]
    have huniq : ∀ u y₁ y₂,
        (∃ r₁ r₂ : ℝ, IsIthRoot p₁ i₁ (u ∘ leftProj) r₁ ∧ IsIthRoot p₂ i₂ (u ∘ rightProj) r₂ ∧
          2 * y₁ = r₁ + r₂) →
        (∃ r₁ r₂ : ℝ, IsIthRoot p₁ i₁ (u ∘ leftProj) r₁ ∧ IsIthRoot p₂ i₂ (u ∘ rightProj) r₂ ∧
          2 * y₂ = r₁ + r₂) → y₁ = y₂ := by
      rintro u y₁ y₂ ⟨a₁, a₂, ha1, ha2, hya⟩ ⟨b₁, b₂, hb1, hb2, hyb⟩
      have h1 := isIthRoot_unique ha1 hb1
      have h2 := isIthRoot_unique ha2 hb2
      linarith
    have hproj : ∀ (s₁ s₂ : Fin d → ℝ),
        (Fin.append v (Fin.append s₁ s₂) ∘ leftProj = Fin.append v s₁) ∧
        (Fin.append v (Fin.append s₁ s₂) ∘ rightProj = Fin.append v s₂) := by
      intro s₁ s₂
      constructor <;> funext j
      · simp only [Function.comp_apply, leftProj]
        by_cases hj : j.val < m
        · simp only [hj, ↓reduceDIte]
          have h1 : (⟨j.val, by omega⟩ : Fin (m + (d + d))) = Fin.castAdd (d + d) ⟨j.val, hj⟩ := Fin.ext rfl
          have h2 : j = Fin.castAdd d ⟨j.val, hj⟩ := Fin.ext rfl
          conv_lhs => rw [h1, Fin.append_left]
          conv_rhs => rw [h2, Fin.append_left]
        · simp only [hj, ↓reduceDIte]
          let k : Fin d := ⟨j.val - m, by omega⟩
          have h1 : (⟨j.val, by omega⟩ : Fin (m + (d + d))) = Fin.natAdd m (Fin.castAdd d k) :=
            Fin.ext (by simp [Fin.natAdd, k]; omega)
          have h2 : j = Fin.natAdd m k := Fin.ext (by simp [Fin.natAdd, k]; omega)
          conv_lhs => rw [h1, Fin.append_right, Fin.append_left]
          conv_rhs => rw [h2, Fin.append_right]
      · simp only [Function.comp_apply, rightProj]
        by_cases hj : j.val < m
        · simp only [hj, ↓reduceDIte]
          have h1 : (⟨j.val, by omega⟩ : Fin (m + (d + d))) = Fin.castAdd (d + d) ⟨j.val, hj⟩ := Fin.ext rfl
          have h2 : j = Fin.castAdd d ⟨j.val, hj⟩ := Fin.ext rfl
          conv_lhs => rw [h1, Fin.append_left]
          conv_rhs => rw [h2, Fin.append_left]
        · simp only [hj, ↓reduceDIte]
          let k : Fin d := ⟨j.val - m, by omega⟩
          have h1 : (⟨j.val + d, by omega⟩ : Fin (m + (d + d))) = Fin.natAdd m (Fin.natAdd d k) :=
            Fin.ext (by simp [Fin.natAdd, k]; omega)
          have h2 : j = Fin.natAdd m k := Fin.ext (by simp [Fin.natAdd, k]; omega)
          conv_lhs => rw [h1, Fin.append_right, Fin.append_right]
          conv_rhs => rw [h2, Fin.append_right]
    constructor
    · rintro ⟨s, hs, hbody⟩
      rw [ADFormula.eval_and] at hbody
      rcases hbody with ⟨⟨y, r₁, r₂, hr1, hr2, hy⟩, hsub⟩
      rw [ADFormula.eval_substUnique S φ _ _ huniq _ _ y ⟨r₁, r₂, hr1, hr2, hy⟩] at hsub
      have hcomp : Fin.append v s ∘ Fin.castAdd (d + d) = v := by funext j; simp
      rw [hcomp] at hsub
      let s₁ : Fin d → ℝ := fun j => s (Fin.castAdd d j)
      let s₂ : Fin d → ℝ := fun j => s (Fin.natAdd d j)
      have hs_eq : s = Fin.append s₁ s₂ := by
        funext j
        by_cases hj : j.val < d
        · have h1 : j = Fin.castAdd d ⟨j.val, hj⟩ := Fin.ext rfl
          conv_rhs => rw [h1, Fin.append_left]
          dsimp only [s₁]; exact congrArg s h1
        · have h1 : j = Fin.natAdd d ⟨j.val - d, by omega⟩ := Fin.ext (by simp [Fin.natAdd]; omega)
          conv_rhs => rw [h1, Fin.append_right]
          dsimp only [s₂]; exact congrArg s h1
      rw [hs_eq] at hr1 hr2
      rw [(hproj s₁ s₂).1] at hr1
      rw [(hproj s₁ s₂).2] at hr2
      have hy_eq : y = (r₁ + r₂) / 2 := by linarith
      rw [hy_eq] at hsub
      exact ⟨s₁, s₂, fun j => hs _, fun j => hs _, r₁, r₂, hr1, hr2, hsub⟩
    · rintro ⟨s₁, s₂, hs₁, hs₂, r₁, r₂, hr1, hr2, hφm⟩
      let s : Fin (d + d) → ℝ := Fin.append s₁ s₂
      have hs : ∀ j, s j ∈ S := by
        intro j
        by_cases hj : j.val < d
        · have h1 : j = Fin.castAdd d ⟨j.val, hj⟩ := Fin.ext rfl
          rw [h1]; dsimp only [s]; rw [Fin.append_left]; exact hs₁ _
        · have h1 : j = Fin.natAdd d ⟨j.val - d, by omega⟩ := Fin.ext (by simp [Fin.natAdd]; omega)
          rw [h1]; dsimp only [s]; rw [Fin.append_right]; exact hs₂ _
      refine ⟨s, hs, ?_⟩
      rw [ADFormula.eval_and]
      have hΘm : ∃ r₁' r₂' : ℝ, IsIthRoot p₁ i₁ (Fin.append v s ∘ leftProj) r₁' ∧
          IsIthRoot p₂ i₂ (Fin.append v s ∘ rightProj) r₂' ∧
          2 * ((r₁ + r₂) / 2) = r₁' + r₂' := by
        refine ⟨r₁, r₂, ?_, ?_, by ring⟩
        · rwa [(hproj s₁ s₂).1]
        · rwa [(hproj s₁ s₂).2]
      refine ⟨⟨(r₁ + r₂) / 2, hΘm⟩, ?_⟩
      rw [ADFormula.eval_substUnique S φ _ _ huniq _ _ ((r₁ + r₂) / 2) hΘm]
      have hcomp : Fin.append v s ∘ Fin.castAdd (d + d) = v := by funext j; simp
      rwa [hcomp]
  -- Now prove the main equivalence by cases on `S.Nonempty`
  rw [ADFormula.eval_or]
  by_cases hSne : S.Nonempty
  · have hexV : (ADFormula.exS ADFormula.verum).eval S v := by
      obtain ⟨s₀, hs₀⟩ := hSne
      exact ⟨s₀, hs₀, trivial⟩
    have hEmpFalse : ¬ ψEmpty.eval S v := by
      simp [ψEmpty, ADFormula.eval_and, ADFormula.eval_not, hexV]
    simp only [hEmpFalse, false_or, ψNonempty, ADFormula.eval_and, hexV, true_and,
      ADFormula.eval_listOr]
    constructor
    · rintro ⟨ψb, hψb, hev⟩
      simp only [List.mem_cons, List.mem_append] at hψb
      rcases hψb with rfl | hSingle | hMid
      · have huniq0 : ∀ u y₁ y₂, Θzero u y₁ → Θzero u y₂ → y₁ = y₂ := fun _ _ _ h1 h2 => h1.trans h2.symm
        rw [ADFormula.eval_substUnique S φ Θzero hΘzero huniq0 id v 0 rfl] at hev
        exact ⟨0, hev⟩
      · simp only [singleBranches, List.mem_flatMap, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false] at hSingle
        rcases hSingle with ⟨p, _, i, _, rfl | rfl | rfl⟩
        · obtain ⟨_, _, y, _, hφy⟩ := (hRootBranch_iff p i 0).mp hev; exact ⟨y, hφy⟩
        · obtain ⟨_, _, y, _, hφy⟩ := (hRootBranch_iff p i 1).mp hev; exact ⟨y, hφy⟩
        · obtain ⟨_, _, y, _, hφy⟩ := (hRootBranch_iff p i (-1)).mp hev; exact ⟨y, hφy⟩
      · simp only [midBranches, List.mem_flatMap, List.mem_map, List.mem_range] at hMid
        rcases hMid with ⟨p₁, _, p₂, _, i₁, _, i₂, _, rfl⟩
        obtain ⟨_, _, _, _, r₁, r₂, _, _, hφm⟩ := (hMidBranch_iff p₁ p₂ i₁ i₂).mp hev
        exact ⟨(r₁ + r₂) / 2, hφm⟩
    · rintro ⟨x, hφx⟩
      -- Build the finite set `R` of all real roots of all nonzero specializations `p(v, s, .)`
      let Sfin : Finset (Fin d → ℝ) := Fintype.piFinset (fun _ : Fin d => S)
      let R : Finset ℝ :=
        F.biUnion fun p => Sfin.biUnion fun s => (evalPoly (Fin.append v s) (toUnivarLast (m + d) p)).roots.toFinset
      have hmemR_iff : ∀ r : ℝ, r ∈ R ↔ ∃ p ∈ F, ∃ s : Fin d → ℝ, (∀ j, s j ∈ S) ∧
          evalPoly (Fin.append v s) (toUnivarLast (m + d) p) ≠ 0 ∧
          (evalPoly (Fin.append v s) (toUnivarLast (m + d) p)).eval r = 0 := by
        intro r
        simp only [R, Finset.mem_biUnion, Multiset.mem_toFinset, Sfin, Fintype.mem_piFinset]
        constructor
        · rintro ⟨p, hp, s, hs, hr⟩
          have hne : evalPoly (Fin.append v s) (toUnivarLast (m + d) p) ≠ 0 := by
            intro h0; rw [h0] at hr; simp at hr
          exact ⟨p, hp, s, hs, hne, (Polynomial.mem_roots hne).mp hr⟩
        · rintro ⟨p, hp, s, hs, hne, hr⟩
          exact ⟨p, hp, s, hs, (Polynomial.mem_roots hne).mpr hr⟩
      have hsame_of_noR : ∀ y : ℝ, (∀ r ∈ R, r ∉ Set.uIcc x y) → φ.eval S (Fin.snoc v y) := by
        intro y hnoR
        refine (hF S hSne v x y ?_).mp hφx
        intro p hp s hs
        rw [← evalPoly_toUnivarLast, ← evalPoly_toUnivarLast]
        set q := evalPoly (Fin.append v s) (toUnivarLast (m + d) p)
        by_cases hq0 : q = 0
        · rw [hq0, eval_zero, eval_zero]
        · apply rsign_eq_of_no_root_between q
          intro z hz hz0
          exact hnoR z ((hmemR_iff z).mpr ⟨p, hp, s, hs, hq0, hz0⟩) hz
      by_cases hRne : R.Nonempty
      · by_cases hxR : x ∈ R
        · obtain ⟨p, hpF, s, hs, hne, hrt⟩ := (hmemR_iff x).mp hxR
          obtain ⟨i, hi, hith⟩ := exists_isIthRoot_of_root p (Fin.append v s) x hne hrt
          refine ⟨mkRootBranch p i 0, ?_, (hRootBranch_iff p i 0).mpr ⟨s, hs, x, by simpa using hith, hφx⟩⟩
          simp only [List.mem_cons, List.mem_append, singleBranches, List.mem_flatMap,
            List.mem_range, Flist, Finset.mem_toList]
          exact Or.inr (Or.inl ⟨p, hpF, i, hi, Or.inl rfl⟩)
        · by_cases hltMin : x < R.min' hRne
          · let r := R.min' hRne
            have hrR : r ∈ R := R.min'_mem hRne
            obtain ⟨p, hpF, s, hs, hne, hrt⟩ := (hmemR_iff r).mp hrR
            obtain ⟨i, hi, hith⟩ := exists_isIthRoot_of_root p (Fin.append v s) r hne hrt
            have hφy : φ.eval S (Fin.snoc v (r - 1)) := by
              apply hsame_of_noR
              intro z hzR hzI
              have hle := Finset.min'_le R z hzR
              have hmax := (Set.mem_uIcc.mp hzI)
              rcases hmax with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith
            refine ⟨mkRootBranch p i 1, ?_, (hRootBranch_iff p i 1).mpr
              ⟨s, hs, r - 1, by simpa [sub_add_cancel] using hith, hφy⟩⟩
            simp only [List.mem_cons, List.mem_append, singleBranches, List.mem_flatMap,
              List.mem_range, Flist, Finset.mem_toList]
            exact Or.inr (Or.inl ⟨p, hpF, i, hi, Or.inr (Or.inl rfl)⟩)
          · by_cases hgtMax : R.max' hRne < x
            · let r := R.max' hRne
              have hrR : r ∈ R := R.max'_mem hRne
              obtain ⟨p, hpF, s, hs, hne, hrt⟩ := (hmemR_iff r).mp hrR
              obtain ⟨i, hi, hith⟩ := exists_isIthRoot_of_root p (Fin.append v s) r hne hrt
              have hφy : φ.eval S (Fin.snoc v (r + 1)) := by
                apply hsame_of_noR
                intro z hzR hzI
                have hle := Finset.le_max' R z hzR
                rcases Set.mem_uIcc.mp hzI with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
              refine ⟨mkRootBranch p i (-1), ?_, (hRootBranch_iff p i (-1)).mpr
                ⟨s, hs, r + 1, by simpa [add_neg_cancel_right] using hith, hφy⟩⟩
              simp only [List.mem_cons, List.mem_append, singleBranches, List.mem_flatMap,
                List.mem_range, Flist, Finset.mem_toList]
              exact Or.inr (Or.inl ⟨p, hpF, i, hi, Or.inr (Or.inr (Or.inl rfl))⟩)
            · -- `R.min' hRne < x < R.max' hRne` and `x ∉ R`
              have hmin_lt : R.min' hRne < x :=
                lt_of_le_of_ne (not_lt.mp hltMin) (fun heq => hxR (heq ▸ R.min'_mem hRne))
              have hlt_max : x < R.max' hRne :=
                lt_of_le_of_ne (not_lt.mp hgtMax) (fun heq => hxR (heq.symm ▸ R.max'_mem hRne))
              have hLne : (R.filter (· < x)).Nonempty :=
                ⟨R.min' hRne, Finset.mem_filter.mpr ⟨R.min'_mem hRne, hmin_lt⟩⟩
              have hRne' : (R.filter (x < ·)).Nonempty :=
                ⟨R.max' hRne, Finset.mem_filter.mpr ⟨R.max'_mem hRne, hlt_max⟩⟩
              let r₁ := (R.filter (· < x)).max' hLne
              let r₂ := (R.filter (x < ·)).min' hRne'
              have hr₁_mem := Finset.mem_filter.mp (Finset.max'_mem _ hLne)
              have hr₂_mem := Finset.mem_filter.mp (Finset.min'_mem _ hRne')
              obtain ⟨p₁, hp₁, s₁, hs₁, hne₁, hrt₁⟩ := (hmemR_iff r₁).mp hr₁_mem.1
              obtain ⟨p₂, hp₂, s₂, hs₂, hne₂, hrt₂⟩ := (hmemR_iff r₂).mp hr₂_mem.1
              obtain ⟨i₁, hi₁, hith₁⟩ := exists_isIthRoot_of_root p₁ (Fin.append v s₁) r₁ hne₁ hrt₁
              obtain ⟨i₂, hi₂, hith₂⟩ := exists_isIthRoot_of_root p₂ (Fin.append v s₂) r₂ hne₂ hrt₂
              have hφm : φ.eval S (Fin.snoc v ((r₁ + r₂) / 2)) := by
                apply hsame_of_noR
                intro z hzR hzI
                have hzr₁ : r₁ < z := by
                  rcases Set.mem_uIcc.mp hzI with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith [hr₁_mem.2, hr₂_mem.2]
                have hzr₂ : z < r₂ := by
                  rcases Set.mem_uIcc.mp hzI with ⟨_, h2⟩ | ⟨_, h2⟩ <;> linarith [hr₁_mem.2, hr₂_mem.2]
                rcases lt_trichotomy z x with hzx | rfl | hxz
                · have hle := Finset.le_max' (R.filter (· < x)) z (Finset.mem_filter.mpr ⟨hzR, hzx⟩)
                  linarith
                · exact hxR hzR
                · have hle := Finset.min'_le (R.filter (x < ·)) z (Finset.mem_filter.mpr ⟨hzR, hxz⟩)
                  linarith
              refine ⟨mkMidBranch p₁ p₂ i₁ i₂, ?_,
                (hMidBranch_iff p₁ p₂ i₁ i₂).mpr ⟨s₁, s₂, hs₁, hs₂, r₁, r₂, hith₁, hith₂, hφm⟩⟩
              simp only [List.mem_cons, List.mem_append, midBranches, List.mem_flatMap,
                List.mem_map, List.mem_range, Flist, Finset.mem_toList]
              exact Or.inr (Or.inr ⟨p₁, hp₁, p₂, hp₂, i₁, hi₁, i₂, hi₂, rfl⟩)
      · have hRempty : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRne
        have hφ0 : φ.eval S (Fin.snoc v 0) :=
          hsame_of_noR 0 (fun r hr => by rw [hRempty] at hr; exact absurd hr (Finset.notMem_empty r))
        have huniq0 : ∀ u y₁ y₂, Θzero u y₁ → Θzero u y₂ → y₁ = y₂ := fun _ _ _ h1 h2 => h1.trans h2.symm
        refine ⟨ψZero, List.mem_cons_self, ?_⟩
        rw [ADFormula.eval_substUnique S φ Θzero hΘzero huniq0 id v 0 rfl]
        exact hφ0
  · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
    subst hSempty
    have hnotEx : ¬ (ADFormula.exS ADFormula.verum).eval ∅ v := by simp [ADFormula.eval]
    simp only [ψEmpty, ψNonempty, ADFormula.eval_and, ADFormula.eval_not, hnotEx, not_false_eq_true,
      true_and, false_and, or_false]
    exact exists_congr fun x => (φ.eval_empty_iff (Fin.snoc v x)).symm

/-! ### Translating `langU` terms and formulas to `ADFormula` -/

/-- Translate a `langU.Term (Empty ⊕ Fin n)` into an integer multivariate polynomial. -/
def termToPoly {n : ℕ} : langU.Term (Empty ⊕ Fin n) → MvPolynomial (Fin n) ℤ
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => MvPolynomial.X i
  | .func f ts =>
    match f with
    | .add => termToPoly (ts 0) + termToPoly (ts 1)
    | .mul => termToPoly (ts 0) * termToPoly (ts 1)
    | .neg => -(termToPoly (ts 0))
    | .zero => 0
    | .one => 1

lemma realize_termToPoly {n : ℕ} (S : Finset ℝ) (xs : Fin n → ℝ)
    (t : langU.Term (Empty ⊕ Fin n)) :
    (let _ := realStructU S; t.realize (Sum.elim Empty.elim xs)) =
      MvPolynomial.aeval xs (termToPoly t) := by
  let _ := realStructU S
  induction t with
  | var x =>
    rcases x with e | i
    · exact Empty.elim e
    · simp [termToPoly]
  | func f ts ih =>
    cases f with
    | add =>
      change (ts 0).realize (Sum.elim Empty.elim xs) + (ts 1).realize (Sum.elim Empty.elim xs) = _
      rw [ih 0, ih 1]; simp [termToPoly]
    | mul =>
      change (ts 0).realize (Sum.elim Empty.elim xs) * (ts 1).realize (Sum.elim Empty.elim xs) = _
      rw [ih 0, ih 1]; simp [termToPoly]
    | neg =>
      change -((ts 0).realize (Sum.elim Empty.elim xs)) = _
      rw [ih 0]; simp [termToPoly]
    | zero =>
      change (0 : ℝ) = _
      simp [termToPoly]
    | one =>
      change (1 : ℝ) = _
      simp [termToPoly]

/-- Active-domain collapse theorem for all `langU.BoundedFormula Empty n`. -/
theorem realize_active_collapse :
    ∀ {n : ℕ} (φ : langU.BoundedFormula Empty n),
      ∃ ad : ADFormula n, ∀ (S : Finset ℝ) (xs : Fin n → ℝ),
        (let _ := realStructU S; φ.Realize Empty.elim xs) ↔ ad.eval S xs := by
  intro n φ
  induction φ with
  | falsum =>
    exact ⟨ADFormula.falsum, fun S xs => by
      let _ := realStructU S
      simp [ADFormula.eval_falsum, FirstOrder.Language.BoundedFormula.Realize]⟩
  | equal t₁ t₂ =>
    refine ⟨.atom (fun xs => MvPolynomial.aeval xs (termToPoly t₁ - termToPoly t₂) = 0)
      (isSignDefinable_eq_zero _), fun S xs => ?_⟩
    let _ := realStructU S
    simp only [FirstOrder.Language.BoundedFormula.Realize, ADFormula.eval, map_sub, sub_eq_zero]
    rw [realize_termToPoly S xs t₁, realize_termToPoly S xs t₂]
  | @rel k _ r ts =>
    cases r with
    | member =>
      let p : MvPolynomial (Fin (k + 1)) ℤ :=
        MvPolynomial.X 0 - MvPolynomial.rename Fin.succ (termToPoly (ts 0))
      refine ⟨ADFormula.exS (.atom (fun w => MvPolynomial.aeval w p = 0) (isSignDefinable_eq_zero p)),
        fun S xs => ?_⟩
      let _ := realStructU S
      change (ts 0).realize (Sum.elim Empty.elim xs) ∈ S ↔
        ∃ s ∈ S, MvPolynomial.aeval (Fin.cons s xs) p = 0
      rw [realize_termToPoly S xs (ts 0)]
      have heval : ∀ s : ℝ, MvPolynomial.aeval (Fin.cons s xs) p = 0 ↔
          s = MvPolynomial.aeval xs (termToPoly (ts 0)) := by
        intro s
        dsimp only [p]
        rw [map_sub, MvPolynomial.aeval_X, Fin.cons_zero, MvPolynomial.aeval_rename, sub_eq_zero]
        have hcomp : Fin.cons s xs ∘ Fin.succ = xs := by funext i; rfl
        rw [hcomp]
      simp only [heval]
      constructor
      · intro h; exact ⟨_, h, rfl⟩
      · rintro ⟨s, hs, rfl⟩; exact hs
  | imp φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨ad₁, had₁⟩ := ih₁
    obtain ⟨ad₂, had₂⟩ := ih₂
    exact ⟨.imp ad₁ ad₂, fun S xs => imp_congr (had₁ S xs) (had₂ S xs)⟩
  | all φ₁ ih₁ =>
    obtain ⟨ad₁, had₁⟩ := ih₁
    obtain ⟨ψex, hψex⟩ := ADFormula.exists_exLast (ADFormula.not ad₁)
    refine ⟨ADFormula.not ψex, fun S xs => ?_⟩
    let _ := realStructU S
    change (∀ a : ℝ, φ₁.Realize Empty.elim (Fin.snoc xs a)) ↔ ¬ ψex.eval S xs
    rw [hψex S xs]
    simp only [ADFormula.eval_not, not_exists, not_not]
    exact forall_congr' fun a => had₁ S (Fin.snoc xs a)

/-- Specialization of active-domain collapse to sentences `σ : langU.Sentence`. -/
theorem sentence_active_collapse (σ : langU.Sentence) :
    ∃ ad : ADFormula 0, ∀ S : Finset ℝ,
      (let _ := realStructU S; σ.Realize ℝ) ↔ ad.eval S Fin.elim0 := by
  obtain ⟨ad, had⟩ := realize_active_collapse σ
  refine ⟨ad, fun S => ?_⟩
  let _ := realStructU S
  rw [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize]
  convert had S Fin.elim0

end

end MO434336

-- ============================================================
-- Section from MO434336/GenericOrderCollapse.lean
-- ============================================================

/-!
# Generic order collapse and finite linear-order Ehrenfeucht-Fraisse game

On base-`(D + 1)` sparse sets `sparseSet B D N = {B ^ ((D + 1) ^ i) | i < N}`, the sign of every
integer polynomial of total degree `≤ D` and coefficient L1 norm `< B` depends only on the order
type of the indices. Consequently, every active-domain formula (`ADFormula`) collapses uniformly
to a pure linear-order formula (`OrdFormula`) on `(Fin N, ≤)`. An elementary Ehrenfeucht-Fraisse
game on finite linear orders shows `Fin (2^q + 1)` and `Fin (2^q + 2)` satisfy the same
`OrdFormula` sentences of quantifier depth `≤ q`, proving no `langU.Sentence` decides `Odd S.card`.
-/

namespace MO434336

noncomputable section

/-! ### Base-`(D + 1)` sparse sets and exponent order invariance -/

/-- The `i`-th sparse real point `B ^ ((D + 1) ^ i)`. -/
def sparsePt (B D i : ℕ) : ℝ :=
  (B : ℝ) ^ ((D + 1) ^ i)

/-- The `N`-element sparse real finset `{sparsePt B D i | i < N}`. -/
def sparseSet (B D N : ℕ) : Finset ℝ :=
  (Finset.range N).image (sparsePt B D)

lemma sparsePt_strictMono {B D : ℕ} (hB : 2 ≤ B) (hD : 1 ≤ D) :
    StrictMono (sparsePt B D) := by
  intro i j hij
  unfold sparsePt
  have hB1 : (1 : ℝ) < (B : ℝ) := by exact_mod_cast (show 1 < B by omega)
  have hD1 : 1 < D + 1 := by omega
  have hexp : (D + 1) ^ i < (D + 1) ^ j := Nat.pow_lt_pow_right hD1 hij
  exact pow_lt_pow_right₀ hB1 hexp

lemma card_sparseSet {B D : ℕ} (hB : 2 ≤ B) (hD : 1 ≤ D) (N : ℕ) :
    (sparseSet B D N).card = N := by
  unfold sparseSet
  rw [Finset.card_image_of_injective _ (sparsePt_strictMono hB hD).injective, Finset.card_range]

lemma mem_sparseSet_iff {B D N : ℕ} {x : ℝ} :
    x ∈ sparseSet B D N ↔ ∃ i : Fin N, x = sparsePt B D i.val := by
  unfold sparseSet
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨i.val, i.isLt, rfl⟩

/-- Geometric sum bound in base `b ≥ 2`: `∑_{t < m} (b - 1) * b^t < b^m`. -/
lemma geom_sum_lt {b : ℕ} (hb : 2 ≤ b) :
    ∀ m : ℕ, ∑ t ∈ Finset.range m, (b - 1) * b ^ t < b ^ m
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, pow_succ']
    have ih := geom_sum_lt hb m
    have hmul : (b - 1) * b ^ m + b ^ m = b * b ^ m := by
      have : b - 1 + 1 = b := by omega
      calc (b - 1) * b ^ m + b ^ m = (b - 1 + 1) * b ^ m := by ring
        _ = b * b ^ m := by rw [this]
    omega

/-- Comparing two base-`b` digit expansions by their largest differing position. -/
lemma base_lt_of_max_diff {b : ℕ} (hb : 2 ≤ b) (U : Finset ℕ) (a a' : ℕ → ℕ)
    (ha : ∀ u ∈ U, a u < b)
    {umax : ℕ} (humax : umax ∈ U) (hlt : a umax < a' umax)
    (hgt : ∀ u ∈ U, umax < u → a u = a' u) :
    ∑ u ∈ U, a u * b ^ u < ∑ u ∈ U, a' u * b ^ u := by
  let Ult := U.filter (· < umax)
  let Uge := U.filter (fun u => ¬ u < umax)
  have hsplit : ∀ f : ℕ → ℕ, ∑ u ∈ U, f u = ∑ u ∈ Ult, f u + ∑ u ∈ Uge, f u := by
    intro f; exact (Finset.sum_filter_add_sum_filter_not U (· < umax) f).symm
  have hUge_mem : umax ∈ Uge := Finset.mem_filter.mpr ⟨humax, lt_irrefl umax⟩
  let Ugt := Uge.erase umax
  have hsplit_ge : ∀ f : ℕ → ℕ, ∑ u ∈ Uge, f u = f umax + ∑ u ∈ Ugt, f u := by
    intro f; exact (Finset.add_sum_erase Uge f hUge_mem).symm
  have hUgt_eq : ∑ u ∈ Ugt, a u * b ^ u = ∑ u ∈ Ugt, a' u * b ^ u := by
    apply Finset.sum_congr rfl
    intro u hu
    have h1 := Finset.mem_erase.mp hu
    have h2 := Finset.mem_filter.mp h1.2
    have hlt_u : umax < u := lt_of_le_of_ne (not_lt.mp h2.2) (Ne.symm h1.1)
    rw [hgt u h2.1 hlt_u]
  have hUlt_lt : ∑ u ∈ Ult, a u * b ^ u < b ^ umax := by
    calc ∑ u ∈ Ult, a u * b ^ u
        ≤ ∑ u ∈ Ult, (b - 1) * b ^ u := by
          apply Finset.sum_le_sum
          intro u hu
          have := ha u (Finset.mem_filter.mp hu).1
          exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ ∑ t ∈ Finset.range umax, (b - 1) * b ^ t := by
          apply Finset.sum_le_sum_of_subset
          intro u hu
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hu).2
      _ < b ^ umax := geom_sum_lt hb umax
  have hstep : a umax * b ^ umax + b ^ umax ≤ a' umax * b ^ umax := by
    calc a umax * b ^ umax + b ^ umax = (a umax + 1) * b ^ umax := by ring
      _ ≤ a' umax * b ^ umax := Nat.mul_le_mul_right _ (by omega)
  rw [hsplit (fun u => a u * b ^ u), hsplit_ge (fun u => a u * b ^ u),
      hsplit (fun u => a' u * b ^ u), hsplit_ge (fun u => a' u * b ^ u), hUgt_eq]
  omega

/-- Two index tuples `idx₁, idx₂ : Fin k → ℕ` have the same weak order type. -/
def SameOrder {k : ℕ} (idx₁ idx₂ : Fin k → ℕ) : Prop :=
  ∀ r s : Fin k, idx₁ r ≤ idx₁ s ↔ idx₂ r ≤ idx₂ s

lemma sameOrder_eq_iff {k : ℕ} {idx₁ idx₂ : Fin k → ℕ} (h : SameOrder idx₁ idx₂) (r s : Fin k) :
    idx₁ r = idx₁ s ↔ idx₂ r = idx₂ s := by
  rw [le_antisymm_iff, le_antisymm_iff, h r s, h s r]

lemma sameOrder_lt_iff {k : ℕ} {idx₁ idx₂ : Fin k → ℕ} (h : SameOrder idx₁ idx₂) (r s : Fin k) :
    idx₁ r < idx₁ s ↔ idx₂ r < idx₂ s := by
  rw [← not_le, ← not_le, h s r]

/-- Total `B`-exponent of monomial `α` evaluated at `sparsePt B D ∘ idx`. -/
def sparseExp {k : ℕ} (D : ℕ) (idx : Fin k → ℕ) (α : Fin k →₀ ℕ) : ℕ :=
  ∑ r : Fin k, α r * (D + 1) ^ (idx r)

/-- Grouped base-`(D + 1)` digit of `α` at value `u`. -/
def digitSum {k : ℕ} (idx : Fin k → ℕ) (α : Fin k →₀ ℕ) (u : ℕ) : ℕ :=
  ∑ r ∈ Finset.univ.filter (fun r => idx r = u), α r

lemma sparseExp_eq_sum_digits {k : ℕ} (D : ℕ) (idx : Fin k → ℕ) (α : Fin k →₀ ℕ) :
    sparseExp D idx α = ∑ u ∈ Finset.univ.image idx, digitSum idx α u * (D + 1) ^ u := by
  unfold sparseExp digitSum
  rw [← Finset.sum_fiberwise_of_maps_to (g := idx) (t := Finset.univ.image idx)
    (fun r _ => Finset.mem_image_of_mem idx (Finset.mem_univ r))]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r hr
  rw [(Finset.mem_filter.mp hr).2]

lemma digitSum_lt {k : ℕ} {D : ℕ} (idx : Fin k → ℕ) {α : Fin k →₀ ℕ}
    (hdeg : ∑ r : Fin k, α r ≤ D) (u : ℕ) :
    digitSum idx α u < D + 1 := by
  have hle : digitSum idx α u ≤ ∑ r : Fin k, α r :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  omega

lemma digitSum_eq_of_sameOrder {k : ℕ} {idx₁ idx₂ : Fin k → ℕ} (hord : SameOrder idx₁ idx₂)
    (α : Fin k →₀ ℕ) (r : Fin k) :
    digitSum idx₁ α (idx₁ r) = digitSum idx₂ α (idx₂ r) := by
  unfold digitSum
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact sameOrder_eq_iff hord s r

lemma sparseExp_lt_iff_of_sameOrder {k : ℕ} {D₁ D₂ : ℕ} (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂)
    {idx₁ idx₂ : Fin k → ℕ} (hord : SameOrder idx₁ idx₂)
    {α β : Fin k →₀ ℕ}
    (hα₁ : ∑ r : Fin k, α r ≤ D₁) (hβ₁ : ∑ r : Fin k, β r ≤ D₁)
    (hα₂ : ∑ r : Fin k, α r ≤ D₂) (hβ₂ : ∑ r : Fin k, β r ≤ D₂) :
    sparseExp D₁ idx₁ α < sparseExp D₁ idx₁ β ↔ sparseExp D₂ idx₂ α < sparseExp D₂ idx₂ β := by
  by_cases hdiff : ∃ r : Fin k, digitSum idx₁ α (idx₁ r) ≠ digitSum idx₁ β (idx₁ r)
  · let U₁ := Finset.univ.image idx₁
    let U₂ := Finset.univ.image idx₂
    let diff₁ := U₁.filter (fun u => digitSum idx₁ α u ≠ digitSum idx₁ β u)
    have hdiff₁_ne : diff₁.Nonempty := by
      obtain ⟨r, hr⟩ := hdiff
      exact ⟨idx₁ r, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem idx₁ (Finset.mem_univ r), hr⟩⟩
    set umax := diff₁.max' hdiff₁_ne with humax_def
    have humax_mem := Finset.mem_filter.mp (diff₁.max'_mem hdiff₁_ne)
    obtain ⟨rmax, _, hrmax⟩ := Finset.mem_image.mp humax_mem.1
    rw [← humax_def] at hrmax humax_mem
    have hgt₁ : ∀ u ∈ U₁, umax < u → digitSum idx₁ α u = digitSum idx₁ β u := by
      intro u hu hlt
      by_contra hne
      have hle := Finset.le_max' diff₁ u (Finset.mem_filter.mpr ⟨hu, hne⟩)
      omega
    have hgt₂ : ∀ v ∈ U₂, idx₂ rmax < v → digitSum idx₂ α v = digitSum idx₂ β v := by
      intro v hv hlt
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv
      have h1 : umax < idx₁ r := by
        rw [← hrmax]
        exact (sameOrder_lt_iff hord rmax r).mpr hlt
      have heq := hgt₁ (idx₁ r) (Finset.mem_image_of_mem idx₁ (Finset.mem_univ r)) h1
      rwa [digitSum_eq_of_sameOrder hord α r, digitSum_eq_of_sameOrder hord β r] at heq
    have hda : digitSum idx₁ α umax = digitSum idx₂ α (idx₂ rmax) := by
      rw [← hrmax]; exact digitSum_eq_of_sameOrder hord α rmax
    have hdb : digitSum idx₁ β umax = digitSum idx₂ β (idx₂ rmax) := by
      rw [← hrmax]; exact digitSum_eq_of_sameOrder hord β rmax
    have hne_max : digitSum idx₁ α umax ≠ digitSum idx₁ β umax := humax_mem.2
    rw [sparseExp_eq_sum_digits D₁ idx₁ α, sparseExp_eq_sum_digits D₁ idx₁ β,
        sparseExp_eq_sum_digits D₂ idx₂ α, sparseExp_eq_sum_digits D₂ idx₂ β]
    rcases lt_or_gt_of_ne hne_max with hlt | hgt
    · have h1 := base_lt_of_max_diff (b := D₁ + 1) (by omega) U₁ (digitSum idx₁ α) (digitSum idx₁ β)
        (fun u _ => digitSum_lt idx₁ hα₁ u) humax_mem.1 hlt hgt₁
      have h2 := base_lt_of_max_diff (b := D₂ + 1) (by omega) U₂ (digitSum idx₂ α) (digitSum idx₂ β)
        (fun v _ => digitSum_lt idx₂ hα₂ v) (Finset.mem_image_of_mem idx₂ (Finset.mem_univ rmax))
        (by rwa [← hda, ← hdb]) hgt₂
      exact iff_of_true h1 h2
    · have h1 := base_lt_of_max_diff (b := D₁ + 1) (by omega) U₁ (digitSum idx₁ β) (digitSum idx₁ α)
        (fun u _ => digitSum_lt idx₁ hβ₁ u) humax_mem.1 hgt (fun u hu h => (hgt₁ u hu h).symm)
      have h2 := base_lt_of_max_diff (b := D₂ + 1) (by omega) U₂ (digitSum idx₂ β) (digitSum idx₂ α)
        (fun v _ => digitSum_lt idx₂ hβ₂ v) (Finset.mem_image_of_mem idx₂ (Finset.mem_univ rmax))
        (by rwa [← hda, ← hdb]) (fun v hv h => (hgt₂ v hv h).symm)
      exact iff_of_false (not_lt_of_gt h1) (not_lt_of_gt h2)
  · push Not at hdiff
    have heq₁ : sparseExp D₁ idx₁ α = sparseExp D₁ idx₁ β := by
      rw [sparseExp_eq_sum_digits D₁ idx₁ α, sparseExp_eq_sum_digits D₁ idx₁ β]
      apply Finset.sum_congr rfl
      intro u hu
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hu
      rw [hdiff r]
    have heq₂ : sparseExp D₂ idx₂ α = sparseExp D₂ idx₂ β := by
      rw [sparseExp_eq_sum_digits D₂ idx₂ α, sparseExp_eq_sum_digits D₂ idx₂ β]
      apply Finset.sum_congr rfl
      intro v hv
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv
      rw [← digitSum_eq_of_sameOrder hord α r, ← digitSum_eq_of_sameOrder hord β r, hdiff r]
    rw [heq₁, heq₂]
    simp

lemma sparseExp_eq_iff_of_sameOrder {k : ℕ} {D₁ D₂ : ℕ} (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂)
    {idx₁ idx₂ : Fin k → ℕ} (hord : SameOrder idx₁ idx₂)
    {α β : Fin k →₀ ℕ}
    (hα₁ : ∑ r : Fin k, α r ≤ D₁) (hβ₁ : ∑ r : Fin k, β r ≤ D₁)
    (hα₂ : ∑ r : Fin k, α r ≤ D₂) (hβ₂ : ∑ r : Fin k, β r ≤ D₂) :
    sparseExp D₁ idx₁ α = sparseExp D₁ idx₁ β ↔ sparseExp D₂ idx₂ α = sparseExp D₂ idx₂ β := by
  have hlt1 := sparseExp_lt_iff_of_sameOrder hD₁ hD₂ hord hα₁ hβ₁ hα₂ hβ₂
  have hlt2 := sparseExp_lt_iff_of_sameOrder hD₁ hD₂ hord hβ₁ hα₁ hβ₂ hα₂
  constructor <;> intro h <;> omega

/-! ### Polynomial sign invariance on sparse sets -/

/-- Total degree bound of `p : MvPolynomial (Fin k) ℤ`. -/
def polyDeg {k : ℕ} (p : MvPolynomial (Fin k) ℤ) : ℕ :=
  p.support.sup (fun α => ∑ r : Fin k, α r)

/-- Sum of absolute values of coefficients of `p : MvPolynomial (Fin k) ℤ`. -/
def polyNorm {k : ℕ} (p : MvPolynomial (Fin k) ℤ) : ℕ :=
  ∑ α ∈ p.support, Int.natAbs (p.coeff α)

lemma aeval_sparse_eq_sum {k : ℕ} (B D : ℕ) (idx : Fin k → ℕ) (p : MvPolynomial (Fin k) ℤ) :
    MvPolynomial.aeval (fun r => sparsePt B D (idx r)) p =
      ∑ α ∈ p.support, ((p.coeff α : ℤ) : ℝ) * (B : ℝ) ^ (sparseExp D idx α) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  apply Finset.sum_congr rfl
  intro α _
  simp only [algebraMap_int_eq, eq_intCast]
  congr 1
  unfold sparsePt sparseExp
  have hprod : ∏ r : Fin k, ((B : ℝ) ^ ((D + 1) ^ (idx r))) ^ (α r) =
      ∏ r : Fin k, (B : ℝ) ^ (α r * (D + 1) ^ (idx r)) := by
    apply Finset.prod_congr rfl
    intro r _
    rw [← pow_mul, mul_comm]
  rw [hprod, Finset.prod_pow_eq_pow_sum]

/-- Leading grouped coefficient sum determines `rsign` on sparse sets. -/
lemma rsign_sum_grouped_pow {B : ℕ} (hB : 2 ≤ B) (Es : Finset ℕ) (c : ℕ → ℤ)
    (hnorm : ∑ E ∈ Es, Int.natAbs (c E) < B)
    {Emax : ℕ} (hEmax : Emax ∈ Es) (hcmax : c Emax ≠ 0)
    (hgt : ∀ E ∈ Es, Emax < E → c E = 0) :
    rsign (∑ E ∈ Es, (c E : ℝ) * (B : ℝ) ^ E) = rsign (c Emax : ℝ) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by positivity
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
  let Elt := Es.filter (· < Emax)
  let Ege := Es.filter (fun E => ¬ E < Emax)
  have hsplit : ∑ E ∈ Es, (c E : ℝ) * (B : ℝ) ^ E =
      (c Emax : ℝ) * (B : ℝ) ^ Emax + ∑ E ∈ Elt, (c E : ℝ) * (B : ℝ) ^ E := by
    rw [← Finset.sum_filter_add_sum_filter_not Es (· < Emax)]
    have hEge : ∑ E ∈ Ege, (c E : ℝ) * (B : ℝ) ^ E = (c Emax : ℝ) * (B : ℝ) ^ Emax := by
      have hmem : Emax ∈ Ege := Finset.mem_filter.mpr ⟨hEmax, lt_irrefl Emax⟩
      rw [← Finset.add_sum_erase Ege _ hmem]
      have hrest : ∑ E ∈ Ege.erase Emax, (c E : ℝ) * (B : ℝ) ^ E = 0 := by
        apply Finset.sum_eq_zero
        intro E hE
        have h1 := Finset.mem_erase.mp hE
        have h2 := Finset.mem_filter.mp h1.2
        have hlt : Emax < E := lt_of_le_of_ne (not_lt.mp h2.2) (Ne.symm h1.1)
        simp [hgt E h2.1 hlt]
      rw [hrest, add_zero]
    rw [hEge, add_comm]
  have htail : |∑ E ∈ Elt, (c E : ℝ) * (B : ℝ) ^ E| < (B : ℝ) ^ Emax := by
    by_cases hE0 : Emax = 0
    · have hElt_emp : Elt = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro E hE
        have := (Finset.mem_filter.mp hE).2
        omega
      rw [hElt_emp, Finset.sum_empty, abs_zero, hE0, pow_zero]
      norm_num
    · have hsum_lt : (∑ E ∈ Elt, |(c E : ℝ)|) < (B : ℝ) := by
        have h1 : ∑ E ∈ Elt, Int.natAbs (c E) ≤ ∑ E ∈ Es, Int.natAbs (c E) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        have h2 : ∑ E ∈ Elt, Int.natAbs (c E) < B := lt_of_le_of_lt h1 hnorm
        have hcast : (∑ E ∈ Elt, |(c E : ℝ)|) = ((∑ E ∈ Elt, Int.natAbs (c E) : ℕ) : ℝ) := by
          rw [Nat.cast_sum]
          apply Finset.sum_congr rfl
          intro E _
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        rw [hcast]
        exact_mod_cast h2
      calc |∑ E ∈ Elt, (c E : ℝ) * (B : ℝ) ^ E|
          ≤ ∑ E ∈ Elt, |(c E : ℝ) * (B : ℝ) ^ E| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ E ∈ Elt, |(c E : ℝ)| * (B : ℝ) ^ E := by
            apply Finset.sum_congr rfl; intro E _
            rw [abs_mul, abs_of_pos (pow_pos hBpos E)]
        _ ≤ ∑ E ∈ Elt, |(c E : ℝ)| * (B : ℝ) ^ (Emax - 1) := by
            apply Finset.sum_le_sum; intro E hE
            have hEle : E ≤ Emax - 1 := by have := (Finset.mem_filter.mp hE).2; omega
            exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB1 hEle) (abs_nonneg _)
        _ = (∑ E ∈ Elt, |(c E : ℝ)|) * (B : ℝ) ^ (Emax - 1) := (Finset.sum_mul _ _ _).symm
        _ < (B : ℝ) * (B : ℝ) ^ (Emax - 1) :=
            mul_lt_mul_of_pos_right hsum_lt (pow_pos hBpos _)
        _ = (B : ℝ) ^ Emax := by
            rw [← pow_succ', show Emax - 1 + 1 = Emax by omega]
  rw [hsplit]
  have habs_tail := abs_lt.mp htail
  have hBpow : (0 : ℝ) < (B : ℝ) ^ Emax := pow_pos hBpos Emax
  rcases lt_or_gt_of_ne hcmax with hneg | hpos
  · have hcle : (c Emax : ℝ) ≤ -1 := by exact_mod_cast (show c Emax ≤ -1 by omega)
    have hlead : (c Emax : ℝ) * (B : ℝ) ^ Emax ≤ -(B : ℝ) ^ Emax := by nlinarith
    have htot : (c Emax : ℝ) * (B : ℝ) ^ Emax + ∑ E ∈ Elt, (c E : ℝ) * (B : ℝ) ^ E < 0 := by linarith
    have hcR : (c Emax : ℝ) < 0 := by exact_mod_cast hneg
    rw [rsign_neg_iff.mpr htot, rsign_neg_iff.mpr hcR]
  · have hcge : (1 : ℝ) ≤ (c Emax : ℝ) := by exact_mod_cast (show 1 ≤ c Emax by omega)
    have hlead : (B : ℝ) ^ Emax ≤ (c Emax : ℝ) * (B : ℝ) ^ Emax := by nlinarith
    have htot : 0 < (c Emax : ℝ) * (B : ℝ) ^ Emax + ∑ E ∈ Elt, (c E : ℝ) * (B : ℝ) ^ E := by linarith
    have hcR : (0 : ℝ) < (c Emax : ℝ) := by exact_mod_cast hpos
    rw [rsign_pos_iff.mpr htot, rsign_pos_iff.mpr hcR]

/-- Fundamental sparse-set sign invariance theorem: once `D ≥ polyDeg p` and `B > polyNorm p`,
the sign of `p` evaluated at `sparsePt B D ∘ idx` depends ONLY on the order type of `idx`
(and is independent of `B` and `D`). -/
theorem rsign_sparse_indep {k : ℕ} (p : MvPolynomial (Fin k) ℤ)
    {B₁ B₂ D₁ D₂ : ℕ} (hB₁ : 2 ≤ B₁) (hB₂ : 2 ≤ B₂) (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂)
    (hdeg₁ : polyDeg p ≤ D₁) (hdeg₂ : polyDeg p ≤ D₂)
    (hnorm₁ : polyNorm p < B₁) (hnorm₂ : polyNorm p < B₂)
    {idx₁ idx₂ : Fin k → ℕ} (hord : SameOrder idx₁ idx₂) :
    rsign (MvPolynomial.aeval (fun r => sparsePt B₁ D₁ (idx₁ r)) p) =
    rsign (MvPolynomial.aeval (fun r => sparsePt B₂ D₂ (idx₂ r)) p) := by
  let Es₁ := p.support.image (sparseExp D₁ idx₁)
  let Es₂ := p.support.image (sparseExp D₂ idx₂)
  let c₁ : ℕ → ℤ := fun E => ∑ α ∈ p.support.filter (fun α => sparseExp D₁ idx₁ α = E), p.coeff α
  let c₂ : ℕ → ℤ := fun E => ∑ α ∈ p.support.filter (fun α => sparseExp D₂ idx₂ α = E), p.coeff α
  have hgroup : ∀ (B D : ℕ) (idx : Fin k → ℕ),
      MvPolynomial.aeval (fun r => sparsePt B D (idx r)) p =
        ∑ E ∈ p.support.image (sparseExp D idx),
          ((∑ α ∈ p.support.filter (fun α => sparseExp D idx α = E), p.coeff α : ℤ) : ℝ) * (B : ℝ) ^ E := by
    intro B D idx
    rw [aeval_sparse_eq_sum, ← Finset.sum_fiberwise_of_maps_to (g := sparseExp D idx)
      (t := p.support.image (sparseExp D idx)) (fun α hα => Finset.mem_image_of_mem _ hα)]
    apply Finset.sum_congr rfl
    intro E _
    rw [Int.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro α hα
    rw [(Finset.mem_filter.mp hα).2]
  have hα_deg : ∀ α ∈ p.support, ∑ r : Fin k, α r ≤ D₁ ∧ ∑ r : Fin k, α r ≤ D₂ := by
    intro α hα
    have hle : ∑ r : Fin k, α r ≤ polyDeg p := Finset.le_sup (f := fun β => ∑ r : Fin k, β r) hα
    exact ⟨le_trans hle hdeg₁, le_trans hle hdeg₂⟩
  have hcoeff_eq : ∀ α ∈ p.support, c₁ (sparseExp D₁ idx₁ α) = c₂ (sparseExp D₂ idx₂ α) := by
    intro α hα
    dsimp only [c₁, c₂]
    congr 1
    ext β
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hβ, heq⟩
      refine ⟨hβ, (sparseExp_eq_iff_of_sameOrder hD₁ hD₂ hord
        (hα_deg β hβ).1 (hα_deg α hα).1 (hα_deg β hβ).2 (hα_deg α hα).2).mp heq⟩
    · rintro ⟨hβ, heq⟩
      refine ⟨hβ, (sparseExp_eq_iff_of_sameOrder hD₁ hD₂ hord
        (hα_deg β hβ).1 (hα_deg α hα).1 (hα_deg β hβ).2 (hα_deg α hα).2).mpr heq⟩
  have hnatAbs_sum_le : ∀ (s : Finset (Fin k →₀ ℕ)) (f : (Fin k →₀ ℕ) → ℤ),
      Int.natAbs (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Int.natAbs (f i) := by
    intro s f
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a t ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
  have hnorm_grp : ∀ (D : ℕ) (idx : Fin k → ℕ),
      ∑ E ∈ p.support.image (sparseExp D idx),
        Int.natAbs (∑ α ∈ p.support.filter (fun α => sparseExp D idx α = E), p.coeff α) ≤ polyNorm p := by
    intro D idx
    calc ∑ E ∈ p.support.image (sparseExp D idx),
            Int.natAbs (∑ α ∈ p.support.filter (fun α => sparseExp D idx α = E), p.coeff α)
        ≤ ∑ E ∈ p.support.image (sparseExp D idx),
            ∑ α ∈ p.support.filter (fun α => sparseExp D idx α = E), Int.natAbs (p.coeff α) := by
          apply Finset.sum_le_sum; intro E _
          exact hnatAbs_sum_le _ _
      _ = polyNorm p :=
          Finset.sum_fiberwise_of_maps_to (fun α hα => Finset.mem_image_of_mem _ hα) _
  rw [hgroup B₁ D₁ idx₁, hgroup B₂ D₂ idx₂]
  by_cases hnz : ∃ E ∈ Es₁, c₁ E ≠ 0
  · let NZ₁ := Es₁.filter (fun E => c₁ E ≠ 0)
    have hNZ₁ : NZ₁.Nonempty := by
      obtain ⟨E, hE, hc⟩ := hnz
      exact ⟨E, Finset.mem_filter.mpr ⟨hE, hc⟩⟩
    set Emax₁ := NZ₁.max' hNZ₁ with hEmax₁_def
    have hEmax₁_mem := Finset.mem_filter.mp (NZ₁.max'_mem hNZ₁)
    obtain ⟨αmax, hαmax, hEmax₁_eq⟩ := Finset.mem_image.mp hEmax₁_mem.1
    rw [← hEmax₁_def] at hEmax₁_eq hEmax₁_mem
    let Emax₂ := sparseExp D₂ idx₂ αmax
    have hEmax₂_mem : Emax₂ ∈ Es₂ := Finset.mem_image_of_mem _ hαmax
    have hc_same : c₁ Emax₁ = c₂ Emax₂ := by
      rw [← hEmax₁_eq]; exact hcoeff_eq αmax hαmax
    have hgt₁ : ∀ E ∈ Es₁, Emax₁ < E → c₁ E = 0 := by
      intro E hE hlt
      by_contra hne
      have hle := Finset.le_max' NZ₁ E (Finset.mem_filter.mpr ⟨hE, hne⟩)
      omega
    have hgt₂ : ∀ E ∈ Es₂, Emax₂ < E → c₂ E = 0 := by
      intro E hE hlt
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hE
      have hlt₁ : Emax₁ < sparseExp D₁ idx₁ β := by
        rw [← hEmax₁_eq]
        exact (sparseExp_lt_iff_of_sameOrder hD₁ hD₂ hord
          (hα_deg αmax hαmax).1 (hα_deg β hβ).1 (hα_deg αmax hαmax).2 (hα_deg β hβ).2).mpr hlt
      rw [← hcoeff_eq β hβ]
      exact hgt₁ (sparseExp D₁ idx₁ β) (Finset.mem_image_of_mem _ hβ) hlt₁
    rw [rsign_sum_grouped_pow hB₁ Es₁ c₁ (lt_of_le_of_lt (hnorm_grp D₁ idx₁) hnorm₁)
          hEmax₁_mem.1 hEmax₁_mem.2 hgt₁,
        rsign_sum_grouped_pow hB₂ Es₂ c₂ (lt_of_le_of_lt (hnorm_grp D₂ idx₂) hnorm₂)
          hEmax₂_mem (hc_same ▸ hEmax₁_mem.2) hgt₂, hc_same]
  · push Not at hnz
    have hsum₁ : ∑ E ∈ Es₁, (c₁ E : ℝ) * (B₁ : ℝ) ^ E = 0 := by
      apply Finset.sum_eq_zero; intro E hE; simp [hnz E hE]
    have hsum₂ : ∑ E ∈ Es₂, (c₂ E : ℝ) * (B₂ : ℝ) ^ E = 0 := by
      apply Finset.sum_eq_zero; intro E hE
      obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hE
      have hc0 : c₁ (sparseExp D₁ idx₁ α) = 0 := hnz _ (Finset.mem_image_of_mem _ hα)
      rw [← hcoeff_eq α hα, hc0]; simp
    rw [hsum₁, hsum₂]

/-! ### Pure linear-order formulas and collapse of `ADFormula` -/

/-- First-order formulas in the pure linear order language `{≤}` with `k` free variables. -/
inductive OrdFormula : ℕ → Type
  | le {k : ℕ} (i j : Fin k) : OrdFormula k
  | falsum {k : ℕ} : OrdFormula k
  | imp {k : ℕ} (φ ψ : OrdFormula k) : OrdFormula k
  | ex {k : ℕ} (φ : OrdFormula (k + 1)) : OrdFormula k

/-- Evaluation of `OrdFormula k` on `Fin N`. -/
def OrdFormula.eval {k : ℕ} (N : ℕ) : OrdFormula k → (Fin k → Fin N) → Prop
  | .le i j => fun f => f i ≤ f j
  | .falsum => fun _ => False
  | .imp φ ψ => fun f => φ.eval N f → ψ.eval N f
  | .ex φ => fun f => ∃ a : Fin N, φ.eval N (Fin.cons a f)

/-- Quantifier depth of an `OrdFormula`. -/
def OrdFormula.qdepth {k : ℕ} : OrdFormula k → ℕ
  | .le _ _ => 0
  | .falsum => 0
  | .imp φ ψ => max φ.qdepth ψ.qdepth
  | .ex φ => φ.qdepth + 1

def OrdFormula.not {k : ℕ} (φ : OrdFormula k) : OrdFormula k := .imp φ .falsum
def OrdFormula.verum {k : ℕ} : OrdFormula k := OrdFormula.not .falsum
def OrdFormula.or {k : ℕ} (φ ψ : OrdFormula k) : OrdFormula k := .imp (OrdFormula.not φ) ψ
def OrdFormula.and {k : ℕ} (φ ψ : OrdFormula k) : OrdFormula k :=
  OrdFormula.not (.imp φ (OrdFormula.not ψ))

def OrdFormula.listAnd {k : ℕ} : List (OrdFormula k) → OrdFormula k
  | [] => OrdFormula.verum
  | φ :: t => OrdFormula.and φ (OrdFormula.listAnd t)

def OrdFormula.listOr {k : ℕ} : List (OrdFormula k) → OrdFormula k
  | [] => .falsum
  | φ :: t => OrdFormula.or φ (OrdFormula.listOr t)

lemma OrdFormula.eval_not {k : ℕ} (N : ℕ) (φ : OrdFormula k) (f : Fin k → Fin N) :
    (OrdFormula.not φ).eval N f ↔ ¬ φ.eval N f := Iff.rfl

lemma OrdFormula.eval_verum {k : ℕ} (N : ℕ) (f : Fin k → Fin N) :
    OrdFormula.verum.eval N f ↔ True := by simp [OrdFormula.verum, OrdFormula.not, OrdFormula.eval]

lemma OrdFormula.eval_or {k : ℕ} (N : ℕ) (φ ψ : OrdFormula k) (f : Fin k → Fin N) :
    (OrdFormula.or φ ψ).eval N f ↔ φ.eval N f ∨ ψ.eval N f := by
  simp only [OrdFormula.or, OrdFormula.eval, OrdFormula.eval_not]; tauto

lemma OrdFormula.eval_and {k : ℕ} (N : ℕ) (φ ψ : OrdFormula k) (f : Fin k → Fin N) :
    (OrdFormula.and φ ψ).eval N f ↔ φ.eval N f ∧ ψ.eval N f := by
  simp only [OrdFormula.and, OrdFormula.eval, OrdFormula.eval_not]; tauto

lemma OrdFormula.eval_listAnd {k : ℕ} (N : ℕ) (L : List (OrdFormula k)) (f : Fin k → Fin N) :
    (OrdFormula.listAnd L).eval N f ↔ ∀ φ ∈ L, φ.eval N f := by
  induction L with
  | nil => simp [OrdFormula.listAnd, OrdFormula.eval_verum]
  | cons φ t ih => simp [OrdFormula.listAnd, OrdFormula.eval_and, ih]

lemma OrdFormula.eval_listOr {k : ℕ} (N : ℕ) (L : List (OrdFormula k)) (f : Fin k → Fin N) :
    (OrdFormula.listOr L).eval N f ↔ ∃ φ ∈ L, φ.eval N f := by
  induction L with
  | nil => simp [OrdFormula.listOr, OrdFormula.eval]
  | cons φ t ih => simp [OrdFormula.listOr, OrdFormula.eval_or, ih]

/-- Formula specifying an exact Boolean weak-order pattern `pat : Fin k → Fin k → Bool`. -/
def ordPattern {k : ℕ} (pat : Fin k → Fin k → Bool) : OrdFormula k :=
  OrdFormula.listAnd ((List.finRange k).flatMap fun r =>
    (List.finRange k).map fun s =>
      if pat r s then OrdFormula.le r s else OrdFormula.not (OrdFormula.le r s))

lemma eval_ordPattern {k : ℕ} (N : ℕ) (pat : Fin k → Fin k → Bool) (f : Fin k → Fin N) :
    (ordPattern pat).eval N f ↔ ∀ r s : Fin k, (f r ≤ f s) ↔ pat r s = true := by
  unfold ordPattern
  rw [OrdFormula.eval_listAnd]
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  constructor
  · intro h r s
    have hrs := h _ ⟨r, s, rfl⟩
    cases hp : pat r s with
    | true => simp [hp, OrdFormula.eval] at hrs ⊢; exact hrs
    | false => simp [hp, OrdFormula.eval_not, OrdFormula.eval] at hrs ⊢; exact hrs
  · rintro h _ ⟨r, s, rfl⟩
    cases hp : pat r s with
    | true => simp [OrdFormula.eval]; exact (h r s).mpr hp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, OrdFormula.eval_not, OrdFormula.eval]
      intro hle; exact Bool.false_ne_true (hp ▸ (h r s).mp hle)

/-- Collapse of any `ADFormula k` to an `OrdFormula k` on `sparseSet B D N` for sufficiently
large `B, D`. -/
theorem ADFormula.collapse_to_order :
    ∀ {k : ℕ} (ad : ADFormula k),
      ∃ (B₀ D₀ : ℕ) (τ : OrdFormula k),
        2 ≤ B₀ ∧ 1 ≤ D₀ ∧
        ∀ (B D N : ℕ), B₀ ≤ B → D₀ ≤ D → ∀ f : Fin k → Fin N,
          ad.eval (sparseSet B D N) (fun r => sparsePt B D (f r).val) ↔ τ.eval N f := by
  intro k ad
  induction ad with
  | @atom k P hP =>
    obtain ⟨G, hG⟩ := hP
    let D₀ : ℕ := max 1 (G.sup polyDeg)
    let B₀ : ℕ := max 2 (1 + G.sup polyNorm)
    have hB₀ : 2 ≤ B₀ := le_max_left _ _
    have hD₀ : 1 ≤ D₀ := le_max_left _ _
    let allPats : List (Fin k → Fin k → Bool) := (Finset.univ : Finset (Fin k → Fin k → Bool)).toList
    let goodPats : List (Fin k → Fin k → Bool) :=
      allPats.filter (fun pat =>
        @decide (∃ idx : Fin k → ℕ,
          (∀ r s : Fin k, idx r ≤ idx s ↔ pat r s = true) ∧
          P (fun r => sparsePt B₀ D₀ (idx r))) (Classical.propDecidable _))
    refine ⟨B₀, D₀, OrdFormula.listOr (goodPats.map ordPattern), hB₀, hD₀, ?_⟩
    intro B D N hB hD f
    dsimp only [ADFormula.eval]
    rw [OrdFormula.eval_listOr]
    simp only [List.mem_map, goodPats, List.mem_filter, allPats, Finset.mem_toList, Finset.mem_univ,
      true_and, decide_eq_true_eq]
    have hSameSign : ∀ (idx₁ idx₂ : Fin k → ℕ), SameOrder idx₁ idx₂ →
        SameSigns G (fun r => sparsePt B D (idx₁ r)) (fun r => sparsePt B₀ D₀ (idx₂ r)) := by
      intro idx₁ idx₂ hord p hpG
      have hdp : polyDeg p ≤ D₀ := le_trans (Finset.le_sup (f := polyDeg) hpG) (le_max_right _ _)
      have hnp : polyNorm p < B₀ := by
        have h1 : polyNorm p ≤ G.sup polyNorm := Finset.le_sup (f := polyNorm) hpG
        have h2 : 1 + G.sup polyNorm ≤ B₀ := le_max_right _ _
        omega
      exact rsign_sparse_indep p (le_trans hB₀ hB) hB₀ (le_trans hD₀ hD) hD₀
        (le_trans hdp hD) hdp (lt_of_lt_of_le hnp hB) hnp hord
    constructor
    · intro hPf
      let pat : Fin k → Fin k → Bool := fun r s => decide (f r ≤ f s)
      refine ⟨ordPattern pat, ⟨pat, ?_, rfl⟩, (eval_ordPattern N pat f).mpr (fun r s => by simp [pat])⟩
      refine ⟨fun r => (f r).val, fun r s => by simp only [pat, decide_eq_true_eq, Fin.le_def], ?_⟩
      exact (hG _ _ (hSameSign (fun r => (f r).val) (fun r => (f r).val) (fun _ _ => Iff.rfl))).mp hPf
    · rintro ⟨_, ⟨pat, ⟨idx, hidx_pat, hPidx⟩, rfl⟩, hpatf⟩
      have hf_pat := (eval_ordPattern N pat f).mp hpatf
      have hord : SameOrder (fun r => (f r).val) idx := fun r s => by
        rw [← Fin.le_def, hf_pat r s, ← hidx_pat r s]
      exact (hG _ _ (hSameSign (fun r => (f r).val) idx hord)).mpr hPidx
  | imp φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨B₁, D₁, τ₁, hB₁, hD₁, h₁⟩ := ih₁
    obtain ⟨B₂, D₂, τ₂, hB₂, hD₂, h₂⟩ := ih₂
    refine ⟨max B₁ B₂, max D₁ D₂, .imp τ₁ τ₂, le_trans hB₁ (le_max_left _ _),
      le_trans hD₁ (le_max_left _ _), fun B D N hB hD f => ?_⟩
    exact imp_congr (h₁ B D N (le_trans (le_max_left _ _) hB) (le_trans (le_max_left _ _) hD) f)
      (h₂ B D N (le_trans (le_max_right _ _) hB) (le_trans (le_max_right _ _) hD) f)
  | exS φ₁ ih₁ =>
    obtain ⟨B₁, D₁, τ₁, hB₁, hD₁, h₁⟩ := ih₁
    refine ⟨B₁, D₁, .ex τ₁, hB₁, hD₁, fun B D N hB hD f => ?_⟩
    simp only [ADFormula.eval, OrdFormula.eval]
    constructor
    · rintro ⟨s, hs, hφ⟩
      obtain ⟨a, rfl⟩ := mem_sparseSet_iff.mp hs
      refine ⟨a, (h₁ B D N hB hD (Fin.cons a f)).mp ?_⟩
      have hvec : (fun r => sparsePt B D ((Fin.cons a f : Fin (_ + 1) → Fin N) r).val) =
          Fin.cons (sparsePt B D a.val) (fun r => sparsePt B D (f r).val) := by
        funext r
        cases r using Fin.cases with
        | zero => rfl
        | succ j => rfl
      rwa [hvec]
    · rintro ⟨a, hτ⟩
      refine ⟨sparsePt B D a.val, mem_sparseSet_iff.mpr ⟨a, rfl⟩, ?_⟩
      have hφ := (h₁ B D N hB hD (Fin.cons a f)).mpr hτ
      have hvec : (fun r => sparsePt B D ((Fin.cons a f : Fin (_ + 1) → Fin N) r).val) =
          Fin.cons (sparsePt B D a.val) (fun r => sparsePt B D (f r).val) := by
        funext r
        cases r using Fin.cases with
        | zero => rfl
        | succ j => rfl
      rwa [hvec] at hφ

/-! ### Finite linear-order Ehrenfeucht-Fraisse game -/

/-- Equality of natural numbers truncated at threshold `T`. -/
def TruncEq (T a b : ℕ) : Prop := (a < T ∨ b < T) → a = b

lemma truncEq_symm {T a b : ℕ} (h : TruncEq T a b) : TruncEq T b a :=
  fun hor => (h hor.symm).symm

lemma truncEq_mono {T₁ T₂ a b : ℕ} (hT : T₁ ≤ T₂) (h : TruncEq T₂ a b) : TruncEq T₁ a b :=
  fun hor => h (hor.imp (fun h1 => lt_of_lt_of_le h1 hT) (fun h2 => lt_of_lt_of_le h2 hT))

lemma truncEq_add {T a₁ b₁ a₂ b₂ : ℕ} (h₁ : TruncEq T a₁ b₁) (h₂ : TruncEq T a₂ b₂) :
    TruncEq T (a₁ + a₂) (b₁ + b₂) := by
  intro hor
  rcases hor with h | h
  · rw [h₁ (Or.inl (by omega)), h₂ (Or.inl (by omega))]
  · rw [h₁ (Or.inr (by omega)), h₂ (Or.inr (by omega))]

/-- `q`-round linear-order equivalence between tuples `f : Fin k → Fin N` and `g : Fin k → Fin M`. -/
structure OrdEquiv (q : ℕ) {N M k : ℕ} (f : Fin k → Fin N) (g : Fin k → Fin M) : Prop where
  posN : 0 < N
  posM : 0 < M
  len_eq : TruncEq (2 ^ q) (N - 1) (M - 1)
  ord_iff : ∀ i j : Fin k, (f i).val ≤ (f j).val ↔ (g i).val ≤ (g j).val
  left_eq : ∀ i : Fin k, TruncEq (2 ^ q) (f i).val (g i).val
  right_eq : ∀ i : Fin k, TruncEq (2 ^ q) (N - 1 - (f i).val) (M - 1 - (g i).val)
  gap_eq : ∀ i j : Fin k, (f i).val ≤ (f j).val →
    TruncEq (2 ^ q) ((f j).val - (f i).val) ((g j).val - (g i).val)

lemma OrdEquiv.symm {q N M k : ℕ} {f : Fin k → Fin N} {g : Fin k → Fin M}
    (h : OrdEquiv q f g) : OrdEquiv q g f :=
  { posN := h.posM
    posM := h.posN
    len_eq := truncEq_symm h.len_eq
    ord_iff := fun i j => (h.ord_iff i j).symm
    left_eq := fun i => truncEq_symm (h.left_eq i)
    right_eq := fun i => truncEq_symm (h.right_eq i)
    gap_eq := fun i j hij => truncEq_symm (h.gap_eq i j ((h.ord_iff i j).mpr hij)) }

/-- Helper: splitting an interval `[L1, R1]` vs `[L2, R2]` whose lengths satisfy `TruncEq (2^(q+1))`
at a point `a ∈ [L1, R1]`. -/
lemma split_interval_truncEq {q L₁ R₁ L₂ R₂ a : ℕ}
    (hLR₁ : L₁ ≤ R₁) (hLR₂ : L₂ ≤ R₂)
    (hlen : TruncEq (2 ^ (q + 1)) (R₁ - L₁) (R₂ - L₂))
    (haL : L₁ ≤ a) (haR : a ≤ R₁) :
    ∃ b : ℕ, L₂ ≤ b ∧ b ≤ R₂ ∧
      TruncEq (2 ^ q) (a - L₁) (b - L₂) ∧
      TruncEq (2 ^ q) (R₁ - a) (R₂ - b) := by
  have hpow : 2 ^ (q + 1) = 2 ^ q + 2 ^ q := by ring
  by_cases hL : a - L₁ < 2 ^ q
  · refine ⟨L₂ + (a - L₁), by omega, ?_, fun _ => by omega, ?_⟩
    · by_cases hsmall : R₁ - L₁ < 2 ^ (q + 1)
      · have := hlen (Or.inl hsmall); omega
      · have : ¬ R₂ - L₂ < 2 ^ (q + 1) := fun h2 => hsmall (hlen (Or.inr h2) ▸ h2)
        omega
    · intro hor
      by_cases hsmall : R₁ - L₁ < 2 ^ (q + 1)
      · have := hlen (Or.inl hsmall); omega
      · have h2 : ¬ R₂ - L₂ < 2 ^ (q + 1) := fun h2 => hsmall (hlen (Or.inr h2) ▸ h2)
        rcases hor with h1 | h2' <;> omega
  · by_cases hR : R₁ - a < 2 ^ q
    · refine ⟨R₂ - (R₁ - a), ?_, by omega, ?_, fun _ => ?_⟩
      · by_cases hsmall : R₁ - L₁ < 2 ^ (q + 1)
        · have := hlen (Or.inl hsmall); omega
        · have : ¬ R₂ - L₂ < 2 ^ (q + 1) := fun h2 => hsmall (hlen (Or.inr h2) ▸ h2)
          omega
      · intro hor
        by_cases hsmall : R₁ - L₁ < 2 ^ (q + 1)
        · have := hlen (Or.inl hsmall); omega
        · have h2 : ¬ R₂ - L₂ < 2 ^ (q + 1) := fun h2 => hsmall (hlen (Or.inr h2) ▸ h2)
          rcases hor with h1 | h2' <;> omega
      · by_cases hsmall : R₁ - L₁ < 2 ^ (q + 1)
        · have := hlen (Or.inl hsmall); omega
        · have h2 : ¬ R₂ - L₂ < 2 ^ (q + 1) := fun h2 => hsmall (hlen (Or.inr h2) ▸ h2)
          omega
    · have hbig₁ : 2 ^ (q + 1) ≤ R₁ - L₁ := by omega
      have hbig₂ : 2 ^ (q + 1) ≤ R₂ - L₂ := by
        by_contra hlt
        have := hlen (Or.inr (not_le.mp hlt)); omega
      have h2pos : 0 < 2 ^ q := by positivity
      refine ⟨L₂ + 2 ^ q, by omega, by omega, ?_, ?_⟩
      · intro hor; rcases hor with h1 | h2 <;> omega
      · intro hor; rcases hor with h1 | h2 <;> omega

/-- Back-and-forth step for `OrdEquiv`. -/
lemma OrdEquiv.step {q N M k : ℕ} {f : Fin k → Fin N} {g : Fin k → Fin M}
    (h : OrdEquiv (q + 1) f g) (a : Fin N) :
    ∃ b : Fin M, OrdEquiv q (Fin.cons a f) (Fin.cons b g) := by
  have hpow_le : 2 ^ q ≤ 2 ^ (q + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hord_lt : ∀ i j : Fin k, (f i).val < (f j).val ↔ (g i).val < (g j).val := fun i j => by
    rw [← not_le, ← not_le, h.ord_iff j i]
  -- Helper to verify `OrdEquiv q (Fin.cons a f) (Fin.cons b g)` once `b` matches `a`'s nearest neighbors
  have mkEquiv : ∀ (b : Fin M),
      (∀ i : Fin k, (a.val ≤ (f i).val ↔ b.val ≤ (g i).val) ∧ ((f i).val ≤ a.val ↔ (g i).val ≤ b.val)) →
      TruncEq (2 ^ q) a.val b.val →
      TruncEq (2 ^ q) (N - 1 - a.val) (M - 1 - b.val) →
      (∀ i : Fin k, (f i).val ≤ a.val → TruncEq (2 ^ q) (a.val - (f i).val) (b.val - (g i).val)) →
      (∀ i : Fin k, a.val ≤ (f i).val → TruncEq (2 ^ q) ((f i).val - a.val) ((g i).val - b.val)) →
      OrdEquiv q (Fin.cons a f) (Fin.cons b g) := by
    intro b hcmp hL hR hgapL hgapR
    refine ⟨h.posN, h.posM, truncEq_mono hpow_le h.len_eq, ?_, ?_, ?_, ?_⟩
    · intro i j
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => simp
        | succ j' => simpa using (hcmp j').1
      | succ i' =>
        cases j using Fin.cases with
        | zero => simpa using (hcmp i').2
        | succ j' => simpa using h.ord_iff i' j'
    · intro i
      cases i using Fin.cases with
      | zero => exact hL
      | succ i' => exact truncEq_mono hpow_le (h.left_eq i')
    · intro i
      cases i using Fin.cases with
      | zero => exact hR
      | succ i' => exact truncEq_mono hpow_le (h.right_eq i')
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => intro _; simp
        | succ j' => exact hgapR j' hij
      | succ i' =>
        cases j using Fin.cases with
        | zero => exact hgapL i' hij
        | succ j' => exact truncEq_mono hpow_le (h.gap_eq i' j' hij)
  -- Partition `Fin k` into indices with `f i ≤ a` and indices with `a < f i`
  let Lset : Finset (Fin k) := Finset.univ.filter (fun i => (f i).val ≤ a.val)
  let Rset : Finset (Fin k) := Finset.univ.filter (fun i => a.val < (f i).val)
  by_cases hLne : Lset.Nonempty
  · -- Pick `ilo ∈ Lset` maximizing `(f i).val`
    obtain ⟨ilo, hilo_mem, hilo_max⟩ := Finset.exists_max_image Lset (fun i => (f i).val) hLne
    have hilo_le : (f ilo).val ≤ a.val := (Finset.mem_filter.mp hilo_mem).2
    by_cases hRne : Rset.Nonempty
    · -- Interior interval `[f ilo, f ihi]`
      obtain ⟨ihi, hihi_mem, hihi_min⟩ := Finset.exists_min_image Rset (fun i => (f i).val) hRne
      have hihi_gt : a.val < (f ihi).val := (Finset.mem_filter.mp hihi_mem).2
      have hlo_hi : (f ilo).val ≤ (f ihi).val := by omega
      have hglo_ghi : (g ilo).val ≤ (g ihi).val := (h.ord_iff ilo ihi).mp hlo_hi
      obtain ⟨bval, hb_lo, hb_hi, hgap_lo, hgap_hi⟩ :=
        split_interval_truncEq hlo_hi hglo_ghi (h.gap_eq ilo ihi hlo_hi) hilo_le (le_of_lt hihi_gt)
      have hb_ltM : bval < M := lt_of_le_of_lt hb_hi (g ihi).isLt
      let b : Fin M := ⟨bval, hb_ltM⟩
      change (g ilo).val ≤ b.val at hb_lo
      change b.val ≤ (g ihi).val at hb_hi
      change TruncEq (2 ^ q) (a.val - (f ilo).val) (b.val - (g ilo).val) at hgap_lo
      change TruncEq (2 ^ q) ((f ihi).val - a.val) ((g ihi).val - b.val) at hgap_hi
      have hb_lt_ghi : b.val < (g ihi).val := by
        by_contra hge
        have h0 : (g ihi).val - b.val = 0 := by omega
        have := hgap_hi (Or.inr (by rw [h0]; exact Nat.pos_of_ne_zero (by positivity)))
        omega
      refine ⟨b, mkEquiv b ?_ ?_ ?_ ?_ ?_⟩
      · intro i
        by_cases hi : (f i).val ≤ a.val
        · have h1 : (f i).val ≤ (f ilo).val := hilo_max i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
          have h2 : (g i).val ≤ (g ilo).val := (h.ord_iff i ilo).mp h1
          have hgle : (g i).val ≤ b.val := le_trans h2 hb_lo
          refine ⟨?_, iff_of_true hi hgle⟩
          constructor
          · intro ha_le
            have ha_eq : a.val = (f ilo).val := by omega
            have h0 : a.val - (f ilo).val = 0 := by omega
            have hbeq : b.val - (g ilo).val = 0 :=
              (hgap_lo (Or.inl (by rw [h0]; exact Nat.pos_of_ne_zero (by positivity)))).symm.trans h0
            have hfi_eq : (f i).val = (f ilo).val := by omega
            have hgi_eq : (g i).val = (g ilo).val :=
              le_antisymm h2 ((h.ord_iff ilo i).mp (le_of_eq hfi_eq.symm))
            omega
          · intro hb_le
            have hbeq : b.val = (g ilo).val := by omega
            have h0 : b.val - (g ilo).val = 0 := by omega
            have haeq : a.val - (f ilo).val = 0 :=
              (hgap_lo (Or.inr (by rw [h0]; exact Nat.pos_of_ne_zero (by positivity)))).trans h0
            have hgi_eq : (g i).val = (g ilo).val := by omega
            have hfi_eq : (f i).val = (f ilo).val :=
              le_antisymm h1 ((h.ord_iff ilo i).mpr (le_of_eq hgi_eq.symm))
            omega
        · have h1 : (f ihi).val ≤ (f i).val :=
            hihi_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hi⟩)
          have h2 : (g ihi).val ≤ (g i).val := (h.ord_iff ihi i).mp h1
          exact ⟨iff_of_true (by omega) (by omega), iff_of_false hi (by omega)⟩
      · have h1 := truncEq_add (truncEq_mono hpow_le (h.left_eq ilo)) hgap_lo
        rwa [Nat.add_sub_cancel' hilo_le, Nat.add_sub_cancel' hb_lo] at h1
      · have h1 := truncEq_add (truncEq_mono hpow_le (h.right_eq ihi)) hgap_hi
        have heq1 : N - 1 - (f ihi).val + ((f ihi).val - a.val) = N - 1 - a.val := by
          have := (f ihi).isLt; omega
        have heq2 : M - 1 - (g ihi).val + ((g ihi).val - b.val) = M - 1 - b.val := by
          have := (g ihi).isLt; omega
        rwa [heq1, heq2] at h1
      · intro i hi
        have h1 : (f i).val ≤ (f ilo).val := hilo_max i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        have h2 : (g i).val ≤ (g ilo).val := (h.ord_iff i ilo).mp h1
        have hsum := truncEq_add (truncEq_mono hpow_le (h.gap_eq i ilo h1)) hgap_lo
        have heq1 : (f ilo).val - (f i).val + (a.val - (f ilo).val) = a.val - (f i).val := by omega
        have heq2 : (g ilo).val - (g i).val + (b.val - (g ilo).val) = b.val - (g i).val := by omega
        rwa [heq1, heq2] at hsum
      · intro i hi
        by_cases hgt : a.val < (f i).val
        · have h1 : (f ihi).val ≤ (f i).val := hihi_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
          have h2 : (g ihi).val ≤ (g i).val := (h.ord_iff ihi i).mp h1
          have hsum := truncEq_add hgap_hi (truncEq_mono hpow_le (h.gap_eq ihi i h1))
          have heq1 : (f ihi).val - a.val + ((f i).val - (f ihi).val) = (f i).val - a.val := by omega
          have heq2 : (g ihi).val - b.val + ((g i).val - (g ihi).val) = (g i).val - b.val := by omega
          rwa [heq1, heq2] at hsum
        · have haeq : a.val = (f i).val := by omega
          have h1 : (f i).val ≤ (f ilo).val := hilo_max i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
          have hfeq : (f i).val = (f ilo).val := by omega
          have hgeq : (g i).val = (g ilo).val :=
            le_antisymm ((h.ord_iff i ilo).mp h1) ((h.ord_iff ilo i).mp (le_of_eq hfeq.symm))
          have h0 : a.val - (f ilo).val = 0 := by omega
          have hbeq : b.val - (g ilo).val = 0 :=
            (hgap_lo (Or.inl (by rw [h0]; exact Nat.pos_of_ne_zero (by positivity)))).symm.trans h0
          intro _; omega
    · -- Right tail `[f ilo, N - 1]`
      have hlo_end : (f ilo).val ≤ N - 1 := by have := (f ilo).isLt; omega
      have hglo_end : (g ilo).val ≤ M - 1 := by have := (g ilo).isLt; omega
      obtain ⟨bval, hb_lo, hb_end, hgap_lo, hgap_end⟩ :=
        split_interval_truncEq hlo_end hglo_end (h.right_eq ilo) hilo_le (by have := a.isLt; omega)
      have hb_ltM : bval < M := by have := h.posM; omega
      let b : Fin M := ⟨bval, hb_ltM⟩
      change (g ilo).val ≤ b.val at hb_lo
      change b.val ≤ M - 1 at hb_end
      change TruncEq (2 ^ q) (a.val - (f ilo).val) (b.val - (g ilo).val) at hgap_lo
      change TruncEq (2 ^ q) (N - 1 - a.val) (M - 1 - b.val) at hgap_end
      have hallL : ∀ i : Fin k, (f i).val ≤ a.val := by
        intro i; by_contra hgt
        exact hRne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hgt⟩⟩
      refine ⟨b, mkEquiv b ?_ ?_ hgap_end ?_ ?_⟩
      · intro i
        have hi := hallL i
        have h1 : (f i).val ≤ (f ilo).val := hilo_max i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        have h2 : (g i).val ≤ (g ilo).val := (h.ord_iff i ilo).mp h1
        refine ⟨?_, iff_of_true hi (le_trans h2 hb_lo)⟩
        constructor
        · intro ha_le
          have h0 : a.val - (f ilo).val = 0 := by omega
          have hbeq : b.val - (g ilo).val = 0 :=
            (hgap_lo (Or.inl (by rw [h0]; exact Nat.pos_of_ne_zero (by positivity)))).symm.trans h0
          have hfeq : (f i).val = (f ilo).val := by omega
          have hgeq : (g i).val = (g ilo).val :=
            le_antisymm h2 ((h.ord_iff ilo i).mp (le_of_eq hfeq.symm))
          omega
        · intro hb_le
          have h0 : b.val - (g ilo).val = 0 := by omega
          have haeq : a.val - (f ilo).val = 0 :=
            (hgap_lo (Or.inr (by rw [h0]; exact Nat.pos_of_ne_zero (by positivity)))).trans h0
          have hgeq : (g i).val = (g ilo).val := by omega
          have hfeq : (f i).val = (f ilo).val :=
            le_antisymm h1 ((h.ord_iff ilo i).mpr (le_of_eq hgeq.symm))
          omega
      · have h1 := truncEq_add (truncEq_mono hpow_le (h.left_eq ilo)) hgap_lo
        rwa [Nat.add_sub_cancel' hilo_le, Nat.add_sub_cancel' hb_lo] at h1
      · intro i hi
        have h1 : (f i).val ≤ (f ilo).val := hilo_max i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        have h2 : (g i).val ≤ (g ilo).val := (h.ord_iff i ilo).mp h1
        have hsum := truncEq_add (truncEq_mono hpow_le (h.gap_eq i ilo h1)) hgap_lo
        have heq1 : (f ilo).val - (f i).val + (a.val - (f ilo).val) = a.val - (f i).val := by omega
        have heq2 : (g ilo).val - (g i).val + (b.val - (g ilo).val) = b.val - (g i).val := by omega
        rwa [heq1, heq2] at hsum
      · intro i hi
        have h1 : (f i).val ≤ (f ilo).val := hilo_max i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hallL i⟩)
        have hfeq : (f i).val = (f ilo).val := by omega
        have hgeq : (g i).val = (g ilo).val :=
          le_antisymm ((h.ord_iff i ilo).mp h1) ((h.ord_iff ilo i).mp (le_of_eq hfeq.symm))
        have h0 : a.val - (f ilo).val = 0 := by omega
        have hbeq : b.val - (g ilo).val = 0 :=
          (hgap_lo (Or.inl (by rw [h0]; exact Nat.pos_of_ne_zero (by positivity)))).symm.trans h0
        intro _; omega
  · by_cases hRne : Rset.Nonempty
    · -- Left tail `[0, f ihi]`
      obtain ⟨ihi, hihi_mem, hihi_min⟩ := Finset.exists_min_image Rset (fun i => (f i).val) hRne
      have hihi_gt : a.val < (f ihi).val := (Finset.mem_filter.mp hihi_mem).2
      obtain ⟨bval, _, hb_hi, hgap_0, hgap_hi⟩ :=
        split_interval_truncEq (Nat.zero_le (f ihi).val) (Nat.zero_le (g ihi).val)
          (by simpa using h.left_eq ihi) (Nat.zero_le a.val) (le_of_lt hihi_gt)
      have hb_ltM : bval < M := lt_of_le_of_lt hb_hi (g ihi).isLt
      let b : Fin M := ⟨bval, hb_ltM⟩
      change b.val ≤ (g ihi).val at hb_hi
      change TruncEq (2 ^ q) (a.val - 0) (b.val - 0) at hgap_0
      change TruncEq (2 ^ q) ((f ihi).val - a.val) ((g ihi).val - b.val) at hgap_hi
      have hb_lt_ghi : b.val < (g ihi).val := by
        by_contra hge
        have h0 : (g ihi).val - b.val = 0 := by omega
        have := hgap_hi (Or.inr (by rw [h0]; exact Nat.pos_of_ne_zero (by positivity)))
        omega
      have hallR : ∀ i : Fin k, a.val < (f i).val := by
        intro i; by_contra hle
        exact hLne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩⟩
      refine ⟨b, mkEquiv b ?_ (by simpa using hgap_0) ?_ ?_ ?_⟩
      · intro i
        have h1 : (f ihi).val ≤ (f i).val :=
          hihi_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hallR i⟩)
        have h2 : (g ihi).val ≤ (g i).val := (h.ord_iff ihi i).mp h1
        exact ⟨iff_of_true (le_of_lt (hallR i)) (by omega), iff_of_false (not_le_of_gt (hallR i)) (by omega)⟩
      · have h1 := truncEq_add (truncEq_mono hpow_le (h.right_eq ihi)) hgap_hi
        have heq1 : N - 1 - (f ihi).val + ((f ihi).val - a.val) = N - 1 - a.val := by
          have := (f ihi).isLt; omega
        have heq2 : M - 1 - (g ihi).val + ((g ihi).val - b.val) = M - 1 - b.val := by
          have := (g ihi).isLt; omega
        rwa [heq1, heq2] at h1
      · intro i hi; exact absurd hi (not_le_of_gt (hallR i))
      · intro i _
        have h1 : (f ihi).val ≤ (f i).val :=
          hihi_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hallR i⟩)
        have h2 : (g ihi).val ≤ (g i).val := (h.ord_iff ihi i).mp h1
        have hsum := truncEq_add hgap_hi (truncEq_mono hpow_le (h.gap_eq ihi i h1))
        have heq1 : (f ihi).val - a.val + ((f i).val - (f ihi).val) = (f i).val - a.val := by omega
        have heq2 : (g ihi).val - b.val + ((g i).val - (g ihi).val) = (g i).val - b.val := by omega
        rwa [heq1, heq2] at hsum
    · -- Empty tuple (`k = 0`): whole interval `[0, N - 1]`
      obtain ⟨bval, _, hb_end, hgap_0, hgap_end⟩ :=
        split_interval_truncEq (Nat.zero_le (N - 1)) (Nat.zero_le (M - 1))
          (by simpa using h.len_eq) (Nat.zero_le a.val) (by have := a.isLt; omega)
      have hb_ltM : bval < M := by have := h.posM; omega
      let b : Fin M := ⟨bval, hb_ltM⟩
      have hno : ∀ i : Fin k, False := fun i => by
        by_cases hi : (f i).val ≤ a.val
        · exact hLne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
        · exact hRne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hi⟩⟩
      refine ⟨b, mkEquiv b (fun i => False.elim (hno i)) (by simpa using hgap_0) hgap_end
        (fun i => False.elim (hno i)) (fun i => False.elim (hno i))⟩

/-- Ehrenfeucht-Fraisse theorem for `OrdFormula`. -/
theorem ordFormula_eval_iff_of_ordEquiv :
    ∀ {k : ℕ} (τ : OrdFormula k) {N M q : ℕ} {f : Fin k → Fin N} {g : Fin k → Fin M},
      τ.qdepth ≤ q → OrdEquiv q f g → (τ.eval N f ↔ τ.eval M g) := by
  intro k τ
  induction τ with
  | le i j =>
    intro N M q f g _ h
    exact h.ord_iff i j
  | falsum =>
    intro _ _ _ _ _ _ _; exact Iff.rfl
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro N M q f g hq h
    simp only [OrdFormula.qdepth, max_le_iff] at hq
    exact imp_congr (ih₁ hq.1 h) (ih₂ hq.2 h)
  | ex φ₁ ih₁ =>
    intro N M q f g hq h
    cases q with
    | zero => simp [OrdFormula.qdepth] at hq
    | succ q' =>
      simp only [OrdFormula.qdepth, Nat.add_le_add_iff_right] at hq
      constructor
      · rintro ⟨a, ha⟩
        obtain ⟨b, hb⟩ := h.step a
        exact ⟨b, (ih₁ hq hb).mp ha⟩
      · rintro ⟨b, hb⟩
        obtain ⟨a, ha⟩ := h.symm.step b
        exact ⟨a, (ih₁ hq ha.symm).mpr hb⟩

/-- No `ADFormula 0` decides `Odd S.card` on all finite sets `S : Finset ℝ` with `2 ≤ S.card`. -/
theorem no_parity_ADFormula (ad : ADFormula 0) :
    ¬ ∀ S : Finset ℝ, 2 ≤ S.card → (ad.eval S Fin.elim0 ↔ Odd S.card) := by
  intro hdec
  obtain ⟨B₀, D₀, τ, hB₀, hD₀, hcol⟩ := ad.collapse_to_order
  let q := τ.qdepth
  let N₁ := 2 ^ q + 1
  let N₂ := 2 ^ q + 2
  have hpow_pos : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have heq_ord : OrdEquiv q (Fin.elim0 : Fin 0 → Fin N₁) (Fin.elim0 : Fin 0 → Fin N₂) :=
    { posN := by omega
      posM := by omega
      len_eq := fun hor => by rcases hor with h1 | h2 <;> omega
      ord_iff := fun i => Fin.elim0 i
      left_eq := fun i => Fin.elim0 i
      right_eq := fun i => Fin.elim0 i
      gap_eq := fun i => Fin.elim0 i }
  have hτ_iff : τ.eval N₁ Fin.elim0 ↔ τ.eval N₂ Fin.elim0 :=
    ordFormula_eval_iff_of_ordEquiv τ (le_refl q) heq_ord
  have h1 : ad.eval (sparseSet B₀ D₀ N₁) Fin.elim0 ↔ τ.eval N₁ Fin.elim0 := by
    have := hcol B₀ D₀ N₁ (le_refl _) (le_refl _) (Fin.elim0 : Fin 0 → Fin N₁)
    have hfn : (fun r : Fin 0 => sparsePt B₀ D₀ ((Fin.elim0 : Fin 0 → Fin N₁) r).val) = Fin.elim0 :=
      Subsingleton.elim _ _
    rwa [hfn] at this
  have h2 : ad.eval (sparseSet B₀ D₀ N₂) Fin.elim0 ↔ τ.eval N₂ Fin.elim0 := by
    have := hcol B₀ D₀ N₂ (le_refl _) (le_refl _) (Fin.elim0 : Fin 0 → Fin N₂)
    have hfn : (fun r : Fin 0 => sparsePt B₀ D₀ ((Fin.elim0 : Fin 0 → Fin N₂) r).val) = Fin.elim0 :=
      Subsingleton.elim _ _
    rwa [hfn] at this
  have hcard1 : (sparseSet B₀ D₀ N₁).card = N₁ := card_sparseSet hB₀ hD₀ N₁
  have hcard2 : (sparseSet B₀ D₀ N₂).card = N₂ := card_sparseSet hB₀ hD₀ N₂
  have hodd1 := hdec (sparseSet B₀ D₀ N₁) (by rw [hcard1]; omega)
  have hodd2 := hdec (sparseSet B₀ D₀ N₂) (by rw [hcard2]; omega)
  rw [hcard1] at hodd1
  rw [hcard2] at hodd2
  have hodd_iff : Odd N₁ ↔ Odd N₂ := hodd1.symm.trans (h1.trans (hτ_iff.trans (h2.symm.trans hodd2)))
  have hnot : Odd N₂ ↔ ¬ Odd N₁ := Nat.odd_add_one
  exact iff_not_self (hodd_iff.trans hnot)

/-- Main non-definability theorem: no sentence in `langU` decides `Odd S.card` uniformly over
all finite subsets `S : Finset ℝ` of cardinality at least `2`. -/
theorem no_parity_sentence :
    ¬ ∃ σ : langU.Sentence, ∀ S : Finset ℝ, 2 ≤ S.card →
      ((let _ := realStructU S; σ.Realize ℝ) ↔ Odd S.card) := by
  rintro ⟨σ, hσ⟩
  obtain ⟨ad, had⟩ := sentence_active_collapse σ
  exact no_parity_ADFormula ad (fun S hS => (had S).symm.trans (hσ S hS))

end

end MO434336

-- ============================================================
-- Section from MO434336/BraidTopology.lean
-- ============================================================

/-!
# Topological braid construction in `ℝ^3`

For any finite set `S : Finset ℝ` with `2 ≤ S.card`, `braidSet S ⊆ Fin 3 → ℝ` consists of two
disjoint closed connected strands (`strand0 S` and `strand1 S`) that cross over and under each
other on each consecutive gap `[s_i, s_{i+1}]` of `S`. Consequently, the right-endpoint
`(max S, 0, 0)` lies in the connected component of `(min S, 0, 0)` in `braidSet S` if and only
if `Odd S.card`.
-/

namespace MO434336

noncomputable section

/-- The 3D braid set determined by a finite subset `S ⊆ ℝ`. -/
def braidSet (S : Finset ℝ) : Set (Fin 3 → ℝ) :=
  {p | ∃ a ∈ S, ∃ b ∈ S, a < b ∧ (∀ c ∈ S, ¬ (a < c ∧ c < b)) ∧
    a ≤ p 0 ∧ p 0 ≤ b ∧
    ((p 1 * (b - a) = p 0 - a ∧ p 2 = (p 0 - a) * (b - p 0)) ∨
     (p 1 * (b - a) = b - p 0 ∧ p 2 = -((p 0 - a) * (b - p 0))))}

/-- Upper quadratic bridge over `[a, b]` connecting `(a, 0, 0)` to `(b, 1, 0)` with `z > 0` on `(a, b)`. -/
def upperBridge (a b t : ℝ) : Fin 3 → ℝ :=
  ![t, (t - a) / (b - a), (t - a) * (b - t)]

/-- Lower quadratic bridge over `[a, b]` connecting `(a, 1, 0)` to `(b, 0, 0)` with `z < 0` on `(a, b)`. -/
def lowerBridge (a b t : ℝ) : Fin 3 → ℝ :=
  ![t, (b - t) / (b - a), -((t - a) * (b - t))]

lemma continuous_upperBridge (a b : ℝ) : Continuous (upperBridge a b) := by
  refine continuous_pi fun k => ?_
  fin_cases k <;> dsimp [upperBridge] <;> fun_prop

lemma continuous_lowerBridge (a b : ℝ) : Continuous (lowerBridge a b) := by
  refine continuous_pi fun k => ?_
  fin_cases k <;> dsimp [lowerBridge] <;> fun_prop

lemma upperBridge_left (a b : ℝ) : upperBridge a b a = ![a, 0, 0] := by
  ext k; fin_cases k <;> simp [upperBridge]

lemma upperBridge_right {a b : ℝ} (hab : a < b) : upperBridge a b b = ![b, 1, 0] := by
  ext k; fin_cases k
  · simp [upperBridge]
  · simp [upperBridge, div_self (sub_ne_zero.mpr (ne_of_gt hab))]
  · simp [upperBridge]

lemma lowerBridge_left {a b : ℝ} (hab : a < b) : lowerBridge a b a = ![a, 1, 0] := by
  ext k; fin_cases k
  · simp [lowerBridge]
  · simp [lowerBridge, div_self (sub_ne_zero.mpr (ne_of_gt hab))]
  · simp [lowerBridge]

lemma lowerBridge_right (a b : ℝ) : lowerBridge a b b = ![b, 0, 0] := by
  ext k; fin_cases k <;> simp [lowerBridge]

/-- Sorted list of elements of `S : Finset ℝ`. -/
def sortedS (S : Finset ℝ) : List ℝ := S.sort (· ≤ ·)

lemma length_sortedS (S : Finset ℝ) : (sortedS S).length = S.card :=
  Finset.length_sort (· ≤ ·)

lemma mem_sortedS_iff (S : Finset ℝ) (x : ℝ) : x ∈ sortedS S ↔ x ∈ S :=
  Finset.mem_sort (· ≤ ·)

lemma pairwise_lt_sortedS (S : Finset ℝ) : (sortedS S).Pairwise (· < ·) := by
  have hle : (sortedS S).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hnd : (sortedS S).Nodup := Finset.sort_nodup S (· ≤ ·)
  rw [List.pairwise_iff_get] at hle ⊢
  intro i j hij
  exact lt_of_le_of_ne (hle i j hij) (fun heq => (ne_of_lt hij) ((List.Nodup.get_inj_iff hnd).mp heq))

lemma sortedS_get_lt_iff {S : Finset ℝ} {i j : ℕ}
    (hi : i < (sortedS S).length) (hj : j < (sortedS S).length) :
    (sortedS S)[i] < (sortedS S)[j] ↔ i < j := by
  have hpw := List.pairwise_iff_get.mp (pairwise_lt_sortedS S)
  constructor
  · intro hlt
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hji
    · exact lt_irrefl _ hlt
    · exact lt_asymm hlt (hpw ⟨j, hj⟩ ⟨i, hi⟩ hji)
  · intro hij
    exact hpw ⟨i, hi⟩ ⟨j, hj⟩ hij

lemma sortedS_get_le_iff {S : Finset ℝ} {i j : ℕ}
    (hi : i < (sortedS S).length) (hj : j < (sortedS S).length) :
    (sortedS S)[i] ≤ (sortedS S)[j] ↔ i ≤ j := by
  rw [← not_lt, ← not_lt, sortedS_get_lt_iff hj hi]

lemma sortedS_get_zero {S : Finset ℝ} (hS : S.Nonempty) :
    (sortedS S)[0]'(by rw [length_sortedS]; exact hS.card_pos) = S.min' hS := by
  have hlen : 0 < (sortedS S).length := by rw [length_sortedS]; exact hS.card_pos
  have hmem : (sortedS S)[0] ∈ S := (mem_sortedS_iff S _).mp (List.getElem_mem hlen)
  apply le_antisymm
  · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp ((mem_sortedS_iff S _).mpr (S.min'_mem hS))
    rw [← hkeq]
    exact (sortedS_get_le_iff hlen hk).mpr (Nat.zero_le k)
  · exact Finset.min'_le S _ hmem

lemma sortedS_get_last {S : Finset ℝ} (hS : S.Nonempty) :
    (sortedS S)[(sortedS S).length - 1]'(by rw [length_sortedS]; have := hS.card_pos; omega) =
      S.max' hS := by
  have hpos : 0 < (sortedS S).length := by rw [length_sortedS]; exact hS.card_pos
  have hlast : (sortedS S).length - 1 < (sortedS S).length := by omega
  have hmem : (sortedS S)[(sortedS S).length - 1] ∈ S :=
    (mem_sortedS_iff S _).mp (List.getElem_mem hlast)
  apply le_antisymm
  · exact Finset.le_max' S _ hmem
  · obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp ((mem_sortedS_iff S _).mpr (S.max'_mem hS))
    rw [← hkeq]
    exact (sortedS_get_le_iff hk hlast).mpr (by omega)

lemma consec_in_S_iff {S : Finset ℝ} {a b : ℝ} :
    (a ∈ S ∧ b ∈ S ∧ a < b ∧ ∀ c ∈ S, ¬ (a < c ∧ c < b)) ↔
      ∃ i : Fin ((sortedS S).length - 1),
        a = (sortedS S)[i.val]'(by omega) ∧ b = (sortedS S)[i.val + 1]'(by omega) := by
  constructor
  · rintro ⟨ha, hb, hab, hno⟩
    obtain ⟨ia, hia, haeq⟩ := List.mem_iff_getElem.mp ((mem_sortedS_iff S a).mpr ha)
    obtain ⟨ib, hib, hbeq⟩ := List.mem_iff_getElem.mp ((mem_sortedS_iff S b).mpr hb)
    have hlt : ia < ib := (sortedS_get_lt_iff hia hib).mp (by rwa [haeq, hbeq])
    have heq : ib = ia + 1 := by
      by_contra hne
      have hmid : ia + 1 < ib := by omega
      have hmid_lt : ia + 1 < (sortedS S).length := by omega
      have hc : (sortedS S)[ia + 1] ∈ S := (mem_sortedS_iff S _).mp (List.getElem_mem hmid_lt)
      refine hno _ hc ⟨?_, ?_⟩
      · rw [← haeq]; exact (sortedS_get_lt_iff hia hmid_lt).mpr (by omega)
      · rw [← hbeq]; exact (sortedS_get_lt_iff hmid_lt hib).mpr hmid
    have hi_lt : ia < (sortedS S).length - 1 := by omega
    refine ⟨⟨ia, hi_lt⟩, haeq.symm, ?_⟩
    subst heq; exact hbeq.symm
  · rintro ⟨i, rfl, rfl⟩
    have hi1 : i.val < (sortedS S).length := by omega
    have hi2 : i.val + 1 < (sortedS S).length := by omega
    refine ⟨(mem_sortedS_iff S _).mp (List.getElem_mem hi1),
            (mem_sortedS_iff S _).mp (List.getElem_mem hi2),
            (sortedS_get_lt_iff hi1 hi2).mpr (by omega), ?_⟩
    intro c hc ⟨h1, h2⟩
    obtain ⟨k, hk, hkeq⟩ := List.mem_iff_getElem.mp ((mem_sortedS_iff S c).mpr hc)
    rw [← hkeq] at h1 h2
    have hk1 := (sortedS_get_lt_iff hi1 hk).mp h1
    have hk2 := (sortedS_get_lt_iff hk hi2).mp h2
    omega

/-- Left endpoint of the `i`-th consecutive gap of `S`. -/
def segLeft (S : Finset ℝ) (i : Fin ((sortedS S).length - 1)) : ℝ :=
  (sortedS S)[i.val]'(by omega)

/-- Right endpoint of the `i`-th consecutive gap of `S`. -/
def segRight (S : Finset ℝ) (i : Fin ((sortedS S).length - 1)) : ℝ :=
  (sortedS S)[i.val + 1]'(by omega)

lemma segLeft_lt_segRight (S : Finset ℝ) (i : Fin ((sortedS S).length - 1)) :
    segLeft S i < segRight S i :=
  (sortedS_get_lt_iff (by omega) (by omega)).mpr (by omega)

/-- Bridge map for strand 0 on gap `i`. -/
def bridge0 (S : Finset ℝ) (i : Fin ((sortedS S).length - 1)) : ℝ → Fin 3 → ℝ :=
  if Even i.val then upperBridge (segLeft S i) (segRight S i)
  else lowerBridge (segLeft S i) (segRight S i)

/-- Bridge map for strand 1 on gap `i`. -/
def bridge1 (S : Finset ℝ) (i : Fin ((sortedS S).length - 1)) : ℝ → Fin 3 → ℝ :=
  if Even i.val then lowerBridge (segLeft S i) (segRight S i)
  else upperBridge (segLeft S i) (segRight S i)

lemma continuous_bridge0 (S : Finset ℝ) (i : Fin ((sortedS S).length - 1)) :
    Continuous (bridge0 S i) := by
  unfold bridge0; split_ifs
  · exact continuous_upperBridge _ _
  · exact continuous_lowerBridge _ _

lemma continuous_bridge1 (S : Finset ℝ) (i : Fin ((sortedS S).length - 1)) :
    Continuous (bridge1 S i) := by
  unfold bridge1; split_ifs
  · exact continuous_lowerBridge _ _
  · exact continuous_upperBridge _ _

/-- Segment of strand 0 over gap `i`. -/
def seg0 (S : Finset ℝ) (i : Fin ((sortedS S).length - 1)) : Set (Fin 3 → ℝ) :=
  bridge0 S i '' Set.Icc (segLeft S i) (segRight S i)

/-- Segment of strand 1 over gap `i`. -/
def seg1 (S : Finset ℝ) (i : Fin ((sortedS S).length - 1)) : Set (Fin 3 → ℝ) :=
  bridge1 S i '' Set.Icc (segLeft S i) (segRight S i)

/-- Strand 0: starts at `(min S, 0, 0)`. -/
def strand0 (S : Finset ℝ) : Set (Fin 3 → ℝ) := ⋃ i, seg0 S i

/-- Strand 1: starts at `(min S, 1, 0)`. -/
def strand1 (S : Finset ℝ) : Set (Fin 3 → ℝ) := ⋃ i, seg1 S i

lemma braidSet_eq_union (S : Finset ℝ) : braidSet S = strand0 S ∪ strand1 S := by
  ext p
  constructor
  · rintro ⟨a, ha, b, hb, hab, hno, hax, hxb, hcurve⟩
    obtain ⟨i, rfl, rfl⟩ := consec_in_S_iff.mp ⟨ha, hb, hab, hno⟩
    have hne : segRight S i - segLeft S i ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
    have hmemI : p 0 ∈ Set.Icc (segLeft S i) (segRight S i) := ⟨hax, hxb⟩
    rcases hcurve with ⟨hy, hz⟩ | ⟨hy, hz⟩
    · have hp : upperBridge (segLeft S i) (segRight S i) (p 0) = p := by
        ext k; fin_cases k
        · rfl
        · simp [upperBridge, segLeft, segRight, hy.symm,
            mul_div_cancel_right₀ _ (sub_ne_zero.mpr (ne_of_gt hab))]
        · simp [upperBridge, segLeft, segRight, hz]
      by_cases hev : Even i.val
      · left; exact Set.mem_iUnion.mpr ⟨i, p 0, hmemI, by simpa [bridge0, hev] using hp⟩
      · right; exact Set.mem_iUnion.mpr ⟨i, p 0, hmemI, by simpa [bridge1, hev] using hp⟩
    · have hp : lowerBridge (segLeft S i) (segRight S i) (p 0) = p := by
        ext k; fin_cases k
        · rfl
        · simp [lowerBridge, segLeft, segRight, hy.symm,
            mul_div_cancel_right₀ _ (sub_ne_zero.mpr (ne_of_gt hab))]
        · simp [lowerBridge, segLeft, segRight, hz]
      by_cases hev : Even i.val
      · right; exact Set.mem_iUnion.mpr ⟨i, p 0, hmemI, by simpa [bridge1, hev] using hp⟩
      · left; exact Set.mem_iUnion.mpr ⟨i, p 0, hmemI, by simpa [bridge0, hev] using hp⟩
  · rintro (hp | hp)
    · obtain ⟨i, t, ht, rfl⟩ := Set.mem_iUnion.mp hp
      obtain ⟨ha, hb, hab, hno⟩ := consec_in_S_iff.mpr ⟨i, rfl, rfl⟩
      have hne : segRight S i - segLeft S i ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
      refine ⟨segLeft S i, ha, segRight S i, hb, hab, hno, ?_, ?_, ?_⟩
      · unfold bridge0; split_ifs <;> simpa [upperBridge, lowerBridge] using ht.1
      · unfold bridge0; split_ifs <;> simpa [upperBridge, lowerBridge] using ht.2
      · unfold bridge0; split_ifs
        · left; simp [upperBridge, div_mul_cancel₀ _ hne]
        · right; simp [lowerBridge, div_mul_cancel₀ _ hne]
    · obtain ⟨i, t, ht, rfl⟩ := Set.mem_iUnion.mp hp
      obtain ⟨ha, hb, hab, hno⟩ := consec_in_S_iff.mpr ⟨i, rfl, rfl⟩
      have hne : segRight S i - segLeft S i ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
      refine ⟨segLeft S i, ha, segRight S i, hb, hab, hno, ?_, ?_, ?_⟩
      · unfold bridge1; split_ifs <;> simpa [upperBridge, lowerBridge] using ht.1
      · unfold bridge1; split_ifs <;> simpa [upperBridge, lowerBridge] using ht.2
      · unfold bridge1; split_ifs
        · right; simp [lowerBridge, div_mul_cancel₀ _ hne]
        · left; simp [upperBridge, div_mul_cancel₀ _ hne]

lemma isClosed_strand0 (S : Finset ℝ) : IsClosed (strand0 S) := by
  refine isClosed_iUnion_of_finite fun i => ?_
  exact (isCompact_Icc.image (continuous_bridge0 S i)).isClosed

lemma isClosed_strand1 (S : Finset ℝ) : IsClosed (strand1 S) := by
  refine isClosed_iUnion_of_finite fun i => ?_
  exact (isCompact_Icc.image (continuous_bridge1 S i)).isClosed

lemma bridge0_left (S : Finset ℝ) (i : Fin ((sortedS S).length - 1)) :
    bridge0 S i (segLeft S i) = ![segLeft S i, if Even i.val then 0 else 1, 0] := by
  unfold bridge0
  split_ifs with hev
  · exact upperBridge_left _ _
  · exact lowerBridge_left (segLeft_lt_segRight S i)

lemma bridge0_right (S : Finset ℝ) (i : Fin ((sortedS S).length - 1)) :
    bridge0 S i (segRight S i) = ![segRight S i, if Even i.val then 1 else 0, 0] := by
  unfold bridge0
  split_ifs with hev
  · exact upperBridge_right (segLeft_lt_segRight S i)
  · exact lowerBridge_right _ _

lemma bridge1_left (S : Finset ℝ) (i : Fin ((sortedS S).length - 1)) :
    bridge1 S i (segLeft S i) = ![segLeft S i, if Even i.val then 1 else 0, 0] := by
  unfold bridge1
  split_ifs with hev
  · exact lowerBridge_left (segLeft_lt_segRight S i)
  · exact upperBridge_left _ _

lemma bridge1_right (S : Finset ℝ) (i : Fin ((sortedS S).length - 1)) :
    bridge1 S i (segRight S i) = ![segRight S i, if Even i.val then 0 else 1, 0] := by
  unfold bridge1
  split_ifs with hev
  · exact lowerBridge_right _ _
  · exact upperBridge_right (segLeft_lt_segRight S i)

lemma bridge0_fst (S : Finset ℝ) (i : Fin ((sortedS S).length - 1)) (t : ℝ) :
    bridge0 S i t 0 = t := by
  unfold bridge0; split_ifs <;> rfl

lemma bridge1_fst (S : Finset ℝ) (i : Fin ((sortedS S).length - 1)) (t : ℝ) :
    bridge1 S i t 0 = t := by
  unfold bridge1; split_ifs <;> rfl

lemma disjoint_strands (S : Finset ℝ) : Disjoint (strand0 S) (strand1 S) := by
  rw [Set.disjoint_left]
  intro p hp0 hp1
  obtain ⟨i, t0, ht0, hpeq0⟩ := Set.mem_iUnion.mp hp0
  obtain ⟨j, t1, ht1, hpeq1⟩ := Set.mem_iUnion.mp hp1
  have ht : t0 = t1 := by
    have h0 := congrArg (fun f => f 0) hpeq0
    have h1 := congrArg (fun f => f 0) hpeq1
    rw [bridge0_fst] at h0
    rw [bridge1_fst] at h1
    exact h0.trans h1.symm
  subst ht
  have heq : bridge0 S i t0 = bridge1 S j t0 := hpeq0.trans hpeq1.symm
  rcases lt_trichotomy i.val j.val with hij | hij | hji
  · have hle : segRight S i ≤ segLeft S j :=
      (sortedS_get_le_iff (by omega) (by omega)).mpr (by omega)
    have htR : t0 = segRight S i := le_antisymm ht0.2 (le_trans hle ht1.1)
    have htL : t0 = segLeft S j := le_antisymm (le_trans ht0.2 hle) ht1.1
    have hji1 : j.val = i.val + 1 := by
      have hge : i.val + 1 ≤ j.val := by omega
      by_contra hne
      have hlt := (sortedS_get_lt_iff (S := S) (i := i.val + 1) (j := j.val) (by omega) (by omega)).mpr (by omega)
      change segRight S i < segLeft S j at hlt
      linarith
    have hy0 : bridge0 S i t0 1 = if Even i.val then 1 else 0 := by
      rw [htR, bridge0_right]; rfl
    have hy1 : bridge1 S j t0 1 = if Even j.val then 1 else 0 := by
      rw [htL, bridge1_left]; rfl
    have hy : (if Even i.val then (1 : ℝ) else 0) = (if Even j.val then 1 else 0) := by
      rw [← hy0, ← hy1, heq]
    have hev_iff : Even j.val ↔ ¬ Even i.val := by rw [hji1]; exact Nat.even_add_one
    by_cases hi : Even i.val
    · have hj : ¬ Even j.val := hev_iff.not.mpr (not_not.mpr hi)
      simp [hi, hj] at hy
    · have hj : Even j.val := hev_iff.mpr hi
      simp [hi, hj] at hy
  · have hij' : i = j := Fin.ext hij
    subst hij'
    by_cases hL : t0 = segLeft S i
    · subst hL
      have hy0 : bridge0 S i (segLeft S i) 1 = if Even i.val then 0 else 1 := by
        rw [bridge0_left]; rfl
      have hy1 : bridge1 S i (segLeft S i) 1 = if Even i.val then 1 else 0 := by
        rw [bridge1_left]; rfl
      have hy := congrArg (fun f => f 1) heq
      rw [hy0, hy1] at hy
      split_ifs at hy <;> norm_num at hy
    · by_cases hR : t0 = segRight S i
      · subst hR
        have hy0 : bridge0 S i (segRight S i) 1 = if Even i.val then 1 else 0 := by
          rw [bridge0_right]; rfl
        have hy1 : bridge1 S i (segRight S i) 1 = if Even i.val then 0 else 1 := by
          rw [bridge1_right]; rfl
        have hy := congrArg (fun f => f 1) heq
        rw [hy0, hy1] at hy
        split_ifs at hy <;> norm_num at hy
      · have hpos : 0 < (t0 - segLeft S i) * (segRight S i - t0) :=
          mul_pos (sub_pos.mpr (lt_of_le_of_ne ht0.1 (Ne.symm hL)))
            (sub_pos.mpr (lt_of_le_of_ne ht0.2 hR))
        have hz := congrArg (fun f => f 2) heq
        unfold bridge0 bridge1 at hz
        split_ifs at hz <;> simp only [upperBridge, lowerBridge, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hz <;> linarith
  · have hle : segRight S j ≤ segLeft S i :=
      (sortedS_get_le_iff (by omega) (by omega)).mpr (by omega)
    have htR : t0 = segRight S j := le_antisymm ht1.2 (le_trans hle ht0.1)
    have htL : t0 = segLeft S i := le_antisymm (le_trans ht1.2 hle) ht0.1
    have hij1 : i.val = j.val + 1 := by
      by_contra hne
      have hlt := (sortedS_get_lt_iff (S := S) (i := j.val + 1) (j := i.val) (by omega) (by omega)).mpr (by omega)
      change segRight S j < segLeft S i at hlt
      linarith
    have hy0 : bridge0 S i t0 1 = if Even i.val then 0 else 1 := by
      rw [htL, bridge0_left]; rfl
    have hy1 : bridge1 S j t0 1 = if Even j.val then 0 else 1 := by
      rw [htR, bridge1_right]; rfl
    have hy : (if Even i.val then (0 : ℝ) else 1) = (if Even j.val then 0 else 1) := by
      rw [← hy0, ← hy1, heq]
    have hev_iff : Even i.val ↔ ¬ Even j.val := by rw [hij1]; exact Nat.even_add_one
    by_cases hj : Even j.val
    · have hi : ¬ Even i.val := hev_iff.not.mpr (not_not.mpr hj)
      simp [hi, hj] at hy
    · have hi : Even i.val := hev_iff.mpr hj
      simp [hi, hj] at hy

lemma isConnected_seg0 (S : Finset ℝ) (i : Fin ((sortedS S).length - 1)) :
    IsConnected (seg0 S i) :=
  (isConnected_Icc (le_of_lt (segLeft_lt_segRight S i))).image (bridge0 S i)
    (continuous_bridge0 S i).continuousOn

lemma isConnected_strand0_prefix (S : Finset ℝ) :
    ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkle : k ≤ (sortedS S).length - 1),
      IsConnected (⋃ (i : Fin ((sortedS S).length - 1)) (_ : i.val < k), seg0 S i) ∧
        ![((sortedS S)[k]'(by omega)), if Even k then 0 else 1, 0] ∈
          (⋃ (i : Fin ((sortedS S).length - 1)) (_ : i.val < k), seg0 S i) := by
  intro k
  induction k with
  | zero => intro hk1; omega
  | succ m ih =>
    intro hk1 hkle
    have hm_lt : m < (sortedS S).length - 1 := by omega
    let im : Fin ((sortedS S).length - 1) := ⟨m, hm_lt⟩
    have hsplit : (⋃ (i : Fin ((sortedS S).length - 1)) (_ : i.val < m + 1), seg0 S i) =
        (⋃ (i : Fin ((sortedS S).length - 1)) (_ : i.val < m), seg0 S i) ∪ seg0 S im := by
      ext p
      simp only [Set.mem_iUnion, Set.mem_union]
      constructor
      · rintro ⟨i, hi, hp⟩
        by_cases him : i.val < m
        · exact Or.inl ⟨i, him, hp⟩
        · have heq : i = im := Fin.ext (by dsimp [im]; omega)
          exact Or.inr (heq ▸ hp)
      · rintro (⟨i, hi, hp⟩ | hp)
        · exact ⟨i, by omega, hp⟩
        · exact ⟨im, by dsimp [im]; omega, hp⟩
    have hRmem : ![((sortedS S)[m + 1]'(by omega)), if Even (m + 1) then 0 else 1, 0] ∈ seg0 S im := by
      refine ⟨segRight S im, Set.right_mem_Icc.mpr (le_of_lt (segLeft_lt_segRight S im)), ?_⟩
      rw [bridge0_right]
      have hev : Even (m + 1) ↔ ¬ Even m := Nat.even_add_one
      by_cases hm : Even m
      · have hnot : ¬ Even (m + 1) := hev.not.mpr (not_not.mpr hm)
        simp [segRight, im, hm, hnot]
      · have hyes : Even (m + 1) := hev.mpr hm
        simp [segRight, im, hm, hyes]
    by_cases hm0 : m = 0
    · subst hm0
      have hU : (⋃ (i : Fin ((sortedS S).length - 1)) (_ : i.val < 1), seg0 S i) = seg0 S im := by
        rw [hsplit]
        have hemp : (⋃ (i : Fin ((sortedS S).length - 1)) (_ : i.val < 0), seg0 S i) = ∅ := by
          ext p; simp
        rw [hemp, Set.empty_union]
      rw [hU]
      exact ⟨isConnected_seg0 S im, hRmem⟩
    · obtain ⟨hconn_prev, hjoint_prev⟩ := ih (by omega) (by omega)
      have hjoint_cur : ![((sortedS S)[m]'(by omega)), if Even m then 0 else 1, 0] ∈ seg0 S im := by
        refine ⟨segLeft S im, Set.left_mem_Icc.mpr (le_of_lt (segLeft_lt_segRight S im)), ?_⟩
        rw [bridge0_left]; rfl
      rw [hsplit]
      refine ⟨?_, Or.inr hRmem⟩
      exact IsConnected.union ⟨_, hjoint_prev, hjoint_cur⟩ hconn_prev (isConnected_seg0 S im)

lemma isConnected_strand0 (S : Finset ℝ) (hS : 2 ≤ S.card) : IsConnected (strand0 S) := by
  have hlen : 1 ≤ (sortedS S).length - 1 := by rw [length_sortedS]; omega
  have h := (isConnected_strand0_prefix S ((sortedS S).length - 1) hlen (le_refl _)).1
  have heq : (⋃ (i : Fin ((sortedS S).length - 1)) (_ : i.val < (sortedS S).length - 1), seg0 S i) =
      strand0 S := by
    ext p
    simp only [strand0, Set.mem_iUnion]
    exact ⟨fun ⟨i, _, hp⟩ => ⟨i, hp⟩, fun ⟨i, hp⟩ => ⟨i, i.isLt, hp⟩⟩
  rwa [heq] at h

lemma connectedComponentIn_braidSet_eq_strand0 (S : Finset ℝ) (hS : 2 ≤ S.card) :
    connectedComponentIn (braidSet S) ![S.min' (Finset.card_pos.mp (by omega)), 0, 0] = strand0 S := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hlen : 0 < (sortedS S).length - 1 := by rw [length_sortedS]; omega
  let p0 : Fin 3 → ℝ := ![S.min' hne, 0, 0]
  have hp0_mem : p0 ∈ strand0 S := by
    let i0 : Fin ((sortedS S).length - 1) := ⟨0, hlen⟩
    refine Set.mem_iUnion.mpr ⟨i0, segLeft S i0,
      Set.left_mem_Icc.mpr (le_of_lt (segLeft_lt_segRight S i0)), ?_⟩
    rw [bridge0_left]
    simp only [p0, segLeft, i0, Even.zero, ↓reduceIte]
    rw [sortedS_get_zero hne]
  have hsub1 : strand0 S ⊆ connectedComponentIn (braidSet S) p0 :=
    (isConnected_strand0 S hS).isPreconnected.subset_connectedComponentIn hp0_mem
      (by rw [braidSet_eq_union]; exact Set.subset_union_left)
  have hsub2 : connectedComponentIn (braidSet S) p0 ⊆ strand0 S := by
    have hpre : IsPreconnected (connectedComponentIn (braidSet S) p0) :=
      isPreconnected_connectedComponentIn
    have hcov : connectedComponentIn (braidSet S) p0 ⊆ strand0 S ∪ strand1 S := by
      rw [← braidSet_eq_union]
      exact connectedComponentIn_subset (braidSet S) p0
    have hdisj : (connectedComponentIn (braidSet S) p0 ∩ (strand0 S ∩ strand1 S)).Nonempty → False := by
      rintro ⟨x, _, hx0, hx1⟩
      exact Set.disjoint_left.mp (disjoint_strands S) hx0 hx1
    have hcases := (isPreconnected_iff_subset_of_disjoint_closed.mp hpre)
      (strand0 S) (strand1 S) (isClosed_strand0 S) (isClosed_strand1 S) hcov
      (Set.eq_empty_iff_forall_notMem.mpr fun x hx => hdisj ⟨x, hx⟩)
    rcases hcases with h0 | h1
    · exact h0
    · exfalso
      have hp0_cc : p0 ∈ connectedComponentIn (braidSet S) p0 := hsub1 hp0_mem
      exact Set.disjoint_left.mp (disjoint_strands S) hp0_mem (h1 hp0_cc)
  exact Set.Subset.antisymm hsub2 hsub1

/-- Main topological theorem: the right endpoint `(max S, 0, 0)` lies in the connected component
of `(min S, 0, 0)` inside `braidSet S` if and only if `S.card` is odd. -/
theorem connectedComponentIn_braidSet_iff (S : Finset ℝ) (hS : 2 ≤ S.card) :
    ![S.max' (Finset.card_pos.mp (by omega)), 0, 0] ∈
      connectedComponentIn (braidSet S) ![S.min' (Finset.card_pos.mp (by omega)), 0, 0] ↔
      Odd S.card := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  rw [connectedComponentIn_braidSet_eq_strand0 S hS]
  have hlen_eq : (sortedS S).length = S.card := length_sortedS S
  have hlen1 : 1 ≤ (sortedS S).length - 1 := by omega
  let ilast : Fin ((sortedS S).length - 1) := ⟨(sortedS S).length - 2, by omega⟩
  have hright_last : segRight S ilast = S.max' hne := by
    have heq : ilast.val + 1 = (sortedS S).length - 1 := by dsimp [ilast]; omega
    simp only [segRight, heq]
    exact sortedS_get_last hne
  constructor
  · intro hp
    obtain ⟨i, t, ht, hpeq⟩ := Set.mem_iUnion.mp hp
    have htmax : t = S.max' hne := by
      have h0 := congrArg (fun f => f 0) hpeq
      rw [bridge0_fst] at h0
      exact h0
    have hi_eq : i = ilast := by
      apply Fin.ext
      by_contra hne_i
      have hi_lt : i.val + 1 < (sortedS S).length - 1 := by dsimp [ilast] at hne_i; omega
      have hlt : segRight S i < S.max' hne := by
        rw [← sortedS_get_last hne]
        exact (sortedS_get_lt_iff (by omega) (by omega)).mpr hi_lt
      linarith [ht.2]
    subst hi_eq
    have htR : t = segRight S ilast := htmax.trans hright_last.symm
    subst htR
    have hy := congrArg (fun f => f 1) hpeq
    rw [bridge0_right] at hy
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hy
    have hnot : ¬ Even ilast.val := by
      intro hev; simp [hev] at hy
    have hodd_last : Odd ilast.val := Nat.not_even_iff_odd.mp hnot
    obtain ⟨k, hk⟩ := hodd_last
    refine ⟨k + 1, ?_⟩
    change (sortedS S).length - 2 = 2 * k + 1 at hk
    omega
  · intro hodd
    obtain ⟨k, hk⟩ := hodd
    have hnot_ev : ¬ Even ilast.val := by
      rw [Nat.not_even_iff_odd]
      refine ⟨k - 1, ?_⟩
      change (sortedS S).length - 2 = 2 * (k - 1) + 1
      omega
    refine Set.mem_iUnion.mpr ⟨ilast, segRight S ilast,
      Set.right_mem_Icc.mpr (le_of_lt (segLeft_lt_segRight S ilast)), ?_⟩
    rw [bridge0_right, hright_last]
    simp [hnot_ev]

end

end MO434336

-- ============================================================
-- Section from MO434336/BraidFormula.lean
-- ============================================================

/-!
# First-order translation of the 3D braid into `langU` and disproof of `mo-434336`

Given a hypothetical `(OMA.S_mo_434336.language 3).Formula (Fin 3 ⊕ Fin 3)` deciding
`y ∈ connectedComponentIn A x` uniformly over all `A : Set (Fin 3 → ℝ)`, we substitute the
explicit `langU`-definition of `braidSet S` for the membership predicate and quantify over
`min S` and `max S` to obtain a `langU.Sentence` deciding `Odd S.card` for all `S : Finset ℝ`
with `2 ≤ S.card`, contradicting `no_parity_sentence`.
-/

namespace MO434336

open FirstOrder
noncomputable section

/-! ### Term and formula combinators for `langU` -/

def tZero {β : Type*} : langU.Term β := .func .zero Fin.elim0
def tOne {β : Type*} : langU.Term β := .func .one Fin.elim0
def tNeg {β : Type*} (a : langU.Term β) : langU.Term β := .func .neg ![a]
def tAdd {β : Type*} (a b : langU.Term β) : langU.Term β := .func .add ![a, b]
def tMul {β : Type*} (a b : langU.Term β) : langU.Term β := .func .mul ![a, b]
def tSub {β : Type*} (a b : langU.Term β) : langU.Term β := tAdd a (tNeg b)

lemma realize_tZero {β : Type*} (S : Finset ℝ) (v : β → ℝ) :
    (let _ := realStructU S; (tZero : langU.Term β).realize v) = 0 := rfl

lemma realize_tNeg {β : Type*} (S : Finset ℝ) (v : β → ℝ) (a : langU.Term β) :
    (let _ := realStructU S; (tNeg a).realize v) =
      -(let _ := realStructU S; a.realize v) := rfl

lemma realize_tAdd {β : Type*} (S : Finset ℝ) (v : β → ℝ) (a b : langU.Term β) :
    (let _ := realStructU S; (tAdd a b).realize v) =
      (let _ := realStructU S; a.realize v) + (let _ := realStructU S; b.realize v) := rfl

lemma realize_tMul {β : Type*} (S : Finset ℝ) (v : β → ℝ) (a b : langU.Term β) :
    (let _ := realStructU S; (tMul a b).realize v) =
      (let _ := realStructU S; a.realize v) * (let _ := realStructU S; b.realize v) := rfl

lemma realize_tSub {β : Type*} (S : Finset ℝ) (v : β → ℝ) (a b : langU.Term β) :
    (let _ := realStructU S; (tSub a b).realize v) =
      (let _ := realStructU S; a.realize v) - (let _ := realStructU S; b.realize v) := by
  change (let _ := realStructU S; a.realize v) + -(let _ := realStructU S; b.realize v) = _
  ring

/-- Lift a term across one new bound variable (at `Fin.last l`). -/
def liftTerm {α : Type*} {l : ℕ} (t : langU.Term (α ⊕ Fin l)) : langU.Term (α ⊕ Fin (l + 1)) :=
  t.relabel (Sum.map id Fin.castSucc)

lemma realize_liftTerm {α : Type*} {l : ℕ} (S : Finset ℝ) (v : α → ℝ) (xs : Fin l → ℝ) (a : ℝ)
    (t : langU.Term (α ⊕ Fin l)) :
    (let _ := realStructU S; (liftTerm t).realize (Sum.elim v (Fin.snoc xs a))) =
      (let _ := realStructU S; t.realize (Sum.elim v xs)) := by
  let _ := realStructU S
  unfold liftTerm
  rw [FirstOrder.Language.Term.realize_relabel]
  congr 1
  funext x
  cases x with
  | inl i => rfl
  | inr j => simp

def fNot {α : Type*} {l : ℕ} (φ : langU.BoundedFormula α l) : langU.BoundedFormula α l :=
  φ.imp .falsum

def fOr {α : Type*} {l : ℕ} (φ ψ : langU.BoundedFormula α l) : langU.BoundedFormula α l :=
  (fNot φ).imp ψ

def fAnd {α : Type*} {l : ℕ} (φ ψ : langU.BoundedFormula α l) : langU.BoundedFormula α l :=
  fNot (φ.imp (fNot ψ))

def fEx {α : Type*} {l : ℕ} (φ : langU.BoundedFormula α (l + 1)) : langU.BoundedFormula α l :=
  fNot (FirstOrder.Language.BoundedFormula.all (fNot φ))

def fMemS {α : Type*} {l : ℕ} (t : langU.Term (α ⊕ Fin l)) : langU.BoundedFormula α l :=
  .rel .member ![t]

def fEq {α : Type*} {l : ℕ} (t₁ t₂ : langU.Term (α ⊕ Fin l)) : langU.BoundedFormula α l :=
  .equal t₁ t₂

/-- First-order `t₁ ≤ t₂` over `ℝ` expressed as `∃ z, z * z = t₂ - t₁`. -/
def fLe {α : Type*} {l : ℕ} (t₁ t₂ : langU.Term (α ⊕ Fin l)) : langU.BoundedFormula α l :=
  let z : langU.Term (α ⊕ Fin (l + 1)) := .var (.inr (Fin.last l))
  fEx (fEq (tMul z z) (tSub (liftTerm t₂) (liftTerm t₁)))

/-- First-order `t₁ < t₂` over `ℝ` expressed as `t₁ ≤ t₂ ∧ t₁ ≠ t₂`. -/
def fLt {α : Type*} {l : ℕ} (t₁ t₂ : langU.Term (α ⊕ Fin l)) : langU.BoundedFormula α l :=
  fAnd (fLe t₁ t₂) (fNot (fEq t₁ t₂))

lemma realize_fNot {α : Type*} {l : ℕ} (S : Finset ℝ) (v : α → ℝ) (xs : Fin l → ℝ)
    (φ : langU.BoundedFormula α l) :
    (let _ := realStructU S; (fNot φ).Realize v xs) ↔
      ¬ (let _ := realStructU S; φ.Realize v xs) := by
  let _ := realStructU S
  simp [fNot, FirstOrder.Language.BoundedFormula.Realize]

lemma realize_fOr {α : Type*} {l : ℕ} (S : Finset ℝ) (v : α → ℝ) (xs : Fin l → ℝ)
    (φ ψ : langU.BoundedFormula α l) :
    (let _ := realStructU S; (fOr φ ψ).Realize v xs) ↔
      (let _ := realStructU S; φ.Realize v xs) ∨ (let _ := realStructU S; ψ.Realize v xs) := by
  let _ := realStructU S
  simp only [fOr, FirstOrder.Language.BoundedFormula.Realize, realize_fNot]
  tauto

lemma realize_fAnd {α : Type*} {l : ℕ} (S : Finset ℝ) (v : α → ℝ) (xs : Fin l → ℝ)
    (φ ψ : langU.BoundedFormula α l) :
    (let _ := realStructU S; (fAnd φ ψ).Realize v xs) ↔
      (let _ := realStructU S; φ.Realize v xs) ∧ (let _ := realStructU S; ψ.Realize v xs) := by
  let _ := realStructU S
  simp only [fAnd, FirstOrder.Language.BoundedFormula.Realize, realize_fNot]
  tauto

lemma realize_fEx {α : Type*} {l : ℕ} (S : Finset ℝ) (v : α → ℝ) (xs : Fin l → ℝ)
    (φ : langU.BoundedFormula α (l + 1)) :
    (let _ := realStructU S; (fEx φ).Realize v xs) ↔
      ∃ a : ℝ, (let _ := realStructU S; φ.Realize v (Fin.snoc xs a)) := by
  let _ := realStructU S
  simp only [fEx, FirstOrder.Language.BoundedFormula.Realize, realize_fNot, not_forall, not_not]

lemma realize_fMemS {α : Type*} {l : ℕ} (S : Finset ℝ) (v : α → ℝ) (xs : Fin l → ℝ)
    (t : langU.Term (α ⊕ Fin l)) :
    (let _ := realStructU S; (fMemS t).Realize v xs) ↔
      (let _ := realStructU S; t.realize (Sum.elim v xs)) ∈ S := by
  rfl

lemma realize_fEq {α : Type*} {l : ℕ} (S : Finset ℝ) (v : α → ℝ) (xs : Fin l → ℝ)
    (t₁ t₂ : langU.Term (α ⊕ Fin l)) :
    (let _ := realStructU S; (fEq t₁ t₂).Realize v xs) ↔
      (let _ := realStructU S; t₁.realize (Sum.elim v xs)) =
      (let _ := realStructU S; t₂.realize (Sum.elim v xs)) := by
  rfl

lemma realize_fLe {α : Type*} {l : ℕ} (S : Finset ℝ) (v : α → ℝ) (xs : Fin l → ℝ)
    (t₁ t₂ : langU.Term (α ⊕ Fin l)) :
    (let _ := realStructU S; (fLe t₁ t₂).Realize v xs) ↔
      (let _ := realStructU S; t₁.realize (Sum.elim v xs)) ≤
      (let _ := realStructU S; t₂.realize (Sum.elim v xs)) := by
  let _ := realStructU S
  unfold fLe
  rw [realize_fEx]
  have hstep : ∀ z : ℝ,
      (fEq (tMul (.var (.inr (Fin.last l))) (.var (.inr (Fin.last l))))
        (tSub (liftTerm t₂) (liftTerm t₁))).Realize v (Fin.snoc xs z) ↔
        z * z = t₂.realize (Sum.elim v xs) - t₁.realize (Sum.elim v xs) := by
    intro z
    rw [realize_fEq, realize_tMul, realize_tSub, realize_liftTerm, realize_liftTerm]
    simp
  simp only [hstep]
  constructor
  · rintro ⟨z, hz⟩
    have hnn : 0 ≤ z * z := mul_self_nonneg z
    linarith
  · intro hle
    exact ⟨Real.sqrt (t₂.realize (Sum.elim v xs) - t₁.realize (Sum.elim v xs)),
      Real.mul_self_sqrt (sub_nonneg.mpr hle)⟩

lemma realize_fLt {α : Type*} {l : ℕ} (S : Finset ℝ) (v : α → ℝ) (xs : Fin l → ℝ)
    (t₁ t₂ : langU.Term (α ⊕ Fin l)) :
    (let _ := realStructU S; (fLt t₁ t₂).Realize v xs) ↔
      (let _ := realStructU S; t₁.realize (Sum.elim v xs)) <
      (let _ := realStructU S; t₂.realize (Sum.elim v xs)) := by
  rw [fLt, realize_fAnd, realize_fLe, realize_fNot, realize_fEq, lt_iff_le_and_ne]

/-! ### First-order definition of `braidSet S` inside `langU` -/

/-- `langU`-formula asserting that `(tx, ty, tz) ∈ braidSet S`. -/
def braidAt {α : Type*} {l : ℕ} (tx ty tz : langU.Term (α ⊕ Fin l)) : langU.BoundedFormula α l :=
  -- Quantify `a` (index `l`) and `b` (index `l + 1`)
  let tx₂ : langU.Term (α ⊕ Fin (l + 2)) := liftTerm (liftTerm tx)
  let ty₂ : langU.Term (α ⊕ Fin (l + 2)) := liftTerm (liftTerm ty)
  let tz₂ : langU.Term (α ⊕ Fin (l + 2)) := liftTerm (liftTerm tz)
  let va : langU.Term (α ⊕ Fin (l + 2)) := .var (.inr (Fin.castSucc (Fin.last l)))
  let vb : langU.Term (α ⊕ Fin (l + 2)) := .var (.inr (Fin.last (l + 1)))
  let va₃ : langU.Term (α ⊕ Fin (l + 3)) := liftTerm va
  let vb₃ : langU.Term (α ⊕ Fin (l + 3)) := liftTerm vb
  let vc₃ : langU.Term (α ⊕ Fin (l + 3)) := .var (.inr (Fin.last (l + 2)))
  let hno : langU.BoundedFormula α (l + 2) :=
    FirstOrder.Language.BoundedFormula.all
      ((fMemS vc₃).imp (fNot (fAnd (fLt va₃ vc₃) (fLt vc₃ vb₃))))
  let hupper : langU.BoundedFormula α (l + 2) :=
    fAnd (fEq (tMul ty₂ (tSub vb va)) (tSub tx₂ va))
         (fEq tz₂ (tMul (tSub tx₂ va) (tSub vb tx₂)))
  let hlower : langU.BoundedFormula α (l + 2) :=
    fAnd (fEq (tMul ty₂ (tSub vb va)) (tSub vb tx₂))
         (fEq tz₂ (tNeg (tMul (tSub tx₂ va) (tSub vb tx₂))))
  fEx (fEx
    (fAnd (fMemS va)
      (fAnd (fMemS vb)
        (fAnd (fLt va vb)
          (fAnd hno
            (fAnd (fLe va tx₂)
              (fAnd (fLe tx₂ vb) (fOr hupper hlower))))))))

lemma realize_braidAt {α : Type*} {l : ℕ} (S : Finset ℝ) (v : α → ℝ) (xs : Fin l → ℝ)
    (tx ty tz : langU.Term (α ⊕ Fin l)) :
    (let _ := realStructU S; (braidAt tx ty tz).Realize v xs) ↔
      ![(let _ := realStructU S; tx.realize (Sum.elim v xs)),
        (let _ := realStructU S; ty.realize (Sum.elim v xs)),
        (let _ := realStructU S; tz.realize (Sum.elim v xs))] ∈ braidSet S := by
  let _ := realStructU S
  unfold braidAt
  simp only [realize_fEx, realize_fAnd, realize_fOr, realize_fMemS, realize_fLt, realize_fLe,
    realize_fEq, realize_fNot, realize_tMul, realize_tSub, realize_tNeg,
    FirstOrder.Language.BoundedFormula.Realize,
    realize_liftTerm]
  simp only [braidSet, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hvar : ∀ (a b : ℝ),
      (FirstOrder.Language.Term.var (L := langU) (Sum.inr (Fin.castSucc (Fin.last l)))).realize
        (Sum.elim v (Fin.snoc (Fin.snoc xs a) b)) = a ∧
      (FirstOrder.Language.Term.var (L := langU) (Sum.inr (Fin.last (l + 1)))).realize
        (Sum.elim v (Fin.snoc (Fin.snoc xs a) b)) = b := by
    intro a b; simp
  have hvar3 : ∀ (a b c : ℝ),
      (FirstOrder.Language.Term.var (L := langU) (Sum.inr (Fin.last (l + 2)))).realize
        (Sum.elim v (Fin.snoc (Fin.snoc (Fin.snoc xs a) b) c)) = c := by
    intro a b c; simp
  constructor
  · rintro ⟨a, b, h⟩
    simp only [(hvar a b).1, (hvar a b).2, hvar3 a b] at h
    exact ⟨a, h.1, b, h.2.1, h.2.2⟩
  · rintro ⟨a, ha, b, hb, hrest⟩
    refine ⟨a, b, ?_⟩
    simp only [(hvar a b).1, (hvar a b).2, hvar3 a b]
    exact ⟨ha, hb, hrest⟩

/-! ### Syntactic translation from `language 3` to `langU` -/

/-- Cast a term from `OMA.S_mo_434336.language 3` to `langU` (identical function symbols). -/
def castTerm {α : Type*} : (OMA.S_mo_434336.language 3).Term α → langU.Term α
  | .var x => .var x
  | .func f ts => .func f (fun i => castTerm (ts i))

lemma realize_castTerm {α : Type*} (S : Finset ℝ) (v : α → ℝ)
    (t : (OMA.S_mo_434336.language 3).Term α) :
    (let _ := realStructU S; (castTerm t).realize v) =
      (let _ := OMA.S_mo_434336.realStructure (braidSet S); t.realize v) := by
  induction t with
  | var x => rfl
  | func f ts ih =>
    cases f with
    | add =>
      change (let _ := realStructU S; (castTerm (ts 0)).realize v) +
        (let _ := realStructU S; (castTerm (ts 1)).realize v) =
        (let _ := OMA.S_mo_434336.realStructure (braidSet S); (ts 0).realize v) +
        (let _ := OMA.S_mo_434336.realStructure (braidSet S); (ts 1).realize v)
      rw [ih 0, ih 1]
    | mul =>
      change (let _ := realStructU S; (castTerm (ts 0)).realize v) *
        (let _ := realStructU S; (castTerm (ts 1)).realize v) =
        (let _ := OMA.S_mo_434336.realStructure (braidSet S); (ts 0).realize v) *
        (let _ := OMA.S_mo_434336.realStructure (braidSet S); (ts 1).realize v)
      rw [ih 0, ih 1]
    | neg =>
      change -(let _ := realStructU S; (castTerm (ts 0)).realize v) =
        -(let _ := OMA.S_mo_434336.realStructure (braidSet S); (ts 0).realize v)
      rw [ih 0]
    | zero => rfl
    | one => rfl

/-- Substitute `braidAt` for every atomic `SetRelation.member` in a `language 3` bounded formula. -/
def substBraid {α : Type*} :
    ∀ {l : ℕ}, (OMA.S_mo_434336.language 3).BoundedFormula α l → langU.BoundedFormula α l
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (castTerm t₁) (castTerm t₂)
  | _, .rel r ts =>
    match r with
    | .member => braidAt (castTerm (ts 0)) (castTerm (ts 1)) (castTerm (ts 2))
  | _, .imp φ₁ φ₂ => .imp (substBraid φ₁) (substBraid φ₂)
  | _, .all φ₁ => .all (substBraid φ₁)

lemma realize_substBraid {α : Type*} (S : Finset ℝ) :
    ∀ {l : ℕ} (ψ : (OMA.S_mo_434336.language 3).BoundedFormula α l) (v : α → ℝ) (xs : Fin l → ℝ),
      (let _ := realStructU S; (substBraid ψ).Realize v xs) ↔
      (let _ := OMA.S_mo_434336.realStructure (braidSet S); ψ.Realize v xs)
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, xs => by
    change (let _ := realStructU S; (castTerm t₁).realize (Sum.elim v xs)) =
        (let _ := realStructU S; (castTerm t₂).realize (Sum.elim v xs)) ↔
      (let _ := OMA.S_mo_434336.realStructure (braidSet S); t₁.realize (Sum.elim v xs)) =
        (let _ := OMA.S_mo_434336.realStructure (braidSet S); t₂.realize (Sum.elim v xs))
    rw [realize_castTerm, realize_castTerm]
  | _, .rel .member ts, v, xs => by
    dsimp only [substBraid]
    rw [realize_braidAt]
    have hvec :
        ![(let _ := realStructU S; (castTerm (ts 0)).realize (Sum.elim v xs)),
          (let _ := realStructU S; (castTerm (ts 1)).realize (Sum.elim v xs)),
          (let _ := realStructU S; (castTerm (ts 2)).realize (Sum.elim v xs))] =
        (fun i : Fin 3 => let _ := OMA.S_mo_434336.realStructure (braidSet S);
          (ts i).realize (Sum.elim v xs)) := by
      funext i
      fin_cases i <;> simp [realize_castTerm]
    rw [hvec]
    rfl
  | _, .imp φ₁ φ₂, v, xs =>
    imp_congr (realize_substBraid S φ₁ v xs) (realize_substBraid S φ₂ v xs)
  | _, .all φ₁, v, xs =>
    forall_congr' fun a => realize_substBraid S φ₁ v (Fin.snoc xs a)

/-! ### Substituting terms for free variables to form a `langU.Sentence` -/

/-- Substitute `env : α → langU.Term (Empty ⊕ Fin k)` for free variables `α` in a term with `l`
bound variables, producing a term in `Empty ⊕ Fin (k + l)`. -/
def substFreeTerm {α : Type*} {k : ℕ} (env : α → langU.Term (Empty ⊕ Fin k)) (l : ℕ) :
    langU.Term (α ⊕ Fin l) → langU.Term (Empty ⊕ Fin (k + l))
  | .var (.inl a) => (env a).relabel (Sum.map id (Fin.castAdd l))
  | .var (.inr j) => .var (.inr (Fin.natAdd k j))
  | .func f ts => .func f (fun i => substFreeTerm env l (ts i))

lemma realize_substFreeTerm {α : Type*} {k : ℕ} (S : Finset ℝ)
    (env : α → langU.Term (Empty ⊕ Fin k)) (l : ℕ) (u : Fin k → ℝ) (xs : Fin l → ℝ)
    (t : langU.Term (α ⊕ Fin l)) :
    (let _ := realStructU S; (substFreeTerm env l t).realize (Sum.elim Empty.elim (Fin.append u xs))) =
      (let _ := realStructU S; t.realize (Sum.elim (fun a => (env a).realize (Sum.elim Empty.elim u)) xs)) := by
  let _ := realStructU S
  induction t with
  | var x =>
    cases x with
    | inl a =>
      simp only [substFreeTerm, FirstOrder.Language.Term.realize_relabel, FirstOrder.Language.Term.realize_var,
        Sum.elim_inl]
      congr 1
      funext y
      cases y with
      | inl e => exact Empty.elim e
      | inr j => simp [Fin.append_left]
    | inr j =>
      simp [substFreeTerm, Fin.append_right]
  | func f ts ih =>
    cases f with
    | add =>
      change (substFreeTerm env l (ts 0)).realize _ + (substFreeTerm env l (ts 1)).realize _ =
        (ts 0).realize _ + (ts 1).realize _
      rw [ih 0, ih 1]
    | mul =>
      change (substFreeTerm env l (ts 0)).realize _ * (substFreeTerm env l (ts 1)).realize _ =
        (ts 0).realize _ * (ts 1).realize _
      rw [ih 0, ih 1]
    | neg =>
      change -(substFreeTerm env l (ts 0)).realize _ = -(ts 0).realize _
      rw [ih 0]
    | zero => rfl
    | one => rfl

/-- Substitute `env : α → langU.Term (Empty ⊕ Fin k)` for free variables `α` in a bounded formula. -/
def substFreeFormula {α : Type*} {k : ℕ} (env : α → langU.Term (Empty ⊕ Fin k)) :
    ∀ {l : ℕ}, langU.BoundedFormula α l → langU.BoundedFormula Empty (k + l)
  | _, .falsum => .falsum
  | l, .equal t₁ t₂ => .equal (substFreeTerm env l t₁) (substFreeTerm env l t₂)
  | l, .rel r ts => .rel r (fun i => substFreeTerm env l (ts i))
  | _, .imp φ₁ φ₂ => .imp (substFreeFormula env φ₁) (substFreeFormula env φ₂)
  | _, .all φ₁ => .all (substFreeFormula env φ₁)

lemma realize_substFreeFormula {α : Type*} {k : ℕ} (S : Finset ℝ)
    (env : α → langU.Term (Empty ⊕ Fin k)) (u : Fin k → ℝ) :
    ∀ {l : ℕ} (φ : langU.BoundedFormula α l) (xs : Fin l → ℝ),
      (let _ := realStructU S; (substFreeFormula env φ).Realize Empty.elim (Fin.append u xs)) ↔
      (let _ := realStructU S; φ.Realize (fun a => (env a).realize (Sum.elim Empty.elim u)) xs)
  | _, .falsum, _ => Iff.rfl
  | l, .equal t₁ t₂, xs => by
    let _ := realStructU S
    simp only [substFreeFormula, FirstOrder.Language.BoundedFormula.Realize]
    rw [realize_substFreeTerm S env l u xs t₁, realize_substFreeTerm S env l u xs t₂]
  | l, .rel .member ts, xs => by
    let _ := realStructU S
    change (substFreeTerm env l (ts 0)).realize (Sum.elim Empty.elim (Fin.append u xs)) ∈ S ↔
      (ts 0).realize (Sum.elim (fun a => (env a).realize (Sum.elim Empty.elim u)) xs) ∈ S
    rw [realize_substFreeTerm S env l u xs (ts 0)]
  | _, .imp φ₁ φ₂, xs =>
    imp_congr (realize_substFreeFormula S env u φ₁ xs) (realize_substFreeFormula S env u φ₂ xs)
  | _, .all φ₁, xs => by
    let _ := realStructU S
    change (∀ a : ℝ, (substFreeFormula env φ₁).Realize Empty.elim (Fin.snoc (Fin.append u xs) a)) ↔
      ∀ a : ℝ, φ₁.Realize (fun a => (env a).realize (Sum.elim Empty.elim u)) (Fin.snoc xs a)
    refine forall_congr' fun a => ?_
    rw [← append_snoc_eq_snoc_append]
    exact realize_substFreeFormula S env u φ₁ (Fin.snoc xs a)

/-! ### Putting everything together: disproof of `OMA.S_mo_434336.main` -/

/-- Environment binding `x ↦ (xMin, 0, 0)` and `y ↦ (xMax, 0, 0)` where `xMin = var 0`, `xMax = var 1`. -/
def braidEndpointEnv : Fin 3 ⊕ Fin 3 → langU.Term (Empty ⊕ Fin 2)
  | .inl ⟨0, _⟩ => .var (.inr 0)
  | .inl ⟨1, _⟩ => tZero
  | .inl ⟨2, _⟩ => tZero
  | .inr ⟨0, _⟩ => .var (.inr 1)
  | .inr ⟨1, _⟩ => tZero
  | .inr ⟨2, _⟩ => tZero

/-- Build the `langU.Sentence` expressing `∃ xMin = min S, ∃ xMax = max S, φ (xMin, 0, 0) (xMax, 0, 0)`
over `braidSet S`. -/
def paritySentence (φ : (OMA.S_mo_434336.language 3).Formula (Fin 3 ⊕ Fin 3)) : langU.Sentence :=
  let vMin : langU.Term (Empty ⊕ Fin 2) := .var (.inr 0)
  let vMax : langU.Term (Empty ⊕ Fin 2) := .var (.inr 1)
  let vMin₃ : langU.Term (Empty ⊕ Fin 3) := liftTerm vMin
  let vMax₃ : langU.Term (Empty ⊕ Fin 3) := liftTerm vMax
  let vc : langU.Term (Empty ⊕ Fin 3) := .var (.inr (Fin.last 2))
  let isMin : langU.BoundedFormula Empty 2 :=
    fAnd (fMemS vMin) (FirstOrder.Language.BoundedFormula.all ((fMemS vc).imp (fLe vMin₃ vc)))
  let isMax : langU.BoundedFormula Empty 2 :=
    fAnd (fMemS vMax) (FirstOrder.Language.BoundedFormula.all ((fMemS vc).imp (fLe vc vMax₃)))
  let body : langU.BoundedFormula Empty 2 := substFreeFormula braidEndpointEnv (substBraid φ)
  fEx (fEx (fAnd isMin (fAnd isMax body)))

lemma realize_paritySentence (φ : (OMA.S_mo_434336.language 3).Formula (Fin 3 ⊕ Fin 3))
    (hφ : ∀ (A : Set (Fin 3 → ℝ)) (x y : Fin 3 → ℝ),
      letI := OMA.S_mo_434336.realStructure A
      φ.Realize (Sum.elim x y) ↔ y ∈ connectedComponentIn A x)
    (S : Finset ℝ) (hS : 2 ≤ S.card) :
    (let _ := realStructU S; (paritySentence φ).Realize ℝ) ↔ Odd S.card := by
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  let _ := realStructU S
  have hsent : (paritySentence φ).Realize ℝ ↔
      FirstOrder.Language.BoundedFormula.Realize (paritySentence φ)
        (Empty.elim : Empty → ℝ) (Fin.elim0 : Fin 0 → ℝ) := by
    rw [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize]
    convert Iff.rfl
  rw [hsent]
  unfold paritySentence
  simp only [realize_fEx, realize_fAnd, realize_fMemS, realize_fLe, realize_liftTerm,
    FirstOrder.Language.BoundedFormula.Realize]
  have hbody_iff : ∀ a b : ℝ,
      (substFreeFormula braidEndpointEnv (substBraid φ)).Realize Empty.elim
        (Fin.snoc (Fin.snoc Fin.elim0 a) b) ↔
      ![b, 0, 0] ∈ connectedComponentIn (braidSet S) ![a, 0, 0] := by
    intro a b
    let u : Fin 2 → ℝ := Fin.snoc (Fin.snoc Fin.elim0 a) b
    have hu : Fin.append u Fin.elim0 = u := append_zero_eq u Fin.elim0
    have h1 := realize_substFreeFormula S braidEndpointEnv u (substBraid φ) Fin.elim0
    rw [hu] at h1
    rw [h1]
    have h2 := realize_substBraid S φ
      (fun r => (braidEndpointEnv r).realize (Sum.elim Empty.elim u)) Fin.elim0
    rw [h2]
    have henv : (fun r => (braidEndpointEnv r).realize (Sum.elim Empty.elim u)) =
        Sum.elim ![a, 0, 0] ![b, 0, 0] := by
      funext r
      rcases r with i | j
      · fin_cases i
        · simp only [braidEndpointEnv, u, FirstOrder.Language.Term.realize_var, Sum.elim_inr]
          change Fin.snoc (α := fun _ => ℝ) (Fin.snoc Fin.elim0 a) b (Fin.castSucc (Fin.last 0)) = a
          rw [Fin.snoc_castSucc, Fin.snoc_last]
        · simp [braidEndpointEnv, realize_tZero]
        · simp [braidEndpointEnv, realize_tZero]
      · fin_cases j
        · simp only [braidEndpointEnv, u, FirstOrder.Language.Term.realize_var, Sum.elim_inr]
          exact Fin.snoc_last (α := fun _ => ℝ) b _
        · simp [braidEndpointEnv, realize_tZero]
        · simp [braidEndpointEnv, realize_tZero]
    rw [henv]
    have h3 := hφ (braidSet S) ![a, 0, 0] ![b, 0, 0]
    let _ := OMA.S_mo_434336.realStructure (braidSet S)
    refine Iff.trans ?_ h3
    rw [FirstOrder.Language.Formula.Realize]
    convert Iff.rfl
  have hvar01 : ∀ a b : ℝ,
      (FirstOrder.Language.Term.var (L := langU) (Sum.inr (0 : Fin 2))).realize
        (Sum.elim Empty.elim (Fin.snoc (Fin.snoc Fin.elim0 a) b)) = a ∧
      (FirstOrder.Language.Term.var (L := langU) (Sum.inr (1 : Fin 2))).realize
        (Sum.elim Empty.elim (Fin.snoc (Fin.snoc Fin.elim0 a) b)) = b := by
    intro a b
    refine ⟨?_, ?_⟩
    · change Fin.snoc (α := fun _ => ℝ) (Fin.snoc Fin.elim0 a) b (Fin.castSucc (Fin.last 0)) = a
      rw [Fin.snoc_castSucc, Fin.snoc_last]
    · simp only [FirstOrder.Language.Term.realize_var, Sum.elim_inr]
      exact Fin.snoc_last (α := fun _ => ℝ) b _
  have hvar2 : ∀ a b c : ℝ,
      (FirstOrder.Language.Term.var (L := langU) (Sum.inr (Fin.last 2))).realize
        (Sum.elim Empty.elim (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 a) b) c)) = c := by
    intro a b c
    simp only [FirstOrder.Language.Term.realize_var, Sum.elim_inr]
    exact Fin.snoc_last (α := fun _ => ℝ) c _
  simp only [hbody_iff, (hvar01 _ _).1, (hvar01 _ _).2, hvar2]
  rw [← connectedComponentIn_braidSet_iff S hS]
  constructor
  · rintro ⟨a, b, ⟨haS, haMin⟩, ⟨hbS, hbMax⟩, hcc⟩
    have ha_eq : a = S.min' hne := le_antisymm (haMin _ (S.min'_mem hne)) (Finset.min'_le S a haS)
    have hb_eq : b = S.max' hne := le_antisymm (Finset.le_max' S b hbS) (hbMax _ (S.max'_mem hne))
    rwa [ha_eq, hb_eq] at hcc
  · intro hcc
    exact ⟨S.min' hne, S.max' hne,
      ⟨S.min'_mem hne, fun c hc => Finset.min'_le S c hc⟩,
      ⟨S.max'_mem hne, fun c hc => Finset.le_max' S c hc⟩, hcc⟩

/-- Full disproof of `OMA.S_mo_434336.main`. -/
theorem disproof_mo_434336 :
    ¬ (∀ n : ℕ, 0 < n →
      ∃ φ : (OMA.S_mo_434336.language n).Formula (Fin n ⊕ Fin n),
        ∀ (A : Set (Fin n → ℝ)) (x y : Fin n → ℝ),
          letI := OMA.S_mo_434336.realStructure A
          φ.Realize (Sum.elim x y) ↔ y ∈ connectedComponentIn A x) := by
  intro hmain
  obtain ⟨φ, hφ⟩ := hmain 3 (by omega)
  exact no_parity_sentence ⟨paritySentence φ, fun S hS => realize_paritySentence φ hφ S hS⟩

end

end MO434336

/-- Disproof of `OMA.S_mo_434336.main`: no uniform first-order formula defines
connected components in `R^n` for every `n > 0` (refuted at `n = 3`). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_434336.main) :=
  MO434336.disproof_mo_434336
