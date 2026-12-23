import OMAStatements.S_mo_112232
import Mathlib

open Finset MvPolynomial Matrix Module

namespace E15
open OMA.S_mo_112232

theorem mem_deg {n D : ℕ} {b : Fin n →₀ ℕ} : b ∈ (univ : Finset (Fin n)).finsuppAntidiag D ↔ b.degree = D := by
  rw [mem_finsuppAntidiag, Finsupp.degree_eq_sum]; simp

theorem ofCoeffs_apply (n d : ℕ) (c : Exp n d → ℂ) : ofCoeffs n d c = ∑ a, monomial a.val (c a) := rfl

theorem coeff_ofCoeffs (n d : ℕ) (c : Exp n d → ℂ) (a : Exp n d) : coeff a.val (ofCoeffs n d c) = c a := by
  rw [ofCoeffs_apply, coeff_sum]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    rw [coeff_monomial, if_neg]
    intro h; exact hb (Subtype.ext h)
  · simp

theorem ofCoeffs_injective (n d : ℕ) : Function.Injective (ofCoeffs n d) := by
  intro c c' h
  funext a
  rw [← coeff_ofCoeffs n d c a, ← coeff_ofCoeffs n d c' a, h]

theorem ofCoeffs_hom (n d : ℕ) (c : Exp n d → ℂ) : (ofCoeffs n d c).IsHomogeneous d := by
  rw [ofCoeffs_apply]
  apply IsHomogeneous.sum
  intro a _
  apply isHomogeneous_monomial
  exact mem_deg.mp a.2

theorem ofCoeffs_coeff_eq {n D : ℕ} (q : Poly n) (hq : q.IsHomogeneous D) :
    ofCoeffs n D (fun a => coeff a.val q) = q := by
  ext b
  rw [ofCoeffs_apply, coeff_sum]
  by_cases hb : b ∈ (univ : Finset (Fin n)).finsuppAntidiag D
  · rw [Finset.sum_eq_single (⟨b, hb⟩ : Exp n D)]
    · simp
    · intro a _ ha
      rw [coeff_monomial, if_neg]
      intro h; exact ha (Subtype.ext h)
    · simp
  · rw [Finset.sum_eq_zero, hq.coeff_eq_zero]
    · intro h; exact hb (mem_deg.mpr h)
    · intro a _
      rw [coeff_monomial, if_neg]
      intro h; exact hb (h ▸ a.2)

theorem diffWord_hom {n : ℕ} (w : List (Fin n)) : ∀ (p : Poly n) (e : ℕ), p.IsHomogeneous e →
    (diffWord w p).IsHomogeneous (e - w.length) := by
  induction w with
  | nil => intro p e h; simpa [diffWord] using h
  | cons i w ih =>
    intro p e h
    have := ih (pderiv i p) (e - 1) h.pderiv
    simp only [diffWord, LinearMap.coe_comp, Function.comp_apply, List.length_cons]
    rwa [Nat.sub_sub, Nat.add_comm 1] at this

theorem shifted_apply {n k l : ℕ} (c : Column n k l) (p : Poly n) :
    shifted c p = monomial c.2.val 1 * diffWord (List.ofFn c.1) p := rfl

theorem shifted_hom {n d k l : ℕ} (c : Column n k l) (p : Poly n) (hp : p.IsHomogeneous d) :
    (shifted c p).IsHomogeneous (d - k + l) := by
  rw [shifted_apply, Nat.add_comm]
  apply IsHomogeneous.mul
  · exact isHomogeneous_monomial _ (mem_deg.mp c.2.2)
  · simpa using diffWord_hom (List.ofFn c.1) p d hp

theorem matrix_col {n d k l : ℕ} (c : Exp n d → ℂ) (col : Column n k l) :
    shifted col (ofCoeffs n d c) = ofCoeffs n (d - k + l) ((matrix n d k l c).col col) := by
  rw [← ofCoeffs_coeff_eq _ (shifted_hom col _ (ofCoeffs_hom n d c))]
  rfl

theorem finrank_eq_rank (n d k l : ℕ) (c : Exp n d → ℂ) :
    finrank ℂ (shiftedSpan k l (ofCoeffs n d c)) = (matrix n d k l c).rank := by
  rw [Matrix.rank_eq_finrank_span_cols]
  have h1 : Set.range (fun col : Column n k l => shifted col (ofCoeffs n d c)) =
      (ofCoeffs n (d - k + l)) '' Set.range (matrix n d k l c).col := by
    rw [← Set.range_comp]
    congr 1
    funext col
    exact matrix_col c col
  unfold shiftedSpan
  rw [h1, Submodule.span_image]
  exact (Submodule.equivMapOfInjective _ (ofCoeffs_injective n (d - k + l)) _).finrank_eq.symm



theorem e15_minor_exists {m n K : Type*} [Field K] [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m n K) :
    ∃ (e : Fin A.rank → m) (g : Fin A.rank → n), (A.submatrix e g).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' (K := K) A.col
  have hκ : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  set B : Matrix m κ K := A.submatrix id a with hB
  have hBcol : B.col = A.col ∘ a := by ext j i; simp [B]
  have hcardκ : Fintype.card κ = A.rank := by
    rw [A.rank_eq_finrank_span_cols, ← hsp]; exact linearIndependent_iff_card_eq_finrank_span.mp hli
  have hBrank : B.rank = Fintype.card κ := by
    rw [B.rank_eq_finrank_span_cols, hBcol]; exact (linearIndependent_iff_card_eq_finrank_span.mp hli).symm
  obtain ⟨ρ, b, hb, hsp2, hli2⟩ := exists_linearIndependent' (K := K) B.row
  have hρ : Finite ρ := Finite.of_injective b hb
  have : Fintype ρ := Fintype.ofFinite ρ
  have hcardρ : Fintype.card ρ = A.rank := by
    rw [← hcardκ, ← hBrank, B.rank_eq_finrank_span_row, ← hsp2]
    exact linearIndependent_iff_card_eq_finrank_span.mp hli2
  set C : Matrix ρ κ K := A.submatrix b a with hC
  have hCrow : C.row = B.row ∘ b := by ext i j; simp [C, B]
  have hCrank : C.rank = Fintype.card ρ := by
    apply LinearIndependent.rank_matrix
    rw [hCrow]; exact hli2
  let e1 : Fin A.rank ≃ ρ := (Fintype.equivFinOfCardEq hcardρ).symm
  let e2 : Fin A.rank ≃ κ := (Fintype.equivFinOfCardEq hcardκ).symm
  refine ⟨b ∘ e1, a ∘ e2, ?_⟩
  set D : Matrix (Fin A.rank) (Fin A.rank) K := A.submatrix (b ∘ e1) (a ∘ e2) with hD
  have hDC : D = C.submatrix e1 e2 := by ext i j; simp [D, C]
  have hDrank : D.rank = A.rank := by
    rw [hDC, rank_submatrix, hCrank, hcardρ]
  have hDli : LinearIndependent K D.row := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    have := D.rank_eq_finrank_span_row
    rw [hDrank] at this
    rw [Fintype.card_fin]; exact this
  have hu : IsUnit D := (Matrix.linearIndependent_rows_iff_isUnit).mp hDli
  exact ((Matrix.isUnit_iff_isUnit_det D).mp hu).ne_zero

theorem e15_rank_ge_of_minor {m n K : Type*} [Field K] [Fintype m] [Fintype n] (A : Matrix m n K)
    (r : ℕ) (e : Fin r → m) (g : Fin r → n) (h : (A.submatrix e g).det ≠ 0) : r ≤ A.rank := by
  have := rank_of_det_ne_zero h
  rw [Fintype.card_fin] at this
  rw [← this]; exact rank_submatrix_le A e g

theorem det_hom {σ : Type*} {r : ℕ} (M : Matrix (Fin r) (Fin r) (MvPolynomial σ ℂ))
    (h : ∀ i j, (M i j).IsHomogeneous 1) : M.det.IsHomogeneous r := by
  rw [Matrix.det_apply']
  apply IsHomogeneous.sum
  intro s _
  rw [← map_intCast (C : ℂ →+* MvPolynomial σ ℂ)]
  have := (IsHomogeneous.prod univ (fun i => M (s i) i) (fun _ => 1) (fun i _ => h (s i) i)).C_mul
    ((((Equiv.Perm.sign s : ℤˣ) : ℤ) : ℂ))
  simpa using this

theorem grid {σ : Type*} [Fintype σ] (B : ℕ) (P : MvPolynomial σ ℂ) (hP : P ≠ 0)
    (hdeg : P.totalDegree ≤ B) : ∃ x : σ → Fin (B + 1), eval (fun i => ((x i).val : ℂ)) P ≠ 0 := by
  by_contra hcon
  push Not at hcon
  apply hP
  apply eq_zero_of_eval_zero_at_prod_finset P (fun _ => (range (B + 1)).image (fun k : ℕ => (k : ℂ)))
  · intro i
    rw [card_image_of_injective _ Nat.cast_injective, card_range]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree P i).trans hdeg)
  · intro x hx
    have hx' : ∀ i, ∃ k : Fin (B + 1), ((k.val : ℕ) : ℂ) = x i := by
      intro i
      obtain ⟨k, hk, hkx⟩ := Finset.mem_image.mp (hx i)
      exact ⟨⟨k, Finset.mem_range.mp hk⟩, hkx⟩
    choose y hy using hx'
    have : (fun i => ((y i).val : ℂ)) = x := funext hy
    rw [← this]; exact hcon y

noncomputable def Mp (n d k l : ℕ) : Matrix (Exp n (d - k + l)) (Column n k l) (MvPolynomial (Exp n d) ℂ) :=
  fun a col => ∑ i, C (entry n d k l a col (fun j => if i = j then 1 else 0)) * X i

theorem eval_Mp (n d k l : ℕ) (c : Exp n d → ℂ) (a : Exp n (d - k + l)) (col : Column n k l) :
    eval c (Mp n d k l a col) = matrix n d k l c a col := by
  classical
  simp only [Mp, map_sum, map_mul, eval_C, eval_X, matrix]
  rw [LinearMap.pi_apply_eq_sum_univ (entry n d k l a col) c]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [smul_eq_mul, mul_comm]

theorem minor_eval (n d k l : ℕ) {r : ℕ} (e : Fin r → Exp n (d - k + l)) (g : Fin r → Column n k l)
    (c : Exp n d → ℂ) :
    eval c ((Mp n d k l).submatrix e g).det = ((matrix n d k l c).submatrix e g).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [eval_Mp]

theorem minor_deg (n d k l : ℕ) {r : ℕ} (e : Fin r → Exp n (d - k + l)) (g : Fin r → Column n k l) :
    ((Mp n d k l).submatrix e g).det.totalDegree ≤ r := by
  apply IsHomogeneous.totalDegree_le
  apply det_hom
  intro i j
  apply IsHomogeneous.sum
  intro x _
  exact isHomogeneous_C_mul_X _ _

theorem rank_le_bound (n d k l : ℕ) (c : Exp n d → ℂ) : (matrix n d k l c).rank ≤ bound n d k l :=
  le_min (rank_le_card_height _) (rank_le_card_width _)

theorem rank_le_answer (n d k l : ℕ) (c : Exp n d → ℂ) : (matrix n d k l c).rank ≤ answer n d k l := by
  classical
  obtain ⟨e, g, hdet⟩ := e15_minor_exists (matrix n d k l c)
  set P := ((Mp n d k l).submatrix e g).det
  have hP : P ≠ 0 := by
    intro h0
    apply hdet
    rw [← minor_eval n d k l e g c]
    simp [P, h0]
  obtain ⟨x, hx⟩ := grid (bound n d k l) P hP ((minor_deg n d k l e g).trans (rank_le_bound n d k l c))
  rw [minor_eval] at hx
  refine (e15_rank_ge_of_minor _ _ e g hx).trans ?_
  unfold answer
  exact Finset.le_sup (f := fun x : Exp n d → Fin (bound n d k l + 1) =>
    (matrix n d k l (fun i => ((x i).val : ℂ))).rank) (Finset.mem_univ x)

theorem part1 (n d k l : ℕ) (c : Exp n d → ℂ) :
    finrank ℂ (shiftedSpan k l (ofCoeffs n d c)) ≤ answer n d k l := by
  rw [finrank_eq_rank]; exact rank_le_answer n d k l c

theorem part2 (n d k l : ℕ) : ∃ p : MvPolynomial (Exp n d) ℂ, p ≠ 0 ∧ p.totalDegree ≤ answer n d k l ∧
      ∀ c : Exp n d → ℂ, eval c p ≠ 0 →
        finrank ℂ (shiftedSpan k l (ofCoeffs n d c)) = answer n d k l := by
  classical
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup (univ : Finset (Exp n d → Fin (bound n d k l + 1)))
    univ_nonempty (fun x => (matrix n d k l (fun i => ((x i).val : ℂ))).rank)
  have hans : answer n d k l = (matrix n d k l (fun i => ((x i).val : ℂ))).rank := hx
  obtain ⟨e, g, hdet⟩ := e15_minor_exists (matrix n d k l (fun i => ((x i).val : ℂ)))
  refine ⟨((Mp n d k l).submatrix e g).det, ?_, ?_, ?_⟩
  · intro h0
    apply hdet
    rw [← minor_eval n d k l e g]
    simp [h0]
  · rw [hans]; exact minor_deg n d k l e g
  · intro c hc
    rw [minor_eval] at hc
    apply le_antisymm (part1 n d k l c)
    rw [finrank_eq_rank, hans]
    exact e15_rank_ge_of_minor _ _ e g hc

theorem card_exp (n D : ℕ) : Fintype.card (Exp n D) = (n + D - 1).choose D := by
  rw [Fintype.card_coe, card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_fin]

theorem dw_rep {n : ℕ} (i : Fin n) : ∀ (k e : ℕ) (c : ℂ),
    diffWord (List.replicate k i) (monomial (Finsupp.single i e) c) =
      monomial (Finsupp.single i (e - k)) (c * (e.descFactorial k : ℂ)) := by
  intro k
  induction k with
  | zero => intro e c; simp [diffWord]
  | succ k ih =>
    intro e c
    simp only [List.replicate_succ, diffWord, LinearMap.coe_comp, Function.comp_apply,
      Derivation.coeFn_coe]
    rw [pderiv_monomial_single, ih]
    rcases e with _ | e
    · simp
    · rw [Nat.succ_descFactorial_succ]
      congr 1
      · congr 1; simp
      · push_cast; ring

noncomputable def psum (n d : ℕ) : Poly n := ∑ j : Fin n, monomial (Finsupp.single j d) (1 : ℂ)

theorem psum_hom (n d : ℕ) : (psum n d).IsHomogeneous d := by
  apply IsHomogeneous.sum
  intro j _
  apply isHomogeneous_monomial
  simp

theorem pderiv_psum (n d : ℕ) (i : Fin n) :
    pderiv i (psum n d) = pderiv i (monomial (Finsupp.single i d) (1 : ℂ)) := by
  rw [psum, map_sum, Finset.sum_eq_single i]
  · intro j _ hj
    rw [pderiv_monomial]
    simp [hj]
  · simp

theorem dw_psum (n d k : ℕ) (hk : 0 < k) (i : Fin n) :
    diffWord (List.replicate k i) (psum n d) =
      monomial (Finsupp.single i (d - k)) ((d.descFactorial k : ℂ)) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h := dw_rep i (k + 1) d 1
  simp only [List.replicate_succ, diffWord, LinearMap.coe_comp, Function.comp_apply,
    Derivation.coeFn_coe] at h ⊢
  rw [pderiv_psum, h, one_mul]

theorem pigeon {n D t l : ℕ} (hn : 0 < n) (hD : D = t + l) (hl : (n - 1) * (t - 1) ≤ l)
    (a : Exp n D) : ∃ i, t ≤ a.val i := by
  by_contra h
  push Not at h
  have hsum : ∑ i, a.val i = D := by
    have := a.2; rw [mem_finsuppAntidiag] at this; exact this.1
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have ht : 0 < t := lt_of_le_of_lt (Nat.zero_le _) (h 0)
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have hle : ∑ i, a.val i ≤ ∑ _i : Fin (n' + 1), t' :=
    Finset.sum_le_sum (fun i _ => Nat.lt_succ_iff.mp (h i))
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hle
  simp only [Nat.add_sub_cancel] at hl
  nlinarith

theorem mono_mem (n d k l : ℕ) (hn : 0 < n) (hk : 0 < k) (hkd : k ≤ d)
    (hl : (n - 1) * (d - k - 1) ≤ l) (a : Exp n (d - k + l)) :
    monomial a.val (1 : ℂ) ∈ shiftedSpan k l (psum n d) := by
  obtain ⟨i, hi⟩ := pigeon hn rfl hl a
  have hle : Finsupp.single i (d - k) ≤ a.val := Finsupp.single_le_iff.mpr hi
  have hmem : a.val - Finsupp.single i (d - k) ∈ (univ : Finset (Fin n)).finsuppAntidiag l := by
    rw [mem_deg]
    have h1 := mem_deg.mp a.2
    have h2 : (a.val - Finsupp.single i (d - k)) + Finsupp.single i (d - k) = a.val :=
      tsub_add_cancel_of_le hle
    have h3 := congrArg Finsupp.degree h2
    rw [map_add, Finsupp.degree_single] at h3
    omega
  let col : Column n k l := (fun _ => i, ⟨_, hmem⟩)
  have hs : shifted col (psum n d) = monomial a.val ((d.descFactorial k : ℂ)) := by
    rw [shifted_apply]
    simp only [col, List.ofFn_const]
    rw [dw_psum n d k hk i, monomial_mul, tsub_add_cancel_of_le hle, one_mul]
  have hne : ((d.descFactorial k : ℕ) : ℂ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
  have : monomial a.val (1 : ℂ) = ((d.descFactorial k : ℂ))⁻¹ • shifted col (psum n d) := by
    rw [hs, smul_monomial, smul_eq_mul, inv_mul_cancel₀ hne]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨col, rfl⟩)

theorem card_le_finrank (n d k l : ℕ) (hn : 0 < n) (hk : 0 < k) (hkd : k ≤ d)
    (hl : (n - 1) * (d - k - 1) ≤ l) :
    Fintype.card (Exp n (d - k + l)) ≤ finrank ℂ (shiftedSpan k l (psum n d)) := by
  have hfin : Module.Finite ℂ (shiftedSpan k l (psum n d)) := by
    unfold shiftedSpan; exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let v : Exp n (d - k + l) → shiftedSpan k l (psum n d) :=
    fun a => ⟨monomial a.val 1, mono_mem n d k l hn hk hkd hl a⟩
  have hv : LinearIndependent ℂ v := by
    apply LinearIndependent.of_comp (shiftedSpan k l (psum n d)).subtype
    have : (shiftedSpan k l (psum n d)).subtype ∘ v =
        (basisMonomials (Fin n) ℂ) ∘ (Subtype.val : Exp n (d - k + l) → (Fin n →₀ ℕ)) := by
      funext a; simp [v, coe_basisMonomials]
    rw [this]
    exact (basisMonomials (Fin n) ℂ).linearIndependent.comp _ Subtype.val_injective
  exact hv.fintype_card_le_finrank

theorem coeff_psum_01 (n d : ℕ) (hd : 0 < d) (b : Fin n →₀ ℕ) :
    coeff b (psum n d) = 0 ∨ coeff b (psum n d) = 1 := by
  rw [psum, coeff_sum]
  simp only [coeff_monomial]
  by_cases h : ∃ j, Finsupp.single j d = b
  · obtain ⟨j, rfl⟩ := h
    right
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'
      rw [if_neg]
      intro he
      exact hj' (Finsupp.single_left_injective (Nat.pos_iff_ne_zero.mp hd) he)
    · simp
  · left
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    intro he; exact h ⟨j, he⟩

theorem part4 (n d k l : ℕ) (hn : 0 < n) (hk : 0 < k) (hkd : k ≤ d)
    (hl : (n - 1) * (d - k - 1) ≤ l) : answer n d k l = (n + (d - k + l) - 1).choose (d - k + l) := by
  rw [← card_exp]
  apply le_antisymm
  · unfold answer
    exact Finset.sup_le (fun x _ => rank_le_card_height _)
  · have hB : 1 < bound n d k l + 1 := by
      have h1 : 0 < Fintype.card (Exp n (d - k + l)) := by
        rw [card_exp]; exact Nat.choose_pos (by omega)
      have h2 : 0 < Fintype.card (Column n k l) := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, card_exp]
        exact Nat.mul_pos (Nat.pow_pos hn) (Nat.choose_pos (by omega))
      unfold bound
      have := lt_min h1 h2
      omega
    let x0 : Exp n d → Fin (bound n d k l + 1) := fun a =>
      if coeff a.val (psum n d) = 0 then ⟨0, Nat.succ_pos _⟩ else ⟨1, hB⟩
    have hx0 : (fun a => ((x0 a).val : ℂ)) = fun a => coeff a.val (psum n d) := by
      funext a
      simp only [x0]
      rcases coeff_psum_01 n d (by omega) a.val with h | h
      · rw [if_pos h, h]; simp
      · rw [if_neg (by rw [h]; exact one_ne_zero), h]; simp
    have hq : ofCoeffs n d (fun a => ((x0 a).val : ℂ)) = psum n d := by
      rw [hx0]; exact ofCoeffs_coeff_eq _ (psum_hom n d)
    calc Fintype.card (Exp n (d - k + l)) ≤ finrank ℂ (shiftedSpan k l (psum n d)) :=
          card_le_finrank n d k l hn hk hkd hl
      _ = (matrix n d k l (fun a => ((x0 a).val : ℂ))).rank := by
          rw [← finrank_eq_rank, hq]
      _ ≤ answer n d k l := by
          unfold answer
          exact Finset.le_sup (f := fun x : Exp n d → Fin (bound n d k l + 1) =>
            (matrix n d k l (fun i => ((x i).val : ℂ))).rank) (Finset.mem_univ x0)

end E15

theorem OMA.solution : type_of% @OMA.S_mo_112232.main := by
  intro n d k l
  refine ⟨E15.part1 n d k l, E15.part2 n d k l, ?_, fun hn hk hkd hl => E15.part4 n d k l hn hk hkd hl⟩
  intro f hf
  exact ⟨fun a => MvPolynomial.coeff a.val f, E15.ofCoeffs_coeff_eq f hf⟩
