import OMAStatements.S_mo_435254
import Mathlib

open OMA.S_mo_435254 Finset Matrix
namespace SchurSumProof

private def F {n : ℕ} (e : Fin n → ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j => factEntry (e i) j.val

private theorem dominates {n : ℕ} {e : Fin n → ℕ} (he : StrictMono e)
    (i : Fin n) : i.val ≤ e i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h := he i.castSucc_lt_succ
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih h)

private theorem fact_step {r j : ℕ} (hr : 0 < r) :
    factEntry (r-1) j = ((r : ℚ) - j) * factEntry r j := by
  by_cases hj : j < r
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hj)
    have h₁ : r - 1 - j = k := by omega
    have h₂ : r - j = k + 1 := by omega
    simp [factEntry, show j ≤ r-1 by omega, hj.le, h₁, h₂, Nat.factorial_succ]
    have hcast : (r : ℚ) = j + k + 1 := by exact_mod_cast (show r=j+k+1 by omega)
    rw [hcast]
    field_simp
    ring
  · rcases eq_or_lt_of_le (Nat.le_of_not_gt hj) with h | h
    · subst j
      simp [factEntry, show ¬ r ≤ r-1 by omega]
    · simp [factEntry, show ¬ j ≤ r-1 by omega, Nat.not_le_of_lt h]

private def adjusted {n : ℕ} (e : Fin n → ℕ) (i : Fin n) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun k j => (if k = i then (e k : ℚ) - j.val else 1) * F e k j

/-- Summing the row adjustments multiplies each Leibniz term by the number of boxes:
    the sum of column indices is invariant under permutation. -/
private theorem det_sum_adjusted {n : ℕ} {e : Fin n → ℕ} (he : StrictMono e) :
    (∑ i, (adjusted e i).det) = (boxes e : ℚ) * (F e).det := by
  classical
  have term (σ : Equiv.Perm (Fin n)) (i : Fin n) :
      (∏ k, (adjusted e i).transpose (σ k) k) =
      ((e i : ℚ) - (σ i).val) * ∏ k, (F e).transpose (σ k) k := by
    simp only [adjusted, Matrix.transpose_apply, Matrix.of_apply, Finset.prod_mul_distrib]
    simp
  have deg (σ : Equiv.Perm (Fin n)) :
      (∑ i, ((e i : ℚ) - (σ i).val)) = (boxes e : ℚ) := by
    simp only [boxes, Nat.cast_sum, Nat.cast_sub (dominates he _), Finset.sum_sub_distrib]
    rw [Equiv.sum_comp σ (fun i : Fin n => (i.val : ℚ))]
  conv_lhs => arg 2; ext i; rw [← Matrix.det_transpose (adjusted e i), Matrix.det_apply']
  rw [← Matrix.det_transpose (F e), Matrix.det_apply', Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp_rw [term]
  rw [← deg σ, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem adjusted_lower {n : ℕ} {e : Fin n → ℕ} {i : Fin n} (hi : 0 < e i) :
    adjusted e i = F (lower e i) := by
  ext k j
  by_cases h : k=i
  · subst k
    simp [adjusted, F, lower, fact_step hi]
  · simp [adjusted, F, lower, h]

/-- Lowering a row that is not a removable corner gives a zero row or repeats a row. -/
private theorem adjusted_zero {n : ℕ} {e : Fin n → ℕ} (he : StrictMono e) {i : Fin n}
    (hi : ¬ available e i) : (adjusted e i).det = 0 := by
  classical
  by_cases hz : e i = 0
  · apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    by_cases hj : j.val = 0 <;> simp [adjusted, F, factEntry, hz, hj]
  have hp : 0 < e i := Nat.pos_of_ne_zero hz
  rw [adjusted_lower hp]
  have hbad : ¬ StrictMono (lower e i) := fun h => hi ⟨hp,h⟩
  unfold StrictMono at hbad
  push Not at hbad
  obtain ⟨j,k,hjk,hkj⟩ := hbad
  have hold := he hjk
  by_cases hk : k = i
  · subst k
    have hji := hjk.ne
    simp [lower, hji] at hkj
    have heq : e i - 1 = e j := by omega
    apply Matrix.det_zero_of_row_eq hji
    ext l
    simp [F, lower, hji, heq]
  · simp [lower, hk] at hkj
    by_cases hj : j = i
    · subst j
      simp at hkj
      omega
    · simp [hj] at hkj
      omega

private theorem lower_boxes {n : ℕ} {e : Fin n → ℕ} {i : Fin n}
    (h : available e i) : boxes (lower e i) + 1 = boxes e := by
  classical
  have hi := dominates h.2 i
  simp only [lower, Function.update_self] at hi
  have hj : 0 < e i := h.1
  unfold boxes
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun k : Fin n => e k - k.val) (Finset.mem_univ i)]
  have hs : (∑ k ∈ univ.erase i, (lower e i k - k.val)) =
      ∑ k ∈ univ.erase i, (e k - k.val) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp [lower, (Finset.mem_erase.mp hk).1]
  rw [hs]
  simp only [lower, Function.update_self]
  omega

/-- Removing the largest entry gives the same recurrence as the determinant,
    after multiplying by the factorial of the number of boxes. -/
private theorem filling_det {n : ℕ} (d : ℕ) (e : Fin n → ℕ) (he : StrictMono e)
    (hd : boxes e = d) :
    (Fintype.card (Filling d e) : ℚ) = (d.factorial : ℚ) * (F e).det := by
  classical
  induction d generalizing e with
  | zero =>
    have eq : e = Fin.val := by
      funext i
      have hi : e i - i.val ≤ boxes e :=
        Finset.single_le_sum (fun k _ => Nat.zero_le (e k-k.val)) (mem_univ i)
      have hl := dominates he i
      omega
    subst e
    have ht : (F (Fin.val (n := n))).IsLowerTriangular := by
      intro i j hij
      exact if_neg (Nat.not_le_of_lt hij)
    rw [Matrix.det_of_isLowerTriangular _ ht]
    simp [Filling, F, factEntry]
    exact (Fintype.card_fin _).trans (if_pos rfl)
  | succ d ih =>
    let A := {i : Fin n // available e i}
    have count_corner (i : A) : (Fintype.card (Filling d (lower e i.val)) : ℚ) =
        (d.factorial : ℚ) * (adjusted e i.val).det := by
      rw [adjusted_lower i.property.1]
      apply ih _ i.property.2
      have hi := lower_boxes i.property
      omega
    have sumA : (∑ i : A, (adjusted e i.val).det) = ∑ i, (adjusted e i).det := by
      have extra : (∑ i : {j : Fin n // ¬ available e j}, (adjusted e i.val).det) = 0 :=
        Finset.sum_eq_zero fun i _ => adjusted_zero he i.property
      have all := Fintype.sum_subtype_add_sum_subtype (available e) (fun i => (adjusted e i).det)
      rwa [extra, add_zero] at all
    change (Fintype.card ((i : A) × Filling d (lower e i.val)) : ℚ) = _
    rw [Fintype.card_sigma, Nat.cast_sum]
    simp_rw [count_corner]
    rw [← Finset.mul_sum, sumA, det_sum_adjusted he, hd, Nat.factorial_succ]
    push_cast
    ring

private abbrev slots {n : ℕ} (s : Diagram n) := s.val.orderEmbOfFin s.property

private theorem sum_injections {n : ℕ} {K : Type*} [AddCommMonoid K]
    (f : (Fin n → Slot n) → K) (hz : ∀ g, ¬ Function.Injective g → f g = 0) :
    ∑ g, f g = ∑ s : Diagram n, ∑ σ : Equiv.Perm (Fin n), f (slots s ∘ σ) := by
  classical
  let sel (u : Diagram n × Equiv.Perm (Fin n)) := slots u.1 ∘ u.2
  have rangeSel (s : Diagram n) (σ : Equiv.Perm (Fin n)) :
      Set.range (sel (s, σ)) = (s.val : Set (Slot n)) := by
    change Set.range (slots s ∘ σ) = _
    rw [Set.range_comp, σ.range_eq_univ, Set.image_univ, Finset.range_orderEmbOfFin]
  have inj : Function.Injective sel := by
    rintro ⟨s,σ⟩ ⟨t,τ⟩ hh
    have hst : s = t := Subtype.ext (Finset.coe_injective
      ((rangeSel s σ).symm.trans ((congrArg Set.range hh).trans (rangeSel t τ))))
    subst t
    congr
    exact Equiv.ext fun i => (slots s).injective (congrFun hh i)
  have covers (g : Fin n → Slot n) (hg : Function.Injective g) : ∃ u, sel u = g := by
    let s : Diagram n := ⟨univ.image g, by simp [Finset.card_image_of_injective _ hg]⟩
    let t (i : Fin n) : s.val := ⟨g i, mem_image_of_mem g (mem_univ i)⟩
    have surj : Function.Surjective t := by
      rintro ⟨r, hr⟩
      obtain ⟨i, _, hi⟩ := mem_image.mp hr
      exact ⟨i, Subtype.ext hi⟩
    let σ := (Equiv.ofBijective t ⟨fun _ _ h => hg (congrArg Subtype.val h), surj⟩).trans
      (s.val.orderIsoOfFin s.property).symm.toEquiv
    refine ⟨(s,σ), funext fun i => ?_⟩
    change ↑((s.val.orderIsoOfFin s.property) ((s.val.orderIsoOfFin s.property).symm (t i))) = g i
    simp [t]
  rw [← Fintype.sum_prod_type']
  symm
  calc
    _ = ∑ g ∈ univ.filter Function.Injective, f g := by
      apply Finset.sum_bij (fun u _ => sel u)
      · intro u _
        exact mem_filter.mpr ⟨mem_univ _, (slots u.1).injective.comp u.2.injective⟩
      · exact fun _ _ _ _ h => inj h
      · intro g hg
        obtain ⟨u,hu⟩ := covers g (mem_filter.mp hg).2
        exact ⟨u,mem_univ _,hu⟩
      · intro u _
        rfl
    _ = _ := Finset.sum_subset (Finset.filter_subset _ _) fun g _ h =>
      hz g (by simpa using h)

/-- Cauchy–Binet with the minors indexed by their increasingly ordered slots. -/
private theorem rectangular_det {K : Type*} [CommRing K] {n : ℕ}
    (A : Matrix (Fin n) (Slot n) K) (B : Matrix (Slot n) (Fin n) K) :
    (A * B).det = ∑ s : Diagram n,
      (A.submatrix id (slots s)).det * (B.submatrix (slots s) id).det := by
  classical
  let term (g : Fin n → Slot n) := (A.submatrix id g).det * ∏ j, B (g j) j
  have expand : (A * B).det = ∑ g, term g := by
    rw [Matrix.det_apply']
    simp only [Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    simp only [term, Matrix.det_apply', Matrix.submatrix_apply, id_eq, Finset.sum_mul,
      Finset.prod_mul_distrib, mul_assoc]
  rw [expand, sum_injections term]
  · apply Finset.sum_congr rfl
    intro s _
    rw [Matrix.det_apply' (B.submatrix _ _), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    change ((A.submatrix id (slots s)).submatrix id σ).det * _ = _
    rw [Matrix.det_permute']
    simp [Matrix.submatrix_apply, mul_left_comm, mul_assoc]
  · intro g hg
    obtain ⟨i,j,hgij,hij⟩ : ∃ i j, g i = g j ∧ i ≠ j := by
      simpa [Function.Injective] using hg
    have hzero : (A.submatrix id g).det = 0 :=
      Matrix.det_zero_of_column_eq hij (fun k => by simp [hgij])
    simp [term, hzero]

private noncomputable def marks {n : ℕ} (s : Diagram n) : Fin n →₀ ℕ :=
  ∑ i : Fin n, Finsupp.single (color (slots s i)) 1

private theorem marks_apply {n : ℕ} (s : Diagram n) (c : Fin n) :
    marks s c = (if Fin.castAdd n c ∈ s.val then 1 else 0) +
      (if Fin.natAdd n c.rev ∈ s.val then 1 else 0) := by
  classical
  let v (r : Slot n) := if color r = c then 1 else 0
  have h : marks s c = ∑ r ∈ s.val, v r := by
    calc
      _ = ∑ i : Fin n, v (slots s i) := by simp [marks, v, Finsupp.finsetSum_apply, Finsupp.single_apply]
      _ = ∑ r : s.val, v r.val := Equiv.sum_comp (s.val.orderIsoOfFin s.property).toEquiv (fun r : s.val => v r.val)
      _ = _ := Finset.sum_finset_coe v s.val
  rw [h]
  have extend : (∑ r ∈ s.val, v r) = ∑ r : Slot n, if r ∈ s.val then v r else 0 := by
    rw [Finset.sum_ite_mem, univ_inter]
  rw [extend, Fin.sum_univ_add]
  congr 1
  · calc
      _ = ∑ i : Fin n, if i = c then (if Fin.castAdd n i ∈ s.val then 1 else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i = c <;> simp [v, color, hi]
      _ = _ := Fintype.sum_ite_eq' _ _
  · calc
      _ = ∑ i : Fin n, if i = c.rev then (if Fin.natAdd n i ∈ s.val then 1 else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        have hr : i.rev = c ↔ i = c.rev := by
          constructor <;> intro h <;> simpa using congrArg Fin.rev h
        simp only [v, color, Fin.addCases_right, hr]
        by_cases hi : i = c.rev <;> simp [hi]
      _ = _ := Fintype.sum_ite_eq' _ _

/-- A self-conjugate diagram occupies exactly one of each pair of reflected slots,
    so its marker monomial contains each of the n variables exactly once. -/
private theorem marks_iff {n : ℕ} (s : Diagram n) : marks s = ones n ↔ transpose s = s := by
  classical
  have one (i : Fin n) : ones n i = 1 := by simp [ones, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have leftrev (i : Fin n) : (Fin.castAdd n i).rev = Fin.natAdd n i.rev := by
    apply Fin.ext
    simp [Fin.rev]
    omega
  have rightrev (i : Fin n) : (Fin.natAdd n i).rev = Fin.castAdd n i.rev := by
    simpa using (congrArg Fin.rev (leftrev i.rev)).symm
  have trans_mem (r : Slot n) : r ∈ (transpose s).val ↔ r.rev ∉ s.val := by
    change r ∈ s.valᶜ.map Fin.revPerm.toEmbedding ↔ _
    rw [Finset.mem_map_equiv, Finset.mem_compl]
    rfl
  constructor
  · intro h
    have pair (i : Fin n) := congrArg (fun x : Fin n →₀ ℕ => x i) h
    simp only [marks_apply, one] at pair
    apply Subtype.ext
    ext r
    rw [trans_mem]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) r
    · rw [leftrev]
      specialize pair i
      split_ifs at pair <;> first | omega | tauto
    · rw [rightrev]
      specialize pair i.rev
      simp only [Fin.rev_rev] at pair
      split_ifs at pair <;> first | omega | tauto
  · intro h
    ext i
    rw [marks_apply, one]
    have hp := trans_mem (Fin.castAdd n i)
    rw [h, leftrev] at hp
    by_cases hl : Fin.castAdd n i ∈ s.val
    · rw [if_pos hl, if_neg (hp.mp hl)]
    · rw [if_neg hl, if_pos (not_not.mp (mt hp.mpr hl))]

open MvPolynomial

private theorem mark_coeff {K : Type*} [CommRing K] {n : ℕ} (s : Diagram n) :
    coeff (ones n) (∏ i : Fin n, (X (color (slots s i)) : MvPolynomial (Fin n) K)) =
    if transpose s = s then 1 else 0 := by
  classical
  change coeff _ (∏ i, monomial (Finsupp.single (color (slots s i)) 1) (1 : K)) = _
  rw [← MvPolynomial.monomial_sum_one, MvPolynomial.coeff_monomial]
  change (if marks s = ones n then _ else _) = _
  simp only [marks_iff]

private theorem kernel_coeff {K : Type} [CommRing K] [Algebra ℚ K] {n : ℕ} (x : Fin n → K) :
    coeff (ones n) (kernel x).det = ∑ s : Diagram n, if transpose s = s then
      algebraMap ℚ K (F (positions s)).det * schur (List.ofFn x) s else 0 := by
  classical
  let R := MvPolynomial (Fin n) K
  let φ : ℚ →+* R := C.comp (algebraMap ℚ K)
  let A : Matrix (Fin n) (Slot n) R := Matrix.of fun i r => X (color r) * φ (factEntry r i)
  let B : Matrix (Slot n) (Fin n) R := Matrix.of fun r j => C (hEntry (List.ofFn x) r j)
  have factor : kernel x = A * B := by
    ext i j : 2
    simp only [kernel, A, B, φ, Matrix.mul_apply, Matrix.of_apply, RingHom.comp_apply, map_mul, mul_assoc]
  rw [factor, rectangular_det, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro s _
  let M := F (positions s)
  have left : (A.submatrix id (slots s)).det = (∏ i, X (color (slots s i))) * φ M.det := by
    change (Matrix.of fun i j => X (color (slots s j)) * (φ.mapMatrix M.transpose) i j).det = _
    rw [Matrix.det_mul_row, ← φ.map_det, Matrix.det_transpose]
  have right : (B.submatrix (slots s) id).det = C (schur (List.ofFn x) s) := by
    exact (RingHom.map_det C _).symm
  rw [left, right]
  have hcomm (z : R) (a b : K) : z * C a * C b = C (a*b) * z := by rw [map_mul]; ring
  change coeff _ ((_ * C (algebraMap ℚ K M.det)) * _) = _
  rw [hcomm, coeff_C_mul, mark_coeff]
  split <;> simp_all [M]

end SchurSumProof

open SchurSumProof in
theorem OMA.solution : type_of% @OMA.S_mo_435254.main := by
  intro K _ _ n x
  rw [kernel_coeff]
  apply Finset.sum_congr rfl
  intro s _
  have he : StrictMono (positions s) :=
    Fin.val_strictMono.comp (slots s).strictMono
  have count := filling_det (boxes (positions s)) (positions s) he rfl
  rw [count, mul_div_cancel_left₀ _ (by positivity)]
