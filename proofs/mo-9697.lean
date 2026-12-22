import OMAStatements.S_mo_9697
import Mathlib

-- Problem: mo-9697
-- Upstream: https://mathoverflow.net/questions/9697
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_9697
open OMA.S_mo_9697 Module Matrix Polynomial
noncomputable section

lemma triang (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hd : finrank ℂ V = n) (f : Module.End ℂ V) :
    ∃ b : Basis (Fin n) ℂ V, (LinearMap.toMatrix b b f).IsUpperTriangular := by
  induction n generalizing V with
  | zero =>
    exact ⟨finBasisOfFinrankEq ℂ V hd, fun {i} => Fin.elim0 i⟩
  | succ n ih =>
    have : Nontrivial V := finrank_pos_iff.mp (hd.symm ▸ Nat.succ_pos n : 0 < finrank ℂ V)
    obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue f.dualMap
    obtain ⟨l, hl⟩ := ha.exists_hasEigenvector
    have hn := Dual.finrank_ker_add_one_of_ne_zero hl.2
    have hi : ∀ x ∈ LinearMap.ker l, f x ∈ LinearMap.ker l := by
      intro x hx
      change f.dualMap l x = 0
      rw [hl.apply_eq_smul, LinearMap.smul_apply, show l x = 0 from hx, smul_zero]
    obtain ⟨b, hb⟩ := ih (LinearMap.ker l) (by omega) (f.restrict hi)
    obtain ⟨y, hy⟩ : ∃ y, l y ≠ 0 := by
      by_contra! h
      exact hl.2 (LinearMap.ext h)
    have hli : ∀ c : ℂ, ∀ x ∈ LinearMap.ker l, c • y + x = 0 → c = 0 := by
      intro c x hx he
      apply_fun l at he
      simpa [show l x = 0 from hx, hy] using he
    have hsp : ∀ z, ∃ c : ℂ, z + c • y ∈ LinearMap.ker l := by
      intro z
      exact ⟨-l z / l y, by simp [LinearMap.mem_ker, div_mul_cancel₀ _ hy]⟩
    let B := Basis.mkFinSnoc b y hli hsp
    have hB (k : Fin n) : B k.castSucc = (b k).val := by simp [B]
    refine ⟨B, ?_⟩
    intro i j hij
    change j < i at hij
    induction j using Fin.lastCases with
    | last => exact False.elim ((Fin.le_last i).not_gt hij)
    | cast j =>
      rw [LinearMap.toMatrix_apply, hB]
      let z := f.restrict hi (b j)
      change B.repr (LinearMap.ker l |>.subtype z) i = 0
      rw [← b.sum_repr z, map_sum, map_sum, Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro k _
      rw [map_smul, Submodule.subtype_apply, ← hB, map_smul, Basis.repr_self,
        Finsupp.smul_apply]
      by_cases e : k.castSucc = i
      · subst i
        have h : b.repr z k = 0 := by
          simpa only [LinearMap.toMatrix_apply] using hb (show j < k from Fin.castSucc_lt_castSucc_iff.mp hij)
        rw [h, zero_smul]
      · simp [e]

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
variable {n : ℕ}

def upper (x : Pair n → ℂ) : Mat n :=
  Matrix.of fun i j => if h : i < j then x ⟨(i,j),h⟩ else 0

def coords (n : ℕ) : skewSubmodule n ≃ₗ[ℂ] (Pair n → ℂ) where
  toFun A p := A.val p.val.1 p.val.2
  invFun x := ⟨upper x - (upper x).transpose, by
    change (upper x - (upper x).transpose).transpose = -(upper x - (upper x).transpose)
    simp⟩
  left_inv A := by
    have ha (i j : Fin n) : A.val j i = -A.val i j := congrArg (fun M => M i j) A.property
    apply Subtype.ext
    ext i j
    rcases lt_trichotomy i j with h|h|h
    · simp [upper, h, h.not_gt]
    · subst j
      have he := ha i i
      have hz : A.val i i = 0 := by linear_combination he / 2
      simp [upper, hz]
    · simp [upper, h, h.not_gt, ha i j]
  right_inv x := by
    funext p
    simp [upper, p.property, p.property.not_gt]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sb (n : ℕ) := Basis.ofEquivFun (coords n)

lemma sb_val (p : Pair n) : (sb n p).val =
    Matrix.single p.val.1 p.val.2 1 - Matrix.single p.val.2 p.val.1 1 := by
  let D : Mat n := Matrix.single p.val.1 p.val.2 1 - Matrix.single p.val.2 p.val.1 1
  have hd : D ∈ skewSubmodule n := by
    change D.transpose = -D
    simp [D]
  suffices sb n p = ⟨D,hd⟩ from congrArg Subtype.val this
  apply (sb n).repr.injective
  ext q
  rw [Basis.repr_self, Finsupp.single_apply]
  change _ = (Basis.ofEquivFun (coords n)).repr _ q
  rw [Basis.ofEquivFun_repr_apply]
  change _ = D q.val.1 q.val.2
  have hp := p.property
  have hq := q.property
  simp only [D, Matrix.sub_apply, Matrix.single_apply]
  split_ifs <;> grind [Subtype.ext, Prod.ext]

lemma entries (T : Mat n) (p r : Pair n) :
    LinearMap.toMatrix (sb n) (sb n) (exteriorSquareFrob T) p r =
    T p.val.1 r.val.1 * T p.val.2 r.val.2 - T p.val.1 r.val.2 * T p.val.2 r.val.1 := by
  rw [LinearMap.toMatrix_apply]
  unfold sb
  rw [Basis.ofEquivFun_repr_apply]
  change (T * (sb n r).val * T.transpose) p.val.1 p.val.2 = _
  rw [sb_val, Matrix.mul_sub, Matrix.sub_mul]
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and]

lemma wedgeTri (T : Mat n) (ht : T.IsUpperTriangular) :
    (exteriorSquareFrob T).charpoly =
    ∏ p : Pair n, (X - C (T p.val.1 p.val.1 * T p.val.2 p.val.2)) := by
  let ord : LinearOrder (Pair n) := LinearOrder.lift' (fun p => toLex p.val)
    (toLex.injective.comp Subtype.val_injective)
  let M := LinearMap.toMatrix (sb n) (sb n) (exteriorSquareFrob T)
  have hm : @Matrix.IsUpperTriangular _ _ _ ord.toLT M := by
    intro p r h
    change toLex r.val < toLex p.val at h
    rw [show M p r = _ from entries T p r]
    rcases Prod.Lex.lt_iff.mp h with h|⟨_,h⟩
    · change r.val.1 < p.val.1 at h
      rw [ht h, ht (h.trans p.property)]
      ring
    · change r.val.2 < p.val.2 at h
      rw [ht h, ht (r.property.trans h)]
      ring
  rw [← LinearMap.charpoly_toMatrix (exteriorSquareFrob T) (sb n),
    Matrix.charpoly_of_isUpperTriangular M hm]
  apply Finset.prod_congr rfl
  intro p _
  simp [M, entries, ht p.property]

lemma wedge_mul (P Q : Mat n) (x : skewSubmodule n) :
    exteriorSquareFrob P (exteriorSquareFrob Q x) = exteriorSquareFrob (P * Q) x := by
  apply Subtype.ext
  change P * (Q * x.val * Q.transpose) * P.transpose =
    (P * Q) * x.val * (P * Q).transpose
  simp [Matrix.mul_assoc]

lemma wedge_inv (P Q : Mat n) (h : P * Q = 1) (x : skewSubmodule n) :
    exteriorSquareFrob P (exteriorSquareFrob Q x) = x := by
  rw [wedge_mul, h]
  apply Subtype.ext
  change (1 : Mat n) * x.val * (1 : Mat n).transpose = x.val
  simp

lemma wedge_change (F P Q : Mat n) (hp : P * Q = 1) (hq : Q * P = 1) :
    (exteriorSquareFrob F).charpoly = (exteriorSquareFrob (Q * F * P)).charpoly := by
  let e : skewSubmodule n ≃ₗ[ℂ] skewSubmodule n :=
    { exteriorSquareFrob P with
      invFun := exteriorSquareFrob Q
      left_inv := wedge_inv Q P hq
      right_inv := wedge_inv P Q hp }
  rw [← LinearMap.charpoly_toMatrix (exteriorSquareFrob F) ((sb n).map e),
    ← LinearMap.charpoly_toMatrix (exteriorSquareFrob (Q * F * P)) (sb n)]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Basis.map_repr, Basis.map_apply]
  change (sb n).repr (exteriorSquareFrob Q (exteriorSquareFrob F
    (exteriorSquareFrob P (sb n j)))) i = _
  rw [wedge_mul, wedge_mul]

lemma wedge_basis (F : Mat n) (b : Basis (Fin n) ℂ (Fin n → ℂ)) :
    (exteriorSquareFrob F).charpoly =
    (exteriorSquareFrob (LinearMap.toMatrix b b (toLin' F))).charpoly := by
  let d := Pi.basisFun ℂ (Fin n)
  let P := LinearMap.toMatrix b d LinearMap.id
  let Q := LinearMap.toMatrix d b LinearMap.id
  have hp : P * Q = 1 := by
    unfold P Q
    rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id]
  have hq : Q * P = 1 := by
    unfold P Q
    rw [← LinearMap.toMatrix_comp, LinearMap.id_comp, LinearMap.toMatrix_id]
  have he : LinearMap.toMatrix d d (toLin' F) = F := by
    rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
  rw [wedge_change F P Q hp hq]
  have he' : Q * F * P = LinearMap.toMatrix b b (toLin' F) := by
    unfold Q P
    conv => lhs; arg 1; arg 2; rw [← he]
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp, LinearMap.id_comp,
      LinearMap.comp_id]
  rw [he']

lemma scalar_cp (q : ℂ) :
    (q • (LinearMap.id : Module.End ℂ ℂ)).charpoly = X - C q := by
  rw [← LinearMap.charpoly_toMatrix _ (Basis.singleton Unit ℂ), map_smul,
    LinearMap.toMatrix_id, Matrix.charpoly_of_isUpperTriangular]
  · simp
  · intro i j h
    exact False.elim (lt_irrefl _ ((Subsingleton.elim (id i) (id j)) ▸ h))

lemma dim (n : ℕ) : finrank ℂ (ℂ × skewSubmodule n) = 1 + n.choose 2 := by
  rw [Module.finrank_prod, Module.finrank_self, finrank_eq_card_basis (sb n)]
  unfold Pair
  rw [Fintype.card_subtype]
  simpa using (Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin n))))

lemma trace_tri (T : Mat n) (ht : T.IsUpperTriangular) (m : ℕ) :
    (T ^ m).trace = ∑ i, T i i ^ m := by
  apply Finset.sum_congr rfl
  intro i _
  change (T ^ m) i i = _
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Finset.sum_eq_single i, ih]
    · intro j _ h
      rcases lt_or_gt_of_ne h with h|h
      · rw [ht.pow m h, zero_mul]
      · rw [ht h, mul_zero]
    · simp

def factors (q : ℝ) (F : Mat n) (a : Fin n → ℂ) : Prop :=
  F.charpoly = ∏ i, (X - C (a i)) ∧
  (sym2H2Frob q F).charpoly = (X - C (q : ℂ)) *
    ∏ p : Pair n, (X - C (a p.val.1 * a p.val.2))

lemma factorize (q : ℝ) (F : Mat n) :
    ∃ a, factors q F a ∧ ∀ m : ℕ, (F ^ m).trace = ∑ i, a i ^ m := by
  obtain ⟨b,hb⟩ := triang n (Fin n → ℂ) (by simp) (toLin' F)
  let T := LinearMap.toMatrix b b (toLin' F)
  refine ⟨fun i => T i i, ⟨?_, ?_⟩, ?_⟩
  · rw [← Matrix.charpoly_toLin', ← LinearMap.charpoly_toMatrix _ b]
    exact Matrix.charpoly_of_isUpperTriangular T hb
  · unfold sym2H2Frob
    rw [LinearMap.charpoly_prodMap, scalar_cp, wedge_basis F b, wedgeTri T hb]
  · intro m
    have he := LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin n)) (toLin' (F ^ m))
    rw [LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin'] at he
    rw [← he, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.toLin'_pow,
      ← LinearMap.toMatrix_pow]
    exact trace_tri T hb m

lemma eig {q : ℝ} {F : Mat n} {a : Fin n → ℂ} (h : factors q F a) (z : ℂ) :
    Module.End.HasEigenvalue (toLin' F) z ↔ ∃ i, z = a i := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', h.1]
  simp [Polynomial.IsRoot, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

lemma eig2 {q : ℝ} {F : Mat n} {a : Fin n → ℂ} (h : factors q F a) (z : ℂ) :
    (sym2H2Frob q F).HasEigenvalue z ↔
      z = (q : ℂ) ∨ ∃ p : Pair n, z = a p.val.1 * a p.val.2 := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, h.2]
  simp [Polynomial.IsRoot, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

lemma lengths {q : ℝ} (hq : 0 < q) (hn : 3 ≤ n) (a : Fin n → ℂ)
    (h : ∀ i j, i ≠ j → ‖a i‖ * ‖a j‖ = q) (i : Fin n) : ‖a i‖ = Real.sqrt q := by
  let j : Fin n := if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
  let k : Fin n := if i.val ≤ 1 then ⟨2,by omega⟩ else ⟨1,by omega⟩
  have hij := h i j (by unfold j; split <;> intro he <;> apply_fun Fin.val at he <;> simp only at he <;> omega)
  have hik := h i k (by unfold k; split <;> intro he <;> apply_fun Fin.val at he <;> simp only at he <;> omega)
  have hjk := h j k (by unfold j k; split_ifs <;> intro he <;> apply_fun Fin.val at he <;> simp only at he <;> omega)
  have hk : ‖a k‖ ≠ 0 := by
    intro he
    rw [he, mul_zero] at hik
    exact hq.ne hik
  have he := mul_right_cancel₀ hk (hik.trans hjk.symm)
  rw [← he, ← pow_two] at hij
  rw [← hij, Real.sqrt_sq (norm_nonneg _)]

lemma rh {q : ℝ} (hq : 0 < q) (hn : 3 ≤ n) (F : Mat n) :
    (∀ μ : ℂ, (sym2H2Frob q F).HasEigenvalue μ → ‖μ‖ = q) ↔
    (∀ z : ℂ, Module.End.HasEigenvalue (toLin' F) z → ‖z‖ = Real.sqrt q) := by
  obtain ⟨a,ha,_⟩ := factorize q F
  constructor
  · intro h z hz
    obtain ⟨i,rfl⟩ := (eig ha z).mp hz
    have hp (j k : Fin n) (hj : j < k) : ‖a j‖ * ‖a k‖ = q := by
      rw [← norm_mul]
      exact h _ ((eig2 ha _).mpr (.inr ⟨⟨(j,k),hj⟩, rfl⟩))
    apply lengths hq hn a _ i
    intro j k hj
    rcases lt_or_gt_of_ne hj with h|h
    · exact hp j k h
    · rw [mul_comm, hp k j h]
  · intro h z hz
    have he (i : Fin n) := h (a i) ((eig ha _).mpr ⟨i,rfl⟩)
    rcases (eig2 ha z).mp hz with rfl|⟨p,rfl⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
    · rw [norm_mul, he, he, Real.mul_self_sqrt hq.le]

lemma sharp (q : ℝ) (hq : 1 < q) :
    ∃ F : Mat 2, (∀ μ : ℂ, (sym2H2Frob q F).HasEigenvalue μ → ‖μ‖ = q) ∧
      ∃ z : ℂ, Module.End.HasEigenvalue (toLin' F) z ∧ ‖z‖ ≠ Real.sqrt q := by
  let a : Fin 2 → ℂ := ![1, (q : ℂ)]
  let F := Matrix.diagonal a
  have ht : F.IsUpperTriangular := Matrix.blockTriangular_diagonal _
  have ha : factors q F a := by
    refine ⟨Matrix.charpoly_diagonal a, ?_⟩
    unfold sym2H2Frob
    rw [LinearMap.charpoly_prodMap, scalar_cp, wedgeTri F ht]
    simp [F]
  refine ⟨F, ?_, 1, (eig ha _).mpr ⟨0,rfl⟩, ?_⟩
  · intro z hz
    have he : z = (q : ℂ) := by
      rcases (eig2 ha z).mp hz with h|⟨⟨⟨i,j⟩,h⟩,rfl⟩
      · exact h
      · change i < j at h
        have hi : i = 0 := by omega
        have hj : j = 1 := by omega
        simp [hi,hj,a]
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < q)]
  · rw [norm_one]
    intro he
    have hs := Real.sq_sqrt (by linarith : 0 ≤ q)
    rw [← he] at hs
    linarith

end
end OMA.Aux_mo_9697

open OMA.Aux_mo_9697

theorem OMA.solution : type_of% @OMA.S_mo_9697.main := by
  refine ⟨?_, ?_, ?_, ⟨sharp, ?_⟩, ?_⟩
  · intro g x y hg h
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    have h1 : 4 * x * y ≤ g * g := by
      subst g
      nlinarith [sq_nonneg ((x : ℤ) - y)]
    have h2 : g + 1 < g * g := by nlinarith
    nlinarith [Nat.sub_add_cancel (show g ≤ g * (2 * g) by nlinarith)]
  · intro n q F
    obtain ⟨a,ha,_⟩ := factorize q F
    exact ⟨dim n, a, ha⟩
  · intro q hq g hg F
    exact rh hq (by omega) F
  · intro q hq g g' hg F F' e hinj he h z hz
    apply (rh hq (by omega) F').mp h
    obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := e v)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · have he' := LinearMap.congr_fun he v
      simp only [LinearMap.comp_apply, hv.apply_eq_smul, map_smul] at he'
      exact he'.symm
    · exact fun H => hv.2 (hinj (H.trans (map_zero e).symm))
  · intro q hq g hg F h m
    obtain ⟨a,ha,ht⟩ := factorize q F
    have hu := (rh hq (by omega) F).mp h
    have he (i : Fin (2 * g)) := hu (a i) ((eig ha _).mpr ⟨i,rfl⟩)
    rw [ht]
    refine (norm_sum_le _ _).trans ?_
    simp [norm_pow, he]
