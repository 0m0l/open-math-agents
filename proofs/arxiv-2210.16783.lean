import OMAStatements.S_arxiv_2210_16783
import Mathlib

namespace OMA.Aux221016783

open OMA.S_arxiv_2210_16783
open MvPolynomial Finset
open scoped BigOperators

abbrev Ix (m : ℕ) := Fin (m + 1)

noncomputable def diff (m : ℕ) : Chains m →ₗ[R m] Chains m where
  toFun := delta
  map_add' x y := by
    funext s
    simp only [delta, Pi.add_apply, mul_add, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs <;> simp
  map_smul' c x := by
    funext s
    simp only [delta, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    split_ifs <;> ring

def ann (m : ℕ) : Ideal (R m) where
  carrier := {c | ∀ p : Chains m, delta p = 0 → c • p ∈ (diff m).range}
  zero_mem' := by
    intro p hp
    rw [zero_smul]
    exact (diff m).range.zero_mem
  add_mem' := by
    intro x y hx hy p hp
    rw [add_smul]
    exact (diff m).range.add_mem (hx p hp) (hy p hp)
  smul_mem' := by
    intro c x hx p hp
    change (c*x) • p ∈ _
    rw [mul_smul]
    exact (diff m).range.smul_mem c (hx p hp)

noncomputable def wedge {m : ℕ} (j : Ix m) (p : Chains m) : Chains m :=
  fun s => if j ∈ s then koszulSign j (s.erase j) * p (s.erase j) else 0

lemma sgIns {m : ℕ} (i j : Ix m) (s : Finset (Ix m)) (hi : i ∉ s) :
    koszulSign j (insert i s) = if i < j then -koszulSign j s else koszulSign j s := by
  classical
  by_cases h : i < j
  · simp [koszulSign, Finset.filter_insert, h, hi, pow_succ]
  · simp [koszulSign, Finset.filter_insert, h]

lemma sgSqr {m : ℕ} (j : Ix m) (s : Finset (Ix m)) :
    koszulSign j s * koszulSign j s = 1 := by
  unfold koszulSign
  rw [← map_mul, ← mul_pow]
  simp

lemma wedgeId {m : ℕ} (j : Ix m) (p : Chains m) :
    delta (wedge j p) + wedge j (delta p) = relation m j • p := by
  classical
  funext s
  by_cases hjs : j ∈ s
  · let t := s.erase j
    have hj : j ∉ t := Finset.notMem_erase _ _
    have hs : s = insert j t := (Finset.insert_erase hjs).symm
    rw [hs]
    simp only [Pi.add_apply, wedge, Finset.mem_insert_self,
      if_true, Finset.erase_insert hj, Pi.smul_apply, smul_eq_mul, delta]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [Finset.sum_eq_single j]
    · simp [hj, sgSqr, ← mul_assoc]
    · intro i hi hij
      by_cases hit : i ∈ t
      · simp [hit]
      · have hwi : (insert i (insert j t)).erase j = insert i t := by
          rw [Finset.insert_comm, Finset.erase_insert]
          simp [hij.symm, hj]
        have hsg : koszulSign i (insert j t) * koszulSign j (insert i t) =
            -(koszulSign j t * koszulSign i t) := by
          rw [sgIns _ _ _ hj, sgIns _ _ _ hit]
          rcases lt_or_gt_of_ne hij with h | h
          · simp [h, not_lt_of_gt h, mul_comm]
          · simp [h, not_lt_of_gt h, mul_comm]
        simp only [Finset.mem_insert, hij, hit, or_self, if_false,
          or_true, true_or, if_true, hwi]
        linear_combination relation m i * p (insert i t) * hsg
    · simp
  · simp only [Pi.add_apply, wedge, hjs, if_false, add_zero, Pi.smul_apply, smul_eq_mul, delta]
    rw [Finset.sum_eq_single j]
    · simp only [hjs, if_false, Finset.mem_insert_self, if_true, Finset.erase_insert hjs]
      linear_combination relation m j * p s * sgSqr j s
    · intro i hi hij
      simp [hij.symm, hjs]
    · simp

lemma relation_mem (m : ℕ) (j : Ix m) : relation m j ∈ ann m := by
  intro p hp
  refine ⟨wedge j p, ?_⟩
  have h := wedgeId j p
  have hz : wedge j (0 : Chains m) = 0 := by funext t; simp [wedge]
  change delta (wedge j p) = relation m j • p
  simpa only [hp, hz, add_zero] using h


lemma high_rad {m : ℕ} (i : Ix m) (hi : m ≤ 2*i.val) :
    X i ∈ (ann m).radical := by
  classical
  let J := (ann m).radical
  let f := Ideal.Quotient.mk J
  generalize ht : m - i.val = t
  induction t using Nat.strong_induction_on generalizing i with
  | h t ih =>
    let j : Ix m := ⟨2*i.val-m, by have := i.isLt; omega⟩
    have hj : m+j.val = 2*i.val := by dsimp [j]; omega
    have hv (z : Ix m) (hz : i.val < z.val) : f (X z) = 0 := by
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      apply ih (m-z.val) (by have := z.isLt; omega) z (by omega) rfl
    have he : f (relation m j) = f (X i) ^ 2 := by
      unfold relation
      simp only [map_sum]
      calc
        _ = ∑ a : Ix m, ∑ b : Ix m, if a = i ∧ b = i then f (X i) ^ 2 else 0 := by
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro b hb
          by_cases h : a.val+b.val=m+j.val
          · rw [if_pos h, map_mul]
            by_cases h1 : a=i
            · subst a
              have h2 : b=i := Fin.ext (by omega)
              subst b
              simp [pow_two]
            · rw [if_neg (by simp [h1])]
              have : i.val < a.val ∨ i.val < b.val := by
                have hx : a.val ≠ i.val := fun heq => h1 (Fin.ext heq)
                omega
              exact this.elim (fun hh => by rw [hv a hh, zero_mul]) (fun hh => by rw [hv b hh, mul_zero])
          · rw [if_neg h, map_zero, if_neg]
            rintro ⟨rfl,rfl⟩
            omega
        _ = _ := by simp [ite_and]
    have hzero : f (relation m j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical (relation_mem m j))
    apply Ideal.mem_radical_of_pow_mem (m := 2)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change f (X i ^ 2) = 0
    rwa [map_pow, ← he]


abbrev Expn (m : ℕ) := Ix m →₀ ℕ

def polyGrade {m : ℕ} (L : ℤ) (e : Expn m) : ℤ :=
  ∑ i : Ix m, (2*(i.val : ℤ)-L)*(e i : ℤ)

def grade {m : ℕ} (L : ℤ) (s : Finset (Ix m)) (e : Expn m) : ℤ :=
  (∑ j ∈ s, (((2*(m+j.val)-1 : ℕ) : ℤ)-2*L)) + polyGrade L e

lemma pg_add {m : ℕ} (L : ℤ) (u v : Expn m) :
    polyGrade L (u+v) = polyGrade L u + polyGrade L v := by
  simp [polyGrade, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]

lemma pg_single {m : ℕ} (L : ℤ) (i : Ix m) :
    polyGrade L (Finsupp.single i 1) = 2*(i.val : ℤ)-L := by
  classical
  simp [polyGrade, Finsupp.single_apply, mul_ite]

noncomputable def selectPoly {m : ℕ} (L D : ℤ) (s : Finset (Ix m)) : R m →+ R m :=
  AddMonoidAlgebra.coeffAddEquiv.symm.toAddMonoidHom.comp
    ((Finsupp.filterAddHom (fun e => grade L s e = D)).comp
      AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom)

lemma sel_coeff {m : ℕ} (L D : ℤ) (s : Finset (Ix m)) (f : R m) (e : Expn m) :
    coeff e (selectPoly L D s f) = if grade L s e = D then coeff e f else 0 := rfl

noncomputable def selectC {m : ℕ} (L D : ℤ) : Chains m →+ Chains m where
  toFun p s := selectPoly L D s (p s)
  map_zero' := by funext s; exact map_zero _
  map_add' f g := by funext s; exact map_add _ _ _

lemma sel_scalar {m : ℕ} (L D : ℤ) (s : Finset (Ix m)) (c : ℚ) (p : R m) :
    selectPoly L D s (C c * p) = C c * selectPoly L D s p := by
  apply MvPolynomial.ext
  intro e
  simp only [sel_coeff, coeff_C_mul]
  split <;> simp

lemma sel_pair {m : ℕ} (hm : 0 < m) (L D : ℤ) (s : Finset (Ix m))
    (j a b : Ix m) (hj : j ∉ s) (hab : a.val+b.val=m+j.val) (p : R m) :
    selectPoly L D s ((X a * X b)*p) =
      (X a * X b)*selectPoly L (D-1) (insert j s) p := by
  classical
  let u : Expn m := Finsupp.single a 1 + Finsupp.single b 1
  have hx : X a * X b = monomial u (1 : ℚ) := by simp [X, monomial_mul, u]
  apply MvPolynomial.ext
  intro e
  rw [sel_coeff, hx, coeff_monomial_mul', coeff_monomial_mul']
  by_cases h : u ≤ e
  · simp only [h, if_true, one_mul, sel_coeff]
    have he : u+(e-u)=e := add_tsub_cancel_of_le h
    have hg : grade L s e = grade L (insert j s) (e-u) + 1 := by
      have hG : polyGrade L e = (2*(a.val : ℤ)-L)+(2*(b.val : ℤ)-L)+polyGrade L (e-u) := calc
        _ = polyGrade L (u+(e-u)) := congrArg (polyGrade L) he.symm
        _ = _ := by simp only [u, pg_add, pg_single]
      unfold grade
      rw [Finset.sum_insert hj, hG]
      have hh : 1 ≤ 2*(m+j.val) := by omega
      push_cast [Nat.cast_sub hh]
      omega
    have : grade L s e = D ↔ grade L (insert j s) (e-u) = D-1 := by omega
    simp only [this]
  · simp [h]

lemma select_diff {m : ℕ} (hm : 0 < m) (L D : ℤ) (p : Chains m) :
    selectC L D (delta p) = delta (selectC L (D-1) p) := by
  classical
  funext s
  change selectPoly L D s (delta p s) = delta (selectC L (D-1) p) s
  unfold delta
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases h : j ∈ s
  · simp [h]
  · simp only [h, if_false]
    unfold koszulSign
    rw [mul_assoc, sel_scalar, mul_assoc]
    congr 1
    unfold relation
    simp only [Finset.sum_mul, map_sum]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    split_ifs with hab
    · exact sel_pair hm L D s j a b h hab _
    · simp

lemma select_boundary {m : ℕ} (hm : 0 < m) (L D : ℤ) {v : Chains m}
    (hv : v ∈ (diff m).range) : selectC L D v ∈ (diff m).range := by
  obtain ⟨q, rfl⟩ := hv
  exact ⟨selectC L (D-1) q, (select_diff hm L D q).symm⟩


lemma mon_ann {m : ℕ} (i : Ix m) (n : ℕ) (hn : X i ^ n ∈ ann m)
    (e : Expn m) (r : ℚ) (he : n ≤ e i) : monomial e r ∈ ann m := by
  let v : Expn m := Finsupp.single i n
  have h : v ≤ e := Finsupp.single_le_iff.mpr he
  have heq : monomial e r = (X i)^n * monomial (e-v) r := by
    rw [X_pow_eq_monomial, monomial_mul, one_mul]
    rw [show Finsupp.single i n + (e-v) = e from add_tsub_cancel_of_le h]
  rw [heq]
  exact (ann m).mul_mem_right _ hn

lemma mono_slice_zero {m : ℕ} (L D B : ℤ) (p : Chains m) (e : Expn m) (c : ℚ)
    (hs : ∀ s u, u ∈ (p s).support → grade L s u ≤ B)
    (hD : polyGrade L e+B < D) :
    selectC L D (monomial e c • p) = 0 := by
  classical
  funext s
  apply MvPolynomial.ext
  intro v
  change coeff v (selectPoly L D s (monomial e c * p s)) = coeff v 0
  rw [sel_coeff, coeff_zero, coeff_monomial_mul']
  by_cases h : e ≤ v
  · rw [if_pos h]
    by_cases he : coeff (v-e) (p s) = 0
    · simp [he]
    have hb := hs s (v-e) (MvPolynomial.mem_support_iff.mpr he)
    have hv : grade L s v = polyGrade L e + grade L s (v-e) := calc
      _ = grade L s (e+(v-e)) := congrArg _ (add_tsub_cancel_of_le h).symm
      _ = _ := by simp only [grade, pg_add]; ring
    exact if_neg (by omega)
  · simp [h]

lemma cutoff {m : ℕ} (hm : 0 < m) (L : ℤ)
    (hL : ∀ i : Ix m, 2*i.val < m → 2*(i.val : ℤ) ≤ L) :
    ∃ B : ℤ, ∀ D : ℤ, B < D → ∀ p : Chains m, delta p = 0 →
      selectC L D p ∈ (diff m).range := by
  classical
  have hn (i : Ix m) : ∃ n : ℕ, m ≤ 2*i.val → X i ^ n ∈ ann m := by
    by_cases h : m ≤ 2*i.val
    · obtain ⟨u, hu⟩ := Ideal.mem_radical_iff.mp (high_rad i h)
      exact ⟨u, fun _ => hu⟩
    · exact ⟨0, fun hi => (h hi).elim⟩
  choose N hN using hn
  let B1 : ℤ := ∑ i : Ix m, max (2*(i.val : ℤ)-L) 0 * (N i : ℤ)
  have hpg (e : Expn m) (h : ∀ i : Ix m, m ≤ 2*i.val → e i < N i) : polyGrade L e ≤ B1 := by
    apply Finset.sum_le_sum
    intro i hi
    by_cases hpos : 0 ≤ 2*(i.val : ℤ)-L
    · rw [max_eq_left hpos]
      by_cases hhi : m ≤ 2*i.val
      · exact mul_le_mul_of_nonneg_left (by exact_mod_cast (h i hhi).le) hpos
      · have heq : 2*(i.val : ℤ)-L = 0 := by have := hL i (by omega); omega
        simp [heq]
    · rw [max_eq_right (by omega), zero_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (by omega) (by positivity)
  have hfg : (diff m).ker.FG := isNoetherian_def.mp (inferInstance : IsNoetherian (R m) (Chains m)) _
  obtain ⟨n, g, hspan⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hfg
  let T : Finset ℤ := Finset.univ.biUnion fun i : Fin n => Finset.univ.biUnion
      fun s : Finset (Ix m) => ((g i s).support.image (grade L s))
  obtain ⟨B0, hB⟩ := T.finite_toSet.bddAbove
  have hg (i : Fin n) (s : Finset (Ix m)) (u : Expn m) (hu : u ∈ (g i s).support) :
      grade L s u ≤ B0 := by
    apply hB
    simp only [T, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact ⟨i, s, Finset.mem_image_of_mem _ hu⟩
  refine ⟨B0+B1, ?_⟩
  intro D hD p hp
  have hp' : p ∈ Submodule.span (R m) (Set.range g) := by rw [hspan]; exact hp
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R m)).mp hp'
  rw [← hc, map_sum]
  apply (diff m).range.sum_mem
  intro i hi
  have hcy : delta (g i) = 0 := by
    change g i ∈ (diff m).ker
    rw [← hspan]
    exact Submodule.subset_span (Set.mem_range_self i)
  rw [as_sum (c i), Finset.sum_smul, map_sum]
  apply (diff m).range.sum_mem
  intro e he
  by_cases hex : ∃ j : Ix m, m ≤ 2*j.val ∧ N j ≤ e j
  · obtain ⟨j,hj,hNle⟩ := hex
    apply select_boundary hm
    exact (mon_ann j (N j) (hN j hj) e _ hNle) (g i) hcy
  · have h := hpg e (fun j hj => by
        by_contra! hh
        exact hex ⟨j,hj,hh⟩)
    rw [mono_slice_zero L D B0 (g i) e _ (hg i) (by omega)]
    exact (diff m).range.zero_mem


lemma grade_eq {m : ℕ} (L : ℤ) (s : Finset (Ix m)) (e : Expn m) :
    grade L s e = (degree s e : ℤ) - L*(weight s e : ℤ) := by
  simp only [grade, degree, weight, polyGrade, Nat.cast_add, Nat.cast_mul, Nat.cast_sum,
    Nat.cast_ofNat, sub_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  ring

lemma select_hom {m k d : ℕ} (L : ℤ) (p : Chains m) (hp : Homogeneous p k d) :
    selectC L ((d : ℤ)-L*k) p = p := by
  funext s
  apply MvPolynomial.ext
  intro e
  change coeff e (selectPoly _ _ s _) = _
  rw [sel_coeff]
  by_cases h : coeff e (p s) = 0
  · simp [h]
  · obtain ⟨hw,hd⟩ := hp s e h
    rw [grade_eq, hw, hd, if_pos rfl]

end OMA.Aux221016783

open OMA.S_arxiv_2210_16783 OMA.Aux221016783
theorem OMA.solution : type_of% @OMA.S_arxiv_2210_16783.main := by
  intro m hm a ha _ _
  let L : ℤ := (a : ℤ)-1
  obtain ⟨B,hB⟩ := cutoff (m := m) (by omega) L (by
    intro i hi
    dsimp [L]
    omega)
  refine ⟨B.natAbs + 3*a + 4, ?_⟩
  intro k hk p hhom hcy
  let d := a*(k-3)+4*m-1
  have h3 : 3 ≤ k := by omega
  have hpos : 1 ≤ a*(k-3)+4*m := by omega
  have hbig : B < (d : ℤ)-L*k := by
    dsimp [d, L]
    push_cast [Nat.cast_sub hpos, Nat.cast_sub h3]
    have hb : B ≤ (B.natAbs : ℤ) := Int.le_natAbs
    nlinarith only [hb, (show (B.natAbs : ℤ)+3*a+4 ≤ k by exact_mod_cast hk), (show (0:ℤ) ≤ m by positivity)]
  have hh := hB _ hbig p hcy
  rw [select_hom L p hhom] at hh
  exact hh

