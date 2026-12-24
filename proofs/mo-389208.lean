import OMAStatements.S_mo_389208
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic

open OMA.S_mo_389208 Polynomial

namespace OMA.P_mo_389208

theorem localization {ι R : Type} [Fintype ι] [CommRing R] (v : R → ℕ)
    (hmul : ∀ u w : R, u ≠ 0 → w ≠ 0 → v (u * w) = v u + v w)
    (hultra : ∀ u w : R, min (v u) (v w) ≤ v (u + w))
    (y : ι → R) (r : R) (hprod : (∏ j, y j) = r)
    (hnz : ∀ j, y j ≠ 0) (hrnz : r ≠ 0) (hr : 1 ≤ v r)
    (hsep : ∀ i j, i ≠ j → v (y i - y j) = 0) :
    ∃ i, 1 ≤ v (y i) ∧ (∀ j, j ≠ i → v (y j) = 0) ∧ v (y i) = v r := by
  classical
  haveI : Nontrivial R := ⟨⟨r, 0, hrnz⟩⟩
  have h1 : v 1 = 0 := by
    have h := hmul 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at h
    omega
  have hn1 : v (-1) = 0 := by
    have h := hmul (-1) (-1) (neg_ne_zero.mpr one_ne_zero) (neg_ne_zero.mpr one_ne_zero)
    rw [neg_mul_neg, one_mul, h1] at h
    omega
  have hsum (s : Finset ι) : (∏ j ∈ s, y j) ≠ 0 → v (∏ j ∈ s, y j) = ∑ j ∈ s, v (y j) := by
    induction s using Finset.induction_on with
    | empty => simp [h1]
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      intro h
      have hs : (∏ i ∈ s, y i) ≠ 0 := fun he => h (by rw [he, mul_zero])
      rw [hmul _ _ (hnz j) hs, ih hs]
  have he : v r = ∑ j, v (y j) := by
    rw [← hprod]
    exact hsum _ (hprod.symm ▸ hrnz)
  have hex : ∃ i, 1 ≤ v (y i) := by
    by_contra h
    push_neg at h
    have hz : ∑ j, v (y j) = 0 := Finset.sum_eq_zero fun j _ => by have := h j; omega
    omega
  obtain ⟨i, hi⟩ := hex
  have hz (j : ι) (hj : j ≠ i) : v (y j) = 0 := by
    have hn : v (-y j) = v (y j) := by
      simpa [hn1] using hmul (-1) (y j) (neg_ne_zero.mpr one_ne_zero) (hnz j)
    have h := hultra (y i) (-y j)
    rw [← sub_eq_add_neg, hsep i j hj.symm, hn] at h
    omega
  exact ⟨i, hi, hz, (Finset.sum_eq_single i (fun j _ => hz j) (by simp)).symm.trans he.symm⟩

theorem splitting (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (b : k) :
    (X ^ p - X - C (b ^ p - b) : Polynomial k) =
      ∏ j : ZMod p, (X - C (b + zmodCast k j)) ∧
    (∀ i j : ZMod p, i ≠ j → (b + zmodCast k i) - (b + zmodCast k j) ≠ 0) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  let φ : ZMod p →+* k := ZMod.castHom (dvd_refl p) k
  have hφ (j : ZMod p) : φ j = zmodCast k j := (ZMod.natCast_val j).symm
  have hroots : (X ^ p - X : (ZMod p)[X]).roots = (Finset.univ : Finset (ZMod p)).val := by
    simpa only [ZMod.card] using FiniteField.roots_X_pow_card_sub_X (ZMod p)
  have hmonic : (X ^ p - X : (ZMod p)[X]).Monic :=
    monic_X_pow_sub (by simpa using hp)
  have hf := (GaloisField.splits_zmod_X_pow_sub_X p).eq_prod_roots_of_monic hmonic
  rw [hroots] at hf
  change (X ^ p - X : (ZMod p)[X]) = ∏ j : ZMod p, (X - C j) at hf
  have hk : (X ^ p - X : k[X]) = ∏ j : ZMod p, (X - C (φ j)) := by
    simpa only [Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_prod, map_C]
      using congrArg (Polynomial.map φ) hf
  refine ⟨?_, fun i j hij h => hij (ZMod.castHom_injective (R := k) ?_)⟩
  · have ht := congrArg (fun f : k[X] => f.comp (X - C b)) hk
    simp only [sub_comp, pow_comp, X_comp, prod_comp, C_comp] at ht
    calc
      _ = (X - C b) ^ p - (X - C b) := by
        rw [sub_pow_char (X : k[X]) (C b), ← map_pow, map_sub]
        ring
      _ = _ := ht.trans (Finset.prod_congr rfl (fun j _ => by rw [← hφ, map_add]; ring))
  · change φ i = φ j
    simpa only [← hφ, sub_eq_zero, add_right_inj] using h

end OMA.P_mo_389208

open OMA.P_mo_389208

theorem OMA.solution : type_of% @OMA.S_mo_389208.main := by
  refine ⟨splitting, ?_, ?_, ?_, ?_⟩
  · intro p _ R _ v hm hu y r hp hy hn hr hs
    exact localization v hm hu y r hp hy hn hr hs
  · intro k _ r poles mults f a _ ha hf hd
    classical
    let q := asDenom poles mults
    let P := asDiffNum f q a
    change P ≠ 0 ∧ 1 ≤ P.rootMultiplicity a ∧
      P.rootMultiplicity a ≤ ∑ i, mults i ∧
      (P.rootMultiplicity a = 1 ↔ f.derivative.eval a * q.eval a - f.eval a * q.derivative.eval a ≠ 0)
    have hq : q.natDegree = ∑ i, mults i := by
      unfold q asDenom
      rw [natDegree_prod_of_monic _ _ (fun i _ => (monic_X_sub_C (poles i)).pow (mults i))]
      simp [natDegree_pow, natDegree_X_sub_C]
    have hqa : q.eval a ≠ 0 := by
      unfold q asDenom
      simp only [eval_prod, eval_pow, eval_sub, eval_X, eval_C]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (sub_ne_zero.mpr (ha i))
    have hP : P ≠ 0 := by
      by_cases hfa : f.eval a = 0
      · simpa [P, asDiffNum, hfa] using mul_ne_zero hf (C_ne_zero.mpr hqa)
      · intro h
        have he := congrArg natDegree (sub_eq_zero.mp h)
        rw [natDegree_mul_C hqa, natDegree_C_mul hfa, hq] at he
        omega
    have hPa : P.IsRoot a := by simp [P, asDiffNum, IsRoot]
    have hm := (rootMultiplicity_pos hP).mpr hPa
    refine ⟨hP, hm, ?_, ?_⟩
    · calc
        P.rootMultiplicity a = ((X - C a) ^ P.rootMultiplicity a).natDegree := by simp
        _ ≤ P.natDegree := natDegree_le_of_dvd (pow_rootMultiplicity_dvd P a) hP
        _ ≤ ∑ i, mults i := (natDegree_sub_le _ _).trans
          (max_le (le_trans (natDegree_mul_C_le _ _) hd.le)
            ((natDegree_C_mul_le _ _).trans_eq hq))
    · have he := one_lt_rootMultiplicity_iff_isRoot hP (t := a)
      have hD : P.derivative.eval a = f.derivative.eval a * q.eval a -
          f.eval a * q.derivative.eval a := by simp [P, asDiffNum, derivative_mul]
      simp only [hPa, true_and] at he
      simp only [IsRoot, hD] at he
      constructor
      · intro h hz
        have := he.mpr hz
        omega
      · intro h
        by_contra hn
        exact h (he.mp (by omega))
  · letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let f : (ZMod 2)[X] := (X - C 1) ^ 2
    refine ⟨2, inferInstance, f, fun _ => 0, fun _ => 3, 1, by simp, by simp, ?_, ?_, ?_⟩
    · exact pow_ne_zero _ (X_sub_C_ne_zero _)
    · rw [show f.natDegree = 2 by
            change (((X - C 1) : (ZMod 2)[X]) ^ 2).natDegree = 2
            rw [natDegree_pow, natDegree_X_sub_C, mul_one], Fin.sum_univ_one]
      decide
    · have hP : asDiffNum f (asDenom (fun _ : Fin 1 => (0 : ZMod 2)) (fun _ => 3)) 1 = f := by
        simp [asDiffNum, asDenom, Fin.prod_univ_one, f]
      dsimp only
      rw [hP]
      have hm : 2 ≤ f.rootMultiplicity 1 :=
        (le_rootMultiplicity_iff (pow_ne_zero _ (X_sub_C_ne_zero _) : f ≠ 0)).mpr dvd_rfl
      refine ⟨hm, ?_⟩
      intro R _ v hmul hu y r hp hy hn hr hs j
      obtain ⟨i, _, hz, he⟩ := localization v hmul hu y r hp hy hn (by omega) hs
      by_cases hj : j = i
      · subst j
        omega
      · simp [hz j hj]
  · intro p hp r _ mults _ hd
    refine ⟨?_, ?_⟩
    · unfold garciaTwiceGenus
      by_cases h : p = 2
      · subst p
        have hs : 2 ∣ ∑ i, (mults i + 1) := Finset.dvd_sum (fun i _ => by have := hd i; omega)
        simp only [Nat.reduceSub, one_mul]
        omega
      · exact dvd_mul_of_dvd_left ((hp.out.even_sub_one h).two_dvd) _
    · intro R _ _ v hmul t ht hv n hbound
      clear hbound
      refine ⟨pow_ne_zero n ht, ?_⟩
      have h1 := hmul 1 1 one_ne_zero one_ne_zero
      rw [one_mul] at h1
      induction n with
      | zero => simpa only [pow_zero] using (show v 1 = 0 by omega)
      | succ n ih => rw [pow_succ, hmul _ _ (pow_ne_zero n ht) ht, ih, hv]
