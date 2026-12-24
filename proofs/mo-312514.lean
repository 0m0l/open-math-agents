import OMAStatements.S_mo_312514

open OMA.S_mo_312514
open Polynomial

namespace OMA.P_mo_312514

lemma simple_factor {K : Type} [Field K] (P : K[X]) (r : K)
    (h0 : P.eval r = 0) (h1 : (derivative P).eval r ≠ 0) :
    ∃ U : K[X], P = (X - C r) * U ∧ U.eval r ≠ 0 := by
  have hdvd : X - C r ∣ P := dvd_iff_isRoot.mpr h0
  rcases hdvd with ⟨U, hU⟩
  refine ⟨U, hU, ?_⟩
  intro hUr
  apply h1
  rw [hU]
  simp [derivative_mul, hUr]

lemma orderAt_one_of_deriv_ne {K : Type} [Field K] (P : K[X]) (r : K)
    (h1 : (derivative P).eval r ≠ 0) :
    orderAt P r 1 := by
  have h0 : (P - C (P.eval r)).eval r = 0 := by simp
  have h1' : (derivative (P - C (P.eval r))).eval r ≠ 0 := by simpa using h1
  rcases simple_factor (P - C (P.eval r)) r h0 h1' with ⟨U, hU, hUr⟩
  exact ⟨U, by simpa using hU, hUr⟩

lemma pow_sub_C_simple {K : Type} [Field K] [CharZero K] {n : ℕ} (hn : n ≠ 0)
    {r c : K} (hrc : r ^ n = c) (hr : r ≠ 0) :
    ∃ Q : K[X], (X - C r) * Q = X ^ n - C c ∧ Q.eval r ≠ 0 := by
  have h0 : (X ^ n - C c).eval r = 0 := by simp [hrc]
  have h1 : (derivative (X ^ n - C c)).eval r ≠ 0 := by
    simp only [derivative_sub, derivative_C, sub_zero, derivative_X_pow,
      eval_mul, eval_C, eval_pow, eval_X]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn) (pow_ne_zero _ hr)
  rcases simple_factor (X ^ n - C c) r h0 h1 with ⟨Q, hQ, hQr⟩
  exact ⟨Q, hQ.symm, hQr⟩

lemma deriv_branchPoly_eval {K : Type} [Field K] {n : ℕ} (b r : K) :
    (derivative (branchPoly n b)).eval r =
      (n : K) * (r ^ n + b) ^ (n - 1) * ((n : K) * r ^ (n - 1)) := by
  unfold branchPoly
  simp [derivative_pow, derivative_add, derivative_X_pow, derivative_C, mul_assoc]

lemma branchPoly_order_zero {K : Type} [Field K] [CharZero K] {n : ℕ} (hn : n ≠ 0)
    {b : K} (hb : b ≠ 0) :
    orderAt (branchPoly n b) 0 n := by
  unfold orderAt branchPoly
  have hev : ((X ^ n + C b : K[X]) ^ n).eval 0 = b ^ n := by
    simp [zero_pow hn]
  rw [hev]
  have hsub : (X ^ n + C b : K[X]) ^ n - C (b ^ n) =
      (X ^ n + C b) ^ n - (C b) ^ n := by
    rw [map_pow]
  rw [hsub]
  refine ⟨∑ i ∈ Finset.range n, (X ^ n + C b : K[X]) ^ i * (C b) ^ (n - 1 - i), ?_, ?_⟩
  · have hgeom : ((X ^ n + C b : K[X]) - C b) *
        ∑ i ∈ Finset.range n, (X ^ n + C b : K[X]) ^ i * (C b) ^ (n - 1 - i) =
        (X ^ n + C b) ^ n - (C b) ^ n :=
      (Commute.all (X ^ n + C b : K[X]) (C b)).mul_geom_sum₂ n
    rw [← hgeom]
    simp
  · simp only [eval_finset_sum, eval_mul, eval_pow, eval_add, eval_X, eval_C, zero_pow hn, zero_add]
    have hterm : ∀ i ∈ Finset.range n, b ^ i * b ^ (n - 1 - i) = b ^ (n - 1) := by
      intro i hi
      rw [← pow_add]
      congr 1
      have hi' : i < n := Finset.mem_range.mp hi
      omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn) (pow_ne_zero _ hb)

lemma exists_four_roots {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]
    {n : ℕ} (hn : 5 ≤ n) :
    ∃ a d c : K, a ^ n = 1 ∧ d ^ n = 1 ∧ c ^ n = 1 ∧
      a ≠ 1 ∧ d ≠ 1 ∧ c ≠ 1 ∧ d ≠ a ∧ c ≠ a ∧ c ≠ d := by
  have hn0 : n ≠ 0 := by omega
  let f : K[X] := X ^ n - 1
  have hsep : f.Separable :=
    separable_X_pow_sub_C (1 : K) (Nat.cast_ne_zero.mpr hn0) one_ne_zero
  have hfdeg : f.natDegree = n := by
    rw [show f = X ^ n - C (1 : K) by simp [f], natDegree_X_pow_sub_C]
  have hcard : Fintype.card (f.rootSet K) = n := by
    rw [card_rootSet_eq_natDegree hsep (IsAlgClosed.splits_domain f), hfdeg]
  have hfne : f ≠ 0 := by
    intro h0
    have hd : f.natDegree = 0 := by rw [h0, natDegree_zero]
    omega
  have hmem_iff : ∀ x : K, x ∈ f.rootSet K ↔ x ^ n = 1 := by
    intro x
    rw [mem_rootSet_of_ne hfne]
    simp [f, sub_eq_zero]
  let S : Finset K := f.roots.toFinset
  have hSmem_root : ∀ x : K, x ∈ S ↔ x ∈ f.rootSet K := by
    intro x
    rw [mem_rootSet_of_ne hfne]
    simp [S, mem_roots hfne, IsRoot.def, aeval_def, eval₂_eq_eval_map, hfne]
  have hScard : S.card = n := by
    have hEq : S.card = Fintype.card (f.rootSet K) := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight hSmem_root)
    exact hEq.trans hcard
  have hSmem : ∀ x : K, x ∈ S ↔ x ^ n = 1 := fun x => (hSmem_root x).trans (hmem_iff x)
  have h1 : (1 : K) ∈ S := (hSmem 1).mpr (one_pow n)
  have hne_a : (S.erase 1).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem h1, hScard]
    omega
  rcases hne_a with ⟨a, ha⟩
  have haS : a ∈ S := Finset.mem_of_mem_erase ha
  have ha1 : a ≠ 1 := Finset.ne_of_mem_erase ha
  have hne_d : ((S.erase 1).erase a).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem ha, Finset.card_erase_of_mem h1, hScard]
    omega
  rcases hne_d with ⟨d, hd⟩
  have hd_er : d ∈ S.erase 1 := Finset.mem_of_mem_erase hd
  have hda : d ≠ a := Finset.ne_of_mem_erase hd
  have hdS : d ∈ S := Finset.mem_of_mem_erase hd_er
  have hd1 : d ≠ 1 := Finset.ne_of_mem_erase hd_er
  have hne_c : (((S.erase 1).erase a).erase d).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hd, Finset.card_erase_of_mem ha,
      Finset.card_erase_of_mem h1, hScard]
    omega
  rcases hne_c with ⟨c, hc⟩
  have hc_er2 : c ∈ (S.erase 1).erase a := Finset.mem_of_mem_erase hc
  have hcd : c ≠ d := Finset.ne_of_mem_erase hc
  have hc_er1 : c ∈ S.erase 1 := Finset.mem_of_mem_erase hc_er2
  have hca : c ≠ a := Finset.ne_of_mem_erase hc_er2
  have hcS : c ∈ S := Finset.mem_of_mem_erase hc_er1
  have hc1 : c ≠ 1 := Finset.ne_of_mem_erase hc_er1
  exact ⟨a, d, c, (hSmem a).mp haS, (hSmem d).mp hdS, (hSmem c).mp hcS,
    ha1, hd1, hc1, hda, hca, hcd⟩

lemma parshin_of_roots {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [DecidableEq K]
    {n : ℕ} (hn : 5 ≤ n) {a d c b : K}
    (ha : a ^ n = 1) (hd : d ^ n = 1) (hc : c ^ n = 1)
    (ha1 : a ≠ 1) (hd1 : d ≠ 1) (hc1 : c ≠ 1)
    (hda : d ≠ a) (hca : c ≠ a) (hcd : c ≠ d)
    (hb : b ^ n = coord a d) :
    parshin n a b d := by
  have hn0 : n ≠ 0 := by omega
  have hnpos : 0 < n := by omega
  have hbnz : b ≠ 0 := by
    intro hb0
    rw [hb0, zero_pow hn0] at hb
    unfold coord at hb
    have hdiv := div_eq_zero_iff.mp hb.symm
    rcases hdiv with h | h
    · exact hda (sub_eq_zero.mp h)
    · exact hd1 (sub_eq_zero.mp h)
  have hda_ne : d - a ≠ 0 := sub_ne_zero.mpr hda
  have hd1_ne : d - 1 ≠ 0 := sub_ne_zero.mpr hd1
  have hc1_ne : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
  have hca_ne : c - a ≠ 0 := sub_ne_zero.mpr hca
  have ha1_ne : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: local orders and tame cancellation
    intro r
    by_cases hrb : r ^ n + b = 0
    · -- Case 1: r^n + b = 0, so H(r) = 0, e = n
      have hHr : (branchPoly n b).eval r = 0 := by
        simp [branchPoly, hrb, zero_pow hn0]
      have hr0 : r ≠ 0 := by
        intro hr
        rw [hr, zero_pow hn0, zero_add] at hrb
        exact hbnz hrb
      have hrc : r ^ n = -b := eq_neg_of_add_eq_zero_left hrb
      rcases pow_sub_C_simple hn0 hrc hr0 with ⟨Q, hQ, hQr⟩
      have hQ' : X ^ n + C b = (X - C r) * Q := by
        rw [hQ, map_neg, sub_neg_eq_add]
      refine ⟨n, ?_, Or.inr ⟨rfl, Or.inl hHr⟩, ?_⟩
      · refine ⟨Q ^ n, ?_, by simp [hQr, pow_ne_zero]⟩
        rw [hHr, map_zero, sub_zero, branchPoly, hQ', mul_pow]
      · intro x y hxy heq
        rw [hHr, zero_mul] at heq
        have hxa : x = a := sub_eq_zero.mp heq.symm
        subst hxa
        have hy0 : y = 0 := by
          have hy : y ^ n = 0 := by linear_combination hxy - ha
          exact eq_zero_of_pow_eq_zero hy
        simp [hy0, Nat.div_self hnpos]
    · by_cases hr0 : r = 0
      · -- Case 2: r = 0, so H(0) = b^n = coord a d, e = n
        subst hr0
        have hH0 : (branchPoly n b).eval 0 = coord a d := by
          simp [branchPoly, zero_pow hn0, hb]
        refine ⟨n, branchPoly_order_zero hn0 hbnz, Or.inr ⟨rfl, Or.inr hH0⟩, ?_⟩
        intro x y hxy heq
        rw [hH0] at heq
        unfold coord at heq
        have hx1 : x - 1 ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at heq
          exact ha1 (by linear_combination h0 + heq)
        have hmul : (d - a) * (x - 1) = (x - a) * (d - 1) := by
          rw [← heq]
          field_simp [hd1_ne]
        have hxd : x = d := by
          have h0 : (1 - a) * (x - d) = 0 := by linear_combination hmul
          rcases mul_eq_zero.mp h0 with h | h
          · exact absurd h ha1_ne
          · exact sub_eq_zero.mp h
        subst hxd
        have hy0 : y = 0 := by
          have hy : y ^ n = 0 := by linear_combination hxy - hd
          exact eq_zero_of_pow_eq_zero hy
        simp [hy0, Nat.div_self hnpos]
      · -- Case 3: unramified, e = 1
        refine ⟨1, ?_, Or.inl rfl, ?_⟩
        · apply orderAt_one_of_deriv_ne
          rw [deriv_branchPoly_eval]
          exact mul_ne_zero
            (mul_ne_zero (Nat.cast_ne_zero.mpr hn0) (pow_ne_zero _ hrb))
            (mul_ne_zero (Nat.cast_ne_zero.mpr hn0) (pow_ne_zero _ hr0))
        · intro x y _ _
          simp
  · -- Part 2: at infinity in homogeneous coordinates (s, t)
    intro s t hst
    have hND : (s ^ n + b * t ^ n) ^ n ≠ 0 ∨ t ^ (n * n) ≠ 0 := by
      by_cases ht : t = 0
      · left
        have hs : s ≠ 0 := hst.resolve_right (not_not.mpr ht)
        rw [ht, zero_pow hn0, mul_zero, add_zero]
        exact pow_ne_zero _ (pow_ne_zero _ hs)
      · right
        exact pow_ne_zero _ ht
    refine ⟨hND, ?_⟩
    intro x y hxy heq
    constructor
    · intro ht
      subst ht
      rw [zero_pow (mul_ne_zero hn0 hn0), zero_mul] at heq
      have hN : (s ^ n + b * (0 : K) ^ n) ^ n ≠ 0 := hND.resolve_right (by
        simp [zero_pow (mul_ne_zero hn0 hn0)])
      have hx1 : x = 1 := sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hN)
      subst hx1
      have hy0 : y = 0 := by
        have hy : y ^ n = 0 := by linear_combination hxy - (one_pow n : (1 : K) ^ n = 1)
        exact eq_zero_of_pow_eq_zero hy
      exact ⟨rfl, hy0⟩
    · rintro ⟨hx1, _⟩
      subst hx1
      rw [sub_self, mul_zero] at heq
      have hD0 : t ^ (n * n) = 0 := (mul_eq_zero.mp heq.symm).resolve_right ha1_ne
      exact eq_zero_of_pow_eq_zero hD0
  · -- Part 3: unit at 0 in 1/H coordinate
    simp [zero_pow hn0]
  · -- Part 4: tame index at infinity
    have hgcd : Nat.gcd (n * n) n = n := Nat.gcd_eq_right (dvd_mul_left n n)
    rw [hgcd, Nat.mul_div_cancel n hnpos]
  · -- Part 5: simple root over coord a c
    let H := branchPoly n b
    let z := coord a c
    have hdeg : 0 < (H - C z).degree := by
      have hnd : (H - C z).natDegree = n * n := by
        have hHdeg : H.natDegree = n * n := by
          unfold H branchPoly
          rw [natDegree_pow]
          have h1 : (X ^ n + C b : K[X]).natDegree = n := by
            rw [natDegree_add_eq_left_of_natDegree_lt]
            · simp
            · rw [natDegree_C, natDegree_X_pow]
              exact hnpos
          rw [h1]
        rw [natDegree_sub_eq_left_of_natDegree_lt]
        · exact hHdeg
        · rw [natDegree_C, hHdeg]
          exact mul_pos hnpos hnpos
      exact natDegree_pos_iff_degree_pos.mp (hnd ▸ mul_pos hnpos hnpos)
    rcases IsAlgClosed.exists_root (H - C z) (ne_of_gt hdeg) with ⟨r, hr⟩
    have hHr : H.eval r = z := by
      have : (H - C z).eval r = 0 := hr
      simp only [eval_sub, eval_C] at this
      exact sub_eq_zero.mp this
    have hz_ne_zero : z ≠ 0 := div_ne_zero hca_ne hc1_ne
    have hrb : r ^ n + b ≠ 0 := by
      intro h0
      have : H.eval r = 0 := by simp [H, branchPoly, h0, zero_pow hn0]
      exact hz_ne_zero (hHr.symm.trans this)
    have hr0 : r ≠ 0 := by
      intro h0
      have : H.eval r = coord a d := by simp [H, branchPoly, h0, zero_pow hn0, hb]
      have hcd_eq : coord a c = coord a d := hHr.symm.trans this
      unfold coord at hcd_eq
      have hmul : (c - a) * (d - 1) = (d - a) * (c - 1) := by
        exact (div_eq_div_iff hc1_ne hd1_ne).mp hcd_eq
      have h0' : (1 - a) * (c - d) = 0 := by linear_combination -hmul
      rcases mul_eq_zero.mp h0' with h | h
      · exact ha1_ne h
      · exact hcd (sub_eq_zero.mp h)
    have hH' : (derivative H).eval r ≠ 0 := by
      rw [deriv_branchPoly_eval]
      exact mul_ne_zero
        (mul_ne_zero (Nat.cast_ne_zero.mpr hn0) (pow_ne_zero _ hrb))
        (mul_ne_zero (Nat.cast_ne_zero.mpr hn0) (pow_ne_zero _ hr0))
    have hz1 : z - 1 = (1 - a) / (c - 1) := by
      unfold z coord
      field_simp [hc1_ne]
      ring
    have hza : z - a = c * (z - 1) := by
      rw [hz1]
      unfold z coord
      field_simp [hc1_ne]
      ring
    have hz1_ne : z - 1 ≠ 0 := by
      rw [hz1]
      exact div_ne_zero ha1_ne hc1_ne
    let F : K[X] := (H - 1) ^ n - (H - C a) ^ n
    have hF0 : F.eval r = 0 := by
      simp only [F, eval_sub, eval_pow, eval_one, eval_C, hHr]
      rw [hza, mul_pow, hc, one_mul, sub_self]
    have hF1 : (derivative F).eval r ≠ 0 := by
      simp only [F, derivative_sub, derivative_pow, derivative_one, sub_zero, derivative_C,
        eval_sub, eval_mul, eval_C, eval_pow, eval_one, hHr]
      have hfac : (n : K) * (z - 1) ^ (n - 1) * (derivative H).eval r -
          (n : K) * (z - a) ^ (n - 1) * (derivative H).eval r =
          (n : K) * (derivative H).eval r * (z - 1) ^ (n - 1) * (1 - c ^ (n - 1)) := by
        rw [hza, mul_pow]
        ring
      rw [hfac]
      have hcn1 : 1 - c ^ (n - 1) ≠ 0 := by
        intro h0
        have heq1 : c ^ (n - 1) = 1 := (sub_eq_zero.mp h0).symm
        have hc_eq : c = 1 := by
          have := calc c = c * 1 := (mul_one c).symm
            _ = c * c ^ (n - 1) := by rw [heq1]
            _ = c ^ n := by rw [← pow_succ']; congr 1; omega
            _ = 1 := hc
          exact this
        exact hc1 hc_eq
      exact mul_ne_zero
        (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hn0) hH') (pow_ne_zero _ hz1_ne))
        hcn1
    rcases simple_factor F r hF0 hF1 with ⟨U, hU, hUr⟩
    exact ⟨r, U, hU, hUr⟩

end OMA.P_mo_312514

theorem OMA.solution : type_of% @OMA.S_mo_312514.main := by
  intro K _ _ _ _ n hn
  have hn0 : n ≠ 0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro η hη
    have hη0 : η ≠ 0 := by
      intro h0
      rw [h0, zero_pow hn0] at hη
      exact zero_ne_one hη
    simpa [map_one] using OMA.P_mo_312514.pow_sub_C_simple hn0 hη hη0
  · rcases OMA.P_mo_312514.exists_four_roots (K := K) hn with
      ⟨a, d, c, ha, hd, hc, ha1, hd1, hc1, hda, hca, hcd⟩
    rcases IsAlgClosed.exists_pow_nat_eq (coord a d) (by omega : 0 < n) with ⟨b, hb⟩
    exact ⟨a, d, c, b, ha, hd, hc, ha1, hd1, hc1, hda, hca, hcd, hb⟩
  · intro a d c b ha hd hc ha1 hd1 hc1 hda hca hcd hb
    exact OMA.P_mo_312514.parshin_of_roots hn ha hd hc ha1 hd1 hc1 hda hca hcd hb
