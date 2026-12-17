import OMAReductions.R_oeis_a085800_R1

-- Step oeis-a085800.R1.H1: hypothesis H1 of reduction oeis-a085800.R1
-- Credit: @rongou

namespace OMA.P_oeis_a085800_R1_H1

open Finset MvPolynomial OMA.S_oeis_a085800

/-! ### Part 1: Extended staircase partition and its row lengths -/

private lemma sum_extendedStaircase (k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ range k, extendedStaircase k i = k * (k + 1) / 2 + 2 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ i ∈ range k, extendedStaircase (k + 1) i =
        (∑ i ∈ range k, extendedStaircase k i) + k := by
      have hterm : ∀ i ∈ range k, extendedStaircase (k + 1) i = extendedStaircase k i + 1 := by
        intro i hi
        have hik : i < k := mem_range.mp hi
        unfold extendedStaircase
        split_ifs <;> omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        smul_eq_mul, mul_one]
    have hlast : extendedStaircase (k + 1) k = 1 := by
      unfold extendedStaircase
      split_ifs <;> omega
    rw [hsplit, hlast, ih]
    have htri : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
      have hev : 2 ∣ k * (k + 1) := Nat.even_mul_succ_self k |>.two_dvd
      have hmul : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
      rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
    omega

private lemma exists_extendedStaircase_partition (k : ℕ) (hk : 6 ≤ k) :
    let n := k * (k + 1) / 2 + 2
    ∃ c : Nat.Partition n, ∀ i : Fin n, rowLength c i.val = extendedStaircase k i.val := by
  intro n
  let L : List ℕ := (List.range k).map (extendedStaircase k)
  have hL_pos : ∀ a ∈ L, 0 < a := by
    intro a ha
    rw [List.mem_map] at ha
    obtain ⟨j, hj, rfl⟩ := ha
    rw [List.mem_range] at hj
    unfold extendedStaircase
    split_ifs <;> omega
  have hL_sum : L.sum = n := by
    have hs : L.sum = ∑ i ∈ range k, extendedStaircase k i := by
      simp [L, Finset.sum_range]
      rw [← List.sum_ofFn]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp
    rw [hs]
    exact sum_extendedStaircase k (by omega)
  have hL_sorted : L.Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [L, List.getElem_map, List.getElem_range]
    have hjk : j < k := by simpa [L] using hj
    unfold extendedStaircase
    split_ifs <;> omega
  let c : Nat.Partition n :=
    { parts := (L : Multiset ℕ)
      parts_pos := fun ha => hL_pos _ ha
      parts_sum := by simpa using hL_sum }
  have hsort : c.parts.sort (· ≥ ·) = L := by
    have hperm : (c.parts.sort (· ≥ ·)).Perm L := by
      rw [← Multiset.coe_eq_coe]
      exact Multiset.sort_eq _ _
    have hs1 : (c.parts.sort (· ≥ ·)).Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hs1 hL_sorted
  refine ⟨c, fun i => ?_⟩
  unfold rowLength
  rw [hsort]
  by_cases hik : i.val < k
  · have hlen : i.val < L.length := by simp [L, hik]
    rw [List.getElem?_eq_getElem hlen]
    simp [L]
  · have hlen : L.length ≤ i.val := by simp [L]; omega
    rw [List.getElem?_eq_none hlen]
    simp only [Option.getD_none]
    unfold extendedStaircase
    split_ifs <;> omega

/-! ### Part 2: Beta-sets and reversed complementation -/

private def descOfSet {n : ℕ} (S : Finset ℕ) (hS : S.card = n) : Fin n → ℕ :=
  fun i => S.orderEmbOfFin hS i.rev

private noncomputable def expOfSet {n : ℕ} (S : Finset ℕ) (hS : S.card = n) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (descOfSet S hS)

private noncomputable def setCoeff {n : ℕ} (P : MvPolynomial (Fin n) ℤ) (S : Finset ℕ) : ℤ :=
  if hS : S.card = n then P.coeff (expOfSet S hS) else 0

private def revCompl (n : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.range (2 * n) \ S).image (fun x => 2 * n - 1 - x)

private lemma descOfSet_strictAnti {n : ℕ} (S : Finset ℕ) (hS : S.card = n) :
    StrictAnti (descOfSet S hS) := by
  intro a b hab
  unfold descOfSet
  exact (S.orderEmbOfFin hS).strictMono (Fin.rev_lt_rev.mpr hab)

private lemma descOfSet_mem {n : ℕ} (S : Finset ℕ) (hS : S.card = n) (i : Fin n) :
    descOfSet S hS i ∈ S :=
  S.orderEmbOfFin_mem hS i.rev

private lemma descOfSet_image {n : ℕ} (S : Finset ℕ) (hS : S.card = n) :
    Finset.univ.image (descOfSet S hS) = S := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact descOfSet_mem S hS i
  · rw [Finset.card_image_of_injective _ (descOfSet_strictAnti S hS).injective,
      Finset.card_univ, Fintype.card_fin, hS]

private lemma descOfSet_eq_of_strictAnti {n : ℕ} (f : Fin n → ℕ) (hf : StrictAnti f) :
    ∃ hS : (Finset.univ.image f).card = n, descOfSet (Finset.univ.image f) hS = f := by
  have hS : (Finset.univ.image f).card = n := by
    rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
  refine ⟨hS, ?_⟩
  let g : Fin n ↪o ℕ :=
    OrderEmbedding.ofStrictMono (fun i => f i.rev) fun a b hab => hf (Fin.rev_lt_rev.mpr hab)
  have hg_mem : ∀ i, g i ∈ Finset.univ.image f := fun i => Finset.mem_image_of_mem f (mem_univ _)
  have hg_eq : (g : Fin n → ℕ) = ((Finset.univ.image f).orderEmbOfFin hS : Fin n → ℕ) :=
    Finset.orderEmbOfFin_unique hS hg_mem g.strictMono
  funext i
  unfold descOfSet
  rw [← congrFun hg_eq i.rev]
  change f i.rev.rev = f i
  rw [Fin.rev_rev]

private lemma rowLength_anti {n : ℕ} (s : Nat.Partition n) :
    Antitone (rowLength s) := by
  intro i j hij
  unfold rowLength
  let L := s.parts.sort (· ≥ ·)
  have hs : L.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  by_cases hj : j < L.length
  · have hi : i < L.length := lt_of_le_of_lt hij hj
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
    simp only [Option.getD_some]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hs i j hi hj hlt
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hj)]
    simp

private lemma beta_strictAnti {n : ℕ} (s : Nat.Partition n) :
    StrictAnti (fun i : Fin n => rowLength s i.val + (n - 1 - i.val)) := by
  intro a b hab
  have hanti : rowLength s b.val ≤ rowLength s a.val := rowLength_anti s (le_of_lt hab)
  have ha := a.isLt
  have hb := b.isLt
  have hlt : a.val < b.val := hab
  dsimp only
  omega

private lemma revCompl_subset {n : ℕ} (S : Finset ℕ) :
    revCompl n S ⊆ Finset.range (2 * n) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  have hx' : x < 2 * n := Finset.mem_range.mp (Finset.mem_sdiff.mp hx).1
  exact Finset.mem_range.mpr (by omega)

private lemma mem_revCompl_iff {n : ℕ} {S : Finset ℕ} (y : ℕ) :
    y ∈ revCompl n S ↔ y < 2 * n ∧ 2 * n - 1 - y ∉ S := by
  unfold revCompl
  simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_range]
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    refine ⟨by omega, ?_⟩
    rwa [show 2 * n - 1 - (2 * n - 1 - x) = x by omega]
  · rintro ⟨hy1, hy2⟩
    exact ⟨2 * n - 1 - y, ⟨by omega, hy2⟩, by omega⟩

private lemma revCompl_card {n : ℕ} {S : Finset ℕ} (hsub : S ⊆ Finset.range (2 * n))
    (hS : S.card = n) : (revCompl n S).card = n := by
  unfold revCompl
  rw [Finset.card_image_of_injOn]
  · rw [Finset.card_sdiff_of_subset hsub, Finset.card_range, hS]
    omega
  · intro x hx y hy hxy
    have hx' : x < 2 * n := Finset.mem_range.mp (Finset.mem_sdiff.mp hx).1
    have hy' : y < 2 * n := Finset.mem_range.mp (Finset.mem_sdiff.mp hy).1
    dsimp only at hxy
    omega

private lemma revCompl_range (n : ℕ) : revCompl n (Finset.range n) = Finset.range n := by
  ext y
  rw [mem_revCompl_iff, Finset.mem_range, Finset.mem_range]
  omega

private lemma revCompl_invol {n : ℕ} {S : Finset ℕ} (hsub : S ⊆ Finset.range (2 * n)) :
    revCompl n (revCompl n S) = S := by
  ext y
  rw [mem_revCompl_iff, mem_revCompl_iff]
  constructor
  · rintro ⟨hy, hnot⟩
    by_contra hny
    apply hnot
    exact ⟨by omega, by rwa [show 2 * n - 1 - (2 * n - 1 - y) = y by omega]⟩
  · intro hy
    have hylt : y < 2 * n := Finset.mem_range.mp (hsub hy)
    refine ⟨hylt, ?_⟩
    rintro ⟨_, hnot⟩
    apply hnot
    rwa [show 2 * n - 1 - (2 * n - 1 - y) = y by omega]

private lemma beta_conjugate_eq_revCompl {n k : ℕ} (hk : 6 ≤ k) (hn : n = k * (k + 1) / 2 + 2)
    (c s : Nat.Partition n)
    (hc : ∀ i : Fin n, rowLength c i.val = extendedStaircase k i.val)
    (hs : ∀ i : Fin n, rowLength s i.val =
      ((Finset.range k).filter (fun j => i.val < extendedStaircase k j)).card) :
    Finset.univ.image (fun i : Fin n => rowLength s i.val + (n - 1 - i.val)) =
      revCompl n (Finset.univ.image (fun i : Fin n => rowLength c i.val + (n - 1 - i.val))) := by
  have hkn : k + 2 ≤ n := by
    have : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
      have hev : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
      exact Nat.mul_div_cancel' hev
    nlinarith
  let Bc := Finset.univ.image (fun i : Fin n => rowLength c i.val + (n - 1 - i.val))
  let Bs := Finset.univ.image (fun i : Fin n => rowLength s i.val + (n - 1 - i.val))
  have hBc_card : Bc.card = n := by
    rw [Finset.card_image_of_injective _ (beta_strictAnti c).injective, Finset.card_univ, Fintype.card_fin]
  have hBs_card : Bs.card = n := by
    rw [Finset.card_image_of_injective _ (beta_strictAnti s).injective, Finset.card_univ, Fintype.card_fin]
  have hBc_sub : Bc ⊆ Finset.range (2 * n) := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    rw [hc j, Finset.mem_range]
    unfold extendedStaircase
    split_ifs <;> omega
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    rw [mem_revCompl_iff]
    have hsi_le : rowLength s i.val ≤ k := by
      rw [hs i]
      exact (Finset.card_filter_le _ _).trans (by simp)
    refine ⟨by omega, ?_⟩
    intro hmem
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    have hsum : rowLength s i.val + rowLength c j.val = i.val + j.val + 1 := by omega
    rw [hc j, hs i] at hsum
    have hanti_es : ∀ a b : ℕ, a ≤ b → extendedStaircase k b ≤ extendedStaircase k a := by
      intro a b hab
      unfold extendedStaircase
      split_ifs <;> omega
    by_cases hlt : i.val < extendedStaircase k j.val
    · have hjk : j.val < k := by
        by_contra hge
        have : extendedStaircase k j.val = 0 := by
          unfold extendedStaircase; split_ifs <;> omega
        omega
      have hsub : Finset.range (j.val + 1) ⊆
          (Finset.range k).filter (fun l => i.val < extendedStaircase k l) := by
        intro l hl
        rw [Finset.mem_range] at hl
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, lt_of_lt_of_le hlt (hanti_es l j.val (by omega))⟩
      have hcard : j.val + 1 ≤ ((Finset.range k).filter (fun l => i.val < extendedStaircase k l)).card := by
        simpa using Finset.card_le_card hsub
      omega
    · have hsub : (Finset.range k).filter (fun l => i.val < extendedStaircase k l) ⊆
          Finset.range j.val := by
        intro l hl
        rw [Finset.mem_filter, Finset.mem_range] at hl
        rw [Finset.mem_range]
        by_contra hge
        have hle := hanti_es j.val l (by omega)
        omega
      have hcard : ((Finset.range k).filter (fun l => i.val < extendedStaircase k l)).card ≤ j.val := by
        simpa using Finset.card_le_card hsub
      omega
  · rw [revCompl_card hBc_sub hBc_card, hBs_card]

/-! ### Part 3: Antisymmetric polynomials and signed rim-hook formula -/

private noncomputable def vand (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∏ ij ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun ij => ij.1 < ij.2),
    (X ij.1 - X ij.2)

private noncomputable def powSum (n r : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ) ^ r

private def IsAntisymm {n : ℕ} (P : MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ i j : Fin n, i ≠ j → rename (Equiv.swap i j) P = -P

private lemma vand_antisymm (n : ℕ) : IsAntisymm (vand n) := by
  intro i j hij
  let V := Matrix.vandermonde (fun a : Fin n => -(X a : MvPolynomial (Fin n) ℤ))
  have hvand : vand n = V.det := by
    unfold vand
    rw [Matrix.det_vandermonde, Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
    apply Finset.prod_congr rfl
    intro a _
    rw [← Finset.prod_filter]
    congr 1
    · ext b; simp
    · funext b; dsimp [V]; ring
  rw [hvand, AlgHom.map_det]
  have hmap : V.map (rename (Equiv.swap i j)) = V.submatrix (Equiv.swap i j) id := by
    ext a b
    simp [V, Matrix.vandermonde_apply]
  change (V.map (rename (Equiv.swap i j))).det = -V.det
  rw [hmap, Matrix.det_permute, Equiv.Perm.sign_swap hij]
  simp

private lemma psum_symm (n r : ℕ) (σ : Equiv.Perm (Fin n)) :
    rename σ (powSum n r) = powSum n r := by
  simp only [powSum, map_sum, map_pow, rename_X]
  exact Equiv.sum_comp σ (fun i : Fin n => (X i : MvPolynomial (Fin n) ℤ) ^ r)

private lemma mul_psum_antisymm {n : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP : IsAntisymm P) (r : ℕ) :
    IsAntisymm (P * powSum n r) := by
  intro i j hij
  rw [map_mul, hP i j hij, psum_symm, neg_mul]

private lemma coeff_swap {n : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP : IsAntisymm P)
    (i j : Fin n) (hij : i ≠ j) (f : Fin n → ℕ) :
    P.coeff (Finsupp.equivFunOnFinite.symm (f ∘ Equiv.swap i j)) =
      - P.coeff (Finsupp.equivFunOnFinite.symm f) := by
  let e : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm f
  have hmap : e.mapDomain (Equiv.swap i j) =
      Finsupp.equivFunOnFinite.symm (f ∘ Equiv.swap i j) := by
    ext x
    rw [Finsupp.mapDomain_equiv_apply]
    simp [e, Function.comp]
  have h := coeff_rename_mapDomain (Equiv.swap i j) (Equiv.swap i j).injective P e
  rw [hP i j hij, coeff_neg, hmap] at h
  linarith

private lemma coeff_eq_zero_of_eq {n : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP : IsAntisymm P)
    (i j : Fin n) (hij : i ≠ j) (f : Fin n → ℕ) (heq : f i = f j) :
    P.coeff (Finsupp.equivFunOnFinite.symm f) = 0 := by
  have hcomp : f ∘ Equiv.swap i j = f := by
    funext x
    by_cases hxi : x = i
    · subst hxi; simp [heq]
    by_cases hxj : x = j
    · subst hxj; simp [heq]
    simp [Equiv.swap_apply_of_ne_of_ne hxi hxj]
  have h := coeff_swap hP i j hij f
  rw [hcomp] at h
  omega

private lemma coeff_shift_right {n : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP : IsAntisymm P) :
    ∀ (m : ℕ) (i : ℕ) (him : i + m < n) (f : Fin n → ℕ),
      (∀ a b : Fin n, a < b → a.val ≠ i → b.val ≠ i → f b < f a) →
      (∀ a : Fin n, a.val < i → f ⟨i, by omega⟩ < f a) →
      (∀ a : Fin n, i < a.val → a.val ≤ i + m → f ⟨i, by omega⟩ < f a) →
      (∀ a : Fin n, i + m < a.val → f a < f ⟨i, by omega⟩) →
      P.coeff (Finsupp.equivFunOnFinite.symm f) =
        (-1 : ℤ) ^ m * setCoeff P (Finset.univ.image f) := by
  intro m
  induction m with
  | zero =>
    intro i hi f hrest hleft _ hright
    have hanti : StrictAnti f := by
      intro a b hab
      by_cases hai : a.val = i
      · have hae : a = ⟨i, hi⟩ := Fin.ext hai
        rw [hae]
        exact hright b (by have : a.val < b.val := hab; omega)
      · by_cases hbi : b.val = i
        · have hbe : b = ⟨i, hi⟩ := Fin.ext hbi
          rw [hbe]
          exact hleft a (by have : a.val < b.val := hab; omega)
        · exact hrest a b hab hai hbi
    obtain ⟨hcard, hdesc⟩ := descOfSet_eq_of_strictAnti f hanti
    unfold setCoeff expOfSet
    rw [dif_pos hcard, hdesc, pow_zero, one_mul]
  | succ m ih =>
    intro i him f hrest hleft hmid hright
    let u : Fin n := ⟨i, by omega⟩
    let v : Fin n := ⟨i + 1, by omega⟩
    have huv : u ≠ v := by intro h; have := congrArg Fin.val h; dsimp [u, v] at this; omega
    let f' : Fin n → ℕ := f ∘ Equiv.swap u v
    have hf'_u : f' u = f v := by simp [f', Equiv.swap_apply_left]
    have hf'_v : f' v = f u := by simp [f', Equiv.swap_apply_right]
    have hf'_other : ∀ x : Fin n, x ≠ u → x ≠ v → f' x = f x := by
      intro x hxu hxv
      simp [f', Equiv.swap_apply_of_ne_of_ne hxu hxv]
    have himg : Finset.univ.image f' = Finset.univ.image f := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, f', Function.comp]
      constructor
      · rintro ⟨x, rfl⟩; exact ⟨Equiv.swap u v x, rfl⟩
      · rintro ⟨x, rfl⟩; exact ⟨Equiv.swap u v x, by simp⟩
    have hswap : P.coeff (Finsupp.equivFunOnFinite.symm f) =
        - P.coeff (Finsupp.equivFunOnFinite.symm f') := by
      have h := coeff_swap hP u v huv f
      linarith
    rw [hswap, ← himg]
    have hstep := ih (i + 1) (by omega) f' ?_ ?_ ?_ ?_
    · rw [hstep, pow_succ]
      ring
    · intro a b hab ha1 hb1
      have hav : a ≠ v := fun h => ha1 (congrArg Fin.val h)
      have hbv : b ≠ v := fun h => hb1 (congrArg Fin.val h)
      by_cases hau : a = u
      · subst hau
        have hbu : b ≠ u := ne_of_gt hab
        rw [hf'_u, hf'_other b hbu hbv]
        have hvb : v < b := by
          change i + 1 < b.val
          have : i < b.val := hab
          omega
        exact hrest v b hvb (by dsimp [v]; omega) (by intro h; exact hbu (Fin.ext h))
      · by_cases hbu : b = u
        · subst hbu
          rw [hf'_u, hf'_other a hau hav]
          have hav' : a < v := lt_trans hab (by change i < i + 1; omega)
          exact hrest a v hav' (fun h => hau (Fin.ext h)) (by dsimp [v]; omega)
        · rw [hf'_other a hau hav, hf'_other b hbu hbv]
          exact hrest a b hab (fun h => hau (Fin.ext h)) (fun h => hbu (Fin.ext h))
    · intro a ha
      change f' v < f' a
      rw [hf'_v]
      by_cases hau : a = u
      · subst hau
        rw [hf'_u]
        exact hmid v (by dsimp [v]; omega) (by dsimp [v]; omega)
      · have hav : a ≠ v := fun h => by have := congrArg Fin.val h; dsimp [v] at this; omega
        rw [hf'_other a hau hav]
        exact hleft a (by have : a.val ≠ i := fun h => hau (Fin.ext h); omega)
    · intro a ha1 ha2
      change f' v < f' a
      rw [hf'_v]
      have hau : a ≠ u := fun h => by have := congrArg Fin.val h; dsimp [u] at this; omega
      have hav : a ≠ v := fun h => by have := congrArg Fin.val h; dsimp [v] at this; omega
      rw [hf'_other a hau hav]
      exact hmid a (by omega) (by omega)
    · intro a ha
      change f' a < f' v
      rw [hf'_v]
      have hau : a ≠ u := fun h => by have := congrArg Fin.val h; dsimp [u] at this; omega
      have hav : a ≠ v := fun h => by have := congrArg Fin.val h; dsimp [v] at this; omega
      rw [hf'_other a hau hav]
      exact hright a (by omega)

private lemma setCoeff_mul_psum {n : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP : IsAntisymm P)
    (r : ℕ) (hr : 0 < r) (S : Finset ℕ) (hS : S.card = n) :
    setCoeff (P * powSum n r) S =
      ∑ a ∈ S.filter (fun a => r ≤ a ∧ a - r ∉ S),
        (-1 : ℤ) ^ (S.filter (fun b => a - r < b ∧ b < a)).card *
          setCoeff P ((S.erase a) ∪ {a - r}) := by
  unfold setCoeff
  rw [dif_pos hS]
  unfold powSum
  rw [Finset.mul_sum, coeff_sum]
  let e : Fin n →₀ ℕ := expOfSet S hS
  let d : Fin n → ℕ := descOfSet S hS
  have hd_anti : StrictAnti d := descOfSet_strictAnti S hS
  have hd_img : Finset.univ.image d = S := descOfSet_image S hS
  have hterm : ∀ i : Fin n,
      (P * (X i : MvPolynomial (Fin n) ℤ) ^ r).coeff e =
      if r ≤ d i ∧ d i - r ∉ S then
        (-1 : ℤ) ^ (S.filter (fun b => d i - r < b ∧ b < d i)).card *
          setCoeff P ((S.erase (d i)) ∪ {d i - r})
      else 0 := by
    intro i
    rw [X_pow_eq_monomial, coeff_mul_monomial']
    simp only [Finsupp.single_le_iff, mul_one]
    have hei : e i = d i := rfl
    rw [hei]
    by_cases hle : r ≤ d i
    · rw [if_pos hle]
      let f : Fin n → ℕ := fun x => if x = i then d i - r else d x
      have hf_eq : e - Finsupp.single i r = Finsupp.equivFunOnFinite.symm f := by
        ext x
        change e x - (Finsupp.single i r) x = f x
        have hex : e x = d x := rfl
        rw [hex, Finsupp.single_apply]
        by_cases hxi : x = i
        · subst hxi; simp [f]
        · have hix : i ≠ x := Ne.symm hxi
          simp [f, hxi, hix]
      rw [hf_eq]
      by_cases hmem : d i - r ∈ S
      · rw [if_neg (by tauto)]
        rw [← hd_img] at hmem
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
        have hij : i ≠ j := by
          intro h; subst h; omega
        apply coeff_eq_zero_of_eq hP i j hij f
        simp [f, hij.symm, hj]
      · rw [if_pos ⟨hle, hmem⟩]
        let M : Finset (Fin n) := Finset.univ.filter (fun x => i < x ∧ d i - r < d x)
        let m : ℕ := M.card
        have hm_eq : m = (S.filter (fun b => d i - r < b ∧ b < d i)).card := by
          unfold m M
          refine Finset.card_bij (fun x _ => d x) ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact ⟨descOfSet_mem S hS x, hx.2, hd_anti hx.1⟩
          · intro x _ y _ hxy; exact hd_anti.injective hxy
          · intro b hb
            simp only [Finset.mem_filter] at hb
            have hbS : b ∈ Finset.univ.image d := hd_img ▸ hb.1
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hbS
            refine ⟨x, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hix : i < x := by
              by_contra hle'
              have := hd_anti.antitone (le_of_not_gt hle')
              omega
            exact ⟨hix, hb.2.1⟩
        have hm_le : i.val + m < n := by
          have hsub : M ⊆ Finset.univ.filter (fun x : Fin n => i.val < x.val) := by
            intro x hx
            simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hx.1
          have hc1 : m ≤ (Finset.univ.filter (fun x : Fin n => i.val < x.val)).card :=
            Finset.card_le_card hsub
          have hc2 : (Finset.univ.filter (fun x : Fin n => i.val < x.val)).card = n - 1 - i.val := by
            have hbij : (Finset.univ.filter (fun x : Fin n => i.val < x.val)).card =
                (Finset.range (n - 1 - i.val)).card := by
              refine Finset.card_bij (fun x _ => x.val - i.val - 1) ?_ ?_ ?_
              · intro x hx
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                simp only [Finset.mem_range]
                have := x.isLt
                omega
              · intro x hx y hy hxy
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
                ext; omega
              · intro t ht
                rw [Finset.mem_range] at ht
                refine ⟨⟨i.val + 1 + t, by omega⟩, ?_, by dsimp; omega⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                omega
            rw [hbij, Finset.card_range]
          have := i.isLt
          omega
        have himg_f : Finset.univ.image f = (S.erase (d i)) ∪ {d i - r} := by
          ext y
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_erase, Finset.mem_singleton]
          constructor
          · rintro ⟨x, rfl⟩
            by_cases hxi : x = i
            · subst hxi; exact Or.inr (by simp [f])
            · refine Or.inl ⟨?_, ?_⟩
              · simp [f, hxi]; exact fun h => hxi (hd_anti.injective h)
              · simp [f, hxi]; exact descOfSet_mem S hS x
          · rintro (⟨hne, hyS⟩ | rfl)
            · rw [← hd_img] at hyS
              obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hyS
              have hxi : x ≠ i := fun h => hne (congrArg d h)
              exact ⟨x, by simp [f, hxi]⟩
            · exact ⟨i, by simp [f]⟩
        rw [← hm_eq, ← himg_f]
        apply coeff_shift_right hP m i.val hm_le f
        · intro a b hab hai hbi
          have ha : a ≠ i := fun h => hai (congrArg Fin.val h)
          have hb : b ≠ i := fun h => hbi (congrArg Fin.val h)
          simp only [f, ha, hb, ↓reduceIte]
          exact hd_anti hab
        · intro a ha
          have hai : a ≠ i := fun h => by subst h; omega
          have heq_i : (⟨i.val, by omega⟩ : Fin n) = i := Fin.ext rfl
          rw [heq_i]
          simp only [f, ↓reduceIte, hai]
          have hlt : d i < d a := hd_anti ha
          omega
        · intro a ha1 ha2
          have hai : a ≠ i := fun h => by subst h; omega
          have heq_i : (⟨i.val, by omega⟩ : Fin n) = i := Fin.ext rfl
          rw [heq_i]
          simp only [f, ↓reduceIte, hai]
          by_contra hle'
          have hsub : M ⊆ Finset.univ.filter (fun x : Fin n => i.val < x.val ∧ x.val < a.val) := by
            intro x hx
            simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            refine ⟨hx.1, ?_⟩
            by_contra hge
            have hxa : d x ≤ d a := hd_anti.antitone (le_of_not_gt hge)
            omega
          have hcard_le : m ≤ (Finset.univ.filter (fun x : Fin n => i.val < x.val ∧ x.val < a.val)).card :=
            Finset.card_le_card hsub
          have hcard_eq : (Finset.univ.filter (fun x : Fin n => i.val < x.val ∧ x.val < a.val)).card =
              a.val - i.val - 1 := by
            have hbij : (Finset.univ.filter (fun x : Fin n => i.val < x.val ∧ x.val < a.val)).card =
                (Finset.range (a.val - i.val - 1)).card := by
              refine Finset.card_bij (fun x _ => x.val - i.val - 1) ?_ ?_ ?_
              · intro x hx
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                simp only [Finset.mem_range]; omega
              · intro x hx y hy hxy
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
                ext; omega
              · intro t ht
                rw [Finset.mem_range] at ht
                have ha_lt := a.isLt
                refine ⟨⟨i.val + 1 + t, by omega⟩, ?_, by dsimp; omega⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                omega
            rw [hbij, Finset.card_range]
          omega
        · intro a ha
          have hai : a ≠ i := fun h => by subst h; omega
          have heq_i : (⟨i.val, by omega⟩ : Fin n) = i := Fin.ext rfl
          rw [heq_i]
          simp only [f, ↓reduceIte, hai]
          have hne_val : d a ≠ d i - r := fun h => hmem (h ▸ descOfSet_mem S hS a)
          by_contra hge
          have hlt' : d i - r < d a := by omega
          have hsub : Finset.univ.filter (fun x : Fin n => i.val < x.val ∧ x.val ≤ a.val) ⊆ M := by
            intro x hx
            simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            refine ⟨hx.1, lt_of_lt_of_le hlt' (hd_anti.antitone hx.2)⟩
          have hcard_le : (Finset.univ.filter (fun x : Fin n => i.val < x.val ∧ x.val ≤ a.val)).card ≤ m :=
            Finset.card_le_card hsub
          have hcard_eq : (Finset.univ.filter (fun x : Fin n => i.val < x.val ∧ x.val ≤ a.val)).card =
              a.val - i.val := by
            have hbij : (Finset.univ.filter (fun x : Fin n => i.val < x.val ∧ x.val ≤ a.val)).card =
                (Finset.range (a.val - i.val)).card := by
              refine Finset.card_bij (fun x _ => x.val - i.val - 1) ?_ ?_ ?_
              · intro x hx
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
                simp only [Finset.mem_range]; omega
              · intro x hx y hy hxy
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
                ext; omega
              · intro t ht
                rw [Finset.mem_range] at ht
                have ha_lt := a.isLt
                refine ⟨⟨i.val + 1 + t, by omega⟩, ?_, by dsimp; omega⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                omega
            rw [hbij, Finset.card_range]
          omega
    · rw [if_neg hle, if_neg (by tauto)]
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun i _ => d i) ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨descOfSet_mem S hS i, hi⟩
  · intro x _ y _ hxy; exact hd_anti.injective hxy
  · intro a ha
    simp only [Finset.mem_filter] at ha
    have ha' : a ∈ Finset.univ.image d := hd_img ▸ ha.1
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha'
    exact ⟨i, by simp [ha.2], rfl⟩
  · intro i _; rfl

/-! ### Part 4: Base case and sign-twist induction under `revCompl` -/

private lemma vand_totalDegree_le (n : ℕ) :
    (vand n).totalDegree ≤ ∑ i ∈ Finset.range n, i := by
  unfold vand
  have h1 : (∏ ij ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun ij : Fin n × Fin n => ij.1 < ij.2),
      ((X ij.1 : MvPolynomial (Fin n) ℤ) - X ij.2)).totalDegree ≤
      ∑ ij ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun ij : Fin n × Fin n => ij.1 < ij.2),
        ((X ij.1 : MvPolynomial (Fin n) ℤ) - X ij.2).totalDegree :=
    MvPolynomial.totalDegree_finsetProd _ _
  have h2 : ∀ ij : Fin n × Fin n,
      ((X ij.1 : MvPolynomial (Fin n) ℤ) - X ij.2).totalDegree ≤ 1 := by
    intro ij
    exact (MvPolynomial.totalDegree_sub _ _).trans
      (max_le (MvPolynomial.totalDegree_X _).le (MvPolynomial.totalDegree_X _).le)
  have h3 : (∑ ij ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun ij : Fin n × Fin n => ij.1 < ij.2),
      ((X ij.1 : MvPolynomial (Fin n) ℤ) - X ij.2).totalDegree) ≤
      ((Finset.univ : Finset (Fin n × Fin n)).filter (fun ij : Fin n × Fin n => ij.1 < ij.2)).card := by
    calc _ ≤ ∑ _ij ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun ij : Fin n × Fin n => ij.1 < ij.2), 1 :=
          Finset.sum_le_sum fun ij _ => h2 ij
      _ = _ := by simp
  have h4 : ((Finset.univ : Finset (Fin n × Fin n)).filter (fun ij : Fin n × Fin n => ij.1 < ij.2)).card =
      ∑ i ∈ Finset.range n, i := by
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product_right]
    have hrow : ∀ j : Fin n,
        (∑ i : Fin n, if i < j then 1 else 0) = j.val := by
      intro j
      rw [← Finset.card_filter]
      have hbij : (Finset.univ.filter (fun i : Fin n => i < j)).card = (Finset.range j.val).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact Finset.mem_range.mpr hi
        · intro x _ y _ hxy; exact Fin.ext hxy
        · intro t ht; rw [Finset.mem_range] at ht
          have hj := j.isLt
          exact ⟨⟨t, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ht, rfl⟩
      rw [hbij, Finset.card_range]
    simp_rw [hrow]
    exact Fin.sum_univ_eq_sum_range (fun i => i) n
  omega

private lemma setCoeff_vand_eq_zero_of_ne_range {n : ℕ} (S : Finset ℕ) (hS : S.card = n)
    (hne : S ≠ Finset.range n) : setCoeff (vand n) S = 0 := by
  unfold setCoeff
  rw [dif_pos hS]
  by_contra hnz
  have hdeg := MvPolynomial.le_totalDegree (Finsupp.mem_support_iff.mpr hnz)
  have hvle := vand_totalDegree_le n
  have hsum_eq : (expOfSet S hS).sum (fun _ k => k) = ∑ x ∈ S, x := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    change (∑ i : Fin n, descOfSet S hS i) = ∑ x ∈ S, x
    conv_rhs => rw [← descOfSet_image S hS]
    rw [Finset.sum_image (fun x _ y _ hxy => (descOfSet_strictAnti S hS).injective hxy)]
  have hlt : ∑ i ∈ Finset.range n, i < ∑ x ∈ S, x := by
    let e := S.orderEmbOfFin hS
    have hle_i : ∀ i : Fin n, i.val ≤ e i := by
      intro i
      rcases i with ⟨i, hi⟩
      induction i with
      | zero => dsimp only; omega
      | succ m ih =>
        have hlt_m : e ⟨m, by omega⟩ < e ⟨m + 1, hi⟩ := e.strictMono (by show m < m + 1; omega)
        have hm := ih (by omega)
        dsimp only at hm ⊢
        omega
    have hex_lt : ∃ i : Fin n, i.val < e i := by
      by_contra hall
      push Not at hall
      apply hne
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        have hx' : x ∈ Finset.univ.image e := by
          have := Finset.range_orderEmbOfFin S hS
          rw [Finset.mem_image]
          have hmem : x ∈ Set.range e := by rw [this]; exact hx
          obtain ⟨i, rfl⟩ := hmem
          exact ⟨i, Finset.mem_univ i, rfl⟩
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx'
        have := hall i
        have := hle_i i
        exact Finset.mem_range.mpr (by omega)
      · rw [Finset.card_range, hS]
    have hsum_e : ∑ x ∈ S, x = ∑ i : Fin n, e i := by
      have himg : Finset.univ.image e = S := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact S.orderEmbOfFin_mem hS i
        · rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin, hS]
      rw [← himg, Finset.sum_image (fun x _ y _ hxy => e.injective hxy)]
    rw [hsum_e, ← Fin.sum_univ_eq_sum_range (fun i => i) n]
    obtain ⟨i₀, hi₀⟩ := hex_lt
    exact Finset.sum_lt_sum (fun i _ => hle_i i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  omega

private lemma setCoeff_vand_revCompl {n : ℕ} (S : Finset ℕ) (hsub : S ⊆ Finset.range (2 * n))
    (hS : S.card = n) : setCoeff (vand n) (revCompl n S) = setCoeff (vand n) S := by
  by_cases hR : S = Finset.range n
  · subst hR; rw [revCompl_range]
  · have hR' : revCompl n S ≠ Finset.range n := by
      intro heq
      apply hR
      rw [← revCompl_invol hsub, heq, revCompl_range]
    rw [setCoeff_vand_eq_zero_of_ne_range S hS hR,
      setCoeff_vand_eq_zero_of_ne_range (revCompl n S) (revCompl_card hsub hS) hR']

private lemma setCoeff_revCompl_step {n : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP : IsAntisymm P)
    (c : ℤ)
    (hrec : ∀ S : Finset ℕ, S ⊆ Finset.range (2 * n) → S.card = n →
      setCoeff P (revCompl n S) = c * setCoeff P S)
    (r : ℕ) (hr : 0 < r)
    (S : Finset ℕ) (hsub : S ⊆ Finset.range (2 * n)) (hS : S.card = n) :
    setCoeff (P * powSum n r) (revCompl n S) =
      ((-1 : ℤ) ^ (r - 1) * c) * setCoeff (P * powSum n r) S := by
  have hSc : (revCompl n S).card = n := revCompl_card hsub hS
  rw [setCoeff_mul_psum hP r hr (revCompl n S) hSc, setCoeff_mul_psum hP r hr S hS, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun a _ => 2 * n - 1 - (a - r)) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter] at ha ⊢
    have ha_lt : a < 2 * n := Finset.mem_range.mp (hsub ha.1)
    rw [mem_revCompl_iff, mem_revCompl_iff]
    refine ⟨⟨by omega, ?_⟩, by omega, ?_⟩
    · rw [show 2 * n - 1 - (2 * n - 1 - (a - r)) = a - r by omega]
      exact ha.2.2
    · intro h
      have h' := h.2
      rw [show 2 * n - 1 - (2 * n - 1 - (a - r) - r) = a by omega] at h'
      exact h' ha.1
  · intro a₁ ha₁ a₂ ha₂ heq
    simp only [Finset.mem_filter] at ha₁ ha₂
    have h1 : a₁ < 2 * n := Finset.mem_range.mp (hsub ha₁.1)
    have h2 : a₂ < 2 * n := Finset.mem_range.mp (hsub ha₂.1)
    omega
  · intro a' ha'
    simp only [Finset.mem_filter] at ha'
    rw [mem_revCompl_iff] at ha'
    have hnot : ¬ (a' - r < 2 * n ∧ 2 * n - 1 - (a' - r) ∉ S) := by
      rw [← mem_revCompl_iff]
      exact ha'.2.2
    have ha_in : 2 * n - 1 - (a' - r) ∈ S := by
      by_contra hno
      exact hnot ⟨by omega, hno⟩
    refine ⟨2 * n - 1 - (a' - r), ?_, by omega⟩
    simp only [Finset.mem_filter]
    refine ⟨ha_in, by omega, ?_⟩
    rw [show 2 * n - 1 - (a' - r) - r = 2 * n - 1 - a' by omega]
    exact ha'.1.2
  · intro a ha
    simp only [Finset.mem_filter] at ha
    have ha_lt : a < 2 * n := Finset.mem_range.mp (hsub ha.1)
    let a' : ℕ := 2 * n - 1 - (a - r)
    have hS'_eq : ((revCompl n S).erase a') ∪ {a' - r} = revCompl n ((S.erase a) ∪ {a - r}) := by
      ext y
      simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, mem_revCompl_iff]
      constructor
      · rintro (⟨hne, hy1, hy2⟩ | rfl)
        · refine ⟨hy1, ?_⟩
          rintro (⟨_, hS'⟩ | heq)
          · exact hy2 hS'
          · apply hne; dsimp [a']; omega
        · refine ⟨by dsimp [a']; omega, ?_⟩
          rintro (⟨hne, _⟩ | heq)
          · apply hne; dsimp [a']; omega
          · dsimp [a'] at heq; omega
      · rintro ⟨hy1, hnot⟩
        by_cases hya : y = a' - r
        · exact Or.inr hya
        · refine Or.inl ⟨?_, hy1, ?_⟩
          · intro hya'
            apply hnot
            exact Or.inr (by dsimp [a'] at hya'; omega)
          · intro hmem
            apply hnot
            exact Or.inl ⟨by dsimp [a'] at hya; omega, hmem⟩
    have hS'_sub : (S.erase a) ∪ {a - r} ⊆ Finset.range (2 * n) := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hsub (Finset.mem_of_mem_erase hx)
      · rw [Finset.mem_singleton.mp hx, Finset.mem_range]; omega
    have hS'_card : ((S.erase a) ∪ {a - r}).card = n := by
      rw [Finset.card_union_of_disjoint, Finset.card_erase_of_mem ha.1, Finset.card_singleton, hS]
      · have : 0 < n := by rw [← hS]; exact Finset.card_pos.mpr ⟨a, ha.1⟩
        omega
      · rw [Finset.disjoint_singleton_right]
        intro hmem
        exact ha.2.2 (Finset.mem_of_mem_erase hmem)
    have hcount :
        ((revCompl n S).filter (fun b' => a' - r < b' ∧ b' < a')).card +
          (S.filter (fun b => a - r < b ∧ b < a)).card = r - 1 := by
      have hbij :
          ((revCompl n S).filter (fun b' => a' - r < b' ∧ b' < a')).card =
          ((Finset.Ioo (a - r) a).filter (fun b => b ∉ S)).card := by
        refine Finset.card_bij (fun b' _ => 2 * n - 1 - b') ?_ ?_ ?_
        · intro b' hb'
          simp only [Finset.mem_filter, Finset.mem_Ioo, mem_revCompl_iff] at hb' ⊢
          exact ⟨⟨by dsimp [a'] at hb'; omega, by dsimp [a'] at hb'; omega⟩, hb'.1.2⟩
        · intro x hx y hy hxy
          simp only [Finset.mem_filter, mem_revCompl_iff] at hx hy
          omega
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_Ioo] at hb
          refine ⟨2 * n - 1 - b, ?_, by omega⟩
          simp only [Finset.mem_filter, mem_revCompl_iff]
          exact ⟨⟨by omega, by rw [show 2 * n - 1 - (2 * n - 1 - b) = b by omega]; exact hb.2⟩,
            by dsimp [a']; omega, by dsimp [a']; omega⟩
      have hSfilt : S.filter (fun b => a - r < b ∧ b < a) =
          (Finset.Ioo (a - r) a).filter (fun b => b ∈ S) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_Ioo]
        tauto
      rw [hbij, hSfilt, add_comm, Finset.card_filter_add_card_filter_not, Nat.card_Ioo]
      omega
    have hpow : (-1 : ℤ) ^ ((revCompl n S).filter (fun b' => a' - r < b' ∧ b' < a')).card =
        (-1 : ℤ) ^ (r - 1) * (-1 : ℤ) ^ (S.filter (fun b => a - r < b ∧ b < a)).card := by
      have h1 : (-1 : ℤ) ^ ((revCompl n S).filter (fun b' => a' - r < b' ∧ b' < a')).card *
          (-1 : ℤ) ^ (S.filter (fun b => a - r < b ∧ b < a)).card = (-1 : ℤ) ^ (r - 1) := by
        rw [← pow_add, hcount]
      have hsq : ((-1 : ℤ) ^ (S.filter (fun b => a - r < b ∧ b < a)).card) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      calc (-1 : ℤ) ^ ((revCompl n S).filter (fun b' => a' - r < b' ∧ b' < a')).card
        _ = ((-1 : ℤ) ^ ((revCompl n S).filter (fun b' => a' - r < b' ∧ b' < a')).card *
              (-1 : ℤ) ^ (S.filter (fun b => a - r < b ∧ b < a)).card) *
              (-1 : ℤ) ^ (S.filter (fun b => a - r < b ∧ b < a)).card := by
                linear_combination -((-1 : ℤ) ^ ((revCompl n S).filter (fun b' => a' - r < b' ∧ b' < a')).card) * hsq
        _ = (-1 : ℤ) ^ (r - 1) * (-1 : ℤ) ^ (S.filter (fun b => a - r < b ∧ b < a)).card := by
              rw [h1]
    rw [hS'_eq, hrec _ hS'_sub hS'_card, hpow]
    ring

private lemma prod_powSum_symm {n : ℕ} (L : Multiset ℕ) (σ : Equiv.Perm (Fin n)) :
    rename σ (L.map (powSum n)).prod = (L.map (powSum n)).prod := by
  induction L using Multiset.induction with
  | empty => simp
  | cons a t iht => simp [psum_symm, iht]

private lemma setCoeff_revCompl_multiset {n : ℕ} (L : Multiset ℕ) (hL : ∀ r ∈ L, 0 < r) :
    ∀ S : Finset ℕ, S ⊆ Finset.range (2 * n) → S.card = n →
      setCoeff (vand n * (L.map (powSum n)).prod) (revCompl n S) =
        (L.map (fun r => (-1 : ℤ) ^ (r - 1))).prod *
          setCoeff (vand n * (L.map (powSum n)).prod) S := by
  induction L using Multiset.induction with
  | empty =>
    intro S hsub hS
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one, one_mul]
    exact setCoeff_vand_revCompl S hsub hS
  | cons r L ih =>
    intro S hsub hS
    have hr : 0 < r := hL r (Multiset.mem_cons_self r L)
    have hL' : ∀ x ∈ L, 0 < x := fun x hx => hL x (Multiset.mem_cons_of_mem hx)
    have hanti : IsAntisymm (vand n * (L.map (powSum n)).prod) := by
      intro i j hij
      rw [map_mul, vand_antisymm n i j hij, prod_powSum_symm, neg_mul]
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [show vand n * (powSum n r * (L.map (powSum n)).prod) =
      (vand n * (L.map (powSum n)).prod) * powSum n r by ring]
    exact setCoeff_revCompl_step hanti _ (ih hL') r hr S hsub hS

end OMA.P_oeis_a085800_R1_H1

open Finset MvPolynomial OMA.S_oeis_a085800 OMA.P_oeis_a085800_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a085800_R1.H1 := by
  intro k hk
  dsimp only
  let n := k * (k + 1) / 2 + 2
  obtain ⟨c, hc⟩ := exists_extendedStaircase_partition k hk
  refine ⟨c, hc, ?_⟩
  intro s hs t
  rcases hs with hsame | hconj
  · have heq : characterValue s t = characterValue c t := by
      unfold characterValue
      have hexp :
          Finsupp.equivFunOnFinite.symm (fun i : Fin n => rowLength s i.val + (n - 1 - i.val)) =
          Finsupp.equivFunOnFinite.symm (fun i : Fin n => rowLength c i.val + (n - 1 - i.val)) := by
        congr 1; funext i; rw [hsame i, hc i]
      rw [hexp]
    rw [heq]
  · let fc : Fin n → ℕ := fun i => rowLength c i.val + (n - 1 - i.val)
    let fs : Fin n → ℕ := fun i => rowLength s i.val + (n - 1 - i.val)
    obtain ⟨hBc_card, hBc_desc⟩ := descOfSet_eq_of_strictAnti fc (beta_strictAnti c)
    obtain ⟨hBs_card, hBs_desc⟩ := descOfSet_eq_of_strictAnti fs (beta_strictAnti s)
    let P : MvPolynomial (Fin n) ℤ := vand n * (t.parts.map (powSum n)).prod
    have hchar_c : characterValue c t = setCoeff P (Finset.univ.image fc) := by
      unfold characterValue setCoeff expOfSet P vand powSum
      rw [dif_pos hBc_card, hBc_desc]
    have hchar_s : characterValue s t = setCoeff P (Finset.univ.image fs) := by
      unfold characterValue setCoeff expOfSet P vand powSum
      rw [dif_pos hBs_card, hBs_desc]
    have hrev : Finset.univ.image fs = revCompl n (Finset.univ.image fc) :=
      beta_conjugate_eq_revCompl hk rfl c s hc hconj
    have hkn : k + 2 ≤ n := by
      have : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
      dsimp [n]
      nlinarith
    have hBc_sub : Finset.univ.image fc ⊆ Finset.range (2 * n) := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      dsimp only [fc]
      rw [hc j, Finset.mem_range]
      unfold extendedStaircase
      split_ifs <;> omega
    have htwist := setCoeff_revCompl_multiset t.parts (fun _ h => t.parts_pos h)
      (Finset.univ.image fc) hBc_sub hBc_card
    have hunit : ((t.parts.map (fun r => (-1 : ℤ) ^ (r - 1))).prod) ^ 2 = 1 := by
      clear htwist
      induction t.parts using Multiset.induction with
      | empty => simp
      | cons r L ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons, mul_pow, ih, mul_one]
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
    have hmul_eq : characterValue s t =
        (t.parts.map (fun r => (-1 : ℤ) ^ (r - 1))).prod * characterValue c t := by
      rw [hchar_s, hchar_c, hrev]
      exact htwist
    rw [hmul_eq]
    constructor
    · intro h
      have hne : (t.parts.map (fun r => (-1 : ℤ) ^ (r - 1))).prod ≠ 0 := by
        intro hz; rw [hz] at hunit; norm_num at hunit
      exact (mul_eq_zero.mp h).resolve_left hne
    · intro h; rw [h, mul_zero]
