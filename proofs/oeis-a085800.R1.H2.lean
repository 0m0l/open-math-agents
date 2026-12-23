import OMAReductions.R_oeis_a085800_R1

-- Step oeis-a085800.R1.H2: hypothesis H2 of reduction oeis-a085800.R1
-- Credit: @rongou

namespace OMA.P_oeis_a085800_R1_H2

open Finset MvPolynomial OMA.S_oeis_a085800

/-! ### Part 1: Beta-sets and Frobenius polynomial machinery -/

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

private lemma strictAnti_eq_of_image_eq {n : ℕ} (f g : Fin n → ℕ)
    (hf : StrictAnti f) (hg : StrictAnti g)
    (himg : Finset.univ.image f = Finset.univ.image g) : f = g := by
  obtain ⟨hSf, hfd⟩ := descOfSet_eq_of_strictAnti f hf
  obtain ⟨hSg, hgd⟩ := descOfSet_eq_of_strictAnti g hg
  rw [← hfd, ← hgd]
  congr 1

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

private lemma sum_rowLength {n : ℕ} (s : Nat.Partition n) :
    ∑ i : Fin n, rowLength s i.val = n := by
  let L := s.parts.sort (· ≥ ·)
  have hperm : L.Perm s.parts.toList := by
    rw [← Multiset.coe_eq_coe]
    simp [L]
  have hsumL : L.sum = n := by
    have h1 : L.sum = s.parts.sum := by
      have := hperm.sum_eq
      simpa using this
    rw [h1, s.parts_sum]
  have hlenL : L.length ≤ n := by
    have hpos : ∀ x ∈ L, 1 ≤ x := by
      intro x hx
      have hx' : x ∈ s.parts := by
        have : x ∈ s.parts.toList := hperm.subset hx
        simpa using this
      exact s.parts_pos hx'
    have hle_gen : ∀ M : List ℕ, (∀ x ∈ M, 1 ≤ x) → M.length ≤ M.sum := by
      intro M
      induction M with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hp
        have ha : 1 ≤ a := hp a (by simp)
        have htl := ih (fun x hx => hp x (by simp [hx]))
        simp only [List.length_cons, List.sum_cons]
        omega
    have hle : L.length ≤ L.sum := hle_gen L hpos
    omega
  rw [Fin.sum_univ_eq_sum_range (fun i => rowLength s i) n]
  have hsplit : ∑ i ∈ Finset.range n, rowLength s i =
      ∑ i ∈ Finset.range L.length, rowLength s i := by
    symm
    refine Finset.sum_subset (Finset.range_mono hlenL) ?_
    intro i _ hi
    rw [Finset.mem_range] at hi
    unfold rowLength
    change (L[i]?).getD 0 = 0
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hi)]
    rfl
  rw [hsplit]
  conv_rhs => rw [← hsumL]
  have hget : ∀ i ∈ Finset.range L.length, rowLength s i = L.getD i 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    unfold rowLength
    change (L[i]?).getD 0 = L.getD i 0
    rw [List.getElem?_eq_getElem hi, List.getD_eq_getElem _ _ hi]
    rfl
  rw [Finset.sum_congr rfl hget]
  clear hperm hsumL hlenL hsplit hget
  induction L with
  | nil => simp
  | cons a tl ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.sum_cons]
    rw [ih, add_comm]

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

/-! ### Part 2: Antisymmetric polynomials and signed rim-hook formula -/

private noncomputable def vand (n : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∏ ij ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun ij : Fin n × Fin n => ij.1 < ij.2),
    (X ij.1 - X ij.2)

private noncomputable def powSum (n r : ℕ) : MvPolynomial (Fin n) ℤ :=
  ∑ i : Fin n, (X i : MvPolynomial (Fin n) ℤ) ^ r

private def IsAntisymm {n : ℕ} (P : MvPolynomial (Fin n) ℤ) : Prop :=
  ∀ i j : Fin n, i ≠ j → rename (Equiv.swap i j) P = -P

private lemma vand_eq_det (n : ℕ) :
    vand n = (Matrix.vandermonde (fun a : Fin n => -(X a : MvPolynomial (Fin n) ℤ))).det := by
  unfold vand
  rw [Matrix.det_vandermonde, Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
  apply Finset.prod_congr rfl
  intro a _
  rw [← Finset.prod_filter]
  congr 1
  · ext b; simp
  · funext b; ring

private lemma vand_antisymm (n : ℕ) : IsAntisymm (vand n) := by
  intro i j hij
  let V := Matrix.vandermonde (fun a : Fin n => -(X a : MvPolynomial (Fin n) ℤ))
  rw [vand_eq_det, AlgHom.map_det]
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

private lemma mul_psum_pow_antisymm {n : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP : IsAntisymm P)
    (r m : ℕ) : IsAntisymm (P * powSum n r ^ m) := by
  induction m with
  | zero => simpa using hP
  | succ m ih =>
    rw [pow_succ, ← mul_assoc]
    exact mul_psum_antisymm ih r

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

/-! ### Part 3: Vandermonde base value and positivity for p_1^m -/

private lemma setCoeff_vand_range_sq (n : ℕ) :
    setCoeff (vand n) (Finset.range n) * setCoeff (vand n) (Finset.range n) = 1 := by
  let revEquiv : Equiv.Perm (Fin n) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
  have hrev_symm : revEquiv.symm = revEquiv := rfl
  have hdesc_range : descOfSet (Finset.range n) (Finset.card_range n) =
      fun a : Fin n => a.rev.val := by
    let g : Fin n ↪o ℕ := OrderEmbedding.ofStrictMono (fun i : Fin n => i.val) (fun _ _ h => h)
    have hg_mem : ∀ i, g i ∈ Finset.range n := fun i => Finset.mem_range.mpr i.isLt
    have hg_eq : (g : Fin n → ℕ) = ((Finset.range n).orderEmbOfFin (Finset.card_range n) : Fin n → ℕ) :=
      Finset.orderEmbOfFin_unique (Finset.card_range n) hg_mem g.strictMono
    funext a
    unfold descOfSet
    rw [← congrFun hg_eq a.rev]
    rfl
  let e : Fin n →₀ ℕ := expOfSet (Finset.range n) (Finset.card_range n)
  have he_apply : ∀ a : Fin n, e a = a.rev.val := by
    intro a
    change descOfSet (Finset.range n) (Finset.card_range n) a = a.rev.val
    rw [hdesc_range]
  have hval : setCoeff (vand n) (Finset.range n) =
      (Equiv.Perm.sign revEquiv : ℤ) * (∏ i : Fin n, (-1 : ℤ) ^ i.val) := by
    unfold setCoeff
    rw [dif_pos (Finset.card_range n), vand_eq_det, Matrix.det_apply]
    change (∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, (-(X (σ i) : MvPolynomial (Fin n) ℤ)) ^ i.val).coeff e = _
    rw [coeff_sum]
    have hterm : ∀ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, (-(X (σ i) : MvPolynomial (Fin n) ℤ)) ^ i.val).coeff e =
        if σ = revEquiv then (Equiv.Perm.sign revEquiv : ℤ) * (∏ i : Fin n, (-1 : ℤ) ^ i.val) else 0 := by
      intro σ
      rw [coeff_smul, smul_eq_mul]
      have hprod1 : ∏ i : Fin n, (-(X (σ i) : MvPolynomial (Fin n) ℤ)) ^ i.val =
          C (∏ i : Fin n, (-1 : ℤ) ^ i.val) *
            ∏ i : Fin n, (X (σ i) : MvPolynomial (Fin n) ℤ) ^ i.val := by
        have hstep : ∀ i : Fin n,
            (-(X (σ i) : MvPolynomial (Fin n) ℤ)) ^ i.val =
              C ((-1 : ℤ) ^ i.val) * (X (σ i) : MvPolynomial (Fin n) ℤ) ^ i.val := by
          intro i
          rw [map_pow, ← mul_pow]
          congr 1
          simp
        simp_rw [hstep]
        rw [Finset.prod_mul_distrib, map_prod]
      have hprod2 : ∏ i : Fin n, (X (σ i) : MvPolynomial (Fin n) ℤ) ^ i.val =
          monomial (Finsupp.equivFunOnFinite.symm (fun a : Fin n => (σ.symm a).val)) (1 : ℤ) := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        have hcomp : ∏ i : Fin n, (X (σ i) : MvPolynomial (Fin n) ℤ) ^ i.val =
            ∏ a : Fin n, (X a : MvPolynomial (Fin n) ℤ) ^ (σ.symm a).val := by
          have := Equiv.prod_comp σ.symm (fun i : Fin n => (X (σ i) : MvPolynomial (Fin n) ℤ) ^ i.val)
          simpa using this.symm
        rw [hcomp]
        rfl
      rw [hprod1, hprod2, C_mul_monomial, mul_one, coeff_monomial]
      have hiff : Finsupp.equivFunOnFinite.symm (fun a : Fin n => (σ.symm a).val) = e ↔ σ = revEquiv := by
        constructor
        · intro h
          have hsymm : σ.symm = revEquiv.symm := by
            ext a
            have ha := congrArg (fun f : Fin n →₀ ℕ => f a) h
            change (σ.symm a).val = e a at ha
            rw [he_apply] at ha
            exact ha
          exact Equiv.symm_bijective.injective hsymm
        · rintro rfl
          ext a
          change (revEquiv.symm a).val = e a
          rw [he_apply]
          rfl
      by_cases hσ : σ = revEquiv
      · rw [if_pos (hiff.mpr hσ), if_pos hσ, hσ]
      · rw [if_neg (fun h => hσ (hiff.mp h)), if_neg hσ, mul_zero]
    rw [Finset.sum_congr rfl fun σ _ => hterm σ]
    simp
  rw [hval]
  have h1 : ((Equiv.Perm.sign revEquiv : ℤ)) * ((Equiv.Perm.sign revEquiv : ℤ)) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign revEquiv) with h | h <;> rw [h] <;> decide
  have h2 : (∏ i : Fin n, (-1 : ℤ) ^ i.val) * (∏ i : Fin n, (-1 : ℤ) ^ i.val) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc ((Equiv.Perm.sign revEquiv : ℤ) * ∏ i : Fin n, (-1 : ℤ) ^ i.val) *
        ((Equiv.Perm.sign revEquiv : ℤ) * ∏ i : Fin n, (-1 : ℤ) ^ i.val)
      = ((Equiv.Perm.sign revEquiv : ℤ) * (Equiv.Perm.sign revEquiv : ℤ)) *
          ((∏ i : Fin n, (-1 : ℤ) ^ i.val) * (∏ i : Fin n, (-1 : ℤ) ^ i.val)) := by ring
    _ = 1 * 1 := by rw [h1, h2]
    _ = 1 := one_mul 1

private lemma sum_ge_sum_range (S : Finset ℕ) :
    ∑ i ∈ Finset.range S.card, i ≤ ∑ x ∈ S, x := by
  let n := S.card
  let e := S.orderEmbOfFin (rfl : S.card = n)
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
  have hsum_e : ∑ x ∈ S, x = ∑ i : Fin n, e i := by
    have himg : Finset.univ.image e = S := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact S.orderEmbOfFin_mem rfl i
      · rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin]
    conv_lhs => rw [← himg]
    rw [Finset.sum_image (fun x _ y _ hxy => e.injective hxy)]
  rw [hsum_e, ← Fin.sum_univ_eq_sum_range (fun i => i) n]
  exact Finset.sum_le_sum (fun i _ => hle_i i)

private lemma eq_range_of_sum_eq {n : ℕ} (S : Finset ℕ) (hS : S.card = n)
    (heq : ∑ x ∈ S, x = ∑ i ∈ Finset.range n, i) : S = Finset.range n := by
  by_contra hne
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
      have hx' : x ∈ Set.range e := by rw [Finset.range_orderEmbOfFin S hS]; exact hx
      obtain ⟨i, rfl⟩ := hx'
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
    conv_lhs => rw [← himg]
    rw [Finset.sum_image (fun x _ y _ hxy => e.injective hxy)]
  have hlt : ∑ i ∈ Finset.range n, i < ∑ x ∈ S, x := by
    rw [hsum_e, ← Fin.sum_univ_eq_sum_range (fun i => i) n]
    obtain ⟨i₀, hi₀⟩ := hex_lt
    exact Finset.sum_lt_sum (fun i _ => hle_i i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  omega

private lemma exists_step1_of_sum_gt {n : ℕ} (S : Finset ℕ) (hS : S.card = n)
    (hgt : ∑ i ∈ Finset.range n, i < ∑ x ∈ S, x) :
    ∃ a ∈ S, 1 ≤ a ∧ a - 1 ∉ S := by
  by_contra hno
  push Not at hno
  have hdown : ∀ k : ℕ, ∀ x ∈ S, k ≤ x → x - k ∈ S := by
    intro k
    induction k with
    | zero => intro x hx _; simpa using hx
    | succ k ih =>
      intro x hx hkx
      have hxk : x - k ∈ S := ih x hx (by omega)
      have h1 : 1 ≤ x - k := by omega
      have hsub := hno (x - k) hxk h1
      rwa [show x - k - 1 = x - (k + 1) by omega] at hsub
  have hsub : S ⊆ Finset.range n := by
    intro x hx
    rw [Finset.mem_range]
    by_contra hge
    have hr : Finset.range (n + 1) ⊆ S := by
      intro y hy
      rw [Finset.mem_range] at hy
      have := hdown (x - y) x hx (by omega)
      rwa [show x - (x - y) = y by omega] at this
    have hc := Finset.card_le_card hr
    rw [Finset.card_range, hS] at hc
    omega
  have heq : S = Finset.range n :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_range, hS])
  rw [heq] at hgt
  omega

private lemma eq_shift_top_of_sum_eq_succ {m : ℕ} (T : Finset ℕ) (hT : T.card = m)
    (hsum : ∑ y ∈ T, y = (∑ j ∈ Finset.range m, j) + 1) :
    1 ≤ m ∧ T = Finset.range (m - 1) ∪ {m} := by
  have hm : 1 ≤ m := by
    by_contra hm0
    have hm' : m = 0 := by omega
    subst hm'
    have hTe : T = ∅ := Finset.card_eq_zero.mp hT
    subst hTe
    simp at hsum
  let e := T.orderEmbOfFin hT
  have hle_i : ∀ i : Fin m, i.val ≤ e i := by
    intro i
    rcases i with ⟨i, hi⟩
    induction i with
    | zero => dsimp only; omega
    | succ r ih =>
      have hlt_r : e ⟨r, by omega⟩ < e ⟨r + 1, hi⟩ := e.strictMono (by show r < r + 1; omega)
      have hr := ih (by omega)
      dsimp only at hr ⊢
      omega
  have hmono : ∀ i j : Fin m, i.val ≤ j.val → e i - i.val ≤ e j - j.val := by
    intro i j hij
    have hdiff : ∀ d : ℕ, ∀ (a : ℕ) (ha : a + d < m),
        e ⟨a, by omega⟩ + d ≤ e ⟨a + d, ha⟩ := by
      intro d
      induction d with
      | zero => intro a ha; simp
      | succ d ih =>
        intro a ha
        have h1 := ih a (by omega)
        have h2 : e ⟨a + d, by omega⟩ < e ⟨a + d + 1, ha⟩ :=
          e.strictMono (by show a + d < a + d + 1; omega)
        have heq_idx : (⟨a + d + 1, ha⟩ : Fin m) = ⟨a + (d + 1), ha⟩ := Fin.ext (by dsimp; omega)
        rw [heq_idx] at h2
        omega
    have h2 := hdiff (j.val - i.val) i.val (by omega)
    have hj_eq : (⟨i.val + (j.val - i.val), by omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
    have hi_eq : (⟨i.val, by omega⟩ : Fin m) = i := Fin.ext rfl
    rw [hj_eq, hi_eq] at h2
    have := hle_i i
    have := hle_i j
    omega
  have hsum_e : ∑ y ∈ T, y = ∑ i : Fin m, e i := by
    have himg : Finset.univ.image e = T := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact T.orderEmbOfFin_mem hT i
      · rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin, hT]
    conv_lhs => rw [← himg]
    rw [Finset.sum_image (fun x _ y _ hxy => e.injective hxy)]
  have hsum_diff : ∑ i : Fin m, (e i - i.val) = 1 := by
    have hadd : (∑ i : Fin m, (e i - i.val)) + (∑ i : Fin m, i.val) = ∑ i : Fin m, e i := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have := hle_i i
      omega
    rw [Fin.sum_univ_eq_sum_range (fun i => i) m] at hadd
    omega
  let last : Fin m := ⟨m - 1, by omega⟩
  have hinit : ∀ i : Fin m, i.val < m - 1 → e i = i.val := by
    intro i hi
    have hge : e i - i.val ≤ e last - last.val := hmono i last (by dsimp [last]; omega)
    have hne : i ≠ last := by intro h; rw [h] at hi; dsimp [last] at hi; omega
    have h2le : (e i - i.val) + (e last - last.val) ≤ ∑ x : Fin m, (e x - x.val) := by
      have hsub : ({i, last} : Finset (Fin m)) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset (f := fun x : Fin m => e x - x.val) hsub
      rw [Finset.sum_pair hne] at hle
      exact hle
    have := hle_i i
    omega
  have hlast_val : e last = m := by
    have hzero : ∀ i ∈ (Finset.univ : Finset (Fin m)), i ≠ last → e i - i.val = 0 := by
      intro i _ hne
      have hi : i.val < m - 1 := by
        have := i.isLt
        have : i.val ≠ m - 1 := fun h => hne (Fin.ext (by dsimp [last]; exact h))
        omega
      rw [hinit i hi]
      omega
    rw [Finset.sum_eq_single last hzero (by simp)] at hsum_diff
    have := hle_i last
    dsimp [last] at hsum_diff this ⊢
    omega
  refine ⟨hm, ?_⟩
  have himg : Finset.univ.image e = T := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact T.orderEmbOfFin_mem hT i
    · rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ, Fintype.card_fin, hT]
  rw [← himg]
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_range,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i.val < m - 1
    · exact Or.inl (by rw [hinit i hi]; exact hi)
    · have hil : i = last := Fin.ext (by have := i.isLt; dsimp [last]; omega)
      subst hil
      exact Or.inr hlast_val
  · rintro (hx | rfl)
    · exact ⟨⟨x, by omega⟩, hinit ⟨x, by omega⟩ hx⟩
    · exact ⟨last, hlast_val⟩

private lemma pos_setCoeff_mul_p1_pow {n : ℕ} (m : ℕ) :
    ∀ S : Finset ℕ, S.card = n → ∑ x ∈ S, x = (∑ i ∈ Finset.range n, i) + m →
      0 < setCoeff (vand n) (Finset.range n) * setCoeff (vand n * powSum n 1 ^ m) S := by
  induction m with
  | zero =>
    intro S hS hsum
    have heq : S = Finset.range n := eq_range_of_sum_eq S hS (by simpa using hsum)
    subst heq
    rw [pow_zero, mul_one, setCoeff_vand_range_sq]
    omega
  | succ m ih =>
    intro S hS hsum
    rw [pow_succ, ← mul_assoc,
      setCoeff_mul_psum (mul_psum_pow_antisymm (vand_antisymm n) 1 m) 1 (by omega) S hS,
      Finset.mul_sum]
    have hne : (S.filter (fun a => 1 ≤ a ∧ a - 1 ∉ S)).Nonempty := by
      obtain ⟨a, ha, h1, hnot⟩ := exists_step1_of_sum_gt S hS (by omega)
      exact ⟨a, Finset.mem_filter.mpr ⟨ha, h1, hnot⟩⟩
    refine Finset.sum_pos (fun a ha => ?_) hne
    simp only [Finset.mem_filter] at ha
    have hempty : S.filter (fun b => a - 1 < b ∧ b < a) = ∅ := by
      ext b
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      omega
    rw [hempty, Finset.card_empty, pow_zero, one_mul]
    let S' := (S.erase a) ∪ {a - 1}
    have hnot_er : a - 1 ∉ S.erase a := fun h => ha.2.2 (Finset.mem_of_mem_erase h)
    have hS'_card : S'.card = n := by
      have : S' = insert (a - 1) (S.erase a) := by
        ext x; simp [S', or_comm]
      rw [this, Finset.card_insert_of_notMem hnot_er, Finset.card_erase_of_mem ha.1, hS]
      have hnpos : 1 ≤ n := by
        rw [← hS]
        exact Finset.card_pos.mpr ⟨a, ha.1⟩
      omega
    have hS'_sum : ∑ x ∈ S', x = (∑ i ∈ Finset.range n, i) + m := by
      have : S' = insert (a - 1) (S.erase a) := by
        ext x; simp [S', or_comm]
      rw [this, Finset.sum_insert hnot_er]
      have hadd := Finset.add_sum_erase S (fun x => x) ha.1
      omega
    exact ih S' hS'_card hS'_sum

/-! ### Part 4: 2-core, 2-weight, parity inversions, and positivity for p_2^d -/

private def evenPart (S : Finset ℕ) : Finset ℕ := S.filter (fun x => x % 2 = 0)
private def oddPart (S : Finset ℕ) : Finset ℕ := S.filter (fun x => x % 2 = 1)

private def coreSet (a b : ℕ) : Finset ℕ :=
  (Finset.range a).image (fun j => 2 * j) ∪ (Finset.range b).image (fun j => 2 * j + 1)

private def parInv (S : Finset ℕ) : ℕ :=
  ((evenPart S ×ˢ oddPart S).filter (fun p => p.2 < p.1)).card

private lemma evenPart_union_oddPart (S : Finset ℕ) :
    evenPart S ∪ oddPart S = S := by
  ext x
  simp only [evenPart, oddPart, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    by_cases hm : x % 2 = 0
    · exact Or.inl ⟨h, hm⟩
    · exact Or.inr ⟨h, by omega⟩

private lemma disjoint_even_odd (S : Finset ℕ) :
    Disjoint (evenPart S) (oddPart S) := by
  rw [Finset.disjoint_left]
  intro x h1 h2
  simp only [evenPart, oddPart, Finset.mem_filter] at h1 h2
  omega

private lemma card_even_add_odd (S : Finset ℕ) :
    (evenPart S).card + (oddPart S).card = S.card := by
  rw [← Finset.card_union_of_disjoint (disjoint_even_odd S), evenPart_union_oddPart]

private lemma sum_even_add_odd (S : Finset ℕ) :
    (∑ x ∈ evenPart S, x) + (∑ x ∈ oddPart S, x) = ∑ x ∈ S, x := by
  rw [← Finset.sum_union (disjoint_even_odd S), evenPart_union_oddPart]

private lemma evenPart_coreSet (a b : ℕ) :
    evenPart (coreSet a b) = (Finset.range a).image (fun j => 2 * j) := by
  ext x
  simp only [evenPart, coreSet, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro ⟨(⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩), hmod⟩
    · exact ⟨j, hj, rfl⟩
    · omega
  · rintro ⟨j, hj, rfl⟩
    exact ⟨Or.inl ⟨j, hj, rfl⟩, by omega⟩

private lemma oddPart_coreSet (a b : ℕ) :
    oddPart (coreSet a b) = (Finset.range b).image (fun j => 2 * j + 1) := by
  ext x
  simp only [oddPart, coreSet, Finset.mem_filter, Finset.mem_union, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro ⟨(⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩), hmod⟩
    · omega
    · exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨Or.inr ⟨j, hj, rfl⟩, by omega⟩

private lemma card_evenPart_coreSet (a b : ℕ) : (evenPart (coreSet a b)).card = a := by
  rw [evenPart_coreSet, Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]

private lemma card_oddPart_coreSet (a b : ℕ) : (oddPart (coreSet a b)).card = b := by
  rw [oddPart_coreSet, Finset.card_image_of_injective _ (fun _ _ h => by omega), Finset.card_range]

private lemma card_coreSet (a b : ℕ) : (coreSet a b).card = a + b := by
  rw [← card_even_add_odd, card_evenPart_coreSet, card_oddPart_coreSet]

private lemma two_mul_sum_range (m : ℕ) :
    2 * (∑ j ∈ Finset.range m, j) = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    rcases m with _ | m
    · simp
    · simp only [Nat.add_sub_cancel]
      ring

private lemma sum_coreSet_eq (a b : ℕ) :
    let c := if a ≤ b then b - a else a - b - 1
    ∑ x ∈ coreSet a b, x = (∑ i ∈ Finset.range (a + b), i) + c * (c + 1) / 2 := by
  intro c
  have hsum_e : ∑ x ∈ evenPart (coreSet a b), x = 2 * (∑ j ∈ Finset.range a, j) := by
    rw [evenPart_coreSet, Finset.sum_image (fun _ _ _ _ h => by omega), ← Finset.mul_sum]
  have hsum_o : ∑ x ∈ oddPart (coreSet a b), x = 2 * (∑ j ∈ Finset.range b, j) + b := by
    rw [oddPart_coreSet, Finset.sum_image (fun _ _ _ _ h => by omega), Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have htot : ∑ x ∈ coreSet a b, x = 2 * (∑ j ∈ Finset.range a, j) + 2 * (∑ j ∈ Finset.range b, j) + b := by
    rw [← sum_even_add_odd, hsum_e, hsum_o]
    omega
  have hc_even : 2 * (c * (c + 1) / 2) = c * (c + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self c).two_dvd
  have h2a := two_mul_sum_range a
  have h2b := two_mul_sum_range b
  have h2n := two_mul_sum_range (a + b)
  have hnat_sq : ∀ m : ℕ, m * (m - 1) + m = m * m := by
    intro m; rcases m with _ | m <;> simp <;> ring
  have h2mul : 2 * (∑ x ∈ coreSet a b, x) =
      2 * ((∑ i ∈ Finset.range (a + b), i) + c * (c + 1) / 2) := by
    rw [htot, mul_add 2 (∑ i ∈ Finset.range (a + b), i), h2n, hc_even]
    have ha_sq := hnat_sq a
    have hb_sq := hnat_sq b
    have hn_sq := hnat_sq (a + b)
    have h2 : 2 * (2 * ∑ j ∈ Finset.range a, j + 2 * ∑ j ∈ Finset.range b, j + b) =
        2 * (a * (a - 1)) + 2 * (b * b) := by omega
    rw [h2]
    by_cases hab : a ≤ b
    · have hc : c = b - a := if_pos hab
      rw [hc]
      zify [hab] at ha_sq hn_sq ⊢
      linear_combination 2 * ha_sq - hn_sq
    · have hc : c = a - b - 1 := if_neg hab
      rw [hc]
      have hba1 : 1 ≤ a - b := by omega
      have hc1 : a - b - 1 + 1 = a - b := by omega
      rw [hc1]
      have hba' : b ≤ a := by omega
      zify [hba1, hba'] at ha_sq hn_sq ⊢
      linear_combination 2 * ha_sq - hn_sq
  omega

private lemma even_odd_decomp (S : Finset ℕ) :
    let a := (evenPart S).card
    let b := (oddPart S).card
    let E' := (evenPart S).image (· / 2)
    let O' := (oddPart S).image (· / 2)
    E'.card = a ∧ O'.card = b ∧
    ∑ j ∈ Finset.range a, j ≤ ∑ y ∈ E', y ∧
    ∑ j ∈ Finset.range b, j ≤ ∑ y ∈ O', y ∧
    ∑ x ∈ S, x = (∑ x ∈ coreSet a b, x) +
      2 * ((∑ y ∈ E', y - ∑ j ∈ Finset.range a, j) + (∑ y ∈ O', y - ∑ j ∈ Finset.range b, j)) := by
  intro a b E' O'
  have hE_inj : Set.InjOn (· / 2) (evenPart S : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, evenPart, Finset.mem_filter] at hx hy
    dsimp only at hxy
    omega
  have hO_inj : Set.InjOn (· / 2) (oddPart S : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, oddPart, Finset.mem_filter] at hx hy
    dsimp only at hxy
    omega
  have hE_card : E'.card = a := Finset.card_image_of_injOn hE_inj
  have hO_card : O'.card = b := Finset.card_image_of_injOn hO_inj
  have hE_ge : ∑ j ∈ Finset.range a, j ≤ ∑ y ∈ E', y := by
    simpa [hE_card] using sum_ge_sum_range E'
  have hO_ge : ∑ j ∈ Finset.range b, j ≤ ∑ y ∈ O', y := by
    simpa [hO_card] using sum_ge_sum_range O'
  have hsum_E : ∑ x ∈ evenPart S, x = 2 * ∑ y ∈ E', y := by
    rw [Finset.sum_image (fun x hx y hy hxy => hE_inj hx hy hxy), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [evenPart, Finset.mem_filter] at hx
    omega
  have hsum_O : ∑ x ∈ oddPart S, x = 2 * ∑ y ∈ O', y + b := by
    rw [Finset.sum_image (fun x hx y hy hxy => hO_inj hx hy hxy), Finset.mul_sum]
    have hb_sum : b = ∑ _x ∈ oddPart S, 1 := by simp [b]
    conv_rhs => rw [hb_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    simp only [oddPart, Finset.mem_filter] at hx
    omega
  have hsum_core_E : ∑ x ∈ evenPart (coreSet a b), x = 2 * ∑ j ∈ Finset.range a, j := by
    rw [evenPart_coreSet, Finset.sum_image (fun _ _ _ _ h => by omega), ← Finset.mul_sum]
  have hsum_core_O : ∑ x ∈ oddPart (coreSet a b), x = 2 * ∑ j ∈ Finset.range b, j + b := by
    rw [oddPart_coreSet, Finset.sum_image (fun _ _ _ _ h => by omega), Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  refine ⟨hE_card, hO_card, hE_ge, hO_ge, ?_⟩
  rw [← sum_even_add_odd S, ← sum_even_add_odd (coreSet a b), hsum_E, hsum_O,
    hsum_core_E, hsum_core_O]
  omega

private lemma eq_coreSet_of_sum_eq (S : Finset ℕ)
    (hsum : ∑ x ∈ S, x = ∑ x ∈ coreSet (evenPart S).card (oddPart S).card, x) :
    S = coreSet (evenPart S).card (oddPart S).card := by
  let a := (evenPart S).card
  let b := (oddPart S).card
  let E' := (evenPart S).image (· / 2)
  let O' := (oddPart S).image (· / 2)
  obtain ⟨hEc, hOc, hEge, hOge, htot⟩ := even_odd_decomp S
  have hEeq : ∑ y ∈ E', y = ∑ j ∈ Finset.range a, j := by
    dsimp only [a, b, E', O'] at *; omega
  have hOeq : ∑ y ∈ O', y = ∑ j ∈ Finset.range b, j := by
    dsimp only [a, b, E', O'] at *; omega
  have hE' : E' = Finset.range a := eq_range_of_sum_eq E' hEc hEeq
  have hO' : O' = Finset.range b := eq_range_of_sum_eq O' hOc hOeq
  conv_lhs => rw [← evenPart_union_oddPart S]
  unfold coreSet
  congr 1
  · ext x
    simp only [evenPart, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hx
      have hmem : x / 2 ∈ E' := Finset.mem_image_of_mem (· / 2) (Finset.mem_filter.mpr hx)
      rw [hE', Finset.mem_range] at hmem
      exact ⟨x / 2, hmem, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      have hmem : j ∈ E' := hE'.symm ▸ Finset.mem_range.mpr hj
      obtain ⟨y, hy, hyj⟩ := Finset.mem_image.mp hmem
      simp only [evenPart, Finset.mem_filter] at hy
      have : y = 2 * j := by omega
      subst this
      exact hy
  · ext x
    simp only [oddPart, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hx
      have hmem : x / 2 ∈ O' := Finset.mem_image_of_mem (· / 2) (Finset.mem_filter.mpr hx)
      rw [hO', Finset.mem_range] at hmem
      exact ⟨x / 2, hmem, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      have hmem : j ∈ O' := hO'.symm ▸ Finset.mem_range.mpr hj
      obtain ⟨y, hy, hyj⟩ := Finset.mem_image.mp hmem
      simp only [oddPart, Finset.mem_filter] at hy
      have : y = 2 * j + 1 := by omega
      subst this
      exact hy

private lemma exists_step2_of_sum_gt (S : Finset ℕ)
    (hgt : ∑ x ∈ coreSet (evenPart S).card (oddPart S).card, x < ∑ x ∈ S, x) :
    ∃ a ∈ S, 2 ≤ a ∧ a - 2 ∉ S := by
  let a := (evenPart S).card
  let b := (oddPart S).card
  let E' := (evenPart S).image (· / 2)
  let O' := (oddPart S).image (· / 2)
  obtain ⟨hEc, hOc, hEge, hOge, htot⟩ := even_odd_decomp S
  have hor : ∑ j ∈ Finset.range a, j < ∑ y ∈ E', y ∨ ∑ j ∈ Finset.range b, j < ∑ y ∈ O', y := by
    dsimp only [a, b, E', O'] at *; omega
  rcases hor with hEgt | hOgt
  · obtain ⟨u, hu, h1, hnot⟩ := exists_step1_of_sum_gt E' hEc hEgt
    obtain ⟨x, hx, hxu⟩ := Finset.mem_image.mp hu
    simp only [evenPart, Finset.mem_filter] at hx
    refine ⟨x, hx.1, by omega, ?_⟩
    intro hmem
    apply hnot
    have hmemE : x - 2 ∈ evenPart S := Finset.mem_filter.mpr ⟨hmem, by omega⟩
    have := Finset.mem_image_of_mem (· / 2) hmemE
    rwa [show (x - 2) / 2 = u - 1 by omega] at this
  · obtain ⟨u, hu, h1, hnot⟩ := exists_step1_of_sum_gt O' hOc hOgt
    obtain ⟨x, hx, hxu⟩ := Finset.mem_image.mp hu
    simp only [oddPart, Finset.mem_filter] at hx
    refine ⟨x, hx.1, by omega, ?_⟩
    intro hmem
    apply hnot
    have hmemO : x - 2 ∈ oddPart S := Finset.mem_filter.mpr ⟨hmem, by omega⟩
    have := Finset.mem_image_of_mem (· / 2) hmemO
    rwa [show (x - 2) / 2 = u - 1 by omega] at this

private lemma parInv_eq_sum_even (S : Finset ℕ) :
    parInv S = ∑ e ∈ evenPart S, ((oddPart S).filter (fun o => o < e)).card := by
  unfold parInv
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.card_filter]

private lemma parInv_eq_sum_odd (S : Finset ℕ) :
    parInv S = ∑ o ∈ oddPart S, ((evenPart S).filter (fun e => o < e)).card := by
  unfold parInv
  rw [Finset.card_filter, Finset.sum_product_right]
  apply Finset.sum_congr rfl
  intro o _
  rw [Finset.card_filter]

private lemma parInv_step2 (S : Finset ℕ) (a : ℕ) (ha : a ∈ S) (h2 : 2 ≤ a) (hnot : a - 2 ∉ S) :
    (-1 : ℤ) ^ (S.filter (fun b => a - 2 < b ∧ b < a)).card =
      (-1 : ℤ) ^ parInv S * (-1 : ℤ) ^ parInv ((S.erase a) ∪ {a - 2}) := by
  let S' := (S.erase a) ∪ {a - 2}
  have hmid : (S.filter (fun b => a - 2 < b ∧ b < a)).card = if a - 1 ∈ S then 1 else 0 := by
    by_cases h1 : a - 1 ∈ S
    · rw [if_pos h1]
      have hset : S.filter (fun b => a - 2 < b ∧ b < a) = {a - 1} := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · intro h; omega
        · rintro rfl; exact ⟨h1, by omega, by omega⟩
      rw [hset, Finset.card_singleton]
    · rw [if_neg h1]
      have hset : S.filter (fun b => a - 2 < b ∧ b < a) = ∅ := by
        ext b
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        intro h
        have : b = a - 1 := by omega
        subst this
        exact h1 h.1
      rw [hset, Finset.card_empty]
  have hdiff : (a - 1 ∈ S → parInv S = parInv S' + 1 ∨ parInv S' = parInv S + 1) ∧
      (a - 1 ∉ S → parInv S = parInv S') := by
    by_cases ha_ev : a % 2 = 0
    · have hodd_eq : oddPart S' = oddPart S := by
        ext x
        simp only [oddPart, S', Finset.mem_filter, Finset.mem_union, Finset.mem_erase,
          Finset.mem_singleton]
        constructor
        · rintro ⟨(⟨_, hx⟩ | rfl), hmod⟩
          · exact ⟨hx, hmod⟩
          · omega
        · rintro ⟨hx, hmod⟩
          exact ⟨Or.inl ⟨by omega, hx⟩, hmod⟩
      have heven_eq : evenPart S' = insert (a - 2) ((evenPart S).erase a) := by
        ext x
        simp only [evenPart, S', Finset.mem_filter, Finset.mem_insert, Finset.mem_union,
          Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨(⟨hne, hx⟩ | rfl), hmod⟩
          · exact Or.inr ⟨hne, hx, hmod⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨hne, hx, hmod⟩)
          · exact ⟨Or.inr rfl, by omega⟩
          · exact ⟨Or.inl ⟨hne, hx⟩, hmod⟩
      have haE : a ∈ evenPart S := Finset.mem_filter.mpr ⟨ha, ha_ev⟩
      have hnotE : a - 2 ∉ (evenPart S).erase a := fun h =>
        hnot (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
      have hinvS : parInv S = ((oddPart S).filter (fun o => o < a)).card +
          ∑ e ∈ (evenPart S).erase a, ((oddPart S).filter (fun o => o < e)).card := by
        rw [parInv_eq_sum_even, ← Finset.add_sum_erase _ _ haE]
      have hinvS' : parInv S' = ((oddPart S).filter (fun o => o < a - 2)).card +
          ∑ e ∈ (evenPart S).erase a, ((oddPart S).filter (fun o => o < e)).card := by
        rw [parInv_eq_sum_even, hodd_eq, heven_eq, Finset.sum_insert hnotE]
      constructor
      · intro h1
        left
        have hset : (oddPart S).filter (fun o => o < a) =
            insert (a - 1) ((oddPart S).filter (fun o => o < a - 2)) := by
          ext o
          simp only [oddPart, Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨⟨hoS, hoM⟩, holt⟩
            by_cases hoeq : o = a - 1
            · exact Or.inl hoeq
            · exact Or.inr ⟨⟨hoS, hoM⟩, by omega⟩
          · rintro (rfl | ⟨⟨hoS, hoM⟩, holt⟩)
            · exact ⟨⟨h1, by omega⟩, by omega⟩
            · exact ⟨⟨hoS, hoM⟩, by omega⟩
        have hnot1 : a - 1 ∉ (oddPart S).filter (fun o => o < a - 2) := by
          simp only [Finset.mem_filter]; omega
        rw [hinvS, hinvS', hset, Finset.card_insert_of_notMem hnot1]
        omega
      · intro h1
        have hset : (oddPart S).filter (fun o => o < a) =
            (oddPart S).filter (fun o => o < a - 2) := by
          ext o
          simp only [oddPart, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hoS, hoM⟩, holt⟩
            have : o ≠ a - 1 := fun h => h1 (h ▸ hoS)
            exact ⟨⟨hoS, hoM⟩, by omega⟩
          · rintro ⟨⟨hoS, hoM⟩, holt⟩
            exact ⟨⟨hoS, hoM⟩, by omega⟩
        rw [hinvS, hinvS', hset]
    · have ha_od : a % 2 = 1 := by omega
      have heven_eq : evenPart S' = evenPart S := by
        ext x
        simp only [evenPart, S', Finset.mem_filter, Finset.mem_union, Finset.mem_erase,
          Finset.mem_singleton]
        constructor
        · rintro ⟨(⟨_, hx⟩ | rfl), hmod⟩
          · exact ⟨hx, hmod⟩
          · omega
        · rintro ⟨hx, hmod⟩
          exact ⟨Or.inl ⟨by omega, hx⟩, hmod⟩
      have hodd_eq : oddPart S' = insert (a - 2) ((oddPart S).erase a) := by
        ext x
        simp only [oddPart, S', Finset.mem_filter, Finset.mem_insert, Finset.mem_union,
          Finset.mem_erase, Finset.mem_singleton]
        constructor
        · rintro ⟨(⟨hne, hx⟩ | rfl), hmod⟩
          · exact Or.inr ⟨hne, hx, hmod⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨hne, hx, hmod⟩)
          · exact ⟨Or.inr rfl, by omega⟩
          · exact ⟨Or.inl ⟨hne, hx⟩, hmod⟩
      have haO : a ∈ oddPart S := Finset.mem_filter.mpr ⟨ha, ha_od⟩
      have hnotO : a - 2 ∉ (oddPart S).erase a := fun h =>
        hnot (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
      have hinvS : parInv S = ((evenPart S).filter (fun e => a < e)).card +
          ∑ o ∈ (oddPart S).erase a, ((evenPart S).filter (fun e => o < e)).card := by
        rw [parInv_eq_sum_odd, ← Finset.add_sum_erase _ _ haO]
      have hinvS' : parInv S' = ((evenPart S).filter (fun e => a - 2 < e)).card +
          ∑ o ∈ (oddPart S).erase a, ((evenPart S).filter (fun e => o < e)).card := by
        rw [parInv_eq_sum_odd, heven_eq, hodd_eq, Finset.sum_insert hnotO]
      constructor
      · intro h1
        right
        have hset : (evenPart S).filter (fun e => a - 2 < e) =
            insert (a - 1) ((evenPart S).filter (fun e => a < e)) := by
          ext e
          simp only [evenPart, Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨⟨heS, heM⟩, helt⟩
            by_cases heeq : e = a - 1
            · exact Or.inl heeq
            · exact Or.inr ⟨⟨heS, heM⟩, by omega⟩
          · rintro (rfl | ⟨⟨heS, heM⟩, helt⟩)
            · exact ⟨⟨h1, by omega⟩, by omega⟩
            · exact ⟨⟨heS, heM⟩, by omega⟩
        have hnot1 : a - 1 ∉ (evenPart S).filter (fun e => a < e) := by
          simp only [Finset.mem_filter]; omega
        rw [hinvS, hinvS', hset, Finset.card_insert_of_notMem hnot1]
        omega
      · intro h1
        have hset : (evenPart S).filter (fun e => a - 2 < e) =
            (evenPart S).filter (fun e => a < e) := by
          ext e
          simp only [evenPart, Finset.mem_filter]
          constructor
          · rintro ⟨⟨heS, heM⟩, helt⟩
            have : e ≠ a - 1 := fun h => h1 (h ▸ heS)
            exact ⟨⟨heS, heM⟩, by omega⟩
          · rintro ⟨⟨heS, heM⟩, helt⟩
            exact ⟨⟨heS, heM⟩, by omega⟩
        rw [hinvS, hinvS', hset]
  change (-1 : ℤ) ^ (S.filter (fun b => a - 2 < b ∧ b < a)).card =
    (-1 : ℤ) ^ parInv S * (-1 : ℤ) ^ parInv S'
  rw [hmid]
  by_cases h1 : a - 1 ∈ S
  · rw [if_pos h1, pow_one]
    rcases hdiff.1 h1 with h | h
    · have hsq : (-1 : ℤ) ^ parInv S' * (-1 : ℤ) ^ parInv S' = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      rw [h, pow_succ]
      linear_combination hsq
    · have hsq : (-1 : ℤ) ^ parInv S * (-1 : ℤ) ^ parInv S = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      rw [h, pow_succ]
      linear_combination hsq
  · rw [if_neg h1, pow_zero, hdiff.2 h1, ← pow_add, ← two_mul, pow_mul]
    norm_num

private lemma pos_setCoeff_mul_p1_p2 {n m a b : ℕ} (hab : a + b = n)
    (hm : ∑ x ∈ coreSet a b, x = (∑ i ∈ Finset.range n, i) + m) (d : ℕ) :
    ∀ S : Finset ℕ, (evenPart S).card = a → (oddPart S).card = b →
      ∑ x ∈ S, x = (∑ x ∈ coreSet a b, x) + 2 * d →
      0 < setCoeff (vand n) (Finset.range n) *
          (-1 : ℤ) ^ (parInv S + parInv (coreSet a b)) *
          setCoeff (vand n * powSum n 1 ^ m * powSum n 2 ^ d) S := by
  induction d with
  | zero =>
    intro S hEa hOb hsum
    have hcore : S = coreSet a b := by
      have := eq_coreSet_of_sum_eq S (by rw [hEa, hOb]; simpa using hsum)
      simpa [hEa, hOb] using this
    subst hcore
    rw [pow_zero, mul_one, ← two_mul, pow_mul]
    have hsq : ((-1 : ℤ) ^ 2) ^ parInv (coreSet a b) = 1 := by norm_num
    rw [hsq, mul_one]
    exact pos_setCoeff_mul_p1_pow m (coreSet a b) (by rw [card_coreSet, hab]) hm
  | succ d ih =>
    intro S hEa hOb hsum
    have hS_card : S.card = n := by rw [← card_even_add_odd, hEa, hOb, hab]
    have hanti : IsAntisymm (vand n * powSum n 1 ^ m * powSum n 2 ^ d) :=
      mul_psum_pow_antisymm (mul_psum_pow_antisymm (vand_antisymm n) 1 m) 2 d
    rw [pow_succ, ← mul_assoc, setCoeff_mul_psum hanti 2 (by omega) S hS_card, Finset.mul_sum]
    have hne : (S.filter (fun x => 2 ≤ x ∧ x - 2 ∉ S)).Nonempty := by
      have hgt : ∑ x ∈ coreSet (evenPart S).card (oddPart S).card, x < ∑ x ∈ S, x := by
        rw [hEa, hOb]; omega
      obtain ⟨x, hx, h2, hnot⟩ := exists_step2_of_sum_gt S hgt
      exact ⟨x, Finset.mem_filter.mpr ⟨hx, h2, hnot⟩⟩
    refine Finset.sum_pos (fun x hx => ?_) hne
    simp only [Finset.mem_filter] at hx
    let S' := (S.erase x) ∪ {x - 2}
    have hnot_er : x - 2 ∉ S.erase x := fun h => hx.2.2 (Finset.mem_of_mem_erase h)
    have hS'_ins : S' = insert (x - 2) (S.erase x) := by ext y; simp [S', or_comm]
    have hEa' : (evenPart S').card = a := by
      by_cases hx_ev : x % 2 = 0
      · have heq : evenPart S' = insert (x - 2) ((evenPart S).erase x) := by
          ext y
          simp only [evenPart, S', Finset.mem_filter, Finset.mem_insert, Finset.mem_union,
            Finset.mem_erase, Finset.mem_singleton]
          constructor
          · rintro ⟨(⟨hne, hy⟩ | rfl), hm⟩
            · exact Or.inr ⟨hne, hy, hm⟩
            · exact Or.inl rfl
          · rintro (rfl | ⟨hne, hy, hm⟩)
            · exact ⟨Or.inr rfl, by omega⟩
            · exact ⟨Or.inl ⟨hne, hy⟩, hm⟩
        have hxE : x ∈ evenPart S := Finset.mem_filter.mpr ⟨hx.1, hx_ev⟩
        have hnotE : x - 2 ∉ (evenPart S).erase x := fun h =>
          hx.2.2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase h)).1
        rw [heq, Finset.card_insert_of_notMem hnotE, Finset.card_erase_of_mem hxE, hEa]
        have : 1 ≤ a := by rw [← hEa]; exact Finset.card_pos.mpr ⟨x, hxE⟩
        omega
      · have heq : evenPart S' = evenPart S := by
          ext y
          simp only [evenPart, S', Finset.mem_filter, Finset.mem_union, Finset.mem_erase,
            Finset.mem_singleton]
          constructor
          · rintro ⟨(⟨_, hy⟩ | rfl), hm⟩
            · exact ⟨hy, hm⟩
            · omega
          · rintro ⟨hy, hm⟩
            exact ⟨Or.inl ⟨by omega, hy⟩, hm⟩
        rw [heq, hEa]
    have hOb' : (oddPart S').card = b := by
      have hcard' : S'.card = n := by
        rw [hS'_ins, Finset.card_insert_of_notMem hnot_er, Finset.card_erase_of_mem hx.1, hS_card]
        have : 1 ≤ n := by rw [← hS_card]; exact Finset.card_pos.mpr ⟨x, hx.1⟩
        omega
      have := card_even_add_odd S'
      omega
    have hsum' : ∑ y ∈ S', y = (∑ y ∈ coreSet a b, y) + 2 * d := by
      rw [hS'_ins, Finset.sum_insert hnot_er]
      have hadd := Finset.add_sum_erase S (fun y => y) hx.1
      omega
    have hsign := parInv_step2 S x hx.1 hx.2.1 hx.2.2
    have hrew : setCoeff (vand n) (Finset.range n) * (-1 : ℤ) ^ (parInv S + parInv (coreSet a b)) *
        ((-1 : ℤ) ^ (S.filter (fun b => x - 2 < b ∧ b < x)).card *
          setCoeff (vand n * powSum n 1 ^ m * powSum n 2 ^ d) S') =
        setCoeff (vand n) (Finset.range n) * (-1 : ℤ) ^ (parInv S' + parInv (coreSet a b)) *
          setCoeff (vand n * powSum n 1 ^ m * powSum n 2 ^ d) S' := by
      rw [hsign, pow_add, pow_add]
      have hsq : (-1 : ℤ) ^ parInv S * (-1 : ℤ) ^ parInv S = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      calc setCoeff (vand n) (Finset.range n) *
            ((-1 : ℤ) ^ parInv S * (-1 : ℤ) ^ parInv (coreSet a b)) *
            ((-1 : ℤ) ^ parInv S * (-1 : ℤ) ^ parInv S' *
              setCoeff (vand n * powSum n 1 ^ m * powSum n 2 ^ d) S')
          = setCoeff (vand n) (Finset.range n) *
              ((-1 : ℤ) ^ parInv S * (-1 : ℤ) ^ parInv S) *
              ((-1 : ℤ) ^ parInv S' * (-1 : ℤ) ^ parInv (coreSet a b)) *
              setCoeff (vand n * powSum n 1 ^ m * powSum n 2 ^ d) S' := by ring
        _ = setCoeff (vand n) (Finset.range n) * 1 *
              ((-1 : ℤ) ^ parInv S' * (-1 : ℤ) ^ parInv (coreSet a b)) *
              setCoeff (vand n * powSum n 1 ^ m * powSum n 2 ^ d) S' := by rw [hsq]
        _ = _ := by ring
    change 0 < setCoeff (vand n) (Finset.range n) * (-1 : ℤ) ^ (parInv S + parInv (coreSet a b)) *
        ((-1 : ℤ) ^ (S.filter (fun b => x - 2 < b ∧ b < x)).card *
          setCoeff (vand n * powSum n 1 ^ m * powSum n 2 ^ d) S')
    rw [hrew]
    exact ih S' hEa' hOb' hsum'

/-! ### Part 5: Identifying the unique two d = 1 shapes -/

private lemma revCompl_coreSet (a b : ℕ) :
    revCompl (a + b) (coreSet a b) = coreSet a b := by
  ext y
  rw [mem_revCompl_iff]
  simp only [coreSet, Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hlt, hnot⟩
    by_cases hyv : y % 2 = 0
    · left
      refine ⟨y / 2, ?_, by omega⟩
      by_contra hge
      apply hnot
      right
      refine ⟨a + b - 1 - y / 2, by omega, by omega⟩
    · right
      refine ⟨y / 2, ?_, by omega⟩
      by_contra hge
      apply hnot
      left
      refine ⟨a + b - 1 - y / 2, by omega, by omega⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · refine ⟨by omega, ?_⟩
      rintro (⟨u, hu, heq⟩ | ⟨u, hu, heq⟩) <;> omega
    · refine ⟨by omega, ?_⟩
      rintro (⟨u, hu, heq⟩ | ⟨u, hu, heq⟩) <;> omega

private lemma beta_extendedStaircase_eq {k a b : ℕ} (hk : 6 ≤ k)
    (hab : a + b = k * (k + 1) / 2 + 2)
    (hc : (if a ≤ b then b - a else a - b - 1) = k) :
    let n := k * (k + 1) / 2 + 2
    Finset.univ.image (fun i : Fin n => extendedStaircase k i.val + (n - 1 - i.val)) =
      if a ≤ b then
        (coreSet a b).erase (2 * b - 1) ∪ {2 * b + 1}
      else
        (coreSet a b).erase (2 * a - 2) ∪ {2 * a} := by
  intro n
  have h2tri : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  have hkn : k + 2 ≤ n := by dsimp [n]; nlinarith only [hk, h2tri]
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  by_cases hle : a ≤ b
  · rw [if_pos hle]
    have hba : b - a = k := by simpa [hle] using hc
    have h2a : 2 * a = n - k := by dsimp [n]; omega
    have h2b : 2 * b = n + k := by dsimp [n]; omega
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, coreSet, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      have hi := i.isLt
      unfold extendedStaircase
      split_ifs with h0
      · right; omega
      · by_cases hik : i.val < k
        · left
          refine ⟨by omega, Or.inr ⟨(n + k - 1 - 2 * i.val) / 2, by omega, by omega⟩⟩
        · left
          refine ⟨by omega, ?_⟩
          have hsub0 : k - i.val = 0 := by omega
          rw [hsub0]
          by_cases hy : (0 + (n - 1 - i.val)) % 2 = 0
          · exact Or.inl ⟨(n - 1 - i.val) / 2, by omega, by omega⟩
          · exact Or.inr ⟨(n - 1 - i.val) / 2, by omega, by omega⟩
    · rintro (⟨hne, (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)⟩ | rfl)
      · refine ⟨⟨n - 1 - 2 * j, by omega⟩, ?_⟩
        unfold extendedStaircase
        dsimp only
        split_ifs <;> omega
      · by_cases hja : j < a
        · refine ⟨⟨n - 1 - (2 * j + 1), by omega⟩, ?_⟩
          unfold extendedStaircase
          dsimp only
          split_ifs <;> omega
        · refine ⟨⟨b - 1 - j, by omega⟩, ?_⟩
          unfold extendedStaircase
          dsimp only
          split_ifs <;> omega
      · refine ⟨⟨0, by omega⟩, ?_⟩
        unfold extendedStaircase
        dsimp only
        split_ifs <;> omega
  · rw [if_neg hle]
    have hab' : a - b - 1 = k := by simpa [hle] using hc
    have h2b : 2 * b = n - k - 1 := by dsimp [n]; omega
    have h2a : 2 * a = n + k + 1 := by dsimp [n]; omega
    simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, coreSet, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      have hi := i.isLt
      unfold extendedStaircase
      split_ifs with h0
      · right; omega
      · by_cases hik : i.val < k
        · left
          refine ⟨by omega, Or.inl ⟨(n + k - 1 - 2 * i.val) / 2, by omega, by omega⟩⟩
        · left
          refine ⟨by omega, ?_⟩
          have hsub0 : k - i.val = 0 := by omega
          rw [hsub0]
          by_cases hy : (0 + (n - 1 - i.val)) % 2 = 0
          · exact Or.inl ⟨(n - 1 - i.val) / 2, by omega, by omega⟩
          · exact Or.inr ⟨(n - 1 - i.val) / 2, by omega, by omega⟩
    · rintro (⟨hne, (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)⟩ | rfl)
      · by_cases hjb : j ≤ b
        · refine ⟨⟨n - 1 - 2 * j, by omega⟩, ?_⟩
          unfold extendedStaircase
          dsimp only
          split_ifs <;> omega
        · refine ⟨⟨a - 1 - j, by omega⟩, ?_⟩
          unfold extendedStaircase
          dsimp only
          split_ifs <;> omega
      · refine ⟨⟨n - 1 - (2 * j + 1), by omega⟩, ?_⟩
        unfold extendedStaircase
        dsimp only
        split_ifs <;> omega
      · refine ⟨⟨0, by omega⟩, ?_⟩
        unfold extendedStaircase
        dsimp only
        split_ifs <;> omega

private lemma beta_conjExtendedStaircase_eq {k : ℕ} (hk : 6 ≤ k) :
    let n := k * (k + 1) / 2 + 2
    let conjRow (i : ℕ) := ((Finset.range k).filter (fun j => i < extendedStaircase k j)).card
    Finset.univ.image (fun i : Fin n => conjRow i.val + (n - 1 - i.val)) =
      revCompl n (Finset.univ.image (fun i : Fin n => extendedStaircase k i.val + (n - 1 - i.val))) := by
  intro n conjRow
  have h2tri : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  have hkn : k + 2 ≤ n := by dsimp [n]; nlinarith only [hk, h2tri]
  have hanti_es : ∀ a b : ℕ, a ≤ b → extendedStaircase k b ≤ extendedStaircase k a := by
    intro a b hab
    unfold extendedStaircase
    split_ifs <;> omega
  have hanti_conj : Antitone conjRow := by
    intro a b hab
    refine Finset.card_le_card (fun j hj => ?_)
    simp only [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, lt_of_le_of_lt hab hj.2⟩
  have hstr_es : StrictAnti (fun i : Fin n => extendedStaircase k i.val + (n - 1 - i.val)) := by
    intro a b hab
    have h1 := hanti_es a.val b.val (le_of_lt hab)
    have ha := a.isLt
    have hb := b.isLt
    have hlt : a.val < b.val := hab
    dsimp only; omega
  have hstr_cj : StrictAnti (fun i : Fin n => conjRow i.val + (n - 1 - i.val)) := by
    intro a b hab
    have h1 := hanti_conj (le_of_lt hab)
    have ha := a.isLt
    have hb := b.isLt
    have hlt : a.val < b.val := hab
    dsimp only; omega
  let Bc := Finset.univ.image (fun i : Fin n => extendedStaircase k i.val + (n - 1 - i.val))
  let Bs := Finset.univ.image (fun i : Fin n => conjRow i.val + (n - 1 - i.val))
  have hBc_card : Bc.card = n := by
    rw [Finset.card_image_of_injective _ hstr_es.injective, Finset.card_univ, Fintype.card_fin]
  have hBs_card : Bs.card = n := by
    rw [Finset.card_image_of_injective _ hstr_cj.injective, Finset.card_univ, Fintype.card_fin]
  have hBc_sub : Bc ⊆ Finset.range (2 * n) := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Finset.mem_range]
    unfold extendedStaircase
    split_ifs <;> omega
  apply Finset.eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    rw [mem_revCompl_iff]
    have hci_le : conjRow i.val ≤ k :=
      (Finset.card_filter_le _ _).trans (by simp)
    refine ⟨by omega, ?_⟩
    intro hmem
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
    have hsum : conjRow i.val + extendedStaircase k j.val = i.val + j.val + 1 := by omega
    by_cases hlt : i.val < extendedStaircase k j.val
    · have hjk : j.val < k := by
        by_contra hge
        have : extendedStaircase k j.val = 0 := by unfold extendedStaircase; split_ifs <;> omega
        omega
      have hsub : Finset.range (j.val + 1) ⊆
          (Finset.range k).filter (fun l => i.val < extendedStaircase k l) := by
        intro l hl
        rw [Finset.mem_range] at hl
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, lt_of_lt_of_le hlt (hanti_es l j.val (by omega))⟩
      have hcard : j.val + 1 ≤ conjRow i.val := by simpa [conjRow] using Finset.card_le_card hsub
      omega
    · have hsub : (Finset.range k).filter (fun l => i.val < extendedStaircase k l) ⊆
          Finset.range j.val := by
        intro l hl
        rw [Finset.mem_filter, Finset.mem_range] at hl
        rw [Finset.mem_range]
        by_contra hge
        have hle := hanti_es j.val l (by omega)
        omega
      have hcard : conjRow i.val ≤ j.val := by simpa [conjRow] using Finset.card_le_card hsub
      omega
  · rw [revCompl_card hBc_sub hBc_card, hBs_card]

private lemma revCompl_shift_odd (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    revCompl (a + b) ((coreSet a b).erase (2 * b - 1) ∪ {2 * b + 1}) =
      (coreSet a b).erase (2 * a - 2) ∪ {2 * a} := by
  ext y
  rw [mem_revCompl_iff]
  have hcore := fun z => (Finset.ext_iff.mp (revCompl_coreSet a b) z).symm
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
  have h1 : 2 * b - 1 ∈ coreSet a b := by
    simp only [coreSet, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inr ⟨b - 1, by omega, by omega⟩
  have h2 : 2 * b + 1 ∉ coreSet a b := by
    simp only [coreSet, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    rintro (⟨j, hj, heq⟩ | ⟨j, hj, heq⟩) <;> omega
  have h3 : 2 * a - 2 ∈ coreSet a b := by
    simp only [coreSet, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact Or.inl ⟨a - 1, by omega, by omega⟩
  have h4 : 2 * a ∉ coreSet a b := by
    simp only [coreSet, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    rintro (⟨j, hj, heq⟩ | ⟨j, hj, heq⟩) <;> omega
  by_cases hy1 : y = 2 * a
  · subst hy1
    have hlt : 2 * a < 2 * (a + b) := by omega
    have hsub : 2 * (a + b) - 1 - 2 * a = 2 * b - 1 := by omega
    rw [hsub]
    simp [hlt]
  · by_cases hy2 : y = 2 * a - 2
    · subst hy2
      have hsub : 2 * (a + b) - 1 - (2 * a - 2) = 2 * b + 1 := by omega
      rw [hsub]
      constructor
      · rintro ⟨_, hnot⟩; exact absurd (Or.inr rfl) hnot
      · rintro (⟨h, _⟩ | h) <;> omega
    · constructor
      · rintro ⟨hlt, hnot⟩
        left
        refine ⟨hy2, ?_⟩
        rw [hcore y, mem_revCompl_iff]
        refine ⟨hlt, ?_⟩
        intro hc
        apply hnot
        left
        exact ⟨by omega, hc⟩
      · rintro (⟨_, hyc⟩ | heq)
        · rw [hcore y, mem_revCompl_iff] at hyc
          refine ⟨hyc.1, ?_⟩
          rintro (⟨_, hc⟩ | heq)
          · exact hyc.2 hc
          · omega
        · exact absurd heq hy1

private lemma revCompl_shift_even (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    revCompl (a + b) ((coreSet a b).erase (2 * a - 2) ∪ {2 * a}) =
      (coreSet a b).erase (2 * b - 1) ∪ {2 * b + 1} := by
  ext y
  rw [mem_revCompl_iff]
  have hcore := fun z => (Finset.ext_iff.mp (revCompl_coreSet a b) z).symm
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton]
  by_cases hy1 : y = 2 * b + 1
  · subst hy1
    have hlt : 2 * b + 1 < 2 * (a + b) := by omega
    have hsub : 2 * (a + b) - 1 - (2 * b + 1) = 2 * a - 2 := by omega
    rw [hsub]
    constructor
    · intro _; exact Or.inr rfl
    · intro _; refine ⟨hlt, ?_⟩; rintro (⟨h, _⟩ | h) <;> omega
  · by_cases hy2 : y = 2 * b - 1
    · subst hy2
      have hsub : 2 * (a + b) - 1 - (2 * b - 1) = 2 * a := by omega
      rw [hsub]
      simp
    · constructor
      · rintro ⟨hlt, hnot⟩
        left
        refine ⟨hy2, ?_⟩
        rw [hcore y, mem_revCompl_iff]
        refine ⟨hlt, ?_⟩
        intro hc
        apply hnot
        left
        exact ⟨by omega, hc⟩
      · rintro (⟨_, hyc⟩ | heq)
        · rw [hcore y, mem_revCompl_iff] at hyc
          refine ⟨hyc.1, ?_⟩
          rintro (⟨_, hc⟩ | heq)
          · exact hyc.2 hc
          · omega
        · exact absurd heq hy1

private lemma characterValue_eq_setCoeff {n : ℕ} (s t : Nat.Partition n) :
    characterValue s t =
      setCoeff (vand n * (t.parts.map (powSum n)).prod)
        (Finset.univ.image (fun i : Fin n => rowLength s i.val + (n - 1 - i.val))) := by
  obtain ⟨hcard, hdesc⟩ := descOfSet_eq_of_strictAnti
    (fun i : Fin n => rowLength s i.val + (n - 1 - i.val)) (beta_strictAnti s)
  unfold characterValue setCoeff expOfSet
  rw [dif_pos hcard, hdesc]
  rfl

end OMA.P_oeis_a085800_R1_H2

theorem OMA.solution : OMA.R_oeis_a085800_R1.H2 := by
  open Finset MvPolynomial OMA.S_oeis_a085800 OMA.P_oeis_a085800_R1_H2 in
  intro k hk n s hs
  let S : Finset ℕ := Finset.univ.image (fun i : Fin n => rowLength s i.val + (n - 1 - i.val))
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ (beta_strictAnti s).injective, Finset.card_univ,
      Fintype.card_fin]
  have hS_sum : ∑ x ∈ S, x = (∑ i ∈ Finset.range n, i) + n := by
    rw [Finset.sum_image (fun _ _ _ _ h => (beta_strictAnti s).injective h),
      Finset.sum_add_distrib, sum_rowLength]
    have hrev : ∑ i : Fin n, (n - 1 - i.val) = ∑ i ∈ Finset.range n, i := by
      have h1 : ∑ i : Fin n, (n - 1 - i.val) = ∑ i : Fin n, i.rev.val := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [Fin.val_rev]
        have := i.isLt
        omega
      rw [h1]
      have h2 : ∑ i : Fin n, i.rev.val = ∑ i : Fin n, i.val :=
        Equiv.sum_comp (⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩ : Equiv.Perm (Fin n))
          (fun i : Fin n => i.val)
      rw [h2, Fin.sum_univ_eq_sum_range (fun i => i) n]
    rw [hrev, add_comm]
  let a := (evenPart S).card
  let b := (oddPart S).card
  have hab : a + b = n := by rw [card_even_add_odd, hS_card]
  let E' := (evenPart S).image (· / 2)
  let O' := (oddPart S).image (· / 2)
  obtain ⟨hEc, hOc, hEge, hOge, hdecomp⟩ := even_odd_decomp S
  let dE := ∑ y ∈ E', y - ∑ j ∈ Finset.range a, j
  let dO := ∑ y ∈ O', y - ∑ j ∈ Finset.range b, j
  let d := dE + dO
  have hS_core : ∑ x ∈ S, x = (∑ x ∈ coreSet a b, x) + 2 * d := hdecomp
  let c := if a ≤ b then b - a else a - b - 1
  have hcore_sum : ∑ x ∈ coreSet a b, x = (∑ i ∈ Finset.range n, i) + c * (c + 1) / 2 := by
    have := sum_coreSet_eq a b
    rwa [hab] at this
  have hgold : c * (c + 1) / 2 + 2 * d = k * (k + 1) / 2 + 2 := by
    change c * (c + 1) / 2 + 2 * d = n
    omega
  have h2c : 2 * (c * (c + 1) / 2) = c * (c + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self c).two_dvd
  have h2k : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
  have hd_ne0 : d ≠ 0 := by
    intro hd0
    have hck : c * (c + 1) = k * (k + 1) + 4 := by omega
    by_cases hle : c ≤ k
    · have : c * (c + 1) ≤ k * (k + 1) := Nat.mul_le_mul hle (by omega)
      omega
    · have hge : k + 1 ≤ c := by omega
      have h1 : (k + 1) * (k + 2) ≤ c * (c + 1) := Nat.mul_le_mul hge (by omega)
      have h2 : (k + 1) * (k + 2) = k * (k + 1) + 2 * k + 2 := by ring
      omega
  have hd_ne1 : d ≠ 1 := by
    intro hd1
    have hck : c * (c + 1) = k * (k + 1) := by omega
    have hc_eq_k : c = k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : c * (c + 1) < k * (k + 1) := by nlinarith only [hlt]
        omega
      · have : k * (k + 1) < c * (c + 1) := by nlinarith only [hgt]
        omega
    have hk4 : 4 * k ≤ k * (k + 1) := by nlinarith only [hk]
    have ha_pos : 1 ≤ a := by
      by_cases hle : a ≤ b
      · have : b - a = k := by simpa [c, hle] using hc_eq_k
        omega
      · have : a - b - 1 = k := by simpa [c, hle] using hc_eq_k
        omega
    have hb_pos : 1 ≤ b := by
      by_cases hle : a ≤ b
      · have : b - a = k := by simpa [c, hle] using hc_eq_k
        omega
      · have : a - b - 1 = k := by simpa [c, hle] using hc_eq_k
        omega
    have hS_cases : S = (coreSet a b).erase (2 * a - 2) ∪ {2 * a} ∨
        S = (coreSet a b).erase (2 * b - 1) ∪ {2 * b + 1} := by
      have hd_or : (dE = 1 ∧ dO = 0) ∨ (dE = 0 ∧ dO = 1) := by omega
      rcases hd_or with ⟨hdE1, hdO0⟩ | ⟨hdE0, hdO1⟩
      · left
        have hE' : E' = Finset.range (a - 1) ∪ {a} :=
          (eq_shift_top_of_sum_eq_succ E' hEc (by dsimp only [a, b, E', O', dE, dO] at *; omega)).2
        have hO' : O' = Finset.range b :=
          eq_range_of_sum_eq O' hOc (by dsimp only [a, b, E', O', dE, dO] at *; omega)
        ext x
        rw [← evenPart_union_oddPart S]
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, coreSet,
          Finset.mem_image, Finset.mem_range]
        by_cases hxv : x % 2 = 0
        · have hnotO : x ∉ oddPart S := by simp only [oddPart, Finset.mem_filter]; omega
          constructor
          · rintro (hxE | hxO)
            · have hmem : x / 2 ∈ E' := Finset.mem_image_of_mem (· / 2) hxE
              rw [hE', Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hmem
              rcases hmem with hlt | heq
              · exact Or.inl ⟨by omega, Or.inl ⟨x / 2, by omega, by omega⟩⟩
              · exact Or.inr (by omega)
            · exact absurd hxO hnotO
          · rintro (⟨hne, (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)⟩ | rfl)
            · left
              have hjE : j ∈ E' := by
                rw [hE', Finset.mem_union, Finset.mem_range, Finset.mem_singleton]
                exact Or.inl (by omega)
              obtain ⟨y, hy, hyj⟩ := Finset.mem_image.mp hjE
              have hyM := (Finset.mem_filter.mp hy).2
              have : y = 2 * j := by omega
              subst this; exact hy
            · omega
            · left
              have haE : a ∈ E' := by rw [hE']; simp
              obtain ⟨y, hy, hya⟩ := Finset.mem_image.mp haE
              have hyM := (Finset.mem_filter.mp hy).2
              have : y = 2 * a := by omega
              subst this; exact hy
        · have hnotE : x ∉ evenPart S := by simp only [evenPart, Finset.mem_filter]; omega
          constructor
          · rintro (hxE | hxO)
            · exact absurd hxE hnotE
            · have hmem : x / 2 ∈ O' := Finset.mem_image_of_mem (· / 2) hxO
              rw [hO', Finset.mem_range] at hmem
              exact Or.inl ⟨by omega, Or.inr ⟨x / 2, hmem, by omega⟩⟩
          · rintro (⟨hne, (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)⟩ | rfl)
            · omega
            · right
              have hjO : j ∈ O' := hO'.symm ▸ Finset.mem_range.mpr hj
              obtain ⟨y, hy, hyj⟩ := Finset.mem_image.mp hjO
              have hyM := (Finset.mem_filter.mp hy).2
              have : y = 2 * j + 1 := by omega
              subst this; exact hy
            · omega
      · right
        have hE' : E' = Finset.range a :=
          eq_range_of_sum_eq E' hEc (by dsimp only [a, b, E', O', dE, dO] at *; omega)
        have hO' : O' = Finset.range (b - 1) ∪ {b} :=
          (eq_shift_top_of_sum_eq_succ O' hOc (by dsimp only [a, b, E', O', dE, dO] at *; omega)).2
        ext x
        rw [← evenPart_union_oddPart S]
        simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_singleton, coreSet,
          Finset.mem_image, Finset.mem_range]
        by_cases hxv : x % 2 = 0
        · have hnotO : x ∉ oddPart S := by simp only [oddPart, Finset.mem_filter]; omega
          constructor
          · rintro (hxE | hxO)
            · have hmem : x / 2 ∈ E' := Finset.mem_image_of_mem (· / 2) hxE
              rw [hE', Finset.mem_range] at hmem
              exact Or.inl ⟨by omega, Or.inl ⟨x / 2, hmem, by omega⟩⟩
            · exact absurd hxO hnotO
          · rintro (⟨hne, (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)⟩ | rfl)
            · left
              have hjE : j ∈ E' := hE'.symm ▸ Finset.mem_range.mpr hj
              obtain ⟨y, hy, hyj⟩ := Finset.mem_image.mp hjE
              have hyM := (Finset.mem_filter.mp hy).2
              have : y = 2 * j := by omega
              subst this; exact hy
            · omega
            · omega
        · have hnotE : x ∉ evenPart S := by simp only [evenPart, Finset.mem_filter]; omega
          constructor
          · rintro (hxE | hxO)
            · exact absurd hxE hnotE
            · have hmem : x / 2 ∈ O' := Finset.mem_image_of_mem (· / 2) hxO
              rw [hO', Finset.mem_union, Finset.mem_range, Finset.mem_singleton] at hmem
              rcases hmem with hlt | heq
              · exact Or.inl ⟨by omega, Or.inr ⟨x / 2, by omega, by omega⟩⟩
              · exact Or.inr (by omega)
          · rintro (⟨hne, (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)⟩ | rfl)
            · omega
            · right
              have hjO : j ∈ O' := by
                rw [hO', Finset.mem_union, Finset.mem_range, Finset.mem_singleton]
                exact Or.inl (by omega)
              obtain ⟨y, hy, hyj⟩ := Finset.mem_image.mp hjO
              have hyM := (Finset.mem_filter.mp hy).2
              have : y = 2 * j + 1 := by omega
              subst this; exact hy
            · right
              have hbO : b ∈ O' := by rw [hO']; simp
              obtain ⟨y, hy, hyb⟩ := Finset.mem_image.mp hbO
              have hyM := (Finset.mem_filter.mp hy).2
              have : y = 2 * b + 1 := by omega
              subst this; exact hy
    have hBext := beta_extendedStaircase_eq hk hab hc_eq_k
    have hBconj := beta_conjExtendedStaircase_eq hk
    have hstr_es : StrictAnti (fun i : Fin n => extendedStaircase k i.val + (n - 1 - i.val)) := by
      intro x y hxy
      have h1 : extendedStaircase k y.val ≤ extendedStaircase k x.val := by
        unfold extendedStaircase; split_ifs <;> omega
      have hx := x.isLt; have hy := y.isLt; have hlt : x.val < y.val := hxy
      dsimp only; omega
    let conjRow (i : ℕ) := ((Finset.range k).filter (fun j => i < extendedStaircase k j)).card
    have hstr_cj : StrictAnti (fun i : Fin n => conjRow i.val + (n - 1 - i.val)) := by
      intro x y hxy
      have h1 : conjRow y.val ≤ conjRow x.val := by
        refine Finset.card_le_card (fun j hj => ?_)
        simp only [Finset.mem_filter] at hj ⊢
        exact ⟨hj.1, lt_of_le_of_lt (le_of_lt hxy) hj.2⟩
      have hx := x.isLt; have hy := y.isLt; have hlt : x.val < y.val := hxy
      dsimp only; omega
    have hS_eq_ext_or_conj :
        S = Finset.univ.image (fun i : Fin n => extendedStaircase k i.val + (n - 1 - i.val)) ∨
        S = Finset.univ.image (fun i : Fin n => conjRow i.val + (n - 1 - i.val)) := by
      rw [hBconj, hBext]
      have hab' : a + b = k * (k + 1) / 2 + 2 := hab
      by_cases hle : a ≤ b
      · rw [if_pos hle]
        rcases hS_cases with hSe | hSo
        · right
          rw [hSe, ← hab', revCompl_shift_odd a b ha_pos hb_pos]
        · left
          exact hSo
      · rw [if_neg hle]
        rcases hS_cases with hSe | hSo
        · left
          exact hSe
        · right
          rw [hSo, ← hab', revCompl_shift_even a b ha_pos hb_pos]
    apply hs
    rcases hS_eq_ext_or_conj with hSe | hSc
    · left
      have hfun := strictAnti_eq_of_image_eq _ _ (beta_strictAnti s) hstr_es hSe
      intro i
      have hi := congrFun hfun i
      omega
    · right
      have hfun := strictAnti_eq_of_image_eq _ _ (beta_strictAnti s) hstr_cj hSc
      intro i
      have hi := congrFun hfun i
      dsimp only [conjRow] at hi
      omega
  have hd_ge2 : 2 ≤ d := by omega
  let m := c * (c + 1) / 2
  have h2dm : 2 * d + m = n := by dsimp [m, n]; omega
  let t : Nat.Partition n :=
    { parts := Multiset.replicate d 2 + Multiset.replicate m 1
      parts_pos := by
        intro r hr
        rcases Multiset.mem_add.mp hr with h2 | h1
        · rw [Multiset.eq_of_mem_replicate h2]; omega
        · rw [Multiset.eq_of_mem_replicate h1]; omega
      parts_sum := by
        simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
        omega }
  refine ⟨t, ?_, ?_, ?_⟩
  · simp only [t, Multiset.count_add, Multiset.count_replicate]
    simp [hd_ge2]
  · intro r hr
    rcases Multiset.mem_add.mp hr with h2 | h1
    · exact Or.inr (Multiset.eq_of_mem_replicate h2)
    · exact Or.inl (Multiset.eq_of_mem_replicate h1)
  · rw [characterValue_eq_setCoeff]
    have hprod : vand n * (t.parts.map (powSum n)).prod =
        vand n * powSum n 1 ^ m * powSum n 2 ^ d := by
      simp only [t, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
        Multiset.prod_replicate]
      ring
    rw [hprod]
    have hpos := pos_setCoeff_mul_p1_p2 hab hcore_sum d S rfl rfl hS_core
    intro hzero
    rw [hzero, mul_zero] at hpos
    omega
