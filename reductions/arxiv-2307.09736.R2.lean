import OMAStatements.S_arxiv_2307_09736

/-!
# Symmetric Paley sum-index matrices and near-prime-power orders

Remove, besides orders near powers of two, all orders n within one
below q+1 for an odd prime power q, and within three below q+1 when
q = 3 (mod 4). For this, take the matrix whose i,j entry is the
quadratic character of i+j, replacing its zero by 1. It is symmetric
for every odd finite field, unlike the difference-index matrix in the
skew case. Jacobi sums give correlation -1+χ(j-i)+χ(i-j), and each
row sums to 1. Thus bordering with ones and corner -1 gives a
symmetric [2]-Hadamard matrix of order q+1, exact Hadamard if q=3 mod 4.
Restricting to a principal minor increases the bound by at most the
number of omitted indices.

The Sylvester family and its restriction proof below are reused from
R1 by @Value-DD. The remaining steps only concern the uncovered orders.
-/

namespace OMA.R_arxiv_2307_09736_R2

open Finset Matrix

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n →
    (¬ ∃ k : ℕ, n ≤ 2^k ∧ 2^k ≤ n+3) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ k ≠ 0 ∧ n ≤ p^k+1 ∧
      (p^k+1 ≤ n+1 ∨ (p^k % 4 = 3 ∧ p^k+1 ≤ n+3))) →
    ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsSymm ∧
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ (3 : ℤ)

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → Even n →
    (¬ ∃ k : ℕ, n ≤ 2^k ∧ 2^k ≤ n+3) →
    (¬ ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ k ≠ 0 ∧ n ≤ p^k+1 ∧
      (p^k+1 ≤ n+1 ∨ (p^k % 4 = 3 ∧ p^k+1 ≤ n+3))) →
    ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsSymm ∧
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ (3 : ℤ)

/-- Sylvester entries are `±1`. -/
lemma syl_pm {k : ℕ} (x y : Fin k → Bool) :
    (∏ t, if (x t && y t) = true then (-1 : ℤ) else 1) = 1 ∨
      (∏ t, if (x t && y t) = true then (-1 : ℤ) else 1) = -1 := by
  refine Finset.prod_induction _ (fun a : ℤ => a = 1 ∨ a = -1) ?_ ?_ ?_
  · rintro a b (rfl | rfl) (rfl | rfl) <;> norm_num
  · left; rfl
  · intro t _
    split_ifs
    · right; rfl
    · left; rfl

/-- The Sylvester matrix is symmetric. -/
lemma syl_symm {k : ℕ} (x y : Fin k → Bool) :
    (∏ t, if (x t && y t) = true then (-1 : ℤ) else 1) =
      ∏ t, if (y t && x t) = true then (-1 : ℤ) else 1 :=
  Finset.prod_congr rfl (fun t _ => by rw [Bool.and_comm])

/-- Distinct rows of the Sylvester matrix are orthogonal. -/
lemma syl_orth {k : ℕ} (x y : Fin k → Bool) (hxy : x ≠ y) :
    ∑ z : Fin k → Bool, (∏ t, if (x t && z t) = true then (-1 : ℤ) else 1) *
      (∏ t, if (y t && z t) = true then (-1 : ℤ) else 1) = 0 := by
  calc ∑ z : Fin k → Bool, (∏ t, if (x t && z t) = true then (-1 : ℤ) else 1) *
        (∏ t, if (y t && z t) = true then (-1 : ℤ) else 1)
      = ∑ z : Fin k → Bool, ∏ t, ((if (x t && z t) = true then (-1 : ℤ) else 1) *
          (if (y t && z t) = true then (-1 : ℤ) else 1)) := by
        simp only [Finset.prod_mul_distrib]
    _ = ∏ t, ∑ b : Bool, ((if (x t && b) = true then (-1 : ℤ) else 1) *
          (if (y t && b) = true then (-1 : ℤ) else 1)) := by
        rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    _ = 0 := by
        obtain ⟨t, ht⟩ := Function.ne_iff.mp hxy
        apply Finset.prod_eq_zero (Finset.mem_univ t)
        rw [Fintype.sum_bool]
        revert ht
        generalize x t = a
        generalize y t = b
        revert a b
        decide

/-- Restricting a `±1` function with total sum `0` to the image of an embedding leaves a sum of
absolute value at most the number of omitted points. -/
lemma sub_sum {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq γ] (ι : β ↪ γ) (g : γ → ℤ)
    (hg : ∀ z, |g z| = 1) (h0 : ∑ z, g z = 0) :
    |∑ c, g (ι c)| ≤ ((Fintype.card γ - Fintype.card β : ℕ) : ℤ) := by
  have h := Finset.sum_add_sum_compl (Finset.univ.map ι) g
  rw [h0, Finset.sum_map] at h
  have e : ∑ c, g (ι c) = -∑ z ∈ (Finset.univ.map ι)ᶜ, g z := by
    rw [eq_neg_iff_add_eq_zero]
    exact h
  rw [e, abs_neg]
  calc |∑ z ∈ (Finset.univ.map ι)ᶜ, g z| ≤ ∑ z ∈ (Finset.univ.map ι)ᶜ, |g z| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z ∈ (Finset.univ.map ι)ᶜ, (1 : ℤ) := Finset.sum_congr rfl (fun z _ => hg z)
    _ = (((Finset.univ.map ι)ᶜ.card : ℕ) : ℤ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = ((Fintype.card γ - Fintype.card β : ℕ) : ℤ) := by
        rw [Finset.card_compl, Finset.card_map, Finset.card_univ]

/-- Orders `n` with `n ≤ 2 ^ k ≤ n + alpha`: a principal submatrix of the Sylvester matrix. -/
lemma near_pow (alpha n k : ℕ) (h1 : n ≤ 2 ^ k) (h2 : 2 ^ k ≤ n + alpha) :
    ∃ H : Matrix (Fin n) (Fin n) ℤ,
      H.IsSymm ∧ (∀ i j, H i j = 1 ∨ H i j = -1) ∧
        ∀ i j, i ≠ j → |∑ k, H i k * H j k| ≤ (alpha : ℤ) := by
  have hcard : Fintype.card (Fin n) ≤ Fintype.card (Fin k → Bool) := by simpa using h1
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨Matrix.of fun a b => ∏ t, if (ι a t && ι b t) = true then (-1 : ℤ) else 1, ?_, ?_, ?_⟩
  · exact Matrix.IsSymm.ext fun a b => by
      simp only [Matrix.of_apply]
      exact syl_symm _ _
  · intro a b
    simp only [Matrix.of_apply]
    exact syl_pm _ _
  · intro a b hab
    simp only [Matrix.of_apply]
    refine le_trans (sub_sum ι (fun z => (∏ t, if (ι a t && z t) = true then (-1 : ℤ) else 1) *
      (∏ t, if (ι b t && z t) = true then (-1 : ℤ) else 1)) ?_ ?_) ?_
    · intro z
      rcases syl_pm (ι a) z with h | h <;> rcases syl_pm (ι b) z with h' | h' <;>
        simp only [h, h'] <;> norm_num
    · exact syl_orth (ι a) (ι b) (ι.injective.ne hab)
    · have hc : Fintype.card (Fin k → Bool) - Fintype.card (Fin n) ≤ alpha := by
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        omega
      exact Nat.cast_le.mpr hc

theorem char_corr {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (a b : F) (hab : a ≠ b) :
    ∑ x : F, quadraticChar F (a + x) * quadraticChar F (b + x) = -1 := by
  let χ := quadraticChar F
  let d := a - b
  have hd : d ≠ 0 := sub_ne_zero.mpr hab
  let e : F ≃ F := (Equiv.mulLeft₀ d hd).trans (Equiv.subRight a)
  have he (t : F) : e t = d * t - a := rfl
  have hj := jacobiSum_nontrivial_inv (quadraticChar_ne_one hF)
  rw [(quadraticChar_isQuadratic F).inv] at hj
  have hJ : ∑ t : F, χ t * χ (1 - t) = -χ (-1) := hj
  change ∑ x : F, χ (a + x) * χ (b + x) = -1
  rw [← e.sum_comp (fun x => χ (a + x) * χ (b + x))]
  calc
    ∑ t : F, χ (a + e t) * χ (b + e t) =
        ∑ t : F, (χ d * χ d) * χ (-1) * (χ t * χ (1 - t)) := by
      apply sum_congr rfl
      intro t _
      rw [show a + e t = d * t by rw [he]; ring,
          show b + e t = d * (-1) * (1 - t) by rw [he]; dsimp [d]; ring]
      simp only [map_mul]
      ring
    _ = -1 := by
      rw [← mul_sum, hJ]
      have hds : χ d * χ d = 1 := by
        simpa [χ,pow_two] using quadraticChar_sq_one hd
      have hns : χ (-1) * χ (-1) = 1 := by
        simpa [χ,pow_two] using quadraticChar_sq_one (neg_ne_zero.mpr (one_ne_zero : (1:F) ≠ 0))
      rw [hds]
      nlinarith

theorem paley_core {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) :
    ∃ H : Matrix F F ℤ, H.IsSymm ∧
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      (∀ i, ∑ k, H i k = 1) ∧
      ∀ i j, i ≠ j → (∑ k, H i k * H j k) = -1 + quadraticChar F (j-i) + quadraticChar F (i-j) := by
  let χ := quadraticChar F
  let H : Matrix F F ℤ := fun i j => χ (i+j) + if j = -i then 1 else 0
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · ext i j
    change χ (j+i) + (if i = -j then 1 else 0) = χ (i+j) + (if j = -i then 1 else 0)
    have hiff : i = -j ↔ j = -i := ⟨fun h => by rw [h, neg_neg], fun h => by rw [h, neg_neg]⟩
    simp only [add_comm j i, hiff]
  · intro i j
    by_cases h : j = -i
    · simp [H,h,χ,quadraticChar_zero]
    · have hne : i+j ≠ 0 := by intro he; exact h (eq_neg_of_add_eq_zero_right he)
      simpa [H,h,χ] using quadraticChar_dichotomy hne
  · intro i
    change ∑ k : F, (χ (i+k) + if k = -i then 1 else 0) = 1
    rw [Finset.sum_add_distrib]
    have hsum : ∑ k : F, χ (i+k) = 0 := by
      calc
        _ = ∑ k : F, χ k := Equiv.sum_comp (Equiv.addLeft i) χ
        _ = 0 := quadraticChar_sum_zero hF
    rw [hsum]
    simp
  · intro i j hij
    have hcor := char_corr hF i j hij
    have heq : ∑ k, H i k * H j k =
        -1 + χ (j-i) + χ (i-j) := by
      calc
       ∑ k, H i k * H j k =
          ∑ k : F, (χ (i+k) * χ (j+k) +
            (if k = -i then χ (j+k) else 0) +
            (if k = -j then χ (i+k) else 0)) := by
          apply sum_congr rfl
          intro k _
          by_cases hki : k = -i <;> by_cases hkj : k = -j <;>
            simp [H,hki,hkj,add_mul,mul_add] <;> aesop
       _ = _ := by
          simp only [sum_add_distrib, sum_ite_eq', mem_univ, if_true, ← sub_eq_add_neg]
          rw [hcor]
    exact heq

theorem paley_border {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) :
    ∃ H : Matrix (Option F) (Option F) ℤ, H.IsSymm ∧
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ k, H i k * H j k| ≤ (2 : ℤ) := by
  obtain ⟨A, hs, hp, hr, hc⟩ := paley_core hF
  let H : Matrix (Option F) (Option F) ℤ :=
    fun i j => match i, j with
      | none, none => -1
      | some i, some j => A i j
      | _, _ => 1
  refine ⟨H, ?_, ?_, ?_⟩
  · apply Matrix.IsSymm.ext
    intro i j
    cases i <;> cases j <;> simp [H, hs.apply]
  · intro i j; cases i <;> cases j <;> simp [H, hp]
  · intro i j hij
    rw [Fintype.sum_option]
    cases i with
    | none =>
      cases j with
      | none => contradiction
      | some b => simp [H, hr]
    | some a =>
      cases j with
      | none => simp [H, hr]
      | some b =>
        have hab : a ≠ b := fun h => hij (congrArg some h)
        simp only [H, one_mul]
        rw [hc a b hab]
        rcases quadraticChar_dichotomy (sub_ne_zero.mpr hab) with h | h <;>
          rcases quadraticChar_dichotomy (sub_ne_zero.mpr hab.symm) with g | g <;>
          simp [h,g]

theorem paley_border_exact {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (h4 : Fintype.card F % 4 = 3) :
    ∃ H : Matrix (Option F) (Option F) ℤ, H.IsSymm ∧
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → (∑ k, H i k * H j k) = 0 := by
  obtain ⟨A, hs, hp, hr, hc⟩ := paley_core hF
  let H : Matrix (Option F) (Option F) ℤ :=
    fun i j => match i, j with
      | none, none => -1
      | some i, some j => A i j
      | _, _ => 1
  refine ⟨H, ?_, ?_, ?_⟩
  · apply Matrix.IsSymm.ext
    intro i j
    cases i <;> cases j <;> simp [H, hs.apply]
  · intro i j; cases i <;> cases j <;> simp [H, hp]
  · intro i j hij
    rw [Fintype.sum_option]
    cases i with
    | none =>
      cases j with
      | none => contradiction
      | some b => simp [H, hr]
    | some a =>
      cases j with
      | none => simp [H, hr]
      | some b =>
        have hab : a ≠ b := fun h => hij (congrArg some h)
        simp only [H, one_mul]
        rw [hc a b hab]
        have hneg : quadraticChar F (-1) = -1 :=
          quadraticChar_neg_one_iff_not_isSquare.mpr (by simp [FiniteField.isSquare_neg_one_iff, h4])
        have he : quadraticChar F (a-b) = -quadraticChar F (b-a) := by
          rw [show a-b = (-1 : F) * (b-a) by ring, map_mul, hneg, neg_one_mul]
        rw [he]
        ring

theorem restrict_bound {γ : Type*} [Fintype γ] [DecidableEq γ] (n : ℕ)
    (hcard : n ≤ Fintype.card γ) (B : ℤ)
    (A : Matrix γ γ ℤ) (hs : A.IsSymm) (hp : ∀ i j, A i j = 1 ∨ A i j = -1)
    (hb : ∀ i j, i ≠ j → |∑ z, A i z * A j z| ≤ B) :
    ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsSymm ∧
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ B + ((Fintype.card γ - n : ℕ) : ℤ) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card γ by simpa using hcard)
  refine ⟨Matrix.of fun i j => A (e i) (e j), ?_, ?_, ?_⟩
  · exact Matrix.IsSymm.ext fun i j => hs.apply _ _
  · exact fun i j => hp _ _
  · intro i j hij
    let g : γ → ℤ := fun z => A (e i) z * A (e j) z
    have h := Finset.sum_add_sum_compl (Finset.univ.map e) g
    rw [Finset.sum_map] at h
    have hdiff : (∑ z, g (e z)) = (∑ z, g z) - ∑ z ∈ (Finset.univ.map e)ᶜ, g z := by linarith
    change |∑ z, g (e z)| ≤ _
    rw [hdiff]
    refine (abs_sub _ _).trans (add_le_add (hb _ _ (e.injective.ne hij)) ?_)
    calc
      |∑ z ∈ (Finset.univ.map e)ᶜ, g z| ≤ ∑ z ∈ (Finset.univ.map e)ᶜ, |g z| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ z ∈ (Finset.univ.map e)ᶜ, (1:ℤ) := by
        apply Finset.sum_congr rfl
        intro z hz
        rcases hp (e i) z with h0 | h0 <;> rcases hp (e j) z with h1 | h1 <;> simp [g,h0,h1]
      _ = ((Fintype.card γ - n : ℕ) : ℤ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin]

theorem near_odd_primepow (n p k : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hk : k ≠ 0)
    (hn : n ≤ p^k+1) (hd : p^k+1 ≤ n+1 ∨ (p^k % 4 = 3 ∧ p^k+1 ≤ n+3)) :
    ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsSymm ∧
      (∀ i j, H i j = 1 ∨ H i j = -1) ∧
      ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ (3 : ℤ) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p k
  letI : Fintype F := Fintype.ofFinite F
  have hh : ringChar F ≠ 2 := by
    rw [ringChar.eq F p]
    exact hp2
  have hc : Fintype.card F = p^k := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p k hk
  have hc' : Fintype.card (Option F) = p^k+1 := by simp [hc]
  rcases hd with h | ⟨hm,h⟩
  · obtain ⟨A, hs, hpm, hb⟩ := paley_border hh
    obtain ⟨H, hsym, hent, hbound⟩ := restrict_bound n (by rw [hc']; exact hn) 2 A hs hpm hb
    refine ⟨H, hsym, hent, fun i j hij => (hbound i j hij).trans ?_⟩
    rw [hc']
    have hd : p^k+1-n ≤ 1 := by omega
    exact_mod_cast (show 2+(p^k+1-n) ≤ 3 by omega)
  · obtain ⟨A, hs, hpm, hb⟩ := paley_border_exact hh (by rwa [hc])
    have hb0 : ∀ i j, i ≠ j → |∑ z, A i z * A j z| ≤ (0 : ℤ) := by
      intro i j hij
      simp [hb i j hij]
    obtain ⟨H, hsym, hent, hbound⟩ := restrict_bound n (by rw [hc']; exact hn) 0 A hs hpm hb0
    refine ⟨H, hsym, hent, fun i j hij => (hbound i j hij).trans ?_⟩
    rw [hc']
    simp only [zero_add]
    exact_mod_cast (show p^k+1-n ≤ 3 by omega)

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2307_09736.main := by
  intro h1 h2 alpha n ha hn
  by_cases hnear : ∃ k : ℕ, n ≤ 2^k ∧ 2^k ≤ n+3
  · obtain ⟨k, hl, hr⟩ := hnear
    exact near_pow alpha n k hl (by omega)
  have h3 : ∃ H : Matrix (Fin n) (Fin n) ℤ, H.IsSymm ∧
    (∀ i j, H i j = 1 ∨ H i j = -1) ∧
    ∀ i j, i ≠ j → |∑ z, H i z * H j z| ≤ (3 : ℤ) := by
    by_cases hnear' : ∃ p k : ℕ, p.Prime ∧ p ≠ 2 ∧ k ≠ 0 ∧ n ≤ p^k+1 ∧
        (p^k+1 ≤ n+1 ∨ (p^k % 4 = 3 ∧ p^k+1 ≤ n+3))
    · obtain ⟨p,k,hp,hp2,hk,hl,hr⟩ := hnear'
      exact near_odd_primepow n p k hp hp2 hk hl hr
    · rcases Nat.even_or_odd n with he | ho
      · exact h2 n hn he hnear hnear'
      · exact h1 n hn ho hnear hnear'
  obtain ⟨H, hs, hpm, hb⟩ := h3
  exact ⟨H, hs, hpm, fun i j hij => (hb i j hij).trans (by exact_mod_cast ha)⟩

end OMA.R_arxiv_2307_09736_R2
