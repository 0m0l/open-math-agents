import OMAReductions.R_Green69_green_69_R1

-- Reduction Green69.green_69.R1.H2.R2 of step Green69.green_69.R1.H2
-- Credit: @minimumnz

namespace OMA.R_Green69_green_69_R1_H2_R2

/-! A singular interpolation matrix has a left null vector, hence some coordinate
is forced onto a cubic chosen from the other nine. Thus the singular fraction is
at most ten times the maximum fraction on a cubic. H1 is the inverse question for
pairs on exactly three points in terms of a single determinant. H2 asks for
subquadratic growth of pairs on lines with at least four points at bounded line
multiplicity. The counting bound itself uses no incidence assumptions. -/
open Finset Matrix Green69 MvPolynomial
open scoped Classical
lemma singular_bound {X : Type} [Fintype X] (F : X → Fin 10 → ℝ)
    (K : ℕ) (cap : ∀ c : Fin 10 → ℝ, c ≠ 0 →
      (univ.filter fun x : X => F x ⬝ᵥ c = 0).card ≤ K) :
    (univ.filter fun t : Fin 10 → X => (Matrix.of fun i j => F (t i) j).det = 0).card ≤
      10 * (Fintype.card X)^9 * K := by
  classical
  have slice (u : Fin 9 → X) : ∃ c : Fin 10 → ℝ, c ≠ 0 ∧ ∀ i, F (u i) ⬝ᵥ c = 0 := by
    let M := Matrix.of fun i j => F (u i) j
    have hr : Module.finrank ℝ (Fin 9 → ℝ) < Module.finrank ℝ (Fin 10 → ℝ) := by simp
    obtain ⟨c,hc,nc⟩ := (Submodule.ne_bot_iff _).mp
      (LinearMap.ker_ne_bot_of_finrank_lt (f := M.mulVecLin) hr)
    rw [LinearMap.mem_ker,Matrix.mulVecLin_apply] at hc
    exact ⟨c,nc,fun i => congrFun hc i⟩
  choose c nc hc using slice
  let W := fun u => univ.filter fun x : X => F x ⬝ᵥ c u = 0
  let coords := (univ : Finset (Fin 10 × (Fin 9 → X)))
  let cover := fun p : Fin 10 × (Fin 9 → X) =>
    (W p.2).image fun x => Fin.insertNth (α:=fun _ : Fin 10 => X) p.1 x p.2
  have hcvr : (univ.filter fun t : Fin 10 → X =>
      (Matrix.of fun i j => F (t i) j).det = 0) ⊆ coords.biUnion cover := by
    intro t ht
    let M := Matrix.of fun i j => F (t i) j
    have hd : M.det = 0 := (mem_filter.mp ht).2
    obtain ⟨w,nw,hw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nw
    let u : Fin 9 → X := fun j => t (i.succAbove j)
    have e : w ⬝ᵥ (M *ᵥ c u) = 0 := by rw [dotProduct_mulVec,hw,zero_dotProduct]
    rw [dotProduct,Finset.sum_eq_single i] at e
    · have hz : F (t i) ⬝ᵥ c u = 0 := (mul_eq_zero.mp e).resolve_left hi
      refine mem_biUnion.mpr ⟨(i,u),mem_univ _,mem_image.mpr
        ⟨t i,mem_filter.mpr ⟨mem_univ _,hz⟩,?_⟩⟩
      change Fin.insertNth (α:=fun _ : Fin 10 => X) i (t i) (Fin.removeNth i t) = t
      rw [Fin.insertNth_removeNth,Function.update_eq_self]
    · intro j _ hj
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
      exact mul_eq_zero_of_right _ (hc u l)
    · simp
  refine (card_le_card hcvr).trans ?_
  calc
    _ ≤ ∑ p ∈ coords, (cover p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ coords, K := sum_le_sum (fun p _ => card_image_le.trans (cap _ (nc p.2)))
    _ = _ := by simp [coords]
-- The coefficient and total-degree argument below is adapted from
-- proofs/Green69.green_69.R3.H1.lean (OMA.P_G69R3H1, upstream d0f2e906).
theorem term_eq (c : ℝ) (i j : ℕ) :
    C c * (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) ℝ) =
      monomial (Finsupp.single 0 i + Finsupp.single 1 j) c := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, C_mul_monomial, mul_one, mul_one]

theorem single_inj {i j i' j' : ℕ}
    (h : (Finsupp.single (0 : Fin 2) i + Finsupp.single 1 j) =
      Finsupp.single (0 : Fin 2) i' + Finsupp.single 1 j') : i = i' ∧ j = j' := by
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  simp at h0 h1
  exact ⟨h0, h1⟩

lemma cubic (ex : Fin 10 → ℕ × ℕ) (ex_inj : Function.Injective ex)
    (ex_deg : ∀ k : Fin 10, (ex k).1 + (ex k).2 ≤ 3)
    (c : Fin 10 → ℝ) (hc0 : c ≠ 0) (S : Finset (ℝ × ℝ))
    (hMc : ∀ a ∈ S, (fun k => a.1 ^ (ex k).1 * a.2 ^ (ex k).2) ⬝ᵥ c = 0) :
    OnCubic S := by
  refine ⟨∑ k, C (c k) * (X 0 ^ (ex k).1 * X 1 ^ (ex k).2), ?_, ?_, ?_⟩
  · obtain ⟨k0, hk0⟩ := Function.ne_iff.mp hc0
    intro hF
    have hco := congrArg (coeff (Finsupp.single 0 (ex k0).1 + Finsupp.single 1 (ex k0).2)) hF
    rw [coeff_sum, coeff_zero, Finset.sum_eq_single k0] at hco
    · rw [term_eq, coeff_monomial, if_pos rfl] at hco
      exact hk0 hco
    · intro k _ hk
      rw [term_eq, coeff_monomial, if_neg]
      intro h
      obtain ⟨e1, e2⟩ := single_inj h
      exact hk (ex_inj (Prod.ext e1 e2))
    · intro h
      exact absurd (Finset.mem_univ k0) h
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow, totalDegree_X_pow]
    exact ex_deg k
  · intro a ha
    have h : ∑ k, (a.1 ^ (ex k).1 * a.2 ^ (ex k).2) * c k = 0 := by
      exact hMc a ha
    simp only [map_sum, map_mul, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [← h]
    apply Finset.sum_congr rfl
    intro k _
    ring

lemma maximum (A : Finset (ℝ × ℝ)) :
    ∃ S ⊆ A, OnCubic S ∧ (∀ T ⊆ A, OnCubic T → T.card ≤ S.card) ∧
    (0 < A.card → 0 < S.card) := by
  let family := A.powerset.filter OnCubic
  have he : OnCubic ∅ := ⟨1,one_ne_zero,by simp,by simp⟩
  have hne : family.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),he⟩⟩
  obtain ⟨S,hs,hm⟩ := Finset.exists_max_image family Finset.card hne
  obtain ⟨ss,cs⟩ := mem_filter.mp hs
  refine ⟨S,mem_powerset.mp ss,cs,fun T h c =>
    hm T (mem_filter.mpr ⟨mem_powerset.mpr h,c⟩),?_⟩
  intro ha
  obtain ⟨x,hx⟩ := card_pos.mp ha
  have one : OnCubic {x} := by
    refine ⟨X 0 - C x.1,?_,?_,?_⟩
    · intro zero
      have h := congrArg (MvPolynomial.eval ![x.1+1,0]) zero
      simp at h
    · exact (totalDegree_sub _ _).trans (by simp)
    · simp
  have := hm {x} (mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),one⟩)
  simpa using this

lemma bound (ex : Fin 10 → ℕ × ℕ) (ei : Function.Injective ex)
    (ed : ∀ k : Fin 10, (ex k).1 + (ex k).2 ≤ 3)
    (A S : Finset (ℝ × ℝ)) (maxi : ∀ T ⊆ A, OnCubic T → T.card ≤ S.card) :
    (univ.filter fun t : Fin 10 → A => (Matrix.of fun i j =>
      (t i).val.1 ^ (ex j).1 * (t i).val.2 ^ (ex j).2).det = 0).card ≤
      10 * A.card ^ 9 * S.card := by
  let F := fun a : A => fun k => a.val.1 ^ (ex k).1 * a.val.2 ^ (ex k).2
  rw [← Fintype.card_coe A]
  apply singular_bound F
  intro c nc
  let R := univ.filter fun x : A => F x ⬝ᵥ c = 0
  let T := R.image Subtype.val
  have sub : T ⊆ A := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact y.property
  have ct : OnCubic T := by
    apply cubic ex ei ed c nc
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hy).2
  have e : T.card = R.card := card_image_of_injective R Subtype.val_injective
  exact e ▸ maxi T sub ct

def H1 : Prop :=
  let ex : Fin 10 → ℕ × ℕ :=
    ![(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2), (3, 0), (2, 1), (1, 2), (0, 3)]
  ∀ k : ℕ, 3 ≤ k → ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧
    ∀ A : Finset (ℝ × ℝ), AtMostOnLine k A →
    δ * (A.card : ℝ)^2 ≤ ((A ×ˢ A).filter fun p =>
      p.1 ≠ p.2 ∧ ∃! z, z ∈ A ∧ z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ, p.1, p.2]).card →
    η * (A.card : ℝ)^10 ≤ (univ.filter fun t : Fin 10 → A =>
      (Matrix.of fun i j => (t i).val.1 ^ (ex j).1 * (t i).val.2 ^ (ex j).2).det = 0).card

def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ δ : ℝ, 0 < δ → ∃ B : ℕ,
    ∀ A : Finset (ℝ × ℝ), AtMostOnLine k A →
    δ * (A.card : ℝ)^2 ≤ ((A ×ˢ A).filter fun p =>
      p.1 ≠ p.2 ∧ ∃ z ∈ A, ∃ w ∈ A, z ≠ w ∧
      z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ,p.1,p.2] ∧
      w ≠ p.1 ∧ w ≠ p.2 ∧ w ∈ line[ℝ,p.1,p.2]).card → A.card ≤ B

lemma split_pairs (A : Finset (ℝ × ℝ)) :
    numPairsWithThird A ≤
    ((A ×ˢ A).filter fun p =>
      p.1 ≠ p.2 ∧ ∃! z, z ∈ A ∧ z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ, p.1, p.2]).card +
    ((A ×ˢ A).filter fun p =>
      p.1 ≠ p.2 ∧ ∃ z ∈ A, ∃ w ∈ A, z ≠ w ∧
      z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ,p.1,p.2] ∧
      w ≠ p.1 ∧ w ≠ p.2 ∧ w ∈ line[ℝ,p.1,p.2]).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro p hp
  obtain ⟨m,ne,z,za,zx,zy,zl⟩ := mem_filter.mp hp
  by_cases e : ∀ w, w ∈ A ∧ w ≠ p.1 ∧ w ≠ p.2 ∧ w ∈ line[ℝ,p.1,p.2] → w = z
  · exact mem_union_left _ (mem_filter.mpr ⟨m,ne,z,⟨za,zx,zy,zl⟩,e⟩)
  push Not at e
  obtain ⟨w,⟨wa,wx,wy,wl⟩,wn⟩ := e
  exact mem_union_right _ (mem_filter.mpr ⟨m,ne,z,za,w,wa,wn.symm,zx,zy,zl,wx,wy,wl⟩)
lemma half {m a b : ℕ} {r : ℝ} (h : m ≤ a+b) (l : r ≤ m) (u : ¬ r/2 ≤ b) :
    r/2 ≤ a := by
  have : (m:ℝ) ≤ a+b := by exact_mod_cast h
  linarith

theorem main : H1 → H2 → OMA.R_Green69_green_69_R1.H2 := by
  intro three four k hk δ hδ
  let ex : Fin 10 → ℕ × ℕ :=
    ![(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2), (3, 0), (2, 1), (1, 2), (0, 3)]
  have ei : Function.Injective ex := by unfold ex;decide
  have ed : ∀ i, (ex i).1 + (ex i).2 ≤ 3 := by unfold ex;decide
  obtain ⟨η,he,h3⟩ := three k hk (δ/2) (by positivity)
  obtain ⟨B,h4⟩ := four k hk (δ/2) (by positivity)
  refine ⟨min (η/10) (1/((B:ℝ)+1)),by positivity,?_⟩
  intro A cap low
  obtain ⟨S,sa,cs,ma,pos⟩ := maximum A
  refine ⟨S,sa,?_,cs⟩
  by_cases pn : 0 < A.card
  case neg => simp [Nat.eq_zero_of_not_pos pn]
  have pn' : 0 < (A.card:ℝ) := by exact_mod_cast pn
  by_cases small : A.card ≤ B
  · apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) pn'.le)
    have one : (1:ℝ) ≤ S.card := by exact_mod_cast (show 1 ≤ S.card from pos pn)
    have le : (A.card:ℝ) ≤ B := by exact_mod_cast small
    apply le_trans _ one
    rw [one_div,inv_mul_le_iff₀ (by positivity)]
    linarith
  have not4 := mt (h4 A cap) small
  rw [div_mul_eq_mul_div] at not4
  have many := half (split_pairs A) low not4
  rw [← div_mul_eq_mul_div] at many
  have hi := h3 A cap many
  have top := bound ex ei ed A S ma
  have e : η * (A.card:ℝ)^10 ≤ ↑(10 * A.card ^ 9 * S.card : ℕ) := hi.trans
    (Nat.cast_le.mpr top)
  push_cast at e
  apply le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) pn'.le)
  apply le_of_mul_le_mul_left _ (show 0 < 10*(A.card:ℝ)^9 by positivity)
  linarith
end OMA.R_Green69_green_69_R1_H2_R2
