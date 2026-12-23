import OMAReductions.R_wp_connellys_blooming_conjecture_R1_H1_R1

open Polynomial MvPolynomial

namespace CohenHormanderQE

/-! ### Section 1: Semialgebraic Predicates and Boolean Closure -/

def EvalRow {ι : Type*} (x : ι → ℝ)
    (row : Finset (MvPolynomial ι ℝ) × Finset (MvPolynomial ι ℝ)) : Prop :=
  (∀ p ∈ row.1, MvPolynomial.eval x p = 0) ∧ (∀ p ∈ row.2, 0 < MvPolynomial.eval x p)

def IsSemiAlg {ι : Type*} (S : (ι → ℝ) → Prop) : Prop :=
  ∃ rows : Finset (Finset (MvPolynomial ι ℝ) × Finset (MvPolynomial ι ℝ)),
    ∀ x : ι → ℝ, S x ↔ ∃ row ∈ rows, EvalRow x row

lemma isSemiAlg_congr {ι : Type*} {S₁ S₂ : (ι → ℝ) → Prop}
    (h : ∀ x, S₁ x ↔ S₂ x) (h₁ : IsSemiAlg S₁) : IsSemiAlg S₂ := by
  rcases h₁ with ⟨rows, hrows⟩
  exact ⟨rows, fun x => (h x).symm.trans (hrows x)⟩

lemma isSemiAlg_false {ι : Type*} : IsSemiAlg (fun _ : ι → ℝ => False) :=
  ⟨∅, fun _ => by simp⟩

lemma isSemiAlg_true {ι : Type*} : IsSemiAlg (fun _ : ι → ℝ => True) :=
  ⟨{(∅, ∅)}, fun _ => by simp [EvalRow]⟩

lemma isSemiAlg_const {ι : Type*} (P : Prop) : IsSemiAlg (fun _ : ι → ℝ => P) := by
  by_cases h : P
  · exact isSemiAlg_congr (fun _ => by simp [h]) isSemiAlg_true
  · exact isSemiAlg_congr (fun _ => by simp [h]) isSemiAlg_false

lemma isSemiAlg_eq_zero {ι : Type*} (p : MvPolynomial ι ℝ) :
    IsSemiAlg (fun x : ι → ℝ => MvPolynomial.eval x p = 0) :=
  ⟨{({p}, ∅)}, fun x => by simp [EvalRow]⟩

lemma isSemiAlg_pos {ι : Type*} (p : MvPolynomial ι ℝ) :
    IsSemiAlg (fun x : ι → ℝ => 0 < MvPolynomial.eval x p) :=
  ⟨{(∅, {p})}, fun x => by simp [EvalRow]⟩

lemma isSemiAlg_neg_val {ι : Type*} (p : MvPolynomial ι ℝ) :
    IsSemiAlg (fun x : ι → ℝ => MvPolynomial.eval x p < 0) := by
  refine isSemiAlg_congr (fun x => ?_) (isSemiAlg_pos (-p))
  simp [map_neg]

lemma isSemiAlg_sign {ι : Type*} (p : MvPolynomial ι ℝ) (s : SignType) :
    IsSemiAlg (fun x : ι → ℝ => SignType.sign (MvPolynomial.eval x p) = s) := by
  cases s with
  | zero =>
    refine isSemiAlg_congr (fun x => ?_) (isSemiAlg_eq_zero p)
    exact sign_eq_zero_iff.symm
  | pos =>
    refine isSemiAlg_congr (fun x => ?_) (isSemiAlg_pos p)
    exact sign_eq_one_iff.symm
  | neg =>
    refine isSemiAlg_congr (fun x => ?_) (isSemiAlg_neg_val p)
    exact sign_eq_neg_one_iff.symm

lemma isSemiAlg_or {ι : Type*} {A B : (ι → ℝ) → Prop}
    (hA : IsSemiAlg A) (hB : IsSemiAlg B) : IsSemiAlg (fun x => A x ∨ B x) := by
  classical
  rcases hA with ⟨rA, hrA⟩
  rcases hB with ⟨rB, hrB⟩
  refine ⟨rA ∪ rB, fun x => ?_⟩
  dsimp only
  rw [hrA x, hrB x]
  constructor
  · rintro (⟨row, hmem, hev⟩ | ⟨row, hmem, hev⟩)
    · exact ⟨row, Finset.mem_union_left _ hmem, hev⟩
    · exact ⟨row, Finset.mem_union_right _ hmem, hev⟩
  · rintro ⟨row, hmem, hev⟩
    rcases Finset.mem_union.mp hmem with h | h
    · exact Or.inl ⟨row, h, hev⟩
    · exact Or.inr ⟨row, h, hev⟩

lemma isSemiAlg_and {ι : Type*} {A B : (ι → ℝ) → Prop}
    (hA : IsSemiAlg A) (hB : IsSemiAlg B) : IsSemiAlg (fun x => A x ∧ B x) := by
  classical
  rcases hA with ⟨rA, hrA⟩
  rcases hB with ⟨rB, hrB⟩
  refine ⟨(rA ×ˢ rB).image (fun ab => (ab.1.1 ∪ ab.2.1, ab.1.2 ∪ ab.2.2)), fun x => ?_⟩
  dsimp only
  rw [hrA x, hrB x]
  constructor
  · rintro ⟨⟨a, ha, heva⟩, ⟨b, hb, hevb⟩⟩
    refine ⟨(a.1 ∪ b.1, a.2 ∪ b.2),
      Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact heva.1 p hp
      · exact hevb.1 p hp
    · intro p hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact heva.2 p hp
      · exact hevb.2 p hp
  · rintro ⟨row, hmem, hev⟩
    rcases Finset.mem_image.mp hmem with ⟨⟨a, b⟩, hab, rfl⟩
    rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
    refine ⟨⟨a, ha, ?_, ?_⟩, ⟨b, hb, ?_, ?_⟩⟩
    · exact fun p hp => hev.1 p (Finset.mem_union_left _ hp)
    · exact fun p hp => hev.2 p (Finset.mem_union_left _ hp)
    · exact fun p hp => hev.1 p (Finset.mem_union_right _ hp)
    · exact fun p hp => hev.2 p (Finset.mem_union_right _ hp)

lemma isSemiAlg_finset_exists {ι α : Type*} (s : Finset α) (F : α → (ι → ℝ) → Prop)
    (hF : ∀ a ∈ s, IsSemiAlg (F a)) : IsSemiAlg (fun x => ∃ a ∈ s, F a x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact isSemiAlg_congr (fun _ => by simp) isSemiAlg_false
  | @insert a s _ ih =>
    have h1 : IsSemiAlg (F a) := hF a (Finset.mem_insert_self a s)
    have h2 : IsSemiAlg (fun x => ∃ b ∈ s, F b x) :=
      ih (fun b hb => hF b (Finset.mem_insert_of_mem hb))
    refine isSemiAlg_congr (fun x => ?_) (isSemiAlg_or h1 h2)
    simp

lemma isSemiAlg_finset_forall {ι α : Type*} (s : Finset α) (F : α → (ι → ℝ) → Prop)
    (hF : ∀ a ∈ s, IsSemiAlg (F a)) : IsSemiAlg (fun x => ∀ a ∈ s, F a x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact isSemiAlg_congr (fun _ => by simp) isSemiAlg_true
  | @insert a s _ ih =>
    have h1 : IsSemiAlg (F a) := hF a (Finset.mem_insert_self a s)
    have h2 : IsSemiAlg (fun x => ∀ b ∈ s, F b x) :=
      ih (fun b hb => hF b (Finset.mem_insert_of_mem hb))
    refine isSemiAlg_congr (fun x => ?_) (isSemiAlg_and h1 h2)
    simp

lemma isSemiAlg_fintype_exists {ι α : Type*} [Fintype α] (F : α → (ι → ℝ) → Prop)
    (hF : ∀ a : α, IsSemiAlg (F a)) : IsSemiAlg (fun x => ∃ a : α, F a x) := by
  refine isSemiAlg_congr (fun x => ?_) (isSemiAlg_finset_exists Finset.univ F (fun a _ => hF a))
  simp

lemma isSemiAlg_fintype_forall {ι α : Type*} [Fintype α] (F : α → (ι → ℝ) → Prop)
    (hF : ∀ a : α, IsSemiAlg (F a)) : IsSemiAlg (fun x => ∀ a : α, F a x) := by
  refine isSemiAlg_congr (fun x => ?_) (isSemiAlg_finset_forall Finset.univ F (fun a _ => hF a))
  simp

lemma isSemiAlg_ne_zero {ι : Type*} (p : MvPolynomial ι ℝ) :
    IsSemiAlg (fun x : ι → ℝ => MvPolynomial.eval x p ≠ 0) := by
  refine isSemiAlg_congr (fun x => ?_) (isSemiAlg_or (isSemiAlg_pos p) (isSemiAlg_neg_val p))
  exact or_comm.trans ne_iff_lt_or_gt.symm

lemma isSemiAlg_not_pos {ι : Type*} (p : MvPolynomial ι ℝ) :
    IsSemiAlg (fun x : ι → ℝ => ¬ (0 < MvPolynomial.eval x p)) := by
  refine isSemiAlg_congr (fun x => ?_) (isSemiAlg_or (isSemiAlg_eq_zero p) (isSemiAlg_neg_val p))
  constructor
  · intro h
    rcases h with h | h <;> linarith
  · intro h
    rcases lt_trichotomy (MvPolynomial.eval x p) 0 with hlt | heq | hgt
    · exact Or.inr hlt
    · exact Or.inl heq
    · exact absurd hgt h

lemma isSemiAlg_not {ι : Type*} {A : (ι → ℝ) → Prop} (hA : IsSemiAlg A) :
    IsSemiAlg (fun x => ¬ A x) := by
  rcases hA with ⟨rows, hrows⟩
  have hrew : ∀ x, ¬ A x ↔ ∀ row ∈ rows,
      (∃ p ∈ row.1, MvPolynomial.eval x p ≠ 0) ∨
      (∃ p ∈ row.2, ¬ (0 < MvPolynomial.eval x p)) := by
    intro x
    rw [hrows x]
    constructor
    · intro h row hrow
      by_cases h1 : ∀ p ∈ row.1, MvPolynomial.eval x p = 0
      · right
        by_contra hc
        apply h
        refine ⟨row, hrow, h1, fun p hp => ?_⟩
        by_contra hnp
        exact hc ⟨p, hp, hnp⟩
      · left
        by_contra hc
        apply h1
        intro p hp
        by_contra hne
        exact hc ⟨p, hp, hne⟩
    · intro h ⟨row, hrow, h1, h2⟩
      rcases h row hrow with ⟨p, hp, hne⟩ | ⟨p, hp, hnp⟩
      · exact hne (h1 p hp)
      · exact hnp (h2 p hp)
  refine isSemiAlg_congr (fun x => (hrew x).symm) ?_
  refine isSemiAlg_finset_forall rows _ (fun row _ => ?_)
  exact isSemiAlg_or
    (isSemiAlg_finset_exists row.1 _ (fun p _ => isSemiAlg_ne_zero p))
    (isSemiAlg_finset_exists row.2 _ (fun p _ => isSemiAlg_not_pos p))

lemma isSemiAlg_eval_hom {ι₁ ι₂ : Type*}
    (φ : MvPolynomial ι₁ ℝ →+* MvPolynomial ι₂ ℝ)
    (f : (ι₂ → ℝ) → (ι₁ → ℝ))
    (hφ : ∀ x p, MvPolynomial.eval x (φ p) = MvPolynomial.eval (f x) p)
    {S : (ι₁ → ℝ) → Prop} (hS : IsSemiAlg S) :
    IsSemiAlg (fun x : ι₂ → ℝ => S (f x)) := by
  classical
  rcases hS with ⟨rows, hrows⟩
  refine ⟨rows.image (fun row => (row.1.image φ, row.2.image φ)), fun x => ?_⟩
  dsimp only
  rw [hrows (f x)]
  constructor
  · rintro ⟨row, hrow, h1, h2⟩
    refine ⟨(row.1.image φ, row.2.image φ), Finset.mem_image.mpr ⟨row, hrow, rfl⟩, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      rw [hφ x p]
      exact h1 p hp
    · intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      rw [hφ x p]
      exact h2 p hp
  · rintro ⟨row', hrow', h1, h2⟩
    rcases Finset.mem_image.mp hrow' with ⟨row, hrow, rfl⟩
    refine ⟨row, hrow, ?_, ?_⟩
    · intro p hp
      rw [← hφ x p]
      exact h1 (φ p) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    · intro p hp
      rw [← hφ x p]
      exact h2 (φ p) (Finset.mem_image.mpr ⟨p, hp, rfl⟩)

lemma isSemiAlg_rename {ι₁ ι₂ : Type*} (k : ι₁ → ι₂) {S : (ι₁ → ℝ) → Prop}
    (hS : IsSemiAlg S) : IsSemiAlg (fun x : ι₂ → ℝ => S (x ∘ k)) :=
  isSemiAlg_eval_hom (MvPolynomial.rename k).toRingHom (fun x => x ∘ k)
    (fun x p => MvPolynomial.eval_rename k x p) hS

/-! ### Section 2: Truncation and Pseudo-Division over a Commutative Ring -/

noncomputable def truncPoly {R : Type*} [CommRing R] (p : Polynomial R) (d : ℕ) : Polynomial R :=
  ∑ k ∈ Finset.range (d + 1), Polynomial.monomial k (p.coeff k)

lemma coeff_truncPoly {R : Type*} [CommRing R] (p : Polynomial R) (d k : ℕ) :
    (truncPoly p d).coeff k = if k ≤ d then p.coeff k else 0 := by
  unfold truncPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hk : k ≤ d
  · rw [if_pos hk, Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; simp [hbk]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hnot
  · rw [if_neg hk]
    apply Finset.sum_eq_zero
    intro b hb
    have hbk : b ≠ k := by
      have := Finset.mem_range.mp hb
      omega
    simp [hbk]

lemma natDegree_truncPoly_le {R : Type*} [CommRing R] (p : Polynomial R) (d : ℕ) :
    (truncPoly p d).natDegree ≤ d := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [coeff_truncPoly, if_neg (by omega)]

lemma map_truncPoly_eq_of_natDegree_le {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (p : Polynomial R) (d : ℕ) (hd : (p.map f).natDegree ≤ d) :
    (truncPoly p d).map f = p.map f := by
  ext k
  rw [Polynomial.coeff_map, coeff_truncPoly, Polynomial.coeff_map]
  by_cases hk : k ≤ d
  · simp [hk]
  · rw [if_neg hk, map_zero]
    symm
    have := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hd (Nat.lt_of_not_le hk))
    simpa [Polynomial.coeff_map] using this

noncomputable def premAux {R : Type*} [CommRing R] (b : Polynomial R) (d : ℕ) :
    ℕ → Polynomial R → Polynomial R
  | 0, a => a
  | n + 1, a =>
      if n + 1 < d then a
      else
        let c := b.coeff d
        let a' := Polynomial.C (c ^ 2) * a -
          Polynomial.monomial (n + 1 - d) (c * a.coeff (n + 1)) * b
        premAux b d n a'

lemma premAux_step_deg {R : Type*} [CommRing R] (b : Polynomial R) (d n : ℕ)
    (hb : b.natDegree ≤ d) (hge : d ≤ n + 1) (a : Polynomial R) (ha : a.natDegree ≤ n + 1) :
    (Polynomial.C (b.coeff d ^ 2) * a -
      Polynomial.monomial (n + 1 - d) (b.coeff d * a.coeff (n + 1)) * b).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  have hm_eq : m = (m - (n + 1 - d)) + (n + 1 - d) := by omega
  rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
  conv_lhs => rhs; rw [hm_eq]
  rw [Polynomial.coeff_monomial_mul]
  by_cases hmeq : m = n + 1
  · subst hmeq
    have hsub : n + 1 - (n + 1 - d) = d := by omega
    rw [hsub]
    ring
  · have hmgt : n + 1 < m := by omega
    have ha0 : a.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ha hmgt)
    have hsub : d < m - (n + 1 - d) := by omega
    have hb0 : b.coeff (m - (n + 1 - d)) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hb hsub)
    rw [ha0, mul_zero, hb0, mul_zero, sub_zero]

lemma premAux_natDegree_lt {R : Type*} [CommRing R] (b : Polynomial R) (d : ℕ)
    (hd : 1 ≤ d) (hb : b.natDegree ≤ d) :
    ∀ (n : ℕ) (a : Polynomial R), a.natDegree ≤ n → (premAux b d n a).natDegree < d
  | 0, a, ha => by
    simp only [premAux]
    omega
  | n + 1, a, ha => by
    unfold premAux
    split_ifs with hlt
    · exact lt_of_le_of_lt ha hlt
    · exact premAux_natDegree_lt b d hd hb n _
        (premAux_step_deg b d n hb (Nat.le_of_not_lt hlt) a ha)

lemma premAux_spec {R : Type*} [CommRing R] (b : Polynomial R) (d : ℕ)
    (hd : 1 ≤ d) (hb : b.natDegree ≤ d) :
    ∀ (n : ℕ) (a : Polynomial R), a.natDegree ≤ n →
      ∃ (k : ℕ) (Q : Polynomial R),
        Polynomial.C ((b.coeff d) ^ 2) ^ k * a = b * Q + premAux b d n a
  | 0, a, _ => ⟨0, 0, by simp [premAux]⟩
  | n + 1, a, ha => by
    unfold premAux
    split_ifs with hlt
    · exact ⟨0, 0, by simp⟩
    · have ha'deg := premAux_step_deg b d n hb (Nat.le_of_not_lt hlt) a ha
      rcases premAux_spec b d hd hb n _ ha'deg with ⟨k, Q, hQ⟩
      refine ⟨k + 1,
        Polynomial.C (b.coeff d ^ 2) ^ k *
          Polynomial.monomial (n + 1 - d) (b.coeff d * a.coeff (n + 1)) + Q, ?_⟩
      have hlin : Polynomial.C (b.coeff d ^ 2) ^ (k + 1) * a =
          Polynomial.C (b.coeff d ^ 2) ^ k *
            (Polynomial.C (b.coeff d ^ 2) * a -
              Polynomial.monomial (n + 1 - d) (b.coeff d * a.coeff (n + 1)) * b) +
          b * (Polynomial.C (b.coeff d ^ 2) ^ k *
            Polynomial.monomial (n + 1 - d) (b.coeff d * a.coeff (n + 1))) := by
        ring
      rw [hlin, hQ]
      ring

noncomputable def premFormal {R : Type*} [CommRing R] (a b : Polynomial R) (d : ℕ) : Polynomial R :=
  premAux b d a.natDegree a

lemma premFormal_natDegree_lt {R : Type*} [CommRing R] (a b : Polynomial R) (d : ℕ)
    (hd : 1 ≤ d) (hb : b.natDegree ≤ d) :
    (premFormal a b d).natDegree < d :=
  premAux_natDegree_lt b d hd hb a.natDegree a le_rfl

lemma premFormal_spec {R : Type*} [CommRing R] (a b : Polynomial R) (d : ℕ)
    (hd : 1 ≤ d) (hb : b.natDegree ≤ d) :
    ∃ (k : ℕ) (Q : Polynomial R),
      Polynomial.C ((b.coeff d) ^ 2) ^ k * a = b * Q + premFormal a b d :=
  premAux_spec b d hd hb a.natDegree a le_rfl

lemma sign_mul_pos {c x : ℝ} (hc : 0 < c) :
    SignType.sign (c * x) = SignType.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [sign_neg (mul_neg_of_pos_of_neg hc hx), sign_neg hx]
  · simp
  · rw [sign_pos (mul_pos hc hx), sign_pos hx]

lemma sign_eval_eq_sign_premFormal {R : Type*} [CommRing R] (f : R →+* ℝ)
    (a b : Polynomial R) (d : ℕ) (hd : 1 ≤ d) (hb : b.natDegree ≤ d)
    (hc : f (b.coeff d) ≠ 0) (t : ℝ) (ht : (b.map f).eval t = 0) :
    SignType.sign ((a.map f).eval t) = SignType.sign (((premFormal a b d).map f).eval t) := by
  rcases premFormal_spec a b d hd hb with ⟨k, Q, hQ⟩
  have hmap := congrArg (fun p : Polynomial R => (p.map f).eval t) hQ
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_add,
    map_pow, ht, zero_mul, zero_add] at hmap
  have hpos : 0 < (f (b.coeff d) ^ 2) ^ k := pow_pos (sq_pos_of_ne_zero hc) k
  rw [← sign_mul_pos hpos, hmap]

/-! ### Section 3: Univariate Sign Tables, Sample Points, and Compression -/

noncomputable def vec {α : Type*} (g : α → Polynomial ℝ) (t : ℝ) : α → SignType :=
  fun i => SignType.sign ((g i).eval t)

noncomputable def rootFinset {α : Type*} [Fintype α] (g : α → Polynomial ℝ) : Finset ℝ :=
  Finset.univ.biUnion (fun i => (g i).roots.toFinset)

lemma mem_rootFinset_iff {α : Type*} [Fintype α] (g : α → Polynomial ℝ) (r : ℝ) :
    r ∈ rootFinset g ↔ ∃ i : α, g i ≠ 0 ∧ (g i).eval r = 0 := by
  simp only [rootFinset, Finset.mem_biUnion, Finset.mem_univ, true_and, Multiset.mem_toFinset]
  constructor
  · rintro ⟨i, hi⟩
    have hne : g i ≠ 0 := by
      intro hz
      rw [hz, Polynomial.roots_zero] at hi
      exact Multiset.notMem_zero r hi
    exact ⟨i, hne, (Polynomial.mem_roots hne).mp hi⟩
  · rintro ⟨i, hne, hr⟩
    exact ⟨i, (Polynomial.mem_roots hne).mpr hr⟩

lemma card_rootFinset_le {α : Type*} [Fintype α] (g : α → Polynomial ℝ) :
    (rootFinset g).card ≤ ∑ i : α, (g i).natDegree := by
  calc (rootFinset g).card
      ≤ ∑ i : α, ((g i).roots.toFinset).card := Finset.card_biUnion_le
    _ ≤ ∑ i : α, (g i).roots.card := Finset.sum_le_sum (fun i _ => Multiset.toFinset_card_le _)
    _ ≤ ∑ i : α, (g i).natDegree := Finset.sum_le_sum (fun i _ => Polynomial.card_roots' (g i))

noncomputable def samplePointsAux : ℝ → List ℝ → List ℝ
  | a, [] => [a, a + 1]
  | a, b :: rest => a :: ((a + b) / 2) :: samplePointsAux b rest

noncomputable def samplePoints : List ℝ → List ℝ
  | [] => [0]
  | a :: rest => (a - 1) :: samplePointsAux a rest

lemma samplePointsAux_length (a : ℝ) : ∀ rest : List ℝ,
    (samplePointsAux a rest).length = 2 * rest.length + 2
  | [] => rfl
  | b :: rest => by
    simp only [samplePointsAux, List.length_cons, samplePointsAux_length b rest]
    omega

lemma samplePoints_length : ∀ L : List ℝ, (samplePoints L).length = 2 * L.length + 1
  | [] => rfl
  | a :: rest => by
    simp only [samplePoints, List.length_cons, samplePointsAux_length a rest]
    omega

lemma mem_samplePointsAux_of_mem (x : ℝ) :
    ∀ (a : ℝ) (rest : List ℝ), x ∈ a :: rest → x ∈ samplePointsAux a rest
  | a, [], hx => by
    simp only [List.mem_singleton] at hx
    subst hx
    simp [samplePointsAux]
  | a, b :: rest, hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · simp [samplePointsAux]
    · simp only [samplePointsAux, List.mem_cons]
      right; right
      exact mem_samplePointsAux_of_mem x b rest hx'

lemma mem_samplePoints_of_mem {x : ℝ} : ∀ {L : List ℝ}, x ∈ L → x ∈ samplePoints L
  | [], hx => absurd hx List.not_mem_nil
  | a :: rest, hx => by
    simp only [samplePoints, List.mem_cons]
    right
    exact mem_samplePointsAux_of_mem x a rest hx

noncomputable def sampleSigns {α : Type*} (g : α → Polynomial ℝ) (L : List ℝ) :
    List (α → SignType) :=
  (samplePoints L).map (vec g)

noncomputable def signSeq {α : Type*} [Fintype α] (g : α → Polynomial ℝ) :
    List (α → SignType) :=
  sampleSigns g ((rootFinset g).sort (· ≤ ·))

lemma signSeq_length {α : Type*} [Fintype α] (g : α → Polynomial ℝ) :
    (signSeq g).length = 2 * (rootFinset g).card + 1 := by
  simp only [signSeq, sampleSigns, List.length_map, samplePoints_length, Finset.length_sort]

def compress {γ : Type*} [DecidableEq γ] : List γ → List γ
  | [] => []
  | [a] => [a]
  | a :: b :: t => if a = b then compress (b :: t) else a :: compress (b :: t)

lemma compress_head? {γ : Type*} [DecidableEq γ] : ∀ (a : γ) (L : List γ),
    (compress (a :: L)).head? = some a
  | a, [] => rfl
  | a, b :: t => by
    simp only [compress]
    split_ifs with hab
    · subst hab; exact compress_head? a t
    · rfl

lemma compress_cons_char {γ : Type*} [DecidableEq γ] (x : γ) :
    ∀ L : List γ, compress (x :: L) = match compress L with
      | [] => [x]
      | b :: t => if x = b then b :: t else x :: b :: t
  | [] => rfl
  | [y] => by simp [compress]
  | y :: z :: rest => by
    by_cases hyz : y = z
    · subst hyz
      have hhead := compress_head? y rest
      cases hcomp : compress (y :: rest) with
      | nil => rw [hcomp] at hhead; cases hhead
      | cons b t =>
        rw [hcomp] at hhead
        have hby : b = y := Option.some.inj hhead
        subst hby
        simp [compress, hcomp]
    · have hhead := compress_head? z rest
      cases hcomp : compress (z :: rest) with
      | nil => rw [hcomp] at hhead; cases hhead
      | cons b t =>
        simp [compress, hyz, hcomp]

lemma compress_cons_eq_of_eq {γ : Type*} [DecidableEq γ] (a : γ) {L₁ L₂ : List γ}
    (h : compress L₁ = compress L₂) : compress (a :: L₁) = compress (a :: L₂) := by
  rw [compress_cons_char a L₁, compress_cons_char a L₂, h]

lemma mem_compress_iff {γ : Type*} [DecidableEq γ] (x : γ) :
    ∀ L : List γ, x ∈ compress L ↔ x ∈ L
  | [] => by simp [compress]
  | [a] => by simp [compress]
  | a :: b :: t => by
    simp only [compress]
    split_ifs with hab
    · subst hab
      rw [mem_compress_iff x (a :: t)]
      simp
    · simp only [List.mem_cons, mem_compress_iff x (b :: t)]

lemma compress_dup {γ : Type*} [DecidableEq γ] (a : γ) (L : List γ) :
    compress (a :: a :: L) = compress (a :: L) := by
  simp [compress]

lemma compress_triple {γ : Type*} [DecidableEq γ] (a : γ) (L : List γ) :
    compress (a :: a :: a :: L) = compress (a :: L) := by
  rw [compress_dup, compress_dup]

lemma compress_eq_self_of_isChain {γ : Type*} [DecidableEq γ] :
    ∀ L : List γ, L.IsChain (· ≠ ·) → compress L = L
  | [], _ => rfl
  | [a], _ => rfl
  | a :: b :: t, h => by
    rw [List.isChain_cons_cons] at h
    simp only [compress, h.1, ite_false]
    rw [compress_eq_self_of_isChain (b :: t) h.2]

lemma sign_eval_eq_of_no_root (q : Polynomial ℝ) {t₁ t₂ : ℝ}
    (h : ∀ r, min t₁ t₂ ≤ r → r ≤ max t₁ t₂ → q.eval r ≠ 0) :
    SignType.sign (q.eval t₁) = SignType.sign (q.eval t₂) := by
  have haux : ∀ u v : ℝ, u ≤ v → (∀ r, u ≤ r → r ≤ v → q.eval r ≠ 0) →
      SignType.sign (q.eval u) = SignType.sign (q.eval v) := by
    intro u v huv hno
    have hu : q.eval u ≠ 0 := hno u le_rfl huv
    have hv : q.eval v ≠ 0 := hno v huv le_rfl
    rcases lt_or_gt_of_ne hu with hu' | hu' <;> rcases lt_or_gt_of_ne hv with hv' | hv'
    · rw [sign_neg hu', sign_neg hv']
    · exfalso
      have h0 : (0 : ℝ) ∈ Set.Icc (q.eval u) (q.eval v) := ⟨hu'.le, hv'.le⟩
      rcases intermediate_value_Icc huv q.continuous.continuousOn h0 with ⟨r, ⟨hru, hrv⟩, hr0⟩
      exact hno r hru hrv hr0
    · exfalso
      have h0 : (0 : ℝ) ∈ Set.Icc (q.eval v) (q.eval u) := ⟨hv'.le, hu'.le⟩
      rcases intermediate_value_Icc' huv q.continuous.continuousOn h0 with ⟨r, ⟨hru, hrv⟩, hr0⟩
      exact hno r hru hrv hr0
    · rw [sign_pos hu', sign_pos hv']
  rcases le_total t₁ t₂ with hle | hle
  · exact haux t₁ t₂ hle (by simpa [min_eq_left hle, max_eq_right hle] using h)
  · exact (haux t₂ t₁ hle (by simpa [min_eq_right hle, max_eq_left hle] using h)).symm

lemma vec_eq_of_no_root {α : Type*} [Fintype α] (g : α → Polynomial ℝ) {t₁ t₂ : ℝ}
    (h : ∀ r ∈ rootFinset g, ¬ (min t₁ t₂ ≤ r ∧ r ≤ max t₁ t₂)) :
    vec g t₁ = vec g t₂ := by
  ext i
  by_cases hi : g i = 0
  · simp [vec, hi]
  · refine sign_eval_eq_of_no_root (g i) (fun r hr1 hr2 hr0 => ?_)
    exact h r ((mem_rootFinset_iff g r).mpr ⟨i, hi, hr0⟩) ⟨hr1, hr2⟩

lemma sort_pairwise_lt (S : Finset ℝ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle := S.pairwise_sort (· ≤ ·)
  have hnd := S.sort_nodup (· ≤ ·)
  refine List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
    lt_of_le_of_ne (List.pairwise_iff_getElem.mp hle i j hi hj hij) (fun heq => ?_)
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  have hfin : (⟨i, hi⟩ : Fin (S.sort (· ≤ ·)).length) = ⟨j, hj⟩ := hinj heq
  exact Nat.ne_of_lt hij (congrArg Fin.val hfin)

lemma pairwise_lt_eq_of_mem_iff {L₁ L₂ : List ℝ}
    (h₁ : L₁.Pairwise (· < ·)) (h₂ : L₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons b t =>
      have := (hmem b).mpr (List.mem_cons_self ..)
      simp at this
  | cons a t₁ ih =>
    cases L₂ with
    | nil =>
      have := (hmem a).mp (List.mem_cons_self ..)
      simp at this
    | cons b t₂ =>
      have ha_in : a ∈ b :: t₂ := (hmem a).mp (List.mem_cons_self ..)
      have hb_in : b ∈ a :: t₁ := (hmem b).mpr (List.mem_cons_self ..)
      have hab : a = b := by
        rcases List.mem_cons.mp ha_in with rfl | ha'
        · rfl
        · rcases List.mem_cons.mp hb_in with rfl | hb'
          · rfl
          · have h1 := (List.pairwise_cons.mp h₁).1 b hb'
            have h2 := (List.pairwise_cons.mp h₂).1 a ha'
            linarith
      subst hab
      congr 1
      refine ih (List.pairwise_cons.mp h₁).2 (List.pairwise_cons.mp h₂).2 (fun x => ?_)
      constructor
      · intro hx
        have hxne : x ≠ a := ne_of_gt ((List.pairwise_cons.mp h₁).1 x hx)
        rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx)) with rfl | h
        · exact absurd rfl hxne
        · exact h
      · intro hx
        have hxne : x ≠ a := ne_of_gt ((List.pairwise_cons.mp h₂).1 x hx)
        rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx)) with rfl | h
        · exact absurd rfl hxne
        · exact h

noncomputable def insertSorted (u : ℝ) : List ℝ → List ℝ
  | [] => [u]
  | a :: rest => if u < a then u :: a :: rest else a :: insertSorted u rest

lemma mem_insertSorted (u x : ℝ) : ∀ L : List ℝ, x ∈ insertSorted u L ↔ x = u ∨ x ∈ L
  | [] => by simp [insertSorted]
  | a :: rest => by
    simp only [insertSorted]
    split_ifs
    · simp
    · simp only [List.mem_cons, mem_insertSorted u x rest]
      tauto

lemma pairwise_insertSorted (u : ℝ) : ∀ L : List ℝ, L.Pairwise (· < ·) → u ∉ L →
    (insertSorted u L).Pairwise (· < ·)
  | [], _, _ => by simp [insertSorted]
  | a :: rest, hL, hu => by
    have hcons := List.pairwise_cons.mp hL
    have hua : u ≠ a := fun h => hu (h ▸ List.mem_cons_self ..)
    have hurest : u ∉ rest := fun h => hu (List.mem_cons_of_mem a h)
    simp only [insertSorted]
    split_ifs with hlt
    · refine List.pairwise_cons.mpr ⟨fun x hx => ?_, hL⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hlt
      · exact lt_trans hlt (hcons.1 x hx)
    · have hagtu : a < u := lt_of_le_of_ne (le_of_not_gt hlt) hua.symm
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_, pairwise_insertSorted u rest hcons.2 hurest⟩
      rcases (mem_insertSorted u x rest).mp hx with rfl | hx
      · exact hagtu
      · exact hcons.1 x hx

lemma compress_samplePointsAux_insertSorted {α : Type*} [Fintype α] [DecidableEq α]
    (g : α → Polynomial ℝ) (u : ℝ) :
    ∀ (a : ℝ) (rest : List ℝ),
      (a :: rest).Pairwise (· < ·) → a < u → u ∉ rest →
      (∀ r ∈ rootFinset g, a < r → r ∈ rest) →
      compress ((samplePointsAux a (insertSorted u rest)).map (vec g)) =
        compress ((samplePointsAux a rest).map (vec g))
  | a, [], _, hau, _, hroots => by
    simp only [insertSorted, samplePointsAux, List.map_cons, List.map_nil]
    have hno : ∀ s₁ s₂ : ℝ, a < s₁ → a < s₂ → vec g s₁ = vec g s₂ := by
      intro s₁ s₂ hs₁ hs₂
      refine vec_eq_of_no_root g (fun r hr ⟨hmin, _⟩ => ?_)
      have har : a < r := lt_of_lt_of_le (lt_min hs₁ hs₂) hmin
      exact List.not_mem_nil (hroots r hr har)
    have h1 : vec g ((a + u) / 2) = vec g (a + 1) := hno _ _ (by linarith) (by linarith)
    have h2 : vec g u = vec g (a + 1) := hno _ _ hau (by linarith)
    have h3 : vec g (u + 1) = vec g (a + 1) := hno _ _ (by linarith) (by linarith)
    rw [h1, h2, h3]
    exact compress_cons_eq_of_eq (vec g a) (compress_triple (vec g (a + 1)) [])
  | a, b :: rest', hpair, hau, hu_not, hroots => by
    have hcons := List.pairwise_cons.mp hpair
    have hab : a < b := hcons.1 b (List.mem_cons_self ..)
    have hub_ne : u ≠ b := fun h => hu_not (h ▸ List.mem_cons_self ..)
    have hurest' : u ∉ rest' := fun h => hu_not (List.mem_cons_of_mem b h)
    simp only [insertSorted]
    split_ifs with hub
    · simp only [samplePointsAux, List.map_cons]
      have hno : ∀ s₁ s₂ : ℝ, a < s₁ → s₁ < b → a < s₂ → s₂ < b → vec g s₁ = vec g s₂ := by
        intro s₁ s₂ h1a h1b h2a h2b
        refine vec_eq_of_no_root g (fun r hr ⟨hmin, hmax⟩ => ?_)
        have har : a < r := lt_of_lt_of_le (lt_min h1a h2a) hmin
        have hrb : r < b := lt_of_le_of_lt hmax (max_lt h1b h2b)
        rcases List.mem_cons.mp (hroots r hr har) with rfl | hr''
        · linarith
        · have hbr : b < r := (List.pairwise_cons.mp hcons.2).1 r hr''
          linarith
      have h1 : vec g ((a + u) / 2) = vec g ((a + b) / 2) :=
        hno _ _ (by linarith) (by linarith) (by linarith) (by linarith)
      have h2 : vec g u = vec g ((a + b) / 2) :=
        hno _ _ hau hub (by linarith) (by linarith)
      have h3 : vec g ((u + b) / 2) = vec g ((a + b) / 2) :=
        hno _ _ (by linarith) (by linarith) (by linarith) (by linarith)
      rw [h1, h2, h3]
      exact compress_cons_eq_of_eq (vec g a) (compress_triple _ _)
    · have hbu : b < u := lt_of_le_of_ne (le_of_not_gt hub) hub_ne.symm
      simp only [samplePointsAux, List.map_cons]
      have ih := compress_samplePointsAux_insertSorted g u b rest' hcons.2 hbu hurest' (fun r hr hbr => by
        rcases List.mem_cons.mp (hroots r hr (lt_trans hab hbr)) with rfl | hr''
        · linarith
        · exact hr'')
      exact compress_cons_eq_of_eq (vec g a) (compress_cons_eq_of_eq (vec g ((a + b) / 2)) ih)

lemma compress_sampleSigns_insertSorted {α : Type*} [Fintype α] [DecidableEq α]
    (g : α → Polynomial ℝ) (u : ℝ) :
    ∀ (M : List ℝ), M.Pairwise (· < ·) → u ∉ M → (∀ r ∈ rootFinset g, r ∈ M) →
      compress (sampleSigns g (insertSorted u M)) = compress (sampleSigns g M)
  | [], _, _, hroots => by
    simp only [insertSorted, sampleSigns, samplePoints, samplePointsAux, List.map_cons, List.map_nil]
    have hno : ∀ s₁ s₂ : ℝ, vec g s₁ = vec g s₂ := fun s₁ s₂ =>
      vec_eq_of_no_root g (fun r hr _ => List.not_mem_nil (hroots r hr))
    rw [hno (u - 1) 0, hno u 0, hno (u + 1) 0]
    exact compress_triple (vec g 0) []
  | a :: rest, hpair, hu_not, hroots => by
    have hcons := List.pairwise_cons.mp hpair
    have hua_ne : u ≠ a := fun h => hu_not (h ▸ List.mem_cons_self ..)
    have hurest : u ∉ rest := fun h => hu_not (List.mem_cons_of_mem a h)
    simp only [insertSorted]
    split_ifs with hua
    · simp only [sampleSigns, samplePoints, samplePointsAux, List.map_cons]
      have hno : ∀ s₁ s₂ : ℝ, s₁ < a → s₂ < a → vec g s₁ = vec g s₂ := by
        intro s₁ s₂ h1 h2
        refine vec_eq_of_no_root g (fun r hr ⟨_, hmax⟩ => ?_)
        have hra : r < a := lt_of_le_of_lt hmax (max_lt h1 h2)
        rcases List.mem_cons.mp (hroots r hr) with rfl | hr'
        · linarith
        · have har : a < r := hcons.1 r hr'
          linarith
      have h1 : vec g (u - 1) = vec g (a - 1) := hno _ _ (by linarith) (by linarith)
      have h2 : vec g u = vec g (a - 1) := hno _ _ hua (by linarith)
      have h3 : vec g ((u + a) / 2) = vec g (a - 1) := hno _ _ (by linarith) (by linarith)
      rw [h1, h2, h3]
      exact compress_triple (vec g (a - 1)) _
    · have hau : a < u := lt_of_le_of_ne (le_of_not_gt hua) hua_ne.symm
      simp only [sampleSigns, samplePoints, List.map_cons]
      refine compress_cons_eq_of_eq (vec g (a - 1)) ?_
      refine compress_samplePointsAux_insertSorted g u a rest hpair hau hurest (fun r hr har => ?_)
      rcases List.mem_cons.mp (hroots r hr) with rfl | hr'
      · linarith
      · exact hr'

lemma vec_ne_of_mem_not_mem {α : Type*} [Fintype α] (g : α → Polynomial ℝ)
    {r s : ℝ} (hr : r ∈ rootFinset g) (hs : s ∉ rootFinset g) : vec g r ≠ vec g s := by
  rcases (mem_rootFinset_iff g r).mp hr with ⟨i, hne, hev⟩
  intro heq
  have hi := congrFun heq i
  simp only [vec, hev, sign_zero] at hi
  have hs0 : (g i).eval s = 0 := sign_eq_zero_iff.mp hi.symm
  exact hs ((mem_rootFinset_iff g s).mpr ⟨i, hne, hs0⟩)

lemma samplePointsAux_isChain_ne {α : Type*} [Fintype α] (g : α → Polynomial ℝ) :
    ∀ (a : ℝ) (rest : List ℝ),
      (a :: rest).Pairwise (· < ·) →
      (∀ x ∈ a :: rest, x ∈ rootFinset g) →
      (∀ r ∈ rootFinset g, a ≤ r → r ∈ a :: rest) →
      ((samplePointsAux a rest).map (vec g)).IsChain (· ≠ ·)
  | a, [], _, hsub, hcov => by
    simp only [samplePointsAux, List.map_cons, List.map_nil, List.isChain_cons_cons,
      List.isChain_singleton, and_true]
    have ha : a ∈ rootFinset g := hsub a (List.mem_cons_self ..)
    have ha1 : a + 1 ∉ rootFinset g := by
      intro hmem
      have := hcov (a + 1) hmem (by linarith)
      simp only [List.mem_singleton] at this
      linarith
    exact vec_ne_of_mem_not_mem g ha ha1
  | a, b :: rest', hpair, hsub, hcov => by
    have hcons := List.pairwise_cons.mp hpair
    have hab : a < b := hcons.1 b (List.mem_cons_self ..)
    have ha : a ∈ rootFinset g := hsub a (List.mem_cons_self ..)
    have hb : b ∈ rootFinset g := hsub b (List.mem_cons_of_mem a (List.mem_cons_self ..))
    have hm : (a + b) / 2 ∉ rootFinset g := by
      intro hmem
      rcases List.mem_cons.mp (hcov _ hmem (by linarith)) with heq | hmem'
      · linarith
      · rcases List.mem_cons.mp hmem' with heq | hmem''
        · linarith
        · have := (List.pairwise_cons.mp hcons.2).1 _ hmem''
          linarith
    have ih := samplePointsAux_isChain_ne g b rest' hcons.2
      (fun x hx => hsub x (List.mem_cons_of_mem a hx))
      (fun r hr hbr => by
        rcases List.mem_cons.mp (hcov r hr (le_trans hab.le hbr)) with rfl | hr'
        · linarith
        · exact hr')
    have hhead : ∃ tl, (samplePointsAux b rest').map (vec g) = vec g b :: tl := by
      cases rest' <;> simp [samplePointsAux]
    rcases hhead with ⟨tl, htl⟩
    simp only [samplePointsAux, List.map_cons]
    rw [htl] at ih ⊢
    rw [List.isChain_cons_cons, List.isChain_cons_cons]
    exact ⟨vec_ne_of_mem_not_mem g ha hm, (vec_ne_of_mem_not_mem g hb hm).symm, ih⟩

lemma signSeq_isChain_ne {α : Type*} [Fintype α] (g : α → Polynomial ℝ) :
    (signSeq g).IsChain (· ≠ ·) := by
  unfold signSeq sampleSigns
  have hpair := sort_pairwise_lt (rootFinset g)
  have hmem : ∀ x, x ∈ (rootFinset g).sort (· ≤ ·) ↔ x ∈ rootFinset g :=
    fun x => Finset.mem_sort (· ≤ ·)
  cases hL : (rootFinset g).sort (· ≤ ·) with
  | nil => simp [samplePoints]
  | cons a rest =>
    rw [hL] at hpair hmem
    have hcons := List.pairwise_cons.mp hpair
    have ha : a ∈ rootFinset g := (hmem a).mp (List.mem_cons_self ..)
    have ha1 : a - 1 ∉ rootFinset g := by
      intro h
      rcases List.mem_cons.mp ((hmem (a - 1)).mpr h) with heq | h'
      · linarith
      · have := hcons.1 (a - 1) h'
        linarith
    have htail := samplePointsAux_isChain_ne g a rest hpair
      (fun x hx => (hmem x).mp hx) (fun r hr _ => (hmem r).mpr hr)
    have hhead : ∃ tl, (samplePointsAux a rest).map (vec g) = vec g a :: tl := by
      cases rest <;> simp [samplePointsAux]
    rcases hhead with ⟨tl, htl⟩
    simp only [samplePoints, List.map_cons]
    rw [htl] at htail ⊢
    rw [List.isChain_cons_cons]
    exact ⟨(vec_ne_of_mem_not_mem g ha ha1).symm, htail⟩

lemma compress_sampleSigns_eq_signSeq {α : Type*} [Fintype α] [DecidableEq α]
    (g : α → Polynomial ℝ) (S : Finset ℝ) (hS : rootFinset g ⊆ S) :
    compress (sampleSigns g (S.sort (· ≤ ·))) = signSeq g := by
  classical
  have hdecomp : S = (S \ rootFinset g) ∪ rootFinset g := (Finset.sdiff_union_of_subset hS).symm
  rw [hdecomp]
  suffices h : ∀ T : Finset ℝ,
      compress (sampleSigns g ((T ∪ rootFinset g).sort (· ≤ ·))) = signSeq g by
    exact h (S \ rootFinset g)
  intro T
  induction T using Finset.induction with
  | empty =>
    rw [Finset.empty_union]
    exact compress_eq_self_of_isChain (signSeq g) (signSeq_isChain_ne g)
  | @insert u T' hu ih =>
    by_cases hu' : u ∈ T' ∪ rootFinset g
    · have : insert u T' ∪ rootFinset g = T' ∪ rootFinset g := by
        rw [Finset.insert_union, Finset.insert_eq_of_mem hu']
      rw [this]
      exact ih
    · rw [Finset.insert_union]
      set U := T' ∪ rootFinset g
      have hsort : (insert u U).sort (· ≤ ·) = insertSorted u (U.sort (· ≤ ·)) := by
        refine pairwise_lt_eq_of_mem_iff (sort_pairwise_lt _)
          (pairwise_insertSorted u (U.sort (· ≤ ·)) (sort_pairwise_lt U) (by simpa [Finset.mem_sort] using hu'))
          (fun x => ?_)
        rw [Finset.mem_sort, Finset.mem_insert, mem_insertSorted, Finset.mem_sort]
      rw [hsort]
      rw [compress_sampleSigns_insertSorted g u (U.sort (· ≤ ·)) (sort_pairwise_lt U)
        (by simpa [Finset.mem_sort] using hu')
        (fun r hr => (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_union_right T' hr))]
      exact ih

lemma vec_mem_signSeq {α : Type*} [Fintype α] [DecidableEq α]
    (g : α → Polynomial ℝ) (t : ℝ) : vec g t ∈ signSeq g := by
  classical
  let S := insert t (rootFinset g)
  have htS : t ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_insert_self t _)
  have hmem : vec g t ∈ sampleSigns g (S.sort (· ≤ ·)) :=
    List.mem_map.mpr ⟨t, mem_samplePoints_of_mem htS, rfl⟩
  rw [← compress_sampleSigns_eq_signSeq g S (Finset.subset_insert t _)]
  exact (mem_compress_iff (vec g t) _).mpr hmem

lemma exists_vec_eq_of_mem_signSeq {α : Type*} [Fintype α]
    (g : α → Polynomial ℝ) {v : α → SignType} (hv : v ∈ signSeq g) :
    ∃ t : ℝ, vec g t = v := by
  rcases List.mem_map.mp hv with ⟨t, _, ht⟩
  exact ⟨t, ht⟩

/-! ### Section 4: Real Analysis Interval Behavior and Combinatorial Lifting -/

def negInfSign (d : ℕ) (s : SignType) : SignType :=
  if Even d then s else -s

lemma exists_gt_eval_gt (p : Polynomial ℝ) (hd : 1 ≤ p.natDegree)
    (hlc : SignType.sign p.leadingCoeff = 1) (B M : ℝ) :
    ∃ t > B, M < p.eval t := by
  have hdeg : 0 < p.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
  have hpos : 0 < p.leadingCoeff := sign_eq_one_iff.mp hlc
  have htend := p.tendsto_atTop_of_leadingCoeff_nonneg hdeg hpos.le
  rcases Filter.Eventually.exists_forall_of_atTop (htend.eventually_gt_atTop M) with ⟨N, hN⟩
  exact ⟨max B N + 1, by linarith [le_max_left B N], hN _ (by linarith [le_max_right B N])⟩

lemma exists_gt_eval_lt (p : Polynomial ℝ) (hd : 1 ≤ p.natDegree)
    (hlc : SignType.sign p.leadingCoeff = -1) (B M : ℝ) :
    ∃ t > B, p.eval t < M := by
  have hdeg : 0 < p.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (by omega)
  have hneg : p.leadingCoeff < 0 := sign_eq_neg_one_iff.mp hlc
  have htend := p.tendsto_atBot_of_leadingCoeff_nonpos hdeg hneg.le
  rcases Filter.Eventually.exists_forall_of_atTop (htend.eventually_lt_atBot M) with ⟨N, hN⟩
  exact ⟨max B N + 1, by linarith [le_max_left B N], hN _ (by linarith [le_max_right B N])⟩

lemma comp_neg_X_leadingCoeff (p : Polynomial ℝ) :
    (p.comp (-Polynomial.X)).leadingCoeff = (-1 : ℝ) ^ p.natDegree * p.leadingCoeff := by
  have hdeg : (p.comp (-Polynomial.X)).natDegree = p.natDegree := by
    simp [Polynomial.natDegree_comp]
  rw [Polynomial.leadingCoeff, hdeg]
  have : (p.comp (-Polynomial.X)).coeff p.natDegree =
      (-1 : ℝ) ^ p.natDegree * p.leadingCoeff := by
    rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single p.natDegree]
    · rw [show (-Polynomial.X : Polynomial ℝ) = Polynomial.C (-1) * Polynomial.X by simp,
        mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow,
        if_pos rfl, Polynomial.leadingCoeff, mul_comm]
    · intro b _ hne
      rw [show (-Polynomial.X : Polynomial ℝ) = Polynomial.C (-1) * Polynomial.X by simp,
        mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow,
        if_neg hne.symm]
    · intro hnot
      by_cases hp : p = 0
      · simp [hp]
      · exact absurd (Polynomial.mem_support_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hp)) hnot
  exact this

lemma sign_comp_neg_X_leadingCoeff (p : Polynomial ℝ) :
    SignType.sign (p.comp (-Polynomial.X)).leadingCoeff =
      negInfSign p.natDegree (SignType.sign p.leadingCoeff) := by
  rw [comp_neg_X_leadingCoeff]
  unfold negInfSign
  split_ifs with hev
  · rw [hev.neg_one_pow, one_mul]
  · have hodd : Odd p.natDegree := Nat.not_even_iff_odd.mp hev
    rw [hodd.neg_one_pow, neg_one_mul, Left.sign_neg]

lemma exists_lt_eval_gt (p : Polynomial ℝ) (hd : 1 ≤ p.natDegree)
    (hlc : negInfSign p.natDegree (SignType.sign p.leadingCoeff) = 1) (B M : ℝ) :
    ∃ t < B, M < p.eval t := by
  let q := p.comp (-Polynomial.X)
  have hqd : 1 ≤ q.natDegree := by simpa [q, Polynomial.natDegree_comp] using hd
  have hqlc : SignType.sign q.leadingCoeff = 1 := by
    rw [sign_comp_neg_X_leadingCoeff]; exact hlc
  rcases exists_gt_eval_gt q hqd hqlc (-B) M with ⟨u, hu, hMu⟩
  refine ⟨-u, by linarith, ?_⟩
  simpa [q, Polynomial.eval_comp] using hMu

lemma exists_lt_eval_lt (p : Polynomial ℝ) (hd : 1 ≤ p.natDegree)
    (hlc : negInfSign p.natDegree (SignType.sign p.leadingCoeff) = -1) (B M : ℝ) :
    ∃ t < B, p.eval t < M := by
  let q := p.comp (-Polynomial.X)
  have hqd : 1 ≤ q.natDegree := by simpa [q, Polynomial.natDegree_comp] using hd
  have hqlc : SignType.sign q.leadingCoeff = -1 := by
    rw [sign_comp_neg_X_leadingCoeff]; exact hlc
  rcases exists_gt_eval_lt q hqd hqlc (-B) M with ⟨u, hu, hMu⟩
  refine ⟨-u, by linarith, ?_⟩
  simpa [q, Polynomial.eval_comp] using hMu

lemma none_ne_some_elim {α : Type*} {P : Prop} {x : α} (h : none = some x) : P := by cases h

def inOpen (a b : Option ℝ) (t : ℝ) : Prop :=
  (∀ x, a = some x → x < t) ∧ (∀ y, b = some y → t < y)

def inClosed (a b : Option ℝ) (t : ℝ) : Prop :=
  (∀ x, a = some x → x ≤ t) ∧ (∀ y, b = some y → t ≤ y)

def optLt (a b : Option ℝ) : Prop :=
  ∀ x y, a = some x → b = some y → x < y

lemma inOpen_nonempty {a b : Option ℝ} (hab : optLt a b) : ∃ t, inOpen a b t := by
  cases a with
  | none =>
    cases b with
    | none => exact ⟨0, by simp [inOpen]⟩
    | some y => exact ⟨y - 1, by simp [inOpen]⟩
  | some x =>
    cases b with
    | none => exact ⟨x + 1, by simp [inOpen]⟩
    | some y =>
      have hxy := hab x y rfl rfl
      exact ⟨(x + y) / 2, by simp [inOpen]; constructor <;> linarith⟩

lemma inOpen_subset_inClosed {a b : Option ℝ} {t : ℝ} (h : inOpen a b t) : inClosed a b t :=
  ⟨fun x hx => (h.1 x hx).le, fun y hy => (h.2 y hy).le⟩

lemma convex_inClosed (a b : Option ℝ) : Convex ℝ {t | inClosed a b t} := by
  cases a with
  | none =>
    cases b with
    | none =>
      have : {t | inClosed none none t} = Set.univ := by ext; simp [inClosed]
      rw [this]; exact convex_univ
    | some y =>
      have : {t | inClosed none (some y) t} = Set.Iic y := by ext; simp [inClosed]
      rw [this]; exact convex_Iic y
  | some x =>
    cases b with
    | none =>
      have : {t | inClosed (some x) none t} = Set.Ici x := by ext; simp [inClosed]
      rw [this]; exact convex_Ici x
    | some y =>
      have : {t | inClosed (some x) (some y) t} = Set.Icc x y := by ext; simp [inClosed]
      rw [this]; exact convex_Icc x y

lemma interior_inClosed_subset (a b : Option ℝ) :
    interior {t | inClosed a b t} ⊆ {t | inOpen a b t} := by
  cases a with
  | none =>
    cases b with
    | none =>
      have : {t | inClosed none none t} = Set.univ := by ext; simp [inClosed]
      have h2 : {t | inOpen none none t} = Set.univ := by ext; simp [inOpen]
      rw [this, h2, interior_univ]
    | some y =>
      have : {t | inClosed none (some y) t} = Set.Iic y := by ext; simp [inClosed]
      have h2 : {t | inOpen none (some y) t} = Set.Iio y := by ext; simp [inOpen]
      rw [this, h2, interior_Iic]
  | some x =>
    cases b with
    | none =>
      have : {t | inClosed (some x) none t} = Set.Ici x := by ext; simp [inClosed]
      have h2 : {t | inOpen (some x) none t} = Set.Ioi x := by ext; simp [inOpen]
      rw [this, h2, interior_Ici]
    | some y =>
      have : {t | inClosed (some x) (some y) t} = Set.Icc x y := by ext; simp [inClosed]
      have h2 : {t | inOpen (some x) (some y) t} = Set.Ioo x y := by ext; simp [inOpen]
      rw [this, h2, interior_Icc]

lemma poly_strictMono_or_strictAnti (p : Polynomial ℝ) {a b : Option ℝ} (hab : optLt a b)
    (hderiv : ∀ t, inOpen a b t → p.derivative.eval t ≠ 0) :
    StrictMonoOn (fun t => p.eval t) {t | inClosed a b t} ∨
    StrictAntiOn (fun t => p.eval t) {t | inClosed a b t} := by
  rcases inOpen_nonempty hab with ⟨t₀, ht₀⟩
  have hsign : ∀ t, inOpen a b t →
      SignType.sign (p.derivative.eval t) = SignType.sign (p.derivative.eval t₀) := by
    intro t ht
    refine sign_eval_eq_of_no_root p.derivative (fun r hr1 hr2 => hderiv r ⟨?_, ?_⟩)
    · intro x hx
      exact lt_of_lt_of_le (lt_min (ht.1 x hx) (ht₀.1 x hx)) hr1
    · intro y hy
      exact lt_of_le_of_lt hr2 (max_lt (ht.2 y hy) (ht₀.2 y hy))
  rcases lt_or_gt_of_ne (hderiv t₀ ht₀) with hneg | hpos
  · right
    refine strictAntiOn_of_deriv_neg (convex_inClosed a b) p.continuous.continuousOn (fun t ht => ?_)
    rw [Polynomial.deriv]
    have ht' : inOpen a b t := interior_inClosed_subset a b ht
    have hs := hsign t ht'
    rw [sign_neg hneg] at hs
    exact sign_eq_neg_one_iff.mp hs
  · left
    refine strictMonoOn_of_deriv_pos (convex_inClosed a b) p.continuous.continuousOn (fun t ht => ?_)
    rw [Polynomial.deriv]
    have ht' : inOpen a b t := interior_inClosed_subset a b ht
    have hs := hsign t ht'
    rw [sign_pos hpos] at hs
    exact sign_eq_one_iff.mp hs

noncomputable def leftSign (p : Polynomial ℝ) : Option ℝ → SignType
  | none => negInfSign p.natDegree (SignType.sign p.leadingCoeff)
  | some x => SignType.sign (p.eval x)

noncomputable def rightSign (p : Polynomial ℝ) : Option ℝ → SignType
  | none => SignType.sign p.leadingCoeff
  | some y => SignType.sign (p.eval y)

lemma leftSign_neg (p : Polynomial ℝ) (a : Option ℝ) : leftSign (-p) a = -leftSign p a := by
  cases a with
  | none =>
    simp only [leftSign, Polynomial.natDegree_neg, Polynomial.leadingCoeff_neg, Left.sign_neg,
      negInfSign]
    split_ifs <;> simp
  | some x =>
    simp [leftSign, Left.sign_neg]

lemma rightSign_neg (p : Polynomial ℝ) (b : Option ℝ) : rightSign (-p) b = -rightSign p b := by
  cases b with
  | none => simp [rightSign, Polynomial.leadingCoeff_neg, Left.sign_neg]
  | some y => simp [rightSign, Left.sign_neg]

lemma poly_interval_flip_neg_pos (p : Polynomial ℝ) (hd : 1 ≤ p.natDegree)
    {a b : Option ℝ} (hab : optLt a b)
    (hderiv : ∀ t, inOpen a b t → p.derivative.eval t ≠ 0)
    (hL : leftSign p a = -1) (hR : rightSign p b = 1) :
    ∃ u : ℝ, inOpen a b u ∧ p.eval u = 0 ∧
      (∀ t, inOpen a (some u) t → SignType.sign (p.eval t) = -1) ∧
      (∀ t, inOpen (some u) b t → SignType.sign (p.eval t) = 1) := by
  have htL : ∃ tL, inClosed a b tL ∧ p.eval tL < 0 ∧ (∀ y, b = some y → tL < y) := by
    cases a with
    | some x =>
      refine ⟨x, ⟨fun _ h => by cases h; exact le_rfl, fun y hy => (hab x y rfl hy).le⟩,
        sign_eq_neg_one_iff.mp hL, fun y hy => hab x y rfl hy⟩
    | none =>
      let B := match b with | none => (0 : ℝ) | some y => y
      rcases exists_lt_eval_lt p hd hL B 0 with ⟨tL, htLB, htL0⟩
      refine ⟨tL, ⟨fun _ h => none_ne_some_elim h, fun y hy => by subst hy; exact htLB.le⟩,
        htL0, fun y hy => by subst hy; exact htLB⟩
  rcases htL with ⟨tL, htLcl, htLneg, htLb⟩
  have htR : ∃ tR, inClosed a b tR ∧ tL < tR ∧ 0 < p.eval tR := by
    cases b with
    | some y =>
      refine ⟨y, ⟨fun x hx => (hab x y hx rfl).le, fun _ h => by cases h; exact le_rfl⟩,
        htLb y rfl, sign_eq_one_iff.mp hR⟩
    | none =>
      rcases exists_gt_eval_gt p hd hR tL 0 with ⟨tR, htRtL, htR0⟩
      refine ⟨tR, ⟨fun x hx => le_trans (htLcl.1 x hx) htRtL.le, fun _ h => none_ne_some_elim h⟩,
        htRtL, htR0⟩
  rcases htR with ⟨tR, htRcl, htLR, htRpos⟩
  have hmono : StrictMonoOn (fun t => p.eval t) {t | inClosed a b t} := by
    rcases poly_strictMono_or_strictAnti p hab hderiv with hm | ha
    · exact hm
    · exfalso
      have := ha htLcl htRcl htLR
      linarith
  have h0 : (0 : ℝ) ∈ Set.Icc (p.eval tL) (p.eval tR) := ⟨htLneg.le, htRpos.le⟩
  rcases intermediate_value_Icc htLR.le p.continuous.continuousOn h0 with ⟨u, ⟨huL, huR⟩, hu0⟩
  have huLt : tL < u := lt_of_le_of_ne huL (fun h => by subst h; linarith)
  have huRt : u < tR := lt_of_le_of_ne huR (fun h => by subst h; linarith)
  have hu_open : inOpen a b u :=
    ⟨fun x hx => lt_of_le_of_lt (htLcl.1 x hx) huLt,
     fun y hy => lt_of_lt_of_le huRt (htRcl.2 y hy)⟩
  refine ⟨u, hu_open, hu0, ?_, ?_⟩
  · intro t ht
    have htu : t < u := ht.2 u rfl
    have htcl : inClosed a b t :=
      ⟨fun x hx => (ht.1 x hx).le, fun y hy => le_trans htu.le (hu_open.2 y hy).le⟩
    have := hmono htcl (inOpen_subset_inClosed hu_open) htu
    rw [hu0] at this
    exact sign_neg this
  · intro t ht
    have hut : u < t := ht.1 u rfl
    have htcl : inClosed a b t :=
      ⟨fun x hx => le_trans (hu_open.1 x hx).le hut.le, fun y hy => (ht.2 y hy).le⟩
    have := hmono (inOpen_subset_inClosed hu_open) htcl hut
    rw [hu0] at this
    exact sign_pos this

lemma poly_interval_no_flip_mono (p : Polynomial ℝ) (hd : 1 ≤ p.natDegree)
    {a b : Option ℝ} (hab : optLt a b)
    (hmono : StrictMonoOn (fun t => p.eval t) {t | inClosed a b t})
    (hnoflip : ¬ (leftSign p a = -1 ∧ rightSign p b = 1)) :
    (if leftSign p a ≠ 0 then leftSign p a else rightSign p b) ≠ 0 ∧
    ∀ t, inOpen a b t →
      SignType.sign (p.eval t) = (if leftSign p a ≠ 0 then leftSign p a else rightSign p b) := by
  have hpne : p ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at hd; omega
  have hlcne : SignType.sign p.leadingCoeff ≠ 0 :=
    sign_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hpne)
  have hnone_L : a = none → leftSign p a = -1 := by
    intro ha
    subst ha
    have hne : leftSign p none ≠ 0 := by
      unfold leftSign negInfSign
      split_ifs
      · exact hlcne
      · simp [hlcne]
    rcases SignType.trichotomy (leftSign p none) with h | h | h
    · exact h
    · exact absurd h hne
    · exfalso
      rcases inOpen_nonempty hab with ⟨t₀, ht₀⟩
      rcases exists_lt_eval_gt p hd h t₀ (p.eval t₀) with ⟨t₁, ht₁, hgt⟩
      have ht₁cl : inClosed none b t₁ :=
        ⟨fun _ hx => none_ne_some_elim hx, fun y hy => le_trans ht₁.le (ht₀.2 y hy).le⟩
      have hlt := hmono ht₁cl (inOpen_subset_inClosed ht₀) ht₁
      linarith
  have hnone_R : b = none → rightSign p b = 1 := by
    intro hb
    subst hb
    rcases SignType.trichotomy (rightSign p none) with h | h | h
    · exfalso
      rcases inOpen_nonempty hab with ⟨t₀, ht₀⟩
      rcases exists_gt_eval_lt p hd h t₀ (p.eval t₀) with ⟨t₁, ht₁, hlt⟩
      have ht₁cl : inClosed a none t₁ :=
        ⟨fun x hx => le_trans (ht₀.1 x hx).le ht₁.le, fun _ hy => none_ne_some_elim hy⟩
      have hgt := hmono (inOpen_subset_inClosed ht₀) ht₁cl ht₁
      linarith
    · exact absurd h hlcne
    · exact h
  rcases SignType.trichotomy (leftSign p a) with hL | hL | hL
  · -- leftSign p a = -1
    have hRne1 : rightSign p b ≠ 1 := fun hR => hnoflip ⟨hL, hR⟩
    have hb_some : ∃ y, b = some y := by
      cases b with
      | none => exact absurd (hnone_R rfl) hRne1
      | some y => exact ⟨y, rfl⟩
    rcases hb_some with ⟨y, hy⟩
    subst hy
    have hpy : p.eval y ≤ 0 := by
      rcases SignType.trichotomy (rightSign p (some y)) with h | h | h
      · exact (sign_eq_neg_one_iff.mp h).le
      · exact (sign_eq_zero_iff.mp h).le
      · exact absurd h hRne1
    rw [hL]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
    refine ⟨by decide, fun t ht => ?_⟩
    have hty : t < y := ht.2 y rfl
    have hycl : inClosed a (some y) y :=
      ⟨fun x hx => (hab x y hx rfl).le, fun _ h => by cases h; exact le_rfl⟩
    have := hmono (inOpen_subset_inClosed ht) hycl hty
    exact sign_neg (lt_of_lt_of_le this hpy)
  · -- leftSign p a = 0
    have ha_some : ∃ x, a = some x := by
      cases a with
      | none => rw [hnone_L rfl] at hL; cases hL
      | some x => exact ⟨x, rfl⟩
    rcases ha_some with ⟨x, hx⟩
    subst hx
    have hpx : p.eval x = 0 := sign_eq_zero_iff.mp hL
    have hR1 : rightSign p b = 1 := by
      cases b with
      | none => exact hnone_R rfl
      | some y =>
        have hxy := hab x y rfl rfl
        have hxcl : inClosed (some x) (some y) x :=
          ⟨fun _ h => by cases h; exact le_rfl, fun _ h => by cases h; exact hxy.le⟩
        have hycl : inClosed (some x) (some y) y :=
          ⟨fun _ h => by cases h; exact hxy.le, fun _ h => by cases h; exact le_rfl⟩
        have := hmono hxcl hycl hxy
        dsimp only at this
        rw [hpx] at this
        exact sign_pos this
    rw [hL, hR1]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    refine ⟨by decide, fun t ht => ?_⟩
    have hxt : x < t := ht.1 x rfl
    have hxcl : inClosed (some x) b x :=
      ⟨fun _ h => by cases h; exact le_rfl, fun y hy => (hab x y rfl hy).le⟩
    have := hmono hxcl (inOpen_subset_inClosed ht) hxt
    dsimp only at this
    rw [hpx] at this
    exact sign_pos this
  · -- leftSign p a = 1
    have ha_some : ∃ x, a = some x := by
      cases a with
      | none => rw [hnone_L rfl] at hL; cases hL
      | some x => exact ⟨x, rfl⟩
    rcases ha_some with ⟨x, hx⟩
    subst hx
    have hpx : 0 < p.eval x := sign_eq_one_iff.mp hL
    rw [hL]
    simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte]
    refine ⟨by decide, fun t ht => ?_⟩
    have hxt : x < t := ht.1 x rfl
    have hxcl : inClosed (some x) b x :=
      ⟨fun _ h => by cases h; exact le_rfl, fun y hy => (hab x y rfl hy).le⟩
    have := hmono hxcl (inOpen_subset_inClosed ht) hxt
    exact sign_pos (lt_trans hpx this)

lemma poly_interval_behavior (p : Polynomial ℝ) (hd : 1 ≤ p.natDegree)
    {a b : Option ℝ} (hab : optLt a b)
    (hderiv : ∀ t, inOpen a b t → p.derivative.eval t ≠ 0) :
    (leftSign p a = -1 ∧ rightSign p b = 1 →
      ∃ u : ℝ, inOpen a b u ∧ p.eval u = 0 ∧
        (∀ t, inOpen a (some u) t → SignType.sign (p.eval t) = -1) ∧
        (∀ t, inOpen (some u) b t → SignType.sign (p.eval t) = 1)) ∧
    (leftSign p a = 1 ∧ rightSign p b = -1 →
      ∃ u : ℝ, inOpen a b u ∧ p.eval u = 0 ∧
        (∀ t, inOpen a (some u) t → SignType.sign (p.eval t) = 1) ∧
        (∀ t, inOpen (some u) b t → SignType.sign (p.eval t) = -1)) ∧
    (¬ (leftSign p a = -1 ∧ rightSign p b = 1) →
      ¬ (leftSign p a = 1 ∧ rightSign p b = -1) →
      (if leftSign p a ≠ 0 then leftSign p a else rightSign p b) ≠ 0 ∧
      ∀ t, inOpen a b t →
        SignType.sign (p.eval t) = (if leftSign p a ≠ 0 then leftSign p a else rightSign p b)) := by
  refine ⟨fun ⟨hL, hR⟩ => poly_interval_flip_neg_pos p hd hab hderiv hL hR, ?_, ?_⟩
  · rintro ⟨hL, hR⟩
    have hnegd : 1 ≤ (-p).natDegree := by simpa using hd
    have hnegderiv : ∀ t, inOpen a b t → (-p).derivative.eval t ≠ 0 := by
      intro t ht
      rw [Polynomial.derivative_neg, Polynomial.eval_neg, neg_ne_zero]
      exact hderiv t ht
    have hL' : leftSign (-p) a = -1 := by rw [leftSign_neg, hL]
    have hR' : rightSign (-p) b = 1 := by rw [rightSign_neg, hR]; decide
    rcases poly_interval_flip_neg_pos (-p) hnegd hab hnegderiv hL' hR' with ⟨u, hu, hu0, h1, h2⟩
    refine ⟨u, hu, ?_, ?_, ?_⟩
    · simpa using hu0
    · intro t ht
      have := h1 t ht
      rw [Polynomial.eval_neg, Left.sign_neg] at this
      have : - -SignType.sign (p.eval t) = -(-1 : SignType) := congrArg Neg.neg this
      simpa using this
    · intro t ht
      have := h2 t ht
      rw [Polynomial.eval_neg, Left.sign_neg] at this
      have : - -SignType.sign (p.eval t) = -(1 : SignType) := congrArg Neg.neg this
      simpa using this
  · intro hno1 hno2
    rcases poly_strictMono_or_strictAnti p hab hderiv with hmono | hanti
    · exact poly_interval_no_flip_mono p hd hab hmono hno1
    · have hmono' : StrictMonoOn (fun t => (-p).eval t) {t | inClosed a b t} := by
        intro x hx y hy hxy
        simp only [Polynomial.eval_neg, neg_lt_neg_iff]
        exact hanti hx hy hxy
      have hno1' : ¬ (leftSign (-p) a = -1 ∧ rightSign (-p) b = 1) := by
        rintro ⟨h1, h2⟩
        rw [leftSign_neg] at h1
        rw [rightSign_neg] at h2
        apply hno2
        constructor
        · have : - -leftSign p a = -(-1 : SignType) := congrArg Neg.neg h1
          simpa using this
        · have : - -rightSign p b = -(1 : SignType) := congrArg Neg.neg h2
          simpa using this
      have hres := poly_interval_no_flip_mono (-p) (by simpa using hd) hab hmono' hno1'
      have hif : (if leftSign (-p) a ≠ 0 then leftSign (-p) a else rightSign (-p) b) =
          -(if leftSign p a ≠ 0 then leftSign p a else rightSign p b) := by
        rw [leftSign_neg, rightSign_neg]
        by_cases h0 : leftSign p a = 0
        · simp [h0]
        · have h0' : -leftSign p a ≠ 0 := by simpa using h0
          simp [h0, h0']
      rw [hif] at hres
      refine ⟨by simpa using hres.1, fun t ht => ?_⟩
      have h := hres.2 t ht
      rw [Polynomial.eval_neg, Left.sign_neg] at h
      have : - -SignType.sign (p.eval t) = - -(if leftSign p a ≠ 0 then leftSign p a else rightSign p b) :=
        congrArg Neg.neg h
      simpa using this

/-! ### Combinatorial Lifting Machinery -/

abbrev LiftIdx (n : ℕ) (i₀ : Fin n) :=
  {j : Fin n // j ≠ i₀} ⊕ Unit ⊕ {j : Fin n // j ≠ i₀} ⊕ Unit

def pairUp {γ : Type*} : List γ → Option (List (γ × γ))
  | [] => some []
  | [_] => none
  | w :: v :: rest => (pairUp rest).map (fun ps => (w, v) :: ps)

def splitAlt {γ : Type*} : List γ → Option (γ × List (γ × γ))
  | [] => none
  | v0 :: rest => (pairUp rest).map (fun ps => (v0, ps))

noncomputable def samplePairs : List ℝ → List (ℝ × ℝ)
  | [] => []
  | [a] => [(a, a + 1)]
  | a :: b :: rest => (a, (a + b) / 2) :: samplePairs (b :: rest)

lemma pairUp_samplePointsAux {α : Type*} (h : α → Polynomial ℝ) :
    ∀ (a : ℝ) (rest : List ℝ),
      pairUp ((samplePointsAux a rest).map (vec h)) =
        some ((samplePairs (a :: rest)).map (fun pr => (vec h pr.1, vec h pr.2)))
  | a, [] => by simp [samplePointsAux, pairUp, samplePairs]
  | a, b :: rest => by
    simp only [samplePointsAux, List.map_cons, pairUp, samplePairs]
    rw [pairUp_samplePointsAux h b rest]
    simp

lemma splitAlt_sampleSigns {α : Type*} (h : α → Polynomial ℝ) :
    ∀ L : List ℝ,
      splitAlt (sampleSigns h L) =
        some (vec h (match L with | [] => 0 | a :: _ => a - 1),
          (samplePairs L).map (fun pr => (vec h pr.1, vec h pr.2)))
  | [] => by simp [sampleSigns, samplePoints, splitAlt, pairUp, samplePairs]
  | a :: rest => by
    simp only [sampleSigns, samplePoints, List.map_cons, splitAlt]
    rw [pairUp_samplePointsAux h a rest]
    simp

def StrictChain : Option ℝ → List (ℝ × ℝ) → Prop
  | _, [] => True
  | lb, (z, m) :: rest => (∀ x, lb = some x → x < z) ∧ z < m ∧ StrictChain (some m) rest

lemma strictChain_mono {lb₁ lb₂ : Option ℝ} (hle : ∀ x y, lb₁ = some x → lb₂ = some y → x ≤ y)
    (hnone : lb₂ = none → lb₁ = none) :
    ∀ P : List (ℝ × ℝ), StrictChain lb₂ P → StrictChain lb₁ P
  | [], _ => trivial
  | (z, m) :: rest, ⟨h1, h2, h3⟩ => by
    refine ⟨fun x hx => ?_, h2, h3⟩
    cases lb₂ with
    | none => rw [hnone rfl] at hx; cases hx
    | some y => exact lt_of_le_of_lt (hle x y hx rfl) (h1 y rfl)

lemma strictChain_filter (q : ℝ × ℝ → Bool) :
    ∀ (lb : Option ℝ) (P : List (ℝ × ℝ)), StrictChain lb P → StrictChain lb (P.filter q)
  | _, [], _ => trivial
  | lb, (z, m) :: rest, ⟨h1, h2, h3⟩ => by
    simp only [List.filter_cons]
    split_ifs
    · exact ⟨h1, h2, strictChain_filter q (some m) rest h3⟩
    · refine strictChain_mono (fun x y hx hy => ?_) (fun h => by cases h) _
        (strictChain_filter q (some m) rest h3)
      cases hy
      exact le_trans (h1 x hx).le h2.le

lemma strictChain_samplePairs_aux :
    ∀ (a : ℝ) (rest : List ℝ) (lb : ℝ),
      (a :: rest).Pairwise (· < ·) → lb < a → StrictChain (some lb) (samplePairs (a :: rest))
  | a, [], lb, _, hlba => by
    simp only [samplePairs, StrictChain]
    exact ⟨fun x hx => by cases hx; exact hlba, by linarith, trivial⟩
  | a, b :: rest', lb, hpair, hlba => by
    have hcons := List.pairwise_cons.mp hpair
    have hab : a < b := hcons.1 b (List.mem_cons_self ..)
    simp only [samplePairs, StrictChain]
    exact ⟨fun x hx => by cases hx; exact hlba, by linarith,
      strictChain_samplePairs_aux b rest' ((a + b) / 2) hcons.2 (by linarith)⟩

lemma map_fst_samplePairs : ∀ L : List ℝ, (samplePairs L).map Prod.fst = L
  | [] => rfl
  | [_] => rfl
  | _ :: b :: rest => by
    simp only [samplePairs, List.map_cons, map_fst_samplePairs (b :: rest)]

lemma map_fst_filter_samplePairs (q : ℝ → Bool) :
    ∀ L : List ℝ, ((samplePairs L).filter (fun pr => q pr.1)).map Prod.fst = L.filter q
  | [] => rfl
  | [a] => by
    simp only [samplePairs, List.filter_cons, List.filter_nil]
    split_ifs <;> rfl
  | a :: b :: rest => by
    rw [samplePairs, List.filter_cons, List.filter_cons]
    dsimp only
    cases hqa : q a
    · simp [map_fst_filter_samplePairs q (b :: rest)]
    · simp [map_fst_filter_samplePairs q (b :: rest)]

lemma strictChain_fst_pairwise :
    ∀ (lb : Option ℝ) (P : List (ℝ × ℝ)), StrictChain lb P →
      (∀ z ∈ P.map Prod.fst, ∀ x, lb = some x → x < z) ∧ (P.map Prod.fst).Pairwise (· < ·)
  | _, [], _ => ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩
  | lb, (z, m) :: rest, ⟨h1, h2, h3⟩ => by
    have ih := strictChain_fst_pairwise (some m) rest h3
    refine ⟨fun w hw x hx => ?_, List.pairwise_cons.mpr ⟨fun w hw => ?_, ih.2⟩⟩
    · rcases List.mem_cons.mp hw with rfl | hw'
      · exact h1 x hx
      · exact lt_trans (lt_trans (h1 x hx) h2) (ih.1 w hw' m rfl)
    · exact lt_trans h2 (ih.1 w hw m rfl)

noncomputable def isSubRoot {n : ℕ} {i₀ : Fin n}
    (v0 w : LiftIdx n i₀ → SignType) : Bool :=
  by
    classical
    exact decide ((∃ j : {j : Fin n // j ≠ i₀}, v0 (Sum.inl j) ≠ 0 ∧ w (Sum.inl j) = 0) ∨
      (v0 (Sum.inr (Sum.inl ())) ≠ 0 ∧ w (Sum.inr (Sum.inl ())) = 0))

noncomputable def inferPSign {n : ℕ} {i₀ : Fin n}
    (v0 w : LiftIdx n i₀ → SignType) : SignType :=
  by
    classical
    exact if h : ∃ j : {j : Fin n // j ≠ i₀}, v0 (Sum.inl j) ≠ 0 ∧ w (Sum.inl j) = 0 then
      w (Sum.inr (Sum.inr (Sum.inl h.choose)))
    else
      w (Sum.inr (Sum.inr (Sum.inr ())))

def combineVec {n : ℕ} (i₀ : Fin n) (v : LiftIdx n i₀ → SignType) (s : SignType) :
    Fin n → SignType :=
  fun j => if hj : j = i₀ then s else v (Sum.inl ⟨j, hj⟩)

def expandInterval {n : ℕ} (i₀ : Fin n) (v : LiftIdx n i₀ → SignType) (sL sR : SignType) :
    List (Fin n → SignType) :=
  if sL = -1 ∧ sR = 1 then
    [combineVec i₀ v (-1), combineVec i₀ v 0, combineVec i₀ v 1]
  else if sL = 1 ∧ sR = -1 then
    [combineVec i₀ v 1, combineVec i₀ v 0, combineVec i₀ v (-1)]
  else
    [combineVec i₀ v (if sL ≠ 0 then sL else sR)]

noncomputable def expandChain {n : ℕ} (i₀ : Fin n) (sPosInf : SignType)
    (v0 : LiftIdx n i₀ → SignType) :
    (LiftIdx n i₀ → SignType) → SignType →
      List ((LiftIdx n i₀ → SignType) × (LiftIdx n i₀ → SignType)) →
      List (Fin n → SignType)
  | vCur, sCur, [] => expandInterval i₀ vCur sCur sPosInf
  | vCur, sCur, (w, vNext) :: rest =>
      let sPt := inferPSign v0 w
      expandInterval i₀ vCur sCur sPt ++ [combineVec i₀ w sPt] ++
        expandChain i₀ sPosInf v0 vNext sPt rest

noncomputable def liftTable (n : ℕ) (i₀ : Fin n) (D : ℕ) (sLead : SignType)
    (T : List (LiftIdx n i₀ → SignType)) : List (Fin n → SignType) :=
  match splitAlt T with
  | none => []
  | some (v0, pairs) =>
      let subPairs := pairs.filter (fun pr => isSubRoot v0 pr.1)
      compress (expandChain i₀ sLead v0 v0 (negInfSign (D + 1) sLead) subPairs)

lemma expandInterval_match_none {n : ℕ} (i₀ : Fin n) (g : Fin n → Polynomial ℝ)
    (h : LiftIdx n i₀ → Polynomial ℝ)
    (hpdeg : 1 ≤ (g i₀).natDegree)
    (hother : ∀ j : {j : Fin n // j ≠ i₀}, h (Sum.inl j) = g j.1)
    {b : Option ℝ} (vCur : LiftIdx n i₀ → SignType)
    (hvCur : ∀ j : {j : Fin n // j ≠ i₀}, ∀ t, inOpen none b t →
      vCur (Sum.inl j) = SignType.sign ((g j.1).eval t))
    (hderiv : ∀ t, inOpen none b t → (g i₀).derivative.eval t ≠ 0)
    (L_ext : List ℝ)
    (hL_pair : L_ext.Pairwise (· < ·))
    (hL_mem : ∀ r, r ∈ L_ext ↔ inOpen none b r ∧ (g i₀).eval r = 0)
    (tailPts : List ℝ) (tailVecs : List (Fin n → SignType))
    (htail : match b with
      | none => tailPts = [] ∧ tailVecs = []
      | some z => ∃ after, tailPts = z :: after ∧
          (samplePointsAux z after).map (vec g) = tailVecs ∧
          (∀ w ∈ after, z < w)) :
    (match b with
      | none => expandInterval i₀ vCur (leftSign (g i₀) none) (rightSign (g i₀) none)
      | some _ => expandInterval i₀ vCur (leftSign (g i₀) none) (rightSign (g i₀) b) ++ tailVecs) =
    (samplePoints (L_ext ++ tailPts)).map (vec g) := by
  have hab : optLt none b := fun _ _ h => by cases h
  have hbeh := poly_interval_behavior (g i₀) hpdeg hab hderiv
  have hcomb : ∀ t s, inOpen none b t → SignType.sign ((g i₀).eval t) = s →
      combineVec i₀ vCur s = vec g t := by
    intro t s ht hs
    ext j
    unfold combineVec vec
    split_ifs with hj
    · subst hj; exact hs.symm
    · exact hvCur ⟨j, hj⟩ t ht
  by_cases h1 : leftSign (g i₀) none = -1 ∧ rightSign (g i₀) b = 1
  · rcases hbeh.1 h1 with ⟨u, huOpen, hu0, huL, huR⟩
    have hL_eq : L_ext = [u] := by
      refine pairwise_lt_eq_of_mem_iff hL_pair (List.pairwise_singleton ..) (fun r => ?_)
      rw [hL_mem r, List.mem_singleton]
      constructor
      · rintro ⟨hrOpen, hr0⟩
        rcases lt_trichotomy r u with hlt | rfl | hgt
        · have := huL r ⟨hrOpen.1, fun _ h => by cases h; exact hlt⟩
          rw [hr0, sign_zero] at this; cases this
        · rfl
        · have := huR r ⟨fun _ h => by cases h; exact hgt, hrOpen.2⟩
          rw [hr0, sign_zero] at this; cases this
      · rintro rfl; exact ⟨huOpen, hu0⟩
    conv_rhs => rw [hL_eq]
    cases b with
    | none =>
      rcases htail with ⟨rfl, rfl⟩
      rw [expandInterval, if_pos h1]
      simp only [List.singleton_append, samplePoints, samplePointsAux, List.map_cons, List.map_nil]
      congr 1
      · exact hcomb (u - 1) (-1) (by simp [inOpen]) (huL (u - 1) (by simp [inOpen]))
      · congr 1
        · exact hcomb u 0 huOpen (by rw [hu0]; exact sign_zero)
        · congr 1
          exact hcomb (u + 1) 1 (by simp [inOpen]) (huR (u + 1) (by simp [inOpen]))
    | some z =>
      rcases htail with ⟨after, rfl, hmap, _⟩
      have huz : u < z := huOpen.2 z rfl
      dsimp only
      rw [expandInterval, if_pos h1]
      simp only [samplePoints, samplePointsAux, List.map_cons, List.cons_append, List.nil_append]
      rw [hmap]
      congr 1
      · exact hcomb (u - 1) (-1) ⟨fun _ h => none_ne_some_elim h, fun _ h => by cases h; linarith⟩
          (huL (u - 1) ⟨fun _ h => none_ne_some_elim h, fun _ h => by cases h; linarith⟩)
      · congr 1
        · exact hcomb u 0 huOpen (by rw [hu0]; exact sign_zero)
        · congr 1
          exact hcomb ((u + z) / 2) 1 ⟨fun _ h => none_ne_some_elim h, fun _ h => by cases h; linarith⟩
            (huR ((u + z) / 2) ⟨fun _ h => by cases h; linarith, fun _ h => by cases h; linarith⟩)
  · by_cases h2 : leftSign (g i₀) none = 1 ∧ rightSign (g i₀) b = -1
    · rcases hbeh.2.1 h2 with ⟨u, huOpen, hu0, huL, huR⟩
      have hL_eq : L_ext = [u] := by
        refine pairwise_lt_eq_of_mem_iff hL_pair (List.pairwise_singleton ..) (fun r => ?_)
        rw [hL_mem r, List.mem_singleton]
        constructor
        · rintro ⟨hrOpen, hr0⟩
          rcases lt_trichotomy r u with hlt | rfl | hgt
          · have := huL r ⟨hrOpen.1, fun _ h => by cases h; exact hlt⟩
            rw [hr0, sign_zero] at this; cases this
          · rfl
          · have := huR r ⟨fun _ h => by cases h; exact hgt, hrOpen.2⟩
            rw [hr0, sign_zero] at this; cases this
        · rintro rfl; exact ⟨huOpen, hu0⟩
      conv_rhs => rw [hL_eq]
      cases b with
      | none =>
        rcases htail with ⟨rfl, rfl⟩
        rw [expandInterval, if_neg h1, if_pos h2]
        simp only [List.singleton_append, samplePoints, samplePointsAux, List.map_cons, List.map_nil]
        congr 1
        · exact hcomb (u - 1) 1 (by simp [inOpen]) (huL (u - 1) (by simp [inOpen]))
        · congr 1
          · exact hcomb u 0 huOpen (by rw [hu0]; exact sign_zero)
          · congr 1
            exact hcomb (u + 1) (-1) (by simp [inOpen]) (huR (u + 1) (by simp [inOpen]))
      | some z =>
        rcases htail with ⟨after, rfl, hmap, _⟩
        have huz : u < z := huOpen.2 z rfl
        dsimp only
        rw [expandInterval, if_neg h1, if_pos h2]
        simp only [samplePoints, samplePointsAux, List.map_cons, List.cons_append, List.nil_append]
        rw [hmap]
        congr 1
        · exact hcomb (u - 1) 1 ⟨fun _ h => none_ne_some_elim h, fun _ h => by cases h; linarith⟩
            (huL (u - 1) ⟨fun _ h => none_ne_some_elim h, fun _ h => by cases h; linarith⟩)
        · congr 1
          · exact hcomb u 0 huOpen (by rw [hu0]; exact sign_zero)
          · congr 1
            exact hcomb ((u + z) / 2) (-1) ⟨fun _ h => none_ne_some_elim h, fun _ h => by cases h; linarith⟩
              (huR ((u + z) / 2) ⟨fun _ h => by cases h; linarith, fun _ h => by cases h; linarith⟩)
    · rcases hbeh.2.2 h1 h2 with ⟨hsne, hsall⟩
      have hL_eq : L_ext = [] := by
        cases hL' : L_ext with
        | nil => rfl
        | cons r _ =>
          have hmem := (hL_mem r).mp (hL' ▸ List.mem_cons_self ..)
          have := hsall r hmem.1
          rw [hmem.2, sign_zero] at this
          exact absurd this.symm hsne
      conv_rhs => rw [hL_eq]
      cases b with
      | none =>
        rcases htail with ⟨rfl, rfl⟩
        rw [expandInterval, if_neg h1, if_neg h2]
        simp only [List.nil_append, samplePoints, List.map_cons, List.map_nil]
        congr 1
        exact hcomb 0 _ (by simp [inOpen]) (hsall 0 (by simp [inOpen]))
      | some z =>
        rcases htail with ⟨after, rfl, hmap, _⟩
        dsimp only
        rw [expandInterval, if_neg h1, if_neg h2]
        simp only [List.nil_append, samplePoints, List.map_cons, List.singleton_append]
        rw [hmap]
        congr 1
        exact hcomb (z - 1) _ ⟨fun _ h => none_ne_some_elim h, fun _ h => by cases h; linarith⟩
          (hsall (z - 1) ⟨fun _ h => none_ne_some_elim h, fun _ h => by cases h; linarith⟩)

lemma expandInterval_match_some {n : ℕ} (i₀ : Fin n) (g : Fin n → Polynomial ℝ)
    (h : LiftIdx n i₀ → Polynomial ℝ)
    (hpdeg : 1 ≤ (g i₀).natDegree)
    (a : ℝ) {b : Option ℝ} (hab : optLt (some a) b)
    (vCur : LiftIdx n i₀ → SignType)
    (hvCur : ∀ j : {j : Fin n // j ≠ i₀}, ∀ t, inOpen (some a) b t →
      vCur (Sum.inl j) = SignType.sign ((g j.1).eval t))
    (hderiv : ∀ t, inOpen (some a) b t → (g i₀).derivative.eval t ≠ 0)
    (L_ext : List ℝ)
    (hL_pair : L_ext.Pairwise (· < ·))
    (hL_mem : ∀ r, r ∈ L_ext ↔ inOpen (some a) b r ∧ (g i₀).eval r = 0)
    (tailPts : List ℝ) (tailVecs : List (Fin n → SignType))
    (htail : match b with
      | none => tailPts = [] ∧ tailVecs = []
      | some z => ∃ after, tailPts = z :: after ∧
          (samplePointsAux z after).map (vec g) = tailVecs) :
    (match b with
      | none => vec g a :: expandInterval i₀ vCur (leftSign (g i₀) (some a)) (rightSign (g i₀) none)
      | some _ => vec g a :: (expandInterval i₀ vCur (leftSign (g i₀) (some a)) (rightSign (g i₀) b) ++ tailVecs)) =
    (samplePointsAux a (L_ext ++ tailPts)).map (vec g) := by
  have hbeh := poly_interval_behavior (g i₀) hpdeg hab hderiv
  have hcomb : ∀ t s, inOpen (some a) b t → SignType.sign ((g i₀).eval t) = s →
      combineVec i₀ vCur s = vec g t := by
    intro t s ht hs
    ext j
    unfold combineVec vec
    split_ifs with hj
    · subst hj; exact hs.symm
    · exact hvCur ⟨j, hj⟩ t ht
  by_cases h1 : leftSign (g i₀) (some a) = -1 ∧ rightSign (g i₀) b = 1
  · rcases hbeh.1 h1 with ⟨u, huOpen, hu0, huL, huR⟩
    have hau : a < u := huOpen.1 a rfl
    have hL_eq : L_ext = [u] := by
      refine pairwise_lt_eq_of_mem_iff hL_pair (List.pairwise_singleton ..) (fun r => ?_)
      rw [hL_mem r, List.mem_singleton]
      constructor
      · rintro ⟨hrOpen, hr0⟩
        rcases lt_trichotomy r u with hlt | rfl | hgt
        · have := huL r ⟨hrOpen.1, fun _ h => by cases h; exact hlt⟩
          rw [hr0, sign_zero] at this; cases this
        · rfl
        · have := huR r ⟨fun _ h => by cases h; exact hgt, hrOpen.2⟩
          rw [hr0, sign_zero] at this; cases this
      · rintro rfl; exact ⟨huOpen, hu0⟩
    conv_rhs => rw [hL_eq]
    cases b with
    | none =>
      rcases htail with ⟨rfl, rfl⟩
      rw [expandInterval, if_pos h1]
      simp only [List.singleton_append, samplePointsAux, List.map_cons, List.map_nil]
      congr 1; congr 1
      · exact hcomb ((a + u) / 2) (-1) ⟨fun _ h => by cases h; linarith, fun _ h => none_ne_some_elim h⟩
          (huL ((a + u) / 2) ⟨fun _ h => by cases h; linarith, fun _ h => by cases h; linarith⟩)
      · congr 1
        · exact hcomb u 0 huOpen (by rw [hu0]; exact sign_zero)
        · congr 1
          exact hcomb (u + 1) 1 ⟨fun _ h => by cases h; linarith, fun _ h => none_ne_some_elim h⟩
            (huR (u + 1) ⟨fun _ h => by cases h; linarith, fun _ h => none_ne_some_elim h⟩)
    | some z =>
      rcases htail with ⟨after, rfl, hmap⟩
      have huz : u < z := huOpen.2 z rfl
      dsimp only
      rw [expandInterval, if_pos h1]
      simp only [samplePointsAux, List.map_cons, List.cons_append, List.nil_append]
      rw [hmap]
      congr 1; congr 1
      · exact hcomb ((a + u) / 2) (-1) ⟨fun _ h => by cases h; linarith, fun _ h => by cases h; linarith⟩
          (huL ((a + u) / 2) ⟨fun _ h => by cases h; linarith, fun _ h => by cases h; linarith⟩)
      · congr 1
        · exact hcomb u 0 huOpen (by rw [hu0]; exact sign_zero)
        · congr 1
          exact hcomb ((u + z) / 2) 1 ⟨fun _ h => by cases h; linarith, fun _ h => by cases h; linarith⟩
            (huR ((u + z) / 2) ⟨fun _ h => by cases h; linarith, fun _ h => by cases h; linarith⟩)
  · by_cases h2 : leftSign (g i₀) (some a) = 1 ∧ rightSign (g i₀) b = -1
    · rcases hbeh.2.1 h2 with ⟨u, huOpen, hu0, huL, huR⟩
      have hau : a < u := huOpen.1 a rfl
      have hL_eq : L_ext = [u] := by
        refine pairwise_lt_eq_of_mem_iff hL_pair (List.pairwise_singleton ..) (fun r => ?_)
        rw [hL_mem r, List.mem_singleton]
        constructor
        · rintro ⟨hrOpen, hr0⟩
          rcases lt_trichotomy r u with hlt | rfl | hgt
          · have := huL r ⟨hrOpen.1, fun _ h => by cases h; exact hlt⟩
            rw [hr0, sign_zero] at this; cases this
          · rfl
          · have := huR r ⟨fun _ h => by cases h; exact hgt, hrOpen.2⟩
            rw [hr0, sign_zero] at this; cases this
        · rintro rfl; exact ⟨huOpen, hu0⟩
      conv_rhs => rw [hL_eq]
      cases b with
      | none =>
        rcases htail with ⟨rfl, rfl⟩
        rw [expandInterval, if_neg h1, if_pos h2]
        simp only [List.singleton_append, samplePointsAux, List.map_cons, List.map_nil]
        congr 1; congr 1
        · exact hcomb ((a + u) / 2) 1 ⟨fun _ h => by cases h; linarith, fun _ h => none_ne_some_elim h⟩
            (huL ((a + u) / 2) ⟨fun _ h => by cases h; linarith, fun _ h => by cases h; linarith⟩)
        · congr 1
          · exact hcomb u 0 huOpen (by rw [hu0]; exact sign_zero)
          · congr 1
            exact hcomb (u + 1) (-1) ⟨fun _ h => by cases h; linarith, fun _ h => none_ne_some_elim h⟩
              (huR (u + 1) ⟨fun _ h => by cases h; linarith, fun _ h => none_ne_some_elim h⟩)
      | some z =>
        rcases htail with ⟨after, rfl, hmap⟩
        have huz : u < z := huOpen.2 z rfl
        dsimp only
        rw [expandInterval, if_neg h1, if_pos h2]
        simp only [samplePointsAux, List.map_cons, List.cons_append, List.nil_append]
        rw [hmap]
        congr 1; congr 1
        · exact hcomb ((a + u) / 2) 1 ⟨fun _ h => by cases h; linarith, fun _ h => by cases h; linarith⟩
            (huL ((a + u) / 2) ⟨fun _ h => by cases h; linarith, fun _ h => by cases h; linarith⟩)
        · congr 1
          · exact hcomb u 0 huOpen (by rw [hu0]; exact sign_zero)
          · congr 1
            exact hcomb ((u + z) / 2) (-1) ⟨fun _ h => by cases h; linarith, fun _ h => by cases h; linarith⟩
              (huR ((u + z) / 2) ⟨fun _ h => by cases h; linarith, fun _ h => by cases h; linarith⟩)
    · rcases hbeh.2.2 h1 h2 with ⟨hsne, hsall⟩
      have hL_eq : L_ext = [] := by
        cases hL' : L_ext with
        | nil => rfl
        | cons r _ =>
          have hmem := (hL_mem r).mp (hL' ▸ List.mem_cons_self ..)
          have := hsall r hmem.1
          rw [hmem.2, sign_zero] at this
          exact absurd this.symm hsne
      conv_rhs => rw [hL_eq]
      cases b with
      | none =>
        rcases htail with ⟨rfl, rfl⟩
        rw [expandInterval, if_neg h1, if_neg h2]
        simp only [List.nil_append, samplePointsAux, List.map_cons, List.map_nil]
        congr 1; congr 1
        exact hcomb (a + 1) _ ⟨fun _ h => by cases h; linarith, fun _ h => none_ne_some_elim h⟩
          (hsall (a + 1) ⟨fun _ h => by cases h; linarith, fun _ h => none_ne_some_elim h⟩)
      | some z =>
        rcases htail with ⟨after, rfl, hmap⟩
        have haz : a < z := hab a z rfl rfl
        dsimp only
        rw [expandInterval, if_neg h1, if_neg h2]
        simp only [List.nil_append, samplePointsAux, List.map_cons, List.singleton_append]
        rw [hmap]
        congr 1; congr 1
        exact hcomb ((a + z) / 2) _ ⟨fun _ h => by cases h; linarith, fun _ h => by cases h; linarith⟩
          (hsall ((a + z) / 2) ⟨fun _ h => by cases h; linarith, fun _ h => by cases h; linarith⟩)

lemma liftTable_eq_signSeq {n : ℕ} (i₀ : Fin n) (D : ℕ) (sLead : SignType)
    (g : Fin n → Polynomial ℝ) (h : LiftIdx n i₀ → Polynomial ℝ)
    (hpdeg : (g i₀).natDegree = D + 1)
    (hplead : SignType.sign (g i₀).leadingCoeff = sLead)
    (hother : ∀ j : {j : Fin n // j ≠ i₀}, h (Sum.inl j) = g j.1)
    (hderiv_eq : h (Sum.inr (Sum.inl ())) = (g i₀).derivative)
    (hrem_other : ∀ (j : {j : Fin n // j ≠ i₀}) (t : ℝ),
      g j.1 ≠ 0 → (g j.1).eval t = 0 →
      SignType.sign ((g i₀).eval t) = SignType.sign ((h (Sum.inr (Sum.inr (Sum.inl j)))).eval t))
    (hrem_deriv : ∀ (t : ℝ),
      (g i₀).derivative.eval t = 0 →
      SignType.sign ((g i₀).eval t) = SignType.sign ((h (Sum.inr (Sum.inr (Sum.inr ())))).eval t)) :
    liftTable n i₀ D sLead (signSeq h) = signSeq g := by
  classical
  have hpdeg1 : 1 ≤ (g i₀).natDegree := by omega
  have hpne : g i₀ ≠ 0 := by intro hz; rw [hz, Polynomial.natDegree_zero] at hpdeg; omega
  have hp'ne : (g i₀).derivative ≠ 0 := by
    intro hz
    have hlc := Polynomial.leadingCoeff_derivative (g i₀)
    rw [hz, Polynomial.leadingCoeff_zero, hpdeg] at hlc
    have hne1 : (g i₀).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hpne
    have hne2 : ((D + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero D)
    exact mul_ne_zero hne1 hne2 hlc.symm
  let Lh := (rootFinset h).sort (· ≤ ·)
  let s0 : ℝ := match Lh with | [] => 0 | a :: _ => a - 1
  let v0 : LiftIdx n i₀ → SignType := vec h s0
  have hs0_not : s0 ∉ rootFinset h := by
    cases hL : Lh with
    | nil =>
      intro hr
      have : s0 ∈ Lh := (Finset.mem_sort (· ≤ ·)).mpr hr
      rw [hL] at this; exact List.not_mem_nil this
    | cons a rest =>
      intro hr
      have hpair : Lh.Pairwise (· < ·) := sort_pairwise_lt (rootFinset h)
      have hmem : a - 1 ∈ Lh := (Finset.mem_sort (· ≤ ·)).mpr (by simpa [s0, hL] using hr)
      rw [hL] at hpair hmem
      rcases List.mem_cons.mp hmem with heq | h'
      · linarith
      · have := (List.pairwise_cons.mp hpair).1 (a - 1) h'
        linarith
  have hv0_nz : ∀ k : LiftIdx n i₀, v0 k ≠ 0 ↔ h k ≠ 0 := by
    intro k
    constructor
    · intro hne hk; rw [show v0 k = SignType.sign ((h k).eval s0) from rfl, hk] at hne; simp at hne
    · intro hne hz
      have : (h k).eval s0 = 0 := sign_eq_zero_iff.mp hz
      exact hs0_not ((mem_rootFinset_iff h s0).mpr ⟨k, hne, this⟩)
  -- Sub-roots finset S_sub and extended finset S_ext
  let S_sub : Finset ℝ :=
    (Finset.univ : Finset {j : Fin n // j ≠ i₀}).biUnion (fun j => (g j.1).roots.toFinset) ∪
    (g i₀).derivative.roots.toFinset
  let S_ext : Finset ℝ := S_sub ∪ (g i₀).roots.toFinset
  have hS_sub_iff : ∀ r : ℝ, r ∈ S_sub ↔
      (∃ j : {j : Fin n // j ≠ i₀}, g j.1 ≠ 0 ∧ (g j.1).eval r = 0) ∨
      (g i₀).derivative.eval r = 0 := by
    intro r
    simp only [S_sub, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Multiset.mem_toFinset, Polynomial.mem_roots hp'ne]
    constructor
    · rintro (⟨j, hj⟩ | hr)
      · left
        have hjne : g j.1 ≠ 0 := by
          intro hz; rw [hz, Polynomial.roots_zero] at hj; exact Multiset.notMem_zero r hj
        exact ⟨j, hjne, (Polynomial.mem_roots hjne).mp hj⟩
      · right; exact hr
    · rintro (⟨j, hjne, hjr⟩ | hr)
      · left; exact ⟨j, (Polynomial.mem_roots hjne).mpr hjr⟩
      · right; exact hr
  have hS_sub_sub_h : S_sub ⊆ rootFinset h := by
    intro r hr
    rcases (hS_sub_iff r).mp hr with ⟨j, hjne, hjr⟩ | hr'
    · refine (mem_rootFinset_iff h r).mpr ⟨Sum.inl j, ?_, ?_⟩
      · rwa [hother j]
      · rwa [hother j]
    · refine (mem_rootFinset_iff h r).mpr ⟨Sum.inr (Sum.inl ()), ?_, ?_⟩
      · rwa [hderiv_eq]
      · rwa [hderiv_eq]
  have hisSubRoot_iff : ∀ r : ℝ, isSubRoot v0 (vec h r) = true ↔ r ∈ S_sub := by
    intro r
    simp only [isSubRoot, decide_eq_true_eq, hS_sub_iff]
    constructor
    · rintro (⟨j, hj1, hj2⟩ | ⟨hd1, hd2⟩)
      · left
        have hjne : g j.1 ≠ 0 := by rw [← hother j]; exact (hv0_nz (Sum.inl j)).mp hj1
        have hjr : (g j.1).eval r = 0 := by
          rw [← hother j]; exact sign_eq_zero_iff.mp hj2
        exact ⟨j, hjne, hjr⟩
      · right
        rw [← hderiv_eq]; exact sign_eq_zero_iff.mp hd2
    · rintro (⟨j, hjne, hjr⟩ | hr')
      · left
        refine ⟨j, (hv0_nz (Sum.inl j)).mpr (by rwa [hother j]), ?_⟩
        simp [vec, hother j, hjr]
      · right
        refine ⟨(hv0_nz (Sum.inr (Sum.inl ()))).mpr (by rwa [hderiv_eq]), ?_⟩
        simp [vec, hderiv_eq, hr']
  have hinfer : ∀ r ∈ S_sub, inferPSign v0 (vec h r) = SignType.sign ((g i₀).eval r) := by
    intro r hr
    unfold inferPSign
    split_ifs with hex
    · have hspec := hex.choose_spec
      have hjne : g hex.choose.1 ≠ 0 := by
        rw [← hother hex.choose]; exact (hv0_nz (Sum.inl hex.choose)).mp hspec.1
      have hjr : (g hex.choose.1).eval r = 0 := by
        rw [← hother hex.choose]; exact sign_eq_zero_iff.mp hspec.2
      exact (hrem_other hex.choose r hjne hjr).symm
    · rcases (hS_sub_iff r).mp hr with ⟨j, hjne, hjr⟩ | hr'
      · exfalso
        apply hex
        exact ⟨j, (hv0_nz (Sum.inl j)).mpr (by rwa [hother j]), by simp [vec, hother j, hjr]⟩
      · exact (hrem_deriv r hr').symm
  have hcomb_pt : ∀ r : ℝ,
      combineVec i₀ (vec h r) (SignType.sign ((g i₀).eval r)) = vec g r := by
    intro r
    ext j
    unfold combineVec vec
    split_ifs with hj
    · subst hj; rfl
    · simp [hother ⟨j, hj⟩]
  have hroot_sub_ext : rootFinset g ⊆ S_ext := by
    intro r hr
    rcases (mem_rootFinset_iff g r).mp hr with ⟨j, hjne, hjr⟩
    by_cases hj : j = i₀
    · subst hj
      exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpne).mpr hjr))
    · exact Finset.mem_union_left _ ((hS_sub_iff r).mpr (Or.inl ⟨⟨j, hj⟩, hjne, hjr⟩))
  -- Filtered sample pairs
  let FP := (samplePairs Lh).filter (fun pr => isSubRoot v0 (vec h pr.1))
  have hchain : StrictChain (some s0) FP := by
    refine strictChain_filter _ (some s0) (samplePairs Lh) ?_
    cases hL : Lh with
    | nil => simp [samplePairs, StrictChain]
    | cons a rest =>
      have hpair : Lh.Pairwise (· < ·) := sort_pairwise_lt (rootFinset h)
      rw [hL] at hpair
      have hs0_eq : s0 = a - 1 := by simp [s0, hL]
      rw [hs0_eq]
      exact strictChain_samplePairs_aux a rest (a - 1) hpair (by linarith)
  have hFP_fst : FP.map Prod.fst = S_sub.sort (· ≤ ·) := by
    have hf := map_fst_filter_samplePairs (fun y => isSubRoot v0 (vec h y)) Lh
    change FP.map Prod.fst = Lh.filter (fun y => isSubRoot v0 (vec h y)) at hf
    rw [hf]
    refine pairwise_lt_eq_of_mem_iff
      ((sort_pairwise_lt (rootFinset h)).filter _) (sort_pairwise_lt S_sub) (fun r => ?_)
    rw [List.mem_filter, Finset.mem_sort, Finset.mem_sort, hisSubRoot_iff]
    exact ⟨fun ⟨_, hr⟩ => hr, fun hr => ⟨hS_sub_sub_h hr, hr⟩⟩
  -- Unfold liftTable
  unfold liftTable
  change (match splitAlt (sampleSigns h Lh) with
    | none => []
    | some (v0', pairs) =>
        let subPairs := pairs.filter (fun pr => isSubRoot v0' pr.1)
        compress (expandChain i₀ sLead v0' v0' (negInfSign (D + 1) sLead) subPairs)) = signSeq g
  rw [splitAlt_sampleSigns h Lh]
  dsimp only
  rw [List.filter_map]
  change compress (expandChain i₀ sLead v0 v0 (negInfSign (D + 1) sLead)
    (FP.map (fun pr => (vec h pr.1, vec h pr.2)))) = signSeq g
  rw [← compress_sampleSigns_eq_signSeq g S_ext hroot_sub_ext]
  congr 1
  -- Show expandChain ... = (samplePoints (S_ext.sort (· ≤ ·))).map (vec g)
  have hconst_other : ∀ (a b : Option ℝ) (s : ℝ),
      inOpen a b s → (∀ r ∈ S_sub, ¬ inOpen a b r) →
      ∀ (j : {j : Fin n // j ≠ i₀}) (t : ℝ), inOpen a b t →
        vec h s (Sum.inl j) = SignType.sign ((g j.1).eval t) := by
    intro a b s hs hno j t ht
    simp only [vec, hother j]
    by_cases hj0 : g j.1 = 0
    · simp [hj0]
    · refine sign_eval_eq_of_no_root (g j.1) (fun r hr1 hr2 hr0 => ?_)
      apply hno r ((hS_sub_iff r).mpr (Or.inl ⟨j, hj0, hr0⟩))
      exact ⟨fun x hx => lt_of_lt_of_le (lt_min (hs.1 x hx) (ht.1 x hx)) hr1,
             fun y hy => lt_of_le_of_lt hr2 (max_lt (hs.2 y hy) (ht.2 y hy))⟩
  have hno_deriv : ∀ (a b : Option ℝ),
      (∀ r ∈ S_sub, ¬ inOpen a b r) →
      ∀ t, inOpen a b t → (g i₀).derivative.eval t ≠ 0 := by
    intro a b hno t ht h0
    exact hno t ((hS_sub_iff t).mpr (Or.inr h0)) ht
  -- Key inductive lemma for tails starting at `some a`
  have htail_ind : ∀ (P : List (ℝ × ℝ)) (a m : ℝ),
      a ∈ S_sub → a < m → StrictChain (some m) P →
      (∀ r ∈ S_sub, a < r → r ∈ P.map Prod.fst) →
      (∀ r ∈ P.map Prod.fst, r ∈ S_sub) →
      vec g a :: expandChain i₀ sLead v0 (vec h m) (SignType.sign ((g i₀).eval a))
          (P.map (fun pr => (vec h pr.1, vec h pr.2))) =
        (samplePointsAux a ((S_ext.sort (· ≤ ·)).filter (fun r => decide (a < r)))).map (vec g) := by
    intro P
    induction P with
    | nil =>
      intro a m _ ham _ hcov _
      simp only [List.map_nil, expandChain]
      have hno : ∀ r ∈ S_sub, ¬ inOpen (some a) none r := fun r hr hrOpen =>
        List.not_mem_nil (hcov r hr (hrOpen.1 a rfl))
      have hmOpen : inOpen (some a) none m :=
        ⟨fun _ hx => by cases hx; exact ham, fun _ hy => none_ne_some_elim hy⟩
      have hfilt_pair : ((S_ext.sort (· ≤ ·)).filter (fun r => decide (a < r))).Pairwise (· < ·) :=
        (sort_pairwise_lt S_ext).filter _
      have hfilt_mem : ∀ r, r ∈ (S_ext.sort (· ≤ ·)).filter (fun r => decide (a < r)) ↔
          inOpen (some a) none r ∧ (g i₀).eval r = 0 := by
        intro r
        rw [List.mem_filter, Finset.mem_sort, decide_eq_true_eq]
        constructor
        · rintro ⟨hrExt, har⟩
          have hrOpen : inOpen (some a) none r :=
            ⟨fun _ hx => by cases hx; exact har, fun _ hy => none_ne_some_elim hy⟩
          rcases Finset.mem_union.mp hrExt with hrSub | hrP
          · exact absurd hrOpen (hno r hrSub)
          · exact ⟨hrOpen, (Polynomial.mem_roots hpne).mp (Multiset.mem_toFinset.mp hrP)⟩
        · rintro ⟨hrOpen, hr0⟩
          exact ⟨Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpne).mpr hr0)),
            hrOpen.1 a rfl⟩
      have hspec := expandInterval_match_some i₀ g h hpdeg1 a (b := none) (fun _ _ _ h => by cases h)
        (vec h m) (hconst_other (some a) none m hmOpen hno) (hno_deriv (some a) none hno)
        ((S_ext.sort (· ≤ ·)).filter (fun r => decide (a < r))) hfilt_pair hfilt_mem [] [] ⟨rfl, rfl⟩
      simpa [leftSign, rightSign, hplead] using hspec
    | cons zm rest ih =>
      rcases zm with ⟨z, m'⟩
      intro a m ha ham ⟨hmz, hzm', hchain'⟩ hcov hsub
      have hmz' : m < z := hmz m rfl
      have haz : a < z := lt_trans ham hmz'
      have hz_sub : z ∈ S_sub := hsub z (List.mem_cons_self ..)
      have hpw := strictChain_fst_pairwise (some m') rest hchain'
      have hno : ∀ r ∈ S_sub, ¬ inOpen (some a) (some z) r := by
        intro r hr ⟨hr1, hr2⟩
        have har : a < r := hr1 a rfl
        have hrz : r < z := hr2 z rfl
        rcases List.mem_cons.mp (hcov r hr har) with rfl | hr'
        · linarith
        · have := hpw.1 r hr' m' rfl
          linarith
      have hmOpen : inOpen (some a) (some z) m :=
        ⟨fun _ hx => by cases hx; exact ham, fun _ hy => by cases hy; exact hmz'⟩
      have hcov' : ∀ r ∈ S_sub, z < r → r ∈ rest.map Prod.fst := by
        intro r hr hzr
        rcases List.mem_cons.mp (hcov r hr (lt_trans haz hzr)) with rfl | hr'
        · linarith
        · exact hr'
      have hsub' : ∀ r ∈ rest.map Prod.fst, r ∈ S_sub :=
        fun r hr => hsub r (List.mem_cons_of_mem z hr)
      have ih_res := ih z m' hz_sub hzm' hchain' hcov' hsub'
      let L_in := (S_ext.sort (· ≤ ·)).filter (fun r => decide (a < r ∧ r < z))
      let L_after := (S_ext.sort (· ≤ ·)).filter (fun r => decide (z < r))
      have hsplit : (S_ext.sort (· ≤ ·)).filter (fun r => decide (a < r)) = L_in ++ (z :: L_after) := by
        refine pairwise_lt_eq_of_mem_iff ((sort_pairwise_lt S_ext).filter _) ?_ (fun r => ?_)
        · refine List.pairwise_append.mpr ⟨(sort_pairwise_lt S_ext).filter _,
            List.pairwise_cons.mpr ⟨fun w hw => ?_, (sort_pairwise_lt S_ext).filter _⟩,
            fun u hu w hw => ?_⟩
          · exact of_decide_eq_true (List.mem_filter.mp hw).2
          · have huz : u < z := (of_decide_eq_true (List.mem_filter.mp hu).2).2
            rcases List.mem_cons.mp hw with rfl | hw'
            · exact huz
            · exact lt_trans huz (of_decide_eq_true (List.mem_filter.mp hw').2)
        · simp only [L_in, L_after, List.mem_append, List.mem_cons, List.mem_filter,
            Finset.mem_sort, decide_eq_true_eq]
          constructor
          · rintro ⟨hrExt, har⟩
            rcases lt_trichotomy r z with hlt | rfl | hgt
            · exact Or.inl ⟨hrExt, har, hlt⟩
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨hrExt, hgt⟩)
          · rintro (⟨hrExt, har, _⟩ | rfl | ⟨hrExt, hzr⟩)
            · exact ⟨hrExt, har⟩
            · exact ⟨Finset.mem_union_left _ hz_sub, haz⟩
            · exact ⟨hrExt, lt_trans haz hzr⟩
      have hL_in_mem : ∀ r, r ∈ L_in ↔ inOpen (some a) (some z) r ∧ (g i₀).eval r = 0 := by
        intro r
        simp only [L_in, List.mem_filter, Finset.mem_sort, decide_eq_true_eq]
        constructor
        · rintro ⟨hrExt, har, hrz⟩
          have hrOpen : inOpen (some a) (some z) r :=
            ⟨fun _ hx => by cases hx; exact har, fun _ hy => by cases hy; exact hrz⟩
          rcases Finset.mem_union.mp hrExt with hrSub | hrP
          · exact absurd hrOpen (hno r hrSub)
          · exact ⟨hrOpen, (Polynomial.mem_roots hpne).mp (Multiset.mem_toFinset.mp hrP)⟩
        · rintro ⟨hrOpen, hr0⟩
          exact ⟨Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpne).mpr hr0)),
            hrOpen.1 a rfl, hrOpen.2 z rfl⟩
      have hspec := expandInterval_match_some i₀ g h hpdeg1 a (b := some z)
        (fun _ _ hx hy => by cases hx; cases hy; exact haz)
        (vec h m) (hconst_other (some a) (some z) m hmOpen hno) (hno_deriv (some a) (some z) hno)
        L_in ((sort_pairwise_lt S_ext).filter _) hL_in_mem (z :: L_after)
        (vec g z :: expandChain i₀ sLead v0 (vec h m') (SignType.sign ((g i₀).eval z))
          (rest.map (fun pr => (vec h pr.1, vec h pr.2))))
        ⟨L_after, rfl, ih_res.symm⟩
      rw [hsplit, ← hspec]
      simp only [List.map_cons, expandChain, leftSign, rightSign, hinfer z hz_sub,
        hcomb_pt z, List.append_assoc, List.singleton_append]
  -- Finish top-level (starting from none)
  cases hFP : FP with
  | nil =>
    have hS_sub_empty : S_sub = ∅ := by
      rw [hFP, List.map_nil] at hFP_fst
      exact Finset.eq_empty_iff_forall_notMem.mpr (fun r hr => by
        have : r ∈ S_sub.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hr
        rw [← hFP_fst] at this; exact List.not_mem_nil this)
    have hno : ∀ r ∈ S_sub, ¬ inOpen none none r := fun r hr => by rw [hS_sub_empty] at hr; cases hr
    have hs0Open : inOpen none none s0 := ⟨fun _ h => none_ne_some_elim h, fun _ h => none_ne_some_elim h⟩
    have hS_ext_mem : ∀ r, r ∈ S_ext.sort (· ≤ ·) ↔ inOpen none none r ∧ (g i₀).eval r = 0 := by
      intro r
      rw [Finset.mem_sort]
      simp only [S_ext, hS_sub_empty, Finset.empty_union, Multiset.mem_toFinset,
        Polynomial.mem_roots hpne, inOpen]
      simp
    have hspec := expandInterval_match_none i₀ g h hpdeg1 hother (b := none)
      v0 (hconst_other none none s0 hs0Open hno) (hno_deriv none none hno)
      (S_ext.sort (· ≤ ·)) (sort_pairwise_lt S_ext) hS_ext_mem [] [] ⟨rfl, rfl⟩
    simpa [List.map_nil, expandChain, leftSign, rightSign, hpdeg, hplead, sampleSigns] using hspec
  | cons zm rest =>
    rcases zm with ⟨z, m'⟩
    rw [hFP] at hchain hFP_fst
    rcases hchain with ⟨hs0z, hzm', hchain'⟩
    have hs0z' : s0 < z := hs0z s0 rfl
    have hz_sub : z ∈ S_sub := (Finset.mem_sort (· ≤ ·)).mp (hFP_fst ▸ List.mem_cons_self ..)
    have hpw := strictChain_fst_pairwise (some m') rest hchain'
    have hno : ∀ r ∈ S_sub, ¬ inOpen none (some z) r := by
      intro r hr ⟨_, hr2⟩
      have hrz : r < z := hr2 z rfl
      have hmem : r ∈ z :: rest.map Prod.fst := by
        change r ∈ ((z, m') :: rest).map Prod.fst
        rw [hFP_fst]
        exact (Finset.mem_sort (· ≤ ·)).mpr hr
      rcases List.mem_cons.mp hmem with rfl | hr'
      · linarith
      · have := hpw.1 r hr' m' rfl; linarith
    have hs0Open : inOpen none (some z) s0 :=
      ⟨fun _ hx => none_ne_some_elim hx, fun _ hy => by cases hy; exact hs0z'⟩
    have hcov' : ∀ r ∈ S_sub, z < r → r ∈ rest.map Prod.fst := by
      intro r hr hzr
      have hmem : r ∈ z :: rest.map Prod.fst := by
        change r ∈ ((z, m') :: rest).map Prod.fst
        rw [hFP_fst]
        exact (Finset.mem_sort (· ≤ ·)).mpr hr
      rcases List.mem_cons.mp hmem with rfl | hr'
      · linarith
      · exact hr'
    have hsub' : ∀ r ∈ rest.map Prod.fst, r ∈ S_sub := fun r hr =>
      (Finset.mem_sort (· ≤ ·)).mp (hFP_fst ▸ List.mem_cons_of_mem z hr)
    have htail_res := htail_ind rest z m' hz_sub hzm' hchain' hcov' hsub'
    let L_in := (S_ext.sort (· ≤ ·)).filter (fun r => decide (r < z))
    let L_after := (S_ext.sort (· ≤ ·)).filter (fun r => decide (z < r))
    have hsplit : S_ext.sort (· ≤ ·) = L_in ++ (z :: L_after) := by
      refine pairwise_lt_eq_of_mem_iff (sort_pairwise_lt S_ext) ?_ (fun r => ?_)
      · refine List.pairwise_append.mpr ⟨(sort_pairwise_lt S_ext).filter _,
          List.pairwise_cons.mpr ⟨fun w hw => of_decide_eq_true (List.mem_filter.mp hw).2,
            (sort_pairwise_lt S_ext).filter _⟩,
          fun u hu w hw => ?_⟩
        have huz : u < z := of_decide_eq_true (List.mem_filter.mp hu).2
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact huz
        · exact lt_trans huz (of_decide_eq_true (List.mem_filter.mp hw').2)
      · simp only [L_in, L_after, List.mem_append, List.mem_cons, List.mem_filter,
          Finset.mem_sort, decide_eq_true_eq]
        constructor
        · intro hrExt
          rcases lt_trichotomy r z with hlt | rfl | hgt
          · exact Or.inl ⟨hrExt, hlt⟩
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨hrExt, hgt⟩)
        · rintro (⟨hrExt, _⟩ | rfl | ⟨hrExt, _⟩)
          · exact hrExt
          · exact Finset.mem_union_left _ hz_sub
          · exact hrExt
    have hL_in_mem : ∀ r, r ∈ L_in ↔ inOpen none (some z) r ∧ (g i₀).eval r = 0 := by
      intro r
      simp only [L_in, List.mem_filter, Finset.mem_sort, decide_eq_true_eq]
      constructor
      · rintro ⟨hrExt, hrz⟩
        have hrOpen : inOpen none (some z) r :=
          ⟨fun _ hx => none_ne_some_elim hx, fun _ hy => by cases hy; exact hrz⟩
        rcases Finset.mem_union.mp hrExt with hrSub | hrP
        · exact absurd hrOpen (hno r hrSub)
        · exact ⟨hrOpen, (Polynomial.mem_roots hpne).mp (Multiset.mem_toFinset.mp hrP)⟩
      · rintro ⟨hrOpen, hr0⟩
        exact ⟨Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpne).mpr hr0)),
          hrOpen.2 z rfl⟩
    have hspec := expandInterval_match_none i₀ g h hpdeg1 hother (b := some z)
      v0 (hconst_other none (some z) s0 hs0Open hno) (hno_deriv none (some z) hno)
      L_in ((sort_pairwise_lt S_ext).filter _) hL_in_mem (z :: L_after)
      (vec g z :: expandChain i₀ sLead v0 (vec h m') (SignType.sign ((g i₀).eval z))
        (rest.map (fun pr => (vec h pr.1, vec h pr.2))))
      ⟨L_after, rfl, htail_res.symm, fun w hw => of_decide_eq_true (List.mem_filter.mp hw).2⟩
    unfold sampleSigns
    rw [hsplit, ← hspec]
    simp only [List.map_cons, expandChain, leftSign, rightSign, hpdeg, hplead,
      hinfer z hz_sub, hcomb_pt z, List.append_assoc, List.singleton_append]

/-! ### Section 5: Double Induction for `SignTableSemiAlg` -/

noncomputable def evalPoly {ι : Type*} (x : ι → ℝ) (P : Polynomial (MvPolynomial ι ℝ)) :
    Polynomial ℝ :=
  P.map (MvPolynomial.eval x)

def SignTableSemiAlg {ι α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Polynomial (MvPolynomial ι ℝ)) : Prop :=
  ∀ T : List (α → SignType),
    IsSemiAlg (fun x : ι → ℝ => signSeq (fun i => evalPoly x (P i)) = T)

def listsUpTo (γ : Type*) [Fintype γ] [DecidableEq γ] : ℕ → Finset (List γ)
  | 0 => {[]}
  | m + 1 => {[]} ∪ (Finset.univ ×ˢ listsUpTo γ m).image (fun p => p.1 :: p.2)

lemma mem_listsUpTo {γ : Type*} [Fintype γ] [DecidableEq γ] :
    ∀ (M : ℕ) (l : List γ), l ∈ listsUpTo γ M ↔ l.length ≤ M
  | 0, l => by
    simp only [listsUpTo, Finset.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
  | m + 1, l => by
    simp only [listsUpTo, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_product, Finset.mem_univ, true_and, mem_listsUpTo m]
    cases l with
    | nil => simp
    | cons a t =>
      simp only [List.length_cons, Nat.add_le_add_iff_right, reduceCtorEq, false_or]
      constructor
      · rintro ⟨⟨b, s⟩, hs, hEq⟩
        cases hEq
        exact hs
      · intro ht
        exact ⟨(a, t), ht, rfl⟩

lemma signSeq_evalPoly_length_le {ι α : Type*} [Fintype α]
    (P : α → Polynomial (MvPolynomial ι ℝ)) (x : ι → ℝ) :
    (signSeq (fun i => evalPoly x (P i))).length ≤ 2 * (∑ i : α, (P i).natDegree) + 1 := by
  rw [signSeq_length]
  have h1 := card_rootFinset_le (fun i => evalPoly x (P i))
  have h2 : ∑ i : α, (evalPoly x (P i)).natDegree ≤ ∑ i : α, (P i).natDegree :=
    Finset.sum_le_sum (fun i _ => Polynomial.natDegree_map_le)
  omega

lemma signTableSemiAlg_of_lift {ι α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (P : α → Polynomial (MvPolynomial ι ℝ))
    (Q : β → Polynomial (MvPolynomial ι ℝ))
    (U : (ι → ℝ) → Prop) (hU : IsSemiAlg U) (hQ : SignTableSemiAlg Q)
    (F : List (β → SignType) → List (α → SignType))
    (hF : ∀ x, U x → signSeq (fun i => evalPoly x (P i)) = F (signSeq (fun k => evalPoly x (Q k))))
    (T : List (α → SignType)) :
    IsSemiAlg (fun x => U x ∧ signSeq (fun i => evalPoly x (P i)) = T) := by
  classical
  let M := 2 * (∑ k : β, (Q k).natDegree) + 1
  let S := (listsUpTo (β → SignType) M).filter (fun T' => F T' = T)
  refine isSemiAlg_congr (fun x => ?_)
    (isSemiAlg_finset_exists S (fun T' x => U x ∧ signSeq (fun k => evalPoly x (Q k)) = T')
      (fun T' _ => isSemiAlg_and hU (hQ T')))
  constructor
  · rintro ⟨T', hT'S, hUx, hQx⟩
    rcases Finset.mem_filter.mp hT'S with ⟨_, hFT'⟩
    exact ⟨hUx, by rw [hF x hUx, hQx, hFT']⟩
  · rintro ⟨hUx, hPx⟩
    refine ⟨signSeq (fun k => evalPoly x (Q k)), ?_, hUx, rfl⟩
    refine Finset.mem_filter.mpr ⟨(mem_listsUpTo M _).mpr (signSeq_evalPoly_length_le Q x), ?_⟩
    rw [← hF x hUx, hPx]

lemma rootFinset_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (g : β → Polynomial ℝ) :
    rootFinset (g ∘ e) = rootFinset g := by
  ext r
  rw [mem_rootFinset_iff, mem_rootFinset_iff]
  constructor
  · rintro ⟨a, h1, h2⟩; exact ⟨e a, h1, h2⟩
  · rintro ⟨b, h1, h2⟩; exact ⟨e.symm b, by simpa using h1, by simpa using h2⟩

lemma signSeq_comp_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (g : β → Polynomial ℝ) :
    signSeq (g ∘ e) = (signSeq g).map (fun v i => v (e i)) := by
  unfold signSeq sampleSigns
  rw [rootFinset_comp_equiv e g, List.map_map]
  rfl

lemma signTableSemiAlg_equiv {ι α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (e : α ≃ β) (P : β → Polynomial (MvPolynomial ι ℝ)) (hP : SignTableSemiAlg P) :
    SignTableSemiAlg (P ∘ e) := by
  intro T
  have h := signTableSemiAlg_of_lift (P ∘ e) P (fun _ => True) isSemiAlg_true hP
    (fun T' => T'.map (fun v i => v (e i)))
    (fun x _ => by
      change signSeq ((fun b => evalPoly x (P b)) ∘ e) =
        (signSeq (fun b => evalPoly x (P b))).map (fun v i => v (e i))
      exact signSeq_comp_equiv e (fun b => evalPoly x (P b))) T
  exact isSemiAlg_congr (fun x => by simp) h

lemma evalPoly_natDegree_eq_iff {ι : Type*} (x : ι → ℝ)
    (p : Polynomial (MvPolynomial ι ℝ)) (k : ℕ) (_hk : k ≤ p.natDegree) :
    (evalPoly x p).natDegree = k ↔
      (∀ m ∈ Finset.Ioc k p.natDegree, MvPolynomial.eval x (p.coeff m) = 0) ∧
      (0 < k → MvPolynomial.eval x (p.coeff k) ≠ 0) := by
  have hle : ∀ d : ℕ, (evalPoly x p).natDegree ≤ d ↔
      ∀ m ∈ Finset.Ioc d p.natDegree, MvPolynomial.eval x (p.coeff m) = 0 := by
    intro d
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    constructor
    · intro h m hm
      have hdm : d < m := (Finset.mem_Ioc.mp hm).1
      simpa [evalPoly, Polynomial.coeff_map] using h m hdm
    · intro h m hm
      rw [evalPoly, Polynomial.coeff_map]
      by_cases hmp : m ≤ p.natDegree
      · exact h m (Finset.mem_Ioc.mpr ⟨hm, hmp⟩)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_le hmp), map_zero]
  constructor
  · intro heq
    refine ⟨(hle k).mp heq.le, fun hkpos => ?_⟩
    have hne : evalPoly x p ≠ 0 := by
      intro hz; rw [hz, Polynomial.natDegree_zero] at heq; omega
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr hne
    rw [Polynomial.leadingCoeff, heq, evalPoly, Polynomial.coeff_map] at hlc
    exact hlc
  · rintro ⟨hhi, hlo⟩
    have hdeg_le : (evalPoly x p).natDegree ≤ k := (hle k).mpr hhi
    by_cases hk0 : k = 0
    · omega
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hge : k ≤ (evalPoly x p).natDegree :=
        Polynomial.le_natDegree_of_ne_zero (by simpa [evalPoly, Polynomial.coeff_map] using hlo hkpos)
      omega

lemma isSemiAlg_evalPoly_natDegree_eq {ι : Type*} (p : Polynomial (MvPolynomial ι ℝ))
    (k : ℕ) (hk : k ≤ p.natDegree) :
    IsSemiAlg (fun x : ι → ℝ => (evalPoly x p).natDegree = k) := by
  refine isSemiAlg_congr (fun x => (evalPoly_natDegree_eq_iff x p k hk).symm) ?_
  refine isSemiAlg_and
    (isSemiAlg_finset_forall (Finset.Ioc k p.natDegree) _ (fun m _ => isSemiAlg_eq_zero (p.coeff m)))
    ?_
  by_cases hk0 : 0 < k
  · exact isSemiAlg_congr (fun x => by simp [hk0]) (isSemiAlg_ne_zero (p.coeff k))
  · exact isSemiAlg_congr (fun x => by simp [hk0]) isSemiAlg_true

theorem signTableSemiAlg_of_deg_le {ι : Type*} :
    ∀ (D c n : ℕ) (P : Fin n → Polynomial (MvPolynomial ι ℝ)),
      (∀ i, (P i).natDegree ≤ D) →
      (Finset.univ.filter (fun i => (P i).natDegree = D)).card ≤ c →
      SignTableSemiAlg P := by
  intro D
  induction D with
  | zero =>
    intro c n P hdeg _ T
    have hseq : ∀ x : ι → ℝ, signSeq (fun i => evalPoly x (P i)) =
        [fun i => SignType.sign (MvPolynomial.eval x ((P i).coeff 0))] := by
      intro x
      have hconst : ∀ i, evalPoly x (P i) = Polynomial.C (MvPolynomial.eval x ((P i).coeff 0)) := by
        intro i
        have hdi : (evalPoly x (P i)).natDegree = 0 :=
          Nat.le_zero.mp (le_trans Polynomial.natDegree_map_le (hdeg i))
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdi, evalPoly, Polynomial.coeff_map]
      have hroots : rootFinset (fun i => evalPoly x (P i)) = ∅ := by
        ext r
        simp only [Finset.notMem_empty, iff_false]
        intro hr
        rcases (mem_rootFinset_iff _ r).mp hr with ⟨i, hne, hev⟩
        rw [hconst i] at hne hev
        simp only [Polynomial.eval_C] at hev
        exact hne (by rw [hev, map_zero])
      unfold signSeq sampleSigns
      rw [hroots, Finset.sort_empty]
      simp only [samplePoints, List.map_cons, List.map_nil]
      congr 1
      ext i
      rw [vec, hconst i, Polynomial.eval_C]
    cases T with
    | nil =>
      refine isSemiAlg_congr (fun x => ?_) isSemiAlg_false
      rw [hseq x]; simp
    | cons v tl =>
      cases tl with
      | nil =>
        refine isSemiAlg_congr (fun x => ?_)
          (isSemiAlg_fintype_forall (fun i x => SignType.sign (MvPolynomial.eval x ((P i).coeff 0)) = v i)
            (fun i => isSemiAlg_sign ((P i).coeff 0) (v i)))
        rw [hseq x]
        simp [funext_iff]
      | cons _ _ =>
        refine isSemiAlg_congr (fun x => ?_) isSemiAlg_false
        rw [hseq x]; simp
  | succ D ihD =>
    intro c
    induction c with
    | zero =>
      intro n P hdeg hcard
      have hdeg' : ∀ i, (P i).natDegree ≤ D := by
        intro i
        have hne : (P i).natDegree ≠ D + 1 := by
          intro heq
          have hmem : i ∈ Finset.univ.filter (fun j => (P j).natDegree = D + 1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩
          have hpos := Finset.card_pos.mpr ⟨i, hmem⟩
          omega
        have := hdeg i
        omega
      exact ihD n n P hdeg' (Finset.card_filter_le _ _ |>.trans (by simp))
    | succ c ihC =>
      intro n P hdeg hcard T
      by_cases hle_c : (Finset.univ.filter (fun i => (P i).natDegree = D + 1)).card ≤ c
      · exact ihC n P hdeg hle_c T
      · have hpos : 0 < (Finset.univ.filter (fun i => (P i).natDegree = D + 1)).card := by omega
        rcases Finset.card_pos.mp hpos with ⟨i₀, hi₀⟩
        have hi₀_deg : (P i₀).natDegree = D + 1 := (Finset.mem_filter.mp hi₀).2
        -- Partition by actual real degree profile d : ∀ j, Fin ((P j).natDegree + 1)
        let DegProf := ∀ j : Fin n, Fin ((P j).natDegree + 1)
        let HasDeg (d : DegProf) (x : ι → ℝ) : Prop :=
          ∀ j : Fin n, (evalPoly x (P j)).natDegree = (d j).1
        have hHasDeg_sa : ∀ d : DegProf, IsSemiAlg (HasDeg d) := fun d =>
          isSemiAlg_fintype_forall (fun j x => (evalPoly x (P j)).natDegree = (d j).1)
            (fun j => isSemiAlg_evalPoly_natDegree_eq (P j) (d j).1 (Nat.lt_succ_iff.mp (d j).2))
        have hpart : ∀ x : ι → ℝ, signSeq (fun i => evalPoly x (P i)) = T ↔
            ∃ d : DegProf, HasDeg d x ∧ signSeq (fun i => evalPoly x (P i)) = T := by
          intro x
          constructor
          · intro hT
            let d : DegProf := fun j =>
              ⟨(evalPoly x (P j)).natDegree, Nat.lt_succ_of_le Polynomial.natDegree_map_le⟩
            exact ⟨d, fun j => rfl, hT⟩
          · rintro ⟨_, _, hT⟩; exact hT
        refine isSemiAlg_congr (fun x => (hpart x).symm)
          (isSemiAlg_fintype_exists (fun d x => HasDeg d x ∧ signSeq (fun i => evalPoly x (P i)) = T)
            (fun d => ?_))
        by_cases hdi₀ : (d i₀).1 < D + 1
        · -- Subcase A: leading coeff of P i₀ vanishes, truncate P i₀
          classical
          let P' : Fin n → Polynomial (MvPolynomial ι ℝ) :=
            Function.update P i₀ (truncPoly (P i₀) (d i₀).1)
          have hP'deg : ∀ i, (P' i).natDegree ≤ D + 1 := by
            intro i
            by_cases hi : i = i₀
            · subst hi
              simp only [P', Function.update_self]
              exact le_trans (natDegree_truncPoly_le _ _) (Nat.le_of_lt hdi₀)
            · simp only [P', Function.update_of_ne hi]
              exact hdeg i
          have hP'card : (Finset.univ.filter (fun i => (P' i).natDegree = D + 1)).card ≤ c := by
            have hsub : Finset.univ.filter (fun i => (P' i).natDegree = D + 1) ⊆
                (Finset.univ.filter (fun i => (P i).natDegree = D + 1)).erase i₀ := by
              intro i hi
              have hi_eq : (P' i).natDegree = D + 1 := (Finset.mem_filter.mp hi).2
              have hne : i ≠ i₀ := by
                intro h; subst i
                simp only [P', Function.update_self] at hi_eq
                have := natDegree_truncPoly_le (P i₀) (d i₀).1
                omega
              simp only [P', Function.update_of_ne hne] at hi_eq
              exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_eq⟩⟩
            have h1 := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hi₀] at h1
            omega
          have hP'_sa : SignTableSemiAlg P' := ihC n P' hP'deg hP'card
          refine signTableSemiAlg_of_lift P P' (HasDeg d) (hHasDeg_sa d) hP'_sa id (fun x hx => ?_) T
          congr 1
          funext i
          by_cases hi : i = i₀
          · subst i
            simp only [P', Function.update_self, evalPoly]
            exact (map_truncPoly_eq_of_natDegree_le (MvPolynomial.eval x) (P i₀) (d i₀).1 (hx i₀).le).symm
          · simp [P', Function.update_of_ne hi]
        · -- Subcase B: actual degree of P i₀ is D + 1
          have hdi₀_eq : (d i₀).1 = D + 1 := by
            have := Nat.lt_succ_iff.mp (d i₀).2
            omega
          -- Further split on sLead : SignType
          have hsplitLead : ∀ x : ι → ℝ, (HasDeg d x ∧ signSeq (fun i => evalPoly x (P i)) = T) ↔
              ∃ sLead : SignType,
                (HasDeg d x ∧ SignType.sign (MvPolynomial.eval x ((P i₀).coeff (D + 1))) = sLead) ∧
                signSeq (fun i => evalPoly x (P i)) = T := by
            intro x
            constructor
            · rintro ⟨hd, hT⟩
              exact ⟨SignType.sign (MvPolynomial.eval x ((P i₀).coeff (D + 1))), ⟨hd, rfl⟩, hT⟩
            · rintro ⟨_, ⟨hd, _⟩, hT⟩
              exact ⟨hd, hT⟩
          refine isSemiAlg_congr (fun x => (hsplitLead x).symm)
            (isSemiAlg_fintype_exists _ (fun sLead => ?_))
          let U (x : ι → ℝ) : Prop :=
            HasDeg d x ∧ SignType.sign (MvPolynomial.eval x ((P i₀).coeff (D + 1))) = sLead
          have hU_sa : IsSemiAlg U :=
            isSemiAlg_and (hHasDeg_sa d) (isSemiAlg_sign ((P i₀).coeff (D + 1)) sLead)
          -- Construct the reduced family Q : LiftIdx n i₀ → Polynomial R
          let Q : LiftIdx n i₀ → Polynomial (MvPolynomial ι ℝ)
            | Sum.inl j => truncPoly (P j.1) (d j.1).1
            | Sum.inr (Sum.inl ()) => (P i₀).derivative
            | Sum.inr (Sum.inr (Sum.inl j)) =>
                if 1 ≤ (d j.1).1 then premFormal (P i₀) (truncPoly (P j.1) (d j.1).1) (d j.1).1 else 0
            | Sum.inr (Sum.inr (Sum.inr ())) =>
                if 1 ≤ D then premFormal (P i₀) (P i₀).derivative D else 0
          have hQ_deg : ∀ k : LiftIdx n i₀, (Q k).natDegree ≤ D + 1 := by
            rintro (j | ⟨⟩ | j | ⟨⟩)
            · exact le_trans (natDegree_truncPoly_le _ _)
                (le_trans (Nat.lt_succ_iff.mp (d j.1).2) (hdeg j.1))
            · exact le_trans (Polynomial.natDegree_derivative_le _) (by omega)
            · dsimp only [Q]
              split_ifs with h1
              · have hlt := premFormal_natDegree_lt (P i₀) (truncPoly (P j.1) (d j.1).1) (d j.1).1
                  h1 (natDegree_truncPoly_le _ _)
                have hdj : (d j.1).1 ≤ D + 1 := le_trans (Nat.lt_succ_iff.mp (d j.1).2) (hdeg j.1)
                omega
              · simp
            · dsimp only [Q]
              split_ifs with h1
              · have hderiv_le : (P i₀).derivative.natDegree ≤ D := by
                  have := Polynomial.natDegree_derivative_le (P i₀); omega
                have hlt := premFormal_natDegree_lt (P i₀) (P i₀).derivative D h1 hderiv_le
                omega
              · simp
          have hQ_not_max : ∀ k : LiftIdx n i₀, (Q k).natDegree = D + 1 →
              ∃ j : {j : Fin n // j ≠ i₀}, k = Sum.inl j ∧ (P j.1).natDegree = D + 1 := by
            rintro (j | ⟨⟩ | j | ⟨⟩) hkeq
            · dsimp only [Q] at hkeq
              have h1 := natDegree_truncPoly_le (P j.1) (d j.1).1
              have h2 := Nat.lt_succ_iff.mp (d j.1).2
              have h3 := hdeg j.1
              exact ⟨j, rfl, by omega⟩
            · exfalso
              have := Polynomial.natDegree_derivative_le (P i₀)
              dsimp only [Q] at hkeq; omega
            · exfalso
              dsimp only [Q] at hkeq
              split_ifs at hkeq with h1
              · have hlt := premFormal_natDegree_lt (P i₀) (truncPoly (P j.1) (d j.1).1) (d j.1).1
                  h1 (natDegree_truncPoly_le _ _)
                have hdj : (d j.1).1 ≤ D + 1 := le_trans (Nat.lt_succ_iff.mp (d j.1).2) (hdeg j.1)
                omega
              · simp at hkeq
            · exfalso
              dsimp only [Q] at hkeq
              split_ifs at hkeq with h1
              · have hderiv_le : (P i₀).derivative.natDegree ≤ D := by
                  have := Polynomial.natDegree_derivative_le (P i₀); omega
                have hlt := premFormal_natDegree_lt (P i₀) (P i₀).derivative D h1 hderiv_le
                omega
              · simp at hkeq
          -- Transfer Q to Fin m via Fintype.equivFin
          let e := Fintype.equivFin (LiftIdx n i₀)
          let Qfin : Fin (Fintype.card (LiftIdx n i₀)) → Polynomial (MvPolynomial ι ℝ) := Q ∘ e.symm
          have hQfin_deg : ∀ i, (Qfin i).natDegree ≤ D + 1 := fun i => hQ_deg (e.symm i)
          have hQfin_card : (Finset.univ.filter (fun i => (Qfin i).natDegree = D + 1)).card ≤ c := by
            have hcard_eq : (Finset.univ.filter (fun i => (Qfin i).natDegree = D + 1)).card =
                (Finset.univ.filter (fun k : LiftIdx n i₀ => (Q k).natDegree = D + 1)).card := by
              refine Finset.card_bij (fun i _ => e.symm i)
                (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
                (fun _ _ _ _ h => e.symm.injective h)
                (fun k hk => ⟨e k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Qfin] using (Finset.mem_filter.mp hk).2⟩, e.symm_apply_apply k⟩)
            rw [hcard_eq]
            have hcard_le : (Finset.univ.filter (fun k : LiftIdx n i₀ => (Q k).natDegree = D + 1)).card ≤
                ((Finset.univ.filter (fun j : Fin n => (P j).natDegree = D + 1)).erase i₀).card := by
              refine Finset.card_le_card_of_injOn
                (fun k => match k with | Sum.inl j => j.1 | _ => i₀)
                (fun k hk => ?_) (fun k₁ hk₁ k₂ hk₂ heq => ?_)
              · rcases hQ_not_max k (Finset.mem_filter.mp hk).2 with ⟨j, rfl, hjdeg⟩
                exact Finset.mem_erase.mpr ⟨j.2, Finset.mem_filter.mpr ⟨Finset.mem_univ j.1, hjdeg⟩⟩
              · rcases hQ_not_max k₁ (Finset.mem_filter.mp hk₁).2 with ⟨j₁, rfl, _⟩
                rcases hQ_not_max k₂ (Finset.mem_filter.mp hk₂).2 with ⟨j₂, rfl, _⟩
                have : j₁ = j₂ := Subtype.ext heq
                rw [this]
            rw [Finset.card_erase_of_mem hi₀] at hcard_le
            omega
          have hQfin_sa : SignTableSemiAlg Qfin := ihC _ Qfin hQfin_deg hQfin_card
          have hQ_sa : SignTableSemiAlg Q := by
            have := signTableSemiAlg_equiv e Qfin hQfin_sa
            have heq : Qfin ∘ e = Q := by ext k; simp [Qfin]
            rwa [heq] at this
          refine signTableSemiAlg_of_lift P Q U hU_sa hQ_sa (liftTable n i₀ D sLead) (fun x hx => ?_) T
          rcases hx with ⟨hxd, hxsLead⟩
          have hpdeg_x : (evalPoly x (P i₀)).natDegree = D + 1 := by
            rw [hxd i₀, hdi₀_eq]
          have hplead_x : SignType.sign (evalPoly x (P i₀)).leadingCoeff = sLead := by
            rw [Polynomial.leadingCoeff, hpdeg_x, evalPoly, Polynomial.coeff_map]
            exact hxsLead
          have hother_x : ∀ j : {j : Fin n // j ≠ i₀},
              evalPoly x (Q (Sum.inl j)) = evalPoly x (P j.1) := fun j =>
            map_truncPoly_eq_of_natDegree_le (MvPolynomial.eval x) (P j.1) (d j.1).1 (hxd j.1).le
          have hderiv_x : evalPoly x (Q (Sum.inr (Sum.inl ()))) = (evalPoly x (P i₀)).derivative := by
            simp only [Q, evalPoly, Polynomial.derivative_map]
          have hrem_other_x : ∀ (j : {j : Fin n // j ≠ i₀}) (t : ℝ),
              evalPoly x (P j.1) ≠ 0 → (evalPoly x (P j.1)).eval t = 0 →
              SignType.sign ((evalPoly x (P i₀)).eval t) =
                SignType.sign ((evalPoly x (Q (Sum.inr (Sum.inr (Sum.inl j))))).eval t) := by
            intro j t hjne hjt
            have hdj_pos : 1 ≤ (d j.1).1 := by
              by_contra hlt
              have hdj0 : (evalPoly x (P j.1)).natDegree = 0 := by
                rw [hxd j.1]; omega
              have hc := Polynomial.eq_C_of_natDegree_eq_zero hdj0
              rw [hc, Polynomial.eval_C] at hjt
              rw [hc, hjt, map_zero] at hjne
              exact hjne rfl
            have hcj_ne : MvPolynomial.eval x ((truncPoly (P j.1) (d j.1).1).coeff (d j.1).1) ≠ 0 := by
              rw [coeff_truncPoly, if_pos le_rfl]
              have hlc := Polynomial.leadingCoeff_ne_zero.mpr hjne
              rw [Polynomial.leadingCoeff, hxd j.1, evalPoly, Polynomial.coeff_map] at hlc
              exact hlc
            have htrunc_ev : ((truncPoly (P j.1) (d j.1).1).map (MvPolynomial.eval x)).eval t = 0 := by
              rw [map_truncPoly_eq_of_natDegree_le (MvPolynomial.eval x) (P j.1) (d j.1).1 (hxd j.1).le]
              exact hjt
            have hres := sign_eval_eq_sign_premFormal (MvPolynomial.eval x) (P i₀)
              (truncPoly (P j.1) (d j.1).1) (d j.1).1 hdj_pos (natDegree_truncPoly_le _ _)
              hcj_ne t htrunc_ev
            simpa [Q, hdj_pos, evalPoly] using hres
          have hrem_deriv_x : ∀ (t : ℝ), (evalPoly x (P i₀)).derivative.eval t = 0 →
              SignType.sign ((evalPoly x (P i₀)).eval t) =
                SignType.sign ((evalPoly x (Q (Sum.inr (Sum.inr (Sum.inr ()))))).eval t) := by
            intro t ht
            have hpne_x : evalPoly x (P i₀) ≠ 0 := by
              intro hz; rw [hz, Polynomial.natDegree_zero] at hpdeg_x; omega
            have hderiv_deg : (evalPoly x (P i₀)).derivative.natDegree = D := by
              rw [Polynomial.natDegree_derivative, hpdeg_x]; omega
            have hderiv_ne : (evalPoly x (P i₀)).derivative ≠ 0 := by
              intro hz
              have hlc := Polynomial.leadingCoeff_derivative (evalPoly x (P i₀))
              rw [hz, Polynomial.leadingCoeff_zero, hpdeg_x] at hlc
              exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hpne_x)
                (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero D)) hlc.symm
            have hD_pos : 1 ≤ D := by
              by_contra hlt
              have hD0 : (evalPoly x (P i₀)).derivative.natDegree = 0 := by omega
              have hc := Polynomial.eq_C_of_natDegree_eq_zero hD0
              rw [hc, Polynomial.eval_C] at ht
              rw [hc, ht, map_zero] at hderiv_ne
              exact hderiv_ne rfl
            have hcd_ne : MvPolynomial.eval x ((P i₀).derivative.coeff D) ≠ 0 := by
              have hlc := Polynomial.leadingCoeff_ne_zero.mpr hderiv_ne
              rw [Polynomial.leadingCoeff, hderiv_deg, evalPoly, Polynomial.derivative_map,
                Polynomial.coeff_map] at hlc
              exact hlc
            have hderiv_le : (P i₀).derivative.natDegree ≤ D := by
              have := Polynomial.natDegree_derivative_le (P i₀); omega
            have hres := sign_eval_eq_sign_premFormal (MvPolynomial.eval x) (P i₀)
              (P i₀).derivative D hD_pos hderiv_le hcd_ne t
              (by simpa [evalPoly, Polynomial.derivative_map] using ht)
            simpa [Q, hD_pos, evalPoly] using hres
          exact (liftTable_eq_signSeq i₀ D sLead
            (fun i => evalPoly x (P i)) (fun k => evalPoly x (Q k))
            hpdeg_x hplead_x hother_x hderiv_x hrem_other_x hrem_deriv_x).symm

theorem signTableSemiAlg {ι : Type*} (n : ℕ) (P : Fin n → Polynomial (MvPolynomial ι ℝ)) :
    SignTableSemiAlg P := by
  let D := Finset.univ.sup (fun i => (P i).natDegree)
  exact signTableSemiAlg_of_deg_le D n n P
    (fun i => Finset.le_sup (f := fun i => (P i).natDegree) (Finset.mem_univ i))
    ((Finset.card_filter_le _ _).trans (by simp))

/-! ### Section 6: Single-Variable Projection, Multi-Variable Projection, and Main Theorem -/

lemma eval_optionEquivLeft {ι : Type*} (t : ℝ) (x : ι → ℝ) (p : MvPolynomial (Option ι) ℝ) :
    (evalPoly x (MvPolynomial.optionEquivLeft ℝ ι p)).eval t =
      MvPolynomial.eval (Option.elim' t x) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp [evalPoly, MvPolynomial.optionEquivLeft_apply, Polynomial.eval_C]
  | add p q ihp ihq =>
    simp only [evalPoly] at ihp ihq ⊢
    simp only [map_add, Polynomial.map_add, Polynomial.eval_add, ihp, ihq]
  | mul_X p o ih =>
    simp only [evalPoly] at ih ⊢
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, ih]
    congr 1
    cases o with
    | none =>
      simp [MvPolynomial.optionEquivLeft_apply]
    | some i =>
      simp [MvPolynomial.optionEquivLeft_apply]

lemma isSemiAlg_exists_real_row {ι : Type*}
    (row : Finset (MvPolynomial (Option ι) ℝ) × Finset (MvPolynomial (Option ι) ℝ)) :
    IsSemiAlg (fun x : ι → ℝ => ∃ t : ℝ, EvalRow (Option.elim' t x) row) := by
  classical
  let F : Finset (MvPolynomial (Option ι) ℝ) := row.1 ∪ row.2
  let e : F ≃ Fin F.card := F.equivFin
  let P : Fin F.card → Polynomial (MvPolynomial ι ℝ) :=
    fun i => MvPolynomial.optionEquivLeft ℝ ι (e.symm i).1
  let GoodVec (v : Fin F.card → SignType) : Prop :=
    (∀ i : Fin F.card, (e.symm i).1 ∈ row.1 → v i = 0) ∧
    (∀ i : Fin F.card, (e.symm i).1 ∈ row.2 → v i = 1)
  let M := 2 * (∑ i : Fin F.card, (P i).natDegree) + 1
  let GoodTables := (listsUpTo (Fin F.card → SignType) M).filter (fun T => ∃ v ∈ T, GoodVec v)
  refine isSemiAlg_congr (fun x => ?_)
    (isSemiAlg_finset_exists GoodTables (fun T x => signSeq (fun i => evalPoly x (P i)) = T)
      (fun T _ => signTableSemiAlg F.card P T))
  constructor
  · rintro ⟨T, hTG, hTx⟩
    rcases (Finset.mem_filter.mp hTG).2 with ⟨v, hvT, hv1, hv2⟩
    rw [← hTx] at hvT
    rcases exists_vec_eq_of_mem_signSeq _ hvT with ⟨t, ht⟩
    refine ⟨t, ?_, ?_⟩
    · intro p hp
      let i := e ⟨p, Finset.mem_union_left _ hp⟩
      have hi : (e.symm i).1 = p := by simp [i]
      have hv0 : v i = 0 := hv1 i (by simpa [hi] using hp)
      have hsi := congrFun ht i
      rw [hv0] at hsi
      have hev0 : (evalPoly x (P i)).eval t = 0 := sign_eq_zero_iff.mp hsi
      rw [← eval_optionEquivLeft t x p]
      simpa [P, hi] using hev0
    · intro p hp
      let i := e ⟨p, Finset.mem_union_right _ hp⟩
      have hi : (e.symm i).1 = p := by simp [i]
      have hv1' : v i = 1 := hv2 i (by simpa [hi] using hp)
      have hsi := congrFun ht i
      rw [hv1'] at hsi
      have hev1 : 0 < (evalPoly x (P i)).eval t := sign_eq_one_iff.mp hsi
      rw [← eval_optionEquivLeft t x p]
      simpa [P, hi] using hev1
  · rintro ⟨t, ht1, ht2⟩
    refine ⟨signSeq (fun i => evalPoly x (P i)), ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨(mem_listsUpTo M _).mpr (signSeq_evalPoly_length_le P x),
      vec (fun i => evalPoly x (P i)) t, vec_mem_signSeq _ t, ?_, ?_⟩
    · intro i hi
      simp only [vec, P, eval_optionEquivLeft]
      exact sign_eq_zero_iff.mpr (ht1 _ hi)
    · intro i hi
      simp only [vec, P, eval_optionEquivLeft]
      exact sign_eq_one_iff.mpr (ht2 _ hi)

lemma isSemiAlg_exists_real {ι : Type*} {S : (Option ι → ℝ) → Prop} (hS : IsSemiAlg S) :
    IsSemiAlg (fun x : ι → ℝ => ∃ t : ℝ, S (Option.elim' t x)) := by
  rcases hS with ⟨rows, hrows⟩
  have hrew : ∀ x : ι → ℝ, (∃ t : ℝ, S (Option.elim' t x)) ↔
      ∃ row ∈ rows, ∃ t : ℝ, EvalRow (Option.elim' t x) row := by
    intro x
    simp_rw [hrows]
    constructor
    · rintro ⟨t, row, hrow, hev⟩; exact ⟨row, hrow, t, hev⟩
    · rintro ⟨row, hrow, t, hev⟩; exact ⟨t, row, hrow, hev⟩
  refine isSemiAlg_congr (fun x => (hrew x).symm) ?_
  exact isSemiAlg_finset_exists rows _ (fun row _ => isSemiAlg_exists_real_row row)

lemma isSemiAlg_exists_fin :
    ∀ (r : ℕ) {ι : Type*} {S : (ι ⊕ Fin r → ℝ) → Prop},
      IsSemiAlg S → IsSemiAlg (fun x : ι → ℝ => ∃ y : Fin r → ℝ, S (Sum.elim x y))
  | 0, ι, S, hS => by
    let φ : MvPolynomial (ι ⊕ Fin 0) ℝ →+* MvPolynomial ι ℝ :=
      (MvPolynomial.aeval (Sum.elim MvPolynomial.X Fin.elim0 : ι ⊕ Fin 0 → MvPolynomial ι ℝ)).toRingHom
    have hφ : ∀ (x : ι → ℝ) (p : MvPolynomial (ι ⊕ Fin 0) ℝ),
        MvPolynomial.eval x (φ p) = MvPolynomial.eval (Sum.elim x Fin.elim0) p := by
      intro x p
      induction p using MvPolynomial.induction_on with
      | C a => simp [φ]
      | add p q ihp ihq => simp [map_add, ihp, ihq]
      | mul_X p v ih =>
        simp only [map_mul, ih]
        congr 1
        cases v with
        | inl i => simp [φ]
        | inr j => exact Fin.elim0 j
    have h0 := isSemiAlg_eval_hom φ (fun x => Sum.elim x Fin.elim0) hφ hS
    refine isSemiAlg_congr (fun x => ?_) h0
    constructor
    · intro hx; exact ⟨Fin.elim0, hx⟩
    · rintro ⟨y, hy⟩
      have hy0 : y = Fin.elim0 := funext (fun j => Fin.elim0 j)
      rwa [hy0] at hy
  | r + 1, ι, S, hS => by
    let e : Option (ι ⊕ Fin r) ≃ ι ⊕ Fin (r + 1) :=
      { toFun := fun o => match o with
          | none => Sum.inr 0
          | some (Sum.inl i) => Sum.inl i
          | some (Sum.inr j) => Sum.inr j.succ
        invFun := fun s => match s with
          | Sum.inl i => some (Sum.inl i)
          | Sum.inr j => Fin.cases none (fun k => some (Sum.inr k)) j
        left_inv := fun o => by
          rcases o with _ | (i | j) <;> simp
        right_inv := fun s => by
          rcases s with i | j
          · simp
          · refine Fin.cases ?_ (fun k => ?_) j <;> simp }
    have hS' : IsSemiAlg (fun z : Option (ι ⊕ Fin r) → ℝ => S (z ∘ e.symm)) :=
      isSemiAlg_rename e.symm hS
    have h1 : IsSemiAlg (fun xy : ι ⊕ Fin r → ℝ => ∃ t : ℝ, S ((Option.elim' t xy) ∘ e.symm)) :=
      isSemiAlg_exists_real hS'
    have h2 : IsSemiAlg (fun x : ι → ℝ => ∃ y : Fin r → ℝ,
        ∃ t : ℝ, S ((Option.elim' t (Sum.elim x y)) ∘ e.symm)) :=
      isSemiAlg_exists_fin r h1
    refine isSemiAlg_congr (fun x => ?_) h2
    have hcomp : ∀ (y : Fin r → ℝ) (t : ℝ),
        (Option.elim' t (Sum.elim x y)) ∘ e.symm = Sum.elim x (Fin.cons t y) := by
      intro y t
      ext s
      rcases s with i | j
      · simp [e]
      · refine Fin.cases ?_ (fun k => ?_) j <;> simp [e]
    constructor
    · rintro ⟨y, t, hst⟩
      rw [hcomp y t] at hst
      exact ⟨Fin.cons t y, hst⟩
    · rintro ⟨y, hy⟩
      refine ⟨Fin.tail y, y 0, ?_⟩
      rw [hcomp (Fin.tail y) (y 0), Fin.cons_self_tail]
      exact hy

end CohenHormanderQE

theorem OMA.solution : OMA.R_wp_connellys_blooming_conjecture_R1_H1_R1.H2 := by
  intro m r rows
  have hS : CohenHormanderQE.IsSemiAlg
      (fun z : Fin m ⊕ Fin r → ℝ => ∃ row ∈ rows, CohenHormanderQE.EvalRow z row) :=
    ⟨rows, fun _ => Iff.rfl⟩
  have hproj := CohenHormanderQE.isSemiAlg_exists_fin r hS
  have hcompl := CohenHormanderQE.isSemiAlg_not hproj
  rcases hcompl with ⟨baseRows, hbase⟩
  exact ⟨baseRows, hbase⟩
