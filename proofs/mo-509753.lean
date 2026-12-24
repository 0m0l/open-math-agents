import OMAStatements.S_mo_509753

open OMA.S_mo_509753

namespace OMA.P_mo_509753

open scoped BigOperators

variable {n : ℕ} {c : Fin (n + 1) →₀ ℕ}

lemma prod_letters (w : Position n → Fin (n + 1)) (s : Finset (Position n)) :
    (∏ i ∈ s, MvPolynomial.X (w i) : MvPolynomial (Fin (n + 1)) ℕ) =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (w i) 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
    change MvPolynomial.monomial (Finsupp.single (w i) 1) 1 * _ = _
    rw [MvPolynomial.monomial_mul, one_mul]

lemma coefficient_card [Fintype (Word n c)] :
    chernCoefficient n c = Fintype.card (Word n c) := by
  classical
  unfold chernCoefficient
  have hexpand :
      (∏ _i : Position n, ∑ j : Fin (n + 1), MvPolynomial.X j : MvPolynomial (Fin (n + 1)) ℕ) =
        (∑ j : Fin (n + 1), MvPolynomial.X j) ^ (n + 1) := by
    rw [Finset.prod_const, Finset.card_univ, ZMod.card]
  rw [← hexpand]
  rw [Fintype.prod_sum, MvPolynomial.coeff_sum]
  have hprod (w : Position n → Fin (n + 1)) :
      (∏ i, MvPolynomial.X (w i) : MvPolynomial (Fin (n + 1)) ℕ) =
        MvPolynomial.monomial (content n w) 1 := prod_letters w Finset.univ
  simp_rw [hprod, MvPolynomial.coeff_monomial]
  rw [Finset.sum_boole, Fintype.card_subtype]
  rfl

lemma weight_sum (w : Word n c) (h : ∑ j : Fin (n + 1), j.val * c j = n) :
    ∑ i, (w.val i).val = n := by
  refine Eq.trans ?_ ((congrArg (fun d : Fin (n + 1) →₀ ℕ => ∑ j, j.val * d j)
    w.property).trans h)
  unfold content
  simp_rw [Finsupp.finsetSum_apply, Finset.mul_sum, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp

def phase (w : Word n c) : Position n :=
  ∑ i, i * ((w.val i).val : Position n)

lemma phase_rotate (h : ∑ j : Fin (n + 1), j.val * c j = n)
    (k : Position n) (w : Word n c) : phase (rotate n c k w) = phase w + k := by
  have hw : (∑ i, ((w.val i).val : Position n)) = (n : Position n) := by
    simpa only [Nat.cast_sum] using congrArg (fun m : ℕ => (m : Position n)) (weight_sum w h)
  have hz : (n : Position n) + 1 = 0 := ZMod.natCast_self' n
  calc
    phase (rotate n c k w) = ∑ i, (i - k) * ((w.val i).val : Position n) := by
      have hs := Equiv.sum_comp (Equiv.addRight k)
        (fun i => (i - k) * ((w.val i).val : Position n))
      change (∑ i, (i + k - k) * ((w.val (i + k)).val : Position n)) = _ at hs
      change (∑ i, i * ((w.val (i + k)).val : Position n)) = _
      simpa only [add_sub_cancel_right] using hs
    _ = phase w - k * (n : Position n) := by
      simp only [phase, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hw]
    _ = phase w + k := by
      linear_combination -k * hz

lemma rotate_add (a b : Position n) (w : Word n c) :
    rotate n c a (rotate n c b w) = rotate n c (a + b) w := by
  apply Subtype.ext
  funext i
  exact congrArg w.val (add_assoc i a b)

lemma rotate_zero (w : Word n c) : rotate n c 0 w = w := by
  apply Subtype.ext
  funext i
  exact congrArg w.val (add_zero i)

abbrev Fiber (n : ℕ) (c : Fin (n + 1) →₀ ℕ) := {w : Word n c // phase w = 0}

noncomputable def normWord (h : ∑ j : Fin (n + 1), j.val * c j = n) (w : Word n c) : Fiber n c :=
  ⟨rotate n c (-phase w) w, by rw [phase_rotate h, add_neg_cancel]⟩

lemma norm_rotate (h : ∑ j : Fin (n + 1), j.val * c j = n)
    (k : Position n) (w : Word n c) : normWord h (rotate n c k w) = normWord h w := by
  apply Subtype.ext
  change rotate n c (-phase (rotate n c k w)) (rotate n c k w) = _
  rw [phase_rotate h, rotate_add]
  congr 1
  abel

lemma restore (h : ∑ j : Fin (n + 1), j.val * c j = n)
    (w : Word n c) : rotate n c (phase w) (normWord h w).val = w := by
  change rotate n c (phase w) (rotate n c (-phase w) w) = w
  rw [rotate_add, add_neg_cancel, rotate_zero]

lemma norm_fixed (h : ∑ j : Fin (n + 1), j.val * c j = n)
    (w : Fiber n c) : normWord h w.val = w := by
  apply Subtype.ext
  change rotate n c (-phase w.val) w.val = w.val
  rw [w.property, neg_zero, rotate_zero]

noncomputable def wordEquiv (h : ∑ j : Fin (n + 1), j.val * c j = n) :
    Word n c ≃ Position n × Fiber n c where
  toFun w := (phase w, normWord h w)
  invFun x := rotate n c x.1 x.2.val
  left_inv := restore h
  right_inv := by
    rintro ⟨k, w⟩
    exact Prod.ext (by simp [phase_rotate h, w.property])
      ((norm_rotate h k w.val).trans (norm_fixed h w))

lemma char_add (χ : Multiplicative (Position n) →* ℂˣ) (a b : Position n) :
    characterValue χ (a + b) = characterValue χ a * characterValue χ b := by
  change (↑(χ (Multiplicative.ofAdd a * Multiplicative.ofAdd b)) : ℂ) = _
  rw [map_mul, Units.val_mul]
  rfl

noncomputable def spaceEquiv (h : ∑ j : Fin (n + 1), j.val * c j = n)
    (χ : Multiplicative (Position n) →* ℂˣ) : characterSpace n c χ ≃ₗ[ℂ] (Fiber n c → ℂ) where
  toFun f w := f.val w.val
  invFun g := ⟨fun w => characterValue χ (phase w) * g (normWord h w), by
    intro k w
    dsimp only
    rw [phase_rotate h, norm_rotate h, char_add]
    ac_rfl⟩
  left_inv f := by
    apply Subtype.ext
    funext w
    have hf : ∀ k w, f.val (rotate n c k w) = characterValue χ k * f.val w := f.property
    exact (hf (phase w) (normWord h w).val).symm.trans (congrArg f.val (restore h w))
  right_inv g := by
    funext w
    change characterValue χ (phase w.val) * g (normWord h w.val) = g w
    simp [w.property, norm_fixed h, characterValue, show Multiplicative.ofAdd (0 : Position n) = 1 from rfl]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end OMA.P_mo_509753

open OMA.P_mo_509753

theorem OMA.solution : type_of% @OMA.S_mo_509753.main := by
  classical
  intro n c h χ
  letI : Fintype (Word n c) := Fintype.ofFinite _
  letI : Fintype (Fiber n c) := Fintype.ofFinite _
  rw [coefficient_card, (spaceEquiv h χ).finrank_eq, Module.finrank_pi]
  rw [Fintype.card_congr (wordEquiv h), Fintype.card_prod, ZMod.card]
