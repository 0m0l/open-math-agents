-- Credit: @dynamicwebpaige
import OMAReductions.R_arxiv_2504_10927_R1

open FirstOrder FirstOrder.Language Polynomial

namespace OMA.Proof_arxiv_2504_10927_R1_H1

noncomputable section

/-! ### Section 1: Adically complete local rings are Henselian -/

private lemma henselianLocalRing_of_isAdicComplete
    (R : Type*) [CommRing R] [IsLocalRing R]
    (hcomp : IsAdicComplete (IsLocalRing.maximalIdeal R) R) :
    HenselianLocalRing R := by
  have : IsAdicComplete (IsLocalRing.maximalIdeal R) R := hcomp
  have : HenselianRing R (IsLocalRing.maximalIdeal R) :=
    IsAdicComplete.henselianRing R (IsLocalRing.maximalIdeal R)
  exact
    { toIsLocalRing := inferInstance
      is_henselian := fun f hf a₀ h₁ h₂ =>
        HenselianRing.is_henselian (I := IsLocalRing.maximalIdeal R) f hf a₀ h₁
          (h₂.map (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R))) }

/-! ### Section 2: Quadratic Newton iteration and nil-maximal-ideal local rings -/

private lemma isUnit_of_sub_mem_maximalIdeal
    {R : Type*} [CommRing R] [IsLocalRing R] {u v : R}
    (hu : IsUnit u) (hsub : v - u ∈ IsLocalRing.maximalIdeal R) : IsUnit v := by
  by_contra hv
  have hv_mem : v ∈ IsLocalRing.maximalIdeal R := by
    rwa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hu_mem : u ∈ IsLocalRing.maximalIdeal R := by
    have h := (IsLocalRing.maximalIdeal R).sub_mem hv_mem hsub
    simpa [sub_sub_cancel] using h
  exact (IsLocalRing.notMem_maximalIdeal.mpr hu) hu_mem

private lemma newton_quadratic_dvd
    {R : Type*} [CommRing R] [IsLocalRing R]
    (f : R[X]) (a₀ : R) (h₁ : f.eval a₀ ∈ IsLocalRing.maximalIdeal R)
    (h₂ : IsUnit (f.derivative.eval a₀)) :
    let a : ℕ → R := fun k =>
      Nat.recOn k a₀ (fun _ b => b - f.eval b * Ring.inverse (f.derivative.eval b))
    ∀ k : ℕ, (f.eval a₀ ∣ a k - a₀) ∧ (f.eval a₀ ^ (2 ^ k) ∣ f.eval (a k)) := by
  intro a k
  set r : R := f.eval a₀
  induction k with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [a]
    · simp [a, r]
  | succ k ih =>
    rcases ih with ⟨hdiff, heval⟩
    have ha_succ : a (k + 1) = a k - f.eval (a k) * Ring.inverse (f.derivative.eval (a k)) := rfl
    have hderiv_sub :
        f.derivative.eval (a k) - f.derivative.eval a₀ ∈ IsLocalRing.maximalIdeal R := by
      have hdvd : r ∣ f.derivative.eval (a k) - f.derivative.eval a₀ :=
        dvd_trans hdiff (Polynomial.sub_dvd_eval_sub (a k) a₀ f.derivative)
      rcases hdvd with ⟨q, hq⟩
      rw [hq]
      exact (IsLocalRing.maximalIdeal R).mul_mem_right q h₁
    have hu : IsUnit (f.derivative.eval (a k)) :=
      isUnit_of_sub_mem_maximalIdeal h₂ hderiv_sub
    set step : R := -(f.eval (a k) * Ring.inverse (f.derivative.eval (a k)))
    have ha_eq : a (k + 1) = a k + step := by
      rw [ha_succ, sub_eq_add_neg]
    have hstep_dvd_pow : r ^ (2 ^ k) ∣ step := by
      rcases heval with ⟨q, hq⟩
      refine ⟨-(q * Ring.inverse (f.derivative.eval (a k))), ?_⟩
      simp only [step, hq]
      ring
    have hr_dvd_pow : r ∣ r ^ (2 ^ k) := by
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hpos
      rw [ht, pow_add, pow_one]
      exact dvd_mul_right r (r ^ t)
    refine ⟨?_, ?_⟩
    · have hsub_eq : a (k + 1) - a₀ = (a k - a₀) + step := by
        rw [ha_eq]
        ring
      rw [hsub_eq]
      exact dvd_add hdiff (dvd_trans hr_dvd_pow hstep_dvd_pow)
    · obtain ⟨c, hc⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add f (a k) step
      have hlin : f.derivative.eval (a k) * step + f.eval (a k) = 0 := by
        have hinv : f.derivative.eval (a k) * Ring.inverse (f.derivative.eval (a k)) = 1 :=
          Ring.mul_inverse_cancel _ hu
        have hcalc : f.derivative.eval (a k) * step =
            -(f.eval (a k) * (f.derivative.eval (a k) * Ring.inverse (f.derivative.eval (a k)))) := by
          simp only [step]
          ring
        rw [hcalc, hinv, mul_one, neg_add_cancel]
      have hfeq : f.eval (a (k + 1)) = c * step ^ 2 := by
        rw [ha_eq, ← hc, add_assoc, hlin, add_zero]
      rw [hfeq]
      have hpow_eq : r ^ (2 ^ (k + 1)) = (r ^ (2 ^ k)) ^ 2 := by
        rw [← pow_mul, pow_succ]
      rw [hpow_eq]
      rcases hstep_dvd_pow with ⟨q, hq⟩
      refine ⟨c * q ^ 2, ?_⟩
      rw [hq]
      ring

private lemma henselianLocalRing_of_nil_maximalIdeal
    (R : Type*) [CommRing R] [IsLocalRing R]
    (hnil : ∀ x ∈ IsLocalRing.maximalIdeal R, IsNilpotent x) :
    HenselianLocalRing R := by
  refine { toIsLocalRing := inferInstance, is_henselian := ?_ }
  intro f _hf a₀ h₁ h₂
  obtain ⟨m, hm⟩ := hnil (f.eval a₀) h₁
  let a : ℕ → R := fun k =>
    Nat.recOn k a₀ (fun _ b => b - f.eval b * Ring.inverse (f.derivative.eval b))
  have hnewton := newton_quadratic_dvd f a₀ h₁ h₂ m
  rcases hnewton with ⟨hdiff, heval⟩
  refine ⟨a m, ?_, ?_⟩
  · show f.eval (a m) = 0
    have hle : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hle
    have hpow_zero : f.eval a₀ ^ (2 ^ m) = 0 := by
      rw [ht, pow_add, hm, zero_mul]
    rw [hpow_zero] at heval
    exact zero_dvd_iff.mp heval
  · rcases hdiff with ⟨q, hq⟩
    rw [hq]
    exact (IsLocalRing.maximalIdeal R).mul_mem_right q h₁

/-! ### Section 3: First-order axiomatization of Henselian local rings and transfer -/

private def monicEvalPoly (n : ℕ) : FreeCommRing (Fin (n + 2)) :=
  FreeCommRing.of (Fin.last (n + 1)) ^ (n + 1) +
    ∑ i : Fin (n + 1), FreeCommRing.of i.castSucc * FreeCommRing.of (Fin.last (n + 1)) ^ i.val

private def monicDerivPoly (n : ℕ) : FreeCommRing (Fin (n + 2)) :=
  ((n + 1 : ℕ) : FreeCommRing (Fin (n + 2))) * FreeCommRing.of (Fin.last (n + 1)) ^ n +
    ∑ j : Fin n,
      ((j.val + 1 : ℕ) : FreeCommRing (Fin (n + 2))) *
        FreeCommRing.of j.succ.castSucc *
        FreeCommRing.of (Fin.last (n + 1)) ^ j.val

private def polyOfCoeffs {T : Type*} [CommRing T] {n : ℕ} (c : Fin (n + 1) → T) : T[X] :=
  X ^ (n + 1) + ∑ i : Fin (n + 1), C (c i) * X ^ i.val

private lemma polyOfCoeffs_monic {T : Type*} [CommRing T] {n : ℕ} (c : Fin (n + 1) → T) :
    (polyOfCoeffs c).Monic := by
  by_cases hT : Subsingleton T
  · exact Subsingleton.elim _ _
  · have : Nontrivial T := not_subsingleton_iff_nontrivial.mp hT
    refine (monic_X_pow (n + 1)).add_of_left ?_
    rw [degree_X_pow]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    refine lt_of_le_of_lt (Finset.sup_le (a := (n : WithBot ℕ)) ?_) ?_
    · intro i _
      refine le_trans (Polynomial.degree_C_mul_X_pow_le i.val (c i)) ?_
      exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp i.isLt)
    · exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)

private lemma polyOfCoeffs_eval {T : Type*} [CommRing T] {n : ℕ}
    (c : Fin (n + 1) → T) (x : T) :
    (polyOfCoeffs c).eval x = x ^ (n + 1) + ∑ i : Fin (n + 1), c i * x ^ i.val := by
  simp [polyOfCoeffs, eval_finsetSum]

private lemma polyOfCoeffs_derivative_eval {T : Type*} [CommRing T] {n : ℕ}
    (c : Fin (n + 1) → T) (x : T) :
    (polyOfCoeffs c).derivative.eval x =
      ((n + 1 : ℕ) : T) * x ^ n +
        ∑ j : Fin n, ((j.val + 1 : ℕ) : T) * c j.succ * x ^ j.val := by
  simp only [polyOfCoeffs, derivative_add, derivative_X_pow_succ, map_sum,
    derivative_C_mul_X_pow, eval_add, eval_mul, eval_C, eval_pow, eval_X,
    eval_finsetSum]
  rw [Fin.sum_univ_succ]
  simp [mul_comm, mul_left_comm]

private lemma eq_polyOfCoeffs_of_monic {T : Type*} [CommRing T] {n : ℕ}
    (f : T[X]) (hf : f.Monic) (hd : f.natDegree = n + 1) :
    f = polyOfCoeffs (fun i : Fin (n + 1) => f.coeff i.val) := by
  have hlead : f.coeff (n + 1) = 1 := by
    rw [← hd]
    exact hf.coeff_natDegree
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow]
  rw [hd, Finset.sum_range_succ, hlead, C_1, one_mul, add_comm]
  simp only [polyOfCoeffs]
  congr 1
  exact (Fin.sum_univ_eq_sum_range (fun i => C (f.coeff i) * X ^ i) (n + 1)).symm

private lemma lift_monicEvalPoly {T : Type*} [CommRing T] {n : ℕ}
    (c : Fin (n + 1) → T) (x : T) :
    FreeCommRing.lift (Fin.snoc c x) (monicEvalPoly n) = (polyOfCoeffs c).eval x := by
  rw [polyOfCoeffs_eval]
  simp [monicEvalPoly]

private lemma lift_monicDerivPoly {T : Type*} [CommRing T] {n : ℕ}
    (c : Fin (n + 1) → T) (x : T) :
    FreeCommRing.lift (Fin.snoc c x) (monicDerivPoly n) = (polyOfCoeffs c).derivative.eval x := by
  rw [polyOfCoeffs_derivative_eval]
  simp only [monicDerivPoly, map_add, map_mul, map_natCast, map_pow, map_sum,
    FreeCommRing.lift_of, Fin.snoc_last, Fin.snoc_castSucc]

private def isUnitFormula {k : ℕ} (t : Language.ring.Term (Empty ⊕ Fin k)) :
    Language.ring.BoundedFormula Empty k :=
  BoundedFormula.ex
    ((t.relabel (Sum.map id Fin.castSucc) * Term.var (Sum.inr (Fin.last k))).bdEqual
      (1 : Language.ring.Term (Empty ⊕ Fin (k + 1))))

private lemma realize_isUnitFormula {T : Type*} [CommRing T] [FirstOrder.Ring.CompatibleRing T]
    {k : ℕ} (t : Language.ring.Term (Empty ⊕ Fin k)) (xs : Fin k → T) :
    (isUnitFormula t).Realize default xs ↔ IsUnit (t.realize (Sum.elim default xs)) := by
  simp only [isUnitFormula, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
    FirstOrder.Ring.realize_mul, FirstOrder.Ring.realize_one, Term.realize_relabel,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, isUnit_iff_exists_inv]
  have hcomp : ∀ u : T,
      Sum.elim (default : Empty → T) (Fin.snoc xs u) ∘ Sum.map id Fin.castSucc =
        Sum.elim default xs := by
    intro u
    funext z
    cases z with
    | inl e => exact Empty.elim e
    | inr i => simp
  simp_rw [hcomp]

private def tEvalA (n : ℕ) : Language.ring.Term (Empty ⊕ Fin (n + 2)) :=
  (FirstOrder.Ring.termOfFreeCommRing (monicEvalPoly n)).relabel Sum.inr

private def tDerivA (n : ℕ) : Language.ring.Term (Empty ⊕ Fin (n + 2)) :=
  (FirstOrder.Ring.termOfFreeCommRing (monicDerivPoly n)).relabel Sum.inr

private def evalBMap (n : ℕ) : Fin (n + 2) → Empty ⊕ Fin (n + 3) :=
  Fin.lastCases (Sum.inr (Fin.last (n + 2))) (fun i => Sum.inr i.castSucc.castSucc)

private def tEvalB (n : ℕ) : Language.ring.Term (Empty ⊕ Fin (n + 3)) :=
  (FirstOrder.Ring.termOfFreeCommRing (monicEvalPoly n)).relabel (evalBMap n)

private def tSubBA (n : ℕ) : Language.ring.Term (Empty ⊕ Fin (n + 3)) :=
  Term.var (Sum.inr (Fin.last (n + 2))) + -Term.var (Sum.inr (Fin.last (n + 1)).castSucc)

private def henselBody (n : ℕ) : Language.ring.BoundedFormula Empty (n + 2) :=
  ((isUnitFormula (tEvalA n)).not ⊓ isUnitFormula (tDerivA n)).imp
    (BoundedFormula.ex
      ((tEvalB n).bdEqual (0 : Language.ring.Term (Empty ⊕ Fin (n + 3))) ⊓
        (isUnitFormula (tSubBA n)).not))

private def henselSentence (n : ℕ) : Language.ring.Sentence :=
  (henselBody n).alls

private lemma realize_henselBody {T : Type*} [CommRing T] [IsLocalRing T]
    [FirstOrder.Ring.CompatibleRing T] (n : ℕ) (c : Fin (n + 1) → T) (a : T) :
    (henselBody n).Realize default (Fin.snoc c a) ↔
      ((polyOfCoeffs c).eval a ∈ IsLocalRing.maximalIdeal T →
        IsUnit ((polyOfCoeffs c).derivative.eval a) →
        ∃ b : T, (polyOfCoeffs c).IsRoot b ∧ b - a ∈ IsLocalRing.maximalIdeal T) := by
  have htA : (tEvalA n).realize (Sum.elim (default : Empty → T) (Fin.snoc c a)) =
      (polyOfCoeffs c).eval a := by
    simp [tEvalA, lift_monicEvalPoly]
  have htD : (tDerivA n).realize (Sum.elim (default : Empty → T) (Fin.snoc c a)) =
      (polyOfCoeffs c).derivative.eval a := by
    simp [tDerivA, lift_monicDerivPoly]
  have htB : ∀ b : T,
      (tEvalB n).realize (Sum.elim (default : Empty → T) (Fin.snoc (Fin.snoc c a) b)) =
        (polyOfCoeffs c).eval b := by
    intro b
    have hmap : Sum.elim (default : Empty → T) (Fin.snoc (Fin.snoc c a) b) ∘ evalBMap n =
        Fin.snoc c b := by
      funext j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [evalBMap]
      · simp [evalBMap]
    simp [tEvalB, hmap, lift_monicEvalPoly]
  have htSub : ∀ b : T,
      (tSubBA n).realize (Sum.elim (default : Empty → T) (Fin.snoc (Fin.snoc c a) b)) = b - a := by
    intro b
    simp [tSubBA, sub_eq_add_neg]
  simp only [henselBody, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
    FirstOrder.Ring.realize_zero, realize_isUnitFormula, htA, htD, htB, htSub,
    ← IsLocalRing.notMem_maximalIdeal, not_not, Polynomial.IsRoot, and_imp]

private lemma realize_henselSentence {T : Type*} [CommRing T] [IsLocalRing T]
    [FirstOrder.Ring.CompatibleRing T] (n : ℕ) :
    T ⊨ henselSentence n ↔
      ∀ (c : Fin (n + 1) → T) (a : T),
        (polyOfCoeffs c).eval a ∈ IsLocalRing.maximalIdeal T →
        IsUnit ((polyOfCoeffs c).derivative.eval a) →
        ∃ b : T, (polyOfCoeffs c).IsRoot b ∧ b - a ∈ IsLocalRing.maximalIdeal T := by
  simp only [Sentence.Realize, henselSentence, BoundedFormula.realize_alls]
  constructor
  · intro h c a
    exact (realize_henselBody n c a).mp (h (Fin.snoc c a))
  · intro h xs
    rw [← Fin.snoc_init_self xs]
    exact (realize_henselBody n (Fin.init xs) (xs (Fin.last (n + 1)))).mpr
      (h (Fin.init xs) (xs (Fin.last (n + 1))))

private lemma models_henselSentence_of_henselian {T : Type*} [CommRing T] [HenselianLocalRing T]
    [FirstOrder.Ring.CompatibleRing T] (n : ℕ) :
    T ⊨ henselSentence n := by
  rw [realize_henselSentence]
  intro c a h₁ h₂
  exact HenselianLocalRing.is_henselian (polyOfCoeffs c) (polyOfCoeffs_monic c) a h₁ h₂

private lemma henselianLocalRing_of_models_henselSentence {T : Type*} [CommRing T] [IsLocalRing T]
    [FirstOrder.Ring.CompatibleRing T] (hmod : ∀ n : ℕ, T ⊨ henselSentence n) :
    HenselianLocalRing T := by
  refine { toIsLocalRing := inferInstance, is_henselian := ?_ }
  intro f hf a₀ h₁ h₂
  cases hd : f.natDegree with
  | zero =>
    have hf1 : f = 1 := eq_one_of_monic_natDegree_zero hf hd
    rw [hf1, eval_one] at h₁
    exact False.elim ((IsLocalRing.notMem_maximalIdeal.mpr isUnit_one) h₁)
  | succ n =>
    have hfeq : f = polyOfCoeffs (fun i : Fin (n + 1) => f.coeff i.val) :=
      eq_polyOfCoeffs_of_monic f hf hd
    have hsent := (realize_henselSentence (T := T) n).mp (hmod n)
      (fun i : Fin (n + 1) => f.coeff i.val) a₀
    rw [← hfeq] at hsent
    exact hsent h₁ h₂

private lemma henselianLocalRing_of_elemEquiv
    (R S : Type) [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    (hS : HenselianLocalRing S)
    (heq :
      letI := FirstOrder.Ring.compatibleRingOfRing R
      letI := FirstOrder.Ring.compatibleRingOfRing S
      Language.ring.ElementarilyEquivalent R S) :
    HenselianLocalRing R := by
  let _ : FirstOrder.Ring.CompatibleRing R := FirstOrder.Ring.compatibleRingOfRing R
  let _ : FirstOrder.Ring.CompatibleRing S := FirstOrder.Ring.compatibleRingOfRing S
  have : HenselianLocalRing S := hS
  refine henselianLocalRing_of_models_henselSentence (T := R) ?_
  intro n
  exact (heq.realize_sentence (henselSentence n)).mpr (models_henselSentence_of_henselian n)

/-! ### Section 4: First-order IP refutations (divisibility and additive squares) -/

private def divFormula : Language.ring.Formula (Fin 1 ⊕ Fin 1) :=
  BoundedFormula.ex
    (Term.bdEqual
      (Term.var (Sum.inl (Sum.inr 0)))
      (Term.var (Sum.inl (Sum.inl 0)) * Term.var (Sum.inr (Fin.last 0))))

private lemma realize_divFormula {R : Type*} [CommRing R] [FirstOrder.Ring.CompatibleRing R]
    (x y : R) :
    divFormula.Realize (Sum.elim (fun _ : Fin 1 => x) (fun _ : Fin 1 => y)) ↔ x ∣ y := by
  simp [divFormula, Formula.Realize, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
    Fin.snoc_zero, dvd_def]

private lemma false_of_div_shattering
    (R : Type) [CommRing R]
    (hnip :
      letI := FirstOrder.Ring.compatibleRingOfRing R
      OMA.S_arxiv_2504_10927.IsNIP Language.ring R)
    (hdiv : ∀ n : ℕ, ∃ (a : Fin n → R) (b : Finset (Fin n) → R),
      ∀ (i : Fin n) (S : Finset (Fin n)), a i ∣ b S ↔ i ∈ S) :
    False := by
  let _ : FirstOrder.Ring.CompatibleRing R := FirstOrder.Ring.compatibleRingOfRing R
  refine hnip 1 1 divFormula ?_
  intro n
  obtain ⟨a, b, hab⟩ := hdiv n
  refine ⟨fun i _ => a i, fun S _ => b S, fun i S => ?_⟩
  rw [realize_divFormula (a i) (b S)]
  exact hab i S

private def addSquareFormula : Language.ring.Formula (Fin 1 ⊕ Fin 1) :=
  BoundedFormula.ex
    (Term.bdEqual
      (Term.var (Sum.inl (Sum.inl 0)) + Term.var (Sum.inl (Sum.inr 0)))
      (Term.var (Sum.inr (Fin.last 0)) * Term.var (Sum.inr (Fin.last 0))))

private lemma realize_addSquareFormula {R : Type*} [CommRing R] [FirstOrder.Ring.CompatibleRing R]
    (x y : R) :
    addSquareFormula.Realize (Sum.elim (fun _ : Fin 1 => x) (fun _ : Fin 1 => y)) ↔
      IsSquare (x + y) := by
  simp [addSquareFormula, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_bdEqual, Fin.snoc_zero, IsSquare]

private lemma false_of_addSquare_shattering
    (R : Type) [CommRing R]
    (hnip :
      letI := FirstOrder.Ring.compatibleRingOfRing R
      OMA.S_arxiv_2504_10927.IsNIP Language.ring R)
    (hsq : ∀ n : ℕ, ∃ (a : Fin n → R) (b : Finset (Fin n) → R),
      ∀ (i : Fin n) (S : Finset (Fin n)), IsSquare (a i + b S) ↔ i ∈ S) :
    False := by
  let _ : FirstOrder.Ring.CompatibleRing R := FirstOrder.Ring.compatibleRingOfRing R
  refine hnip 1 1 addSquareFormula ?_
  intro n
  obtain ⟨a, b, hab⟩ := hsq n
  refine ⟨fun i _ => a i, fun S _ => b S, fun i S => ?_⟩
  rw [realize_addSquareFormula (a i) (b S)]
  exact hab i S

end

end OMA.Proof_arxiv_2504_10927_R1_H1

theorem OMA.solution : OMA.R_arxiv_2504_10927_R1.H1 := by
  intro R _ _ hnip hcase
  rcases hcase with hcomp | hnil | ⟨S, hCS, hLS, hS, heq⟩ | hdiv | hsq
  · exact OMA.Proof_arxiv_2504_10927_R1_H1.henselianLocalRing_of_isAdicComplete R hcomp
  · exact OMA.Proof_arxiv_2504_10927_R1_H1.henselianLocalRing_of_nil_maximalIdeal R hnil
  · let _ : CommRing S := hCS
    let _ : IsLocalRing S := hLS
    have hHensS : HenselianLocalRing S := by
      rcases hS with hScomp | hSnil
      · exact OMA.Proof_arxiv_2504_10927_R1_H1.henselianLocalRing_of_isAdicComplete S hScomp
      · exact OMA.Proof_arxiv_2504_10927_R1_H1.henselianLocalRing_of_nil_maximalIdeal S hSnil
    exact OMA.Proof_arxiv_2504_10927_R1_H1.henselianLocalRing_of_elemEquiv R S hHensS heq
  · exact False.elim (OMA.Proof_arxiv_2504_10927_R1_H1.false_of_div_shattering R hnip hdiv)
  · exact False.elim (OMA.Proof_arxiv_2504_10927_R1_H1.false_of_addSquare_shattering R hnip hsq)
