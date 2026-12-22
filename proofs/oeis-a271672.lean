import OMAStatements.S_oeis_a271672

/-!
# Nine-dimensional f.c.c. excursions (OEIS A271672)

Both conjectures are proved via the same 26-state moment system. Four
polynomial constraints on the state at integer shifts kill the first
telescoper's remainder. A different linear constraint, proved by formal
differentiation and induction on coefficients, kills the second remainder.

All polynomial identities use exact integer arithmetic: a norm bound
lifts each evaluation at a single integer to an identity. The modular
linear systems used to generate some of the coefficients are *not*
assumptions of the proof. Only the resulting witnesses are checked.

Credits:
* The all-dimension moment construction and norm lemmas below are from
  @shubhamphal's merged proof of A271670:
  https://github.com/lefttosolve2/open-math-agents/blob/4a69afa0e5d556d8de3bdac67426b2847429f541/proofs/oeis-a271670.lean#L949-L3743
  and lines 5481–5590, 5621–5692 of that file.
* @DoyeonKim3604's public A271672 notes (2026-12-12 03:24 and 03:28)
  supplied the four shift invariants and the differential invariant.
* C. Koutschan, http://www.koutschan.de/data/fcc1/fcc9_rec.txt
  (SHA-256 c973f56f30ec9eff029f4dbf0fb9f2d29301eda5fc4c9bd14bf9fde7683526a3)
  and http://www.koutschan.de/data/fcc1/fcc9_mop.txt
  (SHA-256 92ab7ec4b6dfe81d864e918151675e090443350bc16d49566890cf292e70bdb4).
  The kernel reconstructs all but the highest recurrence coefficient
  and the top eight differential coefficients.
-/

namespace F9

/-!
## Part I. All-dimension face-centered cubic excursions and formal Hubbard-Stratonovich reduction
-/

/-- Unordered pairs of distinct coordinates in `Fin d`, represented by `p.1 < p.2`. -/
private abbrev CoordinatePairD (d : ℕ) := {p : Fin d × Fin d // p.1 < p.2}

/-- Allowed nearest-neighbor steps on the `d`-dimensional face-centered cubic lattice. -/
private abbrev StepD (d : ℕ) := CoordinatePairD d × Bool × Bool

/-- Displacement of a `d`-dimensional face-centered cubic step along coordinate `i`. -/
private noncomputable def stepVectorD (d : ℕ) (s : StepD d) (i : Fin d) : ℤ :=
  if i = s.1.val.1 then (if s.2.1 then 1 else -1)
  else if i = s.1.val.2 then (if s.2.2 then 1 else -1)
  else 0

/-- Number of `n`-step excursions returning to the origin on the `d`-dimensional f.c.c. lattice. -/
private noncomputable def excursions (d n : ℕ) : ℕ :=
  Fintype.card {w : Fin n → StepD d //
    ∀ i : Fin d, ∑ t : Fin n, stepVectorD d (w t) i = 0}

/-- Coordination number `2 d (d - 1)` of the `d`-dimensional face-centered cubic lattice. -/
private noncomputable def stepCount (d : ℕ) : ℕ := 2 * d * (d - 1)

/-- Formal return-probability (lattice Green) generating series `P_d(X)` over `ℚ`. -/
private noncomputable def greenSeries (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (excursions d n : ℚ) / (stepCount d : ℚ) ^ n

/-- Formal exponential generating series `F_d(t) = sum_n a_d(n) t^n / n!` over `ℚ`. -/
private noncomputable def egfSeries (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (excursions d n : ℚ) / (Nat.factorial n : ℚ)

/-- Number of times coordinate `i` occurs in a sequence `p` of `n` coordinate pairs. -/
private noncomputable def pairIncidence (d n : ℕ) (p : Fin n → CoordinatePairD d) (i : Fin d) : ℕ :=
  (Finset.univ.filter fun t : Fin n => i = (p t).val.1 ∨ i = (p t).val.2).card

/-- One-dimensional Laurent constant-term moment `[x^0] (x + x^{-1})^m`. -/
private noncomputable def centralMoment (m : ℕ) : ℚ :=
  if m % 2 = 0 then (Nat.choose m (m / 2) : ℚ) else 0

/-- Formal bivariate power series `sum_{a, b >= 0} f a b y^a t^b` over `ℚ`. -/
private abbrev BivSeries := ℕ → ℕ → ℚ

/-- Cauchy product of two formal bivariate power series in `ℚ[[y, t]]`. -/
private noncomputable def bivMul (f g : BivSeries) : BivSeries :=
  fun a b => ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
    f i j * g (a - i) (b - j)

/-- Multiplicative `d`-th power of a formal bivariate power series in `ℚ[[y, t]]`. -/
private noncomputable def bivPow (f : BivSeries) : ℕ → BivSeries
  | 0 => fun a b => if a = 0 ∧ b = 0 then 1 else 0
  | d + 1 => bivMul (bivPow f d) f

/-- Formal partial derivative with respect to `y` on `ℚ[[y, t]]`. -/
private noncomputable def bivDerivY (f : BivSeries) : BivSeries :=
  fun a b => ((a + 1 : ℕ) : ℚ) * f (a + 1) b

/-- Formal partial derivative with respect to `t` on `ℚ[[y, t]]`. -/
private noncomputable def bivDerivT (f : BivSeries) : BivSeries :=
  fun a b => ((b + 1 : ℕ) : ℚ) * f a (b + 1)

/-- Multiplication by `y` on `ℚ[[y, t]]`. -/
private noncomputable def bivMulY (f : BivSeries) : BivSeries
  | 0, _ => 0
  | a' + 1, b => f a' b

/-- Multiplication by `t` on `ℚ[[y, t]]`. -/
private noncomputable def bivMulT (f : BivSeries) : BivSeries
  | _, 0 => 0
  | a, b' + 1 => f a b'

/-- Backward-heat operator `(d/dt + (1/2) d^2/dy^2)` on `ℚ[[y, t]]`. -/
private noncomputable def bivHeat (f : BivSeries) : BivSeries :=
  fun a b => bivDerivT f a b + (1 / 2 : ℚ) * bivDerivY (bivDerivY f) a b

/-- One-dimensional Hubbard-Stratonovich factor `u(y, t) = [x^0] exp(y s - t s^2 / 2)`. -/
private noncomputable def uFactor : BivSeries :=
  fun a b => (-1 : ℚ) ^ b * centralMoment (a + 2 * b) /
    ((Nat.factorial a : ℚ) * (Nat.factorial b : ℚ) * (2 : ℚ) ^ b)

/-- First `y`-derivative factor `v(y, t) = u_y(y, t)`. -/
private noncomputable def vFactor : BivSeries := bivDerivY uFactor

/-- Shifted second `y`-derivative factor `w(y, t) = u_{yy}(y, t) - 4 u(y, t)`. -/
private noncomputable def wFactor : BivSeries :=
  fun a b => bivDerivY vFactor a b - 4 * uFactor a b

/-- Standard Gaussian even moment `(2 k - 1)!! = (2 k)! / (2^k k!)`. -/
private noncomputable def gaussMoment : ℕ → ℚ
  | 0 => 1
  | k + 1 => (2 * (k : ℚ) + 1) * gaussMoment k

/-- Coefficient of `t^n` in the formal centered-variance-`t` Gaussian expectation `E_t[f]`. -/
private noncomputable def gaussExpect (f : BivSeries) (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1), gaussMoment k * f (2 * k) (n - k)

private lemma bool_sign_zero_card {α : Type*} [Fintype α] [DecidableEq α] :
    ((Fintype.card {σ : α → Bool //
      ∑ x : α, (if σ x then (1 : ℤ) else -1) = 0} : ℕ) : ℚ) =
      centralMoment (Fintype.card α) := by
  let m := Fintype.card α
  have hsum : ∀ σ : α → Bool,
      (∑ x : α, (if σ x then (1 : ℤ) else -1)) =
        2 * ((Finset.univ.filter fun x : α => σ x = true).card : ℤ) - (m : ℤ) := by
    intro σ
    let T := Finset.univ.filter fun x : α => σ x = true
    let F := Finset.univ.filter fun x : α => σ x = false
    have hsplit : (Finset.univ : Finset α) = T ∪ F := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, T, F]
      cases σ x <;> simp only [Bool.false_eq_true, or_true, Bool.true_eq_false, or_false]
    have hdisj : Disjoint T F :=
      Finset.disjoint_filter.2 fun _ _ h1 h2 => by rw [h1] at h2; cases h2
    have hcard : (T.card : ℤ) + (F.card : ℤ) = (m : ℤ) := by
      have hm : m = T.card + F.card := by
        change (Finset.univ : Finset α).card = T.card + F.card
        rw [hsplit, Finset.card_union_of_disjoint hdisj]
      exact_mod_cast hm.symm
    have hT : ∑ x ∈ T, (if σ x then (1 : ℤ) else -1) = (T.card : ℤ) := by
      have : ∀ x ∈ T, (if σ x then (1 : ℤ) else -1) = 1 := fun x hx => by
        rw [(Finset.mem_filter.1 hx).2]; rfl
      rw [Finset.sum_congr rfl this]; simp only [Finset.sum_const, Int.nsmul_eq_mul, mul_one]
    have hF : ∑ x ∈ F, (if σ x then (1 : ℤ) else -1) = -(F.card : ℤ) := by
      have : ∀ x ∈ F, (if σ x then (1 : ℤ) else -1) = -1 := fun x hx => by
        rw [(Finset.mem_filter.1 hx).2]; rfl
      rw [Finset.sum_congr rfl this]; simp only [Int.reduceNeg, Finset.sum_neg_distrib,
        Finset.sum_const, Int.nsmul_eq_mul, mul_one]
    have htot : (∑ x : α, (if σ x then (1 : ℤ) else -1)) = (T.card : ℤ) - (F.card : ℤ) := by
      conv_lhs => rw [hsplit]
      rw [Finset.sum_union hdisj, hT, hF]; ring1
    rw [htot]; change (T.card : ℤ) - (F.card : ℤ) = 2 * (T.card : ℤ) - (m : ℤ); omega
  change _ = centralMoment m
  by_cases he : m % 2 = 0
  · rw [centralMoment, if_pos he]
    refine congrArg Nat.cast ?_
    have hiff : ∀ σ : α → Bool,
        (∑ x : α, (if σ x then (1 : ℤ) else -1) = 0) ↔
          (Finset.univ.filter fun x : α => σ x = true).card = m / 2 := by
      intro σ; rw [hsum σ]; omega
    let e : {σ : α → Bool // ∑ x : α, (if σ x then (1 : ℤ) else -1) = 0} ≃
        {S : Finset α // S.card = m / 2} :=
      { toFun := fun σ => ⟨Finset.univ.filter fun x => σ.1 x = true, (hiff σ.1).1 σ.2⟩
        invFun := fun S => ⟨fun x => if x ∈ S.1 then true else false, (hiff _).2 (by
          have : (Finset.univ.filter fun x : α => (if x ∈ S.1 then true else false) = true) =
              S.1 := by ext x; simp only [Bool.if_false_right, Bool.and_true, decide_eq_true_eq,
                Finset.subset_univ, Finset.filter_mem_eq_of_subset]
          rw [this]; exact S.2)⟩
        left_inv := fun σ => Subtype.ext (funext fun x => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases σ.1 x <;> rfl)
        right_inv := fun S => Subtype.ext (by ext x; simp only [Bool.if_false_right, Bool.and_true,
          decide_eq_true_eq, Finset.subset_univ, Finset.filter_mem_eq_of_subset]) }
    rw [Fintype.card_congr e]
    have hps : Fintype.card {S : Finset α // S.card = m / 2} =
        ((Finset.univ : Finset α).powersetCard (m / 2)).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun S => ⟨S.1, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, S.2⟩⟩
          invFun := fun S => ⟨S.1, (Finset.mem_powersetCard.1 S.2).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hps, Finset.card_powersetCard]; rfl
  · rw [centralMoment, if_neg he]
    suffices h0 : Fintype.card {σ : α → Bool //
        ∑ x : α, (if σ x then (1 : ℤ) else -1) = 0} = 0 by simp only [Int.reduceNeg, h0,
          CharP.cast_eq_zero]
    refine Fintype.card_eq_zero_iff.2 ⟨fun σ => ?_⟩
    have h1 := σ.2; rw [hsum σ.1] at h1; omega

/-- Combinatorial constant-term expansion of `excursions d n` into one-dimensional moments. -/
private theorem excursions_eq_pair_moment_sum (d n : ℕ) :
    (excursions d n : ℚ) =
      ∑ p : Fin n → CoordinatePairD d,
        ∏ i : Fin d, centralMoment (pairIncidence d n p i) := by
  classical
  have hfib : excursions d n =
      ∑ p : Fin n → CoordinatePairD d,
        Fintype.card {s : Fin n → Bool × Bool //
          ∀ i : Fin d, ∑ t : Fin n, stepVectorD d (p t, s t) i = 0} := by
    unfold excursions
    rw [← Fintype.card_sigma]
    refine Fintype.card_congr
      { toFun := fun w => ⟨fun t => (w.1 t).1, ⟨fun t => (w.1 t).2, w.2⟩⟩
        invFun := fun ps => ⟨fun t => (ps.1 t, ps.2.1 t), ps.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [hfib, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  let Inc (i : Fin d) := {t : Fin n // i = (p t).val.1 ∨ i = (p t).val.2}
  let bij : (Fin n → Bool × Bool) ≃ (∀ i : Fin d, Inc i → Bool) :=
    { toFun := fun s i x => if i = (p x.1).val.1 then (s x.1).1 else (s x.1).2
      invFun := fun f t =>
        (f (p t).val.1 ⟨t, Or.inl rfl⟩, f (p t).val.2 ⟨t, Or.inr rfl⟩)
      left_inv := fun s => funext fun t => by
        have hne : (p t).val.2 ≠ (p t).val.1 := ne_of_gt (p t).2
        simp only [↓reduceIte, hne, Prod.mk.eta]
      right_inv := fun f => funext fun i => funext fun x => by
        rcases x with ⟨t, h1 | h2⟩
        · cases h1; simp only [↓reduceIte]
        · cases h2
          have hne : (p t).val.2 ≠ (p t).val.1 := ne_of_gt (p t).2
          simp only [hne, ↓reduceIte] }
  have hcond : ∀ s : Fin n → Bool × Bool,
      (∀ i : Fin d, ∑ t : Fin n, stepVectorD d (p t, s t) i = 0) ↔
        ∀ i : Fin d, ∑ x : Inc i, (if bij s i x then (1 : ℤ) else -1) = 0 := by
    intro s
    refine forall_congr' fun i => ?_
    let S : Finset (Fin n) := Finset.univ.filter fun t => i = (p t).val.1 ∨ i = (p t).val.2
    have hs1 : ∑ t : Fin n, stepVectorD d (p t, s t) i =
        ∑ t ∈ S, stepVectorD d (p t, s t) i := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or, S] at ht
      simp only [stepVectorD, ht.1, ↓reduceIte, ht.2]
    have hs2 : ∑ x : Inc i, (if bij s i x then (1 : ℤ) else -1) =
        ∑ t ∈ S, stepVectorD d (p t, s t) i := by
      refine Finset.sum_bij (fun (x : Inc i) _ => x.1)
        (fun x _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, x.2⟩)
        (fun x1 _ x2 _ h => Subtype.ext h)
        (fun t ht => ⟨⟨t, (Finset.mem_filter.1 ht).2⟩, Finset.mem_univ _, rfl⟩) ?_
      intro x _
      rcases x with ⟨t, h1 | h2⟩
      · simp only [Equiv.coe_fn_mk, h1, ↓reduceIte, Int.reduceNeg, stepVectorD, bij]
      · have hne : (p t).val.2 ≠ (p t).val.1 := ne_of_gt (p t).2
        subst h2; simp only [Equiv.coe_fn_mk, hne, ↓reduceIte, Int.reduceNeg, stepVectorD, bij]
    rw [hs1, hs2]
  have hcard : Fintype.card {s : Fin n → Bool × Bool //
      ∀ i : Fin d, ∑ t : Fin n, stepVectorD d (p t, s t) i = 0} =
      ∏ i : Fin d, Fintype.card {σ : Inc i → Bool //
        ∑ x : Inc i, (if σ x then (1 : ℤ) else -1) = 0} := by
    rw [← Fintype.card_pi]
    refine Fintype.card_congr
      { toFun := fun s i => ⟨bij s.1 i, (hcond s.1).1 s.2 i⟩
        invFun := fun g => ⟨bij.symm (fun i => (g i).1),
          (hcond _).2 fun i => by
            have he : bij (bij.symm (fun j => (g j).1)) i = (g i).1 :=
              congrFun (bij.apply_symm_apply (fun j => (g j).1)) i
            rw [he]; exact (g i).2⟩
        left_inv := fun s => Subtype.ext (bij.symm_apply_apply s.1)
        right_inv := fun g => funext fun i => Subtype.ext
          (congrFun (bij.apply_symm_apply (fun j => (g j).1)) i) }
  rw [hcard, Nat.cast_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [bool_sign_zero_card]
  exact congrArg centralMoment (Fintype.card_subtype _)

private lemma gaussMoment_formula (k : ℕ) :
    gaussMoment k * (Nat.factorial k : ℚ) * (2 : ℚ) ^ k =
      (Nat.factorial (2 * k) : ℚ) := by
  induction k with
  | zero => simp only [gaussMoment, Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero, mul_zero]
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 2 := by ring1
    rw [h2, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, pow_succ, gaussMoment]
    push_cast
    calc (2 * (k : ℚ) + 1) * gaussMoment k * (((k : ℚ) + 1) * (Nat.factorial k : ℚ)) *
            ((2 : ℚ) ^ k * 2)
        = (2 * (k : ℚ) + 2) * (2 * (k : ℚ) + 1) *
            (gaussMoment k * (Nat.factorial k : ℚ) * (2 : ℚ) ^ k) := by ring1
      _ = ((2 * (k : ℚ) + 1) + 1) * ((2 * (k : ℚ) + 1) * (Nat.factorial (2 * k) : ℚ)) := by
            rw [ih]; ring1

private lemma centralMoment_rec (m : ℕ) :
    ((m + 2 : ℕ) : ℚ) * centralMoment (m + 2) =
      4 * ((m + 1 : ℕ) : ℚ) * centralMoment m := by
  by_cases he : m % 2 = 0
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
    have he1 : (2 * k) % 2 = 0 := by omega
    have he2 : (2 * k + 2) % 2 = 0 := by omega
    have hd1 : 2 * k / 2 = k := by omega
    have hd2 : (2 * k + 2) / 2 = k + 1 := by omega
    rw [centralMoment, if_pos he2, centralMoment, if_pos he1, hd1, hd2]
    have h1 : (k + 1) * Nat.choose (2 * k + 2) (k + 1) =
        (2 * k + 2) * Nat.choose (2 * k + 1) k := by
      have h0 := Nat.add_one_mul_choose_eq (2 * k + 1) k
      calc (k + 1) * Nat.choose (2 * k + 2) (k + 1)
          = Nat.choose (2 * k + 1 + 1) (k + 1) * (k + 1) := mul_comm _ _
        _ = (2 * k + 2) * Nat.choose (2 * k + 1) k := h0.symm
    have h2 : (k + 1) * Nat.choose (2 * k + 1) k =
        (2 * k + 1) * Nat.choose (2 * k) k := by
      have hA := Nat.add_one_mul_choose_eq (2 * k) k
      have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k :=
        (Nat.choose_symm_of_eq_add (show 2 * k + 1 = k + (k + 1) by omega)).symm
      calc (k + 1) * Nat.choose (2 * k + 1) k
          = Nat.choose (2 * k + 1) (k + 1) * (k + 1) := by rw [hsym, mul_comm]
        _ = (2 * k + 1) * Nat.choose (2 * k) k := hA.symm
    have hch : (k + 1) * Nat.choose (2 * k + 2) (k + 1) =
        2 * (2 * k + 1) * Nat.choose (2 * k) k := by
      have h3 : (k + 1) * ((k + 1) * Nat.choose (2 * k + 2) (k + 1)) =
          (k + 1) * (2 * (2 * k + 1) * Nat.choose (2 * k) k) := by
        calc (k + 1) * ((k + 1) * Nat.choose (2 * k + 2) (k + 1))
            = (2 * k + 2) * ((k + 1) * Nat.choose (2 * k + 1) k) := by rw [h1]; ring1
          _ = (k + 1) * (2 * (2 * k + 1) * Nat.choose (2 * k) k) := by rw [h2]; ring1
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) h3
    have hchQ : ((k + 1 : ℕ) : ℚ) * (Nat.choose (2 * k + 2) (k + 1) : ℚ) =
        2 * ((2 * k + 1 : ℕ) : ℚ) * (Nat.choose (2 * k) k : ℚ) := by exact_mod_cast hch
    calc ((2 * k + 2 : ℕ) : ℚ) * (Nat.choose (2 * k + 2) (k + 1) : ℚ)
        = 2 * (((k + 1 : ℕ) : ℚ) * (Nat.choose (2 * k + 2) (k + 1) : ℚ)) := by push_cast; ring1
      _ = 2 * (2 * ((2 * k + 1 : ℕ) : ℚ) * (Nat.choose (2 * k) k : ℚ)) := by rw [hchQ]
      _ = 4 * ((2 * k + 1 : ℕ) : ℚ) * (Nat.choose (2 * k) k : ℚ) := by ring1
  · have h2 : (m + 2) % 2 ≠ 0 := by omega
    rw [centralMoment, if_neg h2, centralMoment, if_neg he]; ring1

private noncomputable def compFinset (d N : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d => Finset.range (N + 1)).filter fun α => ∑ i, α i = N

private lemma mem_compFinset {d N : ℕ} {α : Fin d → ℕ} :
    α ∈ compFinset d N ↔ ∑ i, α i = N := by
  simp only [compFinset, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hs i
  have : α i ≤ N := by
    rw [← hs]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

private lemma compFinset_split (d N : ℕ) (F : (Fin (d + 1) → ℕ) → ℚ) :
    (∑ i ∈ Finset.range (N + 1), ∑ γ0 ∈ compFinset d i, F (Fin.snoc γ0 (N - i))) =
      ∑ γ ∈ compFinset (d + 1) N, F γ := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => Fin.snoc x.2 (N - x.1)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro x hx
    rcases Finset.mem_sigma.1 hx with ⟨hi, hγ⟩
    have hiN : x.1 ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hs : ∑ r, x.2 r = x.1 := mem_compFinset.1 hγ
    refine mem_compFinset.2 ?_
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, hs]; omega
  · intro x1 hx1 x2 hx2 heq
    have hγ : x1.2 = x2.2 := funext fun r => by
      simpa only [Fin.snoc_castSucc] using congrFun heq r.castSucc
    have hs1 : ∑ r, x1.2 r = x1.1 := mem_compFinset.1 (Finset.mem_sigma.1 hx1).2
    have hs2 : ∑ r, x2.2 r = x2.1 := mem_compFinset.1 (Finset.mem_sigma.1 hx2).2
    exact Sigma.ext (hs1.symm.trans ((congrArg _ hγ).trans hs2)) (heq_of_eq hγ)
  · intro γ hγ
    have hs : ∑ r, γ r = N := mem_compFinset.1 hγ
    let γ0 : Fin d → ℕ := fun r => γ r.castSucc
    let i : ℕ := ∑ r, γ0 r
    rw [Fin.sum_univ_castSucc] at hs
    change i + γ (Fin.last d) = N at hs
    have hlast : γ (Fin.last d) = N - i := by omega
    have hi1 : i < N + 1 := by omega
    refine ⟨⟨i, γ0⟩, Finset.mem_sigma.2
      ⟨Finset.mem_range.2 hi1, mem_compFinset.2 rfl⟩, ?_⟩
    ext r
    refine Fin.lastCases ?_ (fun r0 => by simp only [Fin.snoc_castSucc, γ0]) r
    simp only [Fin.snoc_last, hlast]

private lemma bivPow_uFactor (d a b : ℕ) :
    bivPow uFactor d a b =
      ((-1 : ℚ) ^ b / ((2 : ℚ) ^ b * (Nat.factorial a : ℚ) * (Nat.factorial b : ℚ))) *
        ∑ α ∈ compFinset d a, ∑ β ∈ compFinset d b,
          (((Nat.factorial a : ℚ) / ∏ i, (Nat.factorial (α i) : ℚ)) *
            ((Nat.factorial b : ℚ) / ∏ i, (Nat.factorial (β i) : ℚ))) *
            ∏ i, centralMoment (α i + 2 * β i) := by
  induction d generalizing a b with
  | zero =>
    simp only [bivPow]
    by_cases hab : a = 0 ∧ b = 0
    · rcases hab with ⟨rfl, rfl⟩
      have hc0 : compFinset 0 0 = {fun i => Fin.elim0 i} := by
        ext α; simp only [Subsingleton.elim α (fun i => Fin.elim0 i), mem_compFinset,
          Finset.univ_eq_empty, Finset.sum_empty, Finset.mem_singleton]
      simp only [and_self, ↓reduceIte, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, ne_eq,
        one_ne_zero, not_false_eq_true, div_self, hc0, Finset.univ_eq_empty, Finset.prod_empty,
        Finset.sum_const, Finset.card_singleton, one_smul]
    · rw [if_neg hab]
      by_cases ha : a = 0
      · have hb : b ≠ 0 := fun h => hab ⟨ha, h⟩
        have hcb : compFinset 0 b = ∅ := by
          ext β; simp only [mem_compFinset, Finset.univ_eq_empty, Finset.sum_empty, Ne.symm hb,
            Finset.notMem_empty]
        simp only [hcb, Finset.sum_empty, Finset.sum_const_zero, mul_zero]
      · have hca : compFinset 0 a = ∅ := by
          ext α; simp only [mem_compFinset, Finset.univ_eq_empty, Finset.sum_empty, Ne.symm ha,
            Finset.notMem_empty]
        simp only [hca, Finset.sum_empty, mul_zero]
  | succ d ih =>
    simp only [bivPow, bivMul]
    let K : ℚ := (-1 : ℚ) ^ b / ((2 : ℚ) ^ b * (Nat.factorial a : ℚ) * (Nat.factorial b : ℚ))
    let term (i j : ℕ) (α0 β0 : Fin d → ℕ) : ℚ :=
      (((Nat.factorial a : ℚ) /
          ((∏ r, (Nat.factorial (α0 r) : ℚ)) * (Nat.factorial (a - i) : ℚ))) *
        ((Nat.factorial b : ℚ) /
          ((∏ r, (Nat.factorial (β0 r) : ℚ)) * (Nat.factorial (b - j) : ℚ)))) *
        ((∏ r, centralMoment (α0 r + 2 * β0 r)) *
          centralMoment (a - i + 2 * (b - j)))
    have hterm : ∀ i ∈ Finset.range (a + 1), ∀ j ∈ Finset.range (b + 1),
        bivPow uFactor d i j * uFactor (a - i) (b - j) =
          K * ∑ α0 ∈ compFinset d i, ∑ β0 ∈ compFinset d j, term i j α0 β0 := by
      intro i hi j hj
      have hjb : j ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [ih i j, uFactor]
      set Sij : ℚ := ∑ α0 ∈ compFinset d i, ∑ β0 ∈ compFinset d j,
        (((Nat.factorial i : ℚ) / ∏ r, (Nat.factorial (α0 r) : ℚ)) *
          ((Nat.factorial j : ℚ) / ∏ r, (Nat.factorial (β0 r) : ℚ))) *
          ∏ r, centralMoment (α0 r + 2 * β0 r)
      have hpow1 : (-1 : ℚ) ^ j * (-1 : ℚ) ^ (b - j) = (-1 : ℚ) ^ b := by
        rw [← pow_add, Nat.add_sub_of_le hjb]
      have hpow2 : (2 : ℚ) ^ j * (2 : ℚ) ^ (b - j) = (2 : ℚ) ^ b := by
        rw [← pow_add, Nat.add_sub_of_le hjb]
      have hfi : (Nat.factorial i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hfj : (Nat.factorial j : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hfa : (Nat.factorial a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hfb : (Nat.factorial b : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hfai : (Nat.factorial (a - i) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hfbj : (Nat.factorial (b - j) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have h2j : (2 : ℚ) ^ j ≠ 0 := pow_ne_zero _ (by norm_num1)
      have h2bj : (2 : ℚ) ^ (b - j) ≠ 0 := pow_ne_zero _ (by norm_num1)
      have hsc : ((-1 : ℚ) ^ j / ((2 : ℚ) ^ j * (Nat.factorial i : ℚ) * (Nat.factorial j : ℚ)) *
            Sij) *
          ((-1 : ℚ) ^ (b - j) * centralMoment (a - i + 2 * (b - j)) /
            ((Nat.factorial (a - i) : ℚ) * (Nat.factorial (b - j) : ℚ) * (2 : ℚ) ^ (b - j))) =
          K * ((((Nat.factorial a : ℚ) /
                ((Nat.factorial i : ℚ) * (Nat.factorial (a - i) : ℚ))) *
              ((Nat.factorial b : ℚ) /
                ((Nat.factorial j : ℚ) * (Nat.factorial (b - j) : ℚ))) *
              centralMoment (a - i + 2 * (b - j))) * Sij) := by
        simp only [K]
        simp only [div_eq_mul_inv, mul_inv]
        trans (((Nat.factorial a : ℚ))⁻¹ * (Nat.factorial a : ℚ)) *
            (((Nat.factorial b : ℚ))⁻¹ * (Nat.factorial b : ℚ)) *
            ((-1 : ℚ) ^ j * (-1 : ℚ) ^ (b - j) * centralMoment (a - i + 2 * (b - j)) * Sij *
              ((2 : ℚ) ^ j)⁻¹ * ((2 : ℚ) ^ (b - j))⁻¹ *
              ((Nat.factorial i : ℚ))⁻¹ * ((Nat.factorial j : ℚ))⁻¹ *
              ((Nat.factorial (a - i) : ℚ))⁻¹ * ((Nat.factorial (b - j) : ℚ))⁻¹)
        · rw [inv_mul_cancel₀ hfa, inv_mul_cancel₀ hfb]; ring1
        · have hi2 : (2 : ℚ)⁻¹ ^ b = (2 : ℚ)⁻¹ ^ j * (2 : ℚ)⁻¹ ^ (b - j) := by
            rw [← pow_add, Nat.add_sub_of_le hjb]
          simp only [inv_pow] at hi2 ⊢; rw [← hpow1, hi2]; ring1
      rw [hsc]
      congr 1
      simp only [Sij, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α0 _ => Finset.sum_congr rfl fun β0 _ => ?_
      simp only [term, div_eq_mul_inv, mul_inv]
      have ei := inv_mul_cancel₀ hfi
      have ej := inv_mul_cancel₀ hfj
      calc ((Nat.factorial a : ℚ) * (((Nat.factorial i : ℚ))⁻¹ * ((Nat.factorial (a - i) : ℚ))⁻¹) *
            ((Nat.factorial b : ℚ) * (((Nat.factorial j : ℚ))⁻¹ *
              ((Nat.factorial (b - j) : ℚ))⁻¹)) *
            centralMoment (a - i + 2 * (b - j))) *
            (((Nat.factorial i : ℚ) * (∏ r, (Nat.factorial (α0 r) : ℚ))⁻¹ *
              ((Nat.factorial j : ℚ) * (∏ r, (Nat.factorial (β0 r) : ℚ))⁻¹)) *
              ∏ r, centralMoment (α0 r + 2 * β0 r))
          = (((Nat.factorial i : ℚ))⁻¹ * (Nat.factorial i : ℚ)) *
            (((Nat.factorial j : ℚ))⁻¹ * (Nat.factorial j : ℚ)) *
            (((Nat.factorial a : ℚ) * (((∏ r, (Nat.factorial (α0 r) : ℚ))⁻¹ *
              ((Nat.factorial (a - i) : ℚ))⁻¹)) *
              ((Nat.factorial b : ℚ) * (((∏ r, (Nat.factorial (β0 r) : ℚ))⁻¹ *
                ((Nat.factorial (b - j) : ℚ))⁻¹)))) *
              ((∏ r, centralMoment (α0 r + 2 * β0 r)) *
                centralMoment (a - i + 2 * (b - j)))) := by ring1
        _ = _ := by rw [ei, ej]; ring1
    calc ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
            bivPow uFactor d i j * uFactor (a - i) (b - j)
        = ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
            K * ∑ α0 ∈ compFinset d i, ∑ β0 ∈ compFinset d j, term i j α0 β0 :=
          Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hterm i hi j hj
      _ = K * ∑ i ∈ Finset.range (a + 1), ∑ α0 ∈ compFinset d i,
            ∑ j ∈ Finset.range (b + 1), ∑ β0 ∈ compFinset d j, term i j α0 β0 := by
          simp_rw [← Finset.mul_sum]
          exact congrArg (K * ·) (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
      _ = _ := by
          refine congrArg (K * ·) ?_
          have hin : ∀ (i : ℕ) (α0 : Fin d → ℕ),
              (∑ j ∈ Finset.range (b + 1), ∑ β0 ∈ compFinset d j, term i j α0 β0) =
                ∑ β ∈ compFinset (d + 1) b,
                  (((Nat.factorial a : ℚ) /
                      ∏ r : Fin (d + 1),
                        (Nat.factorial (Fin.snoc (α := fun _ => ℕ) α0 (a - i) r) : ℚ)) *
                    ((Nat.factorial b : ℚ) / ∏ r, (Nat.factorial (β r) : ℚ))) *
                    ∏ r : Fin (d + 1),
                      centralMoment (Fin.snoc (α := fun _ => ℕ) α0 (a - i) r + 2 * β r) := by
            intro i α0
            rw [← compFinset_split d b]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun β0 _ => ?_
            simp only [term, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
          simp_rw [hin]
          exact compFinset_split d a fun (α : Fin (d + 1) → ℕ) =>
            ∑ β ∈ compFinset (d + 1) b,
              (((Nat.factorial a : ℚ) / ∏ r, (Nat.factorial (α r) : ℚ)) *
                ((Nat.factorial b : ℚ) / ∏ r, (Nat.factorial (β r) : ℚ))) *
                ∏ r, centralMoment (α r + 2 * β r)

private lemma multinomial_card_aux (d m : ℕ) (α : Fin d → ℕ) (hαm : ∑ i : Fin d, α i = m) :
    ((Finset.univ.filter fun f : Fin m → Fin d =>
      (fun i => (Finset.univ.filter fun t => f t = i).card) = α).card *
      ∏ i : Fin d, Nat.factorial (α i)) = Nat.factorial m := by
  induction d generalizing m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hαm
    cases hαm
    have hcard1 : (Finset.univ.filter fun f : Fin 0 → Fin 0 =>
        (fun i => (Finset.univ.filter fun t => f t = i).card) = α).card = 1 := by
      have : (Finset.univ.filter fun f : Fin 0 → Fin 0 =>
          (fun i => (Finset.univ.filter fun t => f t = i).card) = α) = Finset.univ := by
        ext f; simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty,
          Subsingleton.elim _ α, Finset.filter_true, Finset.univ_unique, Finset.mem_singleton]
      rw [this]; simp only [Finset.univ_unique, Finset.card_singleton]
    rw [hcard1]; simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Nat.factorial_zero]
  | succ d ih =>
    let α0 : Fin d → ℕ := fun i => α i.castSucc
    let k : ℕ := α (Fin.last d)
    let m0 : ℕ := ∑ i : Fin d, α0 i
    have hmk : m0 + k = m := by rw [Fin.sum_univ_castSucc] at hαm; exact hαm
    have hchoose := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ m)
    have hsub : m - k = m0 := by omega
    rw [hsub] at hchoose
    let G0 := Finset.univ.filter fun g : Fin m0 → Fin d =>
      (fun i => (Finset.univ.filter fun t => g t = i).card) = α0
    let F1 := Finset.univ.filter fun f : Fin m → Fin (d + 1) =>
      (fun i => (Finset.univ.filter fun t => f t = i).card) = α
    have hbij : F1.card = ((Finset.univ : Finset (Fin m)).powersetCard k).card * G0.card := by
      rw [← Finset.card_product]
      have hcomp : ∀ T ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
          Fintype.card {t : Fin m // t ∉ T} = m0 := by
        intro T hT
        have hc : T.card = k := (Finset.mem_powersetCard.1 hT).2
        rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hc]; omega
      let eT : ∀ T : Finset (Fin m), T ∈ (Finset.univ : Finset (Fin m)).powersetCard k →
          ({t : Fin m // t ∉ T} ≃ Fin m0) :=
        fun T hT => Fintype.equivFinOfCardEq (hcomp T hT)
      symm
      refine Finset.card_bij
        (fun (p : Finset (Fin m) × (Fin m0 → Fin d)) hp =>
          fun t => if ht : t ∈ p.1 then Fin.last d
            else (p.2 (eT p.1 (Finset.mem_product.1 hp).1 ⟨t, ht⟩)).castSucc)
        ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_product.1 hp with ⟨hT, hg⟩
        have hTc : p.1.card = k := (Finset.mem_powersetCard.1 hT).2
        have hgα := (Finset.mem_filter.1 hg).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, funext fun i => ?_⟩
        refine Fin.lastCases ?_ (fun i0 => ?_) i
        · have heqT : (Finset.univ.filter fun t : Fin m =>
              (if ht : t ∈ p.1 then Fin.last d
                else (p.2 (eT p.1 hT ⟨t, ht⟩)).castSucc) = Fin.last d) = p.1 := by
            ext t
            by_cases ht : t ∈ p.1
            · simp only [dite_eq_left_iff, Fin.castSucc_ne_last, imp_false, Decidable.not_not,
              Finset.subset_univ, Finset.filter_mem_eq_of_subset, ht]
            · simp only [dite_eq_left_iff, Fin.castSucc_ne_last, imp_false, Decidable.not_not,
              Finset.subset_univ, Finset.filter_mem_eq_of_subset, ht]
          rw [heqT, hTc]
        · change _ = α0 i0; rw [← congrFun hgα i0]
          refine Finset.card_bij
            (fun (t : Fin m) ht =>
              eT p.1 hT ⟨t, fun hmem => by
                have h := (Finset.mem_filter.1 ht).2
                simp only [dif_pos hmem] at h
                exact Fin.castSucc_ne_last i0 h.symm⟩)
            ?_ (fun t1 _ t2 _ he => congrArg Subtype.val ((eT p.1 hT).injective he)) ?_
          · intro t ht
            have h := (Finset.mem_filter.1 ht).2
            have hnot : t ∉ p.1 := fun hmem => by
              simp only [dif_pos hmem] at h
              exact Fin.castSucc_ne_last i0 h.symm
            simp only [dif_neg hnot, Fin.castSucc_inj] at h
            exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩
          · intro u hu
            let tv := (eT p.1 hT).symm u
            refine ⟨tv.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
              (eT p.1 hT).apply_symm_apply u⟩
            simp only [dif_neg tv.2, Fin.castSucc_inj, Subtype.coe_eta, tv,
              Equiv.apply_symm_apply]
            exact (Finset.mem_filter.1 hu).2
      · intro p1 hp1 p2 _ heq
        rcases p1 with ⟨T1, g1⟩
        rcases p2 with ⟨T2, g2⟩
        have hT1 := (Finset.mem_product.1 hp1).1
        have hTeq : T1 = T2 := by
          ext t
          have ht := congrFun heq t
          by_cases h1 : t ∈ T1 <;> by_cases h2 : t ∈ T2
          · simp only [h1, h2]
          · simp only [dif_pos h1, dif_neg h2] at ht
            exact False.elim (Fin.castSucc_ne_last _ ht.symm)
          · simp only [dif_neg h1, dif_pos h2] at ht
            exact False.elim (Fin.castSucc_ne_last _ ht)
          · simp only [h1, h2]
        cases hTeq
        refine Prod.ext rfl (funext fun u => ?_)
        let tv := (eT T1 hT1).symm u
        have ht := congrFun heq tv.1
        simp only [dif_neg tv.2, Fin.castSucc_inj] at ht
        have hev : eT T1 hT1 tv = u := (eT T1 hT1).apply_symm_apply u
        rwa [hev] at ht
      · intro f hf
        have hfα := (Finset.mem_filter.1 hf).2
        let T : Finset (Fin m) := Finset.univ.filter fun t => f t = Fin.last d
        have hT : T ∈ (Finset.univ : Finset (Fin m)).powersetCard k :=
          Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, congrFun hfα (Fin.last d)⟩
        let g : Fin m0 → Fin d := fun u =>
          let tv := (eT T hT).symm u
          (f tv.1).castPred (by
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and, T] using tv.2)
        have hg : g ∈ G0 := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, funext fun i0 => ?_⟩
          have hfi0 : (Finset.univ.filter fun t : Fin m => f t = i0.castSucc).card =
              α0 i0 := congrFun hfα i0.castSucc
          rw [← hfi0]
          refine Finset.card_bij (fun u _ => ((eT T hT).symm u).1) ?_
            (fun u1 _ u2 _ h => (eT T hT).symm.injective (Subtype.ext h)) ?_
          · intro u hu
            have hgu : g u = i0 := (Finset.mem_filter.1 hu).2
            refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
            rw [← hgu]; exact Fin.castSucc_castPred (f ((eT T hT).symm u).1)
              (fun h => ((eT T hT).symm u).2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
          · intro t ht
            have hft : f t = i0.castSucc := (Finset.mem_filter.1 ht).2
            have hnot : t ∉ T := by simp only [Finset.mem_filter, Finset.mem_univ, hft,
              Fin.castSucc_ne_last, and_false, not_false_eq_true, T]
            refine ⟨eT T hT ⟨t, hnot⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
              by simp only [Equiv.symm_apply_apply]⟩
            apply Fin.castSucc_injective d
            simp only [g, Equiv.symm_apply_apply, Fin.castSucc_castPred, hft]
        refine ⟨(T, g), Finset.mem_product.2 ⟨hT, hg⟩, funext fun t => ?_⟩
        by_cases ht : t ∈ T
        · simp only [dif_pos ht]; exact ((Finset.mem_filter.1 ht).2).symm
        · simp only [dif_neg ht, g, Equiv.symm_apply_apply, Fin.castSucc_castPred]
    change F1.card * ∏ i : Fin (d + 1), Nat.factorial (α i) = Nat.factorial m
    rw [hbij, Finset.card_powersetCard, Finset.card_fin, Fin.prod_univ_castSucc]
    have hih : G0.card * ∏ i : Fin d, Nat.factorial (α0 i) = Nat.factorial m0 := ih m0 α0 rfl
    calc Nat.choose m k * G0.card *
          ((∏ i : Fin d, Nat.factorial (α0 i)) * Nat.factorial k)
        = Nat.choose m k * Nat.factorial k *
            (G0.card * ∏ i : Fin d, Nat.factorial (α0 i)) := by ring1
      _ = Nat.choose m k * Nat.factorial k * Nat.factorial m0 := by rw [hih]
      _ = Nat.choose m k * Nat.factorial m0 * Nat.factorial k := by ring1
      _ = Nat.factorial m := by rw [← hchoose]; ring1

private lemma multinomial_sum_ring {R : Type*} [CommRing R] [Algebra ℚ R]
    (d m : ℕ) (x : Fin d → R) :
    (∑ i : Fin d, x i) ^ m =
      ∑ α ∈ compFinset d m,
        algebraMap ℚ R ((Nat.factorial m : ℚ) / ∏ i, (Nat.factorial (α i) : ℚ)) *
          ∏ i, x i ^ α i := by
  rw [Fintype.sum_pow]
  let deg (f : Fin m → Fin d) (i : Fin d) : ℕ := (Finset.univ.filter fun t => f t = i).card
  have hprod : ∀ f : Fin m → Fin d, ∏ t : Fin m, x (f t) = ∏ i : Fin d, x i ^ deg f i := by
    intro f
    rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hc : ∀ t ∈ Finset.univ.filter (fun t : Fin m => f t = i), x (f t) = x i :=
      fun t ht => congrArg x (Finset.mem_filter.1 ht).2
    rw [Finset.prod_congr rfl hc, Finset.prod_const]
  have hdeg_sum : ∀ f : Fin m → Fin d, deg f ∈ compFinset d m := fun f =>
    mem_compFinset.2 <| by
      have := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      simpa only [Finset.card_univ, Fintype.card_fin, deg] using this.symm
  simp_rw [hprod]
  rw [← Finset.sum_fiberwise_of_maps_to (g := deg) (t := compFinset d m) (fun f _ => hdeg_sum f)]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hconst : ∀ f ∈ Finset.univ.filter (fun f : Fin m → Fin d => deg f = α),
      (∏ i : Fin d, x i ^ deg f i) = ∏ i : Fin d, x i ^ α i :=
    fun f hf => by rw [(Finset.mem_filter.1 hf).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hq : (((Finset.univ.filter fun f : Fin m → Fin d => deg f = α).card : ℕ) : ℚ) =
      (Nat.factorial m : ℚ) / ∏ i, (Nat.factorial (α i) : ℚ) := by
    have hne : (∏ i : Fin d, (Nat.factorial (α i) : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [eq_div_iff hne]
    exact_mod_cast multinomial_card_aux d m α (mem_compFinset.1 hα)
  rw [← hq, map_natCast]

private lemma pair_quad_ring {R : Type*} [CommRing R] [Algebra ℚ R]
    (d : ℕ) (x : Fin d → R) :
    (∑ p : CoordinatePairD d, x p.1.1 * x p.1.2) =
      algebraMap ℚ R (1 / 2 : ℚ) * ((∑ i : Fin d, x i) ^ 2 - ∑ i : Fin d, x i ^ 2) := by
  have hsq : (∑ i : Fin d, x i) ^ 2 =
      (∑ i : Fin d, x i ^ 2) + 2 * ∑ p : CoordinatePairD d, x p.1.1 * x p.1.2 := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← Finset.sum_product']
    let sDiag : Finset (Fin d × Fin d) := Finset.univ.filter fun p => p.1 = p.2
    let sLt : Finset (Fin d × Fin d) := Finset.univ.filter fun p => p.1 < p.2
    let sGt : Finset (Fin d × Fin d) := Finset.univ.filter fun p => p.2 < p.1
    have hdisj1 : Disjoint sDiag sLt :=
      Finset.disjoint_filter.2 fun _ _ h1 h2 => (ne_of_lt h2) h1
    have hdisj2 : Disjoint (sDiag ∪ sLt) sGt := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have hgt : p.2 < p.1 := (Finset.mem_filter.1 hp2).2
      rcases Finset.mem_union.1 hp1 with hd | hl
      · exact (ne_of_lt hgt) (Finset.mem_filter.1 hd).2.symm
      · exact lt_asymm (Finset.mem_filter.1 hl).2 hgt
    have hcov : (Finset.univ : Finset (Fin d × Fin d)) = (sDiag ∪ sLt) ∪ sGt := by
      ext p
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff,
        sDiag, sLt, sGt]
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    change ∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)), x p.1 * x p.2 = _
    rw [hcov, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hD : ∑ p ∈ sDiag, x p.1 * x p.2 = ∑ i : Fin d, x i ^ 2 := by
      symm
      exact Finset.sum_bij (fun (i : Fin d) _ => (i, i))
        (fun _ _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)
        (fun _ _ _ _ h => congrArg Prod.fst h)
        (fun p hp => ⟨p.1, Finset.mem_univ _, Prod.ext rfl (Finset.mem_filter.1 hp).2⟩)
        (fun i _ => sq (x i))
    have hL : ∑ p ∈ sLt, x p.1 * x p.2 = ∑ p : CoordinatePairD d, x p.1.1 * x p.1.2 := by
      symm
      exact Finset.sum_bij (fun (p : CoordinatePairD d) _ => p.1)
        (fun p _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, p.2⟩)
        (fun _ _ _ _ h => Subtype.ext h)
        (fun p hp => ⟨⟨p, (Finset.mem_filter.1 hp).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    have hG : ∑ p ∈ sGt, x p.1 * x p.2 = ∑ p ∈ sLt, x p.1 * x p.2 :=
      Finset.sum_bij (fun (p : Fin d × Fin d) _ => (p.2, p.1))
        (fun p hp => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩)
        (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p hp => ⟨(p.2, p.1),
          Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hp).2⟩, rfl⟩)
        (fun p _ => mul_comm (x p.1) (x p.2))
    rw [hD, hG, hL, add_assoc, ← Finset.sum_add_distrib]; congr 1
    exact Finset.sum_congr rfl fun p _ => by ring1
  have h2 : algebraMap ℚ R (1 / 2 : ℚ) * 2 = 1 := by
    have ht : (2 : R) = algebraMap ℚ R 2 := by rw [map_ofNat]
    rw [ht, ← map_mul]; norm_num1; exact map_one _
  calc ∑ p : CoordinatePairD d, x p.1.1 * x p.1.2
      = (algebraMap ℚ R (1 / 2 : ℚ) * 2) * ∑ p : CoordinatePairD d, x p.1.1 * x p.1.2 := by
          rw [h2, one_mul]
    _ = algebraMap ℚ R (1 / 2 : ℚ) * ((∑ i : Fin d, x i) ^ 2 - ∑ i : Fin d, x i ^ 2) := by
          rw [hsq, mul_assoc]; congr 1; ring1

/-- Formal Hubbard-Stratonovich representation of the `d`-dimensional f.c.c. excursion EGF:
for every `d` and `n`, `a_d(n) / n! = E_t[u(y, t)^d]_n`. -/
private theorem hubbard_stratonovich_egf (d n : ℕ) :
    (excursions d n : ℚ) / (Nat.factorial n : ℚ) =
      gaussExpect (bivPow uFactor d) n := by
  by_cases hn0 : n = 0
  · subst hn0
    have hq : (excursions d 0 : ℚ) = 1 := by
      rw [excursions_eq_pair_moment_sum]
      have hpi : ∀ (p : Fin 0 → CoordinatePairD d) (i : Fin d), pairIncidence d 0 p i = 0 :=
        fun _ _ => by simp only [pairIncidence, Finset.univ_eq_empty, Finset.filter_empty,
          Finset.card_empty]
      simp only [Finset.univ_unique, centralMoment, hpi, Nat.zero_mod, ↓reduceIte, Nat.zero_div,
        Nat.choose_self, Nat.cast_one, Finset.prod_const_one, Finset.sum_const,
        Finset.card_singleton, one_smul]
    have hbp : ∀ d0 : ℕ, bivPow uFactor d0 0 0 = 1 := by
      intro d0; induction d0 with
      | zero => simp only [bivPow, and_self, ↓reduceIte]
      | succ d0 ih =>
        rw [bivPow, bivMul]; simp only [zero_add, Finset.range_one, uFactor, zero_tsub, pow_zero,
          centralMoment, mul_zero, add_zero, Nat.zero_mod, ↓reduceIte, Nat.zero_div,
          Nat.choose_self, Nat.cast_one, mul_one, Nat.factorial_zero, ne_eq, one_ne_zero,
          not_false_eq_true, div_self, Finset.sum_singleton, ih]
    rw [hq]; simp only [Nat.factorial_zero, Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true,
      div_self, gaussExpect, zero_add, Finset.range_one, zero_tsub, Finset.sum_singleton,
      gaussMoment, mul_zero, hbp d, mul_one]
  let B : ℕ := 4 * n + 1
  let wt (i : Fin d) : ℕ := B ^ i.val
  let sP (i : Fin d) : Polynomial ℚ := Polynomial.X ^ (2 * wt i) + 1
  have hwt_sum : ∀ γ : Fin d → ℕ, (∀ i, γ i ≤ 4 * n) →
      ∑ i : Fin d, γ i * wt i = ∑ i : Fin d, 2 * n * wt i → ∀ i, γ i = 2 * n := by
    intro γ hγ hsum
    have hgen : ∀ (r : ℕ) (α β : Fin r → ℕ),
        (∀ i, α i < B) → (∀ i, β i < B) →
        ∑ i : Fin r, α i * B ^ i.val = ∑ i : Fin r, β i * B ^ i.val → α = β := by
      intro r
      induction r with
      | zero => intro α β _ _ _; ext i; exact Fin.elim0 i
      | succ r ih =>
        intro α β hα hβ hs
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hs
        simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at hs
        simp_rw [← mul_assoc, mul_comm _ B, mul_assoc, ← Finset.mul_sum] at hs
        have h0 : α 0 = β 0 := by
          have ha := hα 0; have hb := hβ 0
          have hm := congrArg (· % B) hs
          rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hm
          exact hm
        have hrest : ∑ x : Fin r, α x.succ * B ^ x.val =
            ∑ x : Fin r, β x.succ * B ^ x.val :=
          Nat.eq_of_mul_eq_mul_left (by omega : 0 < B) (by omega)
        have htl := ih (fun x => α x.succ) (fun x => β x.succ)
          (fun x => hα x.succ) (fun x => hβ x.succ) hrest
        exact funext fun i => Fin.cases h0 (fun x => congrFun htl x) i
    exact fun i => congrFun (hgen d γ (fun _ => 2 * n)
      (fun j => by have := hγ j; omega) (fun _ => by omega) hsum) i
  have h1d_poly : ∀ (w m : ℕ),
      (Polynomial.X ^ (2 * w) + (1 : Polynomial ℚ)) ^ m =
        ∑ r ∈ Finset.range (m + 1),
          Polynomial.C (Nat.choose m r : ℚ) * Polynomial.X ^ (2 * r * w) := by
    intro w m
    rw [add_pow]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [one_pow, mul_one, ← pow_mul, mul_comm (Polynomial.X ^ _) _, map_natCast]
    congr 2; ring1
  let W : ℕ := ∑ i : Fin d, 2 * n * wt i
  have hprod_coeff : ∀ γ : Fin d → ℕ, (∀ i, γ i ≤ 2 * n) →
      (∏ i : Fin d, (sP i ^ γ i * Polynomial.X ^ ((2 * n - γ i) * wt i))).coeff W =
        ∏ i : Fin d, centralMoment (γ i) := by
    intro γ hγ
    have hfac : ∀ i : Fin d,
        sP i ^ γ i * Polynomial.X ^ ((2 * n - γ i) * wt i) =
          ∑ r ∈ Finset.range (γ i + 1),
            Polynomial.C (Nat.choose (γ i) r : ℚ) *
              Polynomial.X ^ ((2 * r + (2 * n - γ i)) * wt i) := by
      intro i
      rw [h1d_poly (wt i) (γ i), Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_assoc, ← pow_add]; congr 2; ring1
    have hfac' : ∀ i : Fin d,
        sP i ^ γ i * Polynomial.X ^ ((2 * n - γ i) * wt i) =
          ∑ r : Finset.range (γ i + 1),
            Polynomial.C (Nat.choose (γ i) r.1 : ℚ) *
              Polynomial.X ^ ((2 * r.1 + (2 * n - γ i)) * wt i) :=
      fun i => (hfac i).trans (Finset.sum_attach _ _).symm
    simp_rw [hfac']; rw [Fintype.prod_sum, Polynomial.finsetSum_coeff]
    have hterm : ∀ r : ∀ i : Fin d, Finset.range (γ i + 1),
        (∏ i : Fin d, Polynomial.C (Nat.choose (γ i) (r i).1 : ℚ) *
            Polynomial.X ^ ((2 * (r i).1 + (2 * n - γ i)) * wt i)).coeff W =
        if ∀ i : Fin d, 2 * (r i).1 = γ i then
          ∏ i : Fin d, (Nat.choose (γ i) (r i).1 : ℚ)
        else 0 := by
      intro r
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum,
        Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hall : ∀ i : Fin d, 2 * (r i).1 = γ i
      · have hse : W = ∑ i : Fin d, (2 * (r i).1 + (2 * n - γ i)) * wt i :=
          Finset.sum_congr rfl fun i _ => by
            have := hall i; have := hγ i; congr 1; omega
        rw [if_pos hall, if_pos hse, mul_one]
      · rw [if_neg hall]
        have hne : W ≠ ∑ i : Fin d, (2 * (r i).1 + (2 * n - γ i)) * wt i := by
          intro heq; apply hall
          have h2eq := hwt_sum (fun i => 2 * (r i).1 + (2 * n - γ i)) (fun i => by
            have := Nat.lt_succ_iff.1 (Finset.mem_range.1 (r i).2)
            have := hγ i; omega) heq.symm
          intro i; have := h2eq i; have := hγ i; omega
        rw [if_neg hne, mul_zero]
    by_cases heven : ∀ i : Fin d, γ i % 2 = 0
    · let r0 : ∀ i : Fin d, Finset.range (γ i + 1) := fun i =>
        ⟨γ i / 2, Finset.mem_range.2 (by omega)⟩
      rw [Finset.sum_eq_single_of_mem r0 (Finset.mem_univ _)]
      · rw [hterm r0, if_pos (fun i => show 2 * (γ i / 2) = γ i by have := heven i; omega)]
        exact Finset.prod_congr rfl fun i _ => by simp only [centralMoment, heven i, ↓reduceIte, r0]
      · intro r _ hr
        rw [hterm r, if_neg]
        intro hall; apply hr; ext i
        change (r i).1 = γ i / 2; have := hall i; omega
    · push Not at heven
      rcases heven with ⟨i0, hi0⟩
      rw [Finset.sum_eq_zero, Finset.prod_eq_zero (Finset.mem_univ i0)]
      · simp only [centralMoment, hi0, ↓reduceIte]
      · intro r _; rw [hterm r, if_neg]; intro hall; have := hall i0; omega
  have hwtW : ∀ i : Fin d, wt i ≤ W := fun i =>
    le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 2 * n))
      (Finset.single_le_sum (f := fun j : Fin d => 2 * n * wt j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  let xP (i : Fin d) : Polynomial ℚ := sP i * Polynomial.X ^ (W - wt i)
  have hx_mom : ∀ γ : Fin d → ℕ, ∑ i, γ i = 2 * n →
      (∏ i : Fin d, xP i ^ γ i).coeff (2 * n * W) = ∏ i : Fin d, centralMoment (γ i) := by
    intro γ hγs
    have hγ : ∀ i, γ i ≤ 2 * n := fun i => by
      rw [← hγs]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hEW : ∑ i, γ i * wt i ≤ W :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hγ i)
    have hL : (∏ i : Fin d, sP i ^ γ i * Polynomial.X ^ ((2 * n - γ i) * wt i)) =
        (∏ i : Fin d, sP i ^ γ i) * Polynomial.X ^ (W - ∑ i : Fin d, γ i * wt i) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
      congr 2
      have hss : ∑ i : Fin d, (2 * n - γ i) * wt i + ∑ i : Fin d, γ i * wt i = W := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [← add_mul, Nat.sub_add_cancel (hγ i)]
      omega
    have hm2 : (∏ i : Fin d, sP i ^ γ i).coeff (∑ i, γ i * wt i) =
        ∏ i : Fin d, centralMoment (γ i) := by
      have hc := hprod_coeff γ hγ
      rw [hL, Polynomial.coeff_mul_X_pow', if_pos (Nat.sub_le _ _), Nat.sub_sub_self hEW] at hc
      exact hc
    have hrew : ∏ i : Fin d, xP i ^ γ i =
        (∏ i : Fin d, sP i ^ γ i) * Polynomial.X ^ (2 * n * W - ∑ i, γ i * wt i) := by
      simp_rw [xP, mul_pow]
      rw [Finset.prod_mul_distrib]
      congr 1
      simp_rw [← pow_mul]
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      have hadd : ∑ i : Fin d, (W - wt i) * γ i + ∑ i : Fin d, γ i * wt i = 2 * n * W := by
        rw [← Finset.sum_add_distrib]
        calc ∑ i : Fin d, ((W - wt i) * γ i + γ i * wt i)
            = ∑ i : Fin d, γ i * W := Finset.sum_congr rfl fun i _ => by
                rw [mul_comm (W - wt i), ← mul_add, Nat.sub_add_cancel (hwtW i)]
          _ = (∑ i : Fin d, γ i) * W := (Finset.sum_mul _ _ _).symm
          _ = 2 * n * W := by rw [hγs]
      omega
    have hEW2 : ∑ i, γ i * wt i ≤ 2 * n * W :=
      le_trans hEW (Nat.le_mul_of_pos_left W (by omega : 0 < 2 * n))
    rw [hrew, Polynomial.coeff_mul_X_pow', if_pos (Nat.sub_le _ _),
      Nat.sub_sub_self hEW2, hm2]
  have hL_eq : ((∑ p : CoordinatePairD d, xP p.1.1 * xP p.1.2) ^ n).coeff (2 * n * W) =
      (excursions d n : ℚ) := by
    rw [Fintype.sum_pow, Polynomial.finsetSum_coeff, excursions_eq_pair_moment_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hprod_p : (∏ t : Fin n, xP (p t).1.1 * xP (p t).1.2) =
        ∏ i : Fin d, xP i ^ pairIncidence d n p i := by
      have hstep : ∀ t : Fin n, xP (p t).1.1 * xP (p t).1.2 =
          ∏ i : Fin d, (if i = (p t).1.1 ∨ i = (p t).1.2 then xP i else 1) := by
        intro t
        have hne : (p t).1.1 ≠ (p t).1.2 := ne_of_lt (p t).2
        have hpair : (Finset.univ.filter fun i : Fin d => i = (p t).1.1 ∨ i = (p t).1.2) =
            {(p t).1.1, (p t).1.2} := by ext i; simp only [Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, Finset.mem_singleton]
        rw [← Finset.prod_filter, hpair, Finset.prod_pair hne]
      simp_rw [hstep]; rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_filter, Finset.prod_const]; rfl
    have hinc_sum : ∑ i : Fin d, pairIncidence d n p i = 2 * n := by
      simp only [pairIncidence]
      have hswap : (∑ i : Fin d,
          (Finset.univ.filter fun t : Fin n => i = (p t).1.1 ∨ i = (p t).1.2).card) =
          ∑ t : Fin n,
            (Finset.univ.filter fun i : Fin d => i = (p t).1.1 ∨ i = (p t).1.2).card := by
        simp_rw [Finset.card_filter]; exact Finset.sum_comm
      rw [hswap]
      have h2 : ∀ t : Fin n,
          (Finset.univ.filter fun i : Fin d => i = (p t).1.1 ∨ i = (p t).1.2).card = 2 := by
        intro t
        have hpair : (Finset.univ.filter fun i : Fin d => i = (p t).1.1 ∨ i = (p t).1.2) =
            {(p t).1.1, (p t).1.2} := by ext i; simp only [Finset.mem_filter, Finset.mem_univ,
              true_and, Finset.mem_insert, Finset.mem_singleton]
        rw [hpair, Finset.card_pair (ne_of_lt (p t).2)]
      simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    rw [hprod_p, hx_mom _ hinc_sum]
  have hR_eq : ((algebraMap ℚ (Polynomial ℚ) (1 / 2 : ℚ) *
      ((∑ i : Fin d, xP i) ^ 2 - ∑ i : Fin d, xP i ^ 2)) ^ n).coeff (2 * n * W) =
      (Nat.factorial n : ℚ) * gaussExpect (bivPow uFactor d) n := by
    rw [mul_pow, ← map_pow, Polynomial.algebraMap_eq, Polynomial.coeff_C_mul,
      sub_eq_add_neg, add_pow, Polynomial.finsetSum_coeff, gaussExpect]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hterm_c : (((∑ i : Fin d, xP i) ^ 2) ^ k *
        (-(∑ i : Fin d, xP i ^ 2)) ^ (n - k) * (Nat.choose n k : Polynomial ℚ)) =
        Polynomial.C ((-1 : ℚ) ^ (n - k) * (Nat.choose n k : ℚ)) *
          ((∑ i : Fin d, xP i) ^ (2 * k) * (∑ i : Fin d, xP i ^ 2) ^ (n - k)) := by
      rw [← pow_mul, neg_pow, map_mul, map_natCast,
        show Polynomial.C ((-1 : ℚ) ^ (n - k)) =
          (-1 : Polynomial ℚ) ^ (n - k) by simp only [map_pow, map_neg, map_one]]
      ring1
    rw [hterm_c, Polynomial.coeff_C_mul, multinomial_sum_ring d (2 * k) xP,
      multinomial_sum_ring d (n - k) (fun i => xP i ^ 2), Finset.sum_mul]
    simp_rw [Finset.mul_sum, Polynomial.finsetSum_coeff, Polynomial.algebraMap_eq,
      mul_mul_mul_comm (Polynomial.C _) _ (Polynomial.C _) _, ← map_mul,
      Polynomial.coeff_C_mul, ← Finset.prod_mul_distrib, ← pow_mul, ← pow_add]
    have hsum_ab :
        (∑ α ∈ compFinset d (2 * k), ∑ β ∈ compFinset d (n - k),
          (((Nat.factorial (2 * k) : ℚ) / ∏ i, (Nat.factorial (α i) : ℚ)) *
            ((Nat.factorial (n - k) : ℚ) / ∏ i, (Nat.factorial (β i) : ℚ))) *
            (∏ i : Fin d, xP i ^ (α i + 2 * β i)).coeff (2 * n * W)) =
        ∑ α ∈ compFinset d (2 * k), ∑ β ∈ compFinset d (n - k),
          (((Nat.factorial (2 * k) : ℚ) / ∏ i, (Nat.factorial (α i) : ℚ)) *
            ((Nat.factorial (n - k) : ℚ) / ∏ i, (Nat.factorial (β i) : ℚ))) *
            ∏ i : Fin d, centralMoment (α i + 2 * β i) :=
      Finset.sum_congr rfl fun α hα => Finset.sum_congr rfl fun β hβ => by
        rw [hx_mom]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum,
          mem_compFinset.1 hα, mem_compFinset.1 hβ]; omega
    rw [hsum_ab, bivPow_uFactor d (2 * k) (n - k)]
    set S : ℚ := ∑ α ∈ compFinset d (2 * k), ∑ β ∈ compFinset d (n - k),
      (((Nat.factorial (2 * k) : ℚ) / ∏ i, (Nat.factorial (α i) : ℚ)) *
        ((Nat.factorial (n - k) : ℚ) / ∏ i, (Nat.factorial (β i) : ℚ))) *
        ∏ i : Fin d, centralMoment (α i + 2 * β i)
    have hch : (Nat.choose n k : ℚ) * (Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ) =
        (Nat.factorial n : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hgm := gaussMoment_formula k
    have hfk : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hfnk : (Nat.factorial (n - k) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hf2k : (Nat.factorial (2 * k) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h2k : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num1)
    have h2nk : (2 : ℚ) ^ (n - k) ≠ 0 := pow_ne_zero _ (by norm_num1)
    have h2n : (1 / 2 : ℚ) ^ n = ((2 : ℚ) ^ k * (2 : ℚ) ^ (n - k))⁻¹ := by
      rw [one_div, inv_pow, ← pow_add, Nat.add_sub_of_le hkn]
    have h1 : (1 / 2 : ℚ) ^ n * (((-1 : ℚ) ^ (n - k) * (Nat.choose n k : ℚ)) * S) =
        (Nat.factorial n : ℚ) * (gaussMoment k *
          ((-1 : ℚ) ^ (n - k) /
            ((2 : ℚ) ^ (n - k) * (Nat.factorial (2 * k) : ℚ) *
              (Nat.factorial (n - k) : ℚ)) * S)) := by
      have hgm0 : gaussMoment k ≠ 0 := fun h =>
        hf2k (by rw [h, zero_mul, zero_mul] at hgm; exact hgm.symm)
      rw [h2n, ← hch, ← hgm]; simp only [div_eq_mul_inv, mul_inv]
      have e1 := inv_mul_cancel₀ h2k; have e2 := inv_mul_cancel₀ hfk
      have e3 := inv_mul_cancel₀ hfnk; have e4 := inv_mul_cancel₀ hgm0
      calc (((2 : ℚ) ^ k)⁻¹ * ((2 : ℚ) ^ (n - k))⁻¹) *
            ((-1 : ℚ) ^ (n - k) * (Nat.choose n k : ℚ) * S)
          = (Nat.choose n k : ℚ) * (Nat.factorial k : ℚ) * (Nat.factorial (n - k) : ℚ) *
            (gaussMoment k * ((-1 : ℚ) ^ (n - k) *
              (((Nat.factorial (n - k) : ℚ))⁻¹ *
                (((gaussMoment k)⁻¹ * (((Nat.factorial k : ℚ))⁻¹ * ((2 : ℚ) ^ k)⁻¹)) *
                  ((2 : ℚ) ^ (n - k))⁻¹)) * S)) +
            (((2 : ℚ) ^ (n - k))⁻¹ * (-1 : ℚ) ^ (n - k) * (Nat.choose n k : ℚ) * S) *
              (((2 : ℚ) ^ k)⁻¹ * (1 - (((Nat.factorial k : ℚ))⁻¹ * (Nat.factorial k : ℚ)) *
                (((Nat.factorial (n - k) : ℚ))⁻¹ * (Nat.factorial (n - k) : ℚ)) *
                ((gaussMoment k)⁻¹ * gaussMoment k))) := by ring1
        _ = _ := by rw [e2, e3, e4]; ring1
    exact h1
  have hfn : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [div_eq_iff hfn, mul_comm, ← hL_eq, ← hR_eq, pair_quad_ring d xP]

/-- Closed `y`-differential system and backward-heat annihilation of `(u, v, w)` in `ℚ[[y, t]]`. -/
private theorem factor_differential_closure :
    bivDerivY uFactor = vFactor ∧
    (∀ a b, bivDerivY vFactor a b = wFactor a b + 4 * uFactor a b) ∧
    (∀ a b, bivMulT (bivDerivY wFactor) a b = bivMulY wFactor a b + vFactor a b) ∧
    (∀ a b, bivHeat uFactor a b = 0) ∧
    (∀ a b, bivHeat vFactor a b = 0) ∧
    (∀ a b, bivHeat wFactor a b = 0) := by
  have hheat_u : ∀ a b, bivHeat uFactor a b = 0 := by
    intro a b
    simp only [bivHeat, bivDerivT, bivDerivY, uFactor]
    have hfa : (Nat.factorial (a + 2) : ℚ) =
        ((a + 2 : ℕ) : ℚ) * ((a + 1 : ℕ) : ℚ) * (Nat.factorial a : ℚ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring1
    have hfb : (Nat.factorial (b + 1) : ℚ) = ((b + 1 : ℕ) : ℚ) * (Nat.factorial b : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring1
    have hidx : a + 2 * (b + 1) = a + 2 + 2 * b := by omega
    have hfa0 : (Nat.factorial a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hfb0 : (Nat.factorial b : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h2b : (2 : ℚ) ^ b ≠ 0 := pow_ne_zero _ (by norm_num1)
    have ha1 : ((a + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    have ha2 : ((a + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    have hb1 : ((b + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    rw [hidx, hfa, hfb, pow_succ (-1 : ℚ), pow_succ (2 : ℚ)]
    simp only [div_eq_mul_inv, mul_inv]
    have ea1 := inv_mul_cancel₀ ha1; have ea2 := inv_mul_cancel₀ ha2
    have eb1 := inv_mul_cancel₀ hb1; norm_num1
    trans ((((b + 1 : ℕ) : ℚ)⁻¹ * ((b + 1 : ℕ) : ℚ) -
        (((a + 1 : ℕ) : ℚ)⁻¹ * ((a + 1 : ℕ) : ℚ)) * (((a + 2 : ℕ) : ℚ)⁻¹ * ((a + 2 : ℕ) : ℚ))) *
        ((-1 : ℚ) ^ b * (-1) * centralMoment (a + 2 + 2 * b) *
          ((2 : ℚ) ^ b)⁻¹ * ((Nat.factorial b : ℚ))⁻¹ * ((Nat.factorial a : ℚ))⁻¹ * (1 / 2)))
    · ring1
    · rw [ea1, ea2, eb1]; ring1
  have hheat_dy : ∀ f : BivSeries, (∀ a b, bivHeat f a b = 0) →
      ∀ a b, bivHeat (bivDerivY f) a b = 0 := by
    intro f hf a b
    have h := hf (a + 1) b
    simp only [bivHeat, bivDerivT, bivDerivY] at h ⊢
    calc ((b + 1 : ℕ) : ℚ) * (((a + 1 : ℕ) : ℚ) * f (a + 1) (b + 1)) +
          1 / 2 * (((a + 1 : ℕ) : ℚ) * (((a + 1 + 1 : ℕ) : ℚ) *
            (((a + 1 + 1 + 1 : ℕ) : ℚ) * f (a + 1 + 1 + 1) b)))
        = ((a + 1 : ℕ) : ℚ) * (((b + 1 : ℕ) : ℚ) * f (a + 1) (b + 1) +
            1 / 2 * (((a + 1 + 1 : ℕ) : ℚ) *
              (((a + 1 + 1 + 1 : ℕ) : ℚ) * f (a + 1 + 1 + 1) b))) := by ring1
      _ = 0 := by rw [h, mul_zero]
  have hheat_v : ∀ a b, bivHeat vFactor a b = 0 := hheat_dy uFactor hheat_u
  have hheat_w : ∀ a b, bivHeat wFactor a b = 0 := by
    intro a b
    have h1 := hheat_dy vFactor hheat_v a b
    have h2 := hheat_u a b
    simp only [bivHeat, bivDerivT, bivDerivY, wFactor] at h1 h2 ⊢
    have hlin : ∀ p q r s : ℚ, p + q = 0 → r + s = 0 →
        (p - 4 * r) + (q - 4 * s) = 0 := fun p q r s hp hr => by
      calc (p - 4 * r) + (q - 4 * s) = (p + q) - 4 * (r + s) := by ring1
        _ = 0 := by rw [hp, hr]; ring1
    convert hlin _ _ _ _ h1 h2 using 1; ring1
  have hvf : ∀ a b, vFactor a b =
      (-1 : ℚ) ^ b * centralMoment (a + 1 + 2 * b) /
        ((Nat.factorial a : ℚ) * (Nat.factorial b : ℚ) * (2 : ℚ) ^ b) := by
    intro a b
    simp only [vFactor, bivDerivY, uFactor]
    have hfa : (Nat.factorial (a + 1) : ℚ) = ((a + 1 : ℕ) : ℚ) * (Nat.factorial a : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring1
    have ha1 : ((a + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    rw [hfa, mul_div_assoc', div_eq_mul_inv, mul_inv, mul_inv]
    trans ((((a + 1 : ℕ) : ℚ)⁻¹ * ((a + 1 : ℕ) : ℚ)) *
        ((-1 : ℚ) ^ b * centralMoment (a + 1 + 2 * b) *
          (((2 : ℚ) ^ b)⁻¹ * (((Nat.factorial b : ℚ))⁻¹ * ((Nat.factorial a : ℚ))⁻¹))))
    · ring1
    · rw [inv_mul_cancel₀ ha1, one_mul]; simp only [div_eq_mul_inv, mul_inv]; ring1
  have hwf : ∀ a b, wFactor a b =
      (-1 : ℚ) ^ b * (centralMoment (a + 2 + 2 * b) - 4 * centralMoment (a + 2 * b)) /
        ((Nat.factorial a : ℚ) * (Nat.factorial b : ℚ) * (2 : ℚ) ^ b) := by
    intro a b
    simp only [wFactor, bivDerivY]
    rw [hvf (a + 1) b, uFactor]
    have hfa : (Nat.factorial (a + 1) : ℚ) = ((a + 1 : ℕ) : ℚ) * (Nat.factorial a : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring1
    have ha1 : ((a + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
    have hfa0 : (Nat.factorial a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hfb0 : (Nat.factorial b : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h2b : (2 : ℚ) ^ b ≠ 0 := pow_ne_zero _ (by norm_num1)
    have hidx : a + 1 + 1 + 2 * b = a + 2 + 2 * b := by omega
    rw [hidx, hfa]; simp only [div_eq_mul_inv, mul_inv]
    rw [show ((a + 1 : ℕ) : ℚ) * ((-1 : ℚ) ^ b * centralMoment (a + 2 + 2 * b) *
        (((a + 1 : ℕ) : ℚ)⁻¹ * ((Nat.factorial a : ℚ))⁻¹ *
          ((Nat.factorial b : ℚ))⁻¹ * ((2 : ℚ) ^ b)⁻¹)) =
        (((a + 1 : ℕ) : ℚ)⁻¹ * ((a + 1 : ℕ) : ℚ)) *
          ((-1 : ℚ) ^ b * centralMoment (a + 2 + 2 * b) *
            (((2 : ℚ) ^ b)⁻¹ * (((Nat.factorial b : ℚ))⁻¹ * ((Nat.factorial a : ℚ))⁻¹))) by ring1,
      inv_mul_cancel₀ ha1, one_mul]; ring1
  refine ⟨rfl, fun a b => by simp only [wFactor, sub_add_cancel], ?_, hheat_u, hheat_v, hheat_w⟩
  intro a b
  have hcr_gen : ∀ m : ℕ,
      ((m + 2 : ℕ) : ℚ) * centralMoment (m + 2) -
        4 * ((m + 1 : ℕ) : ℚ) * centralMoment m = 0 :=
    fun m => sub_eq_zero.2 (centralMoment_rec m)
  cases b with
  | zero =>
    cases a with
    | zero => simp only [bivMulT, bivMulY, hvf, pow_zero, centralMoment, zero_add, mul_zero,
      add_zero, Nat.mod_succ, one_ne_zero, ↓reduceIte, Nat.factorial_zero, Nat.cast_one, mul_one,
      div_one]
    | succ a' =>
      simp only [bivMulT, bivMulY, hwf, hvf, pow_zero, one_mul, mul_zero, add_zero,
        Nat.factorial_zero, Nat.cast_one, mul_one]
      have hfa : (Nat.factorial (a' + 1) : ℚ) =
          ((a' + 1 : ℕ) : ℚ) * (Nat.factorial a' : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring1
      have ha1 : ((a' + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
      have hfa0 : (Nat.factorial a' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hcr := hcr_gen a'
      have hidx : a' + 1 + 1 = a' + 2 := by omega
      rw [hidx, hfa]; symm
      apply mul_right_cancel₀ (mul_ne_zero ha1 hfa0)
      rw [zero_mul, add_mul, div_mul_cancel₀ _ (mul_ne_zero ha1 hfa0),
        div_mul_eq_mul_div, mul_div_assoc, mul_comm ((a' + 1 : ℕ) : ℚ),
        mul_div_cancel_left₀ _ hfa0]
      push_cast at hcr ⊢
      calc (centralMoment (a' + 2) - 4 * centralMoment a') * ((a' : ℚ) + 1) +
            centralMoment (a' + 2)
          = ((a' : ℚ) + 2) * centralMoment (a' + 2) -
              4 * ((a' : ℚ) + 1) * centralMoment a' := by ring1
        _ = 0 := hcr
  | succ b' =>
    let D : ℚ := (Nat.factorial a : ℚ) * (Nat.factorial (b' + 1) : ℚ) * (2 : ℚ) ^ (b' + 1)
    let m : ℕ := a + 1 + 2 * b'
    have hm2 : m + 2 = a + 1 + 2 * (b' + 1) := by omega
    have hL : bivMulT (bivDerivY wFactor) a (b' + 1) =
        (-1 : ℚ) ^ (b' + 1) * (-2 * ((b' + 1 : ℕ) : ℚ)) *
          (centralMoment (m + 2) - 4 * centralMoment m) / D := by
      simp only [bivMulT, bivDerivY, D]
      rw [hwf (a + 1) b']
      have hfa : (Nat.factorial (a + 1) : ℚ) = ((a + 1 : ℕ) : ℚ) * (Nat.factorial a : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring1
      have hfb : (Nat.factorial (b' + 1) : ℚ) = ((b' + 1 : ℕ) : ℚ) * (Nat.factorial b' : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring1
      have ha1 : ((a + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
      have hb1 : ((b' + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
      have hfa0 : (Nat.factorial a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hfb0 : (Nat.factorial b' : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have h2b : (2 : ℚ) ^ b' ≠ 0 := pow_ne_zero _ (by norm_num1)
      have hi1 : a + 1 + 2 + 2 * b' = m + 2 := by omega
      have hi2 : a + 1 + 2 * b' = m := rfl
      rw [hi1, hi2, hfa, hfb, pow_succ (-1 : ℚ), pow_succ (2 : ℚ), mul_div_assoc',
        div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero ha1 hfa0) hfb0) h2b)
          (mul_ne_zero (mul_ne_zero hfa0 (mul_ne_zero hb1 hfb0)) (mul_ne_zero h2b two_ne_zero))]
      ring1
    have hR1 : bivMulY wFactor a (b' + 1) =
        (-1 : ℚ) ^ (b' + 1) * (a : ℚ) *
          (centralMoment (m + 2) - 4 * centralMoment m) / D := by
      cases a with
      | zero => simp only [bivMulY, CharP.cast_eq_zero, mul_zero, zero_mul, zero_div]
      | succ a' =>
        simp only [bivMulY, D]
        rw [hwf a' (b' + 1)]
        have hfa : (Nat.factorial (a' + 1) : ℚ) =
            ((a' + 1 : ℕ) : ℚ) * (Nat.factorial a' : ℚ) := by
          rw [Nat.factorial_succ]; push_cast; ring1
        have ha1 : ((a' + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
        have hi1 : a' + 2 + 2 * (b' + 1) = m + 2 := by omega
        have hi2 : a' + 2 * (b' + 1) = m := by omega
        rw [hi1, hi2, hfa]; simp only [div_eq_mul_inv, mul_inv]
        trans ((((a' + 1 : ℕ) : ℚ)⁻¹ * ((a' + 1 : ℕ) : ℚ)) *
            ((-1 : ℚ) ^ (b' + 1) * (centralMoment (m + 2) - 4 * centralMoment m) *
              (((Nat.factorial a' : ℚ))⁻¹ * ((Nat.factorial (b' + 1) : ℚ))⁻¹ *
                ((2 : ℚ) ^ (b' + 1))⁻¹)))
        · rw [inv_mul_cancel₀ ha1, one_mul]
        · ring1
    have hR2 : vFactor a (b' + 1) = (-1 : ℚ) ^ (b' + 1) * centralMoment (m + 2) / D := by
      rw [hvf a (b' + 1), ← hm2]
    rw [hL, hR1, hR2, ← add_div]
    refine congrArg (· / D) ?_
    have hcr := centralMoment_rec m
    have hm_cast : (m : ℚ) = (a : ℚ) + 1 + 2 * (b' : ℚ) := by push_cast [m]; ring1
    have hkey : (-2 * ((b' + 1 : ℕ) : ℚ)) * (centralMoment (m + 2) - 4 * centralMoment m) =
        (a : ℚ) * (centralMoment (m + 2) - 4 * centralMoment m) + centralMoment (m + 2) := by
      apply eq_of_sub_eq_zero
      calc (-2 * ((b' + 1 : ℕ) : ℚ)) * (centralMoment (m + 2) - 4 * centralMoment m) -
            ((a : ℚ) * (centralMoment (m + 2) - 4 * centralMoment m) + centralMoment (m + 2))
          = -(((m + 2 : ℕ) : ℚ) * centralMoment (m + 2) -
              4 * ((m + 1 : ℕ) : ℚ) * centralMoment m) := by push_cast; rw [hm_cast]; ring1
        _ = 0 := by rw [hcr]; ring1
    calc (-1 : ℚ) ^ (b' + 1) * (-2 * ((b' + 1 : ℕ) : ℚ)) *
          (centralMoment (m + 2) - 4 * centralMoment m)
        = (-1 : ℚ) ^ (b' + 1) * ((-2 * ((b' + 1 : ℕ) : ℚ)) *
            (centralMoment (m + 2) - 4 * centralMoment m)) := by ring1
      _ = (-1 : ℚ) ^ (b' + 1) * (a : ℚ) * (centralMoment (m + 2) - 4 * centralMoment m) +
            (-1 : ℚ) ^ (b' + 1) * centralMoment (m + 2) := by rw [hkey]; ring1

/-- Formal Gaussian integration by parts `E_t[y f] = t E_t[f_y]` and formal Ito rule
`d/dt E_t[f] = E_t[f_t + (1/2) f_{yy}]` on `ℚ[[y, t]]`. -/
private theorem gaussExpect_ibp_and_ito (f : BivSeries) :
    gaussExpect (bivMulY f) 0 = 0 ∧
    (∀ n : ℕ, gaussExpect (bivMulY f) (n + 1) = gaussExpect (bivDerivY f) n) ∧
    (∀ n : ℕ, ((n + 1 : ℕ) : ℚ) * gaussExpect f (n + 1) = gaussExpect (bivHeat f) n) := by
  refine ⟨by simp only [gaussExpect, zero_add, Finset.range_one, bivMulY, zero_tsub,
    Finset.sum_singleton, mul_zero], ?_, ?_⟩
  · intro n
    rw [gaussExpect, Finset.sum_range_succ']
    simp only [bivMulY, mul_zero, add_zero, gaussExpect]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hsub : n + 1 - (k + 1) = n - k := by omega
    have hmul : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hsub, hmul, gaussMoment]
    change (2 * (k : ℚ) + 1) * gaussMoment k * f (2 * k + 1) (n - k) = _
    rw [bivDerivY]; push_cast; ring1
  · intro n
    have hsplit : gaussExpect (bivHeat f) n =
        (∑ k ∈ Finset.range (n + 1),
          ((n - k + 1 : ℕ) : ℚ) * gaussMoment k * f (2 * k) (n + 1 - k)) +
        (∑ k ∈ Finset.range (n + 1),
          ((k + 1 : ℕ) : ℚ) * gaussMoment (k + 1) * f (2 * (k + 1)) (n - k)) := by
      simp only [gaussExpect, bivHeat, bivDerivT, bivDerivY]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hs : n - k + 1 = n + 1 - k := by omega
      have h2k : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [gaussMoment, h2k]
      have hf1 : f (2 * k) (n - k + 1) = f (2 * k) (n + 1 - k) := congrArg (f (2 * k)) hs
      rw [hf1]; push_cast; ring1
    rw [hsplit]
    have hshift : (∑ k ∈ Finset.range (n + 1),
          ((k + 1 : ℕ) : ℚ) * gaussMoment (k + 1) * f (2 * (k + 1)) (n - k)) =
        ∑ k ∈ Finset.range (n + 2),
          (k : ℚ) * gaussMoment k * f (2 * k) (n + 1 - k) := by
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hs : n + 1 - (k + 1) = n - k := by omega
      rw [hs]
    have hext : (∑ k ∈ Finset.range (n + 1),
          ((n - k + 1 : ℕ) : ℚ) * gaussMoment k * f (2 * k) (n + 1 - k)) =
        ∑ k ∈ Finset.range (n + 2),
          (((n + 1 : ℕ) : ℚ) - (k : ℚ)) * gaussMoment k * f (2 * k) (n + 1 - k) := by
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [sub_self, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hq : ((n - k + 1 : ℕ) : ℚ) + (k : ℚ) = ((n + 1 : ℕ) : ℚ) := by
        exact_mod_cast (show n - k + 1 + k = n + 1 by omega)
      rw [eq_sub_of_add_eq hq]
    rw [hshift, hext, ← Finset.sum_add_distrib, gaussExpect, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring1

/-!
## Part II. All-dimension Birkhoff-Okubo differential system, matrix recurrence, and Fuchsian bound
-/
/-- Product-rule basis monomial `M_{d; a, b} = u^{d - a - b} v^a w^b` in `Q[[y, t]]`. -/
private noncomputable def boMonomial (d a b : ℕ) : BivSeries :=
  bivMul (bivMul (bivPow uFactor (d - a - b)) (bivPow vFactor a)) (bivPow wFactor b)
/-- Ordered list of Birkhoff-Okubo state pairs `(a, b)` for dimension `d`:
`(0, 0)` followed by all `(2 r, b)` with `b >= 1` and `2 r + b <= d`, ordered by `(b, 2 r)`. -/
private noncomputable def boStates (d : ℕ) : List (ℕ × ℕ) :=
  (0, 0) :: ((List.range d).flatMap fun b0 =>
    let b := b0 + 1
    (List.range ((d - b) / 2 + 1)).map fun r => (2 * r, b))
/-- Rank `m(d) = |B_d|` of the `d`-dimensional Birkhoff-Okubo differential system. -/
private noncomputable def boRank (d : ℕ) : ℕ := (boStates d).length
/-- Lookup of a pair `(a, b)` inside a state list, returning `none` if absent. -/
private noncomputable def boFindAux : List (ℕ × ℕ) → ℕ × ℕ → Option ℕ
  | [], _ => none
  | p :: ps, q =>
    if p.1 = q.1 ∧ p.2 = q.2 then some 0
    else Option.map Nat.succ (boFindAux ps q)
/-- Basis vector in `Fin (boRank d) -> Q` attached to state `(a, b)`, or `0` if absent. -/
private noncomputable def boBasisVec (d a b : ℕ) : Fin (boRank d) → ℚ :=
  match boFindAux (boStates d) (a, b) with
  | some k => fun j => if j.val = k then 1 else 0
  | none => fun _ => 0
/-- Linear pencil `c_0 + t c_1` of Birkhoff-Okubo state coordinates for dimension `d`. -/
private abbrev BoPencil (d : ℕ) := (Fin (boRank d) → ℚ) × (Fin (boRank d) → ℚ)
/-- Zero Birkhoff-Okubo pencil. -/
private noncomputable def boPZero (d : ℕ) : BoPencil d := (fun _ => 0, fun _ => 0)
/-- Sum of two Birkhoff-Okubo pencils. -/
private noncomputable def boPAdd (d : ℕ) (u v : BoPencil d) : BoPencil d :=
  (fun j => u.1 j + v.1 j, fun j => u.2 j + v.2 j)
/-- Rational scalar multiple of a Birkhoff-Okubo pencil. -/
private noncomputable def boPScale (d : ℕ) (s : ℚ) (u : BoPencil d) : BoPencil d :=
  (fun j => s * u.1 j, fun j => s * u.2 j)
/-- Degree-zero pencil attached to a single state `(a, b)` with coefficient `s`. -/
private noncomputable def boPSingle0 (d a b : ℕ) (s : ℚ) : BoPencil d :=
  (fun j => s * boBasisVec d a b j, fun _ => 0)
/-- Degree-one pencil `t * (s * e_{a, b})` attached to state `(a, b)` with coefficient `s`. -/
private noncomputable def boPSingle1 (d a b : ℕ) (s : ℚ) : BoPencil d :=
  (fun _ => 0, fun j => s * boBasisVec d a b j)
/-- Closed-form elimination of `E_t[M_{d; a, 0}]` (even `a <= d`) into the `Z_d` basis. -/
private noncomputable def boElimB0 (d a : ℕ) : Fin (boRank d) → ℚ :=
  if a = 0 then boBasisVec d 0 0
  else fun j =>
    -(((d - a : ℕ) : ℚ) * boBasisVec d a 1 j) -
      (((a - 1 : ℕ) : ℚ) * boBasisVec d (a - 2) 2 j) -
      (4 * ((a - 1 : ℕ) : ℚ) * boBasisVec d (a - 2) 1 j)
/-- Closed-form pencil representing `t E_t[M_{d; a, b}]` for even `a` and `a + b <= d`. -/
private noncomputable def boElimTM (d a b : ℕ) : BoPencil d :=
  if b = 0 then (fun _ => 0, boElimB0 d a) else boPSingle0 d a b 1
/-- Pole-free part `E_t[y M_{d; a, b}] - (b / (1 - b)) E_t[M_{d; a + 1, b - 1}]` for `b >= 2`. -/
private noncomputable def boElimYNoPole (d a b : ℕ) : Fin (boRank d) → ℚ :=
  let inv : ℚ := (1 - (b : ℚ))⁻¹
  fun j =>
    inv * (((d - a - b : ℕ) : ℚ) * boBasisVec d (a + 1) b j +
      (a : ℚ) * boBasisVec d (a - 1) (b + 1) j +
      4 * (a : ℚ) * boBasisVec d (a - 1) b j)
/-- Closed-form pencil representing `t E_t[y M_{d; a, b}]` for `b >= 2` and odd `a`. -/
private noncomputable def boElimTYGe2 (d a b : ℕ) : BoPencil d :=
  boPAdd d (boPScale d ((b : ℚ) / (1 - (b : ℚ))) (boElimTM d (a + 1) (b - 1)))
    (fun _ => 0, boElimYNoPole d a b)
/-- Ascending recursion representing `t E_t[y M_{d; 2 r + 1, 1}]` for `2 r + 1 < d`. -/
private noncomputable def boElimTY1 (d : ℕ) : ℕ → BoPencil d
  | 0 =>
    boPScale d (-(((d - 1 : ℕ) : ℚ))⁻¹)
      (boPAdd d (boPAdd d (boPSingle0 d 0 1 2)
        (boPScale d ((d - 1 : ℕ) : ℚ) (boElimTM d 2 0)))
        (boPScale d 4 (boElimTM d 0 0)))
  | r + 1 =>
    let c : ℕ := 2 * (r + 1)
    boPScale d (-(((d - c - 1 : ℕ) : ℚ))⁻¹)
      (boPAdd d
        (boPAdd d
          (boPAdd d (boPSingle0 d c 1 ((c + 2 : ℕ) : ℚ))
            (boPScale d ((d - c - 1 : ℕ) : ℚ) (boElimTM d (c + 2) 0)))
          (boPScale d (4 * ((c + 1 : ℕ) : ℚ)) (boElimTM d c 0)))
        (boPAdd d
          (boPScale d (c : ℚ) (boElimTYGe2 d (2 * r + 1) 2))
          (boPScale d (4 * (c : ℚ)) (boElimTY1 d r))))
/-- Closed-form pencil representing `t E_t[y M_{d; a, b}]` for odd `a` and `b >= 1`. -/
private noncomputable def boElimTY (d a b : ℕ) : BoPencil d :=
  if b = 1 then boElimTY1 d (a / 2) else boElimTYGe2 d a b
/-- Closed-form Birkhoff-Okubo row pencil `(A_0^{(d)} + t A_1^{(d)})_{(a, b), *}` for `(a, b)`. -/
private noncomputable def boRowPencil (d a b : ℕ) : BoPencil d :=
  if a = 0 ∧ b = 0 then
    boPScale d ((d : ℚ) * ((d - 1 : ℕ) : ℚ) / 2) (boElimTM d 2 0)
  else
    let c : ℕ := d - a - b
    let base : BoPencil d := boPSingle0 d a b 1
    let part1 : BoPencil d :=
      if 2 ≤ b then
        let cb2 : ℚ := (b : ℚ) * ((b - 1 : ℕ) : ℚ) / 2
        let inv : ℚ := (1 - (b : ℚ))⁻¹
        let head : Fin (boRank d) → ℚ :=
          if b = 2 then boElimB0 d (a + 2)
          else fun j => ((2 - (b : ℚ)) / (1 - (b : ℚ))) * boElimYNoPole d (a + 1) (b - 1) j
        boPAdd d
          (boPAdd d (fun j => cb2 * head j, fun _ => 0) (boPSingle0 d a b (cb2 * inv)))
          (boPAdd d
            (if 0 < c then boPScale d (cb2 * inv * (c : ℚ)) (boElimTY d (a + 1) b)
              else boPZero d)
            (if 0 < a then
              boPAdd d (boPScale d (cb2 * inv * (a : ℚ)) (boElimTY d (a - 1) (b + 1)))
                (boPScale d (cb2 * inv * 4 * (a : ℚ)) (boElimTY d (a - 1) b))
              else boPZero d))
      else boPZero d
    let part2 : BoPencil d :=
      if 0 < c then
        boPAdd d (boPScale d ((c * b : ℕ) : ℚ) (boElimTY d (a + 1) b))
          (boPScale d ((c * b : ℕ) : ℚ) (boElimTM d (a + 2) (b - 1)))
      else boPZero d
    let part3 : BoPencil d :=
      if 0 < a then
        boPAdd d
          (boPAdd d (boPScale d ((a * b : ℕ) : ℚ) (boElimTY d (a - 1) (b + 1)))
            (boPSingle0 d a b ((a * b : ℕ) : ℚ)))
          (boPAdd d (boPScale d (4 * ((a * b : ℕ) : ℚ)) (boElimTY d (a - 1) b))
            (boPScale d (4 * ((a * b : ℕ) : ℚ)) (boElimTM d a (b - 1))))
      else boPZero d
    let part4 : BoPencil d :=
      boPAdd d
        (boPAdd d
          (if 2 ≤ c then boPSingle1 d (a + 2) b ((c : ℚ) * ((c - 1 : ℕ) : ℚ) / 2)
            else boPZero d)
          (if 2 ≤ a then
            let ca2 : ℚ := (a : ℚ) * ((a - 1 : ℕ) : ℚ) / 2
            boPAdd d (boPAdd d (boPSingle1 d (a - 2) (b + 2) ca2)
              (boPSingle1 d (a - 2) (b + 1) (8 * ca2)))
              (boPSingle1 d (a - 2) b (16 * ca2))
            else boPZero d))
        (if 0 < c ∧ 0 < a then
          boPAdd d (boPSingle1 d a (b + 1) ((c * a : ℕ) : ℚ))
            (boPSingle1 d a b (4 * ((c * a : ℕ) : ℚ)))
          else boPZero d)
    boPAdd d (boPAdd d (boPAdd d (boPAdd d base part1) part2) part3) part4
/-- State pair `(a, b)` indexed by `i : Fin (boRank d)`. -/
private noncomputable def boStateAt (d : ℕ) (i : Fin (boRank d)) : ℕ × ℕ :=
  ((boStates d).drop i.val).headD (0, 0)
/-- Residue matrix `A_0^{(d)}` at `t = 0` of the `d`-dimensional Birkhoff-Okubo system. -/
private noncomputable def boA0 (d : ℕ) (i j : Fin (boRank d)) : ℚ :=
  let p := boStateAt d i
  (boRowPencil d p.1 p.2).1 j
/-- Exponential-type matrix `A_1^{(d)}` at `t = infinity` of the `d`-dimensional system. -/
private noncomputable def boA1 (d : ℕ) (i j : Fin (boRank d)) : ℚ :=
  let p := boStateAt d i
  (boRowPencil d p.1 p.2).2 j
/-- Coefficient of `t^n` in the `i`-th Birkhoff-Okubo state series `Z_{d, i}(t)`. -/
private noncomputable def boZCoeff (d : ℕ) (i : Fin (boRank d)) (n : ℕ) : ℚ :=
  let p := boStateAt d i
  if p.1 = 0 ∧ p.2 = 0 then gaussExpect (boMonomial d 0 0) n
  else match n with
    | 0 => 0
    | n' + 1 => gaussExpect (boMonomial d p.1 p.2) n'
/-- Formal power-series state vector `Z_d(t)` of the `d`-dimensional Birkhoff-Okubo system. -/
private noncomputable def boZ (d : ℕ) (i : Fin (boRank d)) : PowerSeries ℚ :=
  PowerSeries.mk (boZCoeff d i)
/-- Factorial-rescaled state vector `w_d(n) = n! [t^n] Z_d(t)` with `w_{d, 0}(n) = a_d(n)`. -/
private noncomputable def boVec (d n : ℕ) (i : Fin (boRank d)) : ℚ :=
  (Nat.factorial n : ℚ) * boZCoeff d i n
/-- Formal Laplace-transformed state vector `W_d(X) = sum_n w_d(n) (X / S_d)^n`. -/
private noncomputable def boW (d : ℕ) (i : Fin (boRank d)) : PowerSeries ℚ :=
  PowerSeries.mk fun n => boVec d n i / (stepCount d : ℚ) ^ n
private lemma mem_boStates_iff (d a b : ℕ) :
    (a, b) ∈ boStates d ↔ (a = 0 ∧ b = 0) ∨ (a % 2 = 0 ∧ 1 ≤ b ∧ a + b ≤ d) := by
  simp only [boStates, List.mem_cons, Prod.mk.injEq, List.mem_flatMap, List.mem_range,
    List.mem_map]
  refine ⟨?_, ?_⟩
  · rintro (h | ⟨b0, hb0, r, hr, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨by omega, by omega, by omega⟩
  · rintro (h | ⟨he, hb1, hab⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b - 1, by omega, a / 2, by omega, by omega, by omega⟩
private lemma boStates_nodup (d : ℕ) : (boStates d).Nodup := by
  rw [boStates, List.nodup_cons]
  refine ⟨?_, List.nodup_flatMap.2 ⟨?_, ?_⟩⟩
  · simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq, not_exists, not_and]
    intro b0 _ r _ _; omega
  · intro b0 _
    exact List.Nodup.map (fun r1 r2 h => by have := congrArg Prod.fst h; omega) List.nodup_range
  · refine List.nodup_range.pairwise_of_forall_ne fun b1 _ b2 _ hne => ?_
    intro p hp1 hp2
    rcases List.mem_map.1 hp1 with ⟨_, _, e1⟩
    rcases List.mem_map.1 hp2 with ⟨_, _, e2⟩
    have := congrArg Prod.snd (e1.trans e2.symm); omega
private lemma headD_drop_eq_getElem :
    ∀ (L : List (ℕ × ℕ)) (k : ℕ) (hk : k < L.length), (L.drop k).headD (0, 0) = L[k]
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: xs, k + 1, hk => headD_drop_eq_getElem xs k (Nat.lt_of_succ_lt_succ hk)
private lemma boStateAt_zero (d : ℕ) :
    boStateAt d ⟨0, by simp only [boRank, boStates, List.length_cons, List.length_flatMap,
      List.length_map, List.length_range, List.sum_map_add, List.map_const', List.sum_replicate,
      smul_eq_mul, mul_one, lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le]⟩ = (0, 0) := rfl
private lemma boStateAt_mem (d : ℕ) (i : Fin (boRank d)) : boStateAt d i ∈ boStates d := by
  rw [boStateAt, headD_drop_eq_getElem (boStates d) i.val i.isLt]; exact List.getElem_mem _
private lemma boStateAt_inj (d : ℕ) : Function.Injective (boStateAt d) := by
  intro i j hij
  simp only [boStateAt, headD_drop_eq_getElem (boStates d) _ i.isLt,
    headD_drop_eq_getElem (boStates d) _ j.isLt] at hij
  exact Fin.ext ((boStates_nodup d).getElem_inj_iff.1 hij)
private lemma boFindAux_spec :
    ∀ (L : List (ℕ × ℕ)), L.Nodup → ∀ (q : ℕ × ℕ),
      (∀ k (hk : k < L.length), L[k] = q → boFindAux L q = some k) ∧
      (q ∉ L → boFindAux L q = none)
  | [], _, _ => ⟨fun _ hk => absurd hk (Nat.not_lt_zero _), fun _ => rfl⟩
  | p :: ps, hnd, q => by
    rcases List.nodup_cons.1 hnd with ⟨hp, hps⟩
    rcases boFindAux_spec ps hps q with ⟨hs, hn⟩
    refine ⟨fun k hk he => ?_, fun hnm => ?_⟩
    · cases k with
      | zero =>
        simp only [List.getElem_cons_zero] at he
        simp only [boFindAux, he.symm, and_self, ↓reduceIte]
      | succ k' =>
        simp only [List.getElem_cons_succ] at he
        have hne : ¬(p.1 = q.1 ∧ p.2 = q.2) := fun ⟨e1, e2⟩ =>
          hp (by rw [Prod.ext e1 e2, ← he]; exact List.getElem_mem _)
        simp only [boFindAux, hne, ↓reduceIte, hs k' (Nat.lt_of_succ_lt_succ hk) he,
          Option.map_some, Nat.succ_eq_add_one]
    · have hne' : ¬(p.1 = q.1 ∧ p.2 = q.2) := fun ⟨e1, e2⟩ =>
        hnm (by rw [← Prod.ext e1 e2]; exact List.mem_cons_self)
      simp only [boFindAux, hne', ↓reduceIte, hn (fun hm => hnm (List.mem_cons_of_mem _ hm)),
        Option.map_none]
private lemma boBasisVec_eval (d a b : ℕ) (j : Fin (boRank d)) :
    boBasisVec d a b j = if boStateAt d j = (a, b) then 1 else 0 := by
  rcases boFindAux_spec (boStates d) (boStates_nodup d) (a, b) with ⟨hs, hn⟩
  by_cases h : (a, b) ∈ boStates d
  · rcases List.mem_iff_getElem.1 h with ⟨k, hk, he⟩
    have hst : boStateAt d ⟨k, hk⟩ = (a, b) := by
      rw [boStateAt, headD_drop_eq_getElem _ k hk, he]
    simp only [boBasisVec, hs k hk he]
    by_cases hjk : j.val = k
    · have hj : j = ⟨k, hk⟩ := Fin.ext hjk
      rw [if_pos hjk, hj, if_pos hst]
    · rw [if_neg hjk, if_neg (fun heq => hjk (congrArg Fin.val
        (boStateAt_inj d (heq.trans hst.symm))))]
  · simp only [boBasisVec, hn h]
    rw [if_neg (fun heq => h (by rw [← heq]; exact boStateAt_mem d j))]
private noncomputable def bivAdd (f g : BivSeries) : BivSeries := fun a b => f a b + g a b
private noncomputable def bivScale (s : ℚ) (f : BivSeries) : BivSeries := fun a b => s * f a b
private noncomputable def bivZero : BivSeries := fun _ _ => 0
private lemma bivMul_comm (f g : BivSeries) : bivMul f g = bivMul g f := by
  ext a b; simp only [bivMul]
  rw [← Finset.sum_range_reflect (fun i => ∑ j ∈ Finset.range (b + 1),
    f i j * g (a - i) (b - j))]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hia : i ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [← Finset.sum_range_reflect (fun j => f _ j * g _ (b - j))]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjb : j ≤ b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  simp only [Nat.add_sub_cancel, show a - (a - i) = i by omega,
    show b - (b - j) = j by omega, mul_comm]
private lemma sum_range_assoc {R : Type*} [CommSemiring R] (n : ℕ) (F : ℕ → ℕ → ℕ → R) :
    (∑ i ∈ Finset.range (n + 1), ∑ u ∈ Finset.range (i + 1), F u (i - u) (n - i)) =
    (∑ u ∈ Finset.range (n + 1), ∑ v ∈ Finset.range (n - u + 1), F u v (n - u - v)) := by
  symm
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨x.1 + x.2, x.1⟩) ?_ ?_ ?_ (fun x _ => ?_)
  · intro x hx; simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢; omega
  · intro x1 _ x2 _ h
    have e1 : x1.1 + x1.2 = x2.1 + x2.2 := congrArg Sigma.fst h
    have e2 : x1.1 = x2.1 := congrArg Sigma.snd h
    rcases x1 with ⟨a1, b1⟩; rcases x2 with ⟨a2, b2⟩
    change a1 + b1 = a2 + b2 at e1; change a1 = a2 at e2
    subst e2; exact Sigma.ext rfl (heq_of_eq (show b1 = b2 by omega))
  · intro y hy; rcases y with ⟨y1, y2⟩
    rcases Finset.mem_sigma.1 hy with ⟨hy1, hy2⟩
    have h1 : y1 < n + 1 := Finset.mem_range.1 hy1
    have h2 : y2 < y1 + 1 := Finset.mem_range.1 hy2
    exact ⟨⟨y2, y1 - y2⟩, Finset.mem_sigma.2 ⟨Finset.mem_range.2 (show y2 < n + 1 by omega),
      Finset.mem_range.2 (show y1 - y2 < n - y2 + 1 by omega)⟩,
      Sigma.ext (show y2 + (y1 - y2) = y1 by omega) (heq_of_eq rfl)⟩
  · rcases x with ⟨x1, x2⟩
    change F x1 x2 (n - x1 - x2) = F x1 (x1 + x2 - x1) (n - (x1 + x2))
    rw [show x1 + x2 - x1 = x2 by omega, show n - (x1 + x2) = n - x1 - x2 by omega]
private lemma bivMul_assoc (f g h : BivSeries) :
    bivMul (bivMul f g) h = bivMul f (bivMul g h) := by
  ext a b; simp only [bivMul, Finset.sum_mul, Finset.mul_sum]
  simp_rw [mul_assoc]
  have hsw : ∀ i : ℕ, (∑ j ∈ Finset.range (b + 1), ∑ u ∈ Finset.range (i + 1),
      ∑ k ∈ Finset.range (j + 1), f u k * (g (i - u) (j - k) * h (a - i) (b - j))) =
      ∑ u ∈ Finset.range (i + 1), ∑ j ∈ Finset.range (b + 1),
      ∑ k ∈ Finset.range (j + 1), f u k * (g (i - u) (j - k) * h (a - i) (b - j)) :=
    fun _ => Finset.sum_comm
  simp_rw [hsw]
  rw [sum_range_assoc a (fun u v w => ∑ j ∈ Finset.range (b + 1),
    ∑ k ∈ Finset.range (j + 1), f u k * (g v (j - k) * h w (b - j)))]
  refine Finset.sum_congr rfl fun u _ => ?_
  calc ∑ i ∈ Finset.range (a - u + 1), ∑ x ∈ Finset.range (b + 1),
        ∑ x_1 ∈ Finset.range (x + 1), f u x_1 * (g i (x - x_1) * h (a - u - i) (b - x))
      = ∑ i ∈ Finset.range (a - u + 1), ∑ p ∈ Finset.range (b + 1),
          ∑ q ∈ Finset.range (b - p + 1), f u p * (g i q * h (a - u - i) (b - p - q)) :=
        Finset.sum_congr rfl fun i _ =>
          sum_range_assoc b (fun p q r => f u p * (g i q * h (a - u - i) r))
    _ = _ := Finset.sum_comm
private lemma bivMul_add_left (f g h : BivSeries) :
    bivMul (bivAdd f g) h = bivAdd (bivMul f h) (bivMul g h) := by
  ext a b; simp only [bivMul, bivAdd, add_mul, Finset.sum_add_distrib]
private lemma bivMul_add_right (f g h : BivSeries) :
    bivMul f (bivAdd g h) = bivAdd (bivMul f g) (bivMul f h) := by
  rw [bivMul_comm, bivMul_add_left, bivMul_comm g, bivMul_comm h]
private lemma bivMul_scale_left (s : ℚ) (f g : BivSeries) :
    bivMul (bivScale s f) g = bivScale s (bivMul f g) := by
  ext a b; simp only [bivMul, bivScale, mul_assoc, Finset.mul_sum]
private lemma bivMul_scale_right (s : ℚ) (f g : BivSeries) :
    bivMul f (bivScale s g) = bivScale s (bivMul f g) := by
  rw [bivMul_comm, bivMul_scale_left, bivMul_comm]
private lemma bivMul_zero_left (f : BivSeries) : bivMul bivZero f = bivZero := by
  ext a b; simp only [bivMul, bivZero, zero_mul, Finset.sum_const_zero]
private lemma bivMul_zero_right (f : BivSeries) : bivMul f bivZero = bivZero := by
  rw [bivMul_comm, bivMul_zero_left]
private lemma bivMul_one_right (f g : BivSeries) : bivMul f (bivPow g 0) = f := by
  ext a b; simp only [bivMul, bivPow]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_range.2 (Nat.lt_succ_self a))]
  · rw [Finset.sum_eq_single_of_mem b (Finset.mem_range.2 (Nat.lt_succ_self b))]
    · simp only [tsub_self, and_self, ↓reduceIte, mul_one]
    · intro j hj hjb; have := Finset.mem_range.1 hj; simp only [tsub_self, show b - j ≠ 0 by omega,
      and_false, ↓reduceIte, mul_zero]
  · intro i hi hia; have := Finset.mem_range.1 hi
    exact Finset.sum_eq_zero fun j _ => by simp only [show a - i ≠ 0 by omega, false_and,
      ↓reduceIte, mul_zero]
private lemma bivMul_one_left (f g : BivSeries) : bivMul (bivPow g 0) f = f := by
  rw [bivMul_comm, bivMul_one_right]
private lemma bivPow_succ_r (f : BivSeries) (k : ℕ) :
    bivMul (bivPow f k) f = bivPow f (k + 1) := rfl

private lemma bivPow_succ_l (f : BivSeries) (k : ℕ) :
    bivMul f (bivPow f k) = bivPow f (k + 1) := bivMul_comm f (bivPow f k)

private lemma bivPow_split (f : BivSeries) {k : ℕ} (hk : 1 ≤ k) :
    bivPow f k = bivMul (bivPow f (k - 1)) f := by
  cases k with | zero => omega | succ _ => rfl
private lemma bivMulY_add (f g : BivSeries) :
    bivMulY (bivAdd f g) = bivAdd (bivMulY f) (bivMulY g) := by
  ext a b; cases a <;> simp only [bivMulY, bivAdd, add_zero]
private lemma bivMulY_scale (s : ℚ) (f : BivSeries) :
    bivMulY (bivScale s f) = bivScale s (bivMulY f) := by
  ext a b; cases a <;> simp only [bivMulY, bivScale, mul_zero]
private lemma bivMulT_add (f g : BivSeries) :
    bivMulT (bivAdd f g) = bivAdd (bivMulT f) (bivMulT g) := by
  ext a b; cases b <;> simp only [bivMulT, bivAdd, add_zero]
private lemma bivMulT_scale (s : ℚ) (f : BivSeries) :
    bivMulT (bivScale s f) = bivScale s (bivMulT f) := by
  ext a b; cases b <;> simp only [bivMulT, bivScale, mul_zero]
private lemma bivMulT_zero : bivMulT bivZero = bivZero := by ext a b; cases b <;> rfl
private lemma bivMul_mulY_right (f g : BivSeries) :
    bivMul f (bivMulY g) = bivMulY (bivMul f g) := by
  ext a b; cases a with
  | zero => simp only [bivMul, zero_add, Finset.range_one, bivMulY, zero_tsub, mul_zero,
    Finset.sum_const_zero]
  | succ a' =>
    simp only [bivMul, bivMulY]
    rw [Finset.sum_range_succ, show a' + 1 - (a' + 1) = 0 from Nat.sub_self _, add_comm]
    have hz : ∑ j ∈ Finset.range (b + 1), f (a' + 1) j *
        (match (0 : ℕ), b - j with | 0, _ => 0 | k + 1, l => g k l) = 0 := by simp only [mul_zero,
          Finset.sum_const_zero]
    rw [hz, zero_add]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
    have hlt : i ≤ a' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show a' + 1 - i = (a' - i) + 1 by omega]
private lemma bivMul_mulY_left (f g : BivSeries) :
    bivMul (bivMulY f) g = bivMulY (bivMul f g) := by
  rw [bivMul_comm, bivMul_mulY_right, bivMul_comm]
private lemma bivMul_mulT_right (f g : BivSeries) :
    bivMul f (bivMulT g) = bivMulT (bivMul f g) := by
  ext a b; cases b with
  | zero => simp only [bivMul, zero_add, Finset.range_one, bivMulT, zero_tsub, mul_zero,
    Finset.sum_const_zero]
  | succ b' =>
    simp only [bivMul, bivMulT]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_range_succ, Nat.sub_self]
    have hz : f i (b' + 1) * (match a - i, (0 : ℕ) with | _, 0 => 0 | k, l + 1 => g k l) = 0 :=
      mul_zero _
    rw [hz, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hlt : j ≤ b' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [show b' + 1 - j = (b' - j) + 1 by omega]
private lemma bivMul_mulT_left (f g : BivSeries) :
    bivMul (bivMulT f) g = bivMulT (bivMul f g) := by
  rw [bivMul_comm, bivMul_mulT_right, bivMul_comm]
private lemma bivMulT_mulY (f : BivSeries) : bivMulT (bivMulY f) = bivMulY (bivMulT f) := by
  ext a b; cases a <;> cases b <;> rfl
private lemma leibniz_range (n : ℕ) (A B : ℕ → ℚ) :
    ((n + 1 : ℕ) : ℚ) * ∑ i ∈ Finset.range (n + 2), A i * B (n + 1 - i) =
      ∑ i ∈ Finset.range (n + 1),
        (((i + 1 : ℕ) : ℚ) * A (i + 1) * B (n - i) +
          A i * (((n - i + 1 : ℕ) : ℚ) * B (n - i + 1))) := by
  rw [Finset.sum_add_distrib]
  have h1 : (∑ i ∈ Finset.range (n + 1), ((i + 1 : ℕ) : ℚ) * A (i + 1) * B (n - i)) =
      ∑ i ∈ Finset.range (n + 2), (i : ℚ) * A i * B (n + 1 - i) := by
    rw [Finset.sum_range_succ' (fun i => (i : ℚ) * A i * B (n + 1 - i))]
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
    exact Finset.sum_congr rfl fun i _ => by rw [show n + 1 - (i + 1) = n - i by omega]
  have h2 : (∑ i ∈ Finset.range (n + 1), A i * (((n - i + 1 : ℕ) : ℚ) * B (n - i + 1))) =
      ∑ i ∈ Finset.range (n + 2), (((n + 1 : ℕ) : ℚ) - (i : ℚ)) * A i * B (n + 1 - i) := by
    symm; rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, sub_self, zero_mul, zero_mul,
      add_zero]
    symm
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show n + 1 - i = n - i + 1 by omega, show ((n - i + 1 : ℕ) : ℚ) =
      ((n + 1 : ℕ) : ℚ) - (i : ℚ) by rw [show n - i + 1 = n + 1 - i by omega,
        Nat.cast_sub (by omega)]]; push_cast; ring1
  rw [h1, h2, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring1
private lemma bivDerivY_mul (f g : BivSeries) :
    bivDerivY (bivMul f g) = bivAdd (bivMul (bivDerivY f) g) (bivMul f (bivDerivY g)) := by
  ext a b; simp only [bivDerivY, bivMul, bivAdd]
  rw [Finset.sum_comm, Finset.mul_sum]
  have hl : ∀ j, ((a + 1 : ℕ) : ℚ) * ∑ i ∈ Finset.range (a + 2), f i j * g (a + 1 - i) (b - j) =
      ∑ i ∈ Finset.range (a + 1), (((i + 1 : ℕ) : ℚ) * f (i + 1) j * g (a - i) (b - j) +
        f i j * (((a - i + 1 : ℕ) : ℚ) * g (a - i + 1) (b - j))) :=
    fun j => leibniz_range a (fun i => f i j) (fun k => g k (b - j))
  simp_rw [hl, Finset.sum_add_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.range (b + 1))]
private lemma bivDerivT_mul (f g : BivSeries) :
    bivDerivT (bivMul f g) = bivAdd (bivMul (bivDerivT f) g) (bivMul f (bivDerivT g)) := by
  ext a b; simp only [bivDerivT, bivMul, bivAdd, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum]; exact leibniz_range b (f i) (g (a - i))
private lemma bivDerivY_add (f g : BivSeries) :
    bivDerivY (bivAdd f g) = bivAdd (bivDerivY f) (bivDerivY g) := by
  ext a b; simp only [bivDerivY, Nat.cast_add, Nat.cast_one, bivAdd, mul_add]
private lemma bivDerivY_pow (f : BivSeries) (k : ℕ) :
    bivDerivY (bivPow f k) = bivScale (k : ℚ) (bivMul (bivPow f (k - 1)) (bivDerivY f)) := by
  induction k with
  | zero => ext a b; simp only [bivDerivY, Nat.cast_add, Nat.cast_one, bivPow, Nat.add_eq_zero_iff,
    one_ne_zero, and_false, false_and, ↓reduceIte, mul_zero, bivScale, CharP.cast_eq_zero,
    zero_tsub, zero_mul]
  | succ k ih =>
    simp only [bivPow, bivDerivY_mul, ih, Nat.add_sub_cancel]
    cases k with
    | zero =>
      rw [bivMul_scale_left, bivMul_one_left]
      ext a b; simp only [bivAdd, bivScale, CharP.cast_eq_zero, zero_mul, zero_add, Nat.cast_one,
        one_mul]
    | succ k' =>
      rw [bivMul_scale_left, bivMul_assoc (bivPow f (k' + 1 - 1)) (bivDerivY f) f,
        bivMul_comm (bivDerivY f) f, ← bivMul_assoc _ f (bivDerivY f), bivPow_succ_r]
      ext a b; simp only [bivAdd, bivScale]; push_cast; ring1
private lemma bivHeat_prod (f g : BivSeries) :
    bivHeat (bivMul f g) = bivAdd (bivAdd (bivMul (bivHeat f) g) (bivMul f (bivHeat g)))
      (bivMul (bivDerivY f) (bivDerivY g)) := by
  have hd2 : bivDerivY (bivDerivY (bivMul f g)) =
      bivAdd (bivAdd (bivMul (bivDerivY (bivDerivY f)) g) (bivMul f (bivDerivY (bivDerivY g))))
        (bivScale 2 (bivMul (bivDerivY f) (bivDerivY g))) := by
    rw [bivDerivY_mul, bivDerivY_add, bivDerivY_mul, bivDerivY_mul]
    ext a b; simp only [bivAdd, bivScale]; ring1
  ext a b
  have h1 := congrFun (congrFun (bivDerivT_mul f g) a) b
  have h2 := congrFun (congrFun hd2 a) b
  simp only [bivHeat] at *; rw [h1, h2]
  simp only [bivAdd, bivScale, bivMul, bivHeat, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring1

private lemma bivHeat_pow_zero {f : BivSeries} (hf : bivHeat f = bivZero) (k : ℕ) :
    bivHeat (bivPow f k) = bivScale ((k : ℚ) * ((k - 1 : ℕ) : ℚ) / 2)
      (bivMul (bivPow f (k - 2)) (bivMul (bivDerivY f) (bivDerivY f))) := by
  induction k with
  | zero => ext a b; simp only [bivHeat, bivDerivT, Nat.cast_add, Nat.cast_one, bivPow,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mul_zero, one_div, bivDerivY, and_self,
    false_and, add_zero, bivScale, CharP.cast_eq_zero, zero_tsub, zero_div, zero_mul]
  | succ k ih =>
    cases k with
    | zero =>
      rw [show bivPow f 1 = f from bivMul_one_left f f, hf]; ext a b; simp only [bivZero, bivScale,
        zero_add, Nat.cast_one, tsub_self, CharP.cast_eq_zero, mul_zero, zero_div, Nat.one_le_ofNat,
        Nat.sub_eq_zero_of_le, zero_mul]
    | succ k' =>
      change bivHeat (bivMul (bivPow f (k' + 1)) f) = _
      rw [bivHeat_prod, hf, bivMul_zero_right, ih, bivDerivY_pow, bivMul_scale_left,
        bivMul_scale_left, Nat.add_sub_cancel, bivMul_assoc (bivPow f k') (bivDerivY f)]
      cases k' with
      | zero => ext a b; simp only [bivAdd, bivScale, zero_add, Nat.cast_one, CharP.cast_eq_zero,
        mul_zero, zero_div, Nat.one_le_ofNat, Nat.sub_eq_zero_of_le, zero_mul, bivZero, add_zero,
        one_mul, Nat.reduceAdd, Nat.cast_ofNat, Nat.add_one_sub_one, mul_one, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, div_self, tsub_self]
      | succ k'' =>
        rw [show k'' + 1 + 1 - 2 = k'' from rfl, show k'' + 1 + 1 + 1 - 2 = k'' + 1 from rfl,
          bivMul_assoc (bivPow f k''), bivMul_comm _ f, ← bivMul_assoc (bivPow f k''),
          bivPow_succ_r]
        ext a b; simp only [bivAdd, bivScale, bivZero]; push_cast; ring1

private lemma gaussExpect_add (f g : BivSeries) (n : ℕ) :
    gaussExpect (bivAdd f g) n = gaussExpect f n + gaussExpect g n := by
  simp only [gaussExpect, bivAdd, mul_add, Finset.sum_add_distrib]
private lemma gaussExpect_scale (s : ℚ) (f : BivSeries) (n : ℕ) :
    gaussExpect (bivScale s f) n = s * gaussExpect f n := by
  simp only [gaussExpect, bivScale, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring1
private lemma gaussExpect_zero (n : ℕ) : gaussExpect bivZero n = 0 := by
  simp only [gaussExpect, bivZero, mul_zero, Finset.sum_const_zero]
private lemma gaussExpect_mulT_succ (f : BivSeries) (n : ℕ) :
    gaussExpect (bivMulT f) (n + 1) = gaussExpect f n := by
  rw [gaussExpect, Finset.sum_range_succ, Nat.sub_self]
  have hz : gaussMoment (n + 1) * bivMulT f (2 * (n + 1)) 0 = 0 := mul_zero _
  rw [hz, add_zero, gaussExpect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hle : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  rw [show n + 1 - k = (n - k) + 1 by omega]; rfl
private lemma gaussExpect_mulT_zero (f : BivSeries) : gaussExpect (bivMulT f) 0 = 0 := by
  simp only [gaussExpect, zero_add, Finset.range_one, bivMulT, zero_tsub, mul_zero,
    Finset.sum_const_zero]
private lemma gaussExpect_mulY_sq (f : BivSeries) (n : ℕ) :
    gaussExpect (bivMulY (bivMulY f)) (n + 1) =
      gaussExpect f n + gaussExpect (bivMulY (bivMulT (bivDerivY f))) (n + 1) := by
  rw [(gaussExpect_ibp_and_ito (bivMulY f)).2.1]
  have hdy : bivDerivY (bivMulY f) = bivAdd f (bivMulY (bivDerivY f)) := by
    ext a b; cases a <;> (simp only [bivDerivY, zero_add, Nat.cast_one, bivMulY, one_mul, bivAdd,
      add_zero, Nat.cast_add]; try ring1)
  rw [hdy, gaussExpect_add]; congr 1
  rw [← bivMulT_mulY, gaussExpect_mulT_succ]
private lemma boMonomial_derivY_mulT (d a b : ℕ) (hab : a + b ≤ d) :
    bivMulT (bivDerivY (boMonomial d a b)) =
      bivAdd (bivAdd
        (if 0 < d - a - b then
          bivScale ((d - a - b : ℕ) : ℚ) (bivMulT (boMonomial d (a + 1) b)) else bivZero)
        (if 0 < a then bivAdd
          (bivScale (a : ℚ) (bivMulT (boMonomial d (a - 1) (b + 1))))
          (bivScale (4 * (a : ℚ)) (bivMulT (boMonomial d (a - 1) b))) else bivZero))
        (if 0 < b then bivAdd
          (bivScale (b : ℚ) (bivMulY (boMonomial d a b)))
          (bivScale (b : ℚ) (boMonomial d (a + 1) (b - 1))) else bivZero) := by
  rcases factor_differential_closure with ⟨hdu, hdv_pt, hdw_pt, _, _, _⟩
  have hdv : bivDerivY vFactor = bivAdd wFactor (bivScale 4 uFactor) := funext₂ hdv_pt
  have hdw : bivMulT (bivDerivY wFactor) = bivAdd (bivMulY wFactor) vFactor := funext₂ hdw_pt
  set c := d - a - b
  unfold boMonomial
  rw [bivDerivY_mul, bivDerivY_mul, bivMul_add_left, bivMulT_add, bivMulT_add]
  refine congrArg₂ bivAdd (congrArg₂ bivAdd ?_ ?_) ?_
  · rw [bivDerivY_pow, hdu, bivMul_scale_left, bivMul_scale_left, bivMulT_scale]
    by_cases hc : 0 < c
    · rw [if_pos hc]; congr 2
      rw [bivMul_assoc (bivPow uFactor (c - 1)), bivPow_succ_l,
        show d - (a + 1) - b = c - 1 by omega]
    · rw [if_neg hc, show d - a - b = 0 by omega]; ext x y; simp only [bivScale, CharP.cast_eq_zero,
      zero_tsub, zero_mul, bivZero]
  · rw [bivDerivY_pow, hdv, bivMul_scale_right, bivMul_scale_left, bivMulT_scale]
    by_cases ha : 0 < a
    · rw [if_pos ha, bivMul_add_right, bivMul_add_right, bivMul_add_left,
        bivMulT_add, bivMul_scale_right, bivMul_scale_right, bivMul_scale_left, bivMulT_scale]
      have e1 : bivMul (bivMul (bivPow uFactor c)
          (bivMul (bivPow vFactor (a - 1)) wFactor)) (bivPow wFactor b) =
          bivMul (bivMul (bivPow uFactor (d - (a - 1) - (b + 1)))
            (bivPow vFactor (a - 1))) (bivPow wFactor (b + 1)) := by
        rw [show d - (a - 1) - (b + 1) = c by omega,
          bivMul_assoc (bivPow uFactor c), bivMul_assoc (bivPow vFactor (a - 1)),
          bivPow_succ_l, ← bivMul_assoc (bivPow uFactor c)]
      have e2 : bivMul (bivMul (bivPow uFactor c)
          (bivMul (bivPow vFactor (a - 1)) uFactor)) (bivPow wFactor b) =
          bivMul (bivMul (bivPow uFactor (d - (a - 1) - b))
            (bivPow vFactor (a - 1))) (bivPow wFactor b) := by
        rw [show d - (a - 1) - b = c + 1 by omega, ← bivMul_assoc (bivPow uFactor c),
          bivMul_assoc (bivPow uFactor c), bivMul_comm (bivPow vFactor (a - 1)) uFactor,
          ← bivMul_assoc (bivPow uFactor c) uFactor, bivPow_succ_r]
      rw [e1, e2]; ext x y; simp only [bivScale, bivAdd, bivMulT]; ring1
    · rw [if_neg ha, show a = 0 by omega]; ext x y; simp only [bivScale, CharP.cast_eq_zero,
      tsub_zero, zero_tsub, zero_mul, bivZero]
  · rw [bivDerivY_pow, bivMul_scale_right, bivMulT_scale]
    by_cases hb : 0 < b
    · rw [if_pos hb, ← bivMul_mulT_right, ← bivMul_mulT_right, hdw, bivMul_add_right,
        bivMul_add_right, bivMul_mulY_right, bivMul_mulY_right]
      have e1 : bivMul (bivMul (bivPow uFactor c) (bivPow vFactor a))
          (bivMul (bivPow wFactor (b - 1)) wFactor) =
          bivMul (bivMul (bivPow uFactor c) (bivPow vFactor a)) (bivPow wFactor b) := by
        rw [← bivPow_split wFactor hb]
      have e2 : bivMul (bivMul (bivPow uFactor c) (bivPow vFactor a))
          (bivMul (bivPow wFactor (b - 1)) vFactor) =
          bivMul (bivMul (bivPow uFactor (d - (a + 1) - (b - 1))) (bivPow vFactor (a + 1)))
            (bivPow wFactor (b - 1)) := by
        rw [show d - (a + 1) - (b - 1) = c by omega, bivMul_comm (bivPow wFactor (b - 1)) vFactor,
          ← bivMul_assoc, bivMul_assoc (bivPow uFactor c) (bivPow vFactor a) vFactor,
          bivPow_succ_r]
      rw [e1, e2]; ext x y; simp only [bivScale, bivAdd]; ring1
    · rw [if_neg hb, show b = 0 by omega]; ext x y; simp only [bivScale, CharP.cast_eq_zero,
      tsub_zero, zero_tsub, zero_mul, bivZero]
private lemma gaussExpect_ibp_monomial (d a b : ℕ) (hab : a + b ≤ d) (n : ℕ) :
    (1 - (b : ℚ)) * gaussExpect (bivMulY (boMonomial d a b)) n =
      (if 0 < d - a - b then ((d - a - b : ℕ) : ℚ) *
        gaussExpect (bivMulT (boMonomial d (a + 1) b)) n else 0) +
      (if 0 < a then (a : ℚ) * gaussExpect (bivMulT (boMonomial d (a - 1) (b + 1))) n +
        4 * (a : ℚ) * gaussExpect (bivMulT (boMonomial d (a - 1) b)) n else 0) +
      (if 0 < b then (b : ℚ) * gaussExpect (boMonomial d (a + 1) (b - 1)) n else 0) := by
  have hlhs : gaussExpect (bivMulY (boMonomial d a b)) n =
      gaussExpect (bivMulT (bivDerivY (boMonomial d a b))) n := by
    cases n with
    | zero => rw [(gaussExpect_ibp_and_ito _).1, gaussExpect_mulT_zero]
    | succ n' => rw [(gaussExpect_ibp_and_ito _).2.1, gaussExpect_mulT_succ]
  have h := congrArg (fun f => gaussExpect f n) (boMonomial_derivY_mulT d a b hab)
  rw [← hlhs, gaussExpect_add, gaussExpect_add] at h
  have h1 : gaussExpect (if 0 < d - a - b then
      bivScale ((d - a - b : ℕ) : ℚ) (bivMulT (boMonomial d (a + 1) b)) else bivZero) n =
      if 0 < d - a - b then ((d - a - b : ℕ) : ℚ) *
        gaussExpect (bivMulT (boMonomial d (a + 1) b)) n else 0 := by
    split_ifs <;> simp only [gaussExpect_scale, gaussExpect_zero]
  have h2 : gaussExpect (if 0 < a then bivAdd
      (bivScale (a : ℚ) (bivMulT (boMonomial d (a - 1) (b + 1))))
      (bivScale (4 * (a : ℚ)) (bivMulT (boMonomial d (a - 1) b))) else bivZero) n =
      if 0 < a then (a : ℚ) * gaussExpect (bivMulT (boMonomial d (a - 1) (b + 1))) n +
        4 * (a : ℚ) * gaussExpect (bivMulT (boMonomial d (a - 1) b)) n else 0 := by
    split_ifs <;> simp only [gaussExpect_add, gaussExpect_scale, gaussExpect_zero]
  rw [h1, h2] at h
  by_cases hb : 0 < b
  · simp only [if_pos hb, gaussExpect_add, gaussExpect_scale] at h ⊢; linarith
  · rw [if_neg hb, gaussExpect_zero, add_zero] at h
    rw [if_neg hb, add_zero,
      show (1 - (b : ℚ)) = 1 from by rw [show b = 0 by omega]; simp only [CharP.cast_eq_zero,
      sub_zero],
      one_mul, h]
private lemma gaussExpect_mulY2_monomial (d a b : ℕ) (hab : a + b ≤ d) (hb1 : 1 ≤ b) (n : ℕ) :
    (1 - (b : ℚ)) * gaussExpect (bivMulY (bivMulY (boMonomial d a b))) (n + 1) =
      gaussExpect (boMonomial d a b) n +
      (if 0 < d - a - b then ((d - a - b : ℕ) : ℚ) *
        gaussExpect (bivMulT (bivMulY (boMonomial d (a + 1) b))) (n + 1) else 0) +
      (if 0 < a then (a : ℚ) *
        gaussExpect (bivMulT (bivMulY (boMonomial d (a - 1) (b + 1)))) (n + 1) +
        4 * (a : ℚ) * gaussExpect (bivMulT (bivMulY (boMonomial d (a - 1) b))) (n + 1) else 0) +
      (b : ℚ) * gaussExpect (bivMulY (boMonomial d (a + 1) (b - 1))) (n + 1) := by
  have hsq := gaussExpect_mulY_sq (boMonomial d a b) n
  have hd := congrArg (fun f => gaussExpect (bivMulY f) (n + 1)) (boMonomial_derivY_mulT d a b hab)
  have h0 : gaussExpect (bivMulY bivZero) (n + 1) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    cases h : 2 * k <;> simp only [bivMulY, mul_zero, bivZero]
  rw [bivMulY_add, bivMulY_add, gaussExpect_add, gaussExpect_add, if_pos (by omega : 0 < b),
    bivMulY_add, gaussExpect_add, bivMulY_scale, bivMulY_scale, gaussExpect_scale,
    gaussExpect_scale] at hd
  have h1 : gaussExpect (bivMulY (if 0 < d - a - b then
      bivScale ((d - a - b : ℕ) : ℚ) (bivMulT (boMonomial d (a + 1) b)) else bivZero)) (n + 1) =
      if 0 < d - a - b then ((d - a - b : ℕ) : ℚ) *
        gaussExpect (bivMulT (bivMulY (boMonomial d (a + 1) b))) (n + 1) else 0 := by
    split_ifs <;> simp only [bivMulY_scale, ← bivMulT_mulY, gaussExpect_scale, h0]
  have h2 : gaussExpect (bivMulY (if 0 < a then bivAdd
      (bivScale (a : ℚ) (bivMulT (boMonomial d (a - 1) (b + 1))))
      (bivScale (4 * (a : ℚ)) (bivMulT (boMonomial d (a - 1) b))) else bivZero)) (n + 1) =
      if 0 < a then (a : ℚ) *
        gaussExpect (bivMulT (bivMulY (boMonomial d (a - 1) (b + 1)))) (n + 1) +
        4 * (a : ℚ) * gaussExpect (bivMulT (bivMulY (boMonomial d (a - 1) b))) (n + 1) else 0 := by
    split_ifs <;> simp only [bivMulY_add, bivMulY_scale, ← bivMulT_mulY, gaussExpect_add,
      gaussExpect_scale, h0]
  rw [h1, h2] at hd; linarith
private noncomputable def boEvalVec (d n : ℕ) (v : Fin (boRank d) → ℚ) : ℚ :=
  ∑ j : Fin (boRank d), v j * boZCoeff d j n
private noncomputable def boEvalPencil (d n : ℕ) (u : BoPencil d) : ℚ :=
  boEvalVec d n u.1 + match n with | 0 => 0 | n' + 1 => boEvalVec d n' u.2
private lemma boEvalPencil_zero (d n : ℕ) : boEvalPencil d n (boPZero d) = 0 := by
  cases n <;> simp only [boEvalPencil, boEvalVec, boPZero, zero_mul, Finset.sum_const_zero,
    add_zero]
private lemma boEvalPencil_add (d n : ℕ) (u v : BoPencil d) :
    boEvalPencil d n (boPAdd d u v) = boEvalPencil d n u + boEvalPencil d n v := by
  cases n <;> (simp only [boEvalPencil, boEvalVec, boPAdd, add_mul, Finset.sum_add_distrib]; ring1)
private lemma boEvalPencil_scale (d n : ℕ) (s : ℚ) (u : BoPencil d) :
    boEvalPencil d n (boPScale d s u) = s * boEvalPencil d n u := by
  cases n <;> simp only [boEvalPencil, boEvalVec, boPScale, mul_assoc, ← Finset.mul_sum, add_zero,
    mul_add]
private lemma boEvalVec_bv_zero (d n : ℕ) :
    boEvalVec d n (boBasisVec d 0 0) = gaussExpect (boMonomial d 0 0) n := by
  let i0 : Fin (boRank d) := ⟨0, by simp only [boRank, boStates, List.length_cons,
    List.length_flatMap, List.length_map, List.length_range, List.sum_map_add, List.map_const',
    List.sum_replicate, smul_eq_mul, mul_one, lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le]⟩
  simp only [boEvalVec, boBasisVec_eval]
  rw [Finset.sum_eq_single_of_mem i0 (Finset.mem_univ _)]
  · simp only [boStateAt_zero, ↓reduceIte, boZCoeff, and_self, one_mul, i0]
  · intro j _ hj; rw [if_neg (fun h => hj (boStateAt_inj d (h.trans (boStateAt_zero d).symm))),
      zero_mul]
private lemma boEvalVec_bv_pos {d a b : ℕ} (ha : a % 2 = 0) (hb : 1 ≤ b) (hab : a + b ≤ d)
    (n : ℕ) : boEvalVec d n (boBasisVec d a b) = gaussExpect (bivMulT (boMonomial d a b)) n := by
  rcases List.mem_iff_getElem.1 ((mem_boStates_iff d a b).2 (Or.inr ⟨ha, hb, hab⟩)) with
    ⟨k, hk, he⟩
  let ik : Fin (boRank d) := ⟨k, hk⟩
  have hst : boStateAt d ik = (a, b) := by rw [boStateAt, headD_drop_eq_getElem _ k hk, he]
  simp only [boEvalVec, boBasisVec_eval]
  rw [Finset.sum_eq_single_of_mem ik (Finset.mem_univ _)]
  · rw [if_pos hst, one_mul]; unfold boZCoeff; rw [hst, if_neg (by omega)]
    cases n with
    | zero => exact (gaussExpect_mulT_zero _).symm
    | succ n' => exact (gaussExpect_mulT_succ _ n').symm
  · intro j _ hj; rw [if_neg (fun h => hj (boStateAt_inj d (h.trans hst.symm))), zero_mul]
private lemma boEvalPencil_s0_pos {d a b : ℕ} (s : ℚ) (ha : a % 2 = 0) (hb : 1 ≤ b)
    (hab : a + b ≤ d) (n : ℕ) :
    boEvalPencil d n (boPSingle0 d a b s) = s * gaussExpect (bivMulT (boMonomial d a b)) n := by
  have h := boEvalVec_bv_pos ha hb hab n
  have hs : ∀ k, boEvalVec d k (boPSingle0 d a b s).1 =
      s * boEvalVec d k (boBasisVec d a b) := fun k => by
    simp only [boPSingle0, boEvalVec, mul_assoc, ← Finset.mul_sum]
  cases n with
  | zero => rw [boEvalPencil, add_zero, hs, h]
  | succ n' => rw [boEvalPencil, hs, h]; simp only [boEvalVec, boPSingle0, zero_mul,
    Finset.sum_const_zero, add_zero]
private lemma boEvalPencil_s1_pos {d a b : ℕ} (s : ℚ) (ha : a % 2 = 0) (hb : 1 ≤ b)
    (hab : a + b ≤ d) (n : ℕ) :
    boEvalPencil d (n + 1) (boPSingle1 d a b s) =
      s * gaussExpect (bivMulT (boMonomial d a b)) n := by
  have h := boEvalVec_bv_pos ha hb hab n
  simp only [boEvalPencil, boPSingle1, boEvalVec, zero_mul, Finset.sum_const_zero, zero_add,
    mul_assoc, ← Finset.mul_sum]
  exact congrArg (s * ·) h
private lemma boElimB0_sound {d a : ℕ} (ha : a % 2 = 0) (had : a ≤ d) (n : ℕ) :
    gaussExpect (boMonomial d a 0) n = boEvalVec d n (boElimB0 d a) := by
  by_cases ha0 : a = 0
  · subst ha0; simp only [boElimB0, ↓reduceIte, boEvalVec_bv_zero]
  · have hkey := gaussExpect_ibp_monomial d (a - 1) 1 (by omega) n
    simp only [Nat.cast_one, sub_self, zero_mul, show d - (a - 1) - 1 = d - a by omega,
      show a - 1 + 1 = a by omega, show 0 < a - 1 by omega, Nat.one_pos,
      Nat.sub_self, ↓reduceIte, one_mul, show a - 1 - 1 = a - 2 by omega] at hkey
    have ht1 : (if 0 < d - a then ((d - a : ℕ) : ℚ) *
        gaussExpect (bivMulT (boMonomial d a 1)) n else 0) =
        ((d - a : ℕ) : ℚ) * boEvalVec d n (boBasisVec d a 1) := by
      by_cases hc : 0 < d - a
      · rw [if_pos hc, boEvalVec_bv_pos ha (by omega) (by omega)]
      · rw [if_neg hc, show d - a = 0 by omega]; simp only [CharP.cast_eq_zero, zero_mul]
    rw [ht1, ← boEvalVec_bv_pos (d := d) (a := a - 2) (b := 2) (by omega) (by omega) (by omega),
      ← boEvalVec_bv_pos (d := d) (a := a - 2) (b := 1) (by omega) (by omega) (by omega)] at hkey
    have hrhs : boEvalVec d n (boElimB0 d a) =
        -(((d - a : ℕ) : ℚ) * boEvalVec d n (boBasisVec d a 1)) -
        ((a - 1 : ℕ) : ℚ) * boEvalVec d n (boBasisVec d (a - 2) 2) -
        4 * ((a - 1 : ℕ) : ℚ) * boEvalVec d n (boBasisVec d (a - 2) 1) := by
      simp only [boElimB0, if_neg ha0, boEvalVec, sub_mul, Finset.sum_sub_distrib, neg_mul,
        Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
    rw [hrhs]; linarith
private lemma boElimTM_sound {d a b : ℕ} (ha : a % 2 = 0) (hab : a + b ≤ d) (n : ℕ) :
    gaussExpect (bivMulT (boMonomial d a b)) n = boEvalPencil d n (boElimTM d a b) := by
  unfold boElimTM; by_cases hb : b = 0
  · subst hb; rw [if_pos rfl]
    cases n with
    | zero => simp only [gaussExpect_mulT_zero, boEvalPencil, boEvalVec, zero_mul,
      Finset.sum_const_zero, add_zero]
    | succ n' =>
      simp only [gaussExpect_mulT_succ, boEvalPencil, boEvalVec, zero_mul, Finset.sum_const_zero,
        zero_add]
      exact boElimB0_sound ha (by omega) n'
  · rw [if_neg hb, boEvalPencil_s0_pos 1 ha (by omega) hab, one_mul]
private lemma boElimYNoPole_sound {d a b : ℕ} (ha : a % 2 = 1) (hb : 2 ≤ b) (hab : a + b ≤ d)
    (n : ℕ) : gaussExpect (bivMulY (boMonomial d a b)) n -
      ((b : ℚ) / (1 - (b : ℚ))) * gaussExpect (boMonomial d (a + 1) (b - 1)) n =
      boEvalVec d n (boElimYNoPole d a b) := by
  have hne : (1 : ℚ) - (b : ℚ) ≠ 0 := by
    have : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
    linarith
  have hkey := gaussExpect_ibp_monomial d a b hab n
  rw [if_pos (by omega : 0 < a), if_pos (by omega : 0 < b)] at hkey
  have ht1 : (if 0 < d - a - b then ((d - a - b : ℕ) : ℚ) *
      gaussExpect (bivMulT (boMonomial d (a + 1) b)) n else 0) =
      ((d - a - b : ℕ) : ℚ) * boEvalVec d n (boBasisVec d (a + 1) b) := by
    by_cases hc : 0 < d - a - b
    · rw [if_pos hc, boEvalVec_bv_pos (by omega) (by omega) (by omega)]
    · rw [if_neg hc, show d - a - b = 0 by omega]; simp only [CharP.cast_eq_zero, zero_mul]
  rw [ht1, ← boEvalVec_bv_pos (d := d) (a := a - 1) (b := b + 1) (by omega) (by omega) (by omega),
    ← boEvalVec_bv_pos (d := d) (a := a - 1) (b := b) (by omega) (by omega) (by omega)] at hkey
  have hrhs : boEvalVec d n (boElimYNoPole d a b) = (1 - (b : ℚ))⁻¹ *
      (((d - a - b : ℕ) : ℚ) * boEvalVec d n (boBasisVec d (a + 1) b) +
        (a : ℚ) * boEvalVec d n (boBasisVec d (a - 1) (b + 1)) +
        4 * (a : ℚ) * boEvalVec d n (boBasisVec d (a - 1) b)) := by
    simp only [boElimYNoPole, boEvalVec, add_mul, mul_assoc, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  have hbm1 : (1 : ℚ) - (b : ℚ) ≠ 0 := by
    have : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb
    linarith
  apply mul_left_cancel₀ hbm1
  rw [hrhs, ← mul_assoc, mul_inv_cancel₀ hbm1, one_mul, mul_sub, ← mul_assoc,
    mul_div_cancel₀ _ hbm1]
  linarith
private lemma boElimTYGe2_sound {d a b : ℕ} (ha : a % 2 = 1) (hb : 2 ≤ b) (hab : a + b ≤ d)
    (n : ℕ) : gaussExpect (bivMulT (bivMulY (boMonomial d a b))) n =
      boEvalPencil d n (boElimTYGe2 d a b) := by
  rw [boElimTYGe2, boEvalPencil_add, boEvalPencil_scale, ← boElimTM_sound (by omega) (by omega) n]
  cases n with
  | zero => simp only [gaussExpect_mulT_zero, mul_zero, boEvalPencil, boEvalVec, zero_mul,
    Finset.sum_const_zero, add_zero]
  | succ n' =>
    simp only [gaussExpect_mulT_succ, boEvalPencil, boEvalVec, zero_mul, Finset.sum_const_zero,
      zero_add]
    have h := boElimYNoPole_sound (d := d) ha hb hab n'
    change _ = _ + boEvalVec d n' (boElimYNoPole d a b); linarith
private lemma boElimTY1_sound (d r : ℕ) (hr : 2 * r + 1 < d) (n : ℕ) :
    gaussExpect (bivMulT (bivMulY (boMonomial d (2 * r + 1) 1))) n =
      boEvalPencil d n (boElimTY1 d r) := by
  induction r with
  | zero =>
    have hne : ((d - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [boElimTY1, boEvalPencil_scale, boEvalPencil_add, boEvalPencil_add,
      boEvalPencil_scale, boEvalPencil_scale,
      boEvalPencil_s0_pos 2 (by omega) (by omega) (by omega),
      ← boElimTM_sound (by omega) (by omega) n, ← boElimTM_sound (by omega) (by omega) n]
    cases n with
    | zero => simp only [mul_zero, zero_add, gaussExpect_mulT_zero, add_zero]
    | succ n' =>
      have h1 := gaussExpect_mulY2_monomial d 0 1 (by omega) (by omega) n'
      have h2 := gaussExpect_ibp_monomial d 1 0 (by omega) (n' + 1)
      rw [if_pos (by omega), if_neg (by omega)] at h1
      rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)] at h2
      simp only [Nat.cast_one, sub_self, zero_mul, Nat.sub_zero, Nat.zero_add, one_mul,
        add_zero, Nat.cast_zero, sub_zero, gaussExpect_mulT_succ] at h1 h2 ⊢
      apply mul_left_cancel₀ hne
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hne, neg_one_mul]; linarith
  | succ r' ih =>
    set c := 2 * (r' + 1)
    have hne : ((d - c - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [boElimTY1]
    simp only [boEvalPencil_scale, boEvalPencil_add]
    rw [boEvalPencil_s0_pos _ (by omega) (by omega) (by omega),
      ← boElimTM_sound (by omega) (by omega) n, ← boElimTM_sound (by omega) (by omega) n,
      ← boElimTYGe2_sound (by omega) (by omega) (by omega) n, ← ih (by omega)]
    cases n with
    | zero => simp only [gaussExpect_mulT_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one, mul_zero, add_zero]
    | succ n' =>
      have h1 := gaussExpect_mulY2_monomial d c 1 (by omega) (by omega) n'
      have h2 := gaussExpect_ibp_monomial d (c + 1) 0 (by omega) (n' + 1)
      rw [if_pos (by omega), if_pos (by omega)] at h1
      rw [if_pos (by omega), if_pos (by omega), if_neg (by omega)] at h2
      rw [show d - (c + 1) - 0 = d - c - 1 by omega, show c + 1 - 1 = c from rfl,
        show c + 1 + 1 = c + 2 from rfl] at h2
      rw [show c - 1 = 2 * r' + 1 by omega] at h1
      simp only [Nat.cast_one, sub_self, zero_mul, Nat.zero_add, Nat.sub_self, one_mul,
        add_zero, Nat.cast_zero, sub_zero, gaussExpect_mulT_succ] at h1 h2 ⊢
      change _ = -(((d - c - 1 : ℕ) : ℚ)⁻¹) * ((((c + 2 : ℕ) : ℚ) * _ + _ + _) + _)
      change _ = -(((d - c - 1 : ℕ) : ℚ)⁻¹) * ((((c + 2 : ℕ) : ℚ) *
        gaussExpect (boMonomial d c 1) n' +
        ((d - c - 1 : ℕ) : ℚ) * gaussExpect (boMonomial d (c + 2) 0) n' +
        4 * ((c + 1 : ℕ) : ℚ) * gaussExpect (boMonomial d c 0) n') +
        ((c : ℚ) * gaussExpect (bivMulY (boMonomial d (2 * r' + 1) 2)) n' +
        4 * (c : ℚ) * gaussExpect (bivMulY (boMonomial d (2 * r' + 1) 1)) n'))
      apply mul_left_cancel₀ hne
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hne, neg_one_mul]
      push_cast at h2 ⊢; linarith

private lemma boElimTY_sound {d a b : ℕ} (ha : a % 2 = 1) (hb : 1 ≤ b) (hab : a + b ≤ d)
    (h1d : b = 1 → a < d) (n : ℕ) :
    gaussExpect (bivMulT (bivMulY (boMonomial d a b))) n = boEvalPencil d n (boElimTY d a b) := by
  unfold boElimTY; split_ifs with h1
  · subst h1
    have h := boElimTY1_sound d (a / 2) (by have := h1d rfl; omega) n
    rwa [show 2 * (a / 2) + 1 = a by omega] at h
  · exact boElimTYGe2_sound ha (by omega) hab n
private lemma bivHeat_monomial_mulT2 (d a b : ℕ) (hab : a + b ≤ d) :
    bivMulT (bivMulT (bivHeat (boMonomial d a b))) =
      bivAdd (bivAdd (bivAdd
        (if 2 ≤ b then bivScale ((b : ℚ) * ((b - 1 : ℕ) : ℚ) / 2)
          (bivAdd (bivAdd (bivMulY (bivMulY (boMonomial d a b)))
            (bivScale 2 (bivMulY (boMonomial d (a + 1) (b - 1)))))
            (boMonomial d (a + 2) (b - 2))) else bivZero)
        (if 0 < d - a - b ∧ 0 < b then bivScale (((d - a - b) * b : ℕ) : ℚ)
          (bivAdd (bivMulT (bivMulY (boMonomial d (a + 1) b)))
            (bivMulT (boMonomial d (a + 2) (b - 1)))) else bivZero))
        (if 0 < a ∧ 0 < b then bivAdd
          (bivScale ((a * b : ℕ) : ℚ) (bivAdd (bivMulT (bivMulY (boMonomial d (a - 1) (b + 1))))
            (bivMulT (boMonomial d a b))))
          (bivScale (4 * ((a * b : ℕ) : ℚ)) (bivAdd (bivMulT (bivMulY (boMonomial d (a - 1) b)))
            (bivMulT (boMonomial d a (b - 1))))) else bivZero))
        (bivMulT (bivMulT (bivAdd (bivAdd
          (if 2 ≤ d - a - b then
            bivScale (((d - a - b : ℕ) : ℚ) * ((d - a - b - 1 : ℕ) : ℚ) / 2)
              (boMonomial d (a + 2) b) else bivZero)
          (if 2 ≤ a then
            let ca2 : ℚ := (a : ℚ) * ((a - 1 : ℕ) : ℚ) / 2
            bivAdd (bivAdd (bivScale ca2 (boMonomial d (a - 2) (b + 2)))
              (bivScale (8 * ca2) (boMonomial d (a - 2) (b + 1))))
              (bivScale (16 * ca2) (boMonomial d (a - 2) b)) else bivZero))
          (if 0 < d - a - b ∧ 0 < a then bivAdd
            (bivScale (((d - a - b) * a : ℕ) : ℚ) (boMonomial d a (b + 1)))
            (bivScale (4 * (((d - a - b) * a : ℕ) : ℚ)) (boMonomial d a b))
            else bivZero)))) := by
  rcases factor_differential_closure with ⟨hdu, hdv_pt, hdw_pt, hhu, hhv, hhw⟩
  have hdv : bivDerivY vFactor = bivAdd wFactor (bivScale 4 uFactor) := funext₂ hdv_pt
  have hdw : bivMulT (bivDerivY wFactor) = bivAdd (bivMulY wFactor) vFactor := funext₂ hdw_pt
  set c := d - a - b
  let U := bivPow uFactor c; let V := bivPow vFactor a; let W := bivPow wFactor b
  have hU0 : bivHeat uFactor = bivZero := funext₂ hhu
  have hV0 : bivHeat vFactor = bivZero := funext₂ hhv
  have hW0 : bivHeat wFactor = bivZero := funext₂ hhw
  have hm : ∀ (c' a' b' : ℕ), c' = d - a' - b' →
      bivMul (bivMul (bivPow uFactor c') (bivPow vFactor a')) (bivPow wFactor b') =
      boMonomial d a' b' := fun _ _ _ h => by rw [h]; rfl
  have h6 : bivHeat (boMonomial d a b) = bivAdd (bivAdd (bivAdd
      (bivMul (bivMul U V) (bivHeat W))
      (bivMul (bivMul (bivDerivY U) V) (bivDerivY W)))
      (bivMul (bivMul U (bivDerivY V)) (bivDerivY W)))
      (bivAdd (bivAdd (bivMul (bivMul (bivHeat U) V) W) (bivMul (bivMul U (bivHeat V)) W))
        (bivMul (bivMul (bivDerivY U) (bivDerivY V)) W)) := by
    change bivHeat (bivMul (bivMul U V) W) = _
    rw [bivHeat_prod, bivHeat_prod, bivDerivY_mul, bivMul_add_left, bivMul_add_left,
      bivMul_add_left]
    ext x y; simp only [bivAdd]; ring1
  rw [h6, bivMulT_add, bivMulT_add, bivMulT_add, bivMulT_add, bivMulT_add, bivMulT_add]
  refine congrArg₂ bivAdd (congrArg₂ bivAdd (congrArg₂ bivAdd ?_ ?_) ?_)
    (congrArg (fun f => bivMulT (bivMulT f)) (congrArg₂ bivAdd (congrArg₂ bivAdd ?_ ?_) ?_))
  · rw [bivHeat_pow_zero hW0, bivMul_scale_right, bivMulT_scale, bivMulT_scale]
    by_cases hb2 : 2 ≤ b
    · rw [if_pos hb2]; congr 1
      have hww : bivMulT (bivMulT (bivMul (bivDerivY wFactor) (bivDerivY wFactor))) =
          bivMul (bivAdd (bivMulY wFactor) vFactor) (bivAdd (bivMulY wFactor) vFactor) := by
        rw [← bivMul_mulT_left, hdw, ← bivMul_mulT_right, hdw]
      have hww2 : bivMul (bivAdd (bivMulY wFactor) vFactor) (bivAdd (bivMulY wFactor) vFactor) =
          bivAdd (bivAdd (bivMulY (bivMulY (bivMul wFactor wFactor)))
            (bivScale 2 (bivMulY (bivMul wFactor vFactor)))) (bivMul vFactor vFactor) := by
        rw [bivMul_add_left, bivMul_add_right, bivMul_add_right, bivMul_mulY_left,
          bivMul_mulY_left, bivMul_mulY_right, bivMul_mulY_right, bivMul_comm vFactor wFactor]
        ext x y; simp only [bivAdd, bivScale]; ring1
      rw [← bivMul_mulT_right, ← bivMul_mulT_right, ← bivMul_mulT_right, ← bivMul_mulT_right,
        hww, hww2]
      simp only [bivMul_add_right, bivMul_scale_right, bivMul_mulY_right]
      have e1 : bivMul (bivMul U V) (bivMul (bivPow wFactor (b - 2)) (bivMul wFactor wFactor)) =
          boMonomial d a b := by
        rw [← bivMul_assoc (bivPow wFactor (b - 2)), bivPow_succ_r,
          show b - 2 + 1 = b - 1 by omega, bivPow_succ_r, show b - 1 + 1 = b by omega]; rfl
      have e2 : bivMul (bivMul U V) (bivMul (bivPow wFactor (b - 2)) (bivMul wFactor vFactor)) =
          boMonomial d (a + 1) (b - 1) := by
        rw [← bivMul_assoc (bivPow wFactor (b - 2)), bivPow_succ_r,
          show b - 2 + 1 = b - 1 by omega, bivMul_comm (bivPow wFactor (b - 1)) vFactor,
          ← bivMul_assoc (bivMul U V), bivMul_assoc U V vFactor, bivPow_succ_r]
        exact hm c (a + 1) (b - 1) (by omega)
      have e4 : bivMul (bivMul U V) (bivMul (bivPow wFactor (b - 2)) (bivMul vFactor vFactor)) =
          boMonomial d (a + 2) (b - 2) := by
        rw [bivMul_comm (bivPow wFactor (b - 2)), ← bivMul_assoc (bivMul U V),
          bivMul_assoc U V, ← bivMul_assoc V vFactor vFactor, bivPow_succ_r, bivPow_succ_r]
        exact hm c (a + 2) (b - 2) (by omega)
      rw [e1, e2, e4]
    · rw [if_neg hb2, show ((b : ℚ) * ((b - 1 : ℕ) : ℚ) / 2) = 0 by
        rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl <;> simp only [CharP.cast_eq_zero,
          zero_tsub, mul_zero, zero_div, Nat.cast_one, tsub_self]]
      ext x y; simp only [bivScale, zero_mul, bivZero]
  · rw [bivDerivY_pow, bivDerivY_pow, hdu, bivMul_scale_left, bivMul_scale_left,
      bivMul_scale_right, bivMulT_scale, bivMulT_scale]
    by_cases hcb : 0 < c ∧ 0 < b
    · rw [if_pos hcb]
      have hUV : bivMul (bivMul (bivPow uFactor (c - 1)) vFactor) V =
          bivMul (bivPow uFactor (c - 1)) (bivPow vFactor (a + 1)) := by
        rw [bivMul_assoc, bivPow_succ_l]
      rw [bivMulT_scale, bivMulT_scale, show ∀ s1 s2 f, bivScale s1 (bivScale s2 f) =
        bivScale (s1 * s2) f from fun _ _ _ => by ext x y; simp only [bivScale, mul_assoc],
        ← Nat.cast_mul]; congr 1
      rw [hUV, ← bivMul_mulT_right (bivMul _ _), ← bivMul_mulT_right (bivPow wFactor (b - 1)),
        hdw, bivMul_add_right, bivMul_add_right, bivMul_mulY_right, bivMul_mulY_right,
        bivMulT_add]
      have e1 : bivMul (bivMul (bivPow uFactor (c - 1)) (bivPow vFactor (a + 1)))
          (bivMul (bivPow wFactor (b - 1)) wFactor) = boMonomial d (a + 1) b := by
        rw [← bivPow_split wFactor hcb.2]; exact hm (c - 1) (a + 1) b (by omega)
      have e2 : bivMul (bivMul (bivPow uFactor (c - 1)) (bivPow vFactor (a + 1)))
          (bivMul (bivPow wFactor (b - 1)) vFactor) = boMonomial d (a + 2) (b - 1) := by
        rw [bivMul_comm (bivPow wFactor (b - 1)) vFactor, ← bivMul_assoc,
          bivMul_assoc (bivPow uFactor (c - 1)), bivPow_succ_r]
        exact hm (c - 1) (a + 2) (b - 1) (by omega)
      rw [e1, e2, bivMulT_mulY]
    · rw [if_neg hcb]
      by_cases hc0 : c = 0
      · have h0 : (c : ℚ) = 0 := by simp only [hc0, CharP.cast_eq_zero]
        rw [h0]; ext x y
        simp only [bivScale, zero_mul, bivZero]
      · have h0 : (b : ℚ) = 0 := by simp only [show b = 0 by omega, CharP.cast_eq_zero]
        have htz : ∀ g, bivScale 0 g = bivZero := fun _ => by ext; simp only [bivScale, zero_mul,
          bivZero]
        have hmz : bivMulT bivZero = bivZero := by ext _ y; cases y <;> rfl
        rw [h0, htz, hmz, hmz]; ext; simp only [bivScale, bivZero, mul_zero]
  · rw [bivDerivY_pow, bivDerivY_pow, hdv, bivMul_scale_right, bivMul_scale_right,
      bivMul_scale_left, bivMulT_scale, bivMulT_scale, bivMulT_scale, bivMulT_scale]
    by_cases hab0 : 0 < a ∧ 0 < b
    · rw [if_pos hab0]
      rw [← bivMul_mulT_right (bivMul U _), ← bivMul_mulT_right (bivPow wFactor (b - 1)), hdw,
        bivMul_add_right (bivPow vFactor (a - 1)), bivMul_add_right U, bivMul_add_left,
        bivMul_add_right (bivPow wFactor (b - 1)), bivMul_add_right, bivMul_add_right,
        bivMul_scale_right (4 : ℚ), bivMul_scale_right (4 : ℚ), bivMul_scale_left (4 : ℚ),
        bivMul_scale_left (4 : ℚ), bivMul_mulY_right, bivMul_mulY_right, bivMul_mulY_right]
      have e1 : bivMul (bivMul U (bivMul (bivPow vFactor (a - 1)) wFactor))
          (bivMul (bivPow wFactor (b - 1)) wFactor) = boMonomial d (a - 1) (b + 1) := by
        rw [← bivPow_split wFactor hab0.2, bivMul_assoc U, bivMul_assoc, bivPow_succ_l,
          ← bivMul_assoc U]
        exact hm c (a - 1) (b + 1) (by omega)
      have e2 : bivMul (bivMul U (bivMul (bivPow vFactor (a - 1)) wFactor))
          (bivMul (bivPow wFactor (b - 1)) vFactor) = boMonomial d a b := by
        rw [bivMul_comm (bivPow wFactor (b - 1)) vFactor, bivMul_assoc U, bivMul_assoc,
          ← bivMul_assoc wFactor vFactor, bivMul_comm wFactor vFactor, bivMul_assoc vFactor,
          bivMul_comm wFactor, ← bivPow_split wFactor hab0.2,
          ← bivMul_assoc (bivPow vFactor (a - 1)) vFactor,
          ← bivPow_split vFactor hab0.1, ← bivMul_assoc U]
        exact hm c a b rfl
      have e3 : bivMul (bivMul U (bivMul (bivPow vFactor (a - 1)) uFactor))
          (bivMul (bivPow wFactor (b - 1)) wFactor) = boMonomial d (a - 1) b := by
        rw [← bivPow_split wFactor hab0.2, bivMul_comm (bivPow vFactor (a - 1)) uFactor,
          ← bivMul_assoc U uFactor, bivPow_succ_r]
        exact hm (c + 1) (a - 1) b (by omega)
      have e4 : bivMul (bivMul U (bivMul (bivPow vFactor (a - 1)) uFactor))
          (bivMul (bivPow wFactor (b - 1)) vFactor) = boMonomial d a (b - 1) := by
        rw [bivMul_comm (bivPow vFactor (a - 1)) uFactor, ← bivMul_assoc U uFactor,
          bivPow_succ_r, bivMul_comm (bivPow wFactor (b - 1)) vFactor, ← bivMul_assoc,
          bivMul_assoc (bivPow uFactor (c + 1)), ← bivPow_split vFactor hab0.1]
        exact hm (c + 1) a (b - 1) (by omega)
      rw [e1, e2, e3, e4]; simp only [bivMulT_add, bivMulT_scale, bivMulT_mulY]
      ext x y; simp only [bivAdd, bivScale]; push_cast; ring1
    · rw [if_neg hab0]
      by_cases ha0 : a = 0
      · have htz : ∀ g, bivScale 0 g = bivZero := fun _ => by ext; simp only [bivScale, zero_mul,
        bivZero]
        rw [show (a : ℚ) = 0 by simp only [ha0, CharP.cast_eq_zero],
          htz]; ext _ y; cases y <;> simp only [bivScale, bivZero, mul_zero]
      · rw [show (b : ℚ) = 0 by
        simp only [show b = 0 by omega,
        CharP.cast_eq_zero]]; ext; simp only [bivScale, zero_mul, bivZero]
  · rw [bivHeat_pow_zero hU0, hdu, bivMul_scale_left, bivMul_scale_left]
    by_cases hc2 : 2 ≤ c
    · rw [if_pos hc2]; congr 1
      rw [bivMul_assoc (bivPow uFactor (c - 2)), bivMul_assoc vFactor vFactor V,
        bivPow_succ_l, bivPow_succ_l]
      exact hm (c - 2) (a + 2) b (by omega)
    · rw [if_neg hc2, show ((c : ℚ) * ((c - 1 : ℕ) : ℚ) / 2) = 0 by
        rcases (show c = 0 ∨ c = 1 by omega) with h0 | h0 <;> simp only [h0, CharP.cast_eq_zero,
          zero_tsub, mul_zero, zero_div, Nat.cast_one, tsub_self]]
      ext x y; simp only [bivScale, zero_mul, bivZero]
  · rw [bivHeat_pow_zero hV0, hdv, bivMul_scale_right, bivMul_scale_left]
    by_cases ha2 : 2 ≤ a
    · rw [if_pos ha2]
      have hsq : bivMul (bivAdd wFactor (bivScale 4 uFactor))
          (bivAdd wFactor (bivScale 4 uFactor)) =
          bivAdd (bivAdd (bivMul wFactor wFactor)
            (bivScale 8 (bivMul uFactor wFactor)))
            (bivScale 16 (bivMul uFactor uFactor)) := by
        rw [bivMul_add_left, bivMul_add_right, bivMul_add_right, bivMul_scale_left,
          bivMul_scale_right, bivMul_scale_left, bivMul_scale_right,
          bivMul_comm wFactor uFactor]
        ext x y; simp only [bivAdd, bivScale]; ring1
      have hlin : ∀ X Y Z : BivSeries,
          bivMul (bivMul U (bivMul (bivPow vFactor (a - 2))
            (bivAdd (bivAdd X (bivScale 8 Y)) (bivScale 16 Z)))) W =
          bivAdd (bivAdd (bivMul (bivMul U (bivMul (bivPow vFactor (a - 2)) X)) W)
            (bivScale 8 (bivMul (bivMul U (bivMul (bivPow vFactor (a - 2)) Y)) W)))
            (bivScale 16 (bivMul (bivMul U (bivMul (bivPow vFactor (a - 2)) Z)) W)) := by
        intros; simp only [bivMul_add_right, bivMul_add_left, bivMul_scale_right,
          bivMul_scale_left]
      rw [hsq, hlin]
      have e1 : bivMul (bivMul U (bivMul (bivPow vFactor (a - 2)) (bivMul wFactor wFactor))) W =
          boMonomial d (a - 2) (b + 2) := by
        rw [bivMul_assoc U, bivMul_assoc, ← bivMul_assoc U, bivMul_assoc wFactor wFactor W,
          bivPow_succ_l, bivPow_succ_l]
        exact hm c (a - 2) (b + 2) (by omega)
      have e2 : bivMul (bivMul U (bivMul (bivPow vFactor (a - 2)) (bivMul uFactor wFactor))) W =
          boMonomial d (a - 2) (b + 1) := by
        rw [← bivMul_assoc (bivPow vFactor (a - 2)) uFactor,
          bivMul_comm (bivPow vFactor (a - 2)) uFactor, ← bivMul_assoc U,
          ← bivMul_assoc U uFactor, bivPow_succ_r,
          bivMul_assoc (bivMul (bivPow uFactor (c + 1)) (bivPow vFactor (a - 2))),
          bivPow_succ_l]
        exact hm (c + 1) (a - 2) (b + 1) (by omega)
      have e4 : bivMul (bivMul U (bivMul (bivPow vFactor (a - 2)) (bivMul uFactor uFactor))) W =
          boMonomial d (a - 2) b := by
        rw [bivMul_comm (bivPow vFactor (a - 2)), ← bivMul_assoc U,
          ← bivMul_assoc U uFactor uFactor, bivPow_succ_r, bivPow_succ_r]
        exact hm (c + 2) (a - 2) b (by omega)
      rw [e1, e2, e4]; ext x y; simp only [bivAdd, bivScale]; ring1
    · rw [if_neg ha2, show ((a : ℚ) * ((a - 1 : ℕ) : ℚ) / 2) = 0 by
        rcases (show a = 0 ∨ a = 1 by omega) with h0 | h0 <;> simp only [h0, CharP.cast_eq_zero,
          zero_tsub, mul_zero, zero_div, Nat.cast_one, tsub_self]]
      ext x y; simp only [bivScale, zero_mul, bivZero]
  · rw [bivDerivY_pow, bivDerivY_pow, hdu, hdv, bivMul_scale_left, bivMul_scale_right,
      bivMul_scale_left, bivMul_scale_left]
    by_cases hca : 0 < c ∧ 0 < a
    · rw [if_pos hca, bivMul_add_right (bivPow vFactor (a - 1)),
        bivMul_add_right (bivMul (bivPow uFactor (c - 1)) vFactor), bivMul_add_left,
        bivMul_scale_right, bivMul_scale_right, bivMul_scale_left]
      have e1 : bivMul (bivMul (bivMul (bivPow uFactor (c - 1)) vFactor)
          (bivMul (bivPow vFactor (a - 1)) wFactor)) W = boMonomial d a (b + 1) := by
        rw [bivMul_assoc (bivPow uFactor (c - 1)), ← bivMul_assoc vFactor,
          bivPow_succ_l, show a - 1 + 1 = a by omega,
          ← bivMul_assoc (bivPow uFactor (c - 1)),
          bivMul_assoc (bivMul (bivPow uFactor (c - 1)) _), bivPow_succ_l]
        exact hm (c - 1) a (b + 1) (by omega)
      have e2 : bivMul (bivMul (bivMul (bivPow uFactor (c - 1)) vFactor)
          (bivMul (bivPow vFactor (a - 1)) uFactor)) W = boMonomial d a b := by
        rw [bivMul_assoc (bivPow uFactor (c - 1)), ← bivMul_assoc vFactor,
          bivPow_succ_l, show a - 1 + 1 = a by omega,
          bivMul_comm (bivPow vFactor a) uFactor, ← bivMul_assoc (bivPow uFactor (c - 1)) uFactor,
          ← bivPow_split uFactor hca.1]
        exact hm c a b rfl
      rw [e1, e2]; ext x y; simp only [bivAdd, bivScale]; push_cast; ring1
    · rw [if_neg hca]
      by_cases hc0 : c = 0
      · ext x y; simp only [bivScale, hc0, CharP.cast_eq_zero, zero_tsub, zero_mul, bivZero]
      · have ha0 : a = 0 := by omega
        ext x y; simp only [bivScale, ha0, CharP.cast_eq_zero, zero_tsub, zero_mul, mul_zero,
          bivZero]
private lemma boZCoeff_zero_pos {d : ℕ} {j : Fin (boRank d)} (h : boStateAt d j ≠ (0, 0)) :
    boZCoeff d j 0 = 0 := by
  simp only [boZCoeff]
  rw [if_neg (fun ⟨e1, e2⟩ => h (Prod.ext e1 e2))]
private lemma boEvalVec_zero_of_bv0 {d : ℕ} {v : Fin (boRank d) → ℚ}
    (hv : v ⟨0, by simp only [boRank, boStates, List.length_cons, List.length_flatMap,
      List.length_map, List.length_range, List.sum_map_add, List.map_const', List.sum_replicate,
      smul_eq_mul, mul_one, lt_add_iff_pos_left, Order.lt_add_one_iff,
      zero_le]⟩ = 0) : boEvalVec d 0 v = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j = ⟨0, by simp only [boRank, boStates, List.length_cons, List.length_flatMap,
    List.length_map, List.length_range, List.sum_map_add, List.map_const', List.sum_replicate,
    smul_eq_mul, mul_one, lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le]⟩
  · subst hj; rw [hv, zero_mul]
  · rw [boZCoeff_zero_pos (fun h => hj (boStateAt_inj d (h.trans (boStateAt_zero d).symm))),
      mul_zero]
private lemma boZCoeff_recurrence (d : ℕ) (hd : 2 ≤ d) (i : Fin (boRank d)) (n : ℕ) :
    (n : ℚ) * boZCoeff d i n = boEvalPencil d n (boA0 d i, boA1 d i) := by
  set a := (boStateAt d i).1; set b := (boStateAt d i).2
  have hmem : (a = 0 ∧ b = 0) ∨ (a % 2 = 0 ∧ 1 ≤ b ∧ a + b ≤ d) :=
    (mem_boStates_iff d a b).1 (boStateAt_mem d i)
  have hhi : boStateAt d i = (a, b) := Prod.mk.eta.symm
  change (n : ℚ) * boZCoeff d i n = boEvalPencil d n (boRowPencil d a b)
  rcases hmem with ⟨ha0, hb0⟩ | ⟨hev, hb1, hab⟩
  · rw [boRowPencil, if_pos ⟨ha0, hb0⟩, boEvalPencil_scale, ← boElimTM_sound (by omega) hd n]
    cases n with
    | zero => simp only [CharP.cast_eq_zero, zero_mul, gaussExpect_mulT_zero, mul_zero]
    | succ n' =>
      rw [gaussExpect_mulT_succ]; unfold boZCoeff; rw [hhi, if_pos ⟨ha0, hb0⟩,
        (gaussExpect_ibp_and_ito _).2.2]
      rcases factor_differential_closure with ⟨hdu, _, _, hhu, _, _⟩
      have hm0 : boMonomial d 0 0 = bivPow uFactor d := by
        unfold boMonomial; rw [Nat.sub_zero, Nat.sub_zero, bivMul_one_right, bivMul_one_right]
      have hm2 : bivMul (bivPow uFactor (d - 2)) (bivMul vFactor vFactor) = boMonomial d 2 0 := by
        unfold boMonomial; rw [Nat.sub_zero, bivMul_one_right]; congr 1
        rw [← bivPow_succ_l, ← bivPow_succ_l, bivMul_one_right]
      rw [hm0, bivHeat_pow_zero (funext₂ hhu), hdu, hm2, gaussExpect_scale]
  · have hn0 : ¬(a = 0 ∧ b = 0) := fun ⟨_, h⟩ => by omega
    have hb0 : 0 < b := by omega
    cases n with
    | zero =>
      rw [Nat.cast_zero, zero_mul]
      rw [boEvalPencil, add_zero]; symm; refine boEvalVec_zero_of_bv0 ?_
      let i0 : Fin (boRank d) := ⟨0, by simp only [boRank, boStates, List.length_cons,
        List.length_flatMap, List.length_map, List.length_range, List.sum_map_add, List.map_const',
        List.sum_replicate, smul_eq_mul, mul_one, lt_add_iff_pos_left, Order.lt_add_one_iff,
        zero_le]⟩
      have hlt0 : ∀ a' b', 1 ≤ b' → boBasisVec d a' b' i0 = 0 := fun a' b' h1 => by
        rw [boBasisVec_eval, boStateAt_zero,
          if_neg (by intro e; have := congrArg Prod.snd e; omega)]
      have hty0 : ∀ a' b', a' % 2 = 1 → 1 ≤ b' → a' + b' ≤ d → (b' = 1 → a' < d) →
          (boElimTY d a' b').1 i0 = 0 := by
        intro a' b' ho h1 hle h1d
        have hs := boElimTY_sound (d := d) ho h1 hle h1d 0
        simp only [gaussExpect_mulT_zero, boEvalPencil, add_zero] at hs
        have htm0 : ∀ x y, (boElimTM d x y).1 i0 = 0 := fun x y => by
          unfold boElimTM; split_ifs with hy; · rfl
          · simp only [boPSingle0, one_mul, hlt0 x y (by omega)]
        unfold boElimTY; split_ifs with he1
        · generalize a' / 2 = r; clear * - hlt0 htm0
          induction r with
          | zero => simp only [boElimTY1, boPScale, boPAdd, boPSingle0, zero_add, neg_mul,
            Std.le_refl, hlt0, mul_zero, htm0, add_zero, neg_zero]
          | succ r ih => simp only [boElimTY1, boPScale, boPAdd, boPSingle0, Nat.cast_add,
            Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, zero_add, boElimTYGe2, Nat.add_one_sub_one,
            add_zero, neg_mul, Std.le_refl, hlt0, mul_zero, htm0, ih, neg_zero]
        · simp only [boElimTYGe2, boPAdd, boPScale, add_zero, htm0, mul_zero]
      have htm0 : ∀ x y, (boElimTM d x y).1 i0 = 0 := fun x y => by
        unfold boElimTM; split_ifs with hy; · rfl
        · simp only [boPSingle0, one_mul, hlt0 x y (by omega)]
      unfold boRowPencil; rw [if_neg hn0]
      have hhd0 : 2 ≤ b → (if b = 2 then boElimB0 d (a + 2) else fun j =>
          ((2 - (b : ℚ)) / (1 - (b : ℚ))) * boElimYNoPole d (a + 1) (b - 1) j) i0 = 0 := by
        intro hb2; split_ifs with he2
        · dsimp only [boElimB0]; rw [if_neg (by omega), hlt0 _ _ (by omega),
            hlt0 _ _ (by omega), hlt0 _ _ (by omega)]; ring1
        · dsimp only [boElimYNoPole]
          rw [hlt0 _ _ (by omega), hlt0 _ _ (by omega), hlt0 _ _ (by omega)]; ring1
      repeat first
        | rw [show ∀ u v, (boPAdd d u v).1 i0 = u.1 i0 + v.1 i0 from fun _ _ => rfl]
        | rw [show ∀ s u, (boPScale d s u).1 i0 = s * u.1 i0 from fun _ _ => rfl]
      dsimp only
      have hz : ∀ x y : ℚ, x = 0 → y = 0 → x + y = 0 := fun _ _ hx hy => by rw [hx, hy, add_zero]
      refine hz _ _ (hz _ _ (hz _ _ (hz _ _ (by simp only [boPSingle0, one_mul,
        hlt0 a b hb1]) ?_) ?_) ?_) ?_
      · by_cases hb2 : 2 ≤ b
        · rw [if_pos hb2]; dsimp only [boPAdd]; rw [hhd0 hb2, mul_zero]
          have q1 : (if 0 < d - a - b then boPScale d ((b : ℚ) * ((b - 1 : ℕ) : ℚ) / 2 *
              (1 - (b : ℚ))⁻¹ * ((d - a - b : ℕ) : ℚ)) (boElimTY d (a + 1) b)
              else boPZero d).1 i0 = 0 := by
            by_cases hc : 0 < d - a - b
            · rw [if_pos hc]; simp only [boPScale,
              hty0 (a + 1) b (by omega) hb1 (by omega) (by omega), mul_zero]
            · rw [if_neg hc]; rfl
          have q2 : (if 0 < a then boPAdd d (boPScale d ((b : ℚ) * ((b - 1 : ℕ) : ℚ) / 2 *
              (1 - (b : ℚ))⁻¹ * (a : ℚ)) (boElimTY d (a - 1) (b + 1)))
              (boPScale d ((b : ℚ) * ((b - 1 : ℕ) : ℚ) / 2 * (1 - (b : ℚ))⁻¹ * 4 * (a : ℚ))
              (boElimTY d (a - 1) b)) else boPZero d).1 i0 = 0 := by
            by_cases ha : 0 < a
            · rw [if_pos ha]; simp only [boPAdd, boPScale,
              hty0 (a - 1) (b + 1) (by omega) (by omega) (by omega) (by omega), mul_zero,
              hty0 (a - 1) b (by omega) hb1 (by omega) (by omega), add_zero]
            · rw [if_neg ha]; rfl
          dsimp only [boPAdd] at q2; rw [q1, q2]; simp only [boPSingle0, hlt0 a b hb1, mul_zero,
            add_zero]
        · rw [if_neg hb2]; rfl
      · by_cases hc : 0 < d - a - b
        · rw [if_pos hc]
          simp only [boPAdd, boPScale, Nat.cast_mul,
            hty0 (a + 1) b (by omega) hb1 (by omega) (by omega), mul_zero, htm0, add_zero]
        · rw [if_neg hc]; rfl
      · by_cases ha : 0 < a
        · rw [if_pos ha]; simp only [boPAdd, boPScale, Nat.cast_mul, boPSingle0, add_zero,
          hty0 (a - 1) (b + 1) (by omega) (by omega) (by omega) (by omega), mul_zero, hlt0 a b hb1,
          hty0 (a - 1) b (by omega) hb1 (by omega) (by omega), htm0]
        · rw [if_neg ha]; rfl
      · have hz1 : ∀ x y z : ℚ, x = 0 → y = 0 → z = 0 → x + y + z = 0 :=
          fun _ _ _ h1 h2 h3 => by rw [h1, h2, h3, add_zero, add_zero]
        refine hz1 _ _ _ ?_ ?_ ?_ <;> (split_ifs <;> simp only [boPSingle1, boPZero, boPAdd,
          add_zero, Nat.cast_mul])
    | succ n' =>
      have hlhs : ((n' + 1 : ℕ) : ℚ) * boZCoeff d i (n' + 1) =
          boEvalPencil d (n' + 1) (boPSingle0 d a b 1) +
            gaussExpect (bivMulT (bivMulT (bivHeat (boMonomial d a b)))) (n' + 1) := by
        rw [boEvalPencil_s0_pos 1 hev hb1 hab, one_mul, gaussExpect_mulT_succ]
        unfold boZCoeff; rw [hhi, if_neg hn0]
        cases n' with
        | zero =>
          dsimp only; rw [gaussExpect_mulT_succ]
          have hz0 : gaussExpect (bivMulT (bivHeat (boMonomial d a b))) 0 = 0 := by
            simp only [gaussExpect, zero_add, Finset.range_one, bivMulT, zero_tsub, mul_zero,
              Finset.sum_const_zero]
          rw [hz0, add_zero, Nat.zero_add, Nat.cast_one, one_mul]
        | succ n'' =>
          dsimp only; rw [gaussExpect_mulT_succ, gaussExpect_mulT_succ]
          have h := (gaussExpect_ibp_and_ito (boMonomial d a b)).2.2 n''
          push_cast at h ⊢; linarith
      rw [hlhs, bivHeat_monomial_mulT2 d a b hab, gaussExpect_add, gaussExpect_add,
        gaussExpect_add]
      unfold boRowPencil; rw [if_neg hn0]
      dsimp only; rw [boEvalPencil_add, boEvalPencil_add, boEvalPencil_add, boEvalPencil_add]
      simp only [← add_assoc]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (congrArg₂ (· + ·) rfl ?_) ?_) ?_) ?_
      · by_cases hb2 : 2 ≤ b
        · rw [if_pos hb2, if_pos hb2, gaussExpect_scale, gaussExpect_add, gaussExpect_add,
            gaussExpect_scale]
          rw [boEvalPencil_add, boEvalPencil_add, boEvalPencil_add]
          have hbm1 : (1 : ℚ) - (b : ℚ) ≠ 0 := by
            have : (2 : ℚ) ≤ (b : ℚ) := by exact_mod_cast hb2
            linarith
          have hsq := gaussExpect_mulY2_monomial d a b hab hb1 n'
          have hsc : ∀ q, q = (1 - (b : ℚ))⁻¹ * ((1 - (b : ℚ)) * q) :=
            fun q => by rw [← mul_assoc, inv_mul_cancel₀ hbm1, one_mul]
          have heq1 : gaussExpect (bivMulY (bivMulY (boMonomial d a b))) (n' + 1) +
              2 * gaussExpect (bivMulY (boMonomial d (a + 1) (b - 1))) (n' + 1) +
              gaussExpect (boMonomial d (a + 2) (b - 2)) (n' + 1) =
              ((if b = 2 then boEvalVec d (n' + 1) (boElimB0 d (a + 2))
                else ((2 - (b : ℚ)) / (1 - (b : ℚ))) *
                  boEvalVec d (n' + 1) (boElimYNoPole d (a + 1) (b - 1))) +
                (1 - (b : ℚ))⁻¹ * gaussExpect (bivMulT (boMonomial d a b)) (n' + 1)) +
              ((if 0 < d - a - b then (1 - (b : ℚ))⁻¹ * ((d - a - b : ℕ) : ℚ) *
                  boEvalPencil d (n' + 1) (boElimTY d (a + 1) b) else 0) +
               (if 0 < a then (1 - (b : ℚ))⁻¹ * (a : ℚ) *
                  boEvalPencil d (n' + 1) (boElimTY d (a - 1) (b + 1)) +
                  (1 - (b : ℚ))⁻¹ * 4 * (a : ℚ) *
                  boEvalPencil d (n' + 1) (boElimTY d (a - 1) b) else 0)) := by
            have hhead : ((b : ℚ) / (1 - (b : ℚ)) + 2) *
                gaussExpect (bivMulY (boMonomial d (a + 1) (b - 1))) (n' + 1) +
                gaussExpect (boMonomial d (a + 2) (b - 2)) (n' + 1) =
                if b = 2 then boEvalVec d (n' + 1) (boElimB0 d (a + 2))
                else ((2 - (b : ℚ)) / (1 - (b : ℚ))) *
                  boEvalVec d (n' + 1) (boElimYNoPole d (a + 1) (b - 1)) := by
              have hcoef : (b : ℚ) / (1 - (b : ℚ)) + 2 = (2 - (b : ℚ)) / (1 - (b : ℚ)) := by
                rw [div_add' _ _ _ hbm1, div_eq_div_iff hbm1 hbm1]; ring1
              rw [hcoef]; split_ifs with he2
              · rw [he2]; norm_num1; simp only [zero_mul, zero_add]
                exact boElimB0_sound (by omega) (by omega) (n' + 1)
              · rw [← boElimYNoPole_sound (by omega) (by omega) (by omega) (n' + 1),
                  show b - 1 - 1 = b - 2 by omega, show a + 1 + 1 = a + 2 by omega]
                have h2b : (1 : ℚ) - ((b - 1 : ℕ) : ℚ) = 2 - (b : ℚ) := by
                  rw [Nat.cast_sub (by omega)]; push_cast; ring1
                have h2b0 : (2 : ℚ) - (b : ℚ) ≠ 0 := by
                  have : (3 : ℚ) ≤ (b : ℚ) := by exact_mod_cast (show 3 ≤ b by omega)
                  linarith
                have hbc : ((b - 1 : ℕ) : ℚ) = (b : ℚ) - 1 := by
                  rw [Nat.cast_sub (by omega)]; simp only [Nat.cast_one]
                rw [h2b, hbc]; apply mul_left_cancel₀ hbm1
                simp only [div_eq_mul_inv, mul_add, mul_sub]
                have e1 := mul_inv_cancel₀ hbm1; have e2 := mul_inv_cancel₀ h2b0
                set X1 := gaussExpect (bivMulY (boMonomial d (a + 1) (b - 1))) (n' + 1)
                set X2 := gaussExpect (boMonomial d (a + 2) (b - 2)) (n' + 1)
                calc (1 - (b : ℚ)) * ((2 - (b : ℚ)) * (1 - (b : ℚ))⁻¹ * X1) + (1 - (b : ℚ)) * X2
                    = ((1 - (b : ℚ)) * (1 - (b : ℚ))⁻¹) * ((2 - (b : ℚ)) * X1) +
                      (1 - (b : ℚ)) * X2 := by ring1
                  _ = ((1 - (b : ℚ)) * (1 - (b : ℚ))⁻¹) * ((2 - (b : ℚ)) * X1 -
                      ((2 - (b : ℚ)) * (2 - (b : ℚ))⁻¹) * ((b : ℚ) - 1) * X2) := by
                      rw [e1, e2]; ring1
                  _ = _ := by ring1
            have hc_eq : (if 0 < d - a - b then ((d - a - b : ℕ) : ℚ) *
                gaussExpect (bivMulT (bivMulY (boMonomial d (a + 1) b))) (n' + 1) else 0) =
                if 0 < d - a - b then ((d - a - b : ℕ) : ℚ) *
                boEvalPencil d (n' + 1) (boElimTY d (a + 1) b) else 0 := by
              split_ifs with hc; · rw [boElimTY_sound (by omega) hb1 (by omega) (by omega)]
              · rfl
            have ha_eq : (if 0 < a then (a : ℚ) *
                gaussExpect (bivMulT (bivMulY (boMonomial d (a - 1) (b + 1)))) (n' + 1) +
                4 * (a : ℚ) * gaussExpect (bivMulT (bivMulY (boMonomial d (a - 1) b))) (n' + 1)
                else 0) = if 0 < a then (a : ℚ) *
                boEvalPencil d (n' + 1) (boElimTY d (a - 1) (b + 1)) +
                4 * (a : ℚ) * boEvalPencil d (n' + 1) (boElimTY d (a - 1) b) else 0 := by
              split_ifs with ha
              · rw [boElimTY_sound (by omega) (by omega) (by omega) (by omega),
                  boElimTY_sound (by omega) hb1 (by omega) (by omega)]
              · rfl
            rw [hc_eq, ha_eq] at hsq
            rw [gaussExpect_mulT_succ, ← hhead,
              hsc (gaussExpect (bivMulY (bivMulY (boMonomial d a b))) (n' + 1)), hsq]
            split_ifs <;> (simp only [div_eq_mul_inv]; ring1)
          rw [heq1, boEvalPencil_s0_pos _ hev hb1 hab]
          set cb2 : ℚ := (b : ℚ) * ((b - 1 : ℕ) : ℚ) / 2
          have hhd_ev : boEvalPencil d (n' + 1) (fun j => cb2 *
              (if b = 2 then boElimB0 d (a + 2) else fun k => ((2 - (b : ℚ)) / (1 - (b : ℚ))) *
                boElimYNoPole d (a + 1) (b - 1) k) j, fun _ => 0) =
              cb2 * (if b = 2 then boEvalVec d (n' + 1) (boElimB0 d (a + 2))
                else ((2 - (b : ℚ)) / (1 - (b : ℚ))) *
                  boEvalVec d (n' + 1) (boElimYNoPole d (a + 1) (b - 1))) := by
            split_ifs <;> simp only [boEvalPencil, boEvalVec, mul_assoc, ← Finset.mul_sum, zero_mul,
              Finset.sum_const_zero, add_zero]
          rw [hhd_ev]
          by_cases hc : 0 < d - a - b <;> by_cases ha : 0 < a <;>
            simp only [hc, ha, ↓reduceIte, boEvalPencil_add, boEvalPencil_scale,
              boEvalPencil_zero] <;> ring1
        · rw [if_neg hb2, if_neg hb2, gaussExpect_zero, boEvalPencil_zero]
      · by_cases hc : 0 < d - a - b
        · simp only [hc, hb0, and_self, ↓reduceIte, gaussExpect_scale, gaussExpect_add,
            boEvalPencil_add, boEvalPencil_scale,
            boElimTY_sound (d := d) (a := a + 1) (b := b) (by omega) hb1 (by omega) (by omega),
            boElimTM_sound (d := d) (a := a + 2) (b := b - 1) (by omega) (by omega)]; ring1
        · simp only [hc, false_and, ↓reduceIte, gaussExpect_zero, boEvalPencil_zero]
      · by_cases ha : 0 < a
        · simp only [ha, hb0, and_self, ↓reduceIte, gaussExpect_add, gaussExpect_scale,
            boEvalPencil_add, boEvalPencil_scale, boEvalPencil_s0_pos _ hev hb1 hab,
            boElimTY_sound (d := d) (a := a - 1) (b := b + 1) (by omega) (by omega) (by omega)
              (by omega),
            boElimTY_sound (d := d) (a := a - 1) (b := b) (by omega) hb1 (by omega) (by omega),
            boElimTM_sound (d := d) (a := a) (b := b - 1) hev (by omega)]; ring1
        · simp only [ha, false_and, ↓reduceIte, gaussExpect_zero, boEvalPencil_zero]
      · rw [gaussExpect_mulT_succ, bivMulT_add, bivMulT_add, gaussExpect_add, gaussExpect_add,
          boEvalPencil_add, boEvalPencil_add]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
        · by_cases hc2 : 2 ≤ d - a - b
          · rw [if_pos hc2, if_pos hc2, bivMulT_scale, gaussExpect_scale,
              boEvalPencil_s1_pos _ (by omega) hb1 (by omega)]
          · rw [if_neg hc2, if_neg hc2, bivMulT_zero, gaussExpect_zero, boEvalPencil_zero]
        · by_cases ha2 : 2 ≤ a
          · rw [if_pos ha2, if_pos ha2]
            rw [bivMulT_add, bivMulT_add, gaussExpect_add, gaussExpect_add,
              boEvalPencil_add, boEvalPencil_add]
            simp only [bivMulT_scale, gaussExpect_scale]
            rw [boEvalPencil_s1_pos _ (by omega) (by omega) (by omega),
              boEvalPencil_s1_pos _ (by omega) (by omega) (by omega),
              boEvalPencil_s1_pos _ (by omega) hb1 (by omega)]
          · rw [if_neg ha2, if_neg ha2, bivMulT_zero, gaussExpect_zero, boEvalPencil_zero]
        · by_cases hca : 0 < d - a - b ∧ 0 < a
          · rw [if_pos hca, if_pos hca, bivMulT_add, gaussExpect_add, boEvalPencil_add,
              bivMulT_scale, bivMulT_scale, gaussExpect_scale, gaussExpect_scale,
              boEvalPencil_s1_pos _ hev (by omega) (by omega),
              boEvalPencil_s1_pos _ hev hb1 hab]
          · rw [if_neg hca, if_neg hca, bivMulT_zero, gaussExpect_zero, boEvalPencil_zero]
/-- All-dimension Birkhoff-Okubo differential system `t Z_d'(t) = (A_0^{(d)} + t A_1^{(d)}) Z_d(t)`
in `Q[[t]]^{m(d)}`, with initial vector `Z_d(0) = e_0` and first component `egfSeries d`. -/
private theorem boZ_birkhoff_okubo (d : ℕ) (hd : 2 ≤ d) :
    (∀ i : Fin (boRank d),
      PowerSeries.constantCoeff (boZ d i) = if i.val = 0 then 1 else 0) ∧
    (∀ i : Fin (boRank d),
      boStateAt d i = (0, 0) → boZ d i = egfSeries d) ∧
    (∀ i : Fin (boRank d),
      PowerSeries.X * PowerSeries.derivative ℚ (boZ d i) =
        ∑ j : Fin (boRank d),
          (PowerSeries.C (boA0 d i j) + PowerSeries.C (boA1 d i j) * PowerSeries.X) *
            boZ d j) := by
  refine ⟨fun i => ?_, fun i hi => ?_, fun i => ?_⟩
  · rw [boZ, PowerSeries.constantCoeff_mk]
    by_cases h0 : i.val = 0
    · have hie : i = ⟨0, by simp only [boRank, boStates, List.length_cons, List.length_flatMap,
      List.length_map, List.length_range, List.sum_map_add, List.map_const', List.sum_replicate,
      smul_eq_mul, mul_one, lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le]⟩ := Fin.ext h0
      rw [if_pos h0, hie, boZCoeff, boStateAt_zero, if_pos ⟨rfl, rfl⟩]
      have hm0 : boMonomial d 0 0 = bivPow uFactor d := by
        unfold boMonomial; rw [Nat.sub_zero, Nat.sub_zero, bivMul_one_right, bivMul_one_right]
      have hs := hubbard_stratonovich_egf d 0
      rw [hm0, ← hs]
      have he0 : excursions d 0 = 1 := by
        rw [excursions, Fintype.card_eq_one_iff]
        exact ⟨⟨fun x => x.elim0, fun _ => rfl⟩,
          fun ⟨w, _⟩ => Subtype.ext (funext fun x => x.elim0)⟩
      simp only [he0, Nat.cast_one, Nat.factorial_zero, ne_eq, one_ne_zero, not_false_eq_true,
        div_self]
    · have hne : boStateAt d i ≠ (0, 0) := fun he =>
        h0 (congrArg Fin.val (boStateAt_inj d (he.trans (boStateAt_zero d).symm)))
      rw [if_neg h0, boZCoeff_zero_pos hne]
  · ext n; rw [boZ, egfSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    unfold boZCoeff; rw [hi,
      if_pos ⟨rfl, rfl⟩, hubbard_stratonovich_egf]
    unfold boMonomial; rw [Nat.sub_zero, Nat.sub_zero, bivMul_one_right, bivMul_one_right]
  · ext n
    have hrec := boZCoeff_recurrence d hd i n
    have hlhs : (PowerSeries.coeff n) (PowerSeries.X * PowerSeries.derivative ℚ (boZ d i)) =
        (n : ℚ) * boZCoeff d i n := by
      cases n with
      | zero => simp only [PowerSeries.coeff_zero_X_mul, CharP.cast_eq_zero, zero_mul]
      | succ n' =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, boZ, PowerSeries.coeff_mk]
        push_cast; ring1
    rw [hlhs, hrec, map_sum]
    cases n with
    | zero =>
      simp only [boEvalPencil, boEvalVec, add_zero, boZ, add_mul,
        PowerSeries.coeff_zero_eq_constantCoeff, map_add, map_mul, PowerSeries.constantCoeff_C,
        PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_X, mul_zero, zero_mul]
    | succ n' =>
      simp only [boEvalPencil, boEvalVec, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [add_mul, map_add, PowerSeries.coeff_C_mul, mul_assoc, PowerSeries.coeff_C_mul,
        mul_comm PowerSeries.X, PowerSeries.coeff_succ_mul_X, boZ, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk]
/-- All-dimension invertible first-order sparse matrix recurrence
`(n I - A_0^{(d)}) w_d(n) = n A_1^{(d)} w_d(n - 1)` with `w_d(0) = e_0` and
`w_{d, 0}(n) = a_d(n)`. -/
private theorem boVec_matrix_recurrence (d : ℕ) (hd : 2 ≤ d) :
    (∀ i : Fin (boRank d), boVec d 0 i = if i.val = 0 then 1 else 0) ∧
    (∀ i : Fin (boRank d), ∀ n : ℕ,
      boStateAt d i = (0, 0) → boVec d n i = (excursions d n : ℚ)) ∧
    (∀ n : ℕ, ∀ i : Fin (boRank d),
      ((n + 1 : ℕ) : ℚ) * boVec d (n + 1) i -
        ∑ j : Fin (boRank d), boA0 d i j * boVec d (n + 1) j =
      ((n + 1 : ℕ) : ℚ) * ∑ j : Fin (boRank d), boA1 d i j * boVec d n j) := by
  rcases boZ_birkhoff_okubo d hd with ⟨h0, hegf, _⟩
  refine ⟨fun i => ?_, fun i n hi => ?_, fun n i => ?_⟩
  · have := h0 i; rw [boZ, PowerSeries.constantCoeff_mk] at this
    simp only [boVec, Nat.factorial_zero, Nat.cast_one, this, mul_ite, mul_one, mul_zero]
  · have hc := congrArg (PowerSeries.coeff n) (hegf i hi)
    rw [boZ, egfSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk] at hc
    have hfn : (Nat.factorial n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
    rw [boVec, hc, mul_div_cancel₀ _ hfn]
  · have hrec := boZCoeff_recurrence d hd i (n + 1)
    simp only [boEvalPencil, boEvalVec] at hrec
    have hf : (Nat.factorial (n + 1) : ℚ) = ((n + 1 : ℕ) : ℚ) * (Nat.factorial n : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring1
    have hmul := congrArg ((Nat.factorial (n + 1) : ℚ) * ·) hrec
    simp only [boVec, Finset.mul_sum] at hmul ⊢
    have hs0 : (∑ j : Fin (boRank d), boA0 d i j *
        ((Nat.factorial (n + 1) : ℚ) * boZCoeff d j (n + 1))) =
        (Nat.factorial (n + 1) : ℚ) * ∑ j, boA0 d i j * boZCoeff d j (n + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring1
    have hs1 : (∑ j : Fin (boRank d), ((n + 1 : ℕ) : ℚ) *
        (boA1 d i j * ((Nat.factorial n : ℚ) * boZCoeff d j n))) =
        (Nat.factorial (n + 1) : ℚ) * ∑ j, boA1 d i j * boZCoeff d j n := by
      rw [hf, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring1
    rw [hs0, hs1]; linarith
/-- All-dimension formal Laplace Fuchsian system
`(I - (X / S_d) A_1^{(d)}) (X W_d'(X) + W_d(X)) = (A_0^{(d)} + I) W_d(X)` in `Q[[X]]^{m(d)}`,
with `W_d(0) = e_0` and `W_{d, 0}(X) = greenSeries d`. -/
private theorem boW_fuchsian_ode (d : ℕ) (hd : 2 ≤ d) :
    (∀ i : Fin (boRank d),
      PowerSeries.constantCoeff (boW d i) = if i.val = 0 then 1 else 0) ∧
    (∀ i : Fin (boRank d),
      boStateAt d i = (0, 0) → boW d i = greenSeries d) ∧
    (∀ i : Fin (boRank d),
      (PowerSeries.X * PowerSeries.derivative ℚ (boW d i) + boW d i) -
        PowerSeries.C ((stepCount d : ℚ)⁻¹) * PowerSeries.X *
          (∑ j : Fin (boRank d), PowerSeries.C (boA1 d i j) *
            (PowerSeries.X * PowerSeries.derivative ℚ (boW d j) + boW d j)) =
      ∑ j : Fin (boRank d),
        PowerSeries.C (boA0 d i j + if i = j then 1 else 0) * boW d j) := by
  rcases boVec_matrix_recurrence d hd with ⟨hw0, hwe, hwr⟩
  have hS : (stepCount d : ℚ) ≠ 0 := by
    have : 0 < stepCount d := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    exact Nat.cast_ne_zero.2 (by omega)
  have hth : ∀ (j : Fin (boRank d)) (n : ℕ),
      (PowerSeries.coeff n) (PowerSeries.X * PowerSeries.derivative ℚ (boW d j) + boW d j) =
        ((n + 1 : ℕ) : ℚ) * boVec d n j / (stepCount d : ℚ) ^ n := by
    intro j n; rw [map_add, boW, PowerSeries.coeff_mk]
    cases n with
    | zero => simp only [PowerSeries.coeff_zero_X_mul, pow_zero, div_one, zero_add, Nat.cast_one,
      one_mul]
    | succ n' =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      rw [PowerSeries.coeff_mk]
      push_cast; ring1
  refine ⟨fun i => by rw [boW, PowerSeries.constantCoeff_mk]; simp only [hw0 i, pow_zero, div_one],
    fun i hi => by ext n; simp only [boW, PowerSeries.coeff_mk, hwe i n hi, greenSeries],
      fun i => ?_⟩
  ext n; rw [map_sub, map_sum, hth]
  cases n with
  | zero =>
    have hc0 : (PowerSeries.coeff 0) (PowerSeries.C ((stepCount d : ℚ)⁻¹) * PowerSeries.X *
        ∑ j, PowerSeries.C (boA1 d i j) *
          (PowerSeries.X * PowerSeries.derivative ℚ (boW d j) + boW d j)) = 0 := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero]
    rw [hc0, sub_zero]
    have ha00 : boA0 d i ⟨0, by simp only [boRank, boStates, List.length_cons, List.length_flatMap,
      List.length_map, List.length_range, List.sum_map_add, List.map_const', List.sum_replicate,
      smul_eq_mul, mul_one, lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le]⟩ = 0 := by
      have hz := boZCoeff_recurrence d hd i 0
      rcases boZ_birkhoff_okubo d hd with ⟨hz0, _, _⟩
      simp only [Nat.cast_zero, zero_mul, boEvalPencil, add_zero, boEvalVec] at hz
      rw [Finset.sum_eq_single_of_mem ⟨0, by simp only [boRank, boStates, List.length_cons,
        List.length_flatMap, List.length_map, List.length_range, List.sum_map_add, List.map_const',
        List.sum_replicate, smul_eq_mul, mul_one, lt_add_iff_pos_left, Order.lt_add_one_iff,
        zero_le]⟩ (Finset.mem_univ _)] at hz
      · have h1 := hz0 ⟨0, by simp only [boRank, boStates, List.length_cons, List.length_flatMap,
        List.length_map, List.length_range, List.sum_map_add, List.map_const', List.sum_replicate,
        smul_eq_mul, mul_one, lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le]⟩
        rw [boZ, PowerSeries.constantCoeff_mk, if_pos rfl] at h1
        rw [h1, mul_one] at hz; exact hz.symm
      · intro j _ hj
        have h1 := hz0 j
        rw [boZ, PowerSeries.constantCoeff_mk, if_neg (fun h => hj (Fin.ext h))] at h1
        rw [h1, mul_zero]
    simp only [Nat.zero_add, Nat.cast_one, one_mul, pow_zero, div_one, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_zero_eq_constantCoeff, boW, PowerSeries.constantCoeff_mk, hw0]
    let i0 : Fin (boRank d) := ⟨0, by simp only [boRank, boStates, List.length_cons,
      List.length_flatMap, List.length_map, List.length_range, List.sum_map_add, List.map_const',
      List.sum_replicate, smul_eq_mul, mul_one, lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le]⟩
    rw [Finset.sum_eq_single_of_mem i0 (Finset.mem_univ _)]
    · simp only [i0, ↓reduceIte, mul_one, ha00, zero_add]
      by_cases hi : i.val = 0
      · rw [if_pos hi, if_pos (Fin.ext hi)]
      · rw [if_neg hi, if_neg (fun h => hi (congrArg Fin.val h))]
    · intro j _ hj
      have hne : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp only [hne, ↓reduceIte, mul_zero]
  | succ n' =>
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, map_sum]
    simp only [PowerSeries.coeff_C_mul, hth]
    simp only [boW, PowerSeries.coeff_mk]
    have hr := hwr n' i
    have hSn : (stepCount d : ℚ) ^ (n' + 1) = (stepCount d : ℚ) * (stepCount d : ℚ) ^ n' :=
      pow_succ' _ _
    have h1 : (∑ j : Fin (boRank d), (boA0 d i j + if i = j then 1 else 0) *
        (boVec d (n' + 1) j / (stepCount d : ℚ) ^ (n' + 1))) =
        ((∑ j, boA0 d i j * boVec d (n' + 1) j) + boVec d (n' + 1) i) /
          (stepCount d : ℚ) ^ (n' + 1) := by
      simp_rw [add_mul, div_eq_mul_inv]
      rw [Finset.sum_add_distrib]; simp_rw [← mul_assoc, ← Finset.sum_mul]
      rw [← add_mul]; congr 1; simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    have h2 : (stepCount d : ℚ)⁻¹ * (∑ j : Fin (boRank d),
        boA1 d i j * (((n' + 1 : ℕ) : ℚ) * boVec d n' j / (stepCount d : ℚ) ^ n')) =
        (((n' + 1 : ℕ) : ℚ) * ∑ j, boA1 d i j * boVec d n' j) /
          (stepCount d : ℚ) ^ (n' + 1) := by
      rw [hSn, div_eq_mul_inv, mul_inv, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by simp only [div_eq_mul_inv]; ring1
    rw [h1, h2, ← sub_div]; congr 1
    have hrc : ((n' + 1 + 1 : ℕ) : ℚ) = ((n' + 1 : ℕ) : ℚ) + 1 := by push_cast; rfl
    rw [hrc]; linarith

private noncomputable def zL1 (q : Polynomial ℤ) : ℕ := ∑ i ∈ q.support, (q.coeff i).natAbs
private lemma zL1_le (q : Polynomial ℤ) (s : Finset ℕ) (h : q.support ⊆ s) :
    zL1 q = ∑ i ∈ s, (q.coeff i).natAbs :=
  Finset.sum_subset h fun _ _ hx => by simp only [Polynomial.notMem_support_iff.1 hx,
    Int.natAbs_zero]
private noncomputable def ipL1 (p : Polynomial ℚ) (B : ℕ) : Prop :=
  ∃ q : Polynomial ℤ, p = q.map (Int.castRingHom ℚ) ∧ zL1 q ≤ B
private lemma ip_zero : ipL1 0 0 := ⟨0, by simp only [Polynomial.map_zero], by simp only [zL1,
  Polynomial.support_zero, Polynomial.coeff_zero, Int.natAbs_zero, Finset.sum_const_zero,
  Std.le_refl]⟩
private lemma ip_one : ipL1 1 1 := ⟨1, by simp only [Polynomial.map_one], by
  simpa only [zL1, Polynomial.coeff_one, Finset.sum_singleton, ↓reduceIte, isUnit_one,
    Int.natAbs_of_isUnit] using (show ∑ i ∈ (1 : Polynomial ℤ).support,
    ((1 : Polynomial ℤ).coeff i).natAbs ≤ ∑ i ∈ ({0} : Finset ℕ),
    ((1 : Polynomial ℤ).coeff i).natAbs from Finset.sum_le_sum_of_subset fun i hi => by
      simp only [Polynomial.mem_support_iff, Polynomial.coeff_one] at hi
      simp only [Finset.mem_singleton]; split_ifs at hi with h <;> [exact h; exact absurd rfl hi])⟩
private lemma ip_mono {p B₁ B₂} (h : ipL1 p B₁) (hle : B₁ ≤ B₂) : ipL1 p B₂ :=
  let ⟨q, hq, hb⟩ := h; ⟨q, hq, le_trans hb hle⟩
private lemma ip_C (z : ℤ) : ipL1 (Polynomial.C (z : ℚ)) z.natAbs :=
  ⟨Polynomial.C z, by simp only [map_intCast, eq_intCast, Polynomial.map_intCast], by
    have hs : (Polynomial.C z).support ⊆ {0} := fun i hi => by
      simp only [Polynomial.mem_support_iff, Polynomial.coeff_C] at hi
      rw [Finset.mem_singleton]; split_ifs at hi with h
      · exact h
      · exact absurd rfl hi
    simpa only [zL1, eq_intCast, ge_iff_le, Finset.sum_singleton, Polynomial.intCast_coeff_zero,
      Int.cast_eq] using
      Finset.sum_le_sum_of_subset (f := fun i => ((Polynomial.C z).coeff i).natAbs) hs⟩
private lemma ip_X : ipL1 Polynomial.X 1 :=
  ⟨Polynomial.X, by simp only [Polynomial.map_X], by
    rw [zL1, Polynomial.support_X]
    simp only [Finset.sum_singleton, Polynomial.coeff_X_one, isUnit_one, Int.natAbs_of_isUnit,
      Std.le_refl]⟩
private lemma ip_neg {p B} (h : ipL1 p B) : ipL1 (-p) B :=
  let ⟨q, hq, hb⟩ := h; ⟨-q, by simp only [hq, Polynomial.map_neg], by
    simpa only [zL1,
    Polynomial.support_neg, Polynomial.coeff_neg, Int.natAbs_neg] using hb⟩
private lemma ip_add {p₁ p₂ B₁ B₂} (h₁ : ipL1 p₁ B₁) (h₂ : ipL1 p₂ B₂) :
    ipL1 (p₁ + p₂) (B₁ + B₂) := by
  rcases h₁ with ⟨q₁, rfl, b₁⟩; rcases h₂ with ⟨q₂, rfl, b₂⟩
  let s := q₁.support ∪ q₂.support
  refine ⟨q₁ + q₂, by simp only [Polynomial.map_add], ?_⟩
  calc zL1 (q₁ + q₂) ≤ ∑ i ∈ s, ((q₁ + q₂).coeff i).natAbs :=
        Finset.sum_le_sum_of_subset Polynomial.support_add
    _ ≤ ∑ i ∈ s, ((q₁.coeff i).natAbs + (q₂.coeff i).natAbs) :=
        Finset.sum_le_sum fun i _ => by rw [Polynomial.coeff_add]; exact Int.natAbs_add_le _ _
    _ = zL1 q₁ + zL1 q₂ := by
        rw [Finset.sum_add_distrib, ← zL1_le q₁ s Finset.subset_union_left,
          ← zL1_le q₂ s Finset.subset_union_right]
    _ ≤ B₁ + B₂ := Nat.add_le_add b₁ b₂
private lemma ip_sub {p₁ p₂ B₁ B₂} (h₁ : ipL1 p₁ B₁) (h₂ : ipL1 p₂ B₂) :
    ipL1 (p₁ - p₂) (B₁ + B₂) := by rw [sub_eq_add_neg]; exact ip_add h₁ (ip_neg h₂)
private lemma ip_mul {p₁ p₂ B₁ B₂} (h₁ : ipL1 p₁ B₁) (h₂ : ipL1 p₂ B₂) :
    ipL1 (p₁ * p₂) (B₁ * B₂) := by
  rcases h₁ with ⟨q₁, rfl, b₁⟩; rcases h₂ with ⟨q₂, rfl, b₂⟩
  refine ⟨q₁ * q₂, by simp only [Polynomial.map_mul], ?_⟩
  let N := q₁.natDegree + q₂.natDegree + 1
  have hs1 : q₁.support ⊆ Finset.range N := fun i hi =>
    Finset.mem_range.2 (by have := Polynomial.le_natDegree_of_mem_supp i hi; omega)
  have hs2 : q₂.support ⊆ Finset.range N := fun i hi =>
    Finset.mem_range.2 (by have := Polynomial.le_natDegree_of_mem_supp i hi; omega)
  have hsm : (q₁ * q₂).support ⊆ Finset.range N := fun i hi => Finset.mem_range.2 (by
    have := le_trans (Polynomial.le_natDegree_of_mem_supp i hi) Polynomial.natDegree_mul_le; omega)
  calc zL1 (q₁ * q₂) ≤ ∑ k ∈ Finset.range N, ((q₁ * q₂).coeff k).natAbs :=
        Finset.sum_le_sum_of_subset hsm
    _ ≤ ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range (k + 1),
          (q₁.coeff i).natAbs * (q₂.coeff (k - i)).natAbs :=
        Finset.sum_le_sum fun k _ => by
          rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
          have : ∀ (t : Finset ℕ) (g : ℕ → ℤ),
              (∑ x ∈ t, g x).natAbs ≤ ∑ x ∈ t, (g x).natAbs := fun t g =>
            Finset.induction_on t (by simp only [Finset.sum_empty, Int.natAbs_zero,
              Std.le_refl]) fun a u ha ih => by
              rw [Finset.sum_insert ha, Finset.sum_insert ha]
              exact le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
          exact le_trans (this _ _) (Finset.sum_le_sum fun _ _ => by rw [Int.natAbs_mul])
    _ ≤ (∑ i ∈ Finset.range N, (q₁.coeff i).natAbs) *
          (∑ j ∈ Finset.range N, (q₂.coeff j).natAbs) := by
        rw [Finset.sum_sigma', Finset.sum_mul_sum, ← Finset.sum_product']
        refine le_trans (le_of_eq (Finset.sum_bij (fun (x : Σ _ : ℕ, ℕ) _ => (x.2, x.1 - x.2))
          (fun ⟨k, a⟩ hx => by
            rcases Finset.mem_sigma.1 hx with ⟨hk, ha⟩
            have := Finset.mem_range.1 hk; have := Finset.mem_range.1 ha
            exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
              Finset.mem_range.2 (by omega)⟩, by omega⟩)
          (fun ⟨k₁, a₁⟩ h₁ ⟨k₂, a₂⟩ h₂ he => by
            dsimp only at he; rcases Prod.mk.inj he with ⟨he1, he2⟩
            have h1' : a₁ < k₁ + 1 := Finset.mem_range.1 (Finset.mem_sigma.1 h₁).2
            have h2' : a₂ < k₂ + 1 := Finset.mem_range.1 (Finset.mem_sigma.1 h₂).2
            obtain rfl : a₁ = a₂ := he1
            obtain rfl : k₁ = k₂ := by omega
            rfl)
          (fun ⟨a, b⟩ hx => by
            simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx
            exact ⟨⟨a + b, a⟩, Finset.mem_sigma.2 ⟨Finset.mem_range.2 hx.2,
              Finset.mem_range.2 (show a < a + b + 1 by omega)⟩,
              by simp only [add_tsub_cancel_left]⟩)
          (fun _ _ => rfl)))
          (Finset.sum_le_sum_of_subset (Finset.filter_subset (fun p : ℕ × ℕ => p.1 + p.2 < N) _))
    _ = zL1 q₁ * zL1 q₂ := by rw [← zL1_le q₁ _ hs1, ← zL1_le q₂ _ hs2]
    _ ≤ B₁ * B₂ := Nat.mul_le_mul b₁ b₂
private lemma ip_pow {p B} (h : ipL1 p B) : ∀ k, ipL1 (p ^ k) (B ^ k)
  | 0 => ip_one | k + 1 => by rw [pow_succ, pow_succ]; exact ip_mul (ip_pow h k) h
private lemma ip_sum {ι} (s : Finset ι) (f : ι → Polynomial ℚ) (b : ι → ℕ)
    (hf : ∀ i ∈ s, ipL1 (f i) (b i)) : ipL1 (∑ i ∈ s, f i) (∑ i ∈ s, b i) := by
  revert hf; refine Finset.cons_induction_on s (fun _ => ip_zero) fun a t _ ih hf => ?_
  rw [Finset.sum_cons, Finset.sum_cons]
  exact ip_add (hf a (Finset.mem_cons_self a t))
    (ih fun x hx => hf x (Finset.mem_cons_of_mem hx))
private lemma ip_foldr : ∀ (cs : List ℤ) (B : ℕ),
    cs.foldr (fun c s => c.natAbs + s) 0 ≤ B →
    ipL1 (cs.foldr (fun c acc => Polynomial.C (c : ℚ) + Polynomial.X * acc) 0) B
  | [], _, _ => ip_mono ip_zero (Nat.zero_le _)
  | c :: cs, B, h => ip_mono (ip_add (ip_C c)
      (ip_mono (ip_mul ip_X (ip_foldr cs _ (le_refl _))) (by rw [one_mul]))) h
private lemma ip_eq_zero {p B M m} (hp : ipL1 p B) (hlt : B < M ^ m)
    (hev : ∀ r < m, p.eval ((M + r : ℕ) : ℚ) = 0) : p = 0 := by
  rcases hp with ⟨q, rfl, hb⟩
  have hfac : ∀ k ≤ m, ∃ s : Polynomial ℤ,
      q = s * ∏ r ∈ Finset.range k, (Polynomial.X - Polynomial.C ((M + r : ℕ) : ℤ)) := by
    intro k; induction k with
    | zero => intro _; exact ⟨q, by rw [Finset.prod_range_zero, mul_one]⟩
    | succ k ih =>
      intro hk; rcases ih (Nat.le_of_succ_le hk) with ⟨s, hs⟩
      have hqe : q.eval ((M + k : ℕ) : ℤ) = 0 := by
        have h0 : ((q.eval ((M + k : ℕ) : ℤ) : ℤ) : ℚ) = 0 := by
          simpa only [Polynomial.eval_natCast_map, eq_intCast] using hev k hk
        exact Int.cast_injective (h0.trans Int.cast_zero.symm)
      rw [hs, Polynomial.eval_mul, Polynomial.eval_prod] at hqe
      have hp0 : (∏ r ∈ Finset.range k,
          (Polynomial.X - Polynomial.C ((M + r : ℕ) : ℤ)).eval ((M + k : ℕ) : ℤ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun r hr => by
          have hrk := Finset.mem_range.1 hr
          rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          intro he; have := Nat.cast_injective (R := ℤ) (sub_eq_zero.1 he); omega
      rcases Polynomial.dvd_iff_isRoot.2 ((mul_eq_zero.1 hqe).resolve_right hp0) with ⟨t, ht⟩
      exact ⟨t, by rw [hs, ht, Finset.prod_range_succ]; ring1⟩
  rcases hfac m (le_refl m) with ⟨s, hs⟩
  let P : Polynomial ℤ := ∏ r ∈ Finset.range m, (Polynomial.X - Polynomial.C ((M + r : ℕ) : ℤ))
  have hp0_ge : M ^ m ≤ (P.coeff 0).natAbs := by
    have hpc : ∀ k, ((∏ r ∈ Finset.range k,
        (Polynomial.X - Polynomial.C ((M + r : ℕ) : ℤ))).coeff 0).natAbs =
        ∏ r ∈ Finset.range k, (M + r) := fun k => by
      induction k with
      | zero => rw [Finset.prod_range_zero, Finset.prod_range_zero, Polynomial.coeff_one_zero]; rfl
      | succ k ih =>
        rw [Finset.prod_range_succ, Polynomial.mul_coeff_zero, Int.natAbs_mul, ih,
          Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero,
          zero_sub, Int.natAbs_neg, Int.natAbs_natCast, Finset.prod_range_succ]
    dsimp only [P]; rw [hpc m]
    have hpl : ∀ k, M ^ k ≤ ∏ r ∈ Finset.range k, (M + r) := fun k => by
      induction k with
      | zero => exact le_refl 1
      | succ k ih =>
        rw [pow_succ, Finset.prod_range_succ]; exact Nat.mul_le_mul ih (Nat.le_add_right M k)
    exact hpl m
  have hs0 : ∀ i, s.coeff i = 0 := fun i => by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      have hqi : q.coeff i = s.coeff i * P.coeff 0 := by
        rw [hs]; change (s * P).coeff i = _
        rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          Finset.sum_range_succ, Nat.sub_self, Finset.sum_eq_zero fun j hj => by
            rw [ih j (Finset.mem_range.1 hj), zero_mul], zero_add]
      have hca : (q.coeff i).natAbs < M ^ m := lt_of_le_of_lt
        (by by_cases hi : i ∈ q.support
            · exact Finset.single_le_sum (f := fun j => (q.coeff j).natAbs)
                (fun _ _ => Nat.zero_le _) hi
            · rw [Polynomial.notMem_support_iff.1 hi]; exact Nat.zero_le _)
        (lt_of_le_of_lt hb hlt)
      rw [hqi, Int.natAbs_mul] at hca
      rcases eq_or_ne (s.coeff i) 0 with h0 | h0
      · exact h0
      · exfalso
        have h1 : 1 ≤ (s.coeff i).natAbs := Int.natAbs_pos.2 h0
        have h2 : M ^ m ≤ (s.coeff i).natAbs * (P.coeff 0).natAbs :=
          le_trans (by rw [one_mul]; exact hp0_ge) (Nat.mul_le_mul h1 (le_refl _))
        omega
  have hse : s = 0 := Polynomial.ext fun i => by rw [hs0 i, Polynomial.coeff_zero]
  rw [hs, hse, zero_mul, Polynomial.map_zero]


/-! Packed integral-polynomial arithmetic. The only trusted input to the
certificate is the moment system above. All multipliers and all coefficients
can come from arbitrary integer computations: we independently check the
signed-digit bounds, the polynomial identities and the nonzero top terms. -/

private def rad : ℕ := 2 ^ 1345
private def ev (v : List ℤ) := v.foldr (fun z y => z + (rad : ℤ)*y) 0
private def normC (c : List ℤ) : ℕ := c.foldr (fun z v => z.natAbs + v) 0
private def allN (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => allN f n && f n


/-- Simultaneous signed coefficient check. In each rad slot we reserve
the high bits as a guard; the bias puts both signs in the low 1185 bits. -/
private def bias : ℕ := 2 ^ 1184
private def off : ℕ → ℕ
  | 0 => 0
  | k+1 => bias + rad * off k
private def guards : ℕ → ℕ
  | 0 => 0
  | k+1 => (rad - 2^1185) ||| (guards k <<< 1345)
private def clean (k : ℕ) (z : ℤ) : Bool :=
  let v := z + (off k : ℤ)
  decide (0 ≤ v) && decide (v.toNat < rad^k) && decide (v.toNat &&& guards k = 0)
private def unpack : ℕ → ℕ → List ℤ
  | 0, _ => []
  | k+1, y => (((y % rad : ℕ) : ℤ) - bias) :: unpack k (y / rad)


set_option maxRecDepth 5000 in
private lemma guards_ok (k y : ℕ) (h : y &&& guards (k+1) = 0) :
    y % rad < 2 ^ 1185 ∧ (y / rad) &&& guards k = 0 := by
  rw [guards, Nat.and_or_distrib_left, Nat.or_eq_zero_iff] at h
  constructor
  · have eq : y % rad = y % 2 ^ 1185 := by
      have hm : (rad - 2^1185) ||| (2^1185 - 1) = 2^1345 - 1 := by decide +kernel
      calc
        y % rad = y &&& ((rad - 2^1185) ||| (2^1185 - 1)) := by
          rw [hm, Nat.and_two_pow_sub_one_eq_mod]; rfl
        _ = y % 2^1185 := by
          rw [Nat.and_or_distrib_left, h.1, Nat.zero_or]
          exact Nat.and_two_pow_sub_one_eq_mod y 1185
    rw [eq]
    exact Nat.mod_lt _ (by positivity)
  · have ht := congrArg (· >>> 1345) h.2
    rw [Nat.shiftRight_and_distrib, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.shiftLeft_eq, Nat.mul_div_cancel _ (by positivity), show (0 : ℕ) >>> 1345 = 0 by rfl] at ht
    exact ht

set_option maxRecDepth 5000 in
private lemma unpack_ok (k y : ℕ) (hlt : y < rad ^ k) (hm : y &&& guards k = 0) :
    normC (unpack k y) ≤ k * bias ∧ ev (unpack k y) = (y : ℤ) - off k := by
  induction k generalizing y with
  | zero =>
    rw [pow_zero] at hlt
    have : y = 0 := by omega
    subst y
    rw [Nat.zero_mul]
    exact ⟨le_rfl, by change (0 : ℤ) = 0 - (0 : ℤ); simp⟩
  | succ k ih =>
    obtain ⟨hl, hh⟩ := guards_ok k y hm
    have hp : 0 < rad := by decide +kernel
    rw [pow_succ] at hlt
    obtain ⟨hn, he⟩ := ih (y/rad) ((Nat.div_lt_iff_lt_mul hp).2 hlt) hh
    rw [unpack]
    constructor
    · change (((y % rad : ℕ) : ℤ) - bias).natAbs + normC (unpack k (y/rad)) ≤ _
      have hbi : (2 : ℕ)^1185 = 2 * bias := by decide +kernel
      rw [hbi] at hl
      rw [Nat.succ_mul]
      omega
    · change ((y % rad : ℕ) : ℤ) - bias + (rad : ℤ) * ev (unpack k (y/rad)) = _
      rw [he, off, Nat.cast_add, Nat.cast_mul]
      have hdiv := congrArg (Nat.cast : ℕ → ℤ) (Nat.mod_add_div y rad)
      rw [Nat.cast_add, Nat.cast_mul] at hdiv
      linear_combination hdiv


private lemma allN_ok {f : ℕ → Bool} {n : ℕ} (h : allN f n = true) :
    ∀ k < n, f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    rw [allN, Bool.and_eq_true] at h
    intro k hk
    by_cases e : k = n
    · exact e.symm ▸ h.2
    · exact ih h.1 k (by omega)


private noncomputable def poly (cs : List ℤ) : Polynomial ℚ :=
  cs.foldr (fun z p => Polynomial.C (z : ℚ) + Polynomial.X * p) 0

private lemma ev_poly (cs : List ℤ) : (poly cs).eval (rad : ℚ) = (ev cs : ℚ) := by
  induction cs with
  | nil => change (0 : Polynomial ℚ).eval (rad : ℚ) = ((0 : ℤ) : ℚ)
           rw [Polynomial.eval_zero, Int.cast_zero]
  | cons c cs ih =>
    change (Polynomial.C (c : ℚ) + Polynomial.X * poly cs).eval (rad : ℚ) =
      ((c + (rad : ℤ) * ev cs : ℤ) : ℚ)
    rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, ih,
      Int.cast_add, Int.cast_mul, Int.cast_natCast]

private lemma deg_poly (cs : List ℤ) : (poly cs).natDegree ≤ cs.length - 1 := by
  induction cs with
  | nil => simp [poly]
  | cons c cs ih =>
    cases cs with
    | nil => simp [poly]
    | cons d ds =>
      change (Polynomial.C (c : ℚ) + Polynomial.X * poly (d :: ds)).natDegree ≤ _
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
      · simp
      · refine le_trans Polynomial.natDegree_mul_le ?_
        rw [Polynomial.natDegree_X]
        simp only [List.length_cons] at ih ⊢
        omega


private structure Tile where
  pl : Polynomial ℚ
  wt : ℕ
  z : ℤ
  hw : ipL1 pl wt
  hz : pl.eval (rad : ℚ) = (z : ℚ)

private noncomputable def lit (b : ℤ) : Tile :=
  ⟨Polynomial.C (b : ℚ), b.natAbs, b, ip_C b, Polynomial.eval_C⟩
private noncomputable def argT : Tile :=
  ⟨Polynomial.X, 1, (rad : ℤ), ip_X, by rw [Polynomial.eval_X, Int.cast_natCast]⟩
private noncomputable instance : Add Tile where
  add a b := ⟨a.pl + b.pl, a.wt + b.wt, a.z + b.z, ip_add a.hw b.hw, by
    rw [Polynomial.eval_add, a.hz, b.hz, Int.cast_add]⟩
private noncomputable instance : Sub Tile where
  sub a b := ⟨a.pl - b.pl, a.wt + b.wt, a.z - b.z, ip_sub a.hw b.hw, by
    rw [Polynomial.eval_sub, a.hz, b.hz, Int.cast_sub]⟩
private noncomputable instance : Mul Tile where
  mul a b := ⟨a.pl * b.pl, a.wt * b.wt, a.z * b.z, ip_mul a.hw b.hw, by
    rw [Polynomial.eval_mul, a.hz, b.hz, Int.cast_mul]⟩
private noncomputable instance : Pow Tile ℕ where
  pow a n := ⟨a.pl ^ n, a.wt ^ n, a.z ^ n, ip_pow a.hw n, by
    rw [Polynomial.eval_pow, a.hz, Int.cast_pow]⟩

private noncomputable def total (f : ℕ → Tile) : ℕ → Tile
  | 0 => lit 0
  | i+1 => total f i + f i

private lemma pl_add (a b : Tile) : (a + b).pl = a.pl + b.pl := rfl
private lemma pl_sub (a b : Tile) : (a - b).pl = a.pl - b.pl := rfl
private lemma pl_mul (a b : Tile) : (a * b).pl = a.pl * b.pl := rfl
private lemma pl_pow (a : Tile) (n : ℕ) : (a ^ n).pl = a.pl ^ n := rfl
private lemma pl_lit (z : ℤ) : (lit z).pl = Polynomial.C (z : ℚ) := rfl
private lemma pl_arg : argT.pl = Polynomial.X := rfl
private lemma pl_total (f : ℕ → Tile) (n : ℕ) :
    (total f n).pl = ∑ k : Fin n, (f k.val).pl := by
  rw [Fin.sum_univ_eq_sum_range fun k => (f k).pl]
  induction n with
  | zero => rw [total, pl_lit, Int.cast_zero, map_zero, Finset.sum_range_zero]
  | succ n ih => rw [total, pl_add, ih, Finset.sum_range_succ]

private noncomputable def matchesT (a b : Tile) : Bool :=
  decide (a.wt + b.wt < rad) && decide (a.z = b.z)

private lemma checked {a b : Tile} (h : matchesT a b = true) : a.pl = b.pl := by
  simp only [matchesT, Bool.and_eq_true, decide_eq_true_eq] at h
  apply sub_eq_zero.mp
  apply ip_eq_zero (M := rad) (m := 1) (ip_sub a.hw b.hw) (by rw [pow_one]; exact h.1)
  intro k hk
  have : k = 0 := by omega
  rw [this, Nat.add_zero, Polynomial.eval_sub, a.hz, b.hz, h.2, sub_self]

private lemma nonzero {a : Tile} (h : a.z ≠ 0) : a.pl ≠ 0 := by
  intro e
  have hh := a.hz
  rw [e, Polynomial.eval_zero] at hh
  exact h (Int.cast_injective (α := ℚ) (hh.symm.trans Int.cast_zero.symm))

/- If the simultaneous bounds fail, substitute the zero polynomial. -/
set_option maxRecDepth 5000 in
private noncomputable def pack (k : ℕ) (z : ℤ) : Tile :=
  if h : clean k z = true then
    let cs := unpack k ((z + (off k : ℤ)).toNat)
    ⟨poly cs, k * bias, z, by
      simp only [clean, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ip_foldr _ _ (unpack_ok k _ h.1.2 h.2).1,
      by
        simp only [clean, Bool.and_eq_true, decide_eq_true_eq] at h
        have h' := (unpack_ok k _ h.1.2 h.2).2
        rw [Int.toNat_of_nonneg h.1.1, add_sub_cancel_right] at h'
        rw [ev_poly, h']⟩
  else lit 0

private lemma unpack_length (k n : ℕ) : (unpack k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [unpack, List.length_cons, ih]

set_option maxRecDepth 5000 in
private lemma pack_degree (k : ℕ) (z : ℤ) : (pack k z).pl.natDegree ≤ k - 1 := by
  unfold pack
  split
  · exact (deg_poly _).trans (by rw [unpack_length])
  · rw [pl_lit]; simp

private def a0s : List (List ℤ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, -420, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, -420, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -420, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, -420, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 215040, 0, -80640, 26880, -2940, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, -1680, -2940, 0, 0, 0, -420, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, -5040, -2100, 0, 0, 0, -840, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -8400, -1260, 0, 0, 0, -1260, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, -11760, -420, 0, 0, 0, -1680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, -2520, -1890, 0, 0, -840, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -5040, -1260, 0, 0, -1260, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, -7560, -630, 0, 0, -1680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, -10080, 0, 0, 0, -2100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3360, -1400, 0, 0, -1260, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5600, -840, 0, 0, -1680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -7840, -280, 0, 0, -2100, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4200, -1050, 0, -1680, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6300, -525, 0, -2100, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -8400, 0, 0, -2520, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5040, -756, 0, -2100, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -7056, -252, 0, -2520, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5880, -490, -2520, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -7840, 0, -2940, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -6720, -240, -2940, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -7560, -3360]]
private def a0 (i k : ℕ) : ℤ := ((a0s.getD i []).getD k 0)
private def a1s : List (List ℤ) := [[0, -60480, -105840, 0, 0, 0, -15120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-1680, 0, 11760, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 13440, 31920, 6300, 0, 0, 5040, 5040, 0, 0, 420, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 60480, 35280, 2520, 0, 0, 25200, 6720, 0, 0, 2520, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 134400, 25200, 420, 0, 0, 58800, 5040, 0, 0, 6300, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [430080, 1720320, 1075200, -268800, 268800, 0, 1290240, -1128960, 295680, 80640, 215040, -483840, 201600, -11760, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, -11760, -8820, 0, 0, -2940, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, -6720, -28560, -4200, 0, -1680, -4200, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -40320, -31920, -1260, 0, -10080, -3780, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, -100800, -21840, 0, 0, -25200, -1680, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -7560, -3150, 0, 0, -1890, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3360, -14280, -1260, 0, -840, -2100, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -20160, -14280, -210, 0, -5040, -1470, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -50400, -7560, 0, 0, -12600, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5600, -1400, 0, -1400, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2240, -8960, -420, -560, -1260, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -13440, -7840, 0, -3360, -560, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4200, -630, 0, -1050, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1680, -5880, -105, -420, -735, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -10080, -4200, 0, -2520, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3024, -252, -756, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1344, -3696, -336, -336, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1960, -70, -490, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1120, -1960, -280, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -960, -240], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
private def a1 (i k : ℕ) : ℤ := ((a1s.getD i []).getD k 0)
private def tabH : List (List (List ℤ)) := [[[0, 256], [0], [4608, 1152], [-1920, -160], [96, -12], [24, 3], [0], [576, 288], [-480, -160], [84, 21], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0]], [[0, -1536], [-7168, -3584], [-4352, -5120], [2112, 960], [208, -40], [-88, -4], [-5376, -2688], [13344, 1632], [-5184, -216], [546], [-896, -448], [3024, 1008], [-1680, -420], [245, 49], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0]], [[0, -1028096, 155648, 36864], [24514560, 13776896, 931840, 86016], [-68825088, -11186176, 475136, 122880], [15613440, 1243904, -185600, -23040], [555264, 116416, 20864, 960], [-135024, -18008, 184, 96], [22751232, 15977472, 2429952, 64512], [-53654016, -20864256, -1290240, -39168], [14322048, 4233536, 168256, 5184], [19488], [7203840, 6125056, 1433600, 86016], [-17708544, -11370240, -1763328, -43008], [5406912, 2873696, 351232, 5376], [-47040], [987840, 992544, 305760, 28224], [-2638944, -2359056, -604464, -42336], [837900, 696290, 156310, 8820], [56448, 61152, 21168, 2352], [-176400, -182280, -58800, -5880], [61740, 61740, 18865, 1715], [0], [0], [0], [0], [0], [0]], [[0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [18], [8, 1]]]
private def tabY : List (List (List ℤ)) := [[[28672, 17920, 1792], [21504, 10752], [129024, 80640, 8064], [-25984, -15232, -1120], [1344, 504, -84], [84, 84, 21], [0], [32256, 20160, 2016], [-17920, -11200, -1120], [2352, 1470, 147], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0]], [[-172032, -107520, -10752], [-329728, -215040, -25088], [-573440, -358400, -35840], [80640, 53760, 6720], [4480, 1680, -280], [-1288, -700, -28], [-301056, -188160, -18816], [182784, 114240, 11424], [-24192, -15120, -1512], [0], [-50176, -31360, -3136], [112896, 70560, 7056], [-47040, -29400, -2940], [5488, 3430, 343], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0]], [[-93585408, -32800768, 14336000, 4186112, 258048], [202768384, 413880320, 109770752, 11683840, 602112], [-1233584128, -701947904, -20185088, 12916736, 860160], [591790080, 247335424, 9184000, -2557184, -161280], [-88883200, -29593088, -723968, 154112, 6720], [792064, 266000, -58408, 4648, 672], [1100660736, 909490176, 214502400, 18364416, 451584], [-1177645056, -866084352, -159274752, -10870272, -274176], [320861184, 222414976, 34307392, 1730176, 36288], [-23444736, -15556128, -2029776, -56448], [402612224, 386907136, 119343616, 14475776, 602112], [-564480000, -492791040, -127591296, -11760000, -301056], [139313664, 116248384, 27545056, 2199904, 37632], [-3731840, -2990960, -644840, -41160], [56899584, 64012032, 24498432, 3753792, 197568], [-104315904, -114194304, -41884416, -6025824, -296352], [25683840, 27577200, 9796080, 1337700, 61740], [3161088, 3819648, 1613472, 279888, 16464], [-7902720, -9549120, -4033680, -699720, -41160], [2304960, 2785160, 1176490, 204085, 12005], [0], [0], [0], [0], [0], [0]], [[0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [0], [112, 70, 7]]]
private def tabC : List (List (List ℤ)) := [[[-120, -180, -60], [-48, -72, -24], [0], [0]], [[-400, -600, -200], [-160, -240, -80], [0], [0]], [[-8340736, -9219200, -854528, 28736, 4800], [110080, 272640, 161024, -2304, -768], [-896, -1008, -112], [0]], [[0], [0], [0], [0]]]

private noncomputable def horner (t : Tile) (a : List ℤ) : Tile :=
  a.foldr (fun c y => lit c + t * y) (lit 0)
private noncomputable def rowT (m : List (List (List ℤ))) (t : Tile) (j i : ℕ) : Tile :=
  horner t ((m.getD j []).getD i [])
private noncomputable def invH (t : Tile) := rowT tabH t
private noncomputable def invY := rowT tabY argT
private noncomputable def invC := rowT tabC argT
private noncomputable def invD := lit 7 * (argT + lit 2) * (argT + lit 8)

/-- Skip zero entries of a sparse column when computing a polynomial dot product. -/
private noncomputable def sparse (u : ℕ → Tile) (a : ℕ → ℤ) : ℕ → Tile
  | 0 => lit 0
  | k+1 =>
      if a k = 0 then sparse u a k else sparse u a k + u k * lit (a k)
private lemma pl_sparse (u : ℕ → Tile) (a : ℕ → ℤ) (n : ℕ) :
    (sparse u a n).pl = (total (fun k => u k * lit (a k)) n).pl := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [sparse, total, pl_add]
    split
    · rename_i hz
      rw [ih, pl_mul, hz, pl_lit, Int.cast_zero, map_zero, mul_zero, add_zero]
    · rw [pl_add, ih]
private noncomputable def prodT (u : ℕ → Tile) (a : ℕ → ℕ → ℤ) (i : ℕ) : Tile :=
  sparse u (fun k => a k i) 26
private lemma pl_prod (u : ℕ → Tile) (a : ℕ → ℕ → ℤ) (i : ℕ) :
    (prodT u a i).pl = (total (fun k => u k * lit (a k i)) 26).pl :=
  pl_sparse u (fun k => a k i) 26
private noncomputable def linH (t : Tile) (u : ℕ → Tile) (i : ℕ) : Tile :=
  total (fun k => u k * invH t k i) 4
private noncomputable def verifyH (j : ℕ) : Bool :=
  let t := argT + lit 1
  matchesT (invH (lit 0) j 0) (lit 0) &&
  allN (fun i =>
    matchesT (lit 420 * t * invY j i - prodT (invY j) a0 i)
      (lit 420 * invD * invH t j i) &&
    matchesT (t * prodT (invY j) a1 i)
      (lit 420 * linH argT (invC j) i)) 26

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem H_ok : allN verifyH 4 = true := by decide +kernel

/-! Arithmetic for the witness generator. We work modulo 65537^13632
at the radix 2^1345. A Newton lift inverts the pivots, and elimination
on 22 shifted rows and the four invariant rows recovers the first
22 recurrence coefficients from the last. -/

private def modF : ℕ := 65537^13632
private def inverse (a : ℕ) : ℕ → ℕ
  | 0 => ((a % 65537)^65535) % 65537
  | k+1 =>
      let m := 65537^(min 13632 (2^(k+1)))
      let b := inverse a k
      b * (m + 2 - (a % m) * b % m) % m

private def piv (z : ℕ) := inverse (420*(rad+z)) 14

private def step (j : ℕ) (v : List ℕ) : List ℕ :=
  let x := rad + j
  let y25 := (x * v.getD 25 0 + 0) % modF * piv (j+8) % modF
  let y24 := (x * v.getD 24 0 + (7560 * (modF - y25))) % modF * piv (j+7) % modF
  let y23 := (x * v.getD 23 0 + (240 * (modF - y24))) % modF * piv (j+7) % modF
  let y22 := (x * v.getD 22 0 + (6720 * (modF - y24))) % modF * piv (j+6) % modF
  let y21 := (x * v.getD 21 0 + (490 * (modF - y22) + 7840 * (modF - y23))) % modF * piv (j+6) % modF
  let y20 := (x * v.getD 20 0 + (5880 * (modF - y22))) % modF * piv (j+5) % modF
  let y19 := (x * v.getD 19 0 + (252 * (modF - y21))) % modF * piv (j+6) % modF
  let y18 := (x * v.getD 18 0 + (756 * (modF - y20) + 7056 * (modF - y21))) % modF * piv (j+5) % modF
  let y17 := (x * v.getD 17 0 + (5040 * (modF - y20))) % modF * piv (j+4) % modF
  let y16 := (x * v.getD 16 0 + (525 * (modF - y18) + 8400 * (modF - y19))) % modF * piv (j+5) % modF
  let y15 := (x * v.getD 15 0 + (1050 * (modF - y17) + 6300 * (modF - y18))) % modF * piv (j+4) % modF
  let y14 := (x * v.getD 14 0 + (4200 * (modF - y17))) % modF * piv (j+3) % modF
  let y13 := (x * v.getD 13 0 + (280 * (modF - y16))) % modF * piv (j+5) % modF
  let y12 := (x * v.getD 12 0 + (840 * (modF - y15) + 7840 * (modF - y16))) % modF * piv (j+4) % modF
  let y11 := (x * v.getD 11 0 + (1400 * (modF - y14) + 5600 * (modF - y15))) % modF * piv (j+3) % modF
  let y10 := (x * v.getD 10 0 + (3360 * (modF - y14))) % modF * piv (j+2) % modF
  let y9 := (x * v.getD 9 0 + (630 * (modF - y12) + 10080 * (modF - y13))) % modF * piv (j+4) % modF
  let y8 := (x * v.getD 8 0 + (1260 * (modF - y11) + 7560 * (modF - y12))) % modF * piv (j+3) % modF
  let y7 := (x * v.getD 7 0 + (1890 * (modF - y10) + 5040 * (modF - y11))) % modF * piv (j+2) % modF
  let y6 := (x * v.getD 6 0 + (2520 * (modF - y10))) % modF * piv (j+1) % modF
  let y5 := (x * v.getD 5 0 + (420 * (modF - y9))) % modF * piv (j+7) % modF
  let y4 := (x * v.getD 4 0 + (26880 * y5 + 1260 * (modF - y8) + 11760 * (modF - y9))) % modF * piv (j+1) % modF
  let y3 := (x * v.getD 3 0 + (80640 * (modF - y5) + 2100 * (modF - y7) + 8400 * (modF - y8))) % modF * piv (j+1) % modF
  let y2 := (x * v.getD 2 0 + (2940 * (modF - y6) + 5040 * (modF - y7))) % modF * piv (j+1) % modF
  let y1 := (x * v.getD 1 0 + (215040 * y5 + 1680 * (modF - y6))) % modF * piv (j+1) % modF
  let y0 := (x * v.getD 0 0 + 0) % modF * piv (j+0) % modF
  [(1680 * (modF - y1) + 430080 * y5) % modF,
  (60480 * (modF - y0) + 13440 * y2 + 1720320 * y5) % modF,
  (105840 * (modF - y0) + 11760 * y1 + 31920 * y2 + 60480 * y3 + 1075200 * y5) % modF,
  (6300 * y2 + 35280 * y3 + 134400 * y4 + 268800 * (modF - y5)) % modF,
  (2520 * y3 + 25200 * y4 + 268800 * y5) % modF,
  (420 * y4) % modF,
  (15120 * (modF - y0) + 5040 * y2 + 1290240 * y5 + 11760 * (modF - y6) + 6720 * (modF - y7)) % modF,
  (5040 * y2 + 25200 * y3 + 1128960 * (modF - y5) + 8820 * (modF - y6) + 28560 * (modF - y7) + 40320 * (modF - y8)) % modF,
  (6720 * y3 + 58800 * y4 + 295680 * y5 + 4200 * (modF - y7) + 31920 * (modF - y8) + 100800 * (modF - y9)) % modF,
  (5040 * y4 + 80640 * y5 + 1260 * (modF - y8) + 21840 * (modF - y9)) % modF,
  (420 * y2 + 215040 * y5 + 2940 * (modF - y6) + 1680 * (modF - y7) + 7560 * (modF - y10) + 3360 * (modF - y11)) % modF,
  (2520 * y3 + 483840 * (modF - y5) + 4200 * (modF - y7) + 10080 * (modF - y8) + 3150 * (modF - y10) + 14280 * (modF - y11) + 20160 * (modF - y12)) % modF,
  (6300 * y4 + 201600 * y5 + 3780 * (modF - y8) + 25200 * (modF - y9) + 1260 * (modF - y11) + 14280 * (modF - y12) + 50400 * (modF - y13)) % modF,
  (11760 * (modF - y5) + 1680 * (modF - y9) + 210 * (modF - y12) + 7560 * (modF - y13)) % modF,
  (1890 * (modF - y10) + 840 * (modF - y11) + 5600 * (modF - y14) + 2240 * (modF - y15)) % modF,
  (2100 * (modF - y11) + 5040 * (modF - y12) + 1400 * (modF - y14) + 8960 * (modF - y15) + 13440 * (modF - y16)) % modF,
  (1470 * (modF - y12) + 12600 * (modF - y13) + 420 * (modF - y15) + 7840 * (modF - y16)) % modF,
  (1400 * (modF - y14) + 560 * (modF - y15) + 4200 * (modF - y17) + 1680 * (modF - y18)) % modF,
  (1260 * (modF - y15) + 3360 * (modF - y16) + 630 * (modF - y17) + 5880 * (modF - y18) + 10080 * (modF - y19)) % modF,
  (560 * (modF - y16) + 105 * (modF - y18) + 4200 * (modF - y19)) % modF,
  (1050 * (modF - y17) + 420 * (modF - y18) + 3024 * (modF - y20) + 1344 * (modF - y21)) % modF,
  (735 * (modF - y18) + 2520 * (modF - y19) + 252 * (modF - y20) + 3696 * (modF - y21)) % modF,
  (756 * (modF - y20) + 336 * (modF - y21) + 1960 * (modF - y22) + 1120 * (modF - y23)) % modF,
  (336 * (modF - y21) + 70 * (modF - y22) + 1960 * (modF - y23)) % modF,
  (490 * (modF - y22) + 280 * (modF - y23) + 960 * (modF - y24)) % modF,
  (240 * (modF - y24)) % modF]

private def propVec : ℕ → List ℕ → List ℕ
  | 0, v => v
  | k+1, v => propVec k (step (k+1) v)
private def vrow (k : ℕ) := propVec k [1]

private def h0 : List ℕ := [(256*(rad : ℤ) : ℤ).emod modF |>.toNat,0,(1152*(rad : ℤ) + 4608 : ℤ).emod modF |>.toNat,(-160*(rad : ℤ) - 1920 : ℤ).emod modF |>.toNat,(96 - 12*(rad : ℤ) : ℤ).emod modF |>.toNat,(3*(rad : ℤ) + 24 : ℤ).emod modF |>.toNat,0,(288*(rad : ℤ) + 576 : ℤ).emod modF |>.toNat,(-160*(rad : ℤ) - 480 : ℤ).emod modF |>.toNat,(21*(rad : ℤ) + 84 : ℤ).emod modF |>.toNat,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
private def h1 : List ℕ := [(-1536*(rad : ℤ) : ℤ).emod modF |>.toNat,(-3584*(rad : ℤ) - 7168 : ℤ).emod modF |>.toNat,(-5120*(rad : ℤ) - 4352 : ℤ).emod modF |>.toNat,(960*(rad : ℤ) + 2112 : ℤ).emod modF |>.toNat,(208 - 40*(rad : ℤ) : ℤ).emod modF |>.toNat,(-4*(rad : ℤ) - 88 : ℤ).emod modF |>.toNat,(-2688*(rad : ℤ) - 5376 : ℤ).emod modF |>.toNat,(1632*(rad : ℤ) + 13344 : ℤ).emod modF |>.toNat,(-216*(rad : ℤ) - 5184 : ℤ).emod modF |>.toNat,546,(-448*(rad : ℤ) - 896 : ℤ).emod modF |>.toNat,(1008*(rad : ℤ) + 3024 : ℤ).emod modF |>.toNat,(-420*(rad : ℤ) - 1680 : ℤ).emod modF |>.toNat,(49*(rad : ℤ) + 245 : ℤ).emod modF |>.toNat,0,0,0,0,0,0,0,0,0,0,0,0]
private def h2 : List ℕ := [(36864*(rad : ℤ)^3 + 155648*(rad : ℤ)^2 - 1028096*(rad : ℤ) : ℤ).emod modF |>.toNat,(86016*(rad : ℤ)^3 + 931840*(rad : ℤ)^2 + 13776896*(rad : ℤ) + 24514560 : ℤ).emod modF |>.toNat,(122880*(rad : ℤ)^3 + 475136*(rad : ℤ)^2 - 11186176*(rad : ℤ) - 68825088 : ℤ).emod modF |>.toNat,(-23040*(rad : ℤ)^3 - 185600*(rad : ℤ)^2 + 1243904*(rad : ℤ) + 15613440 : ℤ).emod modF |>.toNat,(960*(rad : ℤ)^3 + 20864*(rad : ℤ)^2 + 116416*(rad : ℤ) + 555264 : ℤ).emod modF |>.toNat,(96*(rad : ℤ)^3 + 184*(rad : ℤ)^2 - 18008*(rad : ℤ) - 135024 : ℤ).emod modF |>.toNat,(64512*(rad : ℤ)^3 + 2429952*(rad : ℤ)^2 + 15977472*(rad : ℤ) + 22751232 : ℤ).emod modF |>.toNat,(-39168*(rad : ℤ)^3 - 1290240*(rad : ℤ)^2 - 20864256*(rad : ℤ) - 53654016 : ℤ).emod modF |>.toNat,(5184*(rad : ℤ)^3 + 168256*(rad : ℤ)^2 + 4233536*(rad : ℤ) + 14322048 : ℤ).emod modF |>.toNat,19488,(86016*(rad : ℤ)^3 + 1433600*(rad : ℤ)^2 + 6125056*(rad : ℤ) + 7203840 : ℤ).emod modF |>.toNat,(-43008*(rad : ℤ)^3 - 1763328*(rad : ℤ)^2 - 11370240*(rad : ℤ) - 17708544 : ℤ).emod modF |>.toNat,(5376*(rad : ℤ)^3 + 351232*(rad : ℤ)^2 + 2873696*(rad : ℤ) + 5406912 : ℤ).emod modF |>.toNat,(-47040 : ℤ).emod modF |>.toNat,(28224*(rad : ℤ)^3 + 305760*(rad : ℤ)^2 + 992544*(rad : ℤ) + 987840 : ℤ).emod modF |>.toNat,(-42336*(rad : ℤ)^3 - 604464*(rad : ℤ)^2 - 2359056*(rad : ℤ) - 2638944 : ℤ).emod modF |>.toNat,(8820*(rad : ℤ)^3 + 156310*(rad : ℤ)^2 + 696290*(rad : ℤ) + 837900 : ℤ).emod modF |>.toNat,(2352*(rad : ℤ)^3 + 21168*(rad : ℤ)^2 + 61152*(rad : ℤ) + 56448 : ℤ).emod modF |>.toNat,(-5880*(rad : ℤ)^3 - 58800*(rad : ℤ)^2 - 182280*(rad : ℤ) - 176400 : ℤ).emod modF |>.toNat,(1715*(rad : ℤ)^3 + 18865*(rad : ℤ)^2 + 61740*(rad : ℤ) + 61740 : ℤ).emod modF |>.toNat,0,0,0,0,0,0]
private def h3 : List ℕ := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,18,((rad : ℤ) + 8 : ℤ).emod modF |>.toNat]

private def lhs9 (j : ℕ) : List ℕ :=
  if j < 22 then vrow j else if j = 22 then h0 else
  if j = 23 then h1 else if j = 24 then h2 else if j = 25 then h3 else
  (vrow 22).map (fun v => modF - v)

private def elim (r : List ℕ) (pv : List ℕ) : List ℕ :=
  let h := r.headD 0
  List.zipWith (fun z k => (z + modF - (h*k)%modF) % modF) r.tail pv
private def accum : List ℕ → List ℕ → ℕ
  | z :: zs, k :: ks => z * k + accum zs ks
  | _, _ => 0
private def gauss : ℕ → List (List ℕ) → List ℕ
  | 0, _ => []
  | k+1, m =>
    let r := m.headD []
    let g := inverse (r.headD 0) 14
    let pv := r.tail.map (fun v => (v*g)%modF)
    let rest := gauss k (m.tail.map (fun a => elim a pv))
    ((pv.getD k 0 + modF - accum pv rest % modF) % modF) :: rest
private def input : List (List ℕ) :=
  (List.range 26).map (fun i => (List.range 27).map fun j => (lhs9 j).getD i 0)
private def sol : List ℕ := gauss 26 input
private def toZ (n : ℕ) : ℤ := if 2*n < modF then n else (n : ℤ) - modF


private def lead : List ℤ := [-149082158735294417357725312486644564700003749186765862102847678319114076281815391434453751983065472873681264186113420970924347349551052119342891905242317741992202571456358240180919607228552761390797981479226784352040613472253988470574020601107118700690841811755466800796840353024062458738436053401600000000000000000, -1462053716857655935069952158896074911747270731934308430105309723938436694005167690892300260987103798482478583409498005040812398735291175780469637789016070317107677726437318569862162935872018315961167637254358816906923515737096029874577939160543656347606067920807898251662238369715827676829298490081280000000000000000, -7102909121924586436410795964936370871048620059186563507879431175837108697774440458585034529981265705448996087133232175879393479328795119594252928267109708586631260613492807049409112313636236574344104509342179450352523826974385869063323334359167467217931274983834125091928989303521742636869582908817408000000000000000, -22787152141755115841374392905678915377416966537835882326104280503057542650153344823498732066180972228765916661002437878087205475607606300276560506883494598989283507010347752577187898944484522811990072164835221913979333838280134737959690512257379687151462633403813445640904156371022017888515955660475596800000000000000, -54296036359887016181485637714984032881571870218992859809642010852359650950230601688785182818297457701721360166951473662887534357491750161830960519015434580503658632883344443111045585609804406932279853962737429461953118185509730358667633643190098109112473995864721517396980733574514743300903369731358064640000000000000, -102463977916497081870312678645244551648640512845576115530142299578667929927818460805504302666560776944616849897738179115969779005902095835178116096953476829245837270647260612091561144275450434876249949529921885088470477660806944830881865927655979209382722485464075670380141242786626274034707738809189007360000000000000, -159469407340853146550792638979498830740510474862494030612211316295891324454998944701958743445655932684725193362913496245733846523818791405763833603522764041805516796347602718347620751508546379116902947041215525558478823477214695728079571777857063624113765724563453971400056205709549661424250077866609554227200000000000, -210446966997269154649455230176371503232676416967743067841641378861288371008098711064741124177055284513920716101791075266030656230604298188537581481317360915490642623410060927510330714965381450348768069441704158664756035430202616240418058717055522837806192000192298000193035654831013813018428955898152421949440000000000, -240275275785910339314467301241023026216118987954662326661251803588379414865396223808523405232039869410437132698074129728895824882689892604961440423724057180337920735500415023944597802832258349863036039264598686125121814727087222391095962119244790218844639484059170766626614456769143408778935129262161909514240000000000, -240968170047578858606334332225161654594480328499827487029427244147590529623277487449423647025880785183976312889109824408855796770465020913669940799275935937331238883714037467636558047754682790758764662151502011354393877734510031856741370386972604653008127188521162562534033315381446536530852581035618879091507200000000, -214771690309393423382996199265862965095890924650436098669504664372396742586490377804168544892295596264625873537891888628011637205351656410039094424533653219807881330359534322252821552052581606026422601194102310356754204367988901943025474913507516879460865505535797031682897525271460661817737704374130911330959360000000, -171687898939318855573301017827344468561731304165285937497915961337225028310399911744917202653957292086820019301247609104231815832262300537207162230218461970714084708132296660029035985269008569620947389423279863012413289835373213240850453377853229988097294977107340076134322465192982131042272944848011122383519744000000, -123984109479159379032380942232971403695735975933088436371692541997881460517618674899826113351689578004845127350202293686277050856856162953580954181194407891148120640305973374058715362621875083079858765121418972896046373040910192274039283149945794137897173993487290449427436889310158761181897547914960845278281728000000, -81331569875813599709919252233266021821866095048427113730431805865152830250393629169909564060405066668381798937367129475635550770612147667416687462831381017849285471182224112691534220292433678632466173018244997942589606169282602004359013415743321619972926544089639618197576746707976443524073563870141357582744289280000, -48660514767810653576009427486260136871760962729297990469873306474054996180389899460276009101516681661237517125924211196887637633299499126722643865464808767923013278173177616335270420831057219794917286869645419465748893163575933213140637427247080539262756583379307953701262279395918395185020053769988789929120890880000, -26621312752020076498084455870821822138983373982272841113315186220721458500165468779096494452353601859729892818029947940766172930039108053140922034407390253936468110688023637125864454497428678154349172658334585430920891537217128590420205940859983680267452175034695829768997414098596370346709925076602410777771769856000, -13328798456655612513235179366543926538390980338568388631885967292317524425319824246879383111246754012569867671171532174986427903210019861633534263760060455331377525418652894797462312899116991392035925096672250982874965117927888789719355570198040045476369658304713458569835835489490289744868036544617496588643532800000, -6099060616155587233041602369498847527454642008132978487309779049112494224274634776501043100879930548672085081803220355074810271786544686165286150274007532180537725689304494660663474455448506097905555650861797301229610547082076876168671112885926990398234064347570378094770822284714718182780902395751441088141918208000, -2538372615270994584745483536903341829515694579208084274312278781791604654892810056986523750680750316839448268334329473562932806923569387061116832756941457083214314308629549216614004463599846713696884964019871325884725361985382679395392036273320794922136399496626333814682276182555539506524453016942156911510798336000, -950382080962844712285686625808895139354199727905362277473073599796942095773404995186673024167899201206005213787040785602671171012045322253841193821188046221795849879942109481097339838678257437016679677435616812475818173160748852066650349804224092763897265384780486975351647005928590019232478116235077834405855232000, -312432181061099177311864498733831651729280806924765028303937298058258190322503476846486160316691644735539027530971744243595298325231584344662556833651124409825457121391195791301707829333071774087528665416403124441505952954332889282375182908787218555586249227909212488720705837623062093415124742863349658719477760000, -84853859097957506701538149857670976285008933637718367959518154247996977649803223264126160891056969614482048792251279211908584671611612261776467127510623559207613661089519447838625980301365336271209829457562647015818718317669346977733414796250887334032070536530280788912640412557038236780439294518920378215214284800, -15238984022656417555061123482519036979552449754342290657408016156698673700914005796155592651607397899069974701356082481864650692379176055851597866115649106399523055700173331290076865742339120753469069673959579649926159468882997655656951250452821462581778303910027005641639508149225336087948121268372755222964633600, 1261734495061536764744812863320395526715715584195875568063500839010667885746572476787266638836841455968948524277861273441583689780305531664528794152941435856727713218265933671222449294859637591515873300176009185155494216886933194550227764038529383950975942087192315917389524940869246699346476472507174676995686400, 2979091879407931908124419159967595579304337662909512558584626436890446017002356120081762690537580929316883300910995535600828263425754918601794855693174282266907260782619726327706624425135914347067396786008339321606275505784019176901697570409829413442679486869579186130819110074638043167982669240025550278829363200, 1884640455371791783494278898169160387084443477054562542008526176064750102754905027579690250462135088301042880583408229930245666732145577225501578961789475946431773013305721602929277828629702682550622160373049436255682448312761429646821850313923144209248584533372627512065174312641806559595813957195217073126297600, 897808959352167684813840572468225708854124470453772316037245526280698185408524427917191203174293769757279485978490314090241831023701355048259212521830976574170854391803899020160974313827515316128478736593322478980305592984612451725173966045358971720026990976736852179799970444617889876251901873920834339654528000, 368115146598039286452375583680377733626822760000932922744510698782278683731835229896158096220803345651194677515162275049047927479635805863370759072712537953195503153394943619828129620071926920652072143797459044951971583706624436492305220871416239456969741744094285951179528337253925564825449760473151826185088000, 136092918643139202317324971681553471496629355430567480332388469445051702186070155153925876606295664160398158602832674726874920984117518834927807516799664714081865094844260454202518767511056157295224185558497401121702352051391451692488612237597338731857080629017412824315881543620494947174983995453757836731955200, 46384868356106657759885854444220055092925837493024358427044869309816372457124433919899923471009188170359640664600879901103106111023813820395694384366036710353910501307828978405927888544117758811153720787926429957018541306741052735481519216429723474953814925431833112411375495534370837249144973409363532783564800, 14759622749965540191944225394534471641904601153670044067121419859096945080734194894735920788548987961728778744651173696241669641829060613919278563834344414356115126741520538329787111560775144974422382270817104669835905817578715700100483644337812708183289337954963132173464505851392575868227982892909899249116800, 4419883026295273820212949848672297666799566325593853265315226427142721005325418233670583610392755286503324754836469402339853737619252964163556746688884727447860614469462392909945682329788068426823213507672281791021249931335478579009083191154041888486560126386790211866844089087219661943817953611884175771116000, 1252513679115879724821580509614995496322833968083861211784628723275609175436227668686991184915518377008827354379892500974643929023406757858336835442236894022779098254618132633309633593584243460162427431707640363755088905759869625526580485757976201268358813882545871905942130493742607098647305350609818786675000, 337248144417752880846815501603717909477058289028151241617558379519886801699722042964065236308786270298595626611717243977598532806695468699104675290929100423770644843170126439193863768290022559565025935164509757690381211397131996592556246950139382653603101518349311713577229873889247079889498595955210300595800, 86549345855868211896238227993170757937644185153379422855592739302684906464858754961398661372469964414354499339176787068612771849821555966610399131629280395191896905717767306384939015378102821104077913305625385190420112152588507227425405992463877865997615778647255948958853858954111657625068193249465683854250, 21222810195688097623359987758183799089297968110477222447373692159515099552797377043048693218359711139460099574042561141621751149798631841593469118806283829036642943767027682324224562274764984737356775615630168021081367051573441990847740727015059064635854546488490055569125077054789888588435225919434232448750, 4982552053943933490079045787499443972606978266727361158615003708596887840643636938679725348782010113100490989105563130913566347088738686445730070595234893453998536692062413638292807521855199783261176381693275288857805932209680663104709835014954161409969008786547815395317482628139395626383129642037588602775, 1121901554741312997725977208300621858533951492835402377979041423865160899839775886458007154445125627652039228138946751709088939265338033664164515995000974860371038075035953830904362767167067250707667689181325260936463144155325573837371491184190870082431553109469232754816850320303689279968311567444135235275, 242632716801819339193121020651248785620371629157634034183387214894925485087039454484718784053611939313028937890110504361822428540247144878764088986761654950772719563985236708656116448239014647414019600014783687742963126778006418657678389987280838776427964358293973732394248945218466926072008845924000393425, 50465070500352529873758724867843576392898557356352895933941705468294054446002792016108723367275635685523491376300851552128391238592386535250025717509028112072488411075918955955231218701717160386146768279722145523317651116131486759052364876273682807306530358556577260562663189114972358645109372252394514225, 10105757158619553474286601204937841344789911118114162631641798276565620057100107371748809528828622596800254386746566840106717360200109348931797033519706239721337784725429683727200312179593237632310024755124647194930045639856992533015966325777674561376162256860617409771912359926465970846218502385547932275, 1950380934423548984754156116156008468466636771785798264153531508141804791364534321026809625504197886842036578988521230859028183797870264218233181430011312463244104570303599915032520822184694125955671363388701350455719241551532587808344621958502537565256555267585553482993199548414525618876850443107022375, 363106959612937770757343312867857211659279984423664621924274710229350734152760184926152705341152545921540549625503594537724526644187319375626578560234725235848195552935215453078349320349169307606841733721063823516388654978045753087154493575323916282917133146275622097631847740659262629198138038753064675, 65263281077600094809225992039306238468944115690474449917889207158950264163076850980096008222357146537123305469238573221038643121761122782970990816545478166659940969324444264227689720678899783807793743088985399883705574761897835434920550311984731502370224435132452687216543829357453796978399915958769275, 11333007717208950148498896509455996109850638658820247411079740549622543332465476428027460356101139296000016342344158727600000800631540871962083902723642529938351910703108598372649471958809382383779419767538876596097860999134725700036122764555746540967541747304303629683048206867519797289974855760290475, 1902648113990646275117589051435408417556559838454164678008893770379798711203964314658477392841092637538911054224721069504037908943874941518939314976295789537488926013014031588098511008681486185663615935734954760095794364967879304935739049276665693991872106935555173595554849944817409039208137451317475, 309014961539411136330766814907789679097548104595284877243895992844112714212772009567016448249491485107827099435756129104025374589336470007307537836456571762508719245491678479879563684938531660134311946738015441370273699167819770804639195393850103629841648007393969973787106170790094119591382595123675, 48579987343173544604977534970286751392396298169121050650854011628910176450525099573853368770369121621567385692707701005687359338269346428804569723658854016451638714615015277726050667015656702763147583420995438915826330808945460807903433854579770270254936846669782848513097522144004449762165329598275, 7396425100896490849832419570361109403299856829665882961774927068024295992671132138650708123008585149722204741454144576065458738375579876927450904535855243763933892514216943827578528714928035647583149127808302562330696207303387802992501325608832975846664106866180972086850436876948128963201709837075, 1091151516665182885869869942291135012834005300505734061604580510475414844438959800898666991637608439716940071459551509128904284439302667435235423372742165409115980075588420359810095325725860644796060881868936097195995247921921658127442878592591630805479871126318611650431661626338107733075358796875, 156042576519931095934050797897645865389241579951080033296390329052498831660311520736095215793311339135332716376039483999452296770134327555055267619845533902589134023258781804608475561403531278301362465949962227694761025318200227296331317746274155489397624447439888913540454633897267590964994946775, 21641004395319049414328985448194136695381917691470808664246218306762039785085748963408759814468512503355660966325473512854388465256165794734021195543947135611441284958229327252381991122194755196478328193527188537299678622437813758511777310955762141023452026364440675808807610984284274523341985175, 2911761076257148823122954455242659498370356014820145555719016804218127827842686355290562390954400836690851992383040512560540291941852295432395252834868361204963338501143140879420395512367619478924834019370448819842504769339444752394195238607893102471839544306997958483249955214339832238096779725, 380218458557588202652790946472770974815871361182359457571431543804918831354576907583187066574360218325255539506635412020736845881827950766066945819028201854064815045199301144772763210880706921014997349367772891094743037822965665809252964858691946303534047613543669859631563412815584126805319725, 48200672077496462615991551770269798256828965166746249077054217366594795498410722669047574332274452135590919821597428932358988707888996188304289159516612644232777242691717631890791040800026810701775887556420565608005612129321507905767070522612515926705940896552797819286950558954027785132053025, 5934001523407077217179562686322534896560832328142955915774484515885568153529693701063167651144447883974418961917867866193647093651418229246607821469389214583836211096230587507896650799858798971456385046302443489756100277482175888551810288653247439584126365868414986088912179317556308379674025, 709640994847207469782849055000307577763052376059347397310008919052919971640865410928854633459464322410138766872345433069451582935547914519627388163904175401627959375404578352057256961550938044420560234161829295774889523595514323011260573023442488318209580872708046361441921946600534430482125, 82459032885613207133007686556644723732792296416272071420051012328179961286941887332070622930454602157693165399668794522149664583325766808120113264270868636027727667974695708004895273867174330426395113018148602390633870565172481133584366611599973715910051747282302487607416455966155552174125, 9312130100440833967242960404607236965904684615219323265622322010226073660160137793542126236500849795495258618641663705945296728018397476010422069067484869606774659044054150006889316603327128526228480819782617594911264608980219151895813890362480151204292972616226878681041164041518017266125, 1022268777008973077266646360219267575350571137397412016321310244774050199291189762142553733511512093879377087197748545769546248805918168427690591950515666736503933494694218848416429627451468736218860090892936009088890305779199027188427275567512360141785062515918602900404787365956166939925, 109111905816856832239065086720523301535658685167913182997260204084131674104938660814461524845541156751678843859222505508898216806832766993284512588648417721753869116677577225765985382795743924744563861864898290055756337026335419076612772782862772639479456933698216109645769967789169890425, 11325256262360655194413110693954208286854688698029222451551121125694704078039745838028563687438396600357561956164262658218708495101632125177306248229862978089737357936302717462153333003382414763582089360943753603614360085262167025881160018692010037817465278408503978268165650159748612225, 1143307903300458571161784995461610888541633717406357332374962438905750795370944779293903919639960702198020606909130693290351408994634592020772002637289364853667422636665026407979636310271197494289624070284692785742382326873049462946145625584362119687568887335637311300572236512481743225, 112274465800518997920042211152086901553555218483816104809727881941486251291560926706815076479460052365922550309713897437567413937229248930825287049415807103020577329708546462914985813948106140146236307461772327285606910770488024965154553831259699422404264880878577955711879870708814225, 10726500392646834475665420964146819397573638114363260644584176520981232909423380849462056208439108380046315801933617018219420439310817017460934127352109911562978727462127773430845842472269775183158954557641415351437877196937033057659371290221250404182094795445815187306271870275170425, 997113584746264494058769332106918119603357901923989868167955309531899655286353439818623895908102530167739841275476783008939844539489728082040723126569895875915093092502728758766427439586530281951835875945949689076705606884432977179053072044252189047410690589384007459800014430344225, 90195512542180406163064871848370275399579077310491509846420139502074402018037659184566384468163812864930354524035365421069481956276708798339603781793990336680070453893739178186262108264203614437871664509212212154185833312844810705620059851265814332804096726230996920978059045197875, 7939942582672792665962893213016504561593943462076163499898166725952576732841124800782823134072675165278672399102082178092571603493428760838315658108768522819377405240939368147869987267322739309765516938830563840303214885593185287568285849598006296714914406223774824625099483011375, 680259843917183866284610182961960090094571625164885851154709325314425011636953518875280597281836008324107504785773581528714768416740201829939179570357473679508485767997952087821085044384983588222253345910359832541992209023248623801082198276500173896584376850329649061346859311800, 56726371112394085129019997331924208027359855018489710541329445682718002633001878609194037330392746395218492387505884416094372889380289225254887907821274213108830146423722689092388741821509564952265925856871797904454708300306750071009855126686915245106388685840033806810852248100, 4604372859164485899779264901598048831665966820170704359340474655761049812437034231047185778665751685529029251590854181138092893933964680452683250590999226633723804571929554074769005325876142443951465099658855998045777037293481716102870908917464737666463987576320062628236812250, 363788603187469948663623223455411644167270666915616054976898258027937585239638297386893017716291963241992309922225192798966303307759538642985818773045641915810504702796824883716536308578852267722081390660454380403890145362898004122906109440350298255374368004007861113480548050, 27979115931121165532886905598821867413137468707984940093607732623749086012183483857668936466434847893062280653170517513747545802452460083791583410270028087084694942165476982176167784763716639157432481947384669466741584112065598792072202734524748623930885121104748715406026300, 2094758171682032619649972290505502001267019712468526264069878778641936984480177947527910115278090990407327176434845343596082008947884492262830659699578841072925360690705944819248569784760029058634885243593558508822919063185934848204714804159462174843252170402969991821916200, 152669824596118943601212202080446450389066716416796563206461161039716882493536548349856738941386429461725564410918613347201785219752215511490431406341086501262155856730937727338006251326039527272825251520896804553335985313748323433071185822251851900030970354356501467681500, 10831588352748179719274728761578001201410594884240957672885513535077522154156098837247323662421941300652536444092975747612896199265828620162674296223845144327435451560447180465153743709893720213359522216000459403902595833339788430882820645534156877720229803101929960194300, 748077961785544651914871609806149096097103428422246195550820379795535853598030828318143767378603214584291794605268318748313303751184927966809758800117306305790155904038358039483811728877505375384208630202489165221055492916348311346101427727755108179903391138846889667200, 50293228731268269000492434840290453515891163689978593288627337872711342201412369988512080908460678369637373394334918138635711916344045277545849224885115379559030124946949976306762904556542172910506518902981541248926833185985762882366701420982923072050920290997761582400, 3291306896254239204222151017686392709502203413162612751429465236609172961135534527889022071421748599625266259051526661055743033357455354670142657524729105819118056427067251208167291615447659286627185728211753524797328271559228262446259454278751953809204744177212365600, 209656273160531878605697498088224261178004531489271056791907558124288085515207230625204683611595291636579721799070858588488258025940075680354451921418175088706034554461488598190028196059877543136675862432681615116315254603152328777697043135136236616642496403087285600, 12998958763310114812531655996981091607206570283567042506083551311003958116058951753713703727029578423853248619856794716249045154388085919572602373443363361458774779781667091402810002963760830916748128148949193088560044037307993400964782193669095931708762858887667200, 784417561513498841585479058065203649584857621423901357671442663585325918797312478879314783830144258229102523489314226301921514128596957228252486951863196662408437382289765401307867916249963699370365613818967016106125353793592680037212874838902323232315940356064000, 46067762548186991609541103278071266449328138442787890416168231237393464924339471623022548845235233558291594589167289402837046168036084253293984693734606113509412444318424518460155243946002124894015728928987126585369191807462644210896019916966413823400177259916800, 2632856807193739218036916277083943925839543555702966869553798482203644118699194924881119316274690945751295556428007489902091206280181005771972250497656327541066138276139341331816992635457253045039772173807759454269552088208262213198035398124139795412672217280000, 146420905831421137694588002282249025111429594326762672237144637603329093323746552160262605626446143022175830512665812015337361486844001585818218569708970971373701515690632581653261115786308642997928849515206769721353831218146172451444683152814853622145038028800, 7922937491042217542465145909215462468368398522022100695237366317049760573273231792328649428629315552999287417922219587063830212361944225101503968911034318508077682239500503535271732614828559728477605712624212888680741673176199332164679255969004711003102105600, 417094350680800472262108460665989904640211982363881953666017183405292154966461372853816705399970381627783125433003135867839209834045495955665673133949696005238378487337977568924827161211968818050629985175415922388168673157722484584949806582977504021994905600, 21359987101859175017841904904327039940210046706697227819814100041200217655035187297410959854528284059250796297739135320834837330848870871408379082492936240414351604511600422232134928887162828838423360788780683273668124426558326082205641348579167064242380800, 1063985865872422680571242329812525144393824849987805147293747986373758437896375315785417630881717690250965955550231083097407403758206182653682692344143578985708644573726225772890267866604589803930984530252237374965116863192163723337413348375530397286400000, 51544739797142140637056970033409762351074200790826349092416655716877099868418794090351920762358850351675158401372619501654276989970218781828380510429409267250488900649244675762473279136294812710751079198920795491024495450650909774261182695793593481625600, 2428217639047903018666729753873331603629477740057482247513447188780349514077969815807952395263634017737362797951494236602019369911028898627971151243603844641261338152720385757713005733121938317377382349449388116661847432990938788770141369307759008153600, 111219866292110331603797345721179383395272433357368589059522807154816861465622475250410760845565295815853287901480562963178123542377389360472613287266901735059465870164589899353624971458067633650363636615934631355293823834967483691548831245851607040000, 4952230066635450056090018008213492584012691319428127043499881354535075548212509939362830907032677459056628957873870431113757305570506603703596602873721508338556114583266151630430091138547020708224747366963878859612860734340178755531473133414619545600, 214323806852113892550175835028716174121689385709419678082397132537707908429247304749869977352855926550356616187629156646323301434811560342346562668987019026854971762448904848176869310287731203951718951095474656906683106590782357050735097885727129600, 9013921324068367493131690905844057165877368159884542681129984738121089360977401260723814267530171962188254165316091308057015574084472782683703539059380156858669787418193316409439216851224891623236140566105985670177204609626767441650628558376140800, 368339564044833303345946857494910652854424172572802879071472022992617653128346428916094879290974529530374882591176489220932729878235135827201415425328417270801080367634625573997214645582283746284402583815652260709871089014770295590317323662131200, 14621315928660224036267409997843931961719451345784058337942950356226991456637273261733915573494249044464416322922967551352588895701747863724078356157902878167751366690520380631923581686980284466934408357631529405955092080451566567584662814720000, 563682758552195103740623276477277671184260341068284132261577619414594143237228480779002684988648067401937537400799252462085043988939024762998028215001648842040530025189911838838099030508529505164344472575255097940557370830456821081752312217600, 21100570284062877350995403618015099783923553508639440930091566742247565565876647989925110232981743129981841252257564764755662629714023923399700311709639931038018129633084194069283210493145328931272240509535395693692055373859700414017542553600, 766760462941816824531991682691471981533345660676821147170997117043600211965938053904057185304007430574012281617477648207961698410969447418236308341190414324461502981812027251247993423423449489781840821184402098341558900123320049245093888000, 27040823112240558294910754672533729327527358989925956593995010287308367457901578239386124738022369392667010131072134266563991696867585204584059167827605842528756552718804417895439783224331847082867452217937200844193530841100137025608089600, 925244998668072058561596233657973229324914818669819490692924812696187800428858722909951917169202234113286979754256170203823073472403063473112238303896797081381227645788382118408122349760499446889968097072223226911071613975200372306739200, 30707552963378771634966503149411737935639537688056805852180407108853825158075325141570869997557530561478792860060937913701220956782735141416579876785348530716546462691181605792423441349940244721995472672453624125860014892746793182822400, 988218369417272386842904158179652913743876706825169108499803386574271003304067112651803787755833924451352863845598455272818834280603649779113971957373771656821860615537428354987342805727624234007212934020592927269316880045763565977600, 30827602280000687667377592111724198734868394608133090361251071161497550043378547022761495598051651380789150519535186595540909874463803940063643933190332522118286227758255975886865171376955264240178568643919737203194181836655401369600, 931874315073896939231423600468805116029504663732742590904157964356823181769263257704765533129013750208582639809143088634713956215731680102546221917139180481418918141028253395416586928384676602651854620220678423889392450863208857600, 27286552979310141115399536341486766413870439343425635841655603608061280332061538391400593043719463349988257757758225766629805062318647486426192831220183023758285768448480286169021181643649572268880005403311676082589867026520473600, 773655308869789105835156153592944004799478377398779272377097987456549071745363115164622231499163148195660112758626537574095874490437004905361484434438154535292280861289004823248937354570676035931316999717934799939745845398732800, 21231360123603225226372566482608062481363744521427465332475408045057234176151975778433867031564954122235776314066185070341056202571309080939986042161034571612628975356512395845401562957609519232265130117563596364433958161612800, 563706648360705494915956396878977921637937686542870337068826388395986062385851079939186749304595918540834808302770836716718954643101633222775868627257789667150258096795057382741281040018085196099537332577877820936074297344000, 14473580793483484050197231153551368368876250824511690858077743227704205721135691909713720524033532766589904019842682500940096519633345838684190418072107938708120257613319053165089051290746769884922831989979703904327381811200, 359200488546857217800445565970081514056034909332826662801818442870903920260094966923687713662869302814227686706765521689252328096724481989106215939911741704539818637436031763601462950780408878722664691642420860232820326400, 8612195108258267401438102327967342215765987757230378598916496980024115856939170335135610623916632801342956094217280615881455811366347789665701325841172568129732429148405602643442297118689794028682011531273699017621504000, 199375196227787627309548427232018897258075764208026255724849930764811627846121040356814948215026299555547232964169287566621949254160194096025457312614762971732386194121363717310727900667624900262910202436453082647756800, 4454084177786044678090031045379290398436026767514003017572272407882411022243938208530902790334747048446978438762309620130533625376605263214453547849712817430726369863089630406743873856590185631629064545467508772044800, 95964300282837092456388404228172294407269221145139892516001543900317494067840974890147866643225884722845817724507775462937201989380911802265730681316970960465233052076440261174603821838139044124102982454434437529600, 1992700140499128953216395055084560551137565959935251580198295783293898949912475943705001659045969021624462120377140457627638928833496192470076785119151254565911270336698866013653027225837947646004510855591781990400, 39852336325990094168612864530670920645193384190076630786018805596369746541684243500444547915430237493983588558802728651741372589709945734343227147583090006128330322309401881106681230352132699826576260201027993600, 767050411759278663883742107611361132261189816512238156522395999156906508145480019586871712171334195566524766821070265533717239895929436353568371794924769481369465304820533175304811992546959079159229166125056000, 14197417863634682946399725271185574759999148043867321551855214221711822224822387232041409687252138692968964859556797021179012302037805916053307567925678501940480531752941101822988807981133854758529220476928000, 252489669520588005780878709792268151771710560399163874932125369184795240786681924637442144242708915144654906942135501755053254226133516805738338423443285502733686872258328224962465761281736592737664237568000, 4310566166202320603978613023030584069817670023476623151394776961478903449044826786568666977014302566523258662248976686995422418989158850549051670825622118517663688458757955530802432041390859586342223872000, 70576619456081310220639807958956278931635890761583986808084474111010675036036054259584377872161462730760543269841319570629372585466471596761891224904071963893363816288545824709817922317306822639222784000, 1107060871991365405365055205900775071135962314553152076329424286041501772434830521530661298279845695622194431053042132776211701889739382025056443095906388545438948877289283891009308882899649639219200000, 16618055888572288039417921281201809106160807192363259574224145417083041737561752423588105303676101112845935745966378263613981673918800724340848851618618109912518756993005735939932594347809261486080000, 238431114507069094741912126289883668726202991597686465465759717445282843387654902963504706520877302650594081860125422036530421959347686976098700131119158083528401262610503171241324937314398371840000, 3265527225007389177316692358670604126042104406207233737267301505622333301984255207660377644891992446918255211408632085939707430859971722452328357508648515400406533889562594717962918702392279040000, 42632208882638231470971785742478888601303018156594015618320522059465054597989814369776037253656136349232028041337530254835781371195175690982422479026594306431674985834215698544330591436800000000, 529724520769281897914806773212115255805783326632999309918906650328023625680502484905254108935126216964223645116322130794047511060563964123979564437753517571530792557211414500380961144832000000, 6254088065879237898152446054922155594974782146982333676678089480847300522295376232086542849914596165550768673722450881876541230316708630285451671166046708244692455518759836298650006323200000, 70030308123095274664745283313662329670536878710072185646887189592089741990470299082273594042613397087265095698516070903010941896349549060041423167270501879646444808790997570382987264000000, 742242466886727567630335617671898096193666207194197603803089897167289284509325389912450659389630863795708334752307295377535212839148864652603678285083440514841998430605966418378752000000, 7429931368781341720481875328630967185269434335452436190218774558061594180842989213660906421254726505627795329401674361806680305168463100643288194251109107589117972081122612346880000000, 70071758625835083460455242526162177295543669163047507846860378743839553192846245475925368474542459039030023857251468756618333286500122291961645319145611270226139685698142208000000000, 620929710915362109814630603056437597601783514603806368388457713045302331126880667425838023940197189597456188844548682320428201721262882157354544114488625661904170768725442560000000, 5154267118711750396907777720699079462567825757151244649544023234429984222538548193578144302418079110500218878719646049693274958990571569819459958391238807909684014061977600000000, 39942669572925894976656027458317595383015149915974740377649832263973215652618496339118302497896981358880172741474994664302404968484015669257649839056549105613599145984000000000, 287858319779464934933840913673875754372318151091105004709887727097115010355263962224460432342370211049120669360724371173524907641615715288996336609532261520702963712000000000, 1920802922827710726617406446177816824245574100483340202776478797162268143302778758768951295666533781629964396767413101926356783924327349397196096297993318170624000000000000, 11807355686160838022769882450922315628487080555299143505081404010910054324180411950517372547843657781878235170328298948039792123845146907385861561572854752870400000000000, 66471503151328477764325464669213910767445081522305527236261662278301945789043862671222956221755559591770967330798288699984637606822741309420349034065821696000000000000, 340352707810572950456055365122401523274292206030878609037942571952503660141765451804087102572115834027523013722799303968807905955574122115644715517870080000000000000, 1572003935179729008518415912328239695318494878695271978779321908984743076660802001986218110172653025238964286751922622318829303918545909306114776760320000000000000, 6484367369775612027754023032514827583928860081208150294923564274027842730653407844299698952776122449359871494889801511600853365734101010821939200000000000000000, 23593886102073153436802013094896954672946171232873861030512268597286426367992694948648518665090922509504152419796636504066093925403233309687808000000000000000, 74547460354983035818026675642144220483491358743965429917231442691410830135568217005728831456499900815255101878203406919522348972241846272000000000000000000, 200371357461251479872673077533378272323792679824518195651794184025244425696748284504398790602434248908613419444254507233172733396464435200000000000000000, 445446796911486936627457119273276392008306410458927229050992951416776868359804764480553854730593181222781819360448164677200744808448000000000000000000, 786333633638001197106671631265741929916051049150820084216417257643759997796664161936039347720806432199342098506629220897170391040000000000000000000, 1033384240847685040806064219899676200411307000867477649266861142428436236408718182367449562258350610868135384652562755171123200000000000000000000, 898731302144349824782400979648581883180527447047960669860094522762843691839734307294860222650137741877712747840380338176000000000000000000000, 387965891901369897196646872468268196604125775367359599462288693906189751436306293677035552602021145815554062580449280000000000000000000000]
private def packed (i : ℕ) : ℤ := if i=22 then ev lead else toZ (sol.getD i 0 * (ev lead).toNat % modF)
private noncomputable def rDen := (argT + lit 17) * (argT + lit 18) * (argT + lit 19) * (argT + lit 20) * (argT + lit 21) * (argT + lit 22) * (argT + lit 23) * (argT + lit 24) * (argT + lit 25)
private def zDen : ℤ := ((rad : ℤ) + 17) * ((rad : ℤ) + 18) * ((rad : ℤ) + 19) * ((rad : ℤ) + 20) * ((rad : ℤ) + 21) * ((rad : ℤ) + 22) * ((rad : ℤ) + 23) * ((rad : ℤ) + 24) * ((rad : ℤ) + 25)

/-- Back substitution in the row equations, in decreasing shift order. -/
private def solve (j : ℕ) (y : List ℤ) : List ℤ :=
  let x := (rad : ℤ) + (j : ℤ)
  let u25 := ((x+1) * ((-240) * y.getD 24 0)) / (420*x - (-3360))
  let u24 := ((-7560) * u25 + (x+1) * ((-490) * y.getD 22 0 + (-280) * y.getD 23 0 + (-960) * y.getD 24 0)) / (420*x - (-2940))
  let u23 := ((-240) * u24 + (x+1) * ((-336) * y.getD 21 0 + (-70) * y.getD 22 0 + (-1960) * y.getD 23 0)) / (420*x - (-2940))
  let u22 := ((-6720) * u24 + (x+1) * ((-756) * y.getD 20 0 + (-336) * y.getD 21 0 + (-1960) * y.getD 22 0 + (-1120) * y.getD 23 0)) / (420*x - (-2520))
  let u21 := ((-490) * u22 + (-7840) * u23 + (x+1) * ((-735) * y.getD 18 0 + (-2520) * y.getD 19 0 + (-252) * y.getD 20 0 + (-3696) * y.getD 21 0)) / (420*x - (-2520))
  let u20 := ((-5880) * u22 + (x+1) * ((-1050) * y.getD 17 0 + (-420) * y.getD 18 0 + (-3024) * y.getD 20 0 + (-1344) * y.getD 21 0)) / (420*x - (-2100))
  let u19 := ((-252) * u21 + (x+1) * ((-560) * y.getD 16 0 + (-105) * y.getD 18 0 + (-4200) * y.getD 19 0)) / (420*x - (-2520))
  let u18 := ((-756) * u20 + (-7056) * u21 + (x+1) * ((-1260) * y.getD 15 0 + (-3360) * y.getD 16 0 + (-630) * y.getD 17 0 + (-5880) * y.getD 18 0 + (-10080) * y.getD 19 0)) / (420*x - (-2100))
  let u17 := ((-5040) * u20 + (x+1) * ((-1400) * y.getD 14 0 + (-560) * y.getD 15 0 + (-4200) * y.getD 17 0 + (-1680) * y.getD 18 0)) / (420*x - (-1680))
  let u16 := ((-525) * u18 + (-8400) * u19 + (x+1) * ((-1470) * y.getD 12 0 + (-12600) * y.getD 13 0 + (-420) * y.getD 15 0 + (-7840) * y.getD 16 0)) / (420*x - (-2100))
  let u15 := ((-1050) * u17 + (-6300) * u18 + (x+1) * ((-2100) * y.getD 11 0 + (-5040) * y.getD 12 0 + (-1400) * y.getD 14 0 + (-8960) * y.getD 15 0 + (-13440) * y.getD 16 0)) / (420*x - (-1680))
  let u14 := ((-4200) * u17 + (x+1) * ((-1890) * y.getD 10 0 + (-840) * y.getD 11 0 + (-5600) * y.getD 14 0 + (-2240) * y.getD 15 0)) / (420*x - (-1260))
  let u13 := ((-280) * u16 + (x+1) * ((-11760) * y.getD 5 0 + (-1680) * y.getD 9 0 + (-210) * y.getD 12 0 + (-7560) * y.getD 13 0)) / (420*x - (-2100))
  let u12 := ((-840) * u15 + (-7840) * u16 + (x+1) * ((6300) * y.getD 4 0 + (201600) * y.getD 5 0 + (-3780) * y.getD 8 0 + (-25200) * y.getD 9 0 + (-1260) * y.getD 11 0 + (-14280) * y.getD 12 0 + (-50400) * y.getD 13 0)) / (420*x - (-1680))
  let u11 := ((-1400) * u14 + (-5600) * u15 + (x+1) * ((2520) * y.getD 3 0 + (-483840) * y.getD 5 0 + (-4200) * y.getD 7 0 + (-10080) * y.getD 8 0 + (-3150) * y.getD 10 0 + (-14280) * y.getD 11 0 + (-20160) * y.getD 12 0)) / (420*x - (-1260))
  let u10 := ((-3360) * u14 + (x+1) * ((420) * y.getD 2 0 + (215040) * y.getD 5 0 + (-2940) * y.getD 6 0 + (-1680) * y.getD 7 0 + (-7560) * y.getD 10 0 + (-3360) * y.getD 11 0)) / (420*x - (-840))
  let u9 := ((-630) * u12 + (-10080) * u13 + (x+1) * ((5040) * y.getD 4 0 + (80640) * y.getD 5 0 + (-1260) * y.getD 8 0 + (-21840) * y.getD 9 0)) / (420*x - (-1680))
  let u8 := ((-1260) * u11 + (-7560) * u12 + (x+1) * ((6720) * y.getD 3 0 + (58800) * y.getD 4 0 + (295680) * y.getD 5 0 + (-4200) * y.getD 7 0 + (-31920) * y.getD 8 0 + (-100800) * y.getD 9 0)) / (420*x - (-1260))
  let u7 := ((-1890) * u10 + (-5040) * u11 + (x+1) * ((5040) * y.getD 2 0 + (25200) * y.getD 3 0 + (-1128960) * y.getD 5 0 + (-8820) * y.getD 6 0 + (-28560) * y.getD 7 0 + (-40320) * y.getD 8 0)) / (420*x - (-840))
  let u6 := ((-2520) * u10 + (x+1) * ((-15120) * y.getD 0 0 + (5040) * y.getD 2 0 + (1290240) * y.getD 5 0 + (-11760) * y.getD 6 0 + (-6720) * y.getD 7 0)) / (420*x - (-420))
  let u5 := ((-420) * u9 + (x+1) * ((420) * y.getD 4 0)) / (420*x - (-2940))
  let u4 := ((26880) * u5 + (-1260) * u8 + (-11760) * u9 + (x+1) * ((2520) * y.getD 3 0 + (25200) * y.getD 4 0 + (268800) * y.getD 5 0)) / (420*x - (-420))
  let u3 := ((-80640) * u5 + (-2100) * u7 + (-8400) * u8 + (x+1) * ((6300) * y.getD 2 0 + (35280) * y.getD 3 0 + (134400) * y.getD 4 0 + (-268800) * y.getD 5 0)) / (420*x - (-420))
  let u2 := ((-2940) * u6 + (-5040) * u7 + (x+1) * ((-105840) * y.getD 0 0 + (11760) * y.getD 1 0 + (31920) * y.getD 2 0 + (60480) * y.getD 3 0 + (1075200) * y.getD 5 0)) / (420*x - (-420))
  let u1 := ((215040) * u5 + (-1680) * u6 + (x+1) * ((-60480) * y.getD 0 0 + (13440) * y.getD 2 0 + (1720320) * y.getD 5 0)) / (420*x - (-420))
  let u0 := (420 * zDen * packed j + (x+1) * ((-1680) * y.getD 1 0 + (430080) * y.getD 5 0)) / (420*x - (0))
  [u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,u12,u13,u14,u15,u16,u17,u18,u19,u20,u21,u22,u23,u24,u25]

private def rows : ℕ → List ℤ
  | 0 => []
  | r+1 => solve (22-r) (rows r)
private def lastR (i : ℕ) : ℤ :=
  ((rad : ℤ)+1) * (List.range 26).foldl (fun w k => w + (rows 22).getD k 0 * a1 k i) 0
private def wh2 := lastR 19 / (1715*(rad : ℤ)^3 + 18865*(rad : ℤ)^2 + 61740*(rad : ℤ) + 61740)
private def wh1 := (lastR 13 + 47040*wh2) / (49*(rad : ℤ) + 245)
private def wh0 := (lastR 9 - 19488*wh2 - 546*wh1) / (21*(rad : ℤ) + 84)

private noncomputable def mult (j i : ℕ) : Tile :=
  if j = 0 ∨ j = 23 then lit 0 else pack 160 ((rows (23-j)).getD i 0)
private noncomputable def remH (j k : ℕ) : Tile :=
  if j = 0 then pack 160 ([wh0, wh1, wh2].getD k 0) else lit 0
private noncomputable def pc (j : ℕ) := pack 152 (packed j)
private noncomputable def sh (j : ℕ) := argT + lit j
private noncomputable def verifyR (j : ℕ) : Bool :=
  allN (fun i =>
    matchesT
      (lit 420 * sh j * mult j i - prodT (mult j) a0 i -
        sh (j+1) * prodT (mult (j+1)) a1 i + linH argT (remH j) i)
      (if i = 0 then lit 420 * rDen * pc j else lit 0)) 26

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem R_ok : allN verifyR 23 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem R_lead : (pc 22).z ≠ 0 := by decide +kernel

/-! The statement uses coordinate vectors; the moment lemmas use a signed pair of indices. -/
open OMA.S_oeis_a271672

private lemma step_mem (s : StepD 9) : stepVectorD 9 s ∈ steps := by
  rw [steps, Finset.mem_filter, Fintype.mem_piFinset]
  rcases s with ⟨⟨⟨i,j⟩, hij⟩, b, c⟩
  change i < j at hij
  constructor
  · intro k
    simp only [Finset.mem_insert, Finset.mem_singleton, stepVectorD]
    split_ifs <;> omega
  · have hh (k : Fin 9) :
        (if k = i then if b then (1 : ℤ) else -1
         else if k = j then if c then 1 else -1 else 0)^2 =
        (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
      by_cases h : k = i
      · subst k; cases b <;> simp [hij.ne]
      · by_cases g : k = j
        · subst k; cases c <;> simp [h]
        · simp [g,h]
    simp only [stepVectorD, hh, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    norm_num

private lemma step_injective : Function.Injective (stepVectorD 9) := by
  rintro ⟨⟨⟨i,j⟩,hij⟩,b,c⟩ ⟨⟨⟨k,l⟩,hkl⟩,d,e⟩ h
  change i < j at hij
  change k < l at hkl
  have hi := congrFun h i
  have hj := congrFun h j
  simp only [stepVectorD, ↓reduceIte, hij.ne'] at hi hj
  have hik : i = k ∨ i = l := by
    by_contra! hne
    simp only [hne.1,hne.2, if_false] at hi
    cases b <;> simp_all only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have hjl : j = k ∨ j = l := by
    by_contra! hne
    simp only [hne.1,hne.2, if_false] at hj
    cases c <;> simp_all only [Bool.false_eq_true, ↓reduceIte] <;> omega
  have : i = k := by omega
  subst k
  have : j = l := by omega
  subst l
  have : b = d := by cases b <;> cases d <;> first | rfl | norm_num at hi
  subst d
  have : c = e := by cases c <;> cases e <;> first | rfl | norm_num [hij.ne'] at hj
  subst e
  rfl

private lemma step_onto {v : Fin 9 → ℤ} (h : v ∈ steps) : ∃ s : StepD 9, stepVectorD 9 s = v := by
  simp only [steps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton] at h
  let S := Finset.univ.filter fun k => v k ≠ 0
  have hs : S.card = 2 := by
    have hsq (k : Fin 9) : v k ^ 2 = if v k ≠ 0 then (1 : ℤ) else 0 := by
      have hh := h.1 k
      have ht : v k = -1 ∨ v k = 0 ∨ v k = 1 := by omega
      rcases ht with e | e | e <;> rw [e] <;> norm_num
    have ht := h.2
    rw [Finset.sum_congr rfl (fun k _ => hsq k), ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, mul_one] at ht
    exact_mod_cast ht
  obtain ⟨i, j, hne, hS⟩ := Finset.card_eq_two.mp hs
  have hpair : ∃ i j : Fin 9, i < j ∧ S = {i,j} := by
    rcases lt_or_gt_of_ne hne with lt | gt
    · exact ⟨i,j,lt,hS⟩
    · exact ⟨j,i,gt,by rw [hS, Finset.pair_comm]⟩
  obtain ⟨i,j,hij,he⟩ := hpair
  have mem (k : Fin 9) : v k ≠ 0 ↔ k = i ∨ k = j := by
    simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] using (show k ∈ S ↔ k ∈ ({i,j} : Finset (Fin 9)) by rw [he])
  refine ⟨⟨⟨(i,j),hij⟩, decide (v i = 1), decide (v j = 1)⟩, ?_⟩
  funext k
  have hk := h.1 k
  have hm := mem k
  simp only [stepVectorD, decide_eq_true_eq]
  split_ifs <;> subst_vars <;> omega

private lemma count_eq (n : ℕ) : excursions 9 n = a n := by
  classical
  let T := {w : Fin n → StepD 9 // ∀ i, ∑ k, stepVectorD 9 (w k) i = 0}
  let S := (Fintype.piFinset fun _ : Fin n => steps).filter fun w => ∑ k, w k = 0
  let f : T → ↥S := fun w => ⟨fun k => stepVectorD 9 (w.val k), by
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun _ => step_mem _, funext fun i => by
      simpa only [Finset.sum_apply, Pi.zero_apply] using w.property i⟩⟩
  change Fintype.card T = S.card
  rw [← Fintype.card_coe]
  apply Fintype.card_congr (Equiv.ofBijective f ?_)
  constructor
  · intro w z e
    exact Subtype.ext (funext fun k => step_injective (congrFun (congrArg Subtype.val e) k))
  · rintro ⟨w, hw⟩
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hw
    choose z hz using fun k => step_onto (hw.1 k)
    refine ⟨⟨z, fun i => ?_⟩, Subtype.ext (funext hz)⟩
    simp_rw [hz]
    simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun hw.2 i


private abbrev idx (i : Fin 26) : Fin (boRank 9) := i

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem table :
    ∀ i j : Fin 26, (a0 i j : ℚ) = 420 * boA0 9 (idx i) (idx j) ∧
                    (a1 i j : ℚ) = 420 * boA1 9 (idx i) (idx j) := by
  decide +kernel

private noncomputable abbrev MatA (k i : Fin 26) := boA0 9 (idx k) (idx i)
private noncomputable abbrev MatB (k i : Fin 26) := boA1 9 (idx k) (idx i)
private noncomputable abbrev W (n : ℕ) (i : Fin 26) := boVec 9 n (idx i)

private lemma shift_row (n j : ℕ) (k : Fin 26) :
    ((n+j+1 : ℕ) : ℚ) * W (n+j+1) k - ∑ i : Fin 26, MatA k i * W (n+j+1) i =
      ((n+j+1 : ℕ) : ℚ) * ∑ i : Fin 26, MatB k i * W (n+j) i :=
  (boVec_matrix_recurrence 9 (by decide)).2.2 (n+j) (idx k)

private lemma W_zero (n : ℕ) : W n 0 = (a n : ℚ) := by
  rw [← count_eq n]
  exact (boVec_matrix_recurrence 9 (by decide)).2.1 (idx 0) n rfl



private noncomputable def valT (n : ℕ) (u : Tile) := u.pl.eval (n : ℚ)
private noncomputable def vecT (n : ℕ) (u : ℕ → Tile) (i : Fin 26) : ℚ :=
  valT n (u i)
private lemma val_lit (n : ℕ) (z : ℤ) : valT n (lit z) = (z : ℚ) := Polynomial.eval_C
private lemma val_arg (n : ℕ) : valT n argT = (n : ℚ) := Polynomial.eval_X
private lemma val_add (n : ℕ) (u v : Tile) : valT n (u+v) = valT n u + valT n v :=
  Polynomial.eval_add
private lemma val_sub (n : ℕ) (u v : Tile) : valT n (u-v) = valT n u - valT n v :=
  Polynomial.eval_sub _ _ _
private lemma val_mul (n : ℕ) (u v : Tile) : valT n (u*v) = valT n u * valT n v :=
  Polynomial.eval_mul
private lemma val_total (n : ℕ) (u : ℕ → Tile) (m : ℕ) :
    valT n (total u m) = ∑ i : Fin m, valT n (u i) := by
  rw [valT, pl_total, Polynomial.eval_finsetSum]
  rfl
private lemma val_horner {n m : ℕ} {u v : Tile} (h : valT n u = valT m v) (cs : List ℤ) :
    valT n (horner u cs) = valT m (horner v cs) := by
  induction cs with
  | nil => exact (val_lit n 0).trans (val_lit m 0).symm
  | cons c cs ih =>
    change valT n (lit c + u * horner u cs) = valT m (lit c + v * horner v cs)
    rw [val_add, val_add, val_mul, val_mul, val_lit, val_lit, h, ih]

private lemma val_Hshift (n j i : ℕ) :
    valT n (invH (argT + lit 1) j i) = valT (n+1) (invH argT j i) := by
  apply val_horner
  rw [val_add, val_arg, val_lit, val_arg, Int.cast_one, Nat.cast_add, Nat.cast_one]

private lemma val_Hzero (j i : ℕ) :
    valT 0 (invH argT j i) = valT 0 (invH (lit 0) j i) := by
  apply val_horner
  rw [val_lit, val_arg, Int.cast_zero, Nat.cast_zero]

private lemma val_prod (n : ℕ) (u : ℕ → Tile) (i : Fin 26)
    (a : ℕ → ℕ → ℤ) (M : Fin 26 → Fin 26 → ℚ)
    (e : ∀ k : Fin 26, (a k i : ℚ) = 420 * M k i) :
    valT n (prodT u a i) = 420 * ∑ k : Fin 26, vecT n u k * M k i := by
  have hv : valT n (prodT u a i) =
      valT n (total (fun k => u k * lit (a k i)) 26) := by
    rw [valT, pl_prod]; rfl
  rw [hv, val_total, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [val_mul, val_lit, e k, vecT]
    ring

private lemma val_lin (n : ℕ) (u : ℕ → Tile) (i : Fin 26) :
    valT n (linH argT u i) =
      ∑ k : Fin 4, valT n (u k) * vecT n (invH argT k) i := by
  rw [linH, val_total]
  exact Finset.sum_congr rfl fun k _ => val_mul _ _ _

private lemma val_ok {a b : Tile} (n : ℕ) (h : matchesT a b = true) : valT n a = valT n b :=
  congrArg (Polynomial.eval (n : ℚ)) (checked h)

private lemma Hbase (j : Fin 4) : vecT 0 (invH argT j) 0 = 0 := by
  have h := allN_ok H_ok j j.isLt
  rw [verifyH, Bool.and_eq_true] at h
  change valT 0 (invH argT j 0) = 0
  rw [val_Hzero, val_ok 0 h.1, val_lit, Int.cast_zero]

private lemma Hstep (n : ℕ) (j : Fin 4) (i : Fin 26) :
    (((n+1 : ℕ) : ℚ) * vecT n (invY j) i - ∑ k : Fin 26, vecT n (invY j) k * MatA k i =
      valT n invD * vecT (n+1) (invH argT j) i) ∧
    (((n+1 : ℕ) : ℚ) * ∑ k : Fin 26, vecT n (invY j) k * MatB k i =
      ∑ k : Fin 4, valT n (invC j k) * vecT n (invH argT k) i) := by
  have h := allN_ok H_ok j j.isLt
  rw [verifyH, Bool.and_eq_true] at h
  have h' := allN_ok h.2 i i.isLt
  rw [Bool.and_eq_true] at h'
  have ha := val_ok n h'.1
  have hb := val_ok n h'.2
  rw [val_sub, val_mul, val_mul, val_lit, val_add, val_arg, val_lit,
    val_prod n _ i a0 MatA (fun k => (table k i).1), val_mul, val_mul, val_lit, val_Hshift] at ha
  rw [val_mul, val_add, val_arg, val_lit,
    val_prod n _ i a1 MatB (fun k => (table k i).2), val_mul, val_lit, val_lin] at hb
  simp only [Int.cast_ofNat, Int.cast_one] at ha hb
  rw [Nat.cast_add, Nat.cast_one]
  constructor
  · change ((n : ℚ)+1) * valT n (invY j i) - _ = valT n invD * valT (n+1) (invH argT j i)
    linarith only [ha]
  · linarith only [hb]


/-! Induction for the four invariant rows, followed by telescoping in the shift. -/

private noncomputable def lhs (n : ℕ) (u : Fin 26 → ℚ) : ℚ :=
  ∑ i : Fin 26, ((n : ℚ) * u i - ∑ k : Fin 26, u k * MatA k i) * W n i

private lemma transfer (n : ℕ) (u : Fin 26 → ℚ) :
    lhs (n+1) u =
      ∑ i : Fin 26, (((n+1 : ℕ) : ℚ) * ∑ k : Fin 26, u k * MatB k i) * W n i := by
  have ht := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun k (_ : k ∈ (Finset.univ : Finset (Fin 26))) => congrArg (u k * ·) (shift_row n 0 k))
  simp only [Nat.add_zero, mul_sub, Finset.sum_sub_distrib] at ht
  simp only [lhs, sub_mul, Finset.sum_sub_distrib]
  simp only [Finset.mul_sum, Finset.sum_mul] at ht ⊢
  rw [Finset.sum_comm (f := fun i k => u k * MatA k i * W (n+1) i),
      Finset.sum_comm (f := fun i k => ((n+1 : ℕ) : ℚ) * (u k * MatB k i) * W n i)]
  simpa only [mul_assoc, mul_comm, mul_left_comm] using ht

private noncomputable def horiz (n : ℕ) : Prop :=
  ∀ j : Fin 4, ∑ i : Fin 26, vecT n (invH argT j) i * W n i = 0

private lemma lin_zero (n : ℕ) (h : horiz n) (u : Fin 4 → ℚ) :
    ∑ i : Fin 26, (∑ k : Fin 4, u k * vecT n (invH argT k) i) * W n i = 0 := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun k _ => by rw [← Finset.mul_sum, h k, mul_zero]

private lemma invariant (n : ℕ) : horiz n := by
  induction n with
  | zero =>
    intro j
    have e (i : Fin 26) : W 0 i = if i = 0 then 1 else 0 := by
      rw [W, (boVec_matrix_recurrence 9 (by decide)).1]
      simp only [idx, Fin.val_eq_zero_iff]
    simp only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Hbase]
  | succ n ih =>
    intro j
    have hm : valT n invD ≠ 0 := by
      simp only [invD, val_mul, val_lit, val_add, val_arg, Int.cast_ofNat]
      positivity
    apply mul_left_cancel₀ hm
    rw [mul_zero, Finset.mul_sum]
    simp_rw [← mul_assoc, ← (Hstep n j _).1]
    rw [show (∑ i : Fin 26, (((n+1 : ℕ) : ℚ) * vecT n (invY j) i -
      ∑ k : Fin 26, vecT n (invY j) k * MatA k i) * W (n+1) i) =
      _ from transfer n (vecT n (invY j))]
    simp_rw [(Hstep n j _).2]
    exact lin_zero n ih (fun k => valT n (invC j k))

private noncomputable def multV (n j : ℕ) := vecT n (mult j)
private noncomputable def scaleR (n : ℕ) := valT n rDen

private lemma row_relation (n j : ℕ) (hj : j < 23) (i : Fin 26) :
    ((n+j : ℕ) : ℚ) * multV n j i - (∑ k : Fin 26, multV n j k * MatA k i)
    - ((n+j+1 : ℕ) : ℚ) * (∑ k : Fin 26, multV n (j+1) k * MatB k i)
    + (∑ k : Fin 4, valT n (remH j k) * vecT n (invH argT k) i) / 420 =
    if i = 0 then scaleR n * valT n (pc j) else 0 := by
  have h := val_ok n (allN_ok (allN_ok R_ok j hj) i i.isLt)
  rw [val_add, val_sub, val_sub, val_mul, val_mul, val_lit, val_mul, val_lin,
      val_prod n _ i a0 MatA (fun k => (table k i).1),
      val_prod n _ i a1 MatB (fun k => (table k i).2)] at h
  have hv (r : ℕ) : valT n (sh r) = ((n+r : ℕ) : ℚ) := by
    rw [sh, val_add, val_arg, val_lit, Int.cast_natCast, Nat.cast_add]
  rw [hv, hv, ← Nat.add_assoc n j 1] at h
  have hr : ∀ (u t d h z : ℚ), 420*u - 420*t - 420*d + h = 420*z →
      u - t - d + h/420 = z := by intros; linarith
  by_cases e : i = 0 <;>
    simp only [Fin.val_eq_zero_iff, e, ↓reduceIte, val_mul, val_lit,
      Int.cast_ofNat, Int.cast_zero, scaleR, multV, vecT] at h ⊢
  · rw [mul_assoc (420:ℚ), mul_left_comm _ (420:ℚ), mul_assoc (420:ℚ) (valT n _) _] at h
    exact hr _ _ _ _ _ h
  · linarith only [h]

private lemma correction_zero (n j : ℕ) :
    ∑ i : Fin 26, ((∑ k : Fin 4, valT n (remH j k) * vecT n (invH argT k) i) / 420) *
      W (n+j) i = 0 := by
  by_cases hj : j = 0
  · subst j
    simp only [Nat.add_zero, div_mul_eq_mul_div, ← Finset.sum_div]
    rw [lin_zero n (invariant n), zero_div]
  · simp only [remH, hj, ↓reduceIte, val_lit, Int.cast_zero, zero_mul,
      Finset.sum_const_zero, zero_div]

private noncomputable def boundR (n j : ℕ) := lhs (n+j) (multV n j)
private lemma teles (n j : ℕ) (hj : j < 23) :
    scaleR n * (valT n (pc j) * (a (n+j) : ℚ)) = boundR n j - boundR n (j+1) := by
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin 26))) => congrArg (· * W (n+j) i) (row_relation n j hj i))
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, W_zero,
    add_mul, Finset.sum_add_distrib, correction_zero, add_zero] at hs
  rw [← mul_assoc, ← hs, boundR, boundR, ← Nat.add_assoc n j 1, transfer]
  unfold lhs
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => sub_mul _ _ _

private lemma boundary_zero (n j : ℕ) (h : j=0 ∨ j=23) : boundR n j = 0 := by
  simp only [boundR, lhs, multV, vecT, mult, h, ↓reduceIte, val_lit, Int.cast_zero, mul_zero,
    zero_mul, Finset.sum_const_zero, sub_zero]

private theorem recurrence (n : ℕ) :
    ∑ i : Fin 23, (pc i.val).pl.eval (n : ℚ) * (a (n+i.val) : ℚ) = 0 := by
  have hn : scaleR n ≠ 0 := by
    simp only [scaleR, rDen, val_mul, val_add, val_arg, val_lit, Int.cast_ofNat]
    positivity
  apply mul_left_cancel₀ hn
  rw [mul_zero]
  change scaleR n * (∑ i : Fin 23, valT n (pc i.val) * (a (n+i.val) : ℚ)) = 0
  rw [Fin.sum_univ_eq_sum_range (fun j => valT n (pc j) * (a (n+j) : ℚ)), Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun j hj => teles n j (Finset.mem_range.mp hj)),
    Finset.sum_range_sub', boundary_zero n 0 (Or.inl rfl), boundary_zero n 23 (Or.inr rfl),
    sub_zero]

/-! The last eight differential coefficients share large powers of two
and three at matching offsets from the differential order. Strip these
out when storing the data; restore them before the elimination step.
For each remaining order propagate the unit operator backwards. For
the known orders propagate their combined right-hand side in one pass. -/

/-! Inverting the block upper triangular matrix 60480 I − X B
by its diagonal-block adjugates. This is used in two modes:
finite ring arithmetic to find the coefficients, exact division to
find the multipliers. Both are untrusted certificate generators. -/
private def diagSolve (div : ℤ → ℤ → ℤ) (r : List ℤ) : List ℤ :=
  let b0 := r.getD 0 0
  let b1 := r.getD 1 0
  let b2 := r.getD 2 0
  let b3 := r.getD 3 0
  let b4 := r.getD 4 0
  let b5 := r.getD 5 0
  let d0 := ev [13002646487040, -19865154355200, 6140138618880, 967618068480, -220476211200, -24772608000]
  let w0 := div d0 (b0 * ev [214990848, -328458240, 107495424, 9197568, -2723840, -215040] + b1 * ev [0, -5971968, 9123840, -3244032, 2560, 53760] + b2 * ev [0, 0, -1327104, 1327104, -112640, -30720] + b3 * ev [0, 0, 0, -884736, 270336, 40960] + b4 * ev [0, 0, 10616832, -12976128, -98304, 163840] + b5 * ev [0, 1528823808, -2505572352, 1047527424, -57016320, -22937600])
  let w1 := div d0 (b0 * ev [0, -214990848, 244850688, -33177600, -9907200, -322560] + b1 * ev [214990848, -328458240, 116785152, -92160, -1612800, 80640] + b2 * ev [0, 47775744, -47775744, 5713920, 1105920, -46080] + b3 * ev [0, 0, 47775744, -18137088, -2605056, 61440] + b4 * ev [0, 0, 42467328, 54263808, 11403264, 245760] + b5 * ev [0, 6115295232, -10022289408, 4190109696, 184811520, -34406400])
  let w2 := div d0 (b0 * ev [0, -376233984, 334430208, -3193344, -12257280, -806400] + b1 * ev [0, 41803776, -31352832, -5451264, 2056320, 201600] + b2 * ev [214990848, -214990848, 19740672, 10119168, -714240, -115200] + b3 * ev [0, 214990848, -89579520, -11501568, 2058240, 153600] + b4 * ev [0, 0, 504299520, -32440320, -7987200, 614400] + b5 * ev [0, 3822059520, -6263930880, 4476764160, -90931200, -86016000])
  let w3 := div d0 (b0 * ev [0, 0, -39191040, 11975040, 3024000, 134400] + b1 * ev [0, 0, 4354560, -725760, -588000, -33600] + b2 * ev [0, 22394880, -9331200, -1313280, 259200, 19200] + b3 * ev [214990848, -203046912, 25380864, 10690560, 125440, -25600] + b4 * ev [0, 477757440, -258785280, -27648000, 1239040, -102400] + b5 * ev [0, -955514880, 3423928320, -1583677440, -129228800, 14336000])
  let w4 := div d0 (b0 * ev [0, 0, 0, -1632960, -181440] + b1 * ev [0, 0, 0, 181440, 45360] + b2 * ev [0, 0, 933120, 0, -25920] + b3 * ev [0, 8957952, -4727808, -635904, 34560] + b4 * ev [214990848, -238878720, 28532736, 9732096, 138240] + b5 * ev [0, 955514880, -1101496320, 164413440, 39628800])
  let w5 := div d0 (b0 * ev [0, 0, 0, 0, -11340, -1260] + b1 * ev [0, 0, 0, 0, 1260, 315] + b2 * ev [0, 0, 0, 6480, 0, -180] + b3 * ev [0, 0, 62208, -32832, -4416, 240] + b4 * ev [0, 1492992, -1658880, 198144, 67584, 960] + b5 * ev [214990848, -328458240, 108158976, 8349696, -2503680, -134400])
  let b6 := r.getD 6 0 + (rad : ℤ) * ((-15120) * w0 + 5040 * w2 + 1290240 * w5)
  let b7 := r.getD 7 0 + (rad : ℤ) * (5040 * w2 + 25200 * w3 + (-1128960) * w5)
  let b8 := r.getD 8 0 + (rad : ℤ) * (6720 * w3 + 58800 * w4 + 295680 * w5)
  let b9 := r.getD 9 0 + (rad : ℤ) * (5040 * w4 + 80640 * w5)
  let d6 := ev [90296156160, 140460687360, 70230343680, 13129482240, 770703360]
  let w6 := div d6 (b6 * ev [1492992, 2032128, 790272, 84928] + b7 * ev [0, -165888, -147456, -25856] + b8 * ev [0, 0, 110592, 39936] + b9 * ev [0, 0, 0, -184320])
  let w7 := div d6 (b6 * ev [0, -217728, -193536, -33936] + b7 * ev [1492992, 1617408, 490752, 45248] + b8 * ev [0, -995328, -552960, -69888] + b9 * ev [0, 0, 1658880, 322560])
  let w8 := div d6 (b6 * ev [0, 0, 15120, 5460] + b7 * ev [0, -103680, -57600, -7280] + b8 * ev [1492992, 1534464, 472320, 40768] + b9 * ev [0, -2488320, -1658880, -188160])
  let w9 := div d6 (b6 * ev [0, 0, 0, -315] + b7 * ev [0, 0, 2160, 420] + b8 * ev [0, -31104, -20736, -2352] + b9 * ev [1492992, 1783296, 569088, 46144])
  let b10 := r.getD 10 0 + (rad : ℤ) * (420 * w2 + 215040 * w5 + (-2940) * w6 + (-1680) * w7)
  let b11 := r.getD 11 0 + (rad : ℤ) * (2520 * w3 + (-483840) * w5 + (-4200) * w7 + (-10080) * w8)
  let b12 := r.getD 12 0 + (rad : ℤ) * (6300 * w4 + 201600 * w5 + (-3780) * w8 + (-25200) * w9)
  let b13 := r.getD 13 0 + (rad : ℤ) * ((-11760) * w5 + (-1680) * w9)
  let d10 := ev [240789749760, 173903708160, 42546954240, 4211343360, 144506880]
  let w10 := div d10 (b10 * ev [3981312, 2377728, 417792, 21568] + b11 * ev [0, -221184, -79872, -5888] + b12 * ev [0, 0, 73728, 9216] + b13 * ev [0, 0, 0, -61440])
  let w11 := div d10 (b10 * ev [0, -207360, -74880, -5520] + b11 * ev [3981312, 1935360, 285696, 13248] + b12 * ev [0, -1327104, -331776, -20736] + b13 * ev [0, 0, 1105920, 138240])
  let w12 := div d10 (b10 * ev [0, 0, 4320, 540] + b11 * ev [0, -82944, -20736, -1296] + b12 * ev [3981312, 1935360, 285696, 13248] + b13 * ev [0, -3317760, -1198080, -88320])
  let w13 := div d10 (b10 * ev [0, 0, 0, -15] + b11 * ev [0, 0, 288, 36] + b12 * ev [0, -13824, -4992, -368] + b13 * ev [3981312, 2377728, 417792, 21568])
  let b14 := r.getD 14 0 + (rad : ℤ) * ((-1890) * w10 + (-840) * w11)
  let b15 := r.getD 15 0 + (rad : ℤ) * ((-2100) * w11 + (-5040) * w12)
  let b16 := r.getD 16 0 + (rad : ℤ) * ((-1470) * w12 + (-12600) * w13)
  let d14 := ev [5643509760, 2090188800, 239984640, 8601600]
  let w14 := div d14 (b14 * ev [93312, 25920, 1648] + b15 * ev [0, -3456, -448] + b16 * ev [0, 0, 768])
  let w15 := div d14 (b14 * ev [0, -2160, -280] + b15 * ev [93312, 20736, 1120] + b16 * ev [0, -20736, -1920])
  let w16 := div d14 (b14 * ev [0, 0, 15] + b15 * ev [0, -648, -60] + b16 * ev [93312, 22464, 1200])
  let b17 := r.getD 17 0 + (rad : ℤ) * ((-1400) * w14 + (-560) * w15)
  let b18 := r.getD 18 0 + (rad : ℤ) * ((-1260) * w15 + (-3360) * w16)
  let b19 := r.getD 19 0 + (rad : ℤ) * ((-560) * w16)
  let d17 := ev [10032906240, 2368880640, 178053120, 4300800]
  let w17 := div d17 (b17 * ev [165888, 27648, 1072] + b18 * ev [0, -4608, -320] + b19 * ev [0, 0, 768])
  let w18 := div d17 (b17 * ev [0, -1728, -120] + b18 * ev [165888, 23040, 800] + b19 * ev [0, -27648, -1920])
  let w19 := div d17 (b17 * ev [0, 0, 3] + b18 * ev [0, -288, -20] + b19 * ev [165888, 27648, 1072])
  let b20 := r.getD 20 0 + (rad : ℤ) * ((-1050) * w17 + (-420) * w18)
  let b21 := r.getD 21 0 + (rad : ℤ) * ((-735) * w18 + (-2520) * w19)
  let d20 := ev [43545600, 4838400, 129024]
  let w20 := div d20 (b20 * ev [720, 44] + b21 * ev [0, -16])
  let w21 := div d20 (b20 * ev [0, -3] + b21 * ev [720, 36])
  let b22 := r.getD 22 0 + (rad : ℤ) * ((-756) * w20 + (-336) * w21)
  let b23 := r.getD 23 0 + (rad : ℤ) * ((-336) * w21)
  let d22 := ev [52254720, 3386880, 53760]
  let w22 := div d22 (b22 * ev [864, 28] + b23 * ev [0, -16])
  let w23 := div d22 (b22 * ev [0, -1] + b23 * ev [864, 28])
  let b24 := r.getD 24 0 + (rad : ℤ) * ((-490) * w22 + (-280) * w23)
  let d24 := ev [60480, 960]
  let w24 := div d24 (b24 * ev [1])
  let b25 := r.getD 25 0 + (rad : ℤ) * ((-240) * w24)
  let d25 := ev [60480]
  let w25 := div d25 (b25 * ev [1])
  [w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15,w16,w17,w18,w19,w20,w21,w22,w23,w24,w25]

private def resZ (z : ℤ) : ℕ := (z % (modF : ℤ)).toNat
private def divMod (d n : ℤ) : ℤ :=
  ((resZ n * inverse (resZ d) 14 % modF : ℕ) : ℤ)

private def mulA (w : List ℤ) : List ℤ :=
  [0,
  ((-420) * w.getD 1 0 + 215040 * w.getD 5 0 + (-1680) * w.getD 6 0),
  ((-420) * w.getD 2 0 + (-2940) * w.getD 6 0 + (-5040) * w.getD 7 0),
  ((-420) * w.getD 3 0 + (-80640) * w.getD 5 0 + (-2100) * w.getD 7 0 + (-8400) * w.getD 8 0),
  ((-420) * w.getD 4 0 + 26880 * w.getD 5 0 + (-1260) * w.getD 8 0 + (-11760) * w.getD 9 0),
  ((-2940) * w.getD 5 0 + (-420) * w.getD 9 0),
  ((-420) * w.getD 6 0 + (-2520) * w.getD 10 0),
  ((-840) * w.getD 7 0 + (-1890) * w.getD 10 0 + (-5040) * w.getD 11 0),
  ((-1260) * w.getD 8 0 + (-1260) * w.getD 11 0 + (-7560) * w.getD 12 0),
  ((-1680) * w.getD 9 0 + (-630) * w.getD 12 0 + (-10080) * w.getD 13 0),
  ((-840) * w.getD 10 0 + (-3360) * w.getD 14 0),
  ((-1260) * w.getD 11 0 + (-1400) * w.getD 14 0 + (-5600) * w.getD 15 0),
  ((-1680) * w.getD 12 0 + (-840) * w.getD 15 0 + (-7840) * w.getD 16 0),
  ((-2100) * w.getD 13 0 + (-280) * w.getD 16 0),
  ((-1260) * w.getD 14 0 + (-4200) * w.getD 17 0),
  ((-1680) * w.getD 15 0 + (-1050) * w.getD 17 0 + (-6300) * w.getD 18 0),
  ((-2100) * w.getD 16 0 + (-525) * w.getD 18 0 + (-8400) * w.getD 19 0),
  ((-1680) * w.getD 17 0 + (-5040) * w.getD 20 0),
  ((-2100) * w.getD 18 0 + (-756) * w.getD 20 0 + (-7056) * w.getD 21 0),
  ((-2520) * w.getD 19 0 + (-252) * w.getD 21 0),
  ((-2100) * w.getD 20 0 + (-5880) * w.getD 22 0),
  ((-2520) * w.getD 21 0 + (-490) * w.getD 22 0 + (-7840) * w.getD 23 0),
  ((-2520) * w.getD 22 0 + (-6720) * w.getD 24 0),
  ((-2940) * w.getD 23 0 + (-240) * w.getD 24 0),
  ((-2940) * w.getD 24 0 + (-7560) * w.getD 25 0),
  ((-3360) * w.getD 25 0)]
private def content : List (ℕ × ℕ) := [(213,321),(203,318),(199,311),(195,308),(191,305),(187,302),(182,299),(177,296),(173,293),(169,290),(165,287),(162,284),(159,281),(155,278),(151,275),(148,273),(145,270),(142,266),(138,263),(135,260),(132,258),(129,254),(125,251),(122,249),(119,245),(116,242),(113,239),(110,237),(107,235),(104,233),(101,231),(98,229),(95,227),(92,225),(89,223),(86,220),(83,218),(82,216),(79,214),(76,212),(73,210),(70,208),(67,206),(64,204),(61,202),(59,200),(56,198),(55,196),(52,194),(51,192),(48,190),(47,188),(44,186),(43,184),(40,182),(39,180),(36,178),(35,176),(32,174),(31,172),(28,170),(27,168),(27,166),(24,164),(21,162),(20,160),(18,158),(17,156),(15,154),(14,152),(12,150),(11,148),(10,146),(9,144),(8,142),(7,140),(6,138),(5,136),(5,134),(5,132),(5,130),(6,128),(5,126),(5,124),(6,122),(5,120),(5,118),(5,116),(5,114),(6,112),(5,110),(5,108),(6,106),(6,104),(6,102),(6,100),(6,98),(7,96),(6,94),(6,92),(7,90),(6,88),(6,86),(6,84),(6,82),(7,80),(6,78),(6,76),(6,74),(5,72),(5,70),(5,68),(5,66),(6,64),(5,62),(5,60),(6,58),(5,56),(5,54),(5,52),(5,50),(6,48),(5,46),(5,44),(6,42),(6,40),(7,38),(7,36),(8,34),(8,32),(9,31),(10,29),(11,28),(11,26),(12,26),(13,23),(15,22),(15,20),(16,18),(17,17),(19,16),(20,14),(22,13),(24,12),(26,11),(27,10),(28,8),(29,7),(31,6),(32,5),(34,3),(37,2),(38,1),(40,0),(45,0),(46,1)]
private def q11 : List ℤ := [-1312124353633305731422871351242065429687500,3573033666152795663011595845176458358764648437500,-40692164990912757860378175126372120552492141723632812500,-911654801579539159463585036697833048241814413070678710937500,-1283197806781275372201098360835086468639085567243576049804687500,6265325783336630226766371942872645936119082695448180580139160156250,12730110027433023822652519280549673510819841381913666830228042602539062500,304466848308675248132827291775948545095789114432270521199030306518554687500000,1075252618435029924736585278548851773868512852709466727231868026424658203125000000,5772652080236691210969063158494548773925076171227988459173804851690202029113769531250,39333423886673610863875740710265879747741904146126785806359672494834812661503601074218750,50716473634903677857068548329959318883368390176283400074353320061273993032239886718750000000,-53646869482321579434268371414965643268206423690690827850329052334324344762338960075163574218750,-335394272465816840838406264058867343421200803129362177327926287918529133612262600485602257812500000,-676056129964932675782284899501998076807218948734504249402280750396923884947834233404647780769726562500,-223839885617989381841789946290318958111649222110494871754842605702214769318947770568143640700594472656250,-340543068642841618659726478832069971195005466257215000618409616236217100619840732690013476806121638388671875,-1547043687030567381856548796804918916893570896160332147772362657362874372528896730371987482462007639389443750000,-3217828615556774214858473313031625853401347220984912038087296479882874173646063344890692130552513141699718781562500,-1836523751321089096541365954539392194311630200407585355726272768976554555627819978815071261664807716847212580245812500,-28240184308451187765357964605939280170045042522480314034846163088917031902780009120152743004098895246813254747155046875,772599125449482480387670818919005501843044406590465217819557409689677491962478193627957762483233868387977397316442062580000,1365414991230127051297331434612859185711433346367841999524555158802832659022273593136741183361478979789049125265888323881661250,194509969635873782503679024415209890311300338467429649126070431547121191778469318990371324546648241739098656362513670925602673400,74198266835760410491609569406285484729322703779537833914244386983613365747808470136055299376056859261817329780306940781951846625625,-70930122556020563707620748175979690283480745705703426874861693776900935951450927572008984924605731333134006173862715099369211805431400,-55160089024077774093750170973734587045472262230454095111253668843118230695664122861736127565564979512348953397664131561076953622091947100,-6884888530208721192064582700571933940238724735778458265187856386333459947624259419790912109949310521408563562793745215375691668990489738250,-462157471383930128656671821391162013036707536010241981964415446321009930363869926032193743332206410483940474858348407947237440715958778677745,1836526492712410341209592224239126350743354986016219407967055394707871855732260881924924682953142670221755552281533574218207298062036069062745,4731304196682376503592245028097612630559941701471502362553781117613373055627395074358067116254878059480016727293613543769025437830343914594418465,704387145008464538041553887168945376547670984735178052419702443612194761123145221601115908771723625554138839273726927284490566339588539550314829765,71964786307631450684877351958116506462332613514844371433891995855532707468073560832271919269844566852110731204991480695316237497258243183100954005415,6389185678331533393514931562145119147425404194128683939152169216901624029088249079517876072552513432299200102848169144313114048759672996109373548365905,547750157747724218124817249541211299711752917403333789244655496979963601009337558363171186272455969904829024756354492388320319627727001530073727993141283,135249639065022424661220183748914127510694809616078963475731771836528593541153003655572603124431862250710557802368746909922973558678005845669286164400260693,9617040409129136291359560784799555601659791927120931984805057549216017552142901222792102365635543160653156838679653539649558317951178611346567465872462581305,115221005733591697758794957051340737960955500884897979331871617219855575762395820475164067174749355500221676561242538443194718020115671325376631826248251756943,-1216966043267824302898415661371776694855292510516347951760868726298984122622007012525067664494256790429923331055901961379303039616926750680263438239120808957217,-1070981994366161526355236962243266071466340488707227581274607247642516248279962393259301687239437597245654233708525684508663676623919438885459321724348975842618847,-149091820594637327609286587719524644409861923778899266604756899424116321869677423674532218146267960419566651171990698738068096618539627116797989693539350901145767063,-14182983304292888346484511112692741895861651235490325836836517674569523899600554498723287788721803561196053826561619040813594849256929559521680201844496184287439656806,-1060203475725664953675937669203669100353867156268548740651014608035790152355132670995998911330736265867494386965522553591951571287152432873586665049044884195562549417924,-64613116088450677480727319848733684056778954513655830287935153672289939484811579792601359205473545083371161398876450355079602292481934867977538103942116366682046055192051,-3207256243625201572898011546304128879518005960011122614139074385410047763562581739917314119054295681629211560949762199904904129633967404191801734378123359255016172222704511,-62047066787342272873114367882070881723575179770204081408991628123532940822035851827344808583338597323185863768665062701026175456548020092594539413059157581403313047337718111,-1548960538324268033806317071403308429193578801073728857590238467349154023318372574517377979539122497367364173576668531704967943815744844579775100515379612475622698444425185871,2229876201243467712818231374928945068561784028311201799382201716524930172535681505437713427328501170040682278172898223594259162947072640762930683510644016079669046412960240802,1002712088656558875526605203611383411203451484024954843622023214963811024499887149048951066454960772001127695198034385756556121628518019007911386455927102362425416465824330529829,19172167780445444585416185342781215123807168828427277132036703578004862408891972567183390592976793109093029513580552014706372825474261513381924298358179981692177931567685779256293,1057858230900282458062474828078292063399020224384226127941499885944399538612249638572266520971795741525862235232666886769980834913450499514469008396614079590685756232065767065788069,12307977976492082191938212407727962667853936626060225531103473956075183784809654431017006763487991094021816506930268415403670368142795294801960102149537942982303267472338247173087075,511039504139689754133584457339765273260002575605626480956960385970155656535384778508169108573316804433215795436156506845470644721925466721180900724864240767315357022681276945487127111,4847534538221386056406365220692763049364284276216109473021184473416703724451647415955270328524653428481018807959990101041554674178468974490731487059590755450447816187650206441286416778,168850418086860192408683413308893053233355000057232545952416106314912611186372739464447881019311143270630214285689180818700238260891396573838204093464487589415144073532591080324232209439,1333563842593382878820939508977647019137609880993101974476096728334386382983920685615297713231404770878316227279083265930347993595959942485720484545286542480635137462661597938229524721030,37010228966304214030561219815407027880906528468439170673234407604762637248429146182462613595723544303567938180146832291236435256254977691181440475109867336636633145523785263002908965996817,209731444561859548458100121029931437541280616072903651333627487506243007155501192895500251523521137122577035740726157243025737033908393119254404369386390005559535191509972567273002634047453,3025881953991308268763202994526639943629199922576247798975219790631885456761618297472612861338671502756169032761676369717652366542435253958486345025079136473164688332938713715968354844199199,-6716590216062435870728052428054005248416109879499388353340382480220490035104777011975151859214691939706077656699933031433709203182566454293303815404896985695270740153219052308256830488059577,-1032327382968799928647736867145221403991170423409225449806356413315250847307763024115768619497781173355239670798631365141015222395896786846488052331247715285695030807866114727501933753326896785,-12110091361638943083712643958360603461040582956540030429800759619013440789207631786263837730758114414190501829843281287796210492312117438875819575244061557859810093846345180429267740406384774831,-51469587647907544409811279427254750863060800883817056754853811936623154314138529739188450827692079007542836840539467707817961322092542693982506207252139126636733745720660510221742961111221293336,-1417037360764043262964499761467724888899090162101379768403290319783049275838274796463755086922893233782902901000238126459670045669995053728315323621860184809509058351912614255174881257809174374988,-32159363107327120487134204640865456800077724182141532758258563850948148344175079007126050386287688459292721524066656535098185838977433107306874968848909080106076520151310317110399732093021442191379,-144705989940969995883302704401983090056511816924899871137816606120665811704536482570187220569481419620245174213561492414005765325210913723609384802441657113920951198824460511019489645210771499998451,-856315518308423049891797490100561788815110936000797454134181369777925729360530364910141798886540885655821469341363067687731703276885532784352419028614264950978340031947979631216425702805868240822461,533795628112659890498672421402785992629870208102254691673413104741610864613327369634289127761343627072710022198321432800697782076503898011269940056552300559152268783518285086864966107391416655415003,61823476955236631626194586949770450752356258581338898074084461886667211635784078912874036805721391326421055739601898980454238045377013754598924985930053652464612533800095324217667751950140471860151745,556390379523969065306803757999871960973922185898585310153013168100826469523502019257323023863562599787133577129005145683789608744147465040475589752966884130124229271659085578902881026873651349815149197,6891707606445301214164703187414486501065322312581951419579096003951869619173146553820097281010101616392101325138747668336136125490776093729976456540484870425785576460194565978970219005100937801624349203,32534838160870292465970062112610820570037134478668951210425966232125532053386273717494463441415448327880260679352494473410501257930923662474741216389625952945954571412356746262679450586718293924815322499,106106850017798361576229691240134493844527280825337036993074933103768034216895229678929008126842113001016942915965432934190459757094259459558182622125560705278742337632200615916077980968124367005134048815,48039737210933334771116954809986435224204015142362133628881948935065857415264668891939460459921725480901264162724979497986100240577462242489808467626509493532750523012953888072963200112036114230783282785,-2771491690225074867445376297302864927443200736756230751283896451862926453673582274050885816029708380086422489445679355106703814378587411063313558884401058641074742043039874436549408731249121193400048479213,-29343083973665395649768992921375400798903716197934893162942201587932570230098458777841097759208901118594420205275597071160196098962117606225765444412685785501173140464837150952834387370124553430358491482779,-213657139161043667965469762168375763803134135063937221651364934480288089640460405497348829805941623444719922201688186872699787019461628242861665579306442786294689089397332360294792951164582910142371774735877,-1301694816592630841140119479878815746308030176502238036666443716719621105499457124588736672315823217328375054211258335777111228273344819036818658559949865027310010334063323717910783678707942280324711481994263,-3518644821235946917068859535774129981782551979460157138657538576093047822185625287203151954854491187412114574481330054008066119339833769134716414259119762197673678354267850388133851415128187939235133421315315,-8651290189740765543222231242321084307565635920443442548851383315917402119340610316030486715734592757910600648887193535676249150254290365618974783830293453714998010385085392312496523154282477476667726488189226,-19569930628163679214844181191690298415605601504676496314638942037385094817440219492421944534040357383295210205154615056286878264207054591849102855035069026121017142944420814854458787240982208309659657369140881,-20457460817589030184781665000143728904387210740492502873462386223434186561508454680968689983593557339270352544248304139620527251649936472475324683246043692830101032147126990921756867348260329146231448978411254,-79050397146408303015948681197551241155329677528540225683144630016650458299531043779217539840668674091199849626185003877608231496236054222783533005732474340935994718946787737441915586256347951769398369062990176,-140486527492007926373329321437582922786086421373785670021953918178790802470045880966156260061822448125656042484273329150344769761376290690688920341241670848622573983011585781797131796414574678156283374799685473,-113565463502733709113505273843432653349992273490173662645734096198837523034709323155357422891682271013223494637757109428902221400579926092988013442179022020029609547535820140929066926821408297427969459209292677,-326301698150426250838760545139463810394290156470496762709083499781761288719868190966206415322022406416970112037762313114178093272995526468628879640119790973057294047693258714615213674346493241848227142477005353,-393737439182685099556847671242379557121889302774167730372892697651136498933665039392777188726620432351916077299468308946270155960230171628605884008472022541290125671868700583557555318929646652828554021840913299,-329471047818712846504718817730690227571618872969675891614126520521672901584168252197392763814758398634029368906868571339460037006125730470326867185147616044533134484649579834427703730783385634226924650044258416,50344263612254596845056405625555969323982359821106034328690407854658756287419813016759006715489027568489862175600698897182886304808048589266626940049798226711867526494528357039028338793888222626922177804939839,519184106260216626866613587836500527753495342975583070198580171405830433978016436789944876957565490523808097970654205777588169263882859668350716544231127434727843691580155949213368891102391062093630271319992363,3047120087441392851457675391258095523285603739812819957598048223203046456663607532676012824798066271661659992019917382858325702001858380929944797538911872659848949406291937959097339750299027754092316616232067430,6595677145395542682029249779936254643558032761236046213360057551612173341465732738710897235454709369174279464533755938074090003823963469229063159898991580820805665579784319172277974981240688876778164083501231111,6133783792662575451311571805976464793287933251879795740320107497112255604606829817138800947358608764444134313608280826222802341627781582631163256387701701347283681403131332345957706407015779141070415503613611655,10323549921468916212513817531020476496426164315715083767916266756407795577856647136079818452936378385400717002392039110286431955456868425524149345533095206251328450050066478648428286342924008531591994374354071102,16127307243327853295715840091067977539505378022654405512557976561578987130424784489093764357249649822719909304350051456109449061934920913208047178041697877882312990046891302442199641027479661843649859317342542683,23754009656548491556610230002992967368764005656293775940737276922701904655234745176281601499287987947969826114347724403448111943038255868808784090048740298704458724702389618811518308423704265671694022652634016536,33364991824001923926212031958393306637335438548644276669466645703508510887278751595433362379612250453312248011525619346269584333464308515270319285176881886752120607892891672260994337575584920591353023760674025099,22548475585584730878264200413634050531096525616004092044012373391315662372178653017671668388146478569096307137167058410615514119395844339808583113813352136963385266027561422890881701448010686280711527313343282330,59082154038548124790780621514276360888005407488003031212856803747908705735340088653703824370524255818045594121278915172773347523188782314191264797014917085340966381983146701122321335995440775207528121260819371788,75428871075802956011904403215643111660217429927807780105851268602559592541400740842911974145451709605052647075868078973025795815701937835900516436119163812304067488846785344880980711725861580156577829192989156615,47063190658558064435339827336787303519205872357974177893818961156876230625148441950879042268792931505093086488587483732045969440843128971535794261944282796276922973620965866040281357597818749389579648106798968037,114864835725442579089201941182817179064711597502101084200977684477335533395721305916672360751595078650696139495825894233820265448972239924249599398671712044663820169506159779034341179117270010335031856780054715507,136807977085039251592315065395463752903597603674272175994276694577012074654819771399277747529931333845411127197212505173398247557775990267679021663986699775020781743992823787012538898946725393617802068594096036921,158408421917265968463983543793808476666281343626597845332307031865990639743758707032825391437736300224814457953163943367812433476876213459380395909494974585343810713866773250410016173802273587103439662904857326100,177382783584266084689189177134333190832945132426800508076436911470255025694812223175331160243477637854194831586018526460940101094564395616103397375289992468413182222904848498769294650131253266697011065220194525547,95470917811747977783082710515857568447220713129664449200242618163784514474052581934776519000657979687037566349125285155945271140716029348337981328618064533280766441576231141917010977884639709674762831025797619785,196292530480858915748749545054099742177779424659641881214453707589065804200780202850234236319545063430041434634679680205550355116471727683969365591051480837907936925959366026262255203757687311466783325134346990782,191316302387519883101226603987295743350410050999266498368758045685373391105919216967087259211890943161475053319496236588885555719631580835374648634847454936467336844928247571309788308808656012130580636542733494245,175228488619315074263676093590573158321425077161742526181562256744248334361175905617768330151151586281888588622651069959621363573448676986189791791967177508309292965722157418429759809057339424132223921710707535557,297976043000837312565873496262921117483124312367253997732006971166240228546380680013206483145035894829054758068062021529475393413504126608025275837203736091294599087452333575868508411707511119856513253496899136953,230566322205942759083366038201858098528654172400789387628544956534709936646095266796432491275074342684565039899894682896376121351668747752049891830983520677621404010376433538199904959584510449830549942754188365249,156109554509790446335767169668756206026279888062213377428566068768731300960450414285752112592508135694067559641768288309564000037750029379671076943684660221685632763854974648974082293937606428028906431194478280478,83361408321701046245588273229461348992848156512321940421810192836999497365266256684019405364983336299315570406084043169815969688025100793827093376948939396684189252624651037722274454413292798249215766425649352707,10064330141287389452943404552454319838800170032723855659756226787378208020756038563768405661172536897589066877701300642642068983312263763263158290461939208685483362419484591716170690392096210975506368619856000182,-28205788382946948202067574067675447653916611823324433446181848034697175385856156040551229280738388922148373160156500513524454934610946237883312447403975318003514057171751387669865315676502284153036665343041747448,-59419811692029221076315667997061998568571315813088885595380113226638901630018611119532058453525605791837242808428034738407340004827870211096451333648476104619220333729724432147216742259606222038170568554630803277,-37168889737812177924421276418586378250120202460993783463597464600165865074255745304503740565925848120946922096665992683097697242536601874494675888154448598544847656375136645314289470584404889181206788030748636845,-76034476379313987758163888357420771701125376245362448793297795458594753255175606026471202945042395319473094426344773325763990428771928673616541145214500891282189982721565037739516467099520307447641298931912679805,-68704959699140293523701495691363539273348471830426437741601472770482955450221024978892125140440863226548949399909275000073712147365511982247642456490452310319445069642408155089263619122139058470688295639568492575,-56573734343088915448673731824580042659640921917329345252859472210495081549516567468134322063846973003372493466777364939611613269241721804439665233230384787250961834930038688787376274831659974390335553636755126920,-43112479965438088068294016842613621609642317656212085937925835190703242320462460989132098894469034857765557211340969949379646290832905274886975530866297207248369803582183770622481340971701672757459532462679956949,-15335553287284719268396270481293648468522005055016955578467169107994689936965665340357623497172551239951215616181395283250139515135167495667132864104806782498724979622637924146139397033428059583865066435669825725,-20477210295350751508619035507065454618151976172745752033247954643298866089284859996451615311841465408436088398326272013349594330951807939635721042423490864844456209774541858851381260193905863062503693581895522506,-12871732339484556914409455993716866258795826430239379438177182960092185894049658123683876441987586952613935891508472402386807896018844561070473319946064532136067142803638931311397794628678758118801851718111700965,-3816371784372318863898698463198317583444775870656460234627337081160068808481755334128410858671014973919612663444704848201265663407485802665100166300896378497933518487648587684632475507624131034192042296300069375,-2137104306489346620628879799594137699528828583940641558930012953463499442343269041659109887984655162715939933446950675195266489802767110669641050337755306451541242763465793957601871843702384367299235390966943055,-565245633513245018883368347140175256255474970131672658241002023746682044309354183892471549699136921180473144482482346939482431274479611702672430871191908062083831955122881502173153980658343738503801947083456145,-282354256521840369898743633090325289962747429460055634096528261609347146872627637878907716113160490123321127871003194408935816970514766853578959997684153361551919493330201361913964075138210390668968742688247685,-66527320856648631787330273786170193984128572578711850949505442311464674207994053844673200019321366636858890247570105463194096755247323328618754443249925210198388620435384582440976979271591322483450406306796725,-29522994538669302789198803637324299553824699061626986962931696794081458849883752756090880752535559263304083528979601488080961801032193173585774794280534152773881150234124807572993889885323866571553476235888575,-2050956836972885679404183295214549072800526325076271431256009162683999991724628691143636049898277632025394135798611881500336982110429148913119566623947667331464390847933478259939336477018562920700066221001725,-399960366110796523545878012440119399943356622954478448817274096269098594531340816732370542517290145716748647923971717377200731394486874595571474137012203204359619794086118492083802774879917358270237235211325,-24195091095879362826749192707149108956323038238697308845584236872672459232166478508790591349458756555336022533165961650874849576075939945028926366529910336645578001159914578115128324584767325814541273547175,-8106572370820179918018893425200429833824034437606606988498120402678874847079286499466118700583872374102909909021705815498990148592361382584732776238088387998963645109811234409410429969742114921333587138875,-137520990644765057360895216649409529760209162625777811293360213855268927008948234140270949058040170911128654183892222210661357427921927656364675027809511417923773477187652375547522488238680115560404611875,-56140735161104236036298482096032882997400441769955354989708793533911423378792390266171592659267460040458088533018641118405727031289756248293125910915978873116823702936620720144102794243988817241691639250,-1083970937311342983136415027728578848812607294818471537222056346082145151712866773429574335556699641030880012058561456806182293337683480822834591266292848018017365373749942819659576548544000756089667875,-188122633969416344902602436240857655757397967954629582559286673386535122651345271656376565528640035174793970903214227642931724511578348772916462590815019587747971896882731302083571343395329333741898125,-5003541163495545943131226098116983800033499051779699041435573443423356860100959481739568098810214466173366793352287577326424808720120725603279178310987745882727271193009972026720374588056686357778125,822706793135193687459152822165669408607255193597883146651572348437541140406140344926327701231949721775339228087161075654553656892260914397271915819626974659027873427439224890344827548683394608106250,40257105437501860530386424908662430910305081123593452768453943485358383506182316238047828993034490295236410333799684388335927811722646923323328618610037563767701626551135360906463719247107610034375,7502176275993374727697812287677596659317902559293732552878441339149639174082438178316571414670285539074655239030041143820481438660770475667284405949512233257606863373924438158132291701232528631250,187181685603620720323392774477209718140715670447349441210510289042208637183943490074728698264367732503605696536451952720249650738179229014827025145922146941914568859633229019393295140988003796875,3985627269111207407906598049823276206976475836916115749525806619640639006702816328635858106832067738044916609871985284345222301952697230510970858405600083852177927701167460771849831096465281250,73997066944990157305076264085113057262454538243725940588048808523035369457922552893739444348478352067791338527799733413933005553640511398203878637950841767269543453802408708014221236730703125,2412533198780210609255315247470373813077417647682666343438469035195270813646331967847054838020315868988544689721582419231794621742337812279864134576997095264708904982273631178573150491015625,207110132202420840187917443107445166100185850668255518632035410519693053011111559527433439658483021983567829964213647767932850829937921883493633977832617335388849378356730399937848267578125,5174645386089863793039086461047076362371389080629588233038659177958791963401429407848846619366418652988854199053290926289123262461353668991161286209287139615610044257417402409446113281250,55913748743184565607646166123937601489812795095723572406349526357822291133513930200434892384857874173587977273923364862574532507586851448244490807422544631438514615022880717123974609375,1030767892398285940134596072292946342603753811437328179855313093172204109512052792560119979338236464800370817317552594153169144245890033943739099087412957935039332134645619836660156250,23845822231266330867743013999099038838998883935129469156037421392865326400524507035734324990159224553077824138844516823496947405357589262254032133567002062677918486023467752978515625,74827406442529474618449675906595499662175849703301256108051742457274501512379880058653788097522633084220415129550658065900622673678257463686372753717022727496272139616185546875000,733964967705568892328212117953722699378000324824783412787575122286593598444247014805915031219619780427129512156757557147141164141186195058162925796057498121624183200302734375000,2636818375010769947888873616084485593914171665238667070418864088648011986196092751218670508567697713587359249288462875556695630643349758847438396605647154236017566601562500000,256897862387370300515545907303397128997639322955235752039217264716094203531818768953196107704703920703630883280914285868409906094528776052512442455940342986855468750000000,65116931258013863989292782010976781969111266971005562819824410415420197154902318217867345422052717144709780826588617936585374322045472990404151174370752187500000000000]
private def q12 : List ℤ := [-236785408332678854699015617370605468750000,658583506344903601469198308015108108520507812500,-7601405935966773288347413699100781711816787719726562500,-172486728810915253569094885352115747180053300857543945312500,-237129343194849567560819702393384283084648232915878295898437500,1251433345220891950376459339072149494624323014740547370910644531250,2546762733254253347714997450112307647928160459770733844898300170898437500,61119166825772370696945261303300635195083552993578304334945824035644531250000,212766306318505944026181519569074951296223163870908954646692552639416503906250000,1215772497013736515712382902035663400252337512610834313731585118581632721862792968750,8438822488304629879596008022535721873061451825683624237237740136836685003106384277343750,10611913375504832192607415641915049840718438348644917674952056474553030185929825305175781250,-12420188956064241172984284247406057138158618083709275582146552840693785723602150598754882812500,-72447775159328643470308173841726215472937174679721938730625638120855298425161481684292894531250000,-151615648305157538009456405612477109038686242999901846966032743587403337927637498690733280903515625000,-56312606515794251084779190606458523463184056978882760305309883852303001417613373250906305070600019531250,-88005867845453872169630707758499070665928085109351598824580928920433179444584480653203733342229529064453125,-401275535126945170408418451358844722956307426290898619421268456285162322732507286303123076231179534692075390625,-857914134133799734687033621946704022494858596572069914322306939988568841243102713987850208994521746185669257656250,-553636469873860318964991965215589210441453946052209239548938927651153936650413652239999187030311072837718273586937500,-47180612931298489380080458557339371071631598274418362305377711624056221273077881599153313127548707991734880444578359375,91228442496990453169170001717981718555012232082341782289411607271515184393948069772942428826532636466398510518626109958125,231384275524091588482145321748687459783678249835900878659128654629303910216809378555904626159724700861173403735241582849075000,38705799759628326899108183331170916410330210259430329847847725577420445182843548096146929117049775375596312954306548607965524650,24836232824425801300529388251348055660513754007261420854528627729849040661087667481487669488646302658864720862899294336184962831675,-6609925508057171650371163210347944176328429927624344570212788033967252002201748124409521699496869696731341305946423039305313249150625,-7708506112128904368767342244231843373730455381409883393622201303075208718148265145991753097673161929229680920924621103177297883674231725,-1079912930155308042881190565162225974973719841500289644374456752956603740605413560005319330146856969313813364021395441613471491055968276750,-84492272934450287650818757007012628048979925598536157008521452823347983371543417112178267653504963894982746133619670960704648418034135602145,-1942878569039872722433388202333677069544171479082451025778089077244727022341535514245122299854241472080816363244015398901206644167183403348425,476816327924794450792266580101964047602888198381674642822864428205134975649098705903888249348033138727974406426482475501173326468428265683597390,87926021170000869399917580345252618120727194914746418445245793982502251547274470987635010339378335601635582203574059313433284567188430307704289425,10081601147976007416104269915917231784622667342546780681247447570792367042428081972991189584446101409501721910492945342180695029627276872948418424260,1012159644176898892834502891694618802211322582357909953516175282406368040967633990602091600678192199805659117223745233629811263087055205232419738107180,99128964644071398540804190314909851598863191859386724125003917717202180872877730206430019557025924986202282308941257506056477872294949647308687474842359,28077811273757557342424543770317407210740586960253475153250940736947857801119791697670389253473882434402722175476723223580188419874603601808025591365793339,2387067333570480455228609513985471587074986592852720565062114238419333569890794902934674313537283243548020604258800029326888190539152261175701860720366566638,42053933361588414363662610107887412448162429435039251097866776008970556169727363064189389238983847203853902260610579414052022532318193762429940708877044569958,2123535425168525240117820662785878666032411406256623432140248953207813288872402756450819267829530047546541936068104276931922200696118891114831134295610671208087,31457754381619153995866939222734902149005786572103797823168064141637570317692816166971079247411824713415281113984975760138018973414034993420434643263491857160302,-8019847246715840684845482833887227086404877739864300305148048473370597547708539066602606026840594649102112440773886767744963065384085256930015606033078666151776355,-1170895808835959955691758939633319967352577962135813228811282081800664854911196514417467686816970534853069296799368195554595088815422715184106165117208340897418122989,-102640894710633414914824639132367418703847084129879068628612998844356447982772782564655897051846738924736065914400034124925375788074387004755633735581706846572455231295,-6814004746558947110568129160785983764715936330964843989551339671751127240906885658086647676744243131251463431685641683578441209195799948375115511083730785728443912392655,-359375198094664648512936922607411166176549471702761315923639724150945239936232027671442670659764882196766002209870061503159097855807178744054158162420876852439715028844256,-7416754369731558088516563061888400725605774394711310693733802643006309892390745642657500101586043561046241292417932658170552213620204871293467756677607226655404176159765689,-212550247457344575275123920891250122260650459646460521783816132301449701381507925428645478016138678538761334681150934061283559490250421908567220429513321313064606950463451306,-322363076850916949363579277273210437256010427954869599069863961349046847390381334362501941531180262967065494718669558852139493090205726339947023025349975866330150773830553401,84856089468077546671766047100096934540808876309691876451916558591584519066283384967441345189909623513881064996471477848769071498801069782345448996401679870914122039156561422810,1871312774834960646625233724634325271254501646351421925016251841477686371636249425833361489260135163115826676161857398397148984777532969374976414968316027870528653362686256733141,109574217579867706212262632133463989407145250562000299537105152137292592815806753469212213270881794712094762927624502462000679926234665811505972685695194105841521420230104979485442,1331733803907313580401688278805072047488733339499406770004926463257349447558569955340294476027057278817879795863860934875643680134225185618970933178626417571971001463711439317862939,57610316776562968903196092106356113044639002474923316969776310757191641225456734602466722727507279210484981050414064636505455182170457488000363185227318499306122331681037775573767458,570067975644186115157789560751640274791797894769650037745751949142637817014777009172616295332725799809428432219785788849833227984184108729050825070481110766941838538011198743557432725,20786835098391824218486912590526150691973334796786796622697125183209477208176086877122417294764187582828698556529177234687583921650352635321320900444664695110890307706739304756809770850,173289939152477987633297057458087782335241697452145581484097205248346137307149525408113656578610306031401803203749697145149647537883868312936294433468324325929831173971625590942597973127,5184124343794457592782279786079160402416997185072196944612738898260974093601768902872941639231198745047306886199962363193962115616014210147602077554286560167284977880793564307898701142306,33573651906092262777578692233897420455820603872590885198716100302864184288817860451408984968868209257762612154948519043459688896321098007329735652611781694875287130164082859373997036846655,696894819371834404733968537604619119693397952519269842302202124131059872394860342588486545631700219764999933750871858025744319149136540881101064553414187709138276371196631968258499452140110,2180983496268989356792669032737206266761417579038185108167678970714860751586767368428258989439662250530752916259702715170881090788396571163731810953433504531964520854593547247855641030607067,-26767552892337449949801401735656073864719995778349462413380258550151923601840224585688602922562143702243366106878524233798407495068814147241810376972807794229863438709400056460083975105938978,-737482685418602232680665925848510685677108235875455276912313675610936541476131130276804278320315737607174496441561886532126032585417812396343484358427595763233416403328186572506266640127573348,-3803719067121521990936649586178254183364910638809813523169877278502496087590113494791120418830391689678191729414072746432013758060914863180246021733283167670932967960927725678131390201484580931,-114320645306556942300192769771750324611817953978802620204448049853531065134304674077187763734163418047534983793333798362590990921175761977009478765774813297869908603523354840256395793300070053231,-2735630320963704107349054014717485474145533914621049858817051642087837781332058772931048093416273617167789653194645462963103765974053095531275704609443503724391543174422328282977363767738417974742,-12857183418355325590018959699381682136132954289337753973768671627145451185029453858235418948742399823381695544782585767717824426376997192658622241921829960626333253437917467422463542680926192253954,-81336163405184852273498513478926057870379673201010537917308420619313159927179629515818093814623898672589964222270892957602490453544461498868427818363016415748393559128705756119492020234283444485278,6636878144829694280051184615717149866046898447855234445874386387212108405237486015804569730394531082796352269550319953562496736978450096098620705522528962374229921000160142609606143670077313657810,5125541776285904807393916309920539509159357953176925136397520847883455405596734479716272889626433960727584552711006551455352599198906712846581677569151027038055906046049944746668297058547849954708270,48974348906512231607385494551014109312313385401782942072657854047616889135259869247887930843305687159697604068385004261666835019752958643748183827134284816860490304385745735390229449745851470191710662,634040687655324580490998927668931220667162105915065655690938651234224456527650766409445818056356023351925167736308311264900548065743205020830857332442335872630802364283842009342062726343356855022455954,3186533493640256982455732705827344047821666061283143242087106555865939809458378541294496443515106869261812469980087020104506237594983680925641649602361204757950001166579017155912267310321586183700036388,12024580721185112546689316122756216017072842982256960162706144272984553686805002254780479800276389019802073702956322026959240993002144606529612325493875135154424335254951702404959673575322033509509876148,23029695627963065265232822059772201756677748054007348075984594600691084558439467762680192806582854338921025359100912632402629990042635280514604884876883983525538113785350785928620222059598764443477504936,-126663102043946432024933352959137464957897783298340718324146213766459218935652513885227276800378964778456973004791372856292961795719116036172020811038630937631446520569233716914883925550063553001157716920,-1913448107158300651228587036677184320798677356169864226293258453845747313105742462818913452652591583599533306157017525507482274280259241265885380916859585049001811520615089413710434456107322102056900016264,-15257274293270125344555595625663584581536265155334014725115101859337227595921486656066763731794362001440305970783048192793633768368905824030484844763793181886459216650562269156800539793868680798657884397904,-96914510035782429845681682996331433820426426908392012395634658934240415990208323386649012849094791560348554030539236019465102003308378020980021556795407342200583613894611740510921233261058080477126925731700,-268168383186051894439764419153670428806333110810826142625501003428212637753913308930816430007839307995340142330161471548244831284627760335156988307621892952691611390492123498333413325803915218269937417750217,-668657259701227965562078531925169696871736208944206925671470630447554062663662815677847623075428571081309973470078285393716434356689163020707616607575784725734334088423419284026491773363078324031677078453613,-1524974195295298706672259698587512425327007594519537523439752086920695343449117301688737377928739985614935109938010500263359908048627104445592285173238683645029888244429429458652888369164593807996883230945252,-1600342469920856887238093166203722400574298067823072970525547376392265493448374056868640473751362514758085222858404653933425817564565494779516044852657168307471210805793846523143471791498530706141060880461519,-6185501730720142040092241504551757383974933898805915370914731596339410491818061380232840720772030884234459420802125158513762522681530740767417937309633416783767532108312367460916492771738294886781556227694633,-10955852552434743982210554232878882247782920612936034409751727695919210056452183482069642340133358001567456139464234950028274808357363217962365411777583568564486110153352756392601821874652472164438936886122481,-8787886756234050389961716060461551326218608509255659861203259713930188027689975989133023139517889526565118445680247530718098132305052478958291924895858879203171069608785789933188746178268395599497273707945448,-24878497492173144147965679964420604723895922142003275982302329225395045591456120785314509803437233130438483043704291742358820986249494629694687429480759452177620952548136139579279469018155892514416812755958134,-29102608010515179420821870887756321807429886793015152332710202566993727593865028528388749845934902416805566472781090998277611047694761262938038752498116649333379570079001714224667821048939748052357381771850291,-21996454262476302450203607999647279381272153965121702791872760517525468425293997319426941204962941159498178458740294670822021241406442444279844200825562037890207181746626566761406936518420424837254812881594039,11336570704875316806924306202811377879250309279577050077467749616082854398927027258474533082963559499451874019515422388581890570279147915640684644728639958446857677303351648045813946311020368286094332384662676,47130455583024663153047174528818243271285546233537223529656739816465192771670927318618671861169464815980904525761040300039620520657336223159922506448601210227078147404714429585869428996830953556044526003221175,259283200455776599593256909764384693370078519334493348900678537423033968558955841350096722177865550494481612594716989107059532334188987161141332055887597167498863267579109594910824951356294182955167318976003825,546836590397898612673172642075692545117135378266314008371169983669501548144809275741261146902526077629359712038762092039027149010429912855804264599233946441399944742794587532940097076172587716152959884252246369,500981603727155258829730544623345436113860519391091513170351592242552677188621213877068678338763621806293158629796428547753247957840099081596298280447373707368936755015294562172132178544200976538146410597293584,834805592062989100242597861706923260453719451963351856014169630234239590977709052457963816114466337001966708903193985895489859021849766876517639557870037704714327238295685427232720055577687729552077192866044621,1295107892506387199089855257209461240228866986514625638801201701481380019622796743664006914355390938887449041427308228392584360345189192255790833147770812695977435050731626508310982984579834588336320131095262265,1898787005094937738146455162657634433764806619139944958083067933483653044648007748801560079458595327625708992045452654541772208887485286973062457042728911727880795533791412545219100435452258666054155307338492573,2660066205181276587714698393638697126738995649203883353571799098516684300188688224792005772529729090961473365144642893590540048622669152235050231113015017230105952781543163766393581857977766929165281153016774804,1796137050315920107944337084277893587367049359949172830235269314737033070147104038817280599213210233375652537609296653932259940868707769151869110421507595182391128277291453697938714239448532510561036276185950639,4708741664009548748310808739917430771203920311720318575460298918386277908701301018464552470588107888463584588514422479135469236468106511465558315927766584166602105816353735731975081860838976446616696306628104067,6019831125669864491010108869206937217448254805009757130079158721984400213877157479140074109097943366177589582168218169350808322236833704214112608231463061813720636118189222337183900243449647616200202282742798427,3761792181357832163967004595293878028002202911633981496894814824297322379688943989493573818047060610109397519310442882504905374871130358711676345232240184113277287454478762056526942036166497324277366086817739576,9189925624116039727634855404299032642259345661849959577806382516654944876908891079153422019301145303012695204903625644242227741299590687926768948873275145845769850471669741543980598930234189651671490491970064338,10942335307489414955452967465365664840598671353444214270940446735195837458948997315054981043048548635886500781746387486769101352681551925504617189509480056840804283794746306377098464117114694616624845848104698973,12644819293591287719080305095493459570533253092792598370797316597849396066518828909103904839236654711561038303767092867396136920335331458717483760700293485967008762037196264453496433800973871615545976757601028713,14103542342820822942776196399101905023253722736661074186233627889568293837250296962793378219171306672262860122071973757421903237655057853331743489024033475849182334082701688956161944518144509496301092935562298228,7544914773058152937119977496008998170230775599346803114208540943557415663985111583490293160390742712290939633158414268240562161863749756235703680284671868171809752197276408555872646110252791586983082358628519311,15384235173045204737803000944124717410234771209309151480812395719375562801548335142742495140108917849290624474477136074124256216451365122792946512216990681772665278614571261271532760869369017458578458473865898081,14832249481838837682639846218999098751545347480559195474735209544579262165669064214788388109133125646464413146324014343387099119255179228878502596323773754341423105067334158347139941059240701527959997125646905585,13394923155658951270468348155993654195897370356390418566584708914091838966244263534981924760528807331959933104791506549410119383248169598699709652131676403648761609321874206591178908800246417507198367102052809488,22352304883435100821761020345024546210644352572376394151878450536766125434405773244579521267632699970942360451269915405779216504388631563386362503833050502813290555622468128073088681069136761246434427630232617504,16828624383492091618602254833237111863665861813491183283393285034500149451499989348276788459848116752195102096059495924593000879778413064037169308687956212828296841726772898123065022484753960219396658847801368939,10875249552649225366085362630009959546897141645267759748851739491395127737581274731379399623694757921984140214534630895546356875698782340478574422490569379370336243083836220385144295864217803358757195347847952055,5190882253042466800529658189332024416451003072806685517704806218109825059275368763570995903968658924132461994055595123277521319572368608372332818127601508201591085237682402717382106009838154144631868933538424684,186035918738870523719270798488278522636899425630192342560439232165787512310210002363776200195625538273364269190334001290759804471291856150982515945427746284061166117842762745217316395027653676065259994205915117,-3195913472368605737797343309200814590099621954241786008018097665309623083425592529581968339332409846195324597952627159668543283082627321612716457517604501848374997121320177577596003240351471643081541153428405805,-5385256520233003191888455189920310211931496391923896565257548852386281448150300361434813077968079753515797059749245836774121270785251778622752357843709630815230073541465058309814794096638062990085063511692829429,-3152143659736625373971206535984722458324478310812306998636130166326459660783863400757890492485591283352250209300743050305484826608549270102048584861117246863481454152208877682996014876091284127173422387118954824,-6225892242234199145723580525684340482143145091074047389261640223731339203530551043908042591169146933272550214998050860299405413916539672911624399141096198701086407859458686234506464329732775089523396495836666190,-5494968094956948766881185601475578873719846080524828101901367274640547721719411353515920273309796283801284509918206074234974151968818725109847797215412588648761557327291554258443319505788848252810346062283976983,-4444048068660757269992724406001794528866201082261426824160255029772250376821789206966550166745826453662948316823285328560770612692449908588984599879354575215225199598850199711016507227255640060723964405660389803,-3336442013782727658743394943004299228737548742611478288636703400038492178554924274839265347591551731754267481026190158742225360968945864373381934797950498799109194008579042549903629267402329196617118378852595516,-1171398849527568076146269714090021067062004347896881717546764222790725724106810520826327181519816581067476101689146823702453177514755129831961242229436580477563629715343961790370628355868199943845460062098105893,-1545685194822455169674396885106503173589643805635593520772130015551236365751794820852843752881848891744831021479061208123189728639539156977407501588783544541430526084642613074592440210588670766312906978041391747,-960896044823811331253150007314519076477725512684712785514782129937723204473587060626335870387461113908926243042338087397240444234186243538520049109370700212969006146951531529582583265006269728542294883946131955,-281906668018921177410407139826453920808772199774633799073256691994256191024569661117397383278309119648775216794264767067014140510093228186003811003739715068699563676832567234050217593930745829127303540431339280,-156255178609983722603269281589168092956200282124414733559110017335408838012483290575655201343883890854946895247071858163274535589976228309364187085115124571602209068597580959088047271377111237358842931958030515,-40913551176083133171197630227323650356859911916562747282005422967212106166544442958386972501158126801461378117281316705447429905571211464693728075868201883245552162188172321182646108359195736359683040110097505,-20232416356943391365337415589605571410580802380941163631218244840312545074213656423916846555716577486620834991183843301183387298391293520053980118952461534421809334125644030326660221834280768552714046689837245,-4718603822804320684921167387216276909917684597126984198166822722824195383428251648461461489614344111941570197948199438932897731362974724031630952640974775911347854514570313825742027026317831049194329495731950,-2072036953019321077828288879949401935417890423876520169231855230083896198968419106456360986093820566374326559397392314429658459193536100561865040250812148889827693774060689859832309828869169352459762003213275,-142360995222717056774120713816419844698588912195713653532420472568583214325647750680019070013712892406924449500428666212652526545377881301206735975880081873043564474780998116567282898198197760033567496179350,-27434752482894187637408331583648751673862922339664849907567182752780045280269286416441215689299890654206523442081942572254923856216320373838460020917807009586295367930293552579479076376770105890226687165400,-1638063054683577287598850840287296583811652846492515430070611681616539391792975494134404049357138765566513481973165828491182359048306435324673250755804869116780087400380238484159827680346943610015478661600,-540659131513355092091517344784671200161176914532410631358928484525914969153909979653455920513709362533992151832753692834832244125096866417573023325930952091329265746084711322724357364805673859930903310375,-9005728505417688351899753783943771446473897407938147109313618009604346970145566308397721696602407601889497556715977459121909156692700518598465433428162245634436536758609524584859235740796434717736247000,-3587263270645541354083383376601782255063339166777063285593519195405109968506560493448820294496754656162323105692238643315898453579227242732431734131945833565906536380825803233273900550068088988853173375,-66581264436089731507088896801197653909872675623258753689320999544560223933189845321998296721936303490816555645443836982494393462482029144992746390527297228281137890717172061616282343874568030515890875,-10517347782560276540033269571888258982780379637935913414367197203089928183137049327797129040950618233866416849941192470124394632216369480256264322157337186910304849086813183841552165616294594063928125,-29107273793455504880589929613814690496682813329380251965421868022677427304733159194749048096101593663510782008742400886711282978644175833719334968820324941691835042236871083045872851045856886975000,67728038343265849545232846706439371225619143506469685150127428228297827718924373844487085537654390660470790452114081162671810973681340784027998375391862189555623728045706002294804950305149153696875,2905020860390270795702981142038272685054230442841642447833482026626031737659178739583187475388209911709830100324945645023263720235679385421355027930418037486250502201668547477547148192476045915625,516233838799071263033684284786897736447990285267100609093031969084837037002676082912504953493458555539918089967116407427804425996841677780382018877979197654663530887831228497890377305605707353125,12514530077241452702782397279164118798259876386521009915098649623465251214694432451930697251405872660369903221845474503575084198144003565807149956039808466282601114202339560341369758055849875000,260726291322553753517481104342119006668257218216859584417679257166589307055364189520361046131663074864793184650865476160697215429381928251255294983347141037430964464875475997016129186862140625,4751775631774446821304866665105314191293760230996570678074635004080839395569419658598251648760117934576850842177511801922680630306641237516563970131210808990594060681353778138476517244531250,152335551150718971881121088595074906871546930726272163215798459577318690043233781617094429570605658216111622897162227021469288416455623986867882228800317716474946209994472249648074071093750,12870981083425102166792183297813495953596189281914499959358917428558084038459182348631206099060503966554557215691322043933767724177557712263520398730503184226817167766595844075516593750000,316652339975712674880803827655610652758166121514333583475778305019088690944450011187842315254044953977144638759350333138178264846010541367446097112379223418700437194739898561870185546875,3369850194600914261144451698994595595580441224523317173647430822331261264609210903791397585364692429193013699060390063667918065633784367669435601659749572399930818156286611597392578125,61188563248711376888643454748414558258391415675006431365494725853537589626673092650818914461091342504141142707888295050334940178794700254329362633684679945969684202229306550654296875,1394183995804653311167555477499340734206936075981649411872700698791053596039753285018468823069643184299090537345661930264999141140845153461223888414230514761155641981385869531250000,4308407058169829157707915439694505062139610303535672459507564097075876405505106101372412851360924197066188252319683677387336830830174965276787466811415312558388259844164550781250,41611057759716135903028406272061568554730826691065843825823543818555356085337418326405984678974717096273470300464132408255123846136878798792517293924587789084471649901123046875,147165997892731136566875339761342737648278785262261658516556845863951347218303203854798657617367332153461799702499038532562845074767985889851688163263665492286727575683593750,14112119613212984829545615526589940757432484171719061414484402502058965079286292869476948720127191220503902352890396449263182806965775126087852854179185105874023437500000,3519994302699150357492225621056568091068584716892110665200125131745402586486227168702768105212200550817073329240581375940795305957440188185493805430971894531250000000]
private def q13 : List ℤ := [-27907778990697192114733159542083740234375,78978907956915016478525708119988441467285156250,-922161390661613969081030628992150866198539733886718750,-21141331026891640973732157759556146857395727634429931640625,-28229455364884914210859024928556302084677133590221405029296875,160535112272636586512134861466410175381123693192465114593505859375,327100902274020713627198345295515065456469075008475189915199279785156250,7877790265584652796944265630387689836358099157667603000771262664794921875000,27106624536238377105359264774074556015402726777160345152615741897506713867187500,162324378675177575968988751030691486357037804549606809369582447355859743499755859375,1144144736494480696250563699334949468554972686641047163198770458925786258290924072265625,1409821114970411931370990767466185479264741850888227812959182011083975921009233569335937500,-1805799880230428287386068062956762880179789920682048064914568078839158904536838553656005859375,-9968827317555926113332317868995248322939955368561087244284058377414350700693871914177801513671875,-21286103642388680911645516098440542207207348521039781767112085168631579045245719143937712390478515625,-8464850826245415184190084948308615711571149561269146575424354922894746563598616323289026110162187500000,-13503329956519305226099130554814051924686245585711227933336778753772696976902827667102234272525394714843750,-62065085403855662261612488866300066724301344533412829774081596679074264473918163660507078003790498413289062500,-134633915659575716694694348400334306232557391362020949001273194869448575796229045473229648490476975154775976171875,-91445108292609063216113744522373933899043548250436841458988871094749171356067495566807772210161082778084037170781250,-10206852633837925551944257530126042221874432660476054490454899010276392886936900166998294715668466686541034985882946875,6244989623721849450735639857169886095436488585865661998531379840778641190066459668844185024712547876684641500721057022500,27054108159220605984125015722595667950224417037570229258381811886717119166387231568354224921417389504295701783829206802785125,5177282152727838264287632041777760257348646808719542737187748904551772685722228702940343507884644724247391762001065574022527800,4313991725898270250604200284703549962006688224113248889172198399370224436449633955249641637180240951394574634334757797508670211700,-137147119563706777455875986218580382033457202964603427909200841558439547765865799077336694973674620675938697682110226749418172545500,-699940047741153246932047798381844124882181735355254493541475306255651000275759032584030517728604096297442207257303343422267137521438750,-113714967118335283914879263848134534231230164544909130515870196648462675406837386469825399371535491904155134968634370803655299772107773075,-10216091972909872113178475136115755808678461623530769801115284748520792809790263577826123054607035866673896790650447418546443131992480098790,-450013907486299944577079205933257708179768967541639790326277604786940443296797485156620173325062552463043501753883562814935786109838652720730,19339216120437885679881156945051292753670260535571095944660855108188819758634673000802515882566744547639349204886746051859812414066112723749625,6191930082827596379063739838941917612549307700611303240983412141725179706883046089912324940745491921832065890904455217597570907183300533458178035,813596862248900800094268109612269324889551317755783843128890532474709961091471854472072907500487243427039599155262945253437383401531877222466261500,90969611689646728632879454097677546848546386849140138335087833567720548373350690155143567903041453670702292213409816675216803161908781203686463311620,9907207745330659917393509376061873379819034454893544615543681862578992013532705148861811611469571365115007791534059614119134485254661614555906710588394,3093252860236126877070583073771562567489543621671167912677100363718557944563684092650892368162525408814049892883736425529484109549342938903727516317843036,289342851866585009388072734779375988507706815172963317852586299052648616963060780648780057751407044087175166758810113005133379971195387574438312508247091132,5762744736101869750686663053338063409691415439328175177432724882551514455965636375424590734522886246975081343274830202137046521429906246666276655008469160089,368758272020786094560634048248706829934567954666678134339085104136485801378437122167880315376137539729406059832071776587842357696182999044519173382220290681819,16614098348009388311461647625998764545871189742924305021716178484170366645586572898201392352923590262281524407367148397533242821573887254643970415372515744714781,213100108099619017498862087068171605214334318617163691841858991907536682226492197461514067014495671128044304509937749301290201863963428789512932015602624278859384,-49647283009718804515448615679648262495570330011257954501173228867972070207824216892074837505196565977880506489786430932504949179043254254822947372681070913676281794,-6328372437747095509081248550483684194690244339525561289242445346144883496754417161981166089123139491247300268886083577115293577909312390773041445349315481975420976298,-483069622754799448079330618029591914069326599381399149207289301026662470775037144475659981284941538287601509440108541239349937043970001863877495554332066818851978097760,-27667472106891632879005522503132806946957955635016229401555856165495914059192634196474249729370323311232073510971356899112991956782412690356995782258368554003387927570332,-615830571444828307470156888103640312891261096825174936809702057742956053870448853838324940046351036529236799092044180642317366604901170278945593952991704448028177591697380,-20110630328498924478294800142408251066857985190181603572959553656650151714845992885420776950597721772809096772727315383519321568863009676583972223586573622971650952430685344,-80006889688229974199259623343173251644533048519540527206023433718528531169706312585924052349470499003654998627042506370397463075537833833512045078793463518280528512925698268,3821618913632835937766670707812819688963634310304183081808294544002628267628451993778686263808628305219930851262584846939180810774646574363102214970715867424288764338331118864,115140751056479709565242236777428804917691631001575187282576153312429951725641861588553917334586518104410942836215857736991859626224521003395495772090865045296738735571644925428,7366056864398700267710026264866633853977252560255769848368720285118692307052562664551576433863796055967342748939485685823217368926407765068890514956428809994697305268825221222128,94296670155596942058373059364662232929498158316310255955285487770170426289671103090910529442459783198990343683341739082042636744089459221286522376247708968791576301940600950344044,4251966827154859049554257954911606122978439574555317561423035669631354355618689616360211823429698548447824422783981191580854913846155073114115627732849964474513187752300089609344784,43687904128344291256160540617498063258662055609351779367333737864277530305259960186308926476939471011756200559577463016347811658881758054632863882558842660195504519652238740506430396,1651401408055223237535485429295855337354379443667777140207997842889642953751512839227480734648759226124121380761946984502444259945283927871877081210655614205611003454480432535527235344,14280842015648284440325216991567807327663580262274991306560711850188415639876781272407607185404323849379487442914798485330479572666733455732186639632274312431892696080711996889369896468,445702498057190266600166257132762863059752114139108508229078117562519247268117574675166768026552411335780002642851341533201027704700069977876259756807359964095796784141188468979814017696,3064416883453338107913330714006216977505485609963397733707623152943658272511412116523471887668255549654660436158211994887355741113308009876453145198682048017942694360878545128000025077436,71105173019055402390741877194248975388296258023592023776800254223515778594229826754903427116943168476444865233579216699647552947638737703297324802137988296664112372480866320468301104574912,311713022258175487704483922102433421781685500109010979041224798699219678597283353076638586166210983580480479066321292946768382880407205396929722226676787690605875107120138238579596483316180,2271292174935419266773511016019525853162512685453719261822192923988146580986550908048145492837265860105816157939721546523397040002835364970652008005928470988525475798454672810478488053374120,-26975754772004133323187624799208452731054058987259245788652469581274005733152600390563882619507085856911226928732409348848574053954925425901766896188647356894304463164280138428601876918278808,-200029074818643458760796497600222210778509058945377564814408659100317411017562238847689376960951621931328184111261463438043866246653050475585936386375828617093562897107489444034787867617297142,-6747285902820247524256099337930135929401200423256017372058538998044693816660671350640288735408253682392866852729469418193654476990113170979242359752425127463654548715097831893368378780834606508,-171790838087193824382484278069974263131513669631025837479580243697914165198730910768778436849283885376419812585382789102819215464461572913920378647861700539062292979439809271097529399118855061752,-848246604475160211424457113820926089024032816649571718911140670213704753890723013718483171283891279877415486156907942028269066998658249497963760513087003012364399816128371383787422540418195081648,-5774241761868773327132014002085752979237690668677582850257110928322896249541354748675576926761567514426501231844200803792827310964609103394999608714026851583225748341938011964535967493026165782376,-2878496542209221023101288367458254964348654945764020064233691555148410023187063328002185595506915937480195185121473426939763030554794958851837681740925556453942438233612780615222370077970573867968,306485626452961967410651161173576679325843908842007978963235646569033175619400465998468247003885658826609089782560971596296233569326856588023731165006058010733071499861808297494729236650795736115880,3178372287609728832759797171462791936621587008404876093260498483340898873229076129300271999691391806929420339820069357413188406024072980859503889903818628521568053048056766634247260816466895890499952,43464253338494750302179880019020110392113426347105258055007472650304996252436808104718727011915406186125284421732699494902453066130945258516308245683106597792428948766412820942026161982378579888565160,234245663288301415883065628622877420762887765837174047402331757827852906819302015453811171966533681069537526058713607282085213301866316393294345182554264025550627750430039100651841334426002009460656776,1009577591516193789991974365642703845790374009036898864829948121266075685947032595699078119245641474240992897562872157939944733883115910311183808107383058141727236089022835372202728218949435240309963848,3102207207470071724121774345805405199306457693311912872972197415470157385548216162871189979896509204399912607844466399450618868333890463109892903276299192072882173002084612767318289447861161244452214552,1805715938069785576353118727966934415604547348541677127043496921418786457214473261192565411723621931369459196129880191318233637088028087525505473205089280629240001262475026494901844543131359686027561768,-67078659881443146784847374244019056575493298894434454166109918796964056698861060449527459550231698194945672435775362956851234742058237892009521381329059507554423711238520372535947463660710022200784938120,-688646565562670295049906612047336782434008120796309100697216509918638764621608550983328012787924495792115660311092987681515013487714369110606790813163705674789527610932945578196116430622962246906367130232,-4799062383298184250709293358318852117165129326739823045279381068202358886066962382534773457213160867284415405368805838849049466788917817537030509765266533434478516529383916289967980044875291381020049517016,-13933092762707349679711070647144346365510069823046785368028272037760224059156672392802462232917502007651497398003396185300589249627250965334202441781900831461427501527373632211620288172721296794012375144520,-35752450360838362913300707237323103194490396940858721027793147116505511117609930353768533060701847740347743479326506675162780711009210318004444128449313686886802362371514998512999141082408020011445647531736,-83026354652475882969881214434087916086882352078285946240720998037827659760739959880570119418872352325374797453681216584699038215714800620597571146367076098753140441853241100641205229207465287767242360451032,-88115558116066964901236416619023492100766474959935957977313936485686269770714692621175911929242540752778726820744594729133459159463107527959120818401563928851124971530028274388017781265294941708611426776444,-342710134454117804800705263495211884304219266894898128477334147966176531748492423810019634372223991110611125253423611215590359297535419535160164751623465032297945644587164835030594688926455311356508942625752,-608246550345243496383177329152534773934805482320554558709991888127017949755257438014638986190543368457258399007234163693551032599779713080310881422387358098008107001838157851529228450283343642772196325350712,-486779110193271540843313081713521833999475223477447811730507865230028203994578263264638056646645189306193750838913427581241353566170601619983078849100746514427568898586839798059463350128113846947995951528204,-1366858816557951845597159901075896334041231548893220973909959653353766186801359540939429729434913801584546745506407462651278732479197579752600993290647869046962252556425653599085056241847430292365584475807432,-1565984139070353723011387234719074177895262599740748184235273446539545303707227108104423293666146978806559570612924304875607570865289732021262273692734885520824926839800195955314483366447595369678420213518984,-1092013257512262093849531930779495467398233169078440715847001387419272020570402754681241798098781116546084369025303233735992847301688949817042442835253315607831130440158269666895365193735943877715671108223880,908861545044295448367985733636788111706513014905299566377858566192390461159031669978131746290159288787661807941053060407045908725285138052451749375508750016958535734763489929650016682671933306769605202988920,2880591693310137686469958536769959141603222880906423045898011096382876670833517579626082287161756066967806203575865108765317478423182481952853836985988036653939891983768946791114407159533624412399111800554012,15289034230583580289347229546137352298508933753398695394789590650870272328218277970893402415713378273857095926378591735116064094063078612446879364948382492470167357155566235789023368266195596684984078367473944,31740330104472026860281043498877106819851589333904180430706883220656329795175057112017153698867897226971764322991182165644939562319308939178036775147862449822722415633568794472980317383111791098102876819375576,28800882565489790806141979124398197299098800984401839580900908468852167512125828409905218940270901866063229083721093836088401509654556302991697428669221058346794744944481940327155295725206789761525077190910708,47675992491295525735734173088064632030688395526392755545762414088025260217998763473857524322415831667241023875277759201449004021729650933276128796244912743011291571926251680115613956013500874113612675510725848,73624669159562695645582853385445015162196101420773747430295733139546485191252431073023158474789688166262236383556780238795776733244085573378285213470692833244391167870770715778774645358328344181873807931262976,107629536441962883027863219766091028379438884358746192762882407402529513231359068220507168463683067208026617050017023122104845556040175257555884073714120291081860308275140496286649848387578016708031318963048184,150580625351564728884234981745462018779168889285691637506217546523091384833666284230108636624035008379941328779152277461082184037194460209332426243106982846437623636722885002841146353816808139393312404345743160,101685973404529792597171407522119302488792283317856928193918260327022632993221568820356307979823114878539041145257310350869323659291921713231015511455213391080334264925510353440790553259804604265213684617145332,266912929428122964047707635201660237332525888592950988266507096719060340618618375243511629766660127400151721224210552593193888700267188588600757561154212244433439476422520310854046460518426498984217564365122728,341883837124743880158940706971839930940144722704689670471879721652924526655620332570842867333000136854394564462003240864054066462283700460125371070524677592347922275185815547785912680635896483608516644681949800,214055233593258961485181159744518405394398549509073803426656385253861407768041896348227996975877832483853796676044181435235336713166478738658278539836616388409287666313251411371710613531489636996069921530213604,523592263258037693101837710307368229383249048142864291894538432691991279618854481999645950201404344912508125788078550404982583146632109436148134864886771417416166948045522978958641251912000579122632986243065784,623453139430424572874626628839747212556112000824281560791224470565435891237415337956521563813926191260023666057593318800342472949450451955517539308447437312244774338966518106951221314089263459410116955741698616,719294221713486530624132548946275995697792209410033597762914370470883180929084300843717958890730264891491283524855869056849848483290191069457081087086588070876045358538521065288538370435879753025296112341700600,799480141875058044650658101414737627026092595856588185862101625766621613281591425785875892702748939589581681032337111178290900572697952547420729056776029247156400157323706947229966510368573132756348620135642488,425345606996819446633385828923093475277922320436152354859087509922682478625662740241224586647750375530498134484477879256155082268009299438183002783342538622288757641058964900685330485919454194934732827494429500,860636810794502748852075336887948349009224383218583650687753855585224526015570864107829082219656167456063721032724518582792541598750273589028899330308127182008132133951776833957803841924787087283328346766068536,821299514330380414455000762478505165087577804148464498846448184978455687931906145005603033647550411982489601671320810634073657235457842148611115745046389109255866920468455796326661477701318717857672192321123912,731701672356783131175165741294460872115088164530886945109633926284399405698101915580976843872809973690521965247758703981859928694374323306733056122302459420288588142983125684495096266818089659304606865918255216,1198337438174285093009494571288118002826777551943899118727124023584509940982337431064419777213465326219113867643203664919321884943923602354642226382223695163578806163019551221888913885268378945872800976293890824,876951648187488282498825243082656214810173961375608783565072249806260095290743659765350507712723647323568882536804383719477882113531666268999545265108734780805657011493490325926312064973663291496491565685690936,537945453333183797763984764209416082020140870206094072773307448500465693801186129932947099956883638484231584965389650998378571928771745203209572564897912964375984195828458704799925000294774423731656848609554568,220995966681059828438013628030783530154257290688322956823680753855671480798259753866253952238141435936462364333746719592836561304816378621276626961317623048547278810630966469507450105603684193021381909746686600,-20688213638112315923515497772021515499926468654992256763444997260464095739646839387895032665253893940969515493086409166058334829252104403810833930772809382778261120905438178204921560369872343508395924622006124,-229554041934520106673195813185378285805583750252995870745380992853799763134774248217521008885173881785428583573996687838215539916373810400827632849244087117998353117515048573032468441741763669329335782168156856,-338791898297927642979029648030738741028360654946563929847652427814593437183878322249476271793098758949348391140642596814427080010266110374488954548870668268927122477553927676775932154468052963929712032048817688,-188694251779963879864592582713849684979752882051795067205704942671281972682467083448268621455762834473861823085770892311787643500748862199945671012974300996740074686268912113462366122415102031692692726854099964,-362218310779792634215586901514629555673674596280025927124091410775900513075663150840556547281877923976065468235719610743192542797501645486685662254356686996904648963350259855298928320252730411499869615062412840,-313366599299778189775095578853748068257363031868659441567417280998959085496704011593706194133863927547123135495090815401212989712413757553307519742462395707768738164785857514995009387059387082030977906237466984,-249481266459988742578577972954709206645870912212349263512668923938267823992368576490670171825062673527560101375697688903528588691458040222567643321514810173399298125035483846030525839701087501579794203818929128,-184828100002441032207283776833338702635775230163481450584385531869377380321705009220154112665830063494290470503202510085032711776504318800144695553420034189686922772795705915310763818813642253248865645383417064,-64130357257639031301807198737059239284474354363974032191330285663818952461314719046150242748460480513994298890937183449372433715372313025566077620136742950111165968183796495211345263548169497786614352835036948,-83709328766958759323720370666082981039236994759857294623335845917496265027458484572219436928274643958962095363973332287252139818954022144211034133790881018448868841015267008358162794649567436437011042544392776,-51510834125411382370413125227567322895115871163564807834702727953158520169298224970875617984935958109965031611669180297784726734802132515972669417932597099715158486614185299629202579391901230912191038001099720,-14964868192258495705503615856006705968532002265417851198956778183332245477377274249435158136715801379226235507410661487655855168547881822873236355788126282417765948064504882379244035968620756238635288953437100,-8215756961115700654868960384060416736333569698312590640592817032698106714120090024476002281796511276954434039971007577965596369498757386967741223197397054454965459733258943459473127866085481206698036913422000,-2130895285295227731174294452893771663103125498511007223786203664123561934208302114257062160973680139032688074761266225473613723721773755846700197897023547645779769434501759437157202081429366368476620024959260,-1043759257738988097171351857735946591529149897803144315455631168070872097874282781675554815733026578620307584318486305040340923932626020708092125190860040731007735026636319771066626581710387388523536989069960,-241066509423364329920156500820234043718905350262198679996207945820465946723897884693978920048045426582831387675328836890272206406224208478433840270337018016879107718583280823087803333639375954382819756218100,-104793101576036809560868018299828360049809279233096529027736748226848682006529875470898855743317555602019486928531832192029293171096014502417610649639224364885739948008999789785953188930126481084897490571600,-7123412535899838520572139483122328815721929758958147541446836691566055307455008907433369417220831309447033825564011521585423479228414103918853567795116989810259919918607059662167205900858418267468415329500,-1357011391799628949290322481853132139758497546889149710772543261175335793524080206673745325104933057346729191703326926659536833734522992992354298358187068421753287927885015895043110771528448726388866197200,-79988417298381706817453165792712858571508304936840041194651051743933811473368445870059029388071510987984931626782316714344173589010305853796614334725171609718925290273388728617695560325355497167486878800,-26009232620147853521657079065327395121729789970144354101473344526181861894174024322086627139517838221436765762295230622430005416726504095120261429992543676053838312875646381009565729902388740542970848000,-425271004865667421295285616547753517615116228658230304693599416620456862010361839825846573878178443835944728984188138611463088067349377212616942798853617251568705865658629846937589960645805047451662500,-165101182777320370355999747046624551050720512583320893483407643760333762165475628317421031297368804123261065369226010727752431997391573184610283386003399343921984539399146370385030174632621810678957000,-2933288935628426042898654511634431574081950262674762940969362925474563898850199283978621804648236395457331875409839148393102286542535495736833263841877118244759977358482532733651883788762558261094250,-410925906301253946968851700272373724560448392085034641140696703322885642914928653050198129269305535890027954335310475397935580005645264861018942655867324173367484988290838519402303377801831769605000,12746003991667994434377483084324264962371544210251071252784840393136208543298686701068818034509470554936112429615320164515856164347512149441867692711434003410521236501156409664201568542238713287500,3850413309644789965522282634930489759389985373954025641636582076050716158758594990324241897843034160338433548786572507997650422548156689959034693034489782568697016256945005725997335947927078475000,149809568293073780379375037400010242376197803928956175510578065544821952018614379642327244513803904752017105925699190850596320610021836806576578629901109816931059034600847456774320489325887106250,25556237408197974426128495219715664473653408759866740262135253520887753743008180946853836316581067702146970180856894527821028305144460870330294598155402371045305406838799358008311519923592362500,603534834242504964888374323698164437112326445608287400760156743641167381269512974438030576753192611874284736973534421571556474536042689723469341882175674275448209984872136429274489658009250000,12320620508522213222851335435765556121746078012310125626143853455276494722508763177539827568166911833152481450842094206046661520104179287683866742646376680809366723955517659099040584984906250,220631762071398079259138503870267676357556091038240041346904345753180092493737560286800758412541248620789119164014443635029897389120026434479614817909402785393773198261309722836757506015625,6959973326239209893756921149496482561410867174998524931871900246697130209763114049066163111148954671636899399830925488263924233579183866525582083043155430680121401295838621771112429687500,579096308237220507181988923385878197519393437191046984625146262134579476775729015892612448202624721253668068346858180297163140460807057739192822207271950134052676813257099039001773437500,14035553381101331825555302732803036258709578549998129222616288346151582498092801101943140853501637097077304714393805446827506807735482876784303418890191722412902775947885188720312500000,147177230095195030883057909652919951731783417277457644065145634978477775634207545510754388564079228439639971949120871177802376225863861411902275708299567412936997065520359509902343750,2633269039339270098960162958732945300294486085954084178360029142006081372590990536719529696769686058101635731634741819635824953672725069442608650279164621343082353546602366679687500,59116572572410230897251206942991493723758699497920607338801254243574316060367912735614950475093346076301588885551461445223531113615674748435601421695981174652084144165300390625000,179974223603754333405461363405295247570433918525617771155130788673997662942900912317310082371824267793436536132967525308322056542118053746638147656284566570532537497279541015625,1712092978088078842241387156412416718947310636894783543399367924332239158644126729209857210467961326491697212848713246011377023856261165697823462523373495581493814393310546875,5962920383880103349969729805355696738037815310435764693229212258976572045656481011904624841152985173978670889776206477035306532679985790600269964144073359805227807617187500,562960507596537768938056233631399103759945464847773899428925638134021106839623546834961967657872617782442100499268545622110978066238428778165846805409449379882812500000,138217189439524490147105957201257346947250197044718209228893085986384553829869709216788974663842570915053612767189778747456236017632959357761944454716093750000000000]
private def q14 : List ℤ := [-2152341695789324432142078876495361328125,6180377319058754407368327194809913635253906250,-72893297496447849967491309920302416205406188964843750,-1685315122423779631565046524811132225544040203094482421875,-2177730983311317745305155840176332918524016585826873779296875,13290433050863455276598666318854374150569857771352481842041015625,27141100546180366540517125262617383485246169556862211685447692871093750,655916534055200597486676188088545999095831346020695676160522583007812500000,2235787941945879065014456249648943686332177632315002680748815774456787109375000,13890236327859197203777172698217726737729516013535870468963612916959794158935546875,99174585182346614313866647364517232385683618513219418832523373726319552883148193359375,120183371419467360811005612995029765230295489737049341742563539748870104147278900146484375,-166342159370431365935988433436274072287927457109183676267525232551507765772298654986572265625,-878970821963336636810492182515087289440542936976615752522767603771113675106989174198083740234375,-1897828820606335497720014380319561185661579171691998778026965411778644856873055103363259243603515625,-790309935960453746067745703333977431791087338670375813541914729327028575253816622094379523107490234375,-1282045035722552286413061253840593200435539259212881347691168221673166095794909575412852566106259396484375,-5943100423288908751765741866317058656482271978065014546788060004458558543911829544108951429370940400045312500,-13004980732659956112546277185003586164604597743521323841390740050947280489220399881631489831352824532559217421875,-9059577438368149772729394329181191595971087263078136371016795245147917757441596904935842577882997755404980611921875,-1123762976795979639600162323222224944543885881906586381351093585837211869627565028334627171982980315467490627771875000,208671224150623566973643384380630345529605957652101602837695110522072368534068582498044523184841028418180926872005138125,2167295705117823344874739429036654118820958901311781386982946214161778432642039110082314502887469754271815961519510038331875,459240076135479903205381061485164670897523563200607459722799877862889373320279491472948814171741764643976096342165571980767425,444242392569494730691817116122827551144251224482470931801438646914435130653524268548009078189234845011625908959844306035891921175,34853187277065921091267324682046989207257066339602457297110125848321265608236605514790766511671296167212851782272259765906736313000,-40961339106852656558798447533852871766751865601687110198498201302970429137243250221811251625061218439993834976240280186592402032814475,-8086876292681187478710847788334509409059652329434924965225514466010926602518046070270046710753281284659345249112438854576321435663442525,-829651016978073724712421186073999112186512759381753447197251243513290237143566946483633463315141617723710892850482487641485346657925442640,-51556588422177606132252500879822769777874582480699257340855526597506815868816370345961358042320667346238542883970668222789086438380960322015,-1208122715672563292759008397561945143629445062390080713229746281298822045687230570218544839658554350232234727624169634534462836084629163944220,158516636192552558080206205443882530883787112199845146927152168340158867411890710137228873572203212073198919566867675723042141380152752136663020,31116815697712936842692539053030264228315015990591801569312450321124984038020487433390505223980698099196951754205502790613039110245331850550468565,4231100756629209633147543836530961105612553845316089713456993234352108789381402728101094997430727648235204421430732663392215533456195241614158421975,543852215305923445045101646128171308432476004895270298324058110697981877450768377247752042056514907655410308162312676386125525538444581952660714809908,193575684091037058314566843067818578860222806421105485284697259731526129060264533352838200551459928546789663296123798363558326684159597907807748872348756,20031820383230176960210751057563712338558927693845144197217102558047689275395126443657649683483192724720114700923550526923505663389657321768861019076612524,436742557242349982181068509671653324451725044456927787147635613833519023635499181515540540091383163488420844433464405294917101006900403881942554553527937364,31196688659734279394556060495994699980942800876789123268956464612010800417020996343226524163791063340788549169036345088280495863641069033406551996039457464233,1731789881002034382538440631371025942325190861590877671410921121422989492362326239926015085001224949818326913429743548705812049920286675545938958592519251464617,63064150838167932792707584292848557658656312264922947709387289667320455820301144330896931430754786169429151016193218560545668280420821403742171489075489321747137,-26929059496141521364301635914613572675014299804099261876643694534064661024912887748073623777067023361049512506081214629078303906033635142444802096729954647272789,-230808091235802978411992230877094086112229153782477748061273377724518984491948283876858126578833609994578998691506849865908433401016105195463333211278305154825023722,-22671344478287246860377200686755640021177551375949314135731242607500133901477398028595403184875360852121250255346645699817715985800344044033069983580968305051764830530,-1453135248241568118862068520905968857510495110540298733095968695317199365765703885865037517029404975055515864856161860065841712762499767784449447101819724438115091904360,-35274916614699907976611341903079581079096848521523064664626909254632752593800933867101858063431570249983674636366536318145846671161407577700452510326925066689240204266552,-1301635425891834357439749058155454018089672840894148448076257797385727204327448662775203227952288525554039981309134416015870955060068916362229087841093117409198951472711008,-7838718359814373636489449399281706387508039230795887850059527051917174188134349653269024904304675544900962767555548563911028969348494648061891860935368525856400956462302456,19232835056696689483341990449182643717199484647218714306260185225283211464063065204062903309827674787917036841513665578877974561461589579135722928298079862225566551771479536,4046659168886346655782155351258237620700378318455135398023840564969537219164248515773649968303177772597493363892094257940456579055746932561125254039265894222903707745427949280,308149644731078596194775847338332952466805408204228214425337512431059341234535299829638115044587806537579254099528162329643028485273302350610797774921920071300102338902805774048,4269470923849069188744816356200988677490373313515942620893910439481534276059834524732767046186224299737614337421204496023771793748815350554684425039497805197924381182839338240712,203130155716570120698605862696235390480811586199814525383137474392323490693735222026600805340301212541330326625438859408179300751333752601320011934772033945003435263001264837192304,2179213917868155802253785114234184129659861582845531567127160827422898387721799566168508440664967462034592568185573470100237375190315952166954943071705369635484070659665674633999168,85480981903716948908448482585797582967647168543782060530609259265031907816494121103663810561974533214984684036518332988870410562640452238377470832726774383058438354690229405213469504,764181922986063563929835433987398127365047927569628187065360706337323654394865577112586967565181484344350736019217414924760518081782767376543945815006829252026285958756985446192451552,24641053924747146170014888018375278995430451014208213037659574146563773165242876984590827293559596506571746478973686380208936980583922418590001421407038931418002270231995072961492852592,175967180951875995261419641099477029241593061204247939733909326900943993016498244780889626441623526298724626914913490749854583601766355310934471510134605878334781886946928369636736428696,4319884471982907918787095076895234629366013678223775490327058702016254660452991628598850932812986195776443252752927758815928589778091732954454705337594690999371843891654151772177940428976,21320144423053400377629061302504853864989641330993030661805641932385199811114524812649216389012981782103103784530712709465974210046435513394110553087393355835714715809846179849670934435612,268817869006257235919923649955480453905610193283384123846734913725556741613383402499823044393782968415373825930251578926555092759689189349425964211317384136812330981815682507237429897074336,-398781398157395552449086955706347816941709217984110551863436146615603754298636239118026542015284868832824012357140900821338398777225113388490422590921813178529899128331325139260141432367048,-7396853768325483960880746392396687659727253710495172670111136766674283165940028210027791830872466909574263366109122926114650413095601004387924313863941671619475030351054895367307385749047460,-287514908928701599751876901226131794831782442783057787583398451836014957352636496422114603190769770088391584529325680031402411514363045389739330909894403292362260635104733328611124104833078148,-7813426786899368868280961576342608788638251519163375417927037024893938409884287587533198299285794452413794963648583540792520593819406305340237683690510503139642769654019313903202408080819964512,-40519218132691687832341239311716485843902986182457582222666026830318589961945714377398379148696278300464112196184007833713448467858806797691009431705122342742038821211717690318385470092061509928,-295460574140813465889543545465240217847503183167082262617460817248638649794375793193240579019368615686879148252788863093094337758835881373795648569166456676082789540742503143839884740476742957920,-302352367766128090108958933486462723704751943844066135240083083431888869506729426833616990732166051278352100346009599517362372683682559143936846688579483868894871742516102247400726735705344085848,12993734190846509624572495337967468745237158772220059240974359216211258329622484876690397530084171185486150428508251083636219718054026875019880905001396021513372090437976803418219978585977547547872,148473815495959349949026910205047796942320405476451199816223171835584860952396401671946276688161730480596819518930956703058824393080769366653695166582496514931597984424283156729255312410606382799912,2147960477388802045911281698477604432086549934725129162263362669801733030579567062940797035454641004957510406310118023204959715444532951080621959496500707463401840057103375831996327553914274301855232,12337415156941947771867817788727118440508295527701312906058490164579047272353079202453641938936201327300693039721511464790960538283337817703371519779456667118384632418526012396764819333419334964046272,58811244109584889463273540208649071080777977862125272396703677466820606467665869319991951265789812299026034454286987080341074017076539916271420159732996034900815367378550599301843685427140281443126432,226550596996897349735071515971411102031268790126218041787311807551014101762747074874958138658692488333317883118491833170101859164949586491822050817238023460009177823035142896714953378912302357869378784,592509418125518452527687044345225535393550737760508634534805497788011787290323684613366567412987224763579260472102232005774637467128361930194169676831128525417590761897228680697933116445391070544838432,-247558785957422521418632682923919667655705992577216052186445662788457042307898600342054029019366553378155912588077944323527562147879844243462963961176237926584674698907004525455014539695267508459646112,-16990052951973335300598308505663668548722742795168988657049479164797651700207850705035909704967007483177228239294062557478357429070168913352915528887879280076058310951948990640041774111532111294605714912,-149552637030430388995201194795916275259102754446772550103752778143163560559778687152827883193679889334375574314839571922232488652244614991672255982812551713055044203712361151969289340714019507370358139120,-478372625595478192535626413777576208511547374865176718518789171781900514000546329712732439137951725314674335169305320812251249251159778767569608692311441509907232878955362359389254317528556578252034630480,-1294029346359193761237041822918869471359166797142967030987454091377585311025817927001685381209972345286213575918179134651337897435774238399620423853994332455418267779456942152793844455289242883843645434320,-3104071982960365533657416337464464559486911785461234353400864824564157255260096829232038239198780908711767948961561254922203988844903618369738880802377780784401412674846353317675172314023314704420281765968,-3364242769286956513953516007846233447002086746185780734330269108489188498241581739303120526743826460711789023417776985763155152641390384668191421716292427735829852416074522643611892009572104660908002785304,-13265159415784496708508101163487715412325295851176284769325550043976682592262104953099910171329581168083772014888603093991108791751291524891847160926828634362181619263214769586809513009822153172279539158768,-23744698479133465260096024565468621845681077382512808835498236568043064957661432279972112396756215225750092829803323870979096514375214994668254108806204248937805047101749052946318097775182084798880759724560,-19086259560192481638550577874850503314837185383999443264190599550418684575928560580385704199744936389358176908871234565970132704373364686878812718828512738778950604296191618628276151233913956122652057415432,-53609535397427555036096490210567416418798237126582053498609401602370999324650277266581810890172028712006580440220785432865612123742451195188513399677739440455689028387378734757934572702167568458829152090576,-61052185791258127789727676546023609490379111733218043576020554786419317697897773434527479437297425241345380388886152784112483313127532910488727568641328640884283664015378952974077231826928766983976063475664,-41226901892780837416841813463856997222515740603210616608665943984090035631216925768213998232318155194398854174128624088992324716649594334474605792344110034019112961641705471177911744604301286135287321423472,39988234086295916565832187595218254712803320250388615543453576779799621309368368650465847246762727176095167392238107942107613070467396795326349008510982437868659938749699568487723493739742136122349786303888,117569321694471890721109410129398852250831638490162080150356015279591852067310843235053978561932395523794294736956744821016148977324971990798206050909368019855348895355817500668142999543132775897993265656280,616033970244523885263478883982046981232413892870328401562324819226796957054148838049178491751220796156792360695205073120981336676404170797196842287896543063762984150475742627864458053291895691817849635856624,1270523421061877143457145323212207433663340725430093754047577110659777197309545878336822436412392736090670846556219971962939308758586872126204858580426281889512303903598260455381316913691294037775774530207760,1147635230735701608412796824793283387002138920067768437795258975598333477120519693601986306239500905232667316317213865342286483019497661535816784573964800565401722065693405166808988936464800157707156507246056,1893338159353553642859478796179287759590877955254545538081549806222049675980726494316494239787412624243060997414310981685459697996006969062417818713110479936850426897836553242844748716746062941145343974847280,2916927461313329433451323336563109582724403542114848297225265941372259997638526970319831947354552933756940379167704247281161732250549831559174448488707249124876451235984364899669693254625939713026866111626880,4258752689853183547965333556186189847425951489195524617535387099766358026653612829098967680084084241429026260930772351401618014391860229447797849189556376092289232337318377547577005554521693554581361155767824,5957751224083771265683751628157554986190538876770217743130394820563696217512060739932484323437313167033748900596563932062808030695882378208547874422929361786910781200541486083746506192004706562937010496255056,4027561242728541070024497727701017549362834216879706232969370760587759920463806436264849202234166687271595481493199258322468982800308059239801738757201316619304093702274913077709010015919954933852387356750152,10593290882776001755618068930835992626493815648640636007850269107770537029184949178921700645099569855500722502526379007420054137647269732611404258128277865409310298055087833660763834402372787896272172605726224,13603278595550063472190067901239934437736937618455786306569787680072543861333271888711197018678721903591010321213784836838575855636774742456866498485054987393187274227007001365215787685986301810425234370028976,8538090627981448820423982894925694511142477042095454618558788046953876427038279078476075345783408618605191154630737314104582644487313449672529629178067084063847805781738688616416289373190345743885002493164376,20921530906316649467001275920565862456205144670390480581031687218612546565660709212244529956194809053873903708534178254833043894301979133076368254567483573909026909243466153320419121009994571792096117859769648,24925061162124810277118340145823218232174277685500296312044052176435625133296113064108860311593249483644832585503432312801457003791779349805940855966117504885130723666253813418471912800448432351418246337023408,28726314775080884913572119980231513029682680492312536165461670158823153026439808735694954502961102921339071683747476318827707036081657425753811403159335215077799817919480603226054020882316218422587991199641744,31837293299913088783417862865110141362417993481709196424863013971958490369803307950131931849215968821009263935874051902612061556401565685729713949262758532612324613213751690693957498129964628548264048179314320,16856792214765367531116646371074516518705550393589425614136306552716530255752347004675748594580558953656344986583302239760823526920835924975407156412824170892980818039460227217933900521809122029548289724355288,33870495139006604137862391770443766751062907448753477508424019282165172385086110028719210386844397930016728884433820449451163900041194522538064942133230719633735924293552190840988779510231559334555506595516016,32015487346583081755979713754184850984920056872155707097699233688220827295271353210439012244550872587727150008027341938127875332740759639505880307810672878384475524712323644325684003338715654723943777236127184,28154516711438782329396454712270501554987966140045826361536028729422501731252603975306369990946730120349224522203460888217732007778956476818234210500051526070340161497281687456297510922840142246205801954585840,45263648699936903728356370498546199520596517883117256242674030681242879446398887990341514650267594262342174489187185059237700080163275169797959283980873852380517289509581982978925601407585767813278674324531920,32163903015864310449071044980953004397813422657055530874436719546459875495234486559765006809635091970998138316056045735807136484861719409533345482842805472961963413595131958618473680221909463439467907100953520,18605173392882041951448460359728777962498778749930311324727945864278235743028406838884572778422992459883407945219056756834738806077069466614969058413213754956114584513284579950768319400695057595398593803947888,6169993895100760567110669372993536443529351347873511924658047071875608992614685272186373318124356906398702728578293271981110941028935564302990131670885803296278403619821982880708742858753473483259319603492336,-1946831826489141790713076554510261178165388342242927815571224055568063470456676294013940756806759644955947567351090247611087773357234020104642372162266345678706900655041481180600440452443220450216843490799736,-10884883567973454145481221070975367922389243174559702582957517861023372601922445671820138871868857371278305657169499303598815982221980932751487865529366509407806811742348992297304380998582207997956717347040688,-14704623505307130125042736413938164580654312933719268847704566601837520847817119164539624545609645941801860935808053072687969751490619568957655330955396277158125781020454662942918957864618285962146197574440016,-7880229032212320826526033955750547667169647133819338731117004716064325357236081737303583395354166768448612272753642860818736852567875212229196194883071083724708212534050899449451912151460629358304481271478568,-14774168942138947996739830534296795435948671039815936433654908332955299429616855719455370585273909742351450133442481064298524156736883240647489422249148623929050344071653426049104417165850767310220338792798096,-12564148201983503529718444793648690898754465300084286144466635526509164871526753540755092187116492545018645689817501520930927797512311252536841329857371290878784167637974332941210548060034459771927139890163344,-9865405283173803079330507865097307866357328713286155880638480838990133473050423250455951412787569214780021440878047507040202130394368965396298541956274514306414286211498855177548620216718477937080784983334832,-7222402308734536053034996063772777610109819880572189826921585696090992115200549641748017169753740921880465771403540031686118891822108648835569261816984757223645026265796247833553707334479202402507446627546032,-2479340200422803658065210659821873027021255379002911655669088518985288991497812763106206133210183747244058437850822042963653231617447750558705119573205271676014962938045729390396220112321844699831237246741512,-3204363948947763439344220387660735017174249786696349567144959354183887685526300853649475754854027656382950189947541378468285738994642499174558556614571644456918164595259723623981725236293217269184659372619216,-1953347996210561017379267994001536974597494989494433659676101416285605386012263862630130878052629804708685796791792090698830699200019369588095783781021422954972771891240251558905128640824536410481326018325040,-562341409825724360401532717738447650425546735632789440729046250818013296388712044770794673344943339796553316083434817957998794832464594924233687644415584047520746051274206950457247720922079571174666369051000,-305976159828125423278020483525998196887960059003196941088744190905070339534056811696565176109344041595966826345100336028512760490730400747860346146975420588540278941677618362862706693859878243720064125327520,-78654511551000708891672143204125107222888134667894020212695560636102863461594350314441086311611827714701183477096832625728317223846531202726349542292912969495600108567132982277743207181104449895577685981080,-38179979529116450886262243224679676285495435676961537556355383958620567909659730456420824036181603549552297382169422917810790065458042657572880780607476773898724369548974167497828490658466876216285491731760,-8736505465534249579409504124903089519730705886758138278454905696291574444682847943269314817917739354181018988200773230869470374536933057823362716164299911041802847518892099259708972711507407799677675157800,-3761137359973196698729824516582124824133545532590398165009617787511810069735853329020118683218300017426323816885991962322398191293801875807548131150978127040354202887443083466832285338292867106346917991200,-253039021410356387488535401284959150101926961755670716952824141602594901978699319220465467317424002977247334136631958218639351343701900840845277799279325538146213003601998312203007140051229984309082874200,-47664029183861943399394416762583936954682845926164951354776288937307827434067992246206483376019446451557365481451155417189665239464953488600923639911393787972961892785928817064556321411170968513582231200,-2774140913357167636762816096196695219942590149976246524364345482713889147156264215777535139339298327292676170273660276892577783018981667917573010807523839636086559680923158844484556893017238555219726800,-888671206970597654256049925088454332209442981355513801726385864203593822665758199562084159395214988253435273969484743382806226353483409551358112371749210556707809905106951759005437522716661270646648000,-14258182652401353663291489363101415063349641529739894803611268448860294305738244716388820626539630404870592041190868452600151091880237540221661109700003080832828172695386142287770830539970360619849000,-5387506185315827732714922970128601702545333759282566196742077753724549962298987705063401017136029322524273456506035932963155247749934093432834376935272056987212814633606793602868899076875876248058000,-91132998968209154255252236906810384107691140661082071404288521844929043480230397867941998765928526009945734390539506883911829405655500552147720384551715626864156780020780099582533927414251937861500,-10861012805534140393619199906569097739751946328861761986885082040361002286542715999039099291357436928252779845551613440670400080361258769138547150696721055860320374471216127152478291158665359910000,905328080576877172043699310997123937585655500968392045061034638674440729233207504151763081743937345584959587519803472806729554865448601183220503475257987577704095688511803435847598373411742475000,151092675319983969096188700442963335168643569656312928080976815835343559834680547909156125608921986502054364140914944376325464411879084998773280145340946039857443586237784570628417126499022500000,5448542369901764111588009962223658380267948085077533340809346929027510205116476455294467452458142051616534476425183742648893974242392749202906816175911229981817530771509722968748636727844487500,896883038694854444584774923521708319088399690527746221349405067642534876536686265084627503419419845772814883326276002685925120218516739535010685305160759785360038659643137718403118704827775000,20679156149711189863273511925174911944256805207821649045624265293613338438385704976567311536263357673259172981650423780935767889862527100315583028210566823913560011732516880682793588848375000,414157443448822961307842849054069842490300907142358248902455650095277573334559052475057912408829052160978793737064487170819335974342956524801743063887829476683042294357851617945779058468750,7293453181811976016159686265911481306302399083345990465630863975553374222817204878257291988473578317424609473141333645663157775125898229891876310419765739930444180409844466721074973750000,226541224089490466495062948546266439460192740776601030425672582960181967179766992448823949100629758324596648070834968405477744770205362746268343517159119666333248643705643961973880468750,18571809801031685430325081526741404292639012584776364375470137662555565192136666047480596102501139390179218695459138486690897170237214373052396530589187304016122662119979020934390625000,443650793639340430765137531684409316606685300976658009804206659481351368784078707708251527716235423251264892875019980094195574090414842212883975246125772884830273847685009098046875000,4585810984451102111269826289228314925260830684397663172183996253773326971380889572265352911185578312658123986381466912945040612160471133029689908701994478821216181068744806835937500,80878347853105605275920173373315254035615329211028534382603366493512955468673278452653949182015166020882229284558295027140446837663848333143030504059963282012609819765662500000000,1789643274508465981951974755612993892840268428831046155461979824006493571692489636923276198454373828386365193029602540278844567903531485436213119255410216863958022704666015625000,5369321306298335108997503857812215013077827466946183915789676739972084511112592545667208430903596362065770238298094577529063314518403937868311684414791298070794498792724609375,50327019448417516678214469980465413734536161513721229701940242832615007252686715714290580916395956553746617701495566707452612008737251170543270116143757432025243237304687500,172662474621034113101515726978060725129354076221934162083303715091210105239246823140701208924296725816488619649698629019515600852796077611895711701099985631036590576171875,16053684075392896762607437960886589286080734103788509995816986207911185461204100558470317502033867509803935277916310053164128552564179978939159861524359289550781250000,3880668983341623455289174094597191966149233868316642906637985840303699191699628117046073341914314299767320948716404010616179154737136712944435268482324218750000000]
private def q15 : List ℤ := [-106836111243431504413485527038574218750,310616841346600485375393448173999786376953125,-3696236645759276935411912163932431566715240478515625,-86063490088654453820165272155121970530090332031250000000,-107346147170494189020504473192255212710419196128845214843750,700389440069808398475542739876326513939848107048320770263671875,1435195717707230754115542437445501458419439681133576514739990234375000,34798415172207154753615074268672594073782998898356113797881732940673828125,117710704538133065586909417438676422815086981820511620030330042339324951171875,753383395284703554801338357171847305694234067554782073019458642796106567382812500,5438219624140311602061254662774791562223940343143246368573428331882156878570556640625,6499814051011858379221749626539947882161829626895874950041863125895709942317816162109375,-9611719897517681517685313554783470630835218696964944255728852180307763756792375518798828125,-49031332380999543662195769120278765332568716654436585451899699386931918086040489247543945312500,-106524637842978562989100926422927972433351099706374169926932321468262238711353922563142752783203125,-45885621928182430510216542635149238363156260503450023175949225576110351086907917793879753248564453125,-75496597712517924092860696439673719858183672201294874142876018080155456436132177159586353038585017578125,-352805708007778767710662248505582686094153681064734808159667712229757989066343770245276276116609893539843750,-776423755554700019960028759611898566651576397068925996527803464458371779908353405414917381734296618154814453125,-548235377319376142930112463691538754083958314457212659225211854081879321265013465188725521777897451642718267671875,-71522557287431376009846452130798592637932896686105427208474523223929500415615648763906094258013656339496238165587500,-135261109385721935563218036992920164958170384932489861283297404533474020418798871678623346232734776945465800342863750,115481965490027625192851342309995841945090590012381577840672209368696792407743492890758444894341783628675508594852648095125,26271512108848522471323604420092312230341589971550805186442522449644758595688428885103092878682519280694643995048254487170400,27796583472578869659735908380619107272969601814683677788500089782155287587999032425568035492346481297797035052611007449735593075,3844453275280076632771572819381402762801589001791149124130875826355977444736928916114654821349477617673814227767942902842684283475,-1501493707396089398344109577487932187534753608134810115236215963118317470840309059956494253151897155608236391885461046817465326925025,-382213218514129327789073466731120880716652286000664626087495868262060299488184201609125330394352103857588036192823394216167666148712600,-44393322766154869483840045088876960419660902829997082055884976031351417827201405693143484855525003456400832594578595659381133051168986845,-3442268090072576229211438406353357106372866429615835231928232132237607014719260025266194576256267775809690639383386930810542891322370913065,-194954592618237998969155143592413698090705290094145857097113318210208915205993323703129686061302229986583592280915767143934873068012399567610,-8380021223596008955300468161172008763061279052947859656021471137044908602582482622850735177642151844115079372472405556782683109883853711639760,-149739177174612909757468155201859571474886587308370196292590886672847347165464386901584455692118172000501401466293541533397492320519739680281750,50627090451478268429908272380545636836198199584289144156664999971012801993424265724679174871148667343075003301507679726279781066554612273325075740,13382326644926248702056573893564099135344132484961818043729953012692997444208700717906860033540088356787125402170443148925998220775802189672040258860,6512903058797387265888852373209359321245651528961066224900773087211130066392073206791521719574836021351023381048577409971253339106316107899192609306924,796580353647044420230548562020732729912203974766673912246135422081101443451543141092366079633800426261938665674487789551962942157568386496085499723647844,19334859354829278607472646240863936738831771554208706395950547250068279472127677146226879743444110068839055965331748820372292535608616212828311969532264301,1510523093513955130739830586357096939580267809168484992972231194439531370617949162963345106960453781784807304440367029851948193093900726895256508415665101798,93576628892054862660662009373395104305799927259431553683337320771787467468073627506491306015329013881416669823678205581590487656097032416228710918285483512914,4294710126049170148481289128812327834372046547364258803423137601675170254728016306232896107690473691771112782828389560340353302749473635901035672602333222210710,106284847637335383557841005428327313351203788183863289019262122782424967660161376746957772827738161601454929645899031736889503561879539416741136189405326623983264,-3745803772520656402887525408920261529751728963588742728869625969064954824555428070976977247514063067628954749794185659621407814789831043627960006720605291214857048,-673928595731962967512791633534586374666389922515156097156752433412726660928803052173298554420502835031903319573668465407027600428637769878932629087337350132818268840,-50553318478621756383743186907294662551732592692409942893455770008847698989259971082456446325032205292214584648957868314983834350241104057568265125234541031117259183992,-1352057865328933276989014130512506387930494438041304011300454229654148793990679009347885030692978731644851574954381403552456880663140772787337777307121577951035150600576,-55721315457700858146387522412936592314058470631097995287531669670802789647956015808894258394837460445707382525884813480855745428730707913319942163255742113280526792433584,-427396775628771357541814875170736726637101642781048477588670860291987727297812684174282486810137780251639173394627332708172559384426380219971026332446840828248242076059856,-7091218935684698736886241127594192749846252467052251048380748620461003357868174252631197293559434710365936861395943404973446898249729812224015710227399992008771486220484784,54017743902123400666443034202946216516970356340684804638837544557785211990920854674019259174314558549810777565915675860772859265347763288596788607449622858987514245259678672,7213143659018135609376568498353881545824463323176694767588617327872755944847298055422776138876218497106343126955218148489413307030851828956156858943159151189411939834741917744,116655555910872341945932283612322011398975912221642156590307169121679249627157819888928940722075952727612458272773505456825065490593230418285234947320265574745496907259559096192,6043714790428595383684800305322675662582194400876213064500652561250790877756704741945493687664572847616209867926323672313245976917195305058977544191713072007964327427264251167408,68845189373500720748760663267671295248791283805353193133410044806653549924728032943227993586183379870105524921941201622212557251475983842478006981143189564443234612199726422441728,2828227052197777852580597924270607698340362740319674407487348073077486450632832890360362568358842857553467640438055028448705536601549272710062622398667945929712308728821822753720272,26242017916031987454648640519054289766947928630270783654869851697315145229261008275259755957527325543268013482343459433924241091741622257652152347946528346430028858941842798329163440,873613558123170623898171390946304549168521514167471094025920736707140470494546218765715749399096289194662686408356517702412874356059143979299042833215533530004237559180696356295834288,6435963755426051651147040242301249910752030843242930342664104593527826208855514959881196141648126670674008693067492361223722178946672002361113236265987802265893364426797331402220783728,164081113537283252439215721952918362232593584249418109880450841278110191601597978645033378825552255288344641876371492236668555978244851511451207755905968879655157872590630978776027012880,862382603298855659746686951082871732697063629473252998461184776020624003802584250864966872122608344035237555505179918285394188679149439572729198681542353557992755992939084793765678850960,12985166474490003764735575787116546199733635703911615135200345688765182639644259353526681321670253483533379943664835949080279599238943617249312839483895537205442217937007968717515807698496,10249691882651459164422945409848086170327034665743844804637650436464851750700406128168125784259546964432037883517863277813867714787230692546861630191484590542735405741791636306846850436096,-186606985125865858300616812323724309940753213012779739888563562672195097194838650002850580542213314654677537363810640894270972492310886148360146279510028139071089379914224840058581821135940,-8567771500582411359728615013888135984601980255183629119240955429041583307166644234571911032328847927774874498356348966861958782742360842155809560955400442218159925424270593398053802509165616,-248202624265702612063708952001516744698543616651257687963572387055916198405217078813067033619627488570137526046976901844805903828832218134447103547024907056559902404991007966511777696196462176,-1347178053278266026486144850815928603914332260609570297453160734339134808506826986685324163874388404667022106907551133108632612808943965795715520692095364928865546187996385885907939360081002272,-10441662958319016336275599727893970947954248051744759929692648146690252127573915983487653035315897229978896581091296491900550191274653721555838796937591313670691664874079808719293568271452581408,-15449764754533385553617493873368418134945281536748559095106603612314024773862300648226635777743269505581709339916250776555957888888910590773592054205886578670822805798632365518844853088988950112,374487853162010120014715219871618049627172185387695494358640755775015537749343819807836842822002269194575494353537532159404101853208434927629283697848042715825268685827791467842145778338784369952,4781148938508712679393004864601330246868342045976597366075460343593196791478959079232540557748977023738442696693943337392317647095380699796578436993751688268274716893019664344267824757317812396512,72976567644138463533693374510982123957897907152286867813149118805067391863676739169673042738106659959360389957729033075041535239171264760437463605343120355877830364730806951553396973093102761734336,442083176261514686807730307824891501089419406450035697579289251434998497661788270219626093602068233555825768527581071186446790242668909939941001509969869808361586530655955707337512328711886677090880,2265109866341233808633442678217768430813115427965417844712460826977816979837535987871384823635248854004547297793352238216693961101059505727712861022240553513727990882820310451191585763599894307411136,9878175648248624893462894065403356699356408956004712339253341748676867298299180176006615035118532611176084302134619074534879016538931769437263675138115378191958309859726968358675669475749630818358080,35041825636790494893080592146457200988730379816911767584797146528912356618271455599351301460848532307987873473693951029581896387163956286067521583565968996787718867224977812813035000506344624481907392,82006183536013756696122399181138524856235766751421406279982496152235717205129089101237994776595620458302902842793632938897731522971666772474298961399384251748541892268537210839197419461183282493907008,-77614489726066315497172928268377119775759699955259257556493279557076078066144012135984842344327052519068115894911788009182817033864632429647893255065794632359770249387387640791965014860495687214204160,-2527830611741104953522911261113697317891274834487141789368918817227971783531182150483282918324031758124908626141698976773328082477869941375991410714689924265802032357896306003816740939751069691284236032,-10168642684323045966039235582245706215994025204836824723874734326035412538286178163695928607979740524535604566794591258218840325703233399230362672332883201649957406888003036543462892889880875872529306880,-30385134840491600165551484097000692440863379614684550850442170483626017523179601163588726986642704183986314204041959981640453035966242878620597859540971143326874150518486610871007598353359216888569981184,-77033347454068173666149170986677545914665644953725478213141373181052098615435667228479775624715758084128653380980562467900088547706339211992575215162518610528036629174335991488649304062531726015771035904,-86431674414084454736605112591948560668865359589462144309875373613436752781743519457687852881461876275897592893414081149505550431597615570049950598576092353675579749108221761248921598142856233917185324416,-348790315844482153848031940238960788498251568678807172556078955869102811565733703767165670548318814559840492531642698032371663334623165782414993860214243889290831738822501689053788717470140657243080508160,-634578368469762128539770450548607735301669969473378760207594063554439629356319824971373560906181098366689371033670604123168123735116030069810012849762560534201588487353783108334411679503717964357915728640,-516287697159192833382315483577070026666073117443512462166385571951092029015458449998397005239893002349851231907730375118048866024698881427144579320221554711200083802716132687642943669743258131363463600768,-1465018319627792092495287909788876387265014415555553520617683231143744983694960404576975908390940489999895770363003058668078158832971430684907134444822003198521287149826339342189694246940592365269423981824,-1688772801048019945307210983331152737865023382315016940429460001330865471528126818261950945325813420226585120633655393305323754653163841943452571309343998866482296569213804304330547135415759125608937272576,-1181497524012342124786745387162644198356230266778743196521924229242702731793172302107729853626116561754551366861623917972856967813382536418077563685101056398689635450653968913830110621961947250079164155648,980260052221642910917494484772389425036945176044608514455185248749889661885212802028012434828785164751514269371447512680273189126554825598780042895049662271617856428614912141491198337130463411743867336960,3106499809813118082300068879672601419716695235238401776591509842537657524879367818414883961021460650609322804970811309961690305509469053181837972887644595095536458765968638775568251690712706697459731530624,16442258406411307791297254809802476031024318683551222840067620604169391806659277521081035009166490512086112946476808545058008653770085788580614009335353406434144216932437422182343782168706160689936363186432,34010335001488518079320937580739628922577978601829256580669387349663522421163532499223911137615957839297385637900432722813533352678724911996906019687052227093747072087106773347790048115825962373228705457152,30741991871081227886878305339204662965141951063888676993658828027622955350006447927916893494653341435104019252553663728553300124207431332475424273975623138352542836963260016873006379173930280908553726192000,50713608537180360605454644255824492710899773414284994906569098764499676448667500943071933610852144251521378187412333196739144953527385340912454992177390991565985913203545474045304651096315578006342095069952,78123745279713195030078419774555053769165250300327611027213573427359658829915638832635466104499359030267742641768865721351035272142891742415443744242420147898055074106643701085222068603661729305945441356800,114105968129107469656084223301558701415859740287046532720018254902747825503023225956313078462563789259419386421400443546922216346263572917623620568627561739443573805848680447777416849071044344729888214374144,159817503588559643912452549287827086301729517020017914619616588817820925590324742983012132707350220587513825240897879365637207717176163277622171231739662348998928328597407791252555016457237496312341525026560,108268074605337647274081148619036655905229507934646468870143096074389309673758726518109335100528352696482165286721238031534657517639285204475808259543138583272956119413027947655473101170796514233297831469184,285594557318687725680107894806424463816446150859854166892988779242438652114392541117836652356578364474040706194206891513165064033123506595737866265514594962456426637236702063748205408234567219036480289572096,367961942558645245225917177322890677463250918786268172582799608635023233173052270424823250956917292121601080770209830106054190424500005841118034478758157392079895746089619771454704714542063657967036990004480,231686168511069645925803692378057756866726333248026840329158274686519934210808914829582862244200057124436951004206947460970616722965803571937445399807251152900571380853892486169494447904866740970171122733952,569111881192128996863787835873697168115474032080221256781631188402142924002449800114684170363699261615028804104801283293064934231143505608971763567873471589912482684341748192502126247986168946557276528691968,678852671740671349942602125974404034081050032667193640663412186609494075047546619544708807872679270705344374516777240399278544091344583353199393448246509462201205024736522690200693735396496060135741785453312,782125701368389188064443738081137151106304798673239850346048546734342002689605966994807272251021604300176742825343562033653332100325256463292896424857728466807859143538251639004185768873466697363538247766272,865011795223042407349001999840248261756047226120850881219359557111423076788264965703475374336226883915521407363454184039781238560601166609236745654199682787707688601229151300755517986536529892062076366333184,456158030498255413862418486033104456072043219798007685726405207222007394400653537639107544362659683266245111501460303916315969280252874044072898662078522312035407960430832305214837108951042204412461468379264,910937401733224923225039173629133901185830603880643216748164363148075270574388697554591441549367149797192482823499317418315544771197737785775782527190749907206046725606482327253142658833722013814039702828032,853558966372205651151297543140176686966503862980423630965107691608155042723768396179518597663026514574245076220400356744849380230613623628916518988015507575929629707041708080864188534991512084439704698666112,741447763350155256726385020981764356856163319308754381265481064120786686681690383336684395254274015057215115945433932232489425912275538364855972429909174215142895895552732771906286920513148879788364462280192,1170545752026679480956420993230347269572036949437919941993111668234271646685519269747976635284352283873708872955109844796916027546901888887021506736757728268809002297951375403040363452493008303091006418228480,806893556825301449783745768966660661715797322868741176247312982867332535152608513540933301810523012469054390652186076047390768455856985640176271463608836846691382320750530877398536436827672371082714413394688,436694873876623305442658877436283577238659788947190046006091015387439792882701499665331619369486455559648958267997050120871598723165997584197124620447659524790779593700071002223156314229132737745296746750720,103067365228148295540153516311010708944856209044067999067608708157808256110021780604331792890298600193285075499282527203477808068980658379154255897120695953441352084144209336209686038532748756428265577292544,-80601393551066585296529968956136927687353849739169928114754577341310932138910152536416048866192207953002068596527672494633961406551306754712338651651637635680950636801342207466939619484952988152348375980928,-339030054803726753064463026292376728993391891487349268429411919103732222272273656990792354103324708032908565221454880906823964020545146149556462681758502955330381539514913374793265521639574358187726109667072,-429930687854358085258563798122706923636032734278773056025804679626176456007850292863018442361805730513297410858967847479707717067913948404064250478037353799029872509736678147737450988807946284438273264185088,-223438579652112746945145001357246222075379054865757876367589932303609146942978558217930406076343328500835037546789839148424089626287974553620399736179449458736296062333894591470233197159978126735807920356480,-410710724112440941647766514488705007106625575656808052447517668193372112086299655680630232865404921317880851215422816318018091713035710885887252063787010302833696724797215338986921429598141723373034678485248,-344131996252816760788420514156578854898315362873862586013060035919775445558789489923101123110533453944981466992101019915529398472892038972815599086457360871511524051678923155980269683916676948855739003076864,-266936602781000059594497064070399725368834074795172166646447646989729390606388586933422678939411232867629071762768676059122570820113494618398467229785101421583184264988012754378370993705621112285192814459648,-193351330341938526231985345979828735397330768976789631795332567150554699619574768002465242791540172039608971691048788833864353282499582980217047076552184916957830639347626148674030629442889288212554619726592,-65734331213329632724591328214540799351103228381109376438947304052430232434497769318092610999742263935003000728139587088681587713191823652268899210272015785114002926685582379542999202779198842315286080407168,-84189144362109258120229729453775741050529610962204114772176364195213776648726812013041436212538286265398158181252050606537817792726021938389727551401154486578351699030140324676740417885258324860477975533312,-50876844302249245671933468161550535131964716666012917275342395946080544715345433923514486138733711131513760406826453514343080900001089349786686648504031538201822959418314973543108810109040448153728471993856,-14523212590132456319133297350429341854519435896399723274193185648717979095964517051236243549486278587787828916634801257436373871855036535153857773306985137369221305737791762920699817745693871537982879455872,-7836271400071423544233819553167677528964747694626898865345829584596324900582833680597253634707077461104937055743708502710314437589861744486104123902408477100331080673060380651604883042381456337109378720256,-1997509881585082085899838602950323819671089100628234022695622003602453043520529527789661272026210468164898140120770017621670288610832354012815420631713559348477257087378178816009820221821243245915255697280,-961336329247743641921927194328195035435934051299393298081250207978386531615932368091767641962380890068474357166553842648540528097917524596657011243063076794253987171305640244471328576533931187277897233920,-218033777728498699516659217952731717187932239189221975680946553240743671351239138857019439811340859558675989558978937551147383173290116081273947745786423698069204303701339054793675211323671058511273813760,-92993372208001960615021936355493027989470209710851717606694914869435275469456194597099016218732673381396028000656415047828237726499663174669234889323551726968175355093459674774381682197323217546440578560,-6194016139925073441243127959905489369136684293158428451011845697461080425684193525858119356625688588162816376211417590985835132781933632718153987232551172957037415982395500119348432405117466746994203520,-1153968623620871923048762899472654939966704779338179768194503902589567767952533208719594399265325340094918432638196416225358280400358378818403456261590394219482627163318692373689400898835457240937088000,-66327316735600541452404855237280082506242430153148889966665734778868334823376988540471918131900949179338465604072941131771138984122066803695036508098559756212827524754160122991093473504497790485601600,-20931588729670489689840619766923614281444671044753522905124529411392591363833556810066557216679494091808761772978482494891530894030369795451817525802367817463204033553854195982956783750572445090604800,-329391146877422279460355257501683138982586285283657010281369773277692793177896644867078125467951870416552039220501995884370845790330276966710221494065281274615021947443410501846967347039865031833600,-120934274179609244890463157855735863850251633913159464346451125601663237504242498454544771027045598964051160032602510712618049158723852190238917053299812357679184179423024864529617199408763026464000,-1934235726223278836696584324073073248181856486015676566250062692218486796321268384235547427446818014934337851101826281021012465746093503865753323604492686109532749614639137592557513977086883180000,-182061691037586106942092759127203866986651981889059481894698076341373053452858274635703329839645188390361660228402847687382489455384480719278545683392846354465801561386101537717730665799864720000,32153512057219472956084449483925594667512351738811287499497919869285300038529638102834903541390245810608362879227407228172570931079929828342563404149664947189910532465065028084965111077118040000,4006507452950832559726328900717616886019289195707791015214199957833132424103484478757270320911716703073006722231661210263482552278807651766514071826331836037264860181567900128242365439134240000,135869771193644206549746635913250710365529279083594568646583758386618983353825769684550163844229353224720454635992756132062922353486913735895251592230943773222060630030175227201551731844100000,21669181390011702278803432662934355927343937150682931220745782221771670820312633467154391370570566363057477171525311755783850452151239580186102802149156051276567070573262109737149415149000000,488694230882337932682168486741627520361027699146940945040840966512937350318134409459899264986438124533968374026677188536980136801968496855625263873153120546087980906509220574271928508750000,9612778680455087298641390325860793791176095566168977574669360210556846039177109968078355611584391125407406556559819233200585736080983801515971405567417140379530687680466144920795493500000,166602064759581654001781882100000218934277120755663052902482011185922330708793436354962266691453258820863432032039253761760416547345556128887496441172253264751054695094193492552129000000,5098301981783633126645803266174327122793234313885804528958326201127006187695086275879484645839702093723626090617098045202146012837973330679088479134461007351505916070225677215782500000,412012140918854829298910061453201357506913168150954039213749064490883025063780622170882122947831888410786271294729223670227212614832340729564711210203325693330647849717791862762500000,9704928479548062774193754686881774657460286828072425293397132890719270279988538304178685694274271503435698877332435001084287082806543966080013536063541493883368298943259357000000000,98923679387829022540587268048604632468532316721124480377415519890814200796113281270501020736531015391672713167386003059438660174766848821336361826548716636788485023366860562500000,1720420333668986451567728649863460832837469390145616446612228260784065727995744385877522848747855596745864840469128855751146505072598593452450318847333420454108872463590875000000,37534977515036761571479421523326468669264148970619595291255468861866223560785890060402467269562788563429324019404072016926625266743938067184870498137830357457416158360468750000,111014688716857032895597813731750531237196807157815602088666730332506961743195060395385463563949935099683227374841680376523413531998125213396068137653740512128411810156250000,1025556709302811070529278866502798607446503596179360608571197437460361296295368346250231509303689271917891004290443690015947585461150126831995918818188335067126195312500000,3466948000259979360712699890138051943165898694337445791112086660875759182149576982012492486428156213421708103107534600978915084918423821910715014741625357390410156250000,317541246678628320377907164867961816611504350611037662287369592221382377269479834564075121220805252285512486833503985931247814060434626327031774993552297363281250000,75594247642879273410805981700987174539285357356607011219358751572964311724801109604919101298143992191672776410920769899702535033912921473441321617007812500000000]
private def q16 : List ℤ := [-3264252657206472508609294891357421875,9593641729424563413160129606723785400390625,-115068980312371791488819099657442367076873779296875,-2695357592947389177223486697001835787832736968994140625,-3238975136957983453363799677444918344017325878143310546875,22521421803125057711443258678244784283889210653114318847656250,46352428500617580384891817263331510106764883988994655036926269531250,1127364464519371630939463679621299112012822017902113803934398651123046875,3789630277793862088744094451193821005238439603197884881617798061370849609375,24859902350263534604176618093569140927257841409818433733505543113798675537109375,181142384379503207449869606134574158265875419911608978852765335579360563293457031250,214012745661045063774922106152139301214226634416534070862890925598724718771459960937500,-334961325126521247339646906652931770639170220432200398275349710864919074410320090332031250,-1660139064963723212899142871095981890441066419762421396628885816468247180754936039385986328125,-3619009167727828048518908354620867119780514614584472426546989962564964511656689171886737402343750,-1600422853072303592850724497796485254445156273301000915866800365093453972006885722869374394316406250,-2665449192093269227486003707941678572452994337292488205461586889999303303350541123319894296387880859375,-12547779626314684511190510665761544337448392604120368587114448047846291703793109090554435584129480780078125,-27722135408973946834484697905115380042114056823849687859994108610141762508546340276907638776695021777469531250,-19719921460377927381244278734806201184066121448559630550315785256160223212917892195290265170777361343963278812500,-2639878697497780486195841405601662676726066040195731792586804776207946895387658057108615425332348766649257801459375,-247329716439652958872829454125091459811198429313441552800670152535996671346908531555755505901142933025462616317843750,3865401566765777274954857855733821639624477768428365120804064126015079174598032551128625403972100905973615199666864781750,920986080086797368547765620215072935637321689928142933468316128123178220358531546036864203164419578976324369260340666755875,1029905732135562354261642070817016322068324707202849269115126620438363782819325558842010001394725348440512775130961974110027350,178756494619629522929057116017055290920386575234576339936067059841581221315063036725238299362083008962998368739133904358249507600,-32364455293884017643959143368792126538630170195100789367712762522199598180249291450953108838029388868492751829996216077829618449975,-11454688474126306551217565107613591067204496110724886924099504978949918857798359376274413082949135761392662866870034813791474645032950,-1485696428372010175176878735742972205523171516901418635376904270987956107076864417172583518410434805171906196118283806419710042871763150,-134012163828584048381910274689236213848822875028047574042452859709991228842829898147997458549843826019746122924107860826283048187629779290,-10196002133887753705139980730561619716104706447358945151880554185214288431771274211429063271179231322369663391695430377373711227909214605235,-770042431013955752000179400103801460180257707709328182024377135255481391259692474046796801080054339565467729203542170236943075386001430816015,-59650294201363729948082995045460056060629555089064658589743556478593908834273830734309308841238229420588960137865747866631119925943312547490020,-3809043683691228014618475823360383283216556358849636647709753837171141554563735866502433584423397723957717316544496021937875483150534542265573480,-64157353483929773379474169651359152574727600358266444847920609162669734198085681211150297201571212638393028503983986212679601452511047444385064928,87078034910411849612620495572566997358847645884444488477749040647168127081646303095400252547870888950259422245109375266713014923463149966542995141516,16691522391539155511774815273481472806162625518417100407858255601131149041234135887442311380765182711609220380834988304838898425049400634441807300568036,483599386167121127869236438885432989479085346534536446429369760268967928491476883385150156434004634109294076599402758785819855201216610906175368258153471,41930917533309477561063194069943873033362463801660312288689862335519160088758584726109441520604935842385337710954453837657227873649784445977171574880643929,2838345011175218435001934813818528884586964235464185044519621908166221647436887100184668323330376307405407109657525402604022382041427744397700574597595041113,147139774001507404797378736721807858134630139081214430617868825337135627720139544425013213515239243667516916885137930783056962126523111427617359775458971316158,5149056663285423093101298313593720651586483985147818592371629941847350891709443735577470335739896016181669508828245607140107982720007989327862005431680572322214,34478141618248003092323344950800432748206351273384341610532948314136717136199818682155577420883402328505326882347815227409637561203215350734732516667143605997816,-11471759894313662792910895454061451988111958761348706007544476631028217277171642625970976769463898481765946689812119633931484882551483194943265660384066348204487848,-1094110029019495237464090592887553760426549553950199878261443617126488781810049012258687379926451826329484765914679090773426824660027329891025600164038979346559542512,-32624895961158855144432732099697284033483380330674214433219385159927937530430930267962110604975079547111239029265446913824377135794246962987471804035045416725481803344,-1484517607698220146086366522148904646155593815127205269110219953534467742376394766083647145501889543556091018699861025930831977369333154598584392059056420223031639687264,-13340689460108993363730069096898811021821780264995606264986481220432968027862190495396003222866678681256781332197065190768526483765235032792964425167024261233579850084496,-357472468748047605121300129779084896254384554691626068449957953920719491220526439890902820849263637214469695694835109949446204007724054455758235324979524164462080476642976,-1111229886860457687815260815374627936871983573071281321247573110361143292941255026793977039347813831770419210031596736666800657870906300987789850738361368074553625423852560,63321562651140287517155823474402406200622349419489305174929146596473685523576528485354806842419049709215991717032510111571987659702894013872246469284259517338694569126651680,1669743714905993791405009542206260909551009403523220288171166842921216414938745197617645534797452048540000948524231099474234054481657120818995851160733898100751871817340922992,102750646802697709778078228106768620647786970152651770986018058554150505563870186943417142981958458412396375632209527835832594008403747964249425827899570943098409366434472644064,1291691871768133522102092511786791410450338106594162386324666617123503196954239939628413183491658849890512486966872080285542548983716550687224549269078816537026330491337115600848,56707281100249001410357028482377222494408144758887599377111110236062756216568041313085518959089747453632113531131045015874062590437659270358484112492081186906614039950306010369824,551997572766342872032487572538245696148901003117184899105649368712055913255133010507011946295864925375638666878333215857773834654561377357897918134021483763730760518394162488923248,19063722115536219898942035624969394057880018801246862322886880825758273741255544058162910088607422364890323657929600509726439427422843492454379368749682193207459114855211658221494880,144877500586721478599199089969561980686851157809871479015165483786600699136848982077174553510747401953690211565426722912007062866101397106921522359274875420591740867440966785145705440,3811680716133472896919447942792615731616455360859675430740194844849747488774991113649937795979074494347306498077063308188935962034074098920050171723831050544408436876496193610784209952,20906263129847865980827283937102491045188035411465576540905227557135274979796100710720362890786351955656665850817929419455318745644199723687088363214657331281614557580757823938228870752,345059177285287899853480224023214032017124923027352304598499804908218600834348169286398436714531420079924314484048553663313728769539821085283254694085473982273056539655650507603711044352,613401029242450097248117864640589802619960602654585545497858618558742347479647806298877948152331857977309917414867487675572052165048226796160201939470370304005040149171414433446767815168,-3016926887732378334394780026599699467487863853125808075191499744941794071133001407030961495931648941365282506230058292432400938626365132911691759316905951806404467879481970187681869131560,-168085715646323996960686588778444176401965256832622087681844459338737825796218574922670789655669118483812148958868331130851048173756801994499672929274968815291978271423471940415319974090176,-5175001478095727299650011992212254978454690290037873174423859269458419973543628399727904847548457398131162888815225524658304794555068361820202983121846984543556042488849769171277654407312960,-29286329779019666171409782907610897255157685770960653453558961733011334340062772481253577075229897759154127896603382460221454482725156345649344057972621522725251814901212003532872521520227456,-239709663504743703038597595427717120083198471440178687300689361618560039220327770396485619558139910525060067053679284358771582215393155920752506647571574379812346500083846404064562267702066112,-452494191289500946005927898184790466817879748432066500180531243923624842215268396940707612052763804678795112298438049089491740361721511580696887400837731514955110459392381315425171247120298240,6787075251068364026855586706583120453525544472590969656446000946931627063128308326806335681361434526498038250317744349477553932249340469868731847216741079322777391598431349215515102801549812416,99060726876425631776248528210265244255960024145241850048686027660174014566513905913637001909825063604401208409053950600901648558407978573902816443041084925098078503658867312108548479686478416000,1591609289905168682383421187487481854388020444934080604210285163175528222698931810326622474657833148069211127578814246714708356045275362818207009244996544737621510226180833525526347146496644822784,10076979996476205310574734849933795888040811447082548022626821028670164213195243816045459298561988155095671699548107018962947236247038831841087053069282819863880848878470950258901024987724323990016,54400683726129638091236841768122759686028822860152391877225537765026392880384427383962107360597404977329758938259980403395968948324102216438048678362530080351713747891114254557061499372313112858112,255795824538267995743434350576615044993722233346503346287191722619620127649470545315748414339342032165164122634300350580889276708075656192303997193169461239413523091893756443094246653896062266721792,1037213778097921001899939812825995465243174017190544502681194048318111073901316216594248075573330767026648142632935898630936929373126536388419146124370911066725786767353400175553515541675874781189120,3427077412658332992981773542125034374779949338373911854392109377225046435452675683071389002670401072650488765478250972636312848972852384040288488957607931801500611886894782181291596600681180101273088,7272243157601518669223898814644530298731268930793735395746365251669857733932914077293587842639107997041678933831357517019025727447833788273947983924100892122278702408869978863837389458227512823597696,-9775092547309364205955347593106793022520769369465626153237266082074114950933407785039988207396647546230067335611834242027455657736636698436202311695490725051349395957281743003479891204565993079164672,-114816868820397156601458289779497307238438975229576308692061065248389432934433591798198407686410930509505917430902393773737866840159633914340176744679791801469201684998377167184883985038595083127119360,-426586185637071377160586483978604961392750582606506336681350996103143153517485304898583002475886056012592091260978210311365254957033002938708520016822099800979972367528175516054273750912955136275611648,-1191694686716521335086710619155306507905736690238766514134418356708480333235872053744847880982652143252970165545765224274382798900886911407163909421444269761917338953215660340521953593670763068077791744,-1412626650877991181975507206550572901477332711756541434356118829888686604720341685678081001315611366564892456636309559458156660181135042057216192470353549082504618249336342195362691816141138439640797440,-5906385976153871525193946357244000080262052725419940440250481536691287016069873366389853964126298213495312323830205896151445831406137037221776689363658601199682179722478894927955513529550110808583150080,-11021828740052107159227195537394804969144342809821793557778041916498912456321794655138867134262964707242579655198246748993073797642314834516908210294811845080601875289279267115218375836388468664491821568,-9153463420377608647397425786080768713094176179628362633471222465985471495913547742736150328861180953566650934953686783127985180998778218713498252369831702611476517111909544221193192910891861034837405696,-26515216594310917149412882338115451876538260515186735100095643002121747036950727678158613735388759096963078018500589287883606069174419822278524655822598549912284431452179364316261910030906377509715277824,-31512286714410038072014508247093593651147423118373761552302214599905937682906055053313569405100505724332361285355729065547582474918913687133115456938967756831848936110574877404265277271721284038108829184,-24276533327337047009734566907554786697561460329945746048488835962433221357882547775993384837078554422459219427121148192059380876355759369806012061010388034292655437419933476496766198960763745609211173376,11213635541350000244155455243051007915802800445591883062823529944723764781758630952033542277793182500788616972538386412155287690956142821767103168223284434391758651110279216344079820586994725402610724352,49761907259603766914055257179407927971130828691718765497853902907487162582876933285206975429335175956866956996388601963994708598594786870179633145157187646966509511185777890570370204366992504131245973248,273943329575689105742094051269480144515730542785281988512436755792037836020940945243200880386896117461212083005480106738330174617138424648784941148080218536664792275251872562730261621631275255234708789760,574792209409197628180271291469239127988128823900368403680019406373226093122801792819977451178811169742287150331085768671813216317111833394955821007312294483224452072513574663434942571956600480061496527360,523054339698889513649789792133287434556453946476191605920163641916828855228246535130191990706251102673981596922650636313747248441635973195311892604085133826448307412989209395686109677437290729520537145984,865991568809340378110560231961655603444201856720470597147468519958918323903629430210037659274522882749653880279949209467150936335505974044999126897507524809673625199821111065500043144011747781951728143488,1337247550203939148364416890054440321395902691397271794157052446128714115185643383016020896114889986929903895887472463355085662695140812101964856062177696693891278793326775255973439273913719276193612622848,1957418612118340324903034345843928393089256099213384724968506619916711885082538955341674164044473899026153292185501136365472225026832285400814651224200192532324089851247931498567337113164589610428129570048,2748651740655037393256057935890078085628397631622524538298143229818511058366184883275009205563812829579712013731838749376455193300916703663932365975828512499696334047805226878261859803882833541650909136896,1868176365118448290034312654258903829532885107079330161037110019066178691985689303755559742929581052513585269926067641648939002181338278492284180661453186411093629796687185914408779063318667041859913047552,4947439473081634880153057456921182804683792558983782445978277887886500288758337836907016250232157091797394121002246047390981839714607325700560889581597932420888462402453420010243787214621156642431028854272,6401719357609176963950498945436491829138809626222826777665876249530404258042142409236313734192621549920054523671751775071372036276582165894001432487437586710304614197580002099852848737903232381348146459136,4047432553671904630172611738432460387872844982105609952283845912309223899089299160551066801027692526190586746847369689398506710370842207695087754286688187340844093399300018732094869840043122998196228203008,9975584650225541275274908349426214073786964872620567162331130767661536727100171079856835298216353069843142095166565031590972225974823544717799157837531207731152306303200937443971630634876917410543025667072,11924625204021429088298334140859821795708891632305761836169894191014489421028781108402981141724943721466687064272630898507753670934813557799385173463849280597111065768400688396877892335077609434946181298688,13746706505937270770706843855709285914571466315672140198594639801233133862242080239312225149920363310263964755893047368098020127920817217781691619515002780528605116093911036224573682542652005330391014637056,15185666578970711375861044530283674668687702040222722508095120360418123967838193369428018972289903506600843539100845287251026363753125314179310569900308157470977940234472745265487944762074321578755650481664,7983382907300486584167255224137308107587579279495550689986267061727506615833087445034522452666695493943911720851304745625148175235075588069558933810336346175380074577788912343623513273700419510017685272320,15859644689179755826446390473498233816740165939089281920155600177972508402840789644456362937767139978000644911375845417106116352251271437982775025693735091067642440473155004743814216957466652809719506414080,14744952053726552246904956907886832849739665228251009434718107223267650679187499133557840808922178126851743339815212537540001160503580558912959026840154320556978642538273236068510480636668851695283691804160,12662285558459589928677520932729477389362304445325404857057967918331492124123273916556490661424044255847242592090242160042057272596239584801064492484783739789220431700004344226478035834944917889463641872256,19640728158942975333188720140890135496950959227424397858393962807903737447603241720007994645715101523531878268242012013457109756855668392579986214985785637859465404292900943594179586451745186806839145886464,13124100862793034525852978440810204124881451281953416248169390571792332182012879509940041603744077335091445754541792584868871306631258642437184391395654769378747351976294570707441793527932266364823193645568,6585142092355694625664664925792796447306756575192163344038432664790870823940490357916037417838463641232940161014344981378522902798061251809003885191145787326121808800584432086112021441087608682755982210048,784794346561628101912959719814584165349641355533141137059681798699157435823414206560134855942698983089963367480456632002446005842627626308473166963714473790307432449380155684839518038951859170625626195456,-1858873161576685660623248114920196742929358764941037817559151754780895639535867570939714600951665142903886226516517042130073748926251949453229927593523282791306105822340394560801240781152620684628442814720,-6652970480665749587914665904942969350663542293110770780925286340392833387827175751952021640562113707380296682111234337298119722613807181855132993092705500394199987383148254739668740862313454858263185949184,-8047414082459445047464033575724215388191230035575048199292397920504257593650569997891445508612452568790098011230436685240124273150625911936149396299465984828494041499175741393327622757599452700943293112832,-4079680090811166252279301461781725721176610049363295974057750454950678281533118997568198464711098907704295776322512977618150506372366928843763169203760934746381679387235259046544902667049997646259826893824,-7374813482445226615574539032155696386393045058238020988743570698171936653986684957133183465543681465196217776696868017062359606677753383694342085324629433387450082140402461779150987193507365883554431377408,-6100291729070384109020617235687563457896729057335072621208076255351732023467739692812045990522441456887105121781753113216695859938929291296284618503587549234623972062829887202609713560061374010044563570176,-4681091120518401976245802667458062049312217162675973650331264118963533665783419031670065109806716115826057181758117082468612398969214928919633487742387481562264742614974149975542607963659400323559900463616,-3358412043452587161804638697255759782799135539296703113367369675156267821730641620025110111726613976121614631348302407186483166569565419450053910796737151776950690863706755806251945558393790453719017564672,-1131772050897060419227492124456943950300180622781190469954338846758845223549867890146457803587052096317062690354182915034064253184949048717076613157305022153576070519418189436851442733446086721357025709312,-1437511523933308235892837265029821001504563610433527396284332068738344765757402650235494672129991926129247148126229571096528348403787062136837702651937767594208769041264153295085308720180496592351668497920,-861765921542569953206253342859816334016429219827816499354036438061457366574828993917495519662430855862047070710399859361044259405333214326370691281143918031758718399354774332326799389700252853529138949632,-244066848767683623533366566851583735341016950706841587332164622975114381486458024319365138951368459264901841284263122128647338846839292880492583494091986597212834637737241219054693435520406108392502744192,-130660216667895458432208472121686795091560259728809794434285653736231853483942064409063060455031926954943230933080525895831947350191260987991190131204212543296423894832880003188018943324179218964885585536,-33042485961706229656471541399617387745670533776445768180042289442124440768850413765561324095540287619254448033071750340327055227429881992091935800816624553858056406358575304056034206319746099423175176960,-15773223485611250409058527855260373834721033719651745019189675384314756394707304830404526396324649544648944145268019260823110197709143933980040588458615432176260743303174984882826914494594601651000265600,-3547185717734477886109010758488852182836749965814349329014695516359290105605482288161991982943231314617387715294285707061319509857659804002859075262275808517827015328096204490501905637095558028958829440,-1499370458686692719710973235258084053379592868068989106454432847274319199034503854959107931161640592962998032701272427378941242628478559896940101684426163450827619407038326044653514806748226393552208000,-98903097837366072232066862859219529187282673340024026768523015123769096742368156073486442687386478271546808107217585179575326406981349311582634083489774374227187187783920866137246396388592875022648320,-18228451209811635846315935223153556191660160865960035117635129444257569737121359127754770753562120235578862434501222460069390474979870581432958377523722341510800088750615614175845110873632381307201600,-1034814804748597681724433578361471191951441707064609715252331261280052731813051716445731682589412173248852805880922349180029018473589957395756888471286243106465993085869049556334480661012680539433600,-321688116364985601314467086000276865164835938072475447568833720062894176562695183515234087714874637040583716908091128099079918969700665975396065398275758416865095994536501575611921020375156075792000,-4962377318278480908592728569300948658819315245238606769762260132129993150479824392397047937464629322092916557949124584452454054324376936686647697116017270475481040850559936657684540593468725804800,-1766715589166916678803954130563922834348964288452865307364196305387328259536669395458425019101964930835055273269292103271799468974742724767950673911499415699351589090115514806897315583296609848000,-26474999511309379792472672451319288847814829183124693327631221043209609366636235288191803957163020834140340560147767241625194868869860651756441554297800943522036127107785712538134929731001824000,-1675131580678090181663225725663241198877838172581612665945479940040491046945033313555461949793692207786627464999865271699279134078417974593856762075832289604632744701840955693879114173598720000,658110816097553753453196783455070626694918321431454144903718191771940312662525354742217255069096902978696498289378294546495045258098688223930759513773939137351696732069540091473168942801200000,68322149432768514064688350683950964736622299237755832346447021426835853396926830836585004248434062195315975791685548544666474849112965465069667707412621422168565366392930692557676234491120000,2201549048615833075383565552280576177945912622149353653602720718373770889588924882091412580055093773768005674023657224979639737903008655690223701603614441392274033458344810392985827113800000,341299298128853014966376402384647374586461284808822158234183536506442805210314712168309534591864144794039829709428521964230196369938619872308933126290759664005944169019490684611318056400000,7540795944260546652632088198691883111287326606389863109439318562219690837594585194215534877293582494836840790067251998384220957358332535872178114494601114887094306266865694305693488500000,145824414357335466808872492545675242414736480982902292576058343469787741440769408118355235192928412897273984589616314899670057728005559566399489731892067241115298815447279106156347625000,2489004517527889383205693670246231604435787283063183259442760758437677928462926185082333368046547268197497491805947203146080839243749834396596060602150548523786903686657494332388875000,75082372891560211958181897887797485969976556111145884433891517552540082255331324526649297070395989958599435997495658347261497865357328528045662745065838302045434975358674310450625000,5984093843871052307830592743950352600617556700516446743722132986947048057808054393918051112234939018863857450622828493381356478439941482170764123124647885648924540468293433662500000,139043551499296476720583078214567108017765927243636779575842488796594097867508382279787787213995143847614895833250654679593637182170334275170673169709935349310839806311865000000000,1398140436218726283593316668700543685639783297492771189838182791433504188305133280021501745178490991729916928783014929403421765393055576543263686523717286527180827723495312500000,23985623198225884027561327524072267228704457334792349342921887246308239618119749409178967890465783620450811938863771549029881120485541368215934066847828633449370419801062500000,516130113802318775164656160625970766510088863446843043834963067208489356690136926419656612346990867346600221318347775493502138195414026762178518612297249075800303725937500000,1505314124995483697795596685397066141666232267932185486298192303833481381740346347297756694367244737934506478737176943312716368351789924462191277338461631911427255664062500,13709761987236022863251387790844614743160257724069621751116643911194848160944607947791870970925452347193708790558222941501399243245678158680018138716335870718732421875000,45680250319203994382373734810717301617585849730140601814277365573152077972225132576288082142355933221411828770572555352013408184383630188085342662851273447036132812500,4122594246689027397563657662762266218959393126204834487381520377928783164457149019893894145245354651459666262554080389004101318876987961309622585509229461669921875,966764802063116312806019624939720085594562781912395740988116989911928417015055180105817414657428346143346541009680909787020815634989676138981182917205810546875]
private def q17 : List ℤ := [-55488702378830827772617340087890625,164638901245169505866761326789855957031250,-1988824630279350935020804613265311717987060546875,-46825764443591404251590223657415870289802551269531250,-54132404623727905946357583877391184768077850341796875000,400099211483316389207855532526538487265052958679199218750000,827682476062469707736197014118761041984707560080775051116943359375,20188953495927961851109629015510178488253854885700200540794372558593750,67514710509288723084433611658656837444729967054604613070706800842285156250,452201966934879229623739422285017447542083808637647690965731379652557373046875,3321958690899484654933978879164184665267660838098118087533067529845559661865234375,3886558439874611633685873689145372605793011699606168370469802214834646451727294921875,-6388991066973063308981086322634021343832531844106715613784110082110763384793640136718750,-30914771954969182772544542440314495539004699948420970607517295050117583462285308491943359375,-67507621866560290517594475476905202363255662871603843041352468515536256103129769183341845703125,-30496802406674051751351483403844252725522087962222884011245339500823391912715222741721768720703125,-51333154322118188043899249837247228513709676297392402200820303188561078882215595106738229773878906250,-243258452544890266462427707981915685738239775177118986779938780022373056411426364281069557224971950390625,-538943612686342907060022062827526661253366949689643515164965005916553349024494692935308225773275787197578125,-384886568243477942223666258999828011173907461343545046117149674694818815009117502439745177332834161078517328125,-52198947641576592727122079412988455729161655170812403798543589721951051693767189348106328489447005362596112471875,-7239858058816624249363767348869339043759825069329742111552523997651828253493556032026913981399692837167392499853125,72741994509900698074106081008403271402310332344941171270916273779311621897847770406580860470972501694929573451737785875,17827190413096041631576764103731431007090110672858586902692178501505548687343036891750371396995912952372810024093195133500,20639969668454905988216427529441878018948295124787798275167861799077546924985130086603283287101048229853648249880652812696175,4034177370810767090251309776652999603327273362896811563756231535704022120507909572245089254033792645144887469922229097806212925,-357646228048494796843053076636115382547836724482264809023419974036400709112743048995413191140364312475664654067351417915834416650,-195887231854793492033109073443552078908959921150309212486276134772545606676429866969881547835184704039054089856653504921349492583100,-27899753944981609074958138585437830916156502707086500945466375903479741900252731159300058803778110183341216590932693080504162140041775,-2798784916160280025909482295930822147025827210229306557394430879892513030118673923314831967745328675248144441702648701027369863762357805,-247690332417181829612314836961576327044527593564493954214781241739924550785827449917378047589201786030107542599529534173463611006030561455,-22133749889504903346236337990610205571384542260341340090690901719691264412358209255099787868049280855255538956580492899557522459901175160580,-1998636309118712180559061443622248877951840527170946471302449472465737304320017736361626861624107911756134944386028794450073359857196920842180,-162277040567324952682240429343698790901944273890505606403621034779189954330507164660266957909088344569094523907440652284929149828449200212966600,-9848713115535831390704682159466734642679218969280753918838729802570661755015924365383558427245123319276166741230440969976054018480601344338699168,-627670454274464777845905675503517320469937654513797858469221856044957374913024927488390855625471589011937943940410397228251424489252736844933312980,135871505816279862304308318418696192725003786170676278664784317579422118426701235494846884578338515625435689456945329736255083639859169214278288412968,6027128465996530130678874838011550416951840097081030092568962839540386089492081991579384590562259042640827709040884689114604565662096827177737248185647,610476945981621875555192308068171327971679067381255176101961335503231647056537974749508823959463229257965414616443383878343540102954014439933759301583211,45429842684349901694823408049240609664297739616150447001733241786042238657281254581455020104501898439836111964572155693340767844801549666336892294197694862,2581992163266378713046942577727036422896945214168730895275100824323648670719438179890861951702912967941224082969085946133888307539371031549469752679298314610,106431549684770380825101009299645135222622296686122408273062908825641718011488504533530016084126163570923065832551162637420851296568458092841503194363644823872,2274989724287363574324131597779270327999078519367863849448045824951443172481289908348189859195261773849459139858147761156231031842828958318027228013942334513056,-85506169458031503115521681340505057033052763428813472761423753212974327604337521917710742598386171057204425393699175391160328415351549596032224023111770919478848,-12963371772440236154057128570640121975092560048192646474972999002880254217536066546599740145472524702092190480194611286357004860784804692560349044217501199859857088,-440019819163697498392394949565090183970097805862231272224950784205852025318598130356205194867963938884013075905268682151093042812663279001205935898608940329801041600,-21943888953152213109067492732472132404791437144079449639522530700391852767016414041803565626601162438463893886764357951154331284334391523521648630559011450086135476480,-220828460393104494318128552575220284517502823203715927405700402270647118266359335835461811340842066398542839338092508068100160137970739742805928688414225240131605716224,-7312456207747166996123396526270366132299431385643253434984131976484722039496383019291593452508801061959112558938323057515246338385349572794352934169459100073913925850752,-47121430019585022064834779313450630038525681267045698454706958270198912738314256836744619137102663140703176305011914393327079539717255379629381655261320511593912279193664,-619381079406140985409328169321897611932008703352806377486738385764296676928543896720556884621068529976901038597533081733835411378840050393381466119519811265280705975080192,7261358982670320491754548202067035455957222930445900612548759160484040913654687887569162274480259401013946937289774414475616528277565146357884383116193532898001407020062976,811736223759627969990741908666071938905173240456442637575294727919274423292819736694141807254651590576865089239927993272815466587425882288195779426189791392113951148222176768,12515186255151063968113303705512464080897639152800826074285863663102885785474811930189770732497412879871279993476509452629278616785937613360973207630689172872332722680319897280,612918900068964594217011827141140678128004330095252785270068586776103594115657450191841460385725237309104914463702723260346358819507345590789116658236984540622752693939911462784,6388705779200696084788074034323349418281500315936642774106919084455473937258947216487848302499103991102827866352064361529688809774028811573325577399624431618623292503528740679232,231223922902525496541424560220939998098058735763926686542017455116516361231221225531959310641146021357127657238873032131651004811670689910895542345736759532243039380577134787346496,1820408476906008816877239253474580375902959532231331658912988841477547433371405842606509753402594483893944154133473382169564626313698637673258081393990065824188450827160354710377280,49399695030169198505284256673721669770901411726255675601856396096525276768496049293921720731768703854596365161790932608462921021789988731315097583788763480278545311933214048860456960,280591458877803655088056662904423462435274814452343688743614277847630910358891031983546882854205001814883313077141849721186874753019788467323229337257889838642934238769878597121854592,4920606820731348472664199240821654596476732727184995669511903700135326050530650891585652444082100546718176816369078763791282315367135567406797648208364946130841800903623883819799022464,11552225304377563725862104208174320649236698885158917833264515510422245819980653152545377100730983879137386714789898598465951818132902652833685200884815288916140557656349287462860699520,-27459290862177594013264224829725884534330973640435818858849959040610691179903976029161237940006073955239909034618603930395054392806396567173167182807922841641176083385617181519841692288,-1932016111735849827232113572144991498712655209373284938667427381831780530191230693637763459389810283560544254477278450354888890260072453088979160562740338289686530527736241690075951809280,-63077608617936106036271737325247818510270966365966399540918792535677037848172999950368186324329410692779999312146339566424289350323050880983715836620619317444767226183543639913415070563328,-371224004565911109115996305836785497286922291235645208537082216077199958684212780361282210589155798012683895409172628591167955011029822519115136895552851154124923372369908728721455587061760,-3196006719283957875130077724998192680967645185748195868929115950535525654869767792055904070885536202165746084410098710422745736766902544233660308795507844479208842706191276524018886737373696,-7259083139576857905383309640877846410176910966716476492201103905597082685468252515951001115786965072555844346773850334070103674543783069554319988324128986149514786731052013650396416189464064,66724193279318621572016550376547320773831275319569540275604106013256031757116282409541706230631769781187900762973894039688003905331564818370825724424680570760214207033748033481066419100690176,1168804009472942172394623396299560324756219492264662775911666321954862818686452868576467587123968385801904825340113487027339646782052077383281593727125554674021986103877199226217559970941330176,19792285872076146465190070592127095945174507563008945487893904298016478202573357330306348978497375676428645849451358178468473376994102181925901811452696154454908513304876041807018200416984014336,130222656260883587535151454504484602945221956911475214333515536497407457874827246955914484712217944853550146366396539541970151462151661719688512055850866049999372036830322960250039403570530324992,731584289989775779091923904403761678131753853810447991069292971793138438719361922686406812970259530339641944496571868709263682744075664133129035076770215370801346635613495924959874270292633482752,3616726165242959852750808756811232127526488873541153695527153809271759796325177442918306491887002918548764771580375983123525800001339227140807710803293208502994823768945099751945815665867711945216,15792821595700080971084357660942274651935271679159603531567265821115337554856572949112582584058955239356515637264824984659085891034090800641793143177943959053898497436797339679090157750718789456384,59698985906901680792979753216635156109288807478627652988217687127297265776173922605542149500483978823061598519090141870521925338117203511358780213080797762870774995314432154645446254050791859510784,182352233575932868187508597709551137370001103453867500500493252395431268743118658331284032505521175578219494645907278238347401446568579609309567607262435406692134995114669060682086336252811778872320,335828110263200578258631195682474380018762071330216979169763290128688217670120084666693030901362792832457773023202546914262788143712636323439094081421157235152577618291451789152145364962584253962240,-367209935778881020623087213716982770311717241427146414400388982296503904092180707821557708721977747308747204711635422818154682149412564611499764318735372128990839487415051657444949715845351062738944,-3003752954956611083379999010114261978107115736907397141523648501434157398548529775253746231122141897167019070175351191390720812862430979195189392956769001167373318412964344493206359295247806220787712,-10144657315316551673601986760252394520714045533387137262921417669365608871983849197088086971838206929854967676762868143099591933252419958318098044518056104818067828212136628093594791618558083887935488,-13131043610163685851590098930606503666372767564886969259393733212677676238986183960878848738143422085386973586791102630995209729461320246139683228783519808766977029304588207292383924533146674187018240,-57820738778188920664273576217411177377003785210082697235614342103926425391751395669573695177576376258058330527414195724869916176113665359354478854577011951928508709221201455543839865394909749664178176,-111825896995758644957480680809511315728256216372433518503400303562307367842944645839654619223949831827302957539633390817994678941051978415475367813317850194269988611788632946778625022407657037759631360,-95620632540015865900066439415917609038817332526245682925592418428648609269704181240286068293137908335537855324253011415440118245651957927360355533825769873441738691342710937160461865730777861017024512,-285509351217778123400028513152393344306871263447803174175561004956217939438092154921184080732073763314341508198910039193958408813738258894758080701766427933322921838623969394152007957025572842253783040,-355117327340135681530914122672746669857879698995890747069250822594064738690055915117634428887356059722936558509764990658131848412770900051954709268221008971256749042663794229799533413470059767121391616,-311155131462065814058884109381628071115096984111443510974037529385824698173264159742647397185639309971280664128912587133003174930259593449717535131757281385855234037075141074355861509792699088401129472,6067522729572827416042694989382373249053115019104332662532891921135106085805149126305803801667424428338368300681766572279500290526198106406172004151372203311712027811278125570197319257872039496548352,421103991218754669362127453571107273328178559766064575653497300147121016828213254343991654927170420351089071521491784900889853851339521301329818870663434305573901458124855170751785914689142828864626688,2529825806456531879492750712965470940623332193176491741271933536044190709375963274432544130074891184828841118950564897663619453175656119213840712329724483501004121376454903740572524898668379271192743936,5470415988325906559535052833229898844907459177271383752661125703410070299018678667920370770596725729156517507913006963441255638108920855030803520652951908086616777550460180747488240263709416239289649152,5050606300411715911832183745767730085012151567954410532092843104689949430799798341551861108068069794859094463480869105463646196725503284929835207300567297582230974824852031450976255438928461581265366016,8430501811232871393785356362408242113619112044628116528803086596178895370667558586648793922586719083180221101918573241651130772341050175160276149447100821444603980877500533662601967344018923612303119360,13087838127396047610851593287149270638494313994652013534771879251981659518447044500905746950912210664936126292917333348748061088225575860720659853577912331778236928829838815000255575534295219383635856384,19239376906709311055424080775011390681429150116077786056679416620963109477980678311935107816658406959516424260589770125679897870473140848975423453723157961450677295017294004495494730063079573758824996864,27130133937005072932248861580122503746517310977388422450893012413279010612585710763761641621550520922791570711639702846558815241204575559765925671805741995269074590369754564537766846297031936179045361664,18525844802094447452894720664198746571425326232920808595273600757612733562505714248104528922314604210977139993670472094053634074596415987168706639727507183401333482503537706559555233622437280560227661824,49319177458791552542325239311321719481707558563520599365486553168674789596775823454123689085976490676989172516303304989945191178507255479758903826817420544184393488888694605677679968195426453951899922432,64170790520034356896075737663164157853217250217749741518373547774310958053919217933890399702002077024574533874209674027526564942405267343354668859739433366347462782626505815532307014073076410936595861504,40788162089505637044931566570927624940634486796204290063198023794359851703182976785597374422289063655452451479259673965575104795172307018213748619835270084408959836232716146281344388786938294841926322176,100987294811537769139653505805321965631378237392731660775871843940450575833377465543363920794421470889455356940232221289532853847879276054337154174187352064037087542260916648192428313816020880559625080832,121115157707678726267186596297437321587837279496149072593682200121980575713629230423654440061506345604088844622387174417057926489320746286332962786711919379835090111785983062301413199396249571025438093312,139858300482963579349998777503909860554110766451185593984829151615599498064652055803269299201280151221660607802296497616846641320671509686554793171884284570272040873792254077384437666501762551703574994944,154484670253982400223075326027674619051114146600989039443036299011635867428131131928250584742932752919042641436549029671357291662061892079752566641088632737656940287269161869123434309415087555572348919808,81051900379547758665737642877077869154754701661437145492110408948033192460987815896808205442534438374460774346608610913619634819928659329624324789113591655289640518592887982103914557567980993758243178496,160347825728148652553532999879032551777457245798291626886139542384646528141115040634318629363303756813704024732003322703568288524486576102249631673870268005146839706568308101405339751219224167188521703424,148071774897460344306491914610736358370804362181563748421309101744161557000960052884898271437187201051937036018332805276110383558631905258376194380443325071076620909055405590431796819523766953376138085376,125833744585062513652707642068994685175724137283688621048039485810939056902821365346087538992662257398288477288686118412158186085637557371438662640499106684728064781643222158703387778143955891698849049600,191920474596087223355806750418275038088324963314455020963572584842398125905496649874745783646542433383472143841698211244587869730082140848453372467759594512456019079508819016941443072180304853711311136768,124267524010167719436882412940884972499480706644639062164705775959981689385123514420385841891222795887024757825234031660158281374929287952676624369214578664118784576877483880126685174290669387597810112512,57215703060666405800686836797946814214000953336516312442524188085126157453516311537005011884881620603539078669435094317707375542003147483976176462622696177029369710361921125785029079635786064223538487296,-1425199074301802281872304868706832351403327315209212345781461390574925524352150959874138522180618869148962412757955452979012088917695515062872303409546495405525978726848318814368420886727854932536627200,-23047263918480005318206977923391431906282366345091059001380306678474709553191958858647432997427394125836678658899572806183161792664216772149128275155855736898626393710011377180896249314501518035363708928,-74319786298514792656953175633135931023709357016065437701738698360134995030562720229971872341274848488071931702330662377904760352896015187970486895812167019969847177961681412939146328160078920189030637568,-86693092893608361852094380771930107908955758790017690413280247157845420426128397126257456284162820175604170458140039829768058695409248252618460366243095789642295647652703128581303596663180440297163640832,-43065074940393261492443748464065888002716671159261990452247790417329067929869306246237520385751218975849933789173557075383682500374619958038819664327952109152551819327730221244226162483307034528573487104,-76753450913470883564740483094490963592710343926588834246925088334656611053965574366074980833250619349830376291865336146653961756241000169805508789424329561046732687113855864847914137880608284324690923520,-62782700568289567281912071922455266701702336404390480511970137697176086535705256123992674879976801622941510345326493441938593225395227227188058588631822927539052771744779687036017527195984839861116022784,-47718897514965397026192618583056668884421627614531899792395313707560736140379780038920139124011333191244914273575009841058496330850016559943634293897331313504581166255610537307893827674177048171685437440,-33943193060613424600019924832639500152574253843868076496729374910851845839797362632614525244669961215097813703772618215155000218107960795940438101526507058685870914696765848991246327407333823683238985728,-11347809316860165413592957721892013319853486518782988103350463794613891140046406363853903882898149065049983979442102074570434602626818942617050456293093564462289857990835305351578233578236294664098299904,-14303966755078488803523524892064274647153227576641632801015142083723784611129692703818765607833493244438176794326385135681677684358828484962957866429106132396897991741700644402503828747319734334189260800,-8511662544719206365102282533431917117588094464942407084411861953312168516742763554322929134420667645254261535564447487054099954063688948984209410293021099814159470666827268260770009158253227749268506624,-2393027459056965520089419887219387724449939924882040925965666842195927659503782350921623504831487667448714401071937338004883885618280669895058156023165278629900581208882410603927957207376270934671797248,-1271695812567269150615466281985746601536199316443933503681234922291358248109376275966959233412080833079471158042617452045364171698884017774009178354708564569947369556044188390851115494230425143044068352,-319194582658853775048966835658537279438906209472121955750459256465644123822576198541423351921204634756161466105800823761447965886000513862916202007837599816749134887458904561817318283135743657778726400,-151195784861207483591313416254503672133776033322604207067740644883431235520864964768468503638025811460009313297664521784464450657631363441751355788291263671830984522868951688618544983822192567344373760,-33726884165147425981257301806893664017957069695200716231512231828266541786901285248363231321820459939659146316000584102362807118065067987121198785446374046205268726668453466383173785149361705623503360,-14133127403543242321323590153804996892934734384363530708313801744335471191355229674526982442154507811784732661634411405132841839218800699320089990336901701109715369072971786971892045870396568495293440,-923504502819302824851978763774473335105171936722511858393375521181041739069168302534319791368041683991799390571234158537148191714625467842612674622660877379383212826959842284955933410131419776381440,-168417466249293339656604862675988526080055677936998044592255202697482480823386796689826433143816903797711914669647794595781781946099275980555876857155503557774077501423750243757845042853506714777600,-9444004708805522733632006700972330242612919753972855386972602929296302116553364823164916251613753978959867455152389588896029344611815449363496533984938351304778950583844379013052035110780721043200,-2891591359165455938268984405983884901579640713379061105899836128677015595962422641143537986704245626663664723708126966580703776896186136795934298493400391164731828338251791726619393818960691916800,-43696571058561274374745927452308656623041260411543456044994646348555983491688322673098209034619030531865528803156373735974711067715455650896871550710700858027921256815915809471590876216765606400,-15048999672821057047525744596103222241141408058229638721537308730950680300605647581482518188805947080407841239272193295003193684733453925216333730025462476577347957870036578395980871601453824000,-208706797811712998168297499014744701132618243949308444163355287119556411513687075074359926697491917351572308979656997096791853683271735531029754155172919299064852523953687495876951863004304000,-5001847982861814841142063806449986071949325362374774643829582797339197499759382952481975087071555790746181727439823530481829290312381266385791695416159864424282589911613199564083125739200000,7376944762091561160697873969241890758760472630961367519886697121434695743349324344832041245848456250329057909090726626750548644658753427009930752262752154850973609337882191683190132690240000,674078328954340331496450485433879913575361099705283457937432473954413929991339630682862343883669815009025196116180063253025218354580922383610086085637030620516091730638849229393420789760000,20797378581551106204660370173137193432195715043361301745048663259112321073294882752116864982287450867850337686850576828264576892049480608578951184385917807746248589377155252453504657600000,3142465736879522089662171068248103757973105028967863391580533234342622831131702328086610224703529788874025615800501744396409707702440789522517137751328601580943765429108312259220126400000,68113838409100762426233419560288307163578976440842303808717732480549154345846695189961121310890558312515791475224832241553278532274044299913380394208147526346399448845130836373558000000,1296064193723273560548085636413961181095444339625935880998102101198879221381232863312677843291430708932072226443203985196986335379295836753551810235987668037272339701020189494048000000,21800150310714763839521264094523252330039812078872684317261051030403071063861942514768490454742218314221882969966021057944632920594864775835540294676174023710860205780260470577250000,648569925906247621768052851308734070314528584012580770647149384124633132518488475156423918578126041239922187890306387579436615002083412314276859628003466524587852982124419542500000,51000928021703810292245357177442510884691686589847552548055057632025284857880366083755143984288121347872050213327636848730535822327427866444686500907833060867764002704678612500000,1169404025046799001698798277032568234390542655249808071548148117506334269425701431597899722560211292291493122074874146586102033764578039579999123983622797261995832800626750000000,11603961325176042422814152987895558493229281856137541228525037946417098238102213623909935904292920945403172703333913581602324110178949577839262376316822541895209755974625000000,196431880277372798564708222045211058541286080161888322894936640140129703958819565089861778474639001642344362245276355207710532371723603055272494603330096515720131767250000000,4170217238460276168166303128306809763623241205940807496037532493266860971516700402511049363743254358597455073470183569793715784877588976639454759650254472134347916875000000,11997091065054914749389721958715219350023731361772264149995697801941756034127266104309507059354654783322885672377450512975114341573334297309010342328077398968740625000000,107751278595460461083727422718223538884804713572181830539250176906780145467233172239018424664919451935278835743648710190110876975556088896981612609324866046519531250000,353953807779435793705446016132060954201335537979967330716466557704474980887750715032694224473823719580772138263850565520320705377849490656911873937913320332031250000,31483762464355056189438626580554108024272529840945305491170938648322685070314517269533197557966129278626449334125348699173147773662814567479137944684478759765625,7274441815620849151704652943609537911197424847069937188004730633070560543766198766925815699134203866618699711523831013515680670282846814738381314331054687500]
private def q18 : List ℤ := [-399199297689430415630340576171875,1194505574708332012585937976837158203125,-14522676848005907816590140878009796142578125000,-343454435810790946204747479155651917457580566406250,-381497531839748475808742573031243289999961853027343750,2991232347955659655848477918368130812617739772796630859375,6222777506368926089234798464483561862239138009594898223876953125,152198547843762803618764750367309545611726483830977034473419189453125,506788707109751899638051567598230972783332605346134059968651580810546875,3455403767894755985628986719851447458156465464007965228006160794219970703125,25566004519892682262145718279411689009847031761260045547796974073586547851562500,29662651843603990811757218166936406186191442676455277519513119409155513427734375000,-50892943210296301047363595162028929698241075451753187393704488022296039222996826171875,-241323504600561090166505097679611949030434195086469711944149857000497989411390261474609375,-527333084321061110294788862155499429158843082671301790378897638896886036637516558417968750000,-242507925875916578738877919788606359198949316832894122912773150492453243046252761979543417968750,-412031728297504621739444595269789481494230876076355933114694255780362077454896630465440090792968750,-1964200363084487047797845315520578085227686524494623889638721155626922997102904241691502733312771484375,-4360738289058756386169611625334753398956996170659309451257090925768895121657221006446484791491135530312500,-3120089928892329508469919185826849532172358928187873128054459979515205383920943753479954461186367131039750000,-425596689118332479423962218039564974993957004093490069504560155246176204326010874860727437901542866985680987500,-67277077401997311965109454453250711040574765432199695421406348597731659461824463951267543013530520252712867775625,581513752867510840839642398047350564147827380946589944540902998006459527972933473221744048914647585620321248602075250,144772577234213839681293918723370122045879363140796733872368010448561525615712889694513736429793225790099230291489420950,171327595846295376808382900317522819967147471996640064574107218907496346731832609454007160423497162381181271780248100957600,35897545710888870365850645088196853016768400342005302438288503365331023374422520974356311754804597469570038199604052506004850,-1405571444889612505569145150234018398238849037634150668251310705632692994387050925402325217964458970270552182138086177103868000,-1446430822452085331461054622634525639646152043309620896399331130195637675548869357801717796427800636457418846393349765936212065250,-222369767872190421886312291793725257249830034825753506757761835021572094785580903981485698254202486333795292020916690446613705411860,-24073564688566600268182093958238323102400013401030613003950521141001525774721709434214572620613855812335224429818538318318637162356700,-2332960625517715610623502881850666379727655135867124579337895785370381169697530030373726357363107938600115352215725310033302722539999230,-226358320357752393079699188438836987009788040058082898890633897009823369935708151571579924219084560074785408096850998336182537137368624580,-21762350703468745341684022474353184857361785334398761372199331308988617953112113454118438440537012712757063948522893386137372973400049519320,-1906928872702314358954620399329028942975859846153995253131565401765926067784935558171453119641782803549359702214686920283347985936650327225680,-137846521813782706877030001989751696003390768278377169454720223287735474474801359484255156491686383588766974303830576643253957686780910671852952,-20761908304838737866542072352935788067366330818256671078303810202285253761191654052065851236777102281336728184066228204099752645508174922590236104,-174221160838908276570666512751259036930803755762251788258994238358722910461212440358902218815782236856565036893916676582780308873205767643139195048,25884161464223870123674459330476639985689848310596451695351915352076459109546673226414927219106585893180328576385086177031076664054757257957088601204,3525519953225975858862832959618818070455943297733108337564377115036066294016544310173586479787200079942804060241016974249606211703367136297503124759666,296405885922935442021145636931542092224601492158884298435365971446428262884000564609372190470781987679567652274759587975049010300650110905744412154608084,18382171878430209809161555407839767361704102169780394076813707069199534875861165979678970291551785213219080523071814087264877159630084053248524763941535812,846603247533965957816986254781334346662653683478605512969369492377927789369451703446478966464192980096681705742503393386395999881227540485642309312890651832,25028122421751569107183021406323756312560384977303995954252429454170022469482757106186480442293903702654949377476580540310525551181591280101926925315490201664,-16634908719737047102372526440498580318010509435749544490690194254307125165126214559791645890840703608001341165532635305662478230810490755189168411965355077312,-61068829323644144064823531911282602536045263075327449330717686944100939428546859835854263845325820952243734055439731989669898602902588847792066905483869275692672,-2472543541627427963737660421126023575579498068269498112771750096427724708690447839408628302554783531929979527281614297551143782078632998827568960709024938482521856,-135228826765769634812874878034528091496961359872026253087976246863764724469809042707440347812528871741760939151967979599584024369342582773565602594713889386016779008,-1487904762393291262981131766344441337731411686502494816848699865318400803367370644215526504320179975689959745985656660147843537441541724170841611934460457857518196224,-55836915297360860229828353498217118212202071972911001141083590290532163250425240946461653182301344202618295458955604581691662238969774625652567169588186536188735221504,-452591579399327640595885097254878100911019932508774282733958726683652145995115298335800562376080723697679771966149517452908652563110439700855390855260972429654524299264,-12022019329792937286230964729183709956240558913923809240155338169882928359039999999246077473937106748996297436390946545581298776717879895755731817776385816747203500608768,-46935012136444494437886406173337943800179610676851458751214143122112594525376389849549569402558617555210427897567307513061663801370164357482530838095599275646944386465536,1304393619449151929848800360647196039595245237650818960962434292646245489751364341752439090386267596133417716121153908497885383512864086654044640639826995088029751352577024,43146219684122401906405845842606240794127705209809801307717983737014667901563238988420371072200214974813777117810988328236994143485479210164084382173942934296985663516321408,2635081647633973316149012939028630237112903693585741062513497482031741151897799073336289138388286979820010271553840261189709387877983789099316081877898386261377360990973988864,30610334327032466231012293810106408779290003064297479494820656564041683113297961506462352397587175139146878218395333351007006216782724121252415518278442142379289940624333758592,1181534180542991504033575065548644748000909175808865203883063028308721746245349005360567445000175203040521586842313750019002720060010527653154208499813627831563014765744295923328,9715479760899921273986010610524166262711462855222413130190008553509898105650413870183191662750782518492020793527211506723759787655785690032517793958012669931068309207971501410880,272742703938048964289972310806561542809718683994300202316761174698011105006982148054928973068527863569833942061388035621060123312817258897118212722909830727875848425991268021411584,1601416151297558434784691985850923938686218526438143031731034785652080766859860657124668099962884604445452598106702259526622406341675105069623964496086322777987527251362617951876736,29461068945722402403447041222981437857600555055320900052111652125330610185334235479453549074439780338086122019810263161809463079728397900720552056430249437320651378455926918591654144,80897588935761839351968882992268259014165020813653532147066251043615148625615415672038930595531688602334862193841877623903040707715813242399177115957480036180139860797398583384162432,-101466063578293201406202715974040616136275561910170286633112937471314475981168236904069147715666657285531773012902063764508505818522525556401004162429149202060415145867979913065480512,-9755253393138842345811243174886460248053738219925663007248334140067862377532720680858468660549131819747047521614311105881769229451424980089013555044630932016999776375503336508145677184,-337899117556267527301389666692550704580667929889176334559578244425007973055683733126830118086816468938114265275821221151476444015991570670424556305893919736419415293391320865554424866304,-2066339476431725824116991937458104675921477952128276727214149206143344010265371354969159387050593896255052678818421456705143886276880188380617024902330107237901257598298137084264211796224,-18680174781862169065297519481231935813120945438024282215388609249572265615647506408986188470610974514704183155093218226634789248983682899198207669476029597885948685301531953597561352490496,-49436110734301715804547623333330350151777254434692381149825697899037999468622473003571640931830760773119080448792520315877829211436174771455036063551792279132008289680292872444312301027584,248277814063471554495036527057974059853230596475366731634974355494301523493624057370441079484865874831233932184540448734414699594992427451368089708314067204772402791982087102927374296110080,5864005659211936875995905185257057473095318979604629862193832386428994351848142258989306730568394421295966477208949177052298418727873694743842440852302728771315936229562739083186321941799936,105385899047391255704228850562712581781846883134443032884783667888356064519764853449242339588792618563930142084505281470676166222735466181781444504601886102094089976600410213079167418274611200,719154820681570399641725201809010288316820724428034437198816126187702466298129588434774036287490843804124541718207934050018624719532665873987188568543031061818176268659122569468227505298665472,4175559762030412652848443440427235067077303683599453855386226292369504418288512339159572491925372422778214928338069527317740663249623071016480835744054498500360191946285980478256676872292237312,21413289842330660903414101032005062392372902597960298043715948371106586619479722066592395933455057146417890909009955235838848147333415847239773216607910047000749070030448804342697560712418062336,98044921067702633610139455341258657643110483973279995138577521109331092172282205272035766504880276808391899479353510816968797760435191330296236329169021762701395520275455683411365829027865450496,398199614461404622153060795406994779333046860541377458035572114684084914518207332509293341896126225923295206384752521772975595191954870687246793828982514761071620357973988319411715302546223096832,1392609324291173022302117853900775961888188071280674980786010961231539616903545120044258120522166000277531907149761034578289558069157810222452294025577927293008709708467364099149775884485989017600,3833919773633763139540751349240096259856607627711927025715734527800372409055752825847010631116692690413444202975165906217275883660135049500588396016503001656303001031180717790124370407278402965504,2666228874948716125806469583723328923657361885642490990596258694971703799289767900371306356609183053754349564903788335148351263981084123279124640971530634392576511578902597311829231240133756678144,-6235964777310244633692810263507454111153000436652392080106161091411691422654729196000565054795893281513334133415866285111153056414982155926373468695884992334480152795672746195936600768262261424128,-34751050647198730389871917610583509060294395446555079344903034886013161331625089318466333928574641289439128230369588188862141384531894262469748867101321977708514140339278753824781648062918290022400,-52187722774492353820584085940736944090698016479152667060219787863073258058412128671221012150227363172605499091644835795398216579998940326161578084540927410924516955684371573743859724178879835406336,-247499953600320275998864303311154792566011914808154532688048311464352989892565990377465235091640382803596228106983165472561807549236384614599921451242670724732698831332694565116671538503629758660608,-501882844374533718889625608608437239335274213236946234227823762728985712195382898114650880997979420858541587163268926439683969270962473781075064370543740960900931087523829902867232789506016779100160,-445464695054655108346621296256199701412439737265297943110689814816815462300679027429341021983225023970477033133000989035515226460959487328680206210602976174476473781560158873026948778173373542051840,-1381552675469166337150767932665594097110391453909068143463524326463512192443574108203351194912201017302187912059394394262929753563333058964167156708210449281352767883955510241713403731291569649803264,-1814782017353959715708389226700586359234008241646583695083652702551235142843050276901693930017661530786695118844822508549673323911833041770252566204226340330417787074838326846613448857397130479214592,-1813735539026129272372263541090583115675736033409344787953390777270565734296367720693084298465461274684379143426863557020894535579898531499712802662234436945291628506968514982417583378208147992068096,-688074415112085676656531599582082814218716339358257782160518484438726655084840906191799909326825562521062305296746499164423799155313575760026176742285093406288460566837496839433539262165016847810560,1316050249991782513869654682089303258411155158502720219002412574733412862392933103179514325535106501327198699396890724003171782526168079727383130529064589215297412008334756172515166314780608192372736,9596766813806120161562199160233570319406757620315311915050587460663810100503217175972402309371862353613706022777372897208451153519838214901807736901009005021387525871706683306108311651961604761354240,21952214824520280891565882475836300155766364852955307512230921182542890286585034151313336961294298142725288924325993712247342360488143692353039695654423669151069489838198213541793520147811189199433728,20797195009311979620810532976772471193980438912841141569318519006102589284763172195649730881027716634826420727470615246889526813551843516675030451424322376338618859236919562475635751482189213889861632,35214866282330946527664090347741808558061991513798516948970898585439894764517424158623574336723217394407756157371790634971929706307213896354958068227975163596731265795704215176879009393574176171603968,55170487902014761177748520761001491665075657487274500478589012726848849928487299695122933149718804681884202330645186481845451383858409055808884935611432848689855826583399960231840059147237225265612800,81661811135980416526010538922334566218812312219236383111185071891895685676015329626926794025463219825878826311694612337136962930893825803363394590370473852179588026415030450196509499060807085376389120,115874434851571699627631099252346876754791365880500792602961689220416721664897886254952602044163842803541988837922753853115929168102718840346975899477805154278595519469849970410524776317623520304082944,79636335801538270507425563260451617670784289872596327779223326652321078091987308052028984005564156033890497200828079293988810650516021093226586132871127971993829637225206315555730935121746107636232192,213477704573197951117108493624910552717513346742442163848592877731000591640973337395413180445076034177145157352409879984716193018501155445849169656215201683414243293775008549918654573599143619488079872,279763031874898701676835812000071442131286021942454272658731345292321050162422044544899733058094388546769347602363551520273702748832717569252100713117098673967721727199578528875144193272594644840865792,179056937240976578218931398745574618315706340819438909838983716820879105050559070429385857898940872838646174466987809868535662333789310234353575109655906983302023067863200290514758540768954001792864256,446022471467948548172775668843797323017341239247477325855044986643847320809060580649182354042371762118345705883707425604910669531964467359340582322193540451130647130861917972737921027737761754088398848,537446489096988186716076298695652552578259572394510563279787457708211221601679956839295051166868374851423780551838048053013824299094592134210274332916643097931409119949049733090344911639140526394908672,622508122941170114981696847217085709358019813649225649556665103088132918081607351650817686008386979586208285077361993422224269834393901285577476663125462121972831574491687503271942333692613171538378752,688426059927513744326015651642948111708669431175335320940049660188210603683048007084629861981192881159096846879401361355796708337775016951423653478940409872417588971143278439249220463778103517584359424,360903438572304852140562985953921687895457351476573134502988248602542890042453159217985659780587196715022450607885694525026278880706901600179726216609891260865568889336440043475167855331243049854410752,711875026717130256295878061746278414675903927910180268766897866942788415696569362704846405249689958545260833134494147702665253385526757801999486653244852304586093676701300625029532462569725698212225024,653717246853444593464246736186087823317257216601443274345864556499544633574859395059017068912424011761530876307576971866926414873070532454891644976675548720627226249984935670919094042084231846328711168,550414689187096678345726953709553358805493817759359315595779200492889030774087585709086661502414660928126689596654151403016866283270946215075096750421020205266313107615841255335225716767632486039771136,826369921239926668452811636223965302645136616531372190663937084110492071275216446718631771585859473499172528814086113561716747302828279782508942122051293110923738181401065751976619144344202399376044032,518604656260686649926888564015390658857057080417028571121589184504546983046721865868980517328881889562894564330518424082780927154139231920022753299954047194086173168533539552402007218405787040868962304,216705480275539362451381486087125531298221339296209614441885027388180453774269187013526912828501617231108010485539582893368422500578790147461973054760740986849057546608915539974271645010827249545986048,-44054616109491337206534168338819008955012821636453490792603741635085163247043081676008909385147813548487790191924884522293706680882067783499183388792024283311515267338187521061075103526100167503175680,-119636010946437160664933035344732656109209848351988692416765015617957633858382906288750756295168929289064146774988416097271253697847372506633933604551639242806313145726227714544259370932795996758228992,-358945561642994724338192766596826836016470392435814741716652560693843966729056585236960086352825898993379688240187357765636452443271927403272365247233083610492560105520335133839773561186660682666901504,-407010822007117531009768713898845367720629521520040627348553217837561057837011773831015862535637468093087977552546194177616601842370592325369275507061476037337006912312936818724692110053761526329171968,-198833623477153314558231009888637521504321886801781366167860141308954819580688106065096547919305778734505864694408679744656762985033438873978484926377341400607781171418125567225729160140688609226567680,-350140530857437002464446680003491350732040211401758116384679987897427594983736639941560153418606147003328331971464179154226351138876623136193065373288012682093494709783115570867645234132756162890096640,-283640547837209721869433880799337736946427697229448875779104803954733649983216394197425556976576467475611286772463567674999380332655451843171786357150144033526868035733493810839835153876084087258292224,-213775016123058417869164253848586662229806204152689698463428782128224396676963472622550220167169976791648241833979907552381456009255436853297470196120586390670576970026233606538856497680466011784527872,-150898044453389573537121197614440550664610464066552367115650456154451931396328955233116277662646058512573655567042207232226229114858347179471221985028770727086683113721492998188254376140587676972515328,-50084477694678711025357582382742194886410354306611841131261141460050723802294763938287119259182404874342743012232270180148203489545533390693312626824212194705083676687781621957150285692734161200324608,-62693262225254498192265519579734345710830705780446661474083687413579948160318354147188409799841887977992082864402931216062652710851497028960223032435014098558177554454714953886124444388564862074159104,-37051552491563409505136929959697926159894336344769506061254132287879330213862612635102899995965316579187200846152416912428103474485168341896506477248552542992825338806986637459068780825517841732366336,-10346058838156110236470267323561098586762625171154248251462459458750572955602135932913613612511311256272723985575653242544949013215470085158631324509820474882772583505875132986049620157282316823238656,-5460235462866362754136701944196779843461176299095796925249354409219807795981198394623866022641386689596106511029703657547990496006457741837776277099602168169632705483589765403886493156520155449145344,-1360842870587194042606967854432938106609544027444838011867926321057875740161438718688080031469576606037440769874755864719646660240771950070993100878906301839675847825528553628420882767432532901995520,-639872320340660479688182883729639269813912850741367278377332147046952149584711424076768462860122828040910141424520543407444861827942383094723016498249551626859053872628697425417248785369251015639040,-141628801970420994509401476676071340880332421725420262432680678368824121152428634030893104200407606961956093902005914856168459026561860418552332024812406479328020583622014560046408526588533734906880,-58854845715912391856369263701182790979902591341572402198951560940198836112269328224817123891186518959329518789987633561833126916685610051551090273720806221644673089459593882454150617334473360394240,-3810601947333367493312258681096739508522295867769326770146620043149920450731165058822514261883938574671043172653128657572153109200191026416160827382016042754120888446883684542452009971946335431680,-687750760676813952405535401427205780074496761522556785993914991570093191774330744556351046222907676066494731590492642822053222641523278864837728225035467171260951416558416341953664697232217088000,-38096643555094897570755237107476280538684071002372553709390632732310725910205054247151832725517720906417234708638537090598839795135304854745208062299971696673961666631171426714225446039070681600,-11486861980880697127363041009655740979941931738198876183837495070122295836818929816140590846167159981131197294325410394395624873801789035010747591311134910041364118262745455572519911231005542400,-169912422398517737342011808190033282527509990626737229871746497170250432858326374029937128730750248505299860882635554795377051828618651158329100110679175230405233215141798340886088731442969600,-56440204880576457460920209634936408662526029508290415435624227754362081690104737887760483773768290874326092111927604882334883226819956360697128079790099519059255484216752850126287637472256000,-712046063046586720217473305052435455149458677456736090249953410573977335320286704094420254672790631824772011816870019923423400838632082182733302228981000242581667503404619656644269748832000,20148877345654302266299213756096004110834336406692502096138133924666505841392149672441139958173792593801583773996458137671769648084806309774920810766578284074040778266976728654749760000000,35097641794778031206783861066241228137363311621528095725912577213537044661152169670568922092636634209467392325592901239136152290051875345231052437388658661877056887746097776803166286720000,2914863425660357444852893446580228791064238875574542117058726552785816244715174098064294841279414604322055232757816046444457234441839378560928717706884154884646377866169566813234691840000,86613119623996845847779395920745817073989099559160234241058331659924861935062574654010667958713690105671277980924886141197938743288927679892673429153201300250378704207686707142931200000,12784192285149505257019409149974774243956477982048671628552089948855324878829328570182467143798947606634863644989860677089803591469059416512608381762234541415587618660035416281251200000,272170591520797703036784467583110206966524921360572020320641768922867934138321031467860256164145746860196047346858926410261748831402096750057831041451431248239838322173768201724000000,5099750013538914162798434648399060644793855324637792315612849383747399478635723310857594835396596827612433681220607688090476119616784967738005122367548609470431986104729880496000000,84580396556121147536135054417206759005873721610564880649165621965519334492898121184650894388101904247076418303563829975896871562188169579493574821217338134880443284006028021500000,2482869811352417041893340733166059821050659432928797942828394431333712795055891085663082663024906265800526055703606869657713816257436193209915815390024944494319644680044620000000,192712053050293293499231896710227708316260553552630024194506938193212685293196378976387891007639956313180819667485385921738451853651149732474990175586298683114043678580825000000,4361978219732900733826636690411088582394698067449600142176651718497817147082920218937724098094286749861351118160095316446549412281316177851185890472249323678504168989250000000,42727573705521578571618684720437277876255191291543560738585270091859001217607616702480987049438356365728106409811739534795994738882887680191572677645675693535839160750000000,713923352128084661420244536725348671045755735961913907189629107794609166544527404711817576403856468863851768979038497740314714844841094401562888524107411697586894000000000,14957604458211905279562896633910265698279856364579986904406052160162890926712952843395088227610413849234923323044941940618838080495574267257545682173850083672623750000000,42456900208144242074610232556819200150236287810027345369916504897535998105175365717850718748356774635241458454770797239867830028667409911261688705201344729165625000000,376143113783975933525903459620466218153599136445111809547552288931376106761304074475674511652440587799206614196442977882721170076769175188355158281507090335937500000,1218463798706641436153748718763657297899645996839894159350761453142032665734829502755580697840977953809392867623767057481830789830222326647034385760289531250000000,106845180200284230800506122253286083201701845175797709289865531345927099562595080765300991313892490437346065841227105533815754671576060467038938741027832031250,24329236841541301510717902821436581642800751996889422033460637568797861350388624638547878592422086510430433817805454894701273144758684999125021118164062500]
private def qknown : List (List ℤ) := [q11,q12,q13,q14,q15,q16,q17,q18]

private def hi (j : ℕ) : ℤ :=
  if j < 11 then 0 else
    (rad : ℤ)^(j-4) * ev (List.zipWith
      (fun z k => z * 2^k.1 * 3^k.2) (qknown.getD (j-11) []) content)

private def unitResp (addHi : Bool) : ℕ → List ℤ → List ℤ → List ℤ
  | 0, v, _ => v
  | i+1, v, y =>
    let w := diagSolve divMod (v.map (fun z => 60480 * z))
    let g := mulA w
    let j := (List.range 26).map (fun k => w.getD k 0 - v.getD k 0)
    let t := (List.range 26).map fun k =>
      g.getD k 0 + 420 * (((i : ℤ)+1)*w.getD k 0 - (2*(i : ℤ)+1)*v.getD k 0 +
        420*((i : ℤ)+1)^2 * y.getD k 0)
    let t := if addHi then (t.headD 0 + hi i * (420 * (rad : ℤ)) ^ (18-i)) :: t.tail else t
    unitResp addHi i t j

private def resp (t : ℕ) : List ℕ :=
  (unitResp false t [1] []).map (fun z => resZ (z * (420 * (rad : ℤ)) ^ (18-t)))

private def uv0 : List ℤ := [0, 36864, 0, -13824, 4608, -432, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def uv1 : List ℤ := [512, -2048, 5376, -1856, 296, -18, -1536, 7104, -3296, 402, -256, 1152, -720, 112, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def yv0 : List ℤ := [0, 1327104, 0, -497664, 165888, -15552, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def yv1 : List ℤ := [-129024, -331776, -322560, 11520, 12960, -1656, -387072, 338688, -88704, 7560, -64512, 145152, -60480, 7056, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def lhsO (j : ℕ) : List ℕ :=
  if j < 11 then resp j else if j = 11 then
    (List.range 26).map fun i => resZ (uv0.getD i 0 + (rad : ℤ)*uv1.getD i 0)
  else (unitResp true 18 [hi 18] []).map (fun v => modF - resZ v)

private def solO : List ℕ :=
  gauss 12 ((List.range 12).map
    (fun i => (List.range 13).map fun j => (lhsO j).getD i 0))
private def qpack (i : ℕ) : ℤ := if i < 11 then toZ (solO.getD i 0) else hi i


/-! The differential invariant and the differential telescoper. -/
private noncomputable def rrT (i : ℕ) :=
  lit (uv0.getD i 0) + argT * lit (uv1.getD i 0)
private noncomputable def yyT (i : ℕ) :=
  lit (yv0.getD i 0) + argT * lit (yv1.getD i 0)
private noncomputable def facT := lit 36 + lit 5 * argT
private noncomputable def odeInv (i : ℕ) : Bool :=
  matchesT (lit 60480 * yyT i - argT * prodT yyT a1 i)
    (lit 60480 * facT * rrT i) &&
  matchesT (lit 144 * prodT yyT a0 i + argT * prodT yyT a1 i +
    lit 60480 * facT * argT * lit (uv1.getD i 0) +
    lit 60480 * lit 252 * rrT i) (lit 0)
set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem OI_ok : allN odeInv 26 = true := by decide +kernel

private def zD : ℤ := 262144 * ((rad : ℤ)+9)^11 * (5*(rad : ℤ)+36)^11
private noncomputable def odeD :=
  lit 262144 * (argT + lit 9)^(11:ℕ) * (lit 5 * argT + lit 36)^(11:ℕ)
private def mulB (u : List ℤ) : List ℤ :=
  [(-1680) * u.getD 1 0 + (430080) * u.getD 5 0,
  (-60480) * u.getD 0 0 + (13440) * u.getD 2 0 + (1720320) * u.getD 5 0,
  (-105840) * u.getD 0 0 + (11760) * u.getD 1 0 + (31920) * u.getD 2 0 + (60480) * u.getD 3 0 + (1075200) * u.getD 5 0,
  (6300) * u.getD 2 0 + (35280) * u.getD 3 0 + (134400) * u.getD 4 0 + (-268800) * u.getD 5 0,
  (2520) * u.getD 3 0 + (25200) * u.getD 4 0 + (268800) * u.getD 5 0,
  (420) * u.getD 4 0,
  (-15120) * u.getD 0 0 + (5040) * u.getD 2 0 + (1290240) * u.getD 5 0 + (-11760) * u.getD 6 0 + (-6720) * u.getD 7 0,
  (5040) * u.getD 2 0 + (25200) * u.getD 3 0 + (-1128960) * u.getD 5 0 + (-8820) * u.getD 6 0 + (-28560) * u.getD 7 0 + (-40320) * u.getD 8 0,
  (6720) * u.getD 3 0 + (58800) * u.getD 4 0 + (295680) * u.getD 5 0 + (-4200) * u.getD 7 0 + (-31920) * u.getD 8 0 + (-100800) * u.getD 9 0,
  (5040) * u.getD 4 0 + (80640) * u.getD 5 0 + (-1260) * u.getD 8 0 + (-21840) * u.getD 9 0,
  (420) * u.getD 2 0 + (215040) * u.getD 5 0 + (-2940) * u.getD 6 0 + (-1680) * u.getD 7 0 + (-7560) * u.getD 10 0 + (-3360) * u.getD 11 0,
  (2520) * u.getD 3 0 + (-483840) * u.getD 5 0 + (-4200) * u.getD 7 0 + (-10080) * u.getD 8 0 + (-3150) * u.getD 10 0 + (-14280) * u.getD 11 0 + (-20160) * u.getD 12 0,
  (6300) * u.getD 4 0 + (201600) * u.getD 5 0 + (-3780) * u.getD 8 0 + (-25200) * u.getD 9 0 + (-1260) * u.getD 11 0 + (-14280) * u.getD 12 0 + (-50400) * u.getD 13 0,
  (-11760) * u.getD 5 0 + (-1680) * u.getD 9 0 + (-210) * u.getD 12 0 + (-7560) * u.getD 13 0,
  (-1890) * u.getD 10 0 + (-840) * u.getD 11 0 + (-5600) * u.getD 14 0 + (-2240) * u.getD 15 0,
  (-2100) * u.getD 11 0 + (-5040) * u.getD 12 0 + (-1400) * u.getD 14 0 + (-8960) * u.getD 15 0 + (-13440) * u.getD 16 0,
  (-1470) * u.getD 12 0 + (-12600) * u.getD 13 0 + (-420) * u.getD 15 0 + (-7840) * u.getD 16 0,
  (-1400) * u.getD 14 0 + (-560) * u.getD 15 0 + (-4200) * u.getD 17 0 + (-1680) * u.getD 18 0,
  (-1260) * u.getD 15 0 + (-3360) * u.getD 16 0 + (-630) * u.getD 17 0 + (-5880) * u.getD 18 0 + (-10080) * u.getD 19 0,
  (-560) * u.getD 16 0 + (-105) * u.getD 18 0 + (-4200) * u.getD 19 0,
  (-1050) * u.getD 17 0 + (-420) * u.getD 18 0 + (-3024) * u.getD 20 0 + (-1344) * u.getD 21 0,
  (-735) * u.getD 18 0 + (-2520) * u.getD 19 0 + (-252) * u.getD 20 0 + (-3696) * u.getD 21 0,
  (-756) * u.getD 20 0 + (-336) * u.getD 21 0 + (-1960) * u.getD 22 0 + (-1120) * u.getD 23 0,
  (-336) * u.getD 21 0 + (-70) * u.getD 22 0 + (-1960) * u.getD 23 0,
  (-490) * u.getD 22 0 + (-280) * u.getD 23 0 + (-960) * u.getD 24 0,
  (-240) * u.getD 24 0]
private def odeRhs (j : ℕ) (u v : List ℤ) (i : ℕ) : ℤ :=
  (if i=0 then 60480 * zD * (rad : ℤ)^(18-j) * qpack j else 0) +
  144 * (mulA u).getD i 0 - 60480 * (j : ℤ) * u.getD i 0 +
  (2*(j : ℤ)+1) * (rad : ℤ) * (mulB u).getD i 0 +
  ((j : ℤ)+1)^2 * (rad : ℤ) * (mulB v).getD i 0
private def backRows : ℕ → List ℤ × List ℤ
  | 0 => ([],[])
  | k+1 =>
    let t := backRows k
    (diagSolve (fun d y => y / d) ((List.range 26).map (odeRhs (18-k) t.1 t.2)), t.1)
private def zz (i : ℕ) : List ℤ := (backRows (18-i)).1
private noncomputable def vv (j i : ℕ) : Tile :=
  if j < 18 then pack 192 ((zz j).getD i 0) else lit 0
private noncomputable def ff : Tile :=
  pack 192 (odeRhs 0 (zz 0) (zz 1) 0 / (60480 * (rad : ℤ) * 512))
private noncomputable def qc (j : ℕ) := pack 170 (qpack j)
private noncomputable def odeL (j i : ℕ) :=
  if j = 0 then lit 60480 * ff * rrT i else
    lit 60480 * vv (j-1) i - argT * prodT (vv (j-1)) a1 i
private noncomputable def odeR (j i : ℕ) :=
  (if i = 0 then lit 60480 * odeD * argT^(18-j) * qc j else lit 0) +
  lit 144 * prodT (vv j) a0 i - lit 60480 * lit j * vv j i +
  lit (2*(j:ℤ)+1) * argT * prodT (vv j) a1 i +
  lit (((j:ℤ)+1)^2) * argT * prodT (vv (j+1)) a1 i
private noncomputable def verifyO (j : ℕ) := allN (fun i => matchesT (odeL j i) (odeR j i)) 26
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem O_full : allN verifyO 19 = true := by decide +kernel
private theorem O_ok (j : ℕ) (hj : j < 19) : verifyO j = true :=
  allN_ok O_full j hj

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem O_lead : (qc 18).z ≠ 0 := by decide +kernel



/-! Formal differentiation of the sparse system. Keep the matrices
scaled by 420, so 60480 = 144 · 420 is the scalar on the left. -/
open PowerSeries OMA.S_oeis_a271672
private abbrev PS := PowerSeries ℚ
private abbrev Vect := Fin 26 → PS
private abbrev Table := ℕ → ℕ → ℤ
private noncomputable def phi (j : ℕ) (k : Fin 26) : PS :=
  (derivative ℚ)^[j] (boW 9 (idx k))
private lemma phi_der (j : ℕ) (k : Fin 26) :
    derivative ℚ (phi j k) = phi (j+1) k := (Function.iterate_succ_apply' _ _ _).symm

private lemma phi0 (j : ℕ) : phi j 0 = (derivative ℚ)^[j] P := by
  have e : boW 9 (idx 0) = P := by
    ext n
    rw [boW, P, coeff_mk, coeff_mk]
    change W n 0 / ((stepCount 9 : ℚ)^n) = _
    rw [W_zero, show stepCount 9 = 144 from rfl, Nat.cast_ofNat]
  rw [phi, e]

private noncomputable def mat (m : Table) (k i : Fin 26) : PS := C (m k i : ℚ)
private noncomputable def act (m : Table) (j : ℕ) (k : Fin 26) : PS :=
  ∑ i : Fin 26, mat m k i * phi j i
private lemma der_act (m : Table) (j : ℕ) (k : Fin 26) :
    derivative ℚ (act m j k) = act m (j+1) k := by
  rw [act, map_sum, act]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Derivation.leibniz, mat, derivative_C, phi_der, smul_eq_mul, smul_zero, add_zero]

private lemma act_scale (m : Table) (M : Fin 26 → Fin 26 → ℚ)
    (j : ℕ) (k : Fin 26) (h : ∀ i : Fin 26, (m k i : ℚ) = 420 * M k i) :
    act m j k = 420 * ∑ i : Fin 26, C (M k i) * phi j i := by
  rw [act, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [mat, h i, map_mul, map_ofNat, mul_assoc]

private lemma order_zero (k : Fin 26) :
    X * (60480 * phi 1 k - X * act a1 1 k) =
      144 * act a0 0 k + X * act a1 0 k := by
  have h := (boW_fuchsian_ode 9 (by decide)).2.2 (idx k)
  change (X * phi 1 k + phi 0 k) - C ((stepCount 9 : ℚ)⁻¹) * X *
      (∑ i : Fin 26, C (MatB k i) * (X * phi 1 i + phi 0 i)) =
    ∑ i : Fin 26, C (MatA k i + if k = i then 1 else 0) * phi 0 i at h
  have sumB : (∑ i : Fin 26, C (MatB k i) * (X * phi 1 i + phi 0 i)) =
      X * (∑ i : Fin 26, C (MatB k i) * phi 1 i) + ∑ i : Fin 26, C (MatB k i) * phi 0 i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have sumA : (∑ i : Fin 26, C (MatA k i + if k = i then 1 else 0) * phi 0 i) =
      (∑ i : Fin 26, C (MatA k i) * phi 0 i) + phi 0 k := by
    simp only [map_add, apply_ite C, map_one, map_zero, add_mul, ite_mul, one_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have e : (60480 : PS) * C ((stepCount 9 : ℚ)⁻¹) = 420 := by
    rw [show stepCount 9 = 144 from rfl, Nat.cast_ofNat, ← map_ofNat C 60480, ← map_mul]
    norm_num
    rw [map_ofNat]
  rw [sumA, sumB] at h
  rw [act_scale a1 MatB 1 k (fun i => (table k i).2),
    act_scale a0 MatA 0 k (fun i => (table k i).1), act_scale a1 MatB 0 k (fun i => (table k i).2)]
  have he := congrArg ((60480 : PS) * ·) h
  rw [mul_sub, ← mul_assoc, ← mul_assoc, e] at he
  linear_combination he

private lemma dnum (m : ℕ) : derivative ℚ (m : PS) = 0 := Derivation.map_natCast _ _
private lemma dword (m : ℕ) [m.AtLeastTwo] : derivative ℚ (OfNat.ofNat m : PS) = 0 := by
  rw [← Nat.cast_ofNat]; exact dnum m

set_option maxHeartbeats 1500000 in
private lemma differentiated (j : ℕ) (k : Fin 26) :
    X * (60480 * phi (j+1) k - X * act a1 (j+1) k) =
      144 * act a0 j k - 60480 * (j : PS) * phi j k +
      (2*(j : PS)+1) * X * act a1 j k + (j : PS)^2 * act a1 (j-1) k := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero, zero_add, one_mul, sq, add_zero]
    exact order_zero k
  | succ j ih =>
    have h := congrArg (derivative ℚ) ih
    have e : (j : PS)^2 * act a1 (j-1+1) k = (j : PS)^2 * act a1 j k := by
      cases j <;> simp
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_sub, derivative_X,
      derivative_one, dnum, dword 60480, dword 144, dword 2,
      phi_der, der_act, mul_zero, mul_one, add_zero, Derivation.leibniz_pow, smul_zero, e] at h
    rw [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    linear_combination h

private noncomputable def pair (u : Vect) (j : ℕ) : PS :=
  ∑ i : Fin 26, u i * phi j i
private noncomputable def push (u : Vect) (m : Table) (i : Fin 26) : PS :=
  ∑ k : Fin 26, u k * mat m k i

private lemma push_pair (u : Vect) (m : Table) (j : ℕ) :
    pair (push u m) j = ∑ k : Fin 26, u k * act m j k := by
  simp only [pair, push, act, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

set_option maxHeartbeats 1000000 in
private lemma contract (u : Vect) (j : ℕ) :
    X * (60480 * pair u (j+1) - X * pair (push u a1) (j+1)) =
      144 * pair (push u a0) j - 60480 * (j : PS) * pair u j +
      (2*(j : PS)+1) * X * pair (push u a1) j + (j : PS)^2 * pair (push u a1) (j-1) := by
  simp only [push_pair]
  simp only [pair, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by linear_combination u k * differentiated j k


open PowerSeries OMA.S_oeis_a271672
private noncomputable def psT (u : Tile) : PS := (u.pl : PS)
private noncomputable def sv (u : ℕ → Tile) (i : Fin 26) : PS := psT (u i)
private lemma ps_lit (z : ℤ) : psT (lit z) = C (z : ℚ) := Polynomial.coe_C _
private lemma ps_X : psT argT = X := Polynomial.coe_X
private lemma ps_add (u v : Tile) : psT (u+v) = psT u + psT v := Polynomial.coe_add _ _
private lemma ps_sub (u v : Tile) : psT (u-v) = psT u - psT v := Polynomial.coe_sub _ _
private lemma ps_mul (u v : Tile) : psT (u*v) = psT u * psT v := Polynomial.coe_mul _ _
private lemma ps_pow (u : Tile) (n : ℕ) : psT (u^n) = psT u ^ n := by
  rw [psT, pl_pow, Polynomial.coe_pow, psT]
private lemma ps_prod (u : ℕ → Tile) (m : Table) (i : Fin 26) :
    psT (prodT u m i) = push (sv u) m i := by
  rw [psT, pl_prod, pl_total, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, push]
  exact Finset.sum_congr rfl fun k _ => by
    rw [Polynomial.coeToPowerSeries.ringHom_apply, pl_mul, pl_lit, Polynomial.coe_mul,
      Polynomial.coe_C]; rfl

private lemma ps_ok {u v : Tile} (h : matchesT u v = true) : psT u = psT v :=
  congrArg (fun p : Polynomial ℚ => (p : PS)) (checked h)

private noncomputable abbrev rrS := sv rrT
private noncomputable abbrev yyS := sv yyT
private noncomputable def vS (i : Fin 26) : PS := C (uv1.getD i 0 : ℚ)
private noncomputable def fac : PS := 36 + 5*X

private lemma inv_left (i : Fin 26) :
    60480 * yyS i - X * push yyS a1 i = 60480 * fac * rrS i := by
  have h := allN_ok OI_ok i i.isLt
  rw [odeInv, Bool.and_eq_true] at h
  have e := ps_ok h.1
  rw [ps_sub, ps_mul, ps_mul, ps_X, ps_prod _ _ i, ps_mul, ps_mul] at e
  simp only [facT, ps_add, ps_mul, ps_lit, ps_X, Int.cast_ofNat, map_ofNat] at e
  exact e

private lemma inv_right (i : Fin 26) :
    144 * push yyS a0 i + X * push yyS a1 i + 60480 * fac * X * vS i +
      60480 * 252 * rrS i = 0 := by
  have h := allN_ok OI_ok i i.isLt
  rw [odeInv, Bool.and_eq_true] at h
  have e := ps_ok h.2
  simp only [facT, ps_add, ps_mul, ps_lit, ps_X, ps_prod _ _ i,
    Int.cast_ofNat, Int.cast_zero, map_zero, map_ofNat] at e
  exact e

private lemma der_inv :
    derivative ℚ (pair rrS 0) = pair rrS 1 + pair vS 0 := by
  have e (i : Fin 26) : derivative ℚ (rrS i) = vS i := by
    simp only [rrS, sv, rrT, ps_add, ps_lit, ps_mul, ps_X, map_add,
      Derivation.leibniz, derivative_C, derivative_X, smul_eq_mul, mul_zero,
      mul_one, zero_add, vS]
  rw [pair, map_sum, pair, pair, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Derivation.leibniz, phi_der, e, smul_eq_mul, smul_eq_mul, mul_comm (phi 0 i)]

private lemma formal_zero (y : PS) (h : fac * X * derivative ℚ y + 252 * y = 0) :
    y = 0 := by
  have hd (n : ℕ) : coeff n (X * derivative ℚ y) = (n : ℚ) * coeff n y := by
    cases n with
    | zero => rw [coeff_zero_X_mul, Nat.cast_zero, zero_mul]
    | succ k => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]
  have h' : C (36:ℚ) * (X * derivative ℚ y) + C (5:ℚ) * (X * (X * derivative ℚ y)) +
      C (252:ℚ) * y = 0 := by
    rw [map_ofNat, map_ofNat, map_ofNat, ← h, fac]
    ring
  have all (n : ℕ) : coeff n y = 0 := by
    induction n with
    | zero =>
      have hz := congrArg (coeff 0) h'
      simp only [map_add, coeff_C_mul, coeff_zero_X_mul, map_zero] at hz
      linarith
    | succ n ih =>
      have hs := congrArg (coeff (n+1)) h'
      simp only [map_add, coeff_C_mul, hd, coeff_succ_X_mul, ih, map_zero] at hs
      have hm : 36 * ((n+1 : ℕ) : ℚ) + 252 ≠ 0 := by positivity
      apply mul_left_cancel₀ hm
      linear_combination hs
  ext n
  rw [all, map_zero]

private lemma scalar_ne : (60480:PS) ≠ 0 := by
  intro h
  have he := congrArg (constantCoeff (R := ℚ)) h
  rw [map_ofNat, map_zero] at he
  norm_num at he

set_option maxHeartbeats 1000000 in
private lemma ode_invariant : pair rrS 0 = 0 := by
  have hl : 60480 * pair yyS 1 - X * pair (push yyS a1) 1 = 60480 * fac * pair rrS 1 := by
    simp only [pair, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by linear_combination phi 1 i * inv_left i
  have hr : 144 * pair (push yyS a0) 0 + X * pair (push yyS a1) 0 +
      60480 * fac * X * pair vS 0 + 60480 * 252 * pair rrS 0 = 0 := by
    simp only [pair, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ => by linear_combination phi 0 i * inv_right i
  have h := contract yyS 0
  simp only [Nat.cast_zero, mul_zero, zero_mul, sq, sub_zero, add_zero, zero_add, one_mul, hl] at h
  apply formal_zero
  rw [der_inv]
  apply mul_left_cancel₀ scalar_ne
  linear_combination h + hr


/-! Each derivative-order row contributes one term of the scalar operator
and two terms into a boundary. The invariant kills the order-zero boundary. -/
open PowerSeries OMA.S_oeis_a271672
private noncomputable abbrev wS (j : ℕ) := sv (vv j)
private noncomputable def denS := psT odeD
private noncomputable def qS (j : ℕ) := psT (qc j)
private noncomputable def leadS (j : ℕ) : PS :=
  ∑ i : Fin 26, psT (odeL j i) * phi j i
private noncomputable def aaS (j : ℕ) : PS :=
  144 * pair (push (wS j) a0) j - 60480 * (j : PS) * pair (wS j) j +
  (2*(j : PS)+1) * X * pair (push (wS j) a1) j
private noncomputable def bbS (j : ℕ) : PS :=
  (j : PS)^2 * pair (push (wS j) a1) (j-1)

private lemma head_zero : leadS 0 = 0 := by
  have h : leadS 0 = 60480 * psT ff * pair rrS 0 := by
    rw [leadS, pair, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [odeL, ↓reduceIte, ps_mul, ps_lit, Int.cast_ofNat, map_ofNat, mul_assoc]
      rfl
  rw [h, ode_invariant, mul_zero]

private lemma head_succ (j : ℕ) :
    leadS (j+1) = 60480 * pair (wS j) (j+1) - X * pair (push (wS j) a1) (j+1) := by
  rw [leadS, pair, pair, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [odeL, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ps_sub, ps_mul,
      ps_prod _ _ i, ps_lit, ps_X, Int.cast_ofNat, map_ofNat, sub_mul, mul_assoc]
    rfl

private lemma head_shift (j : ℕ) : X * leadS (j+1) = aaS j + bbS j := by
  rw [head_succ]
  exact contract (wS j) j

set_option maxHeartbeats 1000000 in
private lemma ode_entry (j : ℕ) (hj : j < 19) (i : Fin 26) :
    psT (odeL j i) =
      (if i=0 then 60480 * denS * X^(18-j) * qS j else 0) +
      144 * push (wS j) a0 i - 60480 * (j : PS) * wS j i +
      (2*(j : PS)+1) * X * push (wS j) a1 i +
      ((j : PS)+1)^2 * X * push (wS (j+1)) a1 i := by
  have h := ps_ok (allN_ok (O_ok j hj) i i.isLt)
  have he :
      psT (if i.val = 0 then lit 60480 * odeD * argT^(18-j) * qc j else lit 0) =
      (if i = 0 then 60480 * denS * X^(18-j) * qS j else 0) := by
    by_cases e : i = 0 <;>
      simp only [Fin.val_eq_zero_iff, e, ↓reduceIte, ps_mul, ps_pow, ps_lit, ps_X,
        Int.cast_ofNat, Int.cast_zero, map_ofNat, map_zero, denS, qS]
  rw [h, odeR]
  simp only [ps_add, ps_sub, ps_mul, ps_prod _ _ i, he, ps_X, ps_lit, Int.cast_natCast,
    Int.cast_ofNat, Int.cast_one, Int.cast_pow, Int.cast_add, Int.cast_mul, map_ofNat, map_one,
    map_natCast, map_add, map_mul, map_pow]
  rfl

set_option maxHeartbeats 1000000 in
private lemma ode_row (j : ℕ) (hj : j < 19) :
    leadS j =
      60480 * denS * X^(18-j) * qS j * phi j 0 + aaS j + X * bbS (j+1) := by
  rw [leadS]
  simp_rw [ode_entry j hj]
  simp only [add_mul, sub_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, aaS, bbS, pair, Nat.add_sub_cancel,
    Nat.cast_add, Nat.cast_one, mul_assoc, ← Finset.mul_sum]
  ring

private noncomputable def boundO (j : ℕ) : PS :=
  X^j * (leadS j + bbS j)
private lemma ode_teles (j : ℕ) (hj : j < 19) :
    (60480 * denS * X^18) * (qS j * phi j 0) = boundO j - boundO (j+1) := by
  rw [boundO, boundO, pow_succ X j, mul_assoc (X^j) X, mul_add X, head_shift, ode_row j hj]
  have hx : (X:PS)^j * X^(18-j) = X^18 := by rw [← pow_add, show j+(18-j)=18 by omega]
  linear_combination -(60480 * denS * qS j * phi j 0) * hx

private lemma boundO_zero : boundO 0 = 0 := by
  simp only [boundO, head_zero, bbS, Nat.cast_zero, sq, zero_mul, add_zero, mul_zero]
private lemma boundO_end : boundO 19 = 0 := by
  rw [boundO, show leadS 19 = _ from head_succ 18, bbS]
  have h (j : ℕ) (hj : 18 ≤ j) (i : Fin 26) : wS j i = 0 := by
    simp only [wS, sv, vv, not_lt.mpr hj, ↓reduceIte, ps_lit, Int.cast_zero, map_zero]
  simp only [pair, push, h 18 le_rfl, h 19 (by decide), zero_mul,
    Finset.sum_const_zero, mul_zero, sub_zero, add_zero]

private lemma denS_ne : denS ≠ 0 := by
  intro h
  have hz := congrArg (constantCoeff (R := ℚ)) h
  simp only [denS, odeD, ps_mul, ps_pow, ps_lit, ps_add, ps_X, map_mul, map_add, map_pow,
    constantCoeff_X, constantCoeff_C, map_zero] at hz
  norm_num at hz

private theorem differential :
    ∑ i : Fin 19, ((qc i.val).pl : PS) * (derivative ℚ)^[i.val] P = 0 := by
  have h : (60480 * denS * X^18 : PS) ≠ 0 :=
    mul_ne_zero (mul_ne_zero scalar_ne denS_ne) (pow_ne_zero _ X_ne_zero)
  apply mul_left_cancel₀ h
  rw [mul_zero]
  simp_rw [← phi0]
  change 60480 * denS * X^18 * (∑ i : Fin 19, qS i.val * phi i.val 0) = 0
  rw [Fin.sum_univ_eq_sum_range (fun j => qS j * phi j 0), Finset.mul_sum,
    Finset.sum_congr rfl (fun j hj => ode_teles j (Finset.mem_range.mp hj)),
    Finset.sum_range_sub', boundO_zero, boundO_end, sub_zero]

private theorem full :
    (∃ p : Fin 23 → Polynomial ℚ, p 22 ≠ 0 ∧ (∀ i, (p i).natDegree ≤ 151) ∧
      ∀ n : ℕ, ∑ i : Fin 23, (p i).eval (n : ℚ) * (a (n + i) : ℚ) = 0) ∧
    (∃ q : Fin 19 → Polynomial ℚ, q 18 ≠ 0 ∧ (∀ i, (q i).natDegree ≤ 169) ∧
      ∑ i : Fin 19, (q i : PS) * (derivative ℚ)^[(i : ℕ)] P = 0) :=
  ⟨⟨fun i => (pc i.val).pl, nonzero R_lead, fun i => pack_degree 152 (packed i.val), recurrence⟩,
   ⟨fun i => (qc i.val).pl, nonzero O_lead, fun i => pack_degree 170 (qpack i.val), differential⟩⟩


end F9
theorem OMA.solution : type_of% @OMA.S_oeis_a271672.main := F9.full
