import OMAStatements.S_oeis_a271671

/-!
# Eight-dimensional face-centered cubic excursions (OEIS A271671)

The 21 Koutschan coefficient polynomials are certified by a polynomial
telescoper applied to the 21-state Birkhoff–Okubo system. We reconstruct
the low eight coefficients and all multipliers at a single integer by
triangular solves. No property of the reconstruction algorithm is assumed:
the checker verifies the exact telescoping identities and the coefficient
bounds needed to lift them from integers to polynomials. Two zero boundary
rows make the telescoping work also at n = 0.

Sources and credit:
* The dimension-independent moment construction below and the integral
  polynomial norm lemmas are from @shubhamphal's merged proof for A271670:
  https://github.com/lefttosolve2/open-math-agents/blob/4a69afa0e5d556d8de3bdac67426b2847429f541/proofs/oeis-a271670.lean#L949-L3645
  and lines 5481–5590, 5621–5692 of that same file.
* The coefficients are from C. Koutschan, http://www.koutschan.de/data/fcc1/fcc8_rec.txt
  (SHA-256 9ca4cf36969f393e510c638cff19e832c3e9d627c054306f43178b97dfb98a8a).
* The A271671 notes by @DoyeonKim3604 point out the applicability of the
  seven-dimensional proof's general recurrence and a backward row test.
  Here the certificate instead consists of polynomial multipliers.
-/

namespace Fcc8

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


/-! Coefficients in ascending powers from Koutschan's recurrence.
Only rows 8–20 are stored. At the radix, rows 0–7 are reconstructed below.
All computed witnesses, including the recovered coefficients, are checked. -/

private def coeff8 : List ℤ := [322171548139700241942968124640636239045191797803508711080980447762312155297385763234445337022902185086165717751309286422452190035205370369078882193453470081556912562926361563918969964674349829287490673095649914602473047411909849717392459628732743680000000,2753206492253763234811509078605382907837161817827647386713256090945220721209929664052040807079091378600920598431380840711192917468003373743798781493387982768597920079022002032399076505266031733150298703258112276948650723427060004236338773597483958272000000,11595099717896527620872720314862866425733596529524457472200687935744507782184215279121578696398043901340480456865006916827249937832815720161597094607121817632830283253202115015252640636543631625579376008817635358044756480545544270777004194094458182041600000,32058777107689375098773603083653057355463398769605948145901870736838165005996797068622990795170278039894363935898709811690187827438842702709086487462930178735458945121906393479628089593875506102916874347430242457202731884115195811317198472219780112711680000,65425609298713881350228233072043498063577949447366133733610009958262495881986044948449319381395392814812063687944715829025421679939650206255189693694388534567860164118784792911507432409047130336553094470409562275645057192158969536080538347515381257601024000,105079152053796586852474577124856674053857878371592296719282081195434114920379500097139218197521807226751650561686680998023304975760701133752987661658224248652050342926971034773677798872753068565603673151846700221959628987680574340217633228701889664437452800,138301252268315249922354919745429478329678430959257384489159453253618195573866745180421357403652647104712498457958604464518239895520185331141319497450352306256525556317816671153982656396512732111060053476273703396858365352673410653254320517380078915970662400,153376671440254384805229348359218468040819586377356983300218511058250716285910843402129924010212344280411783704928466361638973217520899376876091245435900340867368167092062476660870198651583492864022832080927475838097012707679040095582895857058616791091118080,146251664407295850996002504314152475446867770311825169716241237243787853179461017214700196814169607068336288132040816417026423106000768194388435469988312063179813912872849242326198258106826464564492228787084973265237514323862368737474809860078487817787801600,121753324052840560780794312765808763036292396243002777668170595331878108096803653298679675707115825532212751585266940910338001814854387895266158476101582487350384506986436459930333508318480397147835936075754837259266736457972172024530017984278091473365237760,89541643093527102652061836999972366874621804551425631128918505257345393209570953399890507446345897497168452896314052864941350995905946599776535486705187398582613909660317908542312325783811938654618036038230002418907405712885632007211621294204876720397352960,58714334309763778580307539925665982382105507164815034791191382154286006942943366517245913329940456958835728092231492422215031024147463953982262268683863434854777556281802097803797952470429398213187353789804730779615008991199642479858353130144215650894086144,34575651816813618046265248667517634829701490518576007781431818755966563116272340642326703032037498086478310218063834008418208697650110973369380834350101722028297852917140395621736677501249632731867271375453945860835593440792663159761582277396506915343695872,18386270938255416188928150683294777913751609831284409497991256415077011314411807943954805251131058192744297428172323946401204420662261920850068294204650913354575050125906021488702397815117143628741106656902127362878759190096551977050290897931639505354227712,8863758061574189821751058165049613030292651257191412411974012092643700557051090443420856308679727154404703847705916301376227251728252670328484890541965028106951452904888253279483079317141556794962390503558504083666349819911370397819195315844106845274767360,3882726723494334351920055522381910996869522804545559296499086089370352467760742542645829019981657658108409907463970431547011579143380959157587255536111619975758548666188346163649979868612559906125627960350835962142384207569679344666759198405077534699945984,1545968294955325920723733523158777950321103117483188379573974930630850642423250648864286600859216177238308319424826624640158400218024298228443882643165079742324887387767349234548509422182854693959914294285773246133153799153581000081123032800146754726002688,558203222208531619997292334992966491775338768910158863324310665909155923535643233445349056007125559097472040725127496401235847389320790603585520361889646508842793278878317639748045283664780910661573472417469219090084464145421787198246272970485094575767552,181553240041249534848105079018495541364055916473033441447014025758544618124217458290481070530002349025217709948085155232494411776370317851775538316971419444131698573006403466761008122292351404632000860517239318925883460338592764361365372739853737602842624,52396368773623091313953845102200978615234760183377191148393487263546825417262332669529459227384791390685706382475090827150499125999632138288147154612919810009985507851944869132605823913262051939822970309879323661232110031670910415278988896755241319399424,12960561324415761110381369445788370322023823441526578729959570651810146505368520757643366891148353217054769277167699706131210147828247508282492463053181953162612275509249495886908829460672799663224566646265940152801435724898527179777700249398631599177728,2491929739520096816792687670382488450568668973457044886734024733763081398388582133936256594987495691600087874346409016219961569421827099252963845193137158314604739247550891362851426285806076841223466390205672199607014268136184000628049178044631208689664,221284820322254113153964369501346742939732529113458258498180890541046883339479260820271694842536775052014002247342554847943834140780784295766580044938577015706866735798917277482630963930619219536748323007156664309366770031879219373476517882270220025856,-97328001652622246941079531404325163934888948503525264228821462634337652420494220788381188548601176328339399136133051531897478613718447815247205183051954863209232539615906827485253244704483634854555318242448831513009965918448690066335629053975947378688,-72092075390408924080772931624425756241799585179041696472744156625497208634572243347362085517032138960753600849048684232687007336292214875203041077171506000743241648044227384699503521547299198305284364359940509304972957783247148261665434869953940422656,-30839216604998499738205492858608250304983631906946783383574979706733658050643264997848743368666286865227646744627219299056914912678951002105613679458754997940227677478002362247557872489061736914170368928451270331122460974159952746994912762202551222272,-10670755011937292679912777041901124583924199293256419992147363613189219572635020958954795506683802224400228656032721467949539447046808234932454411716642441495812709003930750825031924525096621796143286927754148286234571426255562628503797152222264950784,-3239103683955755599834094702102590295859219967843300664529143940861918016744866615730518976476067920822289609085120177699273646607922043360044256923116567263827287884350702399530629686026377081908078040759636444635416049200852169060190080754203492352,-891655050310989030889856663965538864025787721833830492594920740954998990314718484599894755330325323607287257915375560363785364479965110893747998072913390240069455893555439343307578115140381029388999921049911300707494697106629840448021732354515009536,-226449481447184727832416636712303760813513514237438635806419100359894725679617902790261495569529073529685308045859242398865191146904711288577312402205436050251652882656021183303355635935907147265279795582456254698570826087379748692100095791824109568,-53604879229358342755520148888649030115327183881948505755818212376669971682629586708958092545743155039559323097779413229376636102169304076794775458642907390582992097731711975570247374438524717389304586699185447790347245474500447636383850260368195584,-11907710423347099814236161327227282347601445963225480885145561456912026413738422565898196083609461518876640753789515515653920516592854008270410181504824918513256497868021818160493054749290178508489828710222225226798520878248032782564927199724437504,-2494095987046642408423712870386034223194889532988731317618631314065372726496083828711565748145288553432543192747063716533926494206281813923654345651408549188777926456121524179373331922304539151746885637054037104926474078641781131091990468668424192,-494310108746450548390112238363268581656351670317605633802271812554341252287734452152915862668553321106627694458407496786591171401501336916787932624579115110698367343379995680057172986445527249032728267104147779911125488677856074148682256852451328,-92956818499284553609275077346758988504459679159703684336081122529982479617672655417721439546452372926300090479909793110001679746331471979439913262090961808596169210452984874569349170237316533599287516508366074444318487074658482340256853784526848,-16623167572062802783063929818771200169359928855467840482690091826172083396159430409536534545495961658403384531151639639449493637571415671422773618264932602864675672626888073223988931915548838392547941140894175737913820595399922478011967693914112,-2831919167296868684600138948667202516499561862928068865756485324284737780124205363034211724875475639625300582990736961940257615616788627770352739300718524340493157973236352776356755148828956544822799960108521739994785016164228807261510590529536,-460297195703977533975376976949516767765913873533356601542392587088707927342286776657852464370874820709197918085895128703719557927390602997930110170767596892712430137292398518284563510919132817419019703814792516606841710102641586830291100762112,-71473280375311218938685884324381587864202743172745663475234095172680227467076477884218553804845494431039453601493384726553141151373578266994564425388467433474712751340454532696342937634841547831939668850526866419367937173627082710092087820288,-10613943729779219589641895774722202149377750372352969992617272877665622858330515141539472719024365718523603332136948459161831138151928727061673714366196717600580608603700055965383960601363170544629744265757996482207853732860534538914427437056,-1508878865970235728771970433913110440348541154823503087659696181319326981447815806535966344066847600346675643079469270671723773163106025704338693812781851274447129859426499728132809853303361336929666611390553901076175902238625072257664499712,-205513960205335915153797362606029086636594795089073298798632610434467490259464264295718389602474963896103712370251850262753832665279400419979271887120426907478714211046424635816239583828472296659267561026363213738875014389495223619721355264,-26838524437132678296760307449707995870159799214819187931014105969711712604022501536476389159502117565051041396671484784194479318452038976258340142542698463375186116418597359037508514370365431895835506627064378448264137515595349339196649472,-3362712431025096853081856817165866370084882034273625892098350212153909397514208055591632604187050883491849060255446594692489786115520933290126390356237177492470463853950194745747237106827825986943953270976092385610859159856963848121962496,-404469107505147990473945519693168918323624177211619145345734380420554499152709645081758234907674615397691519764621798859437345619277026480290182612706434522980413945440693530246993287933216440132848779290539214019229561795692273589678080,-46726948742777056361157662199753614791206593276098115275403239183088892525148889346936517539091271155827899480046018330764382396248587952888170276585135320525421744122394842109025601210994547814226213134225743320025558810643422859808768,-5187188942383993767553435656485464362512710213960801831260488802646965164716713935523706712120794076884474733289028937499056958019160945926571701341388192657322165013634549129815960990188802680329203503513516962334663043639681641377792,-553544002177691446369403805557595595313019201399812984650160714858788849177723358174502829553666779962755923957573227831858260971543843545783129260413710259851999448104360795160624525175724490002353547442203794894679151954119872999424,-56804045974996662342919228554606851659019821641558936765683354929689869114611500322987911281445143162067466822412740109152451417012687962024494215888513596620583613946907014154284974447841695525130051758967039643987512253998461374464,-5607192139854291155579288125426583491101859140685516567315784875831970924008254559520373457044217354573677929154294536407946560529554897812203805624940735646938984850271606283165429800519759491270202656089395208393505591272416202752,-532554972058574647836514801106746158215243262834839553263824413625584453699372541285935211845081973735902408943332538671843637015084888143539158024903481827955816491283372423569949973107378625127945759436604743979666136728282959872,-48678030866967451380773606960284075063665182012247724178964186643109120450847338828449046680105470858453888427542869256873641817683166288576342963933717898366512810085335570804537756569570212386471015459979492712021648812319485952,-4282838541434650902758041818596410761383939434759971034320751593778707545777390897748563413141227684742429696961381845409038055287196536494900979241029769067792800318541060934395624158430407066390589990683577831145967552952086528,-362765352827628037095069355440685595532619968790078044581272217845995829710691234433402335777677933892056521619464460216830782978155175157438149041333245158215070264134809607699366416407790343730277277626834217624139950705446912,-29584612069331269245473558127025727734781862517944456182196750999307819024525362765346278822786950890988422058018595704604433985699933585007257677765845686142705617084333306581232000341680265366847988791288497278756948989939712,-2323209513637568431135440645923538262182238076619964601090630889598161357551024364080690337090747791566716492788994385281259375715621134651919343666586858093268199896852031332117619177420646910874593636317078017724187248529408,-175677460141014776821243060731846023330805775890379499190651969581718137731247149355788023145993192421260990793269555912365323792098074603639815466310806228719682452328848912886886322239060390447079449459198829274378840961024,-12792584046137466905862442547581362930093669165955830407918041336078400998115850550930119531423305493613098462507370998856767560008568920372939808890520166217487659997089869899416572484211169380133782182946563093530384945152,-897039164935899649918892416844203574181140741760031725884970343002799564355182420081773039983622365160380149676188307982919497560232241824740948497026810638581524481651084477701187059139627510303161163879200073878948438016,-60570179361410375072533260929997430383704290261220758424484648961576586882123447593935795363186739273413897799497972790488067593331121830078058876965576881562435551226122076131984551291474434316122750337788896298889437184,-3937960168342811234369160519782337122062223971364130587632972694489699273490473881838889564068674331159442820047298841430744116295818742147237976801841521264229096389190170312394359014110595258554180084449721296574988288,-246494225706383004888246100714003967969590560743930599655486418082195166026475921212662968697565483614546076673727365732804386532803667040865660440797168363294619112672670926038216716844542044498964484479264912592371712,-14852870665957325059792568203238995096854081008369090999932993907856448049086608699130974982572252401163910121639026456368325951118461562196932243624895488847310800081863366662720563215327942468766281206516415707930624,-861419529648649869033601808705855538006454674560516996328149902432131448604208239633086506884690556832218603021773779371389971106359409379738450879679284242580077271124610298684156236998928683727680090708671643000832,-48077203035508956937972777844024098720812458004155240888977210859285880722100016214469866310620287655828037948092368762109245748435212072900806374191609551731932632369832619735436081804595016170754461491463949459456,-2581607303842902885863912746896910238841060506731615654547178048169907464061154569171956470475620620364737578471330747923780923070041649685309533128884002014614062407720869007949326029040555827099116761035453898752,-133340036265473654822626698222707239676210935267467831217468828455882163122369081442328648542655231311286701342405377101630398624564307391485876491457110400613238817282339204583599183955157918461660452875506622464,-6622614004898185023894931593552114600051739035011691197076353788319060020322249543336516202803356209867075727264120004311077911529033695224268344459108238940818893914341516139049225987139926954477554230327664640,-316199835908583926360317244246802924953348912120763024811675011295661692071177093565423470441002323957359567921778365415651370179157844567213430944956310732028860151789210538162345898330835646884334254022418432,-14507989072811737689567059682528647365206786238981250246608278621083534047915764587965020976922196365786845404129972800816792853909199354736000984497351432203942391403376344753871700508397604875639709860175872,-639441539622050415099835897179783808894084676047207756633489868903225465584127393649894612907853669915980531069967265855527636522859052067319443304482480480764832912426255865092909390158195455075780508852224,-27062073211207665044588499499659339881642443935542823852882409142083471658641573204072730127659204434564196982653919295917210237774000495119372767400448839945356842081427124042040833786912619451058737127424,-1099232284242305371077223499721302401451272325175025498657516312578134023489149095275290174273047463940798452939272582569282895455170401546162635597078919948482656437337058530477979515283709711142212542464,-42832139883492433041689219219997104988992401037498167437691231562601177262744111855313600390894279656650719022123208153462920601872993673208941056718124565969197012776450206617729645161136943718668140544,-1600171962897193584028908513556615406678777675418578553931681215114493737620712131811657387276588442752789054394869996810840448150037742682825906041117619962653517571488686865047449576156751499931299840,-57282846406549040878237427899378801588113603335479399827268327848914378839924678242067507823286497237473115170016221443606679168299840503500425313397861368554423000213537853727046544676561573520936960,-1963660375199589952970418332558208040630307857085385074958307672684417955410147867349429256754706057784290225677904876893143120626639139279537498207205649650112709184588626327107534905738394748088320,-64415673082344193931539985287680585666834937373961455316762458153663436643724467274276028472669424893027262562738389267326685228314900479086434275616056849082031808583299958042318946825668066529280,-2020572933016249679848668105815674489602423163161621766906963462161906028530765729496323542788174165176398054660890043003545656646888981368702374829747593550118548350228063303760196998589906759680,-60556747310379499207018002690285601594541132696840206873196739740947284718180018495981168721821443928822821067396432764268261022126358741247725757824710654504971019690097568786147391849519001600,-1732499802603023627307071497810960570400803424166175464473862292561924983497619224676249584846844907761125650761532084306865052694412945931693313275814291256503606208401596161483137135906099200,-47270671564819350993457535404137953961738997875335632289508226715360396807371747182797337760567583402889198124905005700830084041201711690133455164612510163067940138454692426765754720632115200,-1228762846198712492411088408836527534072332003126562007145655425511955205271048745610642102387997737309400064416111121319188842217530696450664727104096295738016249424395189669185760301568000,-30395744290973583301587814547582717871488622120394469640971652889275834309981547626268710314026012284936382262659800528779541650637475546249524738623708780384785032257965449873284027904000,-714649850191335683056442549497061457484869674627082321314648986696930765089562968899262590006663884080694564579673423486730663276629710321202345503053426411666319469723996246880806400000,-15948832514134205672991137137592673688686091551581147983018382432696393538112636974554390005144737796993054717815860830318179514533748477951008028470339208487563146800958779249840640000,-337353318170420842726933362894573062055142870106301486013234212150824765753301625999991339875322845783985678980015626533431109587025921331115762139900303709938874424055227232064000000,-6752530230112172951323601510708660904769197231567836443118588382352041365345422251073539678579465187750986321968126179596998494373629332191270514411676913343594359659056375820800000,-127676273053014205355184837003967621288003143518341621905850198156577288474119225503178624044353196607798249296986330416740196033592676917631301968839430679132457240137977024000000,-2276014227788681933255349096394680018203845014525752531365478411879955309760943036051539458435875441185953399734456255328524271974285401651506933070734021693270562649459520000000,-38170783619567553339734014563970242787517121480887150197778635392183945183706826214589788325320697382035783828655434367587755318223799648959878048422293772046663871488000000000,-600822880492347714201149000889156942529719082234182923758135469233845488939287161970429598949659799760027605119040567449175160250114105626248147240285876808713078624000000000,-8852592053636893409270337905438742763413743898161223207443118635100837916766756896866766314110733431284861478885646291788009987920774856902048976667885335140556208000000000,-121734470995444643439156108822809133171222396113930004077858536232762757768184564374253841145293512569396204896219129202082767620185872724769082634955286974779440000000000,-1557121591113189371811723484232824917666651430727876592076210898534673349974293694966913804557790390113128475106702103292844156230348843610976643220581175598400000000000,-18456470305529781585531763754985832941339872554160060002569722277386213534730867917216602362465072412762957076196400219521674143166198690922564466314467148000000000000,-201840192893122140553052409388138049621234324474442455663238991497247598062496332572747964145002376404188264809632099045834400985681673270088717647371360000000000000,-2026410447006741230184110232355086381996865969592688124304879894125179854842129009236498721594773169214951570413756332388960151659129864337732201572800000000000000,-18568593049100739049362873754888877207703151641664724682209711516255628884575126620287879034713285194955938285901119851402278573071495413684516396000000000000000,-154235235035911721953559762250429612386030314561268930313701191195579163307083353911707491715084264097349900139039462126400031276297243398741000000000000000000,-1151818216636338660802487193349455909872758370511492411452338809323163819304751029351075577265028727678931488637298789342767837494892729699900000000000000000,-7657046500063488503301364411432547652226027655436976280611263154158961577658283876678214248093525273065625217698884225097954316197205530500000000000000000,-44757507089050631301331904719840143008385264935493360043527384616328898405181393100646384015028007329003545163910050842610494963410190000000000000000000,-226465933674714950211738135642549448296811058478698030318676401846006434403994029429707179186441748646039064669810935329836594053475000000000000000000,-971764976323322596540074468722216126634685628073741741105790213682420723174943911042717636347417397572916823556194877274212140000000000000000000000,-3438346366954296834405375240059442868611868098434653458519634245025398383480392502548433091361944025547048769505085242132440000000000000000000000,-9631228233504593984025451111046043900593908030990838579489094247690406705515422159680971378708703857110173777183509860000000000000000000000000,-20024902340047235095492051427855220249105051513718926930507641154438383129249247992441594028180049345267687823863254000000000000000000000000,-27472891382848783269845510007550175637205851670049574935699212815376381775247812586239072899631496321651035235360000000000000000000000000,-18654570137602960781279589124476542996205630605583845010848789114494242710226316661538996567651517322951524800000000000000000000000000]
private def coeff9 : List ℤ := [16383631579802302518734353297784433825145495017403367589239095946454898798508583932562797148825158750257312374317873030327767729764226086863830326319200138860598272140731883284857485430783963227509219875872104596847890201319901720802262689607843840000000,140934255697665190254319889301813307085044911067139667267408943814391738515200828309716633679473280816036694387991241506035693585109136563433560465087306145877674369923129467726071176253428074066401803958895953784183621722160394296623845922314387456000000,597372155399243610867252447764356975888642167879269518056650995677190490931924790967692647669759574548812374500836816353943771176543656705801533244075027795031150658237928291100855928936378440286318821225068509263520290334623374430516676121797748326400000,1661448778561337501020367360369021642619222007128586854016491725391521339362659446496556896420860042239499193356729683591646269228305777774778661446199865847100584626118479603635155424118023801384171178820605102561916838362052430742317765815107521085440000,3408581611743739939099141302272093730636461455303297298193420861923972003130446119804056029930226706701054076770799092692089631995575080781544742357187627865387580378471471724207144559306655025176043727081109657666747673992303318017618840026005467299840000,5499781476732753540851775076715503182906261238576576180332633524479846242935228781391943562642555523873556336062030350556531638517581577762985409613890645998469163391678586398363818482177284070250758780802361598772718774958356956570780733760226114456780800,7267954716495308981849649225509399428570099280436417162863563008940905714970993615701015208865473629883692668799194092746946273783416254481582226001379189924496455812894482202892854731398942451653513934195177562689862193628626673615606910487961721949388800,8089407598890665549874100458149777053474689551763961389530394716599214891584876490660237502785422063473253338892057943603545319087450338047474901879596363436889237883654995989916957604058541831246419495553327667549988419178712273864050159021446166594191360,7739608080941983960980731738208978410463994179804130411062909147806378574395406628719605965048438199595895249260286231615401261480351965052301159247279667386070251811122703605555266090721406343736080240663082560231733585283599741124559448782262849167687680,6464542980100514135425020715949279844271855483362073720938594825257671143865031363419872101592373460177182282085385616519703028943508328309650701081265791609032701701188482786344606266798425796870331383267167404319387691170980314019421130328200876707020800,4770924703092349382332940683192582788954210115994612608767617559261537134300621525773114527452560463849186431765472627030249973812995679843100751677400002084528685108506354538572837185239343811943185472023414745495274392876851307126626919288375294770020352,3140851391016956116403256813738889309658492050391628208867365565526550170414445497113716494258561791623255657621127327807700789242841079580131450069733848577260102338057216232799920538510745567571403641101330061512252176381027947997496892043493709698826240,1858479839946422528213050952028799970150244242781727558707867601703620438034359790095845090001345318265639685979664794471214217478332572464502629880654560667398825812672594653836120022459195917496693720360757627978996430311343443490393487707635085454868480,994312879052174880078208729700366521894245586431706762975238324397665290622778543338794428073699266110090826275900730581231060193556232300987815004596017730331849850454908003002989461494480875044862734822829791566123876047186131590580170945597910691086336,483192081157876070176694472451474385635854236463518059187208250014435499936305879565969733959349436405579105579417312812272805698707813914579747426264812263442723683731821814546904412498605167495759593556881258993234148602116301188941173151541549644906496,213962281061624458161419534452399286481724589819249507827256449109928343644964834229224509784799698130118292185437718864983088259645600140378630868439899198642897562804504521716134683189641585940904305568371928732209798615139970406219283059398802239651840,86483797524500673213652184497100431976113923110181426142113841472794764415164429905230594791280410778786007128073553686875068302502053538510655937484866364581314907097816486015731501741940289463361127784862477405523526724945944126056571557240833564475392,31908284497071648675525246736602445969201754001309950698654259431224504686710822907838653252238073148958853311389708957637883101067775821837624631066903606019572747096361516467285325780907419828152378365268055564910750222915390256110592428543513416695808,10718997596713109205766158420387745472400812337340927872857979241210985857655422081237726061207385976576716984721163319357460949816228262591365388029810328879019314001396747240304222785468504472974437819660588981172691628450658227461276795332590902968320,3257160651790355869863004303117200474824835574953857749719278973777755613979896330984263148602528838056099665716450834061107435300889652355023041720696073679726913277260539899194537734246093118103145903755532463019536300395892688332704264078061983498240,882591738660022178102764197536789532277454163952813033254946653885614427401150557048924494017815227265983968696049714301901097840160756337700325589851894488557847042716661962145692946678893505765590669640474825798801208597673682064022800954096770613248,206526922604132933913733025290990646122313834712849850174263966674917543090722677021961245875886258147457398838606018618757142432769602233091392967080890301482166081315529919226442619470450091824029034799897843150077405836217887132874391502803498434560,38247307327390482743873521131489679762509134191646971095825688179338865125149021677831941569982340280958417062467147923392165558179283604140101351611592248221498587255414058791944347223396130011084078208331540556795983623943017534527155226005376860160,3705135448972780192193246817440293790594046982954994290937405599172036538273378398658964844186373106118093437172897059753633645958268358845339726526522166967546445963381636036122474119593131185867557053978264082211559425669048513704504083801515753472,-1034836516684781256394839387801010595728233398897142771113335011631732227681274257039380730952157540422282607545742984840448494914714377398291869833489860345855715435289998884430430202042546906789973742303905585810599752550228762800717599022231060480,-809224575756440161563812981942309127709872593393405175081108131042265686938740985074475995119938281818229681919027319936160275200171740327843044032630180820559289857551132386655886498276860487146159732011692623203806065974831529644180863898534019072,-334759326094128074722875115357370084032111517065691551591440751928216731505264599004507115542129446836599107183656935275712233747926195572268162756211756126088572962890643371243003859964849084293725450950063150058271518126511009711455234588191752192,-110630261290701552721491357724284446122351707963685096172851792561716931382635406334730003383890076615409086693751807585401637056831762387152094991304931901037595392876054913442071026284414391204636366971064462872753451246193935362111516416384434176,-31963856858595098704374999654274913329232993147647203519646623781062894381450050454401296723517491912020691755296926416142828354234052932748305228272146755187273933715094404983899228567561676004028831829485715353344361310277203114267408706144567296,-8366701830174215637619088815708382828239242592483907983148109123096928748512536754665922178456332314230726974465909946283537053680473900423094521341959982470721736455354428474845232306030778510201925983050324004134015849537741373599345425491427328,-2020277619592690734522903064068128153338166587448655055711283114092254722604106737659065266160809370942981795528779432132166921777311264841952816795320358240325729266441917382906346725087045076922945166903895303193970666733268874045931121222352896,-454834218260411817976353519463438938397223963336447157723233312092735200229259251633422620857669472628309995463884413168103169335879906543182063862261223683536243812095032994089079618159073192292611613965789626098992033225681075184764086420242432,-96136667843403100777227201806491373769942446679615985090319774255148171812601388581611986787922274920453611303727090656589505364238177056447756899683571942657880200498722914718114011232859462960700338056289573934563016283053755821236471898046464,-19170023036186224612879435538800623928807557977706808382535936978529007815328038574615017186821547821394735215050989948154326734042042525053032772662300348380408348881382984841843397870076427440417449851199227424886452960461766708792972108890112,-3619151338727474234734295206882966148595039630162201180718211343868975666389952071675349414091210138661769771232194324138143936022671695312026246166570329039166397722147791182416753229853240073885296290498328745067650547123621452823049963831296,-648688878854099486956206088262912994598379959615434134919967293687272413227764721598245151489726413729521167779227739485516504073078292243777552733778383035036349519512624818297557500099845458008913468062608234137583587827573358838232740265984,-110627191941105209193241211684154554746334467964713572378404155916577386583390561694164161699355602233204478819622813977911247054152715128100057997069084164036871802065133481892434410160261021117673268026455833772799802156403437186742785540096,-17982832515807943850608139305099252368272337777048483843422307005786229945328384968358175366628245959930020849811403805444769728708427140936782413681757927556705976821490726389692964037424104106102682243260959598191772127813180238977530822656,-2790424549487059084276043565297081187845510819563587227393984827475641414999965213512732440414962851985490185356994630628244908549829424524399563577930565974297242190033607837495577004700329131223765084229671443619260285619985179443992215552,-413851216911230706483039734998426668718307944402366720185296939437170384895654008289947379222231118859334099401629920285721339519250579021243639446430849255455985511208073612478155186108062305335846799076452281390080268651099184991960227840,-58728310688360819127293182099008476155345059239468087561564275483182740823350068107314997934943889033047544810654511302790540798565826760990601584313279688996661215280675042690712962753265012560821149162935448887819577913330250582935212032,-7981500424335010340438649784831001144044099457690013748040736569165397399002879817089514658077111823904320991165885829923632132371803965759351348886518645136217587363623343439381687057665436198367413501505752182851786697079087648964409344,-1039699292291582991908595890372945008603280109872454491521339417214213688824490711065063478046899058393283249710174217298705474180119499447216549404852936773428815882922764449066670238827246526182037106330873345178691565555101291042965504,-129904983529549853878447672776349517017437862138714305184859028431874488146367415173526850466048941901874069830517705437456179360206317704905929030218687602188846987724172729615051370387416680575700656307906961925776763019250578584113152,-15577939176710147751558282500817546573552881788442221257811614777842701264916505110672667044689149005566909123729284566750448706139177755857305188539514835142149413636835594020861273341934671448433013630236563839989942516777082572126208,-1793903523529844477571363029910998512060056866375348203855072607998221099975614800124890468014906102442346637509979524159731559287822122491906117811395306293607341512922383749622123297106888431886269481437901508979953390779429382148096,-198473783241099142229234087297982786776525787212309938065513608968407242666775012475410131266315101882765564162013489017456698736460404334869096461897702509240284571997819774551233470051081444312920935165566280384195232924971412238336,-21106037378663995465301552720995841359007026290878032883358179990909425206529739951667988775413457034245704172468551246202961568308793168431483468405752959196935581019289794418057518021609268741080626779629235645262344634236299814912,-2158097801923346138654693436516632199692236973182076186099395268254969850560810270086854913211682636149581649583327234817591718940723356326693197856333209031988427126697630556790703459618299834918970817274064760006088034187474546688,-212244604038000489666377063544823646784916485269944256660360547419206342774894388521994897335521462546213658194556333449012131445716575978973009740833234716366419415712834951961109928805337138228721637368017927754220281525503842304,-20082791428794255042332085925488992065913514122763540865384882404313788484606983273398889149311537114380494808410728581969447247490230098379855381483249874873502926767239410766376609385019006842273621404526286517330293705836931072,-1828672863793391954142130154188769371215619629260873838833906098610091550076208340518297973067943128987646404499166611163447987468034941536575371228011786527191007730831191918286079719196575051933706616216262557662437427812229120,-160272167543805013448246795139441761915690177308594423029134319179439604282756153411868693686899012903951879576799744200905448126426258922952847978701217437648391262143890244630517610912374298415969009320227820346515599595280384,-13522590226918762000018312470655447201705814174735474656715759508584467075491831866440802793971663413409213771791841174117538282867384930767419107113024000201588437557783947775890376143560768948644973551477543078526251821772800,-1098488650511876499559042228266255879248380213704361760549166733605171527371282816785393338781177154787206969800381761248996711401667430378581522252150907435995465498197118580301858577294531808906684612822537654703412883898368,-85922064910042730023734115075634432674874319528930887796227669193359205288090177790462194026640254894902815617606110376729877670993516035896257758287877231036987688355954119661689307481249779813911930584056882743563173869568,-6471614655527203179503157547733275605530871118064346484994245135758382884259766113520125072825218459761617747602342623836446466123570898916564665633928237730589856560029673157806640604014044300841465259911444312099382185984,-469386960956860636000575659964753988577078492205015942955959711203018460022839604400046252542593770142972126288241239229495546271787626964052060973966994014641091525181279086969898975906592625937954294588589385030811705344,-32783702870544637988658703353530838969973335594501162892761995636497420849790220665311721520061874572549902312331348182249685955725226590442891219475601048058494874595051751298679670791606450739040139086757006611344347136,-2204847711803299023940105689987773386598040011315727166943374867855094919685294524110116504569038676447874825818123978622820491672386002368888848452287002340101552304502415308933158017061851698133928323839038607484096512,-142779144250382700685530513757614643183118398910769545698128122048456182400249417804756970200791674887095967116211961338437129684905822125136183869874518287961283599979633251075431246997490110658131449212122085897375744,-8901753717687078728994206103945123557741381669851017894369778398571192810144546248504942476519567269647230488351594084802012463354705120292563086120572732246661726235123322896445307073224621396424276082047164577415168,-534265492955057680743429438335129477653213933625368041987998998831915769466176249402423536500684152265708185834568791458413061448753771136152179881254468385001135459578467547643933007851796044708589976059362888065024,-30863316225476576250517211060251321532848947198874710575568688386427813198974757795960202467493408436121209248316666382885458384584302539158579084359318273198694640908023279457634994188571126114308833249413038067712,-1715742241680820573522941282500261503612573370313350896632674484851120384904045623510080280961021541861515767414854845647746184863451885995162261298657125748863780624163490883110028484458409693020756107521428889600,-91768216409352086568629712025038979825906532815340291277220378793874826056519568849908035919673024150491292233647696185348155368363869449582454602503347210427138518500866237806282501238311322621462013407061848064,-4721245529805907978595136979527285133144027757022153880953874572719366986830462230143384058264875373860911736366414475835521760335322053171912557647857170509444613543992684411379042300840882873786786978310000640,-233573892945198327621529476925545578414273185388525243960043526753658062665850114839078896169960942112987445856464879601460505226515632258294310323345085790409178468290052722304417970125330935503661820838887424,-11108629499133771556551427600208669058054472133042778273325087853861022005081131552026780532509355171928059632546308451520126686053585908868764367324332594272277721335681582317675327850657795522833504039727104,-507709583865310653053436372099789559675179504094558927070295784702779752947211253255381075002608675111100979381951480571108229002587272734371219151141473777703016104421520000780070400593292201383440787169280,-22290701007753770650228619967693110422619556502921220484639789124154524545295377865613243807117655043577106150213823243286332305325093946035619177443697883534001984126365688222161915667761251265962110451712,-939732441681367389090564894634692053039869820456681526326758087852767021578693754439941702883587315883973680182251157301275255229796672051934335178650329806668382176677105756023088256536105736206611763200,-38024062403441412942674473960866306054324114518751655015945057200864779747480016860934698821855233119962489484532377019249041706293080094500206347114988597574353054975434667821501620488015051635373404160,-1475945644789877328232309023328765967290675095915604600601137740548876592885893450749354265289428856474770296923268797381631048075627873688409582801168197087967494740659437064594483288662894274757441536,-54929357808518012488271147568487842285482076170045388514661917627155621771398363391410537327681447047757591619698231908474097735484523370585969095291835762201800558623958864840664291713015474953185280,-1958869467288020327579585189702742566251493617012115084663636604287129446418355062884610257641635822655690006574620526485293299090786752116831886733000058006162344856825685475720764169175487401963520,-66895382806671185890218302431514923404357009159965681188780329851984369104808574543948307271825551816165824072300118438548260354108084998194146260984910996276324758950102893098585466388024835676160,-2186130315478766661303371621558660344081950844868355561782352315970688166607672822896258067716622981320137467047621131801355454434379221643360579666576803172522846219258467854484756845408319590400,-68315569036094645509436563292671482500739087591367697881809526126163225311394509128544734137999481540199076098940877836529142274190093893283272182590013380229054381817941907777550504981367173120,-2039737870392815140605790653145531610886640275768101627350079427669718009939773441311645462917453566366682677861290127540486376642024570222229151995510433284890496390983719471392838858610329600,-58137687064386625600787851055885444943412596103833004297158183184403760660764540047312397643339324320634705806292287612851066299801537087994119318880731530870002524361469922421805976740966400,-1580357092312639703404231318049033832057446791948614094576303023117931382380035261676852877192108667075482989582863809741426106006678124491035329616380500631966180940810956009087607748556800,-40927639169447553205493851107853449815529591569531391859452661981305847513258436321224994524068716157799761251090558341105608041918105074218873713341418198890258667849217257247669325056000,-1008678918166799336879718957485524116407947219597321159973718567368439809945627747465424357225652322306696007235681241125220475095241197005105909357839473966742335080230688298806250496000,-23628247001300808206183413421749606447443079047365276318382313223855169341954114217617166869264853861680074505582299640787036874958859023012342074179543819310693205961889727257086720000,-525377840861746855410099392836912228877979099953748975786268946960328934096217255750355557309324756982245419820538188375487243470667581685075609448770976583452851623626547304629760000,-11072336218164595048973085091669124525714684811463952754015606986011569949938463098951188681640457157524746733533352574953681472681594290533169724470015620180082775532045698764800000,-220820381418513552960481938747797089890873418387227271257329915538753215614913227287465453430129984438169188424726145789555545275421143848943017510406367482861694967972253843200000,-4160142695252695071024797427166497272092769278201667373915083685339569602622829823458346253638334973681900141897112287160378659625584579126738012817445433978892280002581696000000,-73893400242619158741305385906507843018839849780642210537412374512636237218023345902578918270652146160699333499287553014976433751773488275374467965775296711130708277497280000000,-1234814750370020864501919575959566270492739977439726455511470401851982733694609898100569546225417214927796592604045087704988439598710852223700049882178911533989174880000000000,-19367110511732952183757553526831188922169399882270426473520039456216873745831930972980977947770349650854392234099170479026140144330519930349948978389956255829894584000000000,-284344094478084338528489429295113988227911818990341554942182425323592146863540705398393829162903842590138402246472422912623428313016980127122180591527536018706832000000000,-3896284564845879579873496669991479424177632502155291480458161137468206865165260265001951048830122486013806227199658604014943439043090757718678182167846027854960000000000,-49662785927223888317674699837394956548251498613823909511250435035391000345125537082751701527939868688165723634453708831537114967886012354263078092327249769600000000000,-586593117128368348986059815002328952474207588515947960813162172788558488243039762835516687389232109035057781027608033674176133700265897820481941204620812000000000000,-6392698454406325345549107754751715400648018163021632511695057794412680780239281377309929528601071999962747473352368093074883740453775394108373774320440000000000000,-63958888165887266054594327409695620248647096766660483803967317537010125583278326015413778886492295598610302259854388853365660430399079842760559923200000000000000,-584061073561895057826488872499229397116968224737580169189544744496790357235764057921699076481402737176722395890159167415913879348852388005825204000000000000000,-4834790567561120522315594628492111523805897565560390160097094137470551624962793269938941323220576523060010345576861947674336688166804443312150000000000000000,-35983384823984922236699641648184264775563148625100017326519597220487106409391914096448420291979128542708536327601538683488634628043612675600000000000000000,-238403556472363186174567286378716165195441354644102112616084171635209192254476271871900567288932830326421370326313058835100437366937547000000000000000000,-1388865673987506703195367485016037438985402808795082576143058913201737549542866481300940642757768507514947716220397619333116500448535000000000000000000,-7004059734277576519877884738586382311612450584339603510495326399515602838499487637513398848857157374400501168277257985466416530900000000000000000000,-29955091632510016608068834980162554928941350386024946234471904003986132603632990160344577705399306398826800566747238215724950000000000000000000000,-105640750541645883404726972373715040842025590662899489842962732006986253979333015620194449930128797048231889634003007755560000000000000000000000,-294948441816480060113649847251296022206031475522076444457668381441398375083495915405451978620345385823708973039665244000000000000000000000000,-611262398975421561963572252668653537492922424247236353753167308024513747746487589549169454907846838740699558153456000000000000000000000000,-835920311621466476059247883640640346840969234584687947709429420212897427737154843733756762604077025452064453440000000000000000000000000,-565795511041746774081405337879015120387456154643687848873899206889010150375710340285190630811220420481715200000000000000000000000000]
private def coeff10 : List ℤ := [-910975632856542421222290209170042228785979161616771975469032643837430050667503486041160894035017134830884691684256272097910008151152683229575223870460171103233955420331159781243670466799073646924664489467020816214300036377294432403937714807767040000000,-7528562480009355678281985237878092410453616476209627321620615095938939129665623220291093359844000891209633404448411768117068464925922306985277679192537149648748619753511599529045254141514829329110401358568802023869012608765416552277148360595472384000000,-30642508352116627704152689822200726931272392094794943381925356942362528206271449620878273780876710290125203987871891534854069029149118353295560999650292122788086978561149455758279626761349472942842303824172645315650423316914135552917478951938634547200000,-81897675222408260443386235648959035680292251864554468307130178048861573352940470684696950259401302467499789996520270505780715295984429764045660340103047557193974980076793867317256384079584189112514532877855858297827708688896445937995585155551503319040000,-161668736552676223067869044035593892822520055894711461853188397303017457980248437896551235155269324632846083849924967978010733598712959095129228660435900897126361674926413872852706357209379649715954864682530660178300399555302770377443152270204789063680000,-251346189582155935910986392031181417169179241500721480678181033305072838867353878567010976842135751010608388545008992045202749698208960645602809737127900064449973326663050363360511607819633760034280748084722323468495047313534445136726840994785297380147200,-320428066583634290481604797485756071588248520814805859788364836766802565694412061468030531102518827788556888430388918037755460275107262362694556306277775304698836345367410885171539163852457985314556782086404465947341119707307930953251361471835966443356160,-344314537136352979103616555455088763764258991009237542100257588309316246109524675180455364370725310380626026853802542619066801823807973182825148273267088725170069249927714933696550132647442519903353306746287897792561243621847266772164386451321471306301440,-318080029996636665997303884011387265130410508857977166805731755332188407351239541862139463507225123105940790405995495543724543103296911631291887806699408030153121662014113924379682602812833268436553604602892181560730235806751736360354933509709392510976000,-256353491849619872813427004958469429794073011641200917442439565021768218530759723645931169825834847372587440283559433704226615513887273610342299977087018089319533258028598519244525305161994130229591837326300011703582838978220725853177226880168325770379264,-182238103523199051104988117814610824736018698282785123118734034517088279081922454090521582785650173211952884691482531893495716604173541645553020067721340964962732463297592593243879244777536923926193267125655840269008338155585211446097134759058096017899520,-115206382353137243169157159671300567877032764788676058598121304358131997850547030321973215230581527326363734916929837785782279318641729098515228565606692498603529650346916827134560930730494371350020076410412556339204614227744429686746563114191351705501696,-65137330990392000290094505638290348166620249910489823485885365493026966642172201287166382770128739606778354720992584867387666267564766704562231807795729975219998279970005157885551811050813922386898124948095203348214098426440606823375361187202094109556736,-33047286056198779539156156730173551479680989094170097902014934924624341480062081289451856217490740058253096164614184172329097103613211038378087628524833864807899762055388578049008382803664410643211112897801401469662104032405256228755061697854253003964416,-15052909516514231016269944774174234088952623974753561252939381486714267259851247764655755709200102197513161581486388782081698489224293043434101714556108745281419280612477668175130685879971092361234801061109434704790993651193397039028308721070405790466048,-6134958573348104900103866789221163282324447376406888276762033838407771829665614719929000692345649302341906997096009418776363548189097707629961030682521989346596180543009481419213748224224120122020317235551291768899921676082970300320895826908280841568256,-2214780252808360231149183028109297355547308899552867433344269802971213246608162578645534445943195715989598929411668618719611193112969184199847535425421163373087047062214011999969474162786737776969385440744178736485086143366860352456621977890936403787776,-691281663460082370195563340032668208752192523359170897255330025885260355349170913588531845083777051411466635191114807561337361169872398562840432347016107832555579385777646820355917711768387271951308440556599318667693662382560796986329834287891683999744,-175067912370592656236033523002428863182825582387816801594647719392386670792005571357418176902132739159585768932013070161712216724349255728738445816091211264206451242397729559379043108662023299785444574733995885536111485401849462060647502830816083312640,-28209360158064976681012697226334931848348602228483189065092562483287699371727917251293120340776187837613002650096503306012710186101273980434341612851206917619784501201251088539020675639742288004678676505847275906544894600914667289888207644782015545344,2987791061263222760884392784520243801423342621850359037963532054691832070359485402581132967240604118080647800715086173776029657404529880542804010815002301247768887806867573169081953717864034748841869393873203314428480636153845162426679521930110828544,5182117088665320361033080986276747478433041708178889934422109320410383141059761045428308909770781907755749340001220784056349316306066328846343992553074896826419616094163874591779008843577274714171178338047626602868769989571149196865951071628414681088,2901399361145248801506284332494188499040587097181758979446315471254159596353057444767250830724292077761665649687750951435728257079808057335958368130531485809387212186543621012604084620938332639266043522619637962515065171569176170265928201942847193088,1227030381913115253170496267693177638266263812732177319098230286057052742883073185542935670527548509412599827050385435507978777470795567065566692728995706664178234907276942633743733381542271902394597138598221122467295152522244035055024864718332362752,444176484372178594808157343033892095728339489214199575208593578755961205326262556689260756678330889939575511816455083997812952967376821754898553906195449926786535600094188125261519607919189707141787665579617283729149371687170312080713796205397671936,143929349923176354482750278180459120332469586015484338280022666757669078271473409243919331066023497376241167227262353477466109441998590866525254729921585711575676455893617753653764780966098485312816555342781692094764569965223328905949663677986635776,42664568146821122495710556625388427001640346784710552476525124861056558658150631419100475278933295325910393002775181990949970015790169809251364740953872206969399285812772801094997692022923820509790647454197785126025866559418419799864850121702244352,11714748475009568214741879869377315679680458258064810918757398561494947783743975068065591284368532756411443533374877481716452908156563045824611734315393345365903798738938031922413809345968584940232683368369398877318486768005522533789455230173184000,3003539318600176028640728565336946814071038847304878124750605784429752553020812260303951160483871152523095201343959933404950497309769032162262872983631080289414551965937805740335521768412310658918897442532029717074140758410998245145366346262904832,723094559533415741182219313970065521779795054886790940348993496461906313177001754172371745637076066244922117208355924440907585522431363655931145378247894764167288284210407719136380659559498421398783516219280150364507008547215977456902921093382144,164137923153727319438953935010328116005388438666488628345287994157578691594384195258801767802895014770689945342569514819142882075783120549632854965038780336377624159442843035565397939837916190288949035542327112892360733096615617541621947674132480,35241663174698290158049412030325370105919908650139760033547128954221449919549500960170171974227949682561487074703160388381197700520098441105442233248111004010010104859994722274185558748183189773637551391730502020771913162452133076613493991669760,7175312107534136644729619634824886912477550600525658247170324209386056575787281079416482905119929011422111120621178488796081687745653333470555933863674566685612774225362515614433722854241084653071028965661385924005781032764186781437407596773376,1388248872350722596505202706385103711197122489430037356702405224655751677443893431416192145406295300712694739589034720451980102967554156857970248216801594429087353877091341668380988792847795533873961837909514046211444818286039990644170929733632,255678719794043442173367598013230710687744425053957071708926805691528787649320699915286139765826119224657268268286541896174086245217712924018487003201333641835057978682610528898685043631077575864581474127181145687347757548758769647884346458112,44892010093108383103111665608199308139340582400154588338490201339225326814574262117971325300422260220133346859930992645014797321225131224657652856796592291046128206762878663467808916918497297830923978103712441768188410251747536080956016820224,7524004968770949330748203189185667509231479532412729531233101705977048327642177040529225986928878870269621481433533547597782936044268824747338296675043758704656876617385789276256408145330506351828557107447704574573559427108806870725965373440,1205096811268284742522248287334829410777574044119079837337792855243984465782245352985782970537449899700039257567612390470477200239004858330253895338676070028060249374053428542148442911585758128898189991711072931786593315868611890390825271296,184636019569714056652706858520303893266178723268357452781197006168919044229707095619344987309014110426295336337834499021328219908360481419624416364184737180096177128934483120965856929326181090904519816393130857541807561074705765786326986752,27083965007988145101155351127337112957038924539948878229170810178447596736407866435119005395793176062732942259649107396983277050542147612623828552519337265041109749519724435317643763808113638374449939212672441882004853005175362486496899584,3806687169863230444257727660216538971873731545293221833614307465086579314041657412908573328165087765704203678504842506983011400065245674702971289850185917717196073023496707929101793299810375862052209301659668580546682661372605834638729472,513006401654084704895111116451984938748545070403066924220030570962568532168157622947731235024804498873236425173605008347037980707234182928802042150462251954747899651457881745552188511258050183888431161674484562376346384117183569643884800,66329802469033765338288140824470969727345221523067131492577678650446462565755369168599738829309431813306074047678885130844507392949231947503683380002333294892326346129026825357973920847484570613785071595805417941667884358391302693924864,8232776332795378120379593868959535488292554052182176825671852917827876060051795797593432845218037719892604750123548710663661274071004122011723672848871858247355293210859682238912222673637999742744678291947055990820721144917650713126912,981412464444617566757817272092598564442803314376101478925075738088835171808258808372640957755907188019325602624470589497241585633428000686051521509252459280845400146600349415488931275953746119892069644997000308149599657961590104303104,112413207864157503969105486171872924232695766197656503097906125691306484269567248883965179468951885897202580231098774985244950161687453651587650889824743621982813266316412919893350416586511733856225186341724126960631486092970817120256,12376999936391689160987267354059873328823453563408320605875824018677858446473189073749431208501964470363889787268919672195069306005680580064102179370115840819080463015672066020994908712548082153657966031705603112859046152545011102208,1310382138861356505076947600477798966864436496457120323488177529978665227137823392068512982278588576653085173555827671287290572239850520824580940448928832046744425070140977798535634114911618769956100798071681592659378060331202338304,133444036969389606192370264622086972757841814618764558250453787485272499076348785430866950657246872605744812688963278198613445660646814413496620564727401509622073427141001013173491023639060283758721809512297176231459829136944096768,13074831444713003711876876287060480499339719503307795366822771617998967590896478334203309557274836891187410821761875236999421715052682823572844196507010120537733216668030573002332859188946452951264294095438287188730601053505732608,1232848693558829143772303332193923145820391556409359364341955687611936843225756542671597073028814109310080238106080229302377237537713223059324004980911835604038886056544005493742883382629766432393789204836432330544650711354563072,111893793594625583985621188011824713718655896550653041106858043195165858361913203044787872269338186490617343644279102938825416470525828099922971704992209200598802334237348095461364275500892897318985592765579845705163835274452480,9776782894046586023319393008778118070015671621850685053897173720102025258326786634554230791426542990421158116881925053149156926536537303622904535117073965000603590001262975825490899289774441154288985733853242815725653103626240,822501906292568393085955691867716552257398590935935266189715752540550181900433721826370714014072811736837247138164732241960491842204406139275750111250951259968454894352879013079900926248945909105842052846722965934710407180800,66630413779242576930381559760930010148088363505728762282659377428467443343391916777953177052556496586401875760556409079995251358285936287003093605961753909514640999276767528264628716289561273028974511469096321592116700444160,5197964468824625248020583815511296642473875238846817680521654415741791591462410205287749540630676152617461865833652394546292242135220323599613575894679185212518370094908367886444621145011811452580464328774950759592543086592,390514363959185783461818782372481756684110589237682971416054563415960061245929255008269571627648590818530310506119394290180668633949538133466378568123055634734335036351414141390370593820075314939030214643205547547896351488,28254572789340808737931730031498167686037483201517516076328549011002514089060626984098454366855540208109237747858539511495442852573049538999444080145195237507885857605778338545416410692673013159663613234940781665264081152,1968707504352100369260360521320878464299638656796044640048524198838997159349539734474768992128905837412524961453576245742029398358427486908186060319877374688472618139284047445536876644371732943558962784616236646796559872,132097545298900187112358843197759543053599441935372695524208299094717273898155017539452383005676950448296965157287892616290085215249765654092656877935519235177978984584405601050609536391210404746006550748539927445537280,8534881824637090707427458738887588261462201380165319590365096107587366291802342878690945621528954367076696408767484694170724640116457171300254913269319341362254592633190061028495961128869559721811744002778055801017856,530939859567565852216728551069306454949256202039338784833216549228230950783793939132472413397949761703957128064361398978594858736099617162965395523590041863823830109942551814302483199780510854095200069640823030928896,31796674189610928425830538664582499266797397770998748056093371123946553836962445535074482852459997836496006404971005193020894015625702866860246541136789354409903683817973945129269746226480847096872350130497826348032,1832895180984917883607145982555457445775018327838362020135097156393971511454060861644473722553842741173537432249169991382282870335316016885981840312292322353489405309945265757631946876625184586383078837600134086656,101679049982300043536598206212823579125507915346048826355587158780762982723381895964108818026170892787625839965307078620644469831354980867661841102404465087848461493505886954234856999629183487680353046604923773952,5427110661334302625373881578907134289359233963757981875857783254350583168744361892468095883584977796064173592847626451691824267941083318285031009772861880157266804751562630675800345294188895808829143837441656832,278638680731808722140864040757517211768687558542188540072870631875655163994531002067824372328752203111833003061086517381325435341736827505871586448623600545332582740721903880468541933121366754938758426235618304,13757141649054577225222114454809854081676422291719990698355345561036132733617816645272074897548416371824688209351161078399686624413701673620420396872484754333856483523124236789993923152829632756507236102941696,652970444808862163051729092629848495990765383443744478962518428056421282598834133393209965842432317743805768090690348813895330884230463130961167738858104936801374360942792069853687496762276476239663865044992,29784281367251562006882085540148099421615584245312594255013393271652749181181488505143769141579556462311845104015221426467488095661445670131575994240536953744087548709719263995361065101407488017064667780096,1305099083022684749114356539837121265216341981435994873946076431981349925327539957112419498121332429163378148763969591296754352141495301488222978295806533101060332678211589119741463957011736956784445463552,54913740497625664588480349990789852207990667059382186908283346515581103634403822390931318171105788413619382969001897702202467893600161455437736311023976253094800620868125605599180895085610485346282922496,2217692294668900257472906466913428825274469487473126980421907122010242695583089197246006728379615048420927203059669362641937308349870515519498684025231924761587871230902508960937289884757441672553760512,85918747529930621976363014731257910430374658885430929952942409274625729000282153132138025608493695623513246060264009601922179822947520897987343703597823002363373748563499611834608199757322499503371008,3191579611996050967613577986739777076172031839468804596456262646477755430091119532354927104704652740849197917517819527886420839029349612095356361765329302606428051728351289552558496397104879372303360,113605407583166758612602587693211130910131522801826942174217608909942696412268112319536034782975645608301668645908709742351947031391953820888152047100371513138819292390410351009935429554838576614400,3872493856224218184422256889540112882518047610105222402092916340466590830944675973634354296391614946844723918347419385916089609360432974119604007557311734527587379791941414054121539791281278784000,126322422271671764859118725946421717269264763050868567931256557818811900411924075676189496240577233699825270399215739350655619304944961231423021039980843789090364483885288073646259454162752803840,3940420536541030708928567743845759563148198201216306533083174024046344929286014032107249782296646382595717338769171685757678834410637058466396584293277799988860800484672686080222724595620252160,117442248031871486721946638536226451345867328709443949340299134637341010587006221379396781890903611706644472929834257959245922852912098793217069697213448706757620034338146704488510041729625600,3341514946490949946665006511578904323630774526069746964117481662480531020917529786708752670226174296111475108649844814100495129762850691997099958351442487375043999070891662150916167529920000,90674462986855937051391565120872313935699411371033746370636279417498459792217414184876663528315386710802697520034602829321806950978634687463896601334249452133689856857627147493997084006400,2344222699584891516654224752533577767619968977535431206874816976691978001879520432608518029756098512575601281772920627722163955149992722763580415551386166474580626063117753413114844480000,57676070833752038908574112589400038460889315230722906597330569333163951474862334662350198829938147580436072264469209169418489142415073397917952614309013708050176276819010658495319488000,1348784957170480239375003024824822063083948238992980682669844123746185605513715945873005134730770941543334621829616623291343562690260132169876075389137921660045231964685120281634560000,29940507704035412375375391871936853759645911599946502336966617552899070382860371692387432928602436116564510095499198971372781480610954955452324332060308024804684459562108697276480000,629956148139190916457545204036229799252646930649218102997822194182361461261609318033236241772658858275195979764751105605651740106791466896475883793116909411851339001515369553600000,12542988132178295224741119483926510484045022165897461565833470754028386993642767110681247761878039331370984667511574198489199411023008397503479028087954928364859967340971433600000,235921610461429471950031098527802092539073861486924026433771953107456476506212289722471743548093695369428975671212101480267278147264712365535515938950731193039777438533908000000,4183784299419516290163336361402956967544486614580583116938797326403479217044567617264957450829604008187570060484957471339303154224867927014635320368920375690420532983340000000,69803261048031233720920541295677971049762945309933422802413507045852522960566609214547922020255434595212353798171940580092991605949865147456516558554570466751132203000000000,1093087050726620083020119880475005796768853834952719051924333984427775361511496723699418446011585833632501747951723552119563002510271471600340160986348251592470769000000000,16023430076146309175039662473399003264872286797209160262061214709978886111276667290575439089247219191255463863248207172721388926493184810811957775000073698774661000000000,219224065483379086179987205096148920030221046493271916717192381713965623445756211829539368452610495821300406475096098604621979879558460131217408984638792619355000000000,2789969240008553413549014900377579292188250390424158882609273711211491697764091357259604402818552409944117820610806514286289383522255110594707591903868941300000000000,32903351061459395925609559654543974279009840903122566877923744625724196629590141075675961975598415919710094520430083001365156742174830148203925614025237250000000000,358035282685658883059788076317737955232990910202613479945422112580850439800114833610907644026431314259674837614572842744190772387412124039194646701870000000000000,3576713113986099575779081235653609961710319917061461271557742523001090382835536484345048963792893684026988129884025833115805154175628407868440962350000000000000,32612625163343587144354096814796085457465750262485729481906150635822886063750178220069497043606833729180550015248216560591489004285466924162149500000000000000,269557676216481297802540131100164301911283620884229643533806684048109208658860125670779106013686201277597257394007835718021369695173844895381250000000000000,2003200341317265363054066851726256742444714230604042848018665214905884109577143182082223580851897506626158063284702666577423045385299747581250000000000000,13252102331435742755649743063734170463602625954779568295582604188996434213222943578155051657856585591690149941986104700189997637116405531250000000000000,77087307166456072500121473655606118076861285794995357856035518625200396121283885696970505166903341807015272982922956851777819998589375000000000000000,388171384329362976602027458400898327210557102887484538679773768406754977851900676985754119273427192157307527318316210709603223270312500000000000000,1657659814269679197532465722934599654380124272099860166230051467796533306525436107298379271839539889497291685232644466418788750000000000000000000,5837231757326781289336516497566510611902722879643662223127540059205667180644074820084163670796064589759671190875044542667500000000000000000000,16273144485494107552429676824495851010050682390223932822528977906388082493547982241369075555448140027182784146289672750000000000000000000000,33674549327022250483671483741839511598822250286728590800856083198008012289668466368755278640407524621536325307413625000000000000000000000,45981820913850257996127982607483047287291960184845106154513997815217697844735066123970958324894769259361130670000000000000000000000000,31076066122071636872683207949601787872361482490927540433043272887826353853848820101201085044522295382092100000000000000000000000000]
private def coeff11 : List ℤ := [-238821385567392242712175066667715224540352590477168503745092998116699222592073300360387677401876909918732519257992667613984530767055863702234773053019593590715333286432286094174349042665713455214095675533584079728182391733354199763648643533373440000000,-2009462973549686578788250344305274217627045223711000274848839518565823784938395393447534220935129239633265917939672127203835412977053806595917979177231276416514055593001293772772421371656162036251271569096658386337355079109988407350996683703975936000000,-8331647309112902709725692565850382662666660409841895327324669793593508086605553964956226472966952674697728568435494467189954962105041524878837953971582603781148353337025675225437678504489632506537737194829651010437856999792518199546861085708097945600000,-22679219060098031752242478847061539884150395155560622292279317387449275895807818289326175670387570214521523630328981532783260122075364056735792574420881745998534057282242094339023370578875423111684536503753500332118650475116672318535682646062577745920000,-45570492209913461773448849270339940852719468023187019897723485572150258084765026786579024842900927444014088260078510332809229273794219902740362650775934870891258460687434877525723880204840258392038715925434979170680391990249230655030078502140806955008000,-72067263409818714050905188468088551196370378020884387651087436286002038104241792078738108336124076441801232869571836653205992540645045679947055883188072522711092409084880025801267270170552488232650974896960472945209714484387916264138510012241187700736000,-93400804377293299337521347513577868516946458146084542736904548367045962834891203766058301649301684664193781101730439781331791414077178646386817851225380813087748866395012603562756020968916491678891076979878342420729038654195456208413322644965156339056640,-101995363129305942380536400312997512094499650912506452501134630030725080954547028684007144672288180850358615000784573823678162624477856684416922887587524661555203265664371153321907448472725544329573331148307205918974931751477920035518026324340547854008320,-95758795198430371191204458474705438187001014517016827908201266230541176145680992191195223931434685722497628626512192721939840770895267161376442521338736999499923902937642985566260060090173454404648143407015314408281016852555063756956094897186919195607040,-78475108403102830192526694815546473436671170784379647342667592316426473588350096012974326630497728009265834648016587026881300148588428683624183732302556291993740160494665815946231865498300754661544769385826854527367416673096228028046771344844790914088960,-56794948585504482522493459465867577621720089065882430831006091031813363879887074637696860736371684829034339422494345395913077682270516604381946183260720011666270209414743922802195560529404711795906839100066363751473290245562632677141084879728974774665216,-36631032424617235072144028161174355510499966022288033289581624507057105029418959220292121005664318541175424518311042844173730018973370354756398972301873677825032147841797098169860674984695975371786064212647623114667292614847164205830992665515951151644672,-21202329564208510006353365125547928306810815598712838493171973168125560602453846307678072264582168151770807623488457984583109407887233138809029216051387422973899993224687926322799001133039566410478673730991542521899688270883930064932485474268927120900096,-11070427205462473915846242836121430410952174698889852403656303931014712843018835480640054535163488604897936856233189268769167368481742968639288826530921944564811441654514848622825902474385092368796111998185513908763492396028990559270772916004956735012864,-5232302356763546864199032303610014718752767461643486276223367858031946180468622594677094108631928108202144273798679109256320778562699622195586668317762663755662727909780273995508271223830546425001611694658366439656880700152260353791069595153396490305536,-2242075059169047304067053746813207375782516220424014226152108852704670979132186647738346832654307046812532961935116903275625311136990010555185368406838745466819249580542152685844053948604492435609384661076273528314717890045955769119778308330794990436352,-870308088408214890700695372856661509610912497965128142119528170219112278545211584881884063523193724754810026879025539115159888254742363525298916081107555203459725513828306187547983466630857002132222181979726471798812189749952038939677689919695833006080,-304671156458071812250394820911921256339329187915220986433418428532952037649785736263075965328216857831061478655418668201762947813805398161341963479609115257107363976622710262939094550930154342140715229906703300670989860154763887476003776623860368015360,-95150464646030672658813332137626847869646728227223691748352423636978505429998238311899218345276139887199399138724673051711657943526417192177376426232061853726902966665005499826648831221194021086836582530124209927971472431034241346781882529551126364160,-25865217671164330467642519978080791587991182202782983354109608585227117439032530352858506096681243634321478763705751499701615115005907636631897055297385440798693008104012095491512800346816297658787950902830051962813904314508055835812156074029716865024,-5746559309216067792073840924532837388911786789272000271857843239034430448677021798308114729394376059166584350199335695883639901863734249666071196718289349484077089456199915120389843323558179707137414398962788703533666952605201031310140497633197686784,-823851393665745332300576082657920096263049548632218946157876330537847960795875508787537787175634114528837041115960287275861165787331021688184921088086421532403283264464162114690584863207183112966338430601481176539353209856053038704264190832939106304,69537641707990929824276590351942619588612825209094603261852069915072827272186463967473621429374965332395293008269511690764760783063608554731477898382377836493661026916880843807784249815869749532651214444870540017409657243975095627063289622132948992,113934501495378973647744215494554703486009673705017591724049204519498129407471200298167452894524683489942504871378047596119950964011490359062263097803656139168911466899421302245321039727147240315929365598540005139648308662632423349605428961120092160,57073088959392681637888160464172314650254802521734169916110038872620829401402987271059735778762438364356694882320868992491383193875343844511885514590104673434633234850222200340241426243960363852748430804991499858408645060050716899482047017151102976,21579211766838297450040636587305977046050814532771741217750727053976196841866503365787019041305796470412347937783927245179607024895342458736479800899357612009848002909775353879661307700622762670945081064455229635172430769840094226872209593801375744,6996743439357892658107448894717593235867756609738159125674214237426105465777529130190727313914840459809175240885046710655811685815177245113925850961382363441633844279122378175156386148388169919433991518170462886823464606474892189363675452640591872,2035347958147584499850736154619607343858454088000547709099028931878581161036980819694617582356905814375866771481512980060963996610310681617542660602397769400792749259176543553520593280301214852293750948300686197923935916881892387430566319756410880,542879520270469149382109239324977444311370145380151020320792572874723429677935493068238203657447800176872351376867078106079361839007665404083175799457837709972781832023809700266962536670519487078252656422045776938117487409345101340437696840466432,134423370079865611846613815281905820010888204848335124186115665673578242508262653803505826700875015193402372486736822081390501329381928882737028745057073368940614991190119023027047451654750742347515469177993615498750511044495396296789436929671168,31144859003246015995935818088681414730653885584737358349747164317895105770417765870491601330567869033786196272083705636917924067193052048933505154468514271759377604757520604572836335268631310917940753112644887969360980839451141923399151523921920,6789038663820251202722338400103867603088485623929578510696438076481263824229168072738018316462304100747995303747082854453728976608051373076341164527985899039296822299287032546185831524064441184817391017580688520540364064655456757078669253214208,1397897791382720008038744990007581963548367815161589161323184487562580773098763635344013414769113963802919745695689315470523745596897167359512477466402341944856814309466732818697586548238470090951832518578272159658331752644779768922133023784960,272719402260343627286542063571479772714731850029135455353329535209823964751179911111986986501449969868287972121704682653444781350004484230840284467197203291944954696608361761551126132667273100463794116330566750733651598170095739549109473787904,50533937047060741068201612318206443614014333545521547690063124937859718878307561298968814405648786079424588853453695262014111937004282118786453453414896237859626208144847707433120749747001383086412755268642564382258349299264920790879259713536,8911168487880063865238425917126943161922208509178595958593724109092912458612215850617220179163086792002028169272303979056728868768145905847821709279123172589318886449795968968784873787520776305417023283410507988850499347227945230728019630080,1497907090278957897537019840950175713788114826938246840101373231895290265465857008537970863400924766507622516444183381450507590912931151298724041947085530869511012327883655818629962153922505851105586493525840362403033010418980163958664245248,240347011414410360463240237745619513363164868392819219946339636019458831845658904800679081472407954160912598924416844228368456229408392758972261983034490491889914536448599558024271602116888236897936566042675444828639655573202400733969828352,36856618142327788300868481712855014423768995375306699104031493574692713305840798557792529158251258128129164975317387141849845232807773307494744819792946209507637006826966336939201241259785449413898583389280448697607674342660861617380557184,5407115476494699018202650599270381876976928443689441782973803274682706785184902765169454395328596607781736416667231990633969845141611958858757990092961599904268918151713914165069261834176985111604035068100515611092518495248426674998683392,759597002675189711418547923084321436566256253407449298189326537620054729783173389332427955410030076502176869679572408891074636449004747825310051584307636543599761271755300472536993207911666536383711043527454529040229737201881242460243072,102262177199528304221577624616044595076941552941917676678075362925156249889099272257796083896022474838081760089603537787597784054905693743987392270695165568369612298734384865754815882259816530938040496316155382225586708365644543939374464,13202844431047696299186283564690669075196013048227667486824927349089823704669651174306694152022403476552803836585577828226998727197102594854444032655839638147981990852343535909076676286493523832439944335841911847094748566895301692609152,1635732512823345367027287604402030081142915916189613100034251728972606300666142536729097080196307153577368091484844359806557488229846124478343086755500554102373872338160201396118051222775173321582257125580845028840231584266047949057792,194576511253001842035277754397989620699445329073594441825048727321342787029949230493123188851013905119393094515015797683383782421331213612755905127809352729075244814841112846637311739278233459297411086675511920989975371349391407511552,22233903923004347402993913585916648806473317619566973241978869872884181537003607654175227678462783781247241835195505987749400653325985158142346810020335402936597385213736789081205916929079085466175071691577443990297250221609123631616,2441617353130436135466866044484782783196726967244086640340960515282546404612619126240397815352202892707972664943907771464726439435127829064803913064420842690141837205623271321896376407331084920312274348109632706916778688892304236800,257776423769332302553484551187808083996501934651304711810202603439954688454985574302975411906087902635153597769783833383738975676226541755241776767331602383479673113003677031893051758936002576735842501054819677547772760538019670400,26173345798951749180055810213819306806986046848157382463488678939493108451636874508587019145610617389704187463153205906392837812519814299357933383622356665025377576988691178685859211335727165285488257217384392464544825565579829120,2556545953009293689818076217872339342695935500009534095540939418581466822196026581796612993867398183059614290785298179096838979425539919549664040437385755163589989807601066742840893634030605618072397762901767374608418386450828160,240290442275034398852271460699004451769695140219249687467185400617687801080453349944055173922887022167848217639051782029728268707117318443384107420080989390556029968909663037861089202610903001010167388342902803507391095117531264,21737097871507526882089598346646118259115121508645124347641615528950700868140534762716830778845462102034715052521334618888266899792877591063720945941724506669679060070992836397311525226261210587475235793996526734751756944993024,1892895879994929170962087150934072429186023302919236403065781883714374864165645461680745231943501908435631006287730856393129816604459915339640566201069153590278918299634674889478049540283959173934289233763749485609164541197312,158699276591461827574210704668673812535568449136906847615388322402006805315868140036389127596897503849958845223233918432288377594131140807143448471737351495706391434577408931490591954561272577539259187353205316647641648459520,12811347498752386587213691179360963673735594196109971299151629093014869191949359563975129370180123817270632487950423980022925852968883204497603685475535251298845001552883900702369844736715959051899788028208474887328511217792,995912168585999218963295258359702821565185902653733884712481279040053738828378825104213130421856111975290922839076593452734496158923635763201959700475251589703907996729974146886811919115410581605846025587208697820029193856,74554676449585737605482647822074568386431687444118242033115623403007360606738957641514836384226789327270686819205942923209968534170108906762680607517657456845992431346234880826972810389618625394363327548695817448259645696,5374826946643093582973106793244423741167164853497090255996923615689042624609463792954448727715645497557736588153101030307738331649565152317881499886394614184619911318144226088618561328508370805083773984525432788581896448,373151382280508345218525447513569682137741047576459771015727052613654488574558290012663929287613148950118640359101573419885576711058541670333527562304910509908940985728965869211944230596818115475763956174313531329963008,24947044575966404171581001276224805704224056857362682827196914102866925024087740512020792286531994120209112625328663839015726705622127729032341646534637751963648559681918483510239012927204358613102520852895771849989376,1605966642005910611482848973144067519337620159283584872467216965687378900451198217653893331506460220072696022087196323222307139966892600583122423575563763326536100924239097624491457010493552041763478717568911602387456,99539307854299822692549953141801499908526123668139061527669323170004936907783898312273759243518542677353091434599957794535923198338717755316199049351895184521071737053963369113190186315860062728545564432395457162240,5939338761942942372003385250971713778934786071273373352851195482545472478640112750659603686419206857621934704777186870577624705889911881689219476805736763539627443362654825964804558293763346480140204219974264053248,341113547643701002555600536993841600406805905262295149824599708822674385658051382254327509254816119492178536494728056787841180919900561315843550739467531212683221121773167071298314761688683709606352767668255305472,18853690897170768941881934302471501347669863090264632916498195570735742347305343874558546727272877043766050907214696555616569327183456933013218460879972782209009975077797358770976445390591086312886627829706995456,1002620111446535002083125315618031458356584755246011632939897831690800917725839763005304700357080229927168174358236968783304090825984109758273661544819953076366000485244245489390787210436996129897017441594028800,51287526097179882756333493997026754841553673461760258267712657350720824412629422128263908022144595027982350066432137953446568235852327759288552615574551892643158957039437067892839706979928940729134183455852800,2522907619889755576546332989124353355499704266532329256785271870212369306321345376250703308971294356088575091021559514975911438049106964219265082046875727625269433640551324188281865858991424671348481377524224,119308107411502394548170057825388204702987258988506523237030050083982380659623181340932755367196164683315795998905672527547466007758017267260199811317193422748378264128402298802801495454485221090041745979392,5422100920860568182830563921179016536672722309857227404298272729964937860071603971883382500127126627215331641545383292156574834695748060235977277423509898705238786519179031825780055291885166509829278856192,236716719559895663661045560032364592693241539725878015165016569977446538310185684978236784053652533094863148051613668091694928859068334845475695784873963905352062163095713349352615488968047596068001849984,9923675343848162232355516389904940670390269189376463721056004642075203218372868541243837889365311039954342827164250831208696170033634222630924707381813631611772378940550722303778515967027198266314573824,399300724308591434888298397049126473739648155843912538116310399252649400608338977749576192031882970199481919151274497514087338347035005155598908015321861957543524584576573447907005603527675348235896448,15413290447980852496841977002064475742167934530135287265452734436167724323189941942160448854800696440408599612629172801139789798772787718230617563638542004639519140372007792850632047381181192017896320,570457299411278093291667056100473071122774663735691134139059528694931182738785429966062574729070912776875079700016021949716980218043557509511041897800153301467784266823495866464990426246018346742400,20231496610495967473068652824697833975274181947634668816992232267485308101024158372569395531287739735296608904579691712423023671243596067877936416903067854840540272865895106139897878980046991924480,687120485247460242953094153571929218435557796098466890649213113910273925322659588834357303961329932579645709192480379775660037784683717864700317682285030376513281467673562226232327714113426631680,22332506103076175183480887437857850604600955958955009496856594106976654936552899819710541307535020543066813892899476077499162440342945767433956736124982968796836423738423366646088302404728706560,694090757211571756484039418949857410722711095495700395042037930952094554794868897629115529561822935059217395899515769570850112668671480845307209858022539581762685917411595635523684216864313600,20611834520523956192955818555929315865499289178763280984027198239218972210835846301491975596365242414709667225163565033007380617426689900979056615224038938128216850358775811760988968739171200,584327559029302579786475328018182208039186518798105531030964415240355850689449940593872007232746417518400739366530634059284380904710489822078647538419349836930688882864631317114483177251200,15798681272007860474828103197276824072182267360142895103077879568786186834979034155582631494743573882928274161755108053294204655926225728015861193248927345524999524990227752074557192176000,406967727759665546259436305769152587419505688609457899428429505618436736577201708842130152867058912100204033561140710116288690247548567010494809107529833492282509339170363611997869328000,9976646436534994935617824196388041458276563744847309790970425263032265568469067623508011785379029412271733454919194464738873979527708696053483629893704822620549911978118309723091680000,232467465856202781005514210285015853297105727657375644943582406731092307284075778301310463283164171412714491353102946284010105937269951026261938785321920104287286758166289986771840000,5141763855523731354039634004756861429474803167673867492311241526036863557750411480315611732850368353405125178228823450538497162620453201267486479458294444782083692120646855295200000,107795330163234127994352167810553118195833046257579011750805019963445161926784523316313150834749295219308028448907055221992408254201774153843492405159828425216937423569345303600000,2138605561148097975174566741244527940985424911073275381240504111036905842983000064650493772782328455269460402133956716153494004669121317368775031627675497315706342018630202000000,40081234156865989289582893481599080100564286752134639722406452885391657445524876588420998221847808913963560808933237662632660959448309813741174476014268413665460557831280000000,708255904506375473065671887703596937929418725667899377565469395916878258907896035905708525690180866862847394798680256467481027405266346646530771090068694429175685207800000000,11774658404450458472435873732826194754651914428553829277792078183067773556349323395331247840056283184357663756813165420802436990462984119106034192460531711240033617500000000,183731419322684410800330527461986607166473091705318166792286095818099505408518644593041972984940875192979800098139726389798901500029621705650599819982613309454273500000000,2683767570448250448108989945284345346981541132568711215950639480384118982330556311125603016602688838405565566249074882280526130316721159478447579519716340266045000000000,36588389323415894747290928556793464407680627796912369719940454249644234572461739580290923310802117386899141673708945942358051635943918232543073567959725952450000000000,464007845587695376495062589443993992428614555974153435134344540933994789061379956110724514000744523622774634935267809380257869266347484227446346026733154000000000000,5453085984502459694132786396952416205102016744415447800662782218037050519302960377861002330089286923769554765973708830020457810357630229224299661075603750000000000,59130299262117990180644063648227540210098671301946211362988192541366191028403705057830607725486891751095569402932426496621902954840327355566811142225000000000000,588648973007656313497240382519090275438833207674815324386242414521451819875825785136686087674577234225033491218231804513815118241679205323094314375000000000000,5348750451509303292769176071585780413655622175992132896780035789519538235010698051212253029017598843403590166093183321419671632237652757344355625000000000000,44057423393112318430932616496776966719613150154994735801600559844595058385957926324011072625255317766761161882779886378246149732812268003190625000000000000,326286694688642208253015284222146821603496947672984077159207988059892884373596862342022795379375647411527752540816725605299669906401419968750000000000000,2151168205567883840597237275381475752336136196051466925311395307505532494822576650795533186385440201091759981801745059481827834287664687500000000000000,12470800716712521955697112667110719419919115869686368709884867575726259452833100763785728280309016183173735945244515615316316098140625000000000000000,62584149310898974391036562888783534910161554338545669554939495011995541207960929659612542694399298137084331157879263515984195039062500000000000000,266362659819417393674831441310356497984035246341704588683181325733709347793983240853105222182375585226168402467293595273716250000000000000000000,934824118027242150500205516346331373412633156951850667259826213660662583265816461177390688222004383919017080614464121275000000000000000000000,2597452654402656926249516941776686174154065717905238398688238973258018054912051783379169752239098563372104892637766500000000000000000000000,5357220080418645253059708967974055387697782835577907604557178220017418874908002746150692419768284191337288082008125000000000000000000000,7291114779668432299283386242876892117425452880157833246107196020086038252445930416268880856039065764145606250000000000000000000000000,4911482448391693816974177555680594181482015110804801993364682890071033299037129765879605373426178696728500000000000000000000000000]
private def coeff12 : List ℤ := [-20590293915822421441229220055770765470232131108007545583771335741949896711710019440846936943993887770330952694648082148216101321115301904254220484999899965599994274113240578092651182913340421353931032242465943784413424951958929359395148970065920000000,-173813611460978436773557213101694725244100767053389130742147165924879829910307280964450438991585317127144569950977103297774003454140719856453556954467107718671522727944200227142770498440076318562387811944880361592594706243290149775968826134888448000000,-722965369536080349537199203625715412213163052445357349903535760584044110095199162629661833826553408031452211684961941576293455382143263445111360359246669188753459053579395924385579672056917800297882359147747039956573990459399624147505531741798400000000,-1973671764644177617921735408378699021013345293887134006982384449499249066880150297751567927965374493302606000370471431441265539089202520980989835159165380283034765426750053220411668614303606988774209301368702057743583138956330710816948831060743946240000,-3975853338149117891767080405287180262396089682153979701240881144244009755255646933889489434967252155765342703855157664620100795477106461657266573147422011162307173700067484997243349553030903888685967443904272615507891885378118294290675609190503809024000,-6301145487097109489017590209448195456123271590546357231396075339737591493077764941631502506731050779676194064088052925456479431287655940072709450640798105750348674186161532557940691192641086887197953231965267205130170717245527191234732451256004195123200,-8181219027938165609824597746479437704738595563189682235200842857601802023404546156557396403666099475671243800307423523836178042978721087573829721471659596010074567831388977209415394126606978904261850993485727244245770462632172706413922661122611169198080,-8947754578059951251435850843595412875469970977011519732558898038504267320719969602146366913723729502378775284704287604335858308826171127758224067483447817277398466714396002576649203989155270666364021628286553219868371564445451852284482943692868839014400,-8411963448761680938961357536227687349200150535500189730535697372969242990801678602282786755155147403470226867210028584721539443825458663986187193077784354664055951847009274187229512511067384321512098606609877901029014015354335446479085899299946076569600,-6902416013647133130286710179171866299733908370267426834056894605443998974256420206014359221930731475620802908506655655226458829734468209838242422263581411223864302708084655269659294044638677964289825504823530920825930843555238212315934558971106829533184,-5002077547595763955500190555597908314654849808783720181750506513893660304483226982062575699319616111162665135968982713451243006642754770003743303075248889122452459022462865848780223545291386569585672354814937285395158664965431735657105650881613044645888,-3231097198165816131360759377901162665047434716847099750433202145769082913269989135527359095411364474057593251724721262334224830195080326292744964747862343769543161331361076157300701751952528749738958183154792878265060727053301677764240108745968643473408,-1873781800981071670543323235408542115552180534499138807962441143751168178007952680501375185675947198050938198506413180527330788219667503985482571967772144076783372118434524873898346989033899984711741797168520560441159173566675519588115743354917230739456,-980896850635618250287109541528884206493848671920581036838504935285925883826725377548440925365113633072073755672217409397195262032019952076939295860032114713072654082635239467461995859044407902851418944720294776997137939060332075016467102277291820974080,-465292996250491489220709902756928955062803567290934754406400293033600433744270553251127835722128537718125291868312544206927447915298216308793433716866839336781059842883444119607602362340469881653064058821567211763732756049265021555110271174665096396800,-200426449411812667285593211633256870011093089397012721515019612426329802866130184705727837030244410128204584179675512291597092560294122906160123197800564998288027293196672417807121343679893889943256260835763618805565975953105287368724234554905727074304,-78405141722297229635535895420078622815059087212050872950894082943750215267135631029390550731830080316385480852475683120155524531547585351473490133549292431860226344558160163095533010444786127055857521274111349980493180519754197792226216901945250021376,-27776210485502457283137942093028138952209310582551329609829691405607360584653997077371326110902440484066223022096651815316665603720542314912242400192417404541646011646337778747803948403760482209971289035469091021528325183406569748262368722666060251136,-8843662924729588878372417738064548611783580121667159605552460705427765889183163943102742401815019314916547557575149937595437166545379343304047006837787068119068866440352368726089076540505772016460260222525863569460936966859478858058017287521886535680,-2487710830865685443408105501785033925965850149866190700547245424067542580421126480048420970124239883639925600708931725816685203715745349580519881804356682085666012551731885188164618775377494776900130638732140096669946835215414788578823936056372494336,-593865870927578413775606009515814445695419225960731915489367100198143051722931166345222806089179190030877271613896970149372862167658309860490535736515634935409012034613944176425384374684599322300374596756492046841814299786784486686726930641354489856,-106667835376414143921505329544299024212310474746981998809007142392910563012559262866390005260932501668047446088212345084796516616856692520752612686923390705592091684513497426913265685734343966226938719008363367831072288629535119420787891441707778048,-6234719479557608822572619982515229243454379369355387618722910241194028177188407719683352311702154661197294890484795717021745141094233810710046522248363006368786113852039066021882632269431279614895475138340217715087073189117263102585837177813336064,5846890363253774921072691872701187642952106761939733724847123194807360607463487483392699775015188772045307198855758595031543468600763595324903370780367627905406633315264497470906339447412235880801912052226986903988999941417782198890711674886553600,3696035773194538163757709215821442446782417183466906826470898138277379565070746921917324648291951675819901703917095920180650849782402603126654963610911539199423478032573933074503468933864986857260507372852441465135282136144922704676041115324907520,1503109301301319724103304434116405560890103988911750994789704565508327477467462712805004154274528766148033964407814017949488668619331468336583615571367142061800216662379413736841620197537369800738804135739947234923646756863519650481303440622354432,504369895562920609066152647222967909568102673477136407270260146046792856394446365881376335343592730197992575599381130818303460875031499926143304821581919512146523060314735136068193302005584184759832371050979127249134899770313700154460464855646208,149537114321735827772890868980632691117242621421948832920732838251896817594616069680118995826217069433344234058035556574401272070165756983991892768763638441008649455551785032862398779519691280474485258818194642671777258314117666064147778761654272,40342427606211753109911669285246570783208900500177984188194554258927764348895751495398591923169579273430847208174109054151685250414398646232989120535200111943581003909725241507076716202112850008540774771552964970309528936518260710867226682458112,10059904563676229602733518586707767530875472544140601203594334111881043919573659753901479870127630514779385112627656401022198001430135000779576253624893288003428543812903476852965545436005221876714141529860789115284500633994794762709194351050752,2340923602553120089540117350214533511516812133935983928303381519151863727509841926999732024095791941748416134780267517416758751174234664618953913163580879070222811593127811314431008735381073218071783624289412813685380851988705021853395299991552,511570892534590146359355226594366526333762943656483649327204751754284809342319198989316198640719912638082130695460272378469879446640369259290372298614784550141231183744971242682276541084459729296799800833561473123732543331219061500796805709824,105468008696442739427719820750979812388886889410431710854955741111308855225104883670704693830834390301774135421867869747494554509870444030959285232388755177758884830652188631962091717395022950250390065552762648416660505558677487995831260971008,20583098287843551638678985983662965787211112224248023634238408819889086418297594912274490591354873444689918014119234672656184433145436307726792381919739425520363382495644522240773715582268852825901439020438202325343969755285828497062373294080,3812671030520689298873764971592126724017023483137350423851267430031020240473172892556986602957170151787901040334167625707770558611136879592098062905150865245043139776930569127839965995334342851104190893312486880899781750940913144837321359360,671744616293927379420638178148783534687872608997172556248430760787059584032626785461599793834795734977578081719824805878553941829418960192729863612903147219356470899305132216787077643766939971976434504454809094584670052783535792872135352320,112771557211387065624169408739348186722284171244025283797252543653073624049085462953120521410513915035090272052167323946224147411225567880072600933349003597192119873106338634618973396292115997559360866666154329903653136044226503733467791360,18065799566389473447059477972824505566145219110313995401953058509586572559066453332820782653674628273740919570872539389561029066895042612280440139068782681740192576028766553098867991745331367269406124537322155325925897603500181252092992512,2765183773884427945329921666697267648165877531884820680396933372296144791646289740013059224128105706217330415872210039525570774188217525126788282175822116513494984837131176979516664010064808987577410908908964816941042365536341800714783488,404829160808160253828722618136827890767136781449722253299594118358309771827864208221016073227780529785122790197134104101918269841682532462048316090818054570256304187905185473856299644491386810157669254063004123806764160214157479218225664,56742858992172993876148097853717945304289500852353587141077497801408999287218760717019493630989521711009034380557432685067265800335622734606977779669957232875261483535560219116930691931868631692829140798442071481742121426589509261557184,7620829243011645041762428926446705526769128972170468322244435182851676913918986692321921979221729034422855005193435391399146246534566689252673156339058602298389393239382694004411394765746244504002860382499841038606139030285688953228864,981435880674722412208710562312983008455087337418931594094654588539742269560565549116099763770363094547519659381949754567815588898999071322962755500675026270115462350694168764612997871214868735254600286087693071480282918587478832823008,121274802078661775843717412405230839286393908841415240606030990616020907020977465983773985839394352455668648705899234956783305406101011998606323385952790383582016881064988556940799380995980086287561756849954127814346976168869153584672,14387200122574531615064218941477996807202784826476536480441429914795429211904667807936416002084095314988748723524974762435540006990182171693580867872422089004633431595593182385244989734992605359125585540594271210898495800847009130272,1639452254466548586557079457688280521975217707194687750274840159340425849336479202833535779885162465163578794967174181561946759951769128246262621046692833460812704533171485623709064100872433324441245278693140557112822389768776424192,179528052487045273607273303572162217405220098305597210477028467377352477636873286185715838707300459282237726895778651590355317788165269199560291189874976837641198905276908234726244546133275036547686497954043333128573970532175431920,18899407258384811251433192657439909349595944652633554945943374330582765151510810393851150351551810503673135384434899493210601620209107789421014801461504897084097502415122758772545198888957543110409440260964154836486014851209048336,1913359503841335544447056784923441716427400223825764267051378142334475396252046635862999118130602844773850514884838864487395730882250155129549276988594589375668467042713348157847304819938377016185750044465608375860388252169577104,186340944555878954830117367086234030578247884676204928427118186768232619401546968280337633099827273807927431254177574506216283482480841019838547459944874404703249809158826636215691067310765913184160837097837481853036989015307856,17462082689383884079369593708923452132219913508073429521814700634820055840633359655115173809461518355494242292724264155767461908532423207829021586003417365384351716588982594399880560618433834733362504039554948501510071472278528,1574909405056500551363009314831427342300932754683273780463845837156372997233058459315434159419632090932768509620820524729425388724084003868671749722646954043204281287323829295994608992817952738126331875977200377098770811755232,136730887221842263845604111653137215144738284115592355528429179925653701970166175473975085504037873512196668622738791381898385397051713337429182377295143557398569457641454121544762813532370859043684418771069700019298823476704,11428617343794025865111402614952153196806528272478600434930845624820800147807262342008346291629658981792004890939692022858003564389033594523250043113583072286397799855330382646269377496253618356078122123308760961995738946720,919785677921033308992217547446275979998221593351568164687705715281773085733112878653337662274088609797860262503003095887049191793940205634304520357681844285861366924840221982973231106353344930837314834877795549666304703920,71282234698068208159494381992362801701398324716371306452633618082834874466790808355494618976954123933930271685497659973891871795666549772550192770288477683857787377698191539817884294272655761251183751467933633804742948656,5319855950505739175923494725548213146825909871845277291115608850237114752525826056252790542824530041323785533050076986533211569437374217113458354443810867387804315227154493015969329930447509928821004440025655768676024720,382341330484266932822730495971058573768026666523319248600206861446304792995275493891913719045673511248287571641903714719777129825834847496082600480176074260701619102147231476704931252068695405445248149255563858309614768,26462527010456611804330253146391834660292217937455779277924126975882627594103241456454258547922629745990316152647842387961088312615820227006952234395769794420855523334180599349188987980574327172272408041738522295874432,1763693562003909831214899491763304474308374802423795489030363738707710534859645062407441666817132237025164210618142205913909064655335163332200961160388719397201073491055341925974296614045128587422807638931270875604224,113187127478087623044881662507609414800686366372204239895911762213800389627237374363166378054184406246926626037733162183135204078483617706593199694064265377791908666054912096573015827881048368528810569196256377501856,6993760048108293766461310408675456845464042073326833746106172473223293673268952506626767559821250305885228170616470903419978746480718578492698830542766025263360126297681936703373028377703545742088966199136595474528,416015213700437920070904705617965726828932039928885429802182161475125751742094403971188713895891704301872573219953950960532882434670705530279750808124832853472001056976319668561655736319680787621175660576986105696,23819067519727617129200923469478790915459283755763189506316962698061299561009611571430080856700079938282522519917688154147935854311443045295243390463122160704513008474327944908035611120139890448782933454953086560,1312431710058734993726649625425272398827563578362174331470472265756658056905250683028461474961666029584134803492036343088210822449138650451860771876006150397078315465689333426935368242121470201946816242283010592,69577902566463805946447764963358715966331192691535488847961540848389822197533643893957446044018568331968818665201873971323470676446528590823077758982242422354802106017238542777524054223432725279335398263803680,3548145681856682038637511048031481454716661315567093688258914911912472194870502018596146505068226273454091083153257754593771790805260070961494496543679354316767962695446574456211647202944587408921508678460032,173998742227982296868259895111251618221053020280424734399741213255962829342435162048567173811964209995634402407921401066658645334574733990358283296778032386017636301120216464446501455020768109884576983377344,8202952158462571511198673397268793646055267775965373234816013861418966429257823547003979718701563193012119689915491505997945924935625418976114586820012755748925278357768013471023566194240044614119140780608,371641116289596051097037778877442285035288774577863687496569691530807763652573139211153133273300833292818007129844508969493896356911838024399321736722715174365789710983603251327249310081838306990583997760,16174899000955818088255571684130746516868266300969772247818684661193544055794082632681196715012099450806449038855056103077543061752153706031443518072870467716873855640326757209717787004473712544198155488,675993142350934015452077383156800691080589664135740731119299721556405716402241142027754644335752947618831859198506154575377336913784478039996348417066716376707345292364947216850006673481619661370448224,27116124293821196513802486097087062268011056960543746771818580594116420190607745687612328696550457407819159525425711732080655215799408362021535464127494669176680569763775962268355917900895002500127328,1043473428824457151548721480005706877665071556593427466260218469303473637836144283491299878815330195878505575114938839567681180566576180423493867081756396006850848689681202728255155026274257435402144,38500687978168424600884716235367104055982962363677875115028474965879090940726048826935739697507832081928485259171717421288872627570860311499575042408737147616921318939518169338825067685111468949600,1361236365764002796398796764102330525876911613282004762763427459090194196681075767594479886708072863673471254604200709670171252055131448025688278493377787562599741029916609702805856030308544037920,46089240295341325758216786708954051735511335370172901444245523659115086096709391159060521862252268201113829771753629057241529315324014824063074853707288334972357513633877343971450700504095025120,1493365955550763523524767828617947216086604489148503091697044254177727732273845439281098152838266007527420206621583026278650043629320467456781505719864609312574214263036263707118279131881300160,46270934281010567753030806814676996886147118755748444489021466252338295494241629222002717159661552312543876196521788385095313811435641034764659999156395687650084662131486355781580851447423280,1369850120086304461097096951227859250616205720687410588094052291412133062899198536573421450049748075362778532979115426467297214171264222287777374058465153443021590598978263434631096537115600,38714926395047366643510873613322504145661698408460581505314385558170096162615397245216764041218243875809463191077640024778730599375842169743097756372565049243065486914147867670855284734800,1043541994352907690526607133024212831743084706001837794437304091362552805831425809820816591730850731966457388213342128918596114098626241709426808565978290052118105649314574423261683277200,26798936064510589826381536720737232738502730067228147740982471857926453287496686003112313569915694035751308174488649107241201742619597472334167860192859476748725649181102504597824016000,654956144262918213570860560654620382072798172616254989272105918631264023527187140633845850782840010881075788598627984913330382060153190748714403093399361384432527051415568166581724000,15214635761325427274574402747742514276656622737839795606670962889243242710927706112698736802527787011581050807822041603673854317860906335060654817042248372803026876307521361252300000,335494219411874918426772243332944842530478880650546190544778065544770359780170071498237445064036991766297612722697495452434698968914838189336209355274805194002628414160044584340000,7012103444228284758719244369291174408105699950607894375571425321373317588881233015464856812123494002173364994463820562120015994832642025200241427121095174178687436994333502950000,138693641459635120532764188942198827754995897370795588984271183417236303444187253247508910708102698721250056131256070385777309736705539892432199925698639971950872724435112550000,2591472479753772041199703125507183382960232473797047088860871381724524156037615279641675293500239653427420180274746101885876761523765721735394547582210217088901693783855250000,45653877396069807101813432821521468186488885881631509254981019608275495164459311725524659029249482738964212981693669900857959432360850685793996210066045323527358028163750000,756693757706590526583620978366507603947551295133127760523494789684612028084072010703356693948204470554678383934998321478855954131999972411062678721729592294943354625000000,11771781341415410064224448001138121986676425162842327937955457493075229802409502537910736382892778245893481162485205205130385118410982780117768959680328290767012875000000,171432540703196227606972703679706548930386612156725777168258663002106724182902835308267285905827235938375278096804626665242958047734749003349486520922372384548937500000,2330151023201673877648069625216751385658110794383429570311955296253003163790787153558796077274873928268404001360830167269775201783162627840316235508484913682187500000,29461948240439761180583584498163355083331875777994977487560553033809653579473182837499871122554901051055392261185949204229509912596038988259869274515066306250000000,345204872091984080058954757723320499895588836855019273069032807295042158991955117723082519821661430646352077488692302643072389044991729125451545621860734375000000,3732039915847332715045344170999594639028864950583678100173422828602032390601719648400509564323410754195808336057425858263900888254260529590851920341250000000000,37042266468133640741681519497030291602416351616585377291613106705037193338346877004442355370501691363270240969902906935010321027707649489713825190625000000000,335584508232392897972804014649800373095924473039529985354307322812879100364961435135193966875631262068479842223874022010975031501691655350935453125000000000,2756009052948265652787414446955691804137764984456646928570591475362013573201266097426570604366641048275600713014048756566337331939834176172656250000000000,20350569865686448236737416778245723209856772258105764297430292283573937196328790075638536484460798645182159211868121735336932304133808788671875000000000,133773795622601084581341292011636934483614178767728249897019283500983012381635638790656905054813421957905432978184790587612698836473556640625000000000,773240160390337041194968087158273055321814769857235639962595039892928163927412907438249977063361316991173418621200678541169581728867187500000000000,3869116644818234450245912621480017155280004337894532320356842271027654429957915943366014064658927738613248074773966877377383238183593750000000000,16419213350029937574830748154061886413552404408185721731054496102593795549404393581012697076959645911616701199017876524717421875000000000000000,57457228348237160548581099190338292690756436639331341074083588137666641342849617217558784776899604522907673326749988436093750000000000000000,159185127041702791077073578711562135897419492395290363179524974249447841494021070422007925134896059092507513584947328125000000000000000000,327369967974928493601516962341572916796495361895620233007386267365399256010609893624711695686786019632827340214429687500000000000000000,444265189831148993064290531606337574429937342348242033222843884330213064837534605259793560278265402382028500625000000000000000000000,298410799271845316179596754443570861190538286868007373332672285178646933864546377605099019978178011732768750000000000000000000000]
private def coeff13 : List ℤ := [-966818871603427402262762856272910302300963153069017435850040275819652269219432953234314806577641607671420413043370055364045573983486457647009856435428284744728281737097396426510685483060193202300241881721445607077742511974130865963915899043840000000,-8182861061330468172405890820080390725302449272408701090291391354502362064760665855787778635964885192504167420118244842439831424818061205679200209418168891588827715955644067117355692339403185021927183477961440250110665656262753665144611741368320000000,-34120063159463575875272494855796547326714942333747013901541413714865822476927159511825736458236349681367298680787106658570579462752382334270470118406168280314403120153946837967255413413359672622326615175663791799294625597594700462950706474228121600000,-93346593899380380202662396088495958059773396981639867536722270186441219364721741625315196704536263177739522244700293518886147609325339436876769401499783023430620174814666066103230506863268022374240109895292154322721638080412093448482275676085288960000,-188373180140847556333657084752433732752264422138128144337028074831674297078359016770449104722805310165835560352755402587474281847351375498418992050299969230918606110551172193655017081346881046280073782219268730498902627368287415414989278610586599424000,-298956397049149440621269157043108099966079602659281065741042406899457124300413045373296967203955686148422246159747878517530377574174998668380933828937760454149317940881836424524717798383299357556431061954401873514059391388725713635002760964816555212800,-388558463511852139850821502966704769468309156905383576926785319445614729460972426899066020998539616167188902068853171246687883779746837047742379143197047829919726041256540044206105627906787278770321784142438058195394268865322356063453511259975015464960,-425282537768226856721396562697397219820371741559412059775494376468393648831731679451648707512287332439825057542532272919248031212404390022753470349960948116648844939827731554838692488780991341225710624526882622133237506261456331642537066823136585973760,-400028826126046370410213171504636072970841610661557696451680357882472761714840476437441913368812938405031953261933624686911585485926571279750829657436188398352573909094977356476489984882603549252426860626479243776461811941702852619531243053089323745280,-328371190486483904454991559744823755047228399251323363455386868092589797965096057777882659176572461604987050014003380966279382928535418050857155785488959773061724787910669375711642109637552510655845111258186752128101591418807210195977727658812512403456,-238046939830198488560970811461876533519301354542600866366262582325183371518788283045552179248244524352571765330045086753497053549896680424445062026897917417506366506131900902725516797339358643653938678114947926381217600814320539662427830485178361315328,-153827314733951989891389391990554910406190362853727819270007056970320408842806531931606249648323301966843538719861874735050195743826227123717094835817443911341076979568070268401218118450568778897729646534201016918484856389806312599870367077692086419456,-89258748511846432660185975748685931174847029434775898490462260795457164194289078031927528484661107160554991109068626399418433611751239445337170837044695630685459480938410113002539358696393687211824433493570745633156103343761163704490449219839904972800,-46768109255126012109817321349034375989697370660142783400863038291952211856602740066563854057299675666966316107188003140695533770785266435948752465892167243652359765149558157514464904918767242234685886397963936716167918005856259564269642283487279972352,-22217160693772309073630009210192157373447908906083535928397302983456456944907728640138787085146252629460769823857171624683555857807644161708386261530864158159839023405254436762243839119166994221155918459612233425166692994426722670606047314070424518656,-9592494459703565856118425229233368288485724309563197789387736624063896925089063456012022645162745899818878432214144890777491647553472718984452730589013497501162502241097722744435829200524531187938920719334710196354731910409435027099242544278838181888,-3766443105356553470582572890790995454037516491666855727901442123510654166109855819790844681960792834067156893632018906012909620708032911303853758498489409219675205084005560562358321162251370160539558963611694339116674518364504174137494711397104222208,-1342259908877097190578136676638005618239706448743963087797605526958060932593364751606284121205945810388363047404436448973426652340903476495111174374543567408285068098124588419498332295322943550515419675117112845447835000733469876901432695022975713280,-431558895112883029252135663764037893886504680359119960145135239396908763761433717370304259326908846374992182222365281074738579870651053136024254791019571744579932488160531407207975055834258994306078969110299239481672964435299754344410726485286977536,-123493035582460486009232764154026558693346416692261173022526592941274444277335262979647674772614059205185750490181669568029531625776765032839479132517791636976497503014019538826897288579830616436264473222328884286832148242216272662555877061867601920,-30495380625491088536416081862005090240575641516156004085794441514601278787250474849330107519630695097230353761215710352800837424962937022031906322373327885899378588803445142962031977884653001525012374837995168315550322805157605640380090928152444928,-5977484674245199882413343741242481222757000940958192369133779423900286971996796431243084340845081562099479851972690063810892576459148522535994208192388784938051284293944738808794577300108686851638716709284417641436682897453886740420872385155039232,-633612847360680085076851880015979077381785195396845571085334433066184972501193586956267815577921393847847075870378301257868195765142768544195997721914742838895727968072183717428189277047918986473033737345371208701567064196217666753305974501539840,161063752100341753243481290427935019382252213109949545012898857231187706627110597890747233715532411977989392476044327764554606863151682192954821400447788978024795994558174292074179199501426078921560790481863080714083731354486160374605299414204416,137826347248937756561171838082576450629401755916363785887101380595026644098584805281217715418370767060563002736100859236509643639929341608544092061155800405102358780454255428115953159285506557086587140338914827552879616013585926853303058260557824,59947396168726133070012868068746962373070687019272462854878470396425024714473069355643873996692924755595231822260579698576522201966152048868912806956913974019014912877656154635148871338370025895298652855035042825674542768496780001801037942882304,20690144448125808139459127062573648391707189811318114184467656528276347947282146826233831763933886545376167552740332734827107339520600509633473756692346529618150991161570540847099373460214546733125136849101786088177878044010808995853684681211904,6224206042445318881458899572139483109613908686854140939942243256438494144182793757618157008562096217580121870071641508180277668557083502960116907204578794618373207566450346042734856643523341041712932897393883551268917140606207843412017130504192,1693024831571732955746416216492144606130542959080240834430583827080326555755832269415696607584863158629384680743191288806465830230330300756984670959163919316651029777427426985675994107617752839639850788166446827056501291022105624517885586178048,424184608544389228599572716311581286346755695706852758512461279858142348586321593135631903497784932865673458623646149637456683611004869761721351283142005807433516545107262776090130733690098021760892316845839461135700724220533684884440230100992,98967775201208350825081788467338468733557768547991145179472198913810809140265176563916317667944629783207142541376059045081402291316250239224305861709045556091974823621130732700380757625208546268453725767386099575516896525104324916247941890048,21655154763023834309148059124724405244992234961823935286692555855262256136825596656651037009283046468065660507338344381274862501831749582005916501319339302363309647426690886989968649942440533825306999236332663351262188173559688455428899594240,4465953937772236859208891378965053044168418520272067941412958182904438605083319772147579661331137970629444308179674939961132451604791912030449568941841071638464661061420789277196888388996840826460094262291583437771693960198666160713680834560,871259229305859581034594000652394205443430872145772229605517191205539073812938683140410761294393443030562679864355380628650424486080221318053460932913905404206164514968298312009390292159705839653468461598063067947481337437021922263783059456,161246576874673951291668822216888879483869765934286101926497094784028549900451064813718235233051904771112109958725808793919892471967763584745841306317001580382435105825976349179921290547086321370152177723597064890657419856186007263654642688,28374192266324985718093771156583928847797076208983006840029138382928944824646834864494699776670083200158443710275755961791692097360804392376406027111713282511295256581334780611857656922499653646613580073513885514233384608308557898972836352,4756064004235215791802207566836261056816429224426378896861718830380665440258006361965414479474124537272141244234301583905438254382783729665201286660705474710720157619717995151595722284396814156851575368179347603756421635574638732978596864,760557021606291019825648442570384808837909965832151736800022251444654751259508964171247046224940153599052309985836585392783610154646288720411522154166103003005069583769941922092848361484543239208146174422862999722915606469652946683468608,116183098497011757845532500238319791080063303083453410396405391109956358598064393564464013736418928396410110783604169103802239983091891734330336418221709990570963177330147790568827268385662369703777810255632543107798105957718210216397024,16973383096137242634325329319452160450918408805793859700892444804528159824861278524605329312467125888067931547761835531160926929928660672788110167300675753005300382543284646253309061375041561679491168465222612555215055319718068115965008,2373727237651126796201694062663028355782774892985658757111375382581314748680325859079639532465341264880204002385417521158498832743117984476672630112983484822158269228096295014456679016073744080230990343361578611881388533333486278817784,318053063900354056987812936316171475048975260063504656586054608993290994779748138876352200432190771104097251919614015810017649590175437379942153516748472939422528482318603028430820559510998728603696426671115350390378015611655698695824,40860098468704204862981897218822834446192787509618355711667113604121522960575276339932858996112096909265909330295821849357676632942875675340502629484293016458408309584067668594073003019714795310852732482676648748585858090283200045488,5036359248209122356108612210843997899129610230777436798532010380582629445256146571717503341662470243899149991511116806223526679652227878736591552399257646119820261206448189754281495228526171756580837429186836468678932802661120853608,595942867040542115728054599654637890566299531277435515125853654158630129433098069248912947002636402889930871267937120589770125668339093292005067370743366171966271218021570963718640784586409433642368064031714521391192634055224355336,67730933373080912845853134682946252865500165754836206164273418061584911638291738521010766668616594439610566976559113336225027836701976224785533471118685161408518202192066317888178824925680908726927982936653833384964963107373511376,7397104451423776691551826789043923940777104221908146144125033083910529374953458664014343970216090184519916705450628062900993095105499431615759574397951088802165448055351223398352277622970717737159167263004753943218989705546170400,776609791565397997216070830223151612764595678120083963651344611021095950481505183863798713010846423061139133633531918883942854495093584769335830867140991062504433892466615924622825623109211380061304235653790753311232139031897768,78408482450521606750473995087794245001076415698967367638681628976578362886399874516759919834272203645208172645839696245235518212967353159668041401918232189475673604799450484198212642770326858661330970173269904984048386284992024,7615092160479815869359304770261210529473133047601784513853077110726542475137629604067487611812239166717091470532333746764821049033211867914026858713874022210283178272607936001389494952643951356946958972120696446248769359300320,711629045858964426477880303773488416705246062734495819006715590841088584623784978703570112701157076886924814386885055077247711628522283029024226641868951016272645061111308966847292859939176886761328989751135186149800736357968,64002330643073768379077801423337674987057252070299641349440392848262141821168020649946640224819291155742876630076184613165108252451965511381414621212908216396604377443113076785388794191907378005718891276246534768257325901832,5540928131241524854897573250869904895776650135008639572372029242117104610209428582979388698420015817963992878332954034978516355882583421241061960837050705151541055634728562529120590779103898523761515950896595302658820868696,461827081475759682177695486348047697700086173927850682561235357385320550619050184068833541668258499012072815388132473903000100372671569813196649184010576980718953356324718871835846115461146091888828867308579494459368803312,37062713242584421680843045591749121560597493533352201358010659857588848822756810963695013851991155445675771909960994472364953241930658280839875435350376488706349476714125501110651076892710407155273897579222848465361557344,2864128728548971145210718509347953036172904209597750224224654115078155879872071529571279097812301638791064502011487954038074168850969932097693093478081881490182476680439384468773211965412225779749693818583744911590323976,213141586107186860100999748011147803756915696685066240346705484019064807824090049137858774916170600168797576011916386081794302674131909728311795821295137398879582091707634560361076199147798957143731854364165052271723232,15274732896749112740199151711657802839014249212958616624489908892925412702366723128226619350577682569710120059228148363865718122303476189642630498355279917280845547404907160569232456551246240572716408191145074162062928,1054156653400752242476690349890987019117978237883228399758370428389752273321650070396466906945847200872921808120422523893273013009083335213192322114803781345357022341899438246672691314161960576078864456670011922227968,70056139711967665335805355966240639691712818331019851570349249938764830533626305105720322910415307473318329458613749592514587691574773871303940319810237002981277542778158499815854019211640359978169459845798612556672,4482986354246448368824706016751377686763149669608639354011074697521132496432870522841358569223693879985792411703080828752162139915715514958089299529731735332461239531426172589526110611797606063533637148628302062832,276201943699236015694938480602300419154864020193718588437925637916192394287411523769851988133792474213400440248854692032923760263731800789762632577920333346385870458047790408551484866164619902127416385867158548544,16382091952032749896406278917257467457781681386674847849493412103671083451028465175813110258776617364740592413393341442452951526910686692036234790522773218903373746684278923297413420244530374347555177964248403648,935250023476164628453912456571041617163939096050133479272486276614335452286110845210524983647950101928453812098360816196338627978648645764065747299445332077379783119301780280838668046700860570351659883541104976,51383221364001672040122144946671444949414793665091881925355084472640718167997507893010216093807020964518867270330028057050699843825408116100711693495630126065280617668710792548183976050031939817008246105315888,2716167250673041608242474604418145540292408668998911028605755867797075391469584487795391509565235224230884002942460753873107561634628384650185745596844754881272064097953172412799004039178541047321713650120896,138110339085734625097680405789380145176719073074003906019662818248158927152309660860720754257001330139874894754223455687723324596854546591369005999350214210241597678902599809305683369246108025977868454722592,6753198466562184155951897750992905175103126117258612576352261767456741524717064687430973005385813316518905184455240154207595710669538612752721121409568305469948438231503041711460994602561175957413649057040,317447114662940194839008911146400368506792649882057485053708225158379751050810328837871848781129803083200307025894265832672281902452451110538913374400547382661248545964452753299263201361686184637630347696,14340423032203634742286690565302795529205566273742324380496881260164383243523016435180675632515145271941726855426695560274772627205951783389154922073118958928747214414593684142479095152272402681048258720,622323265487650989039623512600393094398068079196705006250477668757034335546357934006790052834888154839854406579328252352483011095277924369004488823853945163809328100596017678041176249593639083218756128,25932972698308042220564848572217602520789954381679571889728091393124433798337812953099194154212372309645283521414675550347130706080342981356872024560839422543987894036249848738069560291592521044509664,1037223935564546716229012379014439232629446802901472662926238846974361242020080611200999546881235852175643073667980569413352125646946027555696927997522401033003054489572595623121074541672328202621752,39797941584980518770282347613405649886053444998381533391973041687456004912399604282757578550577203563011786537963494915110636400257801165354897605414683434119145787990506464298630192601715088026800,1464136139283926866623376474750848646071515846225869010330135067467343474857694649129354431245077808071693451240997295150430957244576140492266907128517916515882315690510500070228398569331507683120,51615457268802760927169531312555942686045495756319849376668717214334273432528373891543448752574788027975270085173635571752969072102851862746433605454841173331197826656323613033521859322937266280,1742523426930145623124496341202769705746798577116517438414704898527511878847409243037407301626091305742457282953012512810417672347940862973220779212995416643108716270655098736606833951220907880,56296034441331706987777160797282895810399319607504811455974961383312504555854958020930434799404111148116387412631588756420450475576249685910086449245334002750213944772420982099947692494073040,1739209992817108544781868425205423978117572911227721824221332337380663258144836591809534884328247671779935158410290760912984410801300163650978237750806294838746340749431263071229555663092000,51339164345805153230699977173619775057905278411452373269623542190209767334539465103410157698069712055320928427157185314911583775161739879836465964193472743377926966500731475894517498221000,1446725209023094865407386839930520200346895167709582314423688829043450874030764389167696205695963480327482532927612827095807658258552416248905628047674826412807599943643402934736763023800,38882069991876537211845124873793596520233855063454989957036895910221455495580418803390653929244503698913085738494269401486159592317731235477297402866953070941153303681357293283301468000,995609193623330503934471440652155224272160788199700731222246449150791599950981426953293663122961622560192530777167868927143640298714299601052310928234158573240842243387464551780058000,24261387117962896157072860664621315979163036935275921500371386251590937323857631735389172003626869778641459205597626698996407301295988155726488221482625918721501693296315242552785000,561949506605931533015510935802838053511124203793874068306376467361793554625432636178431771800902532461893256071833811251344456742077981506397817031219474006399810871076754377595000,12355305205399583645542050704188059345361039806502102327392407459292499762391410472527266770493847621866636833538323483987630165392123378725456146770744945591034393879649383550000,257483816709364578459508798079224790378590088352940777009676447899304560548481675354475809127969875375022076755703383249214409858225915568534682685961465560527771174800523300000,5077991410948394773768398829619856858434758707470664569977701777699610592242174596958871481907789840518534863172807322136831338571052240323638555223543606001380573052904125000,94605528435454087610060736102774902594792387441833639856860286638667493279402958065296068133418757039676358596166997895278333918562086601934418273653537668106556536543750000,1661815943674550424306671857080598895839454993187473365375595264419168342504803322376778065399115110213432545694351223028425280661458659698918271905990207490632659143750000,27463867654279340383668355838413139708376986693092930801028192638611802407638974355105730598477706565258822559296570556558010885938175523092065208600687644000511812500000,426011282846082724897194687077884538488191368717423330039255076541069298351646384819793168564649232970476307982163679453822896119359380312180521937519734645489718750000,6186011767255847935739638579523600421547062057603802807165833995625027839408633531841943219895821278679649228588558783133280819921607849962930907511447629455312500000,83838101067064387937865186106674776584495584658446975240052085804034052292509143178701940967952416971698451503169410324999627089325782177915482147667793482812500000,1056963882107032038985858569486358962409159407439923388465755955966313692395529179134106837093252111222024767977838249767023381392843035554662606170471312500000000,12348621568140334654287595296489449780599064125368029624386274169146226284322017088488029280363100700996089777414592659293876559730103474328277891165546875000000,133116656939738640240940583225049087343296272856984998049674241644266995400023055208357973343794707809960258359954129682754401652005850407071810607031250000000,1317437512314200060838184122141691026121818172841950572808321628386729778282738917782093499973368168662619938403141726259364147764221450509970546875000000000,11900977624269385147254230001470191542234484841064884896559803562071629153731712236595855489458028867756732098288161221295698363788923849747500000000000000,97456690196597610345141928640419378049133309300336313316929317685697707953722342411707453109105062601255745768220758636956324677720224227929687500000000,717562955186167187401297893153402250011875296299436675857539915381978095385554975322905386042645408048824381036851777641376278115345113281250000000000,4703369973708073792919173952656454302986556250412803849728482341821846647758256830826787690446981780521065465381218277299532999483183593750000000000,27108750414808224723440499052604404553976533372636368638475976806201280916945769432017788278613296182008346786279256060553011629785156250000000000,135259062351932296663082539366132969699199227958531128565172961655701510678363594550194775682029120048729818024102903712670858398437500000000000,572359500170504180972594659554321365130714246438183932067101964855620850765779494256696746009260927292710414492200039787539062500000000000000,1997219810144107889990477071601206360917666386969312212389308016782259282340865269370417397118682719585720253833929958593750000000000000000,5517610750164700590312545390390578686305956059996073822889590802694103130893097503889441168170245341201956016840953125000000000000000000,11315079468547677504878756386750210883428807581795226581290311052795156355928503354148310784603248088381562291640625000000000000000000,15312079266219062830324946894967004722220388140523737865957147438027983210373306798745619494143654914422375000000000000000000000000,10256106439798239663621414669305799294521540439251875543618652756537269920281040100345187859568983935812500000000000000000000000]
private def coeff14 : List ℤ := [-22312440797106885711806748226962360193410051439344338704046930754588791804263649721642927306490593688553676941551934299630082303368272658337254415144743904120655284558782431847163036062562811132504432825967677810816614401419888229882087342080000000,-189785683084609680411773020307321871403657780032906751826573154464435950413151526702199437413605840450756103721744864643452635261018754471281116293569138462856098614168145299080272628214836075177978454771291593413015851673721213144264337260544000000,-795027748877587481210482857350813279066264045754531636826522965463964594761252223018772728357627276463166454973874965951713520942679287406888464200949783253074642978584890368749825257410972176241244481510514619970585546608713478375744144303718400000,-2183998637348104559684983042986422904850123951329352106949759910346331940293263292404758720995816708855886831618951278260572288750195674704613961397586006726058424822086999229809861394234882064520782647378715117587963034869661460860557653274787840000,-4422772837967441957689930826678875397991987536838980216981182395385478292943990326782426405013216066200693388028258658838893506124810887350600839414160746930061105167440091025090199102949594267026546826862529395983240472224877376606250765106806784000,-7039693369829650945433139322976133397953967309807705496501038156759520541307867186981018392777820457337868548530986875903828222742526210103274240249500630265163663924555486235603074954947439748187409987360141401771911437596393848006614944325409177600,-9171668994837153795571254110694989876043414525361858059341439801048207050325617027382086061390110482664010620848637550048566438302659613217733257921204265296786102114864846378569682457713910800834683820692600676054145459118949944752013443298492416000,-10058381428195040177785982602551626579682813347937052730695265500461679847739132491280451710041061729687479962185515013231536569059880242114934241662322173744615393405745248123169524400492267349870459117871892774579312810730451611501896686128133570560,-9476641432683214188546290189560895292980148685427529134141449927464297188824507976575303865226826886256763479404845284303243459919462695392165327487365925922838843642972610047724962194752568247592415236020136338632346515889654563141673019925698969600,-7790041049894133840877784101306137424534706057244926032605436461539004035722384887153504089839627712732555173274369594136925524701966327693073807498064518521259266703197397217994396798274921765916207488701181385981060330185205366237731469204371013632,-5654524814275862702374203437313096871003044995292341713592851132401193143929258309992449496886426472388587292337393945230726144805797623844713634271238196839218303147350029839452301373964842964456157015271408730561986336839120514604585913048729911296,-3658699213835073480783999955239018527971959414899724488161869724066225038075898313669455748073177996479276975785090768847665589602128325877423509909868955649210088717330172049841564415785366356587446188941784022722734889164561108605552767843518382080,-2126019332334452961682967598806117451127016465263418077859925795546356233976078605023105230017838625017740429451103418383447435550035711254034513405327274146981279775524983136733339394989169128995040536323920257629049691136581968573953960624133242880,-1115912704931867811428347417743693278300657989353343820622058209679547793280205199385046288040656951924232259579360581850592139789021191885273336707804256117210283657760696425895692928038309515226481796053813805232854307458254614777144912168376860672,-531344605126645252430500937917282905845544429855496553277582014010526110031961113221202060322148683680484986809167766267419765880687097318879242815189391240099701342816958260746283574958867872770511336320441246811656277198532188316714402863862775808,-230152406595023575766615509198870080795108175375840453786996963548306703992688847502433512697410453301073427485435657371087459052814463245027686629074440812741762922825807270793155772059360840806671363162730985404031053614175261682575411660764217344,-90786916499702975821408434172095018330954938750735993280120335295125848059462410860117006348507405555043069010543116273638534607318919460029436980455719648927574655357698820385557720385376177028128590111854455775414162494527492188494849555822542848,-32577463503339602498776934706163576599478750346427343111642904832285724216809414819944622813300942177538756560771022971827001103136031801540485774623350064615625016721498738501526596572620656072372954457664531746821291548370999665960388788769259520,-10586783880894988053644313946042363146201874111583130684416935675140539132225158236840592076873611223186756662234054992900837788720322400429319069744398405375975305145620425059809838844316976648111594867996327424332069153891316672639647622105137152,-3083585270379590650189652517098311954993247434983273413617449704351536713678924908623469708120192103641524745925567397975320993775460444188556885266981691343913270933492479833327303097112682360861822555112923017366059021317664048201610384870735872,-786733403232848871600022208104425644157880290596624831161286277512015296076846225603450802687996796183006159366805604745553024884450364057507527766304493088971336690360913785829482882031207168445100124395200699620409687121722016148191847645184000,-166094505563209222485978127370502293949320291020089213785628138748950477496793086259497770242718029988671270217177820372990245044042550220645078206078699565489790613893949603834558199832710530318831912373154593549062480138774159428565221458837504,-23752624040569974807054660541531379662927025183702992902550015015851222990003532003300808472528226825871625771208988457512047446681505318481067604067608657185468192130635317231564512672012986960938093591985003549736109207655778145230704399613952,885410517651555332344544136277018556642955590989806379171189865203298123452747841220537094842479431688856462734260805565803099566163036345717309822300801615768301772486201028879843238242161708305176608042561389331140627259391021308871348060160,2341543167435853456766392003275756089589737472991647533262514804192846312374886422258324395577495607424243802103755962520513282981177371465086723994618807119358707570764582803084899637671302166643755933276226669004439790549791946046874407927808,1145955383349435262529925267589647778174327100500578479265228770355663505809862861452732075753181993776746960192434931745444980711545033977532830636960356590390158415976816490789833349285274768755031119752874558766027205557217735320450047672320,413340653441122662615490067153787752871525390436140720072603027565261576252874262968053074359709362845176357310844281715728182464323821781736620810397151847228008426909056482771452382832283205147775731941261896660378222669428266227185805164544,127118188909772224010018629728368607770018048862491545390398333229911098598252827557422758514220346699162758942123673641005320358442861075723985223031728459718503790877006496388159345375118011147606314562682884112575056367796812966625605189632,35012996497082668555992301257014245448616183468865791858933180943363836934749556408589770048322243225737117916967939524051781952838268811798895203596702785898196693362572101460164829717561526534797436298985513388536425093926887487871563661312,8838890879600500473617091275845860165424044839236376916514962316619256824420128489293857065161667566576824080595777040465501306474570287436123238572083049458845189460428836234848200522449114354603089652414609038345527828978138355136292388864,2071750572800466651718580568195561239433613232548411430230726075403261436614607328954536035687682322832524826814967373807384813318906934893485377681122395356538110515417607226975729187125610161226677325734008346102926095259259065300963360768,454558679462609256318679962547296721906358604553479162187663747956929961748791867940447743494544859057310901026239713145701945715012579350190636003606233358090659809310903761670796102747023329842012483996962744300360450357977241863614742528,93880316605405909235688919455096734210258966753333263748315340543073998630107525055630911846372321693640964553344610107375475136667551257755233267981900641542199891375767454881895132392221498822799126215560353441253849886931958744325627904,18325114433423958778870810367044128105653698397664043525615176683428612222449008512614225247882515768541102187704737334056316897303198833588526906266439796548462617448488269829454295961099637107178837050879220503742635378826462198531514368,3391096841152428252179701989575113362834349389223947685366774571119969658985207364625496419011014932281605599600581292892932135073918987667371648645768037532868715968693455579387276258030777861349080299003757677379341410992401324753627136,596355686105347351525983059322396420524351536946350255388917399794987754656268209300118614816192989265199053541666463455308354266312136711107935379350343338130673556957119486576484977264848911244232106088392555553080260631091168802500608,99860307506755708742766306052885938895281530534879568164603182552466449870177351737665505215938205122230203845967263873958609002975159675674947330047983357994773363439648997966368798824799186410369508415664259670809288912916315367716352,15948037820331480674011977802440446243929510369008220151959254890565607080350448476587613793770515366003925667213538841624509779756539128710013388104687117757536854859329532244090527545650507161156999579514172735369948989824968109845760,2432440024878920101651502829989250561246909693661289321370742938047771042237830544683469168938065884613315360052645687266812902431343198230087581353276740004371311075477018011792085240007560878816534825730812438705555888723369731718528,354735686851020815486381862517461192328312293698924990624345624273383268525748026847562207002628863379577705982317568469435470072792345241735647379586589547340002242888502595937460877519809466311297718930077146495415764285456487458912,49514649210695449807857306040964410233959884934688857332518512656899191771509045941871094250213204783628997634536383031449961955645466695411352759056937414379516998554567589833870466119371096264982683633631083936146995440066933571792,6620797382616360106711774860814367705445096500776403474158168189698060792993960192680521578118587057597537992189397635886935169831873625929901278857199092941214138859032620318958160083162942246333366844611680736812752132470086217872,848729142597802472763946285891256046774958621079531899009732807731456267100524825447072146542029073755554166785397514356966084626877202601107755491265053661474474345878694319577309814905966493656682997552624314916150592780810664664,104376919117859121831236151650764815935423192657198645218377979691919305322269504479533457332663646949015009646501535408486040808182787436441035924750880882662663261289188116900446321885140734523431985991492837512383556039798439026,12321852258872235136100519258576043156480052244787690522070652079851411617875881334098268559151405389270652237021852742417364710362040025466344870477707386022075215873476592403166088514017821869935585295418889958209473889184308985,1397053018078809016809378336893392484398021345909696687970633561062289395029461683857441085548891019041198201144447785898298250881058200189665520320722453038356991953695143047193008614526907272755009545495941520702269745788945217,152200934232082928658077038291624504540744542220811490772746126406944750384169773717438428238656573371003463629590290867531489116984830104986348047482003213746571211137105745266356379350870156407590823303551147715856593204772638,15939223250996872002885366866023552209156212431528028252687282204094453813365615885075785763296211885635452051833612168043676112390046661562239379380007423311053198871014653634995036611349544819869136593398820436518636374439976,1605159380924878130750292724629542738755539884021311072577232347774094150849304744374045563741587295449042597703454127099335019777257980463289350453719587030378312613757894318638380033091492717184761790621068087986433346090879,155491201119241302998494471877942208102658396612115314058969525906396369695130711470009449345926759833255896206998477784104545075831575609123276051823237639800396215913790620267147975808663388202220032133017603673940733446365,14492616564337511059468133617798282601168935311688193902862406936922565575032682467324422224485622898015208502019858216460294542542904988127681569262444785122627398504488025899069811828113189332483050235927014379895238591406,1299990637343347605927247650515336412397716671944368802920565323534357573234786984883124069335535758210284523258396278943548010000783693702178484231420153372670140753687034468837325827561277672605221746313548055069437748668,112245427723185688978913450141999537972104386353003175535415082562013092308218278738242562752747007107677927470392855981757192263532900817739354295020730314752836685369521774620883920677201762805276356893978126339115895733,9330372793226550030102191398024031677354083401967514113889662152773923554529235963082615475489105292320426302280387696681061934591720560100930250538207751932453350016272344299832116737874090947768337129387076884785055349,746763619563985719081423718117654387131272313048863897396196133152851650104732343633846007129795128516870495788599566915252030979008906128924380503849395210670516023617024417097061658447122833299397168225292119863402838,57551766217895817068612743919793701628405023234727515686495297254174500280909026422630440661572729371605489731325101357118185796167163194485990670576749825161918822071984554618977088906982100250670041140450807307818040,4271192363189943604641664484033104250119050420110707865978252464279956366900208747153580734052298746207994646012503818281332849504650444188446329450315835066409121151019377996819277879819853174900983943508098633881277,305256328637333805299707954048696448386697768224104115681026896158831102155044450970846614356643819931379251674316564357587560985912734513278506005844360629677180938047358784928986927624624704009852061343772694129619,21008844544216917955699057620268796910528581508092835574643870916515432360690817861152522534973988420182985938613002746489774672572736077341640574601089805651329278431393733150495554968200213011184217266425635018270,1392340561990226846235660552919100150762913810570054341662690210737442557833475871209895774332319152391924016935797312385890970757973706387570409703330994100400297187722736192065403038505061096105986864504448408954,88851673646209192229475423654634473926185786298473347462362125497656900115000989877560693048111133974339289188682187973111407777236792664821467583511892682935619390525988163211436652614219745313206666190207169144,5459096974335629810794824089327032029436216258491537256385120791473717481384625627291092159604023529122861442432790064647068016115242688410541115783925501615905610756806463898249662804197936443850876196072175396,322891427821349487180031085888065495270218585788451754751619427533235828300615513140706924230102419576307047084654411255779379227906612470288631786267256397058983734317471266687474274764870426796419117721218484,18382532476097251091480765003894677568104741601056081255242654736318127920175179744216881327234071542518431973741842364730138677898884648960959607645733537767132822418964967449509195598848466410497812939249708,1007133229269281950445211230488550804802950912829450106464957613661054032514353430146985035100662978214672638939427552973486474454503723373492783383878802441435879348900651976757074430049811671575567084668358,53089388870308316625484566920611407146895611500846427789411965620166634291782029377502415130990150641625892299138633697896879544680370609013079543859680765743160723008546184020791095575208211067135946554402,2691911340831070068641448426858749797273532234158935623438360038005209716122785039837112163388317101930566996167388475241404046715897127970382833710847023197208041542364006235078093743387620017277463769564,131257825625012560350413670703191561558060488972359114228811586940624493593420701428118988456904876364171672156871738985578058634005234667504016527476951750315475095100928932717189071128547631995734336216,6152704370755630793700730898802624469076578558108513280907986763322920971283663545428148983380303247906850685855669643799768298745318834023148774231206404117321005664887930718554045513045731690036879210,277161868372794753163349062986634787500912232251669549075904310879894696997261172293142685702571764669995410763137460233721019043337980856718331994739537612033790745189951426407547684137415916647890842,11993952489710678863642511723463563760761850949635163341735472208773780045072013706744776531450989918592059725848505314490337392281343397660998525610643483358613877580593900106001054818985093034166588,498392281287897074610711916144170124707450832460957546799498979121529120226875333138356217984091960879397276477932950169710459928825263173467765041285848377313731049437514742389748606859197103447488,19877521588883870015395979452351333631435701541972734071009362946754378210058430920351947501683458192892926408012119224589759002528482365166626970129941668015695565876258082730273514072076596792474,760534688848037429918103467553468068219027024919928316288562265626244156849139638318964039045249437672710557478901361058630337200656590793168997141745925964563223614736471235680240948216094036374,27900156838521258134985402281575230298628024873813767720266071902032346881449545038158065140097133016992331127032561235194181484952315756542026172174982012608899227621028229770401365034797952900,980775993380762055637947800606856238158810203909815571386446189689264621754764964196517164635307412302369940516421943911198264450244433373585896262632505324663356811933328217408030564734335990,33016549484813025559074053038238978434085080087926893483147870711472773640267998746486069063581174905657894637484412297552784854981429975066348729159558474547379898055914301277544568277658025,1063633668161728069571136940509681282970174774997251066458112084476818805067043626211715106593875413054004905728885730061819969474606411477459784869763347813574895030791938723338742277294105,32766177284778447461365896288260453298301137879271217263698147576899959267991954119576710800439509054827416040279050803999671851482478389368897240761127023448812171907930376489388189144630,964451456086665685655581693301473540609394801193324077946979672591613524134291545678434411040414581453575783467805537530235894950565877883112843993876210111841254838428694261204718677200,27100285788394708073863663291579123343462126939986230767424745859274968101824232249751747811380308143289553822978883603334832576656158095014467299409358033803612363465329652481490724075,726259710271883911537276912085785652229653987246682455068702045446746244716572266879997957430468483007032776408458437329051467332544795728383804898170303354150279152665145839812035825,18543206263524707353455224134517110272194174530522768977099603813358193899854456700149037972500559416633727510009705357242757138489544310188568138797690882813629261136449842852213750,450571399557967452287143818321860506463133630298417153862302967645221279621860773654224308902490631717845110332982518691170855454664943564193649047701883835430000108638675444451500,10406295764404642865133723838445565048957339152567613391931084493072163835520189434118309065775369435852080971709739546488197489860018773604061411498456058369783559002470236980625,228140377469277843180337874699950815874310967969930896284122937908335849430522194020556737028617122439595677484597032520567813442153856512174783511528091063929370874573089930625,4740754570611234468360850545791017214517940227146569658751301252466582453426982869057497434761519927605473097238801608001329808407797076779305211026258784003668580920814168750,93226102338826655556413748549292528109697320898224685952690724228361557575907110331344099676510778631135345325296492991623998010060074885274217281895908653430896717917925000,1731846577873571692690764896738714143179292902575739218250414403768858980785403928451075980285101506162424250621675685301298823400597622300266751642904544821959322187515625,30333504748165648409748037530968678927171041165506457653264856060569144384850863884649286507542148839375976499108902192856839641516238711462013290134931438361154266484375,499859223374816080653982808321249657234026318609544703672122859317573719118774015707800980593897673213285573999830854611525833057527182141400485540940369807162527343750,7731311382575221281858710106646266255411941483201095984124191270939382284828529704983627051179701162277122242169861211205814370538208027277630750026873069543324218750,111940876928354982810524209590739814730722408047005499975932022576249385683846147146718738561321129824421083914351491155393070484644595592092279819861098945558593750,1512743459878050032633147697353104678879380877219850216980899527983013727705682141213776186436612596835379116976653533226182976164250847255155571074077530332031250,19016474946841643594564049521545114452627994388082039462442269575274554161664099108911577072683072488965128762760244257103000491267786050952288237595038671875000,221531066173997214840860028233908314414724421670564732481529370354387413592759779155750494579941388109866290381676064557474129510384526457217597247467773437500,2381196614074764257510386427834365203103073394291759440969836868219653089744371957377574367112990313023483126401634427807580859284536856825686667421875000000,23498499258174754524988963196903170562278606015392150586272763300795874741386535128174722273586847843808532588331988850655863561201154751693452343750000000,211660917762515752316758293114086116421469579479321261448217062079067822086474338534156693215145970668794549919115121279266405220002047700277343750000000,1728297302181239148990543020925950982383410334339206259232847880546556673596664539413766229711068103496351894063842680784089351076865851538085937500000,12688682155471664862993175414151764195262420965658253773648583747180181117366565276567286037438669314296977859806998647365346782508529272460937500000,82930914398343412229245223926201069747751326277490105894133132143447238900194872948057684383211372780460434522237175059060812876346557617187500000,476616232992652055309700161644553720184776654143180432347516185866790235000761373578768646904680917875959030685636712422387475998535156250000000,2371259390468850794811287289721712591753179859762697139907275144972233937475263062432042163864612671526817800957125931004721185302734375000000,10005445046855769636246656631606363649260712685041289232333226457150439885599603299990131126133922969297815002619943385747070312500000000000,34813668219660146254416480953817827051596940569110026791464007311944477379140129148379613990499382136556216054378184189453125000000000000,95903196392894370996571082416390826546912583265249268327172799994862661785183049731342911588207458818935504702188476562500000000000000,196109910106677689786999160696531209386350993020254722998495019650211551185611712284950586259404723232907841429199218750000000000000,264629297398623352866654906587292368135689628628983761087586892838166753300898643844403308211138307993207851562500000000000000000,176746211586233127062436790719001951004426275435331704582643785874760640395333133913632905521576041969921875000000000000000000]
private def coeff15 : List ℤ := [48810069398181941294785474196984230183181168746715403115976041360349736552250609583164593888947925288792006003634294985885052166374896503273150029710042797668105912613923224608435097557516411100729427035827684719327317887019220601845841920000000,369037561544401149287469858403549423272228457259141817517501840620587759282180588870680659329972035343480089549018254662317157207077588240808993574988698206205115235486669739617045580201400849656131687697375490724480631598729967679867715584000000,1362911733504277758510445396065047342835529307276591149667525272807680362145290456065026117302459585808079694464622697621224022428489600039863601900484689567650948704509421405615557543215292088519835362218278157399189076772561232712168583987200000,3282999445608594799894730283944321466945490310857478820353046091892651068315360716359451394618071477463274077378049675214369322696970417202679023136261974217855053228116577432495647397913932954975319288088773018328004030226187366475075441131520000,5805681685638005949700052101938941612596183614926321964576465984708763247138000991772873642615467494151453651580314008285105154739957698344523116203998708229088655012951134703490473141170924905305544768761933000773587710061839546112275508101120000,8036533621898369784419579084731374604292702449739262999245217342917649780174920024353958299275380816379781999084847499759126320447169216718314012413216523781843849504036390239089264241410663470346820177279622097665776727812397569760836797123788800,9057773489385131901757904282754855488150847824345485385614942162879973487487227781469538404927581068221300887248951990669903894160261862320398723929221715948845831386970948320988883045804311823160780546729525025178811227638421699578567112156774400,8525689504893743242918374873065722625784969059086229926847463556245838402124436784700803623589426044153284175127019455841040056376194071860447839260790402854749918296009791888887640947921047028186474131856014256034461237060423547125690606079180800,6808468652424158224454799357790221007876185628511246467476619839879771848587168728042963230954698047842192757093109142246555474005741131857884243621351055592953721468549018127910711777615083628872491902617968081538102610078684305318228718581186560,4647746117780116267886736921624334857566877792014895466566599725047833567064723149774698410479767479547753570348038862567889779881409711639851778124848223107308294375793921768396740842058917808583808600266681505136047746066130121154975586303606784,2705845411859804032038924583990899073464172724130065793403959801520699794766388088032031496559176020279686752838376128886436430722545005741189420394564980611780644036702568725550846427778654073848663881141032651913170194929025678272974628132487168,1317806447347135982717962693382325413645532295305304001343041201957347904989812786770338412795490977061249922203718954312362230712342256104277759530290851811786059005747791656787266947804709884055907805526841266706450170778680071359998933390589952,503947409282152405547914281143059754674605888429828664755603347168706325601200355901836269304286579672240451351540163241515086180617408807915362301798416683380218167563879639139812813567422917587500294279156032600319537253318771908519842944122880,115504885334564768682167469042008442941193602154825416386142518512421312937516038430363105458437562046910771705762153375940934688374338882251822922555988202816620433799139016302915016691963205258051069779633676339299749557979971922081885462724608,-25356595566898474394789865064871611798020586400131696327953978574629130633022434688843968710784866030443571178921101136476437419322575163617616404135315327893710291776624075272101090418732139943145505813259955459779305561186767049210649760497664,-52228250443572025791485953072375428268898664925885248243716140855490210525342576937448919512570132415306309272700371131625524339326472824560255871281677689199507626201654489773295344630536070198189772882579775594545466908388760412450053939003392,-40822908221655806840816339874624194760908235291084432584819409264613784058834444291955245413061292084970962570303548190587087074074089402636901588549328763729807114601276559997430739785834424325876343742774452877310361225652114146766886606471168,-24150031227208141088307743285900919814257073967749616654823590058155699582625779898253257052991639402650750318431283859764362877195520971185937490999014106173038537988738841889374182468922763622658784628271596936333057077524965333254280474263552,-12147327129383982937290171648674284141122088246230192914104952207710979665332318384028961449541435364065651475515871072136811368059486480425811755058218638516904636292654775986339324818332664537840401682587755009541780138770454141058321127309312,-5425798500782193790299381021441302519892385348144043545941324866862498647134549486964780286187319217752011835714740047793523186875275827597669093523100675198082095584977961215962457792322801164957023784896548995796299217175043278746777695551488,-2199455501951376904949562220472930549780690813874291617283701461019657292115225174317423261242841893056682957108029649839952336789796059267160622558162563395260660198088230218153198129209890263928206888592880737130441339886820528216138491887616,-819640395715538324669969300648272607447451870577319894521795494837465538356417171264493601941303226500554900133195136740088051240109370920912348659205593539416211402805879537984020178885331691863470496951517070826455866296872468891900139536384,-283187346728427633227471468570303718482584083424975322996799132850141720461902256017329933819851491304330725074341784904824445395167919601308589120328645990408375769846684914361529497701428467466032919177508609442258702454229741315912674312192,-91262343788062733690064969350682300781645141124873395449929988664678960063878489728940587483273021483247084420296727782068291438755093273606444130476411076090320721986462652804713858318084509836739647406050181376183523088638362224812536365056,-27558450435578652960597441506367748529519745774004201261173561613977392517362310793784167124806300404666998455820739558299480438188129457498966545348106244378568230362952874086093030663143034925561027895651440621886697726063481294343293894656,-7825625100031772149069820862152348490205456936871039395739186002969555963856547988717668539486134819871768567849233278247754561753452350388033945120889619757266244845228980276269779995931782436451854180563961964923609619628301243102354079744,-2095794472638032474880941338027700636568988222570873806878413970624426651915264512428397350006030712600471951802106685889101137980287987266403118816850501935333766095519244060544566946709560583216954607317544588010948611309254720605823369216,-530637658895180004610157105658540252224739983807655055486186296215771234742190866335769499260171661957649057931772788939062271175867835547856931647603461483770819317177892745476577111840139183822514560559353803881739280909460714006599237632,-127281228658427134265300805286784631855453009442539137114967090154347048220194575636435179994467043500000223357141690859638310890884871212458730026235854105995581050874760594031166072053991453885935294302098458193391717277484335761062756352,-28974999189127215304451101099249958248008662309186787572995643278545700442194656861141010975162038547682158884513863982280553924191068328195775028407820784170465681511420515816986329682760043704529323198593485004338104235098726642187337728,-6269817795892146258626635136574081335578325725100997990256009635412368624684627999575882957093051598640217014844590544223363832302515430218283068781947244105285288788480384308606003943109799175714291520883790527305267785816736861632708608,-1291398557017561370474082367054569162992899270919062419135593856115042303324237429956543837000926207103691612442916641802729101406660773506111171892680140429328457617395730181235869482298534765646089513757689331876121793532013751333056512,-253499001203096613003481399867079998821917482468399284312824625796811774560888705304070421866021662969219193967052489526958111952144858989921796496131303640680389647102656257866283914244217945473740912849660745613813955761090212976551936,-47477168210908162157732616991305943953078286164213488582108218693153769825442657351858398004888810043131933454844743179460892482583162682334626763202217726192149165898840131811957931908163336136984606468914659654301941342107721272650752,-8492217657542299709000870233914535344237020960176020830073198395556436880994344028269965153419968781736236545310579609133718253874376874589281473375656483874676029804139884101388144005095570034133708985802513557598684906241579180695552,-1452043422249109004534697340539919632194422063436040584739247015640896314560206448479909938361587548650334213236716406485710752232449096406154611355311266264662303810461848152446672280931476159456732795506576453398151227169765748146432,-237530213010793090402425124493902989675339773692961718868292873163997097915600222640598616673879520014536296124135939365566023579165139373295569152788101583389713419501836451568744062985108485872964730282471605388232229684683095359360,-37201941347702265712378770884210681779778196701041680409289179741984798433046770872253996612662907209155536047657706187979761545650870798728553318968537202220782312809297734047325096713094531091327899196668974909523648224757797826048,-5582361478700866458795719706361795823307092385802471773201391768697716844844336186700957491057271581190274830590284011907060449620645836242953913198833897095676025293264433576149943088641652577042142739290869780431560079807121919168,-803060236342872187267430857851034810085373845143948625691788719535983337101416568193677464453123032874680416765453043778056412773380428595925539604313971031819632681081879874633893270565267644321811159412358692010422968073430486792,-110816562649820009895937700234581636830869429614136604512364459289983879120011482870724859398441026271324800600853295850544201824760852686099389590297658981098388097512277110145877817137031326416155026943204753581718919072534796172,-14676228319127875892394334253406643908749306543195436241323318567813388148127601950199351326815022205678850012527779008391949725879824253900772787009058318145332962531212945163280073116065164728102529296911111995014133800207097722,-1866311915956884000546615665008612197477672808889070838286910913113150944545909781820876043729555849806445822491039195445304449673321222798946705047147915239541304395723138382516557984472496962154969789386011373649568184680058731,-227982776534852000010623857297356126500132144104907027023849679777129767143737518933955341147945584116777874033189123152606508432637276992553246696291573561270992030276543896237972541576171593253467383437258080406633509098686537,-26763225001128579697155770037124897306392805524521284443726762003322160650665923421740958687690203126869123974346041768320943881573761262737500069272300198934120743700003302485513849467301745313718843960596895917163896930953184,-3020282333356554191048210475466004428703931349555641652179553722684287349331101367147880744965135395200234276867507763974648270655346810810808198252676032484672610608248527134062491599636091462824036268390985971681049565490560,-327768981503635014084156104891093281960506032856890741473653404885526965070309852165187407845722226783567690951992215786395975151930457552731248215793976688616169130509517024683270234956311422905806099392824245565740541735475,-34215516068982487074396626014723950084473654207690388422886633028621500876476597341226309630221889285171466509282895308467064511717325048338995421323626608157683423072399294565699906190908309228916016785878417140040607520069,-3436551509825224379108320084766877105372133316028022664877298046519572734209295013503475436421651740836071966660443934434040636248905626226119971252718180847233592609040466140569866099101493003839093978534431683068358992502,-332172107623469258703193107338698629166073201020697810302978774136890691130377324062094790184058113477141171642903108612651483076101139201954881834267383615271384426592867554751870299179260155056998529023810530208349961442,-30904872199219967505588622159633868513386504265585354402272244602372344611345494247944531057005930011923004556626711246205619791902721273137527088565700529351602040130794005867855420964288954279218380378551718180925333859,-2768117420172986088482292448533233217672633301951984776794843257497730732144295530537003183494700266760659061060689146968898813107733056460050803046044577142529546870206870728459310174141582514897059533680806303527119033,-238722741961296166733941017515247013816668522972499194134446459957290646341754950839273830909638698759070008032464642804876564910156151603890815595215007979224499103265267803237487059777138925739019995803265706016588484,-19824431285796878841528098362650520014290714049883439624898895699277922665539075476328031463582879043630002278427821048025424441492161800919338655334296157484751562564316550260369190135122037309748441561665753730503388,-1585402205663089136877483893630936577653007255877959362595547209078324374944200185200659368932200334647404342270946117291015323615214813032855552522191139006170540109938158548882791936502123726955272520611386317678313,-122104716785726558001036791932430649117717376960250438031433412069046382663205385236279942327098493039097958501202576196057115746733870745088301824985844252163440259452389379715632013638567238833408698879429006435351,-9057131127003884132004795378328309715144221317794596653619759037004309221055833219484250415495100663857032371776955875232323663843477682967496109671449959346204999115135839679321908860639822531058328386614177392954,-647013930893460317912472908774938323164034934258100311510787404049932063377988157370544273838588695330130253167491117667898000075046059710763186458495057921775256675437397657568888078211991412774660991093170955404,-44513268307428917474122300187751796034062656946120386542194393416579567261592824191594693455614388831827858267336129057882783831201231171575744694374933158866528472730984393390989170206495225866385929385668949524,-2949136575755183241410389426472146452571629268849141419759964613103499445570653889999462092933665975306468446318471876152997351852281096811393701726572073177056248900681493308383622427551937857361071023023027020,-188146009173048021083770915985409846200378359073246373170689236977208805399496746328894133360981604001805866209743038888213666223904683648632840690607026013114719996292851270919391827484377958947438993174613504,-11556954668194498141950612866840531070858511985673490195011668400813947211306583471320536337227886861387077072825157330764405009967942982054382273040378651917768867688986832400086718910031430312742866215941768,-683410817340721729818240591204982722073377007602457083532834645769935092221791832507991753162390474812500505724735606353298689483825197965609833096014561134548098701548528798044173477988273712484750201478366,-38899148574565278764733991803942192622122244961095917221513270812517321923911073494212461895429092365568572414507528484570110615241418339647478671980082977919608644372192847938778434010395741292190796688042,-2130765483367694140913218113925690581847916964867516690675923902232771048053462004450553686400711471023442860681802516083644721004025662332261238869309777123076204872341137969890772074576109407633359873132,-112298365595934255931208614321536911632792123409663603340108582698922773819332072216763872695306127317014325836018043680322363094874700981180948277199308308849167956552002284746736257334385580282009836020,-5693055106421859707466689572825208030149619457809210953883856759928559531262731152888298218714889993684804307885394277619991876371808330306046964430099659491619050666978594089188431949518781927162099398,-277542845390681074263516583070353922604780483514734125515330679954826867701062553690271342452299397165690647090407324940825662417743754451227120664289984293421214376138152422517455968384337085514629394,-13007444306425995210696864006854947275046077355069790097384566320483837808484508470557554247193801122943106488606881787434842508153981735837731619736563223046453480448554487740620957627686273624608728,-585843032942235985478025648199612051795740886106437707673359263665121099275042290236124122856261331471313518900417788309053935930169814616332968215868437802185808025214536428590804575737669562130248,-25347362772085109106463159781721699041392683879070211787777254689284457028147659075251155779525874103394783171320323940449013176949174009356824708348464308924413432875083996000110482425948767863810,-1053089767038454982766146958847536763348576979351992566415087566774537391021610018813880529876652190052711861494514099379593306310551711296191006709685167819941588502579938754731900474687559307302,-41993409731955016799053815060336158217691193434151038401147291683446178888002635884576968468009581465424552892611169370376687112870152064938800913859578137049007326736831694373487330064218906832,-1606438896003180224053055029502297407313821546304869367534975958436312519032366736059296896640267878781388537905583761080853747721837633937530891634598141416668496580827350282867561865592765442,-58922319175221640315260726861885012776626598604679822299293791710346633938992284007839436931818373502128383639518550330276838171414925251171027065089066602754603739987487260587021878566604915,-2070966109783526622728744927703503863149661956752963024832345956818138761464982540971662982255914634282485537831310450904463551297474522005777003258599484680814878214469699226127007154829025,-69705493035848789430407782496369636878270724814270263421394502759655013769426039287614515501669466732556010704751631362735010282217944583356742820873284604065190008727816649158736782843760,-2245235360694626122200774709589497705316640700825398499333272112332183133889876738758173416119400494925652930687208315052564879884487401313492715146279190163589802057875356662980357060640,-69156411665499147674250837762289974869550779329505678555991648786287450718162995868236190887031379733299642276509544819388233523553409782934358222781119370536074820948389017827666167215,-2035290101607474541393966627123254099828067048578329627200184827140824491306109014645089238592500783339109376021650511956777610785704430141380587580026851368636644565141352967129658425,-57182271374817616419669048497083428464915186005605331375243662453861473221306772771548399154497251221761205778542884851462085464121329957592537163718721140003223647566392853578120350,-1532227339962431750072000849925709234852191790881195251643209262323416613872808041028089955921401389363921412066686512864705936780294068559413057780410716359049535091912936090715850,-39116653300922280284503164878873759520585023072974827292807142076432532682390252163311586609099730563472396146036531692943752592015643925149529163199222329348113361265187442198375,-950358865650478445146730981595286633304860599761783437948575386600192493189551583305256240032053881051816865138701046886448929286154339647441906453779119928066050766633421265125,-21946660305135591318253205858252830787756792947205494807362138567229035169349501620047867326331317199753522041276892447208198979714687576428617797042721699742777657538772682500,-481086665433957878394443960333811785571790414824786769952137418392940367652189840180373559010879234392719966798848602694265474659892474213835332008602140240694771782949157500,-9995800346898267818722368602579918519739465773979279129835522854161818732226837394687058029249685690130388271244652481661489063282841356716053096145763236814852141675353125,-196542274930466840184748712893615019969422757213629882945082416458509656730745983619508907109085559357756979704216330509219756563615884838332647682911952305555107226696875,-3650689831488830074477771376912886643386516733670989278288700689710670519557677536155644710757797829735200253643283661972971330745227214201432566258322983819139648406250,-63934187741545399782587285780403605900260328032710371979804576898127166644680202724797938122388885694935376052013541766543891008472933341329843775674492507387681875000,-1053417399683550715805369858953338198240349647515100912703091878751601764966597982053029511674763948912281272378850204993802077062992192750529853933669066171886718750,-16290878507551477223370006306832869225595332336789424728141677765347981802772777233012075360925188383604587070787136758744569303289085489730887557016027280472656250,-235838165562511853655047824878337272271805944326496444072125971113647547768674596306465976809005442322057059837084495304335909856647968346466120905999271656250000,-3186539471472582414576870363073961598434932530572788919686066579522557707598896318672625469235595788466157401859094479838447733716395486352402219167302421875000,-40050353373477256121993674117493786518052883079665939166915969638771788921894660551210725511236396307834445755278529983916027975491315186396464527164843750000,-466472509339153596543215027141507002339580203000184976011019962161182008401229031443455052750436675716526060018846908966554011077826348463291121431640625000,-5012952469194423022902727473552753450096469912095433452616186882224130618216168602727496851973328287019488404697905960336793001384600865705023750000000000,-49457968574369757861975581745222510304705969683343499426977850248101604888468334607186142061339785709561683415014074568406282247958383700764257812500000,-445373749756136772845415984581631522873984898769739925154277951395023511105192311415273736004609021964991440439843078152057120915040651881835937500000,-3635626374283116085364921059853952704894058977389511976794238592561913180464439848887606941392103091067192413309694090750939412533365014648437500000,-26683470609626785694060154017665642569498729234700400298763203005030168345080750147404031822356683665022064703874220319108466811031054687500000000,-174338986450602978737676482961114275913615156971503752546342349203619962079366596186018142384646039836302202168970662999958085972656250000000000,-1001579783678001212995607782504836697777094388825571059608312420378270079432333509515808753634631961429827356684753734213425004882812500000000,-4981039495101859827836336014836084716262199077669346792717077188905339315735063429031407098101603331736843863323075386253430175781250000000,-21008074860793180852136573539909493224685930087759294206102938152881350126012552787187702243399631038061800644295179189453125000000000000,-73062156017098837929544645870662063878884329602184120871287059858624650034507555242428914974896948380890353125821757812500000000000000,-201164710910641707464745867573745181765093655834013530019663525041041369077631633666713079681939360470940887072265625000000000000000,-411127670134818087278038286301855818750098967658982896832396905357128501694736626136437861221194055920315696289062500000000000000,-554440921949525732358383945184244176431309428469579039702798282107548554292222105537675984880843145309296875000000000000000000,-370074129435728280151478134904668928254487125206736950477996413855670730292395076266714275199815091406250000000000000000000]
private def coeff16 : List ℤ := [16685488260974795227326516654647604215197934580969327401633384786894521914629501053095661079361634211028612650419172021241708553128447028629239761252726134787834536106662173490519085224465769805212323976923966813790189604870741554479759360000000,140404119261263038841793815889944228697380532438075999312485523956789732676948191396310025151476700950679185451935305547634233231081722642997191818804624965028048290503905278036289429460304962231734288708086998300279854247072342818483601408000000,582006782081818668727827546405736534738782833075289825079294045115011606996628188042627719118774408011669584465213555234566125816253729166964775823107858531677974099191970013618714435527213077773173909783098465829611768422699993851502369177600000,1582752361993877582326613931904512088889238715103780749537733475914845907469685912797672563316222298623767976690001047903357643669223955960399875124353780438613303035826862799349961094189965106967209226390268863581832144433286336605484576931840000,3174523099075112833703918087764203840717015550913637555932688122526386021707474016371151124017891791622245606309747804276620225297239836767811533559715555304325443369042765599910403835745998082546577454083149511320139874645912085940586743332864000,5006793416800197279834005617608371517219252204742769961558907400298632228182038149026791979253386295451398800563985619732409907406942281154996809090364710903854253660278306056146889340416502389341206326428567606866215934011297088682882839556915200,6466182349262928173213262445238339438200986656174316656058332359228789254253853481134524192846465837688962357243001139406116498890384302615419450374256246633087630204556915434864862088282614487050360317060550257941344265114065106138429516006031360,7031630242473143761657043777873274729556460216105574687284115985164430886182061993781077352327278097892220376700769588739672570630808323285710451034755033782679609873975224523764297582491965678915731643466621299525543040496852917213998448650485760,6570565409971206453474182195288758479741420124023085404868534395294908081567209052793578671690621992465776216791504815177364207698976705235639462161395954994556624897457436763492156748926099597038978076428518714161425511245477870617734189269647360,5357386955062262513462650485902631539384160157670507431920477947467142682578649204205771872352430606892742199662211872888749598277275144349450952484111584349033566818844443064319551598647115427036267726889409803973511298995702020884849127399096320,3857144779341258038513741921345621748446502791356052475500131939890844559112768127048347162326609107003252892897022662512623351510794643359597122693972252382342954111555171156696792088217481132126250009717099150755178707181310088169696618124148736,2475046607954795576639656998528616090687435088321911212920000722758302353259614736046859925524730800245728238765814374487197038831569647973627326858317421142108509772080790489126000639606446146004608068663140144756934954344944815125274999469899776,1425826438344415212851370029688347110568806936144601880505811315800343770093282969437133864408728496809937837241060922087565723609472235016240646323366466659508577960817895998113910145040391233431801720204146018819809387681040771406780191563841536,741537142113788400560407016120621693229203960006607910094479834331256308664134302713184364486773370289529210144653693108486667989398091618511518101838161230965705644179049843459143821121676486419350482156986466075071364852919064648865828566990848,349552484837696837716328235263831940450807746165138063365769116596714463346011839230226540482396961633850440309772786475250639596728115958155832858388777533087403267697236876458006236074728425605932422682317805287073995823188619255179461231902720,149701435077109031604658524214651819483679357124785477805597407016035977546680593710268009596356434097561939427481711899726778422308949261141835545936258492934861517834021702142258222203565949553805410252917818941959083767833631545372304413294592,58271278595909589708055118531931107471001756949572474410191589633386640715707733058399488292315012380910826655245519315773233512778226112985867297904216266907285930654740743766556645519375960431131171422202821352780065043812354794092270419181568,20569403063248256998494538917540283843691650570366073055934280475303705182486497016161103605048596028020678830444371032592435115559465493112264983524837175405669097592586515445277352101575194678717481575612350350729281846289420548372428935397376,6541581522306968121981362798885780746848961471324163040187324527824488306953130430675341837090142743769634395935155800507875843252417086847828859102181300941656585863609382062422986532098456489709813296752510578283116372712818733309812451311616,1846829117206622225395712172498525871611043182288069211829882882757577390560768495500288650113613129801088132985944576658320179053454470132914607451346585277002176545451466286273451454683545207825906980306851777062388037009552004442628938530816,447408674202057020747040340438243338458897287816811299971677485963842158948098843583404043415004858490952980441961120570356812733149618428736321986732477817564872490307170072963381994087746811712133968418108080364728512959998560346340669259776,84576138284694729405589688625902037308200031081977293075972857342933605154717135818744589502732096367629359827481599698830152563353638702590110090102691368149351810060914582594077710826555828607897142559592084151701144572587460343931175174144,7628310292082765829107655969692725820950547291017247987536238991152953294448435703557431298352075594563955925134491748242723165661122514112659740084257181673544422996032778527197502536250897431662550140890118522287061164085360315017189130240,-2981510176000444534529538885739713473774062118958600095548971898460790481015398915223407311923326391951234525983511401221139088814924661048687450719159231149855241258718918486804491458408959009657326479773089385732466059560892686321944887296,-2209808320784627295296417739077620729233973034903275039495354300990790394274085297052582633680784603740969929223953781001195597544209265776742428639602157880773559256753149682809619520583083747890480404856472735470898650850342914236300132352,-928167504270521416984074225510571741824444830637176690278714544594656273576079264801124604299682763854713583230856198154625324374953562677066224473615599160737687426706018921658542994184783332799301439856565985491941128695269561574840336384,-314355033002652848385437394084329399652188111515970864859435945540011785425537972083204055698300584490156180621660665124077076250847509545714018635643718385879437042563736857915328066824870212127982886596946437185087164882381850955848613888,-93299720703783597174685890134177933331758733483553962295065291863992357904749341605821203362001483867122602064162356790554104389715042417436757889027161646114442437591439501685760786679358873391855150588731368875974560980460283826665816064,-25099366166728574311473365693575576208528982291054462214849172267118840422762262974113020239724056134208071106773721453483428291679363692843864180537941799067517672591249367569240865108798154025979722374922209659369060042424302923548655616,-6227704239758105188349692693356807151086800751030878942158151221711314169540116061353151602699341907088647196701023379909158061592904519526880468111903550926301163461297630463179250126239549983757614092132283130474427127908507967198658560,-1440059245426723363409658165542633478859777750557048213953657730171792395216603096429415580695536961682931323241731553991050406552452211496008031586298117598156375864216708934764331544062372787310987337527450230142785395271645985155842048,-312448707086473505008978218415756605788363708828056424333793220083235154882660018681324465587055991025895445603767591429002098474833996318201020739236446998205406890232324919814587965299166564397078185777832321587010431761938941673046016,-63915913693001655901361414066681884013552504023158636399469307731095508602778105556869078545626429983932986396159271205493100866645774254579494107300033381863299382595611666275292588293248906518528052310720520723005541664157039874015232,-12371487907902845051597581174366372317768941457734543635212048961246469662603918187263697144838489187851071246123072915800611569904700765130900502044947372494938029594215952316816123231578290813457481028338353186673474866067923421503488,-2272053695321497148168389381777811800193397839397465357763964851406927482043430626733441339349580845084706306293942771530493167713527255940183840931452349142354218308632540310576376555632856011089048208388983806157261246628198802345984,-396788776488674540233360354673638029350144896719720863217124247126333347701807666593104670953344692682408158900817676981012843400870525948941277986079901860356490304392447154308752950715396404514561812247050127698872656089305240548352,-66013361053085789644788050197398728610505138592976376028424014304347013380364583202872705330584486978010042191694655754380298430864573842520299184520126575159778636195916693837200060957761881523152007446938865773749829588909790524928,-10478394783608701556979330715841601637778173521130500788456420586255340018067130037273580535907738758227675215961868878024700683734725716546946575131912919276916453758391704222223570916873967078669801126888860687078990360338763741696,-1588941448865206687270089927084650635934425572869148941594815512838396675857000822081707361779456242594426488003174929806907237115678413726128056518630954094241106124465560537808812650958398572698243160332150792765742995668214948224,-230437333039446562117181637992791543854595139639089162725051669438217625203904163172914094265128197339826717296425472281202390225702794347290705902136086449004087724548323660244920418301104031056752556647449304130862755180672839552,-31992479705633169437466211795120182813558819787225667891245532286071943601012950170601260766530338829973522369014304901455378533152830637275910222694016701354604538840274880098577503536839540285923028757889903818084823254364727328,-4255583205921622657858168877351851082225980872797707046823709374786116041423430148426398627084523544662298327691316812543020192686964138334176320168221527022983902193428643848595554057321668333995865669194553382435995721476185456,-542760619464461523626289397582345149267166832490513615453280125449481830934567464974333290603963086014512820010633878478187705156674660539240178800698776397804022063157910352386712201357245305952664931769123634348186396368552488,-66417085260774062194138245013752580057600582212394967736955081016493925932811049062311293189197787427617345872599744437581982375136627021571164097828193245965370713517525860296307623744812242060592660055658854785284998394156726,-7802339783609111931223375399800489635300446924446786731782825978151324250185598749433191356307459711568064458012044241655734084797893647747268585723824606598417568251722403240698600830197655955102431550862936007460140445491159,-880371161092668311331377487058394871558226579715411006979544577185878365804105035043684371899259742304684267809734502147274187222302965358447158113971537730800457584973108833407864824825544278224084032140529058609725672298945,-95455091867801554703145253028644107791707494398420526303723644061507414770043032088405945476229609457113032519579014452503870340170979749566177249521888927941804180026857362739648834446075149662463122724702473696955878751937,-9949420440707550672511902906844387724540595630018474920924508346734767961510251644029042200563036350399440542987943434276136173730057780014879835424057538542816900630486857670335976010312592757066684549215882633919310287381,-997271823086949437559730916848852489797484143828822680885495711080800022542514224144019402122198830449587404359031347298587290202188601859401660970279979708893512849865696363075079016468216968454746693683349402133544083844,-96156446344476158235544834453951164667600354969668209624268626741022593191339002083452588754388551469966620841528146761722851805607412850139080729618274333237926970126506493476529053040416622867486424552036212283004398294,-8920846539573465370226593283805933617735608995178997393246914865049535229112782018011032099620704979176019892247550028452696784229580360213499512667705011037104016730312680846817353996083964251386118574156898299858546844,-796513457639363949548013251172689220906495964249752191068380024954691892636450388972195552886052454386647745066663501953452410359967851172959620851476083421614685093242618855412327275859356457702386186956500070621521518,-68457329636625660180153407983112759633533097380843352514436688459675361382407343808461015432615147064496842709573563776479077965555775884354025798098341822746918184646135176712984691294023423670986486995205217448668999,-5664369885099554314305058779158582899143231002857232897500273274538154899137901752858264397577793152263315002556294449248592594128447899545866816234731538955581940030678496011297109120267355568209080406161365779208221,-451272004034666537092667483331577294271260991691636403807039987915506824133935239578477227822782812434221667684615063351362219317181966536039518032891734397437573033372693786309666401738774351891293525890661719084669,-34619156336192932154540128720358491587570555487956602738513753953098222614156752663394144629130047766875018606228596558049312670151081639623071306694623393529167694408621117184979089774302322848597912369464177687013,-2557456947565900891113263338033172538470679172933617289596901252866848781358582258215524633856497964849429934940632091937722059237172560862593062921947334468031639289335524039378523284012768565537251847691578860750,-181937851573794297005850406531900915903191687083092861315687237673099078941466780328912048566173968133599503359194897902008573409614955210609362316829437441333117284607378808782385098204157115397943578632298976124,-12463979298781053000589508048061615119484812096996197617709388911245096263195612110549154890116307068686071465661466657919819570118471882372722476419666319814544742841439533841005519128475875987202770678744352610,-822228418065669847662685848844225841619164806001427094871100781482601018566410955988924980505356284693241408909044296561865849457505520309698959697317876708718174054815489952390181489143641987653283564491246922,-52227687419660055815120173792355442806916908808462647879600134159350802687390167282607965653187918426855888159366684005473842993634192198824212272249738483744278658767083030759971024923557172817797496637735978,-3194033184700928302339369226470906763386539725221709122016422049042047179633088554166250523385499862514244271706290874266718499331882150394148567431348591276359959167621073147965361391080776847757926555931502,-188041387142370364241910454138326658970264395035387972549362614595880534877240274294565025301545444638371169016166398415737945688297934248167358771699922514178715118682636589134734498093636601012775616051570,-10655533123463996313410337889918609354453072434139198602396151586742106975756355009579903130397471511037905576792710984202762370163426732099118723946294241532859906995835806375737703478428060343857183596026,-581064112829828953104733138709543112910510489104662586299242565884455703027695163042374681305540940629890953621875743722584473901233410771110586614744098038894978635754093217965350993448759841735603237824,-30486415224948197067255161580842991039273971810738996405694104436446136507162043136593352531381670372681019832622392449684180496867964443802630777430772487958766671603760653381044095048957567476668676820,-1538562018482448089055232309367539538162326060777002539997572674454128180781764736148840413369998033988373913617722429361235464424845085012871818519736788148715826430704652615529240900483724062353655968,-74667074676406398266062245952637673588944979718670972351925586270534777250680928779431460865420178453905325693955109352387132472641191062787873369910847926522832237117107882378882271796198086371567828,-3483482960558270737066433534061740862620156850502509338789196688751879816049686329417964175781043149226760666405431277051486540948425495219393124747002383363725687530607190617869008251476722639228470,-156177648468562405963969975819450222848102589401705572671682435053423547192486598081769132521861373066858809836883702975344441691228831558288272729032110484541939508746956635560359250739193008491490,-6726351580278161769711625431546982836791523308522675364358824314765025780945801968540200371610374025612952857679191799068226934889472828021896148388718587486441961909853014825064335642981570171602,-278172715355441013856174019965767938823272694686353768989971976108128710526722494679627532897550705954980625495674118469058859618541396302238361121934816480837054594055343996399526176119191131090,-11041438466193481649726858719815200873446466092043191450315892478900419966672834742214058334367961443364243587774472148923971223476841562182714760959167044478215123830768549215331595486918039780,-420433155362715321310805975433046782585309592507139029747467234647916766334677586987559829415290820058677968028978834016596017426804011857282604979683350527074270865605909246135798470587789008,-15349473590581699339811733399695663801525353931098988848439102168914362474913896737938320877911564761048205882022640007306354008207984237253458866925282426776404004682170367147607343408638180,-536982446600540468888080623502349196683304635451729794605680665476932632605237884128429239674829621197872061727375284388848063721018443779675095541293841026580065408545840103697400916358610,-17989536956234735035310657953201615995849517721827788165476781687575158419456813138026634559815250696924069336189841105503013483400791866789185515008807828223579629592377768238231058397155,-576730798612766610818311041617093370014121405602469332017056352661474478177147158857600867637456241650130727341455246828225788453765612491929980631803626215284084156146217275346560259125,-17680496253955679863519934945003580463042565798717534127941443084105532724959771226052345005937203861497607996749040879202340989120973897272994923173727981118391784694530209211607286285,-517882933845943894017173560668164439336622132020274125958001701335286237974448862126500074761603494320488602130963231425542515381508430681826271584258005245911371137357024995122699425,-14481138353599318279555013134472723374708092368573144043914452226433186605717334874952709202933473699656837718473149957254449452233382433073666893391729183360992125574000392832546700,-386183348809401984000122297945807404262425266382726919692215544023870934674100010877819212513759298871726903533740553373711019349678057285146455546407776828620922747392721856858150,-9811929819769122016888606217149437341566055790663034601916295276147474159100147612105071633740227314096108677950604926972607048607242571129970796873683579088062743065487030360500,-237244733576558344930779246862853759357238009722997055054754981459448388441134003894707707728264682781894853070511549342124235966594603465896415859961965458694042687578077456750,-5452402523264713439643921149095139640193358944177143989367848984460539195694038360743494046978351611932752822241484796415175825455791024237476868537852003154813958459600151875,-118945549302893925590475345414221713751091052974349469028429627695649079167918700510777670088242718559038266783295536344163761634604952197883297341676561128010529253054470625,-2459480551782778580809258782671810557306428724209467171832505962509125635513866670740923028370046763648500333301029240494129768306122899124924909693178212637179681532440625,-48125912804951171691258622363248450495118450738992534272521324845723276004109300210113702196868742755238440887022083447240745597208098369026834384901054071928259393115625,-889594552934902706782860080599720993017195733979586613602243117799457950095399280881093853628781036745771239682882767565600356255484116397914437716289112183244327218750,-15503948188759248120059520214477694678668574817369595109737051007368513108652879939282880649200602293349682483701674976261839208199408941514592924923016687501135312500,-254214468791285693653111685063529603388977701761682474094442619687101909031556507860254736190224175221927921101229810759194143080416139479292313772709691730300781250,-3912320493852258417075360597967236106900640646557311067959482344733704049055638350435869744026175807754240364272141530756469534943276571426381533853674460511718750,-56363061497141486131973857868700510003409051289747638590669284550058242244439943191147962261128887976650072977766184150855505243330759768417892693064124710937500,-757864746624103530045946529076408297338209474473591707586399586290743320030190324545036979528783089026900661072975937881414824694857128050582386448882148437500,-9479227801953391630785765155114102950190085632907570646895938957994655223846755974031101027728584549167417140301302159979007627371551021083075214471875000000,-109872777482978444648978001978013958903844301121657893519957036836656393991223910256541811400338141858854880394858113743819941104397334334674936136718750000,-1175057890981616960843516647557579190735247211389760983514104225176860450406681658583063334844199667164256144192328577829757939874007482917826445312500000,-11537420320251049849498194551686248253429646099892498508799169466728582719584631122456625771340996394992596982944895453077642795628109207959375000000000,-103397466969742673394960961518326534336374871750115590888917505105252499216509153529024114130363726295438777954222987243590258381760222229492187500000,-840009857228855985070658966733595540259201522264185347184736236971756240117026536439741190304812355332662549247885175970330767457849926757812500000,-6135857073753248708162341140365268552953888608567979487678219489060974201864530336502846802151627692564328109237853704430177114608349609375000000,-39899186843909438592012041891070177697276254128107488860876909823311978748974334491504895792843627791343225375152488391089779621826171875000000,-228139975994842113441226418056539431609868034130818556996269496060192559271738132345044077677410854323063371559426093830507099609375000000000,-1129256758331266691398066259742424593402822569507024201004447773398760843555322510271783240480210470783032268650046192717700195312500000000,-4740533559130628736664355695778571035907805078644962202067584723846342146271982468754868938841099043611185210002331484375000000000000000,-16410200634673499210606772308285728958916870185536542472608399880656103429655498158632726162033735103449993498468574218750000000000000,-44974525638467495381812210227159921470791981555854296543944541397814530416414201783439288104090510233808271597656250000000000000000,-91495254895298038382826893175677745700815801906780066617389316802677911545185132222720630805379414469606525390625000000000000000,-122828343849421834405490617714645765579912530488855889331694587233794178967187557910578091649298812150468750000000000000000000,-81614730514688996558891241908528676070124808757300895693464744951058768436968849940923776765997826562500000000000000000000]
private def coeff17 : List ℤ := [365618568632159437344762855901732165768342970109327828052973336434654781459717456208279375218419444154562916960448632921479137120178528114104416107578252814530636003449847193630427592307812273792985085634725634954899076186440277101117440000000,3092829951675176636342339353462685661852266820798426846517714113008381788016888883477812583896309472219455916234665860192948225657217980579191930498100060002037621325335225075226542725949652928846429966628324745003392611199335211292688384000000,12883726422993162100017793215219321980214070065476431427625219953681899142121068834733889729873789344912475509702015773756142964888381469023478429477833354059903999563211414313676073976094494339920821731600066142099087322689780254981383782400000,35190876726898294864609499354736063013170626813354410495988438116833502621866331724117889527925990491164066638351110921705775744696999179902934579046225677253267427576974583036542165721587925852991685873256335602581295164352410721158346833920000,70850321432734329077426016866043592499130051811972549606953226247970059626473183793697573865461041028270501191311599990700967784222710269007035993968090157394410172831160251084204933025033409322229599790345766423697801949448228927343033319424000,112103947199056496621805982564170107012622120770568583414878748990266611983489517056223941382115689690292547717677158654181386500081753165039902006610526835979145724820995184172004065513806123763705573199172675910432495949335819842310151497318400,145172719407280361857427682791498045754778545243618967162184406977055299512232653362914883726999918202897843053956178595591285075158777808749473474539306239053018996224549600250121633863278010489764791178701390628210937462952095456044621611663360,158227337039203387560368267034895727050345422537367694069423764450286617795750734743440831947224966039348330368751414474006350609223710698239251438739658362890573573078571638669326436973628481942747125107828218431279319374680440448883116306595840,148138522517926218950937478780034813671890143272211057321012947947821500433925672314421118811388596627865514515162327973786671483597705280052944874855127997454345064075018337278078598587736188730101944275591504556566892755269532806234568466104320,120990311550715207287520975846998482213997553103602209617668848057361402777026742238658049878855942379817356245533385270213669044610611791559097640425990831607809728453991722761455869982992442949794049387218200400907012138551106516620614119194624,87243318961996839022782345771931604225808666927851788726936966749625668622737331929336067244225868471411705091739320843535312514384633049099824279244354066059677957827454560005904350599192731740695010095890662879444999996945064199341984758890496,56066393406170636835945164854160302925585477677381322750809723043450853595343369990844786314143886604489180222540912205372147133337702659785566787931760485823180021185629251580359101279513981818411323575570232919419866115989777046701717707554816,32350317841187249404152318206903580685683704130972281006723791991633533078032816706231191668597432380316235886988923758965763905019371326523889933382473860264360243535576225283848869589227971346676029832660350099687307250557678427795390394793984,16855631575973292419042734152293972736689984470528790472428427103669325869448657349595870252616978211865586812417620021582406014171757563547854863689486108291172276713738885413489928591225246421819101430192060839424836251760968420547270407094272,7963828600039540342456887468700577954203196281184053241504988152740072146713382292322946678217510437513082151068432261288981460036872458693618553026432618408100287205112754452903316533343128742411427776827455478103861761546316455957254014763008,3421033013849816058129411126729567138714345179640153362933828104985317228679447953696597326766481063093482324590527855767594558656584186584414824007528728856066916001932336811132163465123003331217024443367583472040670951758852871281418388373504,1337295591334064262188080250145176760547321331749819885363137839529346301039610497936978115528799698193645236385592972664771095087852960066110622926104576349748266801490542654534932305676510246236175132539821986166203221855810382912342322053120,474987771515685456753573162095414760742116515008276475580647600874455136602637737095787385192804886654268303568460265065771015364297325842187528716914603096676006944505806432071089585735885790878693932626126093434628751547741890886790128074752,152503938083070319829948828170421342200336157502600567148627927889856348305221885051130224754802344462682848323145438490439608467472337055099197288133674997545573317758952117591373529159787972452261392664024505152017220231341561673435880357888,43740460476610153577293820409104725380923455174576416706387763068602182826527509643017601333297433637379774624593135423896165920028648375981422326232110535398481595666907546139395892115146769843551597821333364611310030176485204860364298125312,10914067611706945453089395347571784247333448332346730681537626887302872581749362408129135664080597302786398558116502678936326838149430502539616903714831161733733923349032310005641992052059325990965146864006028602977991462455406108125444440064,2212600304950630914330669769312327388730647744807288851174831134340927285931333388373851757584900810894814265565704891189638391813327776705028049999876971601483806436112769597049719838435371208226322666485987526705919038794711759432724774912,278390084917148509424474732514074758889426976985562894832888543900392077097459264465224586323488196640593892562400959836657120952450230247284137007751492590737408701720135705193027244827696242032727787406034741979921196451567686386823725056,-32337360483926895267724055852512097051956059441935161387967338292397621113188376294862675012601305288820987332272590989344007486969521275474325209714670043595171912947516869992375614361479266966846525704201435283131102373689263700187283456,-39036130800693037406006537742693068199589346584225838778805029664297569227226441593163910867271331675946038101194849751700925569789300675642277949509769498158348384642852401979577351845287131520630778125122149617200738813347839804458401792,-17777244896599338862211539773340837690978972500217478965548505065046226011782124273077507405253218929602685278785868825370274131733789703500171315776317116021778432648994969439352602147415484991642002981059034170195600352829482030138785792,-6218166225569066931978907705438422387307561140903597343072670784839623524920463709249729714743106873420936258954258653282091778018493905537786256668226457671071260689442422732964204939316134087260344958745779882504597299457088040947744768,-1876399923880282931697534613756253432758485345758438666694847222286634002320406933102113589744126965026339139176028848386516365807975959585594655002106505863872686602200020031990181702574370518408902842606934839189979640447398602330406912,-509641156951845641380993268605737462820348269288406917887762849388808669640482372090665658922610061068078306769943912192352304508822728545163208826734236645435361340899226834653021259990297773598485677408754689015441305127184665428885504,-127191310828968016045840153347378180681939638424758991937584238337025600988891850296681611045648170780618146787740435502135885197458163699287274998694362107767156149852795490457846670701433226047441878972556189899128711416187067219738624,-29516389623525828580450871781524902804819901371061721534334491033850124613093954881249136716956656330518481034833897567311074764479627644251499302688530559327268070943292197690990636797687053433985668724080547343605197003084414094049280,-6417784157229087850047559900568086730748279722344591451027453567342348425473394895452718629156038154203400151214375530664725609742143880513654895274148876824177721032679147267222759751685221075405981222465383080590055218247270375874560,-1314339719941831007111752258454890145742226033714293698858778727720036321826184631287498785592915538254452367967733836356282846887724368657429948470221170129409265490439389972304594040658655591753994190128022481167394721102348737404928,-254509704884456203482796452328748975182188565640166942640322546157899797569458146274579998301257321517691391252942905441201512672482478358197183619097040266995865229988512042790230007552970516264155876166479547689500206860062151429120,-46736518477830469242112873430397648271532370468174595778247434827963317042607550128500382029619256239559548693719624628082096622552798887343062433398275958086653427533516441335910108742914049787123745597062573235817779997857199443456,-8157903486273457905767379882815666619204304940165999609817369555142323912567573049012747754141765085364061003100876205874673730490974003192980615358967062292005174381550041451600692961079770650209542187162542030646582441798987670272,-1356116305742012320864313177865564239538918289391686258218412652611350607466672226703535043345295628292785548319642000844868584026494995315620365076933407416080480317701384478139454033910895752195509313753471003589803193463972661248,-215029561385664847529163096230883729887140603149292068204000843651999227951840438454234078885285502515298494104154784054377147506107472203939454971944994321766312338674963963270433900330619783501086654401231965442242767952570005632,-32565881484146092181156902553261442011715910412273997209157271988258959216638682042752500133219481733558497524061925947450088643421322899159723771808732268575150964921812666964879023051411114296895745360470393413464715450415724576,-4716158216508544592577713807466837970312128538378297991005108325776583831301344009367498059805493136339601701626250664275835168735431330414813757068775805091337884928415991318819339586608369574665268171810280824933290214556999408,-653740437181211176841445854222307497055362372425188390826102888296306745084770462248819403486051740602774859357661588030206495592410450977837454795874361880015901159887853749378915942862306317696019333245755480439696986643717904,-86813942600927204692044793159756858662829174491624828246372378999930950362325612777520266344295108552497671125416818304933808930370793027837725120605666244070545492860397451549163237432553987717082490177726428495301902765912398,-11052752565738721667094243056554058804154599486361095989343108944206715295780232986052531957779030611180195982059477493753439856514045972973443906591674355005423852116218745438140487970073751037427193728995029129478816544707633,-1350015350847444157767763494778029596774701610826568716906458271502772846780234060269854931350118111846598325931771659551867161477398202329053529044382534113701160371652836943556272548889819660182550918590088823437399910741139,-158288992197468724974539619136722924713367902667545794160235671112617331380571420956949017943130565723954180929936763929680646661228855489631970726473943045298097762381626060442991849950727475049068513114140893757266307441564,-17825143822670090304508127697254719773578770256670382150557541038426309969777265103860816888678759914842986211897998987269378241869420348344891497349656324561565455157053513148660356904801796699635295350131942728226272028606,-1928793157839920236556651294271918800115385928434762786976388968994179661409468974231214724467989923362999090680352673622630314834025019706103338752539490950815796166857178424164477817593491083824693009229817108804182640309,-200624767780364441737665076979940936533014634596303184564326056077818295829415995951233840848335490502846842164849966538419322468676387121888838735271237826485738019606251290261875528032009641614288105092709446964029078921,-20067065797231137811393235235800608029449317025537947719203421457799546684679342370492121833042377647960749295332846591852269959239932015593703327664516054076105941682984559702311090213358314327201207686478339272031370714,-1930713037767398093985013322006622581882934373768810081645580605448162912076624858076093262247885787558339315418052305929933159453302797402876648822137455021313017207082128697634573118925193050032439167734795133698202518,-178731697995264624071684400112165882384867651000986210679601397842531099318378468734906671447220033031752239483001896327422087256569998788106434662411430219248398100097363006860475686470766241862202747053901618487471873,-15923315012486982455490686706304347083084510680173902528309106905203058360577867446313054807595263689348353282098210479221531246873378109444908109770284411526741232547232071975990684504083576575375137410836077703039203,-1365510651493059817046939576221167262711581522606036279474417646585854300051362098689473940652914810341101938323081973152413747791976066713497650369379995753026897495402976135256875629376240407601173884599595498246496,-112733364789014769874498383088310837368313336342530258371335060833902732938286021414650921544397012815906596970690812501796321957790244352150552156342714968524484183165416843497858212565524188400515020231927496706250,-8961006962764381406284723433662377469314510564328618635116387000983022334251054017832032360700176698953047978661084277367148572676803573927570306766313237947408234944059335336704569287895658676105781305509173479055,-685875074661312235550739355334325751994288469136889642098401182720967784071667964918571939068290474628685111330553851642264339770113591709284438816387612660167975964992069722683862894448509106505169719967416299711,-50552210225914577475315903428566918295759363653543824615613209145319804235360022508846402416617043630315038341005058584151623059107487495901034405104615053224246357393926320557114782064477118451767842418906129234,-3587994805663475716324352590939600013287608268265638777540561691307123685349789897863269560603110404196271703231148743336958271087027068704787598311788627365590015080579077368655581101183025792490469800862351016,-245231603233128214988790409633735680890346843697156006950622263246576173347267604718654281947782750536265260863904070101425257182207787686896199018911039484640955523409189979290087973338266761457995881324761940,-16139777441449913132072373599206169635509598341899503733940815227908420062728917204086611325075596423866422319692092173452388855356228114796486595229771170265534578525632329160222121854766743454616332534863168,-1022788440200030795729058252451025061217627226002601662635832578253699825341224740090625844708648468668845328227786636133134793114122179828077193164508983423203508835931118235130350695226414142106489468454472,-62402099552126444450000617864458523881898523031916454987900036429257190142884203777879417241230922465694265719643364163504042645316252980956704570480691482885787799744153826425418095384826983878435970431140,-3665075617216527678778239348136170338101422677659288364699540469635948852770235733219523905128465442359918345755322768692667454876715921849265252583743721824142153879321022155163020360595980941493804222226,-207190313711482425402190888972456101296300834472406171148397556626443637186846744361756288762408349197426511478897309408311277216183857395749881800784827011496641198090383322120747764437598948684710410274,-11271409240758685450999644483512751925681637065377191110435514330020425597741123280306082749977850384654280839114762458460195800997659869056424914974531559378899549374157622304576882030294474246364380436,-589950536774939285119607248123036207731163592704229050879281694115428834611982871208495490141448063744701349517818464800880697853415017034233546129263963117362875692982175668328201668113431055000639468,-29701236185806270954073174216764482752980824020230639109987022860483496918250401755493852767042295937440788953818992262689994670284235096246389032537316373266479506811987775203751614173288976228520066,-1437918091318162389161070223206026179760700319357716752916809563227063669022497573396570869008763526383784277884065809094778357691960136008240088316012187269518299154087872487434810769538185327592566,-66920536071638202606687839341777195509746699656436583710535730336263594398384917535434154699185370225906797317500758845927804299629501555642614969739027349652461073495181479064080549310549863318384,-2992957308511516342055227093611907063025958913593344583944156720721999297078638786512155130689071654305290789096091853489241877411898460013892497204759519552387688507751116877281140489706173902228,-128585599162110364665624594359121607264506648346254634012650438963341377038717110961710606344586017907895720815029307550041382314490610979074535288434679093090792522664793968032228624282514380046,-5304611978919263142660805825906916998708644228683663684544713022970293300272459431007804270515109362473761150254681498337999716280083858240610106035836418231996664972047908046171972901480964782,-210032383409331331312554363100206319831080820329575912071064272813456366935692205120221402053944667447248031062979854800148158071069248179640414967635484891504267891135398779927679399084565092,-7977636804422718289989872905549093404543091557732587027622694267140037171723073792515685289352480187912644244845938199407459646915928073485059569993246574327880617662812803190165215064170878,-290524442736044187410171893703899880726840269617083819386125186474273665122809960641953882631367042498703875835819607110879786797563526331550753694702729252578608704694711421501473592633145,-10138095183831797615249887260127376576141737788201400533465849826817908172171961701062797018768080944428335532570326092995878424183813763281836775196522192826615059522652168746555542027075,-338780617853704336222178514238552946742814689971127147996577357607595330373496934239159150775138929153038975758267647829479193994533707038604971932952561980376880088630324161369676992220,-10833511399024270538798176916470787244387802856909914168113558101053567305805957748603941613200133388853632437360824125067544648380460751109914067418394211422587600607384773818153404390,-331270943306490317337269626550339676571592353546916316610637141090974849589690707596900469359561885576815168386727108438629103249869209025317262450055743082115312289027821320814964185,-9678511905703507960398172809847942969808741223860259783786795863453088071849958968295701680831551444009548488172874654370482860269228504229117478731477518173900502955199024972102525,-269937445915357677123382182969882497366342029091592068119517722766040002306292500498456441926789908795532349744439021899584796349688836023606029944736924697852708488985637614039250,-7180138456905727217690524115671932737004177087428153192306946228090877647571828271785159799236323565237012276649495527249924262035210005990346997014657595241232845681723878745150,-181956683447159648706633774233329662228270903107172755446125575461404442273165963053998736813708222974284679686753868665723669290502058875846715453153955464850814954488251374125,-4388135125317673723490787966905365378572438076923665141694008228875375576411666722499224987641800232855652460458773198410845596399219655060337741194931307153005401559924212375,-100585819159639134715397613359258106317236134311387676532954127487201837205908960179068231004079968273346801732551252474851099125239251016622977880241379501087894731661010000,-2188558503357128536809080135103573890674335679978178826292541178382787870080054357646093314183197440924672236915492588210421692926452732237791389128191051393177571589461250,-45134666842320116975649396144649857757536539130332191560018794728978899934148895743041506919095622600279539115728862562399573587887925769060676369535699878275785721221875,-880843125514100982161035760639401906357543773955357504273177992930520001379573254767573353438643323865719069137405763636241114737959069359991962684922513814190300021875,-16239041672239521709853033912601670071691415090821246350643162877679542308099593888995857179377303906874897852723550304164475302105603128560956203109308639671505656250,-282263894841824683722107531539542065864442501231113003745056397414969838820129337083099995514717156141073353662691714220428556883054339990759416607966008622332187500,-4615876449191108130641528467418070816645086960575814531118002170394047242646300673747756530627125424236583721693098515160480169450138946938042985588574067519531250,-70847654397221735940730825022289883392297720361449650470475052553086500381371424696140065862299437897516655308931567699115422580255231961561173014049935785156250,-1017932837203614060962608304296573629895206061122062408764007876427289768583290021931869460265097773233549005575706905284889796182105419355985518622433812500000,-13650426340653332458067198627222100915564367872900468428522996660263614729755153087958327760030074413665422463423472984134768713964116537037907974676484375000,-170276220167887989264007852235064192504218655095598156270739237868064550248108730272441239081578371208252343148466491581329029681603273615207725655468750000,-1968313865669002819124556698556096522553421116245787209886699139132304179626221631742660500936229051029372313127381413292347467697024603794532689453125000,-20993434972011708105953837305623432211357503684784885399054583614860581600103633542304014220120531793082595893874420984890373641679936201350859375000000,-205565315459498872060027225340131202374425698071952249634650168631708489047444824248127111115570648126504589977989217689088304711476665013085937500000,-1837235820384528358402203833924440258223124391614714507156010172983633235883402540126008810104765096199377185066359457879624931260057336914062500000,-14885052434282318475651236156403272357356935875246038237099701417243896866628019394255422587309149692289608636404501627377557702087084960937500000,-108429987398855675647077378363625769804364765793942036657007188529695200473977113534453425306032049805998438830110274128790992803906250000000000,-703143082643619900973994339993216477801878328600860851240940661444307960032926096984412544704943985455752435288231681860002650390625000000000,-4009442142500075356875374060170312710549472670429843238732536400093233074974735350215749986898919338818757857118664496215766601562500000000,-19791360685770766231255275027482274169371160561667592910918659619600112104931713801454077894994285666528865470603273170275878906250000000,-82852987110670453238000444791010231317793025797502456650487072275245735404095142656076031191971853674746624579941064453125000000000000,-286016120378618042200679311008599527780382234701589551430815615475492900954151185232087029491274775982650813891914062500000000000000,-781693787167168428978282291649994420344115233687317166391453704373466812494322328378771017461877663050840259765625000000000000000,-1585842112086572923410198707141045655223118784541491711612833910722489712321471327015877523513761669961950195312500000000000000,-2122996199406330739863050428891802649270816130384731236944980960570809151769656746110415874892807016484375000000000000000000,-1406716024905150999161827311816193851846735795769010840628897074850760691577947984903625611709682031250000000000000000000]
private def coeff18 : List ℤ := [1444452544871912044218002580113387076572044449720320277673012017359188848119518299651127962062728659929076415085588238783929136303385265030790818926195833760658171538907730054981140546590837373156909249639361129519385825170050095513600000000,12376623024587175493791732149149359638112175115725943395235363840782657187541658260042293292661561913576821901706427808162717835583025972360016888063403789790632873648204259740406210051415359954764380365267686628183999789040348677799936000000,52170847481131033047468067927904971974944593721791066532369679468474016480499476425801924134417056058583464579876975370452978213215361600893320491768352140060777454534755525954434927705988918773548408012603282473756404034356730224705536000000,144007476808383157364536086720225027046824202797070762695299524336221436391669999042630768749534830031723272424309915852653199751517692593228236004766043871216408708687590420929449150680075857413513881811276021785588727606040202603638292480000,292601620162344991202296286654949864314372847336722339384443358990008999856548222301953855342893599469081094699130236260365248800849765350140555727803526048626585017414312410288510965987394290268564841489899581186606833946251545931367317504000,466650285356054770105731781437991000665155204059748531643604843573478190747034099128093741809563924550424334112701798564725217701303992121852750982015845418003337453898646578025513394489615561502723738952213663171938667256986386989830687948800,608441344739585322681514217534946913698881274863196769892862032002684812864087882897226819791671625264315754133910596908909898841841569459792440708222380527963429159927022354660124153743718225778755475991369050040630519850920697604526477148160,667094233749141386849721083994610307187863280880908566432227758732145112346737107457591361521220090771656061560625857408861178784049383356216152601233201758437587448255720327296275096227322454193254065292491513439993957883597569212270164049920,627824712341116735783036646290499007370537505477048131819049254267779928812795460741521456436273673911051298455497104211576084847254257641162229470745138734546397717962525903082969849358756834979865469442840919993391605438402869364826675609600,515184047897316074072085485816886481529891319434010878506293980620278564500360003477737044189611366420604961488477641038901465842313767752125372958806127987423044127365533956238227775992109221530925365637186768537751411431071464520970022158336,373118634268902365960702865411980705502914584837961784872170203547495089948920002480429605315747215610611793887182829711801430979849487444724857357657685193546885089715016768196444970333722150349262116865218678312835160471068368668394549936128,240807957290288832302687675722844254509603886283193095621724421645083956898597668064812380991117394500241688021637400884141019495424403731556122400804623467842809339942991449651185243214843609956620491464921184946198650778058700073479245398016,139556260155596806496397346526118244055603813890335207129448819665356722810503464896182548825215424643820326316480827041880704028594863587360593184522921794584408687952539066674288593398903753589197251197985012580145120608004431076026763706368,73060795497489851187758905233700177708994737215321125056512759619206584346556624449879622704166944399742941846103983096436125307747343293760601695022259084524265391333353313085757535036945667080626225195387720688431309966901048124266206199808,34709253551804036278862086688268150115762267273621241779421744238585942926602994891066671146752491105517286756525714488324199188026733626387463710921613038574100761292683227290544365316814416058138100805397229176177450243626600705838152679424,15010181928358250870747058683001964688476929361758308227368318077939619406278782259230965650512392680954545482603237643284179827088453862569557100436034020244638067757822716820559078379833352324330365342625121430617322072314351719007526060032,5918196751410202383117505619326836541079514615657242563746936345363866037379469112313236765148693849811754246334810585525049547060920841896847828675470776983125250415970668981283061618553395870725537626077188489498200210218932730978115780608,2126674636510960853411296919367406959993959004784724463470600633286277338459428993874786230841976692858430391514559896376180138354365656483524426007898812963040565790621601369269638768180555121181600083852433272858117531272584297142850420736,694316287131116356640122254418035009813777740533404302854935582514613693081817932040516710269044789634544412842229558708852314996930384993692637637137336826858398507843265707005449184570153101656163272997525586094922147754363164659753680896,204345357123941598875015155561453049571116585977768025538655776328455739898499057402345746951911707256219893799213794557745821346075945023993370403470670753410624392928472510916972097222967351701081354592153861867387597225431763121011163136,53297895011194841289881903039337772039663900543105567144125262662497926417086992834083200852304684872647794192186294187514056174823800428457970963776345020673588541445811582607780309867289717435859343343977749171148240509233650882588966912,11840376242578867739784518810733228295508547249826122414181535170432330256330920960364362284343737309066921339779974455208566079842251611803181614397226910984295557499438880589319477143458642759447049322398001353673400529604658372567629824,1993020447554431683206914136433696949610141961227564539901020547701146807963885338972478656308454258479946736090766946320174789623246136155767077536144915097545873923919464811486864435765445178813567058189980505230870617025788930796027904,116804478845983462753167222467766489186916553567001428799873096242520887113164272739641584153188206067179745915968240821459708603057037932485046915419482549375649756150243863119863547658718780437398513218415825901452312465979575136944128,-90396573942848801299163508936085796896989691363019905187660549374789084975493324722903717219999998135543396294859730110053739281938600194164763652303288204881834817389180947914537793543936666828090581673545450006208465904271524777426944,-54309422609625655600692951946579828107093930141589727678543539633842690189308925339063764722866094764062086547116043870020458842293508761268951774233190660586563136120482582359310985131197669959762053733066490657442346667499588262297600,-20758263596928159753716083970451110535316137097505945630543046753045500559650466394923612855033472453135984413527578709107273866267269154047482252866893838669945347101027324537139789848565970167421062432490648931850572222141651227770880,-6538314556494926842502060410469696267837171821106549366330278565563747814419726218568745360483569463593369920340279007821812653375445907272893553521003424575478912042599605641134196014752165693644683475409513949054687554871280687906816,-1820046159918608482992363691052945171991111304174842547533748361352536504981360097445987023000968290157436685227913086252767703677810688763465175966399548197592393456635163669169842197445872271681326204734381286337108079784421055397888,-461299937335141631674474817993747455914809593470590219979095652868428776820943532518076945926649370602581658001267073916036455886392289711640531794135922370837790973156196724486701522324264348466002897948168286806444663553493401075712,-108149453903600699873329838728843877130183590017164419931298264577787494970105598319968579548768116441364702633209157128542099866437567564092579955940656356773211743602967892275744369464655078647520952172975789260510237923048959705088,-23678651388379158602487826882701063099374954847158905715096249487069816210520559744982479331433582798513850010198415990794525467450798323433690124319085271236624398579097248972196608073396674641530829324133646054326951291352974688256,-4872343129981705187818996733777695124982661146294718665349005804470689890677181058187262728818264867303928302438289451963230415652183377333418034475325165547422151512967895625505683045176559205700734666053821905824462392882144706560,-946508124921816909131416422373198475929068741616144514427876340811528006520650549343560566136115358730810001326070424398072070993432350128137217345368244330864427131933704347809477299103928374192175886354089060456407183435562541056,-174172100311809643837298653096347330567583685628875148593220495388840536546356226310544375144849591609343022492537734897810198539826301516278014562946720902580944901595023765268911696173946465068897683080015350350108402183578730496,-30439437602771497664942226364422220159917913645081708301194167287508070878461754947934813478823812792912969722963622715684168659969361279552243673992007421691733001237458412192387941614782327047168298207710135031060421941944370176,-5063008251462168139202850526995952499616653102306861362055776525671021488209272424966724909147955008713494077749827355836191697234697034946906444431191538095517283630631312976339680859453329909551704302688582919585398483630667264,-802863573977587800839329133773513047985424061978896704734207359021011367547580997503273888531083332123038308251999767826111617604927635814951451426692742984709290864462826395085396509468757473026763487101870121186218548051678208,-121551729508294608065159399906802150902248643103345358046442923544511090049604882392637157574592416553406610152008208061347050431865798304421909084451145882957719304184391465865398443764828806634570892223086995063080872449731840,-17591297410775934580930531267822248347186126087847123006984596223496232858271025056048482576823904092042886552274150600121557219692137296436019518084539387140191910711520112838633868531826101393533438953810117613205010759883776,-2436174819348731841705080499709409292556183220935031591238136802291909547769594279963570105969161356609132127551447479755941425928176094944311194560052964856086128074943051100344778681196784857329423193064582148934057495189632,-323138631095218765850700827216828352454092686182034539785909785234391155553700711010858804311429366819804535528815554586190579876358248102751260649416214362705094330517887004214094671809138785018599112417538386996117938480448,-41085162736412083302851205025633963859341401477456039837496866216859893048078534586746275981789706997516039609995605063100813043949184705555990056728254023379542089990504163513478659446613558353013212325936970985947146244144,-5010722167802274237464276607526799196091182329620851555163172866457291086230026891883019450493069729759513166251898581711405016385495778260807073700428559149333463108043753824945921390827281329639822004785335385070696997100,-586545751014121498498032048789477023256470806129149613328481190728321751600227276487431122625994428536365875449816866995642774080073272424563563310006563758983169104200745036440106202303938612866402477527237469592434482546,-65936370795802775501900107845108563250646860762271688829603021119638627378933349446163891448684858060655704892981576515253552922730577094088960812492323766001570457371030571131938483398058885523491694492502241885659803636,-7121590244303943596518295779891155056040791542070927606959568938761948695197430955755467570517740541583687896523279187967245279097289546536333677502301459237220362959481610221341962303668996975346491514024330902322836681,-739332455741948451555441639709054120365508186873956081864766869161274710180328093383326132940256492655791564108082966647411980995239895498073052236525834539650883256825337491630230767533302130182272960232251922705777347,-73802768894395224297817538374436343751501086207588509449984307995962853966605650163405767302109659597765544551003939842907829018634506060730707850342078487600400381083973225009972338673521503846419665756450759474359327,-7086209834655725515807603965074415397742705105283289517380597975229025783944224580131380294273714063318305384368276505572321046159614039099452460819963966942338443397802384758692640203018710860567019480660204096581291,-654610422153130682205691956916373711346601443029932098414884221487869804192880177624826646040777708351725899322790264092435819274903032959422737663929415871040489657534954102542517408057904726577073634000227178093578,-58194305156214613292946471175657284927190357106249318487902686546376085948375860162470540235562868178953051710155641732009863222763316809388890928782286238046024739685447679651726942969242503578927191320444184905838,-4979559730832327789426310042695377901841527496320861732993531193550545142086517142285836540810754146863457432793190950975931935977637216573670400152309020442474301018915825861265822196766076082320825953647890367990,-410187607791964987791635229521313975080142480044280501625546366304324053355649228386030576028139522048795022208275924796438830732425251741045611770555523548943812269582930588827500680509944943009031190743188149212,-32531813347133347596924983319302444268899207574162368467433543687142304321670354860132107134933254959996091608382839778239384327027642275190852630480236469725876003572396783215730328845041699820508643632577137229,-2484314464343935109687231628951129440716601730255156611109227009594880506740345417867583035277533637249259445375675654119656924802666545486890843867321790612147434180531438820399307615889909529139802068457996995,-182684519043903563839022804629651703486152405612563441595365542503783551736053181524619148407573565628880631249658170511389016252789589312045284298731118762110020493447612821982456345197963429509409748908839275,-12936132338778487129088515430488664171172468914132883061056507564965221247963293485674573324669220148290084685472404668050555567094364448732833048918906756473770079507609724778010535204049961577360747889206707,-882088107651996936377244841529835959802278097931224474056510476376990090524220526177544396192960469982415167435541894827554148616063658811365299606690269204283200612247923013718251492421425278631479144411252,-57917321890378017433075046377596725011392426294097849815848028378214655574455924786030867792854650510588899104402541831382795955216344180641853042835990252906012633909911260781194256723424819056969672618384,-3661551863701331045187221509933367173087865239572234100834924156352917744431563513916163106940517964661798772599251709142505065050082397195430694877132370943689214832871744910861576162386484116601718502486,-222864292399318762952159430860076224476824376057719582897500037346629133233743507883343392352946412759136805313359853241400799377459664533182353518057921788337992937961351792131411781957836332124368345350,-13058097519293137472929245054427412028226572453075620220901208864787586040130352199575056780902802873245057022240632236349885445909256849077014546773882175163899477627183736849603827710773440945734400346,-736403915018710720358903065558935297456685981952811384030657501046417099507981878982795243926837755401781860363961727798820566439352160452791196297786543891792348360489854992521949720461794861315836642,-39963974839621662893141817582812219859157958300554079686675226485534271863403695774913692442624673918613505188019758778506331526623986857329945300608910774109514079388594488972938997250629350749435246,-2086623608766399015805494547641459214908118127688939283261810839457667068368441241314912200806405154954220179555187402868617215955933861932522014304596521207213006064800321330205020442392874285663158,-104793751515303108377259792315225336232579101483004070142975301675531608331808133279882456031893799407196798485314154081970785890665760537547332465812930429922983978041382077349381078339406466654060,-5060828950112732100026870002921615698869892684217350704742096655060824199457816277428200817848094902745198804446650065595975459102629417443866691677578750193842934738512365622742442971350387773956,-234945894090714914037570643350373666032738017850788974198362940114659720436555163107038534738699352250039269459770968489498115404113702719219092269003673609058857410429171549203190754698679248836,-10481517540394505988829863297358701837422175696035931073295336156075643313030848587776700951116862080001974420311441225148700278785394114747207665368436538031420780647733078970878605193596036992,-449185145189913912650069647874958880881324717577698414890579427749848776692279853591245713913036446712790092778269372642996783497643665565535986816488997225315735878069051229934713706753978258,-18483756945351325356204151215038388763404600440030549307371180928465702574783590124616274151518969374476482240652403678556823800218961788094320227406243826647053397190639677263305429850787886,-729996165046293179142981372791827456150008629070732159701180936450139896678572757950377153483984645757733058194794299037190508467726420900200712752187096813522235028335740259739441604231934,-27656698672515765363054321029387915028252695100771114954666377174443791406885842550906976640079444495148425830557571488560719551277521476247941331491356378450331005228263582486796391127454,-1004603166861190448199683628830741954760286465434669195268627508040163372483861884388987981454059782973163623948744269347435324199463330997744157111120842618530351383308516405068768936080,-34966166130274681041510720472032192084245800032173412066909097002387525913124333137705699895199714497342812434730503330659874589272914996883127165245541441473527222890898685124331112660,-1165424038456666494868127089535917803775915392013026224626813429073180627088894337406574433664689431683776444882958887656006209131805190151174234989060546599067869907130453462097899110,-37170841602735810397981660383964463206785545599929980816709679088063996497159491046039169252753456430356162446983933271698004803369135477768378143514875195082523917027049111964199480,-1133647940214017206162958148099748477032297945756553690954904537883238073133027578356307063871565054739716353134665051954533974870783128062841936554371677820636702358775197362171205,-33033846939108351055787176331942150593813461446200179557737279009198267671947112101812786084755893513953570006188611929901696676872004552053121200096412169012644311844642529259775,-918889802726391057940358066564640709283590753722614899061899596261656709386714560700482022603991831174664195202240873954161326536149913338092982130760145627496750527612533933075,-24376813146174347620346196306794066570984662940689385260581412801585454319511383313553657595947511041303469800508327753567865010720465300697698407113048269488361823597945880575,-616098389018024977658607588215687144542832527207656526316485521985992696988449177198228268350888642028351048164946075616415259955562872900901417381314919144100796798411828250,-14818157961882170436302639724542401533171490072468687266892279863075636656655234701945980342861698810447695892980390961936117597870996789512174084900516709029241443163822750,-338748557527829142292644147605695758749347774126167214775311092457697808756835165409918146004704818723672944127434191194338605507232962386592579510292748870537572225373750,-7350548218906107106635853506095246528474694081773290755930778087982397914110335992121321917457353200546781567660996062397962068902205461517501339211362565903436324452500,-151177513678397603568071242094068022164764226963089306928262930197405748350013915459927946555011746328802690889932613650328778129041344678122643559855931918423389790625,-2942290492417166005936500175821913487497121892180929554311081462015698044761070830128926509211819185260872590197878338666061930187110126913413656528553524685719159375,-54094381774668206634666130736952199200185624564777043026217885077414322799940140948292949754306185669816152287375935100063790925798267165853369538221494116555484375,-937663010299834201752250313805443639753242850857844416211345544289149150547733235323370081851762679162148697541498839033475290236714177219104268429927022113359375,-15291157627395488744535524408524995070025283367181137117036947141281072025854124432917816558123954521758842707661326719275253379199241236924939814827436210937500,-234046202213694218520672959830335543270490500771664766277384002463720824596103276962537114991465432492826484502170463465161149259950009876135539482638937500000,-3353362716266206858232075098590998798843641905153825027082988286912444147404832893011913777745915828849596856596542067898992076557647911725416375478800781250,-44842355694784702676176468047358344409587572125492123433503807072785794206720980604738434604795362362856883914147136221771443446223412362764008144199218750,-557792504632408158952514936630079096724565032528318798666359681528781410841056127946593879392637898003305767299582351182580488496049612582900905859375000,-6429620376126933019770445874242315702126263585629689057874241292244700834179705365147708287157989008126314049272863237159214228725227497023600585937500,-68382156512767908513949971351439441893400641405226422611908937356617611951481774306613540919681469894018042966897973526522021625611702093789062500000,-667688049663471057984541872931221075754600603789100195980925379027965731983002129888678649731708323497548064730202111764633281601979057812500000000,-5950445418216699274426772638985694059869624797405910196045670994425776099669570541317464642187482404454951862963144256074760359142196289062500000,-48072005756843644242537676189061642867754379399237563036211696147712582553546670394837356092044803433125416244678768804396505657666015625000000,-349176687381941239720608594901191678056470006930052387036031119545745382817856223944668304172505041741616882991191105426987287817382812500000,-2257825202348101901447340924060408066676952106481208758475602824797001293746936800087355803872249648769031399819021808836833618164062500000,-12837436387816040343843461229237309150324473766394653449335201160358962670642286943138311138786458139444980675248436494846191406250000000,-63185129075025582942509745065820481307435357798722362708747652826858567402861345378554903947199178894399557108133432611083984375000000,-263748219001422944024269452590758837401985634859813365579648724492346098408944500220483282355977608239758854808305664062500000000000,-907844430770449614093165572589911307777871739927488154425132318576251783078298939289008737182063481565540699716796875000000000000,-2473971512953247978194170777106378465037236537849222656152534285164110193327103067503449973407340288950344726562500000000000000,-5004408824672262155708587795327840162207229921790529746471918749715796514378807719135585290092777799358886718750000000000000,-6679972414930910303751693284327386135090654822361493768034483130850762493421442005200831574462698476562500000000000000000,-4413289778502707952913747716488615164693770838362362905114201253741241194931437142749427342001171875000000000000000000]
private def coeff19 : List ℤ := [-41980090122278912943168745145688547043293924486136207242093756785971625875989203319225871586075511773396390698089296081967250795380350601370010798124855185547518240185871852774117078379167177275213695439527604491774360964851512115200000000,-353450114031182999926860607421454144995111442766443181791450799223253243258377412231651103945605557125395435997945443976791406825119032284168240633216218916532329122811785589561259679379176137015330633936753705168003103908419338240000000000,-1465519830754049187300726025634995261654672204227365782580218401903795396287009629512729855255821619206870991206797451028107003560752496281063548696344465815929526366594261982491198531778145893929744814040856426842183157980345168560128000000,-3984719514891465111175824572675628040452746601376779430459834795682688947345820346739485062048401070093297549227168278572753797790047923367800083212442074394289281790600861778573213471434992870996496554186368560139597060268631111866777600000,-7986753037333328698711870537926297336475388925227421523187060523480670617437689195206105978896984128348844484273247024718484340914468081079075556586798525470354632302262282973174835439726218630467450660687511559569819792984404123619164160000,-12581993278554471723978489301916868317640347386752696194601915045993447686331174230957878036338939750479222357924090366312395778672254179790084368616022325416936377392385380974768869668669593783779657954744630989073701325113254513140039680000,-16223509135467165104814119910985842059149569483989300149138995194689625195534230716999018674868492674073970817298112904392430286666208681823060537435355584139380603939688864673833709701053597220895350170800949281769659620009623392973802700800,-17607311270830476060730853146108336351469126445770698424327357315531935444839423235948233849007902868057539892394036851908415053750834089258725322952396947729877432558538864620765059878772639507050405891637139631412053928261599072440287232000,-16414948635401496313447183011510365520296215918773284147653249112716509940072953554790040580328257607848158007364646301845302646249768147774915440487186188849233440492223698441015309211928953555015994151654420807042410649102267692599539138560,-13349857257843220605291175352395913302296744670151203539621630982047416192658988488651928376165887441283713702429662222696685693046785419875846020838499153293829783818155268592243491233385366782890078537129974886785788258361971118021906792448,-9584987175271389451898500355241597130758650366020496522701498787766522886278833816537375900462502032138757564881726969443945148941394918531654047600416323824517680799365665857748467635529207216584735871073651322274379805151100477440079691776,-6132754045795080584308514966647239719501717161228982335554046413601537374882618100716136321178201557572696398341449596615493141755557934811957225166227141336391878151905841029660724501405478806138024259417731541408606460066480680536469667840,-3522590758713332323162859397351716285812290288054988911141042486327599607425438885742148980081959505025508923693433218983688276434805917220964948530475999803578267923701541590826213350002124776650581513630027686310713962534618153642253877248,-1826695797839968633094280963452471044638571417271730547312624980131874644521961081296041561806432112931180919209680877962135623899308485683684752938579026524097543191761769348293345146126547138745900019335268593335273265740524604322836643840,-858707969946167645920321584030870630915106629077863802326776786768899687249263777841488014748926569774974707566256877646466340142728872270970384942342895912165778447257501193409214765931149764862886882308705816432104777879518479624272084992,-366848098481703022003918566506872645834272574587189502421160643847496687822454796602988286932390189295922388634436223963671563370718622623822735509236499466463016219907001509994426027365987399478728143587573465470158331177439253975586045952,-142517432469321473574273076347020540773579250137789660712876268104212521698001376244960966689091843749608586376485243723862965661449840809112714881329240023586451254847293729911175909194387558880679704497150393207367446868371257200417439744,-50254766369361123323560550759003705569119818663195167902839663370548949527110473379334786216967532328956358099383266456931409990592752239816912123156641323118946563372734323593394632573677208865503683934712897653486186054193336596201209856,-15990811072808620409041484424064004861072653061796210772189298727154785927280454066974095510649004826493208591282286481919495682040167894742380925032008742375474099237759623650192189828640418440186431565948849029431060707573705735638351872,-4530801030417945793555759459734014657156196233460894274750947378516439735333567202596453451027254920236811972664479483985459531482725701652625266160358117941826424665210816536825046433506731886146155741630654461114741623391973892446748672,-1109166623975836432328603494355610183768791287961501393462484944189840818573629217990651714115225858533959365098196419792443183081950478565633229873107210245583334554734038582497753889402110270464054589997053102213074530212998361009618944,-216351356914535221249287269899244434695444760998405329033958086625962486665509548758436351154076407277419967376158850332327638193680338422395930184873738600406525843602405311652941496776418685911278444219424702773063991872565669596758016,-23404704745268628382478733579679779142760982980963287283229703454988626021974286074180892911785101305472463598799088762237181756321711876375054554186881580358948587049877511719326908659379255991213425879192706372205681736331155310903296,5269165575609425841515771881508796208243220377542689897547377101872886201374655770444039791329290911295983996608483570955478082167070468010759897863550411729180856492549612035878551793990388703523038617498389240328741584903543392829440,4641577450047982433054376441585684738451758291757580927630752453411940373708738276755772959449678770016820465615592428610010583567644145150100649617152191326522079083797612770451337802533319544133514598747239983101026547352383775571968,2009761455817358275165672372923923699170091517578355374797856198304249378235158534288326006835481291061373898935512971699877813442721728065413222345480032260417624755781710894164432565512654677340337287400290822825213992650955421646848,687445545804135871117299504574694032566421311632115676469453960105050225459468010824312580271758740617211605924898380026766567738679198357990964472416376799318398314151635407292399188706819821623523603626786024998124466108150269345792,204647859339278572811354271423067433989998700251446992066995482024975662459155991319336426343031165612754187978847474283636436439017581174153129405138534915314780792297753510344104629046673029380908083624131825771194237747411225673728,55046203830912271285523311340590577795544072796681667756049950683937576026433716169522128689751282946520255191287038744034933456268040870220665966819763466459043819846092393091433525872826956823060257102741925853464962128526455734272,13632758593345466069477548824150063787898100127745321848812546114027047701041880205921139091000550964742289647222913686760879924140614721130443908339519027789174648263387925487113344277821699447370517676796455641828795935955759202304,3143206578260674041134112777832280194420350343903484118195423567862108620321260943620414187660333649605140443777065164873998764941745629121759784542018356487981817349554382913941511777182316867827173426134832557412314101459261423616,679530477169504708898802156337452797243273554149591750749037020756488193290363377323715861923929257115406345244772865686917075529465019902163669184813776692692256901268470032323730561160736002493261137714855221517289528143127330816,138441995961931512272403351646109575103802803835207166836152840262542947744493187947266895138579386451856592705235036111223187511459138107619522425941699291646249079177342682753161485372908243720721334570655531234101709159194935296,26678196388140307462598891849033052735658535526812214590148746193452823201507799666689137974484467094289742464813868849264897877791403313504515346859454842626183422021588966184135350942337183614547516431618661015732509167698014208,4876548605418709276028702778723906100071124670097522002028763055041152491427454822439529384137118942119233809091407122632988031640372466290306111730741480592809478272531051272828816494173472553123426816775971378144842093248993280,847464748400493693096126722849709848478206998271050061581429871283830914632817038438935631345082792597712866217298765859988209821968182512986853835348005664210433650700891539381547347514973995846655215605588860455508053476439040,140277829374051243646000203286987655590819731783993982911911411671196884287695594553794005321863400634353467409035689609198553893384015448882021083860545421662693098175372860195959492205742574992504401977897498466204249031960576,22150649446924894441035009771020920236905295178179072899047639832648108783718305151139913761582095663019015114055448947623271542071429264913007283541766144812216857277531586788681195201090796152170413163978862599243716445884160,3341053113552043551937663394756108339716640377274063506027421877537745964008973425317973537101958829635860882319632380728485690886918818870201334378007524139197460938422088883224791796088428170536217858840824740116137125170432,481913117751448425206757790283234953486633047218873023818590975380008199437400799772930489537715741169326044649881003806485320610035060410661393846489059070753430563194439001218511077402207860965727883025066905036314573152128,66537519389005471064280585644033364708694087615890312251427631251015480169006360087999278846366181311477010239343117968532008038836944010848968657222913520390967249586204349534799858815501746369488780365551495871586611466256,8801313081930088147927698575764793847882841111737513027004649413447872349941109336893620416160113646048468366989133150952320054956140320410785032071652298787739377525630615517340066646651225086502661448779764874703561807744,1116186793746086765461138766439379971696736976081138671450331692484590705887027830420691997368628992432155781264978220415316598647161258549021950403450355086820805767456305508731657350577555794059777582461457200621273535072,135806924181489012191493104659709409733127539651981932280692094604528209915588690779713894231023481873743984932459866003615374458236837464382661161411458940358329693849345699384366562501822287478115540781517679842327889116,15861937901468017333368817930594801852188188538444740778848982437488344086167356774547969364301447696674787433118859049397188946832438916900864598839430923898582490402971004372521190589486042514529599222635320360982873656,1779361257053402707518485123550274844493215123598450150405176924432084923244458839545618402735074391596717098719412127768134419223656965181859240075603511923747560779380440080794775017894273389360906729228536976749998846,191797780829070159467087462363978017360502412607373896672469506743762853615689160302279491395713911979208928104651804646046029027708419703303246059895041761151418803287734341400305497370498563036948545772666443679983076,19873250976784307755377952593548132122620269837065021125342482135878398820808408296931097395727052875372013117434372471214254229557011097348825866042317385031969010334121514413145448415324666538155529815781037777562030,1980126263735654084675311257025893328743800301628013126312612632839352959001275725292069776948141300229661993212029996762315166294080121285917961801108565378315643983109805464027748698486514628645500944244926441321484,189779080281941689288627237783101649694425950697077331439372664393580422206876117372305539063945529817027575516117726246833289036009226754174402919200901286824301254746536801032545171654023600306862252776826346930128,17500468633902016258666638209931911685237865309174173104879574238459785992584819329761293850662242874320169900632456073456102812028872595224787329308799782472501482932129657252732890336135966915835514094231518419056,1553080724343074760259926423017430747748445157132603254768088313165977522848361047014725657983639216882472350112584795031508183139195811477383322719085676028483066081223902600681909601929876297155980782296916243412,132666789271052400563389920100837145334489859896908714492445894499416974192491188939939515999219801126093605041182799697151962083539526767712143435189476700298514886282223319490250251406422471099515190034067778184,10909870601839527340821549864263173808633940320293814999227641715556086074859427440969953471166744012856902708088790291625603209287153554529135138079449863900074725704911516895171392419100537115504182890816175846,863807031278139023314122359428942663162833427567619904080761271990659547069757053188058986613166205953529410167178660959568655808374999020169674037549139038278738932013200569660952175481224885410237711698668204,65855182942096508103941956299061635650111261104601171448396681686059588015742848080694072315902075299131755756885141677261159467086901640562493154570518706832312440740975477189617627282691970270747559348398190,4834614476363342746480161232430918012362656871207320608683335937466404961309822142339436189802449248733634226199780764698030160990348669624872614182587528612954577210768106656794773052629765204354555736753940,341776008900780819348264141556966986525227365147657603994225906670079976306166588296619919943159189909524439110688452246445298203832724594812869273876005859233604423026404764188645083289244181934073673668004,23266186546506357339904478714194459862298953047247060933735875505689310067883384664825310017612531110175464049184444826594732332639973111820199089297414378602086044799410879861163244527438783992394289931952,1525091541642458003590138609078102286503909676850301037364380256282131773433112897923495399433289664600705861601467004385556638977830602504727565230866688232008711011445191053810335888551623239319414923652,96255177537738123084020571249428357534141219953544660154490852023622401278749269942234971036284906934784442235824303071883558738529317658795749053900445656122610303484564428297521246000021160745656301200,5848809504501804927524158442702844051514204579429382639187127573973550715283467029823195007543267423022352882978502867762892378684890500405420373104232456713229724814871858119202926127594274927461540220,342114165158970887272169357332468862080791484916823045649698055480905181337215962780219192093782162118976440363836548696374031542234821269172089720593813538375683028786686213092259348105762934707088776,19260478998393520634338333806945035329950572670621849125497896219668304263943850024404602139663498150642625134139097446191630558920890305884144250353022168351971245821557155996584128987422685836150092,1043457818087723082627018734265227186216519460818347104169206681886182573268948261887196361845637511303067286462418188289380114178244289525053836143406813059873337073956706802789411956494164438449848,54387703629184920434811584785609516967051102461647226156877776878577540154355125487776282880205252881203085094945034308166403381506259777173148291001363140377994886680430500040550926042965583967184,2726700181127801796335897618465502028636649180590532332695094846970257919607218228434231334732567711944940172605538162520496668505847101281749513357601322826655204391743561280952402524454345571104,131451021523378686322550821028702873530308000655257116397468144936082746288651801260559895077588669252555822482398105551339158373101903591617105383190768299821281187510234641502419339027409360760,6091795809363500891069439721094071994824705368267359356198423069348761798429861672171211461632252229963269242560515693077570484518040525848918490475201916140387536896655660994233676044860416336,271288674992164249543923732320665905141727894831056339364192876547394592459483545338618229279791773044774122612950047991301292195965648309598970056159986800081058898206949378306819273241218204,11605337253152332061525129000536930098478526048797292780658553562633723602158995134751667317750159680613197842102477432184445913196943401239726523276506858293410356094163060929867476848260056,476696979704708552850630180948376170215906869970338119235684659107126093122109667752940022663086308296705361582071076481607529389694090900154135998006785575397664777909715261115514064907980,18792624320144914342587454369293895149361401686057588958483385563024437403605925172635849161350146064589778370012427250786816425548204228407309692662245164172907042076084633097170635926840,710684546320573025428091944608233163512576441799492631866954001719656292526809596279337179664951875871526208443333773238306128214508489898802773083420782446269896588528637903469033973464,25767707667498231068250271201387094032550822074765210943928565708402090856391620795136184535430214535390203569069957422905900284436494337495512683260483020634023910597272204254237005440,895218483308296446220470988619309138372576885078400605384568084549929321821257877889401474363412553856826057553736644465407807661525595019907946906291748009313440557439159194533165780,29782413688842334293179433761821718525568692018422077881280279429876819652759440881009504053397887294211624886631778685886289351185697672485934373139223480929953505177339186010294040,948131025070392122724630835468251436286942211246582571748880556697789094682651312651846819282923841269578150210792954466092340726406350375462359161995163543818640649429899639664550,28862196573972591039081874152897427188228186097483100311658794654632451977834167460593224924574076838748279929407880310187441698964738222243805669071086753954219498194962818563380,839442055247762214917245581288953050862399942961373626176675432492285954833242701856487250587217209550429786531936767279607771696775152984840397533756150152085114356749091430550,23306152087491955809413504525217791956849773341725954028561909454595654966320705553585652417351484710030233309669052989099232589180367175807502108820199778445185929901567863100,617098953842519285743570397286391487586223284832477161539502933280282827169232395021895154110915676441986637481001959331095200472414543593357082022550245481716286024908971200,15566602261564612645712302631344347657243892611116354357624292792435848396234146676127165607702238271524507624065864451640132801244807797780189428743728061808264478708486000,373679217460746032013285664344299166037967309779973257483796473669618795143715943842686408660459273351889267975483436006439442426919132485566096528219484291232078189356500,8525859834249654720966118462455863247447501053592004285818532508409976316783558336467922933778226380300190972056919405608671095037796241610784486150980573231865550425000,184642404479544071536712087912051418039316135278478958569591641327728003472682716789107904001344274873788148497072495863862619923718602099199803387630358690730962458750,3790048699766996869352062057914356525831362799412867067948922886605682575350872641474751300305406349050564270293291424385414465772284022145340587005899479688709437500,73617966785919596288083097256692475851217248758236305127888136444851770138882421340224099986093825398868132457458323669372331416420325988765463937017785087832143750,1350783701097371976726303642397291378540128732005557068440989296713848727014406130435099178187327446767830855383769948865587878497445508721147964414639766363062500,23367400573116400134050726372319594380077808987555683033429506646038757911173775081118931943264056699082902392664152854130873732797208268886407829167748884062500,380301837964827689788227180541143378049313708687160896320212624409024412729808706103032748475562785874547995017083467804282362350262588402126091439676843750000,5809094468992747089237676881623858426430256421885671979558372043330746323098125645761741222706085806758037158388005216329354460566598370485586156628492187500,83061613099019347619965671680887347784979419623592092715348824833877636789503436757162585495429841337206746151438412023336060794338404780248854662062500000,1108447949292754399947157980010518806146939415847879273436321311512788464388905602021963544449261379872348275588929694211345780896464223371777357187500000,13759432912821062661420712118876461945664960660137776673875084360058813830144314171698316139703304984159412524709337520444260897512216992503626562500000,158273402647861461969199655856303244868290218698008450169573041220902093402751372870510689636419707940627564454390949952997030580814782475011718750000,1679785252680972528806150268234569107219859159127287034282462904884824245835878956504216667010448001135883725741731829732921785879689911171875000000,16366898928234966268555867719560357217120350578988069786569350185558879770775508281240230228948353307996606752815419822307088622959991406250000000,145551740630081063425196701642817036344051908000762834928557559630475093497652064641715326731614705396935973703269379935798061796742187500000000,1173352350148363369671802450806228379482339057575035056362014282109965269821661784684786109756580114593749674270537765316012517431640625000000,8504381038167943153703824862391701221054285327135587831652769548953698730722023943810087453237016687154683518585876495134685156250000000000,54870874624569957396628818558914305871053354428397258396312478757495944381331033016464653934714048182760169178406905979020507812500000000,311298223296856151272781559610605697427945443078406568377746039401774979947962216902045683941724930178611588322725950302734375000000000,1528806447535684976645269904112459243556434204569343499575481193220298740782416180950431121745538875678322961157833764648437500000000,6367351476584239174163236085991820742660726363013772121050521539923262274823836062163786942305949973767467484433593750000000000000,21867775132217779459306595790827974849444839227031501640591043306115601668133541653676923695824671115784905625000000000000000000,59457112016786020494468712051583265395146396666995079329158474988598366963261847019253244574965005164480468750000000000000000,119996831259874811670110065270156601750256193620727542058829572958908198090175692374158043149145923794921875000000000000000,159805358599821966844333780626210590877401174498011861116210722618864805669624930070965273274651406250000000000000000000,105334452789106242871143700365764174127098101008649728042399915171979202206385487951452194917187500000000000000000000]
private def coeff20 : List ℤ := [-391592778668524300589580278729004099325663625953482369190359488020176013584123936581003549337180705603253824483284430491334469585216809109785396492179996638904901379936713788033370183981227668993121245904903265155971113025536000000000000,-3307718619811933429485395202196869541389915252735917825362091268122903510042264403039459923064140441198153056573196991235526314823721267097998070489590855664919904999613738985857264796181150217520617192652150643189890579378995200000000000,-13755684451005773569305738318659413008078998161663510484697026232432111136172494033152917656215404017839505766311727335033913672303201604679072726025905277392411626792051804602309782811607900796404011877547080132070153830782730240000000000,-37498020265548248488247854283282866472089101317280437155856864644445636910188090683334125368832303967796342057338435365375879344806937867435083502802598854768318463878967400042373842632607680615706588651088261807872661827725819904000000000,-75321566232440076314910483340322478346834576521349515537805805056988409898661711026334141027282514370433256954642063589541028961398659325062523039946863398241022158006640475691124965203591986694109306538990862456081541034451927040000000000,-118867889941149781865578359870420938052261202576808695581394229500945556088921141275691612521865967163593941931610646812691431915339329525442350165583794762401189277348932726870787605228558817069351847973793594823997166860033117388800000000,-153487334506637612681020107820998640942678265555809457192556478586497759934211654835471363030236482304420412396070342775228771604475335727722976293471468705622852347337974644759433295436445812970792984140893172541121438310165525823488000000,-166764466644102422357151209957732847729298926072723565425446826152776533008166037274926816367237871980945041117770042550029541391951875288009074327014874455551283114811282483472014033164876294570222975724347478371359164586779219276595200000,-155606565131240800176575241692344811855116251545767110072975685843679231883674388518641833023398382800787697019425606929278591584525389368022073788540217831203430091177125829155728725730118636807740247012178912860540619842163427109765120000,-126637935275817935606729396674200472251104291895101324661944621825710616369798714797773836231410985985994692548497886896621211213348804519291638750741590226702895750785618901257869938618708269361560322354786333517536603425196806640762880000,-90975587624823234246002901909013623296988862960406976445095069699968193996003818615592046824597654989535076626049053725234843297069359379462616050179400713928973883756732770086751190828910714275973181985198733548440794109306597145155993600,-58238522430206995604746570221973607253535841748501225922192686730715920285994992902708241340129567798857677922977789406415687725452165633465170655689818793153668922157921098745508614529150459484845091677644864941834604775220699126625730560,-33469180664978088246963165928517657793015760150745658831188145409651680344988744139617105230942302460062358734566696261668876872643657936542254178807144332124644103100953281036689381892068019258738068234457991586314140636288442908750643200,-17366856498833711056249307608678263769440340024071305230018420339615144183226952389757980300042027227127840705781378538803603010969557525509038179140938235805836846142030925598597369025064394063184609753508692105896948425797738253548257280,-8170803544263504005339197933226260602986537790725868563710750408851556004264973826544106694412461270533410511411425087753913633270792469725019764181655142341092792520307009832330579054583821320432010542938898030275520321670303722976051200,-3494855859679877619454147572708287448694416423420030995830439917704473949952054136789195117193222658570366692634549577067035870236246184011007127495248789038171151296557396290886109864355330189169725014141492487002293711831776580851466240,-1360178721332594740069431518503601557026105906416103354802168008784168358311172293280713125336375991743436951053946987868616827230117699917739512001921191865332915432375311615464965993050469629607281722043625758542231376737194612841512960,-480972028564234814665582649422906923878228378460703084287481653653119793845104345567077400203992883133321070679171785929143684485696922799678319970553942671399841430023462793863138829086379847377866751082442071305769840631900685562019840,-153732238485345500884261306054188390580100972041787314620597726065740984317399460250594444564392293810478408337619084472367227462933488628741136688621350186050625874977336616108460335608963540334892422624753437788556381145610517458452480,-43893374835750591159390460626378065885027428374394956202497913402151936822046134301736426250465068706438530974463454490219830539916985356452781843118581731715486974941892525245526703850577258721835985678706334248984052350746470572359680,-10902694451883898341203220208805853893281325403506755778388270781708176593448180451142799943665775598581092207619401891457293520670737496864969749399900756893098230000513193840722229418656864175382967795260260925558707350111997206200320,-2200519067276494336956128651132280670913242609918909868879693255614330503290063413403196128906262051810423685621339763703569318876816638943657456065230481047685299682959029493939967118661290020582524877724452829107194029975583263293440,-275849597097806409336243098804711555945375232190532042422823931834738478927315689474460261576585083814982405039870653088157092245175249572025801715576780651827941701583267533681437472606600147882211811098907172422309952358957669416960,31686943538044910287945358854610915509582312840500227591871293111682193372924062995387377370155913248174998394845387979097622931605729589910959640690851155051134982295517826989355111058075978824349715154986531657136379782952680161280,38199662851946370495055198801051584300509993729213296835327973895006876861307950777871578487187565731297666466747699435998840273821134908667066772249191626928296056135794903673021462017368611034196828366756688994063798343875522723840,17319119031887761306081539342230766278738627513976103601175331646944708950188443610075848894375354197113378031892183070929721852062025259917900786733320568256669654347265599160827444026632705582924075283231115060738541995916378767360,6029186481850486506028242280051202343672904082271768652795919925771332230010630962899997027879453469015306765318848321815144646968284420697549431601477161999697323859026814342506384407118018234934048522830797275925360807532361154560,1810529241645382325802845476342834726504260057449789875344036457139643006683888614208568959599778795907831953801836431378691132630595811818289106240583612221707462446956022565729822288093794891076321731561744298333984506926446673920,489325091688500864501002132343980878002318774563443102362350662350394854603823634416509059006577468216622581436132146126703497082786991146601689773711289435291554526368776058720625645431985624939428110941143787772309810524735406080,121512256967032499473286036273961112901343486798495695009541338533727416858565754064929294345674351493491517412229491431351777011274071679938038556950856540065918226993339612050277923571580298272411171435408424202062664698512015360,28056660477622410911385390578341109548360747093778404324975688816475543806747527964186222528912163293521151923257112437897867159407364716463971892719288332430010490891083934448404961128806142874546746416049146735919124297056911360,6069465081084699415518886117460838830555331078382993898228967774468989049271866549530838101362216275540434445479262360473764316312325155822014937322379161353053216673911451699632758912676000968340336496214459209195342989119651840,1236656924224334233939311816886818914802487510756687013969411534319027471473743190456466844364802881191022664662137671698634084913995835672664127754096603672767918792244876601364694677522129049623825658819132524486435709270917120,238235677586493427616571785101638420162225804347807491215055661878166830332357497326398554441887644601300550889881215386961818973203434555846013968731646037591324076404289816401180775152345134888915514536823632079205182356275200,43521597102019040403111935599274723395741066045805861742513143830209570243421240480963954678668288869937632736526175166478802755241719585318665292019331470399850947550732779674205001462368879519195902814458961212950698771374080,7557160535465100847773552360521912939091356167012726516235731535246528885384625250045547548993912149557233062210103478158376692660292001790217066409749581701533165260763113455781622572103509193545788555436294803505492310630400,1249667819918564983690975806569444266946953320566284483741424520449380296540903766176906876688931389672519489769768342744616216665748429119062657537644222357109242136254462583712218844126379739008703649627613118250441200650240,197105884636640999402044641885123208057305899592218158460669802128191527674716909340247785724607590650450927473881692023129309725566612628191184317953762715023595074450995285582002052803124518259546327893487696777869803960320,29693025143066898402127170482716447426190695661668150333748632029176191275619080158612347523033364419086570868828760445280684242881981300579272763252227185053851311698629630320281970020776407429686533750100837916632937113600,4277172157151305277253677749564664158665739392612094896720925581349065773034214098121482184936475087304385120229535014427515035200923730355249201923195025540329769332144439083241444641641918836139092436264151474785522434560,589708184803455450344450480207302671307758406249929998811971483826657367183635667133400609566984787664363063327505454865449557830286120672047124975918820510782101240125001738346904571392197274622895826117573292999594561920,77888168260111507308866181526052574489680452636899314822749414161510050805564923701179952670882021034097370436839831489157489206046395804948575013539860712758336322218905777722142359148526846922551028295672896212127382400,9862555683250206386297615714729612616321901830697736809955959516456600619363809286798777018955183740500535814844627077821388401215477856474138665203696600229964383965247057835896980644460083298031583046258472914871260480,1198068237926262228148731052354376124459767702486049611605830527306432994836124336937901789805859581370715060924103506251684424117234729574349579826540665334255159122503865199788063205809480451686979076035427430121233320,139702503269466377873041991440833102777365878417512818299444908433681477968522730788793238536246578858556761383744066221584690277732052166655650605390250577770309251397367497389223788870123350510610350027663917782390640,15645299982307349977573944061467172617364862070691123448753144982983329789919993983611089573480727077787632017088432571288694111042282697383080527681617161605101710146018128369137640549969489800059069535894909932661000,1683528854879145626144479434151030295983291009306262463280131338801708747057713970862471391863741183205481181193400374613055634377348839509678065711795270795852737170344510874599581141908010229618601302563354016240840,174136611170102547293188663113665666427523360308098410130797510186167614761351933556785845018854897717725458940184481940541677532454176126689107648455470435297263988080113689342920149453392395823053453360766060356240,17319944872363551343056794293582544362513558832233119670920406835918017512295076814969081261037224254270001196308534349493201966985575414815133141548606696453830184826551905135122802226074220371849983477634227757660,1657004777004486295464042493386821846842168127047562024771516613445311550296387950803984612692574135341024420299555134936872853478090899724281337798415083893035273651020009012909403758868857359752313211269635248700,152523639801482733068117007889171989886119215702032814450135982371127770918160556024340663813763427548735559221033866811327307650788333426601798130025121418359456524425055005784108548545251490559237619463758130360,13510909410351845788397604602430018252629835072461639521181066507406769093863782238326355331777706711127481142679366657977970547477805171105686987878151051725885639542515050411906766677042341892228291428297220240,1151986730050753586881291678085117661466844672292277949824663497723220201377793042572687755661985766306780545590574670872462975309986910303412522811743990548565501135757462207720250354466890783167699811789313520,94556570083845269691889724799938515631791011935369322456587451015495883001871579760097229759763932651072631963092016843425980028978765000483309547230080951148629965851360049137369615094284048114632823007761720,7472540275720104192961260515961047949454120116408556791560308186511921946318555421157545907676548213212003846039075503965757643692110394560410827132679032381936046268255876775602860841606049657124587161568600,568609107204062322822058852033406535528809294409353898751260744812083313895229735511640884809803767503737728035591235706239978196588994102192413211313997566144579502247149984280953818323281897919247196964080,41663062349344863123375905908359268405346512501600331004520775099694600892564207471518353743499651547184699580642147283282116326430252390280225358024862812153919836799738061974568143783277589032063537061020,2939610425240055378735526994803089396130746500911001992263785956238464987876568062500130926791722849499672131951374112112593023407480666683348625088193003135687885154379035381630442028525452126999895943100,199721953350436707539751098481032013691843942961069351452389796915776306492209108734309859519048725518187773037760040199271135776237258317466736204598850412992622817416419153417043347233870618166671837960,13065996772307530425244896821947795387794941457488883788424148604048792729365276532649183618566671782556422691239365456591828132193314296652517096468418268749319898330560805688960647568907235473385847560,823020180414500581158041409214831259467599619896860207935602217469097992067716402314143647523311837380628439303625261549462787946896665562317981882155898874351683379476723622914298983606914657612867000,49909977235396941846052941915952485052346609439107339717752192172522866698543709719170791855812349966211760245817407965104883154985467000620141513004432731313790525766800880576867797119053680970623720,2913521587268368060421764169996599024754307953833366217216603427291901408848008881822751330756102374445550227614633221166096849793226177559259581902365695076870306576928279685458944469177122536216560,163694969387111401231871470852962441727417691019194477506917687235489493199357488268477734072624344329798027437853623784525268138976975399907284779908504894197037238353267449707673478174579545995440,8850299578352804738005089190687493500646328780542302799843152495311114869185925145947510217906920068954543674701690301099782521471021300008376898211938259311128723251012961871940772496351433681720,460354455405085546631630542860178709570402953583601354715889233260537555026637398237780999061452184569389635857268723541412581524891875472371480188151461547640636366165014422444809270938950809720,23031979210638114479609786470260466834526925358758113979588881304270682615589598987860788783912811166476414588045336539148711524554511513849287606381875956561049779899425930308164245617456568880,1108035635784572023443844952938665726820490271162700806183805064200405302910850587248578792808247219645058720437039898461570561964266483996049771663646351494475989429301182719052921285061461280,51241824746344263274296652278060933110050231159609149867906271327696641472585386272372322963336052080509835133342796342016794457445480412154057364793957924030856352154893330790592144962972160,2277162094759687892938148621337328613360337387201818192004523244415916292510050176824221514235015938139378598691631078118189336191717018096890718147570031344691881815027572715704088280408720,97206784218295643694919106420506354340266668365344100121168534337384002746287101556031577992888599046768727259413752992021621009633492723334049224263954911526632972708492267785122766896560,3984292257513357633741781575450545327198366303461647094162666516970743408440773138840003185969869511781206488569884623330098705962678803190503106855707498744312333962288559968797901125920,156732693894468910228992069356506933625000586707326580497756616147225009439057155811965023862553378971479795884747873593180897439198006142416542856732871627568251769621286748259250980760,5914333063198903964857521547670393935323523127795843779721462112289228494039951377860657050026993415717898366942293904307992667940143597039971237855710890426224390678310620139806526040,213970920080738568821061565593258746615048215561364613521846674166486825247653748449167178836960240811776393517166621999835879266307084582502401784784690992382087527872005839235627600,7417394266503311473100815005704002745683466140182376895824047791360660098399169195393018977047581342280761070589446889610047672773467318646831025495096091537803689200217485155457400,246217453119850469518349388875408223319792356054140695423770515824046392519750247185155362338356082223868860583609241567162555810226382031977283628552183998832499189048432279748800,7820907737992734014023824450788722305244662981728768400194848924109332923437360509172548828682174885011211658833376564886503980074017211402006861637084433779677063350549123910200,237542473214399909978520892425413374445557880799572178330742235118758177403673220655379451363634039577477404476741272061975291015604046122671549703584371666038994148548230517800,6893168940197617171195764547176233498239830727243018078582860284556877056102837771020859887729014871490618222110196306746834495894414730490447611613116559934496530352403278000,190945000920841077921531546884541502141682871731181872974690177337966187745302159811789294189612821277986695100362241950217542491968203720859913405242796768483943927214331500,5044234352357297376622992213138665277341280115585513787333762998543787764728938629289529892356609034362258099136792218731430968914831292102347444336694155676374077280519500,126949273332782200453343570165543471666500499385353037354230716632122260080204024776949057766194094614126650829421643489964018116596457988019437954893799033042474041295000,3040356466525967585632010237917720458300992461570705965157226575705726946691478598797572135343173631283472862489619749400208658329139775439284870638154191368292947090000,69206383988398905771821846392832311162266768820972187106247358347593290149019668460220061632604195587162962239563511324483983730083983289385222540136516265167570850000,1495254371862241998896898774578222567528219159031955429535844412134590515639160010000361507263158738764436361221308977931703368248755780593081949450030703900985275000,30619448486429194434786401322407247349776849915779154251217129990328736921878069002042525503817967597820595938253664431844526125363433587464682914731377801438875000,593333173111156513516306207384765330429585780300770442696411668115399070011624289723785046597254651881476871244140575632959547776283021057437712956070398591750000,10860659169470797462848769941521120123358013090086986622441437525575888201408545087468750797357885573512514530557879993369347111123582301864087527128461169687500,187425936239659286782297172325771323928777761966572168752013172140837183201503438042837296640911063921909677599935984780475498249712202869349638410858942187500,3042916265326307898810365933805029951059573931709698619738276727602598134391077454060586387726279148942776898101465713884891890737770452899105414220390625000,46366649855399223389314520383920595951582514633965092921492697074939072371486627858756716739589772018558337023681795998816206386130341037556264187734375000,661343030738365867090285027578493711140781732449171353978582141810549004172347407136189862299446201057268102123070103093339885284687356645786251484375000,8803681806799386951939047637639829440461693905333757222227539939738693396212551708670017563424352500308518699285385960704171187055653514727499609375000,109009835357842170592983617231689247233138982138307740121038560601712107785582197907845748367569802965628699831538468713039718289575962603414062500000,1250785209046436626436715914282821675106784827282922715548409966834201824329107300582393895802542390069853796753963860990655044954376350410156250000,13241335059318251486258867337514414444220854050150498230865949743491396822419943296996122094330407275829755789531272634911673897049072656250000000,128688938442333885748373941151125289747032557944644615849170051556783951365589309868805674142811511557002608328649838939736742343097656250000000,1141517701870606091309746072264308186582221689808124799397946135709512398554512383205606421846959012980949645036531864517860510585937500000000,9178628102034768576028384669944070634784618948343541942557307148576449668082276072501871677216012236568262164344100831795720214843750000000,66354409816200384561739778902309802083699889570586544298809441426664320303231233212170035436759742884544952476831054219895996093750000000,427012331173175239907855438565564507706379332266988870668406899978913274639494177471218983214780355622441815800136405744628906250000000,2416241566177994162804666998017833356631716063025618571662960177961928522226606973494079447436038639546307760329908544921875000000000,11835187202254477089898691181549107063592736608703653185744648330294685774768490380194974980319840598722738470395141601562500000000,49162518884400234801653788362980455278374595887064583889509669108708715934410441906106082762308077246615228027343750000000000000,168393899512001614569305114614032610939275973188764905354242408424319460989495376825607586184380266017281835937500000000000000,456631435324014542151783979866975561018077202058498368963356143135835094439286356144102143890751332636718750000000000000000,919106447940519032915249306012541113189987352265169004522848429811331390513151800506326388920740048828125000000000000000,1220717640060936280956793541353048929850539278474963595444773743718652001794440975534489291064843750000000000000000000,802446313781916527713131287702621946118065777110079187727779953062309818738335357679930382812500000000000000000000]
private def coeffs : List (List ℤ) := [coeff8,coeff9,coeff10,coeff11,coeff12,coeff13,coeff14,coeff15,coeff16,coeff17,coeff18,coeff19,coeff20]
private def known (j : ℕ) : List ℤ := coeffs.getD (j-8) []
private def a0s : List (List ℤ) := [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, -120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, -120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, -120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, -480, -720, 0, 0, -120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, -1440, -480, 0, 0, -240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -2400, -240, 0, 0, -360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, -3360, 0, 0, 0, -480, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, -720, -450, 0, 0, -240, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, -1440, -270, 0, 0, -360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -2160, -90, 0, 0, -480, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, -960, -320, 0, -360, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1600, -160, 0, -480, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2240, 0, 0, -600, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1200, -225, 0, -480, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1800, -75, 0, -600, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1440, -144, -600, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2016, 0, -720, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1680, -70, -720, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1920, -840]]
private def a0 (i k : ℕ) : ℤ := ((a0s.getD i []).getD k 0)
private def a1s : List (List ℤ) := [[0, -13440, -20160, 0, 0, -3360, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-480, 0, 2520, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 3840, 7680, 1200, 0, 1440, 1200, 0, 0, 120, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 17280, 7680, 360, 0, 7200, 1440, 0, 0, 720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 38400, 3840, 0, 0, 16800, 720, 0, 0, 1800, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, -2880, -1800, 0, 0, -720, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, -1920, -6720, -720, 0, -480, -960, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, -11520, -6720, -120, 0, -2880, -720, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, -28800, -2880, 0, 0, -7200, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, -1800, -600, 0, -450, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, -960, -3240, -180, -240, -450, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -5760, -2760, 0, -1440, -210, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1280, -240, 0, -320, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -640, -1920, -40, -160, -240, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3840, -1280, 0, -960, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -900, -90, -225, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -480, -1140, -120, -105, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -576, -24, -144, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -384, -576, -96, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -280, -70], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
private def a1 (i k : ℕ) : ℤ := ((a1s.getD i []).getD k 0)

private def radix : ℕ := 2 ^ 960
private def budget : ℕ := 2 ^ 880
private def ev (c : List ℤ) : ℤ := c.foldr (fun z v => z + (radix : ℤ) * v) 0
private def normC (c : List ℤ) : ℕ := c.foldr (fun z v => z.natAbs + v) 0



/-- Forward column solve with denominators cleared, used to recover the low rows. -/
private def forward (j : ℕ) (y : List ℤ) : List ℤ :=
  let x := 120 * ((radix : ℤ) + (j : ℤ))
  let d := x * (x+120)^5 * (x+240)^2 * (x+360)^3 * (x+480)^4 *
    (x+600)^3 * (x+720)^2 * (x+840)
  let z0 := (d*y.getD 0 0) / (x + 0)
  let z1 := (d*y.getD 1 0) / (x + 120)
  let z2 := (d*y.getD 2 0) / (x + 120)
  let z3 := (d*y.getD 3 0) / (x + 120)
  let z4 := (d*y.getD 4 0) / (x + 120)
  let z5 := (d*y.getD 5 0 + (-480)*z1 + (-720)*z2) / (x + 120)
  let z6 := (d*y.getD 6 0 + (-1440)*z2 + (-480)*z3) / (x + 240)
  let z7 := (d*y.getD 7 0 + (-2400)*z3 + (-240)*z4) / (x + 360)
  let z8 := (d*y.getD 8 0 + (-3360)*z4) / (x + 480)
  let z9 := (d*y.getD 9 0 + (-720)*z5 + (-450)*z6) / (x + 240)
  let z10 := (d*y.getD 10 0 + (-1440)*z6 + (-270)*z7) / (x + 360)
  let z11 := (d*y.getD 11 0 + (-2160)*z7 + (-90)*z8) / (x + 480)
  let z12 := (d*y.getD 12 0 + (-960)*z9 + (-320)*z10) / (x + 360)
  let z13 := (d*y.getD 13 0 + (-1600)*z10 + (-160)*z11) / (x + 480)
  let z14 := (d*y.getD 14 0 + (-2240)*z11) / (x + 600)
  let z15 := (d*y.getD 15 0 + (-1200)*z12 + (-225)*z13) / (x + 480)
  let z16 := (d*y.getD 16 0 + (-1800)*z13 + (-75)*z14) / (x + 600)
  let z17 := (d*y.getD 17 0 + (-1440)*z15 + (-144)*z16) / (x + 600)
  let z18 := (d*y.getD 18 0 + (-2016)*z16) / (x + 720)
  let z19 := (d*y.getD 19 0 + (-1680)*z17 + (-70)*z18) / (x + 720)
  let z20 := (d*y.getD 20 0 + (-1920)*z19) / (x + 840)
  [(-13440)*z1 + (-20160)*z2 + (-3360)*z5,
   (-480)*z0 + (2520)*z2,
   (3840)*z1 + (7680)*z2 + (1200)*z3 + (1440)*z5 + (1200)*z6 + (120)*z9,
   (17280)*z2 + (7680)*z3 + (360)*z4 + (7200)*z6 + (1440)*z7 + (720)*z10,
   (38400)*z3 + (3840)*z4 + (16800)*z7 + (720)*z8 + (1800)*z11,
   (-2880)*z5 + (-1800)*z6 + (-720)*z9,
   (-1920)*z5 + (-6720)*z6 + (-720)*z7 + (-480)*z9 + (-960)*z10,
   (-11520)*z6 + (-6720)*z7 + (-120)*z8 + (-2880)*z10 + (-720)*z11,
   (-28800)*z7 + (-2880)*z8 + (-7200)*z11,
   (-1800)*z9 + (-600)*z10 + (-450)*z12,
   (-960)*z9 + (-3240)*z10 + (-180)*z11 + (-240)*z12 + (-450)*z13,
   (-5760)*z10 + (-2760)*z11 + (-1440)*z13 + (-210)*z14,
   (-1280)*z12 + (-240)*z13 + (-320)*z15,
   (-640)*z12 + (-1920)*z13 + (-40)*z14 + (-160)*z15 + (-240)*z16,
   (-3840)*z13 + (-1280)*z14 + (-960)*z16,
   (-900)*z15 + (-90)*z16 + (-225)*z17,
   (-480)*z15 + (-1140)*z16 + (-120)*z17 + (-105)*z18,
   (-576)*z17 + (-24)*z18 + (-144)*z19,
   (-384)*z17 + (-576)*z18 + (-96)*z19,
   (-280)*z19 + (-70)*z20,
   0]

private def reach (t : ℕ) : ℕ → List ℤ
  | 0 => (List.range 21).map (fun i => a1 i t)
  | r+1 => forward (r+1) (reach t r)

/-- At distance j the column indexed by the state with b=j+1 is reached
for the first time, giving an equation for the leading coordinate. -/
private def recover (j : ℕ) (v : List ℤ) : ℤ :=
  let t := [5,9,12,15,17,19,20].getD (j-1) 0
  let h := reach t (j-1)
  let a := (List.range 20).foldl (fun w i => w + v.getD i 0 * h.getD (i+1) 0) 0
  show ℤ from (-a) / h.getD 0 0

/-- Only the checked outputs of this triangular solve are used in the proof. -/
private def solve (j : ℕ) (y : List ℤ) : List ℤ :=
  let x := (radix : ℤ) + (j : ℤ)
  let u20 := ((x+1) * ((-70) * y.getD 19 0)) / (120*x - (-840))
  let u19 := ((-1920) * u20 + (x+1) * ((-144) * y.getD 17 0 + (-96) * y.getD 18 0 + (-280) * y.getD 19 0)) / (120*x - (-720))
  let u18 := ((-70) * u19 + (x+1) * ((-105) * y.getD 16 0 + (-24) * y.getD 17 0 + (-576) * y.getD 18 0)) / (120*x - (-720))
  let u17 := ((-1680) * u19 + (x+1) * ((-225) * y.getD 15 0 + (-120) * y.getD 16 0 + (-576) * y.getD 17 0 + (-384) * y.getD 18 0)) / (120*x - (-600))
  let u16 := ((-144) * u17 + (-2016) * u18 + (x+1) * ((-240) * y.getD 13 0 + (-960) * y.getD 14 0 + (-90) * y.getD 15 0 + (-1140) * y.getD 16 0)) / (120*x - (-600))
  let u15 := ((-1440) * u17 + (x+1) * ((-320) * y.getD 12 0 + (-160) * y.getD 13 0 + (-900) * y.getD 15 0 + (-480) * y.getD 16 0)) / (120*x - (-480))
  let u14 := ((-75) * u16 + (x+1) * ((-210) * y.getD 11 0 + (-40) * y.getD 13 0 + (-1280) * y.getD 14 0)) / (120*x - (-600))
  let u13 := ((-225) * u15 + (-1800) * u16 + (x+1) * ((-450) * y.getD 10 0 + (-1440) * y.getD 11 0 + (-240) * y.getD 12 0 + (-1920) * y.getD 13 0 + (-3840) * y.getD 14 0)) / (120*x - (-480))
  let u12 := ((-1200) * u15 + (x+1) * ((-450) * y.getD 9 0 + (-240) * y.getD 10 0 + (-1280) * y.getD 12 0 + (-640) * y.getD 13 0)) / (120*x - (-360))
  let u11 := ((-160) * u13 + (-2240) * u14 + (x+1) * ((1800) * y.getD 4 0 + (-720) * y.getD 7 0 + (-7200) * y.getD 8 0 + (-180) * y.getD 10 0 + (-2760) * y.getD 11 0)) / (120*x - (-480))
  let u10 := ((-320) * u12 + (-1600) * u13 + (x+1) * ((720) * y.getD 3 0 + (-960) * y.getD 6 0 + (-2880) * y.getD 7 0 + (-600) * y.getD 9 0 + (-3240) * y.getD 10 0 + (-5760) * y.getD 11 0)) / (120*x - (-360))
  let u9 := ((-960) * u12 + (x+1) * ((120) * y.getD 2 0 + (-720) * y.getD 5 0 + (-480) * y.getD 6 0 + (-1800) * y.getD 9 0 + (-960) * y.getD 10 0)) / (120*x - (-240))
  let u8 := ((-90) * u11 + (x+1) * ((720) * y.getD 4 0 + (-120) * y.getD 7 0 + (-2880) * y.getD 8 0)) / (120*x - (-480))
  let u7 := ((-270) * u10 + (-2160) * u11 + (x+1) * ((1440) * y.getD 3 0 + (16800) * y.getD 4 0 + (-720) * y.getD 6 0 + (-6720) * y.getD 7 0 + (-28800) * y.getD 8 0)) / (120*x - (-360))
  let u6 := ((-450) * u9 + (-1440) * u10 + (x+1) * ((1200) * y.getD 2 0 + (7200) * y.getD 3 0 + (-1800) * y.getD 5 0 + (-6720) * y.getD 6 0 + (-11520) * y.getD 7 0)) / (120*x - (-240))
  let u5 := ((-720) * u9 + (x+1) * ((-3360) * y.getD 0 0 + (1440) * y.getD 2 0 + (-2880) * y.getD 5 0 + (-1920) * y.getD 6 0)) / (120*x - (-120))
  let u4 := ((-240) * u7 + (-3360) * u8 + (x+1) * ((360) * y.getD 3 0 + (3840) * y.getD 4 0)) / (120*x - (-120))
  let u3 := ((-480) * u6 + (-2400) * u7 + (x+1) * ((1200) * y.getD 2 0 + (7680) * y.getD 3 0 + (38400) * y.getD 4 0)) / (120*x - (-120))
  let u2 := ((-720) * u5 + (-1440) * u6 + (x+1) * ((-20160) * y.getD 0 0 + (2520) * y.getD 1 0 + (7680) * y.getD 2 0 + (17280) * y.getD 3 0)) / (120*x - (-120))
  let u1 := ((-480) * u5 + (x+1) * ((-13440) * y.getD 0 0 + (3840) * y.getD 2 0)) / (120*x - (-120))
  let u0 := if j ≤ 7 then recover j [u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,u12,u13,u14,u15,u16,u17,u18,u19,u20]
    else (120 * ev (known j) + (x+1) * ((-480) * y.getD 1 0)) / (120*x - (0))
  [u0,u1,u2,u3,u4,u5,u6,u7,u8,u9,u10,u11,u12,u13,u14,u15,u16,u17,u18,u19,u20]

private def rows : ℕ → List ℤ
  | 0 => []
  | r+1 => solve (20-r) (rows r)
private def u (j i : ℕ) : ℤ := if j = 0 then 0 else (rows (21-j)).getD i 0

/-- Signed digits, from low to high. -/
private def digits : ℕ → ℤ → List ℤ
  | 0, _ => []
  | k+1, z =>
    let q := (z + (budget : ℤ)) / (radix : ℤ)
    (z - q * (radix : ℤ)) :: digits k q
private def coeff (j : ℕ) : List ℤ :=
  if j ≤ 7 then
    let x := (radix : ℤ) + j
    digits 110 (x * u j 0 + 4*(x+1)*u (j+1) 1)
  else known j


/-- Simultaneous signed coefficient check. In each radix slot we reserve
the high bits as a guard; the bias puts both signs in the low 871 bits. -/
private def bias : ℕ := 2 ^ 870
private def off : ℕ → ℕ
  | 0 => 0
  | k+1 => bias + radix * off k
private def guards : ℕ → ℕ
  | 0 => 0
  | k+1 => (radix - 2^871) ||| (guards k <<< 960)
private def clean (z : ℤ) : Bool :=
  let v := z + (off 109 : ℤ)
  decide (0 ≤ v) && decide (v.toNat < radix^109) && decide (v.toNat &&& guards 109 = 0)
private def unpack : ℕ → ℕ → List ℤ
  | 0, _ => []
  | k+1, y => (((y % radix : ℕ) : ℤ) - bias) :: unpack k (y / radix)
private def us (j i : ℕ) : List ℤ := unpack 109 ((u j i + (off 109 : ℤ)).toNat)
private def zsum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => zsum f k + f k
private def allN (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => allN f k && f k
private def doto (j i : ℕ) : ℤ := zsum (fun k => u j k * a0 k i) 21
private def dotn (j i : ℕ) : ℤ := zsum (fun k => u (j+1) k * a1 k i) 21
private def edge (j i : ℕ) : Bool :=
  let x := (radix : ℤ) + j
  decide (120 * x * u j i - doto j i - (x+1) * dotn j i =
    if i = 0 then 120 * ev (coeff j) else 0)
private def rowCheck (j : ℕ) : Bool :=
  decide ((coeff j).length ≤ 110) && decide (normC (coeff j) ≤ budget) &&
    allN (fun i => clean (u j i) && edge j i) 21

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem checkRows : allN rowCheck 21 = true := by decide +kernel

private theorem top_nonzero : ev (coeff 20) ≠ 0 := by decide +kernel

private theorem checkBound : allN (fun i => allN (fun j =>
    decide ((a0 i j).natAbs ≤ 40000) && decide ((a1 i j).natAbs ≤ 40000)) 21) 21 = true := by
  decide +kernel
/-! The statement uses coordinate vectors; the moment lemmas use a signed pair of indices. -/
open OMA.S_oeis_a271671

private lemma step_mem (s : StepD 8) : stepVectorD 8 s ∈ steps := by
  rw [steps, Finset.mem_filter, Fintype.mem_piFinset]
  rcases s with ⟨⟨⟨i,j⟩, hij⟩, b, c⟩
  change i < j at hij
  constructor
  · intro k
    simp only [Finset.mem_Icc, stepVectorD]
    split_ifs <;> omega
  · have hh (k : Fin 8) :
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

private lemma step_injective : Function.Injective (stepVectorD 8) := by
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

private lemma step_onto {v : Fin 8 → ℤ} (h : v ∈ steps) : ∃ s : StepD 8, stepVectorD 8 s = v := by
  simp only [steps, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at h
  let S := Finset.univ.filter fun k => v k ≠ 0
  have hs : S.card = 2 := by
    have hsq (k : Fin 8) : v k ^ 2 = if v k ≠ 0 then (1 : ℤ) else 0 := by
      have hh := h.1 k
      have ht : v k = -1 ∨ v k = 0 ∨ v k = 1 := by omega
      rcases ht with e | e | e <;> rw [e] <;> norm_num
    have ht := h.2
    rw [Finset.sum_congr rfl (fun k _ => hsq k), ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, mul_one] at ht
    exact_mod_cast ht
  obtain ⟨i, j, hne, hS⟩ := Finset.card_eq_two.mp hs
  have hpair : ∃ i j : Fin 8, i < j ∧ S = {i,j} := by
    rcases lt_or_gt_of_ne hne with lt | gt
    · exact ⟨i,j,lt,hS⟩
    · exact ⟨j,i,gt,by rw [hS, Finset.pair_comm]⟩
  obtain ⟨i,j,hij,he⟩ := hpair
  have mem (k : Fin 8) : v k ≠ 0 ↔ k = i ∨ k = j := by
    simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] using (show k ∈ S ↔ k ∈ ({i,j} : Finset (Fin 8)) by rw [he])
  refine ⟨⟨⟨(i,j),hij⟩, decide (v i = 1), decide (v j = 1)⟩, ?_⟩
  funext k
  have hk := h.1 k
  have hm := mem k
  simp only [stepVectorD, decide_eq_true_eq]
  split_ifs <;> subst_vars <;> omega

private lemma count_eq (n : ℕ) : excursions 8 n = a n := by
  classical
  let T := {w : Fin n → StepD 8 // ∀ i, ∑ k, stepVectorD 8 (w k) i = 0}
  let S := (Fintype.piFinset fun _ : Fin n => steps).filter fun w => ∑ k, w k = 0
  let f : T → ↥S := fun w => ⟨fun k => stepVectorD 8 (w.val k), by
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


private abbrev idx (i : Fin 21) : Fin (boRank 8) := i

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem table :
    ∀ i j : Fin 21, (a0 i j : ℚ) = 120 * boA0 8 (idx i) (idx j) ∧
                    (a1 i j : ℚ) = 120 * boA1 8 (idx i) (idx j) := by
  decide +kernel


set_option maxRecDepth 5000 in
private lemma guards_ok (k y : ℕ) (h : y &&& guards (k+1) = 0) :
    y % radix < 2 ^ 871 ∧ (y / radix) &&& guards k = 0 := by
  rw [guards, Nat.and_or_distrib_left, Nat.or_eq_zero_iff] at h
  constructor
  · have eq : y % radix = y % 2 ^ 871 := by
      have hm : (radix - 2^871) ||| (2^871 - 1) = 2^960 - 1 := by decide +kernel
      calc
        y % radix = y &&& ((radix - 2^871) ||| (2^871 - 1)) := by
          rw [hm, Nat.and_two_pow_sub_one_eq_mod]; rfl
        _ = y % 2^871 := by
          rw [Nat.and_or_distrib_left, h.1, Nat.zero_or]
          exact Nat.and_two_pow_sub_one_eq_mod y 871
    rw [eq]
    exact Nat.mod_lt _ (by positivity)
  · have ht := congrArg (· >>> 960) h.2
    rw [Nat.shiftRight_and_distrib, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.shiftLeft_eq, Nat.mul_div_cancel _ (by positivity), show (0 : ℕ) >>> 960 = 0 by rfl] at ht
    exact ht

set_option maxRecDepth 5000 in
private lemma unpack_ok (k y : ℕ) (hlt : y < radix ^ k) (hm : y &&& guards k = 0) :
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
    have hp : 0 < radix := by decide +kernel
    rw [pow_succ] at hlt
    obtain ⟨hn, he⟩ := ih (y/radix) ((Nat.div_lt_iff_lt_mul hp).2 hlt) hh
    rw [unpack]
    constructor
    · change (((y % radix : ℕ) : ℤ) - bias).natAbs + normC (unpack k (y/radix)) ≤ _
      have hbi : (2 : ℕ)^871 = 2 * bias := by decide +kernel
      rw [hbi] at hl
      rw [Nat.succ_mul]
      omega
    · change ((y % radix : ℕ) : ℤ) - bias + (radix : ℤ) * ev (unpack k (y/radix)) = _
      rw [he, off, Nat.cast_add, Nat.cast_mul]
      have hdiv := congrArg (Nat.cast : ℕ → ℤ) (Nat.mod_add_div y radix)
      rw [Nat.cast_add, Nat.cast_mul] at hdiv
      linear_combination hdiv

set_option maxRecDepth 5000 in
private lemma clean_ok {z : ℤ} (hc : clean z = true) :
    normC (unpack 109 ((z + (off 109 : ℤ)).toNat)) ≤ budget ∧
    ev (unpack 109 ((z + (off 109 : ℤ)).toNat)) = z := by
  simp only [clean, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hn, he⟩ := unpack_ok 109 _ hc.1.2 hc.2
  rw [Int.toNat_of_nonneg hc.1.1, add_sub_cancel_right] at he
  exact ⟨hn.trans (by decide +kernel), he⟩
/-! The integer identity checker is independent of how the witness rows were found.
All residual polynomials have integral coefficients with norm less than the radix.
Consequently zero at that one integer implies the polynomial is identically zero. -/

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

private lemma zsum_eq (f : ℕ → ℤ) (n : ℕ) :
    zsum f n = ∑ i : Fin n, f i.val := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [zsum]
  | succ n ih => rw [zsum, ih, Finset.sum_range_succ]

private lemma row_ok (j : ℕ) (hj : j < 21) :
    ((coeff j).length ≤ 110 ∧ normC (coeff j) ≤ budget) ∧
    ∀ i < 21, (normC (us j i) ≤ budget ∧ ev (us j i) = u j i) ∧
      120 * ((radix : ℤ) + j) * u j i - doto j i -
        ((radix : ℤ) + j + 1) * dotn j i =
        if i = 0 then 120 * ev (coeff j) else 0 := by
  have h := allN_ok checkRows j hj
  rw [rowCheck, Bool.and_eq_true] at h
  refine ⟨?_, fun i hi => ?_⟩
  · simpa only [Bool.and_eq_true, decide_eq_true_eq] using h.1
  · have ht := allN_ok h.2 i hi
    rw [Bool.and_eq_true] at ht
    exact ⟨clean_ok ht.1, by simpa only [edge, decide_eq_true_eq] using ht.2⟩

private lemma mat_bound (i j : Fin 21) :
    (a0 i j).natAbs ≤ 40000 ∧ (a1 i j).natAbs ≤ 40000 := by
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using
    allN_ok (allN_ok checkBound i i.isLt) j j.isLt

private lemma u_ok (j : ℕ) (hj : j ≤ 21) (i : Fin 21) :
    normC (us j i) ≤ budget ∧ ev (us j i) = u j i := by
  by_cases e : j = 21
  · subst j
    have hu : u 21 i = 0 := rfl
    exact clean_ok (by rw [hu]; decide +kernel)
  · exact ((row_ok j (by omega)).2 i i.isLt).1

private noncomputable def poly (cs : List ℤ) : Polynomial ℚ :=
  cs.foldr (fun z p => Polynomial.C (z : ℚ) + Polynomial.X * p) 0

private lemma ev_poly (cs : List ℤ) : (poly cs).eval (radix : ℚ) = (ev cs : ℚ) := by
  induction cs with
  | nil => change (0 : Polynomial ℚ).eval (radix : ℚ) = ((0 : ℤ) : ℚ)
           rw [Polynomial.eval_zero, Int.cast_zero]
  | cons c cs ih =>
    change (Polynomial.C (c : ℚ) + Polynomial.X * poly cs).eval (radix : ℚ) =
      ((c + (radix : ℤ) * ev cs : ℤ) : ℚ)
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

private noncomputable def sh (j : ℕ) : Polynomial ℚ :=
  Polynomial.X + Polynomial.C ((j : ℤ) : ℚ)
private noncomputable def U (j i : ℕ) := poly (us j i)
private noncomputable def P (j : ℕ) := poly (coeff j)
private noncomputable def vz (z : ℤ) := Polynomial.C (z : ℚ)
private noncomputable def dotP (A : ℕ → ℕ → ℤ) (j i : ℕ) : Polynomial ℚ :=
  ∑ k : Fin 21, U j k * vz (A k i)
private noncomputable def residual (j i : ℕ) : Polynomial ℚ :=
  vz 120 * sh j * U j i - dotP a0 j i - sh (j+1) * dotP a1 (j+1) i -
    if i = 0 then vz 120 * P j else 0

private lemma ip_U (j : ℕ) (hj : j ≤ 21) (k : Fin 21) : ipL1 (U j k) budget :=
  ip_foldr _ _ (u_ok j hj k).1

private lemma ip_sh (j : ℕ) (hj : j ≤ 21) : ipL1 (sh j) 22 :=
  ip_mono (ip_add ip_X (ip_C j)) (by rw [Int.natAbs_natCast]; omega)

set_option maxRecDepth 5000 in
private lemma ip_dot (A : ℕ → ℕ → ℤ) (j : ℕ) (hj : j ≤ 21) (i : Fin 21)
    (b : ∀ k : Fin 21, (A k i).natAbs ≤ 40000) :
    ipL1 (dotP A j i) (21 * (budget * 40000)) := by
  apply ip_mono (ip_sum _ _ (fun _ : Fin 21 => budget * 40000) fun k _ =>
    ip_mul (ip_U j hj k) (ip_mono (ip_C (A k i)) (b k)))
  simp

set_option maxRecDepth 5000 in
private lemma ip_res (j : ℕ) (hj : j < 21) (i : Fin 21) :
    ipL1 (residual j i) (2 ^ 920) := by
  have hb : ipL1 (if i.val = 0 then vz 120 * P j else 0) (120 * budget) := by
    split
    · exact ip_mul (ip_C 120) (ip_foldr _ _ (row_ok j hj).1.2)
    · exact ip_mono ip_zero (Nat.zero_le _)
  exact ip_mono (ip_sub (ip_sub (ip_sub
    (ip_mul (ip_mul (ip_C 120) (ip_sh j hj.le)) (ip_U j hj.le i))
    (ip_dot a0 j hj.le i (fun k => (mat_bound k i).1)))
    (ip_mul (ip_sh (j+1) hj) (ip_dot a1 (j+1) hj i (fun k => (mat_bound k i).2)))) hb)
    (by decide +kernel)

private lemma eval_dot (A : ℕ → ℕ → ℤ) (j : ℕ) (hj : j ≤ 21) (i : ℕ) :
    (dotP A j i).eval (radix : ℚ) = (zsum (fun k => u j k * A k i) 21 : ℚ) := by
  rw [dotP, Polynomial.eval_finsetSum, zsum_eq, Int.cast_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [Polynomial.eval_mul, U, ev_poly, (u_ok j hj k).2, vz, Polynomial.eval_C, Int.cast_mul]

private lemma lift_scalar (n j i : ℕ) (u d t p : ℤ) (q : Polynomial ℚ) (hq : q.eval (n : ℚ) = (p : ℚ))
    (h : 120 * ((n : ℤ) + j) * u - d - ((n : ℤ) + j + 1) * t = if i = 0 then 120 * p else 0) :
    (vz 120).eval (n : ℚ) * (sh j).eval (n : ℚ) * (u : ℚ) - d -
      (sh (j+1)).eval (n : ℚ) * t =
    (if i = 0 then vz 120 * q else 0).eval (n : ℚ) := by
  have he := congrArg (Int.castRingHom ℚ) h
  by_cases e : i = 0 <;>
    simpa only [e, ↓reduceIte, sh, vz, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_mul, hq, Polynomial.eval_zero,
      Int.coe_castRingHom, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast,
      Int.cast_zero, Int.cast_one, Int.cast_ofNat, Nat.cast_add, Nat.cast_one, add_assoc] using he


private lemma eval_pattern (x : ℚ) (a b c d e f g : Polynomial ℚ) :
    (a*b*c - d - e*f - g).eval x =
    a.eval x * b.eval x * c.eval x - d.eval x - e.eval x * f.eval x - g.eval x := by
  simp only [Polynomial.eval_sub, Polynomial.eval_mul]

set_option maxRecDepth 5000 in
private lemma residual_eval (n j i : ℕ) :
    (residual j i).eval (n : ℚ) = (vz 120).eval (n : ℚ) * (sh j).eval (n : ℚ) *
      (U j i).eval (n : ℚ) - (dotP a0 j i).eval (n : ℚ) -
      (sh (j+1)).eval (n : ℚ) * (dotP a1 (j+1) i).eval (n : ℚ) -
      (if i = 0 then vz 120 * P j else 0).eval (n : ℚ) :=
  eval_pattern (n : ℚ) (vz 120) (sh j) (U j i) (dotP a0 j i) (sh (j+1)) (dotP a1 (j+1) i)
    (if i = 0 then vz 120 * P j else 0)

private lemma U_eval (j : ℕ) (hj : j ≤ 21) (i : Fin 21) :
    (U j i).eval (radix : ℚ) = (u j i : ℚ) := by
  rw [U, ev_poly, (u_ok j hj i).2]

set_option maxRecDepth 5000 in
private lemma eval_res (j : ℕ) (hj : j < 21) (i : Fin 21) :
    (residual j i).eval (radix : ℚ) = 0 := by
  have hc := ((row_ok j hj).2 i i.isLt).2
  rw [residual_eval, sub_eq_zero, U_eval j hj.le i,
    eval_dot a0 j hj.le, eval_dot a1 (j+1) hj]
  exact lift_scalar radix j i (u j i) (doto j i) (dotn j i) (ev (coeff j)) (P j) (ev_poly _) hc

private lemma residual_zero (j : ℕ) (hj : j < 21) (i : Fin 21) :
    residual j i = 0 := by
  apply ip_eq_zero (M := radix) (m := 1) (ip_res j hj i) (by decide +kernel)
  intro r hr
  have : r = 0 := by omega
  rw [this, Nat.add_zero]
  exact eval_res j hj i

private noncomputable abbrev MatA (k i : Fin 21) := boA0 8 (idx k) (idx i)
private noncomputable abbrev MatB (k i : Fin 21) := boA1 8 (idx k) (idx i)
private noncomputable abbrev W (n : ℕ) (i : Fin 21) := boVec 8 n (idx i)
private noncomputable def Uv (n j : ℕ) (k : Fin 21) : ℚ := (U j k).eval (n : ℚ)

private lemma scaled_dot (n j : ℕ) (i : Fin 21)
    (A : ℕ → ℕ → ℤ) (M : Fin 21 → Fin 21 → ℚ)
    (e : ∀ k : Fin 21, (A k i : ℚ) = 120 * M k i) :
    (dotP A j i).eval (n : ℚ) = 120 * ∑ k : Fin 21, Uv n j k * M k i := by
  rw [dotP, Polynomial.eval_finsetSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [Polynomial.eval_mul, vz, Polynomial.eval_C, e k, Uv]
    ring

private lemma unscale (n j : ℕ) (i : Fin 21) (u t d : ℚ) (p : Polynomial ℚ)
    (h : (vz 120).eval (n : ℚ) * (sh j).eval (n : ℚ) * u - 120 * t -
      (sh (j+1)).eval (n : ℚ) * (120*d) =
      (if i = 0 then vz 120 * p else 0).eval (n : ℚ)) :
    ((n+j : ℕ) : ℚ) * u - t - ((n+j+1 : ℕ) : ℚ) * d = if i = 0 then p.eval (n : ℚ) else 0 := by
  by_cases h0 : i = 0 <;>
    simp only [h0, ↓reduceIte, sh, vz, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_zero, Int.cast_ofNat, Int.cast_natCast, Int.cast_add,
      Int.cast_one, Nat.cast_add, Nat.cast_one] at h ⊢ <;> linarith only [h]

set_option maxRecDepth 5000 in
private lemma row_relation (n j : ℕ) (hj : j < 21) (i : Fin 21) :
    ((n + j : ℕ) : ℚ) * Uv n j i - (∑ k : Fin 21, Uv n j k * MatA k i)
    - ((n + j + 1 : ℕ) : ℚ) * ∑ k : Fin 21, Uv n (j+1) k * MatB k i =
    if i = 0 then (P j).eval (n : ℚ) else 0 := by
  have he := congrArg (Polynomial.eval (n : ℚ)) (residual_zero j hj i)
  rw [residual_eval, Polynomial.eval_zero, sub_eq_zero,
    scaled_dot n j i a0 MatA (fun k => (table k i).1),
    scaled_dot n (j+1) i a1 MatB (fun k => (table k i).2)] at he
  have hiff : i.val = 0 ↔ i = 0 := Fin.val_eq_zero_iff
  rw [if_congr hiff rfl rfl] at he
  exact unscale n j i (Uv n j i) _ _ (P j) he

private lemma shift_row (n j : ℕ) (k : Fin 21) :
    ((n+j+1 : ℕ) : ℚ) * W (n+j+1) k - ∑ i : Fin 21, MatA k i * W (n+j+1) i =
      ((n+j+1 : ℕ) : ℚ) * ∑ i : Fin 21, MatB k i * W (n+j) i :=
  (boVec_matrix_recurrence 8 (by decide)).2.2 (n+j) (idx k)

private lemma W_zero (n : ℕ) : W n 0 = (a n : ℚ) := by
  rw [← count_eq n]
  exact (boVec_matrix_recurrence 8 (by decide)).2.1 (idx 0) n rfl

private noncomputable def boundary (n j : ℕ) : ℚ :=
  ∑ k : Fin 21, Uv n j k *
    (((n+j : ℕ) : ℚ) * W (n+j) k - ∑ i : Fin 21, MatA k i * W (n+j) i)

private lemma row_dot (x : ℚ) (u w : Fin 21 → ℚ) (M : Fin 21 → Fin 21 → ℚ) :
    ∑ i, (x * ∑ k, u k * M k i) * w i =
    ∑ k, u k * (x * ∑ i, M k i * w i) := by
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun i _ => by ring

private lemma teles (n j : ℕ) (hj : j < 21) :
    (P j).eval (n : ℚ) * (a (n+j) : ℚ) = boundary n j - boundary n (j+1) := by
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin 21))) => congrArg (· * W (n+j) i) (row_relation n j hj i))
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, W_zero,
    sub_mul, Finset.sum_sub_distrib] at hs
  rw [← hs]
  have hA := row_dot 1 (Uv n j) (W (n+j)) MatA
  simp only [one_mul] at hA
  rw [hA, row_dot]
  unfold boundary
  rw [← Nat.add_assoc n j 1]
  simp_rw [shift_row]
  congr 1
  simp only [mul_sub, Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

private lemma boundary_zero (n j : ℕ) (hj : j = 0 ∨ j = 21) : boundary n j = 0 := by
  have h0 (k : Fin 21) : U j k = 0 := by
    have hu : u j k = 0 := by rcases hj with rfl | rfl <;> rfl
    apply ip_eq_zero (M := radix) (m := 1) (ip_U j (by omega) k) (by decide +kernel)
    intro r hr
    have : r = 0 := by omega
    rw [this, Nat.add_zero, U, ev_poly, (u_ok j (by omega) k).2, hu, Int.cast_zero]
  simp only [boundary, Uv, h0, Polynomial.eval_zero, zero_mul, Finset.sum_const_zero]

private theorem recurrence (n : ℕ) :
    ∑ i : Fin 21, (P i.val).eval (n : ℚ) * (a (n+i.val) : ℚ) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (P j).eval (n : ℚ) * (a (n+j) : ℚ))]
  rw [Finset.sum_congr rfl (fun j hj => teles n j (Finset.mem_range.mp hj)),
    Finset.sum_range_sub', boundary_zero n 0 (Or.inl rfl), boundary_zero n 21 (Or.inr rfl),
    sub_zero]

private theorem full : ∃ p : Fin 21 → Polynomial ℚ, (∀ i, (p i).natDegree ≤ 109) ∧ p 20 ≠ 0 ∧
    ∀ n : ℕ, ∑ i : Fin 21, (p i).eval (n : ℚ) * (a (n + i) : ℚ) = 0 := by
  refine ⟨fun i => P i.val, fun i => le_trans (deg_poly _) ?_, ?_, recurrence⟩
  · have := (row_ok i i.isLt).1.1
    omega
  · change P 20 ≠ 0
    intro h
    have hv := ev_poly (coeff 20)
    unfold P at h
    rw [h, Polynomial.eval_zero] at hv
    exact top_nonzero (Int.cast_injective (α := ℚ) (hv.symm.trans Int.cast_zero.symm))

end Fcc8

theorem OMA.solution : type_of% @OMA.S_oeis_a271671.main := Fcc8.full
