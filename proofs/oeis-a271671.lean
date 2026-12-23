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

/-!
Each stored row is a product of small linear factors times a centered integer
polynomial. Horner translation reconstructs the identical standard coefficients
before checking the recurrence and its degree bound.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/27e49af5d5533844ff8ac2ad2115b78a694ce4c8/proofs/oeis-a271671.lean
private def low (c b : ℤ) : List ℤ → List ℤ
  | [] => [c]
  | a :: as => (c + b*a) :: List.zipWith (· + ·) (a :: as) (as.map (b * ·) ++ [0])

private def unshift (shift : ℤ) (factors : List ℤ) (q : List ℤ) : List ℤ :=
  factors.foldl (fun p r => low 0 r p) (q.foldr (fun c p => low c shift p) [])

private def coeff8 : List ℤ := unshift 15 [9,10,11,12,13] [1365106586531614242932071973465984986278229804773270790471489646269247277238458622628754186830241063971670508718854899761813401457958735082246230147702088009786525083422456662720512000000,1858409542599098411222847055050977948232640580391668217359392731176084060477750483941272632167389968672434701896663298533392349333894230700207100918291311930897195513051805755061043200000,96272706786655514726220068837840326783429540772666421276193951600364688205113706902774735411974726149834224302344468878323567071925350077727759409871857542890718270952820638796082053120000,318077829811775621369608941787016653492097007854008353291543200796789681108054088057849691114478023742783234678210694003275967310443555468861162170311076275879810067131355396506325614592000,-334060530242651796348526118279293373451242689062545000013704898591008902838422926190378212414855921779462309005353991923207775759367284240270380726234489953905481989010186472556218600652800,-1346866032728118925375360980494164694752073974989335608501816167513796383667355000501202238750284024192592613701327472390150086563769921432426480108924061153464025072888423364580069500518400,2886364875027941495521073741986606478319969333446328810191197388819192639639878557188692420018103215416657433851080023889519646220972057582051693389361805444287856869876740823726114021048320,5690645940394420724282770884315418267026595577832394415842277713998770569453649493275832703838367141171463483769705451516723125471947881067394766574052916077759877604841715824322691045785600,-11734433241557559517626164588890531951903528195888783724826683460685897166158509212845404977566288165324929668025626450956566105338636565499858246112872310223735947341374336737702653470965760,-18223654125875522700181507270434152991334028828946009257044505161572466251786448659606629596731811359115046453675693797812407931021006705514162464415893924868558883965495876190498163963985920,24271859465281988861977800750254991166621291494820440464129122279567417759401249758167670644483304044397875049075940980499255000243916119550050543628117307465328552021181578836161736050999296,35650465915455437181215461212008928392525434169132725488302612852955087954688809486472285965466139321685010669856633774605804740949067892431698259762916906817359179931231491344905878045196288,-31624420732702193384745162332937529315104542273366354230991557296603052101884147271677420183838712275248347545766511611917278765659880675816168629773399126331528182055100774315987256918147072,-47022262779470373076497650631858700365097902153300531821309621854484954898375810219872673201524538161243299166966645992166177848784820892321835383909968040125959857651518761399809357790576640,27333652364145528068231315243220143698659695465545082739741393893964411508581273809276547356158175787130882592526561163949632600629893621515891821406586351907883214681626206966085139879165952,47908746261786080963601828509319606223470010559178830138468896122777210315831248046125787109876986641027517228434160823693848300364323555481166787327051776507561034864856852053767476079493120,-9928178512153460966075327150984945032884438964203036988875781327069007328641841810327482093032001649438500111834332854932806042349315433561227714240640210889181732219867297046128998779715584,-39684898785453902076098203596251076881864033734929668632808250509159362765327122795477593012145850016794949350157769787382572451159906635760505334627389151527043082318794694008933981548969984,-12938588450068130255498117342951148089937576385099283774680288001032343300749086317889510076783752590754684640915502435771713533659254845432467114301459582205327154264435057978887527519485952,24546598498081428697386675279807897613934245558524018051291066457721161521835209448784378961469783247949472819632278013282859170104061401396299434552959461380135512028740213508013839951593472,26892928115632984483388620506995017781856721382222746864226647856354439273560255407762912094197609821709736099836920281924430130652783898057656666258358341596778316394684145986495779052716032,-8777518988210516962180801213706666150641936537848302378915475731700586246901181499128159278667669537722233975344686327413078030483180245242324955428841423355922881306279447306346307654778880,-25864811100741625993166158150431590348597263316829030034742944145511477420089732910073503151434574401416165618034121758872885943594921151541246695913608467579168612060847717460942290203705344,-725715270083407905428813297701359690779812893399974466647024820444872720502531839542683946712656802275340919867002705757310039010508126430496512337767708033880434477122942473270060396838912,16554154496531444303232103504025921439118917245577816689174159179733564905627723481591511308775731585556126471160967303737706234568030224598744843632454626564794589595466169737972992582877184,3152755612785672033297304585398765131458019039689713792166009969589276759246925017669512975894714776740379437256099755236088220674787617399377740721001229655754055731612688265878957209944064,-7784139017124093236902780605829608336148813880379738113672871968684752630321566560555241283300870321668981833648152422679197301403408901572518702632845574898915519609665034531316247709089792,-2205756619119264813835935547763215418107563181244928626307522762758542165978456516047746522476297931092236697066481264022167680793856476215393923558229826500132555313955355199164910892220416,2838851796895522655572520292575621866392418834359704475938307090362699324748591876305283654925109539057826820469825867718003865890249908156341009324996740905072141232400651192233613351452672,956912023713327133884218913531982642282465817102922041304411421823927228262847996050065245272463131913612477715616840331560211109251511431735941809459493265910160305263992782295106540535808,-837086141208656445260028922751667304236905666584104333456622272472316057153185510187079679515727740352196777025515602323326073098388250974061268029233133466158040316701176956158935341989888,-300663510942523230320089902333885941619603247783585923249015988444766601474229598482738860779918733979704850147006332146122012819775956683719355157895243023918778233958662075871764544487424,207045505543748069046505266256779172037739011669865247319535121175855053005400630429388381461259284414908101087025688002602415404544940402468314719236342714282221395563908530773255154565120,72605900309986077843986032848079586082005943325649123803108843748433355645573627691049404970966987966894025701042212277064313752446957476883125324049434227564378423005062681537077901787136,-44333000942008840908710694603201421255837603574125547180333004318857861324501325761174418444868102706399846836298189323488047470400351223426290771454056631447837708270769502148189180133376,-13935902417076026238568277467441670046707308074694463724635083069596633308880424964942462830973291582842874227790962114760927906537003648478008040795970009703487701516934818536765069426688,8399127525563095135292433875021580618947764603996558959107030835408916472124271255513222929766846752336557503042611382469087905239326783503277718487911803571801230172428035250493824335872,2181375242717810960656731024295928059753011223721865562521739553785958895690274964917812324989062294417934849553401655871048438656907775306786434880041485055520577613732028277447877361664,-1420250392913567821834852476106582742686119556723069916760577231840728692716404553853482949527787051580921022421796280120581717624602307080359586069734543164390410366747114926504143257600,-286085934138065485623395184231549724186468660654069336225678575993952829659240920111759481389366776050288177849734031186414803290512753971439076812876955203155116775302609797779336093696,213907062975738743642217736009069609837597690247497524653293220345281456256697344125017714991435236086570979671223459866857434160338197846375022455484674378265043223486356979696680984576,32583132872818587983674738833739154798328313732680774209133044457139208182388381591802186806251267318708617451688180142676410646475522051373079861905847768948719261558597428154712211456,-28532221054755543790017572751351553319596946111084070364633785776155538506645185153638219497508494866040121521787959753767126512714966943096621545002613413929102548425350927323747999744,-3376249504671733364673187398576902188922230953341990821855310113643422713765683643019215866328067062568792573358767650589694144998094802671944002664101495147583733185089671321586548736,3360924004005174957833471722297965405647642224086062120589656545748654486234486975124326153682671711757393613934850705876485262024222025305149981457645844960451110680169217585645645824,331457146307609571830437766416356929763340194689297229014093211158511040181781418230659658313236612853775800555447397860663859573975262680275444276593926440317913786190710482224775168,-350385862637059218110190717444372729406724325042023453432607684762239798800198792094211034510279220904213507359119061463762392720975849382084007930532151425214735918027498712617820160,-30792274161145352475154217911260342095702845942241298985961405569681966180252076913310847979723019442400423327164335012952810376395360994179764716643636743405050206504755034856251392,32464306775711518643513242815470038089960502708215534981745174650253893634481821892266595204933490054628176369294549131799121116765403496272589519689997101401129297394210692735082496,2545822677560415252599721459945152871279296634963934982567649371800835657149586603492317417987749067392800263870321420267718004911309289583711382150932391286522576327121478113607680,-2668120832634722872685870320807363917355120861548785454938367634337299577701362631393165742631684200835339173393597756914361269656883030621357932463401767105093775535786355342942208,-166848799969126715647505935134121126927980390801055481703859256138925562124104650745068999942959042319607830177467409584480873191108181638348186768570157915707198044087121640833024,190737629941439090161977472984194126444909071522352280823384182195203279518963999301845718788372471877152506861040716557411900616768487645610036096683796814414284700315717846642688,6764634634647359828302446259973467925949251639151992368619262190407673384902208386962618919322583235761492590346256556850131156909350564702411121795089393928970417866922724933632,-11244132274752327212207400568005368733727709399737240595073366756411258523452277420692125497995206441658924019941073362557055687885179370035789198769754964531642942683818624000000,36784191733897058446724083830349297249533748054996922909609197269665195848424442985032249302369491067934709718446686836155052363706791910687665675852576797726309792654699069440,477321966959757171414286753743013536826753099201271505884031140610757385593106240204039552848096660642203747625056930985394156309662586334380758847198545865333373587468922347520,-24891448639281377267635698815538831715541586342878631199960634420627897551799814794708801206600245849957469947094091009918307267246978444650168794183940766362986153763775987712,-7265461544726688201130157467460136039150682857347593316828452881813380999628069779951117522558036566110157283823039814930772304355875627761940666740643886118105962553287540736,860949514484046710910702596371520561892864414783006382568249111088690885494125127252585248278094966181624610668294224812849702806052206770203859950907011001072241572018290688,-855145835092151574225280121448561770771278008724250548912510985949796718161226448748681853970067579985419104459900328758457633479519377688762553506209832791220883483519623168,143324469498295092268489752472037160629423785657624884605019442506877776620381209497679101982013047090527752886246561662294521474181700997935833158746482412604274109885448192,85437789128825791573038196439608744241964331499130835328175853352086758191037836174750759670548806713478029435733014029020645956729169165485884580566631045558931311963324416,-23372639520917779564898991586261864663873932075790789415145074906476152314127315292205155210023138666829955202647377954962164632617555081578677062947176625845751973270306816,-3577472572772995991380263182314912107504537517292501713020672359513663428746779688903563017389245273836635496534458710108387535273731479545309966244187451593817703357956096,1839420627457525858932397993075035606735618874174760669449610759009456756405644743450022700373004081456544737664824107645482309018762390191835486434752323707205941607694336,7317787354054595197705298609127884752346848358695322549833011925747209488705065437264215450418649795390507345071402059004621876697958411126034982672039808188918373400576,-92352480370835491026136477336866670359709153371918602887152003898760114350269412411291036649303938906317566327561082749949190467352907632182984315121596795066573451689984,8824401917004775610278484503711461146063264862301000256774000218879538672585030869211333414777925522459904551706502427042284715929635232914685258856487898812400974258176,2915770775754733866664007010523012587265293224032375339331582390902354462528804673318390481721290481112019724917630037196234076044347104010839398615367033153969858478080,-601715712929534558165935646161936796608566999221584965655311928823019580105132750559451488472214104823081930249141075266425890313203265196052195820978433265414506332160,-39748016186014693505161408587589509090153853217038796915994186104347563977198183412044229760516641104329716421662644297438218807523461642628491186278487514050632376320,21284371899743177296585908974608035881815016995034544813564495232290879267809622541317014121913473854323376420914425929483249049217738034639646405337908555981100523520,-1040252962715624559899247989296157728944795858984459789519225124282150204398828289408286921948206684189297951584566145450286915359599529460318857993800232962861383680,-360128239046700529701399987246453542680337069876623763283789503943996287410345528258435782249452983565034187723373566923368551493410862179178393229481942762149273600,63841083094951140030917471904018913623367316757643224056520117955032490779985753587096195937992554402692727691029257462075834396400082025142395600441563815572684800,-3276384965338963650128055128796711019088811965308587639923537188404040393028823306629028869391939995840640275446870971996899790635124208865038615816779422696755200,-931235561564397861211169111023110612506993096616242786715980504683557057280530396957506761197258062442807314345321581137790194105098621362092660982878537658368000,341535470118094044134548223557237444185532900540665803116864668170338896023506138774123183226240471128220311386080653268702862631353991879305241471006553066496000,-27876782133020476797856550140679949124949028862189002400345740183301415972758539767704087015330470791727933286595680534952682799608961766274301762997392051200000,-7816902691206058228716414355698735295759532778017626281566783603819850260251799259042836826047102704592732235031662700643463425691189395483355768690285296640000,1699173429420016586649226742727221854851911785095673826985517252911477771896587897551704846936530261720555604269061348757663133394846157856476271415587584000000,34967298338946127864713269724011976193249649615680196511685585160417317332620789681843246529828620358922079831675376258661287704107827896695027506060979200000,-40282207302575829812270577773663011444275270488653472379350667688880104282641394956395952831770954689486259454823947510726523634440947865961781713236224000000,2460553505644650850464119700912994360542913442987199691883442633576836440188666045820108145906184900350738313262231007553169714281563156714859103020480000000,503731313682520318992310054789578666829519163239371509981063841402173205029255609050046612096853031552299393584573016262353070940473337908626731232000000000,-71370990321120828527964797546288699292749671698934069899312482067358971405621159816194301198710459300523266653853610713291696146304382964890494544000000000,-1961607838008421673981606068706490199140655165809471616555144075420633796177142455560518294156637353518768733514608801009093684986567513359394208000000000,952457277062132158209303843430816584779746717714836153625350038749650768750746774497980180088626320492603982065137837489397835569023566988636560000000000,-38888128187257644062108718556739764777276288600222032141069632683008737121220437463119594257992169424878183886450804605308092326661449567858400000000000,-5892063271838248369630565858831894183348840764814729977758325848844611210603347057081279645731224861999587211681800289715163318917074351948000000000000,623238513044279730889918890949373477793805607403500236999319083514952489799672617461806617032948295610883445333122326202467173858608276640000000000000,-2868664547410748968821242768193062642566975213738621683265406870206823550869241852838956125689253386241660628755477717543465237317372800000000000000,-1986160720293017186307992987868963234772962601867266975081172318548376657444194503068952891528577782172535975655107293355986364944396000000000000000,78407082862418274208446802758649726987292574542820372617874227285341894001964238487798665838682787671106515250334658702561278488500000000000000000,-12043497547161149043527091836735114192355289748740551088063706063413525971055047976175230846416770422365740310976873596744388652400000000000000000,2603682250330031526527808396381766997423159368251704838302937629772960422299820827655486848456003082039067665657925207541178119500000000000000000,-185780435869192211438032303253446747239109313895423410612060794549637988157309359034030242191274611735020976662642474954360815000000000000000000,-3824774719466233353977626587561810733503239724520693340851452967947121018192976647028516195212500788202876802439513350253475000000000000000000,1619360548895317269850866348450333457078989732307899733246353786131507057178541246412155498000681852467661632897345252060000000000000000000000,-133852035811534385845406823911502852061296037359338113666118506802868650246869943962534974055302713819908381310770012440000000000000000000000,6096192462416161381105403428333696008696765775202298591819322971170940036243709887629946366837110164973498793916530000000000000000000000000,-168022015407758882270430207740562743658761992840348483679397062905711974980575217917999359535812202560491578783254000000000000000000000000,2654239389379998391921026428479441301666241757968334756821581604531820201767688822146406557125704154915677316640000000000000000000000000,-18654570137602960781279589124476542996205630605583845010848789114494242710226316661538996567651517322951524800000000000000000000000000]
private def coeff9 : List ℤ := unshift 15 [10,11,12,13] [-330616566037439570270699456940670018874320701586296568716697439416331959104448452161796619972276760775467947126131905749644640711738872002012688756719813736290844375770745475694592000000,-337280909524996119491423638757476653404898431232163905262998277136307823971461869516601300929707366193306618521454114836816804272609242393155105521344112166559460198444032425826713600000,-20433506187509177706747715017071112521108595555542485158002144787428887890321565818107761959185735653265080466525217518727352242069756656282039830862780044093722403925928428113955389440000,-72651916563594005679639989617136463632305308766175745074322823555930107044685298689773491101395301664425341009498011820884481919413561445714543466923393473215279683990075897475850305536000,121991904624770631964483449612000505331386828994708558767821968581494140766049966152791671002000532934369522998124033852447880086539743584010423154865378843472683102033398704152599383244800,311019897890044537272336228092083489418290959688206374339035453757375883491697145026581362941546105798675664473192762662480375985627627508105969387760225721430401524023886869141905211392000,-883190889289575577383534848124566165044890044618522917795598080419308919963701393226128001838970287564040623831191786968592009046732290728639317140576927155324726215904529949244971957616640,-995716756903337100224560720747804074746210915126461984398795215456031495443531616337994289939520764066209170819130528930827873337172825386457634898709669016150031114799134776267309244743680,3335035150622877187535297906371589965294086723584821851584596859215708010082360117066686362691994608702586207549336724826964380358897566650679725079962798280840014547519255348179461923143680,2630464801325051965936417778852277467621558669676756234038892639346022867526047326877221746011062934957911677400120236007075031197186179768770994624944691440982021928647661527473879978606592,-6632544193817092980992120621562765041729269073271538439847702456134223046277057959336143727852265742745934441400296970554026411941731020085240112288954935057808075954005418188484216254103552,-4737714169972390485270910012699953798240979232847420140893818849098014180463417785414780027248775965888566819769540340441528780410145356110602062009969733457297104985384825704814710263644160,7592331195995445356587834155752997878793987439378395446945987577509244517393964182607999830493194493696621216063873677636476554689202256614347274436731629562320411507787988066057147861958656,6435944277114221359089637876512308438367404707879846376582594223921810207663448219637512768180253431463865576658541509054445261770355459069618939986343317351407845718239349377611758884093952,-4399947406566270218489842418096434120502432407876887877916360608253214174663960273056269148288755980542953628625002034294745800331272779151343350053138733220682577377873181246603651729850368,-8446311985273637580352131002168212580344870001682569992005883415005558517372568703223319286351597803150529052160262020661333837939157134038440484059178711865851625546350083477880128120291328,-1416621500400357854871038904991938681241671432386811366107078702092613578460278352977136757106161204717781894953963566035612233424425796147879616830863860292537815713486543470913413005180928,11135152340205136668113231238280416899405582651211412370349439486068801247204260770568430674592852133564239630822098332348670053311280954338067347663793508091658191274429056199965537902526464,6611047106736330299304122201813441866391936499074363692630973322150449114505262178003855408113147887120062244041498629155409953742454343431399511033362318198817611368140739810393069077921792,-12433691670377073502605620828542052897012461542257452767449839120569712352638972563892996253794649151476546032009581158339669106779725576555868520852762889590688466606470300990887933341859840,-8605971966517007127106876572304980439587724524139215085019417889424833309584924197065366138160289217681984331566693033048404088275719891377180850937531552793946542493996838330388036123099136,10683610746855987811468643595203618979713619376095880750870026999597847738238220573946872557848564057276759786969092139909635953808232180305967608425398385012184478616957464189689638068158464,7239325211326043505882418566284991215207339661379100387147159664709279645301550039536923284040236738574059209259177279685788907140772696706144529699150988560238678501516019582743596157108224,-7012449382619117994297910549370313206028774713911149388168166444449153636453533746627153368792448908947989950258039668509338120964125362959961614884822562268674462660667676476276579921559552,-4415716224192877553141027666669771634167156527986566332167562840338342070244547024184960774273132605604162682094587743001240930989185256813733193504766877842328530873170620624472461748994048,3597762133603084887066385572508645418076796891600679491714586221112657854980022668618714719934033629669877240282973170065354687287049215099281599652781364770147775803259992470360326368395264,2033396629076922652416179811867699427246282082220069715748474172514291389373050940244098858594227790557172599602487084630809353266815758771808395300260925331945464292611194959832315928248320,-1484363867881045394877373846762699574933392691721613885493448122034967440954583968140624226669211989664049803711309639413776083459826049388094690662649757450723184412638549188862579522404352,-720858553530279841694694848549749995405969097758229376790605962021175804825477735001579819507237410079212962170038699965016749081647896293359035209686234747597910927792657520230663706378240,505459357518427231971742580096532059447763079055892570743973067969383595242883137388222776123416385301959178737734791235909315452303079061770154301352556241393201192568666883714632909848576,198316819211545986682981046633312142598324990745196411927663226578547441058959085977510213223344748556764992455019224172563926050906813433740223363297421686797904476475996487535814413123584,-145037949234367128181825071511938744423423157570156035469491772255220168884127399564618132775381909457084344202255003571218001796120155780741133892356798017170744553548197205211187708166144,-42111579444881452886506510387942260190263826686305077383029174281980085737582406056763619688103367684951124742104158613274858356865924185906132723789233815159895753942733535447298328363008,35581140176018776274551161837132898769766271703879684577353035804947461151749708026795752775253213991858028366933111888739563653364400656306002813257346753472543477709950327910362523533312,6683115096469197720856417607909210495288300052349383326542777644958739249553415185498439700433018001748384542933183124560005606724859733257816995717281202571912809124204815024148095451136,-7528087734914905897247231422771210461846521593649467461910540478812487042419235442922341454982145794324541522848867166510722070365292658783954287218417776935589173924909400007102104559616,-702779537081870718530210483755047801576574311660700394280978702138379185598203540396032233281043549895583575737168634724113764598252919567411093007680216282684641697068503623695079682048,1380088766752664591789941337395712768854152428369799264695190578233214687641987183775422333561984198865660808358300495270424804131665959087727116546077661617637555187944164992527931682816,18043276559990650693879360663457555394189296651550558463999803791414717275109468311941706589863827329122598226364402170405858686423386533035724922041336515953782379002337017085557997568,-219859567995515532026290717945712052149906390559197579241406260761630340811742816561325603707138526477621869717016958059469448596147227783113187250211240556615012643288516930190419591168,11093933969180202325990370608194779775937989739242731465399897671724948667585788329375163601713396640748794636229026967193190310786476555337935892224026357126703612881551090790160773120,30527264302534337434103145726789205617944066139991931956077513955019923854753948996316527891699694278492634139449989027749117984852912414173223101450662963664003700691585293890667493376,-2986883425528594775914506376429404104421544393118429517530220259754259806503391068481496575885032790504415983352901319979013990437296094075547449416761594159603643399948287526330019840,-3708237863500891817101997899138562412524738578683250657990422201226764968196469896177882614984687260940888628987789846010057285723817361509719985903787629549055821032116471426953539584,488828251390369314132237630040709217323229883291153103160931126248134757438853060453265498396932667901898322490034637151275285371564340531600292914665487423405463622322596732239910912,395531197592462356047566174285808100318028624575948598204716473190781436702358546176915804963182621586930602827974000216831549365234287423905781347555753528585473909052070210353473536,-61925427245529549726937313097485433296289803651108617619198138460541749764703746704125160315714018826127339484051677214744932126097357840383313753913224019902377935581412058289678336,-37073473545775307630428993417974795595299538989328544150000626268041591105011057462534559456422037973190436143901016387239233216770563788311377662634223438599681538013148552236881920,6576681768717128063786885619201627911758736824147529371764009882745601245771560652619554753453059199172658212477470141353164635608018316404964421323440822907487437902474784305924096,3032270198963752606397366239312759275563561827238918494654170256252735825099994924729459692111430256090572947568317354710790757731989527483733075322902283091088402280617202561343488,-609214178855297258808905127337948555746580990474390292914636125839944328097765172456354583442502994384660679462106148552610064147893248418996620385579672603568959885563677742209024,-211637967777147578774146391834010144692753305894273758120610648386388120256676378602375954466354465249480565032459761889755870291289762686077934682165649084023078560547212749809664,49942081069857609012573819874548226741773380431920160152172799861887592743620076635572217424120506083755194683285616325565256248373509003320643342211345598030687074817837622476800,11950267831822923594385240159714970636447945578305718113745108250599123699961899271967393076743746883113167351034898810444912370210886519482935711908462606846835170234891118243840,-3581413076862739362284023597557405470914573704921915724642350341516840322881637762236450644018192987570325681271147517280976749072925968944209532627728102116391086476194518011904,-471678303880720198576501100869639302911045599595800534962490798842019630523429552365214888835787051151155806507852312878010842431247429438116708972152058594000351930008014417920,215538027184964941891604823085377314060403277421888890998439469601875401973665013477005250866436395224367196849540370086748301817169582044541165246933280669501612774736208035840,4605442347183500014805393363004870111966633736813635589060061497889996355988075455007344651937298601046414606525264033718967742129627887063028104911270828643944203276317175808,-9936885620403272260899148101417497335728007354416949174755030086731129046057321649353895068550514241140484143779354983150697489748707218937442315255052481327959087245500661760,1095007890051111205169136463338233163340739502094823679457127632411183257975345960661911350342882327482728851916819101409623726887825373188526362557581486236913546236256944128,260831282828246213765106513685517400403931921932577927173941594279149435558077868564797361633733865446381835874404738819803945327720270608070563269437178424284532477562720256,-104445797754124836510432980261081071321850862610613158321131237705177044358367286615614201650464954493977446931069873630120739921009728656095439151519411197876478936451698688,5882091811232773911870620701863946901645923906978606422446915825834596437727367031817429811176179979026971128828846433451332984879482870236734549750048894778964690995351552,5072655276532670537982225503993153867060861860487584351518420110608456448033484591830864564674105247040549540546382233306780013594551642095138184716837957801601129154375680,-1146169216346654887873362248908065270356062974983487776442845188436561151073437093781685484195439623399614932446162864562506731319924861644956446661610982081944835253260288,-105061330801659808472864191806000590618816327167704058048865521637331182277482314962910105562297603349962818469670354091373695146295830988740653575210494776354569031491584,71167565229107036292698609222964352995624768513386901969214936299591050447790289444625196735563191341002974761400479621456831032682968713358456986604679979172543704117248,-4429808119976675942523025852303179295589008214314212094785746467488635540050954039268766462255726050395173709764084166697815528909797101032578691566704809596485225041920,-2562071257636899576068065558448017912816057386890979988179078720995160225473445096160439114109027435893258256550976131401791037852916772453493063362366171992696811311104,506979854702597097685641133889183866152123472075005404202332859322723072138192748978132414450929488621110835325195312084873663863184349069650239763069173859275075416064,40109211317906805632806775360430952873786388723079984539556247277365625211297355340799216623447154279296720184220860500208910283987070866718639993214669007827544555520,-23734216888541015219918558075790753852642107028026430492885634631832744086485455137380758774254182047263667357129266739158875851039418098310083944544362927428227317760,1243437480345459055879226144732845148949622218025932891964214195392258565618456499869088495212795376444368882494483104054392441656669402882854704002985749150996746240,638792940399976353355379288019843128349499286602442628526121489129004332237883487934356289231359478389559737225527628171915298890617426923596365406885807362381035520,-103706338962567742477138419417640033424685336898153190192445848569548074472246858175288310720155725126519473971184890210435311447841171712020795354896588258851819520,-6737085509784152573176210325419307251742308954516429451676297381079173998331709926075480562787463504109548879370414066898452129024014705285671587365414349040947200,3318776250705361548742498949423200707644077328613557967125950121801987530137334189967981113289357054094400798293570767692099708953074339531729441615352440046950400,-211728923191891204491506594225730901897034721231787109312252380977513671260778998581587558073258990174898002942082745639851546004987814094030348796548734344140800,-49628505123371714109221109952621807896553679511179479637160179623311544704280918493621156803017154634894931031418128846590551362493916235441075713559842842880000,11279563058387354580037665110812009204935198902057225999783142549766717808070996547280512719570822256391633039927704201670716858290697955282525441810755463424000,-348491284087803172178235727146740464857548695989214289627040058239852607286635743361694489768718369038765577863578921896357700424750416281837484944788079360000,-231497971392226815694045597998675805710126984490435835744047060281151102849792266840071753709302183378645547553695939251545330053876717769538948138931240960000,36662188310579174157621522666784301060282506337110798195875134989238847497377496406934759255069055133979083870282589189747362509882708638502020654465286400000,1400645492613435859459385703148745772112570428861506848829759465603116860575250029766176049932347155016735284390860036966575266397990027728371983244332800000,-913834720947465649721891897629312769674704118870723128230099259312611198540414489342785551936388946051568477876772923942341343480672493970792701986816000000,51185975182312411305277606146230741142255558008072440771109051558407485204103951291300159085929850709959732923618569019257264715915132602836069142720000000,11804042436062085539026718146052931360001744717196022002087164187834043563845914328824011083742650343635297949876527242906888811782817007017795944000000000,-1654170925642930575721016562239473944443551656335463873438597516408574219571420700815110261413228827904049872500367596885171762755942465799959272000000000,-47123085432563021075333161440833005995609840416821966873248402051472842634672686406374737641444824705302957140009928042061448036247029649823072000000000,23216427327370526580548471855936780190401084691548837716497759069649390660660183233026409981973808467887195750355236268466722307401710173306640000000000,-1031945265732057712144898080679648660830880459416769593989620913199597126550827997980564939797074898776524460725946662973375607088002404637600000000000,-141658777005102286031891006727966500913268766783265054664686629606196178618117258206201641456395861760827874669848091239701009019103049372000000000000,16801789928375137361919860107319796135865768834615136648620077496475353576110701673344732899054077403666424920259037062424653183817530760000000000000,-295662392612995613070284194043078140960238561041012400634920401969284050417477917837004584973995381015014143985123069742134595912399200000000000000,-39546080206121621443103472876022820040574739113422372984809098131149373586332913132640939471998442067418772850100533937434805282554000000000000000,3346580551885485625032857420623436434870927843377596067100434069082350473325060243360646015714234795990151047836155995772873124450000000000000000,-587970120285094327222421916953727008027927148907284597990739089733213824241662034829360939380026483150078287767626841759192428600000000000000000,87436800844099466278299604937197973252374158495708052687975121251509849251587388913727224215144250647771900935146678696003513000000000000000000,-4855074442809969156441808025758842888851143080216929966771316952304640813057495465601680851290062029992308193987387579990635000000000000000000,-234250570063924805935139983300860572626857013676304525683567834244749810710089531803941964592391524808594560041599306830900000000000000000000,56711328481283657058157048165474559813842521454612238777422709786588229932281788269171132020291559608642916555069544210000000000000000000000,-4357573169906792824353946698064943273325246358262984082271308649880220870884071539724153141768057282970558752182091560000000000000000000000,192315552283992417176676723761854380025200813648971936587720382100239355022912726643797414473076919356169805838452000000000000000000000000,-5205328750618376355166118245043035935832952546131958508357758361232755377385853772855941370121466857377324520816000000000000000000000000,81234211777205044726710169061243163307097192092730055315161194154188026021871617868537249940911276148795885760000000000000000000000000,-565795511041746774081405337879015120387456154643687848873899206889010150375710340285190630811220420481715200000000000000000000000000]
private def coeff10 : List ℤ := unshift 15 [11,12,13] [22464181713533597945344626926055726263387235581331029431508552789647068324123921360476914964276402464347441646814014277872627807379421900243222784802062767495959693174823903559680000000,13351055964823625778028755562423489191369642408245481966314646914793318003875094173693159904429176438591183769885509777547389174893375707183674367255588862448729040781771007852544000000,1194490201318165128168065956972755910131089504711970198850450447581481278745038292317447847460240420353605173853305640736610444316162188920079718612252816822984177745357616874887577600000,4569907519823207309015092573563784473302110404059842090472643033391609327812761333276017922380684495588721755464475982756177567290501023696982018974416161011468316276710711767083253760000,-11645505898039148213375849380490209329254693331179584329602070310623684347333909139371614213905229920427668819708017697803069256015390494391229007665207622396054561597419109408927907840000,-17928194351927832982665270472939181560158539140619108927656538284836803408526619617028007519319832191649220822460701618969832011222627346677920417709488667043386786688466366347782966476800,74247497505084755882436060501765894060506958832796829562785439077956035980172319135335564090857556647451318891461646778912507777556839291450690756156225607299249783633417019668807119011840,31873189432795310064177587782709845082721366846763463438655232701411300764306422670142003984903840242366706080284500318390509387558512041521483417212328979572736489748265328181924457349120,-250558304979922193969799567252146377894905579790743804423373523953397292504308106301245320505048841942169517043453414452588640642770838009120749612021231048486423938239766948789326310277120,-36343122595766226433247852740016168770756256503061353762924671826076781474060851037640119079496385030451457808365621103341020018486262376793880070607117074759634866511822405440807584661504,447938064304061393021784648908024113951463539974005003325823960233231340813258221830815544422402647781744333661003249569368569655899514799100708387131157291158348065483293616293497194676224,56267975488177028635076994153618059707155045320485215065046776603048747274300221457653297284596848674886685377671751122906247425912520247144496813842661592326661932243146681748583658553344,-398048838455325019514407828034722222251645559778379154465708869168187917796661936697281706857923577175523206598721444572139527683058511974302577673038977924015871000038713338331309895843840,-216585473106888453389641924832181788737305030099554251695485214087474079422030096209913370880403686640863495133652134697797441991012009563985005609240903247042744069716278563893404944564224,38257966519593822784953644261715375252559923915534297694288406343752313965797621019068267210205724373334474248421689526896396011626344789745285716121576204151313224545488084294399030198272,665685441968698448699260772460126712664125039161953960916983994971368368869915764873500276247842544607909362384096618974574858095517565489163630502873847652234585257074025639843326366580736,319619185671864970019817557630331981273795954150311738368936248232072447385168155787464606739797070657738287978527923647199340056481596674447397554907693335166948711413655468709557808660480,-1287582471020833223289350846320819934278718664249473880706218868944449206406959491583573886314908308389985037517032227184992333642013809905755013514047875547614861929578631081674781094838272,-382807136590067616417289161579229645760753634707352542758184695134361179675543162111437965813890410093317152284233952604014275827599772033136729345110221311134156095059289958480697091948544,1674972777563465830258069670765626910812550863697812041051181892369819577605963482078340205236935049460341309803525498655704339525396293913495804865710716110998292738024017391681159636713472,195141239653209628430507900898240497264826553322153263488882221931556453631975399520727136639047625603513284649561466262784686050198478202369883847650763678905524384029852237204672561020928,-1559245378018791122827015986606603268204647729103703851393979129829346191689661906570164574041051662624983774722688171149948007010016942312414441627846659460643002538062300000662824721317888,16122393355070821812744762723843704156630354284006172153700877783011317748772594773956407532098063690895779965599425195030065867928061772905095392086298522223232322539305933214782498799616,1084245319006119918094019022308426246868087738513451428734710818475848177447122466349883731367535986821809582078494087026351061239589491930361210300716551699478904024734448089954684822880256,-112759774790154372023048448634318955238286496182809403343476210608120955162789944964519877663833818349442096166013293229470100136727327694815702871958415085604398263346751969288628614463488,-579951195513348771770712633277906246131370957404229722085193435525714914422866320527976049206640060509129564937961563349496600643107222090330930382759663899560458500916053834656194733539328,106129451659900311649671213003040832607524563488289589231254638276647519982807793732583645523968788423444980015080897719159293363197574942828959137130101959035183232273829415658100995653632,243361950151220005569205618696440295181723609171481780069948069053926693892477261141088030466766355989560888460892684539271352704149448582106309569876182233289202268232794083253113639665664,-63257240241290183440570204495191111799573144848245953439759190453903553921137518344722799487599405442214117040359009786697008528978101841778722149128753221958329379415456735903293315219456,-81066139837721057791437727247286502565359848243594213951757088113288504380097840239647853643123287442791658826160747675404878768642946465584089675151363450149063942296467743190209475117056,27974900588060985023045289416199299551217722807259756677232798727503003966381250350816968474445255099237791843990817344968094105784288480464799004911216862034047605667311927432248978669568,21521978770527212823301405376372678278382031406595605965926775011931459364021090314170474142700959412557410910561880706050901593910021000200540214943470450407547778008550373988782158577664,-9707810020533906181127241229933849496258274839798462453617130974050351972960078855596348640615834795940620732369262973402309695323258327933161103990644775062666604524565262844212775567360,-4525313268393816144467002194040485562250267466768874308655736037261725868533165927086177754338618663736421361379060344405556318745279678344071258218843851209921659672417890698534409502720,2719146013216055367918292439279767586375085170786377859446310572582393898675931205970646453469625354236621020383705892876819060047286898432275319377458590116190881887675243528727006230528,734680824487927849231392083647411575098465057588561157857562621363111868525690685222540458973980465100835608787572778712356373411309203005654525227748870620941886021863947215404433483776,-625829453512383214353733629909989518979926910961314511492534032388478105232112352094968769398416310420958779088078208479893210977263249595817140131492340206065409732368512656349474156544,-85072677356882289920867669185355838972157179316282019824139898406291180263583888207827346930808950367810969281219027764633915728213978126226794405927416793728047149587745679111270354944,119985564809765634914428904319412076932875044967447039127005527341758239614790325380087565937400017675459864346324737353496932813220030511718715952218425934912664135530759804699735491584,4792496210579624201688547946559185998405080795110781758833765582347633680553630449946991674430829167399615945688207222228875389856808771922723621427795935470589826626620668001245928448,-19403411539794198196294575462393221958547733653899979159047542072435947750431510992427176595459543947500172732001368331905558335027012562344452899217968146575382176005352101553711486976,602590284585104714169179470036185898633709595561593432161683059341582705413789953752012657768105102706334798222315203745230343391643336894724698250877518538604572923007401300766485504,2681288469516513261491443123206836607902832120329749820305661168048867556314584066422338610714410087136249683223563152527411157641688751602217640531922347695052640865393875389263205888,-228534184221571844339136682361288324625785011474676054084711478397474867138160466299537460875051763777321622127533560837645832035131146187538654842294531263668632852072914951192251904,-320989880106436338767756344480020521288797086887323116062041458826833881654164203089009015355722286771983485586696401394684720893276468010903257773345712600101810986872511116358562304,41222716400072667092737703800464888393159444568134617285150519233178040421931448329337221958919928244685700651310836520103285194689753449573389955771439508440585025977722420172092416,33698691512884602375802272754066842214778206633608940442446770513241230558601066924234967305629886225926447608937431211904646609455822202611356346434114063193020179397282014197872640,-5593958313087119795972474335776652084638016262051665204640081849223663450416923328033575382360636256246562292977295100004634198310138169704539786762718002268136001074270247800443648,-3116820270687636778031537560511773121600504669978504695149738652674582920855999540125958011503954520762670453443623551136878959104928362517933722922180707940692239027719641796401920,636654804765685963360392454657063642309100465394499393353448512265756067295789410040390216654844626579000376241072812601209065527333898396556981458892104867134744100652053619699456,250912231157265627401239826853599073060512298321775009175862614968318869915826934143717933906134254607497990581715099006896999430418720458554014343642246381132447640286868817609984,-63164434294278631122793889729077477002231705706489449661709917633124341178339665324140167901229560782348522985392738909010536986383949112709936244235181326536593670287949208129280,-16884433372696493078488876258890338397024992444592011588953740672524783430337388018872806672224639805866250787041863251341748012184470867629535618221207876613049607487492341774080,5453482125969933712504444220890030486303653235587791776777594670472522653163413030681995920011773362388799800623428050771509017627960512630204868277199544520916974074348922130176,863192617909626583501566200713717771925152585825007788190012019707282144317632048959927918247018738706220269693889686381684869131184984336040252706241611745777263183475215129344,-396348409056224383433752405716220806098600604477733921548679973815529970461434372782962817913652243745931845690319713602927547409400682689240560697163915657385833583276919620608,-24416495665956792026469995965057569400687045342159107405623317849195112447028487524984827307624939390273249525112837654812071246323118705452957298492286709279818195012298143744,22740446159658194045549022597387894165978091524757181500697318115786540795743020429822383674813636567626581854559235034862531284205240274876345867731837979053160336523379479040,-637693181560140634323468130808234400232401546867816297699674850298532537788093288250808792194545512670716931167902758999497107166990137545535090226357968318456008770319955456,-899732939215646025043756774909026401268560282602369819453937210025660176954288231620094570315037724166136774467548530001477011718501564171641248594305505301396091087073372160,113954507752970191677243749158774924636556049740535878311624396336413001008030995274749245687916470492093044689995449255610291975028571309787883263113099551492753363083308032,13124214341895690789735893929240173565697573923134975911378990975290853436418730499026334037361352414972542927340127680528059507749417635636198101249586372662761190351365120,-5068346866127886640649314375647010448646949586127193721350406823728174040160869257697411521915032689309552224618877848059060937609679800914865448050296035615908392534287360,1029946917069162066867428907448715034367411140696481230469408413243949629411624336268293780880879159671143591202195613098772308956618582564919061225102904235294050400351744,-77376817692992643464061589111855370593706428726563510946751311564583860239454977925393359506063878602619202543576141461626669924081439580889505800833183021222542969354752,-74652235277298989245400043130688886792712320789996496329329256861397645531123154000179291831652458210212143235493437827977023938732622096362298352589934776529279185425920,24285737572982454953443855750632778491490787889840197759658598025684758017294689859208103108762749612209420151100182213387601664109975142195910728586435385469796361477632,815384940076644365855509017473703351370631551605243926339354838608055976497414471326924338325250623153226148950591261624302572916351681494248611223182528341601085328896,-1596242491999601212023362762169394381097146907476224300434006858481799632353175073900986208806601184784472146559592282632417269830169762578689562341864468748609604819456,173237578457396414292548654508920896144167119336283540160957594317760530041115506549929709503053353835536744995453461388157257691826425842535757731931852293172807504384,54294637593253578106435923024530080118123696328783856724211368376487646193442898678231965934017978312298398312861312494080956470395863275818030882010308746842983689728,-13484253519061266015029000839387247625853753927459977068522389177019439732549535393225118748938755123031269363143422007467463146520554035255102059818565064222266286080,-603956436214955728300433543926116907382502049153324340622304322476570621219733468873493987520050613312466111466481710597576713302599158329011908786146585964071296000,506131029130841245507620907138398100877756542621013760262479996537204359137738659763830031519582877297791035579871635905988110694485206895897192934058635086723496960,-31163580408220723125038581397731882980265620765318879750597582507021087091359108703712991144568634002147362657018973451699918691717403839469925868063538021066283520,-9539076133431175268535991766210237918229570901312901766492826990156824418166296170655378722591217919826896760667438281289612528916763365189478995777974031393917440,1539504665321611756043596015911431921356748187522816986099568032179041450009929645904295329096869323754112739204945886714830439050600706499201464358438950499801600,-3832645936292862001887553540308484680080820041237236518568033167134562814132161761499591768854317963435515363688529002039089724704458832449338930679978510438400,-18833681749055648573788200431010177811681839159489523891742805564126533690198932177823499883009906414490843063320665089213789909345000528485541540768995674393600,4155354666582024502706137054891276729492809955177681335173182259408898084311358876144191398429680472508270861541216978447661398889687610713191564036571444512000,-670522239866658226120482628291799190431797319521246526791797616759309292000625632308361467298202426838521932487780531650284061735257689821016435121944495072000,-38819192500989945319042229401514895358034394999985415970319722469337401550103479768260842379353671875186534535668109656858177319570679901911743795777193120000,32398690449735036050872404017361643046072206627794537332201045140020571965709574130918713373153802287546565550916157489545713889343146878951117459949710880000,-2729871816466161892519041496612198667954836238638059020827396520441334838989193989640680663406393432125477149253051139632170406470966564212941832777692000000,-548260323360740891381000640789720978279703699463904007256664509895863285193679624846703672796375258495884938240657701415002573855323837632247167976354400000,108332351852051034954352184413581433012157712414720485050126363815733785487647260120603643433635141707686028708888250508390333646040540207233544811068000000,1356630421254898032876353729737584361313374149076744473493986100995863279639750979647351711044336412704881512126920016207829681544675653769270955340000000,-1873644743158421790172632353187634520186174156057281296009298544343257295803878101459352026679583961174652462329455520588330124285874583572033376000000000,115934918286917140893884056164249035968611316196961914779758977149634797626639804159570771832221275092860997535588342475096617622534073488758538000000000,15682144196014847853872662545958134149444934156525517043492153334483169460116943884658799896144441090315860356201993201134061080241574021708131000000000,-2325823826436194633880001362684118723575702684306925655298334379324616840957436933930625369138406569260583611639614253874312979086601480993195000000000,-2757364336687438883010617191627276595908981192843346265251374676319818170722878708808039540869300180099873983949635322041743011065016354700000000000,19532571948244598084498036735833360290303195566134501361878288836894047025371794265321742377100547173589810167205813946494578285937010267250000000000,-1167742741281711247769164371445275218012878017144851672055353731209921559501245558249743863944716638063858755883352037146039184269618730000000000000,-36768181814184623298357540623312907975689318819087276958990115722378944757368101272829730062755953967798564906113753485588543160363400000000000000,5965812876268566700101092106076892905877893441311503602245230861307671117921815255059392567953488257569812095956892949417381962955750000000000000,-209281079380736373640261394814771010584173965313151231018666624003863104336305783890857190375920291166827180788230975666494737637500000000000000,31725811425531909641663618783652628879388264601693002971276228450349037835900336065372427636387887502699242395201988468862239393750000000000000,-5537917665971400981102958745065206494687170020158337306452591245173027225054650610446151832028936334257479072097744661744010406250000000000000,311269247782616025513520357535229440044680533589513092320890900696601666891613567784847687729985695038524342238109865061639375000000000000000,15236109690603607401294760432759621121303354353533353238725513836447944259145359148538762719133753093966480166576182272020312500000000000000,-3529726424346928909634744657934120335819281459568722988748397469153114400349119684422095861964904281802928602691137266250000000000000000000,262862252552466821270445720664762667201830354963060702292301353165176258654123151219373175828838816074215317297570542500000000000000000000,-11280945493924836336645100432964648307285265250680929815593379376868341326607470319950190098403588964976081644722750000000000000000000000,297848874225486947693774380698287977548012432486015215686476786149598440647536041380113850962456383677746247043625000000000000000000000,-4547862600638223558854913518569459793167810345403074589614363900387953521623115360582005957498483031920623930000000000000000000000000,31076066122071636872683207949601787872361482490927540433043272887826353853848820101201085044522295382092100000000000000000000000000]
private def coeff11 : List ℤ := unshift 15 [12,13] [-252360985328979027215595083726481268535095247792402859972907967854945460367432010268508568088926641978194376195740466830651566112160322597337673933553666008593187432987151564800000000,-2588706395171959292716632777159896830576531893581851366138204315249316272631037738464885995685589348598510086799947344971345115645653059915880936512772747851390165508297850880000000,-4986241058302114792379474148563978210772396118367219806514784821599944963257203839162489505825164203852506121918570446711193722500605926007829128308514587371811307072484003545088000000,-51987602702773725250265575477858016240708308462250410661149657945234313251564135056570919127922180461639889489135881178415648153289607819814843595446275123236871001716060251530199040000,228906648945784748886601801828642661738174497768343792248998588080816237429030180556559668721483787193104972815625967319158843538690438209395028431796187919394446298373315679351734272000,100513759772307398304460582941074713724821257230764279283638827005718561851175857062936789888150199977001872273860982400832379023236929685794686830849802363788361912663294508250274201600,-1200623164848302846840236067208320825767690930959011903833959247492858037490261342307935673084260748651218801177575261070986670319287416136274772239789156843860062301454075579661643939840,562538151190076964030234195481547081151297936239783625167415574627943600062023652413924467331734192137985354189642107304794309538934851247945343452510450190544965692498807933419944673280,2669765410506742020734295310748666949070884754217490605512556960513663970699015940908075069580325008806420461010348926184340940237619292359117192724249643720002534693917226591943707852800,-2188895399962268376849006396833537362781503172626911021458521951392884170311054240883301425459539193280507174964682824196473512095608591828489211550580390971606780199508754122586865008640,-1813279947131882790884624938967583508370567433998990338314331914129795417111427468862049861357735044263689147608839626267592859928812510221776001707600254424959180966763430941495348166656,661574508182792649296834173234063465281222195590086394211973706785564119238086844358018460393591715538217434054614825525933527146666686025671757332069769011736598176894655531961578160128,-3516905522276583666889905166413656988675539264267622084891792061756955294230316816610978451611627548143707544802318904606034340669843732410884154018619859773926189754283281171064626872320,11519036542759675439246696297076769202920380371525325020682549270750043980870626489993224982562919990271283238940997689134504553876608002637472084978161915861684324466026250660162020835328,6602925716036258818386104848431464000162400340631087269408484554921621481536827640660633415191638246929218913981943245946826488015475136896835185833190160230341188033996630600041422127104,-33793374338333575632176151538359128201428553902702057525419390711637397770525999212426169984450400722791416700503399055510767217060086842298655510624051079849273533550197314064283242332160,4089559455292313387526054806984365638405872949255096887085789243606301862810314767362542660796479863856598147223478010042804803372791581195357159424854448024249212925637811917576665563136,51917994698220296141945639925986034494454665977454048105884180232264963765940254434850203031590736877113499469660443819386350347405358444863899498513167054340330244431925630336381097082880,-27342707404742589369885980879980245896793766435954266621904629257512566700445087863211834240659584427226445680100890514684239526580436466049368695518883234565655854956557734632569675186176,-51854382858460905273357213952043164427085987302719107667662396385268587009375091711168194278312523937002331288303770918302759604599198555186489959414553031619326801893362729214471007371264,46430687904760338351814987049405230424173660678852848953757827812818175836785047805959496070127280343826856007204304002988381738324176466023016635522519934622552186875822938882595641884672,35252377914124338817061003626708916582609654364867177694784635695791409433533733334901425970700398029664619322565360706532520512901297615796522409594947484892760902002131734086775115612160,-48142919012440078658410354671143712010823820859103788814338385016239726374800832082979933315059360631295734324143669990195382521926558048293148926687179900822932657941326096609954056110080,-15469347696090121779202546976155396113252684574692422657146986173422647658994169205734105169811772083797553344884692193821780250177245466279599060127198221415436831560358180661931498536960,35388141989854829795717492941843259161138411248920379468226165798078061950267587336404283121503499780491602392046514915273053281854621696812192312236911149049948323980700091376592539877376,2812774675759992996950508698241048750577377720870197532559845505974954843435715222263567934175827904469197364810883987931357822298548137694386665208342643824325372771097928659457182531584,-19565741191779561912194010199044474956333496517429916072263840801496021174504773253600782128743532496660571150278235172299947330627722826478864017635967167949042703128014610205207279960064,1675508514998296444464033875889775614120682337824771016989702266367265893020123561867787986100442686960008453472534608335936723092155419794329100754110075177718692771351035290494595629056,8376709106439765174870084259057338510978205995249324418312217563302448137279538701808918456609392451260873830077405667717452121275433927565600208712189011795461210461041714022509381615616,-1836116370971527147424131994487886696997296914602923825605140282802283058471175579603163007043578274947929943922549989806999885304575840618885655446295791609252372687553538891715564371968,-2814374298484765856461574983125821757443659936185693057617258061749326608686858666551705655389229634671236392058687011662216325153096852474237020396522464256836272307324289987673882853376,975096802536388604819995666048408365404177918781305577973010687031456204203848682017295986855790274164136446231668683632778947684599157575051108548445104770049860112660574565404765679616,742558572408052031586357120845675908297388440480157279801710001013597099683016729076078803971487947727860382746369291663667289606161218914032449961352242964796570279103054480291743584256,-364931729120038231449385725695706635521723129324625285607691556500004174769198131121524448684910035441527169592824006518216884664540202155343014428908121301461124595779713507246938565632,-151386021825195215129868235845583668439777546971718592154238801645737658039017865343361007700696318915937595432203310508274441703084572411090330730671698337826605572834337955599912724480,105273885508840570467450688506840825133160935438580937946950685032254152015998958700550585011436412921145478109277034832542188450400854343365427913611056555392274987032663410543005458432,22582253168772598143689554802507675267725130919869780047750061182815958458297019473728634908260338928237593308928752179653242437992003715847303278291525890585563381150622921034120972288,-24324717904496330780168309115022625729033387269887433809384284123314271754954727014583224966962924205429556502534987367411010451814499128747941158332537899959606783742048318989834878720,-1990764208529772105991758013055350479392206741025351949556195115484764324730527862691330417426053788915546928458858841912155234597970750067579368568386787711592072481616593845428469504,4603820354743341376219043107527128754092234107486321919254615407416168529178508277089987548501419595740658412796372644435138279456972387097758531860574219873113274095577448618079423232,-65936282891626914323851910283899373110462258060044383465339713540302810749854634117278641518276976282572638285439592036603947467334148492811945639529090107152267037929020278674523904,-726193575632873909058543538332707966162668412535924592406730755259163052208124042124695975355315841068508560743671803538836665249290108981229930637060544157592056546670833970231569408,64579488497854479576185621252245579343099990727960757622845581315266851742607841851039073947919301837479857032409609752114899023526468996960200754583725078968710947691283128766848896,97138474422507843720940047907952746618431711958336263167284843065809176159569199662701109281601170966442385687485919570455527664115002701538841384148665756268616507282261627843618560,-14593749786318531378789684722492708891547007075358620994623824544591732258777945518270012642644787470584721943238564236007294764817784371247778821041531286115971879839837610116964224,-11235528345718768128105913673316022352729640340361863807267939646493846580451959280522680985014059626740108677891788128944472915124021658002769137381990040807781391521646814486073344,2289442437880771286506162807329254881450479248655919552265261434807738238453726139931115300491256797514497099216316149615902493472826251552162015742377385874945881650992092298816384,1144755916491609980334661782852370601203831288651395155788516043333174812735709588470473056044064159549444966068970741545300565559406515172527038780650417605301733013055041634732544,-291895991451502456186851460945679748002537716080701386869323178123134095571533730195712235063320722631828995960750281475842583771223302947856217517691466460786099763917074888097024,-103383510785844797047006623949800833453803016903803557850764393693885977030203445899154331968228201399348311398515048815285580195300504190955178013755322943530255296741156820979584,32281850879465642447809207438855336797708283379643038156863557223729163632615620249182970223721851254871119144080842602229419838440836030686261891278150896273523259856504792090368,8073733804044691136402708825128830304975324291793951438803206349900758996247711571826762572112978513457517421593245105754250321181266540680837776984273469303189556269857984750848,-3163687400766385439779157380563941279303284483783812730786368590344379666819748443020899489235817280098977952821209331524699116325290700340486882763993719030466978209843216286336,-502342521196923240926017016903348975342612172877513259511068487979154598256342310240608939210543554110824486715666909232384556664203323791969346722763843243465006137474887113088,269695596864888475722059257271912109886104694496606469275628690828721214326906837730479049723531254174510119202412388922608436809777339966347824249555676760433163367230083125248,19431123535843344340798253472563442342660473079661860839370920160359990518992094742859167338915642470719975534330856451612944457814590483569026965066228683336368805909572212224,-18939465431687144033701773762999567984314290843157775798123120366205383786443908693622538046473840964385536738959004072022193914850411420273782847256620221134297591877358304512,223595275614321940359185202836642047433746696777385419947476315841608947189115658034952717967016534163817422863705535892711455503523577798298690135886512009516555271393648384,988734863451082819119722599004721783781832591824775900524681142298258837139541548064376719478541457439139157509946564114568471910209896231790785538714282773607789695846977280,-98292583506001897600754025634118408362366129622258451269805685712856933425780673302994201527022268451036593303330007190735922024728399863860083495527531920769757766804167168,-28450021510509045609382112336689099992287672963653770380430808296890252696245218413286323250608238138253917542968759308581248274919238461230554674650035226842010783798911744,6669256713244576313648764431472789639501497096452640912838346059414307928911056858634352450609969570947035637254594629985387190763530421221973055336521607240571767074564608,-576248920379255290311018888098218369051956053854345149731221736837416806212801975975585414642826020760288144467389073704852781310881570078080630136014301236503922176973568,-63023220977910353057779529428599926979990551077059711216438526384556949659271716908290480593569986357622777446749179421415062770269792585614033655533701302490366721427456,105484817777457202229562577787678399825493285998831791425105477733581185727098690980329045593597163960786652969449561592904346955650737605939869331149592580468689951578624,-26733436132670350918369841544388003815167889402069229201402924558118343211930219630637958386825409131639439200747657989145272541591500689150193579712404962330611456872704,-3870484037811446020673801038262908850878506049108801928181064137439109156092481071368751822227134762263477408467011110839763977082892756519932807249224138368442426246144,2629858794683967005374332181390153127107637917223337483148778354979880623281623284317793373364219931233789932051421331735210010754484400115785633012460251393354805948928,-136137409597614519989502117907653638113212018597852773849540284578766031952118853806748783140948406941509676934704541390300542337144306675730149161110036071795292935424,-130096598182729135786527540363127240532671584167429681229716574782364212283470715028960088387734052278552427334870914875003112281136923913351102160546270645593234098176,23191866747673865427501382246298030390096357721848034507366027637055148588610700347782104879663966373830155534252673195214423462411983852314912777027332110787421456128,3143339750000559843944919371573488556460110947114860841189714900577924229570628305056869853591582128452479723516500948050643761459648683676843212093478316279657900800,-1310305830566412420553934066465513456269192299388215358167299415690449372201367136111495759367942770966796452886218086990149509150999884377021856108313954414854247680,29519374838455633837836027827077800333103139592915154838967991085548070879631573183844402667437574531968198345927781987926449070009370033032336503385800589694315520,39988722654810691982291626680912189779610999416030247297322502079117897839256637859607999715245724287090486346882481343203082493211520198904170013658569726792721280,-5183989813703645565742475293942252537602090660659608246006221922279179214304563290603176183208519067477778207085953590411390174063763525906466948687126250251920640,-458757918069598393231697331848470495315395289240018156371977123197693857375129980158358280837748010252009151043446352937481367291441122355733659583162862991881600,171401641883763458164725466734529892935920268011899094014567661957346049240569326691953905448480619216584505700194207884807522324894457359242338448732295363571200,-13587395305475379365757973385619470110685956136353982055615933434566287670277761505545745367631621428974536159742038929633851904811962370581883250630241153436800,-1302038270095254899142413054550581618466619434691393785511125950417981582240349309468495992588964014179004526594420313464017590211334629427065794716088701504000,621606451859289013794093739967387476158610628085484316934215036217132536136150961015767273277075312187931066282204225607879652796375799092705653477601470688000,-92646569441109619574842044991957184644300695284189102201021565736786868140881808124532028001692669073213062734176635667587180217119598696289445364669388720000,-4758802722206256954177943736489073339741490794962804145330487239996702854913420161124900371395329061502445809560739101952141015409384053174392928560913760000,3703151414082644940096845844837532364930348602233524832258327119527181405710847402277892233169016466649065270551261227206536412982256368113870447750007200000,-318501152288322949716469925514916455644116702692645535546752673092457850887765224915991797549449984448704043118582775665071348783486929321249074561976400000,-57398727006771913405429402951879405356173137897609269029710433494814199845175555233047098822340564349408255561027595582635784023456324658127626168798000000,12211195217823359507299067021054791643261071971831272556746537256013661317384696637723159371809981951093390435742121836654792111632526478610421427280000000,38179672483521699867318481085769906548966559207233532398993851955965140824425157321131920286464641940320841295297634635338441264937316338265266800000000,-206490485521596561041080300000507493906790016443912911256441656807905701945062526141311148138084062645151521318054650361409281343055002220184737500000000,14925391449330661930797246437013847574708602872595648244911110224665248846017957607007198487003900754951783250990960476052226624947337077326448500000000,1625080320234464520286358616664829970775881147049928198115718441003678122841334372377643150178885502353830684123220885600650714292730627299045000000000,-283373202180481550885455418278109941469015274395853456216966844489706112912183504039938738682277494417833664405004901524801842896028017196300000000000,2669089010664195857794359240815662000853312613770242584230982671939943108198790831454111116830974056933003548005169560813376611751560604000000000000,2260331233242221397690680584893709617569320092560749836506685521309350383543039805738166481898049881841139437841445003141711529226577728750000000000,-164194814613755490635271911034710495782698872739168002880525169261383034804653699575975219382958541038208516982321585492534644781554025000000000000,-2018561987411917438451272274270138151712577951089781940763666389206302071067106748529977276705297624381062462539072385347187341366875000000000000,681381637210997049896619154351415077257729158590574138104550467752263521144228259072501100744139634297157983638246439185404128199375000000000000,-37170990657632059670362724169992449830820595067986113502104336813744796718502045821098593564655465732053618343894265990926533528125000000000000,5693761332470369870105984759833055670756209277024304806112216797324588450314947818600775087254626553405832654232686396421944968750000000000000,-834835989109455429973910451924827319006436751331044635705258375858025622700252405535435130102092742315579985879054267372608750000000000000000,42521202764925218035390406323767296050073581445698811007921715038968452791367771551027781661179795361807060413741244971734375000000000000000,2657967238343367773849322979254842204635077641835392837484699439824680042967140108968798278138834230364291123052450276289062500000000000000,-553395483791029052605466795194081082818412242942530361101828595877266959063838126134329313070795747189533947619045783750000000000000000000,40805841133629923274734653479261511803008589880901330691913455615044306900855942741524707421201506154813221046716900000000000000000000000,-1754003129226856331654949971378411774192386720213001878806975361659255276012574392798005898185269286286017618983500000000000000000000000,46533440932584141455550839449338596157215830873622466948692079392620699200701098948591152136488825804005317258125000000000000000000000,-714601611210028622384523172882476398390231750453994003077237090729746024984591102114875902645605511521848750000000000000000000000000,4911482448391693816974177555680594181482015110804801993364682890071033299037129765879605373426178696728500000000000000000000000000]
private def coeff12 : List ℤ := unshift 15 [13] [-6756990317673372381637749779077795097320317699552445113995254601935438664021359133614930535407579833983187640721171948872721260802158227650939604246667549504762144977227612160000000,5609948861209120089697119242581466938121342974887377316340359887933116605253283066016232182293676392633263002414515475449073789692422224272262756519233892893086383244880904192000000,-467820643218414896762793074973410740034832368118889859071827336088685161295108531782186886678561610629939069593659180085926191911368464693885182633389155115799623656221579621171200000,-733462423241016894408735607088362814964731838805739456279157102863246074715323031368925643057273040995108952075954268411015622676080811609650522918640770991571304244307229985996800000,4273973466177733037146479170044311076800598387432842821483893813861809922197449289052438592277738634813535042716129850852077217643862498591981579236524371187845669079426692338941952000,644217349715976767679200288808757480841970074591434458167280643234159877693933914313193897234161573303846291879522792611955333247694078850618118062431064076159785458807797882814464000,-24530088627836702498619107783588486764599157221330692398910989658749266694869834415346805341065840079760320415554976785488798464247391363287025389592990232272859226742464919775435816960,20166777524682790144879423727829318830457552383802892204124844312923246279109310242162001249725643635580856275123490205499793903723335789567248124352514341104186381720414349567113297920,74300276461172614340839594637588571516593900217941811332009791350764151089692160520125007045015482671163401967866184863268208570327200487514310394628130947556696497728886897150619811840,-104739765253516657339649557290873884760575787488867297976101905487380100547031628014098508458195922053543568662360103727895006600883203296197963607454657922896518901263209070977339097088,-94979721411672524018768929774162430118463934200477842808817839123271389737271434680230362212809696524147126289683446011453349848058266204602033612679067102855831436998895868941655080960,241870634750129807122313334790269157407830906852863967865010307188210147084498938486012725541933858295609520782147734935025584023175645312846672886957881851191661239131931102721483997184,-47671590999623358567268430342738135561586448562510438898786030271975284834091183722899177819037146069736947406462101096435172034926598858079050543577923222402169142208464137736400404480,-272517582245214113273832531885580543742474540604648349762421262341328133150886724664237950596104005863280216662649999994447218034525908960588466278365289099803437857384921752554124083200,365016382462517432742754002648878140869269320935520550106974999165014239382849001802287043532139533843971039446159174155294540075368563097166476047352901307354333386382498600681314713600,1733980459248115840552571696556007062731481803542011005556942733364938689469102519494488990867837991157156507611246312394933083874281230799287607681471666618998281761396336660559429632,-621157537634827673226912157467113299868046220124588520031813319827235219174570523921953222086130164496326207415546484607465774485152205786309651749706560841559379752799525420892564750336,529964873306881435194441433643882198752741726797838882520602918638325569173207942650564792141198170515381505283049670979847625131043199531322477034720608529481361072146029862440035942400,565658813152931528158245889602131231119479888207411667712039157889485807690581940432284415822829421575605990360876908316846511894432191105333321308663555364970530994894564531572477788160,-1002965383334164794673390940282951472144270537968842555290667241062490252786972212602696552364950112215451119156824475010819627508268789352630395404831428645608188317089596774686132273152,-229861227456470020215852258567540452141154523390112224774106926055044750702630602123661699339223966811879574491111436673673413167151580767884937299910848983755052151733731328684099371008,1122849305280345233875953701625429651529332043840369311682248208115340457442379058506050839825448631858308366985370733457563927948279740289699037339867237541105646705038373131285650472960,-124428215562306289333113995217074127670018202270378472341524623244833675215133161713606553969071016885225472531303612099954347859622071530950662821984707015564519269169350994037912895488,-889590480541134494175226483214517123580721002579191518442107871644561411317465050892536848352001002479670413010425497277012881872061681691330924140899645853655125960203130494537616850944,292026264210425030799020074434855856538278553827280829707331520108453001599212113983042092702240758078259954485238907877134502222689348599677837227608246093685959621332959368352395296768,526537822243051200338875048323694829400607659113003800297248477502329422123618393235574467112981650750386928217414765333124353616818032892940094530727072156249878950381123925297222320128,-269820338874343759138153728266818048088365324974009333765136521124908299295075802532161855740960491428593629664322189216916359796313999776700449977893714293525815923287803336937150709760,-236223822295947065498474255576479920767969933813611660608450616100280104739754357211306072187663278597702439862183252337893587427234853646068724497956226886678509934651425990465285636096,168742979887962559162496074461741834495521551104861964006306711126649383305339235224848315210634239647329510401582524961071176860271458155022853807249082005811514679180790801267273875456,79013872660346335807899235016722969241343634364198475438894076923070511963182329841134665785769340042719379425365838832478755825618476058730182277305076048829125121342885735953905303552,-79548943626739491067656096927138051615611539940315249827424979447098118478019121335843264399760978584498476563787284058617990696903028957740856233063708527535665804795048687920058296320,-18184126404574209106668602949612140906849238718216841492566340683561249795506295712595686987554420037683004679055279853914702017787094493391043899510025848232183397649518788187306033152,29464688536218439083251960621960172541355881824332291577660415523895059672054194533641078081026948476108435117212283434313996962025062246513568446562757961867801800990223441652059774720,1857240475744350719176484491982390770310578405866061353057928357228693738515353774777329675957379980848460045055988740485705980503545050394273455792364499854700835602620950893728757120,-8745068368418876409705334994923948486960445152168944453156611250777539937107080438291569703947599198199098262924768107453506470675631379789855379664543744571324046187321965358680677120,574588663429917774579255624483487114320476773910593418333181043535621163589925990261879503705671484283775803529378633150438184447937248462623261589334109742435801899312229016164266880,2099418087363830570089475904598680258579172308196448892311912377807936039186291238077087309114085002120036418334661385807339347697438263739289368964141346132907992010829689688925464640,-372923135757874580360706608016549477151794631664669240902292271987204711594952394139725173363596384223751618882019811861157783905739960222052346310355353362373541769939741692860745056,-408900755036703531258975613353271167338359081214720536492994865337608879498797194036077182101813644266770396469078031804183918928770549945812687257136790430818537794614605760666123552,117648304614963922306908041693640198623545749565610907676231972533362485139451695778996612540437049211428492984560178057849561024632148527185839740876089295807310400540856826628106592,64471080514493850185055327689597497157089567859464123968345839132059674754806715950346882616543401375626406859408786225435153708877922838072892938207390948603380619721313239086321984,-26609162687455344810750534275005899859094706337838253810305930889873339181198376429357805524242487318065256956817295678404996498434045261593015982894605998598719566127482303745526720,-8163962671335933854798006608513499238132608823965759655610077174246566706567211505413255014248114549235167049669397522667316080863983432283095623525857093286448813970535848196205744,4736409507766397267263889080254188471873128188207929585525941947279912644077641272639054941363076118307912626448611978309383737057530810078537700734252512256179887105420192752535552,816093600178875121961063127148562168756773578004586323761281522524930481068908372533474549744814168392221942481710858461536014936390568149583342050482451702778204996962226698787440,-694337817975171664202032685523559631795798220219326422063805103710897094230867134672628008885429792667558173437974309612468197203850350348998451769231958522407744522652011447099776,-61633306261467378081594959144270370036976485244927487653829721910594009707678801804565558429164430636111883937006411779599321784707078003647226213738257672319085449223833229757008,86790254515736433618381858255037147058948270915970927712112450211408641808497108047496429990334724270607015174693822973690895243543988393367864562178241787404534649198362145355968,2907184035777531694408261361488870188029434431661643420218452174381488342248659031106650850390923414720234121902470033290138937691513907070205945779561672147236994449682072686512,-9548748102767497591499001011980000761609487038076326583192181289653814434608214986363581508131975407043713430491580672771348034808644767191555057014403557331037405037538820652672,68842499178662865869021070156493543458763060484127780333606894844827227358879863315906724325659433010903492613987608477188163216017277827316055236474802800265911072826521531440,944905655424456537348794649124391791280251397868098160053453276329599400572972824589640182845785214816871835679533740833026979392883574212419728492622016350808912109967482969664,-42677711189507082185368384372822330198137798290967910912251763112761251369774309087723343030652959791704938630501101078986889722278909570608450184281149830102568738567900258320,-83638107106776502387869452942392993669404731176718799543530041325101610984853828867541529618555177127375023473798810776331037596513617801285946973180772692753064380289807557920,7572163750913387488740291853095430717104095218471356773957448392218019816037702015933861851677128879224210177397288131255728555930957448667890791864285211518381481264341509680,6315619399088855430340886846434404871088539920382434731538461426151808769987915997401010437065999203788191598500615198596346721478533463037045346015430502506471768537571572512,-957721373675671999584687872957107480144480792694144954797627181967053381504123871403330092046841494096328809592350649208899733144167458457761936618982855970862631839761921584,-364860013666490236907871761425592185804908283677258920184996173154960946872787985003826089892979014553740769781754378813181419208971879902638820919676189135278423189947467456,89717921536627820302903511662366440127015952646317195629439125651999632459822109633718426104389859717135341237884631609194664878481946529653323041340906398443835015940862176,11555021263737564933063551830472672083030660819997231120909028842978172126290462495796925338800261371810420535437170339025858418431532488765639136541914008384629342527402176,-5746639872560872055253404448326250422277327592947332854397910897727793209183467223775967990343591848147274273182477156043596845288436175744412895033408203939558527412046080,366689677298733943150995429439842410277845869826641504542533741015936027824842547572337582097988061966158910217026769543167230244917711124575778057316411886307225089110336,170139120422798963492839718878591870477145628565580228022730563753026434600655421459139990980959009620572710431390021848944254674094330879496764516285777423494745840636320,-72672009392547827407181734989187507865324695969262751080164280147293292846865702508234029647480322009569265626326494472672775720605794196701748812695039575385918274520960,10373613327638919321777052777181438310626734716208862696152010727712508200230148788231184856442805875874833948891377844133542988243167793818917999887810354798116309696224,3985952609670122154444807320913066412728129044170701758191357912346331729446482885886762746493993646910722330046419440024335978372345315087463126188798460083369037174912,-1739484434727870738975116174768326687800111500215483654782675399769919714382666790767458926147393128286192175689240791396651284897521693866207026926300566347065206762400,-3957472231231826207422486960180134716240164488132680398111590540142232171681377052371480561309368335214847409470858257590376158821305436174753294709640066898902177792,117327326889568040705439886584959681054701075349268734903697040993190049966583749063648020583636873335132534014863572186461058004927465259182476826074591701844823405600,-15805911212951316308122293869847338021119492937589320099957511597129725236993975317404246263537553253451924660656123963267350223862961010282138386136586557127675646880,-4329931062853916528236451893899054387808321575431042406527635354371099573878878121188169488295301809512104290859168751798813322324118212452329832235107275984838010304,1311415603595185692056598084146149004513391549910522309477074918316377495475877213277644709461062940445158188998650128504991422198749125804889985531097194927823204256,38799837169741264002623878647498829605758024436405211717424402265422818183940026673041627443583246751411424144187613477583026808262955241634570733820937431922382304,-58182501024618524669635355231447650602991640036652575338835195723006821850799757370802224995831443422468573799650904995184686482170978241563261192315425214521881920,5130755067095431606872451291245596184950966268651654509930258634265101625942867971162800671953543280113859870389180304068247314814817545649359335552068891508564240,1390285057531013170882316535454449115933245875536493485987573988454763896283332188415987709452311199557472991753747517105504823824260684311149608707293552339698560,-311823895004076955001558999035422034429029361560873619334651276025580466580254768848850102879806777152663913313219578385725081514425027269736958402935761983252880,-2219213006749293931993002341001482901590520055080584330866729536757767024859071292039940522748040215382827058393648556079344164649857770349498224562518052062720,7981009321338194276722459916525192265644262102909507695191813680229385948974016548092168410716133178899731989423430055047058136192391685425786240606820395350000,-1029129435078640033528866300434184849143696082310801009465026671275043522044480172776360980998829390252632749533410868454105035812315588046430317303731205652800,-23200516468516970250025810320654517390248020361304271351908448490285745389832420476277335393899801776142004032214427315687471891650504521861844915901689094800,31069353604146377734770617617261283653311413788497061420662459729036681903403449632305391062172704457757658760266725768932535505806004008427447749234284304000,-5199276257041814659442827374620875602783871303104876598630980471251622306830817425149214510400369361077159918379933367177605674360860627661915597739236666000,-101435380891109057006058381476275634238523669218270317039443244224926782381793091177295191882962822392060806046432505092054480995498205499415577788903320000,174229693096175287097493451788553627181284079411557100578521585344737670003262113475279809323760337671029342284255687349350120495215668884436913094170190000,-18676898740784211588048114420655807641268859876919773228788029107294056439559395320764867408078018783869476545668101978400053894103138180487392550878700000,-2281320157022075192588858597048999484056628942707464341589095109490452063618493189834558227363773642432101296560689439435858055899158659609217140914450000,621422418000413674568154396281168435977249261207299822881221894897464224574071887763889655746258061951613934931591325484851620386319937354933430451500000,-9901022293779204475007956599393058882296233640510978311104720741974551833749163274826822894906353412155584242187798380290083580221909442060424273750000,-9774982273833502433174195036237613301077935048892936902268294811017217257501870242300558738675282884496852795873216466681176158906271912495717625000000,885229478702584635446255647043484902580924858151583921448721914277313229425919505767200872598285988288853578793152834844301080347780642461796375000000,67069526842398166404179275626385371942964825932942919748988528274572769881077205789771338068196195144881014178918313566300261993372397308752375000000,-15050182940284689880932757995444553950826286665726018556607886737739130674007080760665737996926012342252690246946396685443705171372166456564687500000,321704239836529804552182699791095039339374668487476779062132406036962380914535838312529777058723531763121689194126260542177067551073581290625000000,111229024288612908968885469516974590283147595809764053710835298042765515847916662039491760204851833676230877968407709745799362105606280734375000000,-9543138047095598181407014736456754343495396090777712579268931701961828886859506594059787625359335547453476457278164586421946089938027500000000000,-13730227920773887268752529065249507302999521239217554708129602833938834999624809698648361747733026947746293944862988584908509628981250000000000,34574469120585694941273863806927781539678900497312834963061798365467536727183614107616939687622614381698553032244817501861412779203125000000000,-2120402718337264519137796177958095947188910561808151524020177391120177248741100260232439850752982002984209895334505132865877433593750000000000,318257324152131328676314382017000668600908599306532379129568735852808367357753664075886093624037609776064427536507788637944095312500000000000,-47124196054489400238288670711252105367150620124714158804474285007017884258960471824979787762312761837054828868860858931563533203125000000000,2521571548500512335056100303477593086905420789229597748245752165292382254903890612899327132873922881834756247857931333336582031250000000000,140555057127695758460915002776210224672298015616687331865664011611434444334007799925480139063248759297885885806892892144433593750000000000,-31417840807680773146267194646354606406399336601715391034617993923250502936289722207717842068082651793758438299781484609375000000000000000,2368460953778987761669750073643870545515639170383797327569325021333236102580480323275445300273971418967985065376553281250000000000000000,-103345250108005177233832204772076204871544293358634161004132625942815986787884121609282307739284876849235950062210937500000000000000000,2774623173375920503301280949849088953897824144899276044644895712062123080989289026420348865403919030678297528179687500000000000000000,-43039645379774408256990968400013641894211680107214007429409957366517378163269629369333139346099290777582868125000000000000000000000,298410799271845316179596754443570861190538286868007373332672285178646933864546377605099019978178011732768750000000000000000000000]
private def coeff13 : List ℤ := unshift 15 [] [41351820762961827225658842859528804083149218690225953599150759644100435118418152549052473886896053452388984572813850563318731121728769467944732524680662296887648223557058560000000,-97176708757413042539860414764172823564860683790618590869086370783333939127076417023447397912568553152819755256188414940140865178400733091396124182012789296530473540315512832000000,1924467180973530156424805124612215930620193671027484756036636314394013050266502441375661660386370780305503766167971180501733260675190313135195037944782826180404117315310007091200000,2563570163131249219323962189111520458067946795909814374202010396642318408182896294157443921615483004442046730878136579835630091695167501557386289916274382859045657543807839764480000,-42030129891569548656256499498619763128440489624610517933697517990602345670627668452607886776680921163537230596915789182491052388408704796493192992518226788841064643578893019643904000,63192742641984584839488994656098601920085857743411867163915828355112157614774766617307831955601736076708638513613864251243423654426465583861449834686375591910909476909495675885977600,145304275957199796660671778505812414592953747587019300217477012468539548944843671581566948927281550794192529089252409596771696214367762248519353041360363366257354904481457518768291840,-441704712437097820463997306954512270993405543689941288347988184917782820049349941495399198758536895481064288510096756819400614868854538873126121497058250238962783053957177018165493760,-23010136960415802143639736740840295230383258606150840931668923847028588370158735738565048306035650882621375899942424674344363866427551218338007115352873695730496637746490733462814720,1088579399234441192032792650075326891806011832463113742486129898265954456543196228641559165807123944371492397897036130158090170512824926615297979754809518061527464807443041744788127744,-832128169081388493475910463030070440542117279105580070623017883921167293521584678842088682391889790854118254300870910704708707963814108807048913269930434989169392443514052199042777088,-710972038771918798031289616578313099315390679557522146894963944218047163457664611802557147392568486848121964263999431019664078836985671045534839374961544859769855054581493024010797056,1418647025263485675285547948431552413784100569297489184013352613723848593485292698640461212073347325410296369067282373019215489732295217044733557503152740046466509566552900848834314240,-1823078662152397920745594021761815920269590223826614979893423406449894529187420499630918554241654744802448361402317113611756761907124047710311001147094023481379706449665339804553838592,1388642767487512454643856853035533647702335730722764560375813358571373591444838822995106931662599266828802883190771525491089308592035577788611392862836500222705297914408847755542790144,3869516750567508333191385465439726840097142627693633157459496062105788806620965488658446759588165965699520031393919134045963943074878919338737429448912774046515313069141499471076524032,-8322915275955040172593821032325180141377829452112895796162124356515149032723285047800620226101529270089736494074882782258196563602620201485110199066613272946824524609528711326212292608,-747500805312619809569922003446390089189798263289183694204519967997234296272321874584014161563920915370941179816286735347321696947477008079788948898101560545631093923329968249042370560,14340516444384384486986590228559644761511691498240549807101131402752158107342421622729374488274505536373509477208437686602677494194240644568542359263696321782486681342997961238237937664,-7257818190228093762765998774211354763934275380037679371009426475750934035052199038276674988255631079900562488611894359780762269156269232986816162098709135598185949249368112183661035520,-13914413192788968013575844570294856241389730187733695795873644666014687015596418228670309160636582682674807836627421472896529696279501179481196098511525001257070889521618129865406414848,14036720706787685577297289395395721714277516018084349355308523723954094888116142074223545843990052845654735362326478615139781299817899858516025484240201863472223923199416485776371744768,7771304239932863275629501834042120174423177036122228428513300462379280372638084111930632350565651515554116807161826725269264359659381264856870108980410367129850492225980294019458007040,-14846107250783339959390514120550032072730034868993876886804787408606332072990964467119467844887943361464797772274237063759163092230974924288249304289483815817849231661365178488768692224,-1212739538988835676513650341866030016489822059321331832902767960732339764202227827980333437325036363928985845313485135533900893886591095114413479448390217649169638345551186075426226176,10742105843702904468450475652731829163212203583871443779394302401271146732473291278312318355381394934737091238627566339040886743883967414695882276464023620771919139724080592857222610944,-2106115479738704326563895358060569724781765794642761487518582127634237014341317596685032220128738957314130394759744414675318541158734001338336024823144869519491607934007938243074195456,-5680529185821157061055914154834281635264710933897834805318106481853994849140393772559598241815357349807131701291531378407316317883990449158411616985299683496900142841652581814841376768,2387805663622350875788775781846253697875233924754806141065956115378377711002508681855829452866144658196062665252596711400169942762614970007542394204964064632248711491618941088803094528,2228107874127441001934140755479299020909183921484979504396622012293384849933346729088497115205866097097367380859181083358816104663036331594825860193117007426476346635116888519028539392,-1482034472561440971343835709522725639373704076058944993443670912157484348447183422113409146149563698987359721718102679547885162610376303865888224380080348670847213996268948566514839552,-626752242421153464080742010829439642890755936598503393122901553253721800715780526635183746854881001443920580359456544018076211518801248931049613894537694858023964989434196887028469760,657335339329623740260826776650296089880019600951240310402521380336959506051927354933299783011816963530889864630854901006838617288915663361045806867640782866062083562816811797575536640,105883697270483374349656393813052845287130639748193046800770464935371062595269248620766841904720847678268721797740061616938533941215536186887869165671449192142369628811317039954072576,-224543931282469373740534532964381680348016874854964861787083119426829902932899743401525053139657108402343305091486306692956207032754277825441822928567946787890087393547262733062810112,2933024530621972315809464771624906482038764341116193062223626195496932469413187641040597861917870743733303536151518970020460551433434331181581403562275215742556381448331532569102592,60982194315728653111858078520662970588757308300179965829248914110670222428070545334533823475992369624996082901239978747244622314105011814632625266830179685639703646846645221448962624,-9252138712793982818846066195846988214403596465324875669398084861354692984025493899984728107437237903975700859207287935650155315771755471390871234552682331281240119001566277713406272,-13361936507416390061904973366120544268267500335178369300618622343110773773728024905317208016103613533176529964262501412885279277058966315675077136838393870701791641716928231758950656,3755572573675991225453546017440548487601003656700209177703218626752450280007210961727033174438564435551198075564040985705937436716573136256485544280120180658847600411172243444612608,2373331918314730053790273166639297055977983729624874708968614098576199671667007457629056014222296761171254901610213219804071156063692987717285921866017304881462731666377087988351824,-1002582182118171640248905448649752159240276128677985907970086790046182210749635549750240764345752699185378769074527159801343161628375863224206464526608429538808121330880576014277216,-340426359911525840741920414840332324802851216986629393172390695184282008328641524986026100154187204193971616145227869931587124233766228695671456431611360239267379307572760016799072,205979141413751811389554701745385683558148260855745128959564381876550941345480517690137506032483521640996322772056859308031294199717095321302660275863186335911316784036213620010848,38838946822128904456045958250360143808091021302247032090604284713982959413620144630241874510111152881845656410369757083604489841348636007388502596961349605207287679876986861371536,-34511259192597369037332580868356183243235274875816673505566939936364901514765837219713318372894901968731414996130923791250885821153845007770066331724531825560950437663177435468824,-3385014572798376073816037531596895701760207656358889215449079052825858851150968674630211099110064162349794615865574919625846472231056668716262687046049196368866092836142606734840,4880573054759170097357954221086715534412556590913174418253098757130759994948003947012168930658587739098839771131258199714161681106009251615795460188492706286665468938239176862488,195687643199027959878847594776475923255796061416967830934018807213902600163023947779446138366136410638772490177420210242352096060006209324071714438323590940461308652587121211824,-598923023288780079297468829146374257857873110263880309956698196848798515266726563420218566551954160427719464573103540518951100838843415610815673840891306979576382879745887895680,-601631725517257227852280860232122404671732107938838009209557258179096288952997141959720839042188184868633361374054540846436725596206121564134621635490264806109391088515904912,65267885983579399362627515120185857139780569085327840146734066283839228879518855805456774839572104049252359750422073238725709094776587191886574744753987659491521517374944885552,-1904840059474240360819219501059141779969200875362018979256070560231012348647926893275760738196548862881213275728436953230247012954121931636570588349024228287549845434428794944,-6389773893110613380409822584867423962441089851100720330922727866619475586814969076255122227151503016984392572618909835222213465905835599711584362934178525712816433171842324328,385680965374072504755448854328775266105244817946236618323086675749014459965308429943316766559667935761683494294087739633753927865869927242799659671103289632239298528173645144,555294270091623894525448075741671185086814323485368635232883824321685288379320468410722552665881149104270747379679853889777641517217878857974975106036088526333970857953621896,-56754888738609244306894311258993478879320236605022214913478891521761076406507656214097357779808678803196796132308696616172408615040073053989765490465691581219614545096493808,-40832749203743983475439025726522748448737830548150257361117068358595467781396415964333432366674559840616976875001585527303926051627301736413214761382625047212014970690176032,6769677258486251622533224585743846274765686134333311153313807942828143575407595716070699410010535536018279906617437197490074812359219851309511982896543029093871772846827248,2266838985940795961277150002673844130977340623247288636731245224885846123897744806610225023689189192382096005666429308966313500010002863187458386717083410521254123224909872,-638776446380204601220302348619620025441809363242683939332030983370596265690351570744821547149786953822959133992108415367383408162791444037891766536871842839020871347876128,-61371311991061314120915876367034438866583003515154609529258225449810697851076367818223002291070298617969001980782714645056987895140172881317033083417735530056647740273296,44702629923997982693252316048850410449810236333785461077193079422764077155589653866000640226888381543300356531292869171188072657768238689165029805522294438292318849578128,-4085515165035555496787832813508659585155476598686464742442781670405010921943261248629754901616827871768949537105724670716447714228569022652407451475945393861913992999504,-1948640712839309933366944897741734482220192522431545648751910911701086760214721036155383996679286607736474302555071288518454761079475310382007089177822077384010738543712,688463636252280890390202007812044090513324505608178940364473438574042801210038209197963694817562480087001937365929461652970259559422062600902152844039091574179309394816,2288048160261146478722211862084023038620781282492702761823830081288737115216752441223912781163994560770579933027468330365156001342717587320951290119943006662633012192,-49381762702269265470013974452697249557240850472516840116296123282538491193334998184661782286896219642021977215261458459584563212248724591088338994742446233490985470880,7647244214794155186968915240023329858718985359258172533270785633168270306490509501141536117288746085307433725440980593453219080528452316805543867335624497190295194496,1984289039934590022555775336226611911754439471908442127623878717513361136091450346145228574701202006321301388325451205961728166326390792815572821250561577146670638320,-699194293890417543433257326399014658169291203269341965413157297872716003641592451705763066112619580051541863171382465513291091095369604892315274278232099081527210832,-17391503539082369007281187357153158650634624484392161991474400200936830845116909519089496109043289474509114972021902374973437050288770810692539647694712387218112496,35973527526480900794996296909219668955293253729453561118185505291347702412306517016645972790701528149265226997840507096715982044105518510365457299513620826453752752,-3392928412813443282948098034701544239586945370239486655553642212350411489287692132575367627207739949797654736155877828515792131297067560665324460565041054865786400,-1095830523888073408255877788156353023068702295250901824349438976034509670329035729870496544006442028108575112051832590509270375935777430053674277894817733179706880,249782519839803662626843722762779580648346862194453187781040339161100044698754114919320398432025360674521201807587735517238374786014093601370700242086130039542080,10492132529237764537429473109877965280866761884697011971991800231600047375641375565905759345357447890721205254222807841781333456731668252870946627396295769521680,-9021124259991622239680284070656501002273053500308761922355252945608889823410131156892223013589161136980891602173625582691657745700406093430465181772989354091960,708573216620004270101415111405343818963651109007511780037422686024481584039209528647254398909586321787942561359264976309297571447252681584599795722343959257000,152515289428247090308119704567355874427538389298660441406934353246050168338149622339298216552253785333859303541633618908268036661619674327311695327615890411000,-36657417493080695396517942064097433344581710035778121042392685527323101953924197416491911659146247675763610297417131859731795750518460960774781142674768421200,1625471712554461515461091939217593689362756237421240480596352123739467846281690646461773280396069688180931138283568272312146945244743985741657582050568128000,665704518595952270847319906760793196564927062498852036038111675797943406974049075667139069423338796523753263936347168478575763334765331014793130902685358000,-161366236477882702197842172938504338335649389349403864211809963604484691827430908112971646847055573444808740274566449986641179649027681101254994793351290000,6342315669371200011268254248994015987104218375447810111234542715303575240674364837877722341116524911463672294990761668522589059790309200545593404110720000,3914848420010371497358246404190530210592231400865871534086119392562999442852231216958714190265844432005011581936313709732073207753933638722792156754675000,-656477787298388746725194750085561081017765043532355116343158045389946019240693286358217570473859586176780882962723236120065523922964823949663649672325000,-27677687642596933930658459989380040024646161684666884588181918176988337685536218263328861942009689665143116766656711259929375241854676178491947033375000,17111734467585116722151098107381842301301415950932338267014636027424297584880746170885351127328908511965339344479578676717874683422992724527896043750000,-906649135804588808667178063141063095359013962728240646088694236806320984428742708267200975368036828434388689904546002870495503530837739468479137500000,-227402993264678522465257720002842520069214554642112226351301274428592772039647556611455142301426149911464672636724886992524566588563884827188656250000,30699325171056855361608374965622458018027787958469626092084839157574477949019003430663488335815076940945010708586031247828602067402813392002218750000,972979004667829938709564925514346044894482039145215068692729619778098608395498966519107030155352757874751022186781855909614519585601002572500000000,-435750094541646952085867187715900099977829492239250441637782975667099767945499904376073759914823352022642667073584886984440873364876415345312500000,18255519971549317042648131976359393922038871001116339673233223226614555878840280522657772961704025143415872248238446889382178292706442015625000000,2751637218599386212020838814790473869421901095978370681490119671904919483192203782144103880980116082336708914328627000281311287437353046875000000,-309544612826811229124289744495518213189750044849894569323282713773291968425543093885753421638623820485901842125867977901527159507947656250000000,3466064856757981226094176781514750810269507617000791941273239998592006702759650295583960408546530211746959055710229064227374666054687500000000,923255008016302764518878877249655535548102049320082841774736261967294023689735551339403067002486299388848880928413900412826838320312500000000,-57945601370746630440287297042531111836821450348762080592018780714262495882157850394083936487576517072813097466717056637142959570312500000000,8493172696113737763172027399273493390861644837731984383813731270677680501186764578634531360116422629627656677970226622445503906250000000000,-1419728546304849835706802645071353300044678994790869118786365622882024100915150845090442435805624560185952528113267200264863281250000000000,88946381653075973894046203863317193192413164287408875318244372721985622148863235858625738201135651569832094996195718997949218750000000000,3147668949475526360093478702729313314513449304585497795558239433499475695936881828852088188716577050404076160249188045898437500000000000,-931163278549750512868391125644909943171560212155131125393654809554302991903626919686681679978160385171844355305153867187500000000000000,74387107138738645684935498080412260999364141941868273136523682519635176395744881024954667883917155849902593898474218750000000000000000,-3354038303766476160517376294552675673951619884302863706147996528114626850777445246655022630307642491049983117250000000000000000000000,92185620819594418269362934198798529131380874869992614631094981309956974047941797072556745910711002410599166640625000000000000000000,-1456654762851059019696066089347977124322330477653078647859349818910453109286193765318762656251633820631062500000000000000000000000,10256106439798239663621414669305799294521540439251875543618652756537269920281040100345187859568983935812500000000000000000000000]
private def coeff14 : List ℤ := unshift 15 [] [-339674536342554734804281853377705272039763950467727998872089483314243953669227976153002766249205474872834726313606612784173819307199276674530734632715619581250922086400000000,-60367598510679695471630456454734711479998817950888641603224037050888514115925277654664956566475235212561096151778092331503650483711139703586231035655988286796692507852800000000,413127055678821767794633724066887635910846119638742585204619842504428079678020659071256111092986033494963393040822311792799048275459610510641711302562947691762647746740224000000,10088430030993117477593510026799665347149025137374148395639142883592771303342372689799813281032484246007914313398577641194401043353606735162557063066293143503851845284632985600000,21689634420279048441526659962752561288281086405868095339136732204115628668229041514315985920029313318094809109113565631789977583350160650614128166233434363757575203597095796736000,-22534384505911032618610614006410542378285822928804667793827374887607852661532847404241311495698603971055453168243529915952961365513266451216038310595057965405012358390542342553600,-314364649021261766577865362033827543942140448275592050685358406828968730635571144644146454736989604074501091208649972563491806822362035678914467425856100728573173036362052612915200,-387354831655657499604270761208092521820167630139975907860836356784393813263961834420924660784886254433529139803807242117117900008445648681880211771180761880261723066437956544757760,926260518672884124043775409561130273088221951999593398146356241894737775061925654014534875955799698697910629320579651149446061749688924894521046510245254859716315634564726490398720,3131446248648502083271324448500046959763746058909268863310665812444312886844376051110454780708083180419230404886416284749587376377770025024338884169019320580678641091304127377440768,1311198241925039328180782079439857600208819619485036728614208417927673289072785821170041817591860543006118334428497369988538587162415916875075083569736268812441612377760050817531904,-9750388639903547796019239840006827229469461869510667504573005724811235788712002898274248648538628884631135182188562682007956369828637629559781937276209549411570413854119431535329280,-14316251938010259615432930447810662451867942992914565681337860010106201162516709325268431699966821736846993425262962970704743897642403521865982983851114616504727447030591717522800640,10244012957674619588665885660124236177831373076170852174368300058124753118077772161364542884429330776557129139690285888325798173965048699155595005823727835600316794601031213680427008,33134827577742171313069913472297775286946533812725021747146863195254113231940632292078884004356941685627049503188797238372213520782855141498155445630089721666673865597626565726830592,10386747979465881835806996368244624680240149344199490079250605718636727960020996589688810229939553968726895012995177314091563902798207699472539206353673285472592885334197176081842176,-32481636639782948246394857710732079479658844722796740295181139325222577968877620658219804525590064618472122207054851681496151170583454491564876173572003502198862089475592090286030848,-45260205518213880251570981919297073488249277118473708705547832126037178422118463079417290949459505108456463331640934389934659647046213061428307797099146860881817080450761147212103680,4752188854251626991022246431594646990890517036235480156548295045611264842899857150839922635163941212479001719473318840895966036168409425853093001971968085717570060922642888935866368,72891253536083467285996373392984373395198868043245281190551231522607770848403580382445819506195522935004087118172038416302419911881248531405762075080453476820023068626095335699120128,23364252993705383325201731290768030731233761251584453540186055416962156140281258214482235475697825740748996794638988604462763705243461581694575745702021759346417010569174392894914560,-84355876978199691180665163453116542076944323322662041079988957024037048836066200534744830618677366020607033724280533816117542257883817426534555290276781343754050148317739280086073344,-30431595740449077726820379390709110034175243433054728933268121719182639278566085263741664823851747555470445908669800145387351546237559024019771488705043301774575210959865401883492352,80240064706743476730103354541050552260375562551253021317860083173454454276952405559556114777693614470094349242502534707651250350159728479540741422232381325417901699896619602574049280,21775196098211456220480896381004235062612321583279644347214495936097717639893332789550081724779489561672631999941640056469141612145171009003496033938919122323784862228261397533687808,-62085893116648792337367059219953938317025079498560475741099128241982153874196766378537049313440887977089520605355577107363546128047896576801973446768851692191171481283845409836400640,-10662296461240097530739230024408507614913976366006739358544372323487214978391789873203477123665209985804887387329050909788789898023472197280902559445158566757182695379154515034914816,37328153462794985953881491169112400433426440130601742916384278759476698176636597727142062249843601145276204413331860552001313819035609416328240320866811436325313782415046210604244992,3229942891129929018545798072394286545869172065390095702067783828967696742863305935962351979568012127161909651368334517916513610364951815865289476452275131985127718231541787469033472,-16775074787754922571825003908468210596981530220584457209182229879158563060021940497841591808017853718694347430203963121806046122083053400992025635150009348208484469882549485764724736,160758412150900373989011679881069307126044494353557297021198970768034500010935092595580864760097438793327229258022023042454787175136777522432982044542175584224459174206124833179648,5351941115557641043059704619974107107492019959956256642918858322162413601483268139272375116759806547637028960402974237208879620298916268989842760152574419964120465662677658080811008,-960647619412144667818213981352342693749583532243931823686447790028533306459429831956491459706797573480524895276831717394970464642344648031657740372387257392774034785032390446982656,-1027352312212587183200388361750704386054325329631630395792678583918056003345449540171563009871542798704061071315492089980260331411892188923994113504789491737740009379313284866148992,707988396412751947584968837844356951052075709536502297175896785303632343985372642814543994389699535427836423570296230416261016765251756986855720529541109695057329723670592334503936,-8453095305853258927881769179329772741330327611603597931418216347992838575722356082336419289879799777650860953410962406410181708900124979835269537044735310171255453572776321375472,-331866466998018922983266885503859911619631592821032625096509556472350146203272043245433403265132074258724854013140702580332990558401219204631035567124422861445576975888733421581048,91110188777054861452892454225268320467394493993695786764742282360310880224240745094354414723316579469874328014913812768997174411068794733035910603958600309795584772704645848998000,115337717249747601953889929190666835819862521449086558846014452741554661609693954216152671041463483492406591303871954443435047214223526597843034969361725209257128766618932575871008,-39985998882599964800040376286938544671133561601872189109417243089193078886104735697354246381624435682862644225083866600011441485792456684176240943669744051582488537693226115374788,-31468748678923307051169414642572464667596752838363563982372751242611404953453937738741065331375167415636072860264472188404862171066051257474426097676921614645486558500802475221338,11260977374502172643374248270522134602375190690525790421041007174886197054578147176385326819250102950728059666657712233174269530098899845788228463226609807588963412630819857039602,6973129948754339634645952048754746906687538543257683063255640757999438421882886330718746316692605846851826550175948183660621602659104730501150231149390904546739294719571941280144,-2420409273071778087248616322968948410542004582631701560673066785142275524526411336991322932614338992464338804466047413105167996335435807902219348668563994051515958423548897395574,-1289235183070678735285374730811466267711046970541315498789513563478083251228193474954543054288725779660056470339372494732315338856791494748091018146130003419480889773930907835740,422137014311700724695596968367149945638316027205800005994628190709933377552308542529243809013390525564982699718927450859197953337109885070317574209784201474145820054346596079097,203926529182056569257655564854660267871507956574569210827795320029056896860804139113589274375827273861003707356480690911926440949943381263810091677983992533487409393720482989758,-61764685842878344355781116142104592981025777349598690684703586682192620522208728709538131451979875769268957061552141780560725712508965421390971142196428564006800720244486276404,-28240521487516592568820288104956123295759932296469866090916143447570170988818661540145778808463134840637500992215411265382623958122171970853102076682844554402196984594223046146,7777017876418157407850254594758077583431226320796543015057392043288008935173588961256586635537454170670370062807434597949271678991698869070224812053020552437655747737190668115,3482061877164861130627282645943997121177184134657308876215157619554574494665809816758766746610295384536408877729659498515313184514902164153418556198152120020818759446847074936,-865148262194522765340520995145925413308247247966453779263721694610961567819663733923971298044863807608908266204893968950386427733178024594930297529930731997880012069465209872,-383906917494811467573660028351680344751800412827436014982392247903567898788056715757152728405747797109795842457903540053701680401174492301836168849827266656415892365503429172,87606282658179328704877863351111257472608004044927116636282891229602890811412446126623362992970454486524327016022662569403423227328400074727241769243764885371668963429411569,37380805018022678149175633437131689329759390075516948968041129073826664697191914655856670937147823923881500379832445993415802728455400823027637499399876974370195078653790338,-8291231739594578802190164088631292013128271827777280315601700882515341574865073605565319175965992714543834054234705055644447166777805546979764987720324196599258725496611740,-3118729970258285164376567511470379191533007477252908891210316902302349414145005499546468105481924335211351565689055436874362847532215823737733638101747583529229863115938468,737964258768380555688497462579412949887535326536882089604042600592684843789761713230498391023962199441660972034205597603173213246975886203264191359011257942283810596512119,211181894877672173823343442431626870010720854938283449963504812261871182750138707612379865906437244721830047877387450681295470057897618216133233483129731174626940137456980,-60189964703030607109464670618465373339873297151822194702060900578438686780176997349622403221669785990524514567475261150134310068419186772076227742780577904982647672062646,-10292514339526115134761138718447752999053731089436763658933027552525673146006725894296013727825725196443275397337555951112030950013109090485467579251751840185011455142796,4262750819451648046811216917005008811837850745737886411106241417624756421125039765617995101259672061293026512385769466771788656405776582413076548843662215378541159520176,202107115094848370602308677766237596263382481794706466757446162188221741627566589105838630855153804266350189296069103730284186277276081708958882703679322537912311693224,-241902809505834048167217840139027792208715303701097710764845692522719704888492371045650271025465624887570889441479393309231920035619559022053859262400641990952401222972,21065244655349071446301242022387400087029819497428819986278532045255444485315923682993934745402701672132122769921400783232558106986432434435239439835742138303721556908,9327147755598205097837717185050315053071541366642754016786120504898104477294246840489482375792940855256435147321510177612097514529902936430571806464747860621181008142,-2758054557733189764584439953959345795449068026785928021291132175755382803885788659076286273072852003124447490621703724936222570170296859691911168910480002050461954016,-73435209290274812271730337691909629620175225203664741952706568915794707273317883020410754533152153817874925792702676052538157287476837073632657445571209012811450784,176976817820697417499443400912466338132256676093513298701126652932169978415655682243492711972549914341357660498162695759209516016771070691588050427930235818893652240,-21726431403567902202975060770980689314376325934336166098519208043122756960882161024737253643319356822786337423256601295370322764135427699492555822635120171521938558,-6815230583146252829944755034349555420709694855625819188272431094848308996541180515976131594624088111649241822499254101283744885982064098419528222766133451091886732,1962665757891415398594630773581908398535909172998293966798401386607100593092579205772267638265617059534342583657303805515341064109649672931341908259234305851559268,95104636722777731880665680412570029075270310418172016677082392792747082695917102097059685284479146789277154821611918465702137183342785015285231437541485594271694,-98149581611712448388555158765871735982383526365206898067430992709361658178382417221067447900049514885335101907538122416624074237876190055131100050339517011801376,6710949865007645728340863120062105370936101071142802797493512052455576073333300771802030787056493008407169907818484605424519362491761579629406158054975765495400,3071551335091034567138357122736633627779907891568097880217183237549047539430421662505367937959311538431316259027447522095946544012490920798894954080887366212990,-551138387343201205029823586523677316766566622977304893896658665079555283975605382787994571462086226965402375569700436532133450731323814427154283921132541670500,-45061638092427175029066289777768810424378758098728881411234720042377180785379413173127636335280469996440763736011796267114692801278039356532474681182635765495,20834467254556322212921574601251365768621836531323856767276461575660446284653301184080889017426145098771046221153452677478636442388583742631960751905926737630,-898463714857006504988917699824882516288398657269355053802039208537212586118523758263162032221842275086632598692386837164617198397227332526691519697354100300,-417614896252482814198223350711874718961363099469865118661194737908313106936508230222566104940964553564110221466071843240330083899819356239312968375151647050,70430936923657880386763926538869776359013330272731310864544615630290407784238992254630825051799602901674682751165593291668849224548205386603937846956854575,174665738374346271828312768840188267424282212269878711343283765040274750409657293343600295675433052529833490541201898440506440153411075593459299907065000,-1793757525947961628857593324871107865170039648956474673007848802291201744315026569670069379242463680618165172781268239564197914950979431798959904646136000,273994013505609742860574167927593711043189132782071445855401448888374100595721231966171740266812890455098562094427417150775464439538419704385256765277500,12952279549833981829520754419359076715590974506545405010690138029131461265073895179354586169226962011126151045859052208194987574952379435743204889118125,-9199139166182382432624663171420685274226657063594161246185071104015258777130900390110226032293789009503729206020137632273382904963240595725013151393750,614144797254863103499307027493416043000776488871299176769180032820740479727877307222413158713730126696411612087623599416023763014661582781928608237500,155474481378244534339955899235383298400922452961255781565760580885418348787848157565769925697996597522971847954516648238485219235332078373390102750000,-24668609461675177780842051593698488077849361874590219890314841003038801900300884386654184896491159095295631058050617510722498453040273624026202265625,-1034960505648938702144814758086722558140554947225201533563692286959554106442119512558948286106251813431522842400627368120258738315810413072492187500,463071832203402248262224835664600181288606966823740922762419154519857511403702408573357647739340839138749531295105805541407507551835077971292968750,-14730993381435888749176242827811549465144109975188802518900959721798212325284020219312399074066255417559785671972002159070777046150918919382812500,-4854771140234323067929465359599926323093776157404570902047939222937699549060715573827286425818583020061879272647632539778023841740876826113281250,449111604499666540545285740998557969570049596541440622634275224539251281024655722962924038732581033501820328037714007429972842044172211523437500,18524926162738910372353713150660605906414075404222280362077850960594390751715860052086889224229782777624999526190414510078697463659967773437500,-4498257431418259976432011820366733804646879444018883748702499942574662476197444323475624554664935581321503430409424148139657301556210937500000,145279674955412141190562238656735094584064233337907956575994672475940948150564858863875874942515069958070258480217779002301954946484375000000,9228423718935901423917551851308378386925657891922591161481229188914397326382387335976275046055056463882075398839707628535052206054687500000,-580549442930178237450715177945144165034392443962567910714550789183272186119567511948661619505192084492848945259400199187334497070312500000,72192445930883509134270874900154330989131547237959297531785636314005449946250546285891954472823711193025584853932309687458105468750000000,-18030849103611124404914793794233684807930369872676286756560381656505698883117634819956425764667372407189335122129020982009155273437500000,1561745724483497173930443471372836249924803986220565717668091863190898109900091238103548179131492521126150783072657209549560546875000000,4237131079902988525142313117232192380125738211243509059652625251738783302295531162769994004186615517972697416973666497802734375000000,-11436764660876518000218764020666961064268138099703911023813027055468007993786147442022575777392635606491235661983637695312500000000000,1059048430586363996961744560407943705244083725135750834565035969042598127203772247406695789630220502565012308088974609375000000000000,-51398488354926593716776819692296413178345595087348969247365844901191186434764761794318576958853346145042176441894531250000000000000,1484293635135699968156375813827806819245732514082573000628551075620664945715345155536965384859895466777157054199218750000000000000,-24350758544867809880429246238275821756547331707783575905035697067066893745471030104386492316638520627614414062500000000000000000,176746211586233127062436790719001951004426275435331704582643785874760640395333133913632905521576041969921875000000000000000000]
private def coeff15 : List ℤ := unshift 15 [] [-15164810894410082115190055636378697669341836543146968527415587357917506969668295321000727151475516595956335445973794518209728485568101098693566836276673864712512990085120000000,150941355477429860208673769074637731610393951739739187383330410242407105582242441173359699007604710653700558669510004789349886587607648867266636251594542460677725360226304000000,1935610637928527796661364221388311917429353104266543779353025787029284133285421402919986685556759836741402326919866989648007992730146432173429412712191340512576193176587468800000,5298072270050406478032671153048630583795046272601879450674022885160472635022304509576820681613433521477127194019941673651085397420467440246166143892014780040121619311618949120000,-8301485249800131539845920802235154176290716718277048994515343476389095227188077888228006768476429192951408535080605398529185323271379964166057229043608539301474054892987351040000,-68033111203763389887072790308379279053436533402546206455206327048442674162968237541233318245706888364491849757847826736492882365821830885612472899553999384357275300315463365427200,-81979848805079971502649011822126289064828899593397784408114705416817662622023818619514399862102798043312645415980626716174104482356182185895121388872088183712867798508556097945600,234260987200776092536833979518600072451847308452344210154288247698368905359564219492759954526280181971156272678716366045139311769232530136161178072936943536530894852772597858304000,741421479913761124437778771024023554464931986034563486234608959644110584059759469970842447604823668917546058619218182760573966656274055147849045268845494929374687852899915760926720,106175843872341043285711758548885210504251896361575122378736613802858266708789578634472100867289727399970605055041570871246101693906327342560543854792815415082717276390088805187584,-2319549195900771452640091702272420489592533971279845852591828485574448632065023501580658171380792684351218518338188797410189696620049127870897934992738285983202066883411263893798912,-2878082164186204108736724097779912140229559479247967982761932683685636061156611193257722623074406167180555968921880000184765484527233850319369502432976721265643036226705919781634048,2606544320799708838380147715875173797658208491027801691547383252309292462441123484608910388478048280240301608547552402190478640620777702377332202443543815596222304251416600819793920,7966613635745512613166057911811359168685588671858051019498370539097828387057554258024957556853459486783297694027920451084927219499518920341972316018930577027389966345201733020418048,1475375804156467391808061298698413460382214794749540964549498705381673899727425831045081616577347803134376633962129784514470343900283966613092744624093822076368526174961059323969536,-10843466187175704614472289501996839948276237480972450820076014825699829597492231666134339109538673437729361542343235511973843726328258202218810881777977969517935080361455532241846272,-7853482037516063896808927282091628282419973095954236669501375629023150324710800238344063662381756055772116964546649785544490656915292108899567081793928775090788263758946442315563008,8726478585018543630728491824757602176788347852631861166282783908380818525782505890607219142066835077011192955295087314233392674112868396505067931069082346044981645471458651315109888,11364404822863604506473383989753097405197324306856702174495888323760285868776358603863847994703170206234784776185588245540630070671277090345267100385915757323861485232041728585760768,-4410828104696911362795285572568272940593757859319655184056082602547383076713555926821169707859983777396453716073245878857299044041629906306673396820482090368623223794389316888690688,-10765357800421913554096829589747406013688001798163802281289569057190024570943797786666108370532113447055103343285517210083567696571912857105703840316064668637355897636440605097721856,1133227612627001407314233274227681881515021150612270349940659889909669094473082242806173098436731422510211126278488759428453725999693083905811405303818157832066426210571561573810176,8237654652285583773855509261782787846345606349488541743180198018412545395290317698162959594055874527751446946792429796929832319258752861442376339199031327840641028949482218838294528,658005764785456685800986099075325860559557170376578376631643903274420899440551494568693691948358281456390203904242248817722682267073055249634783807279739520699616003392827481391104,-5433013116288543390375179744560182999237484976119156895866855585778900127172948947605477193275461135923306038159902215604578147504372127452686898341588930642982917717740164205510656,-1445210780461456751389557960302979095630188589109580390424198203473026593259460854012479422710933369877812671665760777000269709432726863949877580446088199362065352887876052555464704,2959582862159047117510198780892114043380078484637970965218284105248924103682962943096966034900802706245239202923711851325304711079472352299412246221255381682765156756198297702662144,1440130634150184151302674243089198489122923016806547900658126282160762705651060195243946611646052499528841728864854242955350107107888037834975031270727907733280882836230938295697408,-1219280672944535241138881843447286594860401340995852126739825231303864979576581743647859511961189676199883990650390448671907164989619471181730406126204720174355811697279137483292672,-971862120758278076172816591472523968413733122760763133971926278398756576174641485041002248190522135868784785682969075847567163237716278935712130455708686096010346491051333282992128,328290148894462730932192087974870159361338628694693988945908265444467670016666353040046032418068427822220025711744545698511583817907923992420848475917044391518258642513117335119872,478704239628092316331011248945507749497212640631123612177159452083209553715626222370510549608922133655194968617714610884069271593953146367572402303974252610372201573140794363527168,-25503531238375423945691425042031332624601825209218169826396677918017029718649910562552022584605908017886739325877184706184037586280909484998088326072668833451303584703461360720896,-178261686053850697239639114417127723991626343645173765373377822774434713288422995308092301010918473126243785136668166394589457015247533551131292986858674175050332720071634471103232,-25126846495277438169634136698969376153583873591030297865628421196476167881770860235254111474932823461740431377370543564368925392436199732889967230129010725771979716246581438458752,51282782559824718967281336781685705043148906220440382442069835585682466423787565631098413372875846519214571747105174737483790871759563507341230269798742667970051598309178050007168,15440015346877691732137992610816316642828836154549306360211272536688757975610068838892610131775158520614277521279331559589617521133960414841748968030675154741760017799739681970880,-11550064949429610516803482475082364109926001076813616630435913325214267650660720773003759443105917374326843251882305730138054194973009746564337344890481707270315145470401290031488,-5329251021769649384765914242483379662169712581484710247217839275071119721735411426127672840127208988031206485896573341035318140632234112219254059963299351157724208303899624226848,2047940370833624802002216138504138154204129427377465775289947952211854421922645334648116769836453864940308630672932266326545239434572810536658793715196788464074992063537093827408,1346022686344671879018659119106019891124908064578218393637483801522645717616172715751543275937337009606780368614592276856361880617519616051399992767073845308004758649801002501008,-283783853085090915172195955648792934676689382349571843416873178920115925549412090588011650195099402852603601044289395387332999738657806017097917352236500643172839841272712556292,-270126824789151653652025500078139382870972037986419502817380076266790764242292398478202483039301200703415208510621797139239823831535685061504165629122073255665425408535552550516,29368001385338665463293215884047980546055091461637958828659598244639678816326589568904383411872227255354509625953352333227483869253600973444989574646276364576652152954015978028,45016859267671937155544441323258532498621893517664129330703418232197679678790606113872905924765635005383226097035817205789428589356635143081749909462428727070362386787179102316,-1791021001731321676941432022316992484865048376644268575102210316643699272710153066161134293996740221713562444916684252478448082696971754018036180168387829711345737288913611085,-6419329478683022245254419880229555033264774179332004719150979028819671227552876341699962423672813039792708675192906856612802802205771444224875343205225440802237143944879904930,-85211284285187312253545381504688214016504304376376293271748248104308953455304653471320704790338898563350563435731338880710661749666856760996237239743995189163147753150028079,800013046417572207151738893397920135845772328441398551128386274892462344824178249531870742225066563863771269196936346900026809244590344777565821687657323522717858747755321118,47647549001141084287072033516463012186210913088159154825823982836617746312893483864711479063331671396219098972376779589397687696534254892250230081543050475581576236934112808,-88340681355019937842852575437953933688781580824934664997738421372236912135447243697095841494389784537924648540417622644498996258849954382083732928585847560675432956573651764,-9073226465240032878076087317555531098362723213569826839668042430083592307141211563037185170987641677408118160386883812828741223565425150738475203873426398182733684306659788,8714673116574647594283743484337195003969373358293061040276130567437401761675556747066270545627921957118703515889031659718339030617109124020033402883764846727405486827726176,1230874091978255723906348939031493775280379109259257945368806208301655563397772686462159774190889387567665247664952021624455784401749441250882609926199791375519279382384767,-772068706921080452688428289254259266753528763755807132487479196578510162656498263505042650089201489689189607353481667642308613091986738337379023852302626328289089271114738,-130588627045109266710249625777694130266471357741151375603074690890420742571952301569998183982531382572152520004661268179206544434547956275697879289827997776723898072031891,61593899446710643148669227233819815729235794980002404618704544325173566904004392717350825813779267883735277901942119832049199172354578211939333782174773627464445253808766,10968035496681416044436888853259224993649421730591913304713888077883069432217035759778942350325065086448248258135852900921098472517471136392430680377254905294863184819726,-4404953079889209764464691952496177665622828979359870174798292880970948411653934232978887914388444971757278484509997682172832534353287643050406893712918109529909717587324,-712527666011929699806227202131075611856886575743406708361068286408524919699388964468084215878683805883230357198694534816125804201427727503438665996872158653666102486170,276536090821215373387605575854636642523346714327709188103463755036299324620203334261266945685425380151851783781398612874730714108201098028202414127066509411439713994616,33216915403384824254840114102467023935313326578847435964179031443187692417972512137942039999549290519669307343054726759893665119756486014056400013335712215873233682262,-14475451635233208740774220451825862665266333409749704594538119404228321549915167296940988957721293433884551029925359017814391434510950164063636341822778676961740228876,-841338683474735859299841414753523878334508330667722131244591022411790229914895579244863163964777764293937377423215255115416130726229260522339317827607519446134508822,558900566751287439951481042388782993801063817549948154782660754950832549517220067038012099301782977078605064121823471893100953088872009361087238530931459960814947868,-13716719367876078917207834652160046695270980081483943543965915400117082829349766362082495989283807128407110936229438346385734215234911446005992606796898422803161400,-9238485631608491656269514153738536204102039183503005690926827740902323938660413700667268103598020809484101559371043094175876894013698474067831177382348684905054328,2057152964796542520311899846391668908470085384502874276842489634117845805003974017846632946935778528719984512672120667460156034146501639984683528335724534852497616,-653203691627999260017988670955531823357988233645062550800676813505467397025596049711997189895431692320714281557504886619062269281287835476617467598343260053052048,-25505507813854415606296015109487581518288637997316709341266665852132704271239624798378454175159160371446235327465838412522740163758931655772320616080218757465498,68092462215552854996829794882746293492628173993915645535898226501184524998233342373380328943406602511787703700459597809518467217675803396885452013820634824812620,-7669854883302670833539528692903520198512199611849994825186152305731550177104583168029359408258983931235693534903210353686881575152134044520318660868914980293342,-3241544177649229903130647362989173479996596311785110913188708872432251409841166633480457896250246209831406087601927868198408298922314221481577302786599934513092,742349041773254329986410491205528772874726524714444734579239907909433775338405165206128269382356167355551229048624393242797156510526527942875818783504924690208,81931649658330939069313101202253329002794768295144917049579291065499249562952795627328523810957198739316875883295795918222259433060892226888734437669108479460,-38060653992841977134981556436861885857845069303532438013040544706293295198166571428460347852726289438618120913071019323372821205036722263340588666371090686000,-15903139444294925396849385255874743607335805671667786481912071792656058640100242645407958749176274110816163153145164306276506971489573236246230871088859060,1242860194236033530471869543549363154076382849505471069871081825147886090127734848218020315869275734362436476175548477711514213994743933177046783958412316535,-84157776344670432094564520111573303390663948759178596573885046092661782071622424274769470053682794695819986918122107736891961070328822517633117646985846090,-24536994596871127890540332507268100154529139674090434606701122451483994706248578928588554351293755401052954848737861659683431324249992097764985996996294675,3138903549560311241861065946756070105653716445294259222222593207818054637286985287688498889565717141262803812599004100775821802170169761743928373502706150,177338114615193833033111546918380933601650989261429609497769060396713222862435876357970411571926601102534134803859401673013350556136203412104899258310400,-38571171268245753079083489605964524230493174580386278911483052252626663095773689761521104319720784706513947730241329514027408046872812082512717163336500,3473109858784961632631044845802574962720778537115640312351370946875207792334658373983228299122888786428137387352675185704519787541452345181626844075500,-1001431964512580290041240200487207406823484491704996206912624904054044900005473530843108654964655250939011516441106698155099525568426037853284546870000,-36957556060704840482395891341541540141332224350425531738343638350278400742543882767689949739400727535617025367330659520597469125162508718910131673125,53919337079700161264154699279552805403466161633177850875758061278862654373142978524516463366545956073056843025069184744192048932386692210167485943750,-3699069130373053397775810627911498222943618442056851775865466524066172194952451073579195593884712504543293702622564216653773404783459311436432009375,-1077855227808837532974731979580396018097327024410487931128438537886000452631287016751124228711390101167047478040610679857332327794362168562860906250,150082577245398986997386955406208549583617098413689999803989093620068694731556760943438226819152707816373411790228084539884555966570047739954843750,9478416074847228983567326523600711640395263980800617353373403124943910814650151336805928511216069597618546916295577344418056514370327243992187500,-2832759181805901257716998691973313965024311328256094744796231028303704576348340876713001859274845757651709875069593089069335318066274908519531250,35346345945485545457156923237922138153242875299123516496268178121535113625466765203987722723586675876415147140932547672394730165091581468750000,30512352053811752898753730179831855991329204908886721067352177305795913309283148130799281248503231552966598937066996372942190062279414375000000,-1934972158999781886220550777985096888743287272915025581891120683437061383479591118011674417043648650549335329810436428099205284768326953125000,-166634515766310744449643892449985066146184442937428119550619661291495697890082866102043730902662712155044626127728413950009540085494140625000,22208336811588727176621621835324612404990243634115854029458140135717280047939810729703373449165444703001748194464009849280885633476562500000,18207881039923431228540460810861138453427508199011189224968633463851055456111429838478034177176500307295578639851685776220197656250000000,-105872447660935875430796214201650772431117040383005229928968997369123797918187075757764992649978518167489597338687133372694484375000000000,2751161570852547725097167670344575180624155940815179915693206574712969522698296918076607811731745737428543930820266302340551757812500000,195530965059229739755195997616693266125903852509459485455839981403988834195599146829170822753032244848585757488393715070019531250000000,19738899324881833823415163586679434082706359485169288801612685644928361059607892903547149042257746435268176710705695362792968750000000,-4280962977941745136708368091570006297502153775024653970528395721665568761012320210401399279986187331886777433691133195800781250000000,150318132257714568455555885880119102602819009129673939225438572659292041055327871122072280545686237417104475018434069824218750000000,15045420684262209923097400074383222106079907870276348000976065580582091140514242888020263555113356696392372746591796875000000000000,-1929738831282456334746963681883109093448705175075391695047215914670284211095417607060703195785694534075772887187500000000000000000,101884300501004346944920363090853655890427759912801826271586022251657574379682278809355376805155444383348440429687500000000000000,-3041049894793148676066363064378548065207717805806932879398239032657375404070234419225816075103276823121946289062500000000000000,50630279677890005689282805384889521264777021243435874328725854546473089735843844158401855070854529139921875000000000000000000,-370074129435728280151478134904668928254487125206736950477996413855670730292395076266714275199815091406250000000000000000000]
private def coeff16 : List ℤ := unshift 15 [] [-1187748186191952984490006120375632227543419786111106352212541899089563598969187365555077045571853026586030013752533037547330894478458783671674270973744917379330542141440000000,9679962992352246820758986853767371093049443768597131152845892869625472011242131007620264652573547694170134253161100008013773567882331448918861735279967885677996753813504000000,55521825862315334064171769472254022782735169641435352202273202029514536583113296597143931047813858747553168258825754580712634398731549668837123785326837869278419823571763200000,103334039160711968339432169165231732198369950538861310816546008799668084905867082797635807273671659715601647074453794513994832051063116406308068592197179936836000965617254400000,-654053775341431026797881199582562427071656637046677914295532361118667071263248028805146067428752252268943735064931440568649587661092165967500414275226872492517372151868686336000,-3101611199416405168672910490424000717624084840844964712894746062207410257823874054634128635933377084885692372784347118154616396040485459529424278376533686120043446152767681331200,486201983040274746694904159883887709803484238040775843378152033206580239338826671388073639110657713543952519270117233213767190950325002236409117784555953147199028443870721474560,20660999994287868797148041360315188832641683966742748937100132790976493387420776879549598979514600200267699887837164845300347956514632406153977155597844060958289228716376126914560,18910030645720191713711139990807788185412582135025431041689841867197032937903386596170247828477957706994640273692025399631128096892569347180024400508966177206444396054644428636160,-61041706095318418789916904955346374024455265961025625208108768444299663666370494885031004657629300595636263495197803140936306245672653278892377683114918276306782553886037198766080,-100373595568202431147843564197981151676981653569793840789165973586400112317577859710460094547965021056390517719950153029815076098609870493075182084642888266070740287451194881736704,84255023583607472756013893053362302849145654273968758387217540261282693809270059660078100272847669166915446278618450839925048430250458642098324869958419325915788418563170627485696,246871808977225992845605558305723240415739808568078416456838941688166097231960214727715570398183863227479865101014572257634981313718880627858329391477561530764638254525441875378176,-25184484926219141957478288682142662214801435720746649114492710935996328587349511940770860259924736671494010628972586435414210062783383551302465342546257328865421027343750609764352,-373967109670771690322127455964819976210922346925355359667401102971869785998677251088924815072783954419029038637668081598849721809307812393748960710082509868425871715843858476564480,-109604724139681969066386206033286159829072790353750478178992581006951297670971512740175779872468313342593976718911655437229645807052319121731071123745276063242023255705158972080128,392944409743921210345088551252156063293252353592017757674438701117072281055679162663398179963386182870754113319619575254370210267166519190012481959741090451181389757531182478655488,232074896347149931413153918753681888225247446873782590378803881483536699103120657949118204257791702585338698419199209313264988872338337673236198653211540838551499031130127944646656,-308789703762699700698438590525494790151829628659699897307509453996179850789611293093845563108219684622528631654609448732787618496012747637456594995208515113803472424444127759826944,-268000152537222809426703025321810749021310369179574792813854997738062145117728498085360127297921158038329255898731526262399128472878592969541228998011670224058658803775213597097984,203604442679269935164688989508308503879333637746384122826471522924477453051088421487250660510869219016069430721010550553943472538759629737435959837148361506654276058063337780412416,232276261642118655630563107057021725237063299912129925700969124948323651381710646999443730087571310447356472802462661444759602286506481127899458670507114322549793895294589829382144,-131684113141684316528222410857166543778005838991896181751283162428657846222990321760879254310561459680054134336500073676934381592885053208471780151803884751359880195148766671011840,-182851770021723248322396914359472480101806744365802173019157269532838408682522719696395399384142582342070583740981442141986517506217076168671132996074082405961585276321459495960576,80370203088382256281491633221491314328525475996089832479051236902376722019473430043863593921920452774533286166324403334028498651233239047783166772308706070734207945546904196251648,138465505240890860010461749845485905204461526246668692771895303255291085572371086312762904589250966865238175039356173739234900316369054245254929486363398481520007460094167179329536,-34539829838302160042804556400014833428326607333576900137021976272799572121750685227155253916410561021089906896091541380949342506614286894763986779398768686901363135846212038688768,-91855214159962857560551478230426070233646309516011367874314771296421102178754531587762994775020854088579215571206218655449650245743990614829129352857502490820229187587422004793344,3623141171009398928911496021600946431487437787291468177183879790881261612541213024696737021108295546438019876088843342266181690286381294642795809507648775942490653944286535849984,48612517436697091342529039699327873178442571044695955223464655129374394990941682747315538773025649855588819181472695677290464319200947539610705876411610255743557909358143490519040,7088356969661695784672817323986295093156090931699789251026733340890444726596170589226692748669503573730190783795471418111504935447066135927081590244128816225615337670230270856192,-19765574448207939428270798945932807390031625800362893004452302863726382639825608828163630849294857080462956256884221161450355739288290570004975020169735686193301225764249204045056,-6139606907138063893931058931377195438110720265690447176020403880403240865459347926750005915470783461667673476625599107604927763085723299976680817507063435274461039708624958259072,6118374412092793210844146450406640628021450276585484556459975881437153770471680745498094316522112050087618143985802542139711592956301720610468493898083117526669750822694483804352,2938642517617186413410191664206548558170123012878091193747926327919030456996370696374844993446612292266678302360991085041958346196195038308232826336917318117739292284861768974816,-1431277979276466821504755807861340726940545911200091502124665071910617208341591617257072609220645206008955286623864284336048334460799957630053484924114030334499546524453612086832,-999400004758077744706139918606688487088560568602712001851392864933188663221251821277792812425266918263346796216337710545240842230511458380622125887583598051323287294844444507848,245515874225237103487444506978949908467872099103445949010796345773005872948791529912520262813982851925190443970153250238117287073224949445186664015137818620342529933526427998784,262457699895910287607238957959639250562663623135099890739983073019841668057652544972230572193404936883858644103939891541132173336587300583352506848955921021775801944872697415696,-27195297499425082360872806564939123216422153457328988183844624559179718418920954676289515239879350315732349233781221521259693017288835204453073618878966673686824773278062064752,-55698318086978864900825583449674357958688928755060458807338954498996332351648294175885485857861125975622047416173677828499944415621322394204599791263778597409707843878233626938,457525627204897364056666742630074456375776764516325081558995235244611134333256654638493790353115721247369089772894956186768603656582415332514449660575320536954154654606275934,9852301809607659401370804063981857189207340172595967274179673086848328275048532274245264713690997197043338081300488055911252263953068849833849647581705932446879698975898098882,620018556831343523774527728408229294810906200706134501950161605645936080173170889601747707657413710654425513883638001980889060101596964914811741875884441833446370772378721339,-1484882214882159478562198401765578358107499017262271707790729309247475018808345142468317922287935245053271354175552307031040542734799961746475475622871031258801079026871806534,-180573922454972503556850161293522607228198278646010233331977265856530569741129562774683526910288826364128792554948932116123289363414581367132932065787099513641979503862027640,193261519300878075030402511446345464297980436164271942618642377621625547246490654590998977615366755780936138990633307567520093304287616940991106685124238621140122319297833468,33850211069681204958499816360916140130201585860267311513727914946387133561913834977884777156811954196441479861708178628649809970147263220726820095883854679200330183047181649,-21825347828953666293762482111405266784307103093432145800408574894022832563675963795737084139153695267671966797087769301522321905994776073653497137907777273340471933049471504,-4990426888004423349708791625494907035917223776406530997290140703275800471144427001232612010477481824034383742919566827397274792683185302520115224850010356400893465882516544,2133608319561828852327451873460538324569544496245745845611967661708696739499460378666128927438182833200206026141518080416692973799056279025384536519489836229118975993215526,609524107044935626815775893838714258696822321128376842701660171378443239658922405967087101937937435497924029448554916617175191283931490416379974352759295712822776974730027,-179562461909194610021268252491517121244335555503841921039307729475794906197555806751670409007567754914901559949622608193276832663368573645241122825126463011699397600586454,-62443879443150899329235757508959010100621873506881170687851711684688670521799154621006646779082389857259984809746659143391742265880574099536746118068697188839278649369956,12976539198287414458285953395776470715613140139722808352655806905448250351967080928737329975376993208183460823346552426553855898107367645934467960596826424161066286311056,5334443547908328595410181242818478805448757363004378430746275308611968299491107711887271788834333494941131503407209160571588779172717654451201587540740508172383894447087,-812416590682736061312495185328096740231574317362901273720250981134987435804958831666463638969203876563673358795008268113875058160858631611352295525629027077703865818230,-371351537822845162150276083582025642307514825580333974031605218230233926713756637691001112300382898598025836592579946773972646116902612941053022431725037373574281374874,45312200315694516138172925058190358525424484728008159259653339797498803796204387524100072918673680679674383652726752493392694880864975740102639272353093516697182542360,19820434729561718846188524647871717354717950939002710401833069140944182584714065289282791786119654291628103643345011924213205140335412489100023418922641243238560428528,-2326645746301139367714144022364393053844996410911743063574817809246435348471580290033107786882905740631944393383388070258808900772675546169805008649678632289006482148,-649878400950435157721112970819976496784961417460712714283638638701483753807857511684645740911753051835493383465820039889186716746200581523541602655473675170784137452,105125803055014962372646340261801399709155567363939682300357893426214266851439990670708484909493813402460430962275537019084736212878399655652090491013777156465376600,-8385019739279592684162430395373756033359981179087445143516082154231993376971204978863395649582799385452506901933166382737618467096175407655554303216528063592712486,-2747127651952819084266803821752523015999021485502942904960166847601178338584626133360401378069196223898621764260873450865278013875900398080051528714321699172121824,3145881572543602704363722047094460271382777502689532836341556403823949138401650398696122270387491670870080899113657812964271137548159686744105942857682524277177200,-172948943170253197111959015732505297565631952975297336500782389737083479451806775107200450879004365868957614570690589104376789794460848247258043727825362020109828,-269402578133315113446070779494892720380423299256615972421701826569502105096497542734004585474176575916930670474325017575791062422236104353458400518623946128811178,33744149302179845463397225090422202312664234533654935768179229616586231376160522281185726344250440724069566201991565154371225867862028981453014399131544546233180,14849451812936632336100996190516456690473657314092569403061133405870394437580470225687345068322518040980290602751524259575424556460615015758720500488671208394360,-3000602269176771209636298981663425581958325745305735075223734053611426169462855559877217955083959895431409003832240987086529273843722975770382519580596349046752,-555851433772009334623476019290918955578873984261310120909998851280023548287707744437071682472938374476457839419742056823886787417249086802879123662112880019090,183915791804926397729492235450943812489231917656777447760389002007706203199926442929588526970264926194517356711809922396697623770569505859894601403239121014730,11243941743647457019939416080308172440805895211835987274973866419777782098806989868792563274634521067129941633706362552150275215459877846780710161610524472042,-8256332527671494100381810241996889480731419488577059989361113171314847798461267806165414602347832018519596367646593827195390027727253607985457445888366314430,150870507749709225135837908903549751431588438105155312722430246329115653275386355159790197426341127593656688215991301724388805507307939529552828451481728715,266054569559686337069663650630188282165421117376688669015678855249707537314786610038282131005640766613093556754009280941877681196944243257221856675578527970,-21904855122562905215088436597529839959263983608061489898005034731841351172026406853146291035845952609239838690280924114895677864726111421615515883747138800,-5413347042338445608695154740784041858615277766281106783614804248300664032897407508414680035017904583990015597627706581643178408847525136528334436507042660,851802261263997423029901768890950945568232443825252542703935079563391180322745601654720936653404679194679617949944791982287553510002896102629552739334325,24680417795334460218584826593025037313051266100589449419765664539049740439409847686242048275622162451009205675652196307335598375884244258245484953586800,-14369741883008847531224621235035047166687201892094930849084192511659428817850519206741471067580540658880662580138323410322937604191158352341275083624400,2529346271128839193678393721890187922949093895288657562382328116808234216070329054950224217801583979207649097606885433612099468404026790925796988730750,-208617478233493327665581542499371118645138006681051961424928104143015440967800074195219323293821468407492071132816762235332271612951017077000355078625,-90023566804740937971305382503177314951592045252109676067977585663382847100919732411978250488475684476451409023401006984028490046478146446082608698750,20577393987601242423265371822822198333913094342973220522569456924217239365059717063958733185069732250675223212401966467003160363880306481877810107500,1144766267134414497253256891605543141276982355878428337056226638294781667611939747952776454362284824187658258999421977194367267751496623077114700000,-656548733594943826393235117163837799302547734129481451070258799787174749260226768539602542062945269220988044875560906124921064366452544865253428125,14961754600599156808699286047257170834052832525417144843838656756191533145223539153081883212964225277443924034765437234063595956944905542799343750,12576055340085286071302421584642180362310554692475755308674735583767739413914982670270293561101283943981614581121709573990727709097501114392031250,-954365557238724244567484792917265177708187349319946895275301049666633576681373461820145732557214378332879592588261869571909643173870595085937500,-148006010692109204816012915337212278297649814574044006856652790983171949891824827873810980827493647494339693602355273063949053341456349652343750,20580265159405579265443529328119796386410763051536822839168218765751275826512732443686715757085210213894003096746606893038589142125280953125000,792988687058958336721725170458197333331976165561635637297729518771013686631491667378979960380934101579879782590496690036742474605387382812500,-253903982443424043897747769559876245235835237467736495047920550766187863240103199321789319552616704910689965676034878236979979969647656250000,4443861750548113087567501236750928649469367100027089891273539606169632506277120152569752112519552442597266300071617648949903309175781250000,1716012146282782120211925595877923737949856049266044284903885096646362343999518482682651304601374083157568547983897634615100661835937500000,-95064192748354670243010895535150192129565427512501921479685508882254995719827938091460255937106204755473950660717899191537563867187500000,-4118271329764588505318899853490040882673103468264477447042127613441959783042731852472698031469545042472535874463445910331970703125000000,231010697443264135853585668960021138269654868457620932008094063332161416060754687825411198762347242923462149658209072289233398437500000,18965410805022409336822326629944963850424213276221147301761893749988454417864183985066670983788053337608815494101236457324218750000000,2513570881045894947149293754293242435202814618760870116200612800928765665778738424963512705080055718523845159896990373291015625000000,-637183795194529146495790255211848824129812629987972807859218124119068132297749501185246330683185052501901570216425922851562500000000,30344137435094618604223937171323940759043756955101324674325427324394740873337808425470005749536108664084622788141674804687500000000,1910108547341294187636901540951953159914784831413019348121204540790556895527340253323595802285970305851455057675781250000000000000,-317448172255031567565144893988118445730478322806655925450992851772278430012729938670442249701809577340276310371093750000000000000,18630618108679740897550438412207238958433148076932499523182649314449036348088356685662301498862813998381341796875000000000000000,-599806216363039238699708699511557614827292992564967111684120459866021597840984826846526093564560393894025390625000000000000000,10611740542094674968296562805798619794741531829331075127120270761186907427256511742832283363107634279218750000000000000000000,-81614730514688996558891241908528676070124808757300895693464744951058768436968849940923776765997826562500000000000000000000]
private def coeff17 : List ℤ := unshift 15 [] [202940322331137123825418621523339182910595634009591785943036427438236879520754154792447390438717335736628142311885335023972599101989215284810092705730112885869542113280000000,-2521766538832804406907397242260921383498998418878256138549446761852655641999851385804096605066966096331879885391364910008107615278182421722049243646586398533109153792000000000,-29059243633117283044640620881989109364762537783319768258813574503179516877563084548718922357023652686669575592366719527109642275701554535906946210742383263206878865889689600000,-41683698628227972540145371145406417674163485751269329380070868130854174139937516165388390973271353080787461276002791124805816467482820741398298542235756724356453924517969920000,217788249962154799882982175971377044542939541895421205007255171515878974224619917753971844350577074787493135177452081761629483061649499681181121924928751388901533731398877184000,743301106074487774798990521852917624542009979908144213424108254216575148800365725379549721086473741889084741171819625646521754579451183935262484926518677766278397424062955520000,101834944768674085882710642254812820003833255116628084570646208940542327526095669118684111546068350774031336629443677872480533776425892279331701237554472285548482462157541212160,-3621000667429149603396722728864820489229971765433683945139016386657132458592637231185775001148356314009274342377778093281037949118084021325529109581693349696455438343891750748160,-6185045189350783180204572047783040107489977523480741876619195742737146847695517447676019611724552830154775597203853815484884144341648195832572426343330020288221642882226763857920,6158546655933943419243159504157837660032500726334046476123160777060244365479500988134744496249383858435982827740689178130137331038977086280601424265414615207873112318282221748224,28472498432796758057673835334107147997489705461794001705757541943125594146455011900113470361242704267008382941306537561909649697428516995737127184927084218254004040175027545440256,9736696040571652675566566551535389838784225739492091063297333735614797906488823163573359867313369944551504675148864601920203496164389674896712689303231548788450682295518595383296,-60098877523952824480544433235842548665419366736261601895277946434527485541610050828742930290023037285416833187988926780499885928363983004864042696832765229090521548882585904480256,-58585178327523141683421627221753903505384825534087947927103048092378218273337344945323560251246209303058648702609716375573478980616860432309126880371296053274182026855796501905408,69466698929167234544333584819498690036044482423685595608971381417736670221271281548607613171171135434448411809053658408074146502834587877871565262467069319265987672140478947524608,114737469007055993172217207885689741108550254151706007114844183358138624935146675554843277636339478240395040729958450687177896761996608850256710362946567584269284234125825387003904,-45090771817477974018713882457864911614610694045966532810186662630553282029163790038825313167380523365992082249225822193950288867290948029954496669740876127490257821666470254346240,-138287194646622563204692963856021143160211679316547058111331911261898538460293065145697749097108108618599522575092105270403488020960228301778845204031137594754221523445022413815808,12438510626320683954323192898956620309358537650161347998293010830035387740180699492840468015826537836794365521495900365817334013224058859647657831516699753528614845789597197139968,124903316081395107878044942958083867553414751128084242562667855292241024060932281029610824375025416818798357143514034480482394967163391262207501008911339643225592023895758824538112,7749174567264804662019441851719304400360346482050274802627758526127011356334384799921744638083031449364916886403845391341468463394452990967170553338706842730476821270721550352384,-94797256560876701629418199457253446347557202796365290987059396573470383784894801250697234514223320579060079668569667943125123798562835874640589269357966918271247603220411206074368,-16587418693154603933411080797636876756696909033893495069132396544760426569314600466680220758807814454741658186202636643186406104103896909563743741866788124851138339793457996365824,62172810122767125732930822922700277758740093054138055880708797417602736948956961839130414591092627130428570203766357177823509506887083106499310222280057943566101145312016847601664,18676962028411028580100525972846338511418301107938981163486084613657056171844018790385356773274903117360406177856985385493513468740650832879104306989248890505797907391548668510208,-33738697631252876169941733716640552695171570864964874438616733872487414766756554078972025942252533955991715373456463058999603011208797269944304607347320076175646710866056505065472,-15326853643353765808458725341259019827420869341713911087144540897085539783225050975918890729176433466401289179368639801771420477033885118604449176784539157263334482234612695236608,14225152546989766777288308791624415859959353837955215762722421447556548838765190030684071116760406500608168447398943274735000228368724731198294639599520440179973333575254620602368,9345903177007532852893764048410334606929513073422713272454904783115531301070023780969139277271788064525447284132319408596431244388478247263530227050384862914817069063806484135936,-4332850796242418180971230916404038328099402928487568097764259077151514940954176141216974467267778018374729614413458235493110352761871239359935771460507591057172597453495616282624,-4290853304155181899029684981858564592136549592675280843114790427851321681205921868599337712380105930979363460234560762040404794918504473799057806362868222129336832045036958023680,801419887594752869172180688981681248779728579388262059694720160912463425931132016064099565182125223142148813853335189028438504427056718357615607488855951954943473511646079610880,1507919030930555411739027031739466141030706527216735154823532569768154989492391863737190881266322856207004912944351689116442376036334493265902224763330608849433229479167267535872,960708255725290477870512006265716463631074934829897879943893291409177917629054656918930580064333669891041618883084053217202821390887717498030404052534480425261142889437149440,-411052918023037846387059030889237360220944968276181107876328594085508428190894257751243719153449326633826985520090257868683629955135357464027364888351394346320192270061018294656,-60627932288196298367317700303274726998180751786411228002874544616598986230549237530288767748307806615457014189452388372699285912373340642819286575161165881889622756785722447552,87476448477008024037168864945877812611239709332965400301710422021035619194162292439323467558726487955663213104383511311206331694761135720911673912512188110413321774216784183712,24975502422740229421989001653341129428347837764355581393965687202538303738525240515311997979008990655421876363148723916506791125318455648015859153319895284150138331635654083888,-14456032041983644894131062273599644796366805914270535328434316784008061047254113856730197584638816530809489807904642860972258576188761590789888727333493879795189030034669777896,-6495618864745811213966624965615222330501446883343668798625173782063540778809116879861492357991363399290731776417755390634268326117722363875039064338852098122607682678443953008,1794918036189733911986608951454203979064431588373824090322944492419390650843431101749893696001891326393851267006520114436451551568297684968573336515864240585298109332966441816,1280162333822790425576525465178460930471643102466018494798248668517660583637048298387727818601095317522655428827717960839262056363509228555486881144534277998074602131265087192,-145830956436831519971124803170007364731194225400131843393500129976460363020661050543578323905679865185820526780944728763661974013703411341464302034713948239560692155544335378,-204624132640880922900964704616139777666909835990864775371398804923273778803506064458374678597641696360576974031435974420661552372804130641279311393712585676954434202008812274,1090607589200957615686629235657036869306576066414365204942096471234752740770938221855114038263363750752411543446019754035140243517156478784288780340306825751956000812434736,27549228391787328587701082380830698051849126373846254201341776636614949909716440527296745647619792111811961582070089853441571632282657830638201118994569429406426777278099129,2188968998502340511557454444076707796909402599570624094307892847403096285395745611291806235954002497006512620405014249250857844100686247111348142983895429172610617379293796,-3195443249497427385364808723042965137961183322072099222156324425027082402747293733969820170014297368725617046553652928155173404239847794044315340178810499926243954442008891,-491522000065151974512637120447861642116644472916349093913612620707464076465040032135788508082481007410764831945874878145411359192750052163604580796829565476029941076881234,322737817525608989204918475822406134115034455245013935933342377508293337833577030827614861009165734651281299160304858137883448233868350874235801371002530481985219701694732,72292370339842774833647188058712813477068384399829693143512111637275783823257835510095522386509878001599743699426385956049355836791280941480961506886520461981673256786822,-28449921304311626893330386535004191123766197083088392760105122538721567494683165759176257227079310734636723991899904426480426525898167674158458974416425613787211121901698,-8297795681989757332975642955379711242971617936843140749067020209139031354875931150027204338152487353047310945528729230302776577855046939818672590561988915998455533236996,2192313250927245096949094237459052905793623655525563052925278000402459475823052786671602956151757870425328531345303969777391891360522921645438618690780644784807279722925,773723099341077916647520772751420659398237147791850469732976372640253839189847162504380539206108379304156913574007937739416261135570926807538828105112435057722327066520,-149411009759611897592054642420398454133081902341748084150839966864739814871361813820602541565900024941207373906912889037876516985959269827593098502473054631734134396251,-58758299221919730380975433824118158313248902186208743937396737601320739964499352461322829085508533276596743702075433149026131779706619316169513767273601872700443704554,9294126741617765730951672475177525554757982420066319601102505141462762899079884523803621562781151178679911807147641063232879700009891826068259564932448664630603852234,3551499100346522895993037977179149088889814214194045392831346524381325715366047274533206662882076800762618823101055339183794640653632659953307040171781478940422442740,-552042693863390627527423426504316090370346915344536404965357688608863864150939389335278007894738387893893178752061977544672146597278202454896936797031371013739672118,-158291547572672886922903975199501158590377971322264329831822723802030544501760174542519060322534360648608123678989372583060711742636623970590465215632141013307231472,31893655331827195057857697092320931547635602283943228698471251117949583448801058387373632846501421878451576109935325419139710520480767818635756894752381795958225090,3649987354052586090393017533951629985146854565975385246440524930908415703672325663465196306697284733427790238451548531236016513243786043071950448410864765684277104,-1698996557401524411535669332648805707830820795211845010461315809013590261476630426698392134445375486184155465634584151626654850212480926995084234312970871021613214,155223883786006352833544609759661747219506128044770164513415038027173784911283995666469165473276825000306126105658365697483726630713548942889563327988341249786364,72725517563374580236996096154995424512173939430952674516962651865917727604995613366042277557722337173474823628718319948698874842532683544123977728990192761942272,-24877419779986135268141132999804976938231234063962549821570449571839296431505588576008864694706161201332675671247995772989326432626869892391326714673698560402436,-1695310621624647651815136701227659670699183631224025053438645108812998874930941022473888665398433302901841396386391178564208129731429572009091751560809641099436,1759513286724409867948329715091119899969384000667207994465029703927370470027773747326505312865690350345527327416991098913035004306136287486797843269791912201096,-61721910118993692756302150725304894713015059871082247724605886337322916928785932877673997500696130901320530897630323867252059424714459903846201516090488519678,-86935323636980833265793108834674000336259017027820534086080825550002767689753005200234841169513035130389922158370548060170120969634110207193522466227463449416,9844478221901385768927730988459785723264422035310793734572295287519670636012067850918829497064603540078416610455207799834128006458704463932094995027250418178,3154785609953505049685736338928050286961995674954744439050558458672686728832042469537813454737014355390037352579914969389912632347411155665950132206498798068,-641805387098225485210958048873207225723760140019059996377559665682777448686882827081086554378712746169267982439581139337925987524128634268398669564954442428,-77808539198456715092790476333641154630315230780147035521517107984904299623936531504074382330922040300701280632365485985992899893267869502008411783083623770,27949257854939744988552660860009540434227695318510321732130720259981457276656985157307267838598213475657288418458390227797028882770270083015315160547227850,767242708815577374546213417953378681504390289040531139600997207173728081326928834900277344887755788553784652228247510666601757329867075753927583756356480,-848729820704550220472099474742869077252897875722464089852899114029776132835033527834605836744913516102710501429426372491635869625064323160385912415232315,32685556553074001658783856682162776519239999550721111205609510028857636308010647949580641134882035848713986572868318383214963574101320737628886144277940,15790510212941035350317610629164544072849186121627137742598564484399077069580210677919551653833545260545306308729234601990553597803130726214875106116225,-1838912554708353350511127132510029335853134509355286705895668174379425860184201038965227495009342066899688391331590708435229319339371350436182797938250,-20124585901427740437354739405667643873077540397795692308410896478559619649417670847702432949971690583258665968064662201111152883072908924789185283900,40117124693099854149439838311561832416519876990983736299296841235563015824509794446292376843377248099732176236796354326940000157042014169079318282750,-10149884043937135525919395577084432941129092183237322927931886962110167551156124119338965259691354646207205942552233406492115811207914095630978409250,15579967692184625585603469270109002626960299074343750932267748776330154237460713213845250226314797291698442966739851522279596452786122327935677500,392014865844860217047525489341873893976902320253734893921661514418336993775241778697795975924233198484087985805239841221292738684013659250928710625,-31326072646235618140408321852625556561993021991785249551529688057056702057082728154550527811894838574090210331382077938547113185209725155998925000,-8502836277790079392375270961583885807562187263550988643819123610214271497095447267519355127104508899711612996451058940340102744597524952029084375,1175211317811544667510828444195716973626405924593395582627993746151075562287580874989481043790214186919321658055544176978097314066424525753718750,112310296095911944868087881142178525943843648074216882455132222200741918179040660852423464280775327146554755321251722306169574708513695538906250,-25692512984769353636823827383761004881275202848548943029347810339061328113421638320923048058324814900610261248646163667914007120274068828125000,-612514450564417839782893436818392251266075929028684886807497249330487043375945842447732404178242544165452128370423983804729113923780394531250,374671500310485597829641637652454660275744084267940046879704250722793404450141714037938202152803689700382667292007158873741629755197437500000,-8075217925003445471687446753387633492399330344333576218805447663716894375861110781043890990063758980816566738532090159564262082936250000000,-3562441091774796761991513496519496783847055972710457402023938473100108938531764362981959733400246606325359423083185045272814346309765625000,209720926329098035316357882176845425156607514888675226533470415612571091477958808363335677465565856814504377063715770244415509498046875000,18767937467764532716206488363350560233850732273538814867821033629189387099993897619289430324970775019992986285746260257611536835937500000,-1847495173328396885562074152990035171120811555538674281362355653578580294623873133067684962545857222580447988771733939958484765625000000,-35961826250714187002114045178680763769328561636770806952212223728808934488245326865195585128461496813147234265754125763025390625000000,4317651256163704428441455549724366034196674040806920487985565715913477548256731055555195531052855538621282769816428393872070312500000,466585979026213643861612771732483959936320579426382182292244379834676961907947080853878220386586161201517289755858414355468750000000,2107539215265343213362978962018780249531628585777675344534053638732848844981481241628752083127737067954662358911448730468750000000,-8753840040032323807693718601661518684048925494840701102537330887578577485284532970797116645890544190464196476459846191406250000000,639237841891070514346134286443021309297104321930892454619642748315825106963478476369584810609275836374952570579724121093750000000,11244288715016842703522729012924532233785197683502603567374442993304801957840966934774698750693108658309711279296875000000000000,-4160033387792480966165847454554526820379885529733197783885130445666957451770063832900423988595988293673984687500000000000000000,278230350558983007009733446616157420341040047886072287802939523102371235318545087673619317544863433554647460937500000000000000,-9572636631453850572023012740101691097621204444916614548844595676383808345882812124120385055131701343200195312500000000000000,176984501313591143766537225927674298498596895697601487483265756810184578960288209207012000252523104609375000000000000000000,-1406716024905150999161827311816193851846735795769010840628897074850760691577947984903625611709682031250000000000000000000]
private def coeff18 : List ℤ := unshift 15 [18,18] [1674209752709531213236686190276227854128595805687884557145430447481422333680604188947150032600108088868636025252626438905096081059906216757447062581391856156048097280000000,-19196891267889425982009905390341938901689440629348585323580816589674763049770308831053325193685748862034668164267912128630455451199592232762194450251409896083598344192000000,-144757375475206239432722754152658700044799314690558876954646271337383219664397344458573742989032435650176847919081171138709190598855228211751042306132897128450735525068800000,-64628863688657309917345382894253346978394010705160424450829087825081886329125854940235719180241039518751314833160316451027588926470437779410542163424948258399346690621440000,1602166651202753502523485197016589438058173924152749583111667956164094650487450687539167407395474246592786440735635597744639040940784828721661766218190966912858398954356736000,3484909411022548952690767622389954775328785321424420949886373379333587420267904844980415597664023467422611440183822368256439650867808421909568963577898820108053173361023385600,-4956191620477660677803793317632213987917392800423949788064656289207231937304993557519387315303683152780980562304682189693064547979099304772350278758348158703016779495044546560,-25075232651563709873310641774046066497870634327951830627726603398176153524078999035869711293052304097785978642971447903062054200560932798647348919643215371449809063146244014080,-6698528724370530378516408640590448350414219898960387629190758090591827784373378048196839341405106314548004970736933707667280559254828095784215505645110071438311047651477422080,85328215783792971397603039313509135536597294612928329529807251576477280204612105234408776516132446303886833851157716427471848428697314629423024409800499538804544906187446943744,90684798167401247053905816020106271616101545814345299320188753811254908797089587652024894825442240736013159698249299892007545402600923598113775978419091746013478676988382150656,-151708730360806740467592006463561086663121596990727789397486639219371429142689946672720846246494456512279280759260389947156074055380875899316905738613220380941586256107516461056,-278010499559559375756949758243094614260582367042270005215555130505264657216654241090313088448087481164258281440914266935855532578139016204697474012147944602739303804143893741568,140802873999878869090744823400815396083334298420397951047139516321694631742909421954387222217070626404055901132626058854787106212764522119219476228094607223509824805780741685248,480304649055361457396481574336602574009330510791344375382733883241334031886726711742983082747762258569059934120921658508683569705172111658733262412512891672368535825860846944256,-43625662802198343946249425485755106628876922368223084138715140701184017197690445027261443913021743661860917217952904341571595747299684733629556249097997731282619892474742571008,-573227238380905099912089952975962023224340023655298376809843272624060232326125328143250276402066324034802214761537357257907904114976858726300681378719298111953410765678675230720,-53679628984151802899138214407207329881909035322243852050528714219872966458794331968061074533323139455290488937738456090692608207180844559202447655961763280277075724195367747584,532705670239409776893455147046618139760855923154823383671157241181284148631355714274892179720036425604789795753228486138789185164121487660955606875301578316449012142242309079040,93513418604673360305185003591296104135301325175748956062287566341421385849808357311172946111992861951299971527775029201637380326806980221045451114416121167167195563032387256320,-414836893838945925157316802724860317847964237979000365666652464866895199156478288278564699842663308426624252444411999781433611332205893891385096878256539198298494176388722982912,-89234285958047499946456887888262832579787744719376365876851417846225617836296349976289194494634751027965251798438577393811130007331112533449052244982104429145983153691574665216,277272032369916676936694289901247980381392941133335426829937617301818452841387832545878332219247720209425996000487795135469668055538858416505278656617601464705596322550975561728,69337180609561556298203609575842441726648020260603311021411954684271959706613503798317723397430499102592616264894747026383358829251094811209057620453192608416555964533898215424,-157006088648831258817358936160878607396956231396787743787535563715641102847970941680481760990371852264549231696441469397654242864632627836913906901912873926208088627256219009024,-46579841342783894148661937069450694578585696746540852702732563772894648169537443970898585134130849470893484841639331134909971982360468835119286052397977070612446624150394961920,73577768511878757867610716485557510763946564665973129702980542606892140388250798978174695874084529801872235100539852531706461700987510036760718927061047252629416246887175356416,26255816406471363344711275977888582140452393203582414574300400089454844441312380833975973653672170983451159863340896237706000610902556316202233417555810459773736135447937073152,-28023143938277812854394497791437965856192527513564146949317255427523937588646558575403761370591922419215405507551845841688484597109451176877698768109180884046246327375210962944,-12048983629952302273046920097973219526428386806319479247307283109945744144099598858466063879554981002778585597634292891310729585257788663833761481538242960033305732051618918400,8572285697730396272119685185474574872578859510255061144962002431981140563163589405865923777430543446906065405447454391581122747454050227373116445273866296400053388741553926144,4453581614181881069173554133443809861191468677511358534173070742611876529107528767524293038121756684267289707644049197865459137962882520784092648500309266360001814363622353920,-2084502479803260909980462878551272690610373539923260876097039121179552774514400021607545896544927287297923447577967713962238880795636774824402572020512841906527784569351123456,-1328349816274687451008980008226806050719826561606277066805690215650921287866286304695926203187437536921054139651845663326788333087682432165300775048138559153222880951293585920,396408761559609131713143674787673792290675440353407619565564996571778806445466688438370917428076240000046260522130740700858185227452379771507311636646694348661815105566824320,322184701798667545593773472585299769358338295926497256052112224380239148386520379595545008102898433309521829805149808775426367653666867775600000761394115882801990864840658176,-56679998610199101337347667106245919535170324704307028247941639340627810359356105655701014215628558012595236486469043585970294473058459244997189109892526531824344814831956800,-64225143091031622609060597488744874435906647808391032289555012213966638481314811214094768346025509928036242587564865309009843604652452312531085644954618349038245207452473376,5322276218901333717273447804449001124689960202929597359003516244578607193256965824253916754078353196438943608695837088885892856204650469904017930452313965799125294198111464,10657872105295025030998069358402110416836027967951551301193339808269753422180544827467371873558916083884567413433251311504281688113114290290242440182567097682787364057120724,-70802387573857673003069776210954493644891169262130035865959953679739930640624037309756773716093290413097413992865083215102525521383022849075190579427758575002678109515980,-1494067578086489584214075198335123440276279225446685124604506957028096999881238129869283510741760645981503303266466209461848140899827370801535435635924541616976210872696508,-94319623780836293822279000271399238823550997318385018333392857482163710360910153608552152263206720835400928563792203584205440879119310612917212759463967387617930448138274,179700571268243185521936293095049709130249637773044614089129415645282439486634176617710733077204382889822965483834780059192251309534479393496963960797894461281607063346643,24477642056311513719510922120218774353152324153378115195642879093765066250990113065262975376565425948157299548835322890646316826027855622273261116131523765351194310137130,-18810803141630826782611292255743090446116792107352107000112754433752743692875004710780867132101080246593480058170206233223122788746266503781189507026084961835701969349916,-4176174985697437910827793380561672535283239088954803179553357870164786666042466289975141972435145503657222867149338273198514461636858722590488839213834256667815423387920,1733023454029477840845670413842287310269044962084942231187902582053085821139471839205134493468658143172856025925879067471417534131361733898695447883560022534856377770631,568596310056901238213025996139126745679161560531615296636702506083012873495240641899485875116543711489710059168975181598516033850865841425379502412840023424983721745688,-141974308797668347985325509449218803288061531123017414357926587368137368791932653863452658508446818387398990163684484446114391659277936680025948126760475475715848056950,-64728789551351720918233452202687582013302416024775416576007640026334028110957398773421814398399431264550040019583356916951753544072800361100681382945157650149445940694,10541786158457143197473039887999263471092261191021077818757447627047302499622406290868339161289071718778961872911777835900232815069783485648792539231538723825992738639,6215647203701418675627273241117364339707048322519029743446316242729973647479366747147439722700849507967300735267120194027175275107891820710597253209114492589762907390,-739213844778723275207331576495527167578715851161659504099765959165968939537727907611500413892664459052629964708643812499398675134257488256393890804121586886127739564,-500676701115425923608733504482416130340673835729945741066116626447421991018203843827544093465334529235333657658681500878232714854446661184581084729733462074406496540,51768770754591719179716745605636685513937583036882816093351317225132683846720147670193052651907333237069230844529413199610293139566696827728415221449016831645339401,33290142289968940317086093218517588138471963608812923027920351329723261542215498074151340197675353839760900453661458354931358619947663436077582452462933792493842416,-3689643464727281276474318913735708692646840422405268486514258822432106416523340287115818085635220941508413544014510178494113526460693213082544481631469943375083946,-1762675593439850669647615344193186301866901845027470029915782675412096548340061136621863574115658561184130614042847558992254748210455010456835312082314452984174128,252738444858059464775487984347975750993958656375705161450426929322733911545665831130049576846365823647062379282926365285117284535039868667679749054892379286510720,67472341821286599452196198538852673470249065631074078683594244882465003511960976087603583079744864216060712189769048691196231559179112446243749301216645707798608,-15085263801862609397539807425639528070689153338584783469904616053631182638432329975247958762279997799127298395922352982485082311780772717949496003629024468544532,-1166848684671021938181763627824727211561560145052570704144091820082281882203724020575073512396469421951472597481669754809527134200088429245828614831859266703408,701610942045846384421778009244094080131677302193930383972085997049477854610296542918468651854002053692350817302209640393009974347231914685726882896146897659222,-68119240220546871882691613167640260456199547565412885298681224726738707988237482834729038639096583806526703846946504085696706736328507685046384235699573003680,-20296115041418482331688039187867101399499622173326219536470226325220692256142682693200401947398701170143034196528049502219832727350489115094134225550403039500,7625771870172515580099822307110092530855781202310635852630830491072024799732586413194596264406011745016297813540841621007094821741248554720481195980363868900,-112041833004670511501793014071834703786037345628066360029950390891429083571651538135775977833010204647943795951149222046232613781001174097216668144318845954,-401039194273489396715655160526050668368752080563674453030204084134297899978524961802502270155502751736683043772007378432977516673860372306758412154588253588,54747062119908175506307068305384123359602166914696076554117025524551701343897226234804949456056113943165400102270215576347313179774614000536122532599247960,13126295819085112315051323985445850296575318260942317329329059804972119639818221679681605828520993692563275881204922629732485433161583241399253034508212640,-3711241845665746967530269966409497223504489681812105811166481043734590132059024585677286283754845334014248295882639827835582762631708893493638592962620074,-204252734837091276485573693309248128205896930119329727973166842695496338817237771900841395673148426297227950097917846224316899406483837806368377791257500,155851027798288403284291136766119941034837810925643452525242836606676354355689805357219452526774048213108184355138780304338446093623665408674710621374880,-4759774199464931908612457763841987164318850550631125828623446353888934476534394861623706845176833116793590733315187962468809141493355639778344226146290,-4458224259327852701320311869227148838369385256400838374847953594670439937439094852004259186494419293181950276949681098865324428852426092232629010051725,435116380258351402906439167219075451919808950297171189561345908224594309459393395779316694306758993944211995782578164772405979161462440684306930419770,78478148295050645373365743685913956594334857339990473465323176007915009890332218256572351269886171619217905086393283238314248025249764124426318929900,-15080479861635571017318267726098463800778318113062943334221888406520285155760392943981389515588920981696466677361946829568532223350151816116492768000,-226651262525899811629807067217376457128760846877026790925914680678844732518090910745824365938875690236550851993578849418057160975059924621507705325,294093560057177337733550666481875313385629738736142156213708365371694001845610632663235861668091077147859933227060384608166885249815046105416717000,-34946232544415407229360268356526263064105959224480332607819419696542299410529893520585090841729461049131947285659490096972739198350778303462422750,-1755071700839652143585837011729689424615969035291853327501501924910713514927419939480369617153518331893251457483130698589444039797994027934308750,1252989621084621341912618239225499275137065860081372931995695760829657687445901830170853217433923855181619126169189327813845189258145843300831875,-89601438284424966486333855678315792344920861622553618217297659220708524265980740702609822958923101259507238605364022840511243163900395120006250,-24310941353293800305450443263429709011774739312104032232671462134244464083917111485834734365480851453293765424120649944794039683814089848987500,3613470835429326427798395396650426364512559923150313058420529939863889872374892415069389364517840753259116094302427433345874098258435131312500,275793423601573193466899605738509141497494292948272503349207454571993364699168799931081730701475887686362408193666128635181195129607878828125,-76081228018685892423374814682330548366827820584610792961818530160128648479146796518599158890027195298939435819967275101271736979668390625000,-771264881366413663796271171134503243560110351023729191480296457744416081402232623813801298995619503067499720245558914017439826882597656250,1060354918858921447167705823709573766408691264896212143667771070013171736732444171046608185648732454601665198067000627193811692195476562500,-35049905211290025577057786883667900349321589226410564201091827465205064370648593423711831078564902576761032245238788162511666476621093750,-9499472648658099031355323279753995284603977624824698649283358292369342192265865791591951170327397157068809268406062712615449834570312500,690889139630190912502136529553304342589024119242369587911593508851205636506983114794606163178780335683897879292788857346147727539062500,41589001741791341543058885506369232823649093882674924952290842980409083673762022197685796755792894937267781237155204979643710937500000,-5324642624055446739169477037383561601225572082795398168488516110058461716887463270644029862203900037650134824177247110616406250000000,7730991842941590637216711403339839327246988928056459845644093157393275815540525434110852249253960746674723207723314590820312500000,3441951041644673000956188003741934975358185068666935501281660743823719113816420203129349928540048534427448882731038354492187500000,1220204003881922842569143085900253771895925197185718405002338606295632002596402094103320791715697668943644519695183007812500000000,83747410621875589115838803168126654806505980535037268045137197436913297332744648764534305816971412411978081978495971679687500000,-31013266750868207036776430181722109448515340956139822930238588726124325603587050962500834764745282889012901953531494140625000000,1858245621173122184717095590265495053928604575034504048676551732780953434138386466721934367887264808341759887701416015625000000,61952347212150415358898097378717443731938987536068906089155983762557747133488897006304139792227343563154887695312500000000000,-14610169776840128602526544138186596113710730102684969331133110283604552544564680557272539053984303334922373046875000000000000,923087871666062960102931999760773291107361925404026712008842879370752978360784805932843908946564376704589843750000000000000,-30927527705794417382468839630306307287113214152906756933450007077722066217532345852463367158947576858886718750000000000000,562236111592033446979766718430431350171823123391143759257921126538614307461046346050978693761224570312500000000000000000,-4413289778502707952913747716488615164693770838362362905114201253741241194931437142749427342001171875000000000000000000]
private def coeff19 : List ℤ := unshift 15 [18,18,19,19,19,19,19] [-3423407582706328590014071255572230786676595926432650494996653104466781396002872311471656218220960332296067834440498619761770500895399834841548007838639456256000000000,73453289482801089813044063732055043867834506674254209795074914307068938438387815281489164442985840345967417925113362303388775886259414178922121131838789428183040000000,960684961856874148241630904943393182222598114164877239158732510949825333070736565947783293976130585577189010774635877425966241509521335870441761292396579927359488000000,-679943454114139568313016939222882730867897924112215236003209553570087658327779333209667547442914867848772293911258489568328873446870571331106224772148212084506624000000,-7172994875714321023701866610007346260332494667291122269694626883466107011687535893742895963429225840577802388892547174827851366144621183006650987663302775103301877760000,-5387534273200312768316025067782281457782203863761238544467739431134502694854669637716770042283771325540522914879871828064104408457328223431192628863053254602981900288000,11472547638675677233816689533663144539168118523015435499958813818053635611478921654918246219959768919245419920694102701377671060147507626639453442824593790406526972723200,75813476006819958626463897675289584950287490069208264383304416570088221171203028504098161072845592731610976137221341213191247179535980329388431152931338917611925248409600,87735156316958736927198206863235005181538215460299207795474890395048551496598064084960500658390544728880722970691014291511520026504347101422284921343173195965036148817920,-373985933556952916886371523749664459454681454794236047951548550650492521288550385658859658948109805491564839275080497385435296042426959894552436305342409436778332168388608,-578588219746716083023343489121698475332212103514527242794956326993401942453445700601785745680434963536448888133122103119909463700517102750423653279687093999100939242307584,1027011211072973930040246478862695537863581488892940791650560194260899680895504110103231412939840645505048167562015958089214695280748607651756187343607353418468160404717568,1654270255207099827661438151717446347660946712399660171555813026739847184328334798896587327856780631432950507631355183023075422042054145726685988823933143186695206538838016,-1881283062955472072719078426392780771003398534166711008249654540138125218445090193908510261026340134822867185970636707782075708790006658871159804954661617930836715090477056,-2908847929710285912126748548676260372898159820922407704936567048457826156125953507837933645209128444924000699432228963258883830865234522346974185202856468599817097340518400,2597801321109177477563181915689831516231683238742080503134807727201267335404988964864541603643395861896298009987259437788399030756947097585831690998897425241401621338914816,3562965980935720126290553367107239800818786046329570436513441412830825207165701656179381357083354216613197655656649521263235261685659248631172494496149252269122152984215552,-2923416247472607876569772851440224269519767116046942031204155351591773631453624050357419033200995058158764051562669560364838126576790433232804435068515291228889752043257856,-3291621323967376450481262335816448657201740410224975887560837641378500884278566661524245683316505724784585769014347138660882441024276799563559109554081103737089397879996416,2753723651171020359173487618693552105715256329929223740484173605886737054171432160528623086457661399970063816965201649997201219481197101048245127771740882488187967584731136,2438612255924246317159635380624167529357390566717267331496082821023393890930158119571475558507161141608194854990138009631030250046607796076098244374517113138524327957168128,-2152549548022813243533254348598165224239834183692957125482914845184807676004056275531510495136061699588820530273280482645783557451053052842505277426260508734150214003818496,-1513892394113085918530698425826351764353027412758103156685375137641574057907714523270628951338104494205902805132261390992195334981200006124883620061605023297981330211749888,1375138851716134558830220446703777414155635704660892303532468545966801764368736185213357340023854087333497734855120883361595628696519360702549676415069399236487801237970944,804854888916241078646718417732635121649630260316008933590705738267350021990711738698020592061082182149132543202608486401030856660664902908174988172649598863510894508552192,-713012904240718725004458812204706088336630997213844654785479632250787828502465524073876774234342657175464509298078604110562080415550018050058073686909172059947847282669568,-367127246230101253035190831636357920733853779682758366733194489685861285665312028923674659577034295948216176149531778678435320316347704058774207098137190700657667737836544,300660188395535376254679895568377082756579141229459314270396465299603930492930517377755118696502322051187281626178468630656603387488279020473003316975114100465545893285376,142579811562504577304246808082784998692955089825264611900069857740432287751174631938268012430900861893672317237335678100954281410904638439901810766259387503198101993230592,-103838253824654410114793423044408644268515935286649877959935672058694054205332006834694405542270387526123247124387939172380965120703271816553949842168549514499382697020032,-46804473639566830404678303345317318637854845790915999849139343019766520470229416379174083532626257981299629252318249243529181730744629741036946895072201536184516696133568,29637088084556297993977001259497570873875301360792896191982522286333903416489728901872931811928554652661379618296482206155091487368541676717397727955599902433957857157408,12959017893721731423276011839203855821526160859629961937313731455055475166028003025547016401471351541904801361487637734375074628655489717042687319568416583492422775039024,-7053704757062443332290412568917109564313233280015960300774135180603642374642351489539888607436788953742881091637622549499113876310140191243503030295852422117040319895320,-3038555759830352415010667160786746833997904226994612535661557711076424285281739275061522364666396937676133066307137387723217433813526569266942442444923610894786532693696,1411357040513757860353879785347331753899518613682359993884786007999442110652507925430575196839794305726932296154600921646078229731139500167698981637042153843654734159696,609655259860662664750225456020030798854277854086376415540522378639535580683699490117453336489845041566074691456879906312665470882795169358668887336955123623524348882484,-239153134220519654900032624204492500953156408627707843529913452900403814685167386416163719631126919628860161353143163631271351822721444781471693701791915750060550299626,-106444580394920443995428095139656876252717574610860085913630085085495845948579748064393939413963348621531927232233455348024441445177595100579638630027260448701909517962,34607195622446056904454180734312896702249912716530988444177455338565033634460415723789961297706274122620697601789185935512162410926213233473390977367853268322853520330,16528489773966902738553368795063248280060495403988075800261869687391399074669362826127366181462870300493179024947213662353893522405313378214887924895524549821912259266,-4342488002163167344327893630554809867110310347445135255715881309309694127973763626632200851623290273387474759213716811097114027300299509701983694133765588353075143196,-2330501285157934565800358180085953017091501446595584528676619878556268813948910021473076550567998238394599272616493348613305223680770800851417464627717542220675379824,489197627612371873373371753248491845834353578666199770581096525233335130068529852118739724850968540107304612703658497278254472508709569121419688875252771330348723296,301117991533505395799558933752443555966030441046539740715185841248221116479220208982637710666879588046290950754628209593999274085155947053195228249688099550050977156,-52898923059996675449743728299499735252008182868364905398900890706437988576913070298057136221789349990274431909055861298080838125023535702367001149681451903850146634,-35235669629943388364738598775725430511911020536040434611249676126338365115691487960570896709853178383282111782199464840804551036765975075424281671273949288561170914,5914016611158631364295921868718161495707742792317168781555173312946300854900889536990847153799116423511920262753830756724564890977591606870098557902360326635983378,3610244661324530668935185374402577871160936781446809217258027400919713442339585688842652089104833734407188908100304491445675199463762788677911868804529517480553634,-685639955236251373539104261584961733071543969735493982912219518851335535037853672386253434596417886434208783536029255796711292901366721162312818012941083816145696,-306603890066794562211561570149333740751671584379538700876453144729270268989998848401175050948111133257833930602434787925155327169663614809836447564009193974632812,75696857000574346017025574711169474062005168063418342353293245980273171869841674737503458415142909325091760791421291723542690060038856192120609022655068291555628,19576558446873476257544392131915018732703491834423648707576282873259406583888308360112451104782686386782103465712351575935558991569977085366561211627687171705796,-7202408902842710809941641499434443402657737756940312403986021069026975656528614295339943577259739927456405531314641467308077471194496786822142958968917437464820,-686789190305050059377496743985459976867742045579611249864779494273247857053566009463455227261647491847516430591150430204502886514314134018271918642839146013428,544056509912654938642780578005391638189464008811296137583665314087709080905254207541296893280732267936705885733541122432411070423407391202917698983493869508612,-24777017213232811010818281215967430447287446347957141383027148040902043687576364760125866570015447838206804417961359801173286197704616810911978873538531334220,-29380974418651808189973915310320554891702536324307278236750918594211110963336144729522187615262415330266004866222925337529250516114487469200813971421078548744,5994577861710354079546894153570342193056716095231767338351735791497409170901072991659935341458723911046943731957293092035264791574436952662215148844670803344,798862612993106358898099804014891444517218197446822725888007492505340593823698101476808849224463574131754023509385125312348385952784567534116783713547219088,-494331086532167567239521070791609672950831171092107145318131359570458062673129297564186445382833129174571549347122286158762125015579530874392021448461224008,31569349747892246106762156042962603423725171157765868433316040199112442220067182734928226648160377970427502741637718337383720007021448542057647085899147356,23782701977298689856647048968153714976768590192916520765050497430961905704745648594570039568881162736489821987729828434861337019207161768934174736067369868,-5197528139888700673369820632259333716160768420638362484937171917323891781149594479687180791929433152068723359669172472224101731363537558969396047873352396,-515084686180899806055122911346339740844357836398639639188195777797278288257692110477230272366645145485497342922847932485293926688078085891149656801404732,320697610808432297250572976601935187624276759569730801971259380119481306466081342729389885301879017355864147145297861079404946580132030656031701414286296,-17710366268574350019621773251618351578907790879825059008088960958731401704398449797225207212806185807003969086216709672929384083366844183539073484010696,-11308831285975669176367513191577617470697624104158132387707502783797806397837371055438177041133842570292783904965930073405450571226457218723840160757160,2062598644800082930526679206373085577077287657563865600647801341173166950415527437876531976979103440103500707194440289702679027801296201929713958361100,163254188385257072622797169675591156650263548199819940446780800347138024852508279189211249921224586279456915032874831635586667524484895534403553332350,-87935597478070161111121452046326439181894182700033447218570826926068848204162430676586771053707042959521541382829703472607773443549591410414913744130,5381810391184288736235069060404766596032675158464251945204136938165332457933390324967497657990543465222023312802314836316955093641401905463478216930,1840016489024301909054264488914846948783600237426002846325482704163480668062434900953131654146631718142987780179896590613900893321179506434000941850,-374268863904966707348074878691273261046578802117502711922782961765850032742996338800380537630543257567306215316087113969739959171528700053860231100,3633879826478806141634569131325367347869237738185426687986847994957804357170040966825990853195205527238383902924836879603632714422215582293963200,8971939204093836482988508034502701032327860443388348617795084028727111289246479890748764618173021349755261508405310451391374891713283968290342000,-1459347619064649656679713340838819167461604749445660334194457240569743649059393508493117603959468431313779603981084908007449581982554475797313500,-24910416960976286696936113770058621469109919216200867756374582798775031985319065234945897369140502097294739551065606559089764259877284002871250,43535487877101035300531323834556983203817642744889261830515498984142919247767224084337881638084368432032803070763986264255177415257945715433750,-4842180947247688297423372749023246492735218972908505486000813040868931908377466192455153229727207477246098896431035986798924567916898259643750,-515139701062259547558798627575279678426378348093803817534482664930553418569199259158649005833140156659119049199953458808356329988206267793750,157723643625069951800396576945042160147970736165417432945921444479668443296657939160955677583017201258996339531556328148190587223335904000000,-4006022117848650212896289605590393719355234713631863181169302979093617621822689375352560775606790331300033828918704847765737026424272187500,-2458454454637240028829623842987769057026130125502794042743241071767126669596081696436373293963940977822388004244727350426270175676195312500,253957190525777625298280507385146536468975763167667840782443681852834721965345371603850231430477431660999885419784101395143800729085937500,15751665684487868718186920866689343335864407520066158067217958278070937038720358441563357753358412001828636704596864447777592172062500000,-4272256083842309978652557572960308832078184251839058530402266107812528629153721526113257974729997176407935680245733750422358878750000000,127623983514117719621769227357314360696621702583643805180782520897242317642577364999969898222871167239114213235876235814201544531250000,30832198585100457266475804839017903241171089537406146086822299736506686139784380692049938119807097769265798772707726504277511718750000,-3106455701685496115463204586210536965092809702689668138791627502458544938903077547088723491132195264683447026623184330947421875000000,32366860402042679925201131781029341917331416449703223203429833066234989532578214953162555077580904814795076221757877819531250000000,10017612722775486799411656860504639056243758995486585609138130740469181412588727601253852718777157566921989331936068080078125000000,-897865242971291208218262768214283446248168213144827395428511240523244789194782573794227741542715200805470496436314208984375000000,126275939571281030162962504116141707751324737331659714283600700535113365723218688505678431736986522151344478387588476562500000000,-15933869089126783929698703294845161430944447395891951889004618141998836188472017368432148303350348598581429854583007812500000000,740973069842496490092426947133327407543805667392830465601703615676201542477394250857687759066195051528410453696289062500000000,58738339831784482225984002190012688835456498338040395581353800133925094208599662975644204920308919793490997827148437500000000,-11351109417221571613140931815211654637478317740934194625188958816092252629235915335337863967722912001139941406250000000000000,837462160714778453682738651925843537807217896336729641495363581989042393082796904587863570768508306882187500000000000000000,-36344589463181671047153542525137109563788876109870026175451037667963786684232987011000657610151932068359375000000000000000,975425577114997491179273253403938948806357706773333378333880347399776237046996722508362483009566919921875000000000000000,-15155167482883502564635905681323702347708771277355337162215536481792649195181365416396822482797031250000000000000000000,105334452789106242871143700365764174127098101008649728042399915171979202206385487951452194917187500000000000000000000]
private def coeff20 : List ℤ := unshift 14 [18,18,19,19,19,19,20,20,20,20,20,20,20,20] [-53536058304410415757705796767607083461120925886222305297922437448102138046653271364895220332990833513474715472083028063381750271207249640035953685378891776000000,-148970131308971503062911518548642761761706023571216704546688518035026904055609653986033490253833155873334297757948723298393291619495179270281935305998073856000000,-3859818834344378540603914915657761050879115353596584442373033058748121335616177060528501847845964687169766517558477449656442304988165023295243738421334386933760000,-17453996055524258549830753571339114209517808485375072957361914362059812522372853669311478256566900326604221503202898541679418307169799789262513456874294989553664000,-6722540178488085099134718544969434062003905236349014745537146363216333618023805681814111436819833022260257489626168604673914665721208066859998720413202217592422400,58746794713008065074212792237544067528369902666465804286321848516246813141472895617067372943483399449967871174170609306847729219848254094553252836499341147373568000,-30547722816335652284419996059533882804065491042900019480203173981588844598048841526139126569218795411787364159383674895169464866299663330216198067181022719718195200,-325024158017807934387242918657616562753316811421850982875425272455383576443287794695771265209260903740758898019782123241975746319093787184692024519184334327277158400,27579216198197957961068878987830579284094482037018859591887758561190894461525804227057196598758425122284095645032452302475093705665587722629224718789302736084008960,1041804201600242565077518758050961310174084905034320454488311993513947814425044254639960415476380603104698160536778426420786972545394896647195224948099882103099883520,473625972288735407096540383718031577943998218475863682952371335364528598879455696187592411146377444043299174260524973017675511433711848364385704996615249297837916160,-1680268194499965848271386667679989059149285615588665308854316781013550582753164725252766570003468076509753877334259847299679988160650055615282364492528337266147328000,-1403947617516399521460430193658037745722021149536944825937150253619382906094244417365180312591184389959625112698549872898645533420784833498125478748289363071436062720,1616817652221694020135909136797977103650609855283162584793634239895858021786364742180603113149245660466321789464175837854349367074889005618851083861304043643999354880,2160433136115182654597377468699108574358297595129196623233694341912714456232796718026201616957925065759815892207924850067671607985432839283888962742772203290256998400,-972430531294283924984104536379168907885901915835976602678605196997147357064162755195312441927564937938634947718487602976939408361974876835367595460180628897540341760,-2535412341220944144577549960327751437567812982406663156093533818768152433113299590033608103898757070472056804528218974797276190186479911395707607247580427517181296640,-22340917758698077115105788184408017806889829628747031435910116198448666597976809569016913306927857526673343996072179451037951171261547397074014829785942787550085120,2350591149438407036310631676361475858580322989714112032816306650783254691686075245352074127882549620522724738081313059982709616440332373095302944613423361663987875840,977424034104883995427970004216279921334550145149583775239978881866506516707382524008458844199768919801805345241604266498527727088538969627561175134116592784273571840,-1501818980847605299424624994105714478195860967495852601467173090114001164045311990044250525580392035597790632032236313969181131962506373128942853829339795830042787840,-1278618750607839294937149738840330523590486798682851279202218291129519290677432175481273556189500981810684698642894869298493600558221021263737821705826772536220385280,529790204728385661737293170447027452767098722662866402128968310146443181046293665814452323408249407018360801546615182174261529033228708787109889074376301439174574080,912958199648414960959860468221790834472952485644227075412709899349946353815226628414602953869429781338022737553438321897820882809754478755002129629765431221643100160,1846841992257936447484857150104460024149097132226291275378311537696081487611504083889793699043663965106549289897649247457240800952893496945045216858878674662645760,-411902177441282119755138902090478410602284386662956960660887878840922055930998176960424126079036638124824898312219913426734695851922877446936392291457042511154913280,-104588750125799504144993803245406509253672063132704645122353255958595004187217029430122101107424815530445764975814109251147919538745178625160949098355737165577820160,120250643969202491279243034662675118505037340250014957576992466327483424513056516491390548665146118767671384675151139911819961272250001528840220193511448896989327360,57630325719494698219628214916490503724289651191886386828680227259704296607575716540430075830055763064948260176448760222491089704053283830287978358133974318555893760,-21616962711282140301506343089202855805356252090674409291973329939719110006832997355946120213813336928170954131073303324740776047484626653401643905865993774420016640,-17466272569463064226112002555664010821952751119991265979355848208921952056068051560115830120914769370193657070416383072238840631857326775077264956823130425014387520,1844285553405760065111269103377203386681383703993596502875915729033233400513561077512350127734843913499825484517317518860385606096633752287221138307370940251264480,3414828489760412018924479553457690270477846362228341768568134008372008900417619233740214752034045690516979515526720965949470498687886419216187387651700805945003760,75151823280824878727390233433224208033828034853808309603599503841116030465588211269606234417902772801602128198286634038585889927026968642667948710019510871479400,-450871008072539280668934237074351021239280745925976567465588737568031159647219668152170449253738496692098326345732146407018247606639369601953644247829537438867360,-22263755909279578661540482304214571919520962917933198688808174815089464879321850267151528311734520540529477808819055186787203355208876833179657981687857618565800,44617467642991809259003082462584123337794384007550584558072883125535534856534562489267847907472381942686561176822153970473435928277935772276911947427314421860600,-4570440051969917448380855927745919670362514177971240212715891003634225563097531361267072750151164052868774928427328857128288442703097794895840022308360322146600,-5210798430226361725671885374090922748926122994945503816910464161590123589346229729806123255609482030223357148661906005069803826016184059216053678451716312053340,2028363850807884298048975096688486362284312859508335369911172625628249473932986826131088928375134172496152532376101130125161676599883759627252313537545992801220,965471628425700362850117340112719897710799040432672973874274024593591845009800807664124489213567421525064946270294336317790457919029105000655703141790270602200,-323379271568691432844536254309638410761963449622440230568954339291676785217533486075093628765601530143690885121824194301075066091140385862318657815923113306000,-168889707807023626023877826040779319411107268681398786934999923214134707202994457187095007399657793753696970209066921343389258516321221190255110114194749483780,27527743136470841126676850242430651556068696751212529022946210382642790646656946836996485427507741335402917924274460564995151573788731847201570707166599100580,21696505305646624762852237822987766616626875250251677238229950244438145673246521780598179146817744436217314660856019125755420669242516222888736402678517707560,-889036297541764357327267845375004163236349874801487721263111420732595452077268892943374872590998421509809251862105394167571913742401994792194221539588053960,-2035381072108362329169609345161745662347474934160478035316728674160318050807562549683257291080230679968243858247958310050311824135205166094191253956603799880,-88188539548607120090799430841957971733007981277302928682499559210856076529051378521794244814525482153294742355646362827701598368537495996460742432590450680,143014182649194709443151708407189630911831702153492144952327015037296563120706836172555709997804145542648512048470585466465196697437107208236096420301530560,16069825109475531222399564899575987135705513069847151980381347624533737078820052350262340970341165295789025373329524487907607194938861109975777232508254720,-7458351370224738779292579585078093406991705173087047812859420170779695525876903584463034109838453621891456015758811445863321552219186268188546680191810320,-1390313735162785041278498677557069519983918702266849981239765967112636857762301415900986905352631300923483349085328933256359670607357739682068397004683360,254479287139634216983090024123069683930553908369035644302751285558278685548247177639768434455015088874436864848662821403868253590239395051915232592618800,79351870099116703209636702886933191618185581751318298083913851004697458125657377888600427942650192316733278623470858215421873036066180732243119235088560,-1821418251939660187913581947085314087268081674354489080922116678490198787888793917575104601841016063665921928090090770611599514811631237428366081550760,-2816596513129542521013647564468546179413242520819932725611675147963691389011359985379605530441919831968828131907056510372221407112995408655588841415080,-376146746553107783809247632997643163178034760947448644534370818614756958421248816750759052219673684669002376893758569186548653997265256637763922261360,29518201425892239465471366412664289049812425570584599711858702179961193490364649871739875448049852015035835997406978538483324694588076439931228980800,21672841835081556409463719511757463193186510607498976460284430836390446250133701526456684810639225211479019094433404301964644682157244081362585498440,2584597853080851528569125454672406401062096098917251952539789859990175599797608097916889802601103707375906971019003226372141046348555409519436095640,-217555734780561301621552358872141372479241437875242051032249066631486920306029411794015163101014088920005773979647039638629043323990616663945274800,-111665188790548204834473764033247125796146303646998650679011571571388642835898530141918777863301859004879945828282668781669737910491743577110466000,-40220312934718685704313946726261987301964064589896937162888021703824747053544537262320238432552719170091074499535304767403462587760472377205233600,-2911906277845508235012807905808027912652298499566442207448106699012173040507194362871775931438207193275692368940287628126984743655020911122251200,3010715334081427962896809026545483483613481247841097884976238055875527385367046365382808255060517060354553701900980814722721034684827814347358800,498231581991388976345700650609906067999594925920834491572239839763777625475006818586836392986815878960267357072745462416209483266452850408173000,-116284388535027842922465161074979557582050364849622174553908870025355755411178085401700472125739321956628225604372950930651264984574567932126000,-26872513633245245514967769752741255878669982345280281273472528185465886111537650638489488099356062142678268978696844793669821315675459917703000,2658174363063631991532440811060568673596971069043385535632357315261040121886525665922696338215152916250424701049485416608600824370061167175000,905087962766361110905028539797995814921095094954635128604497561748113418979748135183940753199650080610557791737962925862018176027636444715000,-20066151358243172463693216165628769946237733211793142626731561414944756036160752248924381722941216099990346736374449230521083321340915737500,-21496842028161649249185700000741350262117424516736568748473867190166303094948098919915914001665973106426107987927002269068511759252439037500,-1139165437798096525585853664406094077960146318514209076171133606794566678801323268540913461365167192782441439236126669684187206959315625000,383462311039903464963586651633785053979322311889687271756521052940888895014358996459741781574350873981828865280478579205176649735734250000,59697243753129424753354675975467990818907130430009365014440783240174423957458611877692643768536494613387203287455449343384271054050937500,-5663076652680878338189113565477270898414794174772598754009930138810482259355799690840055364129215018866429106530988362656014161135937500,-1670113905410469437292766971149137842108418819613786005936751967997904714543492063903692026668260485606720193760478820917556199296875000,82674872103109590864406774360226444343914824491962421660838055998200927946075433853194914580903613597531962804775820009206808359375000,32550523489022086863673157411929506838105166287291484634778912269808817079857327868684907711573332459942158516237062116504211640625000,-1321125231882047390544494687170804370698306603767664858677265395223450048476337231046925353419034782623153552872071182688976953125000,-462965477405826240414186992791869219123170656835669785529016219840649564732490428771284973654341097840688958417994822006078125000000,19968601803885590825780545204945393050013964191753300296352041988650515754593381537061546522241367056271145965923433885566406250000,4791776497682751446113821175116268621780144320468649230701911205234528928582590450381604969621069540922840304845879279687500000000,-234917210194165051768229944307783712108023606497332064110509917838227625799343894405264048274011515818171949445311023437500000000,-35370584825510231165509052966970447525034495780826547942459680322753214707942207031994328733159545805942251721405429687500000000,1869103548481925106203395345858585280098636159273215764913398175424175899561955437960142138849240014526973722140136718750000000,190457911044380671202039459651636641818621227928455823656235593200136497597123348993596495384420293812205398387207031250000000,-8603136242612100401131931492927524636220777776427968070862165145994398563591908959193613459621492118516089030761718750000000,-1005745265656941390485861302611046302201890915282825669465637408596030621902390580447658303402297703798080468750000000000000,28701010961794269150663744180025888340913662053904216393516739356934773963421694718200844181948467242660766601562500000000,6444194440148245828189390930955926485244281880388913836513518968551606145652786772264236611078779892480468750000000000000,-326974075147894698389483824458605063096265308385264127062770307982299801012367351055114393138030940820312500000000000000,-16006046430407100272557171905725173105363860226138147737854532363338805701081121030377348836274531250000000000000000000,1904332463410841072194746141657442070176834548237899553325104447105587266421091137535190826721298828125000000000000000,-64801354617693996439642781546551427830602096455383263295129741087168327824372267468759182200781250000000000000000000,802446313781916527713131287702621946118065777110079187727779953062309818738335357679930382812500000000000000000000]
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
