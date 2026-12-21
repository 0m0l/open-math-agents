import OMAStatements.S_mo_116779

/-!
# Direct Single-File Proof of mo-116779 (Weak Classes of Diophantine Functions)

Proves `n = 11 < 13` (2 graph coordinates `(x, y)` plus 9 auxiliary natural unknowns)
suffices for the graph of every unary primitive recursive function `Nat.Primrec f`,
by combining:
1. Primitive-recursive-to-Diophantine representation via `Mathlib.NumberTheory.Dioph` and
   the injective polynomial pairing `pairCode x y = (x + y)^2 + 3*x + y`.
2. The Matiyasevich-Jones-Sun-Bayer binary coding theorem (`makeSuitable`, carry-free
   addition, Kummer 2-adic valuation of central binomial coefficients, masking, and
   value polynomial encoding).
3. The Matiyasevich-Sun Lucas-sequence bridge theorem over `N` using Mathlib's
   `Pell.xn`/`Pell.yn` (`Mathlib.NumberTheory.PellMatiyasevic`) with strictly positive
   even parameters and `H = C + B*F + (2*y + 1)*C*F`.
4. The Matiyasevich-Robinson relation-combining polynomial `M_3` (`q = 3`).
5. Assembly into `QPoly` (`Fin 10`) and substitution of `pairCode x y` to `Poly ((Fin 2) ⊕ (Fin 9))`.
-/

-- ============================================================================
-- Module 1: PrimrecDioph
-- ============================================================================

namespace MO116779

open Dioph

/-!
# Module 1: Primitive Recursive Functions to Finite-Variable Diophantine Polynomials

Proves that every `Nat.Primrec f` admits a finite-variable integer polynomial
`P : MvPolynomial (Fin (ν + 1)) ℤ` such that for all `x y : ℕ`,
`y = f x ↔ ∃ z : Fin ν → ℕ, MvPolynomial.eval (Fin.cons ((x + y)^2 + 3*x + y : ℤ) (fun i => (z i : ℤ))) P = 0`.
-/

/-- Injective polynomial pairing `a(x, y) = (x + y)^2 + 3*x + y` (twice Cantor pairing). -/
def pairCode (x y : ℕ) : ℕ := (x + y) ^ 2 + 3 * x + y

lemma pairCode_inj {x y x' y' : ℕ} (h : pairCode x y = pairCode x' y') : x = x' ∧ y = y' := by
  unfold pairCode at h
  have hs : x + y = x' + y' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : x + y + 1 ≤ x' + y' := hlt
      nlinarith
    · have hle : x' + y' + 1 ≤ x + y := hgt
      nlinarith
  have hx : x = x' := by nlinarith
  exact ⟨hx, by omega⟩

/-! ## Conversion between `Poly` (`IsPoly`) and `MvPolynomial` -/

lemma exists_mvPolynomial_of_isPoly {α : Type} {f : (α → ℕ) → ℤ} (hf : IsPoly f) :
    ∃ P : MvPolynomial α ℤ, ∀ v : α → ℕ, f v = MvPolynomial.eval (fun i => (v i : ℤ)) P := by
  induction hf with
  | proj i => exact ⟨MvPolynomial.X i, fun _ => by simp⟩
  | const n => exact ⟨MvPolynomial.C n, fun _ => by simp⟩
  | sub _ _ ihf ihg =>
    rcases ihf with ⟨Pf, hPf⟩
    rcases ihg with ⟨Pg, hPg⟩
    exact ⟨Pf - Pg, fun v => by simp [hPf, hPg]⟩
  | mul _ _ ihf ihg =>
    rcases ihf with ⟨Pf, hPf⟩
    rcases ihg with ⟨Pg, hPg⟩
    exact ⟨Pf * Pg, fun v => by simp [hPf, hPg]⟩

lemma isPoly_of_mvPolynomial {α : Type} (P : MvPolynomial α ℤ) :
    IsPoly (fun v : α → ℕ => MvPolynomial.eval (fun i => (v i : ℤ)) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa using IsPoly.const (α := α) a
  | add p q hp hq =>
    have hneg : IsPoly (fun v : α → ℕ => 0 - MvPolynomial.eval (fun i => (v i : ℤ)) q) :=
      IsPoly.sub (IsPoly.const 0) hq
    have hsub := IsPoly.sub hp hneg
    convert hsub using 1
    ext v
    simp [map_add]
  | mul_X p i hp =>
    have hmul := IsPoly.mul hp (IsPoly.proj i)
    convert hmul using 1
    ext v
    simp [map_mul]

noncomputable def mvPolynomialToPoly {α : Type} (P : MvPolynomial α ℤ) : Poly α :=
  ⟨fun v => MvPolynomial.eval (fun i => (v i : ℤ)) P, isPoly_of_mvPolynomial P⟩

lemma mvPolynomialToPoly_apply {α : Type} (P : MvPolynomial α ℤ) (v : α → ℕ) :
    mvPolynomialToPoly P v = MvPolynomial.eval (fun i => (v i : ℤ)) P := rfl

lemma mvPoly_eval_bind₁ {α β : Type} (f : α → MvPolynomial β ℤ) (g : β → ℤ)
    (P : MvPolynomial α ℤ) :
    MvPolynomial.eval g (MvPolynomial.bind₁ f P) =
    MvPolynomial.eval (fun a => MvPolynomial.eval g (f a)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q ihP ihQ => simp [map_add, ihP, ihQ]
  | mul_X P i ihP => simp [map_mul, ihP]

lemma mvPoly_eval_sub_dvd {α : Type} (q : ℤ) (val1 val2 : α → ℤ)
    (hval : ∀ i, q ∣ val1 i - val2 i) (P : MvPolynomial α ℤ) :
    q ∣ MvPolynomial.eval val1 P - MvPolynomial.eval val2 P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q ihP ihQ =>
    have : MvPolynomial.eval val1 (P + Q) - MvPolynomial.eval val2 (P + Q) =
        (MvPolynomial.eval val1 P - MvPolynomial.eval val2 P) +
        (MvPolynomial.eval val1 Q - MvPolynomial.eval val2 Q) := by simp; ring
    rw [this]
    exact dvd_add ihP ihQ
  | mul_X P idx ihP =>
    have : MvPolynomial.eval val1 (P * MvPolynomial.X idx) -
        MvPolynomial.eval val2 (P * MvPolynomial.X idx) =
        (MvPolynomial.eval val1 P - MvPolynomial.eval val2 P) * val1 idx +
        MvPolynomial.eval val2 P * (val1 idx - val2 idx) := by simp; ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_left ihP _) (dvd_mul_of_dvd_right (hval idx) _)

lemma mvPoly_eval_congr_vars {α : Type} (f g : α → ℤ) (P : MvPolynomial α ℤ)
    (h : ∀ x ∈ P.vars, f x = g x) : MvPolynomial.eval f P = MvPolynomial.eval g P := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  refine Finset.sum_congr rfl fun d hd => ?_
  congr 1
  refine Finset.prod_congr rfl fun x hx => ?_
  have hxvars : x ∈ P.vars := by
    rw [MvPolynomial.vars, Multiset.mem_toFinset, MvPolynomial.mem_degrees]
    exact ⟨d, MvPolynomial.mem_support_iff.mp hd, by simpa [Finsupp.mem_support_iff] using hx⟩
  rw [h x hxvars]

lemma dioph_exists_fin_mvPolynomial {k : ℕ} {S : Set (Fin k → ℕ)} (hS : Dioph S) :
    ∃ ν : ℕ, ∃ P : MvPolynomial (Fin k ⊕ Fin ν) ℤ,
      ∀ v : Fin k → ℕ, v ∈ S ↔
        ∃ z : Fin ν → ℕ, MvPolynomial.eval (fun i => ((Sum.elim v z i : ℕ) : ℤ)) P = 0 := by
  classical
  rcases hS with ⟨β, p, hp⟩
  rcases exists_mvPolynomial_of_isPoly p.2 with ⟨Q, hQ⟩
  let B : Finset β := Q.vars.biUnion (fun x => match x with | Sum.inl _ => ∅ | Sum.inr b => {b})
  let ν := B.card
  let e : B ≃ Fin ν := Fintype.equivFinOfCardEq (by simp [ν])
  let r : Fin k ⊕ β → Fin k ⊕ Fin (ν + 1) := fun x =>
    match x with
    | Sum.inl i => Sum.inl i
    | Sum.inr b =>
      if hb : b ∈ B then Sum.inr (e ⟨b, hb⟩).castSucc else Sum.inr (Fin.last ν)
  refine ⟨ν + 1, MvPolynomial.rename r Q, fun v => ?_⟩
  rw [hp v]
  constructor
  · rintro ⟨t, ht⟩
    let z : Fin (ν + 1) → ℕ := fun j =>
      if hj : j.val < ν then t (e.symm ⟨j.val, hj⟩).1 else 0
    refine ⟨z, ?_⟩
    rw [MvPolynomial.eval_rename]
    have hcongr : ∀ x ∈ Q.vars,
        ((fun i => ((Sum.elim v z i : ℕ) : ℤ)) ∘ r) x = ((Sum.elim v t x : ℕ) : ℤ) := by
      intro x hx
      cases x with
      | inl i => simp [r]
      | inr b =>
        have hb : b ∈ B := by
          simp only [B, Finset.mem_biUnion]
          exact ⟨Sum.inr b, hx, by simp⟩
        simp [r, hb, z]
    rw [mvPoly_eval_congr_vars _ _ Q hcongr, ← hQ (Sum.elim v t)]
    exact ht
  · rintro ⟨z, hz⟩
    let t : β → ℕ := fun b => if hb : b ∈ B then z (e ⟨b, hb⟩).castSucc else 0
    refine ⟨t, ?_⟩
    change p.1 (Sum.elim v t) = 0
    rw [hQ (Sum.elim v t)]
    rw [MvPolynomial.eval_rename] at hz
    have hcongr : ∀ x ∈ Q.vars,
        ((Sum.elim v t x : ℕ) : ℤ) = ((fun i => ((Sum.elim v z i : ℕ) : ℤ)) ∘ r) x := by
      intro x hx
      cases x with
      | inl i => simp [r]
      | inr b =>
        have hb : b ∈ B := by
          simp only [B, Finset.mem_biUnion]
          exact ⟨Sum.inr b, hx, by simp⟩
        simp [r, hb, t]
    rw [mvPoly_eval_congr_vars _ _ Q hcongr]
    exact hz

/-! ## Binomial Coefficient, Factorial, and Product of `1 + k * (d + 1)` are Diophantine -/

lemma geom_sum_sub_one (u m : ℕ) (hu : 1 ≤ u) :
    ∑ j ∈ Finset.range m, (u - 1) * u ^ j + 1 = u ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    zify [hu] at ih ⊢
    nlinarith [pow_succ u k]

lemma descFactorial_eq_mul_choose (r k : ℕ) :
    k.factorial * r.choose k = r.descFactorial k := by
  exact (Nat.descFactorial_eq_factorial_mul_choose r k).symm

lemma choose_eq_div_mod (n k : ℕ) :
    n.choose k = ((2 ^ n + 2) ^ n / (2 ^ n + 1) ^ k) % (2 ^ n + 1) := by
  set u := 2 ^ n + 1 with hu_def
  have hu : 1 < u := by
    have : 0 < 2 ^ n := Nat.two_pow_pos n
    omega
  have hlt : ∀ j, n.choose j < u := fun j => by
    have hle : n.choose j ≤ 2 ^ n := by
      have hsum := Nat.sum_range_choose n
      by_cases hj : j ≤ n
      · calc n.choose j ≤ ∑ i ∈ Finset.range (n + 1), n.choose i :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
          _ = 2 ^ n := hsum
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
        exact Nat.zero_le _
    omega
  have hexp : (u + 1) ^ n = ∑ j ∈ Finset.range (n + 1), n.choose j * u ^ j := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [mul_comm]
  have h22 : 2 ^ n + 2 = u + 1 := by omega
  rw [h22, hexp]
  by_cases hk : k ≤ n
  · have hsplit :
        ∑ j ∈ Finset.range (n + 1), n.choose j * u ^ j =
        (∑ j ∈ Finset.range k, n.choose j * u ^ j) +
        (n.choose k + (∑ j ∈ Finset.range (n - k), n.choose (k + 1 + j) * u ^ j) * u) * u ^ k := by
      have h1 : Finset.range (n + 1) = Finset.range k ∪ Finset.Ico k (n + 1) := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [h1, Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 => by
        simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega)]
      congr 1
      have h2 : Finset.Ico k (n + 1) = insert k (Finset.Ico (k + 1) (n + 1)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [h2, Finset.sum_insert (by simp)]
      have h3 : ∑ j ∈ Finset.Ico (k + 1) (n + 1), n.choose j * u ^ j =
          (∑ j ∈ Finset.range (n - k), n.choose (k + 1 + j) * u ^ j) * u * u ^ k := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_bij (fun j _ => j - (k + 1)) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
        · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_Ico] at hj1 hj2; omega
        · intro j hj; simp only [Finset.mem_range] at hj
          exact ⟨k + 1 + j, by simp only [Finset.mem_Ico]; omega, by omega⟩
        · intro j hj
          simp only [Finset.mem_Ico] at hj
          have hjeq : k + 1 + (j - (k + 1)) = j := by omega
          rw [hjeq]
          have hpow : u ^ j = u ^ (j - (k + 1)) * u * u ^ k := by
            rw [← pow_succ, ← pow_add]
            congr 1; omega
          rw [hpow]; ring
      rw [h3]; ring
    have hlow : ∑ j ∈ Finset.range k, n.choose j * u ^ j < u ^ k := by
      have hle : ∑ j ∈ Finset.range k, n.choose j * u ^ j ≤ ∑ j ∈ Finset.range k, (u - 1) * u ^ j :=
        Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (hlt j))
      have hgeom := geom_sum_sub_one u k (by omega)
      omega
    rw [hsplit, Nat.add_mul_div_right _ _ (pow_pos (by omega) k),
      Nat.div_eq_of_lt hlow, zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hlt k)]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    have hlt_pow : ∑ j ∈ Finset.range (n + 1), n.choose j * u ^ j < u ^ k := by
      have hle1 : ∑ j ∈ Finset.range (n + 1), n.choose j * u ^ j ≤
          ∑ j ∈ Finset.range (n + 1), (u - 1) * u ^ j :=
        Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (hlt j))
      have hgeom := geom_sum_sub_one u (n + 1) (by omega)
      have hpow : u ^ (n + 1) ≤ u ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [Nat.div_eq_of_lt hlt_pow, Nat.zero_mod]

lemma choose_dioph {α : Type} {f g : (α → ℕ) → ℕ}
    (hf : DiophFn f) (hg : DiophFn g) : DiophFn fun v => (f v).choose (g v) := by
  have h2f : DiophFn fun v => 2 ^ f v := pow_dioph (const_dioph 2) hf
  have hu : DiophFn fun v => 2 ^ f v + 1 := add_dioph h2f (const_dioph 1)
  have hu1 : DiophFn fun v => 2 ^ f v + 2 := add_dioph h2f (const_dioph 2)
  have hres : DiophFn fun v => ((2 ^ f v + 2) ^ f v / (2 ^ f v + 1) ^ g v) % (2 ^ f v + 1) :=
    mod_dioph (div_dioph (pow_dioph hu1 hf) (pow_dioph hu hg)) hu
  refine hres.ext fun v => ?_
  change ((2 ^ f (v ∘ some) + 2) ^ f (v ∘ some) / (2 ^ f (v ∘ some) + 1) ^ g (v ∘ some)) %
      (2 ^ f (v ∘ some) + 1) = v none ↔ (f (v ∘ some)).choose (g (v ∘ some)) = v none
  rw [← choose_eq_div_mod]

lemma factorial_eq_div (n : ℕ) :
    n.factorial = ((2 * n + 2) ^ (n + 2)) ^ n / ((2 * n + 2) ^ (n + 2)).choose n := by
  set r := (2 * n + 2) ^ (n + 2) with hr_def
  cases n with
  | zero => simp [r]
  | succ m =>
    set k := m + 1
    have hfac_pos : 0 < k.factorial := Nat.factorial_pos k
    have hr_gt : k < r := by
      have h1 : 2 * k + 2 ≤ (2 * k + 2) ^ (k + 2) :=
        Nat.le_self_pow (by omega) _
      omega
    have hdesc_eq : k.factorial * r.choose k = r.descFactorial k :=
      descFactorial_eq_mul_choose r k
    have hchoose_pos : 0 < r.choose k := Nat.choose_pos (by omega)
    have hlo : k.factorial * r.choose k ≤ r ^ k := by
      rw [hdesc_eq]
      exact Nat.descFactorial_le_pow r k
    have hdesc_ge : (r - k) ^ k ≤ r.descFactorial k := by
      have hgen : ∀ j ≤ k, (r - k) ^ j ≤ r.descFactorial j := by
        intro j hj
        induction j with
        | zero => simp
        | succ i ih =>
          rw [Nat.descFactorial_succ, pow_succ']
          exact Nat.mul_le_mul (by omega) (ih (by omega))
      exact hgen k le_rfl
    have hdiff : r ^ k - (r - k) ^ k ≤ k * k * r ^ (k - 1) := by
      have hpow_sub : ∀ j ≥ 1, ∀ a b : ℕ, b ≤ a → a ^ j - b ^ j ≤ j * (a - b) * a ^ (j - 1) := by
        intro j hj a b hba
        induction j with
        | zero => omega
        | succ i ih =>
          cases i with
          | zero => simp
          | succ i' =>
            have h1 : a ^ (i' + 2) - b ^ (i' + 2) =
                (a - b) * a ^ (i' + 1) + b * (a ^ (i' + 1) - b ^ (i' + 1)) := by
              have hle : b ^ (i' + 1) ≤ a ^ (i' + 1) := Nat.pow_le_pow_left hba _
              zify [hba, hle, Nat.pow_le_pow_left hba (i' + 2)]
              ring
            rw [h1]
            have h2 := ih (by omega)
            have h3 : b * (a ^ (i' + 1) - b ^ (i' + 1)) ≤ a * ((i' + 1) * (a - b) * a ^ i') :=
              Nat.mul_le_mul hba h2
            have h4 : a * ((i' + 1) * (a - b) * a ^ i') = (i' + 1) * (a - b) * a ^ (i' + 1) := by
              rw [pow_succ]; ring
            calc (a - b) * a ^ (i' + 1) + b * (a ^ (i' + 1) - b ^ (i' + 1))
                ≤ (a - b) * a ^ (i' + 1) + (i' + 1) * (a - b) * a ^ (i' + 1) := by omega
              _ = (i' + 2) * (a - b) * a ^ (i' + 1) := by ring
      have := hpow_sub k (by omega) r (r - k) (Nat.sub_le r k)
      have hsub : r - (r - k) = k := by omega
      rwa [hsub] at this
    have hfac_lt : (k.factorial + 1) * (k * k) < r := by
      have hf1 : k.factorial ≤ (k + 1) ^ k := by
        have hgen : ∀ j, j.factorial ≤ (j + 1) ^ j := by
          intro j
          induction j with
          | zero => simp
          | succ i ih =>
            rw [Nat.factorial_succ, pow_succ']
            calc (i + 1) * i.factorial ≤ (i + 1) * (i + 1) ^ i := Nat.mul_le_mul_left _ ih
              _ ≤ (i + 2) * (i + 2) ^ i :=
                Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) i)
        exact hgen k
      have hf2 : k.factorial + 1 ≤ (2 * k + 2) ^ k := by
        have h2k : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
        have hmul : 2 * (k + 1) ^ k ≤ (2 * k + 2) ^ k := by
          calc 2 * (k + 1) ^ k ≤ 2 ^ k * (k + 1) ^ k := Nat.mul_le_mul_right _ h2k
            _ = (2 * (k + 1)) ^ k := by rw [mul_pow]
            _ = (2 * k + 2) ^ k := by ring
        have hpos : 1 ≤ (k + 1) ^ k := Nat.one_le_pow k _ (by omega)
        omega
      have hk2 : k * k < (2 * k + 2) ^ 2 := by nlinarith
      calc (k.factorial + 1) * (k * k) < (2 * k + 2) ^ k * (2 * k + 2) ^ 2 :=
            Nat.mul_lt_mul_of_le_of_lt hf2 hk2 (by positivity)
        _ = r := by rw [← pow_add, hr_def]
    have hhi : r ^ k < (k.factorial + 1) * r.choose k := by
      have hstrict : k.factorial * r ^ k < (k.factorial + 1) * r.descFactorial k := by
        have h1 : (k.factorial + 1) * (r ^ k - (r - k) ^ k) < r ^ k := by
          calc (k.factorial + 1) * (r ^ k - (r - k) ^ k)
              ≤ (k.factorial + 1) * (k * k * r ^ (k - 1)) := Nat.mul_le_mul_left _ hdiff
            _ = ((k.factorial + 1) * (k * k)) * r ^ (k - 1) := by ring
            _ < r * r ^ (k - 1) := Nat.mul_lt_mul_of_pos_right hfac_lt (pow_pos (by omega) _)
            _ = r ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        have hle2 : (r - k) ^ k ≤ r ^ k := Nat.pow_le_pow_left (Nat.sub_le r k) k
        have h3 : (k.factorial + 1) * (r - k) ^ k ≤ (k.factorial + 1) * r.descFactorial k :=
          Nat.mul_le_mul_left _ hdesc_ge
        zify [hle2] at h1 h3 ⊢
        nlinarith
      nlinarith [hdesc_eq]
    have hdiv_le : k.factorial ≤ r ^ k / r.choose k := (Nat.le_div_iff_mul_le hchoose_pos).mpr hlo
    have hdiv_lt : r ^ k / r.choose k < k.factorial + 1 := (Nat.div_lt_iff_lt_mul hchoose_pos).mpr hhi
    omega

lemma factorial_dioph {α : Type} {f : (α → ℕ) → ℕ} (hf : DiophFn f) :
    DiophFn fun v => (f v).factorial := by
  have h2f : DiophFn fun v => 2 * f v + 2 :=
    add_dioph (mul_dioph (const_dioph 2) hf) (const_dioph 2)
  have hf2 : DiophFn fun v => f v + 2 := add_dioph hf (const_dioph 2)
  have hr : DiophFn fun v => (2 * f v + 2) ^ (f v + 2) := pow_dioph h2f hf2
  have hres : DiophFn fun v =>
      ((2 * f v + 2) ^ (f v + 2)) ^ f v / ((2 * f v + 2) ^ (f v + 2)).choose (f v) :=
    div_dioph (pow_dioph hr hf) (choose_dioph hr hf)
  refine hres.ext fun v => ?_
  change ((2 * f (v ∘ some) + 2) ^ (f (v ∘ some) + 2)) ^ f (v ∘ some) /
      ((2 * f (v ∘ some) + 2) ^ (f (v ∘ some) + 2)).choose (f (v ∘ some)) = v none ↔
    (f (v ∘ some)).factorial = v none
  rw [← factorial_eq_div]

/-- Exact product `∏_{k=1}^n (1 + k * (d + 1))`. -/
def prodOneAddSucc (n d : ℕ) : ℕ := ∏ k ∈ Finset.Icc 1 n, (1 + k * (d + 1))

lemma prodOneAddSucc_eq_mod (n d : ℕ) :
    let D := d + 1
    let B := (1 + n * D) ^ n
    let L := D * B + 1
    let a := d * B + 1
    prodOneAddSucc n d = (D ^ n * n.factorial * (a + n).choose n) % L := by
  dsimp only
  set D := d + 1 with hD_def
  set B := (1 + n * D) ^ n with hB_def
  set L := D * B + 1 with hL_def
  set a := d * B + 1 with ha_def
  have hprod_lt : prodOneAddSucc n d < L := by
    have h1 : prodOneAddSucc n d ≤ B := by
      unfold prodOneAddSucc
      calc ∏ k ∈ Finset.Icc 1 n, (1 + k * D)
          ≤ ∏ _k ∈ Finset.Icc 1 n, (1 + n * D) :=
            Finset.prod_le_prod' fun k hk => by
              simp only [Finset.mem_Icc] at hk
              exact Nat.add_le_add_left (Nat.mul_le_mul_right D hk.2) 1
        _ = (1 + n * D) ^ (Finset.Icc 1 n).card := Finset.prod_const _
        _ = B := by simp [hB_def]
    have hB_pos : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
    have hD_pos : 1 ≤ D := by omega
    nlinarith [hL_def]
  have hda : D * a ≡ 1 [MOD L] := by
    have heq : D * a = d * L + 1 := by
      rw [hD_def, hL_def, ha_def]; ring
    rw [heq]
    simp [Nat.ModEq, Nat.add_mod]
  have hfact_choose : n.factorial * (a + n).choose n = ∏ k ∈ Finset.Icc 1 n, (a + k) := by
    rw [descFactorial_eq_mul_choose]
    have hgen : ∀ m : ℕ, (a + m).descFactorial m = ∏ k ∈ Finset.Icc 1 m, (a + k) := by
      have hsucc : ∀ n k : ℕ, (n + 1).descFactorial (k + 1) = (n + 1) * n.descFactorial k := by
        intro n k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Nat.descFactorial_succ (n + 1) (k + 1), ih, Nat.descFactorial_succ n k]
          have : n + 1 - (k + 1) = n - k := by omega
          rw [this]; ring
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.prod_insert (by simp)]
        have hdesc : (a + (m + 1)).descFactorial (m + 1) = (a + (m + 1)) * (a + m).descFactorial m := by
          simpa [Nat.add_assoc] using hsucc (a + m) m
        rw [hdesc, ih]
    exact hgen n
  have hmul_prod : D ^ n * (∏ k ∈ Finset.Icc 1 n, (a + k)) =
      ∏ k ∈ Finset.Icc 1 n, (D * a + k * D) := by
    have hDn : D ^ n = ∏ _k ∈ Finset.Icc 1 n, D := by simp
    rw [hDn, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => by ring
  have hmod : D ^ n * n.factorial * (a + n).choose n ≡ prodOneAddSucc n d [MOD L] := by
    rw [mul_assoc, hfact_choose, hmul_prod]
    unfold prodOneAddSucc
    have hgen : ∀ s : Finset ℕ, (∏ k ∈ s, (D * a + k * D)) ≡ (∏ k ∈ s, (1 + k * D)) [MOD L] := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [Nat.ModEq]
      | insert k s hk ih =>
        rw [Finset.prod_insert hk, Finset.prod_insert hk]
        exact (hda.add_right (k * D)).mul ih
    exact hgen (Finset.Icc 1 n)
  rw [Nat.ModEq] at hmod
  rw [hmod, Nat.mod_eq_of_lt hprod_lt]

lemma prodOneAddSucc_dioph {α : Type} {f g : (α → ℕ) → ℕ}
    (hf : DiophFn f) (hg : DiophFn g) : DiophFn fun v => prodOneAddSucc (f v) (g v) := by
  have hD : DiophFn fun v => g v + 1 := add_dioph hg (const_dioph 1)
  have hB : DiophFn fun v => (1 + f v * (g v + 1)) ^ f v :=
    pow_dioph (add_dioph (const_dioph 1) (mul_dioph hf hD)) hf
  have hL : DiophFn fun v => (g v + 1) * ((1 + f v * (g v + 1)) ^ f v) + 1 :=
    add_dioph (mul_dioph hD hB) (const_dioph 1)
  have ha : DiophFn fun v => g v * ((1 + f v * (g v + 1)) ^ f v) + 1 :=
    add_dioph (mul_dioph hg hB) (const_dioph 1)
  have hres : DiophFn fun v =>
      ((g v + 1) ^ f v * (f v).factorial *
        ((g v * ((1 + f v * (g v + 1)) ^ f v) + 1) + f v).choose (f v)) %
      ((g v + 1) * ((1 + f v * (g v + 1)) ^ f v) + 1) :=
    mod_dioph (mul_dioph (mul_dioph (pow_dioph hD hf) (factorial_dioph hf))
      (choose_dioph (add_dioph ha hf) hf)) hL
  refine hres.ext fun v => ?_
  have heq := prodOneAddSucc_eq_mod (f (v ∘ some)) (g (v ∘ some))
  dsimp only at heq
  change ((g (v ∘ some) + 1) ^ f (v ∘ some) * (f (v ∘ some)).factorial *
      ((g (v ∘ some) * ((1 + f (v ∘ some) * (g (v ∘ some) + 1)) ^ f (v ∘ some)) + 1) +
        f (v ∘ some)).choose (f (v ∘ some))) %
      ((g (v ∘ some) + 1) * ((1 + f (v ∘ some) * (g (v ∘ some) + 1)) ^ f (v ∘ some)) + 1) = v none ↔
    prodOneAddSucc (f (v ∘ some)) (g (v ∘ some)) = v none
  rw [← heq]

/-! ## Pairwise Coprimality and Chinese Remainder Theorem over a List -/

lemma coprime_one_add_mul_of_factorial_dvd {S D i j : ℕ}
    (hSD : S.factorial ∣ D) (hi : i < j) (hj : j ≤ S) :
    Nat.Coprime (1 + i * D) (1 + j * D) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hp1 : p ∣ 1 + i * D := hpdvd.trans (Nat.gcd_dvd_left _ _)
  have hp2 : p ∣ 1 + j * D := hpdvd.trans (Nat.gcd_dvd_right _ _)
  have hpdiff : p ∣ (j - i) * D := by
    have hle : 1 + i * D ≤ 1 + j * D := by nlinarith
    have hsub : (1 + j * D) - (1 + i * D) = (j - i) * D := by
      zify [hle, Nat.le_of_lt hi]
      ring
    rw [← hsub]
    exact Nat.dvd_sub hp2 hp1
  have hpD : ¬ p ∣ D := by
    intro hD
    have : p ∣ 1 := (Nat.dvd_add_left (dvd_mul_of_dvd_right hD i)).mp hp1
    exact hp.not_dvd_one this
  have hpji : p ∣ j - i := (hp.dvd_mul.mp hpdiff).resolve_right hpD
  have hji_dvd_S : j - i ∣ S.factorial := Nat.dvd_factorial (by omega) (by omega)
  exact hpD (hpji.trans (hji_dvd_S.trans hSD))

lemma chineseRemainder_list :
    ∀ (l : List (ℕ × ℕ)), l.Pairwise (fun a b => Nat.Coprime a.2 b.2) →
      ∃ X : ℕ, ∀ p ∈ l, X ≡ p.1 [MOD p.2]
  | [], _ => ⟨0, by simp⟩
  | (r, m) :: t, hp => by
    rw [List.pairwise_cons] at hp
    obtain ⟨Xt, hXt⟩ := chineseRemainder_list t hp.2
    have hcop : Nat.Coprime m (t.map Prod.snd).prod := by
      refine Nat.coprime_list_prod_right_iff.mpr ?_
      intro q hq
      rw [List.mem_map] at hq
      rcases hq with ⟨⟨r', m'⟩, hm', rfl⟩
      exact hp.1 (r', m') hm'
    obtain ⟨X, hXm, hXprod⟩ := Nat.chineseRemainder hcop r Xt
    refine ⟨X, fun p hpmem => ?_⟩
    rcases List.mem_cons.mp hpmem with rfl | hpt
    · exact hXm
    · have hdvd : p.2 ∣ (t.map Prod.snd).prod :=
        List.dvd_prod (List.mem_map.mpr ⟨p, hpt, rfl⟩)
      exact (hXprod.of_dvd hdvd).trans (hXt p hpt)

/-! ## Bounded Universal Quantifier Theorem (Davis 1973) -/

lemma eval_mvPoly_abs_le {α : Type} [Fintype α] [DecidableEq α]
    (H : MvPolynomial α ℤ) (val : α → ℕ) (M : ℕ)
    (hM : ∀ i, val i ≤ M) (hM1 : 1 ≤ M) :
    (MvPolynomial.eval (fun i => (val i : ℤ)) H).natAbs ≤
      (∑ s ∈ H.support, (H.coeff s).natAbs) * M ^ H.totalDegree := by
  classical
  rw [MvPolynomial.eval_eq']
  have h1 : (∑ s ∈ H.support, H.coeff s * ∏ i : α, (val i : ℤ) ^ s i).natAbs ≤
      ∑ s ∈ H.support, (H.coeff s * ∏ i : α, (val i : ℤ) ^ s i).natAbs := by
    induction H.support using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
  refine h1.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s hs => ?_
  rw [Int.natAbs_mul]
  refine Nat.mul_le_mul_left _ ?_
  have hprod : (∏ i : α, (val i : ℤ) ^ s i).natAbs = ∏ i : α, val i ^ s i := by
    have hgen : ∀ t : Finset α, (∏ i ∈ t, (val i : ℤ) ^ s i).natAbs = ∏ i ∈ t, val i ^ s i := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Int.natAbs_mul, ih, Int.natAbs_pow,
          Int.natAbs_natCast]
    exact hgen Finset.univ
  rw [hprod]
  calc ∏ i : α, val i ^ s i
      ≤ ∏ i : α, M ^ s i := Finset.prod_le_prod' fun i _ => Nat.pow_le_pow_left (hM i) _
    _ = M ^ (∑ i : α, s i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ M ^ H.totalDegree := by
      refine Nat.pow_le_pow_right hM1 ?_
      rw [MvPolynomial.totalDegree]
      have hsum_eq : (∑ i : α, s i) = s.sum fun _ e => e := by
        rw [Finsupp.sum]
        exact (Finset.sum_subset (Finset.subset_univ s.support) fun i _ hi => by
          simpa using hi).symm
      rw [hsum_eq]
      exact Finset.le_sup (f := fun s => s.sum fun _ e => e) hs

lemma nat_prod_dvd_of_coprime {ι : Type} [DecidableEq ι] {s : Finset ι} {f : ι → ℕ} {a : ℕ}
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ a) : (∏ i ∈ s, f i) ∣ a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have h1 : f x ∣ a := hdvd x (Finset.mem_insert_self x s)
    have h2 : (∏ i ∈ s, f i) ∣ a :=
      ih (fun i hi j hj hne => hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne)
        (fun i hi => hdvd i (Finset.mem_insert_of_mem hi))
    have hc : Nat.Coprime (f x) (∏ i ∈ s, f i) :=
      Nat.coprime_prod_right_iff.mpr fun i hi =>
        hcop x (Finset.mem_insert_self x s) i (Finset.mem_insert_of_mem hi) (fun h => hx (h ▸ hi))
    exact hc.mul_dvd_of_dvd_of_dvd h1 h2

/-- Bounded universal quantifier over a polynomial equation is Diophantine. -/
lemma bounded_forall_poly_dioph {p m : ℕ}
    (H : MvPolynomial (Fin p ⊕ Option (Fin m)) ℤ) :
    Dioph {v : Option (Fin p) → ℕ |
      ∀ i < v none, ∃ x : Fin m → ℕ,
        MvPolynomial.eval (fun idx =>
          match idx with
          | Sum.inl j => (v (some j) : ℤ)
          | Sum.inr none => (i : ℤ)
          | Sum.inr (some j) => (x j : ℤ)) H = 0} := by
  classical
  set C_H : ℕ := ∑ s ∈ H.support, (H.coeff s).natAbs with hCH_def
  set deg : ℕ := H.totalDegree with hdeg_def
  let α := Option (Fin p) ⊕ (Fin 3 ⊕ Fin m)
  let fn_n : (α → ℕ) → ℕ := fun w => w (Sum.inl none)
  let fn_t : (α → ℕ) → ℕ := fun w => w (Sum.inr (Sum.inl 0))
  let fn_d : (α → ℕ) → ℕ := fun w => w (Sum.inr (Sum.inl 1))
  let fn_I : (α → ℕ) → ℕ := fun w => w (Sum.inr (Sum.inl 2))
  let fn_X : Fin m → (α → ℕ) → ℕ := fun j w => w (Sum.inr (Sum.inr j))
  let fn_D : (α → ℕ) → ℕ := fun w => fn_d w + 1
  let fn_M : (α → ℕ) → ℕ := fun w => prodOneAddSucc (fn_n w) (fn_d w)
  let fn_Mval : (α → ℕ) → ℕ := fun w =>
    1 + fn_t w + fn_n w + ∑ j : Fin p, w (Sum.inl (some j))
  let fn_S : (α → ℕ) → ℕ := fun w =>
    fn_t w + 1 + fn_n w + C_H * fn_Mval w ^ deg
  have hfn_n : DiophFn fn_n := proj_dioph _
  have hfn_t : DiophFn fn_t := proj_dioph _
  have hfn_d : DiophFn fn_d := proj_dioph _
  have hfn_I : DiophFn fn_I := proj_dioph _
  have hfn_X : ∀ j, DiophFn (fn_X j) := fun j => proj_dioph _
  have hfn_D : DiophFn fn_D := add_dioph hfn_d (const_dioph 1)
  have hfn_M : DiophFn fn_M := prodOneAddSucc_dioph hfn_n hfn_d
  have hfn_sum : DiophFn (fun w : α → ℕ => ∑ j : Fin p, w (Sum.inl (some j))) := by
    have hgen : ∀ s : Finset (Fin p), DiophFn (fun w : α → ℕ => ∑ j ∈ s, w (Sum.inl (some j))) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        exact (const_dioph (α := α) 0).ext fun _ => by simp
      | insert a s ha ih =>
        have h1 := add_dioph (proj_dioph (α := α) (Sum.inl (some a))) ih
        refine h1.ext fun w => ?_
        simp [Finset.sum_insert ha]
    exact hgen Finset.univ
  have hfn_Mval : DiophFn fn_Mval :=
    add_dioph (add_dioph (add_dioph (const_dioph 1) hfn_t) hfn_n) hfn_sum
  have hfn_S : DiophFn fn_S :=
    add_dioph (add_dioph (add_dioph hfn_t (const_dioph 1)) hfn_n)
      (mul_dioph (const_dioph C_H) (pow_dioph hfn_Mval (const_dioph deg)))
  have hc1 : Dioph {w : α → ℕ | (fn_S w).factorial ∣ fn_D w} :=
    dvd_dioph (factorial_dioph hfn_S) hfn_D
  have hc2a : Dioph {w : α → ℕ | 1 ≤ fn_I w} := le_dioph (const_dioph 1) hfn_I
  have hc2b : Dioph {w : α → ℕ | fn_M w ∣ fn_D w * fn_I w + 1} :=
    dvd_dioph hfn_M (add_dioph (mul_dioph hfn_D hfn_I) (const_dioph 1))
  have hc3 : Dioph {w : α → ℕ | ∀ j : Fin m,
      fn_t w + 1 ≤ fn_X j w ∧
      fn_M w ∣ (fn_t w + 1).factorial * (fn_X j w).choose (fn_t w + 1)} := by
    have hgen : ∀ s : Finset (Fin m), Dioph {w : α → ℕ | ∀ j ∈ s,
        fn_t w + 1 ≤ fn_X j w ∧
        fn_M w ∣ (fn_t w + 1).factorial * (fn_X j w).choose (fn_t w + 1)} := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        have : Dioph {w : α → ℕ | (0 : ℕ) = 0} := eq_dioph (const_dioph 0) (const_dioph 0)
        exact this.ext fun _ => by simp
      | insert a s ha ih =>
        have ha1 : Dioph {w : α → ℕ | fn_t w + 1 ≤ fn_X a w} :=
          le_dioph (add_dioph hfn_t (const_dioph 1)) (hfn_X a)
        have ha2 : Dioph {w : α → ℕ | fn_M w ∣ (fn_t w + 1).factorial * (fn_X a w).choose (fn_t w + 1)} :=
          dvd_dioph hfn_M (mul_dioph (factorial_dioph (add_dioph hfn_t (const_dioph 1)))
            (choose_dioph (hfn_X a) (add_dioph hfn_t (const_dioph 1))))
        exact ((ha1.inter ha2).inter ih).ext fun w => by
          simp only [Set.mem_inter_iff, Finset.mem_insert]
          change ((fn_t w + 1 ≤ fn_X a w ∧ _) ∧ _) ↔ _
          constructor
          · rintro ⟨⟨h1, h2⟩, hs⟩ j (rfl | hj)
            · exact ⟨h1, h2⟩
            · exact hs j hj
          · intro h
            exact ⟨h a (Or.inl rfl), fun j hj => h j (Or.inr hj)⟩
    exact (hgen Finset.univ).ext fun w => by simp
  let H_sub : MvPolynomial α ℤ :=
    MvPolynomial.bind₁ (fun idx =>
      match idx with
      | Sum.inl j => MvPolynomial.X (Sum.inl (some j))
      | Sum.inr none => MvPolynomial.X (Sum.inr (Sum.inl 2)) - 1
      | Sum.inr (some j) => MvPolynomial.X (Sum.inr (Sum.inr j))) H
  have hH_eval : ∀ w : α → ℕ, 1 ≤ fn_I w →
      MvPolynomial.eval (fun i => (w i : ℤ)) H_sub =
      MvPolynomial.eval (fun idx =>
        match idx with
        | Sum.inl j => (w (Sum.inl (some j)) : ℤ)
        | Sum.inr none => ((fn_I w - 1 : ℕ) : ℤ)
        | Sum.inr (some j) => (fn_X j w : ℤ)) H := by
    intro w hI
    rw [mvPoly_eval_bind₁]
    refine congrArg (fun f => MvPolynomial.eval f H) (funext fun idx => ?_)
    cases idx with
    | inl j => simp
    | inr o =>
      cases o with
      | none =>
        simp only [map_sub, MvPolynomial.eval_X, map_one]
        dsimp only [fn_I] at hI ⊢
        omega
      | some j => simp [fn_X]
  have hc4 : Dioph {w : α → ℕ | fn_M w ∣ (mvPolynomialToPoly H_sub w).natAbs} :=
    dvd_dioph hfn_M (abs_poly_dioph (mvPolynomialToPoly H_sub))
  have hall : Dioph {w : α → ℕ |
      (fn_S w).factorial ∣ fn_D w ∧
      1 ≤ fn_I w ∧
      fn_M w ∣ fn_D w * fn_I w + 1 ∧
      (∀ j : Fin m, fn_t w + 1 ≤ fn_X j w ∧
        fn_M w ∣ (fn_t w + 1).factorial * (fn_X j w).choose (fn_t w + 1)) ∧
      fn_M w ∣ (mvPolynomialToPoly H_sub w).natAbs} :=
    (hc1.inter (hc2a.inter (hc2b.inter (hc3.inter hc4)))).ext fun _ => by simp
  refine (ex_dioph hall).ext fun v => ?_
  change (∃ u, _) ↔ _
  constructor
  · rintro ⟨u, hSD, hI1, hMDI, hX, hMH⟩ i hi
    set w := Sum.elim v u with hw_def
    have hD_pos : 0 < fn_D w := by dsimp only [fn_D]; omega
    have hki_dvd_M : 1 + (i + 1) * fn_D w ∣ fn_M w := by
      exact Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨by omega, by exact hi⟩)
    have hmod_gt1 : 1 < 1 + (i + 1) * fn_D w := by nlinarith
    obtain ⟨q, hq_prime, hq_dvd⟩ := Nat.exists_prime_and_dvd (by omega : 1 + (i + 1) * fn_D w ≠ 1)
    have hq_gt_S : fn_S w < q := by
      by_contra hle
      push Not at hle
      have hq_dvd_Sfac : q ∣ (fn_S w).factorial := Nat.dvd_factorial hq_prime.pos hle
      have hq_dvd_D : q ∣ fn_D w := hq_dvd_Sfac.trans hSD
      have hq_dvd_1 : q ∣ 1 := (Nat.dvd_add_left (dvd_mul_of_dvd_right hq_dvd_D (i + 1))).mp hq_dvd
      exact hq_prime.not_dvd_one hq_dvd_1
    have hq_dvd_M : q ∣ fn_M w := hq_dvd.trans hki_dvd_M
    have hx_ex : ∀ j : Fin m, ∃ xj ≤ fn_t w, fn_X j w ≡ xj [MOD q] := by
      intro j
      obtain ⟨hXge, hXdvd⟩ := hX j
      have hqdvd_desc : q ∣ (fn_X j w).descFactorial (fn_t w + 1) := by
        rw [← descFactorial_eq_mul_choose]
        exact hq_dvd_M.trans hXdvd
      have hdesc_prod : ∀ r a : ℕ, r ≤ a →
          a.descFactorial r = ∏ s ∈ Finset.range r, (a - s) := by
        intro r
        induction r with
        | zero => intro _ _; simp
        | succ r' ih =>
          intro a ha
          rw [Nat.descFactorial_succ, Finset.prod_range_succ, mul_comm, ih a (by omega)]
      rw [hdesc_prod (fn_t w + 1) (fn_X j w) hXge] at hqdvd_desc
      have hprime_dvd := (Prime.dvd_finsetProd_iff hq_prime.prime _).mp hqdvd_desc
      rcases hprime_dvd with ⟨s, hs, hqsub⟩
      simp only [Finset.mem_range] at hs
      refine ⟨s, by omega, ?_⟩
      exact ((Nat.modEq_iff_dvd' (by omega : s ≤ fn_X j w)).mpr hqsub).symm
    choose x hx_le hx_mod using hx_ex
    refine ⟨x, ?_⟩
    have hI_mod : fn_I w - 1 ≡ i [MOD q] := by
      have h1 : q ∣ fn_D w * fn_I w + 1 := hq_dvd_M.trans hMDI
      have h2 : (q : ℤ) ∣ ((fn_D w : ℤ) * (fn_I w : ℤ) + 1) - (1 + ((i : ℤ) + 1) * (fn_D w : ℤ)) :=
        dvd_sub (by exact_mod_cast h1) (by exact_mod_cast hq_dvd)
      have h3 : (q : ℤ) ∣ (fn_D w : ℤ) * ((fn_I w : ℤ) - 1 - (i : ℤ)) := by
        convert h2 using 1; ring
      have hq_not_D : ¬ (q : ℤ) ∣ (fn_D w : ℤ) := by
        intro hqD
        have hqD' : q ∣ fn_D w := Int.natCast_dvd_natCast.mp hqD
        have : q ∣ 1 := (Nat.dvd_add_left (dvd_mul_of_dvd_right hqD' (i + 1))).mp hq_dvd
        exact hq_prime.not_dvd_one this
      have h4 : (q : ℤ) ∣ ((fn_I w - 1 : ℕ) : ℤ) - (i : ℤ) := by
        have hprimeZ : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq_prime
        have h5 := (hprimeZ.dvd_or_dvd h3).resolve_left hq_not_D
        have hcastI : ((fn_I w - 1 : ℕ) : ℤ) = (fn_I w : ℤ) - 1 := by omega
        rw [hcastI]
        exact h5
      exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (by simpa [sub_eq_add_neg] using h4.neg_right))
    let val1 : Fin p ⊕ Option (Fin m) → ℤ := fun idx =>
      match idx with
      | Sum.inl j => (v (some j) : ℤ)
      | Sum.inr none => ((fn_I w - 1 : ℕ) : ℤ)
      | Sum.inr (some j) => (fn_X j w : ℤ)
    let val2 : Fin p ⊕ Option (Fin m) → ℤ := fun idx =>
      match idx with
      | Sum.inl j => (v (some j) : ℤ)
      | Sum.inr none => (i : ℤ)
      | Sum.inr (some j) => (x j : ℤ)
    have hval_mod : ∀ idx, (q : ℤ) ∣ (val1 idx - val2 idx) := by
      intro idx
      cases idx with
      | inl j => simp [val1, val2]
      | inr o =>
        cases o with
        | none =>
          have h := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hI_mod)
          simpa [val1, val2, sub_eq_add_neg] using h.neg_right
        | some j =>
          have h := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr (hx_mod j))
          simpa [val1, val2, sub_eq_add_neg] using h.neg_right
    have heval_dvd : (q : ℤ) ∣ MvPolynomial.eval val1 H - MvPolynomial.eval val2 H :=
      mvPoly_eval_sub_dvd (q : ℤ) val1 val2 hval_mod H
    have hq_dvd_val1 : (q : ℤ) ∣ MvPolynomial.eval val1 H := by
      have h1 : q ∣ (mvPolynomialToPoly H_sub w).natAbs := hq_dvd_M.trans hMH
      have h2 : (q : ℤ) ∣ mvPolynomialToPoly H_sub w := Int.natCast_dvd.mpr h1
      rw [mvPolynomialToPoly_apply, hH_eval w hI1] at h2
      exact h2
    have hq_dvd_val2 : (q : ℤ) ∣ MvPolynomial.eval val2 H := by
      have := dvd_sub hq_dvd_val1 heval_dvd
      simpa using this
    have hq_dvd_abs : q ∣ (MvPolynomial.eval val2 H).natAbs := Int.natCast_dvd.mp hq_dvd_val2
    have habs_lt : (MvPolynomial.eval val2 H).natAbs < q := by
      let val2_nat : Fin p ⊕ Option (Fin m) → ℕ := fun idx =>
        match idx with
        | Sum.inl j => v (some j)
        | Sum.inr none => i
        | Sum.inr (some j) => x j
      have hle_Mval : ∀ idx, val2_nat idx ≤ fn_Mval w := by
        intro idx
        cases idx with
        | inl j =>
          have hj : v (some j) ≤ ∑ k : Fin p, v (some k) :=
            Finset.single_le_sum (f := fun k : Fin p => v (some k)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          dsimp only [fn_Mval, val2_nat]
          rw [hw_def]
          simp only [Sum.elim_inl]
          omega
        | inr o =>
          cases o with
          | none =>
            dsimp only [fn_Mval, fn_n, val2_nat]
            rw [hw_def]
            simp only [Sum.elim_inl]
            omega
          | some j =>
            have hxj := hx_le j
            dsimp only [fn_Mval, val2_nat]
            omega
      have hbound := eval_mvPoly_abs_le H val2_nat (fn_Mval w) hle_Mval (by dsimp only [fn_Mval]; omega)
      have hval2_eq : (fun idx => (val2_nat idx : ℤ)) = val2 := by
        ext idx; cases idx with | inl j => rfl | inr o => cases o <;> rfl
      rw [hval2_eq, ← hCH_def, ← hdeg_def] at hbound
      have hleS : C_H * fn_Mval w ^ deg ≤ fn_S w := by dsimp only [fn_S]; omega
      omega
    exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hq_dvd_abs habs_lt)
  · intro hall_i
    have hex_i : ∀ i : Fin (v none), ∃ x : Fin m → ℕ,
        MvPolynomial.eval (fun idx =>
          match idx with
          | Sum.inl j => (v (some j) : ℤ)
          | Sum.inr none => (i.val : ℤ)
          | Sum.inr (some j) => (x j : ℤ)) H = 0 :=
      fun i => hall_i i.val i.isLt
    choose xsol hxsol using hex_i
    let t : ℕ := ∑ i : Fin (v none), ∑ j : Fin m, xsol i j
    have hxsol_le : ∀ i : Fin (v none), ∀ j : Fin m, xsol i j ≤ t := fun i j => by
      calc xsol i j ≤ ∑ j' : Fin m, xsol i j' :=
            Finset.single_le_sum (f := fun j' : Fin m => xsol i j') (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        _ ≤ t :=
            Finset.single_le_sum (f := fun i' : Fin (v none) => ∑ j' : Fin m, xsol i' j')
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    let Mval : ℕ := 1 + t + v none + ∑ j : Fin p, v (some j)
    let S : ℕ := t + 1 + v none + C_H * Mval ^ deg
    let D : ℕ := S.factorial
    have hD_pos : 0 < D := Nat.factorial_pos S
    let d : ℕ := D - 1
    have hd_succ : d + 1 = D := Nat.sub_add_cancel hD_pos
    let M : ℕ := prodOneAddSucc (v none) d
    have hM_pos : 0 < M := Finset.prod_pos fun k _ => by omega
    have hcop_pair : ∀ i j : ℕ, i < j → j < v none →
        Nat.Coprime (1 + (i + 1) * D) (1 + (j + 1) * D) := fun i j hij hj =>
      coprime_one_add_mul_of_factorial_dvd (dvd_refl D) (by omega) (by dsimp only [S]; omega)
    have hcop_DM : Nat.Coprime D M := by
      unfold M prodOneAddSucc
      rw [hd_succ]
      refine Nat.coprime_prod_right_iff.mpr fun k _ => ?_
      rw [Nat.coprime_comm]
      simp
    have hI_ex : ∃ I : ℕ, 1 ≤ I ∧ M ∣ D * I + 1 := by
      set r := Nat.gcdA D M with hr_def
      have hbez := Nat.gcd_eq_gcd_ab D M
      rw [hcop_DM.gcd_eq_one, Nat.cast_one] at hbez
      set q := (r.natAbs + 1) * M with hq_def
      have hI_pos : 0 < -r + (q : ℤ) := by
        have h1 : (1 : ℤ) ≤ M := by omega
        have h2 : (r.natAbs : ℤ) < (q : ℤ) := by
          rw [hq_def]; push_cast
          have h0 : (0 : ℤ) ≤ (r.natAbs : ℤ) := Int.natCast_nonneg _
          nlinarith
        have h3 : -(r.natAbs : ℤ) ≤ -r := by
          have : r ≤ (r.natAbs : ℤ) := Int.le_natAbs
          linarith
        linarith
      refine ⟨(-r + (q : ℤ)).toNat, by omega, ?_⟩
      have hcast : (((-r + (q : ℤ)).toNat : ℕ) : ℤ) = -r + (q : ℤ) := Int.toNat_of_nonneg (by omega)
      have hdvdZ : (M : ℤ) ∣ (D : ℤ) * (((-r + (q : ℤ)).toNat : ℕ) : ℤ) + 1 := by
        rw [hcast]
        have hstep : (D : ℤ) * (-r + (q : ℤ)) + 1 =
            (M : ℤ) * ((D : ℤ) * ((r.natAbs : ℤ) + 1) + Nat.gcdB D M) := by
          rw [← hr_def] at hbez
          rw [hq_def]
          push_cast
          linarith
        rw [hstep]
        exact dvd_mul_right _ _
      exact_mod_cast hdvdZ
    obtain ⟨I, hI1, hMDI⟩ := hI_ex
    have hX_ex : ∀ j : Fin m, ∃ Xj : ℕ, t + 1 ≤ Xj ∧
        ∀ i : Fin (v none), Xj ≡ xsol i j [MOD 1 + (i.val + 1) * D] := by
      intro j
      let l : List (ℕ × ℕ) := (List.finRange (v none)).map fun i => (xsol i j, 1 + (i.val + 1) * D)
      have hpw : l.Pairwise (fun a b => Nat.Coprime a.2 b.2) := by
        dsimp only [l]
        rw [List.pairwise_map]
        have hfr : (List.finRange (v none)).Pairwise (fun a b => a.val < b.val) :=
          (List.pairwise_lt_finRange (v none)).imp fun h => h
        exact hfr.imp fun {a b} hab => hcop_pair a.val b.val hab b.isLt
      obtain ⟨X0, hX0⟩ := chineseRemainder_list l hpw
      refine ⟨X0 + (t + 1) * M, by nlinarith, fun i => ?_⟩
      have hmem : (xsol i j, 1 + (i.val + 1) * D) ∈ l :=
        List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
      have hmod0 : X0 ≡ xsol i j [MOD 1 + (i.val + 1) * D] := hX0 _ hmem
      have hdvdM : 1 + (i.val + 1) * D ∣ M := by
        unfold M prodOneAddSucc
        rw [hd_succ]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨by omega, i.isLt⟩)
      have hmul0 : (t + 1) * M ≡ 0 [MOD 1 + (i.val + 1) * D] :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hdvdM _)
      simpa using hmod0.add hmul0
    choose X hXge hXmod using hX_ex
    let u : Fin 3 ⊕ Fin m → ℕ := Sum.elim ![t, d, I] X
    refine ⟨u, ?_, hI1, ?_, ?_, ?_⟩
    · change S.factorial ∣ d + 1
      rw [hd_succ]
    · change M ∣ (d + 1) * I + 1
      rw [hd_succ]; exact hMDI
    · intro j
      refine ⟨hXge j, ?_⟩
      change M ∣ (t + 1).factorial * (X j).choose (t + 1)
      rw [descFactorial_eq_mul_choose]
      have hdesc_prod : ∀ r a : ℕ, r ≤ a →
          a.descFactorial r = ∏ s ∈ Finset.range r, (a - s) := by
        intro r
        induction r with
        | zero => intro _ _; simp
        | succ r' ih =>
          intro a ha
          rw [Nat.descFactorial_succ, Finset.prod_range_succ, mul_comm, ih a (by omega)]
      rw [hdesc_prod (t + 1) (X j) (hXge j)]
      unfold M prodOneAddSucc
      rw [hd_succ]
      refine nat_prod_dvd_of_coprime ?_ ?_
      · intro k1 hk1 k2 hk2 hne
        simp only [Finset.mem_Icc] at hk1 hk2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact coprime_one_add_mul_of_factorial_dvd (dvd_refl D) hlt (by dsimp only [S]; omega)
        · exact (coprime_one_add_mul_of_factorial_dvd (dvd_refl D) hgt (by dsimp only [S]; omega)).symm
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        let i : Fin (v none) := ⟨k - 1, by omega⟩
        have hki : i.val + 1 = k := by dsimp only [i]; omega
        have hmod := hXmod j i
        rw [hki] at hmod
        have hle_x : xsol i j ≤ X j := (hxsol_le i j).trans (by have := hXge j; omega)
        have hdvd_sub : 1 + k * D ∣ X j - xsol i j := (Nat.modEq_iff_dvd' hle_x).mp hmod.symm
        exact hdvd_sub.trans (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by have := hxsol_le i j; omega)))
    · change M ∣ (mvPolynomialToPoly H_sub (Sum.elim v u)).natAbs
      rw [mvPolynomialToPoly_apply, hH_eval (Sum.elim v u) hI1]
      unfold M prodOneAddSucc
      rw [hd_succ]
      refine nat_prod_dvd_of_coprime ?_ ?_
      · intro k1 hk1 k2 hk2 hne
        simp only [Finset.mem_Icc] at hk1 hk2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact coprime_one_add_mul_of_factorial_dvd (dvd_refl D) hlt (by dsimp only [S]; omega)
        · exact (coprime_one_add_mul_of_factorial_dvd (dvd_refl D) hgt (by dsimp only [S]; omega)).symm
      · intro k hk
        rw [← Int.natCast_dvd]
        simp only [Finset.mem_Icc] at hk
        push_cast
        let i : Fin (v none) := ⟨k - 1, by omega⟩
        have hki : i.val + 1 = k := by dsimp only [i]; omega
        have hI_mod_k : (1 + (k : ℤ) * (D : ℤ)) ∣ (((I - 1 : ℕ) : ℤ) - (i.val : ℤ)) := by
          have hk_dvd_M : 1 + k * D ∣ M := by
            unfold M prodOneAddSucc; rw [hd_succ]
            exact Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr hk)
          have h1 : 1 + k * D ∣ D * I + 1 := hk_dvd_M.trans hMDI
          have h2 : (1 + (k : ℤ) * (D : ℤ)) ∣ ((D : ℤ) * (I : ℤ) + 1) - (1 + (k : ℤ) * (D : ℤ)) :=
            dvd_sub (by exact_mod_cast h1) dvd_rfl
          have h3 : (1 + (k : ℤ) * (D : ℤ)) ∣ (D : ℤ) * (((I - 1 : ℕ) : ℤ) - (i.val : ℤ)) := by
            convert h2 using 1
            have hk_eq : (k : ℤ) = (i.val : ℤ) + 1 := by exact_mod_cast hki.symm
            have hI_eq : ((I - 1 : ℕ) : ℤ) = (I : ℤ) - 1 := by omega
            rw [hk_eq, hI_eq]; ring
          have hcop : IsCoprime (1 + (k : ℤ) * (D : ℤ)) (D : ℤ) := by
            have hnat : Nat.Coprime (1 + k * D) D := by simp
            exact_mod_cast hnat.isCoprime
          exact hcop.dvd_of_dvd_mul_left h3
        let val1 : Fin p ⊕ Option (Fin m) → ℤ := fun idx =>
          match idx with
          | Sum.inl j => (v (some j) : ℤ)
          | Sum.inr none => ((I - 1 : ℕ) : ℤ)
          | Sum.inr (some j) => (X j : ℤ)
        let val2 : Fin p ⊕ Option (Fin m) → ℤ := fun idx =>
          match idx with
          | Sum.inl j => (v (some j) : ℤ)
          | Sum.inr none => (i.val : ℤ)
          | Sum.inr (some j) => (xsol i j : ℤ)
        have hval_mod : ∀ idx, (1 + (k : ℤ) * (D : ℤ)) ∣ (val1 idx - val2 idx) := by
          intro idx
          cases idx with
          | inl j => simp [val1, val2]
          | inr o =>
            cases o with
            | none => exact hI_mod_k
            | some j =>
              have hmod := hXmod j i
              rw [hki] at hmod
              have h := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod)
              simpa [val1, val2, sub_eq_add_neg] using h.neg_right
        have heval_dvd : (1 + (k : ℤ) * (D : ℤ)) ∣
            MvPolynomial.eval val1 H - MvPolynomial.eval val2 H :=
          mvPoly_eval_sub_dvd _ val1 val2 hval_mod H
        have hzero : MvPolynomial.eval val2 H = 0 := hxsol i
        rw [hzero, sub_zero] at heval_dvd
        exact heval_dvd

/-! ## Gödel's β-function & Closure of `DiophFn` under `Nat.Primrec` -/

lemma godel_beta_exists (seq : ℕ → ℕ) (n : ℕ) :
    ∃ c d : ℕ, ∀ i ≤ n, c % (1 + (i + 1) * d) = seq i := by
  let M := ∑ i ∈ Finset.range (n + 1), seq i
  let S := max n M + 1
  let d := S.factorial
  let l : List (ℕ × ℕ) := (List.finRange (n + 1)).map fun i => (seq i.val, 1 + (i.val + 1) * d)
  have hpw : l.Pairwise (fun a b => Nat.Coprime a.2 b.2) := by
    dsimp only [l]
    rw [List.pairwise_map]
    have hfr : (List.finRange (n + 1)).Pairwise (fun a b => a.val < b.val) :=
      (List.pairwise_lt_finRange (n + 1)).imp fun h => h
    exact hfr.imp fun {a b} hab =>
      coprime_one_add_mul_of_factorial_dvd (dvd_refl d) (by omega) (by dsimp only [S]; omega)
  obtain ⟨c, hc⟩ := chineseRemainder_list l hpw
  refine ⟨c, d, fun i hi => ?_⟩
  have hmem : (seq i, 1 + (i + 1) * d) ∈ l :=
    List.mem_map.mpr ⟨⟨i, by omega⟩, List.mem_finRange _, rfl⟩
  have hmod := hc _ hmem
  have hlt : seq i < 1 + (i + 1) * d := by
    have h1 : seq i ≤ M :=
      Finset.single_le_sum (f := seq) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    have h2 : S ≤ d := Nat.self_le_factorial S
    have h3 : S ≤ (i + 1) * d := by nlinarith
    dsimp only [S] at h3
    omega
  rw [Nat.ModEq, Nat.mod_eq_of_lt hlt] at hmod
  exact hmod

lemma diophFn_reindex {α β : Type} {f : (α → ℕ) → ℕ} (φ : α → β) (hf : DiophFn f) :
    DiophFn (fun w : β → ℕ => f (w ∘ φ)) := by
  have hr := reindex_dioph (Option β) (Option.map φ) hf
  refine hr.ext fun w => ?_
  change f (fun a => w (some (φ a))) = w none ↔ f (w ∘ some ∘ φ) = w none
  rfl

lemma diophFn_comp_unary {α : Type} {f : ℕ → ℕ} {g : (α → ℕ) → ℕ}
    (hf : DiophFn (fun v : Fin 1 → ℕ => f (v 0))) (hg : DiophFn g) :
    DiophFn (fun v : α → ℕ => f (g v)) := by
  have h1 : Dioph {w : Option (Option α) → ℕ | g (fun a => w (some (some a))) = w none} := by
    have hr := reindex_dioph (Option (Option α))
      (fun x : Option α => match x with | none => none | some a => some (some a)) hg
    exact hr.ext fun _ => Iff.rfl
  have h2 : Dioph {w : Option (Option α) → ℕ | f (w none) = w (some none)} := by
    have hr := reindex_dioph (Option (Option α))
      (fun x : Option (Fin 1) => match x with | none => some none | some _ => none) hf
    exact hr.ext fun _ => Iff.rfl
  refine (ex1_dioph (h1.inter h2)).ext fun v => ?_
  change (∃ t, g (fun a => v (some a)) = t ∧ f t = v none) ↔ f (g (v ∘ some)) = v none
  constructor
  · rintro ⟨t, ht, hft⟩
    rw [← ht] at hft
    exact hft
  · intro hv
    exact ⟨g (v ∘ some), rfl, hv⟩

/-- `Nat.pair` is Diophantine as a binary function. -/
lemma pair_dioph {α : Type} {f g : (α → ℕ) → ℕ}
    (hf : DiophFn f) (hg : DiophFn g) : DiophFn fun v => Nat.pair (f v) (g v) := by
  have hfs : DiophFn (fun v : Option α → ℕ => f (v ∘ some)) := diophFn_reindex some hf
  have hgs : DiophFn (fun v : Option α → ℕ => g (v ∘ some)) := diophFn_reindex some hg
  have h1 : Dioph {v : Option α → ℕ |
      f (v ∘ some) < g (v ∘ some) ∧ g (v ∘ some) * g (v ∘ some) + f (v ∘ some) = v none} :=
    (lt_dioph hfs hgs).inter
      (eq_dioph (add_dioph (mul_dioph hgs hgs) hfs) (proj_dioph none))
  have h2 : Dioph {v : Option α → ℕ |
      g (v ∘ some) ≤ f (v ∘ some) ∧
        f (v ∘ some) * f (v ∘ some) + f (v ∘ some) + g (v ∘ some) = v none} :=
    (le_dioph hgs hfs).inter
      (eq_dioph (add_dioph (add_dioph (mul_dioph hfs hfs) hfs) hgs) (proj_dioph none))
  refine (h1.union h2).ext fun v => ?_
  change (f (v ∘ some) < g (v ∘ some) ∧ g (v ∘ some) * g (v ∘ some) + f (v ∘ some) = v none ∨
      g (v ∘ some) ≤ f (v ∘ some) ∧ f (v ∘ some) * f (v ∘ some) + f (v ∘ some) + g (v ∘ some) = v none) ↔
    Nat.pair (f (v ∘ some)) (g (v ∘ some)) = v none
  rw [Nat.pair]
  split_ifs with hlt
  · constructor
    · rintro (⟨_, heq⟩ | ⟨hle, _⟩)
      · exact heq
      · omega
    · intro heq; exact Or.inl ⟨hlt, heq⟩
  · constructor
    · rintro (⟨hlt', _⟩ | ⟨_, heq⟩)
      · omega
      · exact heq
    · intro heq; exact Or.inr ⟨by omega, heq⟩

lemma unpair_left_dioph : DiophFn (fun v : Fin 1 → ℕ => (Nat.unpair (v 0)).1) := by
  have h : Dioph {w : Option (Option (Fin 1)) → ℕ |
      w (some (some 0)) = Nat.pair (w (some none)) (w none)} :=
    eq_dioph (proj_dioph (some (some 0)))
      (pair_dioph (proj_dioph (some none)) (proj_dioph none))
  refine (ex1_dioph h).ext fun v => ?_
  change (∃ b, v (some 0) = Nat.pair (v none) b) ↔ (Nat.unpair (v (some 0))).1 = v none
  constructor
  · rintro ⟨b, hb⟩
    have := congrArg (fun n => (Nat.unpair n).1) hb
    simpa [Nat.unpair_pair] using this
  · intro hv
    refine ⟨(Nat.unpair (v (some 0))).2, ?_⟩
    rw [← hv, Nat.pair_unpair]

lemma unpair_right_dioph : DiophFn (fun v : Fin 1 → ℕ => (Nat.unpair (v 0)).2) := by
  have h : Dioph {w : Option (Option (Fin 1)) → ℕ |
      w (some (some 0)) = Nat.pair (w none) (w (some none))} :=
    eq_dioph (proj_dioph (some (some 0)))
      (pair_dioph (proj_dioph none) (proj_dioph (some none)))
  refine (ex1_dioph h).ext fun v => ?_
  change (∃ a, v (some 0) = Nat.pair a (v none)) ↔ (Nat.unpair (v (some 0))).2 = v none
  constructor
  · rintro ⟨a, ha⟩
    have := congrArg (fun n => (Nat.unpair n).2) ha
    simpa [Nat.unpair_pair] using this
  · intro hv
    refine ⟨(Nat.unpair (v (some 0))).1, ?_⟩
    rw [← hv, Nat.pair_unpair]

lemma nat_primrec_diophFn {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    DiophFn (fun v : Fin 1 → ℕ => f (v 0)) := by
  induction hf with
  | zero => exact (const_dioph 0).ext fun _ => Iff.rfl
  | succ => exact add_dioph (proj_dioph 0) (const_dioph 1)
  | left => exact unpair_left_dioph
  | right => exact unpair_right_dioph
  | pair _ _ ihf ihg => exact pair_dioph ihf ihg
  | comp _ _ ihf ihg => exact diophFn_comp_unary ihf ihg
  | @prec f g _ _ ihf ihg =>
    have hstep : Dioph {w : Fin 4 → ℕ |
        w 1 % (1 + (w 3 + 2) * w 2) =
        g (Nat.pair (w 0) (Nat.pair (w 3) (w 1 % (1 + (w 3 + 1) * w 2))))} := by
      have hlhs : DiophFn (fun w : Fin 4 → ℕ => w 1 % (1 + (w 3 + 2) * w 2)) :=
        mod_dioph (proj_dioph 1)
          (add_dioph (const_dioph 1) (mul_dioph (add_dioph (proj_dioph 3) (const_dioph 2)) (proj_dioph 2)))
      have harg : DiophFn (fun w : Fin 4 → ℕ =>
          Nat.pair (w 0) (Nat.pair (w 3) (w 1 % (1 + (w 3 + 1) * w 2)))) :=
        pair_dioph (proj_dioph 0)
          (pair_dioph (proj_dioph 3)
            (mod_dioph (proj_dioph 1)
              (add_dioph (const_dioph 1) (mul_dioph (add_dioph (proj_dioph 3) (const_dioph 1)) (proj_dioph 2)))))
      exact eq_dioph hlhs (diophFn_comp_unary ihg harg)
    obtain ⟨m, H0, hH0⟩ := dioph_exists_fin_mvPolynomial hstep
    let ren : Fin 4 ⊕ Fin m → Fin 3 ⊕ Option (Fin m) := fun idx =>
      match idx with
      | Sum.inl 0 => Sum.inl 0
      | Sum.inl 1 => Sum.inl 1
      | Sum.inl 2 => Sum.inl 2
      | Sum.inl 3 => Sum.inr none
      | Sum.inr j => Sum.inr (some j)
    let H : MvPolynomial (Fin 3 ⊕ Option (Fin m)) ℤ := MvPolynomial.rename ren H0
    have hforall : Dioph {u : Option (Fin 3) → ℕ |
        ∀ i < u none,
          u (some 1) % (1 + (i + 2) * u (some 2)) =
          g (Nat.pair (u (some 0)) (Nat.pair i (u (some 1) % (1 + (i + 1) * u (some 2)))))} := by
      refine (bounded_forall_poly_dioph H).ext fun u => ?_
      change (∀ i < u none, _) ↔ (∀ i < u none, _)
      refine forall₂_congr fun i _ => ?_
      let w : Fin 4 → ℕ := fun idx =>
        match idx with
        | 0 => u (some 0)
        | 1 => u (some 1)
        | 2 => u (some 2)
        | 3 => i
      have hw := hH0 w
      change (u (some 1) % (1 + (i + 2) * u (some 2)) =
          g (Nat.pair (u (some 0)) (Nat.pair i (u (some 1) % (1 + (i + 1) * u (some 2)))))) ↔ _ at hw
      rw [hw]
      refine exists_congr fun x => ?_
      dsimp only [H]
      rw [MvPolynomial.eval_rename]
      suffices h : MvPolynomial.eval _ H0 = MvPolynomial.eval _ H0 by rw [h]
      refine congrArg (fun f => MvPolynomial.eval f H0) (funext fun idx => ?_)
      cases idx with
      | inl j => fin_cases j <;> rfl
      | inr j => rfl
    let α := Option (Fin 1) ⊕ Fin 4
    have hp1 : Dioph {w : α → ℕ | w (Sum.inl (some 0)) = Nat.pair (w (Sum.inr 0)) (w (Sum.inr 1))} :=
      eq_dioph (proj_dioph (Sum.inl (some 0))) (pair_dioph (proj_dioph (Sum.inr 0)) (proj_dioph (Sum.inr 1)))
    have hp2 : Dioph {w : α → ℕ | w (Sum.inr 2) % (1 + w (Sum.inr 3)) = f (w (Sum.inr 0))} :=
      eq_dioph
        (mod_dioph (proj_dioph (Sum.inr 2)) (add_dioph (const_dioph 1) (proj_dioph (Sum.inr 3))))
        (diophFn_comp_unary ihf (proj_dioph (Sum.inr 0)))
    have hp3 : Dioph {w : α → ℕ | w (Sum.inr 2) % (1 + (w (Sum.inr 1) + 1) * w (Sum.inr 3)) = w (Sum.inl none)} :=
      eq_dioph
        (mod_dioph (proj_dioph (Sum.inr 2))
          (add_dioph (const_dioph 1) (mul_dioph (add_dioph (proj_dioph (Sum.inr 1)) (const_dioph 1)) (proj_dioph (Sum.inr 3)))))
        (proj_dioph (Sum.inl none))
    have hp4 : Dioph {w : α → ℕ |
        ∀ i < w (Sum.inr 1),
          w (Sum.inr 2) % (1 + (i + 2) * w (Sum.inr 3)) =
          g (Nat.pair (w (Sum.inr 0)) (Nat.pair i (w (Sum.inr 2) % (1 + (i + 1) * w (Sum.inr 3)))))} := by
      let φ : Option (Fin 3) → α := fun idx =>
        match idx with
        | none => Sum.inr 1
        | some 0 => Sum.inr 0
        | some 1 => Sum.inr 2
        | some 2 => Sum.inr 3
      exact (reindex_dioph α φ hforall).ext fun _ => Iff.rfl
    refine (ex_dioph (hp1.inter (hp2.inter (hp3.inter hp4)))).ext fun v => ?_
    let seq : ℕ → ℕ → ℕ := fun z n => Nat.rec (f z) (fun y IH => g (Nat.pair z (Nat.pair y IH))) n
    change (∃ t : Fin 4 → ℕ,
      v (some 0) = Nat.pair (t 0) (t 1) ∧
      t 2 % (1 + t 3) = f (t 0) ∧
      t 2 % (1 + (t 1 + 1) * t 3) = v none ∧
      ∀ i < t 1, t 2 % (1 + (i + 2) * t 3) =
        g (Nat.pair (t 0) (Nat.pair i (t 2 % (1 + (i + 1) * t 3))))) ↔
      seq (Nat.unpair (v (some 0))).1 (Nat.unpair (v (some 0))).2 = v none
    constructor
    · rintro ⟨t, hpair, h0, hn, hrec⟩
      have hunp : Nat.unpair (v (some 0)) = (t 0, t 1) := by
        rw [hpair, Nat.unpair_pair]
      rw [hunp]
      have hind : ∀ i ≤ t 1, t 2 % (1 + (i + 1) * t 3) = seq (t 0) i := by
        intro i hi
        induction i with
        | zero => simpa [seq] using h0
        | succ j ih =>
          have hstep_j := hrec j (by omega)
          rw [ih (by omega)] at hstep_j
          simpa [seq] using hstep_j
      rw [← hn]
      exact (hind (t 1) le_rfl).symm
    · intro hv
      set z := (Nat.unpair (v (some 0))).1
      set n := (Nat.unpair (v (some 0))).2
      obtain ⟨c, d, hcd⟩ := godel_beta_exists (seq z) n
      let t : Fin 4 → ℕ := fun idx =>
        match idx with
        | 0 => z
        | 1 => n
        | 2 => c
        | 3 => d
      refine ⟨t, ?_, ?_, ?_, ?_⟩
      · simp [t, z, n, Nat.pair_unpair]
      · simpa [t, seq] using hcd 0 (Nat.zero_le n)
      · rw [← hv]; simpa [t] using hcd n le_rfl
      · intro i hi
        change i < n at hi
        have h1 := hcd i (by omega)
        have h2 := hcd (i + 1) (by omega)
        simpa [t, seq, h1] using h2

/-! ## Main Export of Module 1 -/

/-- Every primitive recursive function's graph `(x, y) ↦ (y = f x)` is represented via the
injective polynomial code `pairCode x y = (x + y)^2 + 3*x + y` by a finite-variable
`MvPolynomial (Fin (ν + 1)) ℤ`. -/
theorem primrec_exists_mvPolynomial {f : ℕ → ℕ} (hf : Nat.Primrec f) :
    ∃ ν : ℕ, ∃ P : MvPolynomial (Fin (ν + 1)) ℤ,
      ∀ x y : ℕ, y = f x ↔
        ∃ z : Fin ν → ℕ,
          MvPolynomial.eval (Fin.cons (pairCode x y : ℤ) (fun i => (z i : ℤ))) P = 0 := by
  have hfn : DiophFn (fun v : Fin 1 → ℕ => f (v 0)) := nat_primrec_diophFn hf
  have hS : Dioph {v : Fin 1 → ℕ | ∃ x y : ℕ, v 0 = pairCode x y ∧ y = f x} := by
    let α := Fin 1 ⊕ Fin 2
    have hc1 : Dioph {w : α → ℕ |
        w (Sum.inl 0) = (w (Sum.inr 0) + w (Sum.inr 1)) ^ 2 + 3 * w (Sum.inr 0) + w (Sum.inr 1)} :=
      eq_dioph (proj_dioph (Sum.inl 0))
        (add_dioph
          (add_dioph
            (pow_dioph (add_dioph (proj_dioph (Sum.inr 0)) (proj_dioph (Sum.inr 1))) (const_dioph 2))
            (mul_dioph (const_dioph 3) (proj_dioph (Sum.inr 0))))
          (proj_dioph (Sum.inr 1)))
    have hc2 : Dioph {w : α → ℕ | w (Sum.inr 1) = f (w (Sum.inr 0))} :=
      eq_dioph (proj_dioph (Sum.inr 1)) (diophFn_comp_unary hfn (proj_dioph (Sum.inr 0)))
    refine (ex_dioph (hc1.inter hc2)).ext fun v => ?_
    change (∃ t : Fin 2 → ℕ,
        v 0 = (t 0 + t 1) ^ 2 + 3 * t 0 + t 1 ∧ t 1 = f (t 0)) ↔
      (∃ x y : ℕ, v 0 = pairCode x y ∧ y = f x)
    constructor
    · rintro ⟨t, h1, h2⟩
      exact ⟨t 0, t 1, h1, h2⟩
    · rintro ⟨x, y, h1, h2⟩
      exact ⟨![x, y], h1, h2⟩
  obtain ⟨ν, P0, hP0⟩ := dioph_exists_fin_mvPolynomial hS
  let ren : Fin 1 ⊕ Fin ν → Fin (ν + 1) := fun idx =>
    match idx with
    | Sum.inl _ => 0
    | Sum.inr j => j.succ
  refine ⟨ν, MvPolynomial.rename ren P0, fun x y => ?_⟩
  have hspec := hP0 (fun _ => pairCode x y)
  change (∃ x' y' : ℕ, pairCode x y = pairCode x' y' ∧ y' = f x') ↔ _ at hspec
  have heqv : (y = f x) ↔ (∃ x' y' : ℕ, pairCode x y = pairCode x' y' ∧ y' = f x') := by
    constructor
    · intro h; exact ⟨x, y, rfl, h⟩
    · rintro ⟨x', y', hcode, hy'⟩
      obtain ⟨rfl, rfl⟩ := pairCode_inj hcode
      exact hy'
  rw [heqv, hspec]
  refine exists_congr fun z => ?_
  rw [MvPolynomial.eval_rename]
  have hcomp : (Fin.cons (pairCode x y : ℤ) (fun i => (z i : ℤ)) ∘ ren) =
      (fun idx => ((Sum.elim (fun _ : Fin 1 => pairCode x y) z idx : ℕ) : ℤ)) := by
    ext idx
    cases idx with
    | inl i => fin_cases i; rfl
    | inr j => rfl
  rw [hcomp]

end MO116779

-- ============================================================================
-- Module 2: Coding
-- ============================================================================

namespace MO116779

/-!
# Module 2: Binary Coding Theorem (Polynomial Equation to Single Central Binomial Divisibility)

Following Matiyasevich (1977), Jones (1982), Sun (2021), and Bayer–David–Haßler–Matiyasevich–
Schleicher (arXiv:2506.20909, Sections 1–2): reduces solvability of an arbitrary multivariate
polynomial `P(a, z_1, ..., z_ν) = 0` over `ℕ` to a single central binomial divisibility
`Y(a, f) ∣ (2 * X(a, f, g)).choose (X(a, f, g))` with `b(a, f) = 1 + 3*(2*a + 1)*f` a power of 2.
-/

/-! ## Section 1: Binary Digit Sum `bitSum` and Carry-Free Addition `noCarry` -/

/-- Sum of binary digits `σ(n)`. -/
def bitSum : ℕ → ℕ
  | 0 => 0
  | n + 1 => (n + 1) % 2 + bitSum ((n + 1) / 2)
termination_by n => n

lemma bitSum_zero : bitSum 0 = 0 := by simp [bitSum]

lemma bitSum_eq (n : ℕ) : bitSum n = n % 2 + bitSum (n / 2) := by
  cases n with
  | zero => simp [bitSum]
  | succ m => rw [bitSum]

lemma bitSum_two_mul (n : ℕ) : bitSum (2 * n) = bitSum n := by
  rw [bitSum_eq]
  simp

lemma bitSum_two_mul_add_one (n : ℕ) : bitSum (2 * n + 1) = 1 + bitSum n := by
  rw [bitSum_eq]
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  rw [h1, h2]

lemma bitSum_add_le (a b : ℕ) : bitSum (a + b) ≤ bitSum a + bitSum b := by
  induction hn : a + b using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl | hn0
    · have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      simp [ha, hb, bitSum_zero]
    · rw [← hn, bitSum_eq (a + b), bitSum_eq a, bitSum_eq b]
      have hdiv : (a + b) / 2 = a / 2 + b / 2 + (a % 2 + b % 2) / 2 := by omega
      rw [hdiv]
      set c := (a % 2 + b % 2) / 2
      have hc : c = 0 ∨ c = 1 := by dsimp only [c]; omega
      have hsum_lt : a / 2 + b / 2 + c < n := by omega
      have hstep1 : bitSum (a / 2 + b / 2 + c) ≤ bitSum (a / 2 + b / 2) + bitSum c := by
        rcases hc with hc0 | hc1
        · rw [hc0, add_zero, bitSum_zero, add_zero]
        · exact ih (a / 2 + b / 2 + c) hsum_lt (a / 2 + b / 2) c rfl
      have hstep2 : bitSum (a / 2 + b / 2) ≤ bitSum (a / 2) + bitSum (b / 2) :=
        ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
      have hbitc : bitSum c = c := by
        rcases hc with hc0 | hc1
        · rw [hc0, bitSum_zero]
        · rw [hc1, bitSum_eq]; simp [bitSum_zero]
      have hmod : (a + b) % 2 + c ≤ a % 2 + b % 2 := by dsimp only [c]; omega
      omega

/-- Carry-free binary addition `τ(a, b) = 0`, defined as `σ(a + b) = σ(a) + σ(b)`. -/
def noCarry (a b : ℕ) : Prop := bitSum (a + b) = bitSum a + bitSum b

lemma noCarry_comm {a b : ℕ} : noCarry a b ↔ noCarry b a := by
  simp only [noCarry, add_comm]

lemma noCarry_zero_left (b : ℕ) : noCarry 0 b := by simp [noCarry, bitSum_zero]
lemma noCarry_zero_right (a : ℕ) : noCarry a 0 := by simp [noCarry, bitSum_zero]

lemma noCarry_iff_mod_div (a b : ℕ) :
    noCarry a b ↔ a % 2 + b % 2 < 2 ∧ noCarry (a / 2) (b / 2) := by
  unfold noCarry
  rw [bitSum_eq (a + b), bitSum_eq a, bitSum_eq b]
  have hle_div := bitSum_add_le (a / 2) (b / 2)
  by_cases hlt : a % 2 + b % 2 < 2
  · have h1 : (a + b) % 2 = a % 2 + b % 2 := by omega
    have h2 : (a + b) / 2 = a / 2 + b / 2 := by omega
    rw [h1, h2]
    constructor
    · intro h; exact ⟨hlt, by omega⟩
    · rintro ⟨_, h⟩; omega
  · have h1 : (a + b) % 2 = 0 := by omega
    have h2 : (a + b) / 2 = a / 2 + b / 2 + 1 := by omega
    have h3 : a % 2 + b % 2 = 2 := by omega
    have hstep : bitSum (a / 2 + b / 2 + 1) ≤ bitSum (a / 2 + b / 2) + 1 := by
      have := bitSum_add_le (a / 2 + b / 2) 1
      have h1bit : bitSum 1 = 1 := by rw [bitSum_eq]; simp [bitSum_zero]
      omega
    rw [h1, h2]
    constructor
    · intro heq; omega
    · rintro ⟨hlt', _⟩; omega

lemma noCarry_mul_two (a b : ℕ) : noCarry (2 * a) (2 * b) ↔ noCarry a b := by
  rw [noCarry_iff_mod_div]
  simp

lemma bitSum_pow_two_sub_one (k : ℕ) : bitSum (2 ^ k - 1) = k := by
  induction k with
  | zero => simp [bitSum_zero]
  | succ m ih =>
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
    have heq : 2 ^ (m + 1) - 1 = 2 * (2 ^ m - 1) + 1 := by
      rw [pow_succ]; omega
    rw [heq, bitSum_two_mul_add_one, ih]
    omega

lemma bitSum_add_mul_pow_two (k : ℕ) {a : ℕ} (b : ℕ) (ha : a < 2 ^ k) :
    bitSum (a + b * 2 ^ k) = bitSum a + bitSum b := by
  induction k generalizing a with
  | zero =>
    have ha0 : a = 0 := by omega
    simp [ha0, bitSum_zero]
  | succ m ih =>
    rw [bitSum_eq (a + b * 2 ^ (m + 1)), bitSum_eq a]
    have hmod : (a + b * 2 ^ (m + 1)) % 2 = a % 2 := by
      rw [pow_succ, ← mul_assoc]; omega
    have hdiv : (a + b * 2 ^ (m + 1)) / 2 = a / 2 + b * 2 ^ m := by
      rw [pow_succ, ← mul_assoc]; omega
    rw [hmod, hdiv, ih (by rw [pow_succ] at ha; omega)]
    omega

lemma bitSum_compl {k a : ℕ} (ha : a < 2 ^ k) :
    bitSum a + bitSum (2 ^ k - 1 - a) = k := by
  induction k generalizing a with
  | zero =>
    have ha0 : a = 0 := by omega
    simp [ha0, bitSum_zero]
  | succ m ih =>
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
    rw [bitSum_eq a, bitSum_eq (2 ^ (m + 1) - 1 - a)]
    have hmod : a % 2 + (2 ^ (m + 1) - 1 - a) % 2 = 1 := by
      rw [pow_succ] at ha ⊢; omega
    have hdiv : (2 ^ (m + 1) - 1 - a) / 2 = 2 ^ m - 1 - a / 2 := by
      rw [pow_succ] at ha ⊢; omega
    rw [hdiv]
    have := ih (a := a / 2) (by rw [pow_succ] at ha; omega)
    omega

lemma noCarry_add_mul_pow_two (k : ℕ) {a b c d : ℕ} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    noCarry (a + c * 2 ^ k) (b + d * 2 ^ k) ↔ noCarry a b ∧ noCarry c d := by
  induction k generalizing a b with
  | zero =>
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    simp [ha0, hb0, noCarry_zero_left]
  | succ m ih =>
    rw [noCarry_iff_mod_div, noCarry_iff_mod_div a b]
    have hmod1 : (a + c * 2 ^ (m + 1)) % 2 = a % 2 := by rw [pow_succ, ← mul_assoc]; omega
    have hmod2 : (b + d * 2 ^ (m + 1)) % 2 = b % 2 := by rw [pow_succ, ← mul_assoc]; omega
    have hdiv1 : (a + c * 2 ^ (m + 1)) / 2 = a / 2 + c * 2 ^ m := by rw [pow_succ, ← mul_assoc]; omega
    have hdiv2 : (b + d * 2 ^ (m + 1)) / 2 = b / 2 + d * 2 ^ m := by rw [pow_succ, ← mul_assoc]; omega
    rw [hmod1, hmod2, hdiv1, hdiv2, ih (by rw [pow_succ] at ha; omega) (by rw [pow_succ] at hb; omega)]
    tauto

lemma noCarry_pow_two_sub_one (k a : ℕ) : noCarry (2 ^ k - 1) a ↔ 2 ^ k ∣ a := by
  have hsplit : a = a % 2 ^ k + (a / 2 ^ k) * 2 ^ k := by
    have := Nat.div_add_mod a (2 ^ k)
    linarith
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have h1 : 2 ^ k - 1 = (2 ^ k - 1) + 0 * 2 ^ k := by ring
  conv_lhs => rw [h1, hsplit]
  rw [noCarry_add_mul_pow_two k (by omega) (Nat.mod_lt a hpos)]
  simp only [noCarry_zero_left, and_true]
  constructor
  · intro hnc
    unfold noCarry at hnc
    rw [bitSum_pow_two_sub_one] at hnc
    by_contra hndvd
    have hmod_pos : 0 < a % 2 ^ k := by
      rcases eq_or_ne (a % 2 ^ k) 0 with h0 | hne
      · exact (hndvd (Nat.dvd_of_mod_eq_zero h0)).elim
      · omega
    have hlt : a % 2 ^ k < 2 ^ k := Nat.mod_lt a hpos
    have hsum : 2 ^ k - 1 + a % 2 ^ k = (a % 2 ^ k - 1) + 1 * 2 ^ k := by omega
    rw [hsum, bitSum_add_mul_pow_two k 1 (by omega)] at hnc
    have hbit1 : bitSum 1 = 1 := by rw [bitSum_eq]; simp [bitSum_zero]
    have hle : bitSum (a % 2 ^ k - 1) + 1 ≤ k := by
      -- Since a % 2^k - 1 < 2^k - 1, wait: bitSum (m) ≤ k - 1 if m < 2^k - 1!
      -- Even simpler: bitSum (a % 2^k - 1) + bitSum (2^k - a % 2^k) = k, and 2^k - a % 2^k ≥ 1!
      have hc := bitSum_compl (k := k) (a := a % 2 ^ k - 1) (by omega)
      have hpos2 : 0 < 2 ^ k - 1 - (a % 2 ^ k - 1) := by omega
      have hbit_pos : ∀ m > 0, 0 < bitSum m := by
        intro m hm
        induction m using Nat.strong_induction_on with
        | h m ih =>
          rw [bitSum_eq]
          by_cases hm2 : m % 2 = 0
          · have := ih (m / 2) (by omega) (by omega); omega
          · omega
      have := hbit_pos (2 ^ k - 1 - (a % 2 ^ k - 1)) hpos2
      omega
    have hbit_a : 0 < bitSum (a % 2 ^ k) := by
      have hbit_pos : ∀ m > 0, 0 < bitSum m := by
        intro m hm
        induction m using Nat.strong_induction_on with
        | h m ih =>
          rw [bitSum_eq]
          by_cases hm2 : m % 2 = 0
          · have := ih (m / 2) (by omega) (by omega); omega
          · omega
      exact hbit_pos _ hmod_pos
    omega
  · intro hdvd
    rw [Nat.mod_eq_zero_of_dvd hdvd]
    exact noCarry_zero_right _

lemma noCarry_lt_pow_two_sub {K k a : ℕ} (hk : k ≤ K) (ha : a < 2 ^ K) :
    noCarry a (2 ^ K - 2 ^ k) ↔ a < 2 ^ k := by
  have hposk : 0 < 2 ^ k := Nat.two_pow_pos k
  have h1 : 2 ^ K - 2 ^ k = 0 + (2 ^ (K - k) - 1) * 2 ^ k := by
    have hpow : 2 ^ (K - k) * 2 ^ k = 2 ^ K := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    have hge1 : 1 ≤ 2 ^ (K - k) := Nat.one_le_pow _ _ (by omega)
    zify [hge1, Nat.pow_le_pow_right (by omega : 1 ≤ 2) hk]
    linarith [show ((2 ^ (K - k) * 2 ^ k : ℕ) : ℤ) = (2 ^ K : ℤ) by exact_mod_cast hpow]
  have hsplit : a = a % 2 ^ k + (a / 2 ^ k) * 2 ^ k := by
    have := Nat.div_add_mod a (2 ^ k); linarith
  conv_lhs => rw [hsplit, h1]
  rw [noCarry_add_mul_pow_two k (Nat.mod_lt a hposk) hposk]
  simp only [noCarry_zero_right, true_and]
  rw [noCarry_comm, noCarry_pow_two_sub_one]
  have hdiv_lt : a / 2 ^ k < 2 ^ (K - k) := by
    rw [Nat.div_lt_iff_lt_mul hposk, ← pow_add, Nat.sub_add_cancel hk]
    exact ha
  constructor
  · intro hdvd
    have hzero : a / 2 ^ k = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hdiv_lt
    exact (Nat.div_eq_zero_iff_lt hposk).mp hzero
  · intro hlt
    rw [Nat.div_eq_of_lt hlt]
    exact dvd_zero _

/-! ## Section 2: 2-adic Valuation of Central Binomial Coefficients (`Lemma 1.3` & `Lemma 1.4`) -/

lemma bitSum_succ_add_padicValNat (n : ℕ) :
    bitSum n + 1 = bitSum (n + 1) + padicValNat 2 (n + 1) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hpar : n % 2 = 0
    · have hndvd : ¬ 2 ∣ (n + 1) := by omega
      have hv : padicValNat 2 (n + 1) = 0 := padicValNat.eq_zero_of_not_dvd hndvd
      have h1 : bitSum (n + 1) = 1 + bitSum (n / 2) := by
        have : n + 1 = 2 * (n / 2) + 1 := by omega
        rw [this, bitSum_two_mul_add_one]
      have h2 : bitSum n = bitSum (n / 2) := by
        have : n = 2 * (n / 2) := by omega
        conv_lhs => rw [this]
        exact bitSum_two_mul (n / 2)
      omega
    · set m := n / 2
      have hn : n = 2 * m + 1 := by omega
      have hsucc : n + 1 = 2 * (m + 1) := by omega
      have hbit1 : bitSum n = 1 + bitSum m := by rw [hn, bitSum_two_mul_add_one]
      have hbit2 : bitSum (n + 1) = bitSum (m + 1) := by rw [hsucc, bitSum_two_mul]
      have hv : padicValNat 2 (n + 1) = 1 + padicValNat 2 (m + 1) := by
        rw [hsucc, padicValNat.mul (by omega) (by omega), padicValNat.self (by omega)]
      have hih := ih m (by omega)
      omega

lemma padicValNat_factorial_add_bitSum (n : ℕ) :
    padicValNat 2 n.factorial + bitSum n = n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction n with
  | zero => simp [bitSum_zero]
  | succ m ih =>
    rw [Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero m)]
    have hstep := bitSum_succ_add_padicValNat m
    omega

lemma padicValNat_centralBinom (X : ℕ) :
    padicValNat 2 ((2 * X).choose X) = bitSum X := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hcb : (2 * X).choose X * (X.factorial * X.factorial) = (2 * X).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show X ≤ 2 * X by omega)
    have hsub : 2 * X - X = X := by omega
    rw [hsub, mul_assoc] at h
    exact h
  have hcb_ne : (2 * X).choose X ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have hfac_ne : X.factorial ≠ 0 := Nat.factorial_ne_zero X
  have hv := congrArg (padicValNat 2) hcb
  rw [padicValNat.mul hcb_ne (mul_ne_zero hfac_ne hfac_ne),
    padicValNat.mul hfac_ne hfac_ne] at hv
  have h1 := padicValNat_factorial_add_bitSum (2 * X)
  have h2 := padicValNat_factorial_add_bitSum X
  rw [bitSum_two_mul] at h1
  omega

lemma pow_two_dvd_centralBinom_iff (n X : ℕ) :
    2 ^ n ∣ (2 * X).choose X ↔ n ≤ bitSum X := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne : (2 * X).choose X ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  rw [padicValNat_dvd_iff_le hne, padicValNat_centralBinom]

/-- `Lemma 1.4`: Carry-free addition `noCarry S T` as a single central binomial divisibility. -/
lemma noCarry_iff_dvd_centralBinom {k S T : ℕ} (hS : S < 2 ^ k) (hT : T < 2 ^ k) :
    let N := 2 ^ k
    let R := (S + T + 1) * N + T + 1
    noCarry S T ↔ N ^ 2 ∣ (2 * ((N - 1) * R)).choose ((N - 1) * R) := by
  dsimp only
  set N := 2 ^ k with hN_def
  set R := (S + T + 1) * N + T + 1 with hR_def
  have hN_pos : 1 ≤ N := Nat.one_le_pow _ _ (by omega)
  have hpow : N ^ 2 = 2 ^ (2 * k) := by rw [hN_def, ← pow_mul, mul_comm]
  rw [hpow, pow_two_dvd_centralBinom_iff]
  have hid : (N - 1) * R = (N - 1 - T) + ((N - 1 - S) + (S + T) * N) * N := by
    zify [hN_pos, show T ≤ N - 1 by omega, show S ≤ N - 1 by omega]
    rw [hR_def]
    push_cast
    ring
  rw [hid, hN_def]
  rw [bitSum_add_mul_pow_two k _ (by omega : 2 ^ k - 1 - T < 2 ^ k)]
  rw [bitSum_add_mul_pow_two k _ (by omega : 2 ^ k - 1 - S < 2 ^ k)]
  have hcT := bitSum_compl hT
  have hcS := bitSum_compl hS
  have hle := bitSum_add_le S T
  unfold noCarry
  omega

/-! ## Section 3: Masking Lemma (`Lemma 1.6`) -/

/-- Base-`B` expansion with digits in `[0, B)` is unique and carry-free across blocks. -/
lemma sum_digits_lt_pow {B : ℕ} (m : ℕ) (d : ℕ → ℕ) (hd : ∀ j < m, d j < B) :
    ∑ j ∈ Finset.range m, d j * B ^ j < B ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have h1 := ih (fun j hj => hd j (by omega))
    have h2 : d k ≤ B - 1 := Nat.le_sub_one_of_lt (hd k (by omega))
    have h3 : 1 ≤ B := by have := hd k (by omega); omega
    have h4 : d k * B ^ k ≤ (B - 1) * B ^ k := Nat.mul_le_mul_right _ h2
    have h5 : B ^ k + (B - 1) * B ^ k = B * B ^ k := by
      zify [h3]; ring
    omega

/-- Blockwise `noCarry` in base `B = 2^K`. -/
lemma noCarry_base_sum {K : ℕ} (m : ℕ) (a b : ℕ → ℕ)
    (ha : ∀ j < m, a j < 2 ^ K) (hb : ∀ j < m, b j < 2 ^ K) :
    noCarry (∑ j ∈ Finset.range m, a j * (2 ^ K) ^ j)
            (∑ j ∈ Finset.range m, b j * (2 ^ K) ^ j) ↔
    ∀ j < m, noCarry (a j) (b j) := by
  induction m generalizing a b with
  | zero => simp [noCarry_zero_left]
  | succ k ih =>
    have hsplit : ∀ f : ℕ → ℕ,
        ∑ j ∈ Finset.range (k + 1), f j * (2 ^ K) ^ j =
        f 0 + (∑ j ∈ Finset.range k, f (j + 1) * (2 ^ K) ^ j) * 2 ^ K := by
      intro f
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ]; ring
    rw [hsplit a, hsplit b, noCarry_add_mul_pow_two K (ha 0 (by omega)) (hb 0 (by omega))]
    rw [ih (fun j => a (j + 1)) (fun j => b (j + 1))
      (fun j hj => ha (j + 1) (by omega)) (fun j hj => hb (j + 1) (by omega))]
    constructor
    · rintro ⟨h0, hsucc⟩ j hj
      cases j with
      | zero => exact h0
      | succ j' => exact hsucc j' (by omega)
    · intro hall
      exact ⟨hall 0 (by omega), fun j hj => hall (j + 1) (by omega)⟩

/-- Base-`B` digit extraction for any `g < B^m`. -/
lemma exists_base_digits {B : ℕ} (hB : 0 < B) (m : ℕ) {g : ℕ} (hg : g < B ^ m) :
    ∃ d : ℕ → ℕ, (∀ j < m, d j < B) ∧ g = ∑ j ∈ Finset.range m, d j * B ^ j := by
  induction m generalizing g with
  | zero =>
    have hg0 : g = 0 := by simpa using hg
    exact ⟨fun _ => 0, by simp, by simp [hg0]⟩
  | succ k ih =>
    have hdiv_lt : g / B < B ^ k := by
      rw [Nat.div_lt_iff_lt_mul hB, ← pow_succ]
      exact hg
    obtain ⟨d', hd'_lt, hd'_eq⟩ := ih hdiv_lt
    let d : ℕ → ℕ := fun j => if j = 0 then g % B else d' (j - 1)
    refine ⟨d, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => simpa [d] using Nat.mod_lt g hB
      | succ j' => simpa [d] using hd'_lt j' (by omega)
    · rw [Finset.sum_range_succ']
      have hsum : ∑ j ∈ Finset.range k, d (j + 1) * B ^ (j + 1) =
          (∑ j ∈ Finset.range k, d' j * B ^ j) * B := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [d, pow_succ]; ring
      rw [hsum, ← hd'_eq]
      simp only [d, ↓reduceIte, pow_zero, mul_one]
      have := Nat.div_add_mod g B
      linarith

/-- Mask for positions `pos : Finset ℕ` inside `[0, m)`. -/
def maskVal (b B m : ℕ) (pos : Finset ℕ) : ℕ :=
  ∑ j ∈ Finset.range m, (if j ∈ pos then B - b else B - 1) * B ^ j

/-- `Lemma 1.6` (Masking Lemma): for `b = 2^k ≤ B = 2^K`, `g < B^m ∧ noCarry g (maskVal b B m pos)`
iff `g = ∑ j ∈ pos, z_j * B^j` with each `z_j < b`. -/
lemma masking_iff {k K m : ℕ} (hkK : k ≤ K) (pos : Finset ℕ) (hpos : ∀ j ∈ pos, j < m) (g : ℕ) :
    (g < (2 ^ K) ^ m ∧ noCarry g (maskVal (2 ^ k) (2 ^ K) m pos)) ↔
    ∃ d : ℕ → ℕ, (∀ j, j ∈ pos → d j < 2 ^ k) ∧ (∀ j, j ∉ pos → d j = 0) ∧
      g = ∑ j ∈ Finset.range m, d j * (2 ^ K) ^ j := by
  have hBpos : 0 < 2 ^ K := Nat.two_pow_pos K
  have hbpos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hble : 2 ^ k ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hkK
  have hmask_lt : ∀ j < m, (if j ∈ pos then 2 ^ K - 2 ^ k else 2 ^ K - 1) < 2 ^ K := by
    intro j _
    split_ifs <;> omega
  constructor
  · rintro ⟨hg_lt, hnc⟩
    obtain ⟨d0, hd0_lt, hd0_eq⟩ := exists_base_digits hBpos m hg_lt
    rw [hd0_eq, maskVal, noCarry_base_sum m d0 _ hd0_lt hmask_lt] at hnc
    refine ⟨fun j => if j < m then d0 j else 0, ?_, ?_, ?_⟩
    · intro j hj
      have hjm := hpos j hj
      have hnj := hnc j hjm
      simp only [hj, ↓reduceIte] at hnj
      simp only [hjm, ↓reduceIte]
      rwa [noCarry_lt_pow_two_sub hkK (hd0_lt j hjm)] at hnj
    · intro j hj
      by_cases hjm : j < m
      · have hnj := hnc j hjm
        simp only [hj, ↓reduceIte] at hnj
        have hdvd := (noCarry_pow_two_sub_one K (d0 j)).mp (noCarry_comm.mp hnj)
        have hzero : d0 j = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (hd0_lt j hjm)
        simp [hjm, hzero]
      · simp [hjm]
    · rw [hd0_eq]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [Finset.mem_range.mp hj]
  · rintro ⟨d, hdin, hdout, hgeq⟩
    have hd_lt : ∀ j < m, d j < 2 ^ K := by
      intro j _
      by_cases hj : j ∈ pos
      · exact (hdin j hj).trans_le hble
      · rw [hdout j hj]; exact hBpos
    refine ⟨?_, ?_⟩
    · rw [hgeq]
      exact sum_digits_lt_pow m d hd_lt
    · rw [hgeq, maskVal, noCarry_base_sum m d _ hd_lt hmask_lt]
      intro j hj
      by_cases hjp : j ∈ pos
      · simp only [hjp, ↓reduceIte]
        exact (noCarry_lt_pow_two_sub hkK (hd_lt j hj)).mpr (hdin j hjp)
      · simp only [hjp, ↓reduceIte, hdout j hjp]
        exact noCarry_zero_left _

/-! ## Section 4: Multinomial Counting & Value Polynomial (`Lemma 1.8`) -/

/-- Multi-index counting occurrences of `some i` in `φ : Fin δ → Option (Fin n)`. -/
noncomputable def multiIdx {n δ : ℕ} (φ : Fin δ → Option (Fin n)) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (Finset.univ.filter (fun k : Fin δ => φ k = some i)).card)

lemma multiIdx_apply {n δ : ℕ} (φ : Fin δ → Option (Fin n)) (i : Fin n) :
    multiIdx φ i = (Finset.univ.filter (fun k : Fin δ => φ k = some i)).card := rfl

lemma multiIdx_sum_le {n δ : ℕ} (φ : Fin δ → Option (Fin n)) :
    ∑ i : Fin n, multiIdx φ i ≤ δ := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)))
      (fun i => Finset.univ.filter (fun k : Fin δ => φ k = some i)) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
    exact hij (Option.some.inj (hk1.symm.trans hk2))
  calc ∑ i : Fin n, multiIdx φ i
      = (Finset.univ.biUnion (fun i : Fin n => Finset.univ.filter (fun k : Fin δ => φ k = some i))).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.univ : Finset (Fin δ)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = δ := by simp

lemma multiIdx_none_card {n δ : ℕ} (φ : Fin δ → Option (Fin n)) :
    (Finset.univ.filter (fun k : Fin δ => φ k = none)).card = δ - ∑ i : Fin n, multiIdx φ i := by
  have hpart : (Finset.univ : Finset (Fin δ)) =
      Finset.univ.filter (fun k => φ k = none) ∪
      Finset.univ.biUnion (fun i : Fin n => Finset.univ.filter (fun k => φ k = some i)) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, true_and, true_iff]
    cases h : φ k with
    | none => exact Or.inl rfl
    | some i => exact Or.inr ⟨i, rfl⟩
  have hdisj1 : Disjoint (Finset.univ.filter (fun k : Fin δ => φ k = none))
      (Finset.univ.biUnion (fun i : Fin n => Finset.univ.filter (fun k => φ k = some i))) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and] at hk1 hk2
    rcases hk2 with ⟨i, hi⟩
    rw [hk1] at hi
    cases hi
  have hdisj2 : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)))
      (fun i => Finset.univ.filter (fun k : Fin δ => φ k = some i)) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
    exact hij (Option.some.inj (hk1.symm.trans hk2))
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisj1, Finset.card_biUnion hdisj2, Finset.card_univ, Fintype.card_fin] at hcard
  have hsum_le := multiIdx_sum_le φ
  change δ = (Finset.univ.filter (fun k => φ k = none)).card + ∑ i : Fin n, multiIdx φ i at hcard
  omega

/-- Multinomial coefficient as fiber cardinality of `multiIdx`. -/
noncomputable def multinomialCount (n δ : ℕ) (s : Fin n →₀ ℕ) : ℕ :=
  (Finset.univ.filter (fun φ : Fin δ → Option (Fin n) => multiIdx φ = s)).card

lemma multinomialCount_mul_fact (n δ : ℕ) (s : Fin n →₀ ℕ) (hs : ∑ i : Fin n, s i ≤ δ) :
    multinomialCount n δ s * (∏ i : Fin n, (s i).factorial) * (δ - ∑ i : Fin n, s i).factorial =
    δ.factorial := by
  induction δ generalizing s with
  | zero =>
    have hs0 : s = 0 := by
      ext i
      have hle : s i ≤ ∑ j : Fin n, s j :=
        Finset.single_le_sum (f := fun j => s j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    subst hs0
    have hcard : multinomialCount n 0 0 = 1 := by
      unfold multinomialCount
      have : Finset.univ.filter (fun φ : Fin 0 → Option (Fin n) => multiIdx φ = 0) = Finset.univ := by
        ext φ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        ext i; simp [multiIdx_apply]
      rw [this]; simp
    simp [hcard]
  | succ d ih =>
    -- Partition fiber of `s` by `φ 0 : Option (Fin n)`
    let F := Finset.univ.filter (fun φ : Fin (d + 1) → Option (Fin n) => multiIdx φ = s)
    have hpart : F = (F.filter (fun φ => φ 0 = none)) ∪
        Finset.univ.biUnion (fun j : Fin n => F.filter (fun φ => φ 0 = some j)) := by
      ext φ
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · intro hF
        cases h0 : φ 0 with
        | none => exact Or.inl ⟨hF, rfl⟩
        | some j => exact Or.inr ⟨j, hF, rfl⟩
      · rintro (⟨hF, _⟩ | ⟨j, hF, _⟩) <;> exact hF
    have hdisj1 : Disjoint (F.filter (fun φ => φ 0 = none))
        (Finset.univ.biUnion (fun j : Fin n => F.filter (fun φ => φ 0 = some j))) := by
      rw [Finset.disjoint_left]
      intro φ h1 h2
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and] at h1 h2
      rcases h2 with ⟨j, _, hj⟩
      rw [h1.2] at hj; cases hj
    have hdisj2 : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)))
        (fun j => F.filter (fun φ => φ 0 = some j)) := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro φ h1 h2
      simp only [Finset.mem_filter] at h1 h2
      exact hij (Option.some.inj (h1.2.symm.trans h2.2))
    have hcardF : multinomialCount n (d + 1) s =
        (F.filter (fun φ => φ 0 = none)).card +
        ∑ j : Fin n, (F.filter (fun φ => φ 0 = some j)).card := by
      change F.card = _
      conv_lhs => rw [hpart]
      rw [Finset.card_union_of_disjoint hdisj1, Finset.card_biUnion hdisj2]
    -- Card of `φ 0 = none` fiber
    have hnone_card : (F.filter (fun φ => φ 0 = none)).card =
        if ∑ i : Fin n, s i ≤ d then multinomialCount n d s else 0 := by
      by_cases hsd : ∑ i : Fin n, s i ≤ d
      · simp only [hsd, ↓reduceIte, multinomialCount]
        refine Finset.card_bij (fun φ _ => fun k : Fin d => φ k.succ) ?_ ?_ ?_
        · intro φ hφ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, F] at hφ ⊢
          ext i
          rw [← hφ.1, multiIdx_apply, multiIdx_apply]
          refine Finset.card_bij (fun k _ => k.succ) ?_ ?_ ?_
          · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
          · intro k1 _ k2 _ h; exact Fin.succ_injective _ h
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            cases k using Fin.cases with
            | zero => rw [hφ.2] at hk; cases hk
            | succ k' => exact ⟨k', by simpa using hk, rfl⟩
        · intro φ1 hφ1 φ2 hφ2 htail
          simp only [Finset.mem_filter, F] at hφ1 hφ2
          funext k
          cases k using Fin.cases with
          | zero => rw [hφ1.2, hφ2.2]
          | succ k' => exact congrFun htail k'
        · intro ψ hψ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hψ
          refine ⟨Fin.cons none ψ, ?_, by ext k; simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, F, Fin.cons_zero, and_true]
          ext i
          rw [← hψ, multiIdx_apply, multiIdx_apply]
          refine Finset.card_bij (fun k _ => k.pred (by
            intro hk0; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at *; subst hk0; simp at *)) ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            cases k using Fin.cases with
            | zero => simp at hk
            | succ k' => simpa using hk
          · intro k1 hk1 k2 hk2 heq
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
            cases k1 using Fin.cases with
            | zero => simp at hk1
            | succ k1' =>
              cases k2 using Fin.cases with
              | zero => simp at hk2
              | succ k2' =>
                simp only [Fin.pred_succ] at heq
                rw [heq]
          · intro k hk
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
            exact ⟨k.succ, by simpa using hk, by simp⟩
      · simp only [hsd, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro φ hφ h0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, F] at hφ
        have hnc := multiIdx_none_card φ
        rw [hφ] at hnc
        have hpos : 0 < (Finset.univ.filter (fun k : Fin (d + 1) => φ k = none)).card :=
          Finset.card_pos.mpr ⟨0, by simp [h0]⟩
        omega
    -- Card of `φ 0 = some j` fiber
    have hsome_card : ∀ j : Fin n, (F.filter (fun φ => φ 0 = some j)).card =
        if 1 ≤ s j then multinomialCount n d (s - Finsupp.single j 1) else 0 := by
      intro j
      by_cases hsj : 1 ≤ s j
      · simp only [hsj, ↓reduceIte, multinomialCount]
        refine Finset.card_bij (fun φ _ => fun k : Fin d => φ k.succ) ?_ ?_ ?_
        · intro φ hφ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, F] at hφ ⊢
          ext i
          rw [Finsupp.coe_tsub, Pi.sub_apply, ← hφ.1, multiIdx_apply, multiIdx_apply]
          by_cases hij : i = j
          · subst hij
            simp only [Finsupp.single_eq_same]
            have h0mem : (0 : Fin (d + 1)) ∈ Finset.univ.filter (fun k => φ k = some i) := by
              simp [hφ.2]
            have herase : ((Finset.univ.filter (fun k : Fin (d + 1) => φ k = some i)).erase 0).card =
                (Finset.univ.filter (fun k : Fin d => φ k.succ = some i)).card := by
              refine Finset.card_bij (fun k hk => k.pred (Finset.mem_erase.mp hk).1) ?_ ?_ ?_
              · intro k hk
                simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
                cases k using Fin.cases with
                | zero => exact (hk.1 rfl).elim
                | succ k' => simpa using hk.2
              · intro k1 hk1 k2 hk2 heq
                cases k1 using Fin.cases with
                | zero => exact ((Finset.mem_erase.mp hk1).1 rfl).elim
                | succ k1' =>
                  cases k2 using Fin.cases with
                  | zero => exact ((Finset.mem_erase.mp hk2).1 rfl).elim
                  | succ k2' => simp only [Fin.pred_succ] at heq; rw [heq]
              · intro k hk
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                exact ⟨k.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero k, by simpa using hk⟩, by simp⟩
            rw [← herase, Finset.card_erase_of_mem h0mem]
          · simp only [Finsupp.single_eq_of_ne hij, Nat.sub_zero]
            refine Finset.card_bij (fun k _ => k.succ) ?_ ?_ ?_
            · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
            · intro k1 _ k2 _ h; exact Fin.succ_injective _ h
            · intro k hk
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              cases k using Fin.cases with
              | zero => rw [hφ.2] at hk; exact (hij (Option.some.inj hk).symm).elim
              | succ k' => exact ⟨k', by simpa using hk, rfl⟩
        · intro φ1 hφ1 φ2 hφ2 htail
          simp only [Finset.mem_filter, F] at hφ1 hφ2
          funext k
          cases k using Fin.cases with
          | zero => rw [hφ1.2, hφ2.2]
          | succ k' => exact congrFun htail k'
        · intro ψ hψ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hψ
          refine ⟨Fin.cons (some j) ψ, ?_, by ext k; simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, F, Fin.cons_zero, and_true]
          ext i
          have hψi := congrArg (fun f : Fin n →₀ ℕ => f i) hψ
          rw [Finsupp.coe_tsub, Pi.sub_apply] at hψi
          rw [multiIdx_apply] at hψi ⊢
          by_cases hij : i = j
          · subst hij
            simp only [Finsupp.single_eq_same] at hψi
            have h0mem : (0 : Fin (d + 1)) ∈ Finset.univ.filter (fun k => Fin.cons (α := fun _ => Option (Fin n)) (some i) ψ k = some i) := by
              simp
            have herase : ((Finset.univ.filter (fun k : Fin (d + 1) => Fin.cons (α := fun _ => Option (Fin n)) (some i) ψ k = some i)).erase 0).card =
                (Finset.univ.filter (fun k : Fin d => ψ k = some i)).card := by
              refine Finset.card_bij (fun k hk => k.pred (Finset.mem_erase.mp hk).1) ?_ ?_ ?_
              · intro k hk
                simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
                cases k using Fin.cases with
                | zero => exact (hk.1 rfl).elim
                | succ k' => simpa using hk.2
              · intro k1 hk1 k2 hk2 heq
                cases k1 using Fin.cases with
                | zero => exact ((Finset.mem_erase.mp hk1).1 rfl).elim
                | succ k1' =>
                  cases k2 using Fin.cases with
                  | zero => exact ((Finset.mem_erase.mp hk2).1 rfl).elim
                  | succ k2' => simp only [Fin.pred_succ] at heq; rw [heq]
              · intro k hk
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
                exact ⟨k.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero k, by simpa using hk⟩, by simp⟩
            have hce := Finset.card_erase_of_mem h0mem
            have hpos := Finset.card_pos.mpr ⟨0, h0mem⟩
            omega
          · simp only [Finsupp.single_eq_of_ne hij, Nat.sub_zero] at hψi
            rw [← hψi]
            refine Finset.card_bij (fun k hk => k.pred (by
              intro hk0; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              subst hk0; simp at hk; exact hij hk.symm)) ?_ ?_ ?_
            · intro k hk
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
              cases k using Fin.cases with
              | zero => simp at hk; exact (hij hk.symm).elim
              | succ k' => simpa using hk
            · intro k1 hk1 k2 hk2 heq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
              cases k1 using Fin.cases with
              | zero => simp at hk1; exact (hij hk1.symm).elim
              | succ k1' =>
                cases k2 using Fin.cases with
                | zero => simp at hk2; exact (hij hk2.symm).elim
                | succ k2' => simp only [Fin.pred_succ] at heq; rw [heq]
            · intro k hk
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              exact ⟨k.succ, by simpa using hk, by simp⟩
      · simp only [hsj, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro φ hφ h0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, F] at hφ
        have h1 : 1 ≤ multiIdx φ j := by
          rw [multiIdx_apply]
          exact Finset.card_pos.mpr ⟨0, by simp [h0]⟩
        rw [hφ] at h1
        omega
    -- Multiply out using the induction hypothesis
    rw [hcardF, add_mul, add_mul]
    have hterm_none : (F.filter (fun φ => φ 0 = none)).card * (∏ i : Fin n, (s i).factorial) *
        (d + 1 - ∑ i : Fin n, s i).factorial = (d + 1 - ∑ i : Fin n, s i) * d.factorial := by
      rw [hnone_card]
      by_cases hsd : ∑ i : Fin n, s i ≤ d
      · simp only [hsd, ↓reduceIte]
        have hsub : d + 1 - ∑ i : Fin n, s i = (d - ∑ i : Fin n, s i) + 1 := by omega
        rw [hsub, Nat.factorial_succ]
        have hih := ih s hsd
        calc multinomialCount n d s * (∏ i : Fin n, (s i).factorial) *
              ((d - ∑ i : Fin n, s i + 1) * (d - ∑ i : Fin n, s i).factorial)
            = (d - ∑ i : Fin n, s i + 1) *
              (multinomialCount n d s * (∏ i : Fin n, (s i).factorial) * (d - ∑ i : Fin n, s i).factorial) := by ring
          _ = (d - ∑ i : Fin n, s i + 1) * d.factorial := by rw [hih]
      · simp only [hsd, ↓reduceIte, zero_mul]
        have : d + 1 - ∑ i : Fin n, s i = 0 := by omega
        simp [this]
    have hterm_some : (∑ j : Fin n, (F.filter (fun φ => φ 0 = some j)).card) *
        (∏ i : Fin n, (s i).factorial) * (d + 1 - ∑ i : Fin n, s i).factorial =
        (∑ j : Fin n, s j) * d.factorial := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsome_card j]
      by_cases hsj : 1 ≤ s j
      · simp only [hsj, ↓reduceIte]
        set s' := s - Finsupp.single j 1
        have hs'_sum : ∑ i : Fin n, s' i + 1 = ∑ i : Fin n, s i := by
          have h1 : ∀ i : Fin n, s' i = if i = j then s j - 1 else s i := by
            intro i
            simp only [s', Finsupp.coe_tsub, Pi.sub_apply]
            split_ifs with h
            · subst h; simp
            · simp [Finsupp.single_eq_of_ne h]
          have h2 : ∑ i : Fin n, s' i = (∑ i ∈ Finset.univ.erase j, s i) + (s j - 1) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), add_comm]
            congr 1
            · refine Finset.sum_congr rfl fun i hi => ?_
              rw [h1 i, if_neg (Finset.mem_erase.mp hi).1]
            · rw [h1 j, if_pos rfl]
          have h3 : ∑ i : Fin n, s i = (∑ i ∈ Finset.univ.erase j, s i) + s j := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), add_comm]
          omega
        have hs'_le : ∑ i : Fin n, s' i ≤ d := by omega
        have hsub_eq : d + 1 - ∑ i : Fin n, s i = d - ∑ i : Fin n, s' i := by omega
        have hprod_eq : ∏ i : Fin n, (s i).factorial = s j * ∏ i : Fin n, (s' i).factorial := by
          rw [← Finset.mul_prod_erase Finset.univ (fun i => (s i).factorial) (Finset.mem_univ j)]
          rw [← Finset.mul_prod_erase Finset.univ (fun i => (s' i).factorial) (Finset.mem_univ j)]
          have hjfact : (s j).factorial = s j * (s' j).factorial := by
            have : s' j = s j - 1 := by simp [s']
            rw [this]
            cases h : s j with
            | zero => omega
            | succ k => simp [Nat.factorial_succ]
          have hrest : ∏ i ∈ Finset.univ.erase j, (s i).factorial =
              ∏ i ∈ Finset.univ.erase j, (s' i).factorial := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have hne : i ≠ j := (Finset.mem_erase.mp hi).1
            simp [s', Finsupp.single_eq_of_ne hne]
          rw [hjfact, hrest]; ring
        have hih := ih s' hs'_le
        rw [hprod_eq, hsub_eq]
        calc multinomialCount n d s' * (s j * ∏ i : Fin n, (s' i).factorial) * (d - ∑ i : Fin n, s' i).factorial
            = s j * (multinomialCount n d s' * (∏ i : Fin n, (s' i).factorial) * (d - ∑ i : Fin n, s' i).factorial) := by ring
          _ = s j * d.factorial := by rw [hih]
      · simp only [hsj, ↓reduceIte, zero_mul]
        have : s j = 0 := by omega
        simp [this]
    rw [hterm_none, hterm_some, ← add_mul]
    have hsum_eq : d + 1 - ∑ i : Fin n, s i + ∑ j : Fin n, s j = d + 1 := by omega
    rw [hsum_eq, Nat.factorial_succ]

lemma fact_prod_le_factorial (n δ : ℕ) (s : Fin n →₀ ℕ) (hs : ∑ i : Fin n, s i ≤ δ) :
    (∏ i : Fin n, (s i).factorial) * (δ - ∑ i : Fin n, s i).factorial ≤ δ.factorial := by
  have h := multinomialCount_mul_fact n δ s hs
  have hpos : 0 < multinomialCount n δ s := by
    by_contra h0
    have hz : multinomialCount n δ s = 0 := by omega
    rw [hz, zero_mul, zero_mul] at h
    exact Nat.factorial_ne_zero δ h.symm
  nlinarith

lemma sum_pow_eq_sum_fun {α : Type} [Fintype α] {R : Type} [CommSemiring R]
    (w : α → R) (δ : ℕ) :
    (∑ a : α, w a) ^ δ = ∑ φ : Fin δ → α, ∏ k : Fin δ, w (φ k) := by
  induction δ with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', ih, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p1 _ p2 _ heq
      ext
      · exact congrFun heq 0
      · exact congrFun (by funext k; simpa using congrFun heq k.succ) _
    · intro φ _
      exact ⟨(φ 0, fun k => φ k.succ), Finset.mem_univ _, by
        ext k; cases k using Fin.cases <;> simp⟩
    · intro p _
      rw [Fin.prod_univ_succ]
      simp

lemma prod_option_eq_multiIdx {n δ : ℕ} {R : Type} [CommSemiring R]
    (w : Fin n → R) (φ : Fin δ → Option (Fin n)) :
    ∏ k : Fin δ, Option.elim (φ k) (1 : R) w =
    ∏ i : Fin n, w i ^ multiIdx φ i := by
  have hpart : (Finset.univ : Finset (Fin δ)) =
      Finset.univ.filter (fun k => φ k = none) ∪
      Finset.univ.biUnion (fun i : Fin n => Finset.univ.filter (fun k => φ k = some i)) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, true_and, true_iff]
    cases h : φ k with
    | none => exact Or.inl rfl
    | some i => exact Or.inr ⟨i, rfl⟩
  have hdisj1 : Disjoint (Finset.univ.filter (fun k : Fin δ => φ k = none))
      (Finset.univ.biUnion (fun i : Fin n => Finset.univ.filter (fun k => φ k = some i))) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and] at hk1 hk2
    rcases hk2 with ⟨i, hi⟩
    rw [hk1] at hi; cases hi
  have hdisj2 : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n)))
      (fun i => Finset.univ.filter (fun k : Fin δ => φ k = some i)) := by
    intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
    exact hij (Option.some.inj (hk1.symm.trans hk2))
  conv_lhs => rw [hpart]
  rw [Finset.prod_union hdisj1, Finset.prod_biUnion hdisj2]
  have h1 : ∏ k ∈ Finset.univ.filter (fun k : Fin δ => φ k = none),
      Option.elim (φ k) (1 : R) w = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    simp only [Finset.mem_filter] at hk
    rw [hk.2]; rfl
  rw [h1, one_mul]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h2 : ∏ k ∈ Finset.univ.filter (fun k : Fin δ => φ k = some i),
      Option.elim (φ k) (1 : R) w =
      ∏ _k ∈ Finset.univ.filter (fun k : Fin δ => φ k = some i), w i := by
    refine Finset.prod_congr rfl fun k hk => ?_
    simp only [Finset.mem_filter] at hk
    rw [hk.2]; rfl
  rw [h2, Finset.prod_const, multiIdx_apply]

/-- Uniqueness of base-`(δ + 1)` representation for multi-indices of sum `≤ δ`. -/
lemma base_repr_inj {n δ : ℕ} {s t : Fin n → ℕ}
    (hs : ∀ i, s i < δ + 1) (ht : ∀ i, t i < δ + 1)
    (heq : ∑ i : Fin n, s i * (δ + 1) ^ i.val = ∑ i : Fin n, t i * (δ + 1) ^ i.val) :
    s = t := by
  induction n with
  | zero => ext i; exact Fin.elim0 i
  | succ m ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at heq
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at heq
    have hmul : ∀ u : Fin m → ℕ,
        ∑ i : Fin m, u i * ((δ + 1) * (δ + 1) ^ i.val) =
        (δ + 1) * ∑ i : Fin m, u i * (δ + 1) ^ i.val := by
      intro u; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hmul, hmul] at heq
    have h0 : s 0 = t 0 := by
      have hmod := congrArg (· % (δ + 1)) heq
      simp only [Nat.add_mul_mod_self_left] at hmod
      rw [Nat.mod_eq_of_lt (hs 0), Nat.mod_eq_of_lt (ht 0)] at hmod
      exact hmod
    have htail_sum : ∑ i : Fin m, s i.succ * (δ + 1) ^ i.val =
        ∑ i : Fin m, t i.succ * (δ + 1) ^ i.val := by
      have : (δ + 1) * ∑ i : Fin m, s i.succ * (δ + 1) ^ i.val =
          (δ + 1) * ∑ i : Fin m, t i.succ * (δ + 1) ^ i.val := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have htail := ih (fun i => hs i.succ) (fun i => ht i.succ) htail_sum
    ext i
    cases i using Fin.cases with
    | zero => exact h0
    | succ j => exact congrFun htail j

lemma multiIdx_weighted_sum_lt {n δ : ℕ} (s : Fin n →₀ ℕ) (hs : ∑ i : Fin n, s i ≤ δ) :
    ∑ i : Fin n, s i * (δ + 1) ^ i.val < (δ + 1) ^ n := by
  have hdig : ∀ i : Fin n, s i < δ + 1 := fun i => by
    have : s i ≤ ∑ j : Fin n, s j :=
      Finset.single_le_sum (f := fun j => s j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have h1 : ∑ i : Fin n, s i * (δ + 1) ^ i.val =
      ∑ j ∈ Finset.range n, (if hj : j < n then s ⟨j, hj⟩ else 0) * (δ + 1) ^ j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (if hj : j < n then s ⟨j, hj⟩ else 0) * (δ + 1) ^ j)]
    refine Finset.sum_congr rfl fun i _ => by simp
  rw [h1]
  exact sum_digits_lt_pow n _ (fun j hj => by simp [hj, hdig ⟨j, hj⟩])

lemma multiIdx_weighted_sum_le_mul {ν δ : ℕ} (s : Fin (ν + 1) →₀ ℕ)
    (hs : ∑ i : Fin (ν + 1), s i ≤ δ) :
    ∑ i : Fin (ν + 1), s i * (δ + 1) ^ i.val ≤ δ * (δ + 1) ^ ν := by
  calc ∑ i : Fin (ν + 1), s i * (δ + 1) ^ i.val
      ≤ ∑ i : Fin (ν + 1), s i * (δ + 1) ^ ν :=
        Finset.sum_le_sum fun i _ =>
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ i.isLt))
    _ = (∑ i : Fin (ν + 1), s i) * (δ + 1) ^ ν := (Finset.sum_mul _ _ _).symm
    _ ≤ δ * (δ + 1) ^ ν := Nat.mul_le_mul_right _ hs

/-! ## Section 5: Coding Polynomials, Suitable-for-Coding, and the Coding Theorem -/

/-- Make any polynomial `P(a, z_1, ..., z_ν)` suitable for coding:
`Pbar(a, z_1, ..., z_ν, z_{ν+1}) = P(a, z_1, ..., z_ν)^2 + (z_{ν+1} - 1)^2`. -/
noncomputable def makeSuitable {ν : ℕ} (P : MvPolynomial (Fin (ν + 1)) ℤ) :
    MvPolynomial (Fin (ν + 2)) ℤ :=
  (MvPolynomial.rename Fin.castSucc P) ^ 2 + (MvPolynomial.X (Fin.last (ν + 1)) - 1) ^ 2

lemma makeSuitable_eval {ν : ℕ} (P : MvPolynomial (Fin (ν + 1)) ℤ)
    (a : ℤ) (z : Fin (ν + 1) → ℤ) :
    MvPolynomial.eval (Fin.cons a z) (makeSuitable P) =
    (MvPolynomial.eval (Fin.cons a (fun i : Fin ν => z i.castSucc)) P) ^ 2 +
    (z (Fin.last ν) - 1) ^ 2 := by
  unfold makeSuitable
  simp only [map_add, map_pow, map_sub, MvPolynomial.eval_X, map_one, MvPolynomial.eval_rename]
  have h1 : Fin.cons a z ∘ Fin.castSucc = Fin.cons a (fun i : Fin ν => z i.castSucc) := by
    ext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => rfl
  have h2 : Fin.cons (α := fun _ => ℤ) a z (Fin.last (ν + 1)) = z (Fin.last ν) := by
    change Fin.cons (α := fun _ => ℤ) a z (Fin.last ν).succ = z (Fin.last ν)
    simp
  rw [h1, h2]

lemma makeSuitable_iff {ν : ℕ} (P : MvPolynomial (Fin (ν + 1)) ℤ) (a : ℕ) :
    (∃ z : Fin ν → ℕ, MvPolynomial.eval (Fin.cons (a : ℤ) (fun i => (z i : ℤ))) P = 0) ↔
    (∃ z : Fin (ν + 1) → ℕ, MvPolynomial.eval (Fin.cons (a : ℤ) (fun i => (z i : ℤ))) (makeSuitable P) = 0) := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨Fin.snoc z 1, ?_⟩
    rw [makeSuitable_eval]
    have h1 : (fun i : Fin ν => ((Fin.snoc (α := fun _ => ℕ) z 1 i.castSucc : ℕ) : ℤ)) = fun i => (z i : ℤ) := by
      ext i; simp [Fin.snoc_castSucc]
    have h2 : ((Fin.snoc (α := fun _ => ℕ) z 1 (Fin.last ν) : ℕ) : ℤ) = 1 := by simp [Fin.snoc_last]
    rw [h1, h2, hz]
    ring
  · rintro ⟨z, hz⟩
    rw [makeSuitable_eval] at hz
    have hsq1 : 0 ≤ (MvPolynomial.eval (Fin.cons (a : ℤ) (fun i : Fin ν => (z i.castSucc : ℤ))) P) ^ 2 :=
      sq_nonneg _
    have hsq2 : 0 ≤ ((z (Fin.last ν) : ℤ) - 1) ^ 2 := sq_nonneg _
    have hP0 : MvPolynomial.eval (Fin.cons (a : ℤ) (fun i : Fin ν => (z i.castSucc : ℤ))) P = 0 := by
      nlinarith
    exact ⟨fun i => z i.castSucc, hP0⟩

lemma makeSuitable_last_eq_one {ν : ℕ} (P : MvPolynomial (Fin (ν + 1)) ℤ)
    (a : ℕ) (z : Fin (ν + 1) → ℕ)
    (hz : MvPolynomial.eval (Fin.cons (a : ℤ) (fun i => (z i : ℤ))) (makeSuitable P) = 0) :
    z (Fin.last ν) = 1 := by
  rw [makeSuitable_eval] at hz
  have hsq1 : 0 ≤ (MvPolynomial.eval (Fin.cons (a : ℤ) (fun i : Fin ν => (z i.castSucc : ℤ))) P) ^ 2 :=
    sq_nonneg _
  have hsq2 : ((z (Fin.last ν) : ℤ) - 1) ^ 2 = 0 := by nlinarith [sq_nonneg ((z (Fin.last ν) : ℤ) - 1)]
  have : (z (Fin.last ν) : ℤ) = 1 := by nlinarith
  omega

lemma makeSuitable_coeff_zero_pos {ν : ℕ} (P : MvPolynomial (Fin (ν + 1)) ℤ) :
    1 ≤ (makeSuitable P).coeff 0 := by
  have h0 : (makeSuitable P).coeff 0 = MvPolynomial.eval 0 (makeSuitable P) := by
    rw [MvPolynomial.eval_zero]
    rfl
  rw [h0]
  have hcons : (0 : Fin (ν + 2) → ℤ) = Fin.cons 0 (fun _ => 0) := by
    ext i; cases i using Fin.cases <;> rfl
  rw [hcons, makeSuitable_eval]
  nlinarith [sq_nonneg (MvPolynomial.eval (Fin.cons 0 (fun _ : Fin ν => (0 : ℤ))) P)]

lemma makeSuitable_totalDegree_pos {ν : ℕ} (P : MvPolynomial (Fin (ν + 1)) ℤ) :
    1 ≤ (makeSuitable P).totalDegree := by
  by_contra hlt
  have hdeg0 : (makeSuitable P).totalDegree = 0 := by omega
  have heval_const : ∀ v1 v2 : Fin (ν + 2) → ℤ,
      MvPolynomial.eval v1 (makeSuitable P) = MvPolynomial.eval v2 (makeSuitable P) := by
    intro v1 v2
    rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : ∀ i : Fin (ν + 2), m i = 0 := by
      have hle : m.sum (fun _ e => e) ≤ (makeSuitable P).totalDegree :=
        Finset.le_sup (f := fun s => s.sum fun _ e => e) hm
      rw [hdeg0] at hle
      intro i
      by_cases hi : i ∈ m.support
      · have hsi : m i ≤ m.sum (fun _ e => e) :=
          Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
        omega
      · exact Finsupp.notMem_support_iff.mp hi
    simp [hm0]
  have hdiff := heval_const (Fin.snoc (0 : Fin (ν + 1) → ℤ) 1) (Fin.snoc (0 : Fin (ν + 1) → ℤ) 0)
  have heval_snoc : ∀ t : ℤ,
      MvPolynomial.eval (Fin.snoc (0 : Fin (ν + 1) → ℤ) t) (makeSuitable P) =
        (MvPolynomial.eval (0 : Fin (ν + 1) → ℤ) P) ^ 2 + (t - 1) ^ 2 := by
    intro t
    unfold makeSuitable
    rw [map_add, map_pow, map_pow, map_sub, map_one, MvPolynomial.eval_X,
      MvPolynomial.eval_rename, Fin.snoc_last]
    have hcomp : Fin.snoc (0 : Fin (ν + 1) → ℤ) t ∘ Fin.castSucc = (0 : Fin (ν + 1) → ℤ) := by
      ext i; exact Fin.snoc_castSucc _ _ _
    rw [hcomp]
  rw [heval_snoc 1, heval_snoc 0] at hdiff
  linarith

/-- Bundle of coding parameters and 3-variable polynomials `(a, f, g) : Fin 3 → ℤ`
associated to a polynomial `P : MvPolynomial (Fin (ν + 1)) ℤ` (with `ν ≥ 1`, `δ ≥ 1`, `P.coeff 0 ≥ 1`). -/
structure CodingData (ν : ℕ) (P : MvPolynomial (Fin (ν + 1)) ℤ) where
  hν : 1 ≤ ν
  hδ : 1 ≤ P.totalDegree
  hc0 : 1 ≤ P.coeff 0

namespace CodingData

variable {ν : ℕ} {P : MvPolynomial (Fin (ν + 1)) ℤ} (D : CodingData ν P)

noncomputable def δ (_D : CodingData ν P) : ℕ := P.totalDegree
noncomputable def L (_D : CodingData ν P) : ℕ := ∑ s ∈ P.support, (P.coeff s).natAbs
noncomputable def r : ℕ := 2 * D.δ.factorial * D.L * (ν + 2) ^ D.δ + 1
noncomputable def β : ℕ := 4 ^ D.r
noncomputable def βHalf : ℕ := 2 * 4 ^ (D.r - 1)
noncomputable def α : ℕ := D.δ * (D.δ + 1) ^ ν + 1
noncomputable def γ : ℕ := D.β ^ ((D.δ + 1) ^ ν)

lemma L_pos : 1 ≤ D.L := by
  have h0mem : (0 : Fin (ν + 1) →₀ ℕ) ∈ P.support :=
    MvPolynomial.mem_support_iff.mpr (by have := D.hc0; omega)
  have hle : (P.coeff 0).natAbs ≤ D.L :=
    Finset.single_le_sum (f := fun s => (P.coeff s).natAbs) (fun _ _ => Nat.zero_le _) h0mem
  have := D.hc0
  omega

lemma r_pos : 1 ≤ D.r := by unfold r; omega

lemma β_eq_two_mul_βHalf : D.β = 2 * D.βHalf := by
  unfold β βHalf
  have hr : 1 ≤ D.r := D.r_pos
  calc 4 ^ D.r = 4 ^ (D.r - 1 + 1) := by rw [Nat.sub_add_cancel hr]
    _ = 4 * 4 ^ (D.r - 1) := by rw [pow_succ']
    _ = 2 * (2 * 4 ^ (D.r - 1)) := by ring

lemma β_gt : 2 * D.δ.factorial * D.L * (ν + 2) ^ D.δ < D.β := by
  unfold β r
  have h4 : ∀ m : ℕ, m < 4 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [pow_succ]; omega
  calc 2 * D.δ.factorial * D.L * (ν + 2) ^ D.δ
      < 2 * D.δ.factorial * D.L * (ν + 2) ^ D.δ + 1 := by omega
    _ < 4 ^ (2 * D.δ.factorial * D.L * (ν + 2) ^ D.δ + 1) := h4 _

lemma δ_pos : 1 ≤ D.δ := D.hδ

lemma β_ge_four : 4 ≤ D.β := by
  unfold β
  exact Nat.le_self_pow (by have := D.r_pos; omega) 4

lemma β_gt_two : 2 < D.β := by
  have := D.β_ge_four; omega

/-- Active bit-block positions `n_1, ..., n_ν` in `mask`. -/
noncomputable def maskPos : Finset ℕ :=
  Finset.univ.image (fun i : Fin ν => (D.δ + 1) ^ (i.val + 1))

lemma maskPos_lt : ∀ j ∈ D.maskPos, j < (D.δ + 1) ^ ν + 1 := by
  intro j hj
  rcases Finset.mem_image.mp hj with ⟨i, _, rfl⟩
  have : (D.δ + 1) ^ (i.val + 1) ≤ (D.δ + 1) ^ ν :=
    Nat.pow_le_pow_right (by omega) i.isLt
  omega

/-- Variable indices in `MvPolynomial (Fin 3) ℤ`: `0 = a`, `1 = f`, `2 = g`. -/
noncomputable def pA : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 0
noncomputable def pF : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 1
noncomputable def pG : MvPolynomial (Fin 3) ℤ := MvPolynomial.X 2

noncomputable def bPoly (_D : CodingData ν P) : MvPolynomial (Fin 3) ℤ := 1 + 3 * (2 * pA + 1) * pF
noncomputable def BPoly : MvPolynomial (Fin 3) ℤ := MvPolynomial.C (D.β : ℤ) * D.bPoly ^ D.δ
noncomputable def BHalfPoly : MvPolynomial (Fin 3) ℤ := MvPolynomial.C (D.βHalf : ℤ) * D.bPoly ^ D.δ

noncomputable def MPoly : MvPolynomial (Fin 3) ℤ :=
  ∑ j ∈ Finset.range ((D.δ + 1) ^ ν + 1),
    (if j ∈ D.maskPos then D.BPoly - D.bPoly else D.BPoly - 1) * D.BPoly ^ j

noncomputable def N0Poly : MvPolynomial (Fin 3) ℤ := D.BPoly ^ ((D.δ + 1) ^ ν + 1)
noncomputable def N1Poly : MvPolynomial (Fin 3) ℤ := 4 * D.BPoly ^ ((2 * D.δ + 1) * (D.δ + 1) ^ ν + 1)
noncomputable def NPoly : MvPolynomial (Fin 3) ℤ := D.N0Poly * D.N1Poly
noncomputable def cPoly : MvPolynomial (Fin 3) ℤ := 1 + pA * D.BPoly + pG

noncomputable def coeffsPoly (Y : MvPolynomial (Fin 3) ℤ) : MvPolynomial (Fin 3) ℤ :=
  ∑ s ∈ P.support,
    MvPolynomial.C ((∏ i : Fin (ν + 1), ((s i).factorial : ℤ)) *
      ((D.δ - ∑ i : Fin (ν + 1), s i).factorial : ℤ) * P.coeff s) *
    Y ^ ((D.δ + 1) ^ (ν + 1) - ∑ i : Fin (ν + 1), s i * (D.δ + 1) ^ i.val)

noncomputable def KPoly : MvPolynomial (Fin 3) ℤ :=
  D.cPoly ^ D.δ * D.coeffsPoly D.BPoly +
  ∑ j ∈ Finset.range ((2 * D.δ + 1) * (D.δ + 1) ^ ν + 1), D.BHalfPoly * D.BPoly ^ j

noncomputable def SPoly : MvPolynomial (Fin 3) ℤ := pG + 2 * D.KPoly * D.N0Poly
noncomputable def TPoly : MvPolynomial (Fin 3) ℤ :=
  D.MPoly + (D.BPoly - 2) * D.BPoly ^ ((D.δ + 1) ^ (ν + 1)) * D.N0Poly
noncomputable def RPoly : MvPolynomial (Fin 3) ℤ := (D.SPoly + D.TPoly + 1) * D.NPoly + D.TPoly + 1
noncomputable def XPoly : MvPolynomial (Fin 3) ℤ := (D.NPoly - 1) * D.RPoly
noncomputable def YPoly : MvPolynomial (Fin 3) ℤ := D.NPoly ^ 2

/-- Helper evaluation at `(a, f, g) : ℕ × ℕ × ℕ`. -/
def env3 (a f g : ℕ) : Fin 3 → ℤ := fun i =>
  match i with
  | 0 => (a : ℤ)
  | 1 => (f : ℤ)
  | 2 => (g : ℤ)

/-- Integer values of the coding polynomials at `(a, f, g)`. -/
def bVal (a f : ℕ) : ℕ := 1 + 3 * (2 * a + 1) * f
noncomputable def BVal (a f : ℕ) : ℕ := D.β * (bVal a f) ^ D.δ
noncomputable def MVal (a f : ℕ) : ℕ := maskVal (bVal a f) (D.BVal a f) ((D.δ + 1) ^ ν + 1) D.maskPos
noncomputable def N0Val (a f : ℕ) : ℕ := (D.BVal a f) ^ ((D.δ + 1) ^ ν + 1)
noncomputable def N1Val (a f : ℕ) : ℕ := 4 * (D.BVal a f) ^ ((2 * D.δ + 1) * (D.δ + 1) ^ ν + 1)
noncomputable def NVal (a f : ℕ) : ℕ := D.N0Val a f * D.N1Val a f
noncomputable def cVal (a f g : ℕ) : ℕ := 1 + a * D.BVal a f + g

noncomputable def coeffsVal (B : ℕ) : ℤ :=
  ∑ s ∈ P.support,
    (∏ i : Fin (ν + 1), ((s i).factorial : ℤ)) *
    ((D.δ - ∑ i : Fin (ν + 1), s i).factorial : ℤ) *
    P.coeff s *
    (B : ℤ) ^ ((D.δ + 1) ^ (ν + 1) - ∑ i : Fin (ν + 1), s i * (D.δ + 1) ^ i.val)

noncomputable def KValZ (a f g : ℕ) : ℤ :=
  (D.cVal a f g : ℤ) ^ D.δ * D.coeffsVal (D.BVal a f) +
  ∑ j ∈ Finset.range ((2 * D.δ + 1) * (D.δ + 1) ^ ν + 1),
    ((D.BVal a f / 2 : ℕ) : ℤ) * (D.BVal a f : ℤ) ^ j

lemma eval_bPoly (a f g : ℕ) : MvPolynomial.eval (env3 a f g) D.bPoly = (bVal a f : ℤ) := by
  simp [bPoly, pA, pF, env3, bVal]

lemma eval_BPoly (a f g : ℕ) : MvPolynomial.eval (env3 a f g) D.BPoly = (D.BVal a f : ℤ) := by
  simp [BPoly, BVal, D.eval_bPoly]

lemma BVal_div_two (a f : ℕ) : D.BVal a f / 2 = D.βHalf * (bVal a f) ^ D.δ := by
  unfold BVal
  rw [D.β_eq_two_mul_βHalf, mul_assoc]
  exact Nat.mul_div_right _ (by omega)

lemma eval_BHalfPoly (a f g : ℕ) :
    MvPolynomial.eval (env3 a f g) D.BHalfPoly = ((D.BVal a f / 2 : ℕ) : ℤ) := by
  rw [D.BVal_div_two]
  simp [BHalfPoly, D.eval_bPoly]

lemma bVal_le_BVal (a f : ℕ) (_hf : 1 ≤ f) : bVal a f ≤ D.BVal a f := by
  unfold BVal
  have hb : 1 ≤ bVal a f := by unfold bVal; omega
  have h1 : bVal a f ≤ (bVal a f) ^ D.δ := Nat.le_self_pow (by have := D.δ_pos; omega) _
  have hβ : 1 ≤ D.β := by have := D.β_gt_two; omega
  nlinarith

lemma eval_MPoly (a f g : ℕ) (hf : 1 ≤ f) :
    MvPolynomial.eval (env3 a f g) D.MPoly = (D.MVal a f : ℤ) := by
  unfold MPoly MVal maskVal
  rw [map_sum]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, D.eval_BPoly]
  congr 1
  split_ifs with hj
  · rw [map_sub, D.eval_BPoly, D.eval_bPoly]
    have hle := D.bVal_le_BVal a f hf
    omega
  · rw [map_sub, D.eval_BPoly, map_one]
    have hle : 1 ≤ D.BVal a f := (by unfold bVal; omega : 1 ≤ bVal a f).trans (D.bVal_le_BVal a f hf)
    omega

lemma eval_N0Poly (a f g : ℕ) : MvPolynomial.eval (env3 a f g) D.N0Poly = (D.N0Val a f : ℤ) := by
  simp [N0Poly, N0Val, D.eval_BPoly]

lemma eval_N1Poly (a f g : ℕ) : MvPolynomial.eval (env3 a f g) D.N1Poly = (D.N1Val a f : ℤ) := by
  simp [N1Poly, N1Val, D.eval_BPoly]

lemma eval_NPoly (a f g : ℕ) : MvPolynomial.eval (env3 a f g) D.NPoly = (D.NVal a f : ℤ) := by
  simp [NPoly, NVal, D.eval_N0Poly, D.eval_N1Poly]

lemma eval_cPoly (a f g : ℕ) : MvPolynomial.eval (env3 a f g) D.cPoly = (D.cVal a f g : ℤ) := by
  simp [cPoly, cVal, pA, pG, env3, D.eval_BPoly]

lemma eval_coeffsPoly (a f g : ℕ) :
    MvPolynomial.eval (env3 a f g) (D.coeffsPoly D.BPoly) = D.coeffsVal (D.BVal a f) := by
  unfold coeffsPoly coeffsVal
  rw [map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [D.eval_BPoly]

lemma eval_KPoly (a f g : ℕ) :
    MvPolynomial.eval (env3 a f g) D.KPoly = D.KValZ a f g := by
  unfold KPoly KValZ
  rw [map_add, map_mul, map_pow, D.eval_cPoly, D.eval_coeffsPoly, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, D.eval_BHalfPoly, D.eval_BPoly]

/-! ### Lower and Upper Bounds (`Lemmas 2.5, 2.6, 2.7`) -/

lemma coeffsVal_pos (a f : ℕ) (hf : 1 ≤ f) : 0 < D.coeffsVal (D.BVal a f) := by
  set B := D.BVal a f with hB_def
  have hb : 4 ≤ bVal a f := by unfold bVal; nlinarith
  have hB_gt : D.δ.factorial * D.L < B := by
    have h1 := D.β_gt
    have h2 : 1 ≤ (ν + 2) ^ D.δ := Nat.one_le_pow _ _ (by omega)
    have h3 : 1 ≤ (bVal a f) ^ D.δ := Nat.one_le_pow _ _ (by omega)
    have h4 : D.δ.factorial * D.L < D.β := by nlinarith
    calc D.δ.factorial * D.L < D.β := h4
      _ ≤ D.β * (bVal a f) ^ D.δ := Nat.le_mul_of_pos_right _ (by omega)
  have hB_ge2 : 2 ≤ B := by
    have h1 : 1 ≤ D.δ.factorial := Nat.factorial_pos _
    have h2 : 1 ≤ D.L := D.L_pos
    nlinarith
  -- Split off the s = 0 term
  have h0mem : (0 : Fin (ν + 1) →₀ ℕ) ∈ P.support :=
    MvPolynomial.mem_support_iff.mpr (by have := D.hc0; omega)
  unfold coeffsVal
  rw [← Finset.add_sum_erase _ _ h0mem]
  have hlead : (∏ i : Fin (ν + 1), (((0 : Fin (ν + 1) →₀ ℕ) i).factorial : ℤ)) *
      ((D.δ - ∑ i : Fin (ν + 1), (0 : Fin (ν + 1) →₀ ℕ) i).factorial : ℤ) *
      P.coeff 0 * (B : ℤ) ^ ((D.δ + 1) ^ (ν + 1) - ∑ i : Fin (ν + 1), (0 : Fin (ν + 1) →₀ ℕ) i * (D.δ + 1) ^ i.val) =
      (D.δ.factorial : ℤ) * P.coeff 0 * (B : ℤ) ^ ((D.δ + 1) ^ (ν + 1)) := by
    simp
  rw [hlead]
  -- Bound the tail
  have htail : |∑ s ∈ P.support.erase 0,
      (∏ i : Fin (ν + 1), ((s i).factorial : ℤ)) *
      ((D.δ - ∑ i : Fin (ν + 1), s i).factorial : ℤ) *
      P.coeff s *
      (B : ℤ) ^ ((D.δ + 1) ^ (ν + 1) - ∑ i : Fin (ν + 1), s i * (D.δ + 1) ^ i.val)| <
      (B : ℤ) ^ ((D.δ + 1) ^ (ν + 1)) := by
    have htri : |∑ s ∈ P.support.erase 0,
        (∏ i : Fin (ν + 1), ((s i).factorial : ℤ)) *
        ((D.δ - ∑ i : Fin (ν + 1), s i).factorial : ℤ) *
        P.coeff s *
        (B : ℤ) ^ ((D.δ + 1) ^ (ν + 1) - ∑ i : Fin (ν + 1), s i * (D.δ + 1) ^ i.val)| ≤
        ∑ s ∈ P.support.erase 0,
          |(∏ i : Fin (ν + 1), ((s i).factorial : ℤ)) *
          ((D.δ - ∑ i : Fin (ν + 1), s i).factorial : ℤ) *
          P.coeff s *
          (B : ℤ) ^ ((D.δ + 1) ^ (ν + 1) - ∑ i : Fin (ν + 1), s i * (D.δ + 1) ^ i.val)| :=
      Finset.abs_sum_le_sum_abs _ _
    refine lt_of_le_of_lt htri ?_
    have hsum_le : ∑ s ∈ P.support.erase 0,
        |(∏ i : Fin (ν + 1), ((s i).factorial : ℤ)) *
        ((D.δ - ∑ i : Fin (ν + 1), s i).factorial : ℤ) *
        P.coeff s *
        (B : ℤ) ^ ((D.δ + 1) ^ (ν + 1) - ∑ i : Fin (ν + 1), s i * (D.δ + 1) ^ i.val)| ≤
        ((D.δ.factorial : ℤ) * (D.L : ℤ)) * (B : ℤ) ^ ((D.δ + 1) ^ (ν + 1) - 1) := by
      have hterm : ∀ s ∈ P.support.erase 0,
          |(∏ i : Fin (ν + 1), ((s i).factorial : ℤ)) *
          ((D.δ - ∑ i : Fin (ν + 1), s i).factorial : ℤ) *
          P.coeff s *
          (B : ℤ) ^ ((D.δ + 1) ^ (ν + 1) - ∑ i : Fin (ν + 1), s i * (D.δ + 1) ^ i.val)| ≤
          (D.δ.factorial : ℤ) * ((P.coeff s).natAbs : ℤ) * (B : ℤ) ^ ((D.δ + 1) ^ (ν + 1) - 1) := by
        intro s hs
        have hsmem : s ∈ P.support := (Finset.mem_erase.mp hs).2
        have hsne : s ≠ 0 := (Finset.mem_erase.mp hs).1
        have hsum_s_le : ∑ i : Fin (ν + 1), s i ≤ D.δ := by
          unfold δ
          rw [MvPolynomial.totalDegree]
          have h1 : (∑ i : Fin (ν + 1), s i) = s.sum fun _ e => e := by
            rw [Finsupp.sum]
            exact (Finset.sum_subset (Finset.subset_univ s.support) fun i _ hi => by simpa using hi).symm
          rw [h1]
          exact Finset.le_sup (f := fun s => s.sum fun _ e => e) hsmem
        have hfact : (∏ i : Fin (ν + 1), (s i).factorial) * (D.δ - ∑ i : Fin (ν + 1), s i).factorial ≤
            D.δ.factorial := fact_prod_le_factorial (ν + 1) D.δ s hsum_s_le
        have hw_pos : 1 ≤ ∑ i : Fin (ν + 1), s i * (D.δ + 1) ^ i.val := by
          obtain ⟨j, hj⟩ : ∃ j : Fin (ν + 1), s j ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hsne (Finsupp.ext hall)
          have hle1 : s j * (D.δ + 1) ^ j.val ≤ ∑ i : Fin (ν + 1), s i * (D.δ + 1) ^ i.val :=
            Finset.single_le_sum (f := fun i : Fin (ν + 1) => s i * (D.δ + 1) ^ i.val)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          have hpow1 : 1 ≤ (D.δ + 1) ^ j.val := Nat.one_le_pow _ _ (by omega)
          have hsj1 : 1 ≤ s j := Nat.pos_of_ne_zero hj
          nlinarith
        have hexp_le : (D.δ + 1) ^ (ν + 1) - ∑ i : Fin (ν + 1), s i * (D.δ + 1) ^ i.val ≤
            (D.δ + 1) ^ (ν + 1) - 1 := by omega
        have hpow_le : (B : ℤ) ^ ((D.δ + 1) ^ (ν + 1) - ∑ i : Fin (ν + 1), s i * (D.δ + 1) ^ i.val) ≤
            (B : ℤ) ^ ((D.δ + 1) ^ (ν + 1) - 1) :=
          pow_le_pow_right₀ (by omega) hexp_le
        have hnonneg1 : 0 ≤ (∏ i : Fin (ν + 1), ((s i).factorial : ℤ)) *
            ((D.δ - ∑ i : Fin (ν + 1), s i).factorial : ℤ) := by positivity
        have hnonneg2 : 0 ≤ (B : ℤ) ^ ((D.δ + 1) ^ (ν + 1) - ∑ i : Fin (ν + 1), s i * (D.δ + 1) ^ i.val) := by
          positivity
        rw [abs_mul, abs_mul, abs_of_nonneg hnonneg1, abs_of_nonneg hnonneg2, Int.abs_eq_natAbs]
        have hfactZ : (∏ i : Fin (ν + 1), ((s i).factorial : ℤ)) *
            ((D.δ - ∑ i : Fin (ν + 1), s i).factorial : ℤ) ≤ (D.δ.factorial : ℤ) := by
          have : (∏ i : Fin (ν + 1), ((s i).factorial : ℤ)) = ((∏ i : Fin (ν + 1), (s i).factorial : ℕ) : ℤ) := by
            push_cast; rfl
          rw [this]
          exact_mod_cast hfact
        exact mul_le_mul (mul_le_mul_of_nonneg_right hfactZ (by positivity)) hpow_le
          hnonneg2 (by positivity)
      calc ∑ s ∈ P.support.erase 0, _
          ≤ ∑ s ∈ P.support.erase 0, (D.δ.factorial : ℤ) * ((P.coeff s).natAbs : ℤ) *
              (B : ℤ) ^ ((D.δ + 1) ^ (ν + 1) - 1) := Finset.sum_le_sum hterm
        _ = (D.δ.factorial : ℤ) * (∑ s ∈ P.support.erase 0, ((P.coeff s).natAbs : ℤ)) *
              (B : ℤ) ^ ((D.δ + 1) ^ (ν + 1) - 1) := by
                rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ ((D.δ.factorial : ℤ) * (D.L : ℤ)) * (B : ℤ) ^ ((D.δ + 1) ^ (ν + 1) - 1) := by
                have hLsub : ∑ s ∈ P.support.erase 0, ((P.coeff s).natAbs : ℤ) ≤ (D.L : ℤ) := by
                  unfold L; push_cast
                  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => by positivity)
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLsub (by positivity)) (by positivity)
    refine lt_of_le_of_lt hsum_le ?_
    have hexp_pos : 1 ≤ (D.δ + 1) ^ (ν + 1) := Nat.one_le_pow _ _ (by omega)
    have hsplit_pow : (B : ℤ) ^ ((D.δ + 1) ^ (ν + 1)) = (B : ℤ) * (B : ℤ) ^ ((D.δ + 1) ^ (ν + 1) - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hexp_pos]
    rw [hsplit_pow]
    have hB_gtZ : (D.δ.factorial : ℤ) * (D.L : ℤ) < (B : ℤ) := by exact_mod_cast hB_gt
    exact mul_lt_mul_of_pos_right hB_gtZ (by positivity)
  have hlead_ge : (B : ℤ) ^ ((D.δ + 1) ^ (ν + 1)) ≤
      (D.δ.factorial : ℤ) * P.coeff 0 * (B : ℤ) ^ ((D.δ + 1) ^ (ν + 1)) := by
    have h1 : (1 : ℤ) ≤ (D.δ.factorial : ℤ) * P.coeff 0 := by
      have hf1 : (1 : ℤ) ≤ (D.δ.factorial : ℤ) := by exact_mod_cast Nat.factorial_pos D.δ
      have hc0 := D.hc0
      nlinarith
    exact le_mul_of_one_le_left (by positivity) h1
  have habs := neg_le_of_abs_le (le_of_lt htail)
  linarith [abs_lt.mp htail]

lemma KValZ_pos (a f g : ℕ) (hf : 1 ≤ f) : 0 < D.KValZ a f g := by
  unfold KValZ
  have h1 : 0 < (D.cVal a f g : ℤ) ^ D.δ * D.coeffsVal (D.BVal a f) := by
    have hc : 0 < (D.cVal a f g : ℤ) := by unfold cVal; omega
    exact mul_pos (pow_pos hc _) (D.coeffsVal_pos a f hf)
  have h2 : 0 ≤ ∑ j ∈ Finset.range ((2 * D.δ + 1) * (D.δ + 1) ^ ν + 1),
      ((D.BVal a f / 2 : ℕ) : ℤ) * (D.BVal a f : ℤ) ^ j :=
    Finset.sum_nonneg fun _ _ => by positivity
  linarith

/-- Natural-number values of `K, S, T, R, X, Y` (valid for `f ≥ 1`). -/
noncomputable def KVal (a f g : ℕ) : ℕ := (D.KValZ a f g).toNat
noncomputable def SVal (a f g : ℕ) : ℕ := g + 2 * D.KVal a f g * D.N0Val a f
noncomputable def TVal (a f : ℕ) : ℕ :=
  D.MVal a f + (D.BVal a f - 2) * (D.BVal a f) ^ ((D.δ + 1) ^ (ν + 1)) * D.N0Val a f
noncomputable def RVal (a f g : ℕ) : ℕ := (D.SVal a f g + D.TVal a f + 1) * D.NVal a f + D.TVal a f + 1
noncomputable def XVal (a f g : ℕ) : ℕ := (D.NVal a f - 1) * D.RVal a f g
noncomputable def YVal (a f : ℕ) : ℕ := (D.NVal a f) ^ 2

lemma eval_SPoly (a f g : ℕ) (hf : 1 ≤ f) :
    MvPolynomial.eval (env3 a f g) D.SPoly = (D.SVal a f g : ℤ) := by
  unfold SPoly SVal KVal
  rw [map_add, map_mul, map_mul, D.eval_KPoly, D.eval_N0Poly]
  have hKpos := D.KValZ_pos a f g hf
  have hcast : ((D.KValZ a f g).toNat : ℤ) = D.KValZ a f g := Int.toNat_of_nonneg (le_of_lt hKpos)
  simp only [pG, env3, MvPolynomial.eval_X, map_ofNat]
  push_cast
  rw [hcast]

lemma BVal_ge_four (a f : ℕ) (hf : 1 ≤ f) : 4 ≤ D.BVal a f := by
  have hb : 4 ≤ bVal a f := by unfold bVal; nlinarith
  exact hb.trans (D.bVal_le_BVal a f hf)

lemma eval_TPoly (a f g : ℕ) (hf : 1 ≤ f) :
    MvPolynomial.eval (env3 a f g) D.TPoly = (D.TVal a f : ℤ) := by
  unfold TPoly TVal
  rw [map_add, map_mul, map_mul, map_sub, map_pow, D.eval_MPoly a f g hf, D.eval_BPoly, D.eval_N0Poly]
  have hB4 := D.BVal_ge_four a f hf
  simp only [map_ofNat]
  push_cast
  rw [Nat.cast_sub (by omega : 2 ≤ D.BVal a f)]
  simp

lemma eval_RPoly (a f g : ℕ) (hf : 1 ≤ f) :
    MvPolynomial.eval (env3 a f g) D.RPoly = (D.RVal a f g : ℤ) := by
  unfold RPoly RVal
  rw [map_add, map_add, map_mul, map_add, map_add, D.eval_SPoly a f g hf,
    D.eval_TPoly a f g hf, D.eval_NPoly]
  simp

lemma NVal_ge_16 (a f : ℕ) (hf : 1 ≤ f) : 16 ≤ D.NVal a f := by
  unfold NVal N0Val N1Val
  have hB4 := D.BVal_ge_four a f hf
  have hN0 : 4 ≤ (D.BVal a f) ^ ((D.δ + 1) ^ ν + 1) := by
    calc 4 ≤ D.BVal a f := hB4
      _ ≤ (D.BVal a f) ^ ((D.δ + 1) ^ ν + 1) := Nat.le_self_pow (by omega) _
  have hN1 : 4 ≤ 4 * (D.BVal a f) ^ ((2 * D.δ + 1) * (D.δ + 1) ^ ν + 1) := by
    have : 1 ≤ (D.BVal a f) ^ ((2 * D.δ + 1) * (D.δ + 1) ^ ν + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  nlinarith

lemma eval_XPoly (a f g : ℕ) (hf : 1 ≤ f) :
    MvPolynomial.eval (env3 a f g) D.XPoly = (D.XVal a f g : ℤ) := by
  unfold XPoly XVal
  rw [map_mul, map_sub, D.eval_NPoly, D.eval_RPoly a f g hf, map_one]
  have hN := D.NVal_ge_16 a f hf
  push_cast
  rw [Nat.cast_sub (by omega : 1 ≤ D.NVal a f)]
  simp

lemma eval_YPoly (a f g : ℕ) :
    MvPolynomial.eval (env3 a f g) D.YPoly = (D.YVal a f : ℤ) := by
  unfold YPoly YVal
  rw [map_pow, D.eval_NPoly]
  push_cast; rfl

/-- `Lemma 2.6`: Lower bounds `X ≥ 3*b` and `Y ≥ max b 256` whenever `f ≥ 1`. -/
lemma xy_lower_bounds (a f g : ℕ) (hf : 1 ≤ f) :
    3 * bVal a f ≤ D.XVal a f g ∧ bVal a f ≤ D.YVal a f ∧ 256 ≤ D.YVal a f := by
  have hN16 := D.NVal_ge_16 a f hf
  have hBge := D.bVal_le_BVal a f hf
  have hB4 := D.BVal_ge_four a f hf
  have hN0_ge : D.BVal a f ≤ D.N0Val a f :=
    Nat.le_self_pow (by omega) (D.BVal a f)
  have hN1_ge : 4 * D.BVal a f ≤ D.N1Val a f := by
    unfold N1Val
    exact Nat.mul_le_mul_left 4 (Nat.le_self_pow (by omega) _)
  have hN_ge : 4 * D.BVal a f ≤ D.NVal a f := by
    unfold NVal
    have : 1 ≤ D.N0Val a f := by omega
    nlinarith
  have hX : 3 * bVal a f ≤ D.XVal a f g := by
    unfold XVal RVal
    have hR : D.NVal a f ≤ (D.SVal a f g + D.TVal a f + 1) * D.NVal a f + D.TVal a f + 1 := by nlinarith
    have hN1 : 1 ≤ D.NVal a f - 1 := by omega
    nlinarith
  have hY1 : bVal a f ≤ D.YVal a f := by
    unfold YVal
    have : D.NVal a f ≤ (D.NVal a f) ^ 2 := by nlinarith
    omega
  have hY2 : 256 ≤ D.YVal a f := by
    unfold YVal; nlinarith
  exact ⟨hX, hY1, hY2⟩

/-- `Lemma 2.7`: Upper bounds `M < N0`, and for `g < 2 * b * B^((δ+1)^ν)`, `S < N` and `T < N`. -/
lemma coding_upper_bounds (a f g : ℕ) (hf : 1 ≤ f)
    (hg : g < 2 * bVal a f * (D.BVal a f) ^ ((D.δ + 1) ^ ν)) :
    D.MVal a f < D.N0Val a f ∧ D.SVal a f g < D.NVal a f ∧ D.TVal a f < D.NVal a f := by
  set b := bVal a f
  set B := D.BVal a f
  have hb_ge4 : 4 ≤ b := by unfold b bVal; nlinarith
  have ha_lt_b : a < b := by unfold b bVal; nlinarith
  have hB_ge4 := D.BVal_ge_four a f hf
  have hbleB := D.bVal_le_BVal a f hf
  have hM_lt : D.MVal a f < D.N0Val a f := by
    unfold MVal maskVal N0Val
    exact sum_digits_lt_pow _ _ fun j _ => by split_ifs <;> omega
  have hB_gt_3 : 2 * D.δ.factorial * D.L * (3 * b) ^ D.δ < B := by
    have h1 := D.β_gt
    have h3le : 3 ≤ ν + 2 := by have := D.hν; omega
    have h3pow : 3 ^ D.δ ≤ (ν + 2) ^ D.δ := Nat.pow_le_pow_left h3le _
    calc 2 * D.δ.factorial * D.L * (3 * b) ^ D.δ
        = (2 * D.δ.factorial * D.L * 3 ^ D.δ) * b ^ D.δ := by rw [mul_pow]; ring
      _ ≤ (2 * D.δ.factorial * D.L * (ν + 2) ^ D.δ) * b ^ D.δ := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3pow)
      _ < D.β * b ^ D.δ := Nat.mul_lt_mul_of_pos_right h1 (pow_pos (by omega) _)
      _ = B := rfl
  -- Bound T < N
  have hT_lt : D.TVal a f < D.NVal a f := by
    unfold TVal NVal N1Val
    have h1 : D.MVal a f + (B - 2) * B ^ ((D.δ + 1) ^ (ν + 1)) * D.N0Val a f <
        D.N0Val a f + (B - 2) * B ^ ((D.δ + 1) ^ (ν + 1)) * D.N0Val a f := by omega
    have h2 : 1 + (B - 2) * B ^ ((D.δ + 1) ^ (ν + 1)) ≤ B ^ ((D.δ + 1) ^ (ν + 1) + 1) := by
      rw [pow_succ' B ((D.δ + 1) ^ (ν + 1))]
      have hpow_pos : 1 ≤ B ^ ((D.δ + 1) ^ (ν + 1)) := Nat.one_le_pow _ _ (by omega)
      zify [show 2 ≤ B by omega]
      nlinarith
    have hexp_le : (D.δ + 1) ^ (ν + 1) + 1 ≤ (2 * D.δ + 1) * (D.δ + 1) ^ ν + 1 := by
      rw [pow_succ']
      have : 1 ≤ (D.δ + 1) ^ ν := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have h3 : B ^ ((D.δ + 1) ^ (ν + 1) + 1) ≤ 4 * B ^ ((2 * D.δ + 1) * (D.δ + 1) ^ ν + 1) := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ B) hexp_le
      omega
    have hN0_pos : 0 < D.N0Val a f := pow_pos (by omega) _
    calc D.MVal a f + (B - 2) * B ^ ((D.δ + 1) ^ (ν + 1)) * D.N0Val a f
        < (1 + (B - 2) * B ^ ((D.δ + 1) ^ (ν + 1))) * D.N0Val a f := by
            have : D.N0Val a f + (B - 2) * B ^ ((D.δ + 1) ^ (ν + 1)) * D.N0Val a f =
                (1 + (B - 2) * B ^ ((D.δ + 1) ^ (ν + 1))) * D.N0Val a f := by ring
            omega
      _ ≤ B ^ ((D.δ + 1) ^ (ν + 1) + 1) * D.N0Val a f := Nat.mul_le_mul_right _ h2
      _ ≤ (4 * B ^ ((2 * D.δ + 1) * (D.δ + 1) ^ ν + 1)) * D.N0Val a f := Nat.mul_le_mul_right _ h3
      _ = D.N0Val a f * (4 * B ^ ((2 * D.δ + 1) * (D.δ + 1) ^ ν + 1)) := mul_comm _ _
  -- Bound KVal
  have hc_lt : D.cVal a f g < 3 * b * B ^ ((D.δ + 1) ^ ν) := by
    unfold cVal
    have h1 : 1 + a * B ≤ b * B := by
      have : a + 1 ≤ b := ha_lt_b
      nlinarith
    have h2 : B ≤ B ^ ((D.δ + 1) ^ ν) :=
      Nat.le_self_pow (by exact ne_of_gt (Nat.one_le_pow _ _ (by omega))) B
    have h3 : b * B ≤ b * B ^ ((D.δ + 1) ^ ν) := Nat.mul_le_mul_left _ h2
    have h4 : 3 * b * B ^ ((D.δ + 1) ^ ν) = b * B ^ ((D.δ + 1) ^ ν) + 2 * b * B ^ ((D.δ + 1) ^ ν) := by ring
    change 1 + a * B + g < 3 * b * B ^ ((D.δ + 1) ^ ν)
    omega
  have hcoeffs_lt : D.coeffsVal B ≤ (D.δ.factorial : ℤ) * (D.L : ℤ) * (B : ℤ) ^ ((D.δ + 1) ^ (ν + 1)) := by
    unfold coeffsVal
    calc ∑ s ∈ P.support, _
        ≤ ∑ s ∈ P.support, (D.δ.factorial : ℤ) * ((P.coeff s).natAbs : ℤ) * (B : ℤ) ^ ((D.δ + 1) ^ (ν + 1)) := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hsum_s_le : ∑ i : Fin (ν + 1), s i ≤ D.δ := by
            unfold δ; rw [MvPolynomial.totalDegree]
            have h1 : (∑ i : Fin (ν + 1), s i) = s.sum fun _ e => e := by
              rw [Finsupp.sum]
              exact (Finset.sum_subset (Finset.subset_univ s.support) fun i _ hi => by simpa using hi).symm
            rw [h1]; exact Finset.le_sup (f := fun s => s.sum fun _ e => e) hs
          have hfact : (∏ i : Fin (ν + 1), ((s i).factorial : ℤ)) *
              ((D.δ - ∑ i : Fin (ν + 1), s i).factorial : ℤ) ≤ (D.δ.factorial : ℤ) := by
            have hcast : (∏ i : Fin (ν + 1), ((s i).factorial : ℤ)) =
                ((∏ i : Fin (ν + 1), (s i).factorial : ℕ) : ℤ) := by push_cast; rfl
            rw [hcast]; exact_mod_cast fact_prod_le_factorial (ν + 1) D.δ s hsum_s_le
          have hpow : (B : ℤ) ^ ((D.δ + 1) ^ (ν + 1) - ∑ i : Fin (ν + 1), s i * (D.δ + 1) ^ i.val) ≤
              (B : ℤ) ^ ((D.δ + 1) ^ (ν + 1)) :=
            pow_le_pow_right₀ (by omega) (Nat.sub_le _ _)
          have hcoeff_le : P.coeff s ≤ ((P.coeff s).natAbs : ℤ) := Int.le_natAbs
          have hnonneg_f : 0 ≤ (∏ i : Fin (ν + 1), ((s i).factorial : ℤ)) *
              ((D.δ - ∑ i : Fin (ν + 1), s i).factorial : ℤ) := by positivity
          have hstep1 : (∏ i : Fin (ν + 1), ((s i).factorial : ℤ)) *
              ((D.δ - ∑ i : Fin (ν + 1), s i).factorial : ℤ) * P.coeff s ≤
              (D.δ.factorial : ℤ) * ((P.coeff s).natAbs : ℤ) := by
            calc _ ≤ (∏ i : Fin (ν + 1), ((s i).factorial : ℤ)) *
                    ((D.δ - ∑ i : Fin (ν + 1), s i).factorial : ℤ) * ((P.coeff s).natAbs : ℤ) :=
                  mul_le_mul_of_nonneg_left hcoeff_le hnonneg_f
              _ ≤ (D.δ.factorial : ℤ) * ((P.coeff s).natAbs : ℤ) :=
                  mul_le_mul_of_nonneg_right hfact (by positivity)
          exact mul_le_mul hstep1 hpow (by positivity) (by positivity)
      _ = (D.δ.factorial : ℤ) * (D.L : ℤ) * (B : ℤ) ^ ((D.δ + 1) ^ (ν + 1)) := by
          unfold L; rw [← Finset.sum_mul, ← Finset.mul_sum]; push_cast; rfl
  have hprod_lt : 2 * ((D.cVal a f g : ℤ) ^ D.δ * D.coeffsVal B) <
      (B : ℤ) ^ ((2 * D.δ + 1) * (D.δ + 1) ^ ν + 1) := by
    have hc_pow : (D.cVal a f g : ℤ) ^ D.δ < ((3 * b : ℕ) : ℤ) ^ D.δ * ((B : ℤ) ^ ((D.δ + 1) ^ ν)) ^ D.δ := by
      rw [← mul_pow]
      exact pow_lt_pow_left₀ (by exact_mod_cast hc_lt) (by positivity) (by have := D.δ_pos; omega)
    have hcoeff_pos := D.coeffsVal_pos a f hf
    have h1 : 2 * ((D.cVal a f g : ℤ) ^ D.δ * D.coeffsVal B) <
        (2 * (D.δ.factorial : ℤ) * (D.L : ℤ) * ((3 * b : ℕ) : ℤ) ^ D.δ) *
        (B : ℤ) ^ ((2 * D.δ + 1) * (D.δ + 1) ^ ν) := by
      have hexp : ((B : ℤ) ^ ((D.δ + 1) ^ ν)) ^ D.δ * (B : ℤ) ^ ((D.δ + 1) ^ (ν + 1)) =
          (B : ℤ) ^ ((2 * D.δ + 1) * (D.δ + 1) ^ ν) := by
        rw [← pow_mul, ← pow_add]
        congr 1; rw [pow_succ']; ring
      calc 2 * ((D.cVal a f g : ℤ) ^ D.δ * D.coeffsVal B)
          < 2 * ((((3 * b : ℕ) : ℤ) ^ D.δ * ((B : ℤ) ^ ((D.δ + 1) ^ ν)) ^ D.δ) * D.coeffsVal B) := by
            exact mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hc_pow hcoeff_pos) (by omega)
        _ ≤ 2 * ((((3 * b : ℕ) : ℤ) ^ D.δ * ((B : ℤ) ^ ((D.δ + 1) ^ ν)) ^ D.δ) *
              ((D.δ.factorial : ℤ) * (D.L : ℤ) * (B : ℤ) ^ ((D.δ + 1) ^ (ν + 1)))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcoeffs_lt (by positivity)) (by omega)
        _ = (2 * (D.δ.factorial : ℤ) * (D.L : ℤ) * ((3 * b : ℕ) : ℤ) ^ D.δ) *
              (((B : ℤ) ^ ((D.δ + 1) ^ ν)) ^ D.δ * (B : ℤ) ^ ((D.δ + 1) ^ (ν + 1))) := by ring
        _ = (2 * (D.δ.factorial : ℤ) * (D.L : ℤ) * ((3 * b : ℕ) : ℤ) ^ D.δ) *
              (B : ℤ) ^ ((2 * D.δ + 1) * (D.δ + 1) ^ ν) := by rw [hexp]
    have hB_gt_3Z : 2 * (D.δ.factorial : ℤ) * (D.L : ℤ) * ((3 * b : ℕ) : ℤ) ^ D.δ < (B : ℤ) := by
      exact_mod_cast hB_gt_3
    calc 2 * ((D.cVal a f g : ℤ) ^ D.δ * D.coeffsVal B)
        < (B : ℤ) * (B : ℤ) ^ ((2 * D.δ + 1) * (D.δ + 1) ^ ν) :=
          lt_trans h1 (mul_lt_mul_of_pos_right hB_gt_3Z (by positivity))
      _ = (B : ℤ) ^ ((2 * D.δ + 1) * (D.δ + 1) ^ ν + 1) := by rw [pow_succ']
  have hgeom_lt : 2 * (∑ j ∈ Finset.range ((2 * D.δ + 1) * (D.δ + 1) ^ ν + 1),
      ((B / 2 : ℕ) : ℤ) * (B : ℤ) ^ j) < 2 * (B : ℤ) ^ ((2 * D.δ + 1) * (D.δ + 1) ^ ν + 1) := by
    have h2Bh : 2 * (B / 2) = B := by
      rw [D.BVal_div_two]; unfold B BVal; rw [D.β_eq_two_mul_βHalf]; ring
    have hle_sum : ∑ j ∈ Finset.range ((2 * D.δ + 1) * (D.δ + 1) ^ ν + 1), (B / 2) * B ^ j <
        B ^ ((2 * D.δ + 1) * (D.δ + 1) ^ ν + 1) :=
      sum_digits_lt_pow _ _ fun _ _ => by omega
    have hle_sumZ : ∑ j ∈ Finset.range ((2 * D.δ + 1) * (D.δ + 1) ^ ν + 1),
        ((B / 2 : ℕ) : ℤ) * (B : ℤ) ^ j < (B : ℤ) ^ ((2 * D.δ + 1) * (D.δ + 1) ^ ν + 1) := by
      exact_mod_cast hle_sum
    linarith
  have h2K_lt : 2 * D.KVal a f g < 3 * B ^ ((2 * D.δ + 1) * (D.δ + 1) ^ ν + 1) := by
    have hKcast : (D.KVal a f g : ℤ) = D.KValZ a f g :=
      Int.toNat_of_nonneg (le_of_lt (D.KValZ_pos a f g hf))
    have hZ : (2 * D.KVal a f g : ℤ) < 3 * (B : ℤ) ^ ((2 * D.δ + 1) * (D.δ + 1) ^ ν + 1) := by
      rw [hKcast]; unfold KValZ; linarith
    exact_mod_cast hZ
  have hg_lt_N0 : g < D.N0Val a f := by
    have h2b_le_B : 2 * b ≤ B := by
      have hβ4 := D.β_ge_four
      have hbpow : b ≤ b ^ D.δ := Nat.le_self_pow (by have := D.δ_pos; omega) b
      unfold B BVal; nlinarith
    calc g < 2 * b * B ^ ((D.δ + 1) ^ ν) := hg
      _ ≤ B * B ^ ((D.δ + 1) ^ ν) := Nat.mul_le_mul_right _ h2b_le_B
      _ = D.N0Val a f := by unfold N0Val; rw [pow_succ']
  have hS_lt : D.SVal a f g < D.NVal a f := by
    unfold SVal NVal N1Val
    have hN0_pos : 0 < D.N0Val a f := pow_pos (by omega) _
    have h1 : 1 + 2 * D.KVal a f g ≤ 4 * B ^ ((2 * D.δ + 1) * (D.δ + 1) ^ ν + 1) := by
      have hpow_pos : 1 ≤ B ^ ((2 * D.δ + 1) * (D.δ + 1) ^ ν + 1) := Nat.one_le_pow _ _ (by omega)
      omega
    calc g + 2 * D.KVal a f g * D.N0Val a f
        < D.N0Val a f + 2 * D.KVal a f g * D.N0Val a f := by omega
      _ = D.N0Val a f * (1 + 2 * D.KVal a f g) := by ring
      _ ≤ D.N0Val a f * (4 * B ^ ((2 * D.δ + 1) * (D.δ + 1) ^ ν + 1)) := Nat.mul_le_mul_left _ h1
  exact ⟨hM_lt, hS_lt, hT_lt⟩

/-! ### Value Polynomial Evaluation (`Lemma 1.8`) -/

lemma value_poly_iff_noCarry {K : ℕ} (hK1 : 1 ≤ K) (z : Fin (ν + 1) → ℕ)
    (hB_bound : 2 * D.δ.factorial * D.L * (1 + ∑ i : Fin (ν + 1), z i) ^ D.δ < 2 ^ K) :
    let B := 2 ^ K
    let c := 1 + ∑ i : Fin (ν + 1), z i * B ^ ((D.δ + 1) ^ i.val)
    let KV : ℤ := (c : ℤ) ^ D.δ * D.coeffsVal B +
      ∑ j ∈ Finset.range ((2 * D.δ + 1) * (D.δ + 1) ^ ν + 1), ((B / 2 : ℕ) : ℤ) * (B : ℤ) ^ j
    0 ≤ KV ∧
      (MvPolynomial.eval (fun i => (z i : ℤ)) P = 0 ↔
        noCarry KV.toNat ((B / 2 - 1) * B ^ ((D.δ + 1) ^ (ν + 1)))) := by
  dsimp only
  set B := 2 ^ K with hB_def
  set c := 1 + ∑ i : Fin (ν + 1), z i * B ^ ((D.δ + 1) ^ i.val) with hc_def
  set M_deg := (2 * D.δ + 1) * (D.δ + 1) ^ ν with hMdeg_def
  set KV : ℤ := (c : ℤ) ^ D.δ * D.coeffsVal B +
    ∑ j ∈ Finset.range (M_deg + 1), ((B / 2 : ℕ) : ℤ) * (B : ℤ) ^ j with hKV_def
  have hB_even : 2 * (B / 2) = B := by
    rw [hB_def]
    have : 2 ^ K = 2 * 2 ^ (K - 1) := by rw [← pow_succ', Nat.sub_add_cancel hK1]
    rw [this, Nat.mul_div_right _ (by omega)]
  have hBh_pos : 1 ≤ B / 2 := by
    have : 2 ≤ B := by rw [hB_def]; exact Nat.le_self_pow (by omega) 2
    omega
  -- Expand c^δ * coeffsVal B by grouping by B-exponent j ∈ [0, M_deg]
  let expOf : (Fin D.δ → Option (Fin (ν + 1))) → (Fin (ν + 1) →₀ ℕ) → ℕ :=
    fun φ t => (D.δ + 1) ^ (ν + 1) + ∑ i : Fin (ν + 1), multiIdx φ i * (D.δ + 1) ^ i.val -
      ∑ i : Fin (ν + 1), t i * (D.δ + 1) ^ i.val
  let termOf : (Fin D.δ → Option (Fin (ν + 1))) → (Fin (ν + 1) →₀ ℕ) → ℤ :=
    fun φ t =>
      (∏ i : Fin (ν + 1), (z i : ℤ) ^ multiIdx φ i) *
      ((∏ i : Fin (ν + 1), ((t i).factorial : ℤ)) *
        ((D.δ - ∑ i : Fin (ν + 1), t i).factorial : ℤ) * P.coeff t)
  have hexp_le_M : ∀ φ, ∀ t ∈ P.support, expOf φ t ≤ M_deg := by
    intro φ t _
    have h1 := multiIdx_weighted_sum_le_mul (multiIdx φ) (multiIdx_sum_le φ)
    have h2 : (D.δ + 1) ^ (ν + 1) + D.δ * (D.δ + 1) ^ ν = M_deg := by
      rw [hMdeg_def, pow_succ']; ring
    dsimp only [expOf]
    omega
  have htsum_lt : ∀ t ∈ P.support, ∑ i : Fin (ν + 1), t i * (D.δ + 1) ^ i.val < (D.δ + 1) ^ (ν + 1) := by
    intro t ht
    have hsum_t_le : ∑ i : Fin (ν + 1), t i ≤ D.δ := by
      unfold δ; rw [MvPolynomial.totalDegree]
      have h1 : (∑ i : Fin (ν + 1), t i) = t.sum fun _ e => e := by
        rw [Finsupp.sum]
        exact (Finset.sum_subset (Finset.subset_univ t.support) fun i _ hi => by simpa using hi).symm
      rw [h1]; exact Finset.le_sup (f := fun s => s.sum fun _ e => e) ht
    exact multiIdx_weighted_sum_lt t hsum_t_le
  -- Define digit coefficient C_j
  let Cdig : ℕ → ℤ := fun j =>
    ∑ φ : Fin D.δ → Option (Fin (ν + 1)), ∑ t ∈ P.support,
      if expOf φ t = j then termOf φ t else 0
  have hprod_expand : (c : ℤ) ^ D.δ * D.coeffsVal B =
      ∑ j ∈ Finset.range (M_deg + 1), Cdig j * (B : ℤ) ^ j := by
    -- First expand (c : ℤ)^δ via sum_pow_eq_sum_fun
    have hc_sum : (c : ℤ) = ∑ o : Option (Fin (ν + 1)),
        Option.elim o (1 : ℤ) (fun i => (z i : ℤ) * (B : ℤ) ^ ((D.δ + 1) ^ i.val)) := by
      rw [Fintype.sum_option, hc_def]
      push_cast; rfl
    rw [hc_sum, sum_pow_eq_sum_fun]
    have hphi_prod : ∀ φ : Fin D.δ → Option (Fin (ν + 1)),
        ∏ k : Fin D.δ, Option.elim (φ k) (1 : ℤ) (fun i => (z i : ℤ) * (B : ℤ) ^ ((D.δ + 1) ^ i.val)) =
        (∏ i : Fin (ν + 1), (z i : ℤ) ^ multiIdx φ i) *
        (B : ℤ) ^ (∑ i : Fin (ν + 1), multiIdx φ i * (D.δ + 1) ^ i.val) := by
      intro φ
      rw [prod_option_eq_multiIdx (fun i => (z i : ℤ) * (B : ℤ) ^ ((D.δ + 1) ^ i.val)) φ]
      simp_rw [mul_pow, ← pow_mul, Finset.prod_mul_distrib]
      congr 1
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    simp_rw [hphi_prod]
    unfold coeffsVal
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hrearr : ∀ φ : Fin D.δ → Option (Fin (ν + 1)), ∀ t ∈ P.support,
        ((∏ i : Fin (ν + 1), (z i : ℤ) ^ multiIdx φ i) *
          (B : ℤ) ^ (∑ i : Fin (ν + 1), multiIdx φ i * (D.δ + 1) ^ i.val)) *
        ((∏ i : Fin (ν + 1), ((t i).factorial : ℤ)) *
          ((D.δ - ∑ i : Fin (ν + 1), t i).factorial : ℤ) * P.coeff t *
          (B : ℤ) ^ ((D.δ + 1) ^ (ν + 1) - ∑ i : Fin (ν + 1), t i * (D.δ + 1) ^ i.val)) =
        termOf φ t * (B : ℤ) ^ (expOf φ t) := by
      intro φ t ht
      have hlt := htsum_lt t ht
      have hexp_eq : ∑ i : Fin (ν + 1), multiIdx φ i * (D.δ + 1) ^ i.val +
          ((D.δ + 1) ^ (ν + 1) - ∑ i : Fin (ν + 1), t i * (D.δ + 1) ^ i.val) = expOf φ t := by
        dsimp only [expOf]; omega
      calc _ = termOf φ t * ((B : ℤ) ^ (∑ i : Fin (ν + 1), multiIdx φ i * (D.δ + 1) ^ i.val) *
              (B : ℤ) ^ ((D.δ + 1) ^ (ν + 1) - ∑ i : Fin (ν + 1), t i * (D.δ + 1) ^ i.val)) := by
              dsimp only [termOf]; ring
        _ = termOf φ t * (B : ℤ) ^ (expOf φ t) := by rw [← pow_add, hexp_eq]
    trans ∑ φ : Fin D.δ → Option (Fin (ν + 1)), ∑ t ∈ P.support, termOf φ t * (B : ℤ) ^ (expOf φ t)
    · refine Finset.sum_congr rfl fun φ _ => Finset.sum_congr rfl fun t ht => hrearr φ t ht
    · -- Group by j = expOf φ t ∈ range (M_deg + 1)
      have hfiber : ∀ φ : Fin D.δ → Option (Fin (ν + 1)), ∀ t ∈ P.support,
          termOf φ t * (B : ℤ) ^ (expOf φ t) =
          ∑ j ∈ Finset.range (M_deg + 1), (if expOf φ t = j then termOf φ t else 0) * (B : ℤ) ^ j := by
        intro φ t ht
        have hmem : expOf φ t ∈ Finset.range (M_deg + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le (hexp_le_M φ t ht))
        rw [Finset.sum_eq_single (expOf φ t)]
        · simp
        · intro j _ hj; simp [hj.symm]
        · intro hnot; exact (hnot hmem).elim
      simp_rw [Finset.sum_congr rfl fun t ht => hfiber _ t ht]
      trans ∑ φ : Fin D.δ → Option (Fin (ν + 1)), ∑ j ∈ Finset.range (M_deg + 1),
          (∑ t ∈ P.support, if expOf φ t = j then termOf φ t else 0) * (B : ℤ) ^ j
      · refine Finset.sum_congr rfl fun φ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [Cdig]; rw [Finset.sum_mul]
  -- Bound |Cdig j| < B / 2 for every j
  have hCdig_abs : ∀ j, |Cdig j| < (B / 2 : ℕ) := by
    intro j
    have h1 : |Cdig j| ≤ ∑ φ : Fin D.δ → Option (Fin (ν + 1)), ∑ t ∈ P.support, |termOf φ t| := by
      dsimp only [Cdig]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun φ _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
      split_ifs
      · exact le_rfl
      · simp
    have h2 : ∑ φ : Fin D.δ → Option (Fin (ν + 1)), ∑ t ∈ P.support, |termOf φ t| ≤
        (D.δ.factorial : ℤ) * (D.L : ℤ) * ((1 + ∑ i : Fin (ν + 1), z i : ℕ) : ℤ) ^ D.δ := by
      have hterm_le : ∀ φ, ∀ t ∈ P.support,
          |termOf φ t| ≤ (∏ i : Fin (ν + 1), (z i : ℤ) ^ multiIdx φ i) *
            ((D.δ.factorial : ℤ) * ((P.coeff t).natAbs : ℤ)) := by
        intro φ t ht
        have hsum_t_le : ∑ i : Fin (ν + 1), t i ≤ D.δ := by
          unfold δ; rw [MvPolynomial.totalDegree]
          have h1 : (∑ i : Fin (ν + 1), t i) = t.sum fun _ e => e := by
            rw [Finsupp.sum]
            exact (Finset.sum_subset (Finset.subset_univ t.support) fun i _ hi => by simpa using hi).symm
          rw [h1]; exact Finset.le_sup (f := fun s => s.sum fun _ e => e) ht
        have hfact : (∏ i : Fin (ν + 1), ((t i).factorial : ℤ)) *
            ((D.δ - ∑ i : Fin (ν + 1), t i).factorial : ℤ) ≤ (D.δ.factorial : ℤ) := by
          have hcast : (∏ i : Fin (ν + 1), ((t i).factorial : ℤ)) =
              ((∏ i : Fin (ν + 1), (t i).factorial : ℕ) : ℤ) := by push_cast; rfl
          rw [hcast]; exact_mod_cast fact_prod_le_factorial (ν + 1) D.δ t hsum_t_le
        dsimp only [termOf]
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), Int.abs_eq_natAbs]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfact (by positivity)) (by positivity)
      calc ∑ φ, ∑ t ∈ P.support, |termOf φ t|
          ≤ ∑ φ, ∑ t ∈ P.support, (∏ i : Fin (ν + 1), (z i : ℤ) ^ multiIdx φ i) *
              ((D.δ.factorial : ℤ) * ((P.coeff t).natAbs : ℤ)) :=
            Finset.sum_le_sum fun φ _ => Finset.sum_le_sum fun t ht => hterm_le φ t ht
        _ = (D.δ.factorial : ℤ) * (D.L : ℤ) *
              ∑ φ : Fin D.δ → Option (Fin (ν + 1)), ∏ i : Fin (ν + 1), (z i : ℤ) ^ multiIdx φ i := by
            have hinner : ∀ φ : Fin D.δ → Option (Fin (ν + 1)),
                ∑ t ∈ P.support, (∏ i : Fin (ν + 1), (z i : ℤ) ^ multiIdx φ i) *
                  ((D.δ.factorial : ℤ) * ((P.coeff t).natAbs : ℤ)) =
                (D.δ.factorial : ℤ) * (D.L : ℤ) * (∏ i : Fin (ν + 1), (z i : ℤ) ^ multiIdx φ i) := by
              intro φ
              rw [← Finset.mul_sum, ← Finset.mul_sum]
              unfold L; push_cast; ring
            simp_rw [hinner, ← Finset.mul_sum]
        _ = (D.δ.factorial : ℤ) * (D.L : ℤ) * ((1 + ∑ i : Fin (ν + 1), z i : ℕ) : ℤ) ^ D.δ := by
            congr 1
            have hzsum : ((1 + ∑ i : Fin (ν + 1), z i : ℕ) : ℤ) =
                ∑ o : Option (Fin (ν + 1)), Option.elim o (1 : ℤ) (fun i => (z i : ℤ)) := by
              rw [Fintype.sum_option]; push_cast; rfl
            rw [hzsum, sum_pow_eq_sum_fun]
            refine Finset.sum_congr rfl fun φ _ => (prod_option_eq_multiIdx (fun i => (z i : ℤ)) φ).symm
    have hB_boundZ : 2 * ((D.δ.factorial : ℤ) * (D.L : ℤ) * ((1 + ∑ i : Fin (ν + 1), z i : ℕ) : ℤ) ^ D.δ) < (B : ℤ) := by
      have hnat : 2 * D.δ.factorial * D.L * (1 + ∑ i : Fin (ν + 1), z i) ^ D.δ < B := hB_bound
      have hcast : ((2 * D.δ.factorial * D.L * (1 + ∑ i : Fin (ν + 1), z i) ^ D.δ : ℕ) : ℤ) < (B : ℤ) := by
        exact_mod_cast hnat
      have hlhs : ((2 * D.δ.factorial * D.L * (1 + ∑ i : Fin (ν + 1), z i) ^ D.δ : ℕ) : ℤ) =
          2 * ((D.δ.factorial : ℤ) * (D.L : ℤ) * ((1 + ∑ i : Fin (ν + 1), z i : ℕ) : ℤ) ^ D.δ) := by
        push_cast; ring
      linarith
    have h2BhZ : (2 : ℤ) * ((B / 2 : ℕ) : ℤ) = (B : ℤ) := by exact_mod_cast hB_even
    linarith
  -- Compute Cdig ((δ + 1)^(ν + 1)) = δ! * eval z P
  have hCdig_target : Cdig ((D.δ + 1) ^ (ν + 1)) = (D.δ.factorial : ℤ) * MvPolynomial.eval (fun i => (z i : ℤ)) P := by
    dsimp only [Cdig]
    rw [Finset.sum_comm, MvPolynomial.eval_eq', Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have hsum_t_le : ∑ i : Fin (ν + 1), t i ≤ D.δ := by
      unfold δ; rw [MvPolynomial.totalDegree]
      have h1 : (∑ i : Fin (ν + 1), t i) = t.sum fun _ e => e := by
        rw [Finsupp.sum]
        exact (Finset.sum_subset (Finset.subset_univ t.support) fun i _ hi => by simpa using hi).symm
      rw [h1]; exact Finset.le_sup (f := fun s => s.sum fun _ e => e) ht
    have hiff : ∀ φ : Fin D.δ → Option (Fin (ν + 1)), expOf φ t = (D.δ + 1) ^ (ν + 1) ↔ multiIdx φ = t := by
      intro φ
      have hlt := htsum_lt t ht
      constructor
      · intro heq
        have hsum_eq : ∑ i : Fin (ν + 1), multiIdx φ i * (D.δ + 1) ^ i.val =
            ∑ i : Fin (ν + 1), t i * (D.δ + 1) ^ i.val := by dsimp only [expOf] at heq; omega
        have hfun := base_repr_inj
          (fun i => by
            have := Finset.single_le_sum (f := fun j => multiIdx φ j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            have := multiIdx_sum_le φ; omega)
          (fun i => by
            have := Finset.single_le_sum (f := fun j => t j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            omega)
          hsum_eq
        exact Finsupp.ext (congrFun hfun)
      · intro hmt
        dsimp only [expOf]; rw [hmt]; omega
    simp_rw [hiff]
    rw [← Finset.sum_filter]
    have hconst : ∀ φ ∈ Finset.univ.filter (fun φ : Fin D.δ → Option (Fin (ν + 1)) => multiIdx φ = t),
        termOf φ t = (∏ i : Fin (ν + 1), (z i : ℤ) ^ t i) *
          ((∏ i : Fin (ν + 1), ((t i).factorial : ℤ)) *
            ((D.δ - ∑ i : Fin (ν + 1), t i).factorial : ℤ) * P.coeff t) := by
      intro φ hφ
      dsimp only [termOf]
      rw [(Finset.mem_filter.mp hφ).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    change (multinomialCount (ν + 1) D.δ t : ℤ) * _ = _
    have hmc : (multinomialCount (ν + 1) D.δ t : ℤ) *
        (∏ i : Fin (ν + 1), ((t i).factorial : ℤ)) *
        ((D.δ - ∑ i : Fin (ν + 1), t i).factorial : ℤ) = (D.δ.factorial : ℤ) := by
      have hcast : (∏ i : Fin (ν + 1), ((t i).factorial : ℤ)) =
          ((∏ i : Fin (ν + 1), (t i).factorial : ℕ) : ℤ) := by push_cast; rfl
      rw [hcast]
      exact_mod_cast multinomialCount_mul_fact (ν + 1) D.δ t hsum_t_le
    calc (multinomialCount (ν + 1) D.δ t : ℤ) *
          ((∏ i : Fin (ν + 1), (z i : ℤ) ^ t i) *
            ((∏ i : Fin (ν + 1), ((t i).factorial : ℤ)) *
              ((D.δ - ∑ i : Fin (ν + 1), t i).factorial : ℤ) * P.coeff t))
        = ((multinomialCount (ν + 1) D.δ t : ℤ) *
            (∏ i : Fin (ν + 1), ((t i).factorial : ℤ)) *
            ((D.δ - ∑ i : Fin (ν + 1), t i).factorial : ℤ)) *
          (P.coeff t * ∏ i : Fin (ν + 1), (z i : ℤ) ^ t i) := by ring
      _ = (D.δ.factorial : ℤ) * (P.coeff t * ∏ i : Fin (ν + 1), (z i : ℤ) ^ t i) := by rw [hmc]
  -- Assemble the exact base-B expansion of KV with digits d_j = (Cdig j + B/2).toNat ∈ [1, B - 1]
  have hKV_digits : KV = ∑ j ∈ Finset.range (M_deg + 1), (Cdig j + (B / 2 : ℕ)) * (B : ℤ) ^ j := by
    rw [hKV_def, hprod_expand, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  let dig : ℕ → ℕ := fun j => (Cdig j + ((B / 2 : ℕ) : ℤ)).toNat
  have hdig_pos : ∀ j, 1 ≤ dig j := fun j => by
    have hlt := (abs_lt.mp (hCdig_abs j)).1
    dsimp only [dig]; omega
  have hdig_lt : ∀ j, dig j < B := fun j => by
    have hlt := (abs_lt.mp (hCdig_abs j)).2
    dsimp only [dig]; omega
  have hdig_cast : ∀ j, (dig j : ℤ) = Cdig j + ((B / 2 : ℕ) : ℤ) := fun j =>
    Int.toNat_of_nonneg (by have := (abs_lt.mp (hCdig_abs j)).1; omega)
  have hKV_nat : KV = ((∑ j ∈ Finset.range (M_deg + 1), dig j * B ^ j : ℕ) : ℤ) := by
    rw [hKV_digits, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Nat.cast_mul, Nat.cast_pow, hdig_cast]
  refine ⟨by rw [hKV_nat]; positivity, ?_⟩
  have hKV_toNat : KV.toNat = ∑ j ∈ Finset.range (M_deg + 1), dig j * B ^ j := by
    rw [hKV_nat, Int.toNat_natCast]
  -- Write (B/2 - 1) * B^((δ+1)^(ν+1)) as a base-B sum over range (M_deg + 1)
  set idxT := (D.δ + 1) ^ (ν + 1) with hidxT_def
  have hidxT_le : idxT ≤ M_deg := by
    rw [hidxT_def, hMdeg_def, pow_succ']
    have : 1 ≤ (D.δ + 1) ^ ν := Nat.one_le_pow _ _ (by omega)
    nlinarith
  let maskDig : ℕ → ℕ := fun j => if j = idxT then B / 2 - 1 else 0
  have hmask_sum : (B / 2 - 1) * B ^ idxT = ∑ j ∈ Finset.range (M_deg + 1), maskDig j * B ^ j := by
    rw [Finset.sum_eq_single idxT]
    · simp [maskDig]
    · intro j _ hj; simp [maskDig, hj]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
  rw [hKV_toNat, hmask_sum, hB_def]
  rw [noCarry_base_sum (M_deg + 1) dig maskDig (fun j _ => hdig_lt j) (fun j _ => by
    dsimp only [maskDig]; split_ifs <;> omega)]
  have hiff_idx : (∀ j < M_deg + 1, noCarry (dig j) (maskDig j)) ↔ noCarry (dig idxT) (B / 2 - 1) := by
    constructor
    · intro h; simpa [maskDig] using h idxT (by omega)
    · intro h j _
      dsimp only [maskDig]
      split_ifs with hj
      · subst hj; exact h
      · exact noCarry_zero_right _
  rw [hiff_idx]
  -- For 1 ≤ dig idxT < 2^K and B/2 - 1 = 2^(K-1) - 1:
  -- noCarry (dig idxT) (2^(K-1) - 1) ↔ 2^(K-1) ∣ dig idxT ↔ dig idxT = 2^(K-1) = B/2 ↔ Cdig idxT = 0!
  have hBh_pow : B / 2 = 2 ^ (K - 1) := by
    rw [hB_def]
    have : 2 ^ K = 2 * 2 ^ (K - 1) := by rw [← pow_succ', Nat.sub_add_cancel hK1]
    rw [this, Nat.mul_div_right _ (by omega)]
  rw [hBh_pow, noCarry_comm, noCarry_pow_two_sub_one (K - 1) (dig idxT)]
  constructor
  · intro hP0
    have hC0 : Cdig idxT = 0 := by rw [hidxT_def, hCdig_target, hP0, mul_zero]
    have hdig_eq : dig idxT = 2 ^ (K - 1) := by
      have hc := hdig_cast idxT
      rw [hC0, zero_add, hBh_pow] at hc
      exact_mod_cast hc
    rw [hdig_eq]
  · intro hdvd
    have hpos := hdig_pos idxT
    have hlt := hdig_lt idxT
    have h2 : 2 ^ K = 2 * 2 ^ (K - 1) := by rw [← pow_succ', Nat.sub_add_cancel hK1]
    have hdig_eq : dig idxT = 2 ^ (K - 1) := by
      rcases hdvd with ⟨q, hq⟩
      have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun hq0 => by
        rw [hq0, mul_zero] at hq; omega
      have hq_lt : q < 2 := by
        by_contra hge
        have : 2 * 2 ^ (K - 1) ≤ dig idxT := by rw [hq]; nlinarith
        omega
      have : q = 1 := by omega
      rw [hq, this, mul_one]
    have hC0 : Cdig idxT = 0 := by
      have hc := hdig_cast idxT
      rw [hdig_eq, hBh_pow] at hc
      linarith
    rw [hidxT_def, hCdig_target] at hC0
    have hfac_ne : (D.δ.factorial : ℤ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero D.δ
    exact (mul_eq_zero.mp hC0).resolve_left hfac_ne

/-! ### Theorem 1: The Coding Theorem (`Theorem 2.8` / `Theorem 1`) -/

/-- For any `a, Z : ℕ`, there exists `f ≥ Z` with `f ≥ 1` such that `bVal a f` is both a square
and a power of 2 (`Lemma 2.2`). -/
lemma exists_large_f_pow_two_sq (a Z : ℕ) :
    ∃ f : ℕ, Z ≤ f ∧ 1 ≤ f ∧
      (∃ s : ℕ, bVal a f = s ^ 2) ∧ (∃ k : ℕ, bVal a f = 2 ^ k) := by
  set m := 3 * (2 * a + 1) with hm_def
  have hm_pos : 1 ≤ m := by omega
  have hcop : Nat.Coprime 4 m := by
    have hodd : m % 2 = 1 := by omega
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact Nat.Coprime.pow_left 2 ((Nat.prime_two.coprime_iff_not_dvd).mpr (by omega))
  -- Pigeonhole on i ↦ 4^i % m for i : Fin (m + 1)
  have hnotinj : ¬ Function.Injective (fun i : Fin (m + 1) => (⟨4 ^ i.val % m, Nat.mod_lt _ (by omega)⟩ : Fin m)) := by
    intro hinj
    have := Fintype.card_le_of_injective _ hinj
    simp at this
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨i, j, hmod_fin, hne⟩
  have hmod_eq : 4 ^ i.val % m = 4 ^ j.val % m := congrArg Fin.val hmod_fin
  wlog hij : i.val < j.val generalizing i j
  · exact this j i hmod_fin.symm hne.symm hmod_eq.symm (by omega)
  set p := j.val - i.val with hp_def
  have hp_pos : 1 ≤ p := by omega
  have h4p_mod : 4 ^ p ≡ 1 [MOD m] := by
    have h1 : 4 ^ i.val * 4 ^ p ≡ 4 ^ i.val * 1 [MOD m] := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hij), mul_one]
      exact hmod_eq.symm
    exact Nat.ModEq.cancel_left_of_coprime (hcop.pow_left i.val).symm h1
  set t := m * Z + 1
  have h4pt_mod : 4 ^ (p * t) ≡ 1 [MOD m] := by
    rw [pow_mul]
    simpa using h4p_mod.pow t
  have h4pt_ge1 : 1 ≤ 4 ^ (p * t) := Nat.one_le_pow _ _ (by omega)
  have hdvd : m ∣ 4 ^ (p * t) - 1 := (Nat.modEq_iff_dvd' h4pt_ge1).mp h4pt_mod.symm
  rcases hdvd with ⟨f, hf⟩
  have h4pt_eq : 4 ^ (p * t) = m * f + 1 := by omega
  have hb_eq : bVal a f = 4 ^ (p * t) := by
    unfold bVal; rw [← hm_def]; omega
  have h4pt_gt : m * Z + 1 < 4 ^ (p * t) := by
    have h4lin : ∀ n : ℕ, n < 4 ^ n := by
      intro n; induction n with | zero => simp | succ k ih => rw [pow_succ]; omega
    have hpt : m * Z + 1 ≤ p * t := by
      have : t ≤ p * t := Nat.le_mul_of_pos_left t hp_pos
      omega
    exact lt_of_le_of_lt hpt (h4lin (p * t))
  have hf_geZ : Z ≤ f := by nlinarith
  have hf_ge1 : 1 ≤ f := by
    by_contra h0
    have hf0 : f = 0 := by omega
    rw [hf0, mul_zero] at h4pt_eq
    have hge4 : 4 ≤ 4 ^ (p * t) := by
      have hpt1 : 1 ≤ p * t := Nat.mul_pos hp_pos (by omega)
      exact Nat.le_self_pow (by omega) 4
    omega
  refine ⟨f, hf_geZ, hf_ge1, ⟨2 ^ (p * t), ?_⟩, ⟨2 * (p * t), ?_⟩⟩
  · rw [hb_eq, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  · rw [hb_eq, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]

/-- **Coding Theorem (`Theorem 1`)**:
Assuming `f ≥ 1` and `bVal a f = 2^kb`:
1. If `∃ z : Fin ν → ℕ` with `∀ i, z i < bVal a f`, `(∃ i, 1 ≤ z i)`, and `P(a, z) = 0`,
   then `∃ g ∈ [bVal a f, γ * (bVal a f)^α)` such that `YVal a f ∣ choose (2 * XVal a f g) (XVal a f g)`.
2. Conversely, if `g < 2 * γ * (bVal a f)^α` and `YVal a f ∣ choose (2 * XVal a f g) (XVal a f g)`,
   then `∃ z : Fin ν → ℕ` with `∀ i, z i < bVal a f` and `P(a, z) = 0`. -/
theorem coding_theorem_forward {a f kb : ℕ} (hf : 1 ≤ f) (hb2 : bVal a f = 2 ^ kb)
    {z : Fin ν → ℕ} (hz_lt : ∀ i, z i < bVal a f) (hz_pos : ∃ i, 1 ≤ z i)
    (hP : MvPolynomial.eval (Fin.cons (a : ℤ) (fun i => (z i : ℤ))) P = 0) :
    ∃ g : ℕ, bVal a f ≤ g ∧ g < D.γ * (bVal a f) ^ D.α ∧
      D.YVal a f ∣ (2 * D.XVal a f g).choose (D.XVal a f g) := by
  set b := bVal a f with hb_def
  set B := D.BVal a f with hB_def
  have ha_lt_b : a < b := by unfold b bVal; nlinarith
  have hB_pow : B = 2 ^ (2 * D.r + D.δ * kb) := by
    unfold B BVal β
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← hb_def, hb2, ← pow_mul, ← pow_add, mul_comm kb D.δ]
  set K := 2 * D.r + D.δ * kb with hK_def
  have hK1 : 1 ≤ K := by have := D.r_pos; omega
  have hkb_le_K : kb ≤ K := by
    have hδ1 := D.δ_pos
    have : kb ≤ D.δ * kb := Nat.le_mul_of_pos_left kb (by omega)
    omega
  -- Define code g = ∑ i : Fin ν, z i * B^((δ+1)^(i+1))
  let g : ℕ := ∑ i : Fin ν, z i * B ^ ((D.δ + 1) ^ (i.val + 1))
  -- Lower bound b ≤ g
  have hg_ge_b : b ≤ g := by
    rcases hz_pos with ⟨i0, hi0⟩
    have hterm : z i0 * B ^ ((D.δ + 1) ^ (i0.val + 1)) ≤ g :=
      Finset.single_le_sum (f := fun i : Fin ν => z i * B ^ ((D.δ + 1) ^ (i.val + 1)))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
    have hB_ge_b := D.bVal_le_BVal a f hf
    have hpow_ge_B : B ≤ B ^ ((D.δ + 1) ^ (i0.val + 1)) :=
      Nat.le_self_pow (ne_of_gt (Nat.one_le_pow _ _ (by omega))) B
    nlinarith
  -- Upper bound g < γ * b^α
  have hγbα : D.γ * b ^ D.α = b * B ^ ((D.δ + 1) ^ ν) := by
    unfold γ α B BVal
    rw [mul_pow, ← pow_mul, pow_succ']
    ring
  have hg_lt_γbα : g < D.γ * b ^ D.α := by
    rw [hγbα]
    -- Represent g as base-B sum over range ((δ+1)^ν + 1) with top digit < b
    let d : ℕ → ℕ := fun j =>
      if hj : ∃ i : Fin ν, (D.δ + 1) ^ (i.val + 1) = j then z (Classical.choose hj) else 0
    have hg_sum : g = ∑ j ∈ Finset.range ((D.δ + 1) ^ ν + 1), d j * B ^ j := by
      symm
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range ((D.δ + 1) ^ ν + 1)) (· ∈ D.maskPos)]
      have hzero : ∑ j ∈ (Finset.range ((D.δ + 1) ^ ν + 1)).filter (· ∉ D.maskPos), d j * B ^ j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hnot : ¬ ∃ i : Fin ν, (D.δ + 1) ^ (i.val + 1) = j := by
          intro h; apply (Finset.mem_filter.mp hj).2
          rcases h with ⟨i, rfl⟩; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
        simp [d, hnot]
      rw [hzero, add_zero]
      have hfilt : (Finset.range ((D.δ + 1) ^ ν + 1)).filter (· ∈ D.maskPos) = D.maskPos := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h => h.2, fun h => ⟨D.maskPos_lt j h, h⟩⟩
      rw [hfilt]
      unfold maskPos
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hex : ∃ i' : Fin ν, (D.δ + 1) ^ (i'.val + 1) = (D.δ + 1) ^ (i.val + 1) := ⟨i, rfl⟩
        have hch : Classical.choose hex = i := by
          have hspec := Classical.choose_spec hex
          have hinj := Nat.pow_right_injective (show 2 ≤ D.δ + 1 by have := D.δ_pos; omega) hspec
          exact Fin.ext (by omega)
        simp [d, hex, hch]
      · intro i1 _ i2 _ heq
        have hinj := Nat.pow_right_injective (show 2 ≤ D.δ + 1 by have := D.δ_pos; omega) heq
        exact Fin.ext (by omega)
    rw [hg_sum, Finset.sum_range_succ]
    have hlow : ∑ j ∈ Finset.range ((D.δ + 1) ^ ν), d j * B ^ j < B ^ ((D.δ + 1) ^ ν) :=
      sum_digits_lt_pow _ d fun j _ => by
        dsimp only [d]; split_ifs with h
        · exact (hz_lt _).trans_le (D.bVal_le_BVal a f hf)
        · have := D.BVal_ge_four a f hf; omega
    have htop : d ((D.δ + 1) ^ ν) ≤ b - 1 := by
      dsimp only [d]; split_ifs with h
      · exact Nat.le_sub_one_of_lt (hz_lt _)
      · omega
    have hbpos : 1 ≤ b := by unfold b bVal; omega
    have hmul : d ((D.δ + 1) ^ ν) * B ^ ((D.δ + 1) ^ ν) ≤ (b - 1) * B ^ ((D.δ + 1) ^ ν) :=
      Nat.mul_le_mul_right _ htop
    have hsum : B ^ ((D.δ + 1) ^ ν) + (b - 1) * B ^ ((D.δ + 1) ^ ν) = b * B ^ ((D.δ + 1) ^ ν) := by
      zify [hbpos]; ring
    omega
  refine ⟨g, hg_ge_b, hg_lt_γbα, ?_⟩
  -- Apply masking lemma to get noCarry g MVal
  have hnc_gM : noCarry g (D.MVal a f) := by
    let d : ℕ → ℕ := fun j =>
      if hj : ∃ i : Fin ν, (D.δ + 1) ^ (i.val + 1) = j then z (Classical.choose hj) else 0
    have hg_sum : g = ∑ j ∈ Finset.range ((D.δ + 1) ^ ν + 1), d j * (2 ^ K) ^ j := by
      rw [← hB_pow]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range ((D.δ + 1) ^ ν + 1)) (· ∈ D.maskPos)]
      have hzero : ∑ j ∈ (Finset.range ((D.δ + 1) ^ ν + 1)).filter (· ∉ D.maskPos), d j * B ^ j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hnot : ¬ ∃ i : Fin ν, (D.δ + 1) ^ (i.val + 1) = j := by
          intro h; apply (Finset.mem_filter.mp hj).2
          rcases h with ⟨i, rfl⟩; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
        simp [d, hnot]
      rw [hzero, add_zero]
      have hfilt : (Finset.range ((D.δ + 1) ^ ν + 1)).filter (· ∈ D.maskPos) = D.maskPos := by
        ext j; simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h => h.2, fun h => ⟨D.maskPos_lt j h, h⟩⟩
      rw [hfilt]; unfold maskPos; rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun i _ => ?_
        have hex : ∃ i' : Fin ν, (D.δ + 1) ^ (i'.val + 1) = (D.δ + 1) ^ (i.val + 1) := ⟨i, rfl⟩
        have hch : Classical.choose hex = i := by
          have hinj := Nat.pow_right_injective (show 2 ≤ D.δ + 1 by have := D.δ_pos; omega) (Classical.choose_spec hex)
          exact Fin.ext (by omega)
        simp [d, hex, hch]
      · intro i1 _ i2 _ heq
        exact Fin.ext (by have := Nat.pow_right_injective (show 2 ≤ D.δ + 1 by have := D.δ_pos; omega) heq; omega)
    have hmask := (masking_iff hkb_le_K D.maskPos D.maskPos_lt g).mpr ⟨d, ?_, ?_, hg_sum⟩
    · unfold MVal; rw [← hb_def, hb2, ← hB_def, hB_pow]; exact hmask.2
    · intro j hj
      have hex : ∃ i : Fin ν, (D.δ + 1) ^ (i.val + 1) = j := by
        rcases Finset.mem_image.mp hj with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
      simp only [d, hex, ↓reduceDIte]
      rw [← hb2]; exact hz_lt _
    · intro j hj
      have hnot : ¬ ∃ i : Fin ν, (D.δ + 1) ^ (i.val + 1) = j := by
        intro h; apply hj; rcases h with ⟨i, rfl⟩; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      simp [d, hnot]
  -- Apply Lemma 1.8 to zfull = Fin.cons a z
  let zfull : Fin (ν + 1) → ℕ := Fin.cons a z
  have hzfull_sum : 1 + ∑ i : Fin (ν + 1), zfull i ≤ (ν + 2) * b := by
    have h1 : ∀ i : Fin (ν + 1), zfull i < b := fun i => by
      cases i using Fin.cases with
      | zero => simpa [zfull] using ha_lt_b
      | succ j => simpa [zfull] using hz_lt j
    have h2 : ∑ i : Fin (ν + 1), zfull i ≤ ∑ _i : Fin (ν + 1), b :=
      Finset.sum_le_sum fun i _ => le_of_lt (h1 i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
    have hb1 : 1 ≤ b := by unfold b bVal; omega
    nlinarith
  have hB_bound : 2 * D.δ.factorial * D.L * (1 + ∑ i : Fin (ν + 1), zfull i) ^ D.δ < 2 ^ K := by
    rw [← hB_pow]
    calc 2 * D.δ.factorial * D.L * (1 + ∑ i : Fin (ν + 1), zfull i) ^ D.δ
        ≤ 2 * D.δ.factorial * D.L * ((ν + 2) * b) ^ D.δ :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hzfull_sum _)
      _ = (2 * D.δ.factorial * D.L * (ν + 2) ^ D.δ) * b ^ D.δ := by rw [mul_pow]; ring
      _ < D.β * b ^ D.δ := Nat.mul_lt_mul_of_pos_right D.β_gt (pow_pos (by unfold b bVal; omega) _)
      _ = B := rfl
  have hc_eq : 1 + ∑ i : Fin (ν + 1), zfull i * (2 ^ K) ^ ((D.δ + 1) ^ i.val) = D.cVal a f g := by
    rw [← hB_pow, Fin.sum_univ_succ]
    simp only [zfull, Fin.cons_zero, Fin.val_zero, pow_zero, pow_one, Fin.cons_succ, Fin.val_succ, cVal]
    change 1 + (a * B + g) = 1 + a * B + g
    omega
  have hL18 := (D.value_poly_iff_noCarry hK1 zfull hB_bound).2
  have hPfull : MvPolynomial.eval (fun i => (zfull i : ℤ)) P = 0 := by
    convert hP using 1
    refine congrArg (fun f => MvPolynomial.eval f P) (funext fun i => ?_)
    cases i using Fin.cases <;> rfl
  have hnc_K : noCarry (D.KVal a f g) ((B / 2 - 1) * B ^ ((D.δ + 1) ^ (ν + 1))) := by
    have h1 := hL18.mp hPfull
    unfold KVal KValZ
    rw [hc_eq, ← hB_pow] at h1
    exact h1
  have hnc_2K : noCarry (2 * D.KVal a f g) ((B - 2) * B ^ ((D.δ + 1) ^ (ν + 1))) := by
    have h2 : 2 * ((B / 2 - 1) * B ^ ((D.δ + 1) ^ (ν + 1))) = (B - 2) * B ^ ((D.δ + 1) ^ (ν + 1)) := by
      have h2B : 2 * (B / 2) = B := by
        rw [D.BVal_div_two]; unfold B BVal; rw [D.β_eq_two_mul_βHalf]; ring
      rw [← mul_assoc, Nat.mul_sub_left_distrib, h2B, mul_one]
    rw [← h2]
    exact (noCarry_mul_two _ _).mpr hnc_K
  -- Combine noCarry g MVal and noCarry (2*K) ((B-2)*B^...) via N0 = 2^(K * ((δ+1)^ν + 1))
  have hg_lt_2b : g < 2 * b * B ^ ((D.δ + 1) ^ ν) := by
    have h1 : b * B ^ ((D.δ + 1) ^ ν) = D.γ * b ^ D.α := hγbα.symm
    have h2 : 2 * b * B ^ ((D.δ + 1) ^ ν) = 2 * (b * B ^ ((D.δ + 1) ^ ν)) := by ring
    omega
  obtain ⟨hM_lt, hS_lt, hT_lt⟩ := D.coding_upper_bounds a f g hf hg_lt_2b
  have hg_lt_N0 : g < D.N0Val a f := by
    have h2b_le_B : 2 * b ≤ B := by
      have hβ4 := D.β_ge_four
      have hbpow : b ≤ b ^ D.δ := Nat.le_self_pow (by have := D.δ_pos; omega) b
      unfold B BVal; nlinarith
    calc g < 2 * b * B ^ ((D.δ + 1) ^ ν) := hg_lt_2b
      _ ≤ B * B ^ ((D.δ + 1) ^ ν) := Nat.mul_le_mul_right _ h2b_le_B
      _ = D.N0Val a f := by unfold N0Val; rw [pow_succ']
  have hN0_pow : D.N0Val a f = 2 ^ (K * ((D.δ + 1) ^ ν + 1)) := by
    unfold N0Val; rw [← hB_def, hB_pow, ← pow_mul]
  have hnc_ST : noCarry (D.SVal a f g) (D.TVal a f) := by
    unfold SVal TVal
    rw [hN0_pow] at hg_lt_N0 hM_lt ⊢
    exact (noCarry_add_mul_pow_two _ hg_lt_N0 hM_lt).mpr ⟨hnc_gM, hnc_2K⟩
  -- Apply Lemma 1.4 with N = 2^kN
  have hN_pow : D.NVal a f = 2 ^ (K * ((D.δ + 1) ^ ν + 1) + (2 + K * ((2 * D.δ + 1) * (D.δ + 1) ^ ν + 1))) := by
    unfold NVal N1Val
    rw [hN0_pow, ← hB_def, hB_pow, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
  set kN := K * ((D.δ + 1) ^ ν + 1) + (2 + K * ((2 * D.δ + 1) * (D.δ + 1) ^ ν + 1))
  rw [hN_pow] at hS_lt hT_lt
  have hbinom := (noCarry_iff_dvd_centralBinom hS_lt hT_lt).mp hnc_ST
  unfold YVal XVal RVal
  rwa [hN_pow]

theorem coding_theorem_converse {a f g kb : ℕ} (hf : 1 ≤ f) (hb2 : bVal a f = 2 ^ kb)
    (hg_lt : g < 2 * D.γ * (bVal a f) ^ D.α)
    (hdvd : D.YVal a f ∣ (2 * D.XVal a f g).choose (D.XVal a f g)) :
    ∃ z : Fin ν → ℕ, (∀ i, z i < bVal a f) ∧
      MvPolynomial.eval (Fin.cons (a : ℤ) (fun i => (z i : ℤ))) P = 0 := by
  set b := bVal a f with hb_def
  set B := D.BVal a f with hB_def
  have ha_lt_b : a < b := by unfold b bVal; nlinarith
  have hB_pow : B = 2 ^ (2 * D.r + D.δ * kb) := by
    unfold B BVal β
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← hb_def, hb2, ← pow_mul, ← pow_add, mul_comm kb D.δ]
  set K := 2 * D.r + D.δ * kb with hK_def
  have hK1 : 1 ≤ K := by have := D.r_pos; omega
  have hkb_le_K : kb ≤ K := by
    have hδ1 := D.δ_pos
    have : kb ≤ D.δ * kb := Nat.le_mul_of_pos_left kb (by omega)
    omega
  have hγbα : D.γ * b ^ D.α = b * B ^ ((D.δ + 1) ^ ν) := by
    unfold γ α B BVal
    rw [mul_pow, ← pow_mul, pow_succ']
    ring
  have hg_lt_2b : g < 2 * b * B ^ ((D.δ + 1) ^ ν) := by
    have h1 : 2 * D.γ * b ^ D.α = 2 * (D.γ * b ^ D.α) := by ring
    have h2 : 2 * b * B ^ ((D.δ + 1) ^ ν) = 2 * (b * B ^ ((D.δ + 1) ^ ν)) := by ring
    rw [h1, hγbα, ← h2] at hg_lt
    exact hg_lt
  obtain ⟨hM_lt, hS_lt, hT_lt⟩ := D.coding_upper_bounds a f g hf hg_lt_2b
  have hg_lt_N0 : g < D.N0Val a f := by
    have h2b_le_B : 2 * b ≤ B := by
      have hβ4 := D.β_ge_four
      have hbpow : b ≤ b ^ D.δ := Nat.le_self_pow (by have := D.δ_pos; omega) b
      unfold B BVal; nlinarith
    calc g < 2 * b * B ^ ((D.δ + 1) ^ ν) := hg_lt_2b
      _ ≤ B * B ^ ((D.δ + 1) ^ ν) := Nat.mul_le_mul_right _ h2b_le_B
      _ = D.N0Val a f := by unfold N0Val; rw [pow_succ']
  have hN0_pow : D.N0Val a f = 2 ^ (K * ((D.δ + 1) ^ ν + 1)) := by
    unfold N0Val; rw [← hB_def, hB_pow, ← pow_mul]
  have hN_pow : D.NVal a f = 2 ^ (K * ((D.δ + 1) ^ ν + 1) + (2 + K * ((2 * D.δ + 1) * (D.δ + 1) ^ ν + 1))) := by
    unfold NVal N1Val
    rw [hN0_pow, ← hB_def, hB_pow, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
  rw [hN_pow] at hS_lt hT_lt
  unfold YVal XVal RVal at hdvd
  rw [hN_pow] at hdvd
  have hnc_ST : noCarry (D.SVal a f g) (D.TVal a f) :=
    (noCarry_iff_dvd_centralBinom hS_lt hT_lt).mpr hdvd
  unfold SVal TVal at hnc_ST
  rw [hN0_pow] at hg_lt_N0 hM_lt hnc_ST
  obtain ⟨hnc_gM, hnc_2K⟩ := (noCarry_add_mul_pow_two _ hg_lt_N0 hM_lt).mp hnc_ST
  -- Extract digits z from masking lemma
  have hmask_in : g < (2 ^ K) ^ ((D.δ + 1) ^ ν + 1) ∧
      noCarry g (maskVal (2 ^ kb) (2 ^ K) ((D.δ + 1) ^ ν + 1) D.maskPos) := by
    refine ⟨?_, ?_⟩
    · rw [← pow_mul]; exact hg_lt_N0
    · unfold MVal at hnc_gM; rwa [← hb_def, hb2, ← hB_def, hB_pow] at hnc_gM
  obtain ⟨d, hdin, hdout, hgeq⟩ := (masking_iff hkb_le_K D.maskPos D.maskPos_lt g).mp hmask_in
  let z : Fin ν → ℕ := fun i => d ((D.δ + 1) ^ (i.val + 1))
  have hz_lt : ∀ i : Fin ν, z i < b := fun i => by
    have hmem : (D.δ + 1) ^ (i.val + 1) ∈ D.maskPos :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rw [hb2]; exact hdin _ hmem
  have hg_code : g = ∑ i : Fin ν, z i * B ^ ((D.δ + 1) ^ (i.val + 1)) := by
    rw [hgeq, ← hB_pow]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range ((D.δ + 1) ^ ν + 1)) (· ∈ D.maskPos)]
    have hzero : ∑ j ∈ (Finset.range ((D.δ + 1) ^ ν + 1)).filter (· ∉ D.maskPos), d j * B ^ j = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hdout j (Finset.mem_filter.mp hj).2, zero_mul]
    rw [hzero, add_zero]
    have hfilt : (Finset.range ((D.δ + 1) ^ ν + 1)).filter (· ∈ D.maskPos) = D.maskPos := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨D.maskPos_lt j h, h⟩⟩
    rw [hfilt]; unfold maskPos
    rw [Finset.sum_image]
    intro i1 _ i2 _ heq
    exact Fin.ext (by have := Nat.pow_right_injective (show 2 ≤ D.δ + 1 by have := D.δ_pos; omega) heq; omega)
  -- Apply Lemma 1.8 in reverse
  let zfull : Fin (ν + 1) → ℕ := Fin.cons a z
  have hzfull_sum : 1 + ∑ i : Fin (ν + 1), zfull i ≤ (ν + 2) * b := by
    have h1 : ∀ i : Fin (ν + 1), zfull i < b := fun i => by
      cases i using Fin.cases with
      | zero => simpa [zfull] using ha_lt_b
      | succ j => simpa [zfull] using hz_lt j
    have h2 : ∑ i : Fin (ν + 1), zfull i ≤ ∑ _i : Fin (ν + 1), b :=
      Finset.sum_le_sum fun i _ => le_of_lt (h1 i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
    have hb1 : 1 ≤ b := by unfold b bVal; omega
    nlinarith
  have hB_bound : 2 * D.δ.factorial * D.L * (1 + ∑ i : Fin (ν + 1), zfull i) ^ D.δ < 2 ^ K := by
    rw [← hB_pow]
    calc 2 * D.δ.factorial * D.L * (1 + ∑ i : Fin (ν + 1), zfull i) ^ D.δ
        ≤ 2 * D.δ.factorial * D.L * ((ν + 2) * b) ^ D.δ :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hzfull_sum _)
      _ = (2 * D.δ.factorial * D.L * (ν + 2) ^ D.δ) * b ^ D.δ := by rw [mul_pow]; ring
      _ < D.β * b ^ D.δ := Nat.mul_lt_mul_of_pos_right D.β_gt (pow_pos (by unfold b bVal; omega) _)
      _ = B := rfl
  have hc_eq : 1 + ∑ i : Fin (ν + 1), zfull i * (2 ^ K) ^ ((D.δ + 1) ^ i.val) = D.cVal a f g := by
    rw [← hB_pow, Fin.sum_univ_succ]
    simp only [zfull, Fin.cons_zero, Fin.val_zero, pow_zero, pow_one, Fin.cons_succ, Fin.val_succ, cVal]
    change 1 + (a * B + ∑ i : Fin ν, z i * B ^ ((D.δ + 1) ^ (i.val + 1))) = 1 + a * B + g
    rw [← hg_code]; omega
  have hnc_K : noCarry (D.KVal a f g) ((B / 2 - 1) * B ^ ((D.δ + 1) ^ (ν + 1))) := by
    have h2 : 2 * ((B / 2 - 1) * B ^ ((D.δ + 1) ^ (ν + 1))) = (B - 2) * B ^ ((D.δ + 1) ^ (ν + 1)) := by
      have h2B : 2 * (B / 2) = B := by
        rw [D.BVal_div_two]; unfold B BVal; rw [D.β_eq_two_mul_βHalf]; ring
      rw [← mul_assoc, Nat.mul_sub_left_distrib, h2B, mul_one]
    rw [← h2] at hnc_2K
    exact (noCarry_mul_two _ _).mp hnc_2K
  have hL18 := (D.value_poly_iff_noCarry hK1 zfull hB_bound).2
  have hPfull : MvPolynomial.eval (fun i => (zfull i : ℤ)) P = 0 := by
    apply hL18.mpr
    unfold KVal KValZ at hnc_K
    rwa [hc_eq, ← hB_pow]
  refine ⟨z, hz_lt, ?_⟩
  convert hPfull using 1
  refine congrArg (fun f => MvPolynomial.eval f P) (funext fun i => ?_)
  cases i using Fin.cases <;> rfl

end CodingData

end MO116779

-- ============================================================================
-- Module 3: LucasBridge
-- ============================================================================

namespace MO116779

/-!
# Module 3: Lucas Sequences and the Matiyasevich–Sun Bridge Theorem (over `ℕ`)

Uses Mathlib's `Pell.xn` / `Pell.yn` (`Mathlib.NumberTheory.PellMatiyasevic`) for even Lucas
parameters `A = 2*a ≥ 4` (`1 < a`), establishing:
- `psi a1 n := Pell.yn a1 n` and `chi a1 n := 2 * Pell.xn a1 n`
- Growth bounds, congruence `yn a1 n ≡ n [MOD 2*a - 2]`, law of apparition,
  `sun10_of_ge_three` (simplified 5-line injectivity for `a ≥ 3`),
  and exponential congruence `3*W*yn a1 B ≡ 2*(W^2 - 1) [MOD 4*a - 5]`
- `bridge_DFI_forward` / `bridge_DFI_converse` (with `H = C + B*F + (2*y + 1)*C*F > 0`)
- `bridge_theorem_forward` / `bridge_theorem_converse` (`Theorem 2` over `ℕ`).
-/

/-! ## Section 1: Elementary Pell / Lucas Lemmas for Even Parameters `A = 2*a` -/

lemma pell_eq_four {a : ℕ} (a1 : 1 < a) (n : ℕ) :
    ((2 * a) ^ 2 - 4) * (Pell.yn a1 n) ^ 2 + 4 = (2 * Pell.xn a1 n) ^ 2 := by
  have hp : Pell.xn a1 n * Pell.xn a1 n - (a * a - 1) * Pell.yn a1 n * Pell.yn a1 n = 1 := Pell.pell_eq a1 n
  have h1 : 1 ≤ a * a := by nlinarith
  have h2 : (a * a - 1) * Pell.yn a1 n * Pell.yn a1 n ≤ Pell.xn a1 n * Pell.xn a1 n := by omega
  have h3 : 4 ≤ (2 * a) ^ 2 := by nlinarith
  zify [h1, h2, h3] at hp ⊢
  nlinarith

lemma eq_pell_of_four_sq {a : ℕ} (a1 : 1 < a) {y X : ℕ}
    (h : ((2 * a) ^ 2 - 4) * y ^ 2 + 4 = X ^ 2) :
    ∃ n : ℕ, X = 2 * Pell.xn a1 n ∧ y = Pell.yn a1 n := by
  have h2dvd : 2 ∣ X := by
    have h4 : 4 ∣ X ^ 2 := by
      refine ⟨(a ^ 2 - 1) * y ^ 2 + 1, ?_⟩
      have h1 : 1 ≤ a ^ 2 := by nlinarith
      have h3 : 4 ≤ (2 * a) ^ 2 := by nlinarith
      zify [h1, h3] at h ⊢
      linarith
    have h2 : 2 ∣ X ^ 2 := dvd_trans (by norm_num : 2 ∣ 4) h4
    exact Nat.prime_two.dvd_of_dvd_pow h2
  rcases h2dvd with ⟨x, rfl⟩
  have hp : x * x - (a * a - 1) * y * y = 1 := by
    have h1 : 1 ≤ a * a := by nlinarith
    have h3 : 4 ≤ (2 * a) ^ 2 := by nlinarith
    have hle : (a * a - 1) * y * y ≤ x * x := by
      zify [h1, h3] at h
      have hsub : (x : ℤ) * x - ((a : ℤ) * a - 1) * y * y = 1 := by linarith
      have : (((a * a - 1) * y * y : ℕ) : ℤ) ≤ ((x * x : ℕ) : ℤ) := by
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1]; push_cast; linarith
      exact_mod_cast this
    zify [h1, h3, hle] at h ⊢
    nlinarith
  obtain ⟨n, hx, hy⟩ := Pell.eq_pell a1 hp
  exact ⟨n, by rw [hx], hy⟩

lemma eq_pell_of_sq {a : ℕ} (a1 : 1 < a) {y x : ℕ}
    (h : (a ^ 2 - 1) * y ^ 2 + 1 = x ^ 2) :
    ∃ n : ℕ, x = Pell.xn a1 n ∧ y = Pell.yn a1 n := by
  have hp : x * x - (a * a - 1) * y * y = 1 := by
    have h1 : 1 ≤ a * a := by nlinarith
    have h1sq : 1 ≤ a ^ 2 := by nlinarith
    have hle : (a * a - 1) * y * y ≤ x * x := by
      have haa : a * a = a ^ 2 := by ring
      have hyy : (a ^ 2 - 1) * y * y = (a ^ 2 - 1) * y ^ 2 := by ring
      have hxx : x * x = x ^ 2 := by ring
      rw [haa, hyy, hxx]; omega
    zify [h1, h1sq, hle] at h ⊢
    nlinarith
  exact Pell.eq_pell a1 hp

lemma pell_eq_sq {a : ℕ} (a1 : 1 < a) (n : ℕ) :
    (a ^ 2 - 1) * (Pell.yn a1 n) ^ 2 + 1 = (Pell.xn a1 n) ^ 2 := by
  have hp : Pell.xn a1 n * Pell.xn a1 n - (a * a - 1) * Pell.yn a1 n * Pell.yn a1 n = 1 := Pell.pell_eq a1 n
  have h1 : 1 ≤ a * a := by nlinarith
  have h1sq : 1 ≤ a ^ 2 := by nlinarith
  have hle : (a * a - 1) * Pell.yn a1 n * Pell.yn a1 n ≤ Pell.xn a1 n * Pell.xn a1 n := by omega
  zify [h1, h1sq, hle] at hp ⊢
  nlinarith

lemma yn_two {a : ℕ} (a1 : 1 < a) : Pell.yn a1 2 = 2 * a := by
  simpa [Pell.yn_zero, Pell.yn_one] using Pell.yn_succ_succ a1 0

lemma yn_three {a : ℕ} (a1 : 1 < a) : Pell.yn a1 3 = (2 * a) ^ 2 - 1 := by
  have h := Pell.yn_succ_succ a1 1
  rw [Pell.yn_one, yn_two] at h
  have : 1 ≤ (2 * a) ^ 2 := by nlinarith
  zify [this] at h ⊢
  nlinarith

lemma yn_growth {a : ℕ} (a1 : 1 < a) (n : ℕ) :
    (2 * a - 1) ^ n ≤ Pell.yn a1 (n + 1) ∧ Pell.yn a1 (n + 1) ≤ (2 * a) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hrec := Pell.yn_succ_succ a1 m
    have hle_prev : Pell.yn a1 m ≤ Pell.yn a1 (m + 1) :=
      le_of_lt (Pell.strictMono_y a1 (Nat.lt_succ_self m))
    have hlo : (2 * a - 1) ^ (m + 1) ≤ Pell.yn a1 (m + 2) := by
      have h1 : (2 * a - 1) * Pell.yn a1 (m + 1) ≤ Pell.yn a1 (m + 2) := by
        zify [show 1 ≤ 2 * a by omega] at hrec hle_prev ⊢
        nlinarith
      calc (2 * a - 1) ^ (m + 1) = (2 * a - 1) * (2 * a - 1) ^ m := pow_succ' _ _
        _ ≤ (2 * a - 1) * Pell.yn a1 (m + 1) := Nat.mul_le_mul_left _ ih.1
        _ ≤ Pell.yn a1 (m + 2) := h1
    have hhi : Pell.yn a1 (m + 2) ≤ (2 * a) ^ (m + 1) := by
      calc Pell.yn a1 (m + 2) ≤ 2 * a * Pell.yn a1 (m + 1) := by omega
        _ ≤ 2 * a * (2 * a) ^ m := Nat.mul_le_mul_left _ ih.2
        _ = (2 * a) ^ (m + 1) := (pow_succ' _ _).symm
    exact ⟨hlo, hhi⟩

lemma yn_modEq_two_a_sub_two {a : ℕ} (a1 : 1 < a) (n : ℕ) :
    Pell.yn a1 n ≡ n [MOD 2 * a - 2] := by
  have hgen : ∀ m : ℕ, Pell.yn a1 m ≡ m [MOD 2 * a - 2] ∧ Pell.yn a1 (m + 1) ≡ m + 1 [MOD 2 * a - 2] := by
    intro m
    induction m with
    | zero => simp [Pell.yn_zero, Nat.ModEq]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hrec := Pell.yn_succ_succ a1 k
      rw [← Int.natCast_modEq_iff]
      rw [Int.modEq_iff_dvd]
      have h1 : ((2 * a - 2 : ℕ) : ℤ) ∣ ((k : ℤ) - (Pell.yn a1 k : ℤ)) :=
        Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr ih.1)
      have h2 : ((2 * a - 2 : ℕ) : ℤ) ∣ (((k + 1 : ℕ) : ℤ) - (Pell.yn a1 (k + 1) : ℤ)) :=
        Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr ih.2)
      have hrecZ : (Pell.yn a1 (k + 2) : ℤ) = 2 * (a : ℤ) * (Pell.yn a1 (k + 1) : ℤ) - (Pell.yn a1 k : ℤ) := by
        have := congrArg (fun x : ℕ => (x : ℤ)) hrec
        push_cast at this; linarith
      have hid : (((k + 2 : ℕ) : ℤ) - (Pell.yn a1 (k + 2) : ℤ)) =
          2 * (((k + 1 : ℕ) : ℤ) - (Pell.yn a1 (k + 1) : ℤ)) -
          ((k : ℤ) - (Pell.yn a1 k : ℤ)) -
          ((2 * a - 2 : ℕ) : ℤ) * (Pell.yn a1 (k + 1) : ℤ) := by
        rw [hrecZ, Nat.cast_sub (by omega : 2 ≤ 2 * a)]; push_cast; ring
      rw [hid]
      exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right h2 2) h1) (dvd_mul_right _ _)
  exact (hgen n).1

lemma yn_law_of_apparition {a : ℕ} (a1 : 1 < a) {N : ℕ} (hN : 1 ≤ N) (Z : ℕ) :
    ∃ q : ℕ, 1 ≤ q ∧ N ∣ Pell.yn a1 q ∧ Z * N ≤ Pell.yn a1 q := by
  -- Pigeonhole on i ↦ (xn i % N, yn i % N) for i : Fin (N * N + 1)
  let f : Fin (N * N + 1) → Fin N × Fin N := fun i =>
    (⟨Pell.xn a1 i.val % N, Nat.mod_lt _ (by omega)⟩,
     ⟨Pell.yn a1 i.val % N, Nat.mod_lt _ (by omega)⟩)
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    have hcard := Fintype.card_le_of_injective f hinj
    simp at hcard
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨i, j, hfij, hne⟩
  wlog hij : i.val < j.val generalizing i j
  · exact this j i hfij.symm hne.symm (by omega)
  have hxm : Pell.xn a1 i.val ≡ Pell.xn a1 j.val [MOD N] :=
    congrArg (fun p : Fin N × Fin N => p.1.val) hfij
  have hym : Pell.yn a1 i.val ≡ Pell.yn a1 j.val [MOD N] :=
    congrArg (fun p : Fin N × Fin N => p.2.val) hfij
  set q0 := j.val - i.val
  have hq0_pos : 1 ≤ q0 := by omega
  have hdvd0 : N ∣ Pell.yn a1 q0 := by
    have hsub := Pell.yz_sub a1 (le_of_lt hij)
    have hxZ : (N : ℤ) ∣ (Pell.xn a1 j.val : ℤ) - (Pell.xn a1 i.val : ℤ) :=
      Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hxm)
    have hyZ : (N : ℤ) ∣ (Pell.yn a1 j.val : ℤ) - (Pell.yn a1 i.val : ℤ) :=
      Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hym)
    have hcomb : (Pell.yn a1 q0 : ℤ) =
        (Pell.xn a1 i.val : ℤ) * ((Pell.yn a1 j.val : ℤ) - (Pell.yn a1 i.val : ℤ)) -
        ((Pell.xn a1 j.val : ℤ) - (Pell.xn a1 i.val : ℤ)) * (Pell.yn a1 i.val : ℤ) := by
      have hsub' : (Pell.yn a1 q0 : ℤ) =
          (Pell.xn a1 i.val : ℤ) * (Pell.yn a1 j.val : ℤ) -
          (Pell.xn a1 j.val : ℤ) * (Pell.yn a1 i.val : ℤ) := by
        simpa [Pell.yz, Pell.xz] using hsub
      linarith
    have hdvdZ : (N : ℤ) ∣ (Pell.yn a1 q0 : ℤ) := by
      rw [hcomb]
      exact dvd_sub (dvd_mul_of_dvd_right hyZ _) (dvd_mul_of_dvd_left hxZ _)
    exact Int.natCast_dvd_natCast.mp hdvdZ
  let k := Z * N + 1
  refine ⟨q0 * k, Nat.mul_pos hq0_pos (Nat.succ_pos _), hdvd0.trans (Pell.y_mul_dvd a1 q0 k), ?_⟩
  have hge := Pell.yn_ge_n a1 (q0 * k)
  have hle : Z * N ≤ q0 * k := by
    calc Z * N ≤ Z * N + 1 := Nat.le_succ _
      _ = 1 * k := (one_mul _).symm
      _ ≤ q0 * k := Nat.mul_le_mul_right k hq0_pos
  omega

/-! ## Section 2: Simplified `Lemma 3.10` (`sun10_of_ge_three`) for `a ≥ 3` -/

/-- Signed extension `yzZ` of `Pell.yn a1` to `ℤ`. -/
def yzZ {a : ℕ} (a1 : 1 < a) (k : ℤ) : ℤ :=
  if 0 ≤ k then (Pell.yn a1 k.toNat : ℤ) else -(Pell.yn a1 (-k).toNat : ℤ)

lemma yzZ_natCast {a : ℕ} (a1 : 1 < a) (n : ℕ) : yzZ a1 (n : ℤ) = (Pell.yn a1 n : ℤ) := by
  simp [yzZ]

lemma yzZ_neg {a : ℕ} (a1 : 1 < a) (k : ℤ) : yzZ a1 (-k) = -yzZ a1 k := by
  unfold yzZ
  rcases lt_trichotomy k 0 with hlt | rfl | hgt
  · have h1 : 0 ≤ -k := by omega
    have h2 : ¬ 0 ≤ k := by omega
    rw [if_pos h1, if_neg h2, neg_neg]
  · simp [Pell.yn_zero]
  · have h1 : ¬ 0 ≤ -k := by omega
    have h2 : 0 ≤ k := by omega
    rw [if_neg h1, if_pos h2, neg_neg]

lemma yzZ_abs_le {a : ℕ} (a1 : 1 < a) {k : ℤ} {n : ℕ} (hk : |k| ≤ (n : ℤ)) :
    |yzZ a1 k| ≤ (Pell.yn a1 n : ℤ) := by
  rw [abs_le] at hk
  unfold yzZ
  split_ifs with h0
  · rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (Pell.strictMono_y a1).monotone (show k.toNat ≤ n by omega)
  · rw [abs_neg, abs_of_nonneg (by positivity)]
    exact_mod_cast (Pell.strictMono_y a1).monotone (show (-k).toNat ≤ n by omega)

lemma yzZ_injective {a : ℕ} (a1 : 1 < a) {s t : ℤ} (h : yzZ a1 s = yzZ a1 t) : s = t := by
  unfold yzZ at h
  split_ifs at h with hs ht
  · have hnat : Pell.yn a1 s.toNat = Pell.yn a1 t.toNat := by exact_mod_cast h
    have heq := (Pell.strictMono_y a1).injective hnat
    omega
  · have hsum : (Pell.yn a1 s.toNat : ℤ) + (Pell.yn a1 (-t).toNat : ℤ) = 0 := by linarith
    have h1 : Pell.yn a1 (-t).toNat = 0 := by omega
    have h2 := (Pell.strictMono_y a1).injective (h1.trans (Pell.yn_zero a1).symm)
    omega
  · have hsum : (Pell.yn a1 (-s).toNat : ℤ) + (Pell.yn a1 t.toNat : ℤ) = 0 := by linarith
    have h1 : Pell.yn a1 (-s).toNat = 0 := by omega
    have h2 := (Pell.strictMono_y a1).injective (h1.trans (Pell.yn_zero a1).symm)
    omega
  · have hnat : Pell.yn a1 (-s).toNat = Pell.yn a1 (-t).toNat := by omega
    have heq := (Pell.strictMono_y a1).injective hnat
    omega

lemma yzZ_add_two_mul_dvd {a : ℕ} (a1 : 1 < a) (n : ℕ) (m : ℤ) :
    (Pell.xn a1 n : ℤ) ∣ yzZ a1 (m + 2 * (n : ℤ)) + yzZ a1 m := by
  -- Helper identity for nonnegative m: yn (m + 2*n) + yn m = 2 * xn n * yn (m + n)
  have hnonneg : ∀ k : ℕ, (Pell.yn a1 (k + 2 * n) : ℤ) + (Pell.yn a1 k : ℤ) =
      2 * (Pell.xn a1 n : ℤ) * (Pell.yn a1 (k + n) : ℤ) := by
    intro k
    have hadd := Pell.yn_add a1 n (k + n)
    have hsub := Pell.yz_sub a1 (show n ≤ k + n by omega)
    have heq1 : n + (k + n) = k + 2 * n := by omega
    have heq2 : k + n - n = k := by omega
    rw [heq1] at hadd
    rw [heq2] at hsub
    have haddZ : (Pell.yn a1 (k + 2 * n) : ℤ) =
        (Pell.xn a1 n : ℤ) * (Pell.yn a1 (k + n) : ℤ) + (Pell.yn a1 n : ℤ) * (Pell.xn a1 (k + n) : ℤ) := by
      exact_mod_cast hadd
    have hsubZ : (Pell.yn a1 k : ℤ) =
        (Pell.xn a1 n : ℤ) * (Pell.yn a1 (k + n) : ℤ) - (Pell.xn a1 (k + n) : ℤ) * (Pell.yn a1 n : ℤ) := by
      simpa [Pell.yz, Pell.xz] using hsub
    linarith
  -- Helper identity for u ≤ n: yn (n + u) - yn (n - u) = 2 * xn n * yn u? Wait:
  -- yn (n + u) = xn n * yn u + yn n * xn u, yn (n - u) = xn u * yn n - xn n * yn u!
  -- So yn (n + u) - yn (n - u) = 2 * xn n * yn u!
  have hmid : ∀ u : ℕ, u ≤ n → (Pell.yn a1 (n + u) : ℤ) - (Pell.yn a1 (n - u) : ℤ) =
      2 * (Pell.xn a1 n : ℤ) * (Pell.yn a1 u : ℤ) := by
    intro u hu
    have hadd := Pell.yn_add a1 n u
    have hsub := Pell.yz_sub a1 hu
    have haddZ : (Pell.yn a1 (n + u) : ℤ) =
        (Pell.xn a1 n : ℤ) * (Pell.yn a1 u : ℤ) + (Pell.yn a1 n : ℤ) * (Pell.xn a1 u : ℤ) := by
      exact_mod_cast hadd
    have hsubZ : (Pell.yn a1 (n - u) : ℤ) =
        (Pell.xn a1 u : ℤ) * (Pell.yn a1 n : ℤ) - (Pell.xn a1 n : ℤ) * (Pell.yn a1 u : ℤ) := by
      simpa [Pell.yz, Pell.xz] using hsub
    linarith
  by_cases hm0 : 0 ≤ m
  · set k := m.toNat
    have hmk : (k : ℤ) = m := Int.toNat_of_nonneg hm0
    rw [← hmk]
    have h1 : (k : ℤ) + 2 * (n : ℤ) = ((k + 2 * n : ℕ) : ℤ) := by push_cast; rfl
    rw [h1, yzZ_natCast, yzZ_natCast, hnonneg k]
    exact ⟨2 * (Pell.yn a1 (k + n) : ℤ), by ring⟩
  · by_cases hm2 : -(2 * (n : ℤ)) ≤ m
    · by_cases hmn : -(n : ℤ) ≤ m
      · set u := (m + (n : ℤ)).toNat
        have hu_le : u ≤ n := by omega
        have hm_eq : m = -((n - u : ℕ) : ℤ) := by omega
        have hm2_eq : m + 2 * (n : ℤ) = ((n + u : ℕ) : ℤ) := by omega
        rw [hm2_eq, hm_eq, yzZ_natCast, yzZ_neg, yzZ_natCast, ← sub_eq_add_neg, hmid u hu_le]
        exact ⟨2 * (Pell.yn a1 u : ℤ), by ring⟩
      · set u := (-(m + (n : ℤ))).toNat
        have hu_le : u ≤ n := by omega
        have hm_eq : m = -((n + u : ℕ) : ℤ) := by omega
        have hm2_eq : m + 2 * (n : ℤ) = ((n - u : ℕ) : ℤ) := by omega
        rw [hm2_eq, hm_eq, yzZ_natCast, yzZ_neg, yzZ_natCast]
        have hstep := hmid u hu_le
        refine ⟨-2 * (Pell.yn a1 u : ℤ), ?_⟩
        linarith
    · set k := (-(m + 2 * (n : ℤ))).toNat
      have hm_eq : m = -((k + 2 * n : ℕ) : ℤ) := by omega
      have hm2_eq : m + 2 * (n : ℤ) = -((k : ℕ) : ℤ) := by omega
      rw [hm2_eq, hm_eq, yzZ_neg, yzZ_neg, yzZ_natCast, yzZ_natCast]
      have hstep := hnonneg k
      refine ⟨-2 * (Pell.yn a1 (k + n) : ℤ), ?_⟩
      linarith

/-- For `a ≥ 3`, `2 * Pell.yn a1 n < Pell.xn a1 n` for every `n : ℕ`. -/
lemma two_mul_yn_lt_xn {a : ℕ} (a1 : 1 < a) (ha3 : 3 ≤ a) (n : ℕ) :
    2 * Pell.yn a1 n < Pell.xn a1 n := by
  have hp := pell_eq_sq a1 n
  have ha2 : 8 ≤ a ^ 2 - 1 := by
    have : 9 ≤ a ^ 2 := by nlinarith
    omega
  have hsq : (2 * Pell.yn a1 n) ^ 2 < (Pell.xn a1 n) ^ 2 := by nlinarith
  nlinarith

/-- Cleaner version of `yzZ_reduce_interval`: `2*n ∣ k - r` and `xn n ∣ yzZ k ± yzZ r`! -/
lemma yzZ_reduce_interval' {a : ℕ} (a1 : 1 < a) {n : ℕ} (hn : 1 ≤ n) (k : ℤ) :
    ∃ r : ℤ, |r| ≤ (n : ℤ) ∧ 2 * (n : ℤ) ∣ k - r ∧
      ((Pell.xn a1 n : ℤ) ∣ yzZ a1 k - yzZ a1 r ∨
       (Pell.xn a1 n : ℤ) ∣ yzZ a1 k + yzZ a1 r) := by
  have hnZ : 0 < 2 * (n : ℤ) := by omega
  set q : ℤ := (k + (n : ℤ)) / (2 * (n : ℤ))
  set rem : ℤ := (k + (n : ℤ)) % (2 * (n : ℤ))
  have hdiv : 2 * (n : ℤ) * q + rem = k + (n : ℤ) := by
    dsimp only [q, rem]
    rw [add_comm, Int.emod_add_mul_ediv]
  have hrem_lo : 0 ≤ rem := Int.emod_nonneg _ (ne_of_gt hnZ)
  have hrem_hi : rem < 2 * (n : ℤ) := Int.emod_lt_of_pos _ hnZ
  set r : ℤ := rem - (n : ℤ)
  have hr_abs : |r| ≤ (n : ℤ) := by rw [abs_le]; omega
  have hk_eq : k = r + (2 * (n : ℤ)) * q := by linarith
  have hshift_nat : ∀ (m : ℤ) (d : ℕ),
      (Pell.xn a1 n : ℤ) ∣ yzZ a1 (m + 2 * (n : ℤ) * (d : ℤ)) - yzZ a1 m ∨
      (Pell.xn a1 n : ℤ) ∣ yzZ a1 (m + 2 * (n : ℤ) * (d : ℤ)) + yzZ a1 m := by
    intro m d
    induction d with
    | zero => left; simp
    | succ d ih =>
      have hstep := yzZ_add_two_mul_dvd a1 n (m + 2 * (n : ℤ) * (d : ℤ))
      have heq : m + 2 * (n : ℤ) * (d : ℤ) + 2 * (n : ℤ) = m + 2 * (n : ℤ) * ((d + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [heq] at hstep
      rcases ih with hdvd | hdvd
      · right
        have : yzZ a1 (m + 2 * (n : ℤ) * ((d + 1 : ℕ) : ℤ)) + yzZ a1 m =
            (yzZ a1 (m + 2 * (n : ℤ) * ((d + 1 : ℕ) : ℤ)) + yzZ a1 (m + 2 * (n : ℤ) * (d : ℤ))) -
            (yzZ a1 (m + 2 * (n : ℤ) * (d : ℤ)) - yzZ a1 m) := by ring
        rw [this]; exact dvd_sub hstep hdvd
      · left
        have : yzZ a1 (m + 2 * (n : ℤ) * ((d + 1 : ℕ) : ℤ)) - yzZ a1 m =
            (yzZ a1 (m + 2 * (n : ℤ) * ((d + 1 : ℕ) : ℤ)) + yzZ a1 (m + 2 * (n : ℤ) * (d : ℤ))) -
            (yzZ a1 (m + 2 * (n : ℤ) * (d : ℤ)) + yzZ a1 m) := by ring
        rw [this]; exact dvd_sub hstep hdvd
  refine ⟨r, hr_abs, ⟨q, by linarith⟩, ?_⟩
  by_cases hq : 0 ≤ q
  · have hcast : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq
    simpa [← hk_eq, hcast] using hshift_nat r q.toNat
  · set d := (-q).toNat
    have hd : (d : ℤ) = -q := Int.toNat_of_nonneg (by omega)
    have h1 := hshift_nat k d
    have hback : k + 2 * (n : ℤ) * (d : ℤ) = r := by rw [hk_eq, hd]; ring
    rw [hback] at h1
    rcases h1 with hdvd | hdvd
    · left; simpa [neg_sub] using hdvd.neg_right
    · right; simpa [add_comm] using hdvd

/-- Simplified `Lemma 3.10` (`sun10_of_ge_three`): for `a ≥ 3` and `n ≥ 1`,
`Pell.yn a1 s ≡ Pell.yn a1 t [MOD Pell.xn a1 n]` implies `2*n ∣ (s - t)` or `2*n ∣ (s + t)`. -/
lemma sun10_of_ge_three {a : ℕ} (a1 : 1 < a) (ha3 : 3 ≤ a) {n s t : ℕ} (hn : 1 ≤ n)
    (hmod : Pell.yn a1 s ≡ Pell.yn a1 t [MOD Pell.xn a1 n]) :
    2 * (n : ℤ) ∣ (s : ℤ) - (t : ℤ) ∨ 2 * (n : ℤ) ∣ (s : ℤ) + (t : ℤ) := by
  have hdvd_st : (Pell.xn a1 n : ℤ) ∣ yzZ a1 (s : ℤ) - yzZ a1 (t : ℤ) := by
    rw [yzZ_natCast, yzZ_natCast]
    have h := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod)
    simpa [neg_sub] using h.neg_right
  obtain ⟨r1, hr1_abs, hr1_mod, hr1_yz⟩ := yzZ_reduce_interval' a1 hn (s : ℤ)
  obtain ⟨r2, hr2_abs, hr2_mod, hr2_yz⟩ := yzZ_reduce_interval' a1 hn (t : ℤ)
  have h2yn : 2 * (Pell.yn a1 n : ℤ) < (Pell.xn a1 n : ℤ) := by
    exact_mod_cast two_mul_yn_lt_xn a1 ha3 n
  have hEq_of_dvd : ∀ u v : ℤ, |u| ≤ (n : ℤ) → |v| ≤ (n : ℤ) →
      (Pell.xn a1 n : ℤ) ∣ yzZ a1 u - yzZ a1 v → u = v := by
    intro u v hu hv hdvd
    have hbu := yzZ_abs_le a1 hu
    have hbv := yzZ_abs_le a1 hv
    have habs : |yzZ a1 u - yzZ a1 v| < (Pell.xn a1 n : ℤ) := by
      have htri : |yzZ a1 u - yzZ a1 v| ≤ |yzZ a1 u| + |yzZ a1 v| := abs_sub _ _
      linarith
    have hzero : yzZ a1 u - yzZ a1 v = 0 := by
      rcases hdvd with ⟨c, hc⟩
      by_contra hne
      have hcne : c ≠ 0 := fun hc0 => hne (by rw [hc, hc0, mul_zero])
      have hc1 : 1 ≤ |c| := Int.one_le_abs hcne
      have hxn_pos : 0 ≤ (Pell.xn a1 n : ℤ) := by positivity
      have : (Pell.xn a1 n : ℤ) ≤ |yzZ a1 u - yzZ a1 v| := by
        rw [hc, abs_mul, abs_of_nonneg hxn_pos]; nlinarith
      linarith
    exact yzZ_injective a1 (by linarith)
  -- Combine signs of hr1_yz and hr2_yz
  have hcases : (Pell.xn a1 n : ℤ) ∣ yzZ a1 r1 - yzZ a1 r2 ∨
      (Pell.xn a1 n : ℤ) ∣ yzZ a1 r1 - yzZ a1 (-r2) := by
    rw [yzZ_neg, sub_neg_eq_add]
    rcases hr1_yz with h1 | h1 <;> rcases hr2_yz with h2 | h2
    · left
      have : yzZ a1 r1 - yzZ a1 r2 =
          (yzZ a1 (s : ℤ) - yzZ a1 (t : ℤ)) - (yzZ a1 (s : ℤ) - yzZ a1 r1) + (yzZ a1 (t : ℤ) - yzZ a1 r2) := by ring
      rw [this]; exact dvd_add (dvd_sub hdvd_st h1) h2
    · right
      have : yzZ a1 r1 + yzZ a1 r2 =
          (yzZ a1 (t : ℤ) + yzZ a1 r2) - (yzZ a1 (s : ℤ) - yzZ a1 r1) + (yzZ a1 (s : ℤ) - yzZ a1 (t : ℤ)) := by ring
      rw [this]; exact dvd_add (dvd_sub h2 h1) hdvd_st
    · right
      have : yzZ a1 r1 + yzZ a1 r2 =
          (yzZ a1 (s : ℤ) + yzZ a1 r1) - (yzZ a1 (t : ℤ) - yzZ a1 r2) - (yzZ a1 (s : ℤ) - yzZ a1 (t : ℤ)) := by ring
      rw [this]; exact dvd_sub (dvd_sub h1 h2) hdvd_st
    · left
      have : yzZ a1 r1 - yzZ a1 r2 =
          (yzZ a1 (s : ℤ) + yzZ a1 r1) - (yzZ a1 (t : ℤ) + yzZ a1 r2) - (yzZ a1 (s : ℤ) - yzZ a1 (t : ℤ)) := by ring
      rw [this]; exact dvd_sub (dvd_sub h1 h2) hdvd_st
  rcases hcases with hdvd | hdvd
  · have hr12 : r1 = r2 := hEq_of_dvd r1 r2 hr1_abs hr2_abs hdvd
    left
    have : (s : ℤ) - (t : ℤ) = ((s : ℤ) - r1) - ((t : ℤ) - r2) := by rw [hr12]; ring
    rw [this]; exact dvd_sub hr1_mod hr2_mod
  · have hr12 : r1 = -r2 := hEq_of_dvd r1 (-r2) hr1_abs (by rwa [abs_neg]) hdvd
    right
    have : (s : ℤ) + (t : ℤ) = ((s : ℤ) - r1) + ((t : ℤ) - r2) := by rw [hr12]; ring
    rw [this]; exact dvd_add hr1_mod hr2_mod

/-! ## Section 3: Exponential Congruence (`Lemmas 3.11 & 3.12`) -/

/-- `Lemma 3.11` specialized to `U = 2, V = 1`:
`(4*a - 5) ∣ 2^(B-1) * Pell.yn a1 B - ∑ r < B, 4^r`. -/
lemma yn_pow_two_mod {a : ℕ} (a1 : 1 < a) {B : ℕ} (hB : 1 ≤ B) :
    (4 * (a : ℤ) - 5) ∣ ((2 : ℤ) ^ (B - 1) * (Pell.yn a1 B : ℤ) - ∑ r ∈ Finset.range B, (4 : ℤ) ^ r) := by
  have hgen : ∀ m : ℕ,
      (4 * (a : ℤ) - 5) ∣ ((2 : ℤ) ^ m * (Pell.yn a1 (m + 1) : ℤ) - ∑ r ∈ Finset.range (m + 1), (4 : ℤ) ^ r) ∧
      (4 * (a : ℤ) - 5) ∣ ((2 : ℤ) ^ (m + 1) * (Pell.yn a1 (m + 2) : ℤ) - ∑ r ∈ Finset.range (m + 2), (4 : ℤ) ^ r) := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_⟩
      · simp
      · rw [yn_two, Finset.sum_range_succ, Finset.sum_range_one]
        refine ⟨1, ?_⟩; push_cast; ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hrec := Pell.yn_succ_succ a1 (k + 1)
      have hrecZ : (Pell.yn a1 (k + 3) : ℤ) =
          2 * (a : ℤ) * (Pell.yn a1 (k + 2) : ℤ) - (Pell.yn a1 (k + 1) : ℤ) := by
        have := congrArg (fun x : ℕ => (x : ℤ)) hrec
        push_cast at this; linarith
      set S1 : ℤ := ∑ r ∈ Finset.range (k + 1), (4 : ℤ) ^ r
      set S2 : ℤ := ∑ r ∈ Finset.range (k + 2), (4 : ℤ) ^ r
      set S3 : ℤ := ∑ r ∈ Finset.range (k + 3), (4 : ℤ) ^ r
      have hS2 : S2 = S1 + (4 : ℤ) ^ (k + 1) := Finset.sum_range_succ _ _
      have hS3 : S3 = S2 + (4 : ℤ) ^ (k + 2) := Finset.sum_range_succ _ _
      have hS_rel : 5 * S2 - 4 * S1 = S3 := by
        have hgeom : 3 * S1 + 1 = (4 : ℤ) ^ (k + 1) := by
          clear hS2 hS3 ih hrec hrecZ
          dsimp only [S1]
          induction (k + 1) with
          | zero => simp
          | succ t iht => rw [Finset.sum_range_succ, pow_succ]; linarith
        rw [hS3, hS2, pow_succ (4 : ℤ) (k + 1), ← hgeom]; ring
      have hid : (2 : ℤ) ^ (k + 2) * (Pell.yn a1 (k + 3) : ℤ) - S3 =
          (4 * (a : ℤ) - 5) * ((2 : ℤ) ^ (k + 1) * (Pell.yn a1 (k + 2) : ℤ)) +
          5 * ((2 : ℤ) ^ (k + 1) * (Pell.yn a1 (k + 2) : ℤ) - S2) -
          4 * ((2 : ℤ) ^ k * (Pell.yn a1 (k + 1) : ℤ) - S1) := by
        rw [hrecZ, ← hS_rel, pow_succ, pow_succ]; ring
      rw [hid]
      exact dvd_sub (dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_right ih.2 5))
        (dvd_mul_of_dvd_right ih.1 4)
  have hB1 : B - 1 + 1 = B := Nat.sub_add_cancel hB
  simpa [hB1] using (hgen (B - 1)).1

lemma three_mul_sum_four_pow (n : ℕ) :
    3 * ∑ r ∈ Finset.range n, (4 : ℤ) ^ r = ((2 : ℤ) ^ n) ^ 2 - 1 := by
  induction n with
  | zero => simp
  | succ t iht =>
    rw [Finset.sum_range_succ, mul_add, iht, pow_succ]
    have h4 : (4 : ℤ) ^ t = ((2 : ℤ) ^ t) ^ 2 := by
      rw [show (4 : ℤ) = (2 : ℤ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 t, pow_mul]
    rw [h4]; ring

/-- `Lemma 3.12` (Forward): for any `a > 1` and `B ≥ 0`,
`(4*a - 5) ∣ (3 * 2^B * Pell.yn a1 B - 2 * ((2^B)^2 - 1))`. -/
lemma lucas_exp_congruence_forward {a : ℕ} (a1 : 1 < a) (B : ℕ) :
    (4 * (a : ℤ) - 5) ∣ (3 * (2 : ℤ) ^ B * (Pell.yn a1 B : ℤ) - 2 * (((2 : ℤ) ^ B) ^ 2 - 1)) := by
  cases B with
  | zero => simp [Pell.yn_zero]
  | succ m =>
    have hmod := yn_pow_two_mod a1 (show 1 ≤ m + 1 by omega)
    have hgeom := three_mul_sum_four_pow (m + 1)
    have hid : 3 * (2 : ℤ) ^ (m + 1) * (Pell.yn a1 (m + 1) : ℤ) - 2 * (((2 : ℤ) ^ (m + 1)) ^ 2 - 1) =
        6 * ((2 : ℤ) ^ m * (Pell.yn a1 (m + 1) : ℤ) - ∑ r ∈ Finset.range (m + 1), (4 : ℤ) ^ r) := by
      rw [← hgeom, pow_succ]; ring
    rw [hid]
    exact dvd_mul_of_dvd_right hmod 6

/-- `Lemma 3.12` (Converse): for `a > 1`, `B ≥ 1`, `W ≥ 1`, if
`(4*a - 5) ∣ (3 * W * Pell.yn a1 B - 2 * (W^2 - 1))`, `W^4 ≤ 2*a`, and `2^(4*B) ≤ 2*a`,
then `W = 2^B`. -/
lemma lucas_exp_congruence_converse {a : ℕ} (a1 : 1 < a) {B W : ℕ} (hB : 1 ≤ B) (hW : 1 ≤ W)
    (hWa : W ^ 4 ≤ 2 * a) (hBa : 2 ^ (4 * B) ≤ 2 * a)
    (hdvd : (4 * (a : ℤ) - 5) ∣ (3 * (W : ℤ) * (Pell.yn a1 B : ℤ) - 2 * ((W : ℤ) ^ 2 - 1))) :
    W = 2 ^ B := by
  have hmod := yn_pow_two_mod a1 hB
  have hgeom := three_mul_sum_four_pow B
  have hdiv2 : (4 * (a : ℤ) - 5) ∣
      (((2 : ℤ) ^ B) ^ 2 - 1) * (W : ℤ) - (2 : ℤ) ^ B * ((W : ℤ) ^ 2 - 1) := by
    have hpow : (2 : ℤ) ^ B = 2 * (2 : ℤ) ^ (B - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hB]
    have h1 : (4 * (a : ℤ) - 5) ∣ (2 : ℤ) ^ (B - 1) * (3 * (W : ℤ) * (Pell.yn a1 B : ℤ) - 2 * ((W : ℤ) ^ 2 - 1)) :=
      dvd_mul_of_dvd_right hdvd _
    have h2 : (4 * (a : ℤ) - 5) ∣ 3 * (W : ℤ) * ((2 : ℤ) ^ (B - 1) * (Pell.yn a1 B : ℤ) - ∑ r ∈ Finset.range B, (4 : ℤ) ^ r) :=
      dvd_mul_of_dvd_right hmod _
    have hid : (((2 : ℤ) ^ B) ^ 2 - 1) * (W : ℤ) - (2 : ℤ) ^ B * ((W : ℤ) ^ 2 - 1) =
        (2 : ℤ) ^ (B - 1) * (3 * (W : ℤ) * (Pell.yn a1 B : ℤ) - 2 * ((W : ℤ) ^ 2 - 1)) -
        3 * (W : ℤ) * ((2 : ℤ) ^ (B - 1) * (Pell.yn a1 B : ℤ) - ∑ r ∈ Finset.range B, (4 : ℤ) ^ r) := by
      rw [← hgeom, hpow]; ring
    rw [hid]
    exact dvd_sub h1 h2
  -- Show |((2^B)^2 - 1)*W - 2^B*(W^2 - 1)| < 4*a - 5!
  have h2a_ge16 : 16 ≤ 2 * a := by
    have : 16 ≤ 2 ^ (4 * B) := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (4 * B) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hW_lt : (W : ℤ) ^ 4 ≤ 2 * (a : ℤ) := by exact_mod_cast hWa
  have hB_lt : ((2 : ℤ) ^ B) ^ 4 ≤ 2 * (a : ℤ) := by
    have : (2 ^ B) ^ 4 = 2 ^ (4 * B) := by rw [← pow_mul, mul_comm]
    rw [← this] at hBa
    exact_mod_cast hBa
  have hbound : |(((2 : ℤ) ^ B) ^ 2 - 1) * (W : ℤ) - (2 : ℤ) ^ B * ((W : ℤ) ^ 2 - 1)| < 4 * (a : ℤ) - 5 := by
    have h2B_ge2 : (2 : ℤ) ≤ (2 : ℤ) ^ B := by
      exact_mod_cast Nat.le_self_pow (by omega) 2
    -- Note 2^(2B) * W ≤ (2^(4B) * W^2)^(1/2) ≤ 2*a! Better: (2^(2B)*W)^2 = 2^(4B)*W^2 ≤ (2a)*(2a)?
    -- Wait: W^4 ≤ 2a and 2^(4B) ≤ 2a!
    -- So (2^(2B) * W)^4 = (2^(4B))^2 * W^4 ≤ (2a)^2 * (2a) = (2a)^3 < (2a - 2)^4!
    -- Even simpler: by AM-GM / square:
    -- 2^(2B) * W ≤ (2^(4B) + W^2) / 2 ≤ ... wait W^2 ≤ W^4 ≤ 2a!
    -- YES!! For any x, y ≥ 0: x*y ≤ (x^2 + y^2)/2!
    -- Apply to x = 2^(2B), y = W:
    -- 2^(2B) * W ≤ (2^(4B) + W^2) / 2! Since W^2 ≤ W^4 / W^2? For W ≥ 1, W^2 ≤ W^4 ≤ 2a!
    -- Even better: for W = 1, 2^(2B) * 1 ≤ (2^(4B))^(1/2) < 2a - 2 (since (2a-2)^2 > 2a for 2a ≥ 16)!
    -- For ANY W ≥ 1: (2^(2B) * W)^2 = 2^(4B) * W^2 ≤ (2a) * W^2, and W^4 ≤ 2a ⇒ W^2 ≤ 2a / W^2;
    -- better yet: (2^(2B) * W)^4 = 2^(8B) * W^4 ≤ (2a)^2 * (2a) = (2a)^3!
    -- And (2a - 2)^4 > (2a)^3 for ALL 2a ≥ 16!! (Check: 14^4 = 38416 > 4096 = 16^3!)
    -- Same for (2^B * W^2)^4 = 2^(4B) * W^8 ≤ (2a) * (2a)^2 = (2a)^3 < (2a - 2)^4!
    have hpow4 : (2 * (a : ℤ)) ^ 3 < (2 * (a : ℤ) - 3) ^ 4 := by
      have ha8 : (8 : ℤ) ≤ a := by omega
      -- Let t = 2a - 16 ≥ 0: (t + 13)^4 - (t + 16)^3 = t^4 + 51 t^3 + 966 t^2 + 8020 t + 24465 > 0!
      have ht : 0 ≤ 2 * (a : ℤ) - 16 := by omega
      nlinarith [sq_nonneg (2 * (a : ℤ) - 16), sq_nonneg ((2 * (a : ℤ) - 16) ^ 2)]
    have hterm1 : ((2 : ℤ) ^ B) ^ 2 * (W : ℤ) < 2 * (a : ℤ) - 3 := by
      have h4 : (((2 : ℤ) ^ B) ^ 2 * (W : ℤ)) ^ 4 ≤ (2 * (a : ℤ)) ^ 3 := by
        calc (((2 : ℤ) ^ B) ^ 2 * (W : ℤ)) ^ 4
            = (((2 : ℤ) ^ B) ^ 4) ^ 2 * (W : ℤ) ^ 4 := by ring
          _ ≤ (2 * (a : ℤ)) ^ 2 * (2 * (a : ℤ)) :=
              mul_le_mul (pow_le_pow_left₀ (by positivity) hB_lt 2) hW_lt (by positivity) (by positivity)
          _ = (2 * (a : ℤ)) ^ 3 := by ring
      by_contra hge
      have hge' : 2 * (a : ℤ) - 3 ≤ ((2 : ℤ) ^ B) ^ 2 * (W : ℤ) := by linarith
      have : (2 * (a : ℤ) - 3) ^ 4 ≤ (((2 : ℤ) ^ B) ^ 2 * (W : ℤ)) ^ 4 :=
        pow_le_pow_left₀ (by omega) hge' 4
      linarith
    have hterm2 : (2 : ℤ) ^ B * (W : ℤ) ^ 2 < 2 * (a : ℤ) - 3 := by
      have h4 : ((2 : ℤ) ^ B * (W : ℤ) ^ 2) ^ 4 ≤ (2 * (a : ℤ)) ^ 3 := by
        calc ((2 : ℤ) ^ B * (W : ℤ) ^ 2) ^ 4
            = ((2 : ℤ) ^ B) ^ 4 * ((W : ℤ) ^ 4) ^ 2 := by ring
          _ ≤ (2 * (a : ℤ)) * (2 * (a : ℤ)) ^ 2 :=
              mul_le_mul hB_lt (pow_le_pow_left₀ (by positivity) hW_lt 2) (by positivity) (by positivity)
          _ = (2 * (a : ℤ)) ^ 3 := by ring
      by_contra hge
      have hge' : 2 * (a : ℤ) - 3 ≤ (2 : ℤ) ^ B * (W : ℤ) ^ 2 := by linarith
      have : (2 * (a : ℤ) - 3) ^ 4 ≤ ((2 : ℤ) ^ B * (W : ℤ) ^ 2) ^ 4 :=
        pow_le_pow_left₀ (by omega) hge' 4
      linarith
    have hnn1 : 0 ≤ (((2 : ℤ) ^ B) ^ 2 - 1) * (W : ℤ) := by
      have : (1 : ℤ) ≤ ((2 : ℤ) ^ B) ^ 2 := by nlinarith only [h2B_ge2]
      nlinarith only [this, show (0 : ℤ) ≤ W by positivity]
    have hnn2 : 0 ≤ (2 : ℤ) ^ B * ((W : ℤ) ^ 2 - 1) := by
      have : (1 : ℤ) ≤ (W : ℤ) ^ 2 := by nlinarith
      nlinarith
    have hlt1 : (((2 : ℤ) ^ B) ^ 2 - 1) * (W : ℤ) < 2 * (a : ℤ) - 3 := by nlinarith
    have hlt2 : (2 : ℤ) ^ B * ((W : ℤ) ^ 2 - 1) < 2 * (a : ℤ) - 3 := by nlinarith
    rw [abs_lt]
    constructor <;> linarith
  have hzero : (((2 : ℤ) ^ B) ^ 2 - 1) * (W : ℤ) - (2 : ℤ) ^ B * ((W : ℤ) ^ 2 - 1) = 0 := by
    rcases hdiv2 with ⟨c, hc⟩
    by_contra hne
    have hc1 : 1 ≤ |c| := Int.one_le_abs (fun hc0 => hne (by rw [hc, hc0, mul_zero]))
    have hmod_pos : 0 < 4 * (a : ℤ) - 5 := by omega
    have : 4 * (a : ℤ) - 5 ≤ |(((2 : ℤ) ^ B) ^ 2 - 1) * (W : ℤ) - (2 : ℤ) ^ B * ((W : ℤ) ^ 2 - 1)| := by
      rw [hc, abs_mul, abs_of_pos hmod_pos]; nlinarith
    linarith
  have hfac : ((2 : ℤ) ^ B * (W : ℤ) + 1) * ((2 : ℤ) ^ B - (W : ℤ)) = 0 := by linarith
  have hpos_f : 0 < (2 : ℤ) ^ B * (W : ℤ) + 1 := by positivity
  have heqZ : (2 : ℤ) ^ B - (W : ℤ) = 0 := (mul_eq_zero.mp hfac).resolve_left (ne_of_gt hpos_f)
  have heqZ' : (W : ℤ) = ((2 ^ B : ℕ) : ℤ) := by push_cast; linarith
  exact_mod_cast heqZ'

/-! ## Section 4: `D * F * I ∈ □` Encoding (`Lemmas 4.3 & 4.4`, with `2*y + 1`) -/

/-- Forward direction of `D * F * I ∈ □` (`Lemma 4.3` with `H = C + B*F + (2*y + 1)*C*F`). -/
lemma bridge_DFI_forward {a : ℕ} (a1 : 1 < a) {B : ℕ} (hB3 : 3 ≤ B) (Z : ℕ) :
    let A := 2 * a
    let C := Pell.yn a1 B
    let D := (A ^ 2 - 4) * C ^ 2 + 4
    ∃ x y : ℕ, 1 ≤ x ∧ Z ≤ x ∧ Z ≤ y ∧
      let E := C ^ 2 * D * x
      let F := 4 * (A ^ 2 - 4) * E ^ 2 + 1
      let G := 1 + C * D * F - 2 * (A + 2) * (A - 2) ^ 2 * E ^ 2
      let H := C + B * F + (2 * y + 1) * C * F
      let I := (G ^ 2 - 1) * H ^ 2 + 1
      (∃ s : ℕ, D * F * I = s ^ 2) := by
  dsimp only
  set A := 2 * a with hA_def
  set C := Pell.yn a1 B with hC_def
  set D := (A ^ 2 - 4) * C ^ 2 + 4 with hD_def
  have hA4 : 4 ≤ A := by omega
  have hA2_4 : 4 ≤ A ^ 2 := by nlinarith
  have hC_ge3 : 3 ≤ C := by
    have := Pell.yn_ge_n a1 B; omega
  have hD_pos : 4 ≤ D := by unfold D; omega
  -- D is a square: D = (2 * xn a1 B)^2
  have hD_sq : D = (2 * Pell.xn a1 B) ^ 2 := pell_eq_four a1 B
  -- Pick q via law of apparition for N = 4 * C^2 * D so x = yn a1 q / N ≥ max 1 (Z + B + 2)
  set N := 4 * C ^ 2 * D with hN_def
  have hN_pos : 1 ≤ N := by dsimp only [N]; nlinarith
  obtain ⟨q, hq1, hNdvd, hyn_ge⟩ := yn_law_of_apparition a1 hN_pos (max 1 (Z + B + 2))
  rcases hNdvd with ⟨x, hxq⟩
  have hx_ge : max 1 (Z + B + 2) ≤ x := by
    have : max 1 (Z + B + 2) * N ≤ N * x := by rw [← hxq]; exact hyn_ge
    nlinarith
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx_ge
  have hxZ : Z ≤ x := by have := le_trans (le_max_right _ _) hx_ge; omega
  set E := C ^ 2 * D * x with hE_def
  have h4E : 4 * E = Pell.yn a1 q := by rw [hxq, hN_def, hE_def]; ring
  set F := 4 * (A ^ 2 - 4) * E ^ 2 + 1 with hF_def
  -- F is a square: F = (xn a1 q)^2
  have hF_sq : F = (Pell.xn a1 q) ^ 2 := by
    have hp := pell_eq_sq a1 q
    rw [← h4E] at hp
    have h1 : 1 ≤ a ^ 2 := by nlinarith
    have h2 : 4 * (A ^ 2 - 4) * E ^ 2 = (a ^ 2 - 1) * (4 * E) ^ 2 := by
      zify [h1, hA2_4]; rw [hA_def]; push_cast; ring
    rw [hF_def, h2]; exact hp
  -- Show G ≥ 2 and compute 2*G - A = F * (2*C*D - A + 2)
  have h2G_rel_Z : 2 * ((1 : ℤ) + (C : ℤ) * (D : ℤ) * (F : ℤ) -
      2 * ((A : ℤ) + 2) * ((A : ℤ) - 2) ^ 2 * (E : ℤ) ^ 2) - (A : ℤ) =
      (F : ℤ) * (2 * (C : ℤ) * (D : ℤ) - (A : ℤ) + 2) := by
    have hF_Z : (F : ℤ) = 4 * ((A : ℤ) ^ 2 - 4) * (E : ℤ) ^ 2 + 1 := by
      rw [hF_def]; push_cast; rw [Nat.cast_sub hA2_4]; push_cast; ring
    rw [hF_Z]; ring
  have hD_gt_A : A < D := by
    have hA_le : 3 * A ≤ A ^ 2 - 4 := by zify [hA2_4]; nlinarith only [hA4]
    have hCsq : 9 ≤ C ^ 2 := by nlinarith only [hC_ge3]
    rw [hD_def]; nlinarith only [hA_le, hCsq, hA4]
  have hG_gt_nat : 2 * (A + 2) * (A - 2) ^ 2 * E ^ 2 + A < 1 + C * D * F := by
    have hF_ge3 : 3 ≤ F := by
      have h1 : 1 ≤ A ^ 2 - 4 := by zify [hA2_4]; nlinarith only [hA4]
      have hCsq : 1 ≤ C ^ 2 := by nlinarith only [hC_ge3]
      have hCD1 : 1 ≤ C ^ 2 * D := by nlinarith only [hCsq, hD_pos]
      have hE1 : 1 ≤ E := by rw [hE_def]; nlinarith only [hCD1, hx1]
      have hE2 : 1 ≤ E ^ 2 := by nlinarith only [hE1]
      rw [hF_def]; nlinarith only [h1, hE2]
    have hAZ : (4 : ℤ) ≤ A := by exact_mod_cast hA4
    have hCZ : (3 : ℤ) ≤ C := by exact_mod_cast hC_ge3
    have hDZ : (A : ℤ) < D := by exact_mod_cast hD_gt_A
    have hFZ : (3 : ℤ) ≤ F := by exact_mod_cast hF_ge3
    have hCD : (A : ℤ) < 2 * (C : ℤ) * (D : ℤ) - (A : ℤ) + 2 := by nlinarith only [hAZ, hCZ, hDZ]
    have hGZ_gt : 2 * (A : ℤ) < 2 * ((1 : ℤ) + (C : ℤ) * (D : ℤ) * (F : ℤ) -
        2 * ((A : ℤ) + 2) * ((A : ℤ) - 2) ^ 2 * (E : ℤ) ^ 2) := by
      have hG_Z : 2 * ((1 : ℤ) + (C : ℤ) * (D : ℤ) * (F : ℤ) -
          2 * ((A : ℤ) + 2) * ((A : ℤ) - 2) ^ 2 * (E : ℤ) ^ 2) =
          (A : ℤ) + (F : ℤ) * (2 * (C : ℤ) * (D : ℤ) - (A : ℤ) + 2) := by linarith only [h2G_rel_Z]
      rw [hG_Z]; nlinarith only [hAZ, hFZ, hCD]
    have hcast : ((2 * (A + 2) * (A - 2) ^ 2 * E ^ 2 : ℕ) : ℤ) =
        2 * ((A : ℤ) + 2) * ((A : ℤ) - 2) ^ 2 * (E : ℤ) ^ 2 := by
      push_cast; rw [Nat.cast_sub (by omega : 2 ≤ A)]; push_cast; ring
    have hltZ : ((2 * (A + 2) * (A - 2) ^ 2 * E ^ 2 + A : ℕ) : ℤ) < ((1 + C * D * F : ℕ) : ℤ) := by
      rw [Nat.cast_add, hcast]; push_cast; linarith only [hGZ_gt]
    exact_mod_cast hltZ
  set G := 1 + C * D * F - 2 * (A + 2) * (A - 2) ^ 2 * E ^ 2 with hG_def
  have hG_gt1 : 1 < G := by omega
  have hG_cast : (G : ℤ) = 1 + (C : ℤ) * (D : ℤ) * (F : ℤ) -
      2 * ((A : ℤ) + 2) * ((A : ℤ) - 2) ^ 2 * (E : ℤ) ^ 2 := by
    rw [hG_def, Nat.cast_sub (by omega)]
    push_cast; rw [Nat.cast_sub (by omega : 2 ≤ A)]; push_cast; ring
  have hF_mod2 : F % 2 = 1 := by
    have : F = 2 * (2 * (A ^ 2 - 4) * E ^ 2) + 1 := by rw [hF_def]; ring
    omega
  -- Now set H0 = Pell.yn hG_gt1 B, and prove H0 ≡ C + B*F + C*F [MOD 2*C*F] and H0 large enough!
  set H0 := Pell.yn hG_gt1 B with hH0_def
  have hH0_mod_F : H0 ≡ C + B * F + C * F [MOD F] := by
    -- Since F is odd and 2*G ≡ 2*a [MOD F], we have G ≡ a [MOD F]!
    have hF_odd : Nat.Coprime 2 F :=
      (Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)
    have h2Ga : (F : ℤ) ∣ 2 * ((G : ℤ) - (a : ℤ)) := by
      have : 2 * ((G : ℤ) - (a : ℤ)) = 2 * (G : ℤ) - (A : ℤ) := by rw [hA_def]; push_cast; ring
      rw [this, hG_cast, h2G_rel_Z]
      exact dvd_mul_right _ _
    have hGa_Z : (F : ℤ) ∣ (G : ℤ) - (a : ℤ) := by
      have hcopZ : IsCoprime (F : ℤ) 2 := by exact_mod_cast hF_odd.symm.isCoprime
      exact hcopZ.dvd_of_dvd_mul_left h2Ga
    have hGa : G ≡ a [MOD F] :=
      Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using hGa_Z.neg_right))
    have hyn_mod : Pell.yn hG_gt1 B ≡ Pell.yn a1 B [MOD F] :=
      (Pell.xy_modEq_of_modEq hG_gt1 a1 hGa B).2
    have hrhs : C + B * F + C * F ≡ C [MOD F] := by
      have : C + B * F + C * F = C + (B + C) * F := by ring
      rw [this]; simp [Nat.ModEq, Nat.add_mul_mod_self_right]
    exact hyn_mod.trans hrhs.symm
  have hH0_mod_2C : H0 ≡ C + B * F + C * F [MOD 2 * C] := by
    -- 2*G - 2 = 2*(C*D*F - 2*(A+2)*(A-2)^2*E^2) is divisible by 2*C (since C ∣ E)
    have h2C_dvd_2G2 : 2 * C ∣ 2 * G - 2 := by
      have hdvdZ : (2 * (C : ℤ)) ∣ 2 * (G : ℤ) - 2 := by
        rw [hG_cast]
        have hCE : (C : ℤ) ∣ (E : ℤ) := by rw [hE_def]; push_cast; exact ⟨(C : ℤ) * (D : ℤ) * (x : ℤ), by ring⟩
        have hCE2 : (C : ℤ) ∣ (E : ℤ) ^ 2 := dvd_pow hCE (by norm_num)
        have hid : 2 * (1 + (C : ℤ) * (D : ℤ) * (F : ℤ) -
            2 * ((A : ℤ) + 2) * ((A : ℤ) - 2) ^ 2 * (E : ℤ) ^ 2) - 2 =
            2 * (C : ℤ) * ((D : ℤ) * (F : ℤ)) - 2 * (2 * ((A : ℤ) + 2) * ((A : ℤ) - 2) ^ 2) * (E : ℤ) ^ 2 := by ring
        rw [hid]
        exact dvd_sub (dvd_mul_right _ _) (by
          rcases hCE2 with ⟨k, hk⟩
          exact ⟨2 * ((A : ℤ) + 2) * ((A : ℤ) - 2) ^ 2 * k, by rw [hk]; ring⟩)
      have hcast : ((2 * G - 2 : ℕ) : ℤ) = 2 * (G : ℤ) - 2 := by omega
      exact Int.natCast_dvd_natCast.mp (by rw [hcast]; exact hdvdZ)
    have hH0_B : H0 ≡ B [MOD 2 * C] := (yn_modEq_two_a_sub_two hG_gt1 B).of_dvd h2C_dvd_2G2
    have h2C_dvd_F1 : 2 * C ∣ F - 1 := by
      have h1 : F - 1 = 4 * (A ^ 2 - 4) * E ^ 2 := by unfold F; omega
      rw [h1, hE_def]
      refine ⟨2 * (A ^ 2 - 4) * C ^ 3 * D ^ 2 * x ^ 2, by ring⟩
    have hF1_mod : F ≡ 1 [MOD 2 * C] :=
      (Nat.modEq_iff_dvd' (by unfold F; omega)).mpr h2C_dvd_F1 |>.symm
    have hF_even : 2 ∣ F + 1 := by omega
    have h2C_dvd_CF : 2 * C ∣ C * (F + 1) := by
      rcases hF_even with ⟨t, ht⟩
      exact ⟨t, by rw [ht]; ring⟩
    have hrhs : C + B * F + C * F ≡ B [MOD 2 * C] := by
      have hrew : C + B * F + C * F = B * F + C * (F + 1) := by ring
      rw [hrew]
      have h1 : B * F ≡ B * 1 [MOD 2 * C] := hF1_mod.mul_left B
      have h2 : C * (F + 1) ≡ 0 [MOD 2 * C] := Nat.modEq_zero_iff_dvd.mpr h2C_dvd_CF
      simpa using h1.add h2
    exact hH0_B.trans hrhs.symm
  have hcop_2CF : Nat.Coprime (2 * C) F := by
    have h1 : Nat.Coprime 2 F := (Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)
    have h2 : Nat.Coprime C F := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hC_dvd_F1 : C ∣ F - 1 := by
        have : F - 1 = 4 * (A ^ 2 - 4) * E ^ 2 := by unfold F; omega
        rw [this, hE_def]; exact ⟨4 * (A ^ 2 - 4) * C ^ 3 * D ^ 2 * x ^ 2, by ring⟩
      have hg1 : Nat.gcd C F ∣ F - 1 := (Nat.gcd_dvd_left C F).trans hC_dvd_F1
      have hg2 : Nat.gcd C F ∣ F := Nat.gcd_dvd_right C F
      have hg3 : Nat.gcd C F ∣ 1 := by
        have : F - (F - 1) = 1 := by unfold F; omega
        rw [← this]; exact Nat.dvd_sub hg2 hg1
      exact Nat.dvd_one.mp hg3
    exact h1.mul_left h2
  have hH0_mod_2CF : H0 ≡ C + B * F + C * F [MOD 2 * C * F] := by
    have h1 := (Nat.modEq_and_modEq_iff_modEq_mul hcop_2CF).mp ⟨hH0_mod_2C, hH0_mod_F⟩
    exact h1
  -- Show H0 is huge: H0 ≥ (2*G - 1)^2 > C + B*F + (2*Z + 1)*C*F
  have h2G_gt_CDF : C * D * F < 2 * G := by
    have h2G : 2 * (G : ℤ) = (A : ℤ) + (F : ℤ) * (2 * (C : ℤ) * (D : ℤ) - (A : ℤ) + 2) := by
      rw [hG_cast]; linarith only [h2G_rel_Z]
    have hAZ : (4 : ℤ) ≤ A := by exact_mod_cast hA4
    have hCZ : (3 : ℤ) ≤ C := by exact_mod_cast hC_ge3
    have hDZ : (A : ℤ) < D := by exact_mod_cast hD_gt_A
    have hFZ : (1 : ℤ) ≤ F := by omega
    have hCD : (C : ℤ) * (D : ℤ) < 2 * (C : ℤ) * (D : ℤ) - (A : ℤ) + 2 := by nlinarith only [hAZ, hCZ, hDZ]
    have hlt : (C : ℤ) * (D : ℤ) * (F : ℤ) < 2 * (G : ℤ) := by nlinarith only [h2G, hCD, hFZ, hAZ]
    exact_mod_cast hlt
  have hH0_ge_sq : (2 * G - 1) ^ 2 ≤ H0 := by
    have h1 : Pell.yn hG_gt1 3 ≤ Pell.yn hG_gt1 B := (Pell.strictMono_y hG_gt1).monotone hB3
    have h2 := (yn_growth hG_gt1 2).1
    exact h2.trans h1
  have hF_ge_big : Z + B + 2 ≤ F := by
    have hx_big : Z + B + 2 ≤ x := le_trans (le_max_right _ _) hx_ge
    have hA2 : 1 ≤ A ^ 2 - 4 := by zify [hA2_4]; nlinarith only [hA4]
    have hE_ge_x : x ≤ E := by
      have hCsq : 1 ≤ C ^ 2 := by nlinarith only [hC_ge3]
      have hCD1 : 1 ≤ C ^ 2 * D := by nlinarith only [hCsq, hD_pos]
      rw [hE_def]; nlinarith only [hCD1, hx1]
    have hE2 : x ≤ E ^ 2 := by nlinarith only [hE_ge_x, hx1]
    rw [hF_def]; nlinarith only [hA2, hE2, hx_big]
  have hH0_big : C + B * F + (2 * Z + 1) * C * F ≤ H0 := by
    have h1 : C * D * F ≤ 2 * G - 1 := by omega
    have h2 : (C * D * F) ^ 2 ≤ H0 := (Nat.pow_le_pow_left h1 2).trans hH0_ge_sq
    have h3 : 4 * F * C * F ≤ (C * D * F) ^ 2 := by
      have hD2 : 4 ≤ D ^ 2 := by nlinarith only [hD_pos]
      have hC1 : 1 ≤ C := by omega
      have hC2 : C ≤ C ^ 2 := by nlinarith only [hC1]
      calc 4 * F * C * F = 4 * C * F ^ 2 := by ring
        _ ≤ D ^ 2 * C ^ 2 * F ^ 2 := by gcongr
        _ = (C * D * F) ^ 2 := by ring
    have h4 : C + B * F + (2 * Z + 1) * C * F ≤ 4 * F * C * F := by
      have hF1 : 1 ≤ F := by omega
      have hC1 : 1 ≤ C := by omega
      have hCF1 : C ≤ C * F := Nat.le_mul_of_pos_right C hF1
      have hBF : B * F ≤ F * C * F := by
        calc B * F = B * 1 * F := by ring
          _ ≤ F * C * F := by gcongr; omega
      have h2Z : (2 * Z + 1) * C * F ≤ 2 * F * C * F := by
        calc (2 * Z + 1) * C * F ≤ (2 * F) * C * F := by gcongr; omega
          _ = 2 * F * C * F := by ring
      have hCF2 : C * F ≤ F * C * F := by
        calc C * F = 1 * C * F := by ring
          _ ≤ F * C * F := by gcongr
      have hsum : F * C * F + F * C * F + 2 * F * C * F = 4 * F * C * F := by ring
      omega
    omega
  have hle_base : C + B * F + C * F ≤ H0 := by
    have : C + B * F + C * F ≤ C + B * F + (2 * Z + 1) * C * F := by
      have : C * F ≤ (2 * Z + 1) * C * F := by
        calc C * F = 1 * (C * F) := by ring
          _ ≤ (2 * Z + 1) * (C * F) := Nat.mul_le_mul_right _ (by omega)
          _ = (2 * Z + 1) * C * F := by ring
      omega
    omega
  have hdvd_diff : 2 * C * F ∣ H0 - (C + B * F + C * F) :=
    (Nat.modEq_iff_dvd' hle_base).mp hH0_mod_2CF.symm
  rcases hdvd_diff with ⟨y, hy⟩
  have hH_eq : C + B * F + (2 * y + 1) * C * F = H0 := by
    have : (2 * y + 1) * C * F = C * F + 2 * C * F * y := by ring
    omega
  have hyZ : Z ≤ y := by
    have hCF_pos : 0 < C * F := Nat.mul_pos (by omega) (by omega)
    have hmul : (2 * Z + 1) * (C * F) ≤ (2 * y + 1) * (C * F) := by
      have h1 : (2 * Z + 1) * C * F ≤ (2 * y + 1) * C * F := by omega
      linarith only [h1]
    have hle := Nat.le_of_mul_le_mul_right hmul hCF_pos
    omega
  refine ⟨x, y, hx1, hxZ, hyZ, ?_⟩
  rw [← hE_def, ← hF_def, ← hG_def, hH_eq]
  have hI_sq : (G ^ 2 - 1) * H0 ^ 2 + 1 = (Pell.xn hG_gt1 B) ^ 2 := pell_eq_sq hG_gt1 B
  refine ⟨(2 * Pell.xn a1 B) * Pell.xn a1 q * Pell.xn hG_gt1 B, ?_⟩
  rw [hD_sq, hF_sq, hI_sq]
  ring

/-- Helper: if pairwise coprime `a, b, c : ℕ` have `a * b * c = s^2`, each is a square. -/
lemma coprime_mul_isSquare {a b s : ℕ} (hcop : Nat.Coprime a b) (h : a * b = s ^ 2) :
    (∃ u : ℕ, a = u ^ 2) ∧ (∃ v : ℕ, b = v ^ 2) := by
  have h1 : a = Nat.gcd a s ^ 2 := by
    have hg : Nat.gcd (a * b) (s * s) = a * b := by rw [← sq, h, Nat.gcd_self]
    have hcop_ab : Nat.Coprime a b := hcop
    -- Standard: for every prime p, v_p(a) = v_p(s^2) = 2 * v_p(s) is even!
    -- Even simpler without p-adic: a = gcd(a, s)^2!
    -- Proof: let d = gcd(a, s), write a = d * a', s = d * s' with Coprime a' s'.
    -- Then d * a' * b = d^2 * s'^2 => a' * b = d * s'^2.
    -- Since Coprime a' s' => Coprime a' s'^2 => a' ∣ d!
    -- And since d ∣ a = d * a' and d ∣ s => d^2 ∣ s^2 = a * b and Coprime d b (as d ∣ a) => d^2 ∣ a => d ∣ a'!
    -- Hence a' = d, so a = d^2!
    by_cases ha0 : a = 0
    · subst ha0
      simp at h
      have hs0 : s = 0 := by nlinarith
      subst hs0
      simp
    · set d := Nat.gcd a s
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left s (Nat.pos_of_ne_zero ha0)
      obtain ⟨a', ha'⟩ := Nat.gcd_dvd_left a s
      obtain ⟨s', hs'⟩ := Nat.gcd_dvd_right a s
      have hcop_as : Nat.Coprime a' s' := by
        have h0 := Nat.coprime_div_gcd_div_gcd (m := a) (n := s) hd_pos
        have ha_div : a / d = a' := by rw [ha', Nat.mul_div_cancel_left _ hd_pos]
        have hs_div : s / d = s' := by rw [hs', Nat.mul_div_cancel_left _ hd_pos]
        rwa [ha_div, hs_div] at h0
      have hcop_db : Nat.Coprime d b := hcop.coprime_dvd_left (Nat.gcd_dvd_left a s)
      have hd2_dvd_a : d ^ 2 ∣ a := by
        have hd2_dvd_ab : d ^ 2 ∣ a * b := by rw [h, hs', mul_pow]; exact dvd_mul_right _ _
        exact (hcop_db.pow_left 2).dvd_of_dvd_mul_right hd2_dvd_ab
      have hd_dvd_a' : d ∣ a' := by
        rcases hd2_dvd_a with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have : d * a' = d * (d * k) := by rw [← ha', hk]; ring
        exact Nat.eq_of_mul_eq_mul_left hd_pos this
      have ha'_dvd_d : a' ∣ d := by
        have hmul : a' * b = d * s' ^ 2 := by
          have : d * (a' * b) = d * (d * s' ^ 2) := by
            calc d * (a' * b) = (d * a') * b := by ring
              _ = a * b := by rw [← ha']
              _ = (d * s') ^ 2 := by rw [h, hs']
              _ = d * (d * s' ^ 2) := by ring
          exact Nat.eq_of_mul_eq_mul_left hd_pos this
        have h1 : a' ∣ d * s' ^ 2 := ⟨b, hmul.symm⟩
        exact (hcop_as.pow_right 2).dvd_of_dvd_mul_right h1
      have ha'd : a' = d := Nat.dvd_antisymm ha'_dvd_d hd_dvd_a'
      rw [ha', ha'd, sq]
  have h2 : b = Nat.gcd b s ^ 2 := by
    by_cases hb0 : b = 0
    · subst hb0
      simp at h
      have hs0 : s = 0 := by nlinarith
      subst hs0
      simp
    · set d := Nat.gcd b s
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left s (Nat.pos_of_ne_zero hb0)
      obtain ⟨b', hb'⟩ := Nat.gcd_dvd_left b s
      obtain ⟨s', hs'⟩ := Nat.gcd_dvd_right b s
      have hcop_bs : Nat.Coprime b' s' := by
        have h0 := Nat.coprime_div_gcd_div_gcd (m := b) (n := s) hd_pos
        have hb_div : b / d = b' := by rw [hb', Nat.mul_div_cancel_left _ hd_pos]
        have hs_div : s / d = s' := by rw [hs', Nat.mul_div_cancel_left _ hd_pos]
        rwa [hb_div, hs_div] at h0
      have hcop_da : Nat.Coprime d a := hcop.symm.coprime_dvd_left (Nat.gcd_dvd_left b s)
      have hd2_dvd_b : d ^ 2 ∣ b := by
        have hd2_dvd_ba : d ^ 2 ∣ b * a := by rw [mul_comm, h, hs', mul_pow]; exact dvd_mul_right _ _
        exact (hcop_da.pow_left 2).dvd_of_dvd_mul_right hd2_dvd_ba
      have hd_dvd_b' : d ∣ b' := by
        rcases hd2_dvd_b with ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have : d * b' = d * (d * k) := by rw [← hb', hk]; ring
        exact Nat.eq_of_mul_eq_mul_left hd_pos this
      have hb'_dvd_d : b' ∣ d := by
        have hmul : b' * a = d * s' ^ 2 := by
          have : d * (b' * a) = d * (d * s' ^ 2) := by
            calc d * (b' * a) = a * (d * b') := by ring
              _ = a * b := by rw [← hb']
              _ = (d * s') ^ 2 := by rw [h, hs']
              _ = d * (d * s' ^ 2) := by ring
          exact Nat.eq_of_mul_eq_mul_left hd_pos this
        have h1 : b' ∣ d * s' ^ 2 := ⟨a, hmul.symm⟩
        exact (hcop_bs.pow_right 2).dvd_of_dvd_mul_right h1
      have hb'd : b' = d := Nat.dvd_antisymm hb'_dvd_d hd_dvd_b'
      rw [hb', hb'd, sq]
  exact ⟨⟨Nat.gcd a s, h1⟩, ⟨Nat.gcd b s, h2⟩⟩

/-- Helper for `bridge_DFI_converse`: `D, F, I` are pairwise coprime, so `D * F * I = s^2`
implies `1 < G`, `D = sD^2`, `F = sF^2`, `I = sI^2`, and the exact `ℤ` cast of `G`. -/
lemma bridge_DFI_coprime_squares {a B h x y : ℕ} (ha3 : 3 ≤ a) (hB2 : 2 ≤ B) (hx1 : 1 ≤ x) :
    let A := 2 * a
    let C := B + (A - 2) * h
    let D := (A ^ 2 - 4) * C ^ 2 + 4
    let E := C ^ 2 * D * x
    let F := 4 * (A ^ 2 - 4) * E ^ 2 + 1
    let G := 1 + C * D * F - 2 * (A + 2) * (A - 2) ^ 2 * E ^ 2
    let H := C + B * F + (2 * y + 1) * C * F
    let I := (G ^ 2 - 1) * H ^ 2 + 1
    (∃ s : ℕ, D * F * I = s ^ 2) →
      1 < G ∧
      (G : ℤ) = 1 + (C : ℤ) * (D : ℤ) * (F : ℤ) - 2 * ((A : ℤ) + 2) * ((A : ℤ) - 2) ^ 2 * (E : ℤ) ^ 2 ∧
      2 * (G : ℤ) - (A : ℤ) = (F : ℤ) * (2 * (C : ℤ) * (D : ℤ) - (A : ℤ) + 2) ∧
      (∃ sD : ℕ, D = sD ^ 2) ∧ (∃ sF : ℕ, F = sF ^ 2) ∧ (∃ sI : ℕ, I = sI ^ 2) := by
  dsimp only
  set A := 2 * a with hA_def
  set C := B + (A - 2) * h with hC_def
  set D := (A ^ 2 - 4) * C ^ 2 + 4 with hD_def
  set E := C ^ 2 * D * x with hE_def
  set F := 4 * (A ^ 2 - 4) * E ^ 2 + 1 with hF_def
  set G := 1 + C * D * F - 2 * (A + 2) * (A - 2) ^ 2 * E ^ 2 with hG_def
  set H := C + B * F + (2 * y + 1) * C * F with hH_def
  set I := (G ^ 2 - 1) * H ^ 2 + 1 with hI_def
  rintro ⟨s, hs⟩
  have hA6 : 6 ≤ A := by omega
  have hA2_4 : 4 ≤ A ^ 2 := by nlinarith only [hA6]
  have hC2 : 2 ≤ C := by omega
  have hD_gt_A : A < D := by
    have hA_le : 3 * A ≤ A ^ 2 - 4 := by zify [hA2_4]; nlinarith only [hA6]
    have hCsq : 4 ≤ C ^ 2 := by nlinarith only [hC2]
    rw [hD_def]; nlinarith only [hA_le, hCsq, hA6]
  have hE_pos : 1 ≤ E := by
    have h1 : 1 ≤ C ^ 2 * D := by nlinarith only [hC2, hD_gt_A, hA6]
    rw [hE_def]; nlinarith only [h1, hx1]
  have hF_ge3 : 3 ≤ F := by
    have h1 : 1 ≤ A ^ 2 - 4 := by zify [hA2_4]; nlinarith only [hA6]
    have hE2 : 1 ≤ E ^ 2 := by nlinarith only [hE_pos]
    rw [hF_def]; nlinarith only [h1, hE2]
  have h2G_rel_Z : 2 * ((1 : ℤ) + (C : ℤ) * (D : ℤ) * (F : ℤ) -
      2 * ((A : ℤ) + 2) * ((A : ℤ) - 2) ^ 2 * (E : ℤ) ^ 2) - (A : ℤ) =
      (F : ℤ) * (2 * (C : ℤ) * (D : ℤ) - (A : ℤ) + 2) := by
    have hF_Z : (F : ℤ) = 4 * ((A : ℤ) ^ 2 - 4) * (E : ℤ) ^ 2 + 1 := by
      rw [hF_def]; push_cast; rw [Nat.cast_sub hA2_4]; push_cast; ring
    rw [hF_Z]; ring
  have hG_gt_nat : 2 * (A + 2) * (A - 2) ^ 2 * E ^ 2 + 2 ≤ 1 + C * D * F := by
    have hAZ : (6 : ℤ) ≤ A := by exact_mod_cast hA6
    have hCZ : (2 : ℤ) ≤ C := by exact_mod_cast hC2
    have hDZ : (A : ℤ) < D := by exact_mod_cast hD_gt_A
    have hFZ : (3 : ℤ) ≤ F := by exact_mod_cast hF_ge3
    have hCD : (A : ℤ) ≤ 2 * (C : ℤ) * (D : ℤ) - (A : ℤ) + 2 := by nlinarith only [hAZ, hCZ, hDZ]
    have hGZ : 2 * ((1 : ℤ) + (C : ℤ) * (D : ℤ) * (F : ℤ) -
        2 * ((A : ℤ) + 2) * ((A : ℤ) - 2) ^ 2 * (E : ℤ) ^ 2) =
        (A : ℤ) + (F : ℤ) * (2 * (C : ℤ) * (D : ℤ) - (A : ℤ) + 2) := by linarith only [h2G_rel_Z]
    have hcast : ((2 * (A + 2) * (A - 2) ^ 2 * E ^ 2 : ℕ) : ℤ) =
        2 * ((A : ℤ) + 2) * ((A : ℤ) - 2) ^ 2 * (E : ℤ) ^ 2 := by
      push_cast; rw [Nat.cast_sub (by omega : 2 ≤ A)]; push_cast; ring
    have hpos : (4 : ℤ) ≤ 2 * ((1 : ℤ) + (C : ℤ) * (D : ℤ) * (F : ℤ) -
        2 * ((A : ℤ) + 2) * ((A : ℤ) - 2) ^ 2 * (E : ℤ) ^ 2) := by
      rw [hGZ]; nlinarith only [hAZ, hFZ, hCD]
    have hleZ : ((2 * (A + 2) * (A - 2) ^ 2 * E ^ 2 + 2 : ℕ) : ℤ) ≤ ((1 + C * D * F : ℕ) : ℤ) := by
      rw [Nat.cast_add, hcast]; push_cast; linarith only [hpos]
    exact_mod_cast hleZ
  have hG_gt1 : 1 < G := by omega
  have hG_cast : (G : ℤ) = 1 + (C : ℤ) * (D : ℤ) * (F : ℤ) -
      2 * ((A : ℤ) + 2) * ((A : ℤ) - 2) ^ 2 * (E : ℤ) ^ 2 := by
    rw [hG_def, Nat.cast_sub (by omega)]
    push_cast; rw [Nat.cast_sub (by omega : 2 ≤ A)]; push_cast; ring
  have h2G_rel : 2 * (G : ℤ) - (A : ℤ) = (F : ℤ) * (2 * (C : ℤ) * (D : ℤ) - (A : ℤ) + 2) := by
    rw [hG_cast]; exact h2G_rel_Z
  have hD_dvd_E : D ∣ E := ⟨C ^ 2 * x, by rw [hE_def]; ring⟩
  have hcop_DF : Nat.Coprime D F := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hg1 : Nat.gcd D F ∣ F - 1 := by
      have h1 : F - 1 = 4 * (A ^ 2 - 4) * E ^ 2 := by rw [hF_def]; omega
      rw [h1]; exact (Nat.gcd_dvd_left D F).trans (hD_dvd_E.trans (dvd_mul_of_dvd_right (dvd_pow_self E (by norm_num)) _))
    have hg2 : Nat.gcd D F ∣ 1 := by
      have : F - (F - 1) = 1 := by omega
      rw [← this]; exact Nat.dvd_sub (Nat.gcd_dvd_right D F) hg1
    exact Nat.dvd_one.mp hg2
  have hcop_DI : Nat.Coprime D I := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hD_dvd_G1 : (D : ℤ) ∣ (G : ℤ) - 1 := by
      rw [hG_cast]
      have hDE : (D : ℤ) ∣ (E : ℤ) := by exact_mod_cast hD_dvd_E
      have hDE2 : (D : ℤ) ∣ (E : ℤ) ^ 2 := dvd_pow hDE (by norm_num)
      have : 1 + (C : ℤ) * (D : ℤ) * (F : ℤ) - 2 * ((A : ℤ) + 2) * ((A : ℤ) - 2) ^ 2 * (E : ℤ) ^ 2 - 1 =
          (D : ℤ) * ((C : ℤ) * (F : ℤ)) - 2 * ((A : ℤ) + 2) * ((A : ℤ) - 2) ^ 2 * (E : ℤ) ^ 2 := by ring
      rw [this]; exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hDE2 _)
    have hD_dvd_I1 : D ∣ I - 1 := by
      have h1 : I - 1 = (G ^ 2 - 1) * H ^ 2 := by rw [hI_def]; omega
      have hD_dvd_G21 : D ∣ G ^ 2 - 1 := by
        have hZ : (D : ℤ) ∣ (G : ℤ) ^ 2 - 1 := by
          have : (G : ℤ) ^ 2 - 1 = ((G : ℤ) - 1) * ((G : ℤ) + 1) := by ring
          rw [this]; exact dvd_mul_of_dvd_left hD_dvd_G1 _
        have hG2_ge1 : 1 ≤ G ^ 2 := by
          have hG2' : 2 ≤ G := by omega
          nlinarith only [hG2']
        have hcast : ((G ^ 2 - 1 : ℕ) : ℤ) = (G : ℤ) ^ 2 - 1 := by
          rw [Nat.cast_sub hG2_ge1]; push_cast; rfl
        exact Int.natCast_dvd_natCast.mp (by rw [hcast]; exact hZ)
      rw [h1]; exact dvd_mul_of_dvd_left hD_dvd_G21 _
    have hg1 : Nat.gcd D I ∣ I - 1 := (Nat.gcd_dvd_left D I).trans hD_dvd_I1
    have hg2 : Nat.gcd D I ∣ 1 := by
      have : I - (I - 1) = 1 := by rw [hI_def]; omega
      rw [← this]; exact Nat.dvd_sub (Nat.gcd_dvd_right D I) hg1
    exact Nat.dvd_one.mp hg2
  have hcop_FI : Nat.Coprime F I := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set d := Nat.gcd F I
    have hdF : d ∣ F := Nat.gcd_dvd_left F I
    have hdI : d ∣ I := Nat.gcd_dvd_right F I
    have hd_dvd_D : d ∣ D := by
      have hdF_Z : (d : ℤ) ∣ (F : ℤ) := by exact_mod_cast hdF
      have hdI_Z : (d : ℤ) ∣ (I : ℤ) := by exact_mod_cast hdI
      have hd_HC : (d : ℤ) ∣ (H : ℤ) - (C : ℤ) := by
        have : (H : ℤ) - (C : ℤ) = (F : ℤ) * ((B : ℤ) + (2 * (y : ℤ) + 1) * (C : ℤ)) := by
          rw [hH_def]; push_cast; ring
        rw [this]; exact dvd_mul_of_dvd_left hdF_Z _
      have hd_2GA : (d : ℤ) ∣ 2 * (G : ℤ) - (A : ℤ) := by
        rw [h2G_rel]; exact dvd_mul_of_dvd_left hdF_Z _
      have hd_4I : (d : ℤ) ∣ (4 * (G : ℤ) ^ 2 - 4) * (H : ℤ) ^ 2 + 4 := by
        have hG2_ge1 : 1 ≤ G ^ 2 := by
          have hG2' : 2 ≤ G := by omega
          nlinarith only [hG2']
        have : (4 * (G : ℤ) ^ 2 - 4) * (H : ℤ) ^ 2 + 4 = 4 * (I : ℤ) := by
          rw [hI_def]; push_cast; rw [Nat.cast_sub hG2_ge1]; push_cast; ring
        rw [this]; exact dvd_mul_of_dvd_right hdI_Z 4
      have hd_diff1 : (d : ℤ) ∣ (4 * (G : ℤ) ^ 2 - 4) * ((H : ℤ) ^ 2 - (C : ℤ) ^ 2) := by
        have : (H : ℤ) ^ 2 - (C : ℤ) ^ 2 = ((H : ℤ) - (C : ℤ)) * ((H : ℤ) + (C : ℤ)) := by ring
        rw [this]; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd_HC _) _
      have hd_diff2 : (d : ℤ) ∣ ((4 * (G : ℤ) ^ 2 - 4) - ((A : ℤ) ^ 2 - 4)) * (C : ℤ) ^ 2 := by
        have : (4 * (G : ℤ) ^ 2 - 4) - ((A : ℤ) ^ 2 - 4) = (2 * (G : ℤ) - (A : ℤ)) * (2 * (G : ℤ) + (A : ℤ)) := by ring
        rw [this]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd_2GA _) _
      have hd_DZ : (d : ℤ) ∣ (D : ℤ) := by
        have hDZ : (D : ℤ) = ((A : ℤ) ^ 2 - 4) * (C : ℤ) ^ 2 + 4 := by
          rw [hD_def]; push_cast; rw [Nat.cast_sub hA2_4]; push_cast; ring
        have hid : (D : ℤ) = ((4 * (G : ℤ) ^ 2 - 4) * (H : ℤ) ^ 2 + 4) -
            (4 * (G : ℤ) ^ 2 - 4) * ((H : ℤ) ^ 2 - (C : ℤ) ^ 2) -
            ((4 * (G : ℤ) ^ 2 - 4) - ((A : ℤ) ^ 2 - 4)) * (C : ℤ) ^ 2 := by rw [hDZ]; ring
        rw [hid]; exact dvd_sub (dvd_sub hd_4I hd_diff1) hd_diff2
      exact Int.natCast_dvd_natCast.mp hd_DZ
    have hd_dvd_gcd : d ∣ Nat.gcd D F := Nat.dvd_gcd hd_dvd_D hdF
    rw [hcop_DF.gcd_eq_one] at hd_dvd_gcd
    exact Nat.dvd_one.mp hd_dvd_gcd
  have hcop_D_FI : Nat.Coprime D (F * I) := hcop_DF.mul_right hcop_DI
  have hs' : D * (F * I) = s ^ 2 := by rw [← mul_assoc]; exact hs
  obtain ⟨hD_sq, ⟨sFI, hFI_sq⟩⟩ := coprime_mul_isSquare hcop_D_FI hs'
  obtain ⟨hF_sq, hI_sq⟩ := coprime_mul_isSquare hcop_FI hFI_sq
  exact ⟨hG_gt1, hG_cast, h2G_rel, hD_sq, hF_sq, hI_sq⟩

/-- Converse direction of `D * F * I ∈ □` (`Lemma 4.4` over `ℕ` with `H = C + B*F + (2*y + 1)*C*F`). -/
lemma bridge_DFI_converse {a B h x y : ℕ} (ha3 : 3 ≤ a) (hB2 : 2 ≤ B) (hBa : B + 1 < a) (hx1 : 1 ≤ x) :
    let A := 2 * a
    let C := B + (A - 2) * h
    let D := (A ^ 2 - 4) * C ^ 2 + 4
    let E := C ^ 2 * D * x
    let F := 4 * (A ^ 2 - 4) * E ^ 2 + 1
    let G := 1 + C * D * F - 2 * (A + 2) * (A - 2) ^ 2 * E ^ 2
    let H := C + B * F + (2 * y + 1) * C * F
    let I := (G ^ 2 - 1) * H ^ 2 + 1
    (∃ s : ℕ, D * F * I = s ^ 2) → C = Pell.yn (by omega : 1 < a) B := by
  dsimp only
  have a1 : 1 < a := by omega
  intro hDFI
  obtain ⟨hG_gt1, hG_cast, h2G_rel_Z, ⟨sD, hD_sq⟩, ⟨sF, hF_sq⟩, ⟨sI, hI_sq⟩⟩ :=
    bridge_DFI_coprime_squares ha3 hB2 hx1 hDFI
  set A := 2 * a with hA_def
  set C := B + (A - 2) * h with hC_def
  set D := (A ^ 2 - 4) * C ^ 2 + 4 with hD_def
  set E := C ^ 2 * D * x with hE_def
  set F := 4 * (A ^ 2 - 4) * E ^ 2 + 1 with hF_def
  set G := 1 + C * D * F - 2 * (A + 2) * (A - 2) ^ 2 * E ^ 2 with hG_def
  set H := C + B * F + (2 * y + 1) * C * F with hH_def
  set I := (G ^ 2 - 1) * H ^ 2 + 1 with hI_def
  have hA6 : 6 ≤ A := by omega
  have hA2_4 : 4 ≤ A ^ 2 := by nlinarith only [hA6]
  have hC2 : 2 ≤ C := by omega
  have hD_gt_A : A < D := by
    have hA_le : 3 * A ≤ A ^ 2 - 4 := by zify [hA2_4]; nlinarith only [hA6]
    have hCsq : 4 ≤ C ^ 2 := by nlinarith only [hC2]
    rw [hD_def]; nlinarith only [hA_le, hCsq, hA6]
  have hE_pos : 1 ≤ E := by
    have h1 : 1 ≤ C ^ 2 * D := by nlinarith only [hC2, hD_gt_A, hA6]
    rw [hE_def]; nlinarith only [h1, hx1]
  -- Step 2: Apply Pell.eq_pell to D, F, I!
  obtain ⟨p, hsD_eq, hC_eq⟩ := eq_pell_of_four_sq a1 hD_sq
  have hF_pell : (a ^ 2 - 1) * (4 * E) ^ 2 + 1 = sF ^ 2 := by
    have h2 : 4 * (A ^ 2 - 4) * E ^ 2 = (a ^ 2 - 1) * (4 * E) ^ 2 := by
      have haux : ∀ u v : ℕ, 1 ≤ u → 4 * ((2 * u) ^ 2 - 4) * v ^ 2 = (u ^ 2 - 1) * (4 * v) ^ 2 := by
        intro u v hu
        have h1 : 1 ≤ u ^ 2 := by nlinarith only [hu]
        have h4 : 4 ≤ (2 * u) ^ 2 := by nlinarith only [hu]
        zify [h1, h4]; ring
      rw [hA_def]; exact haux a E (by omega)
    rw [← h2]; exact hF_sq
  obtain ⟨m, hsF_eq, h4E_eq⟩ := eq_pell_of_sq a1 hF_pell
  obtain ⟨t, hsI_eq, hH_eq⟩ := eq_pell_of_sq hG_gt1 hI_sq
  -- Step 3: Show m ≥ 1 and C ∣ m via Pell.dvd_of_ysq_dvd
  have hp_ge2 : 2 ≤ p := by
    by_contra hlt
    have hp01 : p = 0 ∨ p = 1 := by omega
    rcases hp01 with rfl | rfl
    · rw [Pell.yn_zero] at hC_eq; omega
    · rw [Pell.yn_one] at hC_eq; omega
  have hC2_dvd_4E : Pell.yn a1 p * Pell.yn a1 p ∣ Pell.yn a1 m := by
    rw [← hC_eq, ← h4E_eq, hE_def]
    exact ⟨4 * D * x, by ring⟩
  have hC_dvd_m : C ∣ m := by
    rw [hC_eq]; exact Pell.dvd_of_ysq_dvd a1 hC2_dvd_4E
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, Pell.yn_zero] at h4E_eq
    omega
  -- Step 4: Show yn a1 t ≡ yn a1 p [MOD xn a1 m], hence 2*m ∣ t - p ∨ 2*m ∣ t + p!
  have hF_mod2 : F % 2 = 1 := by
    have : F = 2 * (2 * (A ^ 2 - 4) * E ^ 2) + 1 := by rw [hF_def]; ring
    omega
  have hF_odd : Nat.Coprime 2 F := (Nat.prime_two.coprime_iff_not_dvd).mpr (by omega)
  have hGa_F : G ≡ a [MOD F] := by
    have h2Ga : (F : ℤ) ∣ 2 * ((G : ℤ) - (a : ℤ)) := by
      have : 2 * ((G : ℤ) - (a : ℤ)) = 2 * (G : ℤ) - (A : ℤ) := by rw [hA_def]; push_cast; ring
      rw [this, h2G_rel_Z]; exact dvd_mul_right _ _
    have hcopZ : IsCoprime (F : ℤ) 2 := by exact_mod_cast hF_odd.symm.isCoprime
    have hGaZ := hcopZ.dvd_of_dvd_mul_left h2Ga
    exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using hGaZ.neg_right))
  have hH_mod_C_F : Pell.yn a1 t ≡ Pell.yn a1 p [MOD F] := by
    have h1 : Pell.yn hG_gt1 t ≡ Pell.yn a1 t [MOD F] :=
      (Pell.xy_modEq_of_modEq hG_gt1 a1 hGa_F t).2
    have h2 : H ≡ C [MOD F] := by
      have : H = C + (B + (2 * y + 1) * C) * F := by unfold H; ring
      rw [this]; simp [Nat.ModEq, Nat.add_mul_mod_self_right]
    rw [hH_eq, hC_eq] at h2
    exact h1.symm.trans h2
  have hsF_dvd_F : Pell.xn a1 m ∣ F := by rw [hF_sq, hsF_eq, sq]; exact dvd_mul_right _ _
  have hmod_xn : Pell.yn a1 t ≡ Pell.yn a1 p [MOD Pell.xn a1 m] := hH_mod_C_F.of_dvd hsF_dvd_F
  have h2m_tp := sun10_of_ge_three a1 ha3 hm_pos hmod_xn
  have h2C_tp : (2 * (C : ℤ)) ∣ (t : ℤ) - (p : ℤ) ∨ (2 * (C : ℤ)) ∣ (t : ℤ) + (p : ℤ) := by
    have h2C_dvd_2m : (2 * (C : ℤ)) ∣ 2 * (m : ℤ) :=
      mul_dvd_mul_left 2 (by exact_mod_cast hC_dvd_m)
    rcases h2m_tp with h1 | h2
    · exact Or.inl (h2C_dvd_2m.trans h1)
    · exact Or.inr (h2C_dvd_2m.trans h2)
  -- Step 5: Show t ≡ B [MOD 2*C], hence 2*C ∣ B - p ∨ 2*C ∣ B + p!
  have h2C_dvd_2G2 : 2 * C ∣ 2 * G - 2 := by
    have hdvdZ : (2 * (C : ℤ)) ∣ 2 * (G : ℤ) - 2 := by
      rw [hG_cast]
      have hCE : (C : ℤ) ∣ (E : ℤ) := by rw [hE_def]; push_cast; exact ⟨(C : ℤ) * (D : ℤ) * (x : ℤ), by ring⟩
      have hCE2 : (C : ℤ) ∣ (E : ℤ) ^ 2 := dvd_pow hCE (by norm_num)
      have hid : 2 * (1 + (C : ℤ) * (D : ℤ) * (F : ℤ) -
          2 * ((A : ℤ) + 2) * ((A : ℤ) - 2) ^ 2 * (E : ℤ) ^ 2) - 2 =
          2 * (C : ℤ) * ((D : ℤ) * (F : ℤ)) - 2 * (2 * ((A : ℤ) + 2) * ((A : ℤ) - 2) ^ 2) * (E : ℤ) ^ 2 := by ring
      rw [hid]
      exact dvd_sub (dvd_mul_right _ _) (by
        rcases hCE2 with ⟨k, hk⟩
        exact ⟨2 * ((A : ℤ) + 2) * ((A : ℤ) - 2) ^ 2 * k, by rw [hk]; ring⟩)
    have hcast : ((2 * G - 2 : ℕ) : ℤ) = 2 * (G : ℤ) - 2 := by omega
    exact Int.natCast_dvd_natCast.mp (by rw [hcast]; exact hdvdZ)
  have ht_mod_B : t ≡ B [MOD 2 * C] := by
    have h1 : H ≡ t [MOD 2 * C] := by
      rw [hH_eq]; exact (yn_modEq_two_a_sub_two hG_gt1 t).of_dvd h2C_dvd_2G2
    have h2C_dvd_F1 : 2 * C ∣ F - 1 := by
      have : F - 1 = 4 * (A ^ 2 - 4) * E ^ 2 := by unfold F; omega
      rw [this, hE_def]; exact ⟨2 * (A ^ 2 - 4) * C ^ 3 * D ^ 2 * x ^ 2, by ring⟩
    have hF1_mod : F ≡ 1 [MOD 2 * C] :=
      ((Nat.modEq_iff_dvd' (by omega)).mpr h2C_dvd_F1).symm
    have hF_even : 2 ∣ F + 1 := by unfold F; omega
    have h2C_dvd_CF : 2 * C ∣ C * (F + 1) := by rcases hF_even with ⟨u, hu⟩; exact ⟨u, by rw [hu]; ring⟩
    have h2 : H ≡ B [MOD 2 * C] := by
      have hrew : H = B * F + C * (F + 1) + 2 * C * (y * F) := by unfold H; ring
      rw [hrew]
      have ha' : B * F ≡ B * 1 [MOD 2 * C] := hF1_mod.mul_left B
      have hb' : C * (F + 1) ≡ 0 [MOD 2 * C] := Nat.modEq_zero_iff_dvd.mpr h2C_dvd_CF
      have hc' : 2 * C * (y * F) ≡ 0 [MOD 2 * C] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
      simpa using (ha'.add hb').add hc'
    exact h1.symm.trans h2
  have h2C_Bt : (2 * (C : ℤ)) ∣ (B : ℤ) - (t : ℤ) :=
    Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr ht_mod_B)
  have h2C_Bp : (2 * (C : ℤ)) ∣ (B : ℤ) - (p : ℤ) ∨ (2 * (C : ℤ)) ∣ (B : ℤ) + (p : ℤ) := by
    rcases h2C_tp with h1 | h2
    · left
      have : (B : ℤ) - (p : ℤ) = ((B : ℤ) - (t : ℤ)) + ((t : ℤ) - (p : ℤ)) := by ring
      rw [this]; exact dvd_add h2C_Bt h1
    · right
      have : (B : ℤ) + (p : ℤ) = ((B : ℤ) - (t : ℤ)) + ((t : ℤ) + (p : ℤ)) := by ring
      rw [this]; exact dvd_add h2C_Bt h2
  -- Step 6: Since C = yn a1 p ≥ max(A, p) and B < a - 1 < A/2, B + p < 2*C and |B - p| < 2*C!
  -- Wait: B + p > 0 and p ≤ C and B < A ≤ C (since p ≥ 2 ⇒ C = yn a1 p ≥ yn a1 2 = 2*a = A > 2*B)!
  -- So 0 < B + p < C + C = 2*C, impossible for 2*C ∣ B + p!
  -- And |B - p| ≤ max(B, p) ≤ C < 2*C, so 2*C ∣ B - p forces B = p!
  have hC_ge_A : A ≤ C := by
    rw [hC_eq]
    have := (Pell.strictMono_y a1).monotone hp_ge2
    rwa [yn_two] at this
  have hp_le_C : p ≤ C := by rw [hC_eq]; exact Pell.yn_ge_n a1 p
  have hB_lt_C : B < C := by omega
  have hBp_eq : B = p := by
    rcases h2C_Bp with hdvd | hdvd
    · rcases hdvd with ⟨k, hk⟩
      have hk0 : k = 0 := by
        by_contra hne
        have hk1 : 1 ≤ |k| := Int.one_le_abs hne
        have h1 : 2 * (C : ℤ) ≤ |(B : ℤ) - (p : ℤ)| := by
          have h2C : (0 : ℤ) ≤ 2 * (C : ℤ) := by positivity
          rw [hk, abs_mul, abs_of_nonneg h2C]; nlinarith only [hk1, h2C]
        have h2 : |(B : ℤ) - (p : ℤ)| < 2 * (C : ℤ) := by rw [abs_lt]; omega
        linarith only [h1, h2]
      rw [hk0, mul_zero] at hk
      omega
    · exfalso
      rcases hdvd with ⟨k, hk⟩
      have hBp_pos : (0 : ℤ) < (B : ℤ) + (p : ℤ) := by omega
      have hBp_lt : (B : ℤ) + (p : ℤ) < 2 * (C : ℤ) := by omega
      have hC_pos : (0 : ℤ) < (C : ℤ) := by omega
      have hk_pos : 1 ≤ k := by nlinarith only [hk, hBp_pos, hC_pos]
      nlinarith only [hk, hk_pos, hBp_lt, hC_pos]
  rw [hC_eq, hBp_eq]

/-! ## Section 5: Rational Approximation Lemma (`Lemma 4.5`) and Bridge Theorem (`Theorem 2`) -/

lemma bernoulli_sub_rat (q : ℚ) (_hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    1 - (n : ℚ) * q ≤ (1 - q) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have h1 : 0 ≤ 1 - q := by linarith
    have h2 : (1 - (m : ℚ) * q) * (1 - q) ≤ (1 - q) ^ m * (1 - q) :=
      mul_le_mul_of_nonneg_right ih h1
    have h3 : 1 - ((m + 1 : ℕ) : ℚ) * q ≤ (1 - (m : ℚ) * q) * (1 - q) := by
      push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg m) (sq_nonneg q)]
    linarith

lemma ck_lemma_rat {U V X : ℕ} (hV : 1 ≤ V) (hX : 1 ≤ X) (hU : 2 * X ≤ U)
    {aA aUV : ℕ} (haA1 : 1 < aA) (haUV1 : 1 < aUV)
    (hA_eq : 2 * aA = U * (V + 1)) (hUV_eq : 2 * aUV = U ^ 2 * V) :
    let ρ : ℚ := ((V + 1 : ℚ) ^ (2 * X)) / ((V : ℚ) ^ X)
    |((Pell.yn haA1 (2 * X + 1) : ℚ) / (Pell.yn haUV1 (X + 1) : ℚ)) - ρ| ≤
      ρ * ((2 * (X : ℚ)) / ((U : ℚ) * (V : ℚ))) := by
  dsimp only
  set ρ : ℚ := ((V + 1 : ℚ) ^ (2 * X)) / ((V : ℚ) ^ X) with hρ_def
  have hU_pos : (0 : ℚ) < U := by exact_mod_cast (show 0 < U by omega)
  have hV_pos : (0 : ℚ) < V := by exact_mod_cast hV
  have hX_pos : (0 : ℚ) < X := by exact_mod_cast hX
  have hUV_pos : (0 : ℚ) < U * V := by positivity
  have hUV2_ge2 : 2 ≤ U ^ 2 * V := by nlinarith
  have hρ_pos : 0 < ρ := by rw [hρ_def]; positivity
  have hynA := yn_growth haA1 (2 * X)
  have hynUV := yn_growth haUV1 X
  rw [hA_eq] at hynA
  rw [hUV_eq] at hynUV
  have hJ_pos : (0 : ℚ) < Pell.yn haUV1 (X + 1) := by
    have : 1 ≤ Pell.yn haUV1 (X + 1) := by have := Pell.yn_ge_n haUV1 (X + 1); omega
    exact_mod_cast this
  have hlo_ratio : (((U * (V + 1) - 1 : ℕ) : ℚ) ^ (2 * X)) / ((U ^ 2 * V : ℚ) ^ X) ≤
      (Pell.yn haA1 (2 * X + 1) : ℚ) / (Pell.yn haUV1 (X + 1) : ℚ) := by
    have hnum : (((U * (V + 1) - 1 : ℕ) : ℚ) ^ (2 * X)) ≤ (Pell.yn haA1 (2 * X + 1) : ℚ) := by
      exact_mod_cast hynA.1
    have hden : (Pell.yn haUV1 (X + 1) : ℚ) ≤ (U ^ 2 * V : ℚ) ^ X := by exact_mod_cast hynUV.2
    rw [div_le_div_iff₀ (by positivity) hJ_pos]
    calc (((U * (V + 1) - 1 : ℕ) : ℚ) ^ (2 * X)) * (Pell.yn haUV1 (X + 1) : ℚ)
        ≤ (Pell.yn haA1 (2 * X + 1) : ℚ) * (Pell.yn haUV1 (X + 1) : ℚ) :=
          mul_le_mul_of_nonneg_right hnum (le_of_lt hJ_pos)
      _ ≤ (Pell.yn haA1 (2 * X + 1) : ℚ) * (U ^ 2 * V : ℚ) ^ X :=
          mul_le_mul_of_nonneg_left hden (by positivity)
  have hhi_ratio : (Pell.yn haA1 (2 * X + 1) : ℚ) / (Pell.yn haUV1 (X + 1) : ℚ) ≤
      ((U * (V + 1) : ℚ) ^ (2 * X)) / (((U ^ 2 * V - 1 : ℕ) : ℚ) ^ X) := by
    have hnum : (Pell.yn haA1 (2 * X + 1) : ℚ) ≤ (U * (V + 1) : ℚ) ^ (2 * X) := by exact_mod_cast hynA.2
    have hden : (((U ^ 2 * V - 1 : ℕ) : ℚ) ^ X) ≤ (Pell.yn haUV1 (X + 1) : ℚ) := by exact_mod_cast hynUV.1
    have hden_pos : (0 : ℚ) < (((U ^ 2 * V - 1 : ℕ) : ℚ) ^ X) := by
      have : 1 ≤ U ^ 2 * V - 1 := by omega
      positivity
    rw [div_le_div_iff₀ hJ_pos hden_pos]
    calc (Pell.yn haA1 (2 * X + 1) : ℚ) * (((U ^ 2 * V - 1 : ℕ) : ℚ) ^ X)
        ≤ ((U * (V + 1) : ℚ) ^ (2 * X)) * (((U ^ 2 * V - 1 : ℕ) : ℚ) ^ X) :=
          mul_le_mul_of_nonneg_right hnum (le_of_lt hden_pos)
      _ ≤ ((U * (V + 1) : ℚ) ^ (2 * X)) * (Pell.yn haUV1 (X + 1) : ℚ) :=
          mul_le_mul_of_nonneg_left hden (by positivity)
  -- Lower bound: ρ * (1 - 2X/(U*V)) ≤ ((U*(V+1)-1)^(2X)) / ((U^2*V)^X)
  have hlo_bound : ρ * (1 - 2 * (X : ℚ) / ((U : ℚ) * (V : ℚ))) ≤
      (((U * (V + 1) - 1 : ℕ) : ℚ) ^ (2 * X)) / ((U ^ 2 * V : ℚ) ^ X) := by
    have hcast : ((U * (V + 1) - 1 : ℕ) : ℚ) = (U : ℚ) * ((V : ℚ) + 1) * (1 - 1 / ((U : ℚ) * ((V : ℚ) + 1))) := by
      have h1 : 1 ≤ U * (V + 1) := by nlinarith
      rw [Nat.cast_sub h1]; push_cast
      have hne : (U : ℚ) * ((V : ℚ) + 1) ≠ 0 := by positivity
      field_simp [hne]
    have hbern := bernoulli_sub_rat (1 / ((U : ℚ) * ((V : ℚ) + 1))) (by positivity)
      (by rw [div_le_one (by positivity)]; exact_mod_cast (show 1 ≤ U * (V + 1) by nlinarith)) (2 * X)
    have h1 : 1 - 2 * (X : ℚ) / ((U : ℚ) * (V : ℚ)) ≤ 1 - ((2 * X : ℕ) : ℚ) * (1 / ((U : ℚ) * ((V : ℚ) + 1))) := by
      push_cast
      have hdiv : 2 * (X : ℚ) / ((U : ℚ) * ((V : ℚ) + 1)) ≤ 2 * (X : ℚ) / ((U : ℚ) * (V : ℚ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      linarith [show 2 * (X : ℚ) * (1 / ((U : ℚ) * ((V : ℚ) + 1))) =
        2 * (X : ℚ) / ((U : ℚ) * ((V : ℚ) + 1)) by ring]
    have hEq : (((U * (V + 1) - 1 : ℕ) : ℚ) ^ (2 * X)) / ((U ^ 2 * V : ℚ) ^ X) =
        ρ * (1 - 1 / ((U : ℚ) * ((V : ℚ) + 1))) ^ (2 * X) := by
      rw [hcast, mul_pow, hρ_def]
      have hU2 : ((U : ℚ) ^ 2 * (V : ℚ)) ^ X = ((U : ℚ) ^ (2 * X)) * (V : ℚ) ^ X := by
        rw [mul_pow, ← pow_mul, mul_comm 2 X]
      have hU2' : (U : ℚ) ^ (2 * X) ≠ 0 := pow_ne_zero _ (ne_of_gt hU_pos)
      have hVX : (V : ℚ) ^ X ≠ 0 := pow_ne_zero _ (ne_of_gt hV_pos)
      rw [mul_pow, hU2]
      field_simp [hU2', hVX]
    rw [hEq]
    exact mul_le_mul_of_nonneg_left (h1.trans hbern) (le_of_lt hρ_pos)
  -- Upper bound: ((U*(V+1))^(2X)) / ((U^2*V - 1)^X) ≤ ρ * (1 + 2X/(U*V))
  have hhi_bound : ((U * (V + 1) : ℚ) ^ (2 * X)) / (((U ^ 2 * V - 1 : ℕ) : ℚ) ^ X) ≤
      ρ * (1 + 2 * (X : ℚ) / ((U : ℚ) * (V : ℚ))) := by
    have hcast : ((U ^ 2 * V - 1 : ℕ) : ℚ) = ((U : ℚ) ^ 2 * (V : ℚ)) * (1 - 1 / ((U : ℚ) ^ 2 * (V : ℚ))) := by
      rw [Nat.cast_sub (by omega : 1 ≤ U ^ 2 * V)]; push_cast
      have hne : (U : ℚ) ^ 2 * (V : ℚ) ≠ 0 := by positivity
      field_simp [hne]
    have hbern := bernoulli_sub_rat (1 / ((U : ℚ) ^ 2 * (V : ℚ))) (by positivity)
      (by rw [div_le_one (by positivity)]; exact_mod_cast (show 1 ≤ U ^ 2 * V by omega)) X
    have hprod_ge1 : (1 : ℚ) ≤ (1 + 2 * (X : ℚ) / ((U : ℚ) * (V : ℚ))) *
        (1 - 1 / ((U : ℚ) ^ 2 * (V : ℚ))) ^ X := by
      have hUX : (2 * (X : ℚ)) ≤ (U : ℚ) := by exact_mod_cast hU
      have hsmall : 2 * (X : ℚ) ≤ (U : ℚ) ^ 2 * (V : ℚ) := by
        have hU1 : (1 : ℚ) ≤ U := by exact_mod_cast (show 1 ≤ U by omega)
        have hV1 : (1 : ℚ) ≤ V := by exact_mod_cast hV
        have hU2 : (U : ℚ) ≤ (U : ℚ) ^ 2 := by nlinarith only [hU1]
        have hUV : (U : ℚ) ≤ (U : ℚ) ^ 2 * (V : ℚ) := by nlinarith only [hU2, hV1, hU1]
        linarith only [hUX, hUV]
      have h1 : (1 : ℚ) ≤ (1 + 2 * (X : ℚ) / ((U : ℚ) ^ 2 * (V : ℚ))) * (1 - (X : ℚ) / ((U : ℚ) ^ 2 * (V : ℚ))) := by
        have hposD : (0 : ℚ) < (U : ℚ) ^ 2 * (V : ℚ) := by positivity
        have hdiff : (1 + 2 * (X : ℚ) / ((U : ℚ) ^ 2 * (V : ℚ))) * (1 - (X : ℚ) / ((U : ℚ) ^ 2 * (V : ℚ))) - 1 =
            ((X : ℚ) / ((U : ℚ) ^ 2 * (V : ℚ))) * (1 - 2 * (X : ℚ) / ((U : ℚ) ^ 2 * (V : ℚ))) := by ring
        have hbr : 0 ≤ 1 - 2 * (X : ℚ) / ((U : ℚ) ^ 2 * (V : ℚ)) := by
          rw [sub_nonneg, div_le_one hposD]; exact hsmall
        have : 0 ≤ ((X : ℚ) / ((U : ℚ) ^ 2 * (V : ℚ))) * (1 - 2 * (X : ℚ) / ((U : ℚ) ^ 2 * (V : ℚ))) := by
          positivity
        linarith
      have h2 : 1 + 2 * (X : ℚ) / ((U : ℚ) ^ 2 * (V : ℚ)) ≤ 1 + 2 * (X : ℚ) / ((U : ℚ) * (V : ℚ)) := by
        have hU1 : (1 : ℚ) ≤ U := by exact_mod_cast (show 1 ≤ U by omega)
        have : 2 * (X : ℚ) / ((U : ℚ) ^ 2 * (V : ℚ)) ≤ 2 * (X : ℚ) / ((U : ℚ) * (V : ℚ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
        linarith
      have h3 : 1 - (X : ℚ) / ((U : ℚ) ^ 2 * (V : ℚ)) ≤ (1 - 1 / ((U : ℚ) ^ 2 * (V : ℚ))) ^ X := by
        simpa [div_eq_mul_inv] using hbern
      have hnn : 0 ≤ 1 - (X : ℚ) / ((U : ℚ) ^ 2 * (V : ℚ)) := by
        rw [sub_nonneg, div_le_one (by positivity)]; linarith only [hsmall, show (0 : ℚ) ≤ X by positivity]
      calc (1 : ℚ) ≤ (1 + 2 * (X : ℚ) / ((U : ℚ) ^ 2 * (V : ℚ))) * (1 - (X : ℚ) / ((U : ℚ) ^ 2 * (V : ℚ))) := h1
        _ ≤ (1 + 2 * (X : ℚ) / ((U : ℚ) * (V : ℚ))) * (1 - (X : ℚ) / ((U : ℚ) ^ 2 * (V : ℚ))) :=
            mul_le_mul_of_nonneg_right h2 hnn
        _ ≤ (1 + 2 * (X : ℚ) / ((U : ℚ) * (V : ℚ))) * (1 - 1 / ((U : ℚ) ^ 2 * (V : ℚ))) ^ X :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
    have hEq : ((U * (V + 1) : ℚ) ^ (2 * X)) / (((U ^ 2 * V - 1 : ℕ) : ℚ) ^ X) =
        ρ / ((1 - 1 / ((U : ℚ) ^ 2 * (V : ℚ))) ^ X) := by
      rw [hcast, mul_pow, hρ_def]
      have hU2 : ((U : ℚ) ^ 2 * (V : ℚ)) ^ X = (U : ℚ) ^ (2 * X) * (V : ℚ) ^ X := by
        rw [mul_pow, ← pow_mul, mul_comm 2 X]
      have hU2' : (U : ℚ) ^ (2 * X) ≠ 0 := pow_ne_zero _ (ne_of_gt hU_pos)
      have hVX : (V : ℚ) ^ X ≠ 0 := pow_ne_zero _ (ne_of_gt hV_pos)
      have h1m : (1 - 1 / ((U : ℚ) ^ 2 * (V : ℚ))) ^ X ≠ 0 := by
        refine pow_ne_zero _ ?_
        have : 1 / ((U : ℚ) ^ 2 * (V : ℚ)) < 1 := by
          rw [div_lt_one (by positivity)]; exact_mod_cast hUV2_ge2
        linarith
      rw [mul_pow, hU2]
      field_simp [hU2', hVX, h1m]
    rw [hEq, div_le_iff₀ (by
      refine pow_pos ?_ X
      have : 1 / ((U : ℚ) ^ 2 * (V : ℚ)) < 1 := by
        rw [div_lt_one (by positivity)]; exact_mod_cast hUV2_ge2
      linarith)]
    calc ρ = ρ * 1 := (mul_one ρ).symm
      _ ≤ ρ * ((1 + 2 * (X : ℚ) / ((U : ℚ) * (V : ℚ))) * (1 - 1 / ((U : ℚ) ^ 2 * (V : ℚ))) ^ X) :=
          mul_le_mul_of_nonneg_left hprod_ge1 (le_of_lt hρ_pos)
      _ = ρ * (1 + 2 * (X : ℚ) / ((U : ℚ) * (V : ℚ))) * (1 - 1 / ((U : ℚ) ^ 2 * (V : ℚ))) ^ X := by ring
  rw [abs_le]
  constructor <;> linarith

/-- Decomposition of `(V + 1)^(2*X) / V^X` into integer part and fractional part `< 2^(2X) / V`. -/
lemma rho_decomposition (V X : ℕ) (hV : 1 ≤ V) :
    let intPart : ℕ := (2 * X).choose X +
      V * ∑ i ∈ Finset.range X, (2 * X).choose (X + 1 + i) * V ^ i
    let fracNum : ℕ := ∑ i ∈ Finset.range X, (2 * X).choose i * V ^ i
    ((V + 1 : ℚ) ^ (2 * X)) / ((V : ℚ) ^ X) = (intPart : ℚ) + (fracNum : ℚ) / ((V : ℚ) ^ X) ∧
    (fracNum : ℚ) / ((V : ℚ) ^ X) < ((2 ^ (2 * X) : ℕ) : ℚ) / (V : ℚ) := by
  dsimp only
  have hV_pos : (0 : ℚ) < V := by exact_mod_cast hV
  have hVX_pos : (0 : ℚ) < (V : ℚ) ^ X := pow_pos hV_pos X
  -- Expand (V + 1)^(2X) = ∑_{i=0}^{2X} C(2X, i) V^i and split at i < X, i = X, i > X
  have hexp : (V + 1) ^ (2 * X) =
      (∑ i ∈ Finset.range X, (2 * X).choose i * V ^ i) +
      ((2 * X).choose X + V * ∑ i ∈ Finset.range X, (2 * X).choose (X + 1 + i) * V ^ i) * V ^ X := by
    rw [add_pow]
    simp only [Nat.cast_id]
    have hsplit : Finset.range (2 * X + 1) = Finset.range X ∪ Finset.Ico X (2 * X + 1) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 => by
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega)]
    have h1 : ∑ j ∈ Finset.range X, V ^ j * 1 ^ (2 * X - j) * (2 * X).choose j =
        ∑ i ∈ Finset.range X, (2 * X).choose i * V ^ i :=
      Finset.sum_congr rfl fun j _ => by simp [mul_comm]
    rw [h1]; congr 1
    have hsplit2 : Finset.Ico X (2 * X + 1) = insert X (Finset.Ico (X + 1) (2 * X + 1)) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit2, Finset.sum_insert (by simp)]
    have hmid : V ^ X * 1 ^ (2 * X - X) * (2 * X).choose X = (2 * X).choose X * V ^ X := by
      simp [mul_comm]
    rw [hmid, add_mul]; congr 1
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_bij (fun j _ => j - (X + 1)) ?_ ?_ ?_ ?_
    · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
    · intro j1 hj1 j2 hj2 heq; simp only [Finset.mem_Ico] at hj1 hj2; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨X + 1 + j, by simp only [Finset.mem_Ico]; omega, by omega⟩
    · intro j hj
      simp only [Finset.mem_Ico] at hj
      have hjeq : X + 1 + (j - (X + 1)) = j := by omega
      rw [hjeq, one_pow, mul_one]
      have hpow : V ^ j = V * V ^ (j - (X + 1)) * V ^ X := by
        rw [← pow_succ', ← pow_add]; congr 1; omega
      rw [hpow]; ring
  constructor
  · have hexpQ : ((V + 1 : ℚ) ^ (2 * X)) =
        ((∑ i ∈ Finset.range X, (2 * X).choose i * V ^ i : ℕ) : ℚ) +
        (((2 * X).choose X + V * ∑ i ∈ Finset.range X, (2 * X).choose (X + 1 + i) * V ^ i : ℕ) : ℚ) * (V : ℚ) ^ X := by
      exact_mod_cast hexp
    rw [hexpQ, add_div, mul_div_cancel_right₀ _ (ne_of_gt hVX_pos), add_comm]
  · -- fracNum / V^X < 2^(2X) / V because each term has V^i ≤ V^(X-1) and ∑_{i<X} C(2X,i) < 2^(2X)
    cases X with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_div, mul_zero, pow_zero, Nat.cast_one]
      positivity
    | succ m =>
      have hsum_le : ∑ i ∈ Finset.range (m + 1), (2 * (m + 1)).choose i * V ^ i ≤
          (∑ i ∈ Finset.range (m + 1), (2 * (m + 1)).choose i) * V ^ m := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi => ?_
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hV (by simp only [Finset.mem_range] at hi; omega))
      have hsum_lt : ∑ i ∈ Finset.range (m + 1), (2 * (m + 1)).choose i < 2 ^ (2 * (m + 1)) := by
        rw [← Nat.sum_range_choose (2 * (m + 1))]
        have hsub : Finset.range (m + 1) ⊆ Finset.range (2 * (m + 1) + 1) :=
          Finset.range_mono (by omega)
        have hmem : 2 * (m + 1) ∈ Finset.range (2 * (m + 1) + 1) \ Finset.range (m + 1) := by
          simp only [Finset.mem_sdiff, Finset.mem_range]; omega
        have h1 : ∑ i ∈ Finset.range (m + 1), (2 * (m + 1)).choose i +
            (2 * (m + 1)).choose (2 * (m + 1)) ≤
            ∑ i ∈ Finset.range (2 * (m + 1) + 1), (2 * (m + 1)).choose i := by
          rw [← Finset.sum_sdiff hsub, add_comm]
          exact Nat.add_le_add_right (Finset.single_le_sum (f := fun i => (2 * (m + 1)).choose i) (fun _ _ => Nat.zero_le _) hmem) _
        rw [Nat.choose_self] at h1
        omega
      have hnum_lt : ∑ i ∈ Finset.range (m + 1), (2 * (m + 1)).choose i * V ^ i <
          2 ^ (2 * (m + 1)) * V ^ m := by
        calc _ ≤ (∑ i ∈ Finset.range (m + 1), (2 * (m + 1)).choose i) * V ^ m := hsum_le
          _ < 2 ^ (2 * (m + 1)) * V ^ m := Nat.mul_lt_mul_of_pos_right hsum_lt (pow_pos hV m)
      have hnum_ltQ : ((∑ i ∈ Finset.range (m + 1), (2 * (m + 1)).choose i * V ^ i : ℕ) : ℚ) <
          ((2 ^ (2 * (m + 1)) : ℕ) : ℚ) * (V : ℚ) ^ m := by exact_mod_cast hnum_lt
      rw [div_lt_div_iff₀ hVX_pos hV_pos]
      calc ((∑ i ∈ Finset.range (m + 1), (2 * (m + 1)).choose i * V ^ i : ℕ) : ℚ) * (V : ℚ)
          < (((2 ^ (2 * (m + 1)) : ℕ) : ℚ) * (V : ℚ) ^ m) * (V : ℚ) :=
            mul_lt_mul_of_pos_right hnum_ltQ hV_pos
        _ = ((2 ^ (2 * (m + 1)) : ℕ) : ℚ) * (V : ℚ) ^ (m + 1) := by rw [pow_succ]; ring

/-- Simple upper bound `(1 + 1/V)^m ≤ 1 + 2*m/V` for `2*m ≤ V` (`V ≥ 1`). -/
lemma one_add_inv_pow_le {V : ℕ} (hV : 1 ≤ V) :
    ∀ m : ℕ, 2 * m ≤ V → (1 + 1 / (V : ℚ)) ^ m ≤ 1 + 2 * (m : ℚ) / (V : ℚ) := by
  intro m hm
  induction m with
  | zero => simp
  | succ k ih =>
    have hih := ih (by omega)
    have hV_pos : (0 : ℚ) < V := by exact_mod_cast hV
    have h2k : 2 * (k : ℚ) ≤ (V : ℚ) := by exact_mod_cast (show 2 * k ≤ V by omega)
    rw [pow_succ]
    have h1 : (1 + 1 / (V : ℚ)) ^ k * (1 + 1 / (V : ℚ)) ≤
        (1 + 2 * (k : ℚ) / (V : ℚ)) * (1 + 1 / (V : ℚ)) :=
      mul_le_mul_of_nonneg_right hih (by positivity)
    have h2 : (1 + 2 * (k : ℚ) / (V : ℚ)) * (1 + 1 / (V : ℚ)) ≤ 1 + 2 * ((k + 1 : ℕ) : ℚ) / (V : ℚ) := by
      push_cast
      have hdiff : (1 + 2 * ((k : ℚ) + 1) / (V : ℚ)) - (1 + 2 * (k : ℚ) / (V : ℚ)) * (1 + 1 / (V : ℚ)) =
          ((V : ℚ) - 2 * (k : ℚ)) / ((V : ℚ) ^ 2) := by
        field_simp [ne_of_gt hV_pos]; ring
      have hnn : 0 ≤ ((V : ℚ) - 2 * (k : ℚ)) / ((V : ℚ) ^ 2) := div_nonneg (by linarith) (by positivity)
      linarith
    linarith

/-! ## Section 6: Bridge Theorem Forward & Converse (`Theorem 2` over `ℕ`) -/

/-- Exact casting identity between the `ℕ` and `ℤ` expressions for `D * F * I`. -/
lemma bridge_DFI_cast_eq {aA B C0 x y : ℕ} (haA : 2 ≤ aA) (hC2 : 2 ≤ C0) :
    let A := 2 * aA
    let D := (A ^ 2 - 4) * C0 ^ 2 + 4
    let E := C0 ^ 2 * D * x
    let F := 4 * (A ^ 2 - 4) * E ^ 2 + 1
    let G := 1 + C0 * D * F - 2 * (A + 2) * (A - 2) ^ 2 * E ^ 2
    let H := C0 + B * F + (2 * y + 1) * C0 * F
    let I := (G ^ 2 - 1) * H ^ 2 + 1
    ((D * F * I : ℕ) : ℤ) =
      let AZ : ℤ := 2 * (aA : ℤ)
      let DZ : ℤ := (AZ ^ 2 - 4) * (C0 : ℤ) ^ 2 + 4
      let EZ : ℤ := (C0 : ℤ) ^ 2 * DZ * (x : ℤ)
      let FZ : ℤ := 4 * (AZ ^ 2 - 4) * EZ ^ 2 + 1
      let GZ : ℤ := 1 + (C0 : ℤ) * DZ * FZ - 2 * (AZ + 2) * (AZ - 2) ^ 2 * EZ ^ 2
      let HZ : ℤ := (C0 : ℤ) + (B : ℤ) * FZ + (2 * (y : ℤ) + 1) * (C0 : ℤ) * FZ
      let IZ : ℤ := (GZ ^ 2 - 1) * HZ ^ 2 + 1
      DZ * FZ * IZ := by
  dsimp only
  set A := 2 * aA with hA_def
  set D := (A ^ 2 - 4) * C0 ^ 2 + 4 with hD_def
  set E := C0 ^ 2 * D * x with hE_def
  set F := 4 * (A ^ 2 - 4) * E ^ 2 + 1 with hF_def
  set G := 1 + C0 * D * F - 2 * (A + 2) * (A - 2) ^ 2 * E ^ 2 with hG_def
  set H := C0 + B * F + (2 * y + 1) * C0 * F with hH_def
  set I := (G ^ 2 - 1) * H ^ 2 + 1 with hI_def
  have hA4 : 4 ≤ A := by omega
  have hA2_4 : 4 ≤ A ^ 2 := by nlinarith only [hA4]
  have hAZ : (A : ℤ) = 2 * (aA : ℤ) := by rw [hA_def]; push_cast; ring
  have hDZ : (D : ℤ) = ((2 * (aA : ℤ)) ^ 2 - 4) * (C0 : ℤ) ^ 2 + 4 := by
    rw [hD_def]; push_cast; rw [Nat.cast_sub hA2_4]; push_cast; rw [hAZ]
  have hEZ : (E : ℤ) = (C0 : ℤ) ^ 2 * (D : ℤ) * (x : ℤ) := by rw [hE_def]; push_cast; ring
  have hFZ : (F : ℤ) = 4 * ((2 * (aA : ℤ)) ^ 2 - 4) * (E : ℤ) ^ 2 + 1 := by
    rw [hF_def]; push_cast; rw [Nat.cast_sub hA2_4]; push_cast; rw [hAZ]
  have hD_gt : A < D := by
    have hAle : 3 * A ≤ A ^ 2 - 4 := by zify [hA2_4]; nlinarith only [hA4]
    have hCsq : 4 ≤ C0 ^ 2 := by nlinarith only [hC2]
    rw [hD_def]; nlinarith only [hAle, hCsq, hA4]
  have h2G_rel : 2 * ((1 : ℤ) + (C0 : ℤ) * (D : ℤ) * (F : ℤ) -
      2 * ((A : ℤ) + 2) * ((A : ℤ) - 2) ^ 2 * (E : ℤ) ^ 2) =
      (A : ℤ) + (F : ℤ) * (2 * (C0 : ℤ) * (D : ℤ) - (A : ℤ) + 2) := by
    rw [hFZ, ← hAZ]; ring
  have hG_ge : 2 * (A + 2) * (A - 2) ^ 2 * E ^ 2 + 2 ≤ 1 + C0 * D * F := by
    have hAZ' : (4 : ℤ) ≤ A := by exact_mod_cast hA4
    have hCZ' : (2 : ℤ) ≤ C0 := by exact_mod_cast hC2
    have hDZ' : (A : ℤ) < D := by exact_mod_cast hD_gt
    have hFZ' : (1 : ℤ) ≤ F := by omega
    have hCD : (A : ℤ) ≤ 2 * (C0 : ℤ) * (D : ℤ) - (A : ℤ) + 2 := by nlinarith only [hAZ', hCZ', hDZ']
    have hpos : (4 : ℤ) ≤ 2 * ((1 : ℤ) + (C0 : ℤ) * (D : ℤ) * (F : ℤ) -
        2 * ((A : ℤ) + 2) * ((A : ℤ) - 2) ^ 2 * (E : ℤ) ^ 2) := by
      rw [h2G_rel]; nlinarith only [hAZ', hFZ', hCD]
    have hcast : ((2 * (A + 2) * (A - 2) ^ 2 * E ^ 2 : ℕ) : ℤ) =
        2 * ((A : ℤ) + 2) * ((A : ℤ) - 2) ^ 2 * (E : ℤ) ^ 2 := by
      push_cast; rw [Nat.cast_sub (by omega : 2 ≤ A)]; push_cast; ring
    have hleZ : ((2 * (A + 2) * (A - 2) ^ 2 * E ^ 2 + 2 : ℕ) : ℤ) ≤ ((1 + C0 * D * F : ℕ) : ℤ) := by
      rw [Nat.cast_add, hcast]; push_cast; linarith only [hpos]
    exact_mod_cast hleZ
  have hGZ : (G : ℤ) = 1 + (C0 : ℤ) * (D : ℤ) * (F : ℤ) -
      2 * ((2 * (aA : ℤ)) + 2) * ((2 * (aA : ℤ)) - 2) ^ 2 * (E : ℤ) ^ 2 := by
    rw [hG_def, Nat.cast_sub (by omega)]
    push_cast; rw [Nat.cast_sub (by omega : 2 ≤ A)]; push_cast; rw [hAZ]
  have hHZ : (H : ℤ) = (C0 : ℤ) + (B : ℤ) * (F : ℤ) + (2 * (y : ℤ) + 1) * (C0 : ℤ) * (F : ℤ) := by
    rw [hH_def]; push_cast; ring
  have hG2 : 1 ≤ G ^ 2 := by
    have : 2 ≤ G := by omega
    nlinarith only [this]
  have hIZ : (I : ℤ) = ((G : ℤ) ^ 2 - 1) * (H : ℤ) ^ 2 + 1 := by
    rw [hI_def]; push_cast; rw [Nat.cast_sub hG2]; push_cast; ring
  rw [Nat.cast_mul, Nat.cast_mul, hIZ, hHZ, hGZ, hFZ, hEZ, hDZ]

/-- **Bridge Theorem Forward**: if `b = 2^kb`, `1 ≤ b`, `b ≤ X`, `b ≤ Y`, `256 ≤ Y`, `1 ≤ g`,
and `Y ∣ (2 * X).choose X`, then there exist `h k l w x y : ℕ` with `1 ≤ l`, `1 ≤ x` satisfying
all Bridge Diophantine conditions (including the tight `16 * g^2 * (C - l*J*Y)^2 < J^2`). -/
theorem bridge_theorem_forward {b X Y g kb : ℕ}
    (hb : 1 ≤ b) (hb2 : b = 2 ^ kb) (hX : b ≤ X) (hYb : b ≤ Y) (hY256 : 256 ≤ Y) (hg : 1 ≤ g)
    (hY_dvd : Y ∣ (2 * X).choose X) :
    ∃ h k l w x y : ℕ, 1 ≤ l ∧ 1 ≤ x ∧
      let U : ℤ := 2 * l * X * Y
      let V : ℤ := 4 * g * w * Y
      let A : ℤ := U * (V + 1)
      let B : ℤ := 2 * X + 1
      let C : ℤ := B + (A - 2) * h
      let D : ℤ := (A ^ 2 - 4) * C ^ 2 + 4
      let E : ℤ := C ^ 2 * D * x
      let F : ℤ := 4 * (A ^ 2 - 4) * E ^ 2 + 1
      let G : ℤ := 1 + C * D * F - 2 * (A + 2) * (A - 2) ^ 2 * E ^ 2
      let H : ℤ := C + B * F + (2 * y + 1) * C * F
      let I : ℤ := (G ^ 2 - 1) * H ^ 2 + 1
      let J : ℤ := X + 1 + k * (U ^ 2 * V - 2)
      (∃ s : ℕ, D * F * I = (s : ℤ) ^ 2) ∧
      (∃ s : ℕ, (U ^ 4 * V ^ 2 - 4) * J ^ 2 + 4 = (s : ℤ) ^ 2) ∧
      (2 * A - 5) ∣ (3 * (b : ℤ) * (w : ℤ) * C - 2 * ((b : ℤ) ^ 2 * (w : ℤ) ^ 2 - 1)) ∧
      16 * (g : ℤ) ^ 2 * (C - (l : ℤ) * J * (Y : ℤ)) ^ 2 < J ^ 2 ∧
      1 ≤ J := by
  have hX1 : 1 ≤ X := le_trans hb hX
  set B := 2 * X + 1 with hB_def
  have hB3 : 3 ≤ B := by omega
  -- Construct w = 2^B / b (exact, since kb < B)
  have hkb_lt : kb < B := by
    have h1 : kb < 2 ^ kb := Nat.lt_two_pow_self
    omega
  set w := 2 ^ (B - kb) with hw_def
  have hbw : b * w = 2 ^ B := by
    rw [hb2, hw_def, ← pow_add, Nat.add_sub_of_le (le_of_lt hkb_lt)]
  have hw1 : 1 ≤ w := Nat.one_le_pow _ _ (by omega)
  -- Construct V = 4*g*w*Y and l = intPart / Y
  set V := 4 * g * w * Y with hV_def
  have hV_ge_4g2B : 4 * g * 2 ^ B ≤ V := by
    rw [hV_def, ← hbw]; nlinarith
  have hV_pos : 1 ≤ V := by nlinarith [Nat.one_le_pow B 2 (by omega)]
  set intPart := (2 * X).choose X +
    V * ∑ i ∈ Finset.range X, (2 * X).choose (X + 1 + i) * V ^ i with hintPart_def
  have hY_dvd_int : Y ∣ intPart := by
    refine dvd_add hY_dvd ?_
    have hYV : Y ∣ V := ⟨4 * g * w, by rw [hV_def]; ring⟩
    exact dvd_mul_of_dvd_left hYV _
  rcases hY_dvd_int with ⟨l, hl⟩
  have hint_ge_V : V ≤ intPart := by
    rw [hintPart_def]
    have hsum1 : 1 ≤ ∑ i ∈ Finset.range X, (2 * X).choose (X + 1 + i) * V ^ i := by
      have h0mem : 0 ∈ Finset.range X := Finset.mem_range.mpr hX1
      have hterm : (2 * X).choose (X + 1 + 0) * V ^ 0 ≤
          ∑ i ∈ Finset.range X, (2 * X).choose (X + 1 + i) * V ^ i :=
        Finset.single_le_sum (f := fun i => (2 * X).choose (X + 1 + i) * V ^ i)
          (fun _ _ => Nat.zero_le _) h0mem
      have hch : 1 ≤ (2 * X).choose (X + 1) := Nat.choose_pos (by omega)
      simp only [add_zero, pow_zero, mul_one] at hterm
      omega
    nlinarith
  have hl_ge1 : 1 ≤ l := by
    by_contra h0; have hl0 : l = 0 := by omega
    rw [hl0, mul_zero] at hl; omega
  have hlY_eq : l * Y = intPart := by rw [mul_comm, ← hl]
  -- Construct U = 2*l*X*Y, A = U*(V+1) = 2*aA, and aUV = U^2*V / 2
  set U := 2 * l * X * Y with hU_def
  have hU_ge_2X : 2 * X ≤ U := by
    have : 1 ≤ l * Y := by nlinarith
    rw [hU_def]; nlinarith
  set aA := l * X * Y * (V + 1) with haA_def
  have haA1 : 1 < aA := by nlinarith
  have hA_eq : 2 * aA = U * (V + 1) := by rw [haA_def, hU_def]; ring
  -- Construct h via yn aA B ≡ B [MOD 2*aA - 2]
  have hC_ge_B : B ≤ Pell.yn haA1 B := Pell.yn_ge_n haA1 B
  have hdvd_h : 2 * aA - 2 ∣ Pell.yn haA1 B - B :=
    (Nat.modEq_iff_dvd' hC_ge_B).mp (yn_modEq_two_a_sub_two haA1 B).symm
  rcases hdvd_h with ⟨h, hh⟩
  have hC_eq : B + (2 * aA - 2) * h = Pell.yn haA1 B := by omega
  -- Construct x, y via bridge_DFI_forward
  obtain ⟨x, y, hx1, _, _, ⟨sDFI, hDFI_sq⟩⟩ := bridge_DFI_forward haA1 hB3 1
  -- Construct k via yn aUV (X + 1) ≡ X + 1 [MOD U^2*V - 2]
  set aUV := 2 * l ^ 2 * X ^ 2 * Y ^ 2 * V with haUV_def
  have haUV1 : 1 < aUV := by
    have hpos : 0 < l ^ 2 * X ^ 2 * Y ^ 2 * V := by positivity
    have h2 : aUV = 2 * (l ^ 2 * X ^ 2 * Y ^ 2 * V) := by rw [haUV_def]; ring
    omega
  have hUV_eq : 2 * aUV = U ^ 2 * V := by rw [haUV_def, hU_def]; ring
  have hJ_ge : X + 1 ≤ Pell.yn haUV1 (X + 1) := Pell.yn_ge_n haUV1 (X + 1)
  have hdvd_k : 2 * aUV - 2 ∣ Pell.yn haUV1 (X + 1) - (X + 1) :=
    (Nat.modEq_iff_dvd' hJ_ge).mp (yn_modEq_two_a_sub_two haUV1 (X + 1)).symm
  rcases hdvd_k with ⟨k, hk⟩
  have hJ_eq : X + 1 + k * (2 * aUV - 2) = Pell.yn haUV1 (X + 1) := by rw [mul_comm]; omega
  refine ⟨h, k, l, w, x, y, hl_ge1, hx1, ?_⟩
  dsimp only
  -- Identify all cast ℤ variables with our ℕ values
  have hUZ : (2 : ℤ) * (l : ℤ) * (X : ℤ) * (Y : ℤ) = (U : ℤ) := by rw [hU_def]; push_cast; ring
  have hVZ : (4 : ℤ) * (g : ℤ) * (w : ℤ) * (Y : ℤ) = (V : ℤ) := by rw [hV_def]; push_cast; ring
  have hAZ : (U : ℤ) * ((V : ℤ) + 1) = (2 * aA : ℤ) := by exact_mod_cast hA_eq.symm
  have hBZ : (2 : ℤ) * (X : ℤ) + 1 = (B : ℤ) := by rw [hB_def]; push_cast; ring
  have hCZ : (B : ℤ) + ((2 * aA : ℤ) - 2) * (h : ℤ) = (Pell.yn haA1 B : ℤ) := by
    have h2 : ((B + (2 * aA - 2) * h : ℕ) : ℤ) = (Pell.yn haA1 B : ℤ) := by exact_mod_cast hC_eq
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ 2 * aA)] at h2
    push_cast at h2; linarith only [h2]
  have hJZ : (X : ℤ) + 1 + (k : ℤ) * ((U : ℤ) ^ 2 * (V : ℤ) - 2) = (Pell.yn haUV1 (X + 1) : ℤ) := by
    have h1 : (U : ℤ) ^ 2 * (V : ℤ) = (2 * aUV : ℤ) := by exact_mod_cast hUV_eq.symm
    rw [h1]
    have h2 : ((X + 1 + k * (2 * aUV - 2) : ℕ) : ℤ) = (Pell.yn haUV1 (X + 1) : ℤ) := by exact_mod_cast hJ_eq
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ 2 * aUV)] at h2
    push_cast at h2; linarith only [h2]
  rw [hUZ, hVZ, hAZ, hBZ, hCZ]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. D*F*I = sDFI^2
    refine ⟨sDFI, ?_⟩
    have hC3 : 2 ≤ Pell.yn haA1 B := by have := Pell.yn_ge_n haA1 B; omega
    have hcast_eq := bridge_DFI_cast_eq (B := B) (x := x) (y := y) (by omega : 2 ≤ aA) hC3
    dsimp only at hcast_eq
    have hDFI_Z : (((((2 * aA) ^ 2 - 4) * Pell.yn haA1 B ^ 2 + 4) *
        (4 * ((2 * aA) ^ 2 - 4) * (Pell.yn haA1 B ^ 2 * (((2 * aA) ^ 2 - 4) * Pell.yn haA1 B ^ 2 + 4) * x) ^ 2 + 1) *
        (((1 + Pell.yn haA1 B * (((2 * aA) ^ 2 - 4) * Pell.yn haA1 B ^ 2 + 4) *
            (4 * ((2 * aA) ^ 2 - 4) * (Pell.yn haA1 B ^ 2 * (((2 * aA) ^ 2 - 4) * Pell.yn haA1 B ^ 2 + 4) * x) ^ 2 + 1) -
            2 * (2 * aA + 2) * (2 * aA - 2) ^ 2 * (Pell.yn haA1 B ^ 2 * (((2 * aA) ^ 2 - 4) * Pell.yn haA1 B ^ 2 + 4) * x) ^ 2) ^ 2 - 1) *
          (Pell.yn haA1 B + B * (4 * ((2 * aA) ^ 2 - 4) * (Pell.yn haA1 B ^ 2 * (((2 * aA) ^ 2 - 4) * Pell.yn haA1 B ^ 2 + 4) * x) ^ 2 + 1) +
            (2 * y + 1) * Pell.yn haA1 B * (4 * ((2 * aA) ^ 2 - 4) * (Pell.yn haA1 B ^ 2 * (((2 * aA) ^ 2 - 4) * Pell.yn haA1 B ^ 2 + 4) * x) ^ 2 + 1)) ^ 2 + 1) : ℕ) : ℤ) =
        (sDFI : ℤ) ^ 2 := by exact_mod_cast hDFI_sq
    rw [← hcast_eq]
    exact hDFI_Z
  · -- 2. (U^4 * V^2 - 4) * J^2 + 4 = (2 * xn aUV (X+1))^2
    rw [hJZ]
    refine ⟨2 * Pell.xn haUV1 (X + 1), ?_⟩
    have hp := pell_eq_four haUV1 (X + 1)
    rw [hUV_eq] at hp
    have h4 : 4 ≤ (U ^ 2 * V) ^ 2 := by
      rw [← hUV_eq]; nlinarith only [haUV1]
    have hpZ : (((U ^ 2 * V) ^ 2 - 4 : ℕ) : ℤ) * (Pell.yn haUV1 (X + 1) : ℤ) ^ 2 + 4 =
        ((2 * Pell.xn haUV1 (X + 1) : ℕ) : ℤ) ^ 2 := by exact_mod_cast hp
    rw [Nat.cast_sub h4] at hpZ
    push_cast at hpZ ⊢
    linear_combination hpZ
  · -- 3. (2*A - 5) ∣ 3*b*w*C - 2*(b^2*w^2 - 1)
    have hbwZ : (b : ℤ) * (w : ℤ) = (2 : ℤ) ^ B := by exact_mod_cast hbw
    have h1 := lucas_exp_congruence_forward haA1 B
    convert h1 using 1
    · ring
    · have : (b : ℤ) ^ 2 * (w : ℤ) ^ 2 = ((2 : ℤ) ^ B) ^ 2 := by rw [← hbwZ]; ring
      rw [this, mul_assoc 3, hbwZ]
  · -- 4. 16 * g^2 * (C - l*J*Y)^2 < J^2
    rw [hJZ]
    have hck := ck_lemma_rat hV_pos hX1 hU_ge_2X haA1 haUV1 hA_eq hUV_eq
    have hdec := rho_decomposition V X hV_pos
    dsimp only at hck hdec
    set ρ : ℚ := ((V + 1 : ℚ) ^ (2 * X)) / ((V : ℚ) ^ X)
    set Cq : ℚ := (Pell.yn haA1 (2 * X + 1) : ℚ)
    set Jq : ℚ := (Pell.yn haUV1 (X + 1) : ℚ)
    have hJq_pos : 0 < Jq := by
      have : 0 < Pell.yn haUV1 (X + 1) := by have := Pell.yn_ge_n haUV1 (X + 1); omega
      dsimp only [Jq]; exact_mod_cast this
    have hlYQ : ((l : ℚ) * (Y : ℚ)) = (intPart : ℚ) := by exact_mod_cast hlY_eq
    have hfrac_lt : ρ - (intPart : ℚ) < 1 / (8 * (g : ℚ)) := by
      have h1 : ρ - (intPart : ℚ) < ((2 ^ (2 * X) : ℕ) : ℚ) / (V : ℚ) := by linarith only [hdec.1, hdec.2]
      have h2 : ((2 ^ (2 * X) : ℕ) : ℚ) / (V : ℚ) ≤ 1 / (8 * (g : ℚ)) := by
        have hV_ge : 8 * g * 2 ^ (2 * X) ≤ V := by
          have h2B : 2 ^ B = 2 * 2 ^ (2 * X) := by rw [hB_def, pow_succ']
          nlinarith only [hV_ge_4g2B, h2B]
        have hVQ : 8 * (g : ℚ) * ((2 ^ (2 * X) : ℕ) : ℚ) ≤ (V : ℚ) := by exact_mod_cast hV_ge
        rw [div_le_div_iff₀ (by exact_mod_cast hV_pos) (by positivity)]
        linarith only [hVQ]
      linarith only [h1, h2]
    have hfrac_nn : 0 ≤ ρ - (intPart : ℚ) := by
      have h1 : ρ - (intPart : ℚ) = ((∑ i ∈ Finset.range X, (2 * X).choose i * V ^ i : ℕ) : ℚ) / ((V : ℚ) ^ X) := by
        linarith only [hdec.1]
      rw [h1]; positivity
    have hck_lt : |Cq / Jq - ρ| ≤ 1 / (16 * (g : ℚ)) := by
      have hρ_le_2int : ρ ≤ 2 * (intPart : ℚ) := by
        have h1 : (1 : ℚ) ≤ (intPart : ℚ) := by exact_mod_cast (show 1 ≤ intPart by omega)
        have h2 : 1 / (8 * (g : ℚ)) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast (show 1 ≤ 8 * g by omega)
        linarith only [hfrac_lt, h1, h2]
      have hstep1 : ρ * (2 * (X : ℚ) / ((U : ℚ) * (V : ℚ))) = (ρ / (intPart : ℚ)) * (1 / (V : ℚ)) := by
        have hU_eqQ : (U : ℚ) = 2 * (intPart : ℚ) * (X : ℚ) := by
          have : U = 2 * intPart * X := by rw [hU_def, ← hlY_eq]; ring
          exact_mod_cast this
        have hXne : (X : ℚ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
        have hVne : (V : ℚ) ≠ 0 := by exact_mod_cast (show V ≠ 0 by omega)
        have hine : (intPart : ℚ) ≠ 0 := by exact_mod_cast (show intPart ≠ 0 by omega)
        rw [hU_eqQ]; field_simp [hXne, hVne, hine]
      have hstep2 : (ρ / (intPart : ℚ)) * (1 / (V : ℚ)) ≤ 2 / (V : ℚ) := by
        have h1 : ρ / (intPart : ℚ) ≤ 2 := by
          rw [div_le_iff₀ (by exact_mod_cast (show 0 < intPart by omega))]; exact hρ_le_2int
        calc (ρ / (intPart : ℚ)) * (1 / (V : ℚ)) ≤ 2 * (1 / (V : ℚ)) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 2 / (V : ℚ) := by ring
      have hstep3 : 2 / (V : ℚ) ≤ 1 / (16 * (g : ℚ)) := by
        have hV_ge32 : 32 * g ≤ V := by
          have h2B8 : 8 ≤ 2 ^ B := by
            calc 8 = 2 ^ 3 := by norm_num
              _ ≤ 2 ^ B := Nat.pow_le_pow_right (by omega) hB3
          nlinarith only [hV_ge_4g2B, h2B8]
        have hVQ : 32 * (g : ℚ) ≤ (V : ℚ) := by exact_mod_cast hV_ge32
        rw [div_le_div_iff₀ (by exact_mod_cast hV_pos) (by positivity)]
        linarith only [hVQ]
      exact hck.trans (by rw [hstep1]; exact hstep2.trans hstep3)
    have hdiff_lt : |Cq / Jq - (l : ℚ) * (Y : ℚ)| < 1 / (4 * (g : ℚ)) := by
      have htri : |Cq / Jq - (intPart : ℚ)| ≤ |Cq / Jq - ρ| + |ρ - (intPart : ℚ)| := by
        have : Cq / Jq - (intPart : ℚ) = (Cq / Jq - ρ) + (ρ - (intPart : ℚ)) := by ring
        rw [this]; exact abs_add_le _ _
      rw [abs_of_nonneg hfrac_nn] at htri
      rw [hlYQ]
      have hsum : 1 / (16 * (g : ℚ)) + 1 / (8 * (g : ℚ)) < 1 / (4 * (g : ℚ)) := by
        have hg_pos : (0 : ℚ) < g := by exact_mod_cast hg
        have h1 : 1 / (4 * (g : ℚ)) - (1 / (16 * (g : ℚ)) + 1 / (8 * (g : ℚ))) = 1 / (16 * (g : ℚ)) := by
          field_simp [ne_of_gt hg_pos]; ring
        have h2 : 0 < 1 / (16 * (g : ℚ)) := by positivity
        linarith only [h1, h2]
      linarith only [htri, hck_lt, hfrac_lt, hsum]
    have hsqQ : 16 * (g : ℚ) ^ 2 * (Cq - (l : ℚ) * Jq * (Y : ℚ)) ^ 2 < Jq ^ 2 := by
      have h1 : |Cq - (l : ℚ) * Jq * (Y : ℚ)| < Jq / (4 * (g : ℚ)) := by
        have h2 : Cq - (l : ℚ) * Jq * (Y : ℚ) = Jq * (Cq / Jq - (l : ℚ) * (Y : ℚ)) := by
          field_simp [ne_of_gt hJq_pos]
        rw [h2, abs_mul, abs_of_pos hJq_pos]
        calc Jq * |Cq / Jq - (l : ℚ) * (Y : ℚ)| < Jq * (1 / (4 * (g : ℚ))) :=
              mul_lt_mul_of_pos_left hdiff_lt hJq_pos
          _ = Jq / (4 * (g : ℚ)) := by ring
      have h2 : (Cq - (l : ℚ) * Jq * (Y : ℚ)) ^ 2 < (Jq / (4 * (g : ℚ))) ^ 2 := by
        rw [← sq_abs]
        exact pow_lt_pow_left₀ h1 (abs_nonneg _) (by norm_num)
      rw [div_pow, lt_div_iff₀ (by positivity)] at h2
      have hmul : (Cq - (l : ℚ) * Jq * (Y : ℚ)) ^ 2 * (4 * (g : ℚ)) ^ 2 =
          16 * (g : ℚ) ^ 2 * (Cq - (l : ℚ) * Jq * (Y : ℚ)) ^ 2 := by ring
      linarith only [h2, hmul]
    have hB_eq_2X1 : B = 2 * X + 1 := hB_def
    dsimp only [Cq, Jq] at hsqQ
    rw [hB_eq_2X1]
    exact_mod_cast hsqQ
  · -- 5. 1 ≤ J
    rw [hJZ]
    have : 1 ≤ Pell.yn haUV1 (X + 1) := by have := Pell.yn_ge_n haUV1 (X + 1); omega
    exact_mod_cast this

/-- Step 5 helper for `bridge_theorem_converse`: deduce `Y ∣ (2 * X).choose X` from
`C0 = Pell.yn haA1 (2*X+1)`, `J0 = Pell.yn haUV1 (X+1)`, `V^X ≤ l*Y`, `8 * 2^(2*X) ≤ V`,
`4 * (C0 - l * J0 * Y)^2 < J0^2`, and `Y ∣ V`. -/
lemma bridge_converse_step5 {X Y l U V aA aUV C0 J0 : ℕ}
    (hX3 : 3 ≤ X) (hY1 : 1 ≤ Y) (hl : 1 ≤ l) (hV1024 : 1024 ≤ V)
    (hU_def : U = 2 * l * X * Y) (hYV : Y ∣ V)
    (haA1 : 1 < aA) (haUV1 : 1 < aUV)
    (hA_eq : 2 * aA = U * (V + 1)) (hUV_eq : 2 * aUV = U ^ 2 * V)
    (hC_eq : C0 = Pell.yn haA1 (2 * X + 1)) (hJ_yn : J0 = Pell.yn haUV1 (X + 1))
    (hweak0 : 4 * ((C0 : ℤ) - (l : ℤ) * (J0 : ℤ) * (Y : ℤ)) ^ 2 < (J0 : ℤ) ^ 2)
    (hlY_ge_VX : V ^ X ≤ l * Y) (hV_ge_8pow : 8 * 2 ^ (2 * X) ≤ V) :
    Y ∣ (2 * X).choose X := by
  have hU_ge_2X : 2 * X ≤ U := by
    rw [hU_def]
    calc 2 * X = 2 * 1 * X * 1 := by ring
      _ ≤ 2 * l * X * Y := by gcongr
  have hck := ck_lemma_rat (by omega : 1 ≤ V) (by omega : 1 ≤ X) hU_ge_2X haA1 haUV1 hA_eq hUV_eq
  have hdec := rho_decomposition V X (by omega : 1 ≤ V)
  dsimp only at hck hdec
  set intPart := (2 * X).choose X +
    V * ∑ i ∈ Finset.range X, (2 * X).choose (X + 1 + i) * V ^ i
  set ρ : ℚ := ((V + 1 : ℚ) ^ (2 * X)) / ((V : ℚ) ^ X)
  set Cq : ℚ := (C0 : ℚ)
  set Jq : ℚ := (J0 : ℚ)
  have hJq_pos : 0 < Jq := by
    dsimp only [Jq]; rw [hJ_yn]; have := Pell.yn_ge_n haUV1 (X + 1); exact_mod_cast (by omega : 0 < Pell.yn haUV1 (X + 1))
  have hfrac_lt : |ρ - (intPart : ℚ)| < 1 / 8 := by
    have hnn : 0 ≤ ρ - (intPart : ℚ) := by
      have : ρ - (intPart : ℚ) = ((∑ i ∈ Finset.range X, (2 * X).choose i * V ^ i : ℕ) : ℚ) / ((V : ℚ) ^ X) := by
        linarith only [hdec.1]
      rw [this]; positivity
    rw [abs_of_nonneg hnn]
    have h1 : ρ - (intPart : ℚ) < ((2 ^ (2 * X) : ℕ) : ℚ) / (V : ℚ) := by linarith only [hdec.1, hdec.2]
    have h2 : ((2 ^ (2 * X) : ℕ) : ℚ) / (V : ℚ) ≤ 1 / 8 := by
      have hVQ : 8 * ((2 ^ (2 * X) : ℕ) : ℚ) ≤ (V : ℚ) := by exact_mod_cast hV_ge_8pow
      rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < V by omega)) (by norm_num)]
      linarith only [hVQ]
    linarith only [h1, h2]
  have hck_lt : |Cq / Jq - ρ| < 1 / 8 := by
    have hρ_div_lY : ρ / ((l : ℚ) * (Y : ℚ)) ≤ 2 := by
      have hlYQ : (V : ℚ) ^ X ≤ (l : ℚ) * (Y : ℚ) := by exact_mod_cast hlY_ge_VX
      have h1 : ρ / ((l : ℚ) * (Y : ℚ)) ≤ ((V + 1 : ℚ) ^ (2 * X)) / ((V : ℚ) ^ (2 * X)) := by
        have hVX_pos : (0 : ℚ) < (V : ℚ) ^ X := by positivity
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpow : (V : ℚ) ^ (2 * X) = (V : ℚ) ^ X * (V : ℚ) ^ X := by rw [← pow_add]; congr 1; omega
        rw [hpow]
        have hρ_eq : ρ * ((V : ℚ) ^ X * (V : ℚ) ^ X) = (V + 1 : ℚ) ^ (2 * X) * (V : ℚ) ^ X := by
          dsimp only [ρ]; field_simp [ne_of_gt hVX_pos]
        rw [hρ_eq]
        exact mul_le_mul_of_nonneg_left hlYQ (by positivity)
      have h2 : ((V + 1 : ℚ) ^ (2 * X)) / ((V : ℚ) ^ (2 * X)) = (1 + 1 / (V : ℚ)) ^ (2 * X) := by
        rw [← div_pow]; congr 1; field_simp [show (V : ℚ) ≠ 0 by exact_mod_cast (show V ≠ 0 by omega)]
      have h4X_le_V : 2 * (2 * X) ≤ V := by
        have hlin : 2 * X < 2 ^ (2 * X) := Nat.lt_two_pow_self
        omega
      have h3 := one_add_inv_pow_le (by omega : 1 ≤ V) (2 * X) h4X_le_V
      have h4 : 2 * ((2 * X : ℕ) : ℚ) / (V : ℚ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast (show 0 < V by omega))]
        exact_mod_cast h4X_le_V
      linarith only [h1, h2, h3, h4]
    have hstep : ρ * (2 * (X : ℚ) / ((U : ℚ) * (V : ℚ))) = (ρ / ((l : ℚ) * (Y : ℚ))) * (1 / (V : ℚ)) := by
      have hUQ : (U : ℚ) = 2 * (l : ℚ) * (X : ℚ) * (Y : ℚ) := by rw [hU_def]; push_cast; ring
      have hXne : (X : ℚ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
      have hVne : (V : ℚ) ≠ 0 := by exact_mod_cast (show V ≠ 0 by omega)
      have hlYne : (l : ℚ) * (Y : ℚ) ≠ 0 := by positivity
      rw [hUQ]; field_simp [hXne, hVne, hlYne]
    have h2V : 2 / (V : ℚ) < 1 / 8 := by
      rw [div_lt_div_iff₀ (by exact_mod_cast (show 0 < V by omega)) (by norm_num)]
      have h16 : 2 * 8 < 1 * V := by omega
      exact_mod_cast h16
    have hCq_eq : Cq = (Pell.yn haA1 (2 * X + 1) : ℚ) := by dsimp only [Cq]; rw [← hC_eq]
    have hJq_eq : Jq = (Pell.yn haUV1 (X + 1) : ℚ) := by dsimp only [Jq]; rw [← hJ_yn]
    rw [hCq_eq, hJq_eq]
    calc |(Pell.yn haA1 (2 * X + 1) : ℚ) / (Pell.yn haUV1 (X + 1) : ℚ) - ρ|
        ≤ ρ * (2 * (X : ℚ) / ((U : ℚ) * (V : ℚ))) := hck
      _ = (ρ / ((l : ℚ) * (Y : ℚ))) * (1 / (V : ℚ)) := hstep
      _ ≤ 2 * (1 / (V : ℚ)) := mul_le_mul_of_nonneg_right hρ_div_lY (by positivity)
      _ = 2 / (V : ℚ) := by ring
      _ < 1 / 8 := h2V
  have hweakQ : |Cq / Jq - (l : ℚ) * (Y : ℚ)| < 1 / 2 := by
    have h1 : 4 * (Cq - (l : ℚ) * Jq * (Y : ℚ)) ^ 2 < Jq ^ 2 := by dsimp only [Cq, Jq]; exact_mod_cast hweak0
    have h2 : (Cq / Jq - (l : ℚ) * (Y : ℚ)) ^ 2 < (1 / 2 : ℚ) ^ 2 := by
      have hdiv_eq : Cq / Jq - (l : ℚ) * (Y : ℚ) = (Cq - (l : ℚ) * Jq * (Y : ℚ)) / Jq := by
        field_simp [ne_of_gt hJq_pos]
      rw [hdiv_eq, div_pow, div_lt_iff₀ (pow_pos hJq_pos 2)]
      linarith only [h1]
    have h3 : |Cq / Jq - (l : ℚ) * (Y : ℚ)| ^ 2 < (1 / 2 : ℚ) ^ 2 := by rwa [sq_abs]
    nlinarith only [h3, abs_nonneg (Cq / Jq - (l : ℚ) * (Y : ℚ))]
  have hint_eq_lY : intPart = l * Y := by
    have htri : |(intPart : ℚ) - (l : ℚ) * (Y : ℚ)| < 1 := by
      have hid : (intPart : ℚ) - (l : ℚ) * (Y : ℚ) =
          ((intPart : ℚ) - ρ) + (ρ - Cq / Jq) + (Cq / Jq - (l : ℚ) * (Y : ℚ)) := by ring
      rw [hid]
      have h1 : |((intPart : ℚ) - ρ) + (ρ - Cq / Jq) + (Cq / Jq - (l : ℚ) * (Y : ℚ))| ≤
          |(intPart : ℚ) - ρ| + |ρ - Cq / Jq| + |Cq / Jq - (l : ℚ) * (Y : ℚ)| := by
        calc |((intPart : ℚ) - ρ) + (ρ - Cq / Jq) + (Cq / Jq - (l : ℚ) * (Y : ℚ))|
            ≤ |((intPart : ℚ) - ρ) + (ρ - Cq / Jq)| + |Cq / Jq - (l : ℚ) * (Y : ℚ)| := abs_add_le _ _
          _ ≤ (|(intPart : ℚ) - ρ| + |ρ - Cq / Jq|) + |Cq / Jq - (l : ℚ) * (Y : ℚ)| := by
              gcongr; exact abs_add_le _ _
      rw [abs_sub_comm (intPart : ℚ) ρ, abs_sub_comm ρ (Cq / Jq)] at h1
      linarith only [h1, hfrac_lt, hck_lt, hweakQ]
    have hZ : |(intPart : ℤ) - ((l * Y : ℕ) : ℤ)| < 1 := by
      have hQ : |((intPart : ℤ) - ((l * Y : ℕ) : ℤ) : ℚ)| < 1 := by
        push_cast; exact htri
      exact_mod_cast hQ
    have : (intPart : ℤ) = ((l * Y : ℕ) : ℤ) := by rw [abs_lt] at hZ; omega
    exact_mod_cast this
  have hY_dvd_int : Y ∣ intPart := ⟨l, by rw [hint_eq_lY, mul_comm]⟩
  have hY_dvd_Vterm : Y ∣ V * ∑ i ∈ Finset.range X, (2 * X).choose (X + 1 + i) * V ^ i :=
    dvd_mul_of_dvd_left hYV _
  exact (Nat.dvd_add_left hY_dvd_Vterm).mp hY_dvd_int

/-- **Bridge Theorem Converse (over `ℕ`)**:
Given `b, X, Y, g, h, k, l, w, x, y : ℕ` with `3*b ≤ X`, `b ≤ Y`, `256 ≤ Y`, `1 ≤ g`, `1 ≤ l`,
`1 ≤ x`, if the Bridge Diophantine conditions hold (with the weak bound `4*(C - l*J*Y)^2 < J^2`),
then `b` is a power of 2 and `Y ∣ (2 * X).choose X`! -/
theorem bridge_theorem_converse {b X Y g h k l w x y : ℕ}
    (hXb : 3 * b ≤ X) (hYb : b ≤ Y) (hY256 : 256 ≤ Y) (hg : 1 ≤ g) (hl : 1 ≤ l) (hx : 1 ≤ x) :
    let U : ℤ := 2 * l * X * Y
    let V : ℤ := 4 * g * w * Y
    let A : ℤ := U * (V + 1)
    let B : ℤ := 2 * X + 1
    let C : ℤ := B + (A - 2) * h
    let D : ℤ := (A ^ 2 - 4) * C ^ 2 + 4
    let E : ℤ := C ^ 2 * D * x
    let F : ℤ := 4 * (A ^ 2 - 4) * E ^ 2 + 1
    let G : ℤ := 1 + C * D * F - 2 * (A + 2) * (A - 2) ^ 2 * E ^ 2
    let H : ℤ := C + B * F + (2 * y + 1) * C * F
    let I : ℤ := (G ^ 2 - 1) * H ^ 2 + 1
    let J : ℤ := X + 1 + k * (U ^ 2 * V - 2)
    (∃ s : ℕ, D * F * I = (s : ℤ) ^ 2) →
    (∃ s : ℕ, (U ^ 4 * V ^ 2 - 4) * J ^ 2 + 4 = (s : ℤ) ^ 2) →
    (2 * A - 5) ∣ (3 * (b : ℤ) * (w : ℤ) * C - 2 * ((b : ℤ) ^ 2 * (w : ℤ) ^ 2 - 1)) →
    4 * (C - (l : ℤ) * J * (Y : ℤ)) ^ 2 < J ^ 2 →
    (∃ kb : ℕ, b = 2 ^ kb) ∧ Y ∣ (2 * X).choose X := by
  dsimp only
  intro hDFI hUVJ hdiv hweak
  -- Step 1: Show b ≥ 1 and w ≥ 1 (Lemma 4.6: bw ≠ 0!)
  have hbw_ne : b * w ≠ 0 := by
    intro h0
    have h0Z : (b : ℤ) * (w : ℤ) = 0 := by exact_mod_cast h0
    have h2 : (2 * ((2 * (l : ℤ) * (X : ℤ) * (Y : ℤ)) * (4 * (g : ℤ) * (w : ℤ) * (Y : ℤ) + 1)) - 5) ∣ 2 := by
      have : 3 * (b : ℤ) * (w : ℤ) *
          ((2 * (X : ℤ) + 1) + ((2 * (l : ℤ) * (X : ℤ) * (Y : ℤ)) * (4 * (g : ℤ) * (w : ℤ) * (Y : ℤ) + 1) - 2) * (h : ℤ)) -
          2 * ((b : ℤ) ^ 2 * (w : ℤ) ^ 2 - 1) = 2 := by
        have hsq0 : (b : ℤ) ^ 2 * (w : ℤ) ^ 2 = 0 := by
          have : (b : ℤ) ^ 2 * (w : ℤ) ^ 2 = ((b : ℤ) * (w : ℤ)) ^ 2 := by ring
          rw [this, h0Z]; ring
        rw [hsq0, mul_assoc 3, h0Z]; ring
      rwa [this] at hdiv
    -- If 2*A - 5 ∣ 2 then |2*A - 5| ≤ 2, so A ∈ {2, 3}. But Y ∣ A and Y ≥ 256!
    set A0 : ℤ := (2 * (l : ℤ) * (X : ℤ) * (Y : ℤ)) * (4 * (g : ℤ) * (w : ℤ) * (Y : ℤ) + 1)
    have hle2 : |2 * A0 - 5| ≤ 2 := by
      rcases h2 with ⟨c, hc⟩
      have hc_ne : c ≠ 0 := fun hc0 => by rw [hc0, mul_zero] at hc; omega
      have h1 : 1 ≤ |c| := Int.one_le_abs hc_ne
      have hmul : |2 * A0 - 5| * |c| = 2 := by rw [← abs_mul, ← hc]; norm_num
      nlinarith only [h1, hmul, abs_nonneg (2 * A0 - 5)]
    have hA_range : 2 ≤ A0 ∧ A0 ≤ 3 := by rw [abs_le] at hle2; omega
    have hY_dvd_A : (Y : ℤ) ∣ A0 := ⟨2 * (l : ℤ) * (X : ℤ) * (4 * (g : ℤ) * (w : ℤ) * (Y : ℤ) + 1), by dsimp only [A0]; ring⟩
    have hY_le : (Y : ℤ) ≤ A0 := Int.le_of_dvd (by omega) hY_dvd_A
    omega
  have hb1 : 1 ≤ b := Nat.pos_of_ne_zero (fun h => hbw_ne (by simp [h]))
  have hw1 : 1 ≤ w := Nat.pos_of_ne_zero (fun h => hbw_ne (by simp [h]))
  have hX3 : 3 ≤ X := by omega
  set U := 2 * l * X * Y with hU_def
  set V := 4 * g * w * Y with hV_def
  set B := 2 * X + 1 with hB_def
  set aA := l * X * Y * (V + 1) with haA_def
  have hV_ge : 1024 ≤ V := by
    rw [hV_def]
    calc 1024 = 4 * 1 * 1 * 256 := by norm_num
      _ ≤ 4 * g * w * Y := by gcongr
  have hU_ge : 1536 ≤ U := by
    rw [hU_def]
    calc 1536 = 2 * 1 * 3 * 256 := by norm_num
      _ ≤ 2 * l * X * Y := by gcongr
  have hA_eq : 2 * aA = U * (V + 1) := by rw [haA_def, hU_def]; ring
  have haA_ge : 3 ≤ aA := by
    have : 1536 * 1025 ≤ 2 * aA := by rw [hA_eq]; exact Nat.mul_le_mul hU_ge (by omega)
    omega
  have haA1 : 1 < aA := by omega
  have hBa : B + 1 < aA := by
    have h1 : 256 * X ≤ l * X * Y := by
      calc 256 * X = 1 * X * 256 := by ring
        _ ≤ l * X * Y := by gcongr
    have h2 : 256 * X * 1025 ≤ aA := by
      rw [haA_def]
      exact Nat.mul_le_mul h1 (by omega)
    rw [hB_def]; omega
  -- Step 2: Apply bridge_DFI_converse to get C = Pell.yn haA1 B!
  set C0 := B + (2 * aA - 2) * h with hC0_def
  have hCZ : (2 * (X : ℤ) + 1) + ((2 * (l : ℤ) * (X : ℤ) * (Y : ℤ)) * (4 * (g : ℤ) * (w : ℤ) * (Y : ℤ) + 1) - 2) * (h : ℤ) = (C0 : ℤ) := by
    have h1 : (2 * (l : ℤ) * (X : ℤ) * (Y : ℤ)) * (4 * (g : ℤ) * (w : ℤ) * (Y : ℤ) + 1) = (2 * aA : ℤ) := by
      have : (2 * l * X * Y) * (4 * g * w * Y + 1) = 2 * aA := by rw [← hU_def, ← hV_def, hA_eq]
      exact_mod_cast this
    rw [h1, hC0_def]; push_cast; rw [Nat.cast_sub (by omega : 2 ≤ 2 * aA)]; push_cast; rw [hB_def]; push_cast; ring
  have hDFI_nat : ∃ s : ℕ,
      let A := 2 * aA
      let D := (A ^ 2 - 4) * C0 ^ 2 + 4
      let E := C0 ^ 2 * D * x
      let F := 4 * (A ^ 2 - 4) * E ^ 2 + 1
      let G := 1 + C0 * D * F - 2 * (A + 2) * (A - 2) ^ 2 * E ^ 2
      let H := C0 + B * F + (2 * y + 1) * C0 * F
      let I := (G ^ 2 - 1) * H ^ 2 + 1
      D * F * I = s ^ 2 := by
    rcases hDFI with ⟨s, hs⟩
    refine ⟨s, ?_⟩
    have hAZ : (2 * (l : ℤ) * (X : ℤ) * (Y : ℤ)) * (4 * (g : ℤ) * (w : ℤ) * (Y : ℤ) + 1) = (2 * aA : ℤ) := by
      have : (2 * l * X * Y) * (4 * g * w * Y + 1) = 2 * aA := by rw [← hU_def, ← hV_def, hA_eq]
      exact_mod_cast this
    have hBZ : 2 * (X : ℤ) + 1 = (B : ℤ) := by rw [hB_def]; push_cast; ring
    rw [hCZ, hAZ, hBZ] at hs
    have hcast_eq := bridge_DFI_cast_eq (B := B) (C0 := C0) (x := x) (y := y) (by omega : 2 ≤ aA) (by omega : 2 ≤ C0)
    dsimp only at hcast_eq ⊢
    rw [← hcast_eq] at hs
    exact_mod_cast hs
  clear hDFI
  have hC_eq : C0 = Pell.yn haA1 B := bridge_DFI_converse haA_ge (by omega) hBa hx hDFI_nat
  clear hDFI_nat
  -- Step 3: Show J = Pell.yn haUV1 (X + 1)!
  set aUV := 2 * l ^ 2 * X ^ 2 * Y ^ 2 * V with haUV_def
  have haUV1 : 1 < aUV := by
    have hpos : 0 < l ^ 2 * X ^ 2 * Y ^ 2 * V := by positivity
    have h2 : aUV = 2 * (l ^ 2 * X ^ 2 * Y ^ 2 * V) := by rw [haUV_def]; ring
    omega
  have hUV_eq : 2 * aUV = U ^ 2 * V := by rw [haUV_def, hU_def]; ring
  set J0 := X + 1 + k * (U ^ 2 * V - 2) with hJ0_def
  have hJZ : (X : ℤ) + 1 + (k : ℤ) * ((2 * (l : ℤ) * (X : ℤ) * (Y : ℤ)) ^ 2 * (4 * (g : ℤ) * (w : ℤ) * (Y : ℤ)) - 2) = (J0 : ℤ) := by
    have h1 : (2 * (l : ℤ) * (X : ℤ) * (Y : ℤ)) ^ 2 * (4 * (g : ℤ) * (w : ℤ) * (Y : ℤ)) = (U ^ 2 * V : ℤ) := by
      rw [hU_def, hV_def]; push_cast; ring
    rw [h1, hJ0_def]; push_cast; rw [Nat.cast_sub (by rw [← hUV_eq]; omega : 2 ≤ U ^ 2 * V)]; push_cast; ring
  rcases hUVJ with ⟨sJ, hsJ⟩
  have hJ_pell : ((2 * aUV) ^ 2 - 4) * J0 ^ 2 + 4 = sJ ^ 2 := by
    rw [hJZ] at hsJ
    have h1 : (2 * (l : ℤ) * (X : ℤ) * (Y : ℤ)) ^ 4 * (4 * (g : ℤ) * (w : ℤ) * (Y : ℤ)) ^ 2 = ((2 * aUV : ℕ) : ℤ) ^ 2 := by
      rw [hUV_eq, hU_def, hV_def]; push_cast; ring
    rw [h1] at hsJ
    have h4 : 4 ≤ (2 * aUV) ^ 2 := by nlinarith only [haUV1]
    have hZ : (((((2 * aUV) ^ 2 - 4) * J0 ^ 2 + 4 : ℕ) : ℤ)) = (sJ : ℤ) ^ 2 := by
      push_cast; rw [Nat.cast_sub h4]; push_cast; exact hsJ
    exact_mod_cast hZ
  obtain ⟨Ridx, _, hJ_yn⟩ := eq_pell_of_four_sq haUV1 hJ_pell
  have hR_mod : Ridx ≡ X + 1 [MOD U ^ 2 * V - 2] := by
    have h1 : J0 ≡ Ridx [MOD 2 * aUV - 2] := by rw [hJ_yn]; exact yn_modEq_two_a_sub_two haUV1 Ridx
    have h2 : J0 ≡ X + 1 [MOD U ^ 2 * V - 2] := by
      rw [hJ0_def]; simp [Nat.ModEq, Nat.add_mul_mod_self_right]
    rw [hUV_eq] at h1
    exact h1.symm.trans h2
  have hweak0 : 4 * ((C0 : ℤ) - (l : ℤ) * (J0 : ℤ) * (Y : ℤ)) ^ 2 < (J0 : ℤ) ^ 2 := by
    rw [hCZ, hJZ] at hweak; exact hweak
  have hR_eq : Ridx = X + 1 := by
    by_contra hne
    -- Since Ridx ≡ X + 1 [MOD U^2*V - 2] and Ridx ≠ X + 1, we have Ridx ≥ U^2*V - 2 - (X + 1) ≥ 3*X + 1!
    have hR_ge : 3 * X + 1 ≤ Ridx := by
      have hUV_big : 4 * X + 4 ≤ U ^ 2 * V := by
        have h1 : 4 * X + 4 ≤ U := by
          rw [hU_def]
          calc 4 * X + 4 ≤ 2 * 1 * X * 256 := by omega
            _ ≤ 2 * l * X * Y := by gcongr
        have h2 : U ≤ U ^ 2 * V := by
          calc U = U * 1 * 1 := by ring
            _ ≤ U * U * V := by gcongr; omega; omega
            _ = U ^ 2 * V := by ring
        omega
      by_cases hlt : Ridx < X + 1
      · have hdvd : U ^ 2 * V - 2 ∣ X + 1 - Ridx := (Nat.modEq_iff_dvd' (le_of_lt hlt)).mp hR_mod
        have hpos : 0 < X + 1 - Ridx := by omega
        have hle := Nat.le_of_dvd hpos hdvd
        omega
      · have hdvd : U ^ 2 * V - 2 ∣ Ridx - (X + 1) := (Nat.modEq_iff_dvd' (by omega)).mp hR_mod.symm
        have hpos : 0 < Ridx - (X + 1) := by omega
        have hle := Nat.le_of_dvd hpos hdvd
        omega
    -- Then J0 = yn haUV1 Ridx ≥ (U^2*V - 1)^(3*X), while C0 = yn haA1 (2*X+1) ≤ (U*(V+1))^(2*X)
    have hJ_lo : (U ^ 2 * V - 1) ^ (3 * X) ≤ J0 := by
      rw [hJ_yn]
      have h1 := (Pell.strictMono_y haUV1).monotone hR_ge
      have h2 := (yn_growth haUV1 (3 * X)).1
      rw [hUV_eq] at h2
      exact h2.trans h1
    have hC_hi : C0 ≤ (U * (V + 1)) ^ (2 * X) := by
      rw [hC_eq, hB_def]
      have h2 := (yn_growth haA1 (2 * X)).2
      rwa [hA_eq] at h2
    -- Show 2 * C0 < J0!
    -- Note U*(V+1) ≤ U * (U^2*V - 1)? Wait: U*(V+1) ≤ U * (2*V) and 2*V ≤ U^2*V - 1, wait:
    -- Better: (U*(V+1))^(2X) = U^(2X) * (V+1)^(2X) ≤ U^(2X) * (U^2*V - 1)^(2X)
    -- and 2 * U^(2X) < (U^2*V - 1)^X (since 2*U^2 < U^2*V - 1 and X ≥ 3)!
    have h2C_lt_J : 2 * C0 < J0 := by
      have hU2_ge : 2 ≤ U ^ 2 := by nlinarith only [hU_ge]
      have hV1 : V + 1 ≤ U ^ 2 * V - 1 := by
        have h3 : 2 * V ≤ U ^ 2 * V := Nat.mul_le_mul_right V hU2_ge
        omega
      have h2U2 : 2 * U ^ 2 < U ^ 2 * V - 1 := by
        have h3 : U ^ 2 * 1024 ≤ U ^ 2 * V := Nat.mul_le_mul_left (U ^ 2) hV_ge
        omega
      have hpow1 : (V + 1) ^ (2 * X) ≤ (U ^ 2 * V - 1) ^ (2 * X) := Nat.pow_le_pow_left hV1 _
      have hpow2 : 2 * U ^ (2 * X) < (U ^ 2 * V - 1) ^ X := by
        have h2X : 2 ≤ 2 ^ X := Nat.le_self_pow (by omega) 2
        calc 2 * U ^ (2 * X) ≤ 2 ^ X * (U ^ 2) ^ X := by rw [← pow_mul]; exact Nat.mul_le_mul_right _ h2X
          _ = (2 * U ^ 2) ^ X := (mul_pow 2 (U ^ 2) X).symm
          _ < (U ^ 2 * V - 1) ^ X := Nat.pow_lt_pow_left h2U2 (by omega)
      calc 2 * C0 ≤ 2 * (U * (V + 1)) ^ (2 * X) := Nat.mul_le_mul_left 2 hC_hi
        _ = (2 * U ^ (2 * X)) * (V + 1) ^ (2 * X) := by rw [mul_pow]; ring
        _ < (U ^ 2 * V - 1) ^ X * (U ^ 2 * V - 1) ^ (2 * X) :=
            Nat.mul_lt_mul_of_lt_of_le' hpow2 hpow1 (pow_pos (by omega) _)
        _ = (U ^ 2 * V - 1) ^ (3 * X) := by rw [← pow_add]; congr 1; omega
        _ ≤ J0 := hJ_lo
    -- But hweak0 implies |2*C0 - 2*l*J0*Y| < J0, so 2*l*Y*J0 < 2*C0 + J0 < 2*J0, contradicting l*Y ≥ 256!
    have hJ0_pos : 0 < J0 := by omega
    have h2lY : 2 * l * Y ≥ 512 := by nlinarith only [hl, hY256]
    have habs : |2 * (C0 : ℤ) - 2 * (l : ℤ) * (J0 : ℤ) * (Y : ℤ)| < (J0 : ℤ) := by
      have hsq : (2 * (C0 : ℤ) - 2 * (l : ℤ) * (J0 : ℤ) * (Y : ℤ)) ^ 2 < (J0 : ℤ) ^ 2 := by
        linarith only [hweak0]
      nlinarith only [hsq, sq_abs (2 * (C0 : ℤ) - 2 * (l : ℤ) * (J0 : ℤ) * (Y : ℤ)),
        abs_nonneg (2 * (C0 : ℤ) - 2 * (l : ℤ) * (J0 : ℤ) * (Y : ℤ))]
    rw [abs_lt] at habs
    have h2lYZ : (512 : ℤ) ≤ 2 * (l : ℤ) * (Y : ℤ) := by exact_mod_cast h2lY
    have hJ0Z : (0 : ℤ) < J0 := by exact_mod_cast hJ0_pos
    have h2CZ : 2 * (C0 : ℤ) < (J0 : ℤ) := by exact_mod_cast h2C_lt_J
    have hlt : 2 * (l : ℤ) * (Y : ℤ) * (J0 : ℤ) < 2 * (J0 : ℤ) := by linarith only [habs.1, h2CZ]
    nlinarith only [hlt, h2lYZ, hJ0Z]
  rw [hR_eq] at hJ_yn
  -- Step 4: Since V > 0, C0 / J0 ≥ V^X, hence l*Y ≥ V^X, hence 2*aA ≥ max((b*w)^4, 2^(4*B))!
  have hC_ge_J_VX : J0 * V ^ X ≤ C0 := by
    have hC_lo : (U * V) ^ (2 * X) ≤ C0 := by
      rw [hC_eq, hB_def]
      have h1 := (yn_growth haA1 (2 * X)).1
      rw [hA_eq] at h1
      have hUV : U * V ≤ U * (V + 1) - 1 := by
        have : U * (V + 1) = U * V + U := by ring
        omega
      exact (Nat.pow_le_pow_left hUV _).trans h1
    have hJ_hi : J0 ≤ (U ^ 2 * V) ^ X := by
      rw [hJ_yn]
      have h1 := (yn_growth haUV1 X).2
      rwa [hUV_eq] at h1
    calc J0 * V ^ X ≤ (U ^ 2 * V) ^ X * V ^ X := Nat.mul_le_mul_right _ hJ_hi
      _ = (U * V) ^ (2 * X) := by
          rw [mul_pow (U ^ 2) V X, ← pow_mul U 2 X, mul_assoc, ← pow_add V X X, ← two_mul, ← mul_pow U V (2 * X)]
      _ ≤ C0 := hC_lo
  have hlY_ge_VX : V ^ X ≤ l * Y := by
    have hJ0_pos : (0 : ℤ) < J0 := by
      rw [hJ_yn]; have := Pell.yn_ge_n haUV1 (X + 1); exact_mod_cast (by omega : 0 < Pell.yn haUV1 (X + 1))
    have habs : |2 * (C0 : ℤ) - 2 * (l : ℤ) * (J0 : ℤ) * (Y : ℤ)| < (J0 : ℤ) := by
      have hsq : (2 * (C0 : ℤ) - 2 * (l : ℤ) * (J0 : ℤ) * (Y : ℤ)) ^ 2 < (J0 : ℤ) ^ 2 := by
        linarith only [hweak0]
      nlinarith only [hsq, sq_abs (2 * (C0 : ℤ) - 2 * (l : ℤ) * (J0 : ℤ) * (Y : ℤ)),
        abs_nonneg (2 * (C0 : ℤ) - 2 * (l : ℤ) * (J0 : ℤ) * (Y : ℤ))]
    rw [abs_lt] at habs
    have h1 : 2 * ((J0 : ℤ) * ((V ^ X : ℕ) : ℤ)) ≤ 2 * (C0 : ℤ) := by exact_mod_cast Nat.mul_le_mul_left 2 hC_ge_J_VX
    have h2 : (J0 : ℤ) * (2 * ((V ^ X : ℕ) : ℤ) - 2 * ((l * Y : ℕ) : ℤ) - 1) < 0 := by
      have hcast : ((l * Y : ℕ) : ℤ) = (l : ℤ) * (Y : ℤ) := by push_cast; rfl
      rw [hcast]
      linarith only [habs.2, h1]
    have h3 : 2 * ((V ^ X : ℕ) : ℤ) - 2 * ((l * Y : ℕ) : ℤ) - 1 < 0 := by nlinarith only [h2, hJ0_pos]
    omega
  have hA_ge_VX1 : V ^ (X + 1) ≤ 2 * aA := by
    rw [hA_eq, hU_def]
    calc V ^ (X + 1) = V ^ X * V := pow_succ V X
      _ ≤ (l * Y) * V := Nat.mul_le_mul_right V hlY_ge_VX
      _ ≤ (l * Y) * (2 * X * (V + 1)) := Nat.mul_le_mul_left (l * Y) (by
          have h2X : 1 ≤ 2 * X := by omega
          calc V ≤ V + 1 := Nat.le_succ V
            _ = 1 * (V + 1) := (one_mul _).symm
            _ ≤ 2 * X * (V + 1) := Nat.mul_le_mul_right _ h2X)
      _ = 2 * l * X * Y * (V + 1) := by ring
  have hbw_le_V : b * w ≤ V := by
    rw [hV_def]
    calc b * w = 1 * 1 * w * b := by ring
      _ ≤ 4 * g * w * Y := by gcongr; omega
  have hWa : (b * w) ^ 4 ≤ 2 * aA := by
    calc (b * w) ^ 4 ≤ V ^ 4 := Nat.pow_le_pow_left hbw_le_V 4
      _ ≤ V ^ (X + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ 2 * aA := hA_ge_VX1
  have hBa_pow : 2 ^ (4 * B) ≤ 2 * aA := by
    have hV10 : 2 ^ 10 ≤ V := by norm_num; omega
    calc 2 ^ (4 * B) ≤ 2 ^ (10 * (X + 1)) := Nat.pow_le_pow_right (by omega) (by rw [hB_def]; omega)
      _ = (2 ^ 10) ^ (X + 1) := pow_mul 2 10 (X + 1)
      _ ≤ V ^ (X + 1) := Nat.pow_le_pow_left hV10 _
      _ ≤ 2 * aA := hA_ge_VX1
  have hdiv_clean : (4 * (aA : ℤ) - 5) ∣ (3 * ((b * w : ℕ) : ℤ) * (Pell.yn haA1 B : ℤ) - 2 * (((b * w : ℕ) : ℤ) ^ 2 - 1)) := by
    have hAZ : (2 * (l : ℤ) * (X : ℤ) * (Y : ℤ)) * (4 * (g : ℤ) * (w : ℤ) * (Y : ℤ) + 1) = (2 * aA : ℤ) := by
      have : (2 * l * X * Y) * (4 * g * w * Y + 1) = 2 * aA := by rw [← hU_def, ← hV_def, hA_eq]
      exact_mod_cast this
    rw [hCZ, hC_eq, hAZ] at hdiv
    convert hdiv using 1
    · ring
    · push_cast; ring
  have hbw_pow : b * w = 2 ^ B :=
    lucas_exp_congruence_converse haA1 (by omega) (Nat.pos_of_ne_zero hbw_ne) hWa hBa_pow hdiv_clean
  -- Deduce b is a power of 2!
  have hb_pow : ∃ kb : ℕ, b = 2 ^ kb := by
    have hdvd : b ∣ 2 ^ B := ⟨w, hbw_pow.symm⟩
    obtain ⟨kb, _, hkb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    exact ⟨kb, hkb⟩
  -- Step 5: Deduce intPart = l * Y, hence Y ∣ (2 * X).choose X!
  have hV_ge_8pow : 8 * 2 ^ (2 * X) ≤ V := by
    have h2B : 2 ^ B = 2 * 2 ^ (2 * X) := by rw [hB_def, pow_succ']
    have h1 : 4 * (b * w) ≤ V := by
      rw [hV_def]
      calc 4 * (b * w) = 4 * 1 * w * b := by ring
        _ ≤ 4 * g * w * Y := by gcongr
    rw [hbw_pow, h2B] at h1
    omega
  have hYV : Y ∣ V := ⟨4 * g * w, by rw [hV_def]; ring⟩
  exact ⟨hb_pow, bridge_converse_step5 hX3 (by omega) hl hV_ge hU_def hYV haA1 haUV1 hA_eq hUV_eq
    (by rw [← hB_def]; exact hC_eq) hJ_yn hweak0 hlY_ge_VX hV_ge_8pow⟩

end MO116779

-- ============================================================================
-- Module 4: RelCombine
-- ============================================================================

namespace MO116779

/-!
# Module 4: Matiyasevich–Robinson Relation-Combining Theorem (`q = 3`)

Constructs the explicit 7-variable integer polynomial `M3Poly : MvPolynomial (Fin 7) ℤ`
in `(A1, A2, A3, S, T, R, n)` and proves that whenever `S ≠ 0`:
`(∃ a1 a2 a3 : ℕ, A1 = a1^2 ∧ A2 = a2^2 ∧ A3 = a3^2) ∧ S ∣ T ∧ 0 < R ↔ ∃ n : ℕ, eval M3Poly = 0`.
-/

/-! ## Section 1: Elementary Linear Independence of at Most 3 Square Roots over `ℚ` -/

lemma nat_eq_sq_mul_squarefree (m : ℕ) (hm : 1 ≤ m) :
    ∃ s d : ℕ, 1 ≤ s ∧ 1 ≤ d ∧ Squarefree d ∧ m = s ^ 2 * d := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hsq : Squarefree m
    · exact ⟨1, m, le_rfl, hm, hsq, by ring⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hsq
      push Not at hsq
      rcases hsq with ⟨p, hp, hp2⟩
      rcases hp2 with ⟨k, hk⟩
      have hp2_pos : 2 ≤ p * p := by have := hp.two_le; nlinarith
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hk
        omega
      have hk_lt : k < m := by nlinarith
      obtain ⟨s, d, hs, hd, hdsq, hkeq⟩ := ih k hk_lt hk_pos
      refine ⟨p * s, d, by have := hp.two_le; nlinarith, hd, hdsq, ?_⟩
      rw [hk, hkeq]; ring

lemma int_eq_sign_sq_mul_squarefree (A : ℤ) (hA : A ≠ 0) :
    ∃ s d : ℕ, 1 ≤ s ∧ 1 ≤ d ∧ Squarefree d ∧ (A = (s : ℤ) ^ 2 * (d : ℤ) ∨ A = -((s : ℤ) ^ 2 * (d : ℤ))) := by
  have hpos : 1 ≤ A.natAbs := Int.natAbs_pos.mpr hA
  obtain ⟨s, d, hs, hd, hdsq, heq⟩ := nat_eq_sq_mul_squarefree A.natAbs hpos
  refine ⟨s, d, hs, hd, hdsq, ?_⟩
  rcases Int.natAbs_eq A with h1 | h2
  · left; rw [h1, heq]; push_cast; rfl
  · right; rw [h2, heq]; push_cast; rfl

lemma rat_sq_ne_squarefree {d : ℕ} (hd2 : 2 ≤ d) (hdsq : Squarefree d) (q : ℚ) :
    q ^ 2 ≠ (d : ℚ) := by
  intro hq
  have hnum : (q.num : ℤ) ^ 2 = (d : ℤ) * (q.den : ℤ) ^ 2 := by
    have hq_eq : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
    have hden_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
    have h1 : ((q.num : ℚ) / (q.den : ℚ)) ^ 2 = (d : ℚ) := by rw [hq_eq]; exact hq
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hden_ne)] at h1
    exact_mod_cast h1
  have hnat : q.num.natAbs ^ 2 = d * q.den ^ 2 := by
    have h1 : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = ((d * q.den ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [sq_abs]; exact hnum
    exact_mod_cast h1
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
  have hp_num2 : p ∣ q.num.natAbs ^ 2 := by
    rw [hnat]; exact dvd_mul_of_dvd_left hpd _
  have hp_num : p ∣ q.num.natAbs := hp.dvd_of_dvd_pow hp_num2
  rcases hp_num with ⟨a, ha⟩
  rcases hpd with ⟨b, hb⟩
  have hp_not_b : ¬ p ∣ b := by
    intro hpb
    have hp2 : p * p ∣ d := by
      rcases hpb with ⟨c, rfl⟩
      exact ⟨c, by rw [hb]; ring⟩
    exact hp.not_isUnit (hdsq p hp2)
  have hcancel : p * a ^ 2 = b * q.den ^ 2 := by
    have h1 : p * (p * a ^ 2) = p * (b * q.den ^ 2) := by
      calc p * (p * a ^ 2) = (p * a) ^ 2 := by ring
        _ = q.num.natAbs ^ 2 := by rw [ha]
        _ = d * q.den ^ 2 := hnat
        _ = (p * b) * q.den ^ 2 := by rw [hb]
        _ = p * (b * q.den ^ 2) := by ring
    exact Nat.eq_of_mul_eq_mul_left hp.pos h1
  have hp_den2 : p ∣ b * q.den ^ 2 := ⟨a ^ 2, hcancel.symm⟩
  have hp_den : p ∣ q.den := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hp_den2).resolve_left hp_not_b)
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hp1 : p ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd (by rw [ha]; exact dvd_mul_right p a) hp_den
  exact hp.not_dvd_one hp1

lemma sqrt_irrational {d : ℕ} (hd2 : 2 ≤ d) (hdsq : Squarefree d) {q0 q1 : ℚ}
    (h : (q0 : ℝ) + (q1 : ℝ) * Real.sqrt (d : ℝ) = 0) : q0 = 0 ∧ q1 = 0 := by
  by_cases hq1 : q1 = 0
  · subst hq1
    simp only [Rat.cast_zero, zero_mul, add_zero] at h
    exact ⟨Rat.cast_eq_zero.mp h, rfl⟩
  · exfalso
    have hsq : ((-q0 / q1 : ℚ) : ℝ) ^ 2 = (d : ℝ) := by
      have h1 : Real.sqrt (d : ℝ) = ((-q0 / q1 : ℚ) : ℝ) := by
        push_cast
        have hq1R : (q1 : ℝ) ≠ 0 := by exact_mod_cast hq1
        field_simp [hq1R]
        linarith
      rw [← h1, Real.sq_sqrt (by positivity)]
    have hsqQ : (-q0 / q1) ^ 2 = (d : ℚ) := by exact_mod_cast hsq
    exact rat_sq_ne_squarefree hd2 hdsq (-q0 / q1) hsqQ

lemma squarefree_mul_part {d1 d2 : ℕ} (h1 : 1 ≤ d1) (h2 : 1 ≤ d2)
    (hs1 : Squarefree d1) (hs2 : Squarefree d2) (hne : d1 ≠ d2) :
    ∃ g d12 : ℕ, 1 ≤ g ∧ 2 ≤ d12 ∧ Squarefree d12 ∧ d1 * d2 = g ^ 2 * d12 := by
  obtain ⟨g, d12, hg, hd12, hdsq, heq⟩ := nat_eq_sq_mul_squarefree (d1 * d2) (by nlinarith)
  refine ⟨g, d12, hg, ?_, hdsq, heq⟩
  by_contra hlt
  have hd1 : d12 = 1 := by omega
  rw [hd1, mul_one] at heq
  -- If d1 * d2 = g^2 and both d1, d2 are squarefree, then d1 = d2!
  have hdvd : d1 ∣ d2 ∧ d2 ∣ d1 := by
    have h12 : ∀ a b : ℕ, Squarefree a → a * b = g ^ 2 → a ∣ b := by
      intro a b hsa hab
      by_contra hndvd
      -- There is a prime p dividing a that does not divide b
      -- Wait: since a is squarefree, every prime p | a has v_p(a) = 1.
      -- Since a * b = g^2, p | a | g^2 => p | g => p^2 | a * b.
      -- Since p^2 ∤ a (as a is squarefree), p | b!
      -- Thus every prime dividing a divides b, and since a is squarefree, a | b!
      have hprime : ∀ p : ℕ, Nat.Prime p → p ∣ a → p ∣ b := by
        intro p hp hpa
        have hpg2 : p ∣ g ^ 2 := by rw [← hab]; exact dvd_mul_of_dvd_left hpa b
        have hpg : p ∣ g := hp.dvd_of_dvd_pow hpg2
        rcases hpg with ⟨c, hc⟩
        rcases hpa with ⟨a', ha'⟩
        have hp_not_a' : ¬ p ∣ a' := by
          intro hpa'
          rcases hpa' with ⟨a'', rfl⟩
          exact hp.not_isUnit (hsa p ⟨a'', by rw [ha']; ring⟩)
        have h2 : p * (a' * b) = p * (p * c ^ 2) := by
          calc p * (a' * b) = (p * a') * b := by ring
            _ = a * b := by rw [ha']
            _ = (p * c) ^ 2 := by rw [hab, hc]
            _ = p * (p * c ^ 2) := by ring
        have h3 : a' * b = p * c ^ 2 := Nat.eq_of_mul_eq_mul_left hp.pos h2
        exact (hp.dvd_mul.mp ⟨c ^ 2, h3⟩).resolve_left hp_not_a'
      -- Now induct on a to show Squarefree a ∧ (∀ p prime, p | a → p | b) → a | b
      have hdiv_all : ∀ m : ℕ, 1 ≤ m → Squarefree m → (∀ p, Nat.Prime p → p ∣ m → p ∣ b) → m ∣ b := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ih =>
          intro hm1 hmsq hall
          by_cases hm : m = 1
          · rw [hm]; exact one_dvd b
          · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd hm
            rcases hpm with ⟨k, rfl⟩
            have hk_pos : 1 ≤ k := by
              by_contra h0
              have hk0 : k = 0 := by omega
              rw [hk0, mul_zero] at hm1
              omega
            have hksq : Squarefree k := hmsq.squarefree_of_dvd (dvd_mul_left k p)
            have hp_not_k : ¬ p ∣ k := by
              intro hpk; rcases hpk with ⟨r, rfl⟩
              exact hp.not_isUnit (hmsq p ⟨r, by ring⟩)
            have hcop : Nat.Coprime p k := hp.coprime_iff_not_dvd.mpr hp_not_k
            have hpb : p ∣ b := hall p hp (dvd_mul_right p k)
            have hkb : k ∣ b := ih k (by have := hp.two_le; nlinarith) hk_pos hksq
              (fun q hq hqk => hall q hq (dvd_mul_of_dvd_right hqk p))
            exact hcop.mul_dvd_of_dvd_of_dvd hpb hkb
      have ha_pos : 1 ≤ a := by
        by_contra h0
        have ha0 : a = 0 := by omega
        rw [ha0] at hsa
        exact (by simp : ¬ Squarefree (0 : ℕ)) hsa
      exact hndvd (hdiv_all a ha_pos hsa hprime)
    exact ⟨h12 d1 d2 hs1 heq, h12 d2 d1 hs2 (by rw [mul_comm]; exact heq)⟩
  exact hne (Nat.dvd_antisymm hdvd.1 hdvd.2)

lemma sqrt_linIndep_two {d1 d2 : ℕ} (h1 : 2 ≤ d1) (h2 : 2 ≤ d2)
    (hs1 : Squarefree d1) (hs2 : Squarefree d2) (hne : d1 ≠ d2)
    {q0 q1 q2 : ℚ}
    (h : (q0 : ℝ) + (q1 : ℝ) * Real.sqrt (d1 : ℝ) + (q2 : ℝ) * Real.sqrt (d2 : ℝ) = 0) :
    q0 = 0 ∧ q1 = 0 ∧ q2 = 0 := by
  obtain ⟨g, d12, hg, hd12, hdsq12, heq⟩ := squarefree_mul_part (by omega) (by omega) hs1 hs2 hne
  have hsq : ((q1 ^ 2 * d1 + q2 ^ 2 * d2 - q0 ^ 2 : ℚ) : ℝ) +
      ((2 * q1 * q2 * g : ℚ) : ℝ) * Real.sqrt (d12 : ℝ) = 0 := by
    have hmove : (q1 : ℝ) * Real.sqrt (d1 : ℝ) + (q2 : ℝ) * Real.sqrt (d2 : ℝ) = -(q0 : ℝ) := by linarith
    have hsq1 := congrArg (· ^ 2) hmove
    have hrt : Real.sqrt (d1 : ℝ) * Real.sqrt (d2 : ℝ) = (g : ℝ) * Real.sqrt (d12 : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      have hcast : ((d1 : ℝ) * (d2 : ℝ)) = (g : ℝ) ^ 2 * (d12 : ℝ) := by exact_mod_cast heq
      rw [hcast, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hd1sq : Real.sqrt (d1 : ℝ) ^ 2 = (d1 : ℝ) := Real.sq_sqrt (by positivity)
    have hd2sq : Real.sqrt (d2 : ℝ) ^ 2 = (d2 : ℝ) := Real.sq_sqrt (by positivity)
    have hexp : ((q1 : ℝ) * Real.sqrt (d1 : ℝ) + (q2 : ℝ) * Real.sqrt (d2 : ℝ)) ^ 2 =
        (q1 : ℝ) ^ 2 * Real.sqrt (d1 : ℝ) ^ 2 + (q2 : ℝ) ^ 2 * Real.sqrt (d2 : ℝ) ^ 2 +
        2 * (q1 : ℝ) * (q2 : ℝ) * (Real.sqrt (d1 : ℝ) * Real.sqrt (d2 : ℝ)) := by ring
    rw [hd1sq, hd2sq, hrt] at hexp
    push_cast
    linarith [hsq1, hexp]
  have hprod0 := (sqrt_irrational hd12 hdsq12 hsq).2
  have hg_ne : (g : ℚ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
  have hq12 : q1 = 0 ∨ q2 = 0 := by
    have : q1 * q2 = 0 := by
      rcases mul_eq_zero.mp hprod0 with h12 | hg0
      · rcases mul_eq_zero.mp h12 with h2q1 | hq2
        · rcases mul_eq_zero.mp h2q1 with h20 | hq1
          · norm_num at h20
          · rw [hq1, zero_mul]
        · rw [hq2, mul_zero]
      · exact (hg_ne hg0).elim
    exact mul_eq_zero.mp this
  rcases hq12 with rfl | rfl
  · simp only [Rat.cast_zero, zero_mul, add_zero] at h
    obtain ⟨h0, h2'⟩ := sqrt_irrational h2 hs2 h
    exact ⟨h0, rfl, h2'⟩
  · simp only [Rat.cast_zero, zero_mul, add_zero] at h
    obtain ⟨h0, h1'⟩ := sqrt_irrational h1 hs1 h
    exact ⟨h0, h1', rfl⟩

lemma sqrt_linIndep_three {d1 d2 d3 : ℕ} (h1 : 2 ≤ d1) (h2 : 2 ≤ d2) (h3 : 2 ≤ d3)
    (hs1 : Squarefree d1) (hs2 : Squarefree d2) (hs3 : Squarefree d3)
    (h12 : d1 ≠ d2) (h13 : d1 ≠ d3) (h23 : d2 ≠ d3)
    {q0 q1 q2 q3 : ℚ}
    (h : (q0 : ℝ) + (q1 : ℝ) * Real.sqrt (d1 : ℝ) + (q2 : ℝ) * Real.sqrt (d2 : ℝ) +
      (q3 : ℝ) * Real.sqrt (d3 : ℝ) = 0) :
    q0 = 0 ∧ q1 = 0 ∧ q2 = 0 ∧ q3 = 0 := by
  by_cases hq1 : q1 = 0
  · subst hq1; simp only [Rat.cast_zero, zero_mul, add_zero] at h
    obtain ⟨a, b, c⟩ := sqrt_linIndep_two h2 h3 hs2 hs3 h23 h; exact ⟨a, rfl, b, c⟩
  by_cases hq2 : q2 = 0
  · subst hq2; simp only [Rat.cast_zero, zero_mul, add_zero] at h
    obtain ⟨a, b, c⟩ := sqrt_linIndep_two h1 h3 hs1 hs3 h13 h; exact ⟨a, b, rfl, c⟩
  by_cases hq3 : q3 = 0
  · subst hq3; simp only [Rat.cast_zero, zero_mul, add_zero] at h
    obtain ⟨a, b, c⟩ := sqrt_linIndep_two h1 h2 hs1 hs2 h12 h; exact ⟨a, b, c, rfl⟩
  exfalso
  obtain ⟨g, d23, hg, hd23, hdsq23, heq23⟩ := squarefree_mul_part (by omega) (by omega) hs2 hs3 h23
  -- Square (q0 + q1 √d1) = -(q2 √d2 + q3 √d3)
  have hsqA : ((q0 ^ 2 + q1 ^ 2 * d1 - q2 ^ 2 * d2 - q3 ^ 2 * d3 : ℚ) : ℝ) +
      ((2 * q0 * q1 : ℚ) : ℝ) * Real.sqrt (d1 : ℝ) +
      ((-2 * q2 * q3 * g : ℚ) : ℝ) * Real.sqrt (d23 : ℝ) = 0 := by
    have hmove : (q0 : ℝ) + (q1 : ℝ) * Real.sqrt (d1 : ℝ) =
        -((q2 : ℝ) * Real.sqrt (d2 : ℝ) + (q3 : ℝ) * Real.sqrt (d3 : ℝ)) := by linarith
    have hsq1 := congrArg (· ^ 2) hmove
    have hrt : Real.sqrt (d2 : ℝ) * Real.sqrt (d3 : ℝ) = (g : ℝ) * Real.sqrt (d23 : ℝ) := by
      rw [← Real.sqrt_mul (by positivity)]
      have hcast : ((d2 : ℝ) * (d3 : ℝ)) = (g : ℝ) ^ 2 * (d23 : ℝ) := by exact_mod_cast heq23
      rw [hcast, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hd1sq : Real.sqrt (d1 : ℝ) ^ 2 = (d1 : ℝ) := Real.sq_sqrt (by positivity)
    have hd2sq : Real.sqrt (d2 : ℝ) ^ 2 = (d2 : ℝ) := Real.sq_sqrt (by positivity)
    have hd3sq : Real.sqrt (d3 : ℝ) ^ 2 = (d3 : ℝ) := Real.sq_sqrt (by positivity)
    have hexp1 : ((q0 : ℝ) + (q1 : ℝ) * Real.sqrt (d1 : ℝ)) ^ 2 =
        (q0 : ℝ) ^ 2 + (q1 : ℝ) ^ 2 * Real.sqrt (d1 : ℝ) ^ 2 + 2 * (q0 : ℝ) * (q1 : ℝ) * Real.sqrt (d1 : ℝ) := by ring
    have hexp2 : (-((q2 : ℝ) * Real.sqrt (d2 : ℝ) + (q3 : ℝ) * Real.sqrt (d3 : ℝ))) ^ 2 =
        (q2 : ℝ) ^ 2 * Real.sqrt (d2 : ℝ) ^ 2 + (q3 : ℝ) ^ 2 * Real.sqrt (d3 : ℝ) ^ 2 +
        2 * (q2 : ℝ) * (q3 : ℝ) * (Real.sqrt (d2 : ℝ) * Real.sqrt (d3 : ℝ)) := by ring
    rw [hd1sq] at hexp1
    rw [hd2sq, hd3sq, hrt] at hexp2
    push_cast
    linarith [hsq1, hexp1, hexp2]
  by_cases hd1_eq : d1 = d23
  · -- Then d2 * d3 = g^2 * d1; also compute d1 * d3 = g'^2 * d2!
    subst hd1_eq
    have hcombA : ((q0 ^ 2 + q1 ^ 2 * d1 - q2 ^ 2 * d2 - q3 ^ 2 * d3 : ℚ) : ℝ) +
        ((2 * q0 * q1 - 2 * q2 * q3 * g : ℚ) : ℝ) * Real.sqrt (d1 : ℝ) = 0 := by
      push_cast at hsqA ⊢; linarith
    have hrelA : q0 * q1 = q2 * q3 * g := by
      have h0 := (sqrt_irrational h1 hs1 hcombA).2
      linarith
    obtain ⟨g', d13, hg', hd13, hdsq13, heq13⟩ := squarefree_mul_part (by omega) (by omega) hs1 hs3 h13
    have hsqB : ((q0 ^ 2 + q2 ^ 2 * d2 - q1 ^ 2 * d1 - q3 ^ 2 * d3 : ℚ) : ℝ) +
        ((2 * q0 * q2 : ℚ) : ℝ) * Real.sqrt (d2 : ℝ) +
        ((-2 * q1 * q3 * g' : ℚ) : ℝ) * Real.sqrt (d13 : ℝ) = 0 := by
      have hmove : (q0 : ℝ) + (q2 : ℝ) * Real.sqrt (d2 : ℝ) =
          -((q1 : ℝ) * Real.sqrt (d1 : ℝ) + (q3 : ℝ) * Real.sqrt (d3 : ℝ)) := by linarith
      have hsq1 := congrArg (· ^ 2) hmove
      have hrt : Real.sqrt (d1 : ℝ) * Real.sqrt (d3 : ℝ) = (g' : ℝ) * Real.sqrt (d13 : ℝ) := by
        rw [← Real.sqrt_mul (by positivity)]
        have hcast : ((d1 : ℝ) * (d3 : ℝ)) = (g' : ℝ) ^ 2 * (d13 : ℝ) := by exact_mod_cast heq13
        rw [hcast, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      have hd1sq : Real.sqrt (d1 : ℝ) ^ 2 = (d1 : ℝ) := Real.sq_sqrt (by positivity)
      have hd2sq : Real.sqrt (d2 : ℝ) ^ 2 = (d2 : ℝ) := Real.sq_sqrt (by positivity)
      have hd3sq : Real.sqrt (d3 : ℝ) ^ 2 = (d3 : ℝ) := Real.sq_sqrt (by positivity)
      have hexp1 : ((q0 : ℝ) + (q2 : ℝ) * Real.sqrt (d2 : ℝ)) ^ 2 =
          (q0 : ℝ) ^ 2 + (q2 : ℝ) ^ 2 * Real.sqrt (d2 : ℝ) ^ 2 + 2 * (q0 : ℝ) * (q2 : ℝ) * Real.sqrt (d2 : ℝ) := by ring
      have hexp2 : (-((q1 : ℝ) * Real.sqrt (d1 : ℝ) + (q3 : ℝ) * Real.sqrt (d3 : ℝ))) ^ 2 =
          (q1 : ℝ) ^ 2 * Real.sqrt (d1 : ℝ) ^ 2 + (q3 : ℝ) ^ 2 * Real.sqrt (d3 : ℝ) ^ 2 +
          2 * (q1 : ℝ) * (q3 : ℝ) * (Real.sqrt (d1 : ℝ) * Real.sqrt (d3 : ℝ)) := by ring
      rw [hd2sq] at hexp1
      rw [hd1sq, hd3sq, hrt] at hexp2
      push_cast
      linarith [hsq1, hexp1, hexp2]
    by_cases hd2_eq : d2 = d13
    · subst hd2_eq
      have hcombB : ((q0 ^ 2 + q2 ^ 2 * d2 - q1 ^ 2 * d1 - q3 ^ 2 * d3 : ℚ) : ℝ) +
          ((2 * q0 * q2 - 2 * q1 * q3 * g' : ℚ) : ℝ) * Real.sqrt (d2 : ℝ) = 0 := by
        push_cast at hsqB ⊢; linarith
      have hrelB : q0 * q2 = q1 * q3 * g' := by
        have h0 := (sqrt_irrational h2 hs2 hcombB).2
        linarith
      -- Multiply d2 * d3 = g^2 * d1 and d1 * d3 = g'^2 * d2 to get g * g' = d3
      have hgg' : g * g' = d3 := by
        have hmul : (d1 * d2) * d3 ^ 2 = (d1 * d2) * (g * g') ^ 2 := by
          calc (d1 * d2) * d3 ^ 2 = (d2 * d3) * (d1 * d3) := by ring
            _ = (g ^ 2 * d1) * (g' ^ 2 * d2) := by rw [heq23, heq13]
            _ = (d1 * d2) * (g * g') ^ 2 := by ring
        have hsq_eq : d3 ^ 2 = (g * g') ^ 2 := Nat.eq_of_mul_eq_mul_left (by nlinarith) hmul
        exact (Nat.pow_left_injective (by norm_num : 2 ≠ 0) hsq_eq).symm
      -- Multiply hrelA and hrelB: q0^2 * (q1 * q2) = (q1 * q2) * q3^2 * (g * g')
      have hq0_sq : (q0 / q3) ^ 2 = (d3 : ℚ) := by
        have hmul : (q0 * q1) * (q0 * q2) = (q2 * q3 * g) * (q1 * q3 * g') := by
          rw [hrelA, hrelB]
        have hq12_ne : q1 * q2 ≠ 0 := mul_ne_zero hq1 hq2
        have h1 : q0 ^ 2 = q3 ^ 2 * (g * g' : ℚ) := by
          have : q1 * q2 * q0 ^ 2 = q1 * q2 * (q3 ^ 2 * (g * g' : ℚ)) := by linarith
          exact mul_left_cancel₀ hq12_ne this
        have hgg'Q : (g : ℚ) * (g' : ℚ) = (d3 : ℚ) := by exact_mod_cast hgg'
        rw [hgg'Q] at h1
        rw [div_pow, h1, mul_div_cancel_left₀ _ (pow_ne_zero 2 hq3)]
      exact rat_sq_ne_squarefree h3 hs3 (q0 / q3) hq0_sq
    · have h0 := (sqrt_linIndep_two h2 hd13 hs2 hdsq13 hd2_eq hsqB).2.2
      have hg'_ne : (g' : ℚ) ≠ 0 := by exact_mod_cast (show g' ≠ 0 by omega)
      have hne0 : (-2 * q1 * q3 * g' : ℚ) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hq1) hq3) hg'_ne
      exact hne0 h0
  · have h0 := (sqrt_linIndep_two h1 hd23 hs1 hdsq23 hd1_eq hsqA).2.2
    have hg_ne : (g : ℚ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
    have hne0 : (-2 * q2 * q3 * g : ℚ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hq2) hq3) hg_ne
    exact hne0 h0

/-- Combining up to 3 square roots of positive squarefree integers with `≥ 2` in a rational sum:
if `q0 + u1 √d1 + u2 √d2 + u3 √d3 = 0` with `u_j : ℤ` and `d_j ≥ 1` squarefree (where `d_j = 1`
absorbs into `q0`), and any equal `d_j ≥ 2` terms have non-cancelling sum, then all `d_j ≥ 2`
terms have `u_j = 0`. Specialized directly to our balanced base-`X` weights `± s_j X^(j-1)`! -/
lemma balanced_base_three_ne_zero {X : ℤ} {a b c : ℤ}
    (ha : |a| < X / 2) (hb : |b| < X / 2) (hc : |c| < X / 2) (hX : 2 ≤ X)
    (heq : a + b * X + c * X ^ 2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hXpos : 0 < X := by omega
  have h2a : 2 * |a| < X := by omega
  have h2b : 2 * |b| < X := by omega
  have h2c : 2 * |c| < X := by omega
  have hc0 : c = 0 := by
    by_contra hne
    have h1 : 1 ≤ |c| := Int.one_le_abs hne
    have hle : |c| * X ^ 2 = |a + b * X| := by
      have h2 : c * X ^ 2 = -(a + b * X) := by linarith
      calc |c| * X ^ 2 = |c| * |X ^ 2| := by rw [abs_of_nonneg (sq_nonneg X)]
        _ = |c * X ^ 2| := (abs_mul c (X ^ 2)).symm
        _ = |-(a + b * X)| := by rw [h2]
        _ = |a + b * X| := abs_neg _
    have htri : |a + b * X| ≤ |a| + |b| * X := by
      calc |a + b * X| ≤ |a| + |b * X| := abs_add_le _ _
        _ = |a| + |b| * |X| := by rw [abs_mul]
        _ = |a| + |b| * X := by rw [abs_of_pos hXpos]
    nlinarith [abs_nonneg a, abs_nonneg b]
  subst hc0
  have heq2 : a + b * X = 0 := by linarith
  have hb0 : b = 0 := by
    by_contra hne
    have h1 : 1 ≤ |b| := Int.one_le_abs hne
    have hle : |b| * X = |a| := by
      have h2 : b * X = -a := by linarith
      calc |b| * X = |b| * |X| := by rw [abs_of_pos hXpos]
        _ = |b * X| := (abs_mul b X).symm
        _ = |-a| := by rw [h2]
        _ = |a| := abs_neg _
    nlinarith [abs_nonneg a]
  subst hb0
  exact ⟨by linarith, rfl, rfl⟩

/-- Helper: given `u1, u2, u3 : ℤ` with `|u_j| < X/2`, `X ≥ 2`, and `d1, d2, d3 ≥ 1` squarefree,
if `q0 + u1 √d1 + u2 X √d2 + u3 X^2 √d3 = 0`, then for each `j`, `d_j ≥ 2 → u_j = 0`. -/
lemma real_sqrt_vanish {X : ℤ} {d1 d2 d3 : ℕ} (hX_ge2 : 2 ≤ X)
    (q0 : ℚ) (u1 u2 u3 : ℤ)
    (hu1 : |u1| < X / 2) (hu2 : |u2| < X / 2) (hu3 : |u3| < X / 2)
    (hs1 : Squarefree d1) (hs2 : Squarefree d2) (hs3 : Squarefree d3)
    (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2) (hd3 : 1 ≤ d3)
    (heq : (q0 : ℝ) + (u1 : ℝ) * Real.sqrt (d1 : ℝ) + ((u2 * X : ℤ) : ℝ) * Real.sqrt (d2 : ℝ) +
      ((u3 * X ^ 2 : ℤ) : ℝ) * Real.sqrt (d3 : ℝ) = 0) :
    (2 ≤ d1 → u1 = 0) ∧ (2 ≤ d2 → u2 = 0) ∧ (2 ≤ d3 → u3 = 0) := by
  let coeffOf (d : ℕ) : ℤ :=
    (if d1 = d then u1 else 0) + (if d2 = d then u2 else 0) * X + (if d3 = d then u3 else 0) * X ^ 2
  have hcoeff_zero : ∀ d : ℕ, coeffOf d = 0 →
      (d1 = d → u1 = 0) ∧ (d2 = d → u2 = 0) ∧ (d3 = d → u3 = 0) := by
    intro d hc0
    have hbal := balanced_base_three_ne_zero
      (a := if d1 = d then u1 else 0) (b := if d2 = d then u2 else 0) (c := if d3 = d then u3 else 0)
      (by split_ifs; exact hu1; simp; omega)
      (by split_ifs; exact hu2; simp; omega)
      (by split_ifs; exact hu3; simp; omega)
      hX_ge2 hc0
    refine ⟨fun h => by simpa [h] using hbal.1, fun h => by simpa [h] using hbal.2.1,
      fun h => by simpa [h] using hbal.2.2⟩
  let q0' : ℚ := q0 + (if d1 = 1 then (u1 : ℚ) else 0) +
    (if d2 = 1 then ((u2 * X : ℤ) : ℚ) else 0) + (if d3 = 1 then ((u3 * X ^ 2 : ℤ) : ℚ) else 0)
  have hsum' : (q0' : ℝ) +
      (if d1 = 1 then (0 : ℝ) else (u1 : ℝ) * Real.sqrt (d1 : ℝ)) +
      (if d2 = 1 then (0 : ℝ) else ((u2 * X : ℤ) : ℝ) * Real.sqrt (d2 : ℝ)) +
      (if d3 = 1 then (0 : ℝ) else ((u3 * X ^ 2 : ℤ) : ℝ) * Real.sqrt (d3 : ℝ)) = 0 := by
    dsimp only [q0']
    split_ifs <;> simp_all <;> linarith
  have hvan : (2 ≤ d1 → coeffOf d1 = 0) ∧ (2 ≤ d2 → coeffOf d2 = 0) ∧ (2 ≤ d3 → coeffOf d3 = 0) := by
    by_cases e1 : d1 = 1 <;> by_cases e2 : d2 = 1 <;> by_cases e3 : d3 = 1
    · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩
    · have h3g : 2 ≤ d3 := by omega
      simp only [e1, e2, e3, ↓reduceIte, add_zero] at hsum'
      have h0 := (sqrt_irrational h3g hs3 (q0 := q0') (q1 := ((u3 * X ^ 2 : ℤ) : ℚ)) (by simpa using hsum')).2
      have hu30 : u3 = 0 := (mul_eq_zero.mp (by exact_mod_cast h0 : u3 * X ^ 2 = 0)).resolve_right (pow_ne_zero 2 (by omega))
      refine ⟨fun h => by omega, fun h => by omega, fun _ => ?_⟩
      dsimp only [coeffOf]; simp [show d1 ≠ d3 by omega, show d2 ≠ d3 by omega, hu30]
    · have h2g : 2 ≤ d2 := by omega
      simp only [e1, e2, e3, ↓reduceIte, add_zero] at hsum'
      have h0 := (sqrt_irrational h2g hs2 (q0 := q0') (q1 := ((u2 * X : ℤ) : ℚ)) (by simpa using hsum')).2
      have hu20 : u2 = 0 := (mul_eq_zero.mp (by exact_mod_cast h0 : u2 * X = 0)).resolve_right (by omega)
      refine ⟨fun h => by omega, fun _ => ?_, fun h => by omega⟩
      dsimp only [coeffOf]; simp [show d1 ≠ d2 by omega, show d3 ≠ d2 by omega, hu20]
    · have h2g : 2 ≤ d2 := by omega
      have h3g : 2 ≤ d3 := by omega
      simp only [e1, e2, e3, ↓reduceIte, add_zero] at hsum'
      by_cases h23 : d2 = d3
      · have hcomb : (q0' : ℝ) + ((u2 * X + u3 * X ^ 2 : ℤ) : ℝ) * Real.sqrt (d2 : ℝ) = 0 := by
          rw [← h23] at hsum'; push_cast at hsum' ⊢; linarith
        have h0 := (sqrt_irrational h2g hs2 (q0 := q0') (q1 := ((u2 * X + u3 * X ^ 2 : ℤ) : ℚ)) (by simpa using hcomb)).2
        have hc0 : u2 * X + u3 * X ^ 2 = 0 := by exact_mod_cast h0
        refine ⟨fun h => by omega, fun _ => ?_, fun _ => ?_⟩
        · dsimp only [coeffOf]; rw [← h23]; simp [show d1 ≠ d2 by omega]; exact hc0
        · dsimp only [coeffOf]; rw [← h23]; simp [show d1 ≠ d2 by omega]; exact hc0
      · have h0 := sqrt_linIndep_two h2g h3g hs2 hs3 h23 (q0 := q0')
          (q1 := ((u2 * X : ℤ) : ℚ)) (q2 := ((u3 * X ^ 2 : ℤ) : ℚ)) (by push_cast at hsum' ⊢; linarith)
        have hu20 : u2 = 0 := (mul_eq_zero.mp (by exact_mod_cast h0.2.1 : u2 * X = 0)).resolve_right (by omega)
        have hu30 : u3 = 0 := (mul_eq_zero.mp (by exact_mod_cast h0.2.2 : u3 * X ^ 2 = 0)).resolve_right (pow_ne_zero 2 (by omega))
        refine ⟨fun h => by omega, fun _ => ?_, fun _ => ?_⟩
        · dsimp only [coeffOf]; simp [show d1 ≠ d2 by omega, Ne.symm h23, hu20]
        · dsimp only [coeffOf]; simp [show d1 ≠ d3 by omega, h23, hu30]
    · have h1g : 2 ≤ d1 := by omega
      simp only [e1, e2, e3, ↓reduceIte, add_zero] at hsum'
      have h0 := (sqrt_irrational h1g hs1 (q0 := q0') (q1 := (u1 : ℚ)) (by simpa using hsum')).2
      have hu10 : u1 = 0 := by exact_mod_cast h0
      refine ⟨fun _ => ?_, fun h => by omega, fun h => by omega⟩
      dsimp only [coeffOf]; simp [show d2 ≠ d1 by omega, show d3 ≠ d1 by omega, hu10]
    · have h1g : 2 ≤ d1 := by omega
      have h3g : 2 ≤ d3 := by omega
      simp only [e1, e2, e3, ↓reduceIte, add_zero] at hsum'
      by_cases h13 : d1 = d3
      · have hcomb : (q0' : ℝ) + ((u1 + u3 * X ^ 2 : ℤ) : ℝ) * Real.sqrt (d1 : ℝ) = 0 := by
          rw [← h13] at hsum'; push_cast at hsum' ⊢; linarith
        have h0 := (sqrt_irrational h1g hs1 (q0 := q0') (q1 := ((u1 + u3 * X ^ 2 : ℤ) : ℚ)) (by simpa using hcomb)).2
        have hc0 : u1 + u3 * X ^ 2 = 0 := by exact_mod_cast h0
        refine ⟨fun _ => ?_, fun h => by omega, fun _ => ?_⟩
        · dsimp only [coeffOf]; rw [← h13]; simp [show d2 ≠ d1 by omega]; exact hc0
        · dsimp only [coeffOf]; rw [← h13]; simp [show d2 ≠ d1 by omega]; exact hc0
      · have h0 := sqrt_linIndep_two h1g h3g hs1 hs3 h13 (q0 := q0')
          (q1 := (u1 : ℚ)) (q2 := ((u3 * X ^ 2 : ℤ) : ℚ)) (by push_cast at hsum' ⊢; linarith)
        have hu10 : u1 = 0 := by exact_mod_cast h0.2.1
        have hu30 : u3 = 0 := (mul_eq_zero.mp (by exact_mod_cast h0.2.2 : u3 * X ^ 2 = 0)).resolve_right (pow_ne_zero 2 (by omega))
        refine ⟨fun _ => ?_, fun h => by omega, fun _ => ?_⟩
        · dsimp only [coeffOf]; simp [show d2 ≠ d1 by omega, Ne.symm h13, hu10]
        · dsimp only [coeffOf]; simp [show d2 ≠ d3 by omega, h13, hu30]
    · have h1g : 2 ≤ d1 := by omega
      have h2g : 2 ≤ d2 := by omega
      simp only [e1, e2, e3, ↓reduceIte, add_zero] at hsum'
      by_cases h12 : d1 = d2
      · have hcomb : (q0' : ℝ) + ((u1 + u2 * X : ℤ) : ℝ) * Real.sqrt (d1 : ℝ) = 0 := by
          rw [← h12] at hsum'; push_cast at hsum' ⊢; linarith
        have h0 := (sqrt_irrational h1g hs1 (q0 := q0') (q1 := ((u1 + u2 * X : ℤ) : ℚ)) (by simpa using hcomb)).2
        have hc0 : u1 + u2 * X = 0 := by exact_mod_cast h0
        refine ⟨fun _ => ?_, fun _ => ?_, fun h => by omega⟩
        · dsimp only [coeffOf]; rw [← h12]; simp [show d3 ≠ d1 by omega]; exact hc0
        · dsimp only [coeffOf]; rw [← h12]; simp [show d3 ≠ d1 by omega]; exact hc0
      · have h0 := sqrt_linIndep_two h1g h2g hs1 hs2 h12 (q0 := q0')
          (q1 := (u1 : ℚ)) (q2 := ((u2 * X : ℤ) : ℚ)) (by push_cast at hsum' ⊢; linarith)
        have hu10 : u1 = 0 := by exact_mod_cast h0.2.1
        have hu20 : u2 = 0 := (mul_eq_zero.mp (by exact_mod_cast h0.2.2 : u2 * X = 0)).resolve_right (by omega)
        refine ⟨fun _ => ?_, fun _ => ?_, fun h => by omega⟩
        · dsimp only [coeffOf]; simp [show d3 ≠ d1 by omega, Ne.symm h12, hu10]
        · dsimp only [coeffOf]; simp [show d3 ≠ d2 by omega, h12, hu20]
    · have h1g : 2 ≤ d1 := by omega
      have h2g : 2 ≤ d2 := by omega
      have h3g : 2 ≤ d3 := by omega
      simp only [e1, e2, e3, ↓reduceIte] at hsum'
      by_cases h12 : d1 = d2 <;> by_cases h13 : d1 = d3 <;> by_cases h23 : d2 = d3
      · -- T, T, T: d1 = d2 = d3
        have hcomb : (q0' : ℝ) + ((u1 + u2 * X + u3 * X ^ 2 : ℤ) : ℝ) * Real.sqrt (d1 : ℝ) = 0 := by
          rw [← h12, ← h13] at hsum'; push_cast at hsum' ⊢; linarith
        have h0 := (sqrt_irrational h1g hs1 (q0 := q0') (q1 := ((u1 + u2 * X + u3 * X ^ 2 : ℤ) : ℚ)) (by simpa using hcomb)).2
        have hc0 : u1 + u2 * X + u3 * X ^ 2 = 0 := by exact_mod_cast h0
        refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
        · dsimp only [coeffOf]; rw [← h12, ← h13]; simp; exact hc0
        · dsimp only [coeffOf]; rw [← h12, ← h13]; simp; exact hc0
        · dsimp only [coeffOf]; rw [← h12, ← h13]; simp; exact hc0
      · -- T, T, F: impossible
        exact (h23 (h12.symm.trans h13)).elim
      · -- T, F, T: impossible
        exact (h13 (h12.trans h23)).elim
      · -- T, F, F: d1 = d2 ≠ d3
        have hcomb : (q0' : ℝ) + ((u1 + u2 * X : ℤ) : ℝ) * Real.sqrt (d1 : ℝ) +
            ((u3 * X ^ 2 : ℤ) : ℝ) * Real.sqrt (d3 : ℝ) = 0 := by
          rw [← h12] at hsum'; push_cast at hsum' ⊢; linarith
        have h0 := sqrt_linIndep_two h1g h3g hs1 hs3 h13 (q0 := q0')
          (q1 := ((u1 + u2 * X : ℤ) : ℚ)) (q2 := ((u3 * X ^ 2 : ℤ) : ℚ)) (by push_cast at hcomb ⊢; linarith)
        have hc12 : u1 + u2 * X = 0 := by exact_mod_cast h0.2.1
        have hu30 : u3 = 0 := (mul_eq_zero.mp (by exact_mod_cast h0.2.2 : u3 * X ^ 2 = 0)).resolve_right (pow_ne_zero 2 (by omega))
        refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
        · dsimp only [coeffOf]; rw [← h12]; simp [Ne.symm h13]; exact hc12
        · dsimp only [coeffOf]; rw [← h12]; simp [Ne.symm h13]; exact hc12
        · dsimp only [coeffOf]; simp [h13, h23, hu30]
      · -- F, T, T: impossible
        exact (h12 (h13.trans h23.symm)).elim
      · -- F, T, F: d1 = d3 ≠ d2
        have hcomb : (q0' : ℝ) + ((u1 + u3 * X ^ 2 : ℤ) : ℝ) * Real.sqrt (d1 : ℝ) +
            ((u2 * X : ℤ) : ℝ) * Real.sqrt (d2 : ℝ) = 0 := by
          rw [← h13] at hsum'; push_cast at hsum' ⊢; linarith
        have h0 := sqrt_linIndep_two h1g h2g hs1 hs2 h12 (q0 := q0')
          (q1 := ((u1 + u3 * X ^ 2 : ℤ) : ℚ)) (q2 := ((u2 * X : ℤ) : ℚ)) (by push_cast at hcomb ⊢; linarith)
        have hc13 : u1 + u3 * X ^ 2 = 0 := by exact_mod_cast h0.2.1
        have hu20 : u2 = 0 := (mul_eq_zero.mp (by exact_mod_cast h0.2.2 : u2 * X = 0)).resolve_right (by omega)
        refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
        · dsimp only [coeffOf]; rw [← h13]; simp [Ne.symm h12]; exact hc13
        · dsimp only [coeffOf]; simp [h12, Ne.symm h23, hu20]
        · dsimp only [coeffOf]; rw [← h13]; simp [Ne.symm h12]; exact hc13
      · -- F, F, T: d2 = d3 ≠ d1
        have hcomb : (q0' : ℝ) + (u1 : ℝ) * Real.sqrt (d1 : ℝ) +
            ((u2 * X + u3 * X ^ 2 : ℤ) : ℝ) * Real.sqrt (d2 : ℝ) = 0 := by
          rw [← h23] at hsum'; push_cast at hsum' ⊢; linarith
        have h0 := sqrt_linIndep_two h1g h2g hs1 hs2 h12 (q0 := q0')
          (q1 := (u1 : ℚ)) (q2 := ((u2 * X + u3 * X ^ 2 : ℤ) : ℚ)) (by push_cast at hcomb ⊢; linarith)
        have hu10 : u1 = 0 := by exact_mod_cast h0.2.1
        have hc23 : u2 * X + u3 * X ^ 2 = 0 := by exact_mod_cast h0.2.2
        refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
        · dsimp only [coeffOf]; simp [Ne.symm h12, Ne.symm h13, hu10]
        · dsimp only [coeffOf]; rw [← h23]; simp [h12]; exact hc23
        · dsimp only [coeffOf]; rw [← h23]; simp [h12]; exact hc23
      · -- F, F, F: all pairwise distinct
        have h0 := sqrt_linIndep_three h1g h2g h3g hs1 hs2 hs3 h12 h13 h23 (q0 := q0')
          (q1 := (u1 : ℚ)) (q2 := ((u2 * X : ℤ) : ℚ)) (q3 := ((u3 * X ^ 2 : ℤ) : ℚ))
          (by push_cast at hsum' ⊢; linarith)
        have hu10 : u1 = 0 := by exact_mod_cast h0.2.1
        have hu20 : u2 = 0 := (mul_eq_zero.mp (by exact_mod_cast h0.2.2.1 : u2 * X = 0)).resolve_right (by omega)
        have hu30 : u3 = 0 := (mul_eq_zero.mp (by exact_mod_cast h0.2.2.2 : u3 * X ^ 2 = 0)).resolve_right (pow_ne_zero 2 (by omega))
        refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩
        · dsimp only [coeffOf]; simp [Ne.symm h12, Ne.symm h13, hu10]
        · dsimp only [coeffOf]; simp [h12, Ne.symm h23, hu20]
        · dsimp only [coeffOf]; simp [h13, h23, hu30]
  exact ⟨fun h => (hcoeff_zero d1 (hvan.1 h)).1 rfl,
    fun h => (hcoeff_zero d2 (hvan.2.1 h)).2.1 rfl,
    fun h => (hcoeff_zero d3 (hvan.2.2 h)).2.2 rfl⟩

/-- Core irrationality step for 3 integer square roots in `ℂ`:
if `X = 2 + 2*(A1^2 + A2^2 + A3^2)` and `ε1 * √A1 + ε2 * X * √A2 + ε3 * X^2 * √A3 ∈ ℚ` in `ℂ`,
then `A1, A2, A3` are all squares of natural numbers! -/
lemma three_complex_sqrts_rational {A1 A2 A3 : ℤ} {r1 r2 r3 : ℂ}
    (hr1 : r1 ^ 2 = (A1 : ℂ)) (hr2 : r2 ^ 2 = (A2 : ℂ)) (hr3 : r3 ^ 2 = (A3 : ℂ))
    {q : ℚ}
    (hsum : r1 + ((2 + 2 * (A1 ^ 2 + A2 ^ 2 + A3 ^ 2) : ℤ) : ℂ) * r2 +
      (((2 + 2 * (A1 ^ 2 + A2 ^ 2 + A3 ^ 2) : ℤ) : ℂ) ^ 2) * r3 = (q : ℂ)) :
    (∃ a1 : ℕ, A1 = (a1 : ℤ) ^ 2) ∧ (∃ a2 : ℕ, A2 = (a2 : ℤ) ^ 2) ∧ (∃ a3 : ℕ, A3 = (a3 : ℤ) ^ 2) := by
  set X : ℤ := 2 + 2 * (A1 ^ 2 + A2 ^ 2 + A3 ^ 2) with hX_def
  have hX_ge2 : 2 ≤ X := by rw [hX_def]; nlinarith [sq_nonneg A1, sq_nonneg A2, sq_nonneg A3]
  -- Decompose each A_j into sign, square part s_j, squarefree d_j, and relate r_j to √d_j
  have hdecomp : ∀ (A : ℤ) (r : ℂ), r ^ 2 = (A : ℂ) →
      ∃ (s d : ℕ) (σ : ℤ), (A = 0 → s = 0 ∧ d = 1) ∧ (A ≠ 0 → 1 ≤ s ∧ 1 ≤ d ∧ Squarefree d) ∧
        |σ * (s : ℤ)| ≤ A ^ 2 ∧
        ((A = (s : ℤ) ^ 2 * (d : ℤ) ∧ r.re = ((σ * (s : ℤ) : ℤ) : ℝ) * Real.sqrt (d : ℝ) ∧ r.im = 0) ∨
         (A = -((s : ℤ) ^ 2 * (d : ℤ)) ∧ r.re = 0 ∧ r.im = ((σ * (s : ℤ) : ℤ) : ℝ) * Real.sqrt (d : ℝ))) := by
    intro A r hr
    by_cases hA : A = 0
    · subst hA
      have hr0 : r = 0 := by simpa using hr
      exact ⟨0, 1, 1, fun _ => ⟨rfl, rfl⟩, fun h => (h rfl).elim, by simp,
        Or.inl ⟨by simp, by simp [hr0], by simp [hr0]⟩⟩
    · obtain ⟨s, d, hs, hd, hdsq, hsign⟩ := int_eq_sign_sq_mul_squarefree A hA
      have hs_le : (s : ℤ) ≤ A ^ 2 := by
        have h1 : (s : ℤ) ^ 2 ≤ A.natAbs := by
          rcases hsign with hpos | hneg
          · have : (s : ℤ) ^ 2 * (d : ℤ) = A := hpos.symm
            have hApos : 0 ≤ A := by nlinarith
            have : (A.natAbs : ℤ) = A := Int.natAbs_of_nonneg hApos
            nlinarith
          · have hAneg : A ≤ 0 := by nlinarith
            have : (A.natAbs : ℤ) = -A := Int.ofNat_natAbs_of_nonpos hAneg
            nlinarith
        have h2 : (A.natAbs : ℤ) ≤ A ^ 2 := by
          have : (A.natAbs : ℤ) ^ 2 = A ^ 2 := by exact_mod_cast Int.natAbs_sq A
          have h1' : (1 : ℤ) ≤ (A.natAbs : ℤ) := by exact_mod_cast Int.natAbs_pos.mpr hA
          nlinarith
        nlinarith
      rcases hsign with hpos | hneg
      · have hsq_eq : r ^ 2 = (((s : ℝ) * Real.sqrt (d : ℝ) : ℝ) : ℂ) ^ 2 := by
          rw [hr, hpos]; norm_cast; rw [mul_pow, Real.sq_sqrt (by positivity)]; push_cast; rfl
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with heq | heq
        · refine ⟨s, d, 1, fun h => (hA h).elim, fun _ => ⟨hs, hd, hdsq⟩, ?_,
            Or.inl ⟨hpos, ?_, ?_⟩⟩
          · rw [one_mul, abs_of_nonneg (by positivity)]; exact hs_le
          · rw [heq]; simp
          · rw [heq]; simp
        · refine ⟨s, d, -1, fun h => (hA h).elim, fun _ => ⟨hs, hd, hdsq⟩, ?_,
            Or.inl ⟨hpos, ?_, ?_⟩⟩
          · rw [neg_one_mul, abs_neg, abs_of_nonneg (by positivity)]; exact hs_le
          · rw [heq]; simp
          · rw [heq]; simp
      · have hsq_eq : r ^ 2 = ((((s : ℝ) * Real.sqrt (d : ℝ) : ℝ) : ℂ) * Complex.I) ^ 2 := by
          rw [hr, hneg, mul_pow, Complex.I_sq]; norm_cast; rw [mul_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with heq | heq
        · refine ⟨s, d, 1, fun h => (hA h).elim, fun _ => ⟨hs, hd, hdsq⟩, ?_,
            Or.inr ⟨hneg, ?_, ?_⟩⟩
          · rw [one_mul, abs_of_nonneg (by positivity)]; exact hs_le
          · rw [heq]; simp
          · rw [heq]; simp
        · refine ⟨s, d, -1, fun h => (hA h).elim, fun _ => ⟨hs, hd, hdsq⟩, ?_,
            Or.inr ⟨hneg, ?_, ?_⟩⟩
          · rw [neg_one_mul, abs_neg, abs_of_nonneg (by positivity)]; exact hs_le
          · rw [heq]; simp
          · rw [heq]; simp
  obtain ⟨s1, d1, σ1, h1z, h1nz, h1le, h1case⟩ := hdecomp A1 r1 hr1
  obtain ⟨s2, d2, σ2, h2z, h2nz, h2le, h2case⟩ := hdecomp A2 r2 hr2
  obtain ⟨s3, d3, σ3, h3z, h3nz, h3le, h3case⟩ := hdecomp A3 r3 hr3
  -- Check squarefree and ≥ 1 for d1, d2, d3
  have hd1_sq : Squarefree d1 ∧ 1 ≤ d1 := by
    by_cases h : A1 = 0
    · rw [(h1z h).2]; exact ⟨squarefree_one, le_rfl⟩
    · exact ⟨(h1nz h).2.2, (h1nz h).2.1⟩
  have hd2_sq : Squarefree d2 ∧ 1 ≤ d2 := by
    by_cases h : A2 = 0
    · rw [(h2z h).2]; exact ⟨squarefree_one, le_rfl⟩
    · exact ⟨(h2nz h).2.2, (h2nz h).2.1⟩
  have hd3_sq : Squarefree d3 ∧ 1 ≤ d3 := by
    by_cases h : A3 = 0
    · rw [(h3z h).2]; exact ⟨squarefree_one, le_rfl⟩
    · exact ⟨(h3nz h).2.2, (h3nz h).2.1⟩
  -- Take Re and Im of hsum!
  have hre : r1.re + (X : ℝ) * r2.re + (X : ℝ) ^ 2 * r3.re = (q : ℝ) := by
    have := congrArg Complex.re hsum
    simpa [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, pow_two] using this
  have him : r1.im + (X : ℝ) * r2.im + (X : ℝ) ^ 2 * r3.im = 0 := by
    have := congrArg Complex.im hsum
    simpa [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, pow_two] using this
  -- Define real and imaginary integer weights
  let ur1 : ℤ := if r1.im = 0 then σ1 * (s1 : ℤ) else 0
  let ur2 : ℤ := if r2.im = 0 then σ2 * (s2 : ℤ) else 0
  let ur3 : ℤ := if r3.im = 0 then σ3 * (s3 : ℤ) else 0
  let ui1 : ℤ := if r1.re = 0 ∧ r1.im ≠ 0 then σ1 * (s1 : ℤ) else 0
  let ui2 : ℤ := if r2.re = 0 ∧ r2.im ≠ 0 then σ2 * (s2 : ℤ) else 0
  let ui3 : ℤ := if r3.re = 0 ∧ r3.im ≠ 0 then σ3 * (s3 : ℤ) else 0
  have hXhalf : X / 2 = 1 + (A1 ^ 2 + A2 ^ 2 + A3 ^ 2) := by rw [hX_def]; omega
  have h1lt : |σ1 * (s1 : ℤ)| < X / 2 := by rw [hXhalf]; nlinarith [sq_nonneg A2, sq_nonneg A3]
  have h2lt : |σ2 * (s2 : ℤ)| < X / 2 := by rw [hXhalf]; nlinarith [sq_nonneg A1, sq_nonneg A3]
  have h3lt : |σ3 * (s3 : ℤ)| < X / 2 := by rw [hXhalf]; nlinarith [sq_nonneg A1, sq_nonneg A2]
  have h0lt : |(0 : ℤ)| < X / 2 := by rw [abs_zero, hXhalf]; nlinarith [sq_nonneg A1, sq_nonneg A2, sq_nonneg A3]
  have hur_lt : |ur1| < X / 2 ∧ |ur2| < X / 2 ∧ |ur3| < X / 2 := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [ur1]; split_ifs; exact h1lt; exact h0lt
    · dsimp only [ur2]; split_ifs; exact h2lt; exact h0lt
    · dsimp only [ur3]; split_ifs; exact h3lt; exact h0lt
  have hui_lt : |ui1| < X / 2 ∧ |ui2| < X / 2 ∧ |ui3| < X / 2 := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [ui1]; split_ifs; exact h1lt; exact h0lt
    · dsimp only [ui2]; split_ifs; exact h2lt; exact h0lt
    · dsimp only [ui3]; split_ifs; exact h3lt; exact h0lt
  have hre_eq : ((-q : ℚ) : ℝ) + (ur1 : ℝ) * Real.sqrt (d1 : ℝ) + ((ur2 * X : ℤ) : ℝ) * Real.sqrt (d2 : ℝ) +
      ((ur3 * X ^ 2 : ℤ) : ℝ) * Real.sqrt (d3 : ℝ) = 0 := by
    have h1' : r1.re = (ur1 : ℝ) * Real.sqrt (d1 : ℝ) := by
      rcases h1case with ⟨_, hr, hi⟩ | ⟨_, hr, hi⟩
      · simp [ur1, hi, hr]
      · dsimp only [ur1]; split_ifs with h0
        · rw [h0] at hi; rw [hr, ← hi]
        · simp [hr]
    have h2' : r2.re = (ur2 : ℝ) * Real.sqrt (d2 : ℝ) := by
      rcases h2case with ⟨_, hr, hi⟩ | ⟨_, hr, hi⟩
      · simp [ur2, hi, hr]
      · dsimp only [ur2]; split_ifs with h0
        · rw [h0] at hi; rw [hr, ← hi]
        · simp [hr]
    have h3' : r3.re = (ur3 : ℝ) * Real.sqrt (d3 : ℝ) := by
      rcases h3case with ⟨_, hr, hi⟩ | ⟨_, hr, hi⟩
      · simp [ur3, hi, hr]
      · dsimp only [ur3]; split_ifs with h0
        · rw [h0] at hi; rw [hr, ← hi]
        · simp [hr]
    rw [h1', h2', h3'] at hre
    push_cast; linarith
  have him_eq : ((0 : ℚ) : ℝ) + (ui1 : ℝ) * Real.sqrt (d1 : ℝ) + ((ui2 * X : ℤ) : ℝ) * Real.sqrt (d2 : ℝ) +
      ((ui3 * X ^ 2 : ℤ) : ℝ) * Real.sqrt (d3 : ℝ) = 0 := by
    have h1' : r1.im = (ui1 : ℝ) * Real.sqrt (d1 : ℝ) := by
      rcases h1case with ⟨_, hr, hi⟩ | ⟨_, hr, hi⟩
      · simp [ui1, hi]
      · dsimp only [ui1]; split_ifs with h0
        · exact hi
        · have him0 : r1.im = 0 := by_contra fun hne => h0 ⟨hr, hne⟩
          simp [him0]
    have h2' : r2.im = (ui2 : ℝ) * Real.sqrt (d2 : ℝ) := by
      rcases h2case with ⟨_, hr, hi⟩ | ⟨_, hr, hi⟩
      · simp [ui2, hi]
      · dsimp only [ui2]; split_ifs with h0
        · exact hi
        · have him0 : r2.im = 0 := by_contra fun hne => h0 ⟨hr, hne⟩
          simp [him0]
    have h3' : r3.im = (ui3 : ℝ) * Real.sqrt (d3 : ℝ) := by
      rcases h3case with ⟨_, hr, hi⟩ | ⟨_, hr, hi⟩
      · simp [ui3, hi]
      · dsimp only [ui3]; split_ifs with h0
        · exact hi
        · have him0 : r3.im = 0 := by_contra fun hne => h0 ⟨hr, hne⟩
          simp [him0]
    rw [h1', h2', h3'] at him
    push_cast; linarith
  have hvr := real_sqrt_vanish hX_ge2 (-q) ur1 ur2 ur3 hur_lt.1 hur_lt.2.1 hur_lt.2.2 hd1_sq.1 hd2_sq.1 hd3_sq.1 hd1_sq.2 hd2_sq.2 hd3_sq.2 hre_eq
  have hvi := real_sqrt_vanish hX_ge2 0 ui1 ui2 ui3 hui_lt.1 hui_lt.2.1 hui_lt.2.2 hd1_sq.1 hd2_sq.1 hd3_sq.1 hd1_sq.2 hd2_sq.2 hd3_sq.2 him_eq
  -- Also for imaginary part, even d_j = 1 terms must vanish since q0 = 0!
  have him_one : (d1 = 1 → ui1 = 0) ∧ (d2 = 1 → ui2 = 0) ∧ (d3 = 1 → ui3 = 0) := by
    have hrem : (if d1 = 1 then ui1 else 0) + (if d2 = 1 then ui2 else 0) * X +
        (if d3 = 1 then ui3 else 0) * X ^ 2 = 0 := by
      have hR : ((if d1 = 1 then ui1 else 0) + (if d2 = 1 then ui2 else 0) * X +
          (if d3 = 1 then ui3 else 0) * X ^ 2 : ℤ) = (0 : ℝ) := by
        have h1 : (ui1 : ℝ) * Real.sqrt (d1 : ℝ) = ((if d1 = 1 then ui1 else 0 : ℤ) : ℝ) := by
          split_ifs with h
          · rw [h]; simp
          · rw [hvi.1 (by omega)]; simp
        have h2 : ((ui2 * X : ℤ) : ℝ) * Real.sqrt (d2 : ℝ) = (((if d2 = 1 then ui2 else 0) * X : ℤ) : ℝ) := by
          split_ifs with h
          · rw [h]; simp
          · rw [hvi.2.1 (by omega)]; simp
        have h3 : ((ui3 * X ^ 2 : ℤ) : ℝ) * Real.sqrt (d3 : ℝ) = (((if d3 = 1 then ui3 else 0) * X ^ 2 : ℤ) : ℝ) := by
          split_ifs with h
          · rw [h]; simp
          · rw [hvi.2.2 (by omega)]; simp
        rw [h1, h2, h3] at him_eq
        push_cast at him_eq ⊢
        linarith
      exact_mod_cast hR
    have hbal := balanced_base_three_ne_zero
      (by split_ifs; exact hui_lt.1; exact h0lt : |(if d1 = 1 then ui1 else 0)| < X / 2)
      (by split_ifs; exact hui_lt.2.1; exact h0lt : |(if d2 = 1 then ui2 else 0)| < X / 2)
      (by split_ifs; exact hui_lt.2.2; exact h0lt : |(if d3 = 1 then ui3 else 0)| < X / 2)
      hX_ge2 hrem
    exact ⟨fun h => by simpa [h] using hbal.1, fun h => by simpa [h] using hbal.2.1,
      fun h => by simpa [h] using hbal.2.2⟩
  -- Now conclude each A_j is a square of a natural number!
  have hconcl : ∀ (A : ℤ) (r : ℂ) (s d : ℕ) (σ : ℤ) (ur ui : ℤ),
      r ^ 2 = (A : ℂ) →
      (A ≠ 0 → 1 ≤ s ∧ 1 ≤ d ∧ Squarefree d) →
      ((A = (s : ℤ) ^ 2 * (d : ℤ) ∧ r.re = ((σ * (s : ℤ) : ℤ) : ℝ) * Real.sqrt (d : ℝ) ∧ r.im = 0) ∨
       (A = -((s : ℤ) ^ 2 * (d : ℤ)) ∧ r.re = 0 ∧ r.im = ((σ * (s : ℤ) : ℤ) : ℝ) * Real.sqrt (d : ℝ))) →
      ur = (if r.im = 0 then σ * (s : ℤ) else 0) →
      ui = (if r.re = 0 ∧ r.im ≠ 0 then σ * (s : ℤ) else 0) →
      (2 ≤ d → ur = 0) → (2 ≤ d → ui = 0) → (d = 1 → ui = 0) →
      ∃ a : ℕ, A = (a : ℤ) ^ 2 := by
    intro A r s d σ ur ui hr hnz hcase hur hui hvr' hvi' hi1
    by_cases hA : A = 0
    · exact ⟨0, by simp [hA]⟩
    · obtain ⟨hs, hd, _⟩ := hnz hA
      rcases hcase with ⟨hpos, hre_eq, him0⟩ | ⟨hneg, hre0, him_eq'⟩
      · by_cases hd1 : d = 1
        · exact ⟨s, by rw [hpos, hd1]; ring⟩
        · exfalso
          have hur0 : ur = 0 := hvr' (by omega)
          rw [hur, if_pos him0] at hur0
          have hre0 : r.re = 0 := by rw [hre_eq, hur0]; simp
          have hr0 : r = 0 := Complex.ext hre0 him0
          rw [hr0, zero_pow (by norm_num)] at hr
          exact hA (Int.cast_eq_zero.mp hr.symm)
      · exfalso
        have hui0 : ui = 0 := by
          by_cases hd1 : d = 1
          · exact hi1 hd1
          · exact hvi' (by omega)
        have him0 : r.im = 0 := by
          by_contra hne
          rw [hui, if_pos ⟨hre0, hne⟩] at hui0
          rw [hui0] at him_eq'
          simp at him_eq'
          exact hne him_eq'
        have hr0 : r = 0 := Complex.ext hre0 him0
        rw [hr0, zero_pow (by norm_num)] at hr
        exact hA (Int.cast_eq_zero.mp hr.symm)
  exact ⟨hconcl A1 r1 s1 d1 σ1 ur1 ui1 hr1 h1nz h1case rfl rfl hvr.1 hvi.1 him_one.1,
    hconcl A2 r2 s2 d2 σ2 ur2 ui2 hr2 h2nz h2case rfl rfl hvr.2.1 hvi.2.1 him_one.2.1,
    hconcl A3 r3 s3 d3 σ3 ur3 ui3 hr3 h3nz h3case rfl rfl hvr.2.2 hvi.2.2 him_one.2.2⟩

/-! ## Section 2: Explicit 7-Variable Relation-Combining Polynomial `M3Poly` -/

/-- Explicit polynomial `P3(Y, B1, B2, B3)` whose roots in `Y` are `±√B1 ± √B2 ± √B3`. -/
def norm3 {R : Type} [CommRing R] (Y B1 B2 B3 : R) : R :=
  let c2 := -2 * (B1 + B2)
  let c0 := (B1 - B2) ^ 2
  let E := Y ^ 4 + (6 * B3 + c2) * Y ^ 2 + (B3 ^ 2 + c2 * B3 + c0)
  let O := 4 * Y ^ 3 + (4 * B3 + 2 * c2) * Y
  E ^ 2 - B3 * O ^ 2

lemma norm3_eq_prod {R : Type} [CommRing R] (Y r1 r2 r3 : R) :
    norm3 Y (r1 ^ 2) (r2 ^ 2) (r3 ^ 2) =
    (Y + r1 + r2 + r3) * (Y + r1 + r2 - r3) *
    (Y + r1 - r2 + r3) * (Y + r1 - r2 - r3) *
    (Y - r1 + r2 + r3) * (Y - r1 + r2 - r3) *
    (Y - r1 - r2 + r3) * (Y - r1 - r2 - r3) := by
  unfold norm3
  ring

/-- `M3Poly : MvPolynomial (Fin 7) ℤ` in variables `(A1, A2, A3, S, T, R, n)`. -/
noncomputable def M3Poly : MvPolynomial (Fin 7) ℤ :=
  let A1 := MvPolynomial.X (0 : Fin 7)
  let A2 := MvPolynomial.X (1 : Fin 7)
  let A3 := MvPolynomial.X (2 : Fin 7)
  let S  := MvPolynomial.X (3 : Fin 7)
  let T  := MvPolynomial.X (4 : Fin 7)
  let R  := MvPolynomial.X (5 : Fin 7)
  let n  := MvPolynomial.X (6 : Fin 7)
  let X  := 2 + 2 * (A1 ^ 2 + A2 ^ 2 + A3 ^ 2)
  let c  := S ^ 2 * (2 * R - 1)
  let Y  := S ^ 2 * n + T ^ 2 - c * (T ^ 2 + X ^ 3)
  norm3 Y (c ^ 2 * A1) (c ^ 2 * X ^ 2 * A2) (c ^ 2 * X ^ 4 * A3)

lemma eval_M3Poly (v : Fin 7 → ℤ) :
    let A1 := v 0; let A2 := v 1; let A3 := v 2
    let S := v 3; let T := v 4; let R := v 5; let n := v 6
    let X := 2 + 2 * (A1 ^ 2 + A2 ^ 2 + A3 ^ 2)
    let c := S ^ 2 * (2 * R - 1)
    let Y := S ^ 2 * n + T ^ 2 - c * (T ^ 2 + X ^ 3)
    MvPolynomial.eval v M3Poly = norm3 Y (c ^ 2 * A1) (c ^ 2 * X ^ 2 * A2) (c ^ 2 * X ^ 4 * A3) := by
  simp [M3Poly, norm3]

lemma int_complex_exists_sq (A : ℤ) : ∃ r : ℂ, r ^ 2 = (A : ℂ) := by
  by_cases hA : 0 ≤ A
  · refine ⟨(Real.sqrt (A : ℝ) : ℂ), ?_⟩
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by exact_mod_cast hA)]
    simp
  · refine ⟨(Real.sqrt ((-A : ℤ) : ℝ) : ℂ) * Complex.I, ?_⟩
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by exact_mod_cast (show (0 : ℤ) ≤ -A by omega))]
    push_cast; ring

lemma int_dvd_of_sq_dvd {S T : ℤ} (h : S ^ 2 ∣ T ^ 2) : S ∣ T := by
  have hnat : S.natAbs ^ 2 ∣ T.natAbs ^ 2 := by
    have h1 : ((S.natAbs ^ 2 : ℕ) : ℤ) ∣ ((T.natAbs ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [sq_abs, sq_abs]; exact h
    exact Int.natCast_dvd_natCast.mp h1
  have hdvd_nat : S.natAbs ∣ T.natAbs := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hnat
  exact Int.natAbs_dvd_natAbs.mp hdvd_nat

/-- **Theorem 3 (Matiyasevich–Robinson Relation-Combining Theorem for `q = 3`)**:
For any integers `A1, A2, A3, S, T, R` with `S ≠ 0`:
`(A1, A2, A3 ∈ □) ∧ S ∣ T ∧ R > 0 ↔ ∃ n : ℕ, eval ![A1, A2, A3, S, T, R, n] M3Poly = 0`. -/
theorem M3Poly_iff {A1 A2 A3 S T R : ℤ} (hS : S ≠ 0) :
    ((∃ a1 : ℕ, A1 = (a1 : ℤ) ^ 2) ∧ (∃ a2 : ℕ, A2 = (a2 : ℤ) ^ 2) ∧ (∃ a3 : ℕ, A3 = (a3 : ℤ) ^ 2) ∧
      S ∣ T ∧ 0 < R) ↔
    ∃ n : ℕ, MvPolynomial.eval (fun i : Fin 7 =>
      match i with | 0 => A1 | 1 => A2 | 2 => A3 | 3 => S | 4 => T | 5 => R | 6 => (n : ℤ)) M3Poly = 0 := by
  set X : ℤ := 2 + 2 * (A1 ^ 2 + A2 ^ 2 + A3 ^ 2) with hX_def
  set c : ℤ := S ^ 2 * (2 * R - 1) with hc_def
  have hX_ge2 : 2 ≤ X := by rw [hX_def]; nlinarith [sq_nonneg A1, sq_nonneg A2, sq_nonneg A3]
  constructor
  · rintro ⟨⟨a1, hA1⟩, ⟨a2, hA2⟩, ⟨a3, hA3⟩, ⟨u, hT⟩, hR⟩
    have hS2 : 1 ≤ S ^ 2 := by nlinarith [Int.one_le_abs hS, sq_abs S]
    have h2R : 1 ≤ 2 * R - 1 := by omega
    -- Choose n = (2*R - 1)*(T^2 + X^3 + a1 + a2*X + a3*X^2) - u^2 ≥ 0
    let nZ : ℤ := (2 * R - 1) * (T ^ 2 + X ^ 3 + (a1 : ℤ) + (a2 : ℤ) * X + (a3 : ℤ) * X ^ 2) - u ^ 2
    have hnZ_nonneg : 0 ≤ nZ := by
      have h1 : u ^ 2 ≤ T ^ 2 := by rw [hT]; nlinarith [sq_nonneg u]
      have h2 : 0 ≤ (a1 : ℤ) + (a2 : ℤ) * X + (a3 : ℤ) * X ^ 2 := by positivity
      have h3 : 0 ≤ X ^ 3 := by positivity
      dsimp only [nZ]
      nlinarith
    refine ⟨nZ.toNat, ?_⟩
    rw [eval_M3Poly]
    dsimp only
    have hncast : (nZ.toNat : ℤ) = nZ := Int.toNat_of_nonneg hnZ_nonneg
    rw [hncast, ← hX_def, ← hc_def]
    have hB1 : c ^ 2 * A1 = (c * (a1 : ℤ)) ^ 2 := by rw [hA1]; ring
    have hB2 : c ^ 2 * X ^ 2 * A2 = (c * X * (a2 : ℤ)) ^ 2 := by rw [hA2]; ring
    have hB3 : c ^ 2 * X ^ 4 * A3 = (c * X ^ 2 * (a3 : ℤ)) ^ 2 := by rw [hA3]; ring
    rw [hB1, hB2, hB3, norm3_eq_prod]
    -- The last factor Y - r1 - r2 - r3 vanishes!
    have hlast : (S ^ 2 * nZ + T ^ 2 - c * (T ^ 2 + X ^ 3)) - c * (a1 : ℤ) - c * X * (a2 : ℤ) -
        c * X ^ 2 * (a3 : ℤ) = 0 := by
      dsimp only [nZ]; rw [hc_def, hT]; ring
    rw [hlast, mul_zero]
  · rintro ⟨n, hn⟩
    rw [eval_M3Poly] at hn
    dsimp only at hn
    rw [← hX_def, ← hc_def] at hn
    obtain ⟨r1, hr1⟩ := int_complex_exists_sq A1
    obtain ⟨r2, hr2⟩ := int_complex_exists_sq A2
    obtain ⟨r3, hr3⟩ := int_complex_exists_sq A3
    -- Lift hn to ℂ and factor via norm3_eq_prod
    have hnC : norm3 ((S ^ 2 * (n : ℤ) + T ^ 2 - c * (T ^ 2 + X ^ 3) : ℤ) : ℂ)
        (((c : ℂ) * r1) ^ 2) (((c : ℂ) * (X : ℂ) * r2) ^ 2) (((c : ℂ) * (X : ℂ) ^ 2 * r3) ^ 2) = 0 := by
      have hcast := congrArg (fun z : ℤ => (z : ℂ)) hn
      have hB1 : ((c ^ 2 * A1 : ℤ) : ℂ) = ((c : ℂ) * r1) ^ 2 := by push_cast; rw [← hr1]; ring
      have hB2 : ((c ^ 2 * X ^ 2 * A2 : ℤ) : ℂ) = ((c : ℂ) * (X : ℂ) * r2) ^ 2 := by push_cast; rw [← hr2]; ring
      have hB3 : ((c ^ 2 * X ^ 4 * A3 : ℤ) : ℂ) = ((c : ℂ) * (X : ℂ) ^ 2 * r3) ^ 2 := by push_cast; rw [← hr3]; ring
      rw [← hB1, ← hB2, ← hB3]
      unfold norm3 at hcast ⊢
      push_cast at hcast ⊢
      exact hcast
    rw [norm3_eq_prod] at hnC
    -- Extract signs ε1, ε2, ε3 ∈ {±1} so Y + ε1 c r1 + ε2 c X r2 + ε3 c X^2 r3 = 0
    have hfactor : ∃ r1' r2' r3' : ℂ, r1' ^ 2 = (A1 : ℂ) ∧ r2' ^ 2 = (A2 : ℂ) ∧ r3' ^ 2 = (A3 : ℂ) ∧
        ((S ^ 2 * (n : ℤ) + T ^ 2 - c * (T ^ 2 + X ^ 3) : ℤ) : ℂ) +
        (c : ℂ) * (r1' + (X : ℂ) * r2' + (X : ℂ) ^ 2 * r3') = 0 := by
      simp only [mul_eq_zero] at hnC
      rcases hnC with ((((((h | h) | h) | h) | h) | h) | h) | h
      · exact ⟨r1, r2, r3, hr1, hr2, hr3, by linear_combination h⟩
      · exact ⟨r1, r2, -r3, hr1, hr2, by rw [neg_sq, hr3], by linear_combination h⟩
      · exact ⟨r1, -r2, r3, hr1, by rw [neg_sq, hr2], hr3, by linear_combination h⟩
      · exact ⟨r1, -r2, -r3, hr1, by rw [neg_sq, hr2], by rw [neg_sq, hr3], by linear_combination h⟩
      · exact ⟨-r1, r2, r3, by rw [neg_sq, hr1], hr2, hr3, by linear_combination h⟩
      · exact ⟨-r1, r2, -r3, by rw [neg_sq, hr1], hr2, by rw [neg_sq, hr3], by linear_combination h⟩
      · exact ⟨-r1, -r2, r3, by rw [neg_sq, hr1], by rw [neg_sq, hr2], hr3, by linear_combination h⟩
      · exact ⟨-r1, -r2, -r3, by rw [neg_sq, hr1], by rw [neg_sq, hr2], by rw [neg_sq, hr3], by linear_combination h⟩
    rcases hfactor with ⟨r1', r2', r3', hr1', hr2', hr3', heqC⟩
    have hc_ne : c ≠ 0 := by
      rw [hc_def]; refine mul_ne_zero (pow_ne_zero 2 hS) (by omega)
    have hcC_ne : (c : ℂ) ≠ 0 := by exact_mod_cast hc_ne
    let q : ℚ := -(((S ^ 2 * (n : ℤ) + T ^ 2 - c * (T ^ 2 + X ^ 3) : ℤ) : ℚ) / (c : ℚ))
    have hsumQ : r1' + (X : ℂ) * r2' + (X : ℂ) ^ 2 * r3' = (q : ℂ) := by
      dsimp only [q]
      push_cast at heqC ⊢
      apply mul_left_cancel₀ hcC_ne
      field_simp [hcC_ne]
      linear_combination heqC
    obtain ⟨⟨a1, hA1⟩, ⟨a2, hA2⟩, ⟨a3, hA3⟩⟩ := three_complex_sqrts_rational hr1' hr2' hr3' (by rw [← hX_def]; exact hsumQ)
    -- Now r1' = ±a1, r2' = ±a2, r3' = ±a3 (integers!)
    have hr1_int : ∃ z1 : ℤ, r1' = (z1 : ℂ) ∧ |z1| = (a1 : ℤ) := by
      have hsq : r1' ^ 2 = ((a1 : ℤ) : ℂ) ^ 2 := by rw [hr1', hA1]; push_cast; rfl
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact ⟨a1, h, abs_of_nonneg (by positivity)⟩
      · exact ⟨-(a1 : ℤ), by push_cast; exact h, by rw [abs_neg, abs_of_nonneg (by positivity)]⟩
    have hr2_int : ∃ z2 : ℤ, r2' = (z2 : ℂ) ∧ |z2| = (a2 : ℤ) := by
      have hsq : r2' ^ 2 = ((a2 : ℤ) : ℂ) ^ 2 := by rw [hr2', hA2]; push_cast; rfl
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact ⟨a2, h, abs_of_nonneg (by positivity)⟩
      · exact ⟨-(a2 : ℤ), by push_cast; exact h, by rw [abs_neg, abs_of_nonneg (by positivity)]⟩
    have hr3_int : ∃ z3 : ℤ, r3' = (z3 : ℂ) ∧ |z3| = (a3 : ℤ) := by
      have hsq : r3' ^ 2 = ((a3 : ℤ) : ℂ) ^ 2 := by rw [hr3', hA3]; push_cast; rfl
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
      · exact ⟨a3, h, abs_of_nonneg (by positivity)⟩
      · exact ⟨-(a3 : ℤ), by push_cast; exact h, by rw [abs_neg, abs_of_nonneg (by positivity)]⟩
    rcases hr1_int with ⟨z1, hz1, haz1⟩
    rcases hr2_int with ⟨z2, hz2, haz2⟩
    rcases hr3_int with ⟨z3, hz3, haz3⟩
    have hint : S ^ 2 * (n : ℤ) + T ^ 2 = c * (T ^ 2 + X ^ 3 - (z1 + X * z2 + X ^ 2 * z3)) := by
      rw [hz1, hz2, hz3] at heqC
      have hZ : (S ^ 2 * (n : ℤ) + T ^ 2 - c * (T ^ 2 + X ^ 3)) + c * (z1 + X * z2 + X ^ 2 * z3) = 0 := by
        exact_mod_cast heqC
      linarith
    -- Deduce S ∣ T from S^2 ∣ T^2
    have hS2_dvd_T2 : S ^ 2 ∣ T ^ 2 := by
      refine ⟨(2 * R - 1) * (T ^ 2 + X ^ 3 - (z1 + X * z2 + X ^ 2 * z3)) - (n : ℤ), ?_⟩
      rw [hc_def] at hint; linarith
    have hSdvdT : S ∣ T := int_dvd_of_sq_dvd hS2_dvd_T2
    -- Deduce 0 < R from positivity of T^2 + X^3 - (z1 + X*z2 + X^2*z3)
    have ha_le : ∀ (a : ℕ) (A : ℤ), A = (a : ℤ) ^ 2 → (a : ℤ) ≤ A ^ 2 := by
      intro a A hA
      have h1 : (a : ℤ) ≤ (a : ℤ) ^ 2 := by nlinarith only
      have h2 : (a : ℤ) ^ 2 ≤ ((a : ℤ) ^ 2) ^ 2 := by nlinarith only [sq_nonneg ((a : ℤ) ^ 2 - 1)]
      rw [hA]; linarith only [h1, h2]
    have ha1_le : (a1 : ℤ) ≤ A1 ^ 2 := ha_le a1 A1 hA1
    have ha2_le : (a2 : ℤ) ≤ A2 ^ 2 := ha_le a2 A2 hA2
    have ha3_le : (a3 : ℤ) ≤ A3 ^ 2 := ha_le a3 A3 hA3
    have htail_lt : z1 + X * z2 + X ^ 2 * z3 < X ^ 3 := by
      have hz1_le : z1 ≤ A1 ^ 2 := (le_abs_self z1).trans (by omega)
      have hz2_le : z2 ≤ A2 ^ 2 := (le_abs_self z2).trans (by omega)
      have hz3_le : z3 ≤ A3 ^ 2 := (le_abs_self z3).trans (by omega)
      have hsum_le : A1 ^ 2 + A2 ^ 2 + A3 ^ 2 < X := by
        nlinarith only [hX_def, sq_nonneg A1, sq_nonneg A2, sq_nonneg A3]
      nlinarith only [hz1_le, hz2_le, hz3_le, hsum_le, hX_ge2, sq_nonneg A1, sq_nonneg A2, sq_nonneg A3]
    have hpos_brack : 0 < T ^ 2 + X ^ 3 - (z1 + X * z2 + X ^ 2 * z3) := by
      nlinarith only [htail_lt, sq_nonneg T]
    have hRpos : 0 < R := by
      by_contra hRle
      have h2Rneg : 2 * R - 1 ≤ -1 := by omega
      have hS2pos : 0 < S ^ 2 := sq_pos_of_ne_zero hS
      have hlhs : 0 ≤ S ^ 2 * (n : ℤ) + T ^ 2 := by positivity
      have hrhs : c * (T ^ 2 + X ^ 3 - (z1 + X * z2 + X ^ 2 * z3)) < 0 := by
        have hneg1 : S ^ 2 * (2 * R - 1) < 0 := by nlinarith only [h2Rneg, hS2pos]
        rw [hc_def]; nlinarith only [hneg1, hpos_brack]
      linarith only [hint, hlhs, hrhs]
    exact ⟨⟨a1, hA1⟩, ⟨a2, hA2⟩, ⟨a3, hA3⟩, hSdvdT, hRpos⟩

end MO116779

-- ============================================================================
-- Module 5: Main
-- ============================================================================

namespace MO116779

/-!
# Module 5: Nine Auxiliary Unknowns Reduction and Solution for `mo-116779`

Combines:
- Module 1 (`PrimrecDioph`): `Nat.Primrec f` → finite-variable polynomial `P0` in `(pairCode x y, z)`
- Module 2 (`Coding`): `makeSuitable P0` + Coding Theorem → `Y ∣ choose (2*X) X` with `b = 2^kb`
- Module 3 (`LucasBridge`): Matiyasevich–Sun Bridge Theorem over `ℕ`
- Module 4 (`RelCombine`): Matiyasevich–Robinson `M3Poly`

to obtain an explicit polynomial `p : Poly ((Fin 2) ⊕ (Fin 9))` (`2 + 9 = 11 < 13` unknowns)
representing the graph of every primitive recursive function `f : ℕ → ℕ`.
-/

/-- Lift a 3-variable polynomial in `(a, f, g)` to the first 3 variables of `Fin 10`. -/
noncomputable def lift3 : MvPolynomial (Fin 3) ℤ →ₐ[ℤ] MvPolynomial (Fin 10) ℤ :=
  MvPolynomial.rename (fun i : Fin 3 => (⟨i.val, by omega⟩ : Fin 10))

/-- Evaluation assignment on `Fin 10` for `(a, f, g, h, k, l, w, x, y, n) : ℕ`. -/
def env10 (a f g h k l w x y n : ℕ) : Fin 10 → ℤ := fun i =>
  match i with
  | ⟨0, _⟩ => (a : ℤ)
  | ⟨1, _⟩ => (f : ℤ)
  | ⟨2, _⟩ => (g : ℤ)
  | ⟨3, _⟩ => (h : ℤ)
  | ⟨4, _⟩ => (k : ℤ)
  | ⟨5, _⟩ => (l : ℤ)
  | ⟨6, _⟩ => (w : ℤ)
  | ⟨7, _⟩ => (x : ℤ)
  | ⟨8, _⟩ => (y : ℤ)
  | ⟨9, _⟩ => (n : ℤ)

lemma finCons_eq_env10 (a : ℕ) (u : Fin 9 → ℕ) :
    Fin.cons (a : ℤ) (fun i : Fin 9 => (u i : ℤ)) =
      env10 a (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) (u 8) := by
  ext i
  fin_cases i <;> rfl

lemma eval_lift3 (a f g h k l w x y n : ℕ) (q : MvPolynomial (Fin 3) ℤ) :
    MvPolynomial.eval (env10 a f g h k l w x y n) (lift3 q) =
      MvPolynomial.eval (CodingData.env3 a f g) q := by
  unfold lift3
  rw [MvPolynomial.eval_rename]
  refine congrArg (fun ev => MvPolynomial.eval ev q) (funext fun i => ?_)
  fin_cases i <;> rfl

/-- The 10-variable universal reduction polynomial `QPoly D` in `(a, f, g, h, k, l, w, x, y, n)`
associated to a suitable polynomial `P` with coding data `D`. -/
noncomputable def QPoly {ν : ℕ} {P : MvPolynomial (Fin (ν + 1)) ℤ} (D : CodingData ν P) :
    MvPolynomial (Fin 10) ℤ :=
  let bP := lift3 D.bPoly
  let XP := lift3 D.XPoly
  let YP := lift3 D.YPoly
  let μP := MvPolynomial.C (D.γ : ℤ) * bP ^ D.α
  let vf : MvPolynomial (Fin 10) ℤ := MvPolynomial.X 1
  let vg : MvPolynomial (Fin 10) ℤ := MvPolynomial.X 2
  let vh : MvPolynomial (Fin 10) ℤ := MvPolynomial.X 3
  let vk : MvPolynomial (Fin 10) ℤ := MvPolynomial.X 4
  let vl : MvPolynomial (Fin 10) ℤ := MvPolynomial.X 5
  let vw : MvPolynomial (Fin 10) ℤ := MvPolynomial.X 6
  let vx : MvPolynomial (Fin 10) ℤ := MvPolynomial.X 7
  let vy : MvPolynomial (Fin 10) ℤ := MvPolynomial.X 8
  let vn : MvPolynomial (Fin 10) ℤ := MvPolynomial.X 9
  let UP := 2 * vl * XP * YP
  let VP := 4 * vg * vw * YP
  let AP := UP * (VP + 1)
  let BP := 2 * XP + 1
  let CP := BP + (AP - 2) * vh
  let DP := (AP ^ 2 - 4) * CP ^ 2 + 4
  let EP := CP ^ 2 * DP * vx
  let FP := 4 * (AP ^ 2 - 4) * EP ^ 2 + 1
  let GP := 1 + CP * DP * FP - 2 * (AP + 2) * (AP - 2) ^ 2 * EP ^ 2
  let HP := CP + BP * FP + (2 * vy + 1) * CP * FP
  let IP := (GP ^ 2 - 1) * HP ^ 2 + 1
  let JP := XP + 1 + vk * (UP ^ 2 * VP - 2)
  let A1P : MvPolynomial (Fin 10) ℤ := 1
  let A2P := DP * FP * IP
  let A3P := (UP ^ 4 * VP ^ 2 - 4) * JP ^ 2 + 4
  let SP := 2 * AP - 5
  let TP := 3 * bP * vw * CP - 2 * (bP ^ 2 * vw ^ 2 - 1)
  let RP := vf ^ 2 * vl ^ 2 * vx ^ 2 *
    (8 * μP ^ 3 * vg * JP ^ 2 - vg ^ 2 * (32 * (CP - vl * JP * YP) ^ 2 * μP ^ 3 + vg ^ 2 * JP ^ 2))
  let args : Fin 7 → MvPolynomial (Fin 10) ℤ := fun i =>
    match i with
    | ⟨0, _⟩ => A1P
    | ⟨1, _⟩ => A2P
    | ⟨2, _⟩ => A3P
    | ⟨3, _⟩ => SP
    | ⟨4, _⟩ => TP
    | ⟨5, _⟩ => RP
    | ⟨6, _⟩ => vn
  MvPolynomial.bind₁ args M3Poly

lemma eval_QPoly {ν : ℕ} {P : MvPolynomial (Fin (ν + 1)) ℤ} (D : CodingData ν P)
    (a f g h k l w x y n : ℕ) :
    MvPolynomial.eval (env10 a f g h k l w x y n) (QPoly D) =
      let b : ℤ := (CodingData.bVal a f : ℤ)
      let X : ℤ := MvPolynomial.eval (CodingData.env3 a f g) D.XPoly
      let Y : ℤ := (D.YVal a f : ℤ)
      let μ : ℤ := (D.γ : ℤ) * b ^ D.α
      let U : ℤ := 2 * (l : ℤ) * X * Y
      let V : ℤ := 4 * (g : ℤ) * (w : ℤ) * Y
      let A : ℤ := U * (V + 1)
      let B : ℤ := 2 * X + 1
      let C : ℤ := B + (A - 2) * (h : ℤ)
      let D0 : ℤ := (A ^ 2 - 4) * C ^ 2 + 4
      let E : ℤ := C ^ 2 * D0 * (x : ℤ)
      let F : ℤ := 4 * (A ^ 2 - 4) * E ^ 2 + 1
      let G : ℤ := 1 + C * D0 * F - 2 * (A + 2) * (A - 2) ^ 2 * E ^ 2
      let H : ℤ := C + B * F + (2 * (y : ℤ) + 1) * C * F
      let I : ℤ := (G ^ 2 - 1) * H ^ 2 + 1
      let J : ℤ := X + 1 + (k : ℤ) * (U ^ 2 * V - 2)
      let A2 : ℤ := D0 * F * I
      let A3 : ℤ := (U ^ 4 * V ^ 2 - 4) * J ^ 2 + 4
      let S : ℤ := 2 * A - 5
      let T : ℤ := 3 * b * (w : ℤ) * C - 2 * (b ^ 2 * (w : ℤ) ^ 2 - 1)
      let R : ℤ := (f : ℤ) ^ 2 * (l : ℤ) ^ 2 * (x : ℤ) ^ 2 *
        (8 * μ ^ 3 * (g : ℤ) * J ^ 2 - (g : ℤ) ^ 2 * (32 * (C - (l : ℤ) * J * Y) ^ 2 * μ ^ 3 + (g : ℤ) ^ 2 * J ^ 2))
      MvPolynomial.eval ![1, A2, A3, S, T, R, (n : ℤ)] M3Poly := by
  unfold QPoly
  dsimp only
  rw [mvPoly_eval_bind₁]
  refine congrArg (fun ev => MvPolynomial.eval ev M3Poly) (funext fun i => ?_)
  fin_cases i <;>
    simp [eval_lift3, D.eval_bPoly, D.eval_YPoly, env10]

lemma R_pos_converse {f g l x μ : ℕ} (hμ : 1 ≤ μ) {C J Y : ℤ}
    (hR : 0 < (f : ℤ) ^ 2 * (l : ℤ) ^ 2 * (x : ℤ) ^ 2 *
      (8 * (μ : ℤ) ^ 3 * (g : ℤ) * J ^ 2 -
        (g : ℤ) ^ 2 * (32 * (C - (l : ℤ) * J * Y) ^ 2 * (μ : ℤ) ^ 3 + (g : ℤ) ^ 2 * J ^ 2))) :
    1 ≤ f ∧ 1 ≤ l ∧ 1 ≤ x ∧ 1 ≤ g ∧ g < 2 * μ ∧ 4 * (C - (l : ℤ) * J * Y) ^ 2 < J ^ 2 := by
  have hf : 1 ≤ f := by
    by_contra h0
    have hf0 : f = 0 := by omega
    rw [hf0] at hR; simp at hR
  have hl : 1 ≤ l := by
    by_contra h0
    have hl0 : l = 0 := by omega
    rw [hl0] at hR; simp at hR
  have hx : 1 ≤ x := by
    by_contra h0
    have hx0 : x = 0 := by omega
    rw [hx0] at hR; simp at hR
  have hflx : 0 < (f : ℤ) ^ 2 * (l : ℤ) ^ 2 * (x : ℤ) ^ 2 := by positivity
  have hbr : 0 < 8 * (μ : ℤ) ^ 3 * (g : ℤ) * J ^ 2 -
      (g : ℤ) ^ 2 * (32 * (C - (l : ℤ) * J * Y) ^ 2 * (μ : ℤ) ^ 3 + (g : ℤ) ^ 2 * J ^ 2) := by
    rcases mul_pos_iff.mp hR with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · linarith only [hflx, h1]
  have hg : 1 ≤ g := by
    by_contra h0
    have hg0 : g = 0 := by omega
    rw [hg0] at hbr; simp at hbr
  have hJne : J ≠ 0 := by
    intro hJ0
    rw [hJ0] at hbr
    have hnn : 0 ≤ (g : ℤ) ^ 2 * (32 * (C - (l : ℤ) * 0 * Y) ^ 2 * (μ : ℤ) ^ 3 + (g : ℤ) ^ 2 * 0 ^ 2) := by
      positivity
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_sub] at hbr
    linarith only [hbr, hnn]
  have hJ2 : 0 < J ^ 2 := sq_pos_of_ne_zero hJne
  have hgZ : (0 : ℤ) < g := by exact_mod_cast hg
  have hdiv_g : (g : ℤ) * (32 * (C - (l : ℤ) * J * Y) ^ 2 * (μ : ℤ) ^ 3 + (g : ℤ) ^ 2 * J ^ 2) <
      8 * (μ : ℤ) ^ 3 * J ^ 2 := by
    have hmul : (g : ℤ) * ((g : ℤ) * (32 * (C - (l : ℤ) * J * Y) ^ 2 * (μ : ℤ) ^ 3 + (g : ℤ) ^ 2 * J ^ 2)) <
        (g : ℤ) * (8 * (μ : ℤ) ^ 3 * J ^ 2) := by
      have hid1 : (g : ℤ) * ((g : ℤ) * (32 * (C - (l : ℤ) * J * Y) ^ 2 * (μ : ℤ) ^ 3 + (g : ℤ) ^ 2 * J ^ 2)) =
          (g : ℤ) ^ 2 * (32 * (C - (l : ℤ) * J * Y) ^ 2 * (μ : ℤ) ^ 3 + (g : ℤ) ^ 2 * J ^ 2) := by ring
      have hid2 : (g : ℤ) * (8 * (μ : ℤ) ^ 3 * J ^ 2) = 8 * (μ : ℤ) ^ 3 * (g : ℤ) * J ^ 2 := by ring
      linarith only [hbr, hid1, hid2]
    exact lt_of_mul_lt_mul_left hmul (le_of_lt hgZ)
  have hg_lt : g < 2 * μ := by
    have hΔnn : 0 ≤ (g : ℤ) * (32 * (C - (l : ℤ) * J * Y) ^ 2 * (μ : ℤ) ^ 3) := by positivity
    have hg3J : (g : ℤ) ^ 3 * J ^ 2 < (2 * (μ : ℤ)) ^ 3 * J ^ 2 := by
      have hid1 : (g : ℤ) * (32 * (C - (l : ℤ) * J * Y) ^ 2 * (μ : ℤ) ^ 3 + (g : ℤ) ^ 2 * J ^ 2) =
          (g : ℤ) * (32 * (C - (l : ℤ) * J * Y) ^ 2 * (μ : ℤ) ^ 3) + (g : ℤ) ^ 3 * J ^ 2 := by ring
      have hid2 : (2 * (μ : ℤ)) ^ 3 * J ^ 2 = 8 * (μ : ℤ) ^ 3 * J ^ 2 := by ring
      linarith only [hdiv_g, hΔnn, hid1, hid2]
    have hg3Z : (g : ℤ) ^ 3 < (2 * (μ : ℤ)) ^ 3 := lt_of_mul_lt_mul_right hg3J (le_of_lt hJ2)
    have hg3 : g ^ 3 < (2 * μ) ^ 3 := by exact_mod_cast hg3Z
    by_contra hge
    have hle : (2 * μ) ^ 3 ≤ g ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have h4Δ : 4 * (C - (l : ℤ) * J * Y) ^ 2 < J ^ 2 := by
    have hg3nn : 0 ≤ (g : ℤ) ^ 3 * J ^ 2 := by positivity
    have h32 : (8 * (μ : ℤ) ^ 3) * (4 * (g : ℤ) * (C - (l : ℤ) * J * Y) ^ 2) <
        (8 * (μ : ℤ) ^ 3) * J ^ 2 := by
      have hid1 : (g : ℤ) * (32 * (C - (l : ℤ) * J * Y) ^ 2 * (μ : ℤ) ^ 3 + (g : ℤ) ^ 2 * J ^ 2) =
          (8 * (μ : ℤ) ^ 3) * (4 * (g : ℤ) * (C - (l : ℤ) * J * Y) ^ 2) + (g : ℤ) ^ 3 * J ^ 2 := by ring
      linarith only [hdiv_g, hg3nn, hid1]
    have h8μ3 : (0 : ℤ) < 8 * (μ : ℤ) ^ 3 := by positivity
    have h4g : 4 * (g : ℤ) * (C - (l : ℤ) * J * Y) ^ 2 < J ^ 2 :=
      lt_of_mul_lt_mul_left h32 (le_of_lt h8μ3)
    have h1g : (1 : ℤ) ≤ g := by exact_mod_cast hg
    have hΔsq : 0 ≤ (C - (l : ℤ) * J * Y) ^ 2 := sq_nonneg _
    nlinarith only [h4g, h1g, hΔsq]
  exact ⟨hf, hl, hx, hg, hg_lt, h4Δ⟩

lemma R_pos_forward {f g l x μ : ℕ} (hf : 1 ≤ f) (hl : 1 ≤ l) (hx : 1 ≤ x)
    (hg1 : 1 ≤ g) (hgμ : g < μ) {C J Y : ℤ} (hJ1 : 1 ≤ J)
    (htight : 16 * (g : ℤ) ^ 2 * (C - (l : ℤ) * J * Y) ^ 2 < J ^ 2) :
    0 < (f : ℤ) ^ 2 * (l : ℤ) ^ 2 * (x : ℤ) ^ 2 *
      (8 * (μ : ℤ) ^ 3 * (g : ℤ) * J ^ 2 -
        (g : ℤ) ^ 2 * (32 * (C - (l : ℤ) * J * Y) ^ 2 * (μ : ℤ) ^ 3 + (g : ℤ) ^ 2 * J ^ 2)) := by
  have hflx : 0 < (f : ℤ) ^ 2 * (l : ℤ) ^ 2 * (x : ℤ) ^ 2 := by positivity
  have hJ2 : 0 < J ^ 2 := by nlinarith only [hJ1]
  have hμ1 : 1 ≤ μ := by omega
  have hμ3 : (0 : ℤ) < (μ : ℤ) ^ 3 := by positivity
  have hgZ1 : (1 : ℤ) ≤ g := by exact_mod_cast hg1
  have hΔnn : 0 ≤ (C - (l : ℤ) * J * Y) ^ 2 := sq_nonneg _
  have hterm1 : 32 * (g : ℤ) * (C - (l : ℤ) * J * Y) ^ 2 * (μ : ℤ) ^ 3 < 2 * (μ : ℤ) ^ 3 * J ^ 2 := by
    have hle1 : 32 * (g : ℤ) * (C - (l : ℤ) * J * Y) ^ 2 ≤ 32 * (g : ℤ) ^ 2 * (C - (l : ℤ) * J * Y) ^ 2 := by
      have hg_le : (g : ℤ) ≤ (g : ℤ) ^ 2 := by nlinarith only [hgZ1]
      nlinarith only [hg_le, hΔnn]
    have hlt1 : 32 * (g : ℤ) * (C - (l : ℤ) * J * Y) ^ 2 < 2 * J ^ 2 := by linarith only [hle1, htight]
    have hmul := mul_lt_mul_of_pos_right hlt1 hμ3
    linarith only [hmul]
  have hterm2 : (g : ℤ) ^ 3 * J ^ 2 < (μ : ℤ) ^ 3 * J ^ 2 := by
    have hg3 : g ^ 3 < μ ^ 3 := Nat.pow_lt_pow_left hgμ (by norm_num)
    have hg3Z : (g : ℤ) ^ 3 < (μ : ℤ) ^ 3 := by exact_mod_cast hg3
    exact mul_lt_mul_of_pos_right hg3Z hJ2
  have hinner_g : (g : ℤ) * (32 * (C - (l : ℤ) * J * Y) ^ 2 * (μ : ℤ) ^ 3 + (g : ℤ) ^ 2 * J ^ 2) <
      8 * (μ : ℤ) ^ 3 * J ^ 2 := by
    have hid : (g : ℤ) * (32 * (C - (l : ℤ) * J * Y) ^ 2 * (μ : ℤ) ^ 3 + (g : ℤ) ^ 2 * J ^ 2) =
        32 * (g : ℤ) * (C - (l : ℤ) * J * Y) ^ 2 * (μ : ℤ) ^ 3 + (g : ℤ) ^ 3 * J ^ 2 := by ring
    have hμJ : 0 < (μ : ℤ) ^ 3 * J ^ 2 := mul_pos hμ3 hJ2
    linarith only [hid, hterm1, hterm2, hμJ]
  have hbr : 0 < 8 * (μ : ℤ) ^ 3 * (g : ℤ) * J ^ 2 -
      (g : ℤ) ^ 2 * (32 * (C - (l : ℤ) * J * Y) ^ 2 * (μ : ℤ) ^ 3 + (g : ℤ) ^ 2 * J ^ 2) := by
    have hgpos : (0 : ℤ) < g := by exact_mod_cast hg1
    have hmul := mul_lt_mul_of_pos_left hinner_g hgpos
    have hid1 : (g : ℤ) * ((g : ℤ) * (32 * (C - (l : ℤ) * J * Y) ^ 2 * (μ : ℤ) ^ 3 + (g : ℤ) ^ 2 * J ^ 2)) =
        (g : ℤ) ^ 2 * (32 * (C - (l : ℤ) * J * Y) ^ 2 * (μ : ℤ) ^ 3 + (g : ℤ) ^ 2 * J ^ 2) := by ring
    have hid2 : (g : ℤ) * (8 * (μ : ℤ) ^ 3 * J ^ 2) = 8 * (μ : ℤ) ^ 3 * (g : ℤ) * J ^ 2 := by ring
    linarith only [hmul, hid1, hid2]
  exact mul_pos hflx hbr

/-- **Universal 9-Unknowns Diophantine Reduction**:
Every Diophantine relation defined by a polynomial `P0(a, z_1, ..., z_ν) = 0` over `ℕ`
is equivalent to a single polynomial equation `Q(a, u_0, ..., u_8) = 0` in 9 auxiliary natural unknowns. -/
theorem nine_unknowns_reduction {ν : ℕ} (P0 : MvPolynomial (Fin (ν + 1)) ℤ) :
    ∃ Q : MvPolynomial (Fin 10) ℤ,
      ∀ a : ℕ,
        (∃ z : Fin ν → ℕ, MvPolynomial.eval (Fin.cons (a : ℤ) (fun i => (z i : ℤ))) P0 = 0) ↔
        (∃ u : Fin 9 → ℕ, MvPolynomial.eval (Fin.cons (a : ℤ) (fun i => (u i : ℤ))) Q = 0) := by
  let P : MvPolynomial (Fin (ν + 2)) ℤ := makeSuitable P0
  let D : CodingData (ν + 1) P := ⟨by omega, makeSuitable_totalDegree_pos P0, makeSuitable_coeff_zero_pos P0⟩
  refine ⟨QPoly D, fun a => ?_⟩
  rw [makeSuitable_iff P0 a]
  constructor
  · -- Forward: P(a, z) = 0 → ∃ f g h k l w x y n : ℕ, QPoly D = 0
    rintro ⟨z, hz⟩
    have hz_last : z (Fin.last ν) = 1 := makeSuitable_last_eq_one P0 a z hz
    have hz_pos : ∃ i : Fin (ν + 1), 1 ≤ z i := ⟨Fin.last ν, by omega⟩
    let Z : ℕ := 1 + ∑ i : Fin (ν + 1), z i
    obtain ⟨f, hfZ, hf1, _, ⟨kb, hkb⟩⟩ := CodingData.exists_large_f_pow_two_sq a Z
    have hz_lt : ∀ i : Fin (ν + 1), z i < CodingData.bVal a f := by
      intro i
      have hle1 : z i ≤ ∑ j : Fin (ν + 1), z j :=
        Finset.single_le_sum (f := fun j => z j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hb_gt_f : f < CodingData.bVal a f := by unfold CodingData.bVal; nlinarith only [hf1]
      omega
    obtain ⟨g, hbg, hg_lt, hdvd⟩ := D.coding_theorem_forward hf1 hkb hz_lt hz_pos hz
    obtain ⟨hXb, hYb, hY256⟩ := D.xy_lower_bounds a f g hf1
    have hb1 : 1 ≤ CodingData.bVal a f := by unfold CodingData.bVal; omega
    have hg1 : 1 ≤ g := le_trans hb1 hbg
    obtain ⟨h, k, l, w, x, y, hl1, hx1, hDFI, hUVJ, hdiv, htight, hJ1⟩ :=
      bridge_theorem_forward hb1 hkb (by omega) hYb hY256 hg1 hdvd
    -- Combine into M3Poly to obtain n : ℕ
    have hX_eval : MvPolynomial.eval (CodingData.env3 a f g) D.XPoly = (D.XVal a f g : ℤ) :=
      D.eval_XPoly a f g hf1
    set bZ : ℤ := (CodingData.bVal a f : ℤ)
    set XZ : ℤ := (D.XVal a f g : ℤ)
    set YZ : ℤ := (D.YVal a f : ℤ)
    set μN : ℕ := D.γ * (CodingData.bVal a f) ^ D.α
    have hμ_cast : (μN : ℤ) = (D.γ : ℤ) * bZ ^ D.α := by dsimp only [μN, bZ]; push_cast; rfl
    set U : ℤ := 2 * (l : ℤ) * XZ * YZ
    set V : ℤ := 4 * (g : ℤ) * (w : ℤ) * YZ
    set A : ℤ := U * (V + 1)
    set B : ℤ := 2 * XZ + 1
    set C : ℤ := B + (A - 2) * (h : ℤ)
    set D0 : ℤ := (A ^ 2 - 4) * C ^ 2 + 4
    set E : ℤ := C ^ 2 * D0 * (x : ℤ)
    set F : ℤ := 4 * (A ^ 2 - 4) * E ^ 2 + 1
    set G : ℤ := 1 + C * D0 * F - 2 * (A + 2) * (A - 2) ^ 2 * E ^ 2
    set H : ℤ := C + B * F + (2 * (y : ℤ) + 1) * C * F
    set I : ℤ := (G ^ 2 - 1) * H ^ 2 + 1
    set J : ℤ := XZ + 1 + (k : ℤ) * (U ^ 2 * V - 2)
    set A2 : ℤ := D0 * F * I
    set A3 : ℤ := (U ^ 4 * V ^ 2 - 4) * J ^ 2 + 4
    set S : ℤ := 2 * A - 5
    set T : ℤ := 3 * bZ * (w : ℤ) * C - 2 * (bZ ^ 2 * (w : ℤ) ^ 2 - 1)
    set R : ℤ := (f : ℤ) ^ 2 * (l : ℤ) ^ 2 * (x : ℤ) ^ 2 *
      (8 * (μN : ℤ) ^ 3 * (g : ℤ) * J ^ 2 - (g : ℤ) ^ 2 * (32 * (C - (l : ℤ) * J * YZ) ^ 2 * (μN : ℤ) ^ 3 + (g : ℤ) ^ 2 * J ^ 2))
    have hS_ne : S ≠ 0 := by dsimp only [S]; omega
    have hR_pos : 0 < R := R_pos_forward hf1 hl1 hx1 hg1 hg_lt hJ1 htight
    obtain ⟨n, hn⟩ := (M3Poly_iff (A1 := 1) (A2 := A2) (A3 := A3) (S := S) (T := T) (R := R) hS_ne).mp
      ⟨⟨1, by norm_num⟩, hDFI, hUVJ, hdiv, hR_pos⟩
    let u : Fin 9 → ℕ := ![f, g, h, k, l, w, x, y, n]
    refine ⟨u, ?_⟩
    rw [finCons_eq_env10]
    have hu : env10 a (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) (u 8) =
        env10 a f g h k l w x y n := rfl
    rw [hu, eval_QPoly]
    dsimp only
    rw [hX_eval, ← hμ_cast]
    have hev : (fun i : Fin 7 =>
        match i with | 0 => (1 : ℤ) | 1 => A2 | 2 => A3 | 3 => S | 4 => T | 5 => R | 6 => (n : ℤ)) =
        ![1, A2, A3, S, T, R, (n : ℤ)] := by
      ext i; fin_cases i <;> rfl
    rw [← hev]
    exact hn
  · -- Converse: QPoly D(a, u) = 0 → ∃ z, P(a, z) = 0
    rintro ⟨u, hu⟩
    rw [finCons_eq_env10] at hu
    set f := u 0
    set g := u 1
    set h := u 2
    set k := u 3
    set l := u 4
    set w := u 5
    set x := u 6
    set y := u 7
    set n := u 8
    rw [eval_QPoly] at hu
    dsimp only at hu
    set bZ : ℤ := (CodingData.bVal a f : ℤ)
    set XZ : ℤ := MvPolynomial.eval (CodingData.env3 a f g) D.XPoly
    set YZ : ℤ := (D.YVal a f : ℤ)
    set μN : ℕ := D.γ * (CodingData.bVal a f) ^ D.α
    have hμ_cast : (μN : ℤ) = (D.γ : ℤ) * bZ ^ D.α := by dsimp only [μN, bZ]; push_cast; rfl
    set U : ℤ := 2 * (l : ℤ) * XZ * YZ
    set V : ℤ := 4 * (g : ℤ) * (w : ℤ) * YZ
    set A : ℤ := U * (V + 1)
    set B : ℤ := 2 * XZ + 1
    set C : ℤ := B + (A - 2) * (h : ℤ)
    set D0 : ℤ := (A ^ 2 - 4) * C ^ 2 + 4
    set E : ℤ := C ^ 2 * D0 * (x : ℤ)
    set F : ℤ := 4 * (A ^ 2 - 4) * E ^ 2 + 1
    set G : ℤ := 1 + C * D0 * F - 2 * (A + 2) * (A - 2) ^ 2 * E ^ 2
    set H : ℤ := C + B * F + (2 * (y : ℤ) + 1) * C * F
    set I : ℤ := (G ^ 2 - 1) * H ^ 2 + 1
    set J : ℤ := XZ + 1 + (k : ℤ) * (U ^ 2 * V - 2)
    set A2 : ℤ := D0 * F * I
    set A3 : ℤ := (U ^ 4 * V ^ 2 - 4) * J ^ 2 + 4
    set S : ℤ := 2 * A - 5
    set T : ℤ := 3 * bZ * (w : ℤ) * C - 2 * (bZ ^ 2 * (w : ℤ) ^ 2 - 1)
    set R : ℤ := (f : ℤ) ^ 2 * (l : ℤ) ^ 2 * (x : ℤ) ^ 2 *
      (8 * (μN : ℤ) ^ 3 * (g : ℤ) * J ^ 2 - (g : ℤ) ^ 2 * (32 * (C - (l : ℤ) * J * YZ) ^ 2 * (μN : ℤ) ^ 3 + (g : ℤ) ^ 2 * J ^ 2))
    have hS_ne : S ≠ 0 := by dsimp only [S]; omega
    rw [← hμ_cast] at hu
    have hev : (fun i : Fin 7 =>
        match i with | 0 => (1 : ℤ) | 1 => A2 | 2 => A3 | 3 => S | 4 => T | 5 => R | 6 => (n : ℤ)) =
        ![1, A2, A3, S, T, R, (n : ℤ)] := by
      ext i; fin_cases i <;> rfl
    have hu' : MvPolynomial.eval (fun i : Fin 7 =>
        match i with | 0 => 1 | 1 => A2 | 2 => A3 | 3 => S | 4 => T | 5 => R | 6 => (n : ℤ)) M3Poly = 0 := by
      rw [hev]
      exact hu
    obtain ⟨_, hDFI, hUVJ, hdiv, hR_pos⟩ :=
      (M3Poly_iff (A1 := 1) (A2 := A2) (A3 := A3) (S := S) (T := T) (R := R) hS_ne).mpr ⟨n, hu'⟩
    have hμ1 : 1 ≤ μN := by
      have hγ1 : 1 ≤ D.γ := by
        unfold CodingData.γ
        exact Nat.one_le_pow _ _ (by have := D.β_ge_four; omega)
      have hb1 : 1 ≤ CodingData.bVal a f := by unfold CodingData.bVal; omega
      have hbpow : 1 ≤ (CodingData.bVal a f) ^ D.α := Nat.one_le_pow _ _ hb1
      dsimp only [μN]
      exact Nat.mul_pos hγ1 hbpow
    obtain ⟨hf1, hl1, hx1, hg1, hg_lt, h4Δ⟩ := R_pos_converse hμ1 hR_pos
    have hX_eq : XZ = (D.XVal a f g : ℤ) := D.eval_XPoly a f g hf1
    obtain ⟨hXb, hYb, hY256⟩ := D.xy_lower_bounds a f g hf1
    have hDFI' : ∃ s : ℕ,
        let U' : ℤ := 2 * l * D.XVal a f g * D.YVal a f
        let V' : ℤ := 4 * g * w * D.YVal a f
        let A' : ℤ := U' * (V' + 1)
        let B' : ℤ := 2 * D.XVal a f g + 1
        let C' : ℤ := B' + (A' - 2) * h
        let D' : ℤ := (A' ^ 2 - 4) * C' ^ 2 + 4
        let E' : ℤ := C' ^ 2 * D' * x
        let F' : ℤ := 4 * (A' ^ 2 - 4) * E' ^ 2 + 1
        let G' : ℤ := 1 + C' * D' * F' - 2 * (A' + 2) * (A' - 2) ^ 2 * E' ^ 2
        let H' : ℤ := C' + B' * F' + (2 * y + 1) * C' * F'
        let I' : ℤ := (G' ^ 2 - 1) * H' ^ 2 + 1
        D' * F' * I' = (s : ℤ) ^ 2 := by
      dsimp only
      rw [← hX_eq]
      exact hDFI
    have hUVJ' : ∃ s : ℕ,
        let U' : ℤ := 2 * l * D.XVal a f g * D.YVal a f
        let V' : ℤ := 4 * g * w * D.YVal a f
        let J' : ℤ := D.XVal a f g + 1 + k * (U' ^ 2 * V' - 2)
        (U' ^ 4 * V' ^ 2 - 4) * J' ^ 2 + 4 = (s : ℤ) ^ 2 := by
      dsimp only
      rw [← hX_eq]
      exact hUVJ
    have hdiv' :
        let U' : ℤ := 2 * l * D.XVal a f g * D.YVal a f
        let V' : ℤ := 4 * g * w * D.YVal a f
        let A' : ℤ := U' * (V' + 1)
        let B' : ℤ := 2 * D.XVal a f g + 1
        let C' : ℤ := B' + (A' - 2) * h
        (2 * A' - 5) ∣ (3 * (CodingData.bVal a f : ℤ) * (w : ℤ) * C' -
          2 * ((CodingData.bVal a f : ℤ) ^ 2 * (w : ℤ) ^ 2 - 1)) := by
      dsimp only
      rw [← hX_eq]
      exact hdiv
    have hweak' :
        let U' : ℤ := 2 * l * D.XVal a f g * D.YVal a f
        let V' : ℤ := 4 * g * w * D.YVal a f
        let A' : ℤ := U' * (V' + 1)
        let B' : ℤ := 2 * D.XVal a f g + 1
        let C' : ℤ := B' + (A' - 2) * h
        let J' : ℤ := D.XVal a f g + 1 + k * (U' ^ 2 * V' - 2)
        4 * (C' - (l : ℤ) * J' * (D.YVal a f : ℤ)) ^ 2 < J' ^ 2 := by
      dsimp only
      rw [← hX_eq]
      exact h4Δ
    obtain ⟨⟨kb, hkb⟩, hdvd⟩ :=
      bridge_theorem_converse hXb hYb hY256 hg1 hl1 hx1 hDFI' hUVJ' hdiv' hweak'
    have hg_lt' : g < 2 * D.γ * (CodingData.bVal a f) ^ D.α := by
      dsimp only [μN] at hg_lt; linarith only [hg_lt]
    obtain ⟨z, _, hzP⟩ := D.coding_theorem_converse hf1 hkb hg_lt' hdvd
    exact ⟨z, hzP⟩

/-- Every unary primitive recursive function `f : ℕ → ℕ` has a Diophantine graph representation
with `11` total unknowns (`2` graph coordinates `(x, y)` and `9` auxiliary unknowns). -/
theorem primrec_graph_eleven_unknowns (f : ℕ → ℕ) (hf : Nat.Primrec f) :
    OMA.S_mo_116779.DiophantineGraphRepresentationIn 11 f := by
  obtain ⟨ν, P0, hP0⟩ := primrec_exists_mvPolynomial hf
  obtain ⟨Q, hQ⟩ := nine_unknowns_reduction P0
  let subst : Fin 10 → MvPolynomial ((Fin 2) ⊕ (Fin 9)) ℤ :=
    Fin.cases
      ((MvPolynomial.X (Sum.inl 0) + MvPolynomial.X (Sum.inl 1)) ^ 2 +
        3 * MvPolynomial.X (Sum.inl 0) + MvPolynomial.X (Sum.inl 1))
      (fun j : Fin 9 => MvPolynomial.X (Sum.inr j))
  let finalPoly : MvPolynomial ((Fin 2) ⊕ (Fin 9)) ℤ := MvPolynomial.bind₁ subst Q
  refine ⟨9, mvPolynomialToPoly finalPoly, rfl, fun x y => ?_⟩
  rw [hP0 x y, hQ (pairCode x y)]
  refine exists_congr fun u => ?_
  rw [mvPolynomialToPoly_apply]
  dsimp only [finalPoly]
  rw [mvPoly_eval_bind₁]
  have hcomp : (fun i : Fin 10 => MvPolynomial.eval (fun j => ((Sum.elim (OMA.S_mo_116779.graphPair x y) u j : ℕ) : ℤ)) (subst i)) =
      Fin.cons (pairCode x y : ℤ) (fun i : Fin 9 => (u i : ℤ)) := by
    ext i
    cases i using Fin.cases with
    | zero => simp [subst, OMA.S_mo_116779.graphPair, pairCode]
    | succ j => simp [subst]
  rw [hcomp]

end MO116779

theorem OMA.solution : type_of% @OMA.S_mo_116779.main := by
  exact ⟨11, by norm_num, MO116779.primrec_graph_eleven_unknowns⟩
