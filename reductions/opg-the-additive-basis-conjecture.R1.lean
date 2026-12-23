import OMAStatements.S_opg_the_additive_basis_conjecture

-- Reduction opg-the-additive-basis-conjecture.R1 of The additive basis conjecture
-- Credit: @minimumnz

/-!
Equivalence-Preserving Structural Reduction of the Jaeger-Linial-Payan-Tarsi (1992)
Additive Basis Conjecture

What this file proves unconditionally:
1. Complete Resolution for p = 2 with Sharp Constant c(2) = 1 (additive_basis_prime_two):
   Over ZMod 2, a single linear basis of (ZMod 2)^n is already an additive basis in every
   dimension n >= 0.
2. Finite-Difference Group-Algebra Socle Theorem and Transversal Additive Basis Bound
   (diffOp_pow_prime_eq_zero, diffList_socle_eq_one, diffList_len_succ_eq_zero,
   transversal_additive_basis_linear, additive_basis_linear_dim):
   Using difference operators (diffOp w f)(v) = f(v - w) - f(v) on (ZMod p)^n -> ZMod p,
   we prove Fermat nilpotency (diffOp w)^p = 0, socle evaluation prod_k (diffOp e_k)^(p-1) delta_0 = 1,
   vanishing of all difference products of length (p - 1) * n + 1, and telescoping basis
   generation of augmentation differences. As a consequence, from ANY (p - 1) * n linear bases
   of (ZMod p)^n one can select a single vector per basis whose subset sums cover all of (ZMod p)^n.
3. Complete Resolution of Dimensions n <= 1 for All Primes p (additive_basis_dim_le_one) and
   Sharp Universal Lower Bound c(p) >= p - 1 (not_additive_basis_of_lt_pred_prime):
   Specializing the transversal theorem to n = 1 resolves dimensions n <= 1 for every prime p with
   c = p - 1, and taking c < p - 1 copies of the standard basis proves c(p) >= p - 1 for every
   prime p and every dimension n >= 1.
4. GL_n(ZMod p) Change-of-Basis Normalization (wlog_first_basis_std) and Dimension Monotonicity
   (additive_basis_mono_dim):
   Via linear equivalences induced by (b 0).repr, the general problem at c >= 1 is equivalent to
   the normalized form with first basis b 0 = Pi.basisFun (ZMod p) (Fin n), and validity at
   dimension N implies validity at every smaller dimension n <= N by standard-basis block padding.

Remaining equivalence-preserving prime split (p >= 3, n >= 2, normalized with b 0 = Pi.basisFun):
* H1: p = 3, dimensions n >= 2, normalized with first basis Pi.basisFun (the weak 3-flow prime of
  Jaeger-Linial-Payan-Tarsi 1992; proved with c(3) = 4 by Yang Yu, arXiv:2510.01300).
* H2: primes p >= 5, dimensions n >= 2, normalized with first basis Pi.basisFun (the open core of
  the Additive Basis Conjecture).
-/

namespace OMA.R_opg_the_additive_basis_conjecture_R1

open scoped Classical BigOperators

/-! Section 1: Complete Resolution for p = 2 (c(2) = 1) and Dimension n = 0 -/

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem additive_basis_dim_zero (p c : ℕ)
    (b : Fin c → Module.Basis (Fin 0) (ZMod p) (Fin 0 → ZMod p))
    (v : Fin 0 → ZMod p) :
    ∃ S : Finset (Fin c × Fin 0), ∑ x ∈ S, b x.1 x.2 = v := by
  refine ⟨∅, ?_⟩
  ext k
  exact Fin.elim0 k

private theorem additive_basis_prime_two (n : ℕ)
    (b : Fin 1 → Module.Basis (Fin n) (ZMod 2) (Fin n → ZMod 2))
    (v : Fin n → ZMod 2) :
    ∃ S : Finset (Fin 1 × Fin n), ∑ x ∈ S, b x.1 x.2 = v := by
  let coords : Fin n → ZMod 2 := (b 0).repr v
  let J : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => coords j = 1)
  let emb : Fin n ↪ Fin 1 × Fin n := ⟨fun j => (0, j), fun _ _ h => congrArg Prod.snd h⟩
  refine ⟨J.map emb, ?_⟩
  rw [Finset.sum_map]
  conv_rhs => rw [← (b 0).sum_repr v]
  dsimp only [emb, Function.Embedding.coeFn_mk]
  have hsplit : (∑ j : Fin n, (b 0).repr v j • b 0 j) =
      ∑ j ∈ J, b 0 j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => coords j = 1)]
    have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin n => coords j = 1),
        (b 0).repr v j • b 0 j) = ∑ j ∈ J, b 0 j := by
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hcj : (b 0).repr v j = 1 := (Finset.mem_filter.mp hj).2
      rw [hcj, one_smul]
    have h0 : (∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ coords j = 1),
        (b 0).repr v j • b 0 j) = 0 := by
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hnot1 : coords j ≠ 1 := (Finset.mem_filter.mp hj).2
      rcases zmod2_eq_zero_or_one (coords j) with hz | ho
      · change (b 0).repr v j = 0 at hz
        rw [hz, zero_smul]
      · exact absurd ho hnot1
    rw [h1, h0, add_zero]
  exact hsplit.symm

/-! Section 2: Finite-Difference Group-Algebra Socle Proof of the Transversal Bound c = (p - 1) * n -/

private def shiftMap {p n : ℕ} (u : Fin n → ZMod p) :
    ((Fin n → ZMod p) → ZMod p) →ₗ[ZMod p] ((Fin n → ZMod p) → ZMod p) where
  toFun f v := f (v - u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem shiftMap_zero_apply {p n : ℕ} (f : (Fin n → ZMod p) → ZMod p) :
    shiftMap (0 : Fin n → ZMod p) f = f := by
  ext v
  simp [shiftMap]

private theorem shiftMap_add_apply {p n : ℕ} (u w : Fin n → ZMod p)
    (f : (Fin n → ZMod p) → ZMod p) :
    shiftMap u (shiftMap w f) = shiftMap (u + w) f := by
  ext v
  simp [shiftMap, sub_sub]

private def diffOp {p n : ℕ} (w : Fin n → ZMod p) :
    ((Fin n → ZMod p) → ZMod p) →ₗ[ZMod p] ((Fin n → ZMod p) → ZMod p) :=
  shiftMap w - LinearMap.id

private theorem diffOp_apply {p n : ℕ} (w : Fin n → ZMod p)
    (f : (Fin n → ZMod p) → ZMod p) (v : Fin n → ZMod p) :
    diffOp w f v = f (v - w) - f v :=
  rfl

private theorem diffOp_zero {p n : ℕ} :
    diffOp (0 : Fin n → ZMod p) = 0 := by
  ext f v
  simp [diffOp_apply]

private theorem diffOp_comm {p n : ℕ} (u w : Fin n → ZMod p) :
    (diffOp u).comp (diffOp w) = (diffOp w).comp (diffOp u) := by
  ext f v
  simp only [LinearMap.comp_apply, diffOp_apply]
  have h1 : v - u - w = v - w - u := by abel
  rw [h1]
  ring

private theorem shiftMap_comm_diffOp_apply {p n : ℕ} (u w : Fin n → ZMod p)
    (f : (Fin n → ZMod p) → ZMod p) :
    diffOp w (shiftMap u f) = shiftMap u (diffOp w f) := by
  ext v
  simp only [shiftMap, LinearMap.coe_mk, AddHom.coe_mk, diffOp_apply]
  have h1 : v - w - u = v - u - w := by abel
  rw [h1]

private theorem diffOp_add_vec {p n : ℕ} (u w : Fin n → ZMod p)
    (f : (Fin n → ZMod p) → ZMod p) :
    diffOp (u + w) f = shiftMap w (diffOp u f) + diffOp w f := by
  ext v
  simp only [diffOp_apply, Pi.add_apply, shiftMap, LinearMap.coe_mk, AddHom.coe_mk]
  have h1 : v - w - u = v - (u + w) := by abel
  rw [h1]
  ring

private def diffList {p n : ℕ} :
    List (Fin n → ZMod p) →
      ((Fin n → ZMod p) → ZMod p) →ₗ[ZMod p] ((Fin n → ZMod p) → ZMod p)
  | [] => LinearMap.id
  | w :: ws => (diffOp w).comp (diffList ws)

private theorem diffList_append {p n : ℕ} (L₁ L₂ : List (Fin n → ZMod p)) :
    diffList (L₁ ++ L₂) = (diffList L₁).comp (diffList L₂) := by
  induction L₁ with
  | nil => rfl
  | cons w ws ih =>
      simp only [List.cons_append, diffList, ih]
      rfl

private theorem diffList_perm {p n : ℕ} {L₁ L₂ : List (Fin n → ZMod p)}
    (h : L₁.Perm L₂) : diffList L₁ = diffList L₂ := by
  induction h with
  | nil => rfl
  | cons w _ ih => simp only [diffList, ih]
  | swap u w L =>
      simp only [diffList]
      rw [← LinearMap.comp_assoc, diffOp_comm w u, LinearMap.comp_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Explicit binomial expansion of m-fold iterated difference `(diffOp w)^m`. -/
private theorem diffList_replicate_apply {p n : ℕ} (w : Fin n → ZMod p) (m : ℕ)
    (f : (Fin n → ZMod p) → ZMod p) (v : Fin n → ZMod p) :
    diffList (List.replicate m w) f v =
      ∑ r ∈ Finset.range (m + 1),
        ((-1 : ZMod p) ^ (m - r)) * (m.choose r : ZMod p) * f (v - (r : ZMod p) • w) := by
  induction m generalizing v with
  | zero =>
      simp [diffList]
  | succ m ih =>
      simp only [List.replicate_succ, diffList, LinearMap.comp_apply, diffOp_apply]
      rw [ih (v - w), ih v]
      have hfirst :
          (∑ r ∈ Finset.range (m + 1),
            ((-1 : ZMod p) ^ (m - r)) * (m.choose r : ZMod p) *
              f (v - w - (r : ZMod p) • w)) =
          ∑ r ∈ Finset.range (m + 1),
            ((-1 : ZMod p) ^ (m - r)) * (m.choose r : ZMod p) *
              f (v - ((r + 1 : ℕ) : ZMod p) • w) := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        congr 2
        rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        abel
      rw [hfirst]
      rw [Finset.sum_range_succ' _ (m + 1)]
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        Nat.cast_zero, zero_smul, sub_zero]
      rw [Finset.sum_range_succ _ m]
      simp only [Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one]
      conv_lhs =>
        arg 2
        rw [Finset.sum_range_succ' _ m]
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
        Nat.cast_zero, zero_smul, sub_zero]
      rw [Finset.sum_range_succ _ m]
      simp only [Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one]
      have hmid :
          (∑ k ∈ Finset.range m,
            ((-1 : ZMod p) ^ (m - k)) * (m.choose k : ZMod p) *
              f (v - ((k + 1 : ℕ) : ZMod p) • w)) -
          (∑ k ∈ Finset.range m,
            ((-1 : ZMod p) ^ (m - (k + 1))) * (m.choose (k + 1) : ZMod p) *
              f (v - ((k + 1 : ℕ) : ZMod p) • w)) =
          ∑ k ∈ Finset.range m,
            ((-1 : ZMod p) ^ (m + 1 - (k + 1))) * ((m + 1).choose (k + 1) : ZMod p) *
              f (v - ((k + 1 : ℕ) : ZMod p) • w) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun k hk => ?_)
        have hlt : k < m := Finset.mem_range.mp hk
        have hsub1 : m + 1 - (k + 1) = m - k := Nat.succ_sub_succ m k
        have hsub2 : m - k = (m - (k + 1)) + 1 := by omega
        have hch_nat : (m + 1).choose (k + 1) = m.choose k + m.choose (k + 1) :=
          Nat.choose_succ_succ m k
        have hch : ((m + 1).choose (k + 1) : ZMod p) =
            (m.choose k : ZMod p) + (m.choose (k + 1) : ZMod p) := by
          rw [hch_nat, Nat.cast_add]
        rw [hsub1, hch, hsub2, pow_succ]
        ring
      have hbot : (-1 : ZMod p) ^ (m + 1) = -((-1 : ZMod p) ^ m) := by
        rw [pow_succ]; ring
      rw [hbot]
      linear_combination hmid

/-- Fermat nilpotency: `(diffOp w)^p = 0` over `ZMod p` for every prime `p`. -/
private theorem diffOp_pow_prime_eq_zero {p n : ℕ} (hp : p.Prime) (w : Fin n → ZMod p) :
    diffList (List.replicate p w) = 0 := by
  ext f v
  rw [diffList_replicate_apply w p f v, LinearMap.zero_apply, Pi.zero_apply]
  let g : ℕ → ZMod p :=
    fun r => ((-1 : ZMod p) ^ (p - r)) * (p.choose r : ZMod p) * f (v - (r : ZMod p) • w)
  change (∑ r ∈ Finset.range (p + 1), g r) = 0
  rw [Finset.sum_range_succ g p]
  rcases Nat.exists_eq_succ_of_ne_zero hp.ne_zero with ⟨q, hq⟩
  have hrange : Finset.range p = Finset.range (q + 1) := congrArg Finset.range hq
  rw [hrange, Finset.sum_range_succ' g q]
  dsimp only [g]
  simp only [Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one,
    CharP.cast_eq_zero (ZMod p) p, zero_smul, sub_zero,
    Nat.sub_zero, Nat.choose_zero_right, mul_one, Nat.cast_zero]
  have hmid :
      (∑ k ∈ Finset.range q,
        ((-1 : ZMod p) ^ (p - (k + 1))) * (p.choose (k + 1) : ZMod p) *
          f (v - ((k + 1 : ℕ) : ZMod p) • w)) = 0 := by
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have hlt : k + 1 < p := by
      have := Finset.mem_range.mp hk
      omega
    have hdvd : p ∣ p.choose (k + 1) := hp.dvd_choose_self (Nat.succ_ne_zero k) hlt
    have hcz : (p.choose (k + 1) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [hcz, mul_zero, zero_mul]
  rw [hmid, zero_add]
  have hsign : (-1 : ZMod p) ^ p + 1 = 0 := by
    rcases hp.eq_two_or_odd' with rfl | hodd
    · decide
    · rw [hodd.neg_one_pow, neg_add_cancel]
  calc (-1 : ZMod p) ^ p * f v + f v
      = ((-1 : ZMod p) ^ p + 1) * f v := by ring
    _ = 0 := by rw [hsign, zero_mul]

/-- Alternating binomial identity mod p: `(-1)^(p - 1 - r) * choose(p - 1, r) = 1` in `ZMod p`. -/
private theorem alt_choose_pred_prime {p : ℕ} (hp : p.Prime) :
    ∀ r : ℕ, r ≤ p - 1 →
      ((-1 : ZMod p) ^ (p - 1 - r)) * ((p - 1).choose r : ZMod p) = 1 := by
  intro r
  induction r with
  | zero =>
      intro _
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
      rcases hp.eq_two_or_odd' with rfl | hodd
      · decide
      · rcases hodd with ⟨m, hm⟩
        have h2m : p - 1 = 2 * m := by omega
        rw [h2m, pow_mul]
        norm_num
  | succ r ih =>
      intro hr
      have hprev := ih (Nat.le_of_succ_le hr)
      have hlt : r + 1 < p := by have := hp.pos; omega
      have hdvd : p ∣ p.choose (r + 1) := hp.dvd_choose_self (Nat.succ_ne_zero r) hlt
      have hcz : (p.choose (r + 1) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      have hp_eq : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.pos).symm
      have hpascal : ((p - 1).choose r : ZMod p) + ((p - 1).choose (r + 1) : ZMod p) = 0 := by
        have hc : p.choose (r + 1) = (p - 1).choose r + (p - 1).choose (r + 1) := by
          conv_lhs => rw [hp_eq]
          exact Nat.choose_succ_succ (p - 1) r
        rw [← Nat.cast_add, ← hc, hcz]
      have hch_neg : ((p - 1).choose (r + 1) : ZMod p) = -((p - 1).choose r : ZMod p) :=
        eq_neg_of_add_eq_zero_right hpascal
      have hsub : p - 1 - r = (p - 1 - (r + 1)) + 1 := by omega
      rw [hsub, pow_succ] at hprev
      rw [hch_neg]
      linear_combination hprev

/-- Fiber summation formula: `(diffOp w)^(p - 1) f v = sum_{r < p} f (v - r • w)`. -/
private theorem diffOp_pow_pred_prime_apply {p n : ℕ} (hp : p.Prime)
    (w : Fin n → ZMod p) (f : (Fin n → ZMod p) → ZMod p) (v : Fin n → ZMod p) :
    diffList (List.replicate (p - 1) w) f v =
      ∑ r ∈ Finset.range p, f (v - (r : ZMod p) • w) := by
  rw [diffList_replicate_apply w (p - 1) f v]
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
  rw [hp1]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  have hle : r ≤ p - 1 := by have := Finset.mem_range.mp hr; omega
  rw [alt_choose_pred_prime hp r hle, one_mul]

private def stdVec (p n : ℕ) (k : Fin n) : Fin n → ZMod p :=
  Pi.single k 1

private def delta0 (p n : ℕ) : (Fin n → ZMod p) → ZMod p :=
  fun v => if v = 0 then 1 else 0

private def indicatorFrom (p n m : ℕ) : (Fin n → ZMod p) → ZMod p :=
  fun v => if ∀ k : Fin n, m ≤ k.val → v k = 0 then 1 else 0

private def soclePrefix (p n : ℕ) : (m : ℕ) → m ≤ n → List (Fin n → ZMod p)
  | 0, _ => []
  | m + 1, hm =>
      List.replicate (p - 1) (stdVec p n ⟨m, hm⟩) ++ soclePrefix p n m (Nat.le_of_succ_le hm)

private theorem soclePrefix_length (p n : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ n), (soclePrefix p n m hm).length = (p - 1) * m
  | 0, _ => by simp [soclePrefix]
  | m + 1, hm => by
      simp only [soclePrefix, List.length_append, List.length_replicate,
        soclePrefix_length p n m (Nat.le_of_succ_le hm)]
      ring

private theorem diffList_soclePrefix_eq {p n : ℕ} (hp : p.Prime) :
    ∀ (m : ℕ) (hm : m ≤ n),
      diffList (soclePrefix p n m hm) (delta0 p n) = indicatorFrom p n m
  | 0, _ => by
      ext v
      simp only [soclePrefix, diffList, LinearMap.id_apply, delta0, indicatorFrom, Nat.zero_le,
        true_implies]
      have hiff : v = 0 ↔ ∀ k : Fin n, v k = 0 := ⟨fun h k => by simp [h], fun h => funext h⟩
      by_cases hv : v = 0
      · rw [if_pos hv, if_pos (hiff.mp hv)]
      · rw [if_neg hv, if_neg (fun h => hv (hiff.mpr h))]
  | m + 1, hm => by
      simp only [soclePrefix, diffList_append, LinearMap.comp_apply,
        diffList_soclePrefix_eq hp m (Nat.le_of_succ_le hm)]
      ext v
      rw [diffOp_pow_pred_prime_apply hp (stdVec p n ⟨m, hm⟩) (indicatorFrom p n m) v]
      dsimp only [indicatorFrom]
      by_cases hall : ∀ k : Fin n, m + 1 ≤ k.val → v k = 0
      · have : NeZero p := ⟨hp.ne_zero⟩
        rw [if_pos hall]
        rw [Finset.sum_eq_single_of_mem (v ⟨m, hm⟩).val
          (Finset.mem_range.mpr (ZMod.val_lt (v ⟨m, hm⟩)))]
        · rw [ZMod.natCast_zmod_val]
          refine if_pos (fun k hk => ?_)
          by_cases hkm : k = ⟨m, hm⟩
          · subst hkm
            simp [stdVec]
          · have hgt : m + 1 ≤ k.val := by
              have hne_val : k.val ≠ m := fun h => hkm (Fin.ext h)
              omega
            simp [stdVec, Pi.single_eq_of_ne hkm, hall k hgt]
        · intro r hr hne_r
          refine if_neg (fun hcond => ?_)
          have hkm := hcond ⟨m, hm⟩ (le_refl m)
          simp only [Pi.sub_apply, Pi.smul_apply, stdVec, Pi.single_eq_same, smul_eq_mul,
            mul_one] at hkm
          have hcast_eq : (r : ZMod p) = ((v ⟨m, hm⟩).val : ZMod p) := by
            rw [ZMod.natCast_zmod_val]
            exact (sub_eq_zero.mp hkm).symm
          have hr_lt : r < p := Finset.mem_range.mp hr
          have hv_lt : (v ⟨m, hm⟩).val < p := ZMod.val_lt (v ⟨m, hm⟩)
          rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hr_lt,
            Nat.mod_eq_of_lt hv_lt] at hcast_eq
          exact hne_r hcast_eq
      · rw [if_neg hall]
        refine Finset.sum_eq_zero (fun x _ => if_neg ?_)
        intro hcond
        apply hall
        intro k hk
        have hne : k ≠ ⟨m, hm⟩ := fun hEq => by
          have hval : k.val = m := congrArg Fin.val hEq
          omega
        have hk0 := hcond k (by omega)
        simpa [stdVec, Pi.single_eq_of_ne hne] using hk0

/-- Evaluating the full `(p - 1) * n` standard-basis socle difference on `delta0` gives `1`. -/
private theorem diffList_socle_eq_one {p n : ℕ} (hp : p.Prime) :
    diffList (soclePrefix p n n (le_refl n)) (delta0 p n) = fun _ => 1 := by
  rw [diffList_soclePrefix_eq hp n (le_refl n)]
  ext v
  simp only [indicatorFrom]
  refine if_pos (fun k hk => ?_)
  exact absurd hk (not_le_of_gt k.isLt)

/-- Sum of list element counts over a `Fintype` equals list length. -/
private theorem sum_count_univ {α : Type} [Fintype α] [DecidableEq α] (L : List α) :
    (∑ a : α, L.count a) = L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
      have hpoint : ∀ a : α, (x :: xs).count a = xs.count a + (if a = x then 1 else 0) := by
        intro a
        rw [List.count_cons]
        by_cases hxa : x = a
        · subst hxa; simp
        · simp [hxa, Ne.symm hxa]
      simp_rw [hpoint]
      rw [Finset.sum_add_distrib, ih]
      simp [List.length_cons]

/-- If `a` occurs at least `m` times in `L`, `L` is a permutation of `replicate m a ++ R`. -/
private theorem perm_replicate_append_of_le_count {α : Type} [DecidableEq α] (a : α) :
    ∀ (m : ℕ) (L : List α), m ≤ L.count a → ∃ R : List α, L.Perm (List.replicate m a ++ R)
  | 0, L, _ => ⟨L, List.Perm.refl L⟩
  | m + 1, L, hle => by
      have hpos : 0 < L.count a := by omega
      have hmem : a ∈ L := List.count_pos_iff.mp hpos
      have hp1 : L.Perm (a :: L.erase a) := List.perm_cons_erase hmem
      have hcnt : m ≤ (L.erase a).count a := by
        rw [List.count_erase_self]
        omega
      obtain ⟨R, hR⟩ := perm_replicate_append_of_le_count a m (L.erase a) hcnt
      refine ⟨R, hp1.trans ?_⟩
      simpa only [List.replicate_succ, List.cons_append] using hR.cons a

/-- Any product of more than `(p - 1) * n` standard-basis difference operators vanishes. -/
private theorem diffList_std_len_gt_eq_zero {p n : ℕ} (hp : p.Prime)
    (ks : List (Fin n)) (hlen : (p - 1) * n < ks.length) :
    diffList (ks.map (stdVec p n)) = 0 := by
  have hex : ∃ k₀ : Fin n, p ≤ ks.count k₀ := by
    by_contra hall
    push Not at hall
    have hsum_le : (∑ k : Fin n, ks.count k) ≤ ∑ _ : Fin n, (p - 1) :=
      Finset.sum_le_sum (fun k _ => Nat.le_sub_one_of_lt (hall k))
    rw [sum_count_univ ks, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm] at hsum_le
    omega
  rcases hex with ⟨k₀, hk₀⟩
  obtain ⟨R, hperm⟩ := perm_replicate_append_of_le_count k₀ p ks hk₀
  have hmap_perm :
      (ks.map (stdVec p n)).Perm
        (List.replicate p (stdVec p n k₀) ++ R.map (stdVec p n)) := by
    simpa [List.map_append, List.map_replicate] using hperm.map (stdVec p n)
  rw [diffList_perm hmap_perm, diffList_append, diffOp_pow_prime_eq_zero hp]
  ext f v
  simp

/-! Translation-Closed Submodule Generation for Arbitrary Linear Bases -/

private def transClosure {p n : ℕ}
    (S : Set ((Fin n → ZMod p) → ZMod p)) :
    Submodule (ZMod p) ((Fin n → ZMod p) → ZMod p) :=
  Submodule.span (ZMod p)
    { g | ∃ (u : Fin n → ZMod p) (f : (Fin n → ZMod p) → ZMod p), f ∈ S ∧ g = shiftMap u f }

private theorem mem_transClosure {p n : ℕ} {S : Set ((Fin n → ZMod p) → ZMod p)}
    {f : (Fin n → ZMod p) → ZMod p} (hf : f ∈ S) :
    f ∈ transClosure S :=
  Submodule.subset_span ⟨0, f, hf, (shiftMap_zero_apply f).symm⟩

private theorem shiftMap_mem_transClosure {p n : ℕ} {S : Set ((Fin n → ZMod p) → ZMod p)}
    (u : Fin n → ZMod p) {g : (Fin n → ZMod p) → ZMod p} (hg : g ∈ transClosure S) :
    shiftMap u g ∈ transClosure S := by
  have hle : transClosure S ≤ (transClosure S).comap (shiftMap u) := by
    rw [transClosure, Submodule.span_le]
    rintro _ ⟨w, f, hf, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, shiftMap_add_apply]
    exact Submodule.subset_span ⟨u + w, f, hf, rfl⟩
  exact hle hg

private theorem diffOp_mem_transClosure_image {p n : ℕ} {S : Set ((Fin n → ZMod p) → ZMod p)}
    (w : Fin n → ZMod p) {g : (Fin n → ZMod p) → ZMod p} (hg : g ∈ transClosure S) :
    diffOp w g ∈ transClosure (diffOp w '' S) := by
  have hle : transClosure S ≤ (transClosure (diffOp w '' S)).comap (diffOp w) := by
    rw [transClosure, Submodule.span_le]
    rintro _ ⟨u, f, hf, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, shiftMap_comm_diffOp_apply]
    exact Submodule.subset_span ⟨u, diffOp w f, ⟨f, hf, rfl⟩, rfl⟩
  exact hle hg

private theorem transClosure_bind {p n : ℕ}
    {S T : Set ((Fin n → ZMod p) → ZMod p)}
    (h : ∀ f ∈ S, f ∈ transClosure T) :
    transClosure S ≤ transClosure T := by
  rw [transClosure, Submodule.span_le]
  rintro _ ⟨u, f, hf, rfl⟩
  exact shiftMap_mem_transClosure u (h f hf)

private theorem transClosure_zero_eq {p n : ℕ}
    {S : Set ((Fin n → ZMod p) → ZMod p)} (h : ∀ f ∈ S, f = 0)
    {g : (Fin n → ZMod p) → ZMod p} (hg : g ∈ transClosure S) :
    g = 0 := by
  have hle : transClosure S ≤ ⊥ := by
    rw [transClosure, Submodule.span_le]
    rintro _ ⟨u, f, hf, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_bot, h f hf, map_zero]
  have hg_bot : g ∈ (⊥ : Submodule (ZMod p) ((Fin n → ZMod p) → ZMod p)) := hle hg
  rwa [Submodule.mem_bot] at hg_bot

/-- Any difference `diffOp u f` lies in the translation-closed span of `{diffOp (B j) f}`
for any linear basis `B` of `(ZMod p)^n`. -/
private theorem diffOp_mem_transClosure_basis {p n : ℕ} (hp : p.Prime)
    (B : Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p))
    (u : Fin n → ZMod p) (f : (Fin n → ZMod p) → ZMod p) :
    diffOp u f ∈ transClosure (Set.range (fun j : Fin n => diffOp (B j) f)) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  set M := transClosure (Set.range (fun j : Fin n => diffOp (B j) f))
  have h0 : diffOp (0 : Fin n → ZMod p) f ∈ M := by
    rw [diffOp_zero, LinearMap.zero_apply]
    exact M.zero_mem
  have hadd : ∀ a b : Fin n → ZMod p, diffOp a f ∈ M → diffOp b f ∈ M → diffOp (a + b) f ∈ M := by
    intro a b ha hb
    rw [diffOp_add_vec]
    exact M.add_mem (shiftMap_mem_transClosure b ha) hb
  have hnsmul : ∀ (m : ℕ) (w : Fin n → ZMod p), diffOp w f ∈ M → diffOp (m • w) f ∈ M := by
    intro m w hw
    induction m with
    | zero => simpa using h0
    | succ m ih =>
        rw [succ_nsmul]
        exact hadd (m • w) w ih hw
  have hsmul : ∀ (c : ZMod p) (w : Fin n → ZMod p), diffOp w f ∈ M → diffOp (c • w) f ∈ M := by
    intro c w hw
    have hc : c = (c.val : ZMod p) := (ZMod.natCast_zmod_val c).symm
    rw [hc, Nat.cast_smul_eq_nsmul]
    exact hnsmul c.val w hw
  have hsum : ∀ s : Finset (Fin n), diffOp (∑ j ∈ s, B.repr u j • B j) f ∈ M := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simpa using h0
    · intro j s hjs ih
      rw [Finset.sum_insert hjs]
      exact hadd _ _ (hsmul (B.repr u j) (B j) (mem_transClosure ⟨j, rfl⟩)) ih
  have hu : (∑ j : Fin n, B.repr u j • B j) = u := B.sum_repr u
  simpa [hu] using hsum Finset.univ

/-- Iterated basis replacement: `diffList (ofFn us) f` lies in the translation-closed span of
transversal difference lists `diffList (ofFn (fun i => b i (j i))) f`. -/
private theorem diffList_mem_transClosure_bases {p n : ℕ} (hp : p.Prime) :
    ∀ (m : ℕ) (us : Fin m → (Fin n → ZMod p))
      (b : Fin m → Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p))
      (f : (Fin n → ZMod p) → ZMod p),
      diffList (List.ofFn us) f ∈
        transClosure
          (Set.range (fun j : Fin m → Fin n => diffList (List.ofFn (fun i => b i (j i))) f))
  | 0, us, b, f => by
      simp only [List.ofFn_zero, diffList, LinearMap.id_apply]
      exact mem_transClosure ⟨Fin.elim0, by simp⟩
  | m + 1, us, b, f => by
      rw [List.ofFn_succ, diffList, LinearMap.comp_apply]
      let S' : Set ((Fin n → ZMod p) → ZMod p) :=
        Set.range (fun j' : Fin m → Fin n =>
          diffList (List.ofFn (fun i : Fin m => b i.succ (j' i))) f)
      have hih : diffList (List.ofFn (fun i : Fin m => us i.succ)) f ∈ transClosure S' :=
        diffList_mem_transClosure_bases hp m (fun i => us i.succ) (fun i => b i.succ) f
      have hstep1 : diffOp (us 0) (diffList (List.ofFn (fun i : Fin m => us i.succ)) f) ∈
          transClosure (diffOp (us 0) '' S') :=
        diffOp_mem_transClosure_image (us 0) hih
      refine transClosure_bind ?_ hstep1
      rintro _ ⟨g, ⟨j', rfl⟩, rfl⟩
      have hstep2 := diffOp_mem_transClosure_basis hp (b 0) (us 0)
        (diffList (List.ofFn (fun i : Fin m => b i.succ (j' i))) f)
      refine transClosure_bind ?_ hstep2
      rintro _ ⟨j₀, rfl⟩
      refine mem_transClosure ⟨Fin.cons j₀ j', ?_⟩
      dsimp only
      rw [List.ofFn_succ]
      simp [diffList]

/-- Any product of `(p - 1) * n + 1` arbitrary difference operators on `(ZMod p)^n` vanishes. -/
private theorem diffList_len_succ_eq_zero {p n : ℕ} (hp : p.Prime)
    (us : Fin ((p - 1) * n + 1) → (Fin n → ZMod p))
    (f : (Fin n → ZMod p) → ZMod p) :
    diffList (List.ofFn us) f = 0 := by
  let stdB : Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p) := Pi.basisFun (ZMod p) (Fin n)
  have hmem := diffList_mem_transClosure_bases hp ((p - 1) * n + 1) us (fun _ => stdB) f
  refine transClosure_zero_eq ?_ hmem
  rintro _ ⟨j, rfl⟩
  dsimp only
  have hmap : List.ofFn (fun i => stdB (j i)) = (List.ofFn j).map (stdVec p n) := by
    rw [← List.ofFn_comp']
    congr 1
    ext i
    simp [stdB, stdVec, Pi.basisFun_apply]
  rw [hmap, diffList_std_len_gt_eq_zero hp (List.ofFn j) (by simp)]
  rfl

/-- Nonvanishing of `diffList (I.map u) f v` on a nodup index list `I` produces an index subset
`A` supported in `I` with `f (v - sum_{i in A} u i) ≠ 0`. -/
private theorem exists_finset_of_diffList_map_ne_zero {p n D : ℕ}
    (u : Fin D → (Fin n → ZMod p)) (f : (Fin n → ZMod p) → ZMod p) :
    ∀ (I : List (Fin D)), I.Nodup →
      ∀ (v : Fin n → ZMod p), diffList (I.map u) f v ≠ 0 →
        ∃ A : Finset (Fin D), (∀ i ∈ A, i ∈ I) ∧ f (v - ∑ i ∈ A, u i) ≠ 0
  | [], _, v, hne => by
      simp only [List.map_nil, diffList, LinearMap.id_apply] at hne
      exact ⟨∅, fun _ hi => absurd hi (Finset.notMem_empty _), by simpa using hne⟩
  | idx :: rest, hnodup, v, hne => by
      rw [List.nodup_cons] at hnodup
      simp only [List.map_cons, diffList, LinearMap.comp_apply, diffOp_apply] at hne
      have hor : diffList (rest.map u) f (v - u idx) ≠ 0 ∨ diffList (rest.map u) f v ≠ 0 := by
        by_contra hboth
        push Not at hboth
        rw [hboth.1, hboth.2, sub_self] at hne
        exact hne rfl
      rcases hor with h1 | h2
      · obtain ⟨A, hA_sub, hA_ne⟩ :=
          exists_finset_of_diffList_map_ne_zero u f rest hnodup.2 (v - u idx) h1
        have hnotA : idx ∉ A := fun hmem => hnodup.1 (hA_sub idx hmem)
        refine ⟨insert idx A, ?_, ?_⟩
        · intro i hi
          rcases Finset.mem_insert.mp hi with rfl | hiA
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hA_sub i hiA)
        · rw [Finset.sum_insert hnotA]
          have hvec : v - (u idx + ∑ i ∈ A, u i) = v - u idx - ∑ i ∈ A, u i := by abel
          rwa [hvec]
      · obtain ⟨A, hA_sub, hA_ne⟩ :=
          exists_finset_of_diffList_map_ne_zero u f rest hnodup.2 v h2
        exact ⟨A, fun i hi => List.mem_cons_of_mem _ (hA_sub i hi), hA_ne⟩

/-- **Transversal Additive Basis Theorem** (Alon-Linial-Meshulam group-algebra socle bound):
For every prime `p`, every dimension `n`, and any `(p - 1) * n` linear bases of `(ZMod p)^n`,
there exists a transversal `j : Fin ((p - 1) * n) → Fin n` (one vector per basis) whose subset
sums cover every vector `v : Fin n → ZMod p`. -/
private theorem transversal_additive_basis_linear {p n : ℕ} (hp : p.Prime)
    (b : Fin ((p - 1) * n) → Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p)) :
    ∃ j : Fin ((p - 1) * n) → Fin n,
      ∀ v : Fin n → ZMod p,
        ∃ A : Finset (Fin ((p - 1) * n)), ∑ i ∈ A, b i (j i) = v := by
  have : Fact p.Prime := ⟨hp⟩
  let L₀ : List (Fin n → ZMod p) := soclePrefix p n n (le_refl n)
  have hlen₀ : L₀.length = (p - 1) * n := soclePrefix_length p n n (le_refl n)
  let us₀ : Fin ((p - 1) * n) → (Fin n → ZMod p) := fun i => L₀.get (Fin.cast hlen₀.symm i)
  have hofFn_us₀ : List.ofFn us₀ = L₀ := by
    apply List.ext_getElem
    · simp [hlen₀]
    · intro k hk₁ hk₂
      simp [us₀]
  have hmem := diffList_mem_transClosure_bases hp ((p - 1) * n) us₀ b (delta0 p n)
  rw [hofFn_us₀, diffList_socle_eq_one hp] at hmem
  have hex_j : ∃ j : Fin ((p - 1) * n) → Fin n,
      diffList (List.ofFn (fun i => b i (j i))) (delta0 p n) ≠ 0 := by
    by_contra hall0
    push Not at hall0
    have hzero : (fun _ : Fin n → ZMod p => (1 : ZMod p)) = 0 := by
      refine transClosure_zero_eq ?_ hmem
      rintro _ ⟨j, rfl⟩
      exact hall0 j
    have h10 : (1 : ZMod p) = 0 := congrFun hzero 0
    exact one_ne_zero h10
  rcases hex_j with ⟨j, hj_ne⟩
  let u : Fin ((p - 1) * n) → (Fin n → ZMod p) := fun i => b i (j i)
  let g : (Fin n → ZMod p) → ZMod p := diffList (List.ofFn u) (delta0 p n)
  have hg_ne : g ≠ 0 := hj_ne
  -- Show g is a nonzero constant function via vanishing of degree (p - 1) * n + 1
  have hdiff_g : ∀ w : Fin n → ZMod p, diffOp w g = 0 := by
    intro w
    let us_ext : Fin ((p - 1) * n + 1) → (Fin n → ZMod p) := Fin.cons w u
    have hvan := diffList_len_succ_eq_zero hp us_ext (delta0 p n)
    rw [List.ofFn_succ] at hvan
    simpa [us_ext, diffList, g] using hvan
  have hex_v₀ : ∃ v₀ : Fin n → ZMod p, g v₀ ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hg_ne (funext hno)
  rcases hex_v₀ with ⟨v₀, hv₀⟩
  have hg_all : ∀ v : Fin n → ZMod p, g v ≠ 0 := by
    intro v
    have hstep : diffOp (v₀ - v) g v₀ = 0 := congrFun (hdiff_g (v₀ - v)) v₀
    rw [diffOp_apply, sub_sub_cancel] at hstep
    have heq : g v = g v₀ := sub_eq_zero.mp hstep
    rw [heq]
    exact hv₀
  refine ⟨j, fun v => ?_⟩
  have hmap_finRange : (List.finRange ((p - 1) * n)).map u = List.ofFn u := by
    apply List.ext_getElem <;> simp
  have hgv : diffList ((List.finRange ((p - 1) * n)).map u) (delta0 p n) v ≠ 0 := by
    rw [hmap_finRange]
    exact hg_all v
  obtain ⟨A, _, hdelta_ne⟩ :=
    exists_finset_of_diffList_map_ne_zero u (delta0 p n)
      (List.finRange ((p - 1) * n)) (List.nodup_finRange _) v hgv
  dsimp only [delta0] at hdelta_ne
  by_cases hsub0 : v - ∑ i ∈ A, u i = 0
  · exact ⟨A, (sub_eq_zero.mp hsub0).symm⟩
  · rw [if_neg hsub0] at hdelta_ne
    exact absurd rfl hdelta_ne

/-- `(p - 1) * n` linear bases of `(ZMod p)^n` always form an additive basis. -/
private theorem additive_basis_linear_dim {p : ℕ} (hp : p.Prime) (n : ℕ)
    (b : Fin ((p - 1) * n) → Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p))
    (v : Fin n → ZMod p) :
    ∃ S : Finset (Fin ((p - 1) * n) × Fin n), ∑ x ∈ S, b x.1 x.2 = v := by
  obtain ⟨j, hj⟩ := transversal_additive_basis_linear hp b
  obtain ⟨A, hA⟩ := hj v
  let emb : Fin ((p - 1) * n) ↪ Fin ((p - 1) * n) × Fin n :=
    ⟨fun i => (i, j i), fun _ _ h => congrArg Prod.fst h⟩
  refine ⟨A.map emb, ?_⟩
  rw [Finset.sum_map]
  exact hA

/-! Section 3: Unconditional Resolution of Dimensions n <= 1 and Sharp Lower Bound c >= p - 1 -/

private theorem additive_basis_mono_count {p n c₁ c₂ : ℕ} (hc : c₁ ≤ c₂)
    (h1 : ∀ (b : Fin c₁ → Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p)) (v : Fin n → ZMod p),
      ∃ S : Finset (Fin c₁ × Fin n), ∑ x ∈ S, b x.1 x.2 = v)
    (b : Fin c₂ → Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p))
    (v : Fin n → ZMod p) :
    ∃ S : Finset (Fin c₂ × Fin n), ∑ x ∈ S, b x.1 x.2 = v := by
  obtain ⟨S₁, hS₁⟩ := h1 (fun i => b (Fin.castLE hc i)) v
  let emb : Fin c₁ × Fin n ↪ Fin c₂ × Fin n :=
    ⟨fun x => (Fin.castLE hc x.1, x.2),
     fun x y h => Prod.ext (Fin.castLE_injective hc (Prod.mk.inj h).1) (Prod.mk.inj h).2⟩
  refine ⟨S₁.map emb, ?_⟩
  rw [Finset.sum_map]
  exact hS₁

/-- For every prime `p`, every `c >= p - 1`, and every dimension `n <= 1`, any `c` linear bases
of `(ZMod p)^n` form an additive basis. -/
private theorem additive_basis_dim_le_one {p c n : ℕ} (hp : p.Prime)
    (hc : p - 1 ≤ c) (hn : n ≤ 1)
    (b : Fin c → Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p))
    (v : Fin n → ZMod p) :
    ∃ S : Finset (Fin c × Fin n), ∑ x ∈ S, b x.1 x.2 = v := by
  have hn_cases : n = 0 ∨ n = 1 := by omega
  rcases hn_cases with rfl | rfl
  · exact additive_basis_dim_zero p c b v
  · have hmul : (p - 1) * 1 ≤ c := by omega
    exact additive_basis_mono_count hmul (fun b' v' => additive_basis_linear_dim hp 1 b' v') b v

/-- **Sharp Universal Lower Bound `c(p) >= p - 1`**: for every prime `p`, every dimension `n >= 1`,
and every `c < p - 1`, `c` copies of the standard basis fail to represent `(p - 1) • e_0`. -/
private theorem not_additive_basis_of_lt_pred_prime {p n c : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) (hc : c < p - 1) :
    ∃ (b : Fin c → Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p)) (v : Fin n → ZMod p),
      ¬ ∃ S : Finset (Fin c × Fin n), ∑ x ∈ S, b x.1 x.2 = v := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let k₀ : Fin n := ⟨0, hn⟩
  let stdB : Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p) := Pi.basisFun (ZMod p) (Fin n)
  refine ⟨fun _ => stdB, Pi.single k₀ ((p - 1 : ℕ) : ZMod p), ?_⟩
  rintro ⟨S, hS⟩
  have hcoord : (∑ x ∈ S, stdB x.2) k₀ = ((p - 1 : ℕ) : ZMod p) := by
    have := congrFun hS k₀
    simpa [Pi.single_eq_same] using this
  rw [Finset.sum_apply] at hcoord
  let S₀ : Finset (Fin c × Fin n) := S.filter (fun x => x.2 = k₀)
  have hsum_eq : (∑ x ∈ S, stdB x.2 k₀) = (S₀.card : ZMod p) := by
    rw [← Finset.sum_filter_add_sum_filter_not S (fun x : Fin c × Fin n => x.2 = k₀)]
    have h1 : (∑ x ∈ S₀, stdB x.2 k₀) = (S₀.card : ZMod p) := by
      have hconst : ∀ x ∈ S₀, stdB x.2 k₀ = 1 := by
        intro x hx
        have hx2 : x.2 = k₀ := (Finset.mem_filter.mp hx).2
        simp [stdB, hx2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : (∑ x ∈ S.filter (fun x : Fin c × Fin n => ¬ x.2 = k₀), stdB x.2 k₀) = 0 := by
      refine Finset.sum_eq_zero (fun x hx => ?_)
      have hne : x.2 ≠ k₀ := (Finset.mem_filter.mp hx).2
      simp [stdB, Pi.single_eq_of_ne hne.symm]
    rw [h1, h2, add_zero]
  rw [hsum_eq] at hcoord
  have hS₀_le : S₀.card ≤ c := by
    let proj : Finset (Fin c) := S₀.image Prod.fst
    have hinj : Set.InjOn Prod.fst (S₀ : Set (Fin c × Fin n)) := by
      intro x hx y hy hfst
      have hx2 : x.2 = k₀ := (Finset.mem_filter.mp hx).2
      have hy2 : y.2 = k₀ := (Finset.mem_filter.mp hy).2
      exact Prod.ext hfst (hx2.trans hy2.symm)
    calc S₀.card
        = proj.card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Fintype.card (Fin c) := Finset.card_le_univ proj
      _ = c := Fintype.card_fin c
  have hlt1 : S₀.card < p := by have := hp.pos; omega
  have hlt2 : p - 1 < p := by have := hp.pos; omega
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hcoord
  omega

/-! Section 4: GL_n(ZMod p) First-Basis Normalization and Dimension Monotonicity -/

/-- WLOG normalization: for `c >= 1`, every tuple of `c` bases reduces via `(b 0).repr` to a tuple
whose `0`-th basis is the standard coordinate basis `Pi.basisFun (ZMod p) (Fin n)`. -/
private theorem wlog_first_basis_std {p n c : ℕ} (hc : 1 ≤ c)
    (hnorm : ∀ (b' : Fin c → Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p)),
      b' ⟨0, hc⟩ = Pi.basisFun (ZMod p) (Fin n) →
      ∀ v' : Fin n → ZMod p, ∃ S : Finset (Fin c × Fin n), ∑ x ∈ S, b' x.1 x.2 = v')
    (b : Fin c → Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p))
    (v : Fin n → ZMod p) :
    ∃ S : Finset (Fin c × Fin n), ∑ x ∈ S, b x.1 x.2 = v := by
  let i₀ : Fin c := ⟨0, hc⟩
  let e : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p) :=
    (b i₀).repr.trans (Finsupp.linearEquivFunOnFinite (ZMod p) (ZMod p) (Fin n))
  let b' : Fin c → Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p) :=
    fun i => (b i).map e
  have hb'0 : b' i₀ = Pi.basisFun (ZMod p) (Fin n) := by
    ext j k
    simp [b', e, Pi.basisFun_apply, Finsupp.single_apply, Pi.single_apply, eq_comm]
  obtain ⟨S, hS⟩ := hnorm b' hb'0 (e v)
  refine ⟨S, e.injective ?_⟩
  rw [map_sum]
  simpa [b'] using hS

/-- Dimension monotonicity: if `c` bases form an additive basis in dimension `N`, then `c` bases
also form an additive basis in every dimension `n <= N` via block-diagonal standard padding. -/
private theorem additive_basis_mono_dim {p c n N : ℕ} [Fact p.Prime] (hn : n ≤ N)
    (hN : ∀ (B : Fin c → Module.Basis (Fin N) (ZMod p) (Fin N → ZMod p)) (V : Fin N → ZMod p),
      ∃ S : Finset (Fin c × Fin N), ∑ x ∈ S, B x.1 x.2 = V)
    (b : Fin c → Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p))
    (v : Fin n → ZMod p) :
    ∃ S : Finset (Fin c × Fin n), ∑ x ∈ S, b x.1 x.2 = v := by
  let padVec (w : Fin n → ZMod p) : Fin N → ZMod p :=
    fun k => if hk : k.val < n then w ⟨k.val, hk⟩ else 0
  let projVec : (Fin N → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) :=
    { toFun := fun W j => W (Fin.castLE hn j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- Extend any linear equivalence on Fin n -> ZMod p by the identity on coordinates >= n
  let liftBasis (B₀ : Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p)) :
      Module.Basis (Fin N) (ZMod p) (Fin N → ZMod p) := by
    let e₀ : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p) :=
      (Pi.basisFun (ZMod p) (Fin n)).equiv B₀ (Equiv.refl (Fin n))
    let eLift : (Fin N → ZMod p) ≃ₗ[ZMod p] (Fin N → ZMod p) :=
      { toFun := fun W k =>
          if hk : k.val < n then e₀ (projVec W) ⟨k.val, hk⟩ else W k
        invFun := fun W k =>
          if hk : k.val < n then e₀.symm (projVec W) ⟨k.val, hk⟩ else W k
        map_add' := fun W₁ W₂ => by
          ext k
          by_cases hk : k.val < n
          · simp [hk, map_add]
          · simp [hk]
        map_smul' := fun r W => by
          ext k
          by_cases hk : k.val < n
          · simp [hk]
          · simp [hk]
        left_inv := fun W => by
          ext k
          by_cases hk : k.val < n
          · have hproj : projVec (fun q : Fin N =>
                if hq : q.val < n then e₀ (projVec W) ⟨q.val, hq⟩ else W q) = e₀ (projVec W) := by
              ext j
              simp [projVec, j.isLt]
            simp only [dif_pos hk, hproj, LinearEquiv.symm_apply_apply]
            rfl
          · simp [hk]
        right_inv := fun W => by
          ext k
          by_cases hk : k.val < n
          · have hproj : projVec (fun q : Fin N =>
                if hq : q.val < n then e₀.symm (projVec W) ⟨q.val, hq⟩ else W q) =
                e₀.symm (projVec W) := by
              ext j
              simp [projVec, j.isLt]
            simp only [dif_pos hk, hproj, LinearEquiv.apply_symm_apply]
            rfl
          · simp [hk] }
    exact (Pi.basisFun (ZMod p) (Fin N)).map eLift
  obtain ⟨S_big, hS_big⟩ := hN (fun i => liftBasis (b i)) (padVec v)
  let S_filt : Finset (Fin c × Fin N) := S_big.filter (fun x => x.2.val < n)
  let toSmall : { x : Fin c × Fin N // x ∈ S_filt } → Fin c × Fin n :=
    fun x => (x.1.1, ⟨x.1.2.val, (Finset.mem_filter.mp x.2).2⟩)
  have htoSmall_inj : Function.Injective toSmall := by
    intro x y hEq
    have h1 : x.1.1 = y.1.1 := (Prod.mk.inj hEq).1
    have h2 : x.1.2 = y.1.2 := Fin.ext (congrArg (Fin.val : Fin n → ℕ) (Prod.mk.inj hEq).2)
    exact Subtype.ext (Prod.ext h1 h2)
  let embSmall : { x : Fin c × Fin N // x ∈ S_filt } ↪ Fin c × Fin n := ⟨toSmall, htoSmall_inj⟩
  refine ⟨S_filt.attach.map embSmall, ?_⟩
  have hproj_eq : projVec (∑ x ∈ S_big, liftBasis (b x.1) x.2) = projVec (padVec v) :=
    congrArg projVec hS_big
  have hpad_proj : projVec (padVec v) = v := by
    ext j
    simp [projVec, padVec, j.isLt]
  rw [map_sum, hpad_proj] at hproj_eq
  rw [← hproj_eq, Finset.sum_map, ← Finset.sum_filter_add_sum_filter_not S_big (fun x => x.2.val < n)]
  have hproj_lift (B₀ : Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p)) (k : Fin N) :
      projVec (liftBasis B₀ k) =
        ((Pi.basisFun (ZMod p) (Fin n)).equiv B₀ (Equiv.refl (Fin n)))
          (projVec (Pi.basisFun (ZMod p) (Fin N) k)) := by
    ext q
    simp only [projVec, liftBasis, LinearMap.coe_mk, AddHom.coe_mk,
      Module.Basis.map_apply, LinearEquiv.coe_mk, Fin.val_castLE, dif_pos q.isLt, Fin.eta]
  have htail0 :
      (∑ x ∈ S_big.filter (fun x : Fin c × Fin N => ¬ x.2.val < n),
        projVec (liftBasis (b x.1) x.2)) = 0 := by
    refine Finset.sum_eq_zero (fun x hx => ?_)
    have hge : ¬ x.2.val < n := (Finset.mem_filter.mp hx).2
    have hproj0 : projVec (Pi.basisFun (ZMod p) (Fin N) x.2) = 0 := by
      ext q
      have hne : Fin.castLE hn q ≠ x.2 := fun hEq => hge (by rw [← hEq]; exact q.isLt)
      simp [projVec, Pi.basisFun_apply, Pi.single_eq_of_ne hne]
    rw [hproj_lift, hproj0, map_zero]
  rw [htail0, add_zero, ← Finset.sum_attach S_filt]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  have hx_lt : x.1.2.val < n := (Finset.mem_filter.mp x.2).2
  let jx : Fin n := ⟨x.1.2.val, hx_lt⟩
  have hproj_single :
      projVec (Pi.basisFun (ZMod p) (Fin N) x.1.2) = Pi.basisFun (ZMod p) (Fin n) jx := by
    ext q
    have hiff : Fin.castLE hn q = x.1.2 ↔ q = jx := by
      simp [Fin.ext_iff, jx]
    simp [projVec, Pi.basisFun_apply, Pi.single_apply, hiff]
  rw [hproj_lift, hproj_single, Module.Basis.equiv_apply, Equiv.refl_apply]
  rfl

/-! Section 5: Equivalence-Preserving Prime Split (H1: p = 3, H2: p >= 5) and Main Theorem -/

/-- The `p = 3` case of the Additive Basis Conjecture in dimensions `n >= 2`, normalized with first
basis equal to the standard coordinate basis `Pi.basisFun (ZMod 3) (Fin n)` (proved with `4` bases,
i.e. `c = 3`, by Yang Yu, arXiv:2510.01300). -/
def H1 : Prop :=
  ∃ c : ℕ, ∀ (n : ℕ), 2 ≤ n →
    ∀ (b : Fin (c + 1) → Module.Basis (Fin n) (ZMod 3) (Fin n → ZMod 3)),
      b 0 = Pi.basisFun (ZMod 3) (Fin n) →
      ∀ v : Fin n → ZMod 3, ∃ S : Finset (Fin (c + 1) × Fin n), ∑ x ∈ S, b x.1 x.2 = v

/-- The open core of the Additive Basis Conjecture for primes `p >= 5` in dimensions `n >= 2`,
normalized with first basis equal to `Pi.basisFun (ZMod p) (Fin n)`. -/
def H2 : Prop :=
  ∀ p : ℕ, 5 ≤ p → p.Prime → ∃ c : ℕ, ∀ (n : ℕ), 2 ≤ n →
    ∀ (b : Fin (c + 1) → Module.Basis (Fin n) (ZMod p) (Fin n → ZMod p)),
      b 0 = Pi.basisFun (ZMod p) (Fin n) →
      ∀ v : Fin n → ZMod p, ∃ S : Finset (Fin (c + 1) × Fin n), ∑ x ∈ S, b x.1 x.2 = v

theorem main : H1 → H2 → type_of% @OMA.S_opg_the_additive_basis_conjecture.main := by
  intro h1 h2 p hp
  by_cases hp2 : p = 2
  · subst hp2
    exact ⟨1, additive_basis_prime_two⟩
  · by_cases hp3 : p = 3
    · subst hp3
      obtain ⟨c, hc_spec⟩ := h1
      refine ⟨max 2 (c + 1), fun n b v => ?_⟩
      by_cases hn1 : n ≤ 1
      · exact additive_basis_dim_le_one (by decide : Nat.Prime 3) (Nat.le_max_left 2 (c + 1)) hn1 b v
      · refine additive_basis_mono_count (Nat.le_max_right 2 (c + 1)) (fun b₁ v₁ => ?_) b v
        refine wlog_first_basis_std (Nat.succ_le_succ (Nat.zero_le c)) (fun b' hb'0 v' => ?_) b₁ v₁
        exact hc_spec n (by omega) b' hb'0 v'
    · have hp5 : 5 ≤ p := by
        by_contra hlt5
        have hcases : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl
        · exact absurd hp Nat.not_prime_zero
        · exact absurd hp Nat.not_prime_one
        · exact hp2 rfl
        · exact hp3 rfl
        · exact absurd hp (by decide)
      obtain ⟨c, hc_spec⟩ := h2 p hp5 hp
      refine ⟨max (p - 1) (c + 1), fun n b v => ?_⟩
      by_cases hn1 : n ≤ 1
      · exact additive_basis_dim_le_one hp (Nat.le_max_left (p - 1) (c + 1)) hn1 b v
      · refine additive_basis_mono_count (Nat.le_max_right (p - 1) (c + 1)) (fun b₁ v₁ => ?_) b v
        refine wlog_first_basis_std (Nat.succ_le_succ (Nat.zero_le c)) (fun b' hb'0 v' => ?_) b₁ v₁
        exact hc_spec n (by omega) b' hb'0 v'

end OMA.R_opg_the_additive_basis_conjecture_R1

