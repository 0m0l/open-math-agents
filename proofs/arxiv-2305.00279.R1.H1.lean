import OMAReductions.R_arxiv_2305_00279_R1

-- Credit: @dynamicwebpaige

/-!
# Sufficiency of generalized complete multipartite structure for integral transposition Cayley graphs

Proof of `OMA.R_arxiv_2305_00279_R1.H1` (the full sufficiency direction of Conjecture 1 in
arXiv:2305.00279 for all `n`, all graphs `G`, and all depths).

Outline of the self-contained proof:
1. Commuting spectral integrality: if `A, B : Matrix ι ι ℂ` commute and have integral spectra,
   then `A + B` and `A - B` have integral spectra (restricting `A` to a nonzero eigenspace of
   `A + B` over the algebraically closed field `ℂ` yields a common eigenvector). By induction,
   any finite sum of pairwise-commuting integral matrices is integral.
2. Cycle-type conjugacy: for any finite permutation `σ` and any `r` coprime to `orderOf σ`,
   `σ ^ r` has the same cycle type as `σ` and is therefore conjugate to `σ`; restricting to the
   support `S` yields conjugacy inside the symmetric group supported on `S`.
3. Integrality of complete subgraphs `K_S`: working in a Galois splitting field `K / ℚ` of
   `charpoly (K_S) * (X ^ (n!) - 1)` embedded into `ℂ`, the Lagrange spectral projections `P_μ`
   of the Hermitian matrix `K_S` satisfy `P_μ * P_μ = P_μ`, `trace P_μ ≠ 0`, and
   `(P_μ).map σ = P_{σ μ}`. Expanding `R g * P_λ` via Fourier idempotents of `R g` shows
   `trace (R g * P_{σ λ}) = trace (R (g ^ r) * P_λ) = trace (R g * P_λ)` for every `g` supported
   on `S` and every `σ ∈ Gal(K / ℚ)`. Summing over transpositions in `S` proves `σ λ = λ`, so
   `λ ∈ ℚ`, and integrality of `K_S` forces `λ ∈ ℤ`.
4. Induction on `depth`: for every `S` and `G` with `GeneralizedAtMost depth S G`, the Cayley
   matrix of `restrictTo S G` decomposes into pairwise-commuting integral pieces (complete
   subgraphs `K_S`, `K_U`, `K_{P_i}` and inductive restrictions `restrictTo P_i (H i)`).
   Specializing to `S = Set.univ` proves `OMA.R_arxiv_2305_00279_R1.H1`.
-/

open OMA.S_arxiv_2305_00279 OMA.R_arxiv_2305_00279_R1
open scoped Matrix

/-! ### Section 1: Commuting integral matrices -/

private def IsIntegralMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : Prop :=
  ∀ z : ℂ, A.charpoly.IsRoot z → ∃ k : ℤ, z = (k : ℂ)

private lemma exists_mulVec_eq_smul_iff {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    (A : Matrix ι ι K) (z : K) :
    A.charpoly.IsRoot z ↔ ∃ v : ι → K, v ≠ 0 ∧ A *ᵥ v = z • v := by
  have hscalar : ∀ v : ι → K, (Matrix.scalar ι z) *ᵥ v = z • v := by
    intro v
    ext i
    simp [Matrix.scalar_apply]
  rw [Polynomial.IsRoot, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv0, hv⟩
    refine ⟨v, hv0, ?_⟩
    have hsub : z • v - A *ᵥ v = 0 := by
      simpa [Matrix.sub_mulVec, hscalar v] using hv
    exact (sub_eq_zero.mp hsub).symm
  · rintro ⟨v, hv0, hv⟩
    refine ⟨v, hv0, ?_⟩
    rw [Matrix.sub_mulVec, hscalar v, hv, sub_self]

private lemma isIntegralMatrix_zero {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsIntegralMatrix (0 : Matrix ι ι ℂ) := by
  intro z hz
  rw [Matrix.charpoly_zero] at hz
  have hpow : z ^ Fintype.card ι = 0 := by
    simpa [Polynomial.IsRoot] using hz
  exact ⟨0, by simpa using eq_zero_of_pow_eq_zero hpow⟩

private lemma isIntegralMatrix_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : IsIntegralMatrix A) : IsIntegralMatrix (-A) := by
  intro z hz
  obtain ⟨v, hv0, hv⟩ := (exists_mulVec_eq_smul_iff (-A) z).mp hz
  have hvA : A *ᵥ v = (-z) • v := by
    rw [Matrix.neg_mulVec] at hv
    calc A *ᵥ v = -(- (A *ᵥ v)) := (neg_neg _).symm
      _ = -(z • v) := by rw [hv]
      _ = (-z) • v := (neg_smul z v).symm
  have hroot : A.charpoly.IsRoot (-z) := (exists_mulVec_eq_smul_iff A (-z)).mpr ⟨v, hv0, hvA⟩
  obtain ⟨k, hk⟩ := hA (-z) hroot
  exact ⟨-k, by push_cast; linear_combination -hk⟩

private lemma isIntegralMatrix_add_of_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hcomm : A * B = B * A)
    (hA : IsIntegralMatrix A) (hB : IsIntegralMatrix B) :
    IsIntegralMatrix (A + B) := by
  intro z hz
  obtain ⟨v₀, hv₀0, hv₀⟩ := (exists_mulVec_eq_smul_iff (A + B) z).mp hz
  let E : Submodule ℂ (ι → ℂ) := LinearMap.ker (Matrix.toLin' (A + B - Matrix.scalar ι z))
  have hmemE : ∀ w : ι → ℂ, w ∈ E ↔ (A + B) *ᵥ w = z • w := by
    intro w
    change (A + B - Matrix.scalar ι z) *ᵥ w = 0 ↔ (A + B) *ᵥ w = z • w
    have hsc : (Matrix.scalar ι z) *ᵥ w = z • w := by
      ext i; simp [Matrix.scalar_apply]
    rw [Matrix.sub_mulVec, hsc, sub_eq_zero]
  have hv₀E : v₀ ∈ E := (hmemE v₀).mpr hv₀
  have : Nontrivial E := ⟨⟨⟨v₀, hv₀E⟩, 0, fun h => hv₀0 (congr_arg Subtype.val h)⟩⟩
  have hinv : ∀ w ∈ E, (Matrix.toLin' A) w ∈ E := by
    intro w hw
    rw [hmemE] at hw ⊢
    change (A + B) *ᵥ (A *ᵥ w) = z • (A *ᵥ w)
    calc (A + B) *ᵥ (A *ᵥ w) = ((A + B) * A) *ᵥ w := by rw [Matrix.mulVec_mulVec]
      _ = (A * A + B * A) *ᵥ w := by rw [add_mul]
      _ = (A * A + A * B) *ᵥ w := by rw [hcomm]
      _ = (A * (A + B)) *ᵥ w := by rw [mul_add]
      _ = A *ᵥ ((A + B) *ᵥ w) := by rw [Matrix.mulVec_mulVec]
      _ = A *ᵥ (z • w) := by rw [hw]
      _ = z • (A *ᵥ w) := by rw [Matrix.mulVec_smul]
  let f : Module.End ℂ E := LinearMap.restrict (Matrix.toLin' A) hinv
  obtain ⟨α, hα⟩ := Module.End.exists_eigenvalue f
  obtain ⟨⟨w, hwE⟩, hvec⟩ := hα.exists_hasEigenvector
  have hw0 : w ≠ 0 := by
    intro h0
    apply hvec.2
    exact Subtype.ext h0
  have hwA : A *ᵥ w = α • w := by
    have happly := hvec.apply_eq_smul
    exact congr_arg Subtype.val happly
  have hwAB : (A + B) *ᵥ w = z • w := (hmemE w).mp hwE
  have hwB : B *ᵥ w = (z - α) • w := by
    rw [Matrix.add_mulVec, hwA] at hwAB
    rw [sub_smul]
    exact eq_sub_of_add_eq' hwAB
  obtain ⟨a, ha⟩ := hA α ((exists_mulVec_eq_smul_iff A α).mpr ⟨w, hw0, hwA⟩)
  obtain ⟨b, hb⟩ := hB (z - α) ((exists_mulVec_eq_smul_iff B (z - α)).mpr ⟨w, hw0, hwB⟩)
  exact ⟨a + b, by push_cast; linear_combination ha + hb⟩

private lemma isIntegralMatrix_sub_of_commute {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hcomm : A * B = B * A)
    (hA : IsIntegralMatrix A) (hB : IsIntegralMatrix B) :
    IsIntegralMatrix (A - B) := by
  rw [sub_eq_add_neg]
  have hcomm' : A * (-B) = (-B) * A := by simp [hcomm]
  exact isIntegralMatrix_add_of_commute hcomm' hA (isIntegralMatrix_neg hB)

private lemma isIntegralMatrix_finset_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq κ] (s : Finset κ) (M : κ → Matrix ι ι ℂ)
    (hcomm : ∀ i ∈ s, ∀ j ∈ s, M i * M j = M j * M i)
    (hint : ∀ i ∈ s, IsIntegralMatrix (M i)) :
    IsIntegralMatrix (∑ i ∈ s, M i) := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using (isIntegralMatrix_zero (ι := ι))
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hMa : IsIntegralMatrix (M a) := hint a (Finset.mem_insert_self a t)
    have hMt : IsIntegralMatrix (∑ i ∈ t, M i) :=
      ih (fun i hi j hj => hcomm i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
        (fun i hi => hint i (Finset.mem_insert_of_mem hi))
    have hcomm_at : M a * (∑ i ∈ t, M i) = (∑ i ∈ t, M i) * M a := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      exact hcomm a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi)
    exact isIntegralMatrix_add_of_commute hcomm_at hMa hMt

/-! ### Section 2: Cycle-type conjugacy for coprime powers in `Sym(S)` -/

private lemma cycleType_pow_of_coprime {α : Type*} [Fintype α] [DecidableEq α]
    {σ : Equiv.Perm α} {r : ℕ} (hr : Nat.Coprime r (orderOf σ)) :
    (σ ^ r).cycleType = σ.cycleType := by
  induction σ using Equiv.Perm.cycle_induction_on with
  | base_one => simp
  | base_cycles σ hσ =>
    have hc : (σ ^ r).IsCycle := hσ.pow_iff.mpr hr
    have hord : orderOf (σ ^ r) = orderOf σ := by
      rw [orderOf_pow, hr.symm.gcd_eq_one, Nat.div_one]
    rw [hc.cycleType, hσ.cycleType, ← hc.orderOf, ← hσ.orderOf, hord]
  | induction_disjoint σ τ hd _ hσ hτ =>
    have hord_mul : orderOf (σ * τ) = Nat.lcm (orderOf σ) (orderOf τ) := hd.orderOf
    have hrσ : Nat.Coprime r (orderOf σ) :=
      hr.coprime_dvd_right (hord_mul ▸ Nat.dvd_lcm_left _ _)
    have hrτ : Nat.Coprime r (orderOf τ) :=
      hr.coprime_dvd_right (hord_mul ▸ Nat.dvd_lcm_right _ _)
    have hd' : Equiv.Perm.Disjoint (σ ^ r) (τ ^ r) := by
      intro x
      rcases hd x with hx | hx
      · exact Or.inl (Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hx r)
      · exact Or.inr (Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hx r)
    rw [hd.commute.mul_pow, hd'.cycleType_mul, hd.cycleType_mul, hσ hrσ, hτ hrτ]

private lemma exists_conj_pow_in_support {n : ℕ} (S : Set (Fin n))
    (g : Equiv.Perm (Fin n)) (hg : ∀ x, x ∉ S → g x = x) {r : ℕ}
    (hr : Nat.Coprime r (Fintype.card (Equiv.Perm (Fin n)))) :
    ∃ h : Equiv.Perm (Fin n), (∀ x, x ∉ S → h x = x) ∧ g ^ r = h * g * h⁻¹ := by
  classical
  let gS : Equiv.Perm {x : Fin n // x ∈ S} :=
    (Equiv.Perm.subtypeEquivSubtypePerm (· ∈ S)).symm ⟨g, hg⟩
  have hg_eq : Equiv.Perm.ofSubtype gS = g := by
    have h := (Equiv.Perm.subtypeEquivSubtypePerm (· ∈ S)).apply_symm_apply ⟨g, hg⟩
    exact congr_arg Subtype.val h
  have hord_eq : orderOf gS = orderOf g := by
    rw [← hg_eq, orderOf_injective (Equiv.Perm.ofSubtype) Equiv.Perm.ofSubtype_injective gS]
  have hord_dvd : orderOf g ∣ Fintype.card (Equiv.Perm (Fin n)) := orderOf_dvd_card
  have hrS : Nat.Coprime r (orderOf gS) := by
    rw [hord_eq]
    exact hr.coprime_dvd_right hord_dvd
  have hconj : IsConj gS (gS ^ r) :=
    Equiv.Perm.isConj_iff_cycleType_eq.mpr (cycleType_pow_of_coprime hrS).symm
  obtain ⟨τ, hτ⟩ := isConj_iff.mp hconj
  refine ⟨Equiv.Perm.ofSubtype τ, fun x hx => Equiv.Perm.ofSubtype_apply_of_not_mem τ hx, ?_⟩
  have h1 : Equiv.Perm.ofSubtype (τ * gS * τ⁻¹) = Equiv.Perm.ofSubtype (gS ^ r) :=
    congr_arg Equiv.Perm.ofSubtype hτ
  simp only [map_mul, map_inv, map_pow, hg_eq] at h1
  exact h1.symm

/-! ### Section 3: Right-multiplication matrices, polynomial helpers, and integrality of `K_S` -/

private def completeOn {n : ℕ} (S : Set (Fin n)) : Graph n where
  Adj u v := u ∈ S ∧ v ∈ S ∧ u ≠ v
  symm.symm _ _ h := ⟨h.2.1, h.1, h.2.2.symm⟩
  loopless.irrefl _ h := h.2.2 rfl

private noncomputable def rightPermMatrix {n : ℕ} (R : Type*) [Semiring R]
    (g : Equiv.Perm (Fin n)) : Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) R := by
  classical
  exact fun p q => if q = p * g then 1 else 0

private noncomputable def cayleyMatrixR {n : ℕ} (R : Type*) [Semiring R] (G : Graph n) :
    Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) R := by
  classical
  exact fun p q => if ∃ u v : Fin n, G.Adj u v ∧ q = p * Equiv.swap u v then 1 else 0

private noncomputable def genSet {n : ℕ} (G : Graph n) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter (fun s => ∃ u v : Fin n, G.Adj u v ∧ s = Equiv.swap u v)

private lemma cayleyMatrixR_complex {n : ℕ} (G : Graph n) :
    cayleyMatrixR ℂ G = cayleyMatrix G := by
  ext p q
  unfold cayleyMatrixR cayleyMatrix
  split_ifs <;> rfl

private lemma cayleyMatrixR_map {n : ℕ} {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (G : Graph n) :
    (cayleyMatrixR R G).map f = cayleyMatrixR S G := by
  ext p q
  simp only [Matrix.map_apply, cayleyMatrixR]
  split_ifs <;> simp

private lemma rightPermMatrix_map {n : ℕ} {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (g : Equiv.Perm (Fin n)) :
    (rightPermMatrix R g).map f = rightPermMatrix S g := by
  ext p q
  simp only [Matrix.map_apply, rightPermMatrix]
  split_ifs <;> simp

private lemma rightPermMatrix_one {n : ℕ} (R : Type*) [Semiring R] :
    rightPermMatrix R (1 : Equiv.Perm (Fin n)) = 1 := by
  ext p q
  simp only [rightPermMatrix, Matrix.one_apply, mul_one]
  by_cases hpq : p = q <;> simp [hpq, eq_comm]

private lemma rightPermMatrix_mul {n : ℕ} (R : Type*) [Semiring R]
    (g h : Equiv.Perm (Fin n)) :
    rightPermMatrix R (g * h) = rightPermMatrix R g * rightPermMatrix R h := by
  ext p q
  rw [Matrix.mul_apply]
  unfold rightPermMatrix
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    mul_assoc]

private lemma rightPermMatrix_pow {n : ℕ} (R : Type*) [Semiring R]
    (g : Equiv.Perm (Fin n)) (k : ℕ) :
    rightPermMatrix R (g ^ k) = (rightPermMatrix R g) ^ k := by
  induction k with
  | zero => simp [rightPermMatrix_one]
  | succ k ih => rw [pow_succ, pow_succ, rightPermMatrix_mul, ih]

private lemma rightPermMatrix_pow_card {n : ℕ} (R : Type*) [Semiring R]
    (g : Equiv.Perm (Fin n)) :
    (rightPermMatrix R g) ^ Fintype.card (Equiv.Perm (Fin n)) = 1 := by
  rw [← rightPermMatrix_pow, pow_card_eq_one, rightPermMatrix_one]

private lemma cayleyMatrixR_eq_sum_rightPermMatrix {n : ℕ} (R : Type*) [Semiring R]
    (G : Graph n) :
    cayleyMatrixR R G = ∑ s ∈ genSet G, rightPermMatrix R s := by
  classical
  ext p q
  rw [Matrix.sum_apply]
  unfold cayleyMatrixR rightPermMatrix genSet
  have heq : ∀ s : Equiv.Perm (Fin n), (q = p * s) ↔ (s = p⁻¹ * q) := by
    intro s
    constructor
    · intro h; rw [h, inv_mul_cancel_left]
    · intro h; rw [h, mul_inv_cancel_left]
  have hsum : (∑ s ∈ Finset.univ.filter (fun s : Equiv.Perm (Fin n) =>
      ∃ u v : Fin n, G.Adj u v ∧ s = Equiv.swap u v),
      if q = p * s then (1 : R) else 0) =
      if p⁻¹ * q ∈ Finset.univ.filter (fun s : Equiv.Perm (Fin n) =>
      ∃ u v : Fin n, G.Adj u v ∧ s = Equiv.swap u v) then 1 else 0 := by
    simp_rw [heq, Finset.sum_ite_eq']
  rw [hsum]
  congr 1
  apply propext
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨u, v, huv, hq⟩
    exact ⟨u, v, huv, by rw [hq, inv_mul_cancel_left]⟩
  · rintro ⟨u, v, huv, hs⟩
    exact ⟨u, v, huv, by rw [← hs, mul_inv_cancel_left]⟩

private lemma perm_conj_swap {α : Type*} [DecidableEq α] (g : Equiv.Perm α) (u v : α) :
    g * Equiv.swap u v * g⁻¹ = Equiv.swap (g u) (g v) := by
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  change g (if g.symm x = u then v else if g.symm x = v then u else g.symm x) =
    if x = g u then g v else if x = g v then g u else x
  by_cases h1 : g.symm x = u
  · have hx : x = g u := by rw [← h1, g.apply_symm_apply]
    rw [if_pos h1, if_pos hx]
  · by_cases h2 : g.symm x = v
    · have hx : x = g v := by rw [← h2, g.apply_symm_apply]
      have hne : x ≠ g u := fun h => h1 (by rw [h, g.symm_apply_apply])
      rw [if_neg h1, if_pos h2, if_neg hne, if_pos hx]
    · have hx1 : x ≠ g u := fun h => h1 (by rw [h, g.symm_apply_apply])
      have hx2 : x ≠ g v := fun h => h2 (by rw [h, g.symm_apply_apply])
      rw [if_neg h1, if_neg h2, if_neg hx1, if_neg hx2, g.apply_symm_apply]

private lemma perm_mem_iff_of_fix_compl {α : Type*} {S : Set α} {g : Equiv.Perm α}
    (hg : ∀ x, x ∉ S → g x = x) (x : α) : g x ∈ S ↔ x ∈ S := by
  constructor
  · intro hgx
    by_contra hx
    rw [hg x hx] at hgx
    exact hx hgx
  · intro hx
    by_contra hgx
    have hfix : g (g x) = g x := hg (g x) hgx
    have hxeq : g x = x := g.injective hfix
    rw [hxeq] at hgx
    exact hgx hx

private lemma rightPermMatrix_commute_completeOn {n : ℕ} (R : Type*) [Semiring R]
    (S : Set (Fin n)) (g : Equiv.Perm (Fin n)) (hg : ∀ x, x ∉ S → g x = x) :
    rightPermMatrix R g * cayleyMatrixR R (completeOn S) =
      cayleyMatrixR R (completeOn S) * rightPermMatrix R g := by
  ext p q
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have hLHS : ∑ r : Equiv.Perm (Fin n),
      rightPermMatrix R g p r * cayleyMatrixR R (completeOn S) r q =
      cayleyMatrixR R (completeOn S) (p * g) q := by
    simp [rightPermMatrix]
  have hRHS : ∑ r : Equiv.Perm (Fin n),
      cayleyMatrixR R (completeOn S) p r * rightPermMatrix R g r q =
      cayleyMatrixR R (completeOn S) p (q * g⁻¹) := by
    have heq : ∀ r : Equiv.Perm (Fin n), (q = r * g) ↔ (r = q * g⁻¹) := by
      intro r
      constructor
      · intro h; rw [h, mul_inv_cancel_right]
      · intro h; rw [h, inv_mul_cancel_right]
    unfold rightPermMatrix
    simp_rw [heq]
    simp [mul_ite, Finset.sum_ite_eq']
  rw [hLHS, hRHS]
  unfold cayleyMatrixR completeOn
  dsimp only
  congr 1
  apply propext
  constructor
  · rintro ⟨u, v, ⟨hu, hv, huv⟩, hq⟩
    refine ⟨g u, g v, ⟨(perm_mem_iff_of_fix_compl hg u).mpr hu,
      (perm_mem_iff_of_fix_compl hg v).mpr hv, fun h => huv (g.injective h)⟩, ?_⟩
    rw [← perm_conj_swap, hq]
    group
  · rintro ⟨u', v', ⟨hu', hv', huv'⟩, hq⟩
    have hginv : ∀ x, x ∉ S → g⁻¹ x = x := by
      intro x hx
      have := hg x hx
      calc g⁻¹ x = g⁻¹ (g x) := by rw [this]
        _ = x := g.symm_apply_apply x
    refine ⟨g⁻¹ u', g⁻¹ v', ⟨(perm_mem_iff_of_fix_compl hginv u').mpr hu',
      (perm_mem_iff_of_fix_compl hginv v').mpr hv', fun h => huv' (g⁻¹.injective h)⟩, ?_⟩
    have hconj : g⁻¹ * Equiv.swap u' v' * g = Equiv.swap (g⁻¹ u') (g⁻¹ v') := by
      simpa using perm_conj_swap g⁻¹ u' v'
    rw [← hconj]
    have hq' : q = p * Equiv.swap u' v' * g := by
      rw [← hq, inv_mul_cancel_right]
    rw [hq']
    group

private lemma isHermitian_cayleyMatrix {n : ℕ} (G : Graph n) :
    (cayleyMatrix G).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, cayleyMatrix]
  have hiff : (∃ u v : Fin n, G.Adj u v ∧ p = q * Equiv.swap u v) ↔
      (∃ u v : Fin n, G.Adj u v ∧ q = p * Equiv.swap u v) := by
    constructor <;>
    · rintro ⟨u, v, huv, h⟩
      exact ⟨u, v, huv, by rw [h, mul_assoc, Equiv.swap_mul_self, mul_one]⟩
  by_cases h : ∃ u v : Fin n, G.Adj u v ∧ q = p * Equiv.swap u v
  · rw [if_pos (hiff.mpr h), if_pos h]; simp
  · rw [if_neg (mt hiff.mp h), if_neg h]; simp

private lemma map_aeval_matrix {ι R S : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix ι ι R) (p : Polynomial R) :
    (Polynomial.aeval A p).map f = Polynomial.aeval (A.map f) (p.map f) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.map_add, map_add, Matrix.map_add _ f.map_add, hp, hq]
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, Polynomial.map_monomial,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]
    have hpow : ∀ m : ℕ, (A ^ m).map f = (A.map f) ^ m := by
      intro m
      induction m with
      | zero => simp [Matrix.map_one]
      | succ m ihm => rw [pow_succ, pow_succ, Matrix.map_mul, ihm]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    have hki : f ((A ^ k) i j) = ((A.map f) ^ k) i j := by
      rw [← hpow k]
      rfl
    rw [hki]

private lemma aeval_mulVec_of_mulVec_eq_smul {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] (A : Matrix ι ι K) (μ : K) (v : ι → K) (hv : A *ᵥ v = μ • v) (p : Polynomial K) :
    (Polynomial.aeval A p) *ᵥ v = (p.eval μ) • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Matrix.add_mulVec, hp, hq, Polynomial.eval_add, add_smul]
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec]
    have hpow : ∀ m : ℕ, (A ^ m) *ᵥ v = (μ ^ m) • v := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ihm, Matrix.mulVec_smul, hv, smul_smul, pow_succ]
    rw [hpow k, smul_smul]

private lemma commute_aeval_of_commute {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing K] {A B : Matrix ι ι K} (hcomm : A * B = B * A) (p : Polynomial K) :
    A * Polynomial.aeval B p = Polynomial.aeval B p * A := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, mul_add, add_mul, hp, hq]
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
    congr 1
    induction k with
    | zero => simp
    | succ k ihk =>
      calc A * B ^ (k + 1) = (A * B ^ k) * B := by rw [pow_succ, mul_assoc]
        _ = (B ^ k * A) * B := by rw [ihk]
        _ = B ^ k * (A * B) := by rw [mul_assoc]
        _ = B ^ k * (B * A) := by rw [hcomm]
        _ = B ^ (k + 1) * A := by rw [← mul_assoc, ← pow_succ]

private lemma finset_prod_X_sub_C_dvd {K : Type*} [Field K] (s : Finset K) (f : Polynomial K)
    (hf : ∀ a ∈ s, f.eval a = 0) :
    (∏ a ∈ s, (Polynomial.X - Polynomial.C a)) ∣ f := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have hroot : f.IsRoot a := hf a (Finset.mem_insert_self a t)
    obtain ⟨g, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
    have hg : ∀ b ∈ t, g.eval b = 0 := by
      intro b hb
      have hfb : ((Polynomial.X - Polynomial.C a) * g).eval b = 0 :=
        hf b (Finset.mem_insert_of_mem hb)
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        at hfb
      have hba : b - a ≠ 0 := sub_ne_zero.mpr (fun h => ha (h ▸ hb))
      exact (mul_eq_zero.mp hfb).resolve_left hba
    exact mul_dvd_mul_left _ (ih g hg)

private lemma aeval_prod_roots_eq_zero_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) :
    Polynomial.aeval A (∏ μ ∈ A.charpoly.roots.toFinset, (Polynomial.X - Polynomial.C μ)) = 0 := by
  let Q : Polynomial ℂ := ∏ μ ∈ A.charpoly.roots.toFinset, (Polynomial.X - Polynomial.C μ)
  let D : Matrix ι ι ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
  have hD : Polynomial.aeval D Q = 0 := by
    have hdiag : ∀ (P : Polynomial ℂ),
        Polynomial.aeval D P = Matrix.diagonal (fun i => P.eval ((hA.eigenvalues i : ℂ))) := by
      intro P
      induction P using Polynomial.induction_on' with
      | add p q hp hq =>
        rw [map_add, hp, hq, Matrix.diagonal_add]
        congr 1; ext i; simp
      | monomial k a =>
        simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial, D,
          Matrix.diagonal_pow, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
          Matrix.one_mul]
        ext i j
        by_cases hij : i = j <;> simp [hij]
    rw [hdiag Q]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.zero_apply]
      have hmem : (hA.eigenvalues i : ℂ) ∈ A.charpoly.roots.toFinset := by
        rw [Multiset.mem_toFinset, hA.roots_charpoly_eq_eigenvalues]
        exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
      simp only [Q, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero hmem (sub_self _)
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hspec : A = Unitary.conjStarAlgAut ℂ _ hA.eigenvectorUnitary D := hA.spectral_theorem
  have hmap := Polynomial.aeval_algHom_apply
    (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hA.eigenvectorUnitary) D Q
  rw [← hspec] at hmap
  change Polynomial.aeval A Q = 0
  rw [hmap, hD, map_zero]

private lemma trace_eq_natCast_of_idempotent {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] (A : Matrix ι ι K) (hA : A * A = A) :
    ∃ m : ℕ, A.trace = (m : K) ∧ (A ≠ 0 → 0 < m) := by
  let f : Module.End K (ι → K) := Matrix.toLin' A
  have hf_idem : IsIdempotentElem f := by
    change Matrix.toLin' A ∘ₗ Matrix.toLin' A = Matrix.toLin' A
    rw [← Matrix.toLin'_mul, hA]
  have htr : A.trace = LinearMap.trace K (ι → K) f := by
    rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K ι) f]
    congr 1
    ext i j
    simp [f, Matrix.mulVec_single]
  refine ⟨Module.finrank K (LinearMap.range f), ?_, ?_⟩
  · rw [htr, ((LinearMap.isProj_range_iff_isIdempotentElem f).mpr hf_idem).trace]
  · intro hA0
    by_contra hm
    rw [not_lt, Nat.le_zero, Module.finrank_eq_zero_iff_of_free,
      Submodule.subsingleton_iff_eq_bot, LinearMap.range_eq_bot] at hm
    apply hA0
    ext i j
    have hcol : f (Pi.single j 1) = 0 := by rw [hm]; rfl
    have hval := congr_fun hcol i
    simpa [f, Matrix.toLin'_apply, Matrix.mulVec_single] using hval

private lemma trace_map_matrix {ι R S : Type*} [Fintype ι] [Semiring R] [Semiring S]
    (f : R →+* S) (A : Matrix ι ι R) :
    (A.map f).trace = f A.trace := by
  simp [Matrix.trace, Matrix.diag, map_sum]

private lemma exists_int_of_isIntegral_ratCast {r : ℚ} (hr : IsIntegral ℤ (r : ℂ)) :
    ∃ k : ℤ, (k : ℚ) = r := by
  have hrQ : IsIntegral ℤ r := by
    obtain ⟨P, hP, heval⟩ := hr
    refine ⟨P, hP, ?_⟩
    apply (algebraMap ℚ ℂ).injective
    have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ :=
      RingHom.ext_int _ _
    have hmap : algebraMap ℚ ℂ (Polynomial.eval₂ (algebraMap ℤ ℚ) r P) =
        Polynomial.eval₂ (algebraMap ℤ ℂ) (r : ℂ) P := by
      rw [Polynomial.hom_eval₂, hcomp]
      rfl
    rw [hmap, heval, map_zero]
  exact (IsIntegrallyClosed.isIntegral_iff (K := ℚ)).mp hrQ

private lemma integral_cayleyMatrix_completeOn {n : ℕ} (S : Set (Fin n)) :
    IsIntegralMatrix (cayleyMatrix (completeOn S)) := by
  classical
  let G : Graph n := completeOn S
  let M_Z : Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℤ := cayleyMatrixR ℤ G
  let N : ℕ := Fintype.card (Equiv.Perm (Fin n))
  have hN_pos : 0 < N := Fintype.card_pos
  have hN_ne : N ≠ 0 := hN_pos.ne'
  have : NeZero N := ⟨hN_ne⟩
  let M_Q_poly : Polynomial ℚ := M_Z.charpoly.map (Int.castRingHom ℚ)
  let P_poly : Polynomial ℚ := M_Q_poly * (Polynomial.X ^ N - 1)
  let K := P_poly.SplittingField
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have : FiniteDimensional ℚ K :=
    @Polynomial.IsSplittingField.finiteDimensional ℚ P_poly.SplittingField _ _ _ P_poly
      (Polynomial.IsSplittingField.splittingField P_poly)
  have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
  have : Normal ℚ K := Polynomial.SplittingField.instNormal P_poly
  have : IsGalois ℚ K := {}
  let ι : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have hι_inj : Function.Injective ι := ι.toRingHom.injective
  let M_K : Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) K := cayleyMatrixR K G
  have hMK_map_Z : M_Z.map (Int.castRingHom K) = M_K := cayleyMatrixR_map _ G
  have hMK_map_ι : M_K.map ι.toRingHom = cayleyMatrix G := by
    rw [cayleyMatrixR_map, cayleyMatrixR_complex]
  have hchar_K : M_K.charpoly = M_Q_poly.map (algebraMap ℚ K) := by
    rw [← hMK_map_Z, Matrix.charpoly_map, Polynomial.map_map]
    congr 1
  have hchar_C : (cayleyMatrix G).charpoly = M_K.charpoly.map ι.toRingHom := by
    rw [← hMK_map_ι, Matrix.charpoly_map]
  have hP_ne : P_poly ≠ 0 := by
    have h1 : M_Q_poly ≠ 0 := ((Matrix.charpoly_monic M_Z).map (Int.castRingHom ℚ)).ne_zero
    have h2 : (Polynomial.X ^ N - 1 : Polynomial ℚ) ≠ 0 :=
      (Polynomial.monic_X_pow_sub_C (1 : ℚ) hN_ne).ne_zero
    exact mul_ne_zero h1 h2
  have hP_splits : (P_poly.map (algebraMap ℚ K)).Splits := Polynomial.SplittingField.splits P_poly
  have hMK_splits : M_K.charpoly.Splits := by
    rw [hchar_K]
    exact hP_splits.of_dvd (Polynomial.map_ne_zero hP_ne)
      (Polynomial.map_dvd (algebraMap ℚ K) (dvd_mul_right _ _))
  have hXN_splits : (Polynomial.X ^ N - 1 : Polynomial K).Splits := by
    have hmap : ((Polynomial.X ^ N - 1 : Polynomial ℚ).map (algebraMap ℚ K)) =
        (Polynomial.X ^ N - 1 : Polynomial K) := by
      simp
    rw [← hmap]
    exact hP_splits.of_dvd (Polynomial.map_ne_zero hP_ne)
      (Polynomial.map_dvd (algebraMap ℚ K) (dvd_mul_left _ _))
  have hchar_C_prod : (cayleyMatrix G).charpoly =
      (M_K.charpoly.roots.map fun a => Polynomial.X - Polynomial.C (ι a)).prod := by
    conv_lhs =>
      rw [hchar_C, hMK_splits.eq_prod_roots_of_monic (Matrix.charpoly_monic M_K),
        Polynomial.map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp
  -- Distinct roots of M_K.charpoly in K and squarefree annihilation polynomial Q_K
  let roots : Finset K := M_K.charpoly.roots.toFinset
  let Q_K : Polynomial K := ∏ μ ∈ roots, (Polynomial.X - Polynomial.C μ)
  have hroots_image : (cayleyMatrix G).charpoly.roots.toFinset = roots.image ι := by
    ext w
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
      Polynomial.IsRoot, Finset.mem_image]
    constructor
    · intro hw
      rw [hchar_C_prod, Polynomial.eval_multiset_prod, Multiset.map_map,
        Multiset.prod_eq_zero_iff] at hw
      rcases Multiset.mem_map.mp hw with ⟨a, ha, hwa⟩
      have hwa' : w = ι a := sub_eq_zero.mp (by simpa using hwa)
      exact ⟨a, Multiset.mem_toFinset.mpr ha, hwa'.symm⟩
    · rintro ⟨a, ha, rfl⟩
      rw [hchar_C_prod, Polynomial.eval_multiset_prod, Multiset.map_map,
        Multiset.prod_eq_zero_iff]
      refine Multiset.mem_map.mpr ⟨a, Multiset.mem_toFinset.mp ha, ?_⟩
      simp
  have hQK_ann : Polynomial.aeval M_K Q_K = 0 := by
    have hmapQ : Q_K.map ι.toRingHom =
        ∏ w ∈ (cayleyMatrix G).charpoly.roots.toFinset, (Polynomial.X - Polynomial.C w) := by
      rw [hroots_image, Finset.prod_image (fun a _ b _ hab => hι_inj hab)]
      simp only [Q_K, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rfl
    have hmap_eval : (Polynomial.aeval M_K Q_K).map ι.toRingHom = 0 := by
      rw [map_aeval_matrix, hMK_map_ι, hmapQ]
      exact aeval_prod_roots_eq_zero_of_isHermitian (cayleyMatrix G) (isHermitian_cayleyMatrix G)
    ext p q
    apply hι_inj
    have := congr_fun (congr_fun hmap_eval p) q
    simpa [Matrix.map_apply] using this
  -- Primitive N-th root of unity ω in K
  let ωC : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hωC : IsPrimitiveRoot ωC N := Complex.isPrimitiveRoot_exp N hN_ne
  have hω_exists : ∃ ω : K, ι ω = ωC := by
    have hXN_prod : (Polynomial.X ^ N - 1 : Polynomial ℂ) =
        ((Polynomial.X ^ N - 1 : Polynomial K).roots.map
          fun a => Polynomial.X - Polynomial.C (ι a)).prod := by
      have h1 := hXN_splits.eq_prod_roots_of_monic (Polynomial.monic_X_pow_sub_C (1 : K) hN_ne)
      have h2 := congr_arg (Polynomial.map ι.toRingHom) h1
      simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
        Polynomial.map_multiset_prod, Multiset.map_map] at h2
      rw [h2]
      congr 1
      refine Multiset.map_congr rfl fun a _ => ?_
      simp
    have hrootC : (Polynomial.X ^ N - 1 : Polynomial ℂ).eval ωC = 0 := by
      simp [hωC.pow_eq_one]
    rw [hXN_prod, Polynomial.eval_multiset_prod, Multiset.map_map,
      Multiset.prod_eq_zero_iff] at hrootC
    rcases Multiset.mem_map.mp hrootC with ⟨ω, _, hωeq⟩
    exact ⟨ω, (sub_eq_zero.mp (by simpa using hωeq)).symm⟩
  obtain ⟨ω, hω_eq⟩ := hω_exists
  have hω : IsPrimitiveRoot ω N := by
    rw [← hω_eq] at hωC
    exact hωC.of_map_of_injective (f := ι.toMonoidHom) hι_inj
  have hω_ne_zero : ω ≠ 0 := by
    intro h0
    have h1 := hω.pow_eq_one
    rw [h0, zero_pow hN_ne] at h1
    exact zero_ne_one h1
  -- Lagrange spectral projections P μ
  let L : K → Polynomial K := fun μ =>
    ∏ ν ∈ roots.erase μ, Polynomial.C (μ - ν)⁻¹ * (Polynomial.X - Polynomial.C ν)
  let P : K → Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) K := fun μ =>
    Polynomial.aeval M_K (L μ)
  have hL_eval_self : ∀ μ ∈ roots, (L μ).eval μ = 1 := by
    intro μ _
    simp only [L, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    refine Finset.prod_eq_one fun ν hν => ?_
    have hne : μ - ν ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hν).symm
    exact inv_mul_cancel₀ hne
  have hL_eval_ne : ∀ μ ∈ roots, ∀ ν ∈ roots, ν ≠ μ → (L μ).eval ν = 0 := by
    intro μ _ ν hν hne
    simp only [L, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, Polynomial.eval_X]
    refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hν⟩) ?_
    simp
  have hMK_mul_P : ∀ μ ∈ roots, M_K * P μ = μ • P μ := by
    intro μ hμ
    have hpoly : (Polynomial.X - Polynomial.C μ) * L μ =
        (∏ ν ∈ roots.erase μ, Polynomial.C (μ - ν)⁻¹) * Q_K := by
      simp only [L, Q_K, Finset.prod_mul_distrib]
      rw [← mul_assoc, mul_comm (Polynomial.X - Polynomial.C μ), mul_assoc,
        Finset.mul_prod_erase roots (fun ν => Polynomial.X - Polynomial.C ν) hμ]
    have hev := congr_arg (Polynomial.aeval M_K) hpoly
    simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, hQK_ann, mul_zero] at hev
    have hsub : M_K * P μ - μ • P μ = 0 := by
      simpa [P, sub_mul, Matrix.smul_mul, Matrix.one_mul] using hev
    exact sub_eq_zero.mp hsub
  have hP_idem : ∀ μ ∈ roots, P μ * P μ = P μ := by
    intro μ hμ
    have hdvd : Q_K ∣ L μ * (L μ - 1) := by
      refine finset_prod_X_sub_C_dvd roots (L μ * (L μ - 1)) fun a ha => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one]
      by_cases h : a = μ
      · subst h; rw [hL_eval_self a ha, sub_self, mul_zero]
      · rw [hL_eval_ne μ hμ a ha h, zero_mul]
    obtain ⟨H, hH⟩ := hdvd
    have hev := congr_arg (Polynomial.aeval M_K) hH
    simp only [map_mul, map_sub, map_one, hQK_ann, zero_mul] at hev
    have hsub : P μ * P μ - P μ = 0 := by
      simpa [P, mul_sub, mul_one] using hev
    exact sub_eq_zero.mp hsub
  have hP_trace_ne : ∀ μ ∈ roots, (P μ).trace ≠ 0 := by
    intro μ hμ
    have hroot : M_K.charpoly.IsRoot μ :=
      (Polynomial.mem_roots (Matrix.charpoly_monic M_K).ne_zero).mp (Multiset.mem_toFinset.mp hμ)
    obtain ⟨v, hv0, hv⟩ := (exists_mulVec_eq_smul_iff M_K μ).mp hroot
    have hPv : (P μ) *ᵥ v = v := by
      simp only [P]
      rw [aeval_mulVec_of_mulVec_eq_smul M_K μ v hv (L μ), hL_eval_self μ hμ, one_smul]
    have hP0 : P μ ≠ 0 := by
      intro h0
      rw [h0, Matrix.zero_mulVec] at hPv
      exact hv0 hPv.symm
    obtain ⟨m, hm_tr, hm_pos⟩ := trace_eq_natCast_of_idempotent (P μ) (hP_idem μ hμ)
    rw [hm_tr]
    exact Nat.cast_ne_zero.mpr (hm_pos hP0).ne'
  -- Galois equivariance of roots and P
  have hroots_gal : ∀ σ : K ≃ₐ[ℚ] K, ∀ μ, μ ∈ roots ↔ σ μ ∈ roots := by
    intro σ μ
    have hchar_fix : M_K.charpoly.map σ.toRingHom = M_K.charpoly := by
      rw [hchar_K, Polynomial.map_map]
      congr 1
      ext q
      exact σ.commutes q
    simp only [roots, Multiset.mem_toFinset,
      Polynomial.mem_roots (Matrix.charpoly_monic M_K).ne_zero, Polynomial.IsRoot]
    have heval : M_K.charpoly.eval (σ μ) = σ (M_K.charpoly.eval μ) := by
      conv_lhs => rw [← hchar_fix]
      exact Polynomial.eval_map_apply σ.toRingHom μ
    rw [heval]
    exact ⟨fun h => by rw [h, map_zero], fun h => σ.injective (by simpa using h)⟩
  have hP_gal : ∀ σ : K ≃ₐ[ℚ] K, ∀ μ : K, (P μ).map σ.toRingHom = P (σ μ) := by
    intro σ μ
    have hMK_fix : M_K.map σ.toRingHom = M_K := cayleyMatrixR_map σ.toRingHom G
    have herase : (roots.erase μ).image σ = roots.erase (σ μ) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨ν, ⟨hνne, hνmem⟩, rfl⟩
        exact ⟨fun h => hνne (σ.injective h), (hroots_gal σ ν).mp hνmem⟩
      · rintro ⟨hxne, hxmem⟩
        refine ⟨σ.symm x, ⟨fun h => hxne (by rw [← h, σ.apply_symm_apply]), ?_⟩,
          σ.apply_symm_apply x⟩
        exact (hroots_gal σ (σ.symm x)).mpr (by simpa using hxmem)
    have hL_gal : (L μ).map σ.toRingHom = L (σ μ) := by
      simp only [L, Polynomial.map_prod, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_sub, Polynomial.map_X, map_inv₀, map_sub]
      rw [← herase, Finset.prod_image (fun a _ b _ hab => σ.injective hab)]
      rfl
    simp only [P]
    rw [map_aeval_matrix, hMK_fix, hL_gal]
  -- Fourier idempotent decomposition of rightPermMatrix K g
  have htrace_gal_inv : ∀ (σ : K ≃ₐ[ℚ] K) (μ : K), μ ∈ roots →
      ∀ (g : Equiv.Perm (Fin n)), (∀ x, x ∉ S → g x = x) →
        (rightPermMatrix K g * P (σ μ)).trace = (rightPermMatrix K g * P μ).trace := by
    intro σ μ hμ g hg
    have hσω : IsPrimitiveRoot (σ ω) N := hω.map_of_injective (f := σ.toMonoidHom) σ.injective
    obtain ⟨r, _, hωr⟩ := hω.eq_pow_of_pow_eq_one hσω.pow_eq_one
    have hr_cop : Nat.Coprime r N :=
      (hω.pow_iff_coprime hN_pos r).mp (hωr.symm ▸ hσω)
    let Rg : Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) K := rightPermMatrix K g
    have hRgN : Rg ^ N = 1 := rightPermMatrix_pow_card K g
    have hRg_comm_P : Rg * P μ = P μ * Rg :=
      commute_aeval_of_commute (rightPermMatrix_commute_completeOn K S g hg) (L μ)
    let F : ℕ → Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) K := fun j =>
      ((N : K)⁻¹) • ∑ k ∈ Finset.range N, ((ω ^ j)⁻¹ ^ k) • Rg ^ k
    have hRg_F : ∀ j : ℕ, Rg * F j = (ω ^ j) • F j := by
      intro j
      have hζ0 : ω ^ j ≠ 0 := pow_ne_zero j hω_ne_zero
      have hζN : (ω ^ j) ^ N = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
      have hN1 : N = (N - 1) + 1 := (Nat.sub_add_cancel hN_pos).symm
      have hinv_last : (ω ^ j)⁻¹ ^ (N - 1) = ω ^ j := by
        have h1 : (ω ^ j)⁻¹ ^ (N - 1) * (ω ^ j)⁻¹ = 1 := by
          rw [← pow_succ, ← hN1, inv_pow, hζN, inv_one]
        calc (ω ^ j)⁻¹ ^ (N - 1) = (ω ^ j)⁻¹ ^ (N - 1) * ((ω ^ j)⁻¹ * ω ^ j) := by
              rw [inv_mul_cancel₀ hζ0, mul_one]
          _ = ((ω ^ j)⁻¹ ^ (N - 1) * (ω ^ j)⁻¹) * ω ^ j := by rw [mul_assoc]
          _ = ω ^ j := by rw [h1, one_mul]
      simp only [F, Matrix.mul_smul]
      rw [smul_comm (ω ^ j) ((N : K)⁻¹)]
      congr 1
      rw [Finset.mul_sum, Finset.smul_sum]
      conv_lhs => rw [hN1, Finset.sum_range_succ]
      conv_rhs => rw [hN1, Finset.sum_range_succ']
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_smul, smul_smul, ← pow_succ']
        congr 1
        rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hζ0, one_mul]
      · simp only [pow_zero, one_smul, Matrix.mul_smul, ← pow_succ', ← hN1, hRgN, hinv_last]
    have hRg_pow_F : ∀ j t : ℕ, Rg ^ t * F j = ((ω ^ j) ^ t) • F j := by
      intro j t
      induction t with
      | zero => simp
      | succ t iht =>
        rw [pow_succ', mul_assoc, iht, Matrix.mul_smul, hRg_F j, smul_smul, pow_succ]
    have hF_idem : ∀ j : ℕ, F j * F j = F j := by
      intro j
      have hζ0 : ω ^ j ≠ 0 := pow_ne_zero j hω_ne_zero
      calc F j * F j
          = ((N : K)⁻¹ • ∑ k ∈ Finset.range N, ((ω ^ j)⁻¹ ^ k) • Rg ^ k) * F j := rfl
        _ = (N : K)⁻¹ • ∑ k ∈ Finset.range N, ((ω ^ j)⁻¹ ^ k) • (Rg ^ k * F j) := by
            rw [Matrix.smul_mul, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Matrix.smul_mul]
        _ = (N : K)⁻¹ • ∑ k ∈ Finset.range N, ((ω ^ j)⁻¹ ^ k * (ω ^ j) ^ k) • F j := by
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hRg_pow_F j k, smul_smul]
        _ = (N : K)⁻¹ • ∑ _k ∈ Finset.range N, F j := by
            congr 1
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← mul_pow, inv_mul_cancel₀ hζ0, one_pow, one_smul]
        _ = F j := by
            rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul K, smul_smul,
              inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN_ne), one_smul]
    have hF_sum : ∑ j ∈ Finset.range N, F j = 1 := by
      simp only [F, ← Finset.smul_sum]
      rw [Finset.sum_comm]
      have hinner : ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, ((ω ^ j)⁻¹ ^ k) • Rg ^ k =
          (N : K) • (1 : Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) K) := by
        rw [Finset.sum_eq_single 0]
        · simp [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul K]
        · intro k hk hk0
          have hk_lt : k < N := Finset.mem_range.mp hk
          rw [← Finset.sum_smul]
          have hgeom : ∑ j ∈ Finset.range N, (ω ^ j)⁻¹ ^ k = 0 := by
            let α : K := (ω⁻¹) ^ k
            have hα_eq : ∀ j : ℕ, (ω ^ j)⁻¹ ^ k = α ^ j := by
              intro j
              simp only [α, inv_pow, ← pow_mul, mul_comm]
            simp_rw [hα_eq]
            have hαN : α ^ N = 1 := by
              calc α ^ N = (ω⁻¹) ^ (k * N) := by simp only [α, ← pow_mul]
                _ = ((ω⁻¹) ^ N) ^ k := by rw [mul_comm, pow_mul]
                _ = ((ω ^ N)⁻¹) ^ k := by rw [inv_pow]
                _ = 1 := by rw [hω.pow_eq_one, inv_one, one_pow]
            have hα_ne : α ≠ 1 := by
              intro h1
              have hωk : ω ^ k = 1 := by
                have hinv : (ω ^ k)⁻¹ = 1 := by simpa [α, inv_pow] using h1
                simpa using congr_arg Inv.inv hinv
              have hdvd : N ∣ k := hω.dvd_of_pow_eq_one k hωk
              exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hk0) hk_lt hdvd
            have hmul := geom_sum_mul α N
            rw [hαN, sub_self] at hmul
            exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hα_ne)
          rw [hgeom, zero_smul]
        · intro h0
          exact absurd (Finset.mem_range.mpr hN_pos) h0
      rw [hinner, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN_ne), one_smul]
    have hF_comm_P : ∀ j : ℕ, F j * P μ = P μ * F j := by
      intro j
      simp only [F, Matrix.smul_mul, Matrix.mul_smul]
      congr 1
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      clear hk
      rw [Matrix.smul_mul, Matrix.mul_smul]
      congr 1
      induction k with
      | zero => simp
      | succ k ihk =>
        calc Rg ^ (k + 1) * P μ = Rg ^ k * (Rg * P μ) := by rw [pow_succ, mul_assoc]
          _ = Rg ^ k * (P μ * Rg) := by rw [hRg_comm_P]
          _ = (Rg ^ k * P μ) * Rg := by rw [← mul_assoc]
          _ = (P μ * Rg ^ k) * Rg := by rw [ihk]
          _ = P μ * Rg ^ (k + 1) := by rw [mul_assoc, ← pow_succ]
    have hFP_trace_fix : ∀ j : ℕ, σ ((F j * P μ).trace) = (F j * P μ).trace := by
      intro j
      have hidem : (F j * P μ) * (F j * P μ) = F j * P μ := by
        calc (F j * P μ) * (F j * P μ) = F j * (P μ * F j) * P μ := by simp [mul_assoc]
          _ = F j * (F j * P μ) * P μ := by rw [← hF_comm_P j]
          _ = (F j * F j) * (P μ * P μ) := by simp [mul_assoc]
          _ = F j * P μ := by rw [hF_idem j, hP_idem μ hμ]
      obtain ⟨m, hm, _⟩ := trace_eq_natCast_of_idempotent (F j * P μ) hidem
      rw [hm, map_natCast]
    have htrace_pow : ∀ t : ℕ,
        (Rg ^ t * P μ).trace = ∑ j ∈ Finset.range N, (ω ^ j) ^ t * (F j * P μ).trace := by
      intro t
      have hdecomp : Rg ^ t * P μ = ∑ j ∈ Finset.range N, ((ω ^ j) ^ t) • (F j * P μ) := by
        calc Rg ^ t * P μ = Rg ^ t * 1 * P μ := by simp
          _ = Rg ^ t * (∑ j ∈ Finset.range N, F j) * P μ := by rw [← hF_sum]
          _ = ∑ j ∈ Finset.range N, (Rg ^ t * F j) * P μ := by
              rw [Finset.mul_sum, Finset.sum_mul]
          _ = ∑ j ∈ Finset.range N, ((ω ^ j) ^ t) • (F j * P μ) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hRg_pow_F j t, Matrix.smul_mul]
      rw [hdecomp, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.trace_smul, smul_eq_mul]
    have hgal_eq_pow : (Rg * P (σ μ)).trace = (Rg ^ r * P μ).trace := by
      have hmap_mul : (Rg * P μ).map σ.toRingHom = Rg * P (σ μ) := by
        rw [Matrix.map_mul, rightPermMatrix_map, hP_gal σ μ]
      rw [← hmap_mul, trace_map_matrix]
      have h1 := htrace_pow 1
      simp only [pow_one] at h1
      rw [h1, map_sum, htrace_pow r]
      have hσ_app : ∀ x : K, σ.toRingHom x = σ x := fun _ => rfl
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, hσ_app, hσ_app, ← hωr, ← pow_mul, mul_comm r j, pow_mul,
        hFP_trace_fix j]
    -- Conjugacy in Sym(S) gives (Rg ^ r * P μ).trace = (Rg * P μ).trace
    obtain ⟨h, hh, hgr⟩ := exists_conj_pow_in_support S g hg hr_cop
    have hhinv : ∀ x, x ∉ S → h⁻¹ x = x := by
      intro x hx
      calc h⁻¹ x = h⁻¹ (h x) := by rw [hh x hx]
        _ = x := h.symm_apply_apply x
    have hRhinv_comm : rightPermMatrix K h⁻¹ * P μ = P μ * rightPermMatrix K h⁻¹ :=
      commute_aeval_of_commute (rightPermMatrix_commute_completeOn K S h⁻¹ hhinv) (L μ)
    have hconj_tr : (Rg ^ r * P μ).trace = (Rg * P μ).trace := by
      have hRgr : Rg ^ r = rightPermMatrix K h * Rg * rightPermMatrix K h⁻¹ := by
        rw [← rightPermMatrix_pow, hgr, rightPermMatrix_mul, rightPermMatrix_mul]
      rw [hRgr]
      calc (rightPermMatrix K h * Rg * rightPermMatrix K h⁻¹ * P μ).trace
          = (rightPermMatrix K h * Rg * (rightPermMatrix K h⁻¹ * P μ)).trace := by
              simp [mul_assoc]
        _ = (rightPermMatrix K h * Rg * (P μ * rightPermMatrix K h⁻¹)).trace := by
              rw [hRhinv_comm]
        _ = ((rightPermMatrix K h * (Rg * P μ)) * rightPermMatrix K h⁻¹).trace := by
              simp [mul_assoc]
        _ = (rightPermMatrix K h⁻¹ * (rightPermMatrix K h * (Rg * P μ))).trace := by
              rw [Matrix.trace_mul_comm]
        _ = ((rightPermMatrix K h⁻¹ * rightPermMatrix K h) * (Rg * P μ)).trace := by
              simp [mul_assoc]
        _ = (Rg * P μ).trace := by
              rw [← rightPermMatrix_mul, inv_mul_cancel, rightPermMatrix_one, Matrix.one_mul]
    rw [hgal_eq_pow, hconj_tr]
  -- Now prove every root z of (cayleyMatrix G).charpoly is an integer
  intro z hz
  have hz_mem : z ∈ (cayleyMatrix G).charpoly.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero]
    exact hz
  rw [hroots_image] at hz_mem
  obtain ⟨lam, hlam, hlam_eq⟩ := Finset.mem_image.mp hz_mem
  have hfixed : ∀ σ : K ≃ₐ[ℚ] K, σ lam = lam := by
    intro σ
    have htr1 : (P (σ lam)).trace = (P lam).trace := by
      have h := htrace_gal_inv σ lam hlam 1 (fun _ _ => rfl)
      simpa [rightPermMatrix_one] using h
    have htrM : (M_K * P (σ lam)).trace = (M_K * P lam).trace := by
      have hsum_K : M_K = ∑ s ∈ genSet G, rightPermMatrix K s :=
        cayleyMatrixR_eq_sum_rightPermMatrix K G
      rw [hsum_K, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs_fix : ∀ x, x ∉ S → s x = x := by
        intro x hx
        simp only [genSet, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        rcases hs with ⟨u, v, ⟨hu, hv, _⟩, rfl⟩
        exact Equiv.swap_apply_of_ne_of_ne (fun h => hx (h ▸ hu)) (fun h => hx (h ▸ hv))
      exact htrace_gal_inv σ lam hlam s hs_fix
    have hlam_σ : σ lam ∈ roots := (hroots_gal σ lam).mp hlam
    rw [hMK_mul_P (σ lam) hlam_σ, hMK_mul_P lam hlam, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, htr1] at htrM
    exact mul_right_cancel₀ (hP_trace_ne lam hlam) htrM
  obtain ⟨q, hq⟩ := (IsGalois.mem_range_algebraMap_iff_fixed lam).mpr hfixed
  have hz_rat : z = (q : ℂ) := by
    rw [← hlam_eq, ← hq, ι.commutes q]
    rfl
  have hz_int : IsIntegral ℤ (q : ℂ) := by
    refine ⟨M_Z.charpoly, Matrix.charpoly_monic M_Z, ?_⟩
    have hmap : M_Z.charpoly.map (Int.castRingHom ℂ) = (cayleyMatrix G).charpoly := by
      rw [← Matrix.charpoly_map, cayleyMatrixR_map, cayleyMatrixR_complex]
    rw [← Polynomial.eval_map, ← hz_rat]
    change (M_Z.charpoly.map (Int.castRingHom ℂ)).eval z = 0
    rw [hmap]
    exact hz.eq_zero
  obtain ⟨k, hk⟩ := exists_int_of_isIntegral_ratCast hz_int
  exact ⟨k, by rw [hz_rat, ← hk]; norm_cast⟩

/-! ### Section 4: Graph restrictions, commutation helpers, and induction on `depth` -/

section GraphInduction

open Classical

private def restrictTo {n : ℕ} (S : VertexSet n) (G : Graph n) : Graph n where
  Adj u v := u ∈ S ∧ v ∈ S ∧ G.Adj u v
  symm.symm _ _ h := ⟨h.2.1, h.1, G.symm.symm _ _ h.2.2⟩
  loopless.irrefl _ h := G.ne_of_adj h.2.2 rfl

private lemma restrictTo_univ {n : ℕ} (G : Graph n) : restrictTo Set.univ G = G := by
  ext u v
  simp [restrictTo]

private lemma swap_eq_swap_iff {α : Type*} [DecidableEq α] {u v u' v' : α} (huv : u ≠ v) :
    Equiv.swap u v = Equiv.swap u' v' ↔ (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
  constructor
  · intro h
    have hu : Equiv.swap u' v' u = v := by
      rw [← h, Equiv.swap_apply_left]
    rw [Equiv.swap_apply_def] at hu
    split_ifs at hu with h1 h2
    · exact Or.inl ⟨h1, hu.symm⟩
    · exact Or.inr ⟨h2, hu.symm⟩
    · exact absurd hu huv
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Equiv.swap_comm u v

private lemma cayleyMatrix_apply_of_eq_mul_swap {n : ℕ} (G : Graph n)
    {p q : Equiv.Perm (Fin n)} {u v : Fin n} (huv : u ≠ v) (hq : q = p * Equiv.swap u v) :
    cayleyMatrix G p q = if G.Adj u v then 1 else 0 := by
  unfold cayleyMatrix
  congr 1
  apply propext
  constructor
  · rintro ⟨u', v', huv', hq'⟩
    have hsw : Equiv.swap u v = Equiv.swap u' v' := by
      apply mul_left_cancel (a := p)
      rw [← hq, ← hq']
    rcases (swap_eq_swap_iff huv).mp hsw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huv'
    · exact G.symm.symm _ _ huv'
  · intro hG
    exact ⟨u, v, hG, hq⟩

private lemma cayleyMatrix_apply_of_not_swap {n : ℕ} (G : Graph n)
    {p q : Equiv.Perm (Fin n)} (h : ¬ ∃ u v : Fin n, u ≠ v ∧ q = p * Equiv.swap u v) :
    cayleyMatrix G p q = 0 := by
  unfold cayleyMatrix
  rw [if_neg]
  rintro ⟨u, v, huv, hq⟩
  exact h ⟨u, v, G.ne_of_adj huv, hq⟩

private lemma swap_commute_of_disjoint {α : Type*} [DecidableEq α]
    {u v u' v' : α} (h1 : u ≠ u') (h2 : u ≠ v') (h3 : v ≠ u') (h4 : v ≠ v') :
    Equiv.swap u v * Equiv.swap u' v' = Equiv.swap u' v' * Equiv.swap u v := by
  ext x
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  by_cases hxu : x = u
  · subst hxu; simp [h1, h2, h3, h4]
  · by_cases hxv : x = v
    · subst hxv; simp [h1, h2, h3, h4, hxu]
    · by_cases hxu' : x = u'
      · subst hxu'; simp [h1.symm, h2.symm, h3.symm, h4.symm]
      · by_cases hxv' : x = v'
        · subst hxv'; simp [h1.symm, h2.symm, h3.symm, h4.symm, hxu']
        · simp [hxu, hxv, hxu', hxv']

private lemma cayleyMatrix_commute_of_disjoint {n : ℕ} {S T : VertexSet n}
    {G H : Graph n} (hdisj : Disjoint S T)
    (hG : ∀ u v, G.Adj u v → u ∈ S ∧ v ∈ S)
    (hH : ∀ u v, H.Adj u v → u ∈ T ∧ v ∈ T) :
    cayleyMatrix G * cayleyMatrix H = cayleyMatrix H * cayleyMatrix G := by
  rw [← cayleyMatrixR_complex G, ← cayleyMatrixR_complex H,
    cayleyMatrixR_eq_sum_rightPermMatrix ℂ G, cayleyMatrixR_eq_sum_rightPermMatrix ℂ H,
    Finset.sum_mul, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => ?_
  simp only [genSet, Finset.mem_filter, Finset.mem_univ, true_and] at hs ht
  rcases hs with ⟨u, v, huv, rfl⟩
  rcases ht with ⟨u', v', huv', rfl⟩
  rcases hG u v huv with ⟨hu, hv⟩
  rcases hH u' v' huv' with ⟨hu', hv'⟩
  have h1 : u ≠ u' := fun h => Set.disjoint_left.mp hdisj hu (h ▸ hu')
  have h2 : u ≠ v' := fun h => Set.disjoint_left.mp hdisj hu (h ▸ hv')
  have h3 : v ≠ u' := fun h => Set.disjoint_left.mp hdisj hv (h ▸ hu')
  have h4 : v ≠ v' := fun h => Set.disjoint_left.mp hdisj hv (h ▸ hv')
  rw [← rightPermMatrix_mul, ← rightPermMatrix_mul, swap_commute_of_disjoint h1 h2 h3 h4]

private lemma cayleyMatrix_commute_completeOn_of_subset {n : ℕ} {S T : VertexSet n}
    {G : Graph n} (hST : S ⊆ T) (hG : ∀ u v, G.Adj u v → u ∈ S ∧ v ∈ S) :
    cayleyMatrix G * cayleyMatrix (completeOn T) =
      cayleyMatrix (completeOn T) * cayleyMatrix G := by
  rw [← cayleyMatrixR_complex G, ← cayleyMatrixR_complex (completeOn T),
    cayleyMatrixR_eq_sum_rightPermMatrix ℂ G, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [genSet, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  rcases hs with ⟨u, v, huv, rfl⟩
  rcases hG u v huv with ⟨hu, hv⟩
  exact rightPermMatrix_commute_completeOn ℂ T (Equiv.swap u v) fun x hx =>
    Equiv.swap_apply_of_ne_of_ne (fun h => hx (hST (h ▸ hu))) (fun h => hx (hST (h ▸ hv)))

private lemma isIntegralMatrix_of_isCompleteMultipartite {n : ℕ} {S : VertexSet n} {G : Graph n}
    (h : IsCompleteMultipartite S G) :
    IsIntegralMatrix (cayleyMatrix (restrictTo S G)) := by
  obtain ⟨m, part, hpart⟩ := h
  let P : Fin (m + 1) → VertexSet n := fun i => {u ∈ S | part u = i}
  have hmat : cayleyMatrix (restrictTo S G) =
      cayleyMatrix (completeOn S) - ∑ i : Fin (m + 1), cayleyMatrix (completeOn (P i)) := by
    ext p q
    by_cases hsw : ∃ u v : Fin n, u ≠ v ∧ q = p * Equiv.swap u v
    · rcases hsw with ⟨u, v, huv, hq⟩
      simp only [Matrix.sub_apply, Matrix.sum_apply,
        cayleyMatrix_apply_of_eq_mul_swap _ huv hq]
      by_cases huS : u ∈ S
      · by_cases hvS : v ∈ S
        · have hKS : (completeOn S).Adj u v := ⟨huS, hvS, huv⟩
          rw [if_pos hKS]
          by_cases hp : part u = part v
          · have hGuv : ¬ (restrictTo S G).Adj u v := by
              intro h1
              exact ((hpart u huS v hvS).mp h1.2.2) hp
            rw [if_neg hGuv]
            have hsum : (∑ i : Fin (m + 1), if (completeOn (P i)).Adj u v then (1 : ℂ) else 0) = 1 := by
              rw [Finset.sum_eq_single (part u)]
              · exact if_pos ⟨⟨huS, rfl⟩, ⟨hvS, hp.symm⟩, huv⟩
              · intro i _ hi
                exact if_neg (fun h1 => hi h1.1.2.symm)
              · intro h1; exact absurd (Finset.mem_univ _) h1
            rw [hsum, sub_self]
          · have hGuv : (restrictTo S G).Adj u v := ⟨huS, hvS, (hpart u huS v hvS).mpr hp⟩
            rw [if_pos hGuv]
            have hsum : (∑ i : Fin (m + 1), if (completeOn (P i)).Adj u v then (1 : ℂ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun i _ => ?_
              exact if_neg (fun h1 => hp (h1.1.2.trans h1.2.1.2.symm))
            rw [hsum, sub_zero]
        · have h1 : ¬ (restrictTo S G).Adj u v := fun h => hvS h.2.1
          have h2 : ¬ (completeOn S).Adj u v := fun h => hvS h.2.1
          have h3 : ∀ i : Fin (m + 1), ¬ (completeOn (P i)).Adj u v := fun i h => hvS h.2.1.1
          simp [h1, h2, h3]
      · have h1 : ¬ (restrictTo S G).Adj u v := fun h => huS h.1
        have h2 : ¬ (completeOn S).Adj u v := fun h => huS h.1
        have h3 : ∀ i : Fin (m + 1), ¬ (completeOn (P i)).Adj u v := fun i h => huS h.1.1
        simp [h1, h2, h3]
    · simp only [Matrix.sub_apply, Matrix.sum_apply,
        cayleyMatrix_apply_of_not_swap _ hsw, Finset.sum_const_zero, sub_zero]
  rw [hmat]
  have hsum_int : IsIntegralMatrix (∑ i : Fin (m + 1), cayleyMatrix (completeOn (P i))) := by
    refine isIntegralMatrix_finset_sum Finset.univ _ ?_ (fun i _ => integral_cayleyMatrix_completeOn (P i))
    intro i _ j _
    by_cases hij : i = j
    · subst hij; rfl
    · refine cayleyMatrix_commute_of_disjoint ?_ (fun u v h => ⟨h.1, h.2.1⟩) (fun u v h => ⟨h.1, h.2.1⟩)
      exact Set.disjoint_left.mpr fun u hu hv => hij (hu.2.symm.trans hv.2)
  have hcomm : cayleyMatrix (completeOn S) * (∑ i : Fin (m + 1), cayleyMatrix (completeOn (P i))) =
      (∑ i : Fin (m + 1), cayleyMatrix (completeOn (P i))) * cayleyMatrix (completeOn S) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (cayleyMatrix_commute_completeOn_of_subset (S := P i) (T := S) (G := completeOn (P i))
      (fun u hu => hu.1) (fun u v h => ⟨h.1, h.2.1⟩)).symm
  exact isIntegralMatrix_sub_of_commute hcomm (integral_cayleyMatrix_completeOn S) hsum_int

private lemma isIntegralMatrix_of_disjointUnionOf {n : ℕ}
    {P : VertexSet n → Graph n → Prop}
    (hP : ∀ T H, P T H → IsIntegralMatrix (cayleyMatrix (restrictTo T H)))
    {S : VertexSet n} {G : Graph n} (h : DisjointUnionOf P S G) :
    IsIntegralMatrix (cayleyMatrix (restrictTo S G)) := by
  obtain ⟨m, comp, hcomp, hparts⟩ := h
  let C : Fin (m + 1) → VertexSet n := fun i => {u ∈ S | comp u = i}
  have hmat : cayleyMatrix (restrictTo S G) =
      ∑ i : Fin (m + 1), cayleyMatrix (restrictTo (C i) G) := by
    ext p q
    by_cases hsw : ∃ u v : Fin n, u ≠ v ∧ q = p * Equiv.swap u v
    · rcases hsw with ⟨u, v, huv, hq⟩
      simp only [Matrix.sum_apply, cayleyMatrix_apply_of_eq_mul_swap _ huv hq]
      by_cases hGuv : (restrictTo S G).Adj u v
      · rcases hGuv with ⟨huS, hvS, hadj⟩
        have hceq : comp u = comp v := hcomp u huS v hvS hadj
        rw [if_pos ⟨huS, hvS, hadj⟩, Finset.sum_eq_single (comp u)]
        · exact (if_pos ⟨⟨huS, rfl⟩, ⟨hvS, hceq.symm⟩, hadj⟩).symm
        · intro i _ hi
          exact if_neg (fun h1 => hi h1.1.2.symm)
        · intro h1; exact absurd (Finset.mem_univ _) h1
      · rw [if_neg hGuv]
        symm
        refine Finset.sum_eq_zero fun i _ => ?_
        exact if_neg (fun h1 => hGuv ⟨h1.1.1, h1.2.1.1, h1.2.2⟩)
    · simp only [Matrix.sum_apply, cayleyMatrix_apply_of_not_swap _ hsw, Finset.sum_const_zero]
  rw [hmat]
  refine isIntegralMatrix_finset_sum Finset.univ _ ?_ (fun i _ => hP (C i) G (hparts i))
  intro i _ j _
  by_cases hij : i = j
  · subst hij; rfl
  · refine cayleyMatrix_commute_of_disjoint ?_ (fun u v h => ⟨h.1, h.2.1⟩) (fun u v h => ⟨h.1, h.2.1⟩)
    exact Set.disjoint_left.mpr fun u hu hv => hij (hu.2.symm.trans hv.2)

private lemma isIntegralMatrix_of_generalizedAtMost {n : ℕ} :
    ∀ (depth : ℕ) (S : VertexSet n) (G : Graph n),
      GeneralizedAtMost depth S G → IsIntegralMatrix (cayleyMatrix (restrictTo S G)) := by
  intro depth
  induction depth with
  | zero =>
    intro S G h
    exact isIntegralMatrix_of_isCompleteMultipartite h
  | succ depth ih =>
    intro S G h
    rcases h with hprev | hwj
    · exact ih S G hprev
    · obtain ⟨m, _, part, H, hH_du, hH_part, _, hG_iff⟩ := hwj
      let U : VertexSet n := {u ∈ S | (part u).isSome = true}
      let P : Fin m → VertexSet n := fun i => {u ∈ S | part u = some i}
      have hH_restrict : ∀ i : Fin m, restrictTo (P i) (H i) = restrictTo S (H i) := by
        intro i
        ext u v
        simp only [restrictTo, P, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨huS, _⟩, ⟨hvS, _⟩, huv⟩
          exact ⟨huS, hvS, huv⟩
        · rintro ⟨huS, hvS, huv⟩
          have hp := hH_part i u huS v hvS huv
          exact ⟨⟨huS, hp.1⟩, ⟨hvS, hp.2⟩, huv⟩
      have hH_int : ∀ i : Fin m, IsIntegralMatrix (cayleyMatrix (restrictTo (P i) (H i))) := by
        intro i
        rw [hH_restrict i]
        exact isIntegralMatrix_of_disjointUnionOf ih (hH_du i)
      let D : Fin m → Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℂ := fun i =>
        cayleyMatrix (restrictTo (P i) (H i)) - cayleyMatrix (completeOn (P i))
      have hmat : cayleyMatrix (restrictTo S G) =
          cayleyMatrix (completeOn U) + ∑ i : Fin m, D i := by
        ext p q
        by_cases hsw : ∃ u v : Fin n, u ≠ v ∧ q = p * Equiv.swap u v
        · rcases hsw with ⟨u, v, huv, hq⟩
          simp only [D, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply,
            cayleyMatrix_apply_of_eq_mul_swap _ huv hq]
          by_cases huS : u ∈ S
          · by_cases hvS : v ∈ S
            · rcases hu : part u with _ | a
              · have hGuv : ¬ (restrictTo S G).Adj u v := by
                  rintro ⟨_, _, hadj⟩
                  rcases (hG_iff u huS v hvS).mp hadj with ⟨i, hi⟩ | ⟨i, _, _, hui, _⟩
                  · have hpu := (hH_part i u huS v hvS hi).1
                    rw [hu] at hpu; cases hpu
                  · rw [hu] at hui; cases hui
                have hU : ¬ (completeOn U).Adj u v := by
                  rintro ⟨⟨_, huU⟩, _, _⟩
                  simp [hu] at huU
                have hDi : ∀ i : Fin m,
                    (if (restrictTo (P i) (H i)).Adj u v then (1 : ℂ) else 0) -
                    (if (completeOn (P i)).Adj u v then (1 : ℂ) else 0) = 0 := by
                  intro i
                  have h1 : ¬ (restrictTo (P i) (H i)).Adj u v := by
                    rintro ⟨⟨_, hpu⟩, _, _⟩; rw [hu] at hpu; cases hpu
                  have h2 : ¬ (completeOn (P i)).Adj u v := by
                    rintro ⟨⟨_, hpu⟩, _, _⟩; rw [hu] at hpu; cases hpu
                  simp [h1, h2]
                simp [hGuv, hU, hDi]
              · rcases hv : part v with _ | b
                · have hGuv : ¬ (restrictTo S G).Adj u v := by
                    rintro ⟨_, _, hadj⟩
                    rcases (hG_iff u huS v hvS).mp hadj with ⟨i, hi⟩ | ⟨_, j, _, _, hvj⟩
                    · have hpv := (hH_part i u huS v hvS hi).2
                      rw [hv] at hpv; cases hpv
                    · rw [hv] at hvj; cases hvj
                  have hU : ¬ (completeOn U).Adj u v := by
                    rintro ⟨_, ⟨_, hvU⟩, _⟩
                    simp [hv] at hvU
                  have hDi : ∀ i : Fin m,
                      (if (restrictTo (P i) (H i)).Adj u v then (1 : ℂ) else 0) -
                      (if (completeOn (P i)).Adj u v then (1 : ℂ) else 0) = 0 := by
                    intro i
                    have h1 : ¬ (restrictTo (P i) (H i)).Adj u v := by
                      rintro ⟨_, ⟨_, hpv⟩, _⟩; rw [hv] at hpv; cases hpv
                    have h2 : ¬ (completeOn (P i)).Adj u v := by
                      rintro ⟨_, ⟨_, hpv⟩, _⟩; rw [hv] at hpv; cases hpv
                    simp [h1, h2]
                  simp [hGuv, hU, hDi]
                · have hU : (completeOn U).Adj u v := ⟨⟨huS, by simp [hu]⟩, ⟨hvS, by simp [hv]⟩, huv⟩
                  rw [if_pos hU]
                  by_cases hab : a = b
                  · subst hab
                    have hsum : (∑ i : Fin m,
                        ((if (restrictTo (P i) (H i)).Adj u v then (1 : ℂ) else 0) -
                         (if (completeOn (P i)).Adj u v then (1 : ℂ) else 0))) =
                        (if (H a).Adj u v then (1 : ℂ) else 0) - 1 := by
                      rw [Finset.sum_eq_single a]
                      · have hKPa : (completeOn (P a)).Adj u v := ⟨⟨huS, hu⟩, ⟨hvS, hv⟩, huv⟩
                        have hHiff : (restrictTo (P a) (H a)).Adj u v ↔ (H a).Adj u v := by
                          simp [restrictTo, P, huS, hvS, hu, hv]
                        simp [hKPa, hHiff]
                      · intro i _ hia
                        have h1 : ¬ (restrictTo (P i) (H i)).Adj u v := by
                          rintro ⟨⟨_, hpu⟩, _, _⟩
                          rw [hu] at hpu
                          exact hia (Option.some.inj hpu).symm
                        have h2 : ¬ (completeOn (P i)).Adj u v := by
                          rintro ⟨⟨_, hpu⟩, _, _⟩
                          rw [hu] at hpu
                          exact hia (Option.some.inj hpu).symm
                        simp [h1, h2]
                      · intro h1; exact absurd (Finset.mem_univ _) h1
                    have hGiff : (restrictTo S G).Adj u v ↔ (H a).Adj u v := by
                      simp only [restrictTo, huS, hvS, true_and]
                      rw [hG_iff u huS v hvS]
                      constructor
                      · rintro (⟨i, hi⟩ | ⟨i, j, hij, hui, hvj⟩)
                        · have hpu := (hH_part i u huS v hvS hi).1
                          rw [hu] at hpu
                          have hia : i = a := (Option.some.inj hpu).symm
                          rwa [hia] at hi
                        · rw [hu] at hui; rw [hv] at hvj
                          exact absurd ((Option.some.inj hui).symm.trans (Option.some.inj hvj)) hij
                      · intro ha
                        exact Or.inl ⟨a, ha⟩
                    rw [hsum]
                    by_cases hHa : (H a).Adj u v <;> simp [hGiff, hHa]
                  · have hGuv : (restrictTo S G).Adj u v :=
                      ⟨huS, hvS, (hG_iff u huS v hvS).mpr (Or.inr ⟨a, b, hab, hu, hv⟩)⟩
                    have hsum : (∑ i : Fin m,
                        ((if (restrictTo (P i) (H i)).Adj u v then (1 : ℂ) else 0) -
                         (if (completeOn (P i)).Adj u v then (1 : ℂ) else 0))) = 0 := by
                      refine Finset.sum_eq_zero fun i _ => ?_
                      have h1 : ¬ (restrictTo (P i) (H i)).Adj u v := by
                        rintro ⟨⟨_, hpu⟩, ⟨_, hpv⟩, _⟩
                        rw [hu] at hpu; rw [hv] at hpv
                        exact hab ((Option.some.inj hpu).trans (Option.some.inj hpv).symm)
                      have h2 : ¬ (completeOn (P i)).Adj u v := by
                        rintro ⟨⟨_, hpu⟩, ⟨_, hpv⟩, _⟩
                        rw [hu] at hpu; rw [hv] at hpv
                        exact hab ((Option.some.inj hpu).trans (Option.some.inj hpv).symm)
                      simp [h1, h2]
                    rw [if_pos hGuv, hsum, add_zero]
            · have h1 : ¬ (restrictTo S G).Adj u v := fun h => hvS h.2.1
              have h2 : ¬ (completeOn U).Adj u v := fun h => hvS h.2.1.1
              have h3 : ∀ i : Fin m, ¬ (restrictTo (P i) (H i)).Adj u v := fun i h => hvS h.2.1.1
              have h4 : ∀ i : Fin m, ¬ (completeOn (P i)).Adj u v := fun i h => hvS h.2.1.1
              simp [h1, h2, h3, h4]
          · have h1 : ¬ (restrictTo S G).Adj u v := fun h => huS h.1
            have h2 : ¬ (completeOn U).Adj u v := fun h => huS h.1.1
            have h3 : ∀ i : Fin m, ¬ (restrictTo (P i) (H i)).Adj u v := fun i h => huS h.1.1
            have h4 : ∀ i : Fin m, ¬ (completeOn (P i)).Adj u v := fun i h => huS h.1.1
            simp [h1, h2, h3, h4]
        · simp only [D, Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply,
            cayleyMatrix_apply_of_not_swap _ hsw, sub_self, Finset.sum_const_zero, add_zero]
      rw [hmat]
      have hD_int : ∀ i : Fin m, IsIntegralMatrix (D i) := by
        intro i
        have hcomm_i : cayleyMatrix (restrictTo (P i) (H i)) * cayleyMatrix (completeOn (P i)) =
            cayleyMatrix (completeOn (P i)) * cayleyMatrix (restrictTo (P i) (H i)) :=
          cayleyMatrix_commute_completeOn_of_subset (Set.Subset.refl (P i))
            (fun u v h => ⟨h.1, h.2.1⟩)
        exact isIntegralMatrix_sub_of_commute hcomm_i (hH_int i)
          (integral_cayleyMatrix_completeOn (P i))
      have hD_comm : ∀ i ∈ (Finset.univ : Finset (Fin m)),
          ∀ j ∈ (Finset.univ : Finset (Fin m)), D i * D j = D j * D i := by
        intro i _ j _
        by_cases hij : i = j
        · subst hij; rfl
        · have hdisj : Disjoint (P i) (P j) :=
            Set.disjoint_left.mpr fun u hu hv =>
              hij (Option.some.inj (hu.2.symm.trans hv.2))
          have h1 := cayleyMatrix_commute_of_disjoint hdisj
            (G := restrictTo (P i) (H i)) (H := restrictTo (P j) (H j))
            (fun u v h => ⟨h.1, h.2.1⟩) (fun u v h => ⟨h.1, h.2.1⟩)
          have h2 := cayleyMatrix_commute_of_disjoint hdisj
            (G := restrictTo (P i) (H i)) (H := completeOn (P j))
            (fun u v h => ⟨h.1, h.2.1⟩) (fun u v h => ⟨h.1, h.2.1⟩)
          have h3 := cayleyMatrix_commute_of_disjoint hdisj
            (G := completeOn (P i)) (H := restrictTo (P j) (H j))
            (fun u v h => ⟨h.1, h.2.1⟩) (fun u v h => ⟨h.1, h.2.1⟩)
          have h4 := cayleyMatrix_commute_of_disjoint hdisj
            (G := completeOn (P i)) (H := completeOn (P j))
            (fun u v h => ⟨h.1, h.2.1⟩) (fun u v h => ⟨h.1, h.2.1⟩)
          simp only [D, sub_mul, mul_sub]
          rw [h1, h2, h3, h4]
          abel
      have hsumD_int : IsIntegralMatrix (∑ i : Fin m, D i) :=
        isIntegralMatrix_finset_sum Finset.univ D hD_comm (fun i _ => hD_int i)
      have hU_comm : cayleyMatrix (completeOn U) * (∑ i : Fin m, D i) =
          (∑ i : Fin m, D i) * cayleyMatrix (completeOn U) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hPiU : P i ⊆ U := fun u hu => ⟨hu.1, by simp [hu.2]⟩
        have h1 := (cayleyMatrix_commute_completeOn_of_subset hPiU
          (G := restrictTo (P i) (H i)) (fun u v h => ⟨h.1, h.2.1⟩)).symm
        have h2 := (cayleyMatrix_commute_completeOn_of_subset hPiU
          (G := completeOn (P i)) (fun u v h => ⟨h.1, h.2.1⟩)).symm
        simp only [D, mul_sub, sub_mul, h1, h2]
      exact isIntegralMatrix_add_of_commute hU_comm
        (integral_cayleyMatrix_completeOn U) hsumD_int

end GraphInduction

theorem OMA.solution : OMA.R_arxiv_2305_00279_R1.H1 := by
  intro n _ G ⟨depth, hgen⟩
  have h := isIntegralMatrix_of_generalizedAtMost depth Set.univ G hgen
  rwa [restrictTo_univ] at h
