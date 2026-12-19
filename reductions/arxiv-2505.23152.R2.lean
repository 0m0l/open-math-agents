import OMAStatements.S_arxiv_2505_23152

-- Credit: @damred
/-!
# RPCD: scalar even-return tests and an unconditional high-curvature bound

Kim, Lee and Yun, arXiv:2505.23152, Conjecture 4.1.
The source is an open conjecture, not solved here.
The restricted quadratic term is motivated by Proposition 4.1 of Xiao Li
and Ruoyu Sun, arXiv:2612.09654, and the weight experiments reported by
@jamesrandolph31-maker (notes 1847246, 2038846, 2500351). R1.H1 already established existence of the limit;
we give a direct log-convex return-moment argument for the finite tests.

For A ≥ sI with 1/2 ≤ s < 1, write b = 2s - 1, F(x) = xᵀAx and
W(x) = F(x) - b|x|². Our one-sweep estimate is 4s E W(y) ≤ W(x).
The gap after summing a dynamic-programming step over remaining labels
is nonnegative by completing squares (quad_gap). This disposes of the
spectral tail in every dimension without requiring a moment hypothesis.

Dimensions one and two are settled directly by expanding a full sweep.
The two remaining tests are finite scalar inequalities: start from a single
basis vector eᵢ, take 2k independent sweeps, and square the i-th entry of
the resulting gradient. No operator norm, arbitrary starting vector or
limit is needed in either hypothesis. Uniform reversal relates the return
sum to the squared Frobenius norm of a k-sweep covariance. In particular,
all the tests are polynomial inequalities in the data for fixed n and k.
The converse is proved too: see scalar_return_iff. The dimensional cases
and the high-curvature region 4s(1 - 1/n)ⁿ ≥ 1 use no return hypothesis.
-/

namespace OMA.R_arxiv_2505_23152_R2

open Matrix Finset
open scoped BigOperators

section

variable {ι : Type*} [DecidableEq ι]

private lemma orders_card (s : Finset ι) :
    s.toList.permutations.toFinset.card = s.card.factorial := by
  rw [List.toFinset_card_of_nodup (List.nodup_permutations _ s.nodup_toList),
    List.length_permutations, Finset.length_toList]

private lemma orders_sum (s : Finset ι) (hs : s.Nonempty) (f : List ι → ℝ) :
    ∑ l ∈ s.toList.permutations.toFinset, f l =
    ∑ i ∈ s, ∑ l ∈ (s.erase i).toList.permutations.toFinset, f (i :: l) := by
  let T (i : ι) := (s.erase i).toList.permutations.toFinset
  let g : (Σ _ : ι, List ι) → List ι := fun p => p.1 :: p.2
  have hm : Set.MapsTo g ↑(s.sigma T) ↑s.toList.permutations.toFinset := by
    rintro ⟨i,l⟩ h
    obtain ⟨hi,hl⟩ := Finset.mem_sigma.mp h
    have ha := List.mem_permutations.mp (List.mem_toFinset.mp hl)
    have ha' := ha.nodup_iff.mpr (s.erase i).nodup_toList
    have hmi (j : ι) : j ∈ l ↔ j ≠ i ∧ j ∈ s := by
      rw [ha.mem_iff, Finset.mem_toList, Finset.mem_erase]
    change i :: l ∈ s.toList.permutations.toFinset
    rw [List.mem_toFinset, List.mem_permutations]
    refine (List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨by simp [hmi],ha'⟩)
      s.nodup_toList).mpr ?_
    intro j
    rw [List.mem_cons, hmi, Finset.mem_toList]
    by_cases hji : j = i
    · subst j; simp [hi]
    · simp [hji]
  have hj : Set.InjOn g ↑(s.sigma T) := by
    rintro ⟨i,l⟩ _ ⟨j,k⟩ _ h
    obtain ⟨rfl,rfl⟩ := List.cons.inj h
    rfl
  have hc : s.toList.permutations.toFinset.card ≤ (s.sigma T).card := by
    rw [orders_card, Finset.card_sigma]
    have e : ∑ i ∈ s, (T i).card = s.card * (s.card - 1).factorial := by
      rw [← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun i hi => by
        simp only [T,orders_card,Finset.card_erase_of_mem hi]
    rw [e]
    have hd : s.card - 1 + 1 = s.card := Nat.sub_add_cancel (Finset.card_pos.mpr hs)
    exact le_of_eq (by
      have hd' := Nat.factorial_succ (s.card - 1)
      rw [hd] at hd'
      exact hd')
  symm
  rw [Finset.sum_sigma' s T (fun i l => f (i :: l))]
  exact Finset.sum_nbij g (fun _ h => hm h) hj
    (Finset.surjOn_of_injOn_of_card_le _ hm hj hc) (fun _ _ => rfl)

private lemma orders_all {n : ℕ} (f : List (Fin n) → ℝ) :
    ∑ π : Equiv.Perm (Fin n), f (List.ofFn (fun i => π i)) =
      ∑ l ∈ (Finset.univ : Finset (Fin n)).toList.permutations.toFinset, f l := by
  let g (π : Equiv.Perm (Fin n)) := List.ofFn (fun i => π i)
  have hm : Set.MapsTo g ↑(Finset.univ : Finset (Equiv.Perm (Fin n)))
      ↑(Finset.univ : Finset (Fin n)).toList.permutations.toFinset := by
    intro π _
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_permutations]
    apply (List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr π.injective)
      Finset.univ.nodup_toList).mpr
    intro j
    simp only [List.mem_ofFn, Finset.mem_toList, Finset.mem_univ, iff_true]
    exact π.surjective j
  have hj : Set.InjOn g ↑(Finset.univ : Finset (Equiv.Perm (Fin n))) := by
    intro π _ ρ _ h
    exact Equiv.ext (congrFun (List.ofFn_injective h))
  have hc : (Finset.univ : Finset (Fin n)).toList.permutations.toFinset.card ≤
      (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
    rw [orders_card, Finset.card_univ, Finset.card_univ, Fintype.card_perm]
  exact Finset.sum_nbij g (fun _ h => hm h) hj
    (Finset.surjOn_of_injOn_of_card_le _ hm hj hc) (fun _ _ => rfl)

/-- A supermartingale with an optional witness at each node. The witness can
be reselected after any prefix of the random order. -/
lemma perm_bound {V : Type*} {n : ℕ} (step : V → Fin n → V) (W : V → ℝ)
    (D : V → Finset (Fin n) → V → ℝ) (ok : Finset (Fin n) → V → Prop)
    (hdone : ∀ x p, ok ∅ p → W x ≤ D x ∅ p)
    (hstep : ∀ x s p, ok s p → ∃ z : Fin n → V,
      (∀ i ∈ s, ok (s.erase i) (z i)) ∧
      ∑ i ∈ s, D (step x i) (s.erase i) (z i) ≤ s.card • D x s p)
    (x p : V) (hp : ok Finset.univ p) :
    ∑ π : Equiv.Perm (Fin n), W ((List.ofFn fun i => π i).foldl step x) ≤
      (n.factorial : ℝ) * D x Finset.univ p := by
  have aux (s : Finset (Fin n)) (u v : V) (hv : ok s v) :
      ∑ l ∈ s.toList.permutations.toFinset, W (l.foldl step u) ≤
        (s.card.factorial : ℝ) * D u s v := by
    induction s using Finset.strongInductionOn generalizing u v with
    | _ s ih =>
      rcases s.eq_empty_or_nonempty with rfl | hs
      · simpa [List.permutations_nil] using hdone u v hv
      obtain ⟨z,hz,hb⟩ := hstep u s v hv
      rw [orders_sum s hs (fun l => W (l.foldl step u))]
      calc
        _ ≤ ∑ i ∈ s, (((s.card - 1).factorial : ℕ) : ℝ) *
            D (step u i) (s.erase i) (z i) := by
          apply Finset.sum_le_sum
          intro i hi
          simpa only [List.foldl_cons, Finset.card_erase_of_mem hi] using
            ih (s.erase i) (Finset.erase_ssubset hi) (step u i) (z i) (hz i hi)
        _ ≤ (((s.card - 1).factorial : ℕ) : ℝ) * (s.card • D u s v) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hb (by positivity)
        _ = _ := by
          have hfac := Nat.factorial_succ (s.card - 1)
          rw [Nat.sub_add_cancel (Finset.card_pos.mpr hs)] at hfac
          rw [hfac, Nat.cast_mul, nsmul_eq_mul]
          ring
  rw [orders_all (fun l => W (l.foldl step x))]
  simpa only [Finset.card_univ, Fintype.card_fin] using aux Finset.univ x p hp

end

open Matrix Finset
section

variable {ι : Type*} [Fintype ι]

lemma transpose_dot {A : Matrix ι ι ℝ} (hA : A.PosDef) (x y : ι → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  have e := Matrix.dotProduct_transpose_mulVec A x y
  rw [(Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).eq] at e
  exact e

lemma cut_dot {s : Finset ι} {x : ι → ℝ} (hx : ∀ i ∉ s, x i = 0)
    (z : ι → ℝ) :
    ∑ i ∈ s, x i * z i = x ⬝ᵥ z := by
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  rw [hx i hi, zero_mul]

/-- A principal linear system, regarded as a vector extended by zero. -/
lemma restricted_point [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) (x : ι → ℝ) (s : Finset ι) :
    ∃ p : ι → ℝ, (∀ i ∉ s, p i = 0) ∧ (∀ i ∈ s, (A *ᵥ p) i = (A *ᵥ x) i) := by
  let M := A.submatrix (fun i : s => (i : ι)) (fun i : s => (i : ι))
  have hM : M.PosDef := hA.submatrix Subtype.val_injective
  obtain ⟨q,hq⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hM.isUnit)
    (fun i : s => (A *ᵥ x) i)
  let p (i : ι) := if h : i ∈ s then q ⟨i,h⟩ else 0
  refine ⟨p, fun i hi => by simp [p,hi], ?_⟩
  intro i hi
  change (∑ j, A i j * p j) = _
  rw [← Finset.sum_subset (s₁ := s) (s₂ := Finset.univ) (Finset.subset_univ _)
    (f := fun j => A i j * p j) (by
      intro j _ hj
      simp [p,hj])]
  rw [← s.sum_attach, Finset.attach_eq_univ]
  have e := congrFun hq ⟨i,hi⟩
  change (∑ j : s, A i j * q j) = (A *ᵥ x) i at e
  simpa [p] using e

lemma optimal_point {A : Matrix ι ι ℝ} (hA : A.PosDef) (s : Finset ι)
    (x p q : ι → ℝ) (hp : ∀ i ∉ s, p i = 0) (hq : ∀ i ∉ s, q i = 0)
    (ho : ∀ i ∈ s, (A *ᵥ p) i = (A *ᵥ x) i) :
    2 * (q ⬝ᵥ (A *ᵥ x)) - q ⬝ᵥ (A *ᵥ q) ≤
      2 * (p ⬝ᵥ (A *ᵥ x)) - p ⬝ᵥ (A *ᵥ p) := by
  have e (z : ι → ℝ) (hz : ∀ i ∉ s, z i = 0) :
      z ⬝ᵥ (A *ᵥ x) = z ⬝ᵥ (A *ᵥ p) := by
    rw [← cut_dot hz, ← cut_dot hz]
    exact Finset.sum_congr rfl fun i hi => by rw [ho i hi]
  have hn : 0 ≤ (q - p) ⬝ᵥ (A *ᵥ (q - p)) := by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg (q - p)
  rw [e q hq, e p hp]
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub, transpose_dot hA p q] at hn
  linarith only [hn]

lemma del_pair [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) (hd : ∀ i, A i i = 1)
    (x y : ι → ℝ) (i : ι) (u v : ℝ) :
    (x - Pi.single i u) ⬝ᵥ (A *ᵥ (y - Pi.single i v)) =
      x ⬝ᵥ (A *ᵥ y) - u * (A *ᵥ y) i - v * (A *ᵥ x) i + u*v := by
  have es : (A *ᵥ (Pi.single i v)) i = v := by
    change (fun j => A i j) ⬝ᵥ (Pi.single i v) = v
    rw [dotProduct_single]
    simp [hd]
  rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    transpose_dot hA x (Pi.single i v), single_dotProduct, single_dotProduct,
    single_dotProduct, es]
  ring

lemma del_sq [DecidableEq ι] (x : ι → ℝ) (i : ι) (u : ℝ) :
    (x - Pi.single i u) ⬝ᵥ (x - Pi.single i u) =
      x ⬝ᵥ x - 2*u*x i + u^2 := by
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_single, single_dotProduct, single_dotProduct, Pi.single_eq_same]
  ring

lemma cut_del {κ : Type*} [DecidableEq κ] (s : Finset κ) (x : κ → ℝ) {i : κ} (hi : i ∈ s) (u : ℝ) :
    (fun j => if j ∈ s.erase i then (x - Pi.single i u : κ → ℝ) j else 0) =
      (fun j => if j ∈ s then x j else 0) - Pi.single i (x i) := by
  ext j
  by_cases he : j = i
  · subst j; simp [hi]
  · simp [he,Finset.mem_erase,Pi.single_eq_of_ne]

lemma quad_gap {A : Matrix ι ι ℝ} (hA : A.PosDef) (s b : ℝ)
    (hs : 1/2 ≤ s) (hb : b = 2*s-1)
    (hl : ∀ y, s * (y ⬝ᵥ y) ≤ y ⬝ᵥ (A *ᵥ y)) (x p : ι → ℝ) :
    -8*s^2 * (p ⬝ᵥ (A *ᵥ p)) + 8*s*b * (x ⬝ᵥ (A *ᵥ p))
      - 2*b^2 * (x ⬝ᵥ (A *ᵥ x)) + 4*s^2 * (p ⬝ᵥ p) - 2*s*b * (x ⬝ᵥ x) ≤ 0 := by
  have h := hl ((2*s) • p - b • x)
  simp only [mulVec_sub, mulVec_smul, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul,
    transpose_dot hA p x, dotProduct_comm p x] at h
  have hp : 0 ≤ (p-x) ⬝ᵥ (p-x) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg ((p-x) i)
  simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm p x] at hp
  have hc : 0 ≤ 4*s^2*b := by have : 0 ≤ b := by linarith
                              positivity
  have hq := mul_nonneg hc hp
  rw [hb] at h hq ⊢
  linarith only [h,hq]

end

open Matrix Finset

section

set_option maxHeartbeats 1500000 in
/- The noncommuting, arbitrary-spectrum bound. The input may be arbitrary,
not just an eigenvector. The proof uses only a one-step quadratic identity,
least squares on the remaining labels, and deletion from uniform orders. -/
lemma one_sweep {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hd : ∀ i, A i i = 1)
    (s : ℝ) (hs : 1/2 ≤ s)
    (hl : ∀ y, s * (y ⬝ᵥ y) ≤ y ⬝ᵥ (A *ᵥ y)) (x : Fin n → ℝ) :
    let W (y : Fin n → ℝ) := y ⬝ᵥ (A *ᵥ y) - (2*s-1) * (y ⬝ᵥ y)
    let step (y : Fin n → ℝ) (i : Fin n) :=
      Function.update y i (y i - (A *ᵥ y) i)
    ∑ π : Equiv.Perm (Fin n), 4*s*W ((List.ofFn fun i => π i).foldl step x)
      ≤ (n.factorial : ℝ) * W x := by
  intro W step
  let b := 2*s-1
  let cut (U : Finset (Fin n)) (y : Fin n → ℝ) :=
    fun i => if i ∈ U then y i else 0
  let D (y : Fin n → ℝ) (U : Finset (Fin n)) (p : Fin n → ℝ) :=
    4*s * W y + (4*s-1)*b * (cut U y ⬝ᵥ cut U y)
      + b^2 * (cut U y ⬝ᵥ (A *ᵥ cut U y))
      - 4*s^2 * (2 * (p ⬝ᵥ (A *ᵥ y)) - p ⬝ᵥ (A *ᵥ p))
  let ok (U : Finset (Fin n)) (p : Fin n → ℝ) := ∀ i ∉ U, p i = 0
  have hdone (y p : Fin n → ℝ) (hp : ok ∅ p) : 4*s * W y ≤ D y ∅ p := by
    have ep : p = 0 := funext fun i => hp i (Finset.notMem_empty _)
    have ec : cut ∅ y = 0 := by ext i; simp [cut]
    simp [D,ep,ec]
  have hstep (y : Fin n → ℝ) (U : Finset (Fin n)) (q : Fin n → ℝ)
      (hq : ok U q) : ∃ z : Fin n → Fin n → ℝ,
        (∀ i ∈ U, ok (U.erase i) (z i)) ∧
        ∑ i ∈ U, D (step y i) (U.erase i) (z i) ≤ U.card • D y U q := by
    obtain ⟨p,hp,ho⟩ := restricted_point hA y U
    have hopt : D y U p ≤ D y U q := by
      dsimp only [D]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_left (optimal_point hA U y p q hp hq ho)
        (by positivity)) _
    let z (i : Fin n) := p - Pi.single i (p i)
    refine ⟨z,?_,?_⟩
    · intro i _ j hj
      by_cases h : j = i
      · subst j; simp [z]
      · have hj' : j ∉ U := fun hmem => hj (Finset.mem_erase.mpr ⟨h,hmem⟩)
        simp [z, h, hp j hj', Pi.single_eq_of_ne]
    let X := cut U y
    have hX : ∀ i ∉ U, X i = 0 := fun i hi => by simp [X,cut,hi]
    have e (i : Fin n) (hi : i ∈ U) :
        D (step y i) (U.erase i) (z i) - D y U p =
        -8*s^2 * (p i * (A *ᵥ p) i) + 8*s*b * (X i * (A *ᵥ p) i)
          - 2*b^2 * (X i * (A *ᵥ X) i) + 4*s^2 * (p i * p i)
          - 2*s*b * (X i * X i) := by
      have ey : step y i = y - Pi.single i ((A *ᵥ y) i) := by
        ext j
        by_cases eij : j = i
        · subst j; simp [step]
        · simp [step, eij, Function.update_of_ne, Pi.single_eq_of_ne]
      have ec : cut (U.erase i) (step y i) = X - Pi.single i (X i) := by
        have hxi : X i = y i := by simp [X,cut,hi]
        rw [ey,hxi]
        exact cut_del U y hi _
      have hxi : X i = y i := by simp [X,cut,hi]
      dsimp only [D,W,z]
      rw [ec, ey]
      change _ + _ + _ - _ - (_ + (4*s-1)*b * (X ⬝ᵥ X)
        + b^2 * (X ⬝ᵥ (A *ᵥ X)) - _) = _
      rw [del_pair hA hd,del_sq,del_sq,del_pair hA hd,del_pair hA hd,del_pair hA hd,
        ho i hi,hxi]
      dsimp only [b]
      ring
    apply le_trans _ (nsmul_le_nsmul_right hopt U.card)
    rw [← Finset.sum_const]
    apply sub_nonpos.mp
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl e]
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      cut_dot hp, cut_dot hX]
    exact quad_gap hA s b hs rfl hl X p
  have hh := perm_bound step (fun y => 4*s * W y) D ok hdone hstep x x
    (fun i hi => (hi (Finset.mem_univ i)).elim)
  have he : D x Finset.univ x = W x := by
    have e : cut Finset.univ x = x := by ext i; simp [cut]
    dsimp only [D,W,b]
    rw [e]
    ring
  rw [he] at hh
  exact hh

end

open Matrix Filter Finset
open scoped Topology

section

/-- Iteration needs only the per-sweep estimate and independent uniform orders. -/
lemma iter_bound {V P : Type*} [Fintype P] (step : V → P → V) (W : V → ℝ)
    (c : ℝ) (hc : 0 ≤ c) (h : ∀ x, (∑ p, W (step x p)) ≤ c * W x)
    (k : ℕ) (x : V) :
    ∑ l : Fin k → P, W ((List.ofFn l).foldl step x) ≤ c^k * W x := by
  classical
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1) => P)
    rw [← e.sum_comp (fun l => W ((List.ofFn l).foldl step x)), Fintype.sum_prod_type]
    calc
      _ ≤ ∑ p : P, c^k * W (step x p) := by
        apply Finset.sum_le_sum
        intro p _
        change (∑ l : Fin k → P, W ((List.ofFn (Fin.cons p l)).foldl step x)) ≤ _
        simpa only [List.ofFn_cons, List.foldl_cons] using ih (step x p)
      _ ≤ c^k * (c * W x) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (h x) (pow_nonneg hc _)
      _ = _ := by rw [pow_succ, mul_assoc]

lemma bound_from_powers (f : ℕ → ℝ) (C r q : ℝ) (hc : 0 < C) (hq : 0 ≤ q)
    (hf : ∀ k, 0 ≤ f k) (h : ∀ k, f k ≤ C * q^k)
    (hr : Tendsto (fun k => (f k) ^ (1 / (k : ℝ))) atTop (𝓝 r)) :
    r ≤ q := by
  have hm : Tendsto (fun k : ℕ => C ^ (1/(k : ℝ))) atTop (𝓝 1) := by
    have hlim := (tendsto_const_nhds (x := C) : Tendsto _ (atTop : Filter ℕ) _).rpow
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)) (Or.inl hc.ne')
    simpa using hlim
  have hu : Tendsto (fun k : ℕ => C ^ (1/(k : ℝ)) * q) atTop (𝓝 q) := by
    simpa using hm.mul_const q
  apply le_of_tendsto_of_tendsto hr hu
  filter_upwards [eventually_gt_atTop 0] with k hk
  calc
    _ ≤ (C * q^k) ^ (1/(k:ℝ)) := Real.rpow_le_rpow (hf k) (h k) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hc.le (pow_nonneg hq _),one_div,
        Real.pow_rpow_inv_natCast hq hk.ne']

lemma lower_form {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (s : ℝ) (h : ∀ i, s ≤ hA.isHermitian.eigenvalues i) (x : Fin n → ℝ) :
    s * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x) := by
  let U := hA.isHermitian.eigenvectorUnitary
  have he : A - s • (1 : Matrix (Fin n) (Fin n) ℝ) =
      Unitary.conjStarAlgAut ℝ _ U
        (diagonal (fun i => hA.isHermitian.eigenvalues i - s)) := by
    have he' : diagonal (fun i => hA.isHermitian.eigenvalues i - s) =
        diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) -
          s • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst j; simp
      · simp [hij]
    rw [he',map_sub,map_smul,map_one]
    exact congrArg (fun z : Matrix (Fin n) (Fin n) ℝ => z - s • 1) hA.isHermitian.spectral_theorem
  have hp : (A - s • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    rw [he]
    simp [Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff,
      Matrix.posSemidef_diagonal_iff, h]
  have hnx := hp.dotProduct_mulVec_nonneg x
  simpa [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,sub_nonneg] using hnx

end

open Matrix Filter Finset
open scoped Topology

section

set_option maxHeartbeats 1000000 in
/- The rate bound for high curvature; the limit need not be constructed again. -/
theorem rate {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hd : ∀ i, A i i = 1) (s : ℝ) (hs : 1/2 ≤ s) (hs1 : s < 1)
    (hmin : ∀ i, s ≤ hA.isHermitian.eigenvalues i)
    (x : Fin n → ℝ) (hx : x ≠ 0) (r : ℝ) :
    let sweep (y : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :=
      (List.ofFn fun i => π i).foldl
        (fun v i => Function.update v i (v i - (A *ᵥ v) i)) y
    let N (y : Fin n → ℝ) := ∑ i, (y i)^2
    Tendsto (fun k : ℕ =>
      (((∑ orders : Fin k → Equiv.Perm (Fin n), N ((List.ofFn orders).foldl sweep x))
        / (n.factorial:ℝ)^k) / N x) ^ (1/(k:ℝ))) atTop (𝓝 r) →
      r ≤ 1 / (4*s) := by
  intro sweep N ht
  have hs0 : 0 < s := by linarith
  let W (y : Fin n → ℝ) := y ⬝ᵥ (A *ᵥ y) - (2*s-1) * (y ⬝ᵥ y)
  have hN (y : Fin n → ℝ) : N y = y ⬝ᵥ y := by simp [N, dotProduct, pow_two]
  have hN0 (y : Fin n → ℝ) : 0 ≤ N y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hNx : 0 < N x := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
  have hbound (y) : (1-s)*N y ≤ W y := by
    dsimp only [W]
    rw [hN]
    linarith only [lower_form hA s hmin y]
  have hs1' := sub_pos.mpr hs1
  have hW : 0 < W x := lt_of_lt_of_le (mul_pos hs1' hNx) (hbound x)
  have hp : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hsw (y) :
      (∑ π, W (sweep y π)) ≤ ((n.factorial:ℝ) * (1/(4*s))) * W y := by
    have h := one_sweep hA hd s hs (lower_form hA s hmin) y
    change (∑ π, 4*s * W (sweep y π)) ≤ (n.factorial:ℝ) * W y at h
    rw [← Finset.mul_sum] at h
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < 4*s)).mp
    refine h.trans_eq ?_
    field_simp
  apply bound_from_powers _ (W x / ((1-s)*N x)) r _ (by positivity) (by positivity) _ _ ht
  · intro k
    exact div_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => hN0 _) (by positivity)) hNx.le
  intro k
  let y (l : Fin k → Equiv.Perm (Fin n)) := (List.ofFn l).foldl sweep x
  have htot :
      (1-s)*(∑ l, N (y l)) ≤ ((n.factorial:ℝ)*(1/(4*s)))^k * W x := by
    rw [Finset.mul_sum]
    exact le_trans (Finset.sum_le_sum fun l _ => hbound (y l))
      (iter_bound sweep W _ (by positivity) hsw k x)
  rw [mul_pow] at htot
  change ((∑ l, N (y l)) / (n.factorial:ℝ)^k) / N x ≤ _
  field_simp
  rw [mul_comm 4 s] at htot
  linarith only [htot]

/-- The unconditional spectral-tail estimate, including the identity endpoint. -/
theorem high_rate {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hd : ∀ i, A i i = 1) (s : ℝ) (hs : 1/2 ≤ s) (hs1 : s ≤ 1)
    (hmin : ∀ i, s ≤ hA.isHermitian.eigenvalues i)
    (x : Fin n → ℝ) (hx : x ≠ 0) (r : ℝ) :
    let sweep (y : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :=
      (List.ofFn fun i => π i).foldl
        (fun v i => Function.update v i (v i - (A *ᵥ v) i)) y
    let N (y : Fin n → ℝ) := ∑ i, (y i)^2
    Tendsto (fun k : ℕ =>
      (((∑ orders : Fin k → Equiv.Perm (Fin n), N ((List.ofFn orders).foldl sweep x))
        / (n.factorial:ℝ)^k) / N x) ^ (1/(k:ℝ))) atTop (𝓝 r) →
      r ≤ 1 / (4*s) := by
  intro sweep N ht
  rcases hs.eq_or_lt with h | h
  · exact rate hA hd s hs (by linarith) hmin x hx r ht
  by_contra! hr
  have hs0 : 0 < s := by linarith
  have hr' : 0 < r := lt_trans (by positivity) hr
  have he : 1/(4*r) < s := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hr
    linarith only [hr]
  let c := (max (1/2) (1/(4*r)) + s) / 2
  have hc : max (1/2) (1/(4*r)) < s := max_lt h he
  have hc1 : c < s := by dsimp only [c]; linarith
  have hc0 : max (1/2) (1/(4*r)) < c := by dsimp only [c]; linarith
  have hc2 : 1/2 ≤ c := (le_max_left _ _).trans hc0.le
  have hc3 : 1/(4*r) < c := lt_of_le_of_lt (le_max_right _ _) hc0
  have hc4 : 0 < c := by linarith
  have hcr := rate hA hd c hc2 (hc1.trans_le hs1) (fun i => hc1.le.trans (hmin i))
    x hx r ht
  rw [le_div_iff₀ (by positivity)] at hcr
  rw [div_lt_iff₀ (by positivity)] at hc3
  linarith only [hc3,hcr]

end

open Matrix Finset
open scoped BigOperators

section

lemma word_adjoint {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    let act (x : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :=
      (List.ofFn fun i => π i).foldl
        (fun y i => Function.update y i (y i - (A *ᵥ y) i)) x
    ∃ e : Equiv.Perm (Equiv.Perm (Fin n)), ∀ x y π,
      act x π ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ (A *ᵥ act y (e π)) := by
  intro act
  let step (y : Fin n → ℝ) (i : Fin n) := Function.update y i (y i - (A *ᵥ y) i)
  have eStep (x : Fin n → ℝ) (i) : step x i = x - Pi.single i ((A *ᵥ x) i) := by
    ext j
    by_cases h : j = i
    · subst j; simp [step]
    · simp [step,h,Function.update_of_ne,Pi.single_eq_of_ne]
  have hadj (x y : Fin n → ℝ) (i) :
      step x i ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ (A *ᵥ step y i) := by
    rw [eStep,eStep,mulVec_sub,sub_dotProduct,dotProduct_sub,
      transpose_dot hA x (Pi.single i ((A *ᵥ y) i)),single_dotProduct,single_dotProduct]
    ring
  have hlist (l : List (Fin n)) (x y : Fin n → ℝ) :
      l.foldl step x ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ (A *ᵥ (l.reverse.foldl step y)) := by
    induction l generalizing x with
    | nil => rfl
    | cons i l ih =>
      rw [List.foldl_cons,ih,hadj,List.reverse_cons,List.foldl_append]
      rfl
  let rev : Equiv.Perm (Fin n) := Fin.revPerm
  let e : Equiv.Perm (Equiv.Perm (Fin n)) := Equiv.mulRight rev
  refine ⟨e,?_⟩
  intro x y π
  have hr : (List.ofFn fun i => e π i) = (List.ofFn fun i => π i).reverse := by
    change List.ofFn (fun i => π (Fin.rev i)) = _
    apply List.ext_getElem
    · simp
    intro i hi hj
    simp [List.getElem_reverse,Fin.rev,Nat.sub_sub,Nat.add_comm]
  dsimp only [act]
  rw [hr]
  exact hlist _ x y

lemma sum_word_succ {P V : Type*} [Fintype P] (act : V → P → V)
    (x : V) (k : ℕ) (f : V → ℝ) :
    (∑ z : Fin (k+1) → P, f ((List.ofFn z).foldl act x)) =
      ∑ p : Fin k → P, ∑ u : P, f (act ((List.ofFn p).foldl act x) u) := by
  classical
  let e := Fin.snocEquiv (fun _ : Fin (k+1) => P)
  rw [← e.sum_comp (fun z => f ((List.ofFn z).foldl act x)),
    Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro u _
  have he : List.ofFn (e (u,p)) = List.ofFn p ++ [u] := by
    rw [List.ofFn_succ']
    simp [e, List.concat_eq_append]
  rw [he,List.foldl_append]
  rfl

/-- Moving the last random sweep through the inner product preserves the
sum of squares: reversal is a permutation of the uniform sample space. -/
lemma split_word {P V : Type*} [Fintype P] (act : V → P → V) (K : V → V → ℝ)
    (ha : ∃ e : Equiv.Perm P, ∀ x y π, K (act x π) y = K x (act y (e π)))
    (x y : V) (a b : ℕ) :
    (∑ p : Fin a → P, ∑ q : Fin b → P,
      K ((List.ofFn p).foldl act x) ((List.ofFn q).foldl act y) ^ 2) =
    ∑ z : Fin (a+b) → P, K x ((List.ofFn z).foldl act y) ^ 2 := by
  classical
  obtain ⟨e,he⟩ := ha
  induction a generalizing b with
  | zero => rw [Nat.zero_add]; simp
  | succ a ih =>
    rw [show a.succ + b = a + (b+1) by omega, ← ih (b+1)]
    rw [sum_word_succ act x a (fun v =>
      ∑ q : Fin b → P, K v ((List.ofFn q).foldl act y) ^ 2)]
    apply Finset.sum_congr rfl
    intro p _
    rw [sum_word_succ act y b (fun v => K ((List.ofFn p).foldl act x) v ^ 2),
      Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    exact Fintype.sum_equiv e _ _ fun π => by rw [he]

lemma tensor_pair {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    (x ⬝ᵥ y)^2 =
      (fun a : ι × ι => x a.1 * x a.2) ⬝ᵥ (fun a : ι × ι => y a.1 * y a.2) := by
  simp only [dotProduct, Fintype.sum_prod_type, pow_two, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma moment_form {P ι V : Type*} [Fintype P] [Fintype ι] (act : V → P → V)
    (K : V → V → ℝ)
    (ha : ∃ e : Equiv.Perm P, ∀ x y π, K (act x π) y = K x (act y (e π)))
    (B : V → ι → ℝ) (hB : ∀ x y, B x ⬝ᵥ B y = K x y) :
    let Z (x : V) (k : ℕ) := ∑ p : Fin k → P,
      let u := B ((List.ofFn p).foldl act x)
      fun a : ι × ι => u a.1 * u a.2
    ∀ x y a b, Z x a ⬝ᵥ Z y b =
      ∑ z : Fin (a+b) → P, K x ((List.ofFn z).foldl act y) ^ 2 := by
  intro Z x y a b
  rw [← split_word act K ha x y a b]
  dsimp only [Z]
  rw [sum_dotProduct]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [dotProduct_sum]
  exact Finset.sum_congr rfl fun q _ => by rw [← hB, tensor_pair]

lemma cauchy_dot {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    (x ⬝ᵥ y)^2 ≤ (x ⬝ᵥ x)*(y ⬝ᵥ y) := by
  simpa only [dotProduct,pow_two] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y

lemma tensor_trace_bounds {P ι : Type*} [Fintype P] [Fintype ι] (X : P → ι → ℝ) :
    let Z := ∑ p : P, fun a : ι × ι => X p a.1 * X p a.2
    let E := ∑ p, X p ⬝ᵥ X p
    E^2 ≤ (Fintype.card ι : ℝ) * (Z ⬝ᵥ Z) ∧ Z ⬝ᵥ Z ≤ E^2 := by
  classical
  intro Z E
  constructor
  · have he : E = ∑ i, Z (i,i) := by
      simp only [E,Z,dotProduct,Finset.sum_apply]
      rw [Finset.sum_comm]
    have ht : (∑ i, Z (i,i)^2) ≤ Z ⬝ᵥ Z := by
      rw [dotProduct,Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [pow_two]
      exact Finset.single_le_sum (f := fun j => Z (i,j) * Z (i,j))
        (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
    rw [he]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity))
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ))
      (fun i => Z (i,i))
  · dsimp only [E,Z]
    rw [sum_dotProduct,pow_two,Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [dotProduct_sum,Finset.mul_sum]
    exact Finset.sum_le_sum fun q _ => by rw [← tensor_pair]; exact cauchy_dot _ _

end

open Filter Finset
open scoped Topology
section

private lemma pow_growth (g : ℕ → ℝ) (h0 : g 0 = 1) (hpos : ∀ i, 0 ≤ g i)
    (hc : ∀ k, (g (k+1))^2 ≤ g k * g (k+2)) (k : ℕ) :
    (g k)^(k+1) ≤ (g (k+1))^k := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    by_cases hk : g k = 0
    · have e : g (k+1) = 0 := by
        have hz := hc k
        rw [hk,zero_mul] at hz
        nlinarith only [hz]
      simp only [e, zero_pow (by omega : k+1+1 ≠ 0)]
      exact pow_nonneg (hpos _) _
    have hk' := lt_of_le_of_ne (hpos k) (Ne.symm hk)
    apply (mul_le_mul_iff_right₀ (pow_pos hk' (k+1))).mp
    calc
      _ ≤ g (k+1)^k * g (k+1)^(k+1+1) :=
        mul_le_mul_of_nonneg_right ih (pow_nonneg (hpos _) _)
      _ = (g (k+1)^2)^(k+1) := by
        rw [← pow_add, ← pow_mul,show k + (k+1+1) = 2*(k+1) by omega]
      _ ≤ (g k * g (k+2))^(k+1) :=
        pow_le_pow_left₀ (sq_nonneg _) (hc k) _
      _ = _ := by rw [mul_pow]

lemma root_limit (g : ℕ → ℝ) (hg0 : 0 < g 0) (hg : ∀ i, 0 ≤ g i)
    (hc : ∀ k, (g (k+1))^2 ≤ g k * g (k+2))
    (D : ℝ) (hd : 0 ≤ D) (hbd : ∀ k, g k ≤ D^k * g 0) :
    ∃ r : ℝ, Tendsto (fun k : ℕ => (g k) ^ (1/(k:ℝ))) atTop (𝓝 r) ∧
      0 ≤ r ∧ ∀ k, g k ≤ r^k * g 0 := by
  let f (k : ℕ) := g k / g 0
  have hf (k) : 0 ≤ f k := div_nonneg (hg k) hg0.le
  have hfc (k) : (f (k+1))^2 ≤ f k * f (k+2) := by
    dsimp only [f]
    rw [div_pow,div_mul_div_comm,← pow_two]
    exact div_le_div_of_nonneg_right (hc k) (sq_nonneg _)
  let u (k : ℕ) := f k ^ (1/(k:ℝ))
  have hu (k : ℕ) : 0 ≤ u k := Real.rpow_nonneg (hf k) _
  have ep (k : ℕ) (hk : k ≠ 0) : u k ^ k = f k := by
    dsimp only [u]
    rw [one_div,Real.rpow_inv_natCast_pow (hf k) hk]
  have hm : Monotone (fun k : ℕ => u (k+1)) := by
    apply monotone_nat_of_le_succ
    intro k
    apply (pow_le_pow_iff_left₀ (hu (k+1)) (hu (k+1+1))
      (show (k+1)*(k+1+1) ≠ 0 by positivity)).mp
    rw [pow_mul, pow_mul' (u (k+1+1)), ep _ (by omega), ep _ (by omega)]
    exact pow_growth f (div_self hg0.ne') hf hfc (k+1)
  have hb : BddAbove (Set.range fun k : ℕ => u (k+1)) := by
    refine ⟨D,?_⟩
    rintro _ ⟨k,rfl⟩
    apply (pow_le_pow_iff_left₀ (hu (k+1)) hd (Nat.succ_ne_zero k)).mp
    rw [ep _ (by omega)]
    exact (div_le_iff₀ hg0).mpr (hbd _)
  let r := ⨆ k : ℕ, u (k+1)
  have hx : Tendsto u atTop (𝓝 r) := (tendsto_add_atTop_iff_nat 1).mp
    (tendsto_atTop_ciSup hm hb)
  have hconst : Tendsto (fun k : ℕ => (g 0) ^ (1/(k:ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := g 0) : Tendsto _ (atTop : Filter ℕ) _).rpow
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)) (Or.inl hg0.ne')
  have hu' (k : ℕ) : u (k+1) ≤ r := hm.ge_of_tendsto (tendsto_atTop_ciSup hm hb) k
  refine ⟨r,?_,(hu 1).trans (hu' 0),?_⟩
  case refine_2 =>
    intro k
    cases k with
    | zero => simp
    | succ k =>
      rw [← div_le_iff₀ hg0]
      change f (k+1) ≤ _
      rw [← ep (k+1) (by omega)]
      exact pow_le_pow_left₀ (hu _) (hu' k) _
  have H := hx.mul hconst
  rw [mul_one] at H
  refine H.congr fun k => ?_
  change (g k / g 0) ^ (1/(k:ℝ)) * g 0 ^ (1/(k:ℝ)) = _
  rw [← Real.mul_rpow (hf k) hg0.le,div_mul_cancel₀ _ hg0.ne']

lemma root_squeeze (g f : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) (hf : ∀ i, 0 ≤ f i)
    (r : ℝ) (ht : Tendsto (fun k : ℕ => g k ^ (1/(k:ℝ))) atTop (𝓝 r))
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hl : ∀ k, a * g k ≤ f k ^ 2) (hu : ∀ k, f k ^ 2 ≤ b * g k) :
    Tendsto (fun k : ℕ => f k ^ (1/(k:ℝ))) atTop (𝓝 (Real.sqrt r)) := by
  have scal (c : ℝ) (hc : 0 < c) :
      Tendsto (fun k : ℕ => (c * g k) ^ (1/(k:ℝ))) atTop (𝓝 r) := by
    have hh : Tendsto (fun k : ℕ => c ^ (1/(k:ℝ))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := c) : Tendsto _ (atTop : Filter ℕ) _).rpow
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)) (Or.inl hc.ne')
    have ht' := hh.mul ht
    rw [one_mul] at ht'
    exact ht'.congr fun k => (Real.mul_rpow hc.le (hg k)).symm
  have hs : Tendsto (fun k : ℕ => (f k ^ 2) ^ (1/(k:ℝ))) atTop (𝓝 r) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (scal a ha) (scal b hb)
      (fun k => Real.rpow_le_rpow (mul_nonneg ha.le (hg k)) (hl k) (by positivity))
      (fun k => Real.rpow_le_rpow (sq_nonneg _) (hu k) (by positivity))
  refine hs.sqrt.congr fun k => ?_
  rw [pow_two, Real.mul_rpow (hf k) (hf k), ← pow_two, Real.sqrt_sq (Real.rpow_nonneg (hf k) _)]

end

open Matrix Filter Finset
open scoped Topology MatrixOrder
section

lemma inv_normalize (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k)
    (c d r : ℝ) (hc : 0 < c) (hd : 0 < d)
    (ht : Tendsto (fun k : ℕ => f k ^ (1/(k:ℝ))) atTop (𝓝 r)) :
    Tendsto (fun k : ℕ => (f k / c^k / d) ^ (1/(k:ℝ))) atTop (𝓝 (r/c)) := by
  have hh : Tendsto (fun k : ℕ => d ^ (1/(k:ℝ))) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := d) : Tendsto _ (atTop : Filter ℕ) _).rpow
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)) (Or.inl hd.ne')
  have h := (ht.div_const c).div hh one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp only [Pi.div_apply]
  rw [Real.div_rpow (div_nonneg (hf k) (pow_nonneg hc.le _)) hd.le,
    Real.div_rpow (hf k) (pow_nonneg hc.le _),one_div,
    Real.pow_rpow_inv_natCast hc.le hk.ne']

lemma gram_transform {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (x y : Fin n → ℝ) :
    (CFC.sqrt A *ᵥ x) ⬝ᵥ (CFC.sqrt A *ᵥ y) = x ⬝ᵥ (A *ᵥ y) := by
  let B := CFC.sqrt A
  have hs : Bᵀ = B := (Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian).eq
  have hb : B * B = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  change (B *ᵥ x) ⬝ᵥ (B *ᵥ y) = _
  rw [dotProduct_comm,← Matrix.dotProduct_transpose_mulVec B x (B *ᵥ y),hs,
    mulVec_mulVec,hb]

lemma upper_form {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hd : ∀ i, A i i = 1) (x : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ (n:ℝ) * (x ⬝ᵥ x) := by
  let B := CFC.sqrt A
  have hs : Bᵀ = B := (Matrix.isHermitian_iff_isSymm.mp
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian).eq
  have hn (i : Fin n) : B i ⬝ᵥ B i = 1 := by
    have hb : B * Bᵀ = A := by
      rw [hs]
      exact CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
    change (B * Bᵀ) i i = 1
    rw [hb, hd]
  rw [← gram_transform hA]
  calc
    _ ≤ ∑ _i : Fin n, x ⬝ᵥ x := by
      apply Finset.sum_le_sum
      intro i _
      change (B i ⬝ᵥ x) * (B i ⬝ᵥ x) ≤ _
      simpa only [hn,one_mul,pow_two] using cauchy_dot (B i) x
    _ = _ := by simp

lemma norm_pos {n : ℕ} (x : Fin n → ℝ) (hx : x ≠ 0) :
    0 < x ⬝ᵥ x := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
    ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩

lemma drop_step {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hd : ∀ i, A i i = 1) (x : Fin n → ℝ) (l : List (Fin n)) :
    let z := l.foldl (fun y i => Function.update y i (y i - (A *ᵥ y) i)) x
    z ⬝ᵥ (A *ᵥ z) ≤ x ⬝ᵥ (A *ᵥ x) := by
  induction l generalizing x with
  | nil => exact le_rfl
  | cons i l ih =>
    refine (ih (Function.update x i (x i - (A *ᵥ x) i))).trans ?_
    have h : Function.update x i (x i - (A *ᵥ x) i) = x - Pi.single i ((A *ᵥ x) i) := by
      ext j
      by_cases e : j = i
      · subst j; simp
      · simp [Function.update_of_ne,Pi.single_eq_of_ne,e]
    rw [h,del_pair hA hd]
    nlinarith only [sq_nonneg ((A *ᵥ x) i)]

set_option maxHeartbeats 1400000 in
/- A covariance moment proof of existence: reversal makes even return
moments log-convex, and their square roots control the expected squared
norm up to fixed dimensional factors. -/
lemma rate_exists {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hd : ∀ i, A i i = 1) (hn : 0 < n) (s : ℝ) (hs : 0 < s)
    (hmin : ∀ i, s ≤ hA.isHermitian.eigenvalues i)
    (x : Fin n → ℝ) (hx : x ≠ 0) :
    let sweep (y : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :=
      (List.ofFn fun i => π i).foldl
        (fun v i => Function.update v i (v i - (A *ᵥ v) i)) y
    let N (y : Fin n → ℝ) := ∑ i, (y i)^2
    ∃ r : ℝ, Tendsto (fun k : ℕ =>
      (((∑ orders : Fin k → Equiv.Perm (Fin n), N ((List.ofFn orders).foldl sweep x))
        / (n.factorial:ℝ)^k) / N x) ^ (1/(k:ℝ))) atTop (𝓝 r) ∧
      ∀ k : ℕ, (∑ z : Fin (k+k) → Equiv.Perm (Fin n),
        (x ⬝ᵥ (A *ᵥ ((List.ofFn z).foldl sweep x)))^2)
        ≤ ((((n.factorial:ℝ)*r)^k)*(x ⬝ᵥ (A *ᵥ x)))^2 := by
  intro sweep N
  let K (u v : Fin n → ℝ) := u ⬝ᵥ (A *ᵥ v)
  let B (u : Fin n → ℝ) := CFC.sqrt A *ᵥ u
  let V (k : ℕ) (p : Fin k → Equiv.Perm (Fin n)) := (List.ofFn p).foldl sweep x
  let G (k : ℕ) := ∑ p : Fin k → Equiv.Perm (Fin n),
    fun a : Fin n × Fin n => B (V k p) a.1 * B (V k p) a.2
  let g (k : ℕ) := G k ⬝ᵥ G k
  let E (k : ℕ) := ∑ p, K (V k p) (V k p)
  let f (k : ℕ) := ∑ p, N (V k p)
  let d : ℝ := n.factorial
  have hd' : 0 < d := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hN (y : Fin n → ℝ) : N y = y ⬝ᵥ y := by simp [N,dotProduct,pow_two]
  have hNx : 0 < N x := by rw [hN]; exact norm_pos _ hx
  have hEx : 0 < K x x := by simpa [K] using hA.dotProduct_mulVec_pos hx
  have hf (k) : 0 ≤ f k := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg (k) : 0 ≤ g k := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hz (a b : ℕ) : G a ⬝ᵥ G b =
      ∑ p, K x (V (a+b) p)^2 :=
    moment_form sweep K (word_adjoint hA) B (gram_transform hA) x x a b
  have h0 : g 0 = (K x x)^2 := by
    dsimp only [g]
    rw [hz]
    simp [V]
  have hgc (k : ℕ) : g (k+1)^2 ≤ g k * g (k+2) := by
    have he : g (k+1) = G k ⬝ᵥ G (k+2) := by
      dsimp only [g]
      rw [hz,hz,show k+1+(k+1) = k+(k+2) by omega]
    rw [he]
    exact cauchy_dot _ _
  have hEg (k : ℕ) : E k ^ 2 ≤ (n:ℝ) * g k ∧ g k ≤ E k ^ 2 := by
    have hh := tensor_trace_bounds (fun p => B (V k p))
    simpa only [B,gram_transform hA,Fintype.card_fin] using hh
  have hEf (k) : s * f k ≤ E k ∧ E k ≤ (n:ℝ) * f k := by
    dsimp only [f,E,K]
    rw [Finset.mul_sum,Finset.mul_sum]
    constructor
    · exact Finset.sum_le_sum fun i _ => by rw [hN]; exact lower_form hA s hmin _
    · exact Finset.sum_le_sum fun i _ => by rw [hN]; exact upper_form hA hd _
  have hE (k) := le_trans (mul_nonneg hs.le (hf k)) (hEf k).1
  have hfac (y : Fin n → ℝ) : ∑ p, K (sweep y p) (sweep y p) ≤ d * K y y := by
    calc
      _ ≤ ∑ _p : Equiv.Perm (Fin n), K y y := Finset.sum_le_sum fun p _ =>
        drop_step hA hd y (List.ofFn fun i => p i)
      _ = _ := by simp [d,Fintype.card_perm]
  have hub (k) : E k ≤ d^k * K x x :=
    iter_bound sweep (fun y => K y y) d hd'.le hfac k x
  have hgb (k) : g k ≤ (d^2)^k * g 0 := by
    rw [h0,pow_right_comm d 2 k,← mul_pow]
    exact (hEg k).2.trans (pow_le_pow_left₀ (hE k) (hub k) _)
  obtain ⟨r,hr,h0r,hgr⟩ := root_limit g (by rw [h0]; positivity) hg hgc (d^2) (sq_nonneg _) hgb
  have hsq := root_squeeze g f hg hf r hr (1/(n:ℝ)^2) ((n:ℝ)/s^2)
    (by positivity) (by positivity)
  have hlow (k) : 1/(n:ℝ)^2 * g k ≤ f k ^ 2 := by
    have hh := (hEg k).2.trans (pow_le_pow_left₀ (hE k) (hEf k).2 2)
    rw [mul_pow] at hh
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm (f k ^ 2)]
    exact hh
  have hupp (k) : f k ^ 2 ≤ (n:ℝ)/s^2 * g k := by
    have hh := (pow_le_pow_left₀ (mul_nonneg hs.le (hf k)) (hEf k).1 2).trans (hEg k).1
    rw [mul_pow] at hh
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm (f k ^ 2)]
    exact hh
  refine ⟨_,inv_normalize f hf d (N x) _ hd' hNx (hsq hlow hupp),?_⟩
  intro k
  change (∑ p, K x (V (k+k) p)^2) ≤ ((d * (Real.sqrt r / d))^k * K x x)^2
  rw [← hz, mul_div_cancel₀ _ hd'.ne', mul_pow, pow_right_comm _ k 2, Real.sq_sqrt h0r,
    ← h0]
  exact hgr k

end

open Matrix Filter Finset
open scoped Topology MatrixOrder
section

-- Testing the one-coordinate return of each basis vector suffices. The
-- square-root representation below is used only inside the proof.
lemma basis_to_all {n : ℕ} {Z : (Fin n → ℝ) → Fin n × Fin n → ℝ}
    {P : Type*} [Fintype P] (T : P → (Fin n → ℝ) → Fin n → ℝ)
    (hZ : ∀ u v, Z u ⬝ᵥ Z v = ∑ z, (u ⬝ᵥ T z v)^2)
    (D : ℝ)
    (hD : ∀ i, (∑ z, (T z (Pi.single i 1) i)^2) ≤ D^2)
    (x : Fin n → ℝ) :
    Z x ⬝ᵥ Z x ≤ ((n:ℝ) * (x ⬝ᵥ x) * D)^2 := by
  let g := Z x ⬝ᵥ Z x
  let a (i : Fin n) := ∑ z, (T z x i)^2
  have hg : 0 ≤ g := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have ha (i : Fin n) : a i ^ 2 ≤ D^2 * g := by
    let e : Fin n → ℝ := Pi.single i 1
    have he : Z e ⬝ᵥ Z e ≤ D^2 := by
      rw [hZ]
      simpa only [e,single_dotProduct,one_mul] using hD i
    have hb : a i = Z e ⬝ᵥ Z x := by
      rw [hZ]
      simp only [e,single_dotProduct,one_mul,a]
    rw [hb]
    exact (cauchy_dot _ _).trans (mul_le_mul_of_nonneg_right he hg)
  have hb : (∑ i, a i)^2 ≤ (n:ℝ)^2 * (D^2*g) := by
    calc
      _ ≤ (n:ℝ) * ∑ i, a i ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun _ : Fin n => (1 : ℝ)) a
      _ ≤ (n:ℝ) * ∑ _i : Fin n, (D^2*g) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ha i) (by positivity)
      _ = _ := by simp [pow_two,mul_assoc]
  have hc : g ≤ (x ⬝ᵥ x) * ∑ i, a i := by
    dsimp only [g,a]
    rw [hZ, Finset.sum_comm (f := fun i z => (T z x i)^2), Finset.mul_sum]
    exact Finset.sum_le_sum fun z _ => by
      simpa only [dotProduct,pow_two] using cauchy_dot x (T z x)
  rcases hg.eq_or_lt with h | h
  · change g ≤ _
    rw [← h]
    exact sq_nonneg _
  apply (mul_le_mul_iff_left₀ h).mp
  change g * g ≤ _
  calc
    _ ≤ ((x ⬝ᵥ x) * ∑ i, a i)^2 := by
      rw [← pow_two]
      exact pow_le_pow_left₀ hg hc 2
    _ ≤ (x ⬝ᵥ x)^2 * ((n:ℝ)^2 * (D^2*g)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 1500000 in
lemma finite_test {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hn : 0 < n) (s : ℝ) (hs : 0 < s)
    (hmin : ∀ i, s ≤ hA.isHermitian.eigenvalues i)
    (x : Fin n → ℝ) (hx : x ≠ 0) (r t : ℝ) (ht : 0 ≤ t) :
    let sweep (y : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :=
      (List.ofFn fun i => π i).foldl
        (fun v i => Function.update v i (v i - (A *ᵥ v) i)) y
    let N (y : Fin n → ℝ) := ∑ i, (y i)^2
    (∀ (i : Fin n) (k : ℕ),
      (∑ z : Fin (k+k) → Equiv.Perm (Fin n),
        ((A *ᵥ ((List.ofFn z).foldl sweep (Pi.single i 1))) i)^2)
      ≤ (((n.factorial:ℝ)*t)^k)^2) →
    Tendsto (fun k : ℕ =>
      (((∑ orders : Fin k → Equiv.Perm (Fin n), N ((List.ofFn orders).foldl sweep x))
        / (n.factorial:ℝ)^k) / N x) ^ (1/(k:ℝ))) atTop (𝓝 r) → r ≤ t := by
  intro sweep N htest hlim
  have hN (y : Fin n → ℝ) : N y = y ⬝ᵥ y := by simp [N,dotProduct,pow_two]
  have hNx : 0 < N x := by rw [hN]; exact norm_pos _ hx
  have hd : 0 < (n.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  apply bound_from_powers _ ((n:ℝ)^2/s) r t (by positivity) ht _ _ hlim
  · intro k
    exact div_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) hNx.le
  intro k
  let K (u v : Fin n → ℝ) := u ⬝ᵥ (A *ᵥ v)
  let B (u : Fin n → ℝ) := CFC.sqrt A *ᵥ u
  let V (u : Fin n → ℝ) (p : Fin k → Equiv.Perm (Fin n)) := (List.ofFn p).foldl sweep u
  let Z (u : Fin n → ℝ) := ∑ p, fun a : Fin n × Fin n => B (V u p) a.1 * B (V u p) a.2
  let T (p : Fin (k+k) → Equiv.Perm (Fin n)) (u : Fin n → ℝ) :=
    A *ᵥ ((List.ofFn p).foldl sweep u)
  let D := ((n.factorial:ℝ)*t)^k
  have hZ (u v) : Z u ⬝ᵥ Z v = ∑ p, (u ⬝ᵥ T p v)^2 :=
    moment_form sweep K (word_adjoint hA) B (gram_transform hA) u v k k
  have hb : Z x ⬝ᵥ Z x ≤ ((n:ℝ)*N x*D)^2 := by
    rw [hN]
    exact basis_to_all T hZ D (fun i => htest i k) x
  let S := ∑ p, N (V x p)
  let E := ∑ p, K (V x p) (V x p)
  have hS : s*S ≤ E := by
    dsimp only [S,E,K]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by rw [hN]; exact lower_form hA s hmin _
  have hE : E^2 ≤ (n:ℝ) * (Z x ⬝ᵥ Z x) := by
    simpa only [B,gram_transform hA,Fintype.card_fin] using
      (tensor_trace_bounds (fun p => B (V x p))).1
  have hs' : s*S ≤ (n:ℝ)^2 * N x * D := by
    have nh : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hD : 0 ≤ D := pow_nonneg (mul_nonneg hd.le ht) _
    refine hS.trans (le_of_sq_le_sq ?_ (by positivity))
    calc
      _ ≤ (n:ℝ) * (((n:ℝ)*N x*D)^2) :=
        hE.trans (mul_le_mul_of_nonneg_left hb (by positivity))
      _ ≤ (n:ℝ)^2 * (((n:ℝ)*N x*D)^2) :=
        mul_le_mul_of_nonneg_right (by nlinarith only [nh]) (sq_nonneg _)
      _ = _ := by ring
  change S / (n.factorial:ℝ)^k / N x ≤ _
  dsimp only [D] at hs'
  rw [mul_pow] at hs'
  field_simp
  linarith only [hs']

end

open Matrix Filter Finset
open scoped Topology
section

/-- The finite tests do not strengthen the conjecture: the basis-vector
case is necessary, even at finite times, by the log convexity above. -/
lemma scalar_return_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hd : ∀ i, A i i = 1) (hn : 0 < n) (s : ℝ) (hs : 0 < s)
    (hmin : ∀ i, s ≤ hA.isHermitian.eigenvalues i) (t : ℝ) (ht : 0 ≤ t) :
    let sweep (y : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :=
      (List.ofFn fun i => π i).foldl
        (fun v i => Function.update v i (v i - (A *ᵥ v) i)) y
    let N (y : Fin n → ℝ) := ∑ i, (y i)^2
    (∀ x : Fin n → ℝ, x ≠ 0 → ∃ r : ℝ, Tendsto (fun k : ℕ =>
      (((∑ orders : Fin k → Equiv.Perm (Fin n), N ((List.ofFn orders).foldl sweep x))
        / (n.factorial:ℝ)^k) / N x) ^ (1/(k:ℝ))) atTop (𝓝 r) ∧ r ≤ t) ↔
    (∀ (i : Fin n) (k : ℕ),
      (∑ z : Fin (k+k) → Equiv.Perm (Fin n),
        ((A *ᵥ ((List.ofFn z).foldl sweep (Pi.single i 1))) i)^2)
      ≤ (((n.factorial:ℝ)*t)^k)^2) := by
  intro sweep N
  constructor
  · intro h i k
    let x : Fin n → ℝ := Pi.single i 1
    have hx : x ≠ 0 := by intro he; simpa [x] using congrFun he i
    obtain ⟨r,hr,hrt⟩ := h x hx
    obtain ⟨q,hq,hg⟩ := rate_exists hA hd hn s hs hmin x hx
    have eq : q = r := tendsto_nhds_unique hq hr
    subst q
    have hr0 : 0 ≤ r := ge_of_tendsto hr <| Eventually.of_forall fun k =>
      Real.rpow_nonneg (div_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)) _
    have hf : x ⬝ᵥ (A *ᵥ x) = 1 := by
      rw [show x = Pi.single i 1 by rfl, single_dotProduct, one_mul]
      change (fun j => A i j) ⬝ᵥ Pi.single i 1 = _
      rw [dotProduct_single, hd, one_mul]
    have hgk := hg k
    rw [hf,mul_one] at hgk
    have hm := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg n.factorial) hr0)
      (mul_le_mul_of_nonneg_left hrt (Nat.cast_nonneg n.factorial)) k
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hm 2)
    simpa only [x,single_dotProduct,one_mul] using hgk
  · intro h x hx
    obtain ⟨r,hr,_⟩ := rate_exists hA hd hn s hs hmin x hx
    exact ⟨r,hr,finite_test hA hn s hs hmin x hx r t ht h hr⟩

end

open Matrix Finset Filter
open scoped Topology

section

private lemma offdiag_two {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef)
    (hd : ∀ i, A i i = 1) (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1)
    (hmin : ∀ i, s ≤ hA.isHermitian.eigenvalues i) :
    (A 0 1)^2 * (1 + (A 0 1)^2) ≤ 2 * (1 - s/2)^4 := by
  have he : A 1 0 = A 0 1 := (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).apply _ _
  have h (c : ℝ) := lower_form hA s hmin ![1,c]
  have hp := h 1
  have hm := h (-1)
  simp [dotProduct,mulVec,Fin.sum_univ_two,he,hd] at hp hm
  have hl : 0 ≤ 1-s := by linarith
  have ha : A 0 1 ^ 2 ≤ (1-s)^2 := by
    rw [sq_le_sq]
    exact (abs_le.mpr ⟨by linarith, by linarith⟩).trans (le_abs_self _)
  calc
    _ ≤ (1-s)^2 * (1+(1-s)^2) :=
      mul_le_mul ha (by linarith) (by positivity) (by positivity)
    _ ≤ _ := by
      have hh : 0 ≤ s * (7*(1-s)^3 + 3*(1-s)^2 + 5*(1-s) + 1) := by positivity
      linarith only [hh]

set_option maxHeartbeats 1200000 in
lemma small_rate {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef)
    (hd : ∀ i, A i i = 1) (hn : 0 < n) (hn2 : n ≤ 2)
    (s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (hmin : ∀ i, s ≤ hA.isHermitian.eigenvalues i)
    (x : Fin n → ℝ) (hx : x ≠ 0) (r : ℝ) :
    let sweep (y : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :=
      (List.ofFn fun i => π i).foldl
        (fun v i => Function.update v i (v i - (A *ᵥ v) i)) y
    let N (y : Fin n → ℝ) := ∑ i, (y i)^2
    Tendsto (fun k : ℕ =>
      (((∑ orders : Fin k → Equiv.Perm (Fin n), N ((List.ofFn orders).foldl sweep x))
        / (n.factorial:ℝ)^k) / N x) ^ (1/(k:ℝ))) atTop (𝓝 r) →
      r ≤ (1 - s/(n:ℝ))^(2*n) := by
  intro sweep N hlim
  have hN (y : Fin n → ℝ) : 0 ≤ N y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hNx : 0 < N x := by simpa [N,dotProduct,pow_two] using norm_pos _ hx
  have hd' : 0 < (n.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  let t := (1 - s/(n:ℝ))^(2*n)
  have ht : 0 ≤ t := by
    dsimp only [t]
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  have hsw (y) : (∑ π, N (sweep y π)) ≤ ((n.factorial:ℝ)*t) * N y := by
    dsimp only [t]
    interval_cases n
    · have he (π : Equiv.Perm (Fin 1)) : sweep y π = 0 := by
        ext i
        have hi : i = 0 := Subsingleton.elim _ _
        have hp : π 0 = 0 := Subsingleton.elim _ _
        simp [sweep,List.ofFn_succ,hi,hp,mulVec,dotProduct,hd]
      simp only [he,show N 0 = 0 by simp [N],Finset.sum_const_zero]
      exact mul_nonneg (mul_nonneg hd'.le (by norm_num; positivity)) (hN _)
    · have he : A 1 0 = A 0 1 := (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian).apply _ _
      have hπ : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
          {1,Equiv.swap 0 1} := by decide
      have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
      have hp : (∑ π, N (sweep y π)) = (A 0 1)^2 * (1+(A 0 1)^2) * N y := by
        rw [hπ,Finset.sum_pair hne]
        simp [sweep,List.ofFn_succ,N,mulVec,dotProduct,Fin.sum_univ_two,he,hd,
          Function.update_apply]
        ring
      rw [hp]
      apply mul_le_mul_of_nonneg_right _ (hN _)
      norm_num [Nat.factorial]
      exact offdiag_two hA hd s hs hs1 hmin
  apply bound_from_powers _ 1 r _ one_pos ht _ _ hlim
  · intro k
    exact div_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => hN _) (by positivity)) hNx.le
  intro k
  have hub := iter_bound sweep N _ (mul_nonneg hd'.le ht) hsw k x
  rw [mul_pow] at hub
  rw [one_mul,div_le_iff₀ hNx,div_le_iff₀ (pow_pos hd' _)]
  exact hub.trans_eq (by ring)

end

open Matrix Filter Finset
open scoped Topology




/-- The eigenvalue-dominated regime. Only a single scalar return on
basis data is tested, after an even number of sweeps. -/
def H1 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (s : ℝ),
    3 ≤ n → (∀ i, A i i = 1) → 0 < s → s ≤ 1 →
    IsLeast (Set.range hA.isHermitian.eigenvalues) s →
    (1 - 1/(n:ℝ))^n ≤ (1 - s/(n:ℝ))^(2*n) →
    let sweep (y : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :=
      (List.ofFn fun i => π i).foldl
        (fun v i => Function.update v i (v i - (A *ᵥ v) i)) y
    ∀ (i : Fin n) (k : ℕ),
      (∑ z : Fin (k+k) → Equiv.Perm (Fin n),
        ((A *ᵥ ((List.ofFn z).foldl sweep (Pi.single i 1))) i)^2)
      ≤ (((n.factorial:ℝ) * (1 - s/(n:ℝ))^(2*n))^k)^2

/-- The middle region only. The upper spectral tail needs no hypothesis. -/
def H2 : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (s : ℝ),
    3 ≤ n → (∀ i, A i i = 1) → 0 < s → s ≤ 1 →
    IsLeast (Set.range hA.isHermitian.eigenvalues) s →
    (1 - s/(n:ℝ))^(2*n) < (1 - 1/(n:ℝ))^n →
    4*s*(1 - 1/(n:ℝ))^n < 1 →
    let sweep (y : Fin n → ℝ) (π : Equiv.Perm (Fin n)) :=
      (List.ofFn fun i => π i).foldl
        (fun v i => Function.update v i (v i - (A *ᵥ v) i)) y
    ∀ (i : Fin n) (k : ℕ),
      (∑ z : Fin (k+k) → Equiv.Perm (Fin n),
        ((A *ᵥ ((List.ofFn z).foldl sweep (Pi.single i 1))) i)^2)
      ≤ (((n.factorial:ℝ) * (1 - 1/(n:ℝ))^n)^k)^2

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2505_23152.main := by
  intro h1 h2 n A hA s hn hd hs hs1 hm x hx
  have hl (i) : s ≤ hA.isHermitian.eigenvalues i := hm.2 ⟨i,rfl⟩
  obtain ⟨r,hr,_⟩ := rate_exists hA hd hn s hs hl x hx
  refine ⟨r,hr,?_⟩
  let a := (1 - 1/(n:ℝ))^n
  let b := (1 - s/(n:ℝ))^(2*n)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by positivity
  have hl1 : 0 ≤ 1 - 1/(n:ℝ) := sub_nonneg.mpr ((div_le_one hn0).mpr hn')
  have hb : 0 ≤ b :=
    pow_nonneg (sub_nonneg.mpr ((div_le_one hn0).mpr (hs1.trans hn'))) _
  by_cases hn3 : 3 ≤ n
  case neg =>
    exact le_max_of_le_right (small_rate hA hd hn (by omega) s hs hs1 hl x hx r hr)
  rcases le_or_gt a b with h | h
  · exact le_max_of_le_right
      (finite_test hA hn s hs hl x hx r b hb (h1 n A hA s hn3 hd hs hs1 hm h) hr)
  apply le_max_of_le_left
  by_cases he : 4*s*a < 1
  · exact finite_test hA hn s hs hl x hx r a (hb.trans h.le)
      (h2 n A hA s hn3 hd hs hs1 hm h he) hr
  have hs2 : 1/2 < s := by
    by_contra! hy
    refine h.not_ge ?_
    have hle : 1 - 1/(n:ℝ) ≤ (1 - s/(n:ℝ))^2 := by
      have hh := div_le_div_of_nonneg_right (show 2*s ≤ 1 by linarith) hn0.le
      rw [mul_div_assoc] at hh
      nlinarith only [hh,sq_nonneg (s/(n:ℝ))]
    dsimp only [a,b]
    rw [pow_mul]
    exact pow_le_pow_left₀ hl1 hle _
  refine (high_rate hA hd s hs2.le hs1 hl x hx r hr).trans ?_
  change 1/(4*s) ≤ a
  rw [div_le_iff₀ (by positivity),mul_comm a]
  exact le_of_not_gt he

end OMA.R_arxiv_2505_23152_R2
