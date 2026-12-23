import OMAStatements.S_mo_449784

open OMA.S_mo_449784

namespace OMA.P_mo_449784

/-! ### Part 1: Basic calculus on `FracRing n` and `WeylAlgebra n` -/

private noncomputable def weylToEnd {n : ℕ} : WeylAlgebra n →+* Module.End ℂ (FracRing n) where
  toFun a := a.val.1
  map_one' := Subring.coe_one (weylSubalgebra n).toSubring
  map_mul' a b := Subring.coe_mul (weylSubalgebra n).toSubring a.val b.val
  map_zero' := Subring.coe_zero (weylSubalgebra n).toSubring
  map_add' a b := Subring.coe_add (weylSubalgebra n).toSubring a.val b.val

private lemma weyl_ext {n : ℕ} {a b : WeylAlgebra n}
    (h : ∀ x : FracRing n, weylToEnd a x = weylToEnd b x) : a = b := by
  cases a; cases b
  apply congrArg WeylAlgebra.mk
  apply Subtype.ext
  apply LinearMap.ext
  exact h

private lemma weylLoc_ext {n : ℕ} {q : PrimeSpectrum (PolyRing n)} {a b : WeylLoc n q}
    (h : ∀ x : FracRing n, a.val.1 x = b.val.1 x) : a = b := by
  cases a; cases b
  apply congrArg WeylLoc.mk
  apply Subtype.ext
  apply LinearMap.ext
  exact h

private noncomputable def weylDeriv {n : ℕ} (i : Fin n) : WeylAlgebra n :=
  ⟨⟨derivK i, Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)⟩⟩

private lemma algMap_ne_zero {n : ℕ} {f : PolyRing n} (hf : f ≠ 0) :
    algebraMap (PolyRing n) (FracRing n) f ≠ 0 := fun h =>
  hf (IsFractionRing.injective (PolyRing n) (FracRing n) (h.trans (map_zero _).symm))

private lemma derivK_mk {n : ℕ} (i : Fin n) (a : PolyRing n)
    (b : nonZeroDivisors (PolyRing n)) :
    derivK i (Localization.mk a b) =
      algebraMap (PolyRing n) (FracRing n)
        (MvPolynomial.pderiv i a * b.1 - a * MvPolynomial.pderiv i b.1) /
      algebraMap (PolyRing n) (FracRing n) (b.1 * b.1) := rfl

private lemma derivK_algebraMap {n : ℕ} (i : Fin n) (p : PolyRing n) :
    derivK i (algebraMap (PolyRing n) (FracRing n) p) =
      algebraMap (PolyRing n) (FracRing n) (MvPolynomial.pderiv i p) := by
  have hmk : algebraMap (PolyRing n) (FracRing n) p =
      Localization.mk p (1 : nonZeroDivisors (PolyRing n)) := by
    rw [Localization.mk_one_eq_algebraMap]
  rw [hmk, derivK_mk]
  simp

private lemma mk_eq_div_algMap {n : ℕ} (a : PolyRing n) (b : nonZeroDivisors (PolyRing n)) :
    (Localization.mk a b : FracRing n) =
      algebraMap (PolyRing n) (FracRing n) a / algebraMap (PolyRing n) (FracRing n) b.1 := by
  have hb0 : algebraMap (PolyRing n) (FracRing n) b.1 ≠ 0 :=
    algMap_ne_zero (nonZeroDivisors.ne_zero b.2)
  rw [eq_div_iff hb0]
  have hmk : algebraMap (PolyRing n) (FracRing n) b.1 =
      Localization.mk b.1 (1 : nonZeroDivisors (PolyRing n)) :=
    (Localization.mk_one_eq_algebraMap b.1).symm
  rw [hmk, Localization.mk_mul, mul_one, ← Localization.mk_one_eq_algebraMap]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp [mul_comm]⟩

private lemma derivK_mul {n : ℕ} (i : Fin n) (x y : FracRing n) :
    derivK i (x * y) = derivK i x * y + x * derivK i y := by
  induction x using Localization.induction_on with
  | H p =>
    rcases p with ⟨a, b⟩
    induction y using Localization.induction_on with
    | H q =>
      rcases q with ⟨c, d⟩
      rw [Localization.mk_mul, derivK_mk, derivK_mk, derivK_mk,
          mk_eq_div_algMap a b, mk_eq_div_algMap c d]
      have hb0 : algebraMap (PolyRing n) (FracRing n) b.1 ≠ 0 :=
        algMap_ne_zero (nonZeroDivisors.ne_zero b.2)
      have hd0 : algebraMap (PolyRing n) (FracRing n) d.1 ≠ 0 :=
        algMap_ne_zero (nonZeroDivisors.ne_zero d.2)
      simp only [Submonoid.coe_mul, MvPolynomial.pderiv_mul, map_mul, map_sub, map_add]
      field_simp [hb0, hd0]
      ring

private lemma weylDeriv_mul_poly {n : ℕ} (i : Fin n) (f : PolyRing n) :
    weylDeriv i * polyToWeyl n f =
      polyToWeyl n f * weylDeriv i + polyToWeyl n (MvPolynomial.pderiv i f) := by
  apply weyl_ext
  intro x
  change derivK i (algebraMap (PolyRing n) (FracRing n) f * x) =
    algebraMap (PolyRing n) (FracRing n) f * derivK i x +
    algebraMap (PolyRing n) (FracRing n) (MvPolynomial.pderiv i f) * x
  rw [derivK_mul, derivK_algebraMap, add_comm]

private lemma pderiv_comm_poly {n : ℕ} (i j : Fin n) (p : PolyRing n) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
  | monomial β c =>
    rw [MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial,
        MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial]
    by_cases hij : i = j
    · subst hij; rfl
    · have h1 : (β - Finsupp.single j (1 : ℕ)) i = β i := by
        rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (Ne.symm hij), Nat.sub_zero]
      have h2 : (β - Finsupp.single i (1 : ℕ)) j = β j := by
        rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg hij, Nat.sub_zero]
      have hsub : β - Finsupp.single j (1 : ℕ) - Finsupp.single i (1 : ℕ) =
          β - Finsupp.single i (1 : ℕ) - Finsupp.single j (1 : ℕ) := by
        ext k; simp [tsub_tsub, add_comm]
      rw [h1, h2, hsub, mul_right_comm]

private lemma derivK_comm {n : ℕ} (i j : Fin n) (x : FracRing n) :
    derivK i (derivK j x) = derivK j (derivK i x) := by
  induction x using Localization.induction_on with
  | H p =>
    rcases p with ⟨a, b⟩
    let s : FracRing n := algebraMap (PolyRing n) (FracRing n) b.1
    have hs0 : s ≠ 0 := algMap_ne_zero (nonZeroDivisors.ne_zero b.2)
    have hmul : s * Localization.mk a b = algebraMap (PolyRing n) (FracRing n) a := by
      rw [mk_eq_div_algMap, mul_div_cancel₀ _ hs0]
    have hcomm_alg : ∀ q : PolyRing n,
        derivK i (derivK j (algebraMap (PolyRing n) (FracRing n) q)) =
          derivK j (derivK i (algebraMap (PolyRing n) (FracRing n) q)) := by
      intro q
      rw [derivK_algebraMap, derivK_algebraMap, derivK_algebraMap, derivK_algebraMap,
          pderiv_comm_poly]
    have hij : derivK i (derivK j (s * Localization.mk a b)) =
        derivK i (derivK j (algebraMap (PolyRing n) (FracRing n) a)) := congrArg (fun z => derivK i (derivK j z)) hmul
    have hji : derivK j (derivK i (s * Localization.mk a b)) =
        derivK j (derivK i (algebraMap (PolyRing n) (FracRing n) a)) := congrArg (fun z => derivK j (derivK i z)) hmul
    rw [derivK_mul, map_add, derivK_mul, derivK_mul] at hij hji
    have hs_comm : derivK i (derivK j s) = derivK j (derivK i s) := hcomm_alg b.1
    have ha_comm : derivK i (derivK j (algebraMap (PolyRing n) (FracRing n) a)) =
        derivK j (derivK i (algebraMap (PolyRing n) (FracRing n) a)) := hcomm_alg a
    apply mul_left_cancel₀ hs0
    linear_combination hij - hji + ha_comm - Localization.mk a b * hs_comm

private lemma weylDeriv_comm {n : ℕ} (i j : Fin n) :
    weylDeriv i * weylDeriv j = weylDeriv j * weylDeriv i := by
  apply weyl_ext
  intro x
  exact derivK_comm i j x

/-! ### Part 2: Normal form, left-Ore property, and right cancellation in `WeylAlgebra n` -/

private noncomputable def derivListProd {n : ℕ} (l : List (Fin n)) (α : Fin n →₀ ℕ) :
    WeylAlgebra n :=
  (l.map fun i => (weylDeriv i) ^ (α i)).prod

private lemma derivListProd_nil {n : ℕ} (α : Fin n →₀ ℕ) :
    derivListProd ([] : List (Fin n)) α = 1 := rfl

private lemma derivListProd_cons {n : ℕ} (i : Fin n) (t : List (Fin n)) (α : Fin n →₀ ℕ) :
    derivListProd (i :: t) α = (weylDeriv i) ^ (α i) * derivListProd t α := rfl

private noncomputable def derivProd {n : ℕ} (α : Fin n →₀ ℕ) : WeylAlgebra n :=
  derivListProd (List.finRange n) α

private lemma left_ore_pow {n : ℕ} (P : WeylAlgebra n) (f : PolyRing n) :
    ∀ k : ℕ, ∃ (d : ℕ) (Q : WeylAlgebra n),
      (polyToWeyl n f) ^ d * P = Q * (polyToWeyl n f) ^ k := by
  rcases P with ⟨⟨op, hop⟩⟩
  change op ∈ weylSubalgebra n at hop
  induction hop using Algebra.adjoin_induction with
  | mem x hx =>
    intro k
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · refine ⟨k, polyToWeyl n (MvPolynomial.X i), ?_⟩
      change (polyToWeyl n f) ^ k * polyToWeyl n (MvPolynomial.X i) =
        polyToWeyl n (MvPolynomial.X i) * (polyToWeyl n f) ^ k
      rw [← map_pow, ← map_mul, ← map_mul, mul_comm]
    · refine ⟨k + 1, weylDeriv i * polyToWeyl n f -
        ((k + 1 : ℕ) : WeylAlgebra n) * polyToWeyl n (MvPolynomial.pderiv i f), ?_⟩
      change (polyToWeyl n f) ^ (k + 1) * weylDeriv i =
        (weylDeriv i * polyToWeyl n f -
          ((k + 1 : ℕ) : WeylAlgebra n) * polyToWeyl n (MvPolynomial.pderiv i f)) *
          (polyToWeyl n f) ^ k
      have hcomm : weylDeriv i * (polyToWeyl n f) ^ (k + 1) =
          (polyToWeyl n f) ^ (k + 1) * weylDeriv i +
            ((k + 1 : ℕ) : WeylAlgebra n) * polyToWeyl n (MvPolynomial.pderiv i f) *
              (polyToWeyl n f) ^ k := by
        rw [← map_pow, weylDeriv_mul_poly, MvPolynomial.pderiv_pow, Nat.add_sub_cancel,
            map_mul, map_mul, map_natCast, map_pow]
        congr 1
        rw [mul_assoc, mul_assoc]
        congr 1
        rw [← map_pow, ← map_mul, ← map_mul, mul_comm]
      rw [sub_mul, mul_assoc, ← pow_succ', hcomm, add_sub_cancel_right]
  | algebraMap c =>
    intro k
    refine ⟨k, polyToWeyl n (MvPolynomial.C c), ?_⟩
    have hC : (⟨⟨algebraMap ℂ (Module.End ℂ (FracRing n)) c,
        (weylSubalgebra n).algebraMap_mem c⟩⟩ : WeylAlgebra n) = polyToWeyl n (MvPolynomial.C c) := by
      apply weyl_ext; intro x
      simp only [weylToEnd, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, polyToWeyl, multK,
        LinearMap.mulLeft_apply, Module.algebraMap_end_apply, Algebra.smul_def,
        IsScalarTower.algebraMap_apply ℂ (PolyRing n) (FracRing n)]
      rfl
    rw [hC, ← map_pow, ← map_mul, ← map_mul, mul_comm]
  | add x y hx hy ihx ihy =>
    intro k
    obtain ⟨dx, Qx, hQx⟩ := ihx k
    obtain ⟨dy, Qy, hQy⟩ := ihy k
    refine ⟨dx + dy, (polyToWeyl n f) ^ dy * Qx + (polyToWeyl n f) ^ dx * Qy, ?_⟩
    have hadd : (⟨⟨x + y, add_mem hx hy⟩⟩ : WeylAlgebra n) = ⟨⟨x, hx⟩⟩ + ⟨⟨y, hy⟩⟩ := rfl
    rw [hadd, mul_add, add_mul]
    have h1 : (polyToWeyl n f) ^ (dx + dy) * (⟨⟨x, hx⟩⟩ : WeylAlgebra n) =
        ((polyToWeyl n f) ^ dy * Qx) * (polyToWeyl n f) ^ k := by
      rw [add_comm dx dy, pow_add, mul_assoc, hQx, mul_assoc]
    have h2 : (polyToWeyl n f) ^ (dx + dy) * (⟨⟨y, hy⟩⟩ : WeylAlgebra n) =
        ((polyToWeyl n f) ^ dx * Qy) * (polyToWeyl n f) ^ k := by
      rw [pow_add, mul_assoc, hQy, mul_assoc]
    rw [h1, h2]
  | mul x y hx hy ihx ihy =>
    intro k
    obtain ⟨dy, Qy, hQy⟩ := ihy k
    obtain ⟨dx, Qx, hQx⟩ := ihx dy
    refine ⟨dx, Qx * Qy, ?_⟩
    have hmul : (⟨⟨x * y, mul_mem hx hy⟩⟩ : WeylAlgebra n) = ⟨⟨x, hx⟩⟩ * ⟨⟨y, hy⟩⟩ := rfl
    rw [hmul, ← mul_assoc, hQx, mul_assoc, hQy, ← mul_assoc]

private lemma weyl_normal_form {n : ℕ} (Q : WeylAlgebra n) :
    ∃ (s : Finset (Fin n →₀ ℕ)) (c : (Fin n →₀ ℕ) → PolyRing n),
      Q = ∑ α ∈ s, polyToWeyl n (c α) * derivProd α := by
  have hcomm_pow : ∀ (i j : Fin n) (a b : ℕ),
      (weylDeriv i) ^ a * (weylDeriv j) ^ b = (weylDeriv j) ^ b * (weylDeriv i) ^ a :=
    fun i j a b => (show Commute (weylDeriv i) (weylDeriv j) from weylDeriv_comm i j).pow_pow a b
  have hcomm_list : ∀ (l : List (Fin n)) (α : Fin n →₀ ℕ) (j : Fin n) (b : ℕ),
      derivListProd l α * (weylDeriv j) ^ b = (weylDeriv j) ^ b * derivListProd l α := by
    intro l α j b
    induction l with
    | nil => simp [derivListProd_nil]
    | cons i t ih =>
      rw [derivListProd_cons, mul_assoc, ih, ← mul_assoc, hcomm_pow, mul_assoc]
  have hderivProd_zero : derivProd (0 : Fin n →₀ ℕ) = 1 := by
    unfold derivProd
    induction (List.finRange n) with
    | nil => rfl
    | cons i t ih =>
      rw [derivListProd_cons, Finsupp.zero_apply, pow_zero, one_mul, ih]
  have hderivProd_add : ∀ (α β : Fin n →₀ ℕ), derivProd (α + β) = derivProd α * derivProd β := by
    intro α β
    unfold derivProd
    suffices ∀ l : List (Fin n), derivListProd l (α + β) = derivListProd l α * derivListProd l β from
      this (List.finRange n)
    intro l
    induction l with
    | nil => simp [derivListProd_nil]
    | cons i t ih =>
      rw [derivListProd_cons, derivListProd_cons, derivListProd_cons, Finsupp.add_apply,
          pow_add, ih, mul_assoc, ← mul_assoc ((weylDeriv i) ^ (β i)),
          ← hcomm_list t α i (β i), mul_assoc, ← mul_assoc]
  have hderivProd_single : ∀ (i : Fin n) (k : ℕ),
      derivProd (Finsupp.single i k) = (weylDeriv i) ^ k := by
    intro i k
    unfold derivProd
    suffices ∀ l : List (Fin n), l.Nodup →
        derivListProd l (Finsupp.single i k) = if i ∈ l then (weylDeriv i) ^ k else 1 by
      have h := this (List.finRange n) (List.nodup_finRange n)
      simpa [List.mem_finRange] using h
    intro l
    induction l with
    | nil => intro _; simp [derivListProd_nil]
    | cons j t ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      rw [derivListProd_cons, ih hnd.2]
      by_cases hij : i = j
      · subst hij
        simp [hnd.1]
      · simp [Finsupp.single_eq_of_ne (Ne.symm hij), hij]
  let NF (X : WeylAlgebra n) : Prop :=
    ∃ (s : Finset (Fin n →₀ ℕ)) (c : (Fin n →₀ ℕ) → PolyRing n),
      X = ∑ α ∈ s, polyToWeyl n (c α) * derivProd α
  have hnf_zero : NF 0 := ⟨∅, fun _ => 0, by simp⟩
  have hnf_add : ∀ {X Y : WeylAlgebra n}, NF X → NF Y → NF (X + Y) := by
    classical
    rintro X Y ⟨sx, cx, rfl⟩ ⟨sy, cy, rfl⟩
    refine ⟨sx ∪ sy, fun α => (if α ∈ sx then cx α else 0) + (if α ∈ sy then cy α else 0), ?_⟩
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_subset Finset.subset_union_left]
      · apply Finset.sum_congr rfl; intro α hα; simp [hα]
      · intro α _ hα; simp [hα]
    · rw [← Finset.sum_subset Finset.subset_union_right]
      · apply Finset.sum_congr rfl; intro α hα; simp [hα]
      · intro α _ hα; simp [hα]
  have hnf_sum : ∀ (t : Finset (Fin n →₀ ℕ)) (F : (Fin n →₀ ℕ) → WeylAlgebra n),
      (∀ i ∈ t, NF (F i)) → NF (∑ i ∈ t, F i) := by
    intro t F hF
    induction t using Finset.induction with
    | empty => simpa using hnf_zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact hnf_add (hF a (Finset.mem_insert_self a s))
        (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
  change NF Q
  rcases Q with ⟨⟨op, hop⟩⟩
  change op ∈ weylSubalgebra n at hop
  induction hop using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · refine ⟨{0}, fun _ => MvPolynomial.X i, ?_⟩
      simp [hderivProd_zero, polyToWeyl]
    · refine ⟨{Finsupp.single i 1}, fun _ => 1, ?_⟩
      simp [hderivProd_single, weylDeriv]
  | algebraMap c =>
    refine ⟨{0}, fun _ => MvPolynomial.C c, ?_⟩
    rw [Finset.sum_singleton, hderivProd_zero, mul_one]
    apply weyl_ext; intro x
    simp only [weylToEnd, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, polyToWeyl, multK,
      LinearMap.mulLeft_apply, Module.algebraMap_end_apply, Algebra.smul_def,
      IsScalarTower.algebraMap_apply ℂ (PolyRing n) (FracRing n)]
    rfl
  | add x y hx hy ihx ihy =>
    exact hnf_add ihx ihy
  | mul x y hx hy ihx ihy =>
    classical
    have hcomm_one : ∀ (i : Fin n) (g : PolyRing n) (β : Fin n →₀ ℕ),
        NF (weylDeriv i * (polyToWeyl n g * derivProd β)) := by
      intro i g β
      have hstep : weylDeriv i * (polyToWeyl n g * derivProd β) =
          polyToWeyl n g * derivProd (Finsupp.single i 1 + β) +
          polyToWeyl n (MvPolynomial.pderiv i g) * derivProd β := by
        rw [hderivProd_add, hderivProd_single, pow_one, ← mul_assoc, weylDeriv_mul_poly,
            add_mul, mul_assoc]
      rw [hstep]
      exact hnf_add ⟨{Finsupp.single i 1 + β}, fun _ => g, by simp⟩
        ⟨{β}, fun _ => MvPolynomial.pderiv i g, by simp⟩
    have hcomm_mono : ∀ (α : Fin n →₀ ℕ) (g : PolyRing n) (β : Fin n →₀ ℕ),
        NF (derivProd α * (polyToWeyl n g * derivProd β)) := by
      intro α
      induction α using Finsupp.induction with
      | zero =>
        intro g β
        exact ⟨{β}, fun _ => g, by simp [hderivProd_zero]⟩
      | single_add i k α hi hk ih =>
        intro g β
        rw [hderivProd_add, hderivProd_single, mul_assoc]
        obtain ⟨s0, c0, hc0⟩ := ih g β
        rw [hc0]
        clear hc0 ih hk hi
        induction k generalizing s0 c0 with
        | zero => exact ⟨s0, c0, by simp⟩
        | succ k ihk =>
          rw [pow_succ', mul_assoc]
          obtain ⟨s1, c1, hc1⟩ := ihk s0 c0
          rw [hc1, Finset.mul_sum]
          exact hnf_sum s1 _ fun γ _ => hcomm_one i (c1 γ) γ
    rcases ihx with ⟨sx, cx, hcx⟩
    rcases ihy with ⟨sy, cy, hcy⟩
    have hmul : (⟨⟨x * y, mul_mem hx hy⟩⟩ : WeylAlgebra n) = ⟨⟨x, hx⟩⟩ * ⟨⟨y, hy⟩⟩ := rfl
    rw [hmul, hcx, hcy, Finset.sum_mul]
    apply hnf_sum sx
    intro α _
    rw [Finset.mul_sum]
    apply hnf_sum sy
    intro β _
    rw [mul_assoc]
    obtain ⟨s0, c0, hc0⟩ := hcomm_mono α (cy β) β
    rw [hc0, Finset.mul_sum]
    refine ⟨s0, fun γ => cx α * c0 γ, ?_⟩
    apply Finset.sum_congr rfl; intro γ _; rw [map_mul, mul_assoc]

/-- Polynomial partial derivative operator `∏ᵢ (pderiv i)^{α(i)}` on `PolyRing n`. -/
private noncomputable def polyDerivListProd {n : ℕ} (l : List (Fin n)) (α : Fin n →₀ ℕ) :
    Module.End ℂ (PolyRing n) :=
  (l.map fun i => ((MvPolynomial.pderiv i).toLinearMap : Module.End ℂ (PolyRing n)) ^ (α i)).prod

private noncomputable def polyDerivProd {n : ℕ} (α : Fin n →₀ ℕ) : Module.End ℂ (PolyRing n) :=
  polyDerivListProd (List.finRange n) α

private lemma derivProd_algebraMap {n : ℕ} (α : Fin n →₀ ℕ) (p : PolyRing n) :
    weylToEnd (derivProd α) (algebraMap (PolyRing n) (FracRing n) p) =
      algebraMap (PolyRing n) (FracRing n) ((polyDerivProd α) p) := by
  have hpow : ∀ (i : Fin n) (m : ℕ) (q : PolyRing n),
      weylToEnd ((weylDeriv i) ^ m) (algebraMap (PolyRing n) (FracRing n) q) =
        algebraMap (PolyRing n) (FracRing n)
          ((((MvPolynomial.pderiv i).toLinearMap : Module.End ℂ (PolyRing n)) ^ m) q) := by
    intro i m
    induction m with
    | zero => intro q; simp
    | succ m ihm =>
      intro q
      rw [pow_succ', map_mul, Module.End.mul_apply, ihm, pow_succ', Module.End.mul_apply]
      exact derivK_algebraMap i _
  unfold derivProd polyDerivProd
  suffices ∀ (l : List (Fin n)) (q : PolyRing n),
      weylToEnd (derivListProd l α) (algebraMap (PolyRing n) (FracRing n) q) =
        algebraMap (PolyRing n) (FracRing n) ((polyDerivListProd l α) q) from
    this (List.finRange n) p
  intro l
  induction l with
  | nil => intro q; simp [derivListProd_nil, polyDerivListProd]
  | cons j t ih =>
    intro q
    rw [derivListProd_cons, map_mul, Module.End.mul_apply, ih]
    change weylToEnd ((weylDeriv j) ^ (α j)) _ =
      algebraMap (PolyRing n) (FracRing n)
        ((((MvPolynomial.pderiv j).toLinearMap : Module.End ℂ (PolyRing n)) ^ (α j) *
          polyDerivListProd t α) q)
    rw [Module.End.mul_apply, hpow]

/-- If `P * polyToWeyl n f` vanishes on `PolyRing n ⊂ FracRing n` with `f ≠ 0`, then `P = 0`. -/
private lemma weyl_mul_poly_eq_zero_of_vanish_poly {n : ℕ} {P : WeylAlgebra n} {f : PolyRing n}
    (hf : f ≠ 0)
    (hPf : ∀ q : PolyRing n,
      weylToEnd (P * polyToWeyl n f) (algebraMap (PolyRing n) (FracRing n) q) = 0) : P = 0 := by
  obtain ⟨s, c, hP⟩ := weyl_normal_form P
  suffices hzero : ∀ α ∈ s, c α = 0 by
    rw [hP]
    apply Finset.sum_eq_zero
    intro α hα; rw [hzero α hα, map_zero, zero_mul]
  by_contra hne
  push Not at hne
  let s' := s.filter (fun α => c α ≠ 0)
  have hs'_ne : s'.Nonempty := by
    rcases hne with ⟨α, hα, hcα⟩
    exact ⟨α, Finset.mem_filter.mpr ⟨hα, hcα⟩⟩
  obtain ⟨α₀, hα₀_mem, hα₀_max⟩ :=
    Finset.exists_max_image s' (fun α => ∑ i : Fin n, α i) hs'_ne
  have hcα₀ : c α₀ ≠ 0 := (Finset.mem_filter.mp hα₀_mem).2
  have hderiv_pow_mono : ∀ (i : Fin n) (m : ℕ) (β : Fin n →₀ ℕ),
      (((MvPolynomial.pderiv i).toLinearMap : Module.End ℂ (PolyRing n)) ^ m)
          (MvPolynomial.monomial β (1 : ℂ)) =
        if m ≤ β i then
          MvPolynomial.monomial (β - Finsupp.single i m) ((Nat.descFactorial (β i) m : ℕ) : ℂ)
        else 0 := by
    intro i m
    induction m with
    | zero => intro β; simp
    | succ m ihm =>
      intro β
      rw [pow_succ', Module.End.mul_apply, ihm β]
      split_ifs with h1 h2 h2
      · change MvPolynomial.pderiv i
          (MvPolynomial.monomial (β - Finsupp.single i m) ((Nat.descFactorial (β i) m : ℕ) : ℂ)) = _
        rw [MvPolynomial.pderiv_monomial]
        have hsub : (β - Finsupp.single i m) i = β i - m := by simp
        rw [hsub]
        have hsing : β - Finsupp.single i m - Finsupp.single i 1 = β - Finsupp.single i (m + 1) := by
          ext j; by_cases hj : j = i
          · subst hj; simp; omega
          · simp [Finsupp.single_eq_of_ne hj]
        rw [hsing, MvPolynomial.monomial_eq, MvPolynomial.monomial_eq]
        have hfac : ((Nat.descFactorial (β i) m : ℕ) : ℂ) * ((β i - m : ℕ) : ℂ) =
            ((Nat.descFactorial (β i) (m + 1) : ℕ) : ℂ) := by
          rw [Nat.descFactorial_succ]; push_cast; ring
        rw [hfac]
      · change MvPolynomial.pderiv i
          (MvPolynomial.monomial (β - Finsupp.single i m) ((Nat.descFactorial (β i) m : ℕ) : ℂ)) = 0
        rw [MvPolynomial.pderiv_monomial]
        have hsub : (β - Finsupp.single i m) i = 0 := by simp; omega
        rw [hsub]; simp
      · omega
      · simp
  have hcf_ne : c α₀ * f ≠ 0 := mul_ne_zero hcα₀ hf
  have hex_a : ∃ a : Fin n → ℂ, MvPolynomial.eval a (c α₀ * f) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hcf_ne (MvPolynomial.funext hall)
  rcases hex_a with ⟨a, ha⟩
  let τ : PolyRing n →ₐ[ℂ] PolyRing n :=
    MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (a i))
  let τ_inv : PolyRing n →ₐ[ℂ] PolyRing n :=
    MvPolynomial.aeval (fun i => MvPolynomial.X i - MvPolynomial.C (a i))
  have hτ_inv : ∀ p : PolyRing n, τ (τ_inv p) = p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C z => simp [τ, τ_inv]
    | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
    | mul_X p₁ i h₁ => rw [map_mul, map_mul, h₁]; simp [τ, τ_inv]
  have heval_τ : ∀ p : PolyRing n, MvPolynomial.eval 0 (τ p) = MvPolynomial.eval a p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C z => simp [τ]
    | add p₁ p₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
    | mul_X p₁ i h₁ => rw [map_mul, map_mul, map_mul, h₁]; simp [τ]
  have hτ_pderiv : ∀ (i : Fin n) (p : PolyRing n),
      τ (MvPolynomial.pderiv i p) = MvPolynomial.pderiv i (τ p) := by
    intro i p
    induction p using MvPolynomial.induction_on with
    | C z => simp [τ]
    | add p₁ p₂ h₁ h₂ => simp [h₁, h₂]
    | mul_X p₁ j h₁ =>
      simp only [map_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, h₁]
      have hX : MvPolynomial.pderiv i (τ (MvPolynomial.X j)) =
          τ (if j = i then 1 else 0) := by
        simp only [τ, MvPolynomial.aeval_X, map_add, MvPolynomial.pderiv_X,
          MvPolynomial.pderiv_C, add_zero]
        split_ifs with hji
        · subst hji; simp [Pi.single_eq_same]
        · simp [Pi.single_eq_of_ne hji]
      rw [hX]
      simp [Pi.single_apply, eq_comm]
  have hτ_deriv_pow : ∀ (i : Fin n) (m : ℕ) (p : PolyRing n),
      τ ((((MvPolynomial.pderiv i).toLinearMap : Module.End ℂ (PolyRing n)) ^ m) p) =
        (((MvPolynomial.pderiv i).toLinearMap : Module.End ℂ (PolyRing n)) ^ m) (τ p) := by
    intro i m
    induction m with
    | zero => intro p; simp
    | succ m ihm =>
      intro p
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ihm]
      exact hτ_pderiv i _
  have hτ_derivProd : ∀ (α : Fin n →₀ ℕ) (p : PolyRing n),
      τ ((polyDerivProd α) p) = (polyDerivProd α) (τ p) := by
    intro α
    unfold polyDerivProd
    suffices ∀ (l : List (Fin n)) (p : PolyRing n),
        τ ((polyDerivListProd l α) p) = (polyDerivListProd l α) (τ p) from this (List.finRange n)
    intro l
    induction l with
    | nil => intro p; simp [polyDerivListProd]
    | cons j t ih =>
      intro p
      change τ (((((MvPolynomial.pderiv j).toLinearMap : Module.End ℂ (PolyRing n)) ^ (α j)) *
        polyDerivListProd t α) p) =
        ((((MvPolynomial.pderiv j).toLinearMap : Module.End ℂ (PolyRing n)) ^ (α j)) *
        polyDerivListProd t α) (τ p)
      rw [Module.End.mul_apply, Module.End.mul_apply, hτ_deriv_pow, ih]
  have hderivProd_mono_eval0 : ∀ (α β : Fin n →₀ ℕ),
      MvPolynomial.eval 0 ((polyDerivProd α) (MvPolynomial.monomial β (1 : ℂ))) =
        if α = β then ∏ i : Fin n, ((Nat.factorial (α i) : ℕ) : ℂ) else 0 := by
    intro α β
    have hact : ∀ (l : List (Fin n)), l.Nodup → ∀ (γ : Fin n →₀ ℕ),
        (polyDerivListProd l α) (MvPolynomial.monomial γ (1 : ℂ)) =
          if ∀ i ∈ l, α i ≤ γ i then
            MvPolynomial.monomial (γ - (l.map fun i => Finsupp.single i (α i)).sum)
              ((l.map fun i => ((Nat.descFactorial (γ i) (α i) : ℕ) : ℂ)).prod)
          else 0 := by
      intro l
      induction l with
      | nil => intro _ γ; simp [polyDerivListProd]
      | cons j t ih =>
        intro hnd γ
        rw [List.nodup_cons] at hnd
        change (((((MvPolynomial.pderiv j).toLinearMap : Module.End ℂ (PolyRing n)) ^ (α j)) *
          polyDerivListProd t α) (MvPolynomial.monomial γ (1 : ℂ))) = _
        rw [Module.End.mul_apply, ih hnd.2 γ]
        simp only [List.map_cons, List.prod_cons]
        split_ifs with h1 h2 h2
        · have hconst : (((MvPolynomial.pderiv j).toLinearMap : Module.End ℂ (PolyRing n)) ^ (α j))
              (MvPolynomial.monomial (γ - (t.map fun i => Finsupp.single i (α i)).sum)
                ((t.map fun i => ((Nat.descFactorial (γ i) (α i) : ℕ) : ℂ)).prod)) =
              ((t.map fun i => ((Nat.descFactorial (γ i) (α i) : ℕ) : ℂ)).prod) •
                (((MvPolynomial.pderiv j).toLinearMap : Module.End ℂ (PolyRing n)) ^ (α j))
                  (MvPolynomial.monomial (γ - (t.map fun i => Finsupp.single i (α i)).sum) (1 : ℂ)) := by
            rw [← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
          rw [hconst, hderiv_pow_mono]
          have hsum_j : ((t.map fun i => Finsupp.single i (α i)).sum) j = 0 := by
            have hjt : j ∉ t := hnd.1
            clear h1 h2 hconst ih hnd
            induction t with
            | nil => simp
            | cons k u ihu =>
              have hjk : j ≠ k := fun h => hjt (by simp [h])
              have hju : j ∉ u := fun h => hjt (List.mem_cons_of_mem k h)
              simp [Finsupp.single_eq_of_ne hjk, ihu hju]
          have hγj : (γ - (t.map fun i => Finsupp.single i (α i)).sum) j = γ j := by
            simp [hsum_j]
          have hj_le : α j ≤ (γ - (t.map fun i => Finsupp.single i (α i)).sum) j := by
            rw [hγj]; exact h2 j (List.mem_cons_self)
          rw [if_pos hj_le, hγj, MvPolynomial.smul_monomial, smul_eq_mul, mul_comm]
          simp only [List.sum_cons]
          congr 1
          ext k; simp [tsub_tsub, add_comm]
        · have hnot : ¬ (α j ≤ γ j) := fun hjle => h2 (fun i hi => by
            rcases List.mem_cons.mp hi with rfl | hit
            · exact hjle
            · exact h1 i hit)
          have hconst : (((MvPolynomial.pderiv j).toLinearMap : Module.End ℂ (PolyRing n)) ^ (α j))
              (MvPolynomial.monomial (γ - (t.map fun i => Finsupp.single i (α i)).sum)
                ((t.map fun i => ((Nat.descFactorial (γ i) (α i) : ℕ) : ℂ)).prod)) =
              ((t.map fun i => ((Nat.descFactorial (γ i) (α i) : ℕ) : ℂ)).prod) •
                (((MvPolynomial.pderiv j).toLinearMap : Module.End ℂ (PolyRing n)) ^ (α j))
                  (MvPolynomial.monomial (γ - (t.map fun i => Finsupp.single i (α i)).sum) (1 : ℂ)) := by
            rw [← map_smul, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
          rw [hconst, hderiv_pow_mono]
          have hsum_j : ((t.map fun i => Finsupp.single i (α i)).sum) j = 0 := by
            have hjt : j ∉ t := hnd.1
            clear h1 h2 hnot hconst ih hnd
            induction t with
            | nil => simp
            | cons k u ihu =>
              have hjk : j ≠ k := fun h => hjt (by simp [h])
              have hju : j ∉ u := fun h => hjt (List.mem_cons_of_mem k h)
              simp [Finsupp.single_eq_of_ne hjk, ihu hju]
          have hγj : (γ - (t.map fun i => Finsupp.single i (α i)).sum) j = γ j := by
            simp [hsum_j]
          rw [hγj, if_neg hnot, smul_zero]
        · exfalso
          exact h1 fun i hi => h2 i (List.mem_cons_of_mem j hi)
        · simp
    unfold polyDerivProd
    rw [hact (List.finRange n) (List.nodup_finRange n) β]
    have hlist_sum : ((List.finRange n).map fun i => Finsupp.single i (α i)).sum = α := by
      ext j
      suffices ∀ (l : List (Fin n)), l.Nodup →
          ((l.map fun i => Finsupp.single i (α i)).sum) j = if j ∈ l then α j else 0 by
        simpa [List.mem_finRange] using this (List.finRange n) (List.nodup_finRange n)
      intro l
      induction l with
      | nil => intro _; simp
      | cons k u ihu =>
        intro hnd
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, List.sum_cons, Finsupp.add_apply]
        rw [ihu hnd.2]
        by_cases hjk : j = k
        · subst hjk; simp [hnd.1]
        · simp [Finsupp.single_eq_of_ne hjk, hjk]
    rw [hlist_sum]
    split_ifs with hle heq heq
    · subst heq
      rw [tsub_self, MvPolynomial.eval_monomial]
      have hprod_eq : ((List.finRange n).map fun i => ((Nat.descFactorial (α i) (α i) : ℕ) : ℂ)).prod =
          ∏ i : Fin n, ((Nat.factorial (α i) : ℕ) : ℂ) := by
        rw [← Fin.prod_univ_def]
        congr 1; ext i; simp [Nat.descFactorial_self]
      rw [hprod_eq]; simp
    · rw [MvPolynomial.eval_monomial]
      have hne0 : ∃ j : Fin n, (β - α) j ≠ 0 := by
        by_contra hall
        push Not at hall
        apply heq
        ext j
        have h1 := hall j
        have hle_j : α j ≤ β j := hle j (List.mem_finRange j)
        simp only [Finsupp.tsub_apply] at h1
        omega
      rcases hne0 with ⟨j, hj⟩
      have hprod0 : (∏ i ∈ (β - α).support, (0 : Fin n → ℂ) i ^ (β - α) i) = 0 := by
        apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hj)
        exact zero_pow hj
      rw [Finsupp.prod, hprod0, mul_zero]
    · exfalso; subst heq; exact hle (fun i _ => le_rfl)
    · simp
  let q : PolyRing n := τ_inv (MvPolynomial.monomial α₀ (1 : ℂ))
  have hpoly_zero : (∑ α ∈ s, c α * (polyDerivProd α) (f * q)) = 0 := by
    apply IsFractionRing.injective (PolyRing n) (FracRing n)
    rw [map_zero, map_sum]
    have hact_eq : weylToEnd (P * polyToWeyl n f) (algebraMap (PolyRing n) (FracRing n) q) =
        ∑ α ∈ s, algebraMap (PolyRing n) (FracRing n) (c α * (polyDerivProd α) (f * q)) := by
      rw [hP, Finset.sum_mul, map_sum, LinearMap.sum_apply]
      apply Finset.sum_congr rfl
      intro α _
      rw [mul_assoc, map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply]
      change multK (algebraMap (PolyRing n) (FracRing n) (c α))
        (weylToEnd (derivProd α) (multK (algebraMap (PolyRing n) (FracRing n) f)
          (algebraMap (PolyRing n) (FracRing n) q))) = _
      simp only [multK, LinearMap.mulLeft_apply, ← map_mul, derivProd_algebraMap]
    rw [← hact_eq]
    exact hPf q
  have hzero_eval : MvPolynomial.eval a (∑ α ∈ s, c α * (polyDerivProd α) (f * q)) = 0 := by
    rw [hpoly_zero, map_zero]
  have hval_eval : MvPolynomial.eval a (∑ α ∈ s, c α * (polyDerivProd α) (f * q)) =
      MvPolynomial.eval a (c α₀ * f) * ∏ i : Fin n, ((Nat.factorial (α₀ i) : ℕ) : ℂ) := by
    rw [map_sum]
    have hterm : ∀ α ∈ s,
        MvPolynomial.eval a (c α * (polyDerivProd α) (f * q)) =
          if α = α₀ then
            MvPolynomial.eval a (c α₀ * f) * ∏ i : Fin n, ((Nat.factorial (α₀ i) : ℕ) : ℂ)
          else 0 := by
      intro α hα
      by_cases hc0 : c α = 0
      · have hne : α ≠ α₀ := fun h => hcα₀ (h ▸ hc0)
        simp [hc0, hne]
      · have hα_le : (∑ i : Fin n, α i) ≤ ∑ i : Fin n, α₀ i :=
          hα₀_max α (Finset.mem_filter.mpr ⟨hα, hc0⟩)
        rw [map_mul, ← heval_τ ((polyDerivProd α) (f * q)), hτ_derivProd, map_mul, hτ_inv]
        conv_lhs => rw [MvPolynomial.as_sum (τ f)]
        rw [Finset.sum_mul, map_sum, map_sum]
        have hmono_term : ∀ β ∈ (τ f).support,
            MvPolynomial.eval 0 ((polyDerivProd α)
              (MvPolynomial.monomial β (MvPolynomial.coeff β (τ f)) *
                MvPolynomial.monomial α₀ (1 : ℂ))) =
              if α = α₀ ∧ β = 0 then
                MvPolynomial.coeff 0 (τ f) * ∏ i : Fin n, ((Nat.factorial (α₀ i) : ℕ) : ℂ)
              else 0 := by
          intro β _
          rw [MvPolynomial.monomial_mul, mul_one]
          have hsmul : MvPolynomial.monomial (β + α₀) (MvPolynomial.coeff β (τ f)) =
              MvPolynomial.coeff β (τ f) • MvPolynomial.monomial (β + α₀) (1 : ℂ) := by
            rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
          rw [hsmul, map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
              hderivProd_mono_eval0]
          split_ifs with h1 h2 h2
          · rcases h2 with ⟨rfl, rfl⟩; rfl
          · exfalso
            have hsum_eq : ∑ i : Fin n, α i = (∑ i : Fin n, β i) + ∑ i : Fin n, α₀ i := by
              rw [h1, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro i _; rfl
            have hβ0 : β = 0 := by
              ext i
              have hsumβ : ∑ j : Fin n, β j = 0 := by omega
              have hle0 : β i ≤ ∑ j : Fin n, β j :=
                Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              simp; omega
            subst hβ0
            simp only [zero_add] at h1
            exact h2 ⟨h1, rfl⟩
          · exfalso; rcases h2 with ⟨rfl, rfl⟩; exact h1 (by simp)
          · simp
        rw [Finset.sum_congr rfl hmono_term]
        split_ifs with hα_eq
        · subst α
          have hsum0 : (∑ β ∈ (τ f).support, if α₀ = α₀ ∧ β = 0 then
              MvPolynomial.coeff 0 (τ f) * ∏ i : Fin n, ((Nat.factorial (α₀ i) : ℕ) : ℂ) else 0) =
              MvPolynomial.coeff 0 (τ f) * ∏ i : Fin n, ((Nat.factorial (α₀ i) : ℕ) : ℂ) := by
            by_cases h0 : (0 : Fin n →₀ ℕ) ∈ (τ f).support
            · rw [Finset.sum_eq_single 0]
              · simp
              · intro β _ hβ0; simp [hβ0]
              · intro h; exact (h h0).elim
            · have hc : MvPolynomial.coeff 0 (τ f) = 0 := by
                simpa [MvPolynomial.mem_support_iff] using h0
              rw [hc, zero_mul]
              apply Finset.sum_eq_zero; intro β hβ
              have hβ0 : β ≠ 0 := fun h => h0 (h ▸ hβ)
              simp [hβ0]
          rw [hsum0]
          have hcoeff0 : MvPolynomial.coeff 0 (τ f) = MvPolynomial.eval a f := by
            rw [← heval_τ, MvPolynomial.eval_zero]; rfl
          rw [hcoeff0, map_mul, mul_assoc]
        · have hsum0 : (∑ β ∈ (τ f).support, if α = α₀ ∧ β = 0 then
              MvPolynomial.coeff 0 (τ f) * ∏ i : Fin n, ((Nat.factorial (α₀ i) : ℕ) : ℂ) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro β _; simp [hα_eq]
          rw [hsum0, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp [(Finset.mem_filter.mp hα₀_mem).1]
  rw [hval_eval] at hzero_eval
  have hfac_ne : (∏ i : Fin n, ((Nat.factorial (α₀ i) : ℕ) : ℂ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _
    exact_mod_cast Nat.factorial_ne_zero (α₀ i)
  exact mul_ne_zero ha hfac_ne hzero_eval

private lemma weyl_mul_poly_eq_zero {n : ℕ} {P : WeylAlgebra n} {f : PolyRing n}
    (hf : f ≠ 0) (hPf : P * polyToWeyl n f = 0) : P = 0 :=
  weyl_mul_poly_eq_zero_of_vanish_poly hf (fun q => by rw [hPf]; rfl)

/-- Right cancellation by `weylDeriv i`: `MvPolynomial.pderiv i` is surjective on `PolyRing n`. -/
private lemma weyl_mul_deriv_eq_zero {n : ℕ} (i : Fin n) {P : WeylAlgebra n}
    (hPd : P * weylDeriv i = 0) : P = 0 := by
  have hsurj : Function.Surjective (MvPolynomial.pderiv i : PolyRing n → PolyRing n) := by
    intro p
    induction p using MvPolynomial.induction_on' with
    | add p₁ p₂ h₁ h₂ =>
      rcases h₁ with ⟨q₁, hq₁⟩
      rcases h₂ with ⟨q₂, hq₂⟩
      exact ⟨q₁ + q₂, by simp [hq₁, hq₂]⟩
    | monomial β c =>
      refine ⟨MvPolynomial.monomial (β + Finsupp.single i 1) (c / ((β i + 1 : ℕ) : ℂ)), ?_⟩
      rw [MvPolynomial.pderiv_monomial]
      have hsub : β + Finsupp.single i (1 : ℕ) - Finsupp.single i (1 : ℕ) = β := by
        ext j; simp
      have hi : (β + Finsupp.single i (1 : ℕ)) i = β i + 1 := by simp
      have hne : ((β i + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (β i)
      rw [hsub, hi, div_mul_cancel₀ _ hne]
  refine weyl_mul_poly_eq_zero_of_vanish_poly (f := 1) one_ne_zero (fun p => ?_)
  obtain ⟨q, rfl⟩ := hsurj p
  rw [map_one, mul_one, ← derivK_algebraMap]
  have h0 : weylToEnd (P * weylDeriv i) (algebraMap (PolyRing n) (FracRing n) q) = 0 := by
    rw [hPd]; rfl
  exact h0

/-! ### Part 3: Ore localization isomorphism `OreLocalization (R \ q) Aₙ(ℂ) ≃+* WeylLoc n q` -/

private noncomputable def weylPrimeCompl (n : ℕ) (q : PrimeSpectrum (PolyRing n)) :
    Submonoid (WeylAlgebra n) :=
  q.asIdeal.primeCompl.map (polyToWeyl n).toMonoidHom

private noncomputable instance weylOreSet (n : ℕ) (q : PrimeSpectrum (PolyRing n)) :
    OreLocalization.OreSet (weylPrimeCompl n q) where
  ore_right_cancel r₁ r₂ s h := by
    rcases s with ⟨_, f, hf, rfl⟩
    have hf0 : f ≠ 0 := fun h0 => hf (h0 ▸ q.asIdeal.zero_mem)
    have hsub : (r₁ - r₂) * polyToWeyl n f = 0 := by
      rw [sub_mul, sub_eq_zero]; exact h
    have heq : r₁ = r₂ := sub_eq_zero.mp (weyl_mul_poly_eq_zero hf0 hsub)
    exact ⟨1, by simp [heq]⟩
  oreNum r s :=
    (left_ore_pow r (Classical.choose s.2) 1).choose_spec.choose
  oreDenom r s :=
    ⟨(polyToWeyl n (Classical.choose s.2)) ^ (left_ore_pow r (Classical.choose s.2) 1).choose,
      ⟨(Classical.choose s.2) ^ (left_ore_pow r (Classical.choose s.2) 1).choose,
        q.asIdeal.primeCompl.pow_mem (Classical.choose_spec s.2).1 _,
        map_pow _ _ _⟩⟩
  ore_eq r s := by
    have hs : polyToWeyl n (Classical.choose s.2) = s.1 := (Classical.choose_spec s.2).2
    have hpow := (left_ore_pow r (Classical.choose s.2) 1).choose_spec.choose_spec
    exact hpow.trans (congrArg (_ * ·) (by rw [pow_one]; exact hs))

private abbrev WeylOre (n : ℕ) (q : PrimeSpectrum (PolyRing n)) :=
  OreLocalization (weylPrimeCompl n q) (WeylAlgebra n)

private lemma exists_ore_equiv_weylLoc (n : ℕ) (q : PrimeSpectrum (PolyRing n)) :
    ∃ e : WeylOre n q ≃+* WeylLoc n q,
      ∀ a : WeylAlgebra n, e (OreLocalization.numeratorHom a) = weylToLoc n q a := by
  have hunit : ∀ s : weylPrimeCompl n q, IsUnit (weylToLoc n q s.1) := by
    rintro ⟨_, f, hf, rfl⟩
    have hf0 : f ≠ 0 := fun h0 => hf (h0 ▸ q.asIdeal.zero_mem)
    have hfa0 : algebraMap (PolyRing n) (FracRing n) f ≠ 0 := algMap_ne_zero hf0
    have hinv_mem : multK (1 / algebraMap (PolyRing n) (FracRing n) f) ∈ (weylLocSubalgebra n q).toSubring := by
      change multK _ ∈ weylLocSubalgebra n q
      exact Algebra.subset_adjoin (Or.inl ⟨1, f, hf, by simp⟩)
    let invOp : WeylLoc n q := ⟨⟨multK (1 / algebraMap (PolyRing n) (FracRing n) f), hinv_mem⟩⟩
    refine ⟨⟨weylToLoc n q (polyToWeyl n f), invOp, ?_, ?_⟩, rfl⟩
    · apply weylLoc_ext; intro x
      change algebraMap (PolyRing n) (FracRing n) f *
        ((1 / algebraMap (PolyRing n) (FracRing n) f) * x) = x
      rw [← mul_assoc, mul_one_div_cancel hfa0, one_mul]
    · apply weylLoc_ext; intro x
      change (1 / algebraMap (PolyRing n) (FracRing n) f) *
        (algebraMap (PolyRing n) (FracRing n) f * x) = x
      rw [← mul_assoc, one_div_mul_cancel hfa0, one_mul]
  let fS : weylPrimeCompl n q →* (WeylLoc n q)ˣ :=
    { toFun := fun s => (hunit s).unit
      map_one' := Units.ext (by rw [(hunit 1).unit_spec]; exact map_one (weylToLoc n q))
      map_mul' := fun s₁ s₂ => Units.ext (by
        rw [Units.val_mul, (hunit (s₁ * s₂)).unit_spec, (hunit s₁).unit_spec, (hunit s₂).unit_spec]
        exact map_mul (weylToLoc n q) s₁.1 s₂.1) }
  have hfS : ∀ s : weylPrimeCompl n q, weylToLoc n q s.1 = (fS s : WeylLoc n q) :=
    fun s => ((hunit s).unit_spec).symm
  let φ : WeylOre n q →+* WeylLoc n q :=
    OreLocalization.universalHom (weylToLoc n q) fS hfS
  have hφ_comm : ∀ a : WeylAlgebra n, φ (OreLocalization.numeratorHom a) = weylToLoc n q a :=
    fun _ => OreLocalization.universalHom_commutes _ _ _
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using OreLocalization.ind with
    | c a s =>
      have h1 : ((fS s)⁻¹ : (WeylLoc n q)ˣ).1 * weylToLoc n q a = 0 := hx
      have h2 : (fS s : WeylLoc n q) * (((fS s)⁻¹ : (WeylLoc n q)ˣ).1 * weylToLoc n q a) = 0 := by
        rw [h1, mul_zero]
      rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] at h2
      have ha0 : a = 0 := weyl_ext (fun y => congrArg (fun (L : WeylLoc n q) => L.val.1 y) h2)
      rw [ha0, OreLocalization.zero_oreDiv']
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨⟨op, hop⟩⟩
    change op ∈ weylLocSubalgebra n q at hop
    induction hop using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨f, s, hs, rfl⟩ | ⟨i, rfl⟩
      · let sSub : weylPrimeCompl n q := ⟨polyToWeyl n s, ⟨s, hs, rfl⟩⟩
        refine ⟨polyToWeyl n f /ₒ sSub, ?_⟩
        have hmul : weylToLoc n q sSub.1 * φ (polyToWeyl n f /ₒ sSub) =
            weylToLoc n q (polyToWeyl n f) := by
          rw [hfS sSub]
          change (fS sSub : WeylLoc n q) * (((fS sSub)⁻¹ : (WeylLoc n q)ˣ).1 *
            weylToLoc n q (polyToWeyl n f)) = _
          rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
        have hs0 : algebraMap (PolyRing n) (FracRing n) s ≠ 0 :=
          algMap_ne_zero (fun h0 => hs (h0 ▸ q.asIdeal.zero_mem))
        apply weylLoc_ext; intro y
        have hy := congrArg (fun (L : WeylLoc n q) => L.val.1 y) hmul
        change algebraMap (PolyRing n) (FracRing n) s *
          (φ (polyToWeyl n f /ₒ sSub)).val.1 y =
          algebraMap (PolyRing n) (FracRing n) f * y at hy
        apply mul_left_cancel₀ hs0
        rw [hy]
        change algebraMap (PolyRing n) (FracRing n) f * y =
          algebraMap (PolyRing n) (FracRing n) s *
            ((algebraMap (PolyRing n) (FracRing n) f / algebraMap (PolyRing n) (FracRing n) s) * y)
        rw [← mul_assoc, mul_div_cancel₀ _ hs0]
      · refine ⟨OreLocalization.numeratorHom (weylDeriv i), ?_⟩
        rw [hφ_comm]; rfl
    | algebraMap c =>
      refine ⟨OreLocalization.numeratorHom (polyToWeyl n (MvPolynomial.C c)), ?_⟩
      rw [hφ_comm]
      apply weylLoc_ext; intro y
      simp only [weylToLoc, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, polyToWeyl, multK,
        LinearMap.mulLeft_apply, Module.algebraMap_end_apply, Algebra.smul_def,
        IsScalarTower.algebraMap_apply ℂ (PolyRing n) (FracRing n)]
      rfl
    | add x y hx hy ihx ihy =>
      rcases ihx with ⟨ax, hax⟩
      rcases ihy with ⟨ay, hay⟩
      refine ⟨ax + ay, ?_⟩
      rw [map_add, hax, hay]; rfl
    | mul x y hx hy ihx ihy =>
      rcases ihx with ⟨ax, hax⟩
      rcases ihy with ⟨ay, hay⟩
      refine ⟨ax * ay, ?_⟩
      rw [map_mul, hax, hay]; rfl
  exact ⟨RingEquiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩, hφ_comm⟩

/-! ### Part 4: Divisibility of injective `Aₙ(ℂ)`-modules -/

private lemma exists_smul_eq_of_right_cancel {n : ℕ} {M : Type} [AddCommGroup M]
    [Module (WeylAlgebra n) M] (hinj : Module.Injective (WeylAlgebra n) M)
    {a : WeylAlgebra n} (hrc : ∀ P : WeylAlgebra n, P * a = 0 → P = 0) (y : M) :
    ∃ x : M, a • x = y := by
  let g : WeylAlgebra n →ₗ[WeylAlgebra n] WeylAlgebra n :=
    { toFun := fun P => P * a
      map_add' := fun P Q => add_mul P Q a
      map_smul' := fun r P => by simp [mul_assoc] }
  have hg : Function.Injective g := by
    intro P Q hPQ
    have hsub : (P - Q) * a = 0 := by rw [sub_mul, sub_eq_zero]; exact hPQ
    exact sub_eq_zero.mp (hrc (P - Q) hsub)
  let f : WeylAlgebra n →ₗ[WeylAlgebra n] M :=
    { toFun := fun P => P • y
      map_add' := fun P Q => add_smul P Q y
      map_smul' := fun r P => by simp [mul_smul] }
  obtain ⟨h, hh⟩ := hinj.out g hg f
  refine ⟨h 1, ?_⟩
  have h1 : h (g 1) = f 1 := hh 1
  have hg1 : g 1 = a * 1 := by simp [g]
  have hf1 : f 1 = y := by simp [f]
  rw [hg1, hf1] at h1
  simpa [← LinearMap.map_smul] using h1

/-! ### Part 5: Uniformity of indecomposable injective modules -/

private lemma uniform_of_injective_indecomposable {A M : Type} [Ring A] [AddCommGroup M]
    [Module A M] (hinj : Module.Injective A M) (hind : IsIndecomposable A M)
    {N₁ N₂ : Submodule A M} (h1 : N₁ ≠ ⊥) (h2 : N₂ ≠ ⊥) : N₁ ⊓ N₂ ≠ ⊥ := by
  intro hdisj
  let ℰ : Set (Submodule A M) :=
    {E | N₁ ≤ E ∧ ∀ L : Submodule A M, L ≤ E → L ⊓ N₁ = ⊥ → L = ⊥}
  have hN₁_mem : N₁ ∈ ℰ := ⟨le_rfl, fun L hLE hLN => by
    rwa [inf_eq_left.mpr hLE] at hLN⟩
  have hℰ_chain : ∀ c ⊆ ℰ, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ ℰ, ∀ E ∈ c, E ≤ ub := by
    intro c hc hch y hy
    have hne : c.Nonempty := ⟨y, hy⟩
    refine ⟨sSup c, ?_, fun E hE => le_sSup hE⟩
    refine ⟨?_, ?_⟩
    · exact le_trans (hc hy).1 (le_sSup hy)
    · intro L hL hLN
      by_contra hLne
      change L ≠ ⊥ at hLne
      rw [Submodule.ne_bot_iff] at hLne
      rcases hLne with ⟨x, hxL, hx0⟩
      have hxSup : x ∈ sSup c := hL hxL
      rw [Submodule.mem_sSup_of_directed hne hch.directedOn] at hxSup
      rcases hxSup with ⟨E, hEc, hxE⟩
      let K : Submodule A M := Submodule.span A {x}
      have hK_le_E : K ≤ E := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxE)
      have hK_le_L : K ≤ L := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxL)
      have hKN : K ⊓ N₁ = ⊥ := eq_bot_iff.mpr (le_trans (inf_le_inf_right N₁ hK_le_L) (le_of_eq hLN))
      have hK0 : K = ⊥ := (hc hEc).2 K hK_le_E hKN
      have hxK : x ∈ K := Submodule.subset_span (Set.mem_singleton x)
      rw [hK0, Submodule.mem_bot] at hxK
      exact hx0 hxK
  obtain ⟨E₁, _, hE₁_max⟩ := zorn_le_nonempty₀ ℰ hℰ_chain N₁ hN₁_mem
  have hE₁_mem : E₁ ∈ ℰ := hE₁_max.prop
  have hE₁N₂ : E₁ ⊓ N₂ = ⊥ := by
    apply hE₁_mem.2 (E₁ ⊓ N₂) inf_le_left
    rw [inf_assoc, inf_comm N₂ N₁, hdisj, inf_bot_eq]
  let 𝒞 : Set (Submodule A M) := {C | N₂ ≤ C ∧ E₁ ⊓ C = ⊥}
  have hN₂_mem : N₂ ∈ 𝒞 := ⟨le_rfl, hE₁N₂⟩
  have h𝒞_chain : ∀ c ⊆ 𝒞, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ 𝒞, ∀ C ∈ c, C ≤ ub := by
    intro c hc hch y hy
    have hne : c.Nonempty := ⟨y, hy⟩
    refine ⟨sSup c, ?_, fun C hC => le_sSup hC⟩
    refine ⟨?_, ?_⟩
    · exact le_trans (hc hy).1 (le_sSup hy)
    · rw [eq_bot_iff]
      intro x ⟨hxE, hxSup⟩
      change x ∈ sSup c at hxSup
      rw [Submodule.mem_sSup_of_directed hne hch.directedOn] at hxSup
      rcases hxSup with ⟨C, hCc, hxC⟩
      have hmem : x ∈ E₁ ⊓ C := ⟨hxE, hxC⟩
      rw [(hc hCc).2] at hmem
      exact hmem
  obtain ⟨C, _, hC_max⟩ := zorn_le_nonempty₀ 𝒞 h𝒞_chain N₂ hN₂_mem
  have hC_mem : C ∈ 𝒞 := hC_max.prop
  let q : M →ₗ[A] M ⧸ C := C.mkQ
  let g : E₁ →ₗ[A] M ⧸ C := q.comp E₁.subtype
  have hg_inj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro ⟨e, he⟩ hge
    simp only [LinearMap.mem_ker, g, q, LinearMap.comp_apply, Submodule.subtype_apply,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hge
    have : e ∈ E₁ ⊓ C := ⟨he, hge⟩
    rw [hC_mem.2, Submodule.mem_bot] at this
    exact Subtype.ext this
  obtain ⟨h, hh⟩ := hinj.out g hg_inj E₁.subtype
  have hh_g : ∀ e : E₁, h (g e) = e.1 := hh
  have hC_ess : ∀ z : M ⧸ C, z ≠ 0 → ∃ (a : A) (e : E₁), e.1 ≠ 0 ∧ g e = a • z := by
    intro z hz
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective C z
    have hmC : m ∉ C := fun hm => hz ((Submodule.Quotient.mk_eq_zero C).mpr hm)
    let C' := C ⊔ Submodule.span A {m}
    have hlt : C < C' := lt_of_le_of_ne le_sup_left fun heq => by
      have hm' : m ∈ C' := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton m))
      rw [← heq] at hm'
      exact hmC hm'
    have hnot : C' ∉ 𝒞 := fun hmem => ne_of_lt hlt (hC_max.eq_of_le hmem le_sup_left)
    have hne : E₁ ⊓ C' ≠ ⊥ := fun hbot => hnot ⟨le_trans hC_mem.1 le_sup_left, hbot⟩
    rw [Submodule.ne_bot_iff] at hne
    rcases hne with ⟨e, ⟨heE, heC'⟩, he0⟩
    change e ∈ C' at heC'
    rw [Submodule.mem_sup] at heC'
    rcases heC' with ⟨c, hcC, y, hy, rfl⟩
    rw [Submodule.mem_span_singleton] at hy
    rcases hy with ⟨a, rfl⟩
    refine ⟨a, ⟨c + a • m, heE⟩, he0, ?_⟩
    simp [g, q, Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero C).mpr hcC]
  have hh_inj : Function.Injective h := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro z hz
    by_contra hz0
    obtain ⟨a, e, he0, hge⟩ := hC_ess z hz0
    have h1 : e.1 = h (g e) := (hh_g e).symm
    rw [hge, map_smul, LinearMap.mem_ker.mp hz, smul_zero] at h1
    exact he0 h1
  have hrange_mem : LinearMap.range h ∈ ℰ := by
    refine ⟨?_, ?_⟩
    · intro x hx
      exact ⟨g ⟨x, hE₁_mem.1 hx⟩, hh_g ⟨x, hE₁_mem.1 hx⟩⟩
    · intro L hL hLN
      by_contra hLne
      change L ≠ ⊥ at hLne
      rw [Submodule.ne_bot_iff] at hLne
      rcases hLne with ⟨y, hyL, hy0⟩
      obtain ⟨z, rfl⟩ := hL hyL
      have hz0 : z ≠ 0 := fun h0 => hy0 (by rw [h0, map_zero])
      obtain ⟨a, e, he0, hge⟩ := hC_ess z hz0
      have heL : e.1 ∈ L := by
        have h1 : e.1 = a • h z := by rw [← map_smul, ← hge, hh_g]
        rw [h1]; exact L.smul_mem a hyL
      have hLE_ne : L ⊓ E₁ ≠ ⊥ := by
        rw [Submodule.ne_bot_iff]; exact ⟨e.1, ⟨heL, e.2⟩, he0⟩
      have hbot : (L ⊓ E₁) ⊓ N₁ = ⊥ := by
        rw [inf_right_comm, hLN, bot_inf_eq]
      exact hLE_ne (hE₁_mem.2 (L ⊓ E₁) inf_le_right hbot)
  have hE₁_le_range : E₁ ≤ LinearMap.range h := fun x hx => ⟨g ⟨x, hx⟩, hh_g ⟨x, hx⟩⟩
  have hrange_eq : LinearMap.range h = E₁ :=
    (hE₁_max.eq_of_le hrange_mem hE₁_le_range).symm
  have hsup_top : E₁ ⊔ C = ⊤ := by
    rw [eq_top_iff]
    intro m _
    have hmem : h (q m) ∈ E₁ := by rw [← hrange_eq]; exact ⟨q m, rfl⟩
    have heq : h (g ⟨h (q m), hmem⟩) = h (q m) := hh_g ⟨h (q m), hmem⟩
    have hqeq : g ⟨h (q m), hmem⟩ = q m := hh_inj heq
    have hdiff : m - h (q m) ∈ C := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change q (m - h (q m)) = 0
      rw [map_sub, sub_eq_zero]
      exact hqeq.symm
    have hdecomp : m = h (q m) + (m - h (q m)) := by abel
    rw [hdecomp]
    exact Submodule.add_mem_sup hmem hdiff
  have hcompl : IsCompl E₁ C := ⟨disjoint_iff.mpr hC_mem.2, codisjoint_iff.mpr hsup_top⟩
  rcases hind.2 E₁ C hcompl with hE₁0 | hC0
  · exact h1 (eq_bot_iff.mpr (hE₁0 ▸ hE₁_mem.1))
  · exact h2 (eq_bot_iff.mpr (hC0 ▸ hC_mem.1))

/-! ### Part 6: Question 1 — Localization at `q` and injectivity over `WeylLoc n q` -/

private lemma exists_prime_bijective_action {n : ℕ} (M : Type) [AddCommGroup M]
    [Module (WeylAlgebra n) M] (hinj : Module.Injective (WeylAlgebra n) M)
    (hind : IsIndecomposable (WeylAlgebra n) M) :
    ∃ q : PrimeSpectrum (PolyRing n),
      ∀ s : weylPrimeCompl n q, Function.Bijective (fun m : M => s.1 • m) := by
  have : Nontrivial M := hind.1
  let qI : Ideal (PolyRing n) :=
    { carrier := {f : PolyRing n | ∃ m : M, m ≠ 0 ∧ (polyToWeyl n f) • m = 0}
      zero_mem' := by
        obtain ⟨m, hm⟩ := exists_ne (0 : M)
        exact ⟨m, hm, by simp⟩
      add_mem' := by
        rintro f g ⟨m₁, hm₁, hfm₁⟩ ⟨m₂, hm₂, hgm₂⟩
        have h1ne : Submodule.span (WeylAlgebra n) {m₁} ≠ ⊥ := by
          rw [Submodule.ne_bot_iff]
          exact ⟨m₁, Submodule.subset_span (Set.mem_singleton m₁), hm₁⟩
        have h2ne : Submodule.span (WeylAlgebra n) {m₂} ≠ ⊥ := by
          rw [Submodule.ne_bot_iff]
          exact ⟨m₂, Submodule.subset_span (Set.mem_singleton m₂), hm₂⟩
        have hint := uniform_of_injective_indecomposable hinj hind h1ne h2ne
        rw [Submodule.ne_bot_iff] at hint
        rcases hint with ⟨u, ⟨hu1, hu2⟩, hu0⟩
        change u ∈ Submodule.span (WeylAlgebra n) {m₁} at hu1
        change u ∈ Submodule.span (WeylAlgebra n) {m₂} at hu2
        rw [Submodule.mem_span_singleton] at hu1 hu2
        rcases hu1 with ⟨P₁, rfl⟩
        rcases hu2 with ⟨P₂, hP₂⟩
        obtain ⟨d₁, Q₁, hQ₁⟩ := left_ore_pow P₁ f 1
        obtain ⟨d₂, Q₂, hQ₂⟩ := left_ore_pow P₂ g 1
        have hfu : (polyToWeyl n (f ^ d₁)) • (P₁ • m₁) = 0 := by
          rw [map_pow, ← mul_smul, hQ₁, pow_one, mul_smul, hfm₁, smul_zero]
        have hgu : (polyToWeyl n (g ^ d₂)) • (P₁ • m₁) = 0 := by
          rw [← hP₂, map_pow, ← mul_smul, hQ₂, pow_one, mul_smul, hgm₂, smul_zero]
        have hsum_kill : (polyToWeyl n ((f + g) ^ (d₁ + d₂))) • (P₁ • m₁) = 0 := by
          rw [add_pow, map_sum, Finset.sum_smul]
          apply Finset.sum_eq_zero
          intro i hi
          rw [Finset.mem_range] at hi
          by_cases hge : d₁ ≤ i
          · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
            have hfac : f ^ (d₁ + k) * g ^ (d₁ + d₂ - (d₁ + k)) * ((d₁ + d₂).choose (d₁ + k) : PolyRing n) =
                (f ^ k * g ^ (d₁ + d₂ - (d₁ + k)) * ((d₁ + d₂).choose (d₁ + k) : PolyRing n)) * f ^ d₁ := by
              rw [pow_add]; ring
            rw [hfac, map_mul, mul_smul, hfu, smul_zero]
          · have hge2 : d₂ ≤ d₁ + d₂ - i := by omega
            obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hge2
            have hfac : f ^ i * g ^ (d₁ + d₂ - i) * ((d₁ + d₂).choose i : PolyRing n) =
                (f ^ i * g ^ k * ((d₁ + d₂).choose i : PolyRing n)) * g ^ d₂ := by
              rw [hk, pow_add]; ring
            rw [hfac, map_mul, mul_smul, hgu, smul_zero]
        have hexk : ∃ k : ℕ, (polyToWeyl n ((f + g) ^ k)) • (P₁ • m₁) = 0 := ⟨d₁ + d₂, hsum_kill⟩
        classical
        let k := Nat.find hexk
        have hk0 : (polyToWeyl n ((f + g) ^ k)) • (P₁ • m₁) = 0 := Nat.find_spec hexk
        have hk_pos : 0 < k := by
          by_contra h0
          have hkzero : k = 0 := Nat.eq_zero_of_not_pos h0
          rw [hkzero, pow_zero, map_one, one_smul] at hk0
          exact hu0 hk0
        have hprev : (polyToWeyl n ((f + g) ^ (k - 1))) • (P₁ • m₁) ≠ 0 :=
          Nat.find_min hexk (Nat.sub_lt hk_pos zero_lt_one)
        refine ⟨(polyToWeyl n ((f + g) ^ (k - 1))) • (P₁ • m₁), hprev, ?_⟩
        rw [← mul_smul, ← map_mul, ← pow_succ', Nat.sub_add_cancel hk_pos]
        exact hk0
      smul_mem' := by
        rintro r f ⟨m, hm, hfm⟩
        refine ⟨m, hm, ?_⟩
        change (polyToWeyl n (r * f)) • m = 0
        rw [map_mul, mul_smul, hfm, smul_zero] }
  have hqI_prime : qI.IsPrime := by
    refine ⟨?_, ?_⟩
    · intro h1
      rw [Ideal.eq_top_iff_one] at h1
      rcases h1 with ⟨m, hm, h1m⟩
      simp at h1m
      exact hm h1m
    · rintro f g ⟨m, hm, hfgm⟩
      rw [map_mul, mul_smul] at hfgm
      by_cases hgm : (polyToWeyl n g) • m = 0
      · exact Or.inr ⟨m, hm, hgm⟩
      · exact Or.inl ⟨(polyToWeyl n g) • m, hgm, hfgm⟩
  refine ⟨⟨qI, hqI_prime⟩, ?_⟩
  rintro ⟨_, f, hf, rfl⟩
  refine ⟨?_, ?_⟩
  · intro m₁ m₂ h
    have hsub : (polyToWeyl n f) • (m₁ - m₂) = 0 := by rw [smul_sub, sub_eq_zero]; exact h
    by_contra hne
    exact hf ⟨m₁ - m₂, sub_ne_zero.mpr hne, hsub⟩
  · intro y
    have hf0 : f ≠ 0 := fun h0 => hf (h0 ▸ qI.zero_mem)
    exact exists_smul_eq_of_right_cancel hinj (fun P hP => weyl_mul_poly_eq_zero hf0 hP) y

private lemma question1_ore {n : ℕ} (M : Type) [AddCommGroup M] [Module (WeylAlgebra n) M]
    (hinj : Module.Injective (WeylAlgebra n) M) (hind : IsIndecomposable (WeylAlgebra n) M) :
    ∃ (q : PrimeSpectrum (PolyRing n))
      (instOre : Module (WeylOre n q) M),
      (∀ (a : WeylAlgebra n) (m : M),
        @SMul.smul _ _ instOre.toSMul (OreLocalization.numeratorHom a) m = a • m) ∧
      @Module.Injective (WeylOre n q) _ M _ instOre := by
  obtain ⟨q, hs_bij⟩ := exists_prime_bijective_action M hinj hind
  let actHom : WeylAlgebra n →+* AddMonoid.End M := Module.toAddMonoidEnd (WeylAlgebra n) M
  have hunit : ∀ s : weylPrimeCompl n q, IsUnit (actHom s.1) := by
    intro s
    have hbij : Function.Bijective (actHom s.1) := hs_bij s
    let e : M ≃+ M := AddEquiv.ofBijective (actHom s.1) hbij
    exact ⟨⟨actHom s.1, e.symm.toAddMonoidHom,
      by ext m; exact e.apply_symm_apply m,
      by ext m; exact e.symm_apply_apply m⟩, rfl⟩
  let fS : weylPrimeCompl n q →* (AddMonoid.End M)ˣ :=
    { toFun := fun s => (hunit s).unit
      map_one' := Units.ext (by rw [(hunit 1).unit_spec]; exact map_one actHom)
      map_mul' := fun s₁ s₂ => Units.ext (by
        rw [Units.val_mul, (hunit (s₁ * s₂)).unit_spec, (hunit s₁).unit_spec, (hunit s₂).unit_spec]
        exact map_mul actHom s₁.1 s₂.1) }
  have hfS : ∀ s : weylPrimeCompl n q, actHom s.1 = (fS s : AddMonoid.End M) :=
    fun s => ((hunit s).unit_spec).symm
  let locHom : WeylOre n q →+* AddMonoid.End M :=
    OreLocalization.universalHom actHom fS hfS
  let instOre : Module (WeylOre n q) M :=
    { smul := fun r m => locHom r m
      one_smul := fun m => by show (locHom 1) m = m; rw [map_one]; rfl
      mul_smul := fun r₁ r₂ m => by
        show (locHom (r₁ * r₂)) m = (locHom r₁) ((locHom r₂) m); rw [map_mul]; rfl
      smul_zero := fun r => (locHom r).map_zero
      smul_add := fun r x y => (locHom r).map_add x y
      add_smul := fun r₁ r₂ m => by
        show (locHom (r₁ + r₂)) m = (locHom r₁) m + (locHom r₂) m; rw [map_add]; rfl
      zero_smul := fun m => by show (locHom 0) m = 0; rw [map_zero]; rfl }
  have hcompat : ∀ (a : WeylAlgebra n) (m : M),
      @SMul.smul _ _ instOre.toSMul (OreLocalization.numeratorHom a) m = a • m := by
    intro a m
    change (locHom (OreLocalization.numeratorHom a)) m = a • m
    rw [OreLocalization.universalHom_commutes]
    rfl
  refine ⟨q, instOre, hcompat, ?_⟩
  let : Module (WeylOre n q) M := instOre
  refine ⟨fun {Q N} _ _ _ _ g hg f => ?_⟩
  let num : WeylAlgebra n →+* WeylOre n q := OreLocalization.numeratorRingHom
  let : Module (WeylAlgebra n) Q := Module.compHom Q num
  let : Module (WeylAlgebra n) N := Module.compHom N num
  let gA : Q →ₗ[WeylAlgebra n] N :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun a x => g.map_smul (num a) x }
  let fA : Q →ₗ[WeylAlgebra n] M :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun a x => by
        change f (num a • x) = a • f x
        rw [f.map_smul]
        exact hcompat a (f x) }
  obtain ⟨hA, hhA⟩ := hinj.out gA hg fA
  have hh_smul : ∀ (r : WeylOre n q) (x : N), hA (r • x) = r • hA x := by
    intro r
    induction r using OreLocalization.ind with
    | c a s =>
      intro x
      have hs_inj : Function.Injective (fun m : M => s.1 • m) := (hs_bij s).1
      have hmul1 : num s.1 * ((1 : WeylAlgebra n) /ₒ s) = 1 :=
        OreLocalization.mul_inv s 1
      have hinv : ∀ y : N,
          hA (((1 : WeylAlgebra n) /ₒ s) • y) = ((1 : WeylAlgebra n) /ₒ s) • hA y := by
        intro y
        apply hs_inj
        dsimp only
        have h1 : s.1 • hA (((1 : WeylAlgebra n) /ₒ s) • y) =
            hA (num s.1 • (((1 : WeylAlgebra n) /ₒ s) • y)) :=
          (hA.map_smul s.1 _).symm
        rw [h1, ← mul_smul, hmul1, one_smul]
        have h2 : s.1 • (((1 : WeylAlgebra n) /ₒ s) • hA y) =
            num s.1 • (((1 : WeylAlgebra n) /ₒ s) • hA y) :=
          (hcompat s.1 _).symm
        rw [h2, ← mul_smul, hmul1, one_smul]
      have hdecomp : a /ₒ s = ((1 : WeylAlgebra n) /ₒ s) * num a := by
        change a /ₒ s = ((1 : WeylAlgebra n) /ₒ s) * (a /ₒ 1)
        rw [OreLocalization.mul_div_one, one_mul]
      rw [hdecomp, mul_smul, mul_smul, hinv]
      have hma : hA (num a • x) = a • hA x := hA.map_smul a x
      rw [hma, ← hcompat a (hA x)]
      rfl
  let h : N →ₗ[WeylOre n q] M :=
    { toFun := hA
      map_add' := hA.map_add
      map_smul' := hh_smul }
  refine ⟨h, fun x => hhA x⟩

private lemma question1 {n : ℕ} (M : Type) [AddCommGroup M] [Module (WeylAlgebra n) M]
    (hinj : Module.Injective (WeylAlgebra n) M) (hind : IsIndecomposable (WeylAlgebra n) M) :
    ∃ (q : PrimeSpectrum (PolyRing n))
      (instMod : Module (WeylLoc n q) M),
      (∀ (a : WeylAlgebra n) (m : M),
        @SMul.smul _ _ instMod.toSMul (weylToLoc n q a) m = a • m) ∧
      @Module.Injective (WeylLoc n q) _ M _ instMod := by
  obtain ⟨q, instOre, hcompat_ore, hinj_ore⟩ := question1_ore M hinj hind
  obtain ⟨e, he_comm⟩ := exists_ore_equiv_weylLoc n q
  let : Module (WeylOre n q) M := instOre
  let instMod : Module (WeylLoc n q) M := Module.compHom M e.symm.toRingHom
  have hcompat : ∀ (a : WeylAlgebra n) (m : M),
      @SMul.smul _ _ instMod.toSMul (weylToLoc n q a) m = a • m := by
    intro a m
    change (e.symm (weylToLoc n q a)) • m = a • m
    rw [← he_comm a, e.symm_apply_apply]
    exact hcompat_ore a m
  refine ⟨q, instMod, hcompat, ?_⟩
  let : Module (WeylLoc n q) M := instMod
  refine ⟨fun {Q N} _ _ _ _ g hg f => ?_⟩
  let : Module (WeylOre n q) Q := Module.compHom Q e.toRingHom
  let : Module (WeylOre n q) N := Module.compHom N e.toRingHom
  let gO : Q →ₗ[WeylOre n q] N :=
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun r x => g.map_smul (e r) x }
  let fO : Q →ₗ[WeylOre n q] M :=
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun r x => by
        change f (e r • x) = r • f x
        rw [f.map_smul]
        change (e.symm (e r)) • f x = r • f x
        rw [e.symm_apply_apply] }
  obtain ⟨hO, hhO⟩ := hinj_ore.out gO hg fO
  let h : N →ₗ[WeylLoc n q] M :=
    { toFun := hO
      map_add' := hO.map_add
      map_smul' := fun r x => by
        have h1 := hO.map_smul (e.symm r) x
        change hO (e (e.symm r) • x) = (e.symm r) • hO x at h1
        rw [e.apply_symm_apply] at h1
        exact h1 }
  exact ⟨h, fun x => hhO x⟩

/-! ### Part 7: Question 2 — Support of `M` over `R` is `Spec(R)` (irreducible and closed) -/

/-- Annihilator ideal of an element in a module over `R`. -/
private def annIdeal {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (m : M) : Ideal R where
  carrier := {r : R | r • m = 0}
  zero_mem' := zero_smul R m
  add_mem' ha hb := by simp only [Set.mem_ofPred_eq, add_smul]; rw [ha, hb, add_zero]
  smul_mem' c r hr := by simp only [Set.mem_ofPred_eq, smul_eq_mul, mul_smul]; rw [hr, smul_zero]

/-- Any nontrivial module over a Noetherian ring has an associated prime. -/
private lemma exists_associated_prime {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Nontrivial M] :
    ∃ p : Ideal R, p.IsPrime ∧ ∃ u : M, u ≠ 0 ∧ annIdeal (R := R) u = p := by
  let S : Set (Ideal R) := {I | ∃ u : M, u ≠ 0 ∧ annIdeal (R := R) u = I}
  have hSne : S.Nonempty := by
    obtain ⟨u, hu⟩ := exists_ne (0 : M)
    exact ⟨annIdeal (R := R) u, u, hu, rfl⟩
  obtain ⟨p, ⟨u, hu, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstance : IsNoetherian R R) S hSne
  refine ⟨annIdeal (R := R) u, ⟨?_, ?_⟩, u, hu, rfl⟩
  · intro htop
    rw [Ideal.eq_top_iff_one] at htop
    exact hu (by simpa [annIdeal] using htop)
  · intro a b hab
    by_cases hb : b ∈ annIdeal (R := R) u
    · exact Or.inr hb
    · left
      have hle : annIdeal (R := R) u ≤ annIdeal (R := R) (b • u) := fun r hr => by
        change r • (b • u) = 0
        rw [smul_comm, hr, smul_zero]
      have heq : annIdeal (R := R) u = annIdeal (R := R) (b • u) :=
        (lt_or_eq_of_le hle).resolve_left (hmax _ ⟨b • u, hb, rfl⟩)
      rw [heq]
      change a • (b • u) = 0
      rw [← mul_smul]
      exact hab

/-- Given a minimal associated prime `p` of `M`, every element `v ∈ M` is killed by some `s * f^k`
with `s ∉ p` and `k ≥ 1` whenever `f ∈ p`. -/
private lemma exists_kill_pow_of_min_ass {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M]
    {p : Ideal R} (hp_prime : p.IsPrime)
    (hp_min : ∀ p' : Ideal R, (p'.IsPrime ∧ ∃ u : M, u ≠ 0 ∧ annIdeal (R := R) u = p') →
      p' ≤ p → p' = p)
    {f : R} (hfp : f ∈ p) (v : M) :
    ∃ k : ℕ, 0 < k ∧ ∃ s : R, s ∉ p ∧ (s * f ^ k) • v = 0 := by
  by_contra hno
  push Not at hno
  let T : Submonoid R :=
    { carrier := {t : R | ∃ s : R, s ∉ p ∧ ∃ k : ℕ, t = s * f ^ k}
      one_mem' := ⟨1, p.primeCompl.one_mem, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨s₁, hs₁, k₁, rfl⟩ ⟨s₂, hs₂, k₂, rfl⟩
        exact ⟨s₁ * s₂, hp_prime.mul_notMem hs₁ hs₂, k₁ + k₂, by ring⟩ }
  have hTv_ne : ∀ t ∈ T, t • v ≠ 0 := by
    rintro t ⟨s, hs, k, rfl⟩
    by_cases hk : k = 0
    · subst hk; intro h0
      apply hno 1 zero_lt_one s hs
      rw [pow_one, mul_comm s f, mul_smul]
      simpa [pow_zero, mul_one] using congrArg (f • ·) h0
    · exact hno k (Nat.pos_of_ne_zero hk) s hs
  let LocM := LocalizedModule T M
  let vLoc : LocM := LocalizedModule.mk v 1
  have hvLoc_ne : vLoc ≠ 0 := by
    intro h0
    change LocalizedModule.mk v 1 = 0 at h0
    rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at h0
    rcases h0 with ⟨t, ht⟩
    simp only [one_smul, smul_zero] at ht
    exact hTv_ne t.1 t.2 ht
  have : Nontrivial LocM := ⟨⟨vLoc, 0, hvLoc_ne⟩⟩
  obtain ⟨p', hp'_prime, m, hm0, hann_m⟩ := exists_associated_prime (R := R) (M := LocM)
  obtain ⟨w, t₀, rfl⟩ : ∃ w t₀, LocalizedModule.mk w t₀ = m :=
    LocalizedModule.induction_on (fun w t₀ => ⟨w, t₀, rfl⟩) m
  have hp'_disj_T : ∀ t ∈ T, t ∉ p' := by
    intro t ht hmem
    apply hm0
    rw [← hann_m] at hmem
    change t • LocalizedModule.mk w t₀ = 0 at hmem
    rw [LocalizedModule.smul'_mk, ← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at hmem
    rcases hmem with ⟨t₁, ht₁⟩
    simp only [one_smul, smul_zero] at ht₁
    rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
    refine ⟨t₁ * ⟨t, ht⟩, ?_⟩
    simp only [one_smul, smul_zero, Submonoid.mk_smul, mul_smul]
    exact ht₁
  have hp'_le_p : p' ≤ p := by
    intro r hr
    by_contra hrp
    exact hp'_disj_T r ⟨r, hrp, 0, by simp⟩ hr
  have hf_not_p' : f ∉ p' :=
    hp'_disj_T f ⟨1, p.primeCompl.one_mem, 1, by simp⟩
  have hp'_ne_p : p' ≠ p := fun h => hf_not_p' (h ▸ hfp)
  have hp'_in_Ass : p'.IsPrime ∧ ∃ u : M, u ≠ 0 ∧ annIdeal (R := R) u = p' := by
    refine ⟨hp'_prime, ?_⟩
    obtain ⟨G, hG⟩ := IsNoetherian.noetherian p'
    have hex_t : ∀ g ∈ G, ∃ t : T, (t.1 * g) • w = 0 := by
      intro g hg
      have hgp : g ∈ annIdeal (R := R) (LocalizedModule.mk w t₀) := by
        rw [hann_m, ← hG]; exact Submodule.subset_span hg
      change g • LocalizedModule.mk w t₀ = 0 at hgp
      rw [LocalizedModule.smul'_mk, ← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at hgp
      rcases hgp with ⟨t, ht⟩
      simp only [one_smul, smul_zero] at ht
      exact ⟨t, by simpa [Submonoid.smul_def, mul_smul] using ht⟩
    choose tG htG using hex_t
    let tProd : T := ∏ g ∈ G.attach, tG g.1 g.2
    refine ⟨tProd.1 • w, ?_, ?_⟩
    · intro h0
      have hmzero : LocalizedModule.mk w t₀ = 0 := by
        rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
        exact ⟨tProd, by simpa [Submonoid.smul_def] using h0⟩
      exact hm0 hmzero
    · apply le_antisymm
      · intro r hr
        rw [← hann_m]
        change r • LocalizedModule.mk w t₀ = 0
        rw [LocalizedModule.smul'_mk, ← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
        refine ⟨tProd, ?_⟩
        simp only [one_smul, smul_zero]
        change r • (tProd.1 • w) = 0 at hr
        rwa [smul_comm] at hr
      · rw [← hG, Ideal.span_le]
        intro g hg
        change g • (tProd.1 • w) = 0
        have hdvd : (tG g hg).1 ∣ tProd.1 := by
          have hmem : (⟨g, hg⟩ : {x // x ∈ G}) ∈ G.attach := Finset.mem_attach G ⟨g, hg⟩
          have hsub := Finset.dvd_prod_of_mem (fun x : {x // x ∈ G} => (tG x.1 x.2).1) hmem
          simpa [tProd, Submonoid.coe_finsetProd] using hsub
        rcases hdvd with ⟨qProd, hqProd⟩
        rw [← mul_smul, hqProd]
        have hre : g * ((tG g hg).1 * qProd) = qProd * ((tG g hg).1 * g) := by ring
        rw [hre, mul_smul, htG g hg, smul_zero]
  exact hp'_ne_p (hp_min p' hp'_in_Ass hp'_le_p)

private lemma question2 {n : ℕ} (M : Type) [AddCommGroup M] [Module (WeylAlgebra n) M]
    (hinj : Module.Injective (WeylAlgebra n) M) (hnt : Nontrivial M) :
    letI : Module (PolyRing n) M := Module.compHom M (polyToWeyl n)
    IsIrreducible (Module.support (PolyRing n) M) ∧ IsClosed (Module.support (PolyRing n) M) := by
  let : Module (PolyRing n) M := Module.compHom M (polyToWeyl n)
  let R := PolyRing n
  let AssM : Set (Ideal R) := {p | p.IsPrime ∧ ∃ u : M, u ≠ 0 ∧ annIdeal (R := R) u = p}
  have hAss_ne : AssM.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := exists_associated_prime (R := R) (M := M)
    exact ⟨p₀, hp₀⟩
  have hex_ht : ∃ k : ℕ, ∃ p ∈ AssM, p.height = (k : ℕ∞) := by
    rcases hAss_ne with ⟨p₀, hp₀⟩
    have : p₀.IsPrime := hp₀.1
    have hne_top : p₀.height ≠ ⊤ := Ideal.height_ne_top_of_isPrime
    exact ⟨p₀.height.toNat, p₀, hp₀, (ENat.natCast_toNat hne_top).symm⟩
  classical
  let kmin := Nat.find hex_ht
  obtain ⟨p, hp_mem, hp_ht⟩ := Nat.find_spec hex_ht
  have : p.IsPrime := hp_mem.1
  have hp_min : ∀ p' ∈ AssM, p' ≤ p → p' = p := by
    intro p' hp' hle
    by_contra hne
    have hlt : p' < p := lt_of_le_of_ne hle hne
    have : p'.IsPrime := hp'.1
    have hht_lt : p'.height < p.height := Ideal.height_strict_mono_of_isPrime_of_isPrime hlt
    have hne_top' : p'.height ≠ ⊤ := Ideal.height_ne_top_of_isPrime
    have hk_lt : p'.height.toNat < kmin := by
      rw [hp_ht] at hht_lt
      rw [← ENat.natCast_toNat hne_top'] at hht_lt
      exact_mod_cast hht_lt
    exact Nat.find_min hex_ht hk_lt ⟨p', hp', (ENat.natCast_toNat hne_top').symm⟩
  have hp_bot : p = ⊥ := by
    by_contra hp_ne
    have hex_deg : ∃ d : ℕ, ∃ f ∈ p, f ≠ 0 ∧ f.totalDegree = d := by
      have hne_bot : ∃ f ∈ p, f ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hp_ne (eq_bot_iff.mpr fun f hf => by simp [hall f hf])
      rcases hne_bot with ⟨f, hf, hf0⟩
      exact ⟨f.totalDegree, f, hf, hf0, rfl⟩
    obtain ⟨f, hfp, hf0, hf_deg⟩ := Nat.find_spec hex_deg
    have hf_deg_pos : 0 < f.totalDegree := by
      by_contra h0
      have hd0 : f.totalDegree = 0 := Nat.eq_zero_of_not_pos h0
      have hfC : f = MvPolynomial.C (MvPolynomial.coeff 0 f) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd0
      have hc0 : MvPolynomial.coeff 0 f ≠ 0 := fun h => hf0 (by rw [hfC, h, map_zero])
      have h1p : (1 : R) ∈ p := by
        have hmul : MvPolynomial.C (MvPolynomial.coeff 0 f)⁻¹ * f = 1 := by
          conv_lhs => rhs; rw [hfC]
          rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
        rw [← hmul]
        exact p.mul_mem_left _ hfp
      exact hp_mem.1.ne_top (Ideal.eq_top_of_isUnit_mem p h1p isUnit_one)
    have hex_i : ∃ i : Fin n, MvPolynomial.pderiv i f ≠ 0 := by
      have hex_supp : ∃ β ∈ f.support, β ≠ 0 := by
        by_contra hall
        push Not at hall
        have hd0 : f.totalDegree = 0 := by
          rw [MvPolynomial.totalDegree]
          change (f.support.sup fun s : Fin n →₀ ℕ => s.sum fun _ e => e) = ⊥
          rw [Finset.sup_eq_bot_iff]
          intro β hβ
          simp [hall β hβ]
        omega
      rcases hex_supp with ⟨β, hβ, hβ0⟩
      have hex_coord : ∃ i : Fin n, β i ≠ 0 := by
        by_contra hall; push Not at hall
        exact hβ0 (Finsupp.ext hall)
      rcases hex_coord with ⟨i, hi⟩
      refine ⟨i, fun hpd0 => ?_⟩
      have hcoeff := congrArg (MvPolynomial.coeff (β - Finsupp.single i 1)) hpd0
      rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero] at hcoeff
      have hadd : β - Finsupp.single i (1 : ℕ) + Finsupp.single i (1 : ℕ) = β := by
        ext j
        by_cases hj : j = i
        · subst hj; simp; omega
        · simp [Finsupp.single_eq_of_ne hj]
      have hci : (((β - Finsupp.single i (1 : ℕ)) i : ℕ) : ℂ) + 1 = ((β i : ℕ) : ℂ) := by
        norm_cast; simp; omega
      rw [hadd, hci] at hcoeff
      have hne1 : MvPolynomial.coeff β f ≠ 0 := MvPolynomial.mem_support_iff.mp hβ
      have hne2 : ((β i : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hi
      exact mul_ne_zero hne1 hne2 hcoeff
    rcases hex_i with ⟨i, hpdi_ne⟩
    have hpdi_deg : (MvPolynomial.pderiv i f).totalDegree < f.totalDegree := by
      rw [MvPolynomial.totalDegree]
      apply Finset.sup_lt_iff hf_deg_pos |>.mpr
      intro γ hγ
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hγ
      have hne : MvPolynomial.coeff (γ + Finsupp.single i 1) f ≠ 0 :=
        left_ne_zero_of_mul hγ
      have hmem : γ + Finsupp.single i 1 ∈ f.support := MvPolynomial.mem_support_iff.mpr hne
      have hle : (γ + Finsupp.single i 1).sum (fun _ e => e) ≤ f.totalDegree :=
        Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hmem
      have hsum : (γ + Finsupp.single i 1).sum (fun _ e => e) = γ.sum (fun _ e => e) + 1 := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
      omega
    have hpdi_not_p : MvPolynomial.pderiv i f ∉ p := fun hmem =>
      Nat.find_min hex_deg (hf_deg ▸ hpdi_deg) ⟨MvPolynomial.pderiv i f, hmem, hpdi_ne, rfl⟩
    rcases hp_mem.2 with ⟨u, hu0, hann_u⟩
    obtain ⟨v, hv⟩ := exists_smul_eq_of_right_cancel hinj (fun P hP => weyl_mul_deriv_eq_zero i hP) u
    have hex_kill : ∃ k : ℕ, 0 < k ∧ ∃ s : R, s ∉ p ∧ (s * f ^ k) • v = 0 :=
      exists_kill_pow_of_min_ass hp_mem.1 hp_min hfp v
    let k0 := Nat.find hex_kill
    obtain ⟨hk0_pos, s, hs_not_p, hsfv⟩ := Nat.find_spec hex_kill
    have hdiff : ((MvPolynomial.pderiv i s * f ^ k0 +
        (k0 : R) * s * MvPolynomial.pderiv i f * f ^ (k0 - 1)) • v) +
        (s * f ^ k0) • u = 0 := by
      have h0 : weylDeriv i • ((polyToWeyl n (s * f ^ k0)) • v) = 0 := by
        change weylDeriv i • ((s * f ^ k0) • v) = 0
        rw [hsfv, smul_zero]
      rw [← mul_smul, weylDeriv_mul_poly, add_smul, mul_smul, hv, MvPolynomial.pderiv_mul,
          MvPolynomial.pderiv_pow] at h0
      have hEq : MvPolynomial.pderiv i s * f ^ k0 + s * ((k0 : R) * f ^ (k0 - 1) * MvPolynomial.pderiv i f) =
          MvPolynomial.pderiv i s * f ^ k0 + (k0 : R) * s * MvPolynomial.pderiv i f * f ^ (k0 - 1) := by
        ring
      rw [hEq, add_comm] at h0
      exact h0
    have hmul_s := congrArg (s • ·) hdiff
    rw [smul_zero, smul_add, add_smul, smul_add] at hmul_s
    have hterm1 : s • ((MvPolynomial.pderiv i s * f ^ k0) • v) = 0 := by
      rw [← mul_smul]
      have hre : s * (MvPolynomial.pderiv i s * f ^ k0) = MvPolynomial.pderiv i s * (s * f ^ k0) := by ring
      rw [hre, mul_smul, hsfv, smul_zero]
    have hterm3 : s • ((s * f ^ k0) • u) = 0 := by
      have hfu : f • u = 0 := by rw [← hann_u] at hfp; exact hfp
      rw [← mul_smul]
      have hre : s * (s * f ^ k0) = (s * s * f ^ (k0 - 1)) * f := by
        rw [mul_assoc, mul_assoc, ← pow_succ, Nat.sub_add_cancel hk0_pos]
      rw [hre, mul_smul, hfu, smul_zero]
    rw [hterm1, zero_add, hterm3, add_zero, ← mul_smul] at hmul_s
    have hk0_ne : ((k0 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hk0_pos
    have hcancel : ((s * s * MvPolynomial.pderiv i f) * f ^ (k0 - 1)) • v = 0 := by
      have hscale : (MvPolynomial.C ((k0 : ℕ) : ℂ)⁻¹ : R) •
          ((s * ((k0 : R) * s * MvPolynomial.pderiv i f * f ^ (k0 - 1))) • v) = 0 := by
        rw [hmul_s, smul_zero]
      rw [← mul_smul] at hscale
      have hsimp : MvPolynomial.C ((k0 : ℕ) : ℂ)⁻¹ *
          (s * ((k0 : R) * s * MvPolynomial.pderiv i f * f ^ (k0 - 1))) =
          (s * s * MvPolynomial.pderiv i f) * f ^ (k0 - 1) := by
        have hkC : (k0 : R) = MvPolynomial.C ((k0 : ℕ) : ℂ) := by simp
        rw [hkC]
        calc MvPolynomial.C ((k0 : ℕ) : ℂ)⁻¹ *
              (s * (MvPolynomial.C ((k0 : ℕ) : ℂ) * s * MvPolynomial.pderiv i f * f ^ (k0 - 1)))
            = (MvPolynomial.C ((k0 : ℕ) : ℂ)⁻¹ * MvPolynomial.C ((k0 : ℕ) : ℂ)) *
              ((s * s * MvPolynomial.pderiv i f) * f ^ (k0 - 1)) := by ring
          _ = 1 * ((s * s * MvPolynomial.pderiv i f) * f ^ (k0 - 1)) := by
              rw [← map_mul, inv_mul_cancel₀ hk0_ne, map_one]
          _ = _ := one_mul _
      rwa [hsimp] at hscale
    let s' : R := s * s * MvPolynomial.pderiv i f
    have hs'_not_p : s' ∉ p :=
      hp_mem.1.mul_notMem (hp_mem.1.mul_notMem hs_not_p hs_not_p) hpdi_not_p
    by_cases hk1 : k0 = 1
    · rw [hk1, Nat.sub_self, pow_zero, mul_one] at hcancel
      have hdiff2 : (MvPolynomial.pderiv i s') • v + s' • u = 0 := by
        have h0 : weylDeriv i • ((polyToWeyl n s') • v) = 0 := by
          change weylDeriv i • (s' • v) = 0
          rw [hcancel, smul_zero]
        rw [← mul_smul, weylDeriv_mul_poly, add_smul, mul_smul, hv, add_comm] at h0
        exact h0
      have hmul2 := congrArg (s' • ·) hdiff2
      rw [smul_zero, smul_add] at hmul2
      have ht1 : s' • ((MvPolynomial.pderiv i s') • v) = 0 := by
        rw [← mul_smul, mul_comm s' _, mul_smul, hcancel, smul_zero]
      rw [ht1, zero_add, ← mul_smul] at hmul2
      have hs'2_in_p : s' * s' ∈ p := by rw [← hann_u]; exact hmul2
      exact hp_mem.1.mul_notMem hs'_not_p hs'_not_p hs'2_in_p
    · exact Nat.find_min hex_kill (Nat.sub_lt hk0_pos zero_lt_one)
        ⟨by omega, s', hs'_not_p, hcancel⟩
  have hsupp_univ : Module.support R M = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro q
    rcases hp_mem.2 with ⟨u, _, hann_u⟩
    rw [hp_bot] at hann_u
    rw [Module.mem_support_iff]
    refine ⟨⟨LocalizedModule.mk u 1, 0, fun h0 => ?_⟩⟩
    rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at h0
    rcases h0 with ⟨t, ht⟩
    simp only [one_smul, smul_zero] at ht
    have ht_in_bot : t.1 ∈ (⊥ : Ideal R) := by rw [← hann_u]; exact ht
    rw [Ideal.mem_bot] at ht_in_bot
    exact t.2 (ht_in_bot ▸ q.asIdeal.zero_mem)
  rw [hsupp_univ]
  exact ⟨IrreducibleSpace.isIrreducible_univ (PrimeSpectrum R), isClosed_univ⟩

private theorem main_proof : type_of% @OMA.S_mo_449784.main := by
  intro n M _ _ hinj hind
  exact ⟨question1 M hinj hind, question2 M hinj hind.1⟩

end OMA.P_mo_449784

theorem OMA.solution : type_of% @OMA.S_mo_449784.main :=
  OMA.P_mo_449784.main_proof
