import OMAStatements.S_mo_12420

-- Problem: Asymptotic non-distortion of the separable Hilbert space
-- Upstream: formal-conjectures statements/mo-12420.lean:0 (declaration OMA.S_mo_12420.main)
-- Credit: @bdilouya

/- We disprove the first claim for every proposed constant.
   Two precedents of Odell and Schlumprecht are especially relevant.
   On impossible extensions of Krivine's theorem (arXiv:math/9308205,
   section 1) uses a square sum of successive restriction estimates and
   studies the resulting profiles. The distortion problem (Acta Math.
   173, 1994, section 3) uses entropy, positive factors and averages.
   Compare also Schlumprecht (arXiv:math/9201225, Theorem 3) and Causey
   (arXiv:1502.05753, Lemma 7.3). Halbeisen and Odell (arXiv:math/0110146)
   use iterated limits for arrays of profiles in 3.7.8 and pose related
   questions in 5.2.6. See also Beanland, Causey and Motakis, arXiv:1408.5065,
   Problem 3.

   Here a finite selection of two windows per profile lets us fix all block
   counts before choosing any supports. We compare one product packet with
   a mixture of packets on a single first-order Schreier set.
-/

section
open Finset
noncomputable section
namespace Dodos

def Ordered {n : ℕ} (E : Fin n → Finset ℕ) : Prop :=
  ∀ i j, i < j → ∀ a ∈ E i, ∀ b ∈ E j, a < b

def Lives (x : ℕ → ℝ) (S : Finset ℕ) : Prop :=
  ∀ a, a ∉ S → x a = 0

structure BallData (w : ℕ → ℝ) (k : ℕ → ℕ) where
  A : Set (ℕ → ℝ)
  P : (ℕ → ℝ) → ℕ → ℝ
  closed : IsClosed A
  convex : Convex ℝ A
  bounds : ∀ u ∈ A, ∀ i, 0 ≤ u i ∧ u i ≤ 1
  pos : ∀ S : Finset ℕ, ∃ u ∈ A, ∀ i ∈ S, 0 < u i
  down : ∀ u ∈ A, ∀ v : ℕ → ℝ, (∀ i, 0 ≤ v i ∧ v i ≤ u i) → v ∈ A
  budget : ∀ u ∈ A, ∀ N, ∑ j ∈ range N, (P u j)^2 ≤ 1
  split : ∀ j, ∀ {n : ℕ}, n ≤ k j → ∀ E : Fin n → Finset ℕ, Ordered E →
    ∀ x ∈ A, ∃ r : Fin n → ℝ, (∀ i, 0 ≤ r i) ∧ w j * (∑ i, r i) ≤ 1 ∧
      ∀ i, ∃ y ∈ A, ∀ a ∈ E i, x a ≤ r i * y a
  avg : ∀ j, ∀ {n : ℕ}, 0 < n → k j ≤ n → ∀ E : Fin n → Finset ℕ, Ordered E →
    ∀ x : Fin n → ℕ → ℝ, (∀ i, x i ∈ A) → (∀ i, Lives (x i) (E i)) →
    |P (fun a => (∑ i, x i a) / (n:ℝ)) j| ≤ 2 * w j
  assemble : ∀ {n : ℕ}, ∀ x : Fin n → ℕ → ℝ, (∀ i, x i ∈ A) →
    ∀ L : ℝ, 0 < L → (∀ a, (∑ i, x i a) ≤ L) →
    (∀ N, (∑ j ∈ range N, (∑ i, P (x i) j)^2) ≤ L^2) →
    (fun a => (∑ i, x i a) / L) ∈ A

end Dodos
end
end

section
open Finset
noncomputable section
namespace Dodos
namespace Gauges

abbrev V := ℕ → ℝ

def cut (S : Finset ℕ) (x : V) : V := fun i => if i ∈ S then x i else 0

lemma cut_le {x : V} (hx : ∀ i, 0 ≤ x i) (S : Finset ℕ) :
    cut S x ≤ x := by
  intro i
  simp only [cut]
  split
  · exact le_rfl
  · exact hx _

lemma cut_nonneg {x : V} (hx : ∀ i, 0 ≤ x i) (S : Finset ℕ) (a : ℕ) :
    0 ≤ cut S x a := by
  unfold cut
  split
  · exact hx _
  · exact le_rfl

/-- A row of successive tests. Its number of pieces may be smaller than the arity. -/
structure Row (m : ℕ) where
  n : ℕ
  le : n ≤ m
  E : Fin n → Finset ℕ
  ord : Ordered E
  f : Fin n → V → ℝ

def Row.eval {m : ℕ} (r : Row m) (x : V) : ℝ :=
  ∑ i, r.f i (cut (r.E i) x)

def mix {k : ℕ → ℕ} (w : V) (N : ℕ) (a : V) (r : ∀ j, Row (k j)) (x : V) : ℝ :=
  ∑ j ∈ range N, a j * (w j * (r j).eval x)

/-- Linear tests built in finitely many stages. At a node the independent
branching rows are combined with square-summable coefficients of norm at most one. -/
inductive Test (w : V) (k : ℕ → ℕ) : (V → ℝ) → Prop
  | zero : Test w k (fun _ => 0)
  | leaf (i : ℕ) : Test w k (fun x => x i)
  | branch (N : ℕ) (a : V) (ha : ∀ j, 0 ≤ a j)
      (ha2 : ∑ j ∈ range N, (a j)^2 ≤ 1) (r : ∀ j, Row (k j))
      (hr : ∀ j i, Test w k ((r j).f i)) : Test w k (mix w N a r)

variable {w : V} {k : ℕ → ℕ} {f : V → ℝ}

lemma Test.cont (h : Test w k f) : Continuous f := by
  induction h with
  | zero => exact continuous_const
  | leaf i => exact continuous_apply _
  | branch N a _ _ r _ ih =>
    unfold mix Row.eval
    refine continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_const.mul ?_)
    refine continuous_finsetSum _ fun i _ => (ih j i).comp (continuous_pi fun t => ?_)
    by_cases ht : t ∈ (r j).E i
    · simpa only [cut, if_pos ht] using (continuous_apply t : Continuous fun x : V => x t)
    · simp only [cut, if_neg ht]
      exact continuous_const

lemma Test.mono (hw : ∀ j, 0 < w j) (h : Test w k f) : Monotone f := by
  induction h with
  | zero => exact monotone_const
  | leaf i => exact fun _ _ hxy => hxy i
  | branch N a ha _ r _ ih =>
    intro x y hxy
    apply sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_left _ (ha _)
    apply mul_le_mul_of_nonneg_left _ (hw _).le
    apply sum_le_sum
    intro i _
    apply ih j i
    intro t
    unfold cut
    split
    · exact hxy t
    · exact le_rfl

lemma Test.scale (h : Test w k f) (c : ℝ) (x : V) :
    f (fun i => c * x i) = c * f x := by
  induction h generalizing x with
  | zero => simp
  | leaf i => rfl
  | branch N a _ _ r _ ih =>
    have hm (S : Finset ℕ) : cut S (fun i => c * x i) = fun i => c * cut S x i := by
      ext i
      simp [cut]
    unfold mix Row.eval
    simp_rw [hm, ih]
    simp only [← mul_sum]
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring

lemma Test.add (h : Test w k f) (x y : V) :
    f (fun i => x i + y i) = f x + f y := by
  induction h generalizing x y with
  | zero => simp
  | leaf i => rfl
  | branch N a _ _ r _ ih =>
    have hm (S : Finset ℕ) :
        cut S (fun i => x i + y i) = fun i => cut S x i + cut S y i := by
      ext i
      simp [cut, ite_add_ite]
    unfold mix Row.eval
    simp only [hm, ih, sum_add_distrib, mul_add]

lemma Test.at_zero (h : Test w k f) : f (fun _ => 0) = 0 := by
  simpa using h.scale 0 (fun _ => 0)

lemma Test.fin_sum (h : Test w k f) {n : ℕ} (x : Fin n → V) :
    f (fun a => ∑ i, x i a) = ∑ i, f (x i) := by
  suffices ∀ S : Finset (Fin n), f (fun a => ∑ i ∈ S, x i a) = ∑ i ∈ S, f (x i) from
    this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using h.at_zero
  | @insert i S hi ih =>
    simp_rw [sum_insert hi, h.add, ih]

def ball (w : V) (k : ℕ → ℕ) : Set V :=
  {x | (∀ i, 0 ≤ x i) ∧ ∀ f, Test w k f → f x ≤ 1}

lemma ball_closed : IsClosed (ball w k) := by
  simp only [ball, Set.ofPred_and, Set.ofPred_forall]
  exact (isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))).inter
    (isClosed_iInter fun _ => isClosed_iInter fun hf => isClosed_le hf.cont continuous_const)

lemma ball_convex : Convex ℝ (ball w k) := by
  intro x hx y hy a b ha hb hab
  constructor
  · exact fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  intro f hf
  change f (fun i => a * x i + b * y i) ≤ 1
  rw [hf.add, hf.scale, hf.scale]
  nlinarith [hx.2 f hf, hy.2 f hf]

lemma down (hw : ∀ j, 0 < w j) (u : V) (hu : u ∈ ball w k) (v : V)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ u i) : v ∈ ball w k :=
  ⟨fun i => (hv i).1, fun f hf => (hf.mono hw (fun i => (hv i).2)).trans (hu.2 f hf)⟩

lemma dot_le (N : ℕ) (a b : V) {L : ℝ} (hL : 0 ≤ L)
    (ha : ∑ j ∈ range N, (a j)^2 ≤ 1) (hb : ∑ j ∈ range N, (b j)^2 ≤ L^2) :
    ∑ j ∈ range N, a j * b j ≤ L := by
  have h := (sum_mul_sq_le_sq_mul_sq (range N) a b).trans
    (mul_le_mul ha hb (sum_nonneg fun _ _ => sq_nonneg _) zero_le_one)
  rw [one_mul] at h
  exact le_of_sq_le_sq h hL

lemma submass {n : ℕ} {E : Fin n → Finset ℕ} (he : Ordered E)
    (x : V) (hx : ∀ i, 0 ≤ x i) (S : Finset ℕ) :
    ∑ i, (∑ t ∈ S ∩ E i, x t) ≤ ∑ t ∈ S, x t := by
  have hd : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (fun i => S ∩ E i) := by
    intro i _ j _ hij
    refine disjoint_left.mpr fun t hit hjt => ?_
    have h₁ := (mem_inter.mp hit).2
    have h₂ := (mem_inter.mp hjt).2
    rcases lt_or_gt_of_ne hij with h|h
    · exact lt_irrefl _ (he i j h t h₁ t h₂)
    · exact lt_irrefl _ (he j i h t h₂ t h₁)
  rw [← sum_biUnion hd]
  apply sum_le_sum_of_subset_of_nonneg _ (fun t _ _ => hx t)
  intro t ht
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp ht
  exact (mem_inter.mp hi).1

lemma Test.bound (hw : ∀ j, 0 < w j)
    (hw2 : ∀ N, ∑ j ∈ range N, (w j)^2 ≤ 1)
    (h : Test w k f) (x : V) (hx : ∀ i, 0 ≤ x i) (S : Finset ℕ)
    (hS : Lives x S) : f x ≤ ∑ i ∈ S, x i := by
  induction h generalizing x S with
  | zero => exact sum_nonneg fun i _ => hx _
  | leaf i =>
    by_cases hi : i ∈ S
    · exact single_le_sum (fun a _ => hx a) hi
    · exact (hS i hi).le.trans (sum_nonneg fun a _ => hx _)
  | branch N a ha ha2 r _ ih =>
    have hb j : (r j).eval x ≤ ∑ i ∈ S, x i := by
      refine le_trans ?_ (submass (r j).ord x hx S)
      refine sum_le_sum fun i _ => ?_
      refine le_trans (ih j i _ (cut_nonneg hx ((r j).E i)) (S ∩ (r j).E i) ?_) ?_
      · intro t ht
        simp only [cut]
        split
        next h => exact hS _ (fun ht' => ht (mem_inter.mpr ⟨ht', h⟩))
        · rfl
      exact sum_le_sum fun t _ => cut_le hx _ _
    calc
      _ ≤ ∑ j ∈ range N, (a j * w j) * (∑ i ∈ S, x i) := by
        refine sum_le_sum fun j _ => ?_
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hb j) (hw _).le) (ha _)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left (sum_nonneg fun i _ => hx _)
          (dot_le N a w zero_le_one ha2 (by simpa using hw2 N))

lemma ball_pos (hw : ∀ j, 0 < w j)
    (hw2 : ∀ N, ∑ j ∈ range N, (w j)^2 ≤ 1)
    (S : Finset ℕ) : ∃ u ∈ ball w k, ∀ i ∈ S, 0 < u i := by
  let x : V := fun i => if i ∈ S then 1 / (S.card + 1 : ℝ) else 0
  have h : ∀ i, 0 ≤ x i := by intro i; unfold x; split <;> positivity
  refine ⟨x, ⟨h, fun f hf => ?_⟩, ?_⟩
  · refine (hf.bound hw hw2 x h S (fun t ht => if_neg ht)).trans ?_
    rw [sum_congr rfl (g := fun _ => 1 / (S.card + 1 : ℝ))
      (fun t ht => if_pos ht), sum_const, nsmul_eq_mul, ← mul_div_assoc,
      div_le_iff₀ (by positivity)]
    linarith
  · intro i hi
    rw [show x i = _ from if_pos hi]
    positivity

lemma Test.cut_ball (hw : ∀ j, 0 < w j) (h : Test w k f) {x : V}
    (hx : x ∈ ball w k) (S : Finset ℕ) : f (cut S x) ≤ 1 :=
  (h.mono hw (cut_le hx.1 S)).trans (hx.2 f h)

def rowVals (w : V) (k : ℕ → ℕ) (x : V) (j : ℕ) : Set ℝ :=
  {t | ∃ r : Row (k j), (∀ i, Test w k (r.f i)) ∧ t = w j * r.eval x}

def profile (w : V) (k : ℕ → ℕ) (x : V) (j : ℕ) := sSup (rowVals w k x j)

lemma rowZero (x : V) (j : ℕ) : 0 ∈ rowVals w k x j := by
  let r : Row (k j) := ⟨0, Nat.zero_le _, Fin.elim0, fun i => Fin.elim0 i, Fin.elim0⟩
  exact ⟨r, fun i => Fin.elim0 i, by simp [Row.eval, r]⟩

lemma rowBdd (hw : ∀ j, 0 < w j) {x : V} (hx : x ∈ ball w k) (j : ℕ) :
    BddAbove (rowVals w k x j) := by
  refine ⟨w j * k j, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  refine mul_le_mul_of_nonneg_left ?_ (hw _).le
  calc
    _ ≤ ∑ _i : Fin r.n, (1 : ℝ) := sum_le_sum fun i _ => (hr i).cut_ball hw hx _
    _ ≤ _ := by simpa using (Nat.cast_le (α := ℝ)).mpr r.le

lemma profnn (hw : ∀ j, 0 < w j) {x : V} (hx : x ∈ ball w k) (j : ℕ) :
    0 ≤ profile w k x j := le_csSup (rowBdd hw hx j) (rowZero x j)

lemma row_le (hw : ∀ j, 0 < w j) {x : V} (hx : x ∈ ball w k) (j : ℕ)
    (r : Row (k j)) (hr : ∀ i, Test w k (r.f i)) :
    w j * r.eval x ≤ profile w k x j :=
  le_csSup (rowBdd hw hx j) ⟨r, hr, rfl⟩

/-- Passing from simultaneous bounds to coordinatewise suprema, including
nonattained suprema. -/
lemma weighted_sup {ι : Type} (S : Finset ι) (T : ι → Set ℝ)
    (hT : ∀ i, (T i).Nonempty) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (B : ℝ)
    (h : ∀ p : ι → ℝ, (∀ i, p i ∈ T i) → ∑ i ∈ S, a i * p i ≤ B) :
    ∑ i ∈ S, a i * sSup (T i) ≤ B := by
  classical
  induction S using Finset.induction_on generalizing B with
  | empty =>
    choose p hp using hT
    simpa using h p hp
  | @insert i S hi ih =>
    rw [sum_insert hi, ← le_sub_iff_add_le]
    have hx (x : ℝ) (hx : x ∈ T i) : a i * x ≤ B - ∑ j ∈ S, a j * sSup (T j) := by
      rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
      apply ih
      intro p hp
      let q := Function.update p i x
      have hq : ∀ j, q j ∈ T j := by
        intro j
        by_cases hji : j = i
        · subst j; simpa [q] using hx
        · simpa [q, hji] using hp j
      have h' := h q hq
      rw [sum_insert hi, show q i = x from Function.update_self .., add_comm] at h'
      rw [le_sub_iff_add_le]
      convert h' using 2
      exact sum_congr rfl fun j hj => by simp [q, ne_of_mem_of_not_mem hj hi]
    rcases (ha i).eq_or_lt with hz|hp
    · obtain ⟨x, hxi⟩ := hT i
      simpa [← hz] using hx x hxi
    · rw [mul_comm, ← le_div_iff₀ hp]
      exact csSup_le (hT i) fun x hxi => (le_div_iff₀ hp).mpr
        (by rw [mul_comm]; exact hx x hxi)

lemma budget (hw : ∀ j, 0 < w j) (x : V) (hx : x ∈ ball w k) (N : ℕ) :
    ∑ j ∈ range N, (profile w k x j)^2 ≤ 1 := by
  let b := profile w k x
  let D := ∑ j ∈ range N, (b j)^2
  change D ≤ 1
  by_contra! h
  have hd : 0 < D := by linarith
  have hr : 0 < Real.sqrt D := Real.sqrt_pos.2 hd
  let a : V := fun j => b j / Real.sqrt D
  have ha : ∀ j, 0 ≤ a j := fun j => div_nonneg (profnn hw hx j) hr.le
  have ha2 : ∑ j ∈ range N, (a j)^2 ≤ 1 := by
    simp only [a, div_pow, ← sum_div, Real.sq_sqrt hd.le]
    exact (div_self hd.ne').le
  have H : ∑ j ∈ range N, a j * b j ≤ 1 := by
    apply weighted_sup (range N) (rowVals w k x) (fun j => ⟨_, rowZero x j⟩) a ha
    intro p hp
    choose r h₁ h₂ using hp
    simp_rw [h₂]
    exact hx.2 _ (Test.branch N a ha ha2 r h₁)
  simp only [a, div_mul_eq_mul_div, ← sq, ← sum_div] at H
  change D / Real.sqrt D ≤ 1 at H
  have H' := (div_le_iff₀ hr).mp H
  nlinarith [Real.sq_sqrt hd.le]

lemma profile_le_one (hw : ∀ j, 0 < w j) {x : V} (hx : x ∈ ball w k) (j : ℕ) :
    profile w k x j ≤ 1 := by
  have hp : (profile w k x j)^2 ≤ ∑ l ∈ range (j+1), (profile w k x l)^2 :=
    single_le_sum (fun _ _ => sq_nonneg _) (mem_range.mpr (by omega))
  nlinarith [budget hw x hx (j+1)]

def values (w : V) (k : ℕ → ℕ) (x : V) : Set ℝ :=
  {t | ∃ f, Test w k f ∧ t = f x}

lemma isolate (hw : ∀ j, 0 < w j) {x : V} (hx : x ∈ ball w k) (S : Finset ℕ) :
    0 ≤ sSup (values w k (cut S x)) ∧
      ∃ y ∈ ball w k, ∀ a ∈ S, x a ≤ sSup (values w k (cut S x)) * y a := by
  let r := sSup (values w k (cut S x))
  have hu : BddAbove (values w k (cut S x)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    exact hf.cut_ball hw hx S
  have hb (f) (hf : Test w k f) : f (cut S x) ≤ r :=
    le_csSup hu ⟨f, hf, rfl⟩
  have hr : 0 ≤ r := hb _ Test.zero
  refine ⟨hr, ?_⟩
  rcases hr.eq_or_lt with h|h
  · refine ⟨x, hx, fun a ha => ?_⟩
    have h' : cut S x a ≤ r := hb _ (Test.leaf a)
    change x a ≤ r * x a
    simpa only [cut, if_pos ha, ← h, zero_mul] using h'
  · refine ⟨fun a => r⁻¹ * cut S x a,
      ⟨fun a => mul_nonneg (inv_nonneg.mpr h.le) (cut_nonneg hx.1 _ _), ?_⟩, ?_⟩
    · intro f hf
      rw [hf.scale, inv_mul_le_iff₀ h, mul_one]
      exact hb _ hf
    · intro a ha
      change x a ≤ r * (r⁻¹ * cut S x a)
      rw [← mul_assoc, mul_inv_cancel₀ h.ne', one_mul]
      exact (if_pos ha).symm.le

lemma split_ball (hw : ∀ j, 0 < w j)
    (j : ℕ) {n : ℕ} (hn : n ≤ k j) (E : Fin n → Finset ℕ) (he : Ordered E)
    (x : V) (hx : x ∈ ball w k) :
    ∃ r : Fin n → ℝ, (∀ i, 0 ≤ r i) ∧ w j * (∑ i, r i) ≤ profile w k x j ∧
      ∀ i, ∃ y ∈ ball w k, ∀ a ∈ E i, x a ≤ r i * y a := by
  refine ⟨fun i => sSup (values w k (cut (E i) x)),
    fun i => (isolate hw hx (E i)).1, ?_, fun i => (isolate hw hx (E i)).2⟩
  rw [mul_sum]
  apply weighted_sup univ (fun i => values w k (cut (E i) x))
    (fun i => ⟨0, _, Test.zero, rfl⟩) (fun _ => w j) (fun _ => (hw j).le)
  intro p hp
  choose f hf hp' using hp
  rw [← mul_sum]
  simp_rw [hp']
  exact row_le hw hx j ⟨n, hn, E, he, f⟩ hf

lemma Row.sum_eval {m n : ℕ} (r : Row m) (hr : ∀ i, Test w k (r.f i))
    (x : Fin n → V) : r.eval (fun a => ∑ i, x i a) = ∑ i, r.eval (x i) := by
  unfold eval
  rw [sum_comm (s := (univ : Finset (Fin n)))]
  refine sum_congr rfl fun i _ => ?_
  have he : cut (r.E i) (fun a => ∑ j, x j a) =
      fun a => ∑ j, cut (r.E i) (x j) a := by
    ext a
    by_cases ha : a ∈ r.E i <;> simp [cut, ha]
  rw [he]
  exact (hr i).fin_sum (fun j => cut (r.E i) (x j))

lemma Row.scale {m : ℕ} (r : Row m) (hr : ∀ i, Test w k (r.f i))
    (c : ℝ) (x : V) : r.eval (fun a => c * x a) = c * r.eval x := by
  unfold eval
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have he : cut (r.E i) (fun a => c * x a) = fun a => c * cut (r.E i) x a := by
    ext a
    by_cases ha : a ∈ r.E i <;> simp [cut, ha]
  rw [he, (hr i).scale]

/-- Two successive families have at most n + m intersecting pairs because
the sum of the two ranks distinguishes all such pairs. -/
lemma overlap {n m : ℕ} {E : Fin n → Finset ℕ} {T : Fin m → Finset ℕ}
    (hE : Ordered E) (hT : Ordered T) :
    #((univ : Finset (Fin n × Fin m)).filter (fun p => (E p.1 ∩ T p.2).Nonempty)) ≤ n + m := by
  let S := (univ : Finset (Fin n × Fin m)).filter (fun p => (E p.1 ∩ T p.2).Nonempty)
  let rank := fun p : Fin n × Fin m => p.1.val + p.2.val
  suffices S.card ≤ (range (n + m)).card by simpa [S] using this
  apply card_le_card_of_injOn rank
  · intro p _
    exact mem_range.mpr (Nat.add_lt_add p.1.isLt p.2.isLt)
  rintro ⟨i,t⟩ hp ⟨i',t'⟩ hq h
  obtain ⟨a, ha⟩ := (mem_filter.mp hp).2
  obtain ⟨b, hb⟩ := (mem_filter.mp hq).2
  obtain ⟨ha₁,ha₂⟩ := mem_inter.mp ha
  obtain ⟨hb₁,hb₂⟩ := mem_inter.mp hb
  change i.val + t.val = i'.val + t'.val at h
  rcases lt_trichotomy i i' with hi|hi|hi
  · exact ((hE _ _ hi _ ha₁ _ hb₁).asymm (hT t' t (by omega) b hb₂ a ha₂)).elim
  · exact Prod.ext hi (show t = t' by omega)
  · exact ((hE _ _ hi _ hb₁ _ ha₁).asymm (hT t t' (by omega) a ha₂ b hb₂)).elim

lemma row_bound_avg (hw : ∀ j, 0 < w j) {n m : ℕ}
    (E : Fin n → Finset ℕ) (he : Ordered E)
    (x : Fin n → V) (hx : ∀ i, x i ∈ ball w k) (hl : ∀ i, Lives (x i) (E i))
    (r : Row m) (hr : ∀ t, Test w k (r.f t)) :
    r.eval (fun a => ∑ i, x i a) ≤ (n : ℝ) + r.n := by
  let S := (univ : Finset (Fin n × Fin r.n)).filter
    (fun p => (E p.1 ∩ r.E p.2).Nonempty)
  let v (p : Fin n × Fin r.n) := r.f p.2 (cut (r.E p.2) (x p.1))
  rw [r.sum_eval hr]
  calc
    _ = ∑ p : Fin n × Fin r.n, v p := (Fintype.sum_prod_type v).symm
    _ = ∑ p ∈ S, v p := by
      symm
      apply sum_subset (filter_subset _ _)
      rintro ⟨i,t⟩ _ hp
      have hz : cut (r.E t) (x i) = fun _ => 0 := by
        ext a
        by_cases ha : a ∈ r.E t
        · have hai : a ∉ E i := fun hai =>
            hp <| mem_filter.mpr ⟨mem_univ _, a, mem_inter.mpr ⟨hai, ha⟩⟩
          simp only [cut, if_pos ha, hl i a hai]
        · exact if_neg ha
      change r.f t (cut (r.E t) (x i)) = 0
      rw [hz, (hr t).at_zero]
    _ ≤ ∑ _p ∈ S, (1 : ℝ) := sum_le_sum fun p _ => (hr p.2).cut_ball hw (hx p.1) _
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast overlap he r.ord


lemma avg (hw : ∀ j, 0 < w j) (j : ℕ) {n : ℕ} (hn : 0 < n)
    (hkn : k j ≤ n) (E : Fin n → Finset ℕ) (he : Ordered E)
    (x : Fin n → V) (hx : ∀ i, x i ∈ ball w k) (hl : ∀ i, Lives (x i) (E i)) :
    |profile w k (fun a => (∑ i, x i a) / (n : ℝ)) j| ≤ 2 * w j := by
  let y : V := fun a => (∑ i, x i a) / (n : ℝ)
  have hy : y = fun a => (n : ℝ)⁻¹ * (∑ i, x i a) := by
    ext a
    exact div_eq_inv_mul _ _
  have h : 2 * w j ∈ upperBounds (rowVals w k y j) := by
    rintro _ ⟨r, hr, rfl⟩
    rw [hy, r.scale hr _ (fun a => ∑ i, x i a), mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ (hw j).le
    rw [inv_mul_le_iff₀ (by exact_mod_cast hn : 0 < (n : ℝ))]
    have hk : (r.n : ℝ) ≤ n := by exact_mod_cast r.le.trans hkn
    linarith [row_bound_avg hw E he x hx hl r hr]
  have hz : (0 : ℝ) ∈ rowVals w k y j := rowZero y j
  exact (abs_of_nonneg (le_csSup ⟨_, h⟩ hz)).le.trans (csSup_le ⟨_, hz⟩ h)

lemma assemble (hw : ∀ j, 0 < w j) {n : ℕ}
    (x : Fin n → V) (hx : ∀ i, x i ∈ ball w k)
    (L : ℝ) (hL : 0 < L) (h1 : ∀ a, (∑ i, x i a) ≤ L)
    (h2 : ∀ N, (∑ j ∈ range N, (∑ i, profile w k (x i) j)^2) ≤ L^2) :
    (fun a => (∑ i, x i a) / L) ∈ ball w k := by
  constructor
  · exact fun a => div_nonneg (sum_nonneg fun i _ => (hx i).1 a) hL.le
  intro f hf
  simp only [div_eq_inv_mul]
  rw [hf.scale L⁻¹ (fun a => ∑ i, x i a), inv_mul_le_iff₀ hL, mul_one]
  cases hf with
  | zero => exact hL.le
  | leaf i => exact h1 i
  | branch N a ha ha2 r hr =>
    refine le_trans ?_ (dot_le N a (fun j => ∑ i, profile w k (x i) j) hL.le ha2 (h2 N))
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (ha j)
    rw [(r j).sum_eval (hr j), mul_sum]
    exact sum_le_sum fun i _ => row_le hw (hx i) j (r j) (hr j)

end Gauges

theorem makeBallStrong (w : ℕ → ℝ) (k : ℕ → ℕ) (hw : ∀ j, 0 < w j)
    (hw2 : ∀ N, ∑ j ∈ range N, (w j)^2 ≤ 1) :
    ∃ B : BallData w k,
      ∀ j, ∀ {n : ℕ}, n ≤ k j → ∀ E : Fin n → Finset ℕ, Ordered E →
      ∀ x ∈ B.A, ∃ r : Fin n → ℝ, (∀ i, 0 ≤ r i) ∧ w j * (∑ i, r i) ≤ B.P x j ∧
      ∀ i, ∃ y ∈ B.A, ∀ a ∈ E i, x a ≤ r i * y a := by
  refine ⟨{ A := Gauges.ball w k
            P := Gauges.profile w k
            closed := Gauges.ball_closed
            convex := Gauges.ball_convex
            bounds := fun _ hx i => ⟨hx.1 i, hx.2 _ (Gauges.Test.leaf i)⟩
            pos := Gauges.ball_pos hw hw2
            down := Gauges.down hw
            budget := Gauges.budget hw
            split := ?_
            avg := Gauges.avg hw
            assemble := Gauges.assemble hw }, Gauges.split_ball hw⟩
  intro j n h E he x hx
  obtain ⟨r, hr, hu, hy⟩ := Gauges.split_ball hw j h E he x hx
  exact ⟨r, hr, hu.trans (Gauges.profile_le_one hw hx j), hy⟩

theorem makeBall (w : ℕ → ℝ) (k : ℕ → ℕ) (hw : ∀ j, 0 < w j)
    (hw2 : ∀ N, ∑ j ∈ range N, (w j)^2 ≤ 1) : Nonempty (BallData w k) :=
  (makeBallStrong w k hw hw2).nonempty

end Dodos
end
end

section
open Finset
noncomputable section
namespace Dodos

/-- Geometric weights leave enough square budget for every finite prefix.
We may choose the next arity arbitrarily large, so the logarithmic cost of the
next weight can be paid within one averaging tree. -/
theorem params (C : ℝ) (hc : 1 ≤ C) :
    ∃ (s : ℕ) (δ r L : ℝ) (w : ℕ → ℝ) (k : ℕ → ℕ),
    0 < s ∧ 0 < δ ∧ 0 < r ∧ 1 ≤ L ∧ 3*r < 1/(2*C) ∧ (2 / (s : ℝ)) * L ≤ r^2 ∧
    2 * (s : ℝ) + 20 * (s : ℝ)^2*δ^2 ≤ L^2 ∧ (∀ j, 0 < w j) ∧
    (∀ N, ∑ j ∈ Finset.range N, (w j)^2 ≤ 1) ∧
    (∀ N, ∑ j ∈ Finset.range N, (w j)^2 ≤ 2*δ^2) ∧ s ≤ k 0 ∧
    (∀ M, ∃ n t j : ℕ, 0<n ∧ n^t ≤ k j ∧ -Real.log (w j) < t * r^2 ∧
      ∀ l<M, k l ≤ n) := by
  have hc' : 0 < C := by linarith
  let r := 1 / (10 * C)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := by
    unfold r
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hrC : 3*r < 1/(2*C) := by
    unfold r
    rw [← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  let δ := r^2 / 10
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : δ ≤ 1 / 10 := by
    unfold δ
    nlinarith
  have hd2 : 2*δ^2 ≤ 1 := by nlinarith
  obtain ⟨s, hs⟩ := exists_nat_gt (1 / δ^2)
  have hs' : (0 : ℝ) < s := lt_trans (by positivity) hs
  have hs0 : 0 < s := by exact_mod_cast hs'
  have hcost : 1 < s * δ^2 := (div_lt_iff₀ (by positivity)).mp hs
  let L := 5 * s * δ
  have hL : 1 ≤ L := by
    unfold L
    have hle : δ^2 ≤ δ := by nlinarith
    linarith [mul_le_mul_of_nonneg_left hle hs'.le]
  have hsep : 2 / (s : ℝ) * L ≤ r^2 := by
    unfold L δ
    apply le_of_eq
    field_simp
    ring
  have hnorm : 2 * (s : ℝ) + 20 * (s : ℝ)^2*δ^2 ≤ L^2 := by
    unfold L
    linarith [mul_lt_mul_of_pos_left hcost hs']
  let w (j : ℕ) := δ / 2^j
  have hw (j : ℕ) : 0 < w j := by unfold w; positivity
  have hsum (N : ℕ) : ∑ j ∈ Finset.range N, (w j)^2 ≤ 2*δ^2 := by
    suffices (∑ j ∈ Finset.range N, (w j)^2) + 2*(w N)^2 ≤ 2*δ^2 by
      linarith [sq_nonneg (w N)]
    induction N with
    | zero => simp [w]
    | succ N ih =>
      have hwN : w (N+1) = w N / 2 := by
        unfold w
        rw [pow_succ]; ring
      rw [sum_range_succ, hwN]
      linarith [sq_nonneg (w N)]
  have ht (M : ℕ) : ∃ t : ℕ, 0 < t ∧ -Real.log (w (M+1)) < t * r^2 := by
    obtain ⟨t, ht⟩ := exists_nat_gt (-Real.log (w (M+1)) / r^2)
    refine ⟨t+1, Nat.succ_pos _, ?_⟩
    rw [← div_lt_iff₀ (by positivity : 0 < r^2), Nat.cast_succ]
    linarith
  choose t htpos htlog using ht
  let k : ℕ → ℕ := Nat.rec s (fun i prev => prev ^ t i)
  have hk : Monotone k := monotone_nat_of_le_succ fun i =>
    show k i ≤ k i ^ t i from Nat.le_self_pow (htpos i).ne' _
  refine ⟨s, δ, r, L, w, k, hs0, hd, hr, hL, hrC, hsep, hnorm, hw,
    fun N => (hsum N).trans hd2, hsum, le_rfl, ?_⟩
  intro M
  exact ⟨k M, t M, M+1, hs0.trans_le (hk (Nat.zero_le M)), le_rfl,
    htlog M, fun _ hl => hk hl.le⟩

end Dodos
end
end

section
namespace Dodos

open Finset

namespace Profile

/-- Squared mass carried by the first n coordinates of a profile. -/
def mass (b : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ range n, (b j) ^ 2

lemma mass_mono (b : ℕ → ℝ) : Monotone (mass b) := by
  intro a c h
  exact sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => sq_nonneg _)

/-- Some starting cutoff permits arbitrarily late choices with little mass
in any prescribed finite window. Otherwise finitely many consecutive
windows would already exceed the unit budget. -/
lemma window {α : Type} (B : α → ℕ → ℝ) (R : ℕ → α → Prop)
    (δ : ℝ) (hd : 0 < δ) (a : ℕ)
    (hr : ∀ n, ∃ x, R n x)
    (hm : ∀ n n' x, n ≤ n' → R n' x → R n x)
    (hb : ∀ x k, mass (B x) k ≤ 1) :
    ∃ m ≥ a, ∀ l n, ∃ x, R n x ∧ mass (B x) l - mass (B x) m ≤ δ ^ 2 := by
  by_contra! h
  have step (k : ℕ) :
      ∃ m ≥ a, ∃ n, ∀ x, R n x → (k : ℝ) * δ ^ 2 ≤ mass (B x) m := by
    induction k with
    | zero =>
      refine ⟨a, le_rfl, 0, fun x _ => ?_⟩
      simpa [mass] using (sum_nonneg (s := range a) fun j _ => sq_nonneg (B x j))
    | succ k ih =>
      obtain ⟨m, ham, n, hx⟩ := ih
      obtain ⟨l, p, hp⟩ := h m ham
      refine ⟨max m l, le_trans ham (le_max_left _ _), max n p, fun x hxr => ?_⟩
      have u := hx x (hm _ _ _ (le_max_left n p) hxr)
      have v := hp x (hm _ _ _ (le_max_right n p) hxr)
      have w := mass_mono (B x) (le_max_right m l)
      rw [Nat.cast_succ]
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ ^ 2)
  obtain ⟨m, _, n, hx⟩ := step k
  obtain ⟨x, hxr⟩ := hr n
  exact (not_le.mpr ((div_lt_iff₀ (sq_pos_of_pos hd)).mp hk))
    ((hx x hxr).trans (hb x m))

def band (a m l u k : ℕ) : Prop := (a ≤ k ∧ k < m) ∨ (l ≤ k ∧ k < u)

lemma prefixMask (b : ℕ → ℝ) {a u : ℕ} (h : a ≤ u) :
    (∑ j ∈ range u, if j < a then (b j) ^ 2 else 0) = mass b a := by
  rw [← sum_filter]
  have : (range u).filter (· < a) = range a := by
    ext j
    simp only [mem_filter, mem_range]
    omega
  rw [this]
  rfl

open Classical in
lemma smallOff (b : ℕ → ℝ) (δ : ℝ) {a m l u : ℕ}
    (ha : a ≤ m) (hm : m ≤ l) (hl : l ≤ u)
    (hs : mass b a ≤ 8 * δ ^ 2)
    (hw : mass b l - mass b m ≤ δ ^ 2)
    (ht : ∀ t, mass b t - mass b u ≤ δ ^ 2)
    (N : ℕ) :
    (∑ k ∈ range N, (if band a m l u k then 0 else b k) ^ 2) ≤ 10 * δ ^ 2 := by
  let t := max N u
  have hut : u ≤ t := le_max_right N u
  have ht' := ht t
  have hlt := hl.trans hut
  have hmt := hm.trans hlt
  have hat := ha.trans hmt
  calc
    _ ≤ ∑ k ∈ range t, (if band a m l u k then 0 else b k) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left N u)) (fun _ _ _ => sq_nonneg _)
    _ = ∑ k ∈ range t, ((if k < a then (b k) ^ 2 else 0) +
        ((if k < l then (b k) ^ 2 else 0) - (if k < m then (b k) ^ 2 else 0)) +
        ((b k) ^ 2 - (if k < u then (b k) ^ 2 else 0))) := by
      apply sum_congr rfl
      intro k _
      unfold band
      split_ifs <;> first | omega | ring
    _ ≤ _ := by
      simp only [sum_add_distrib, sum_sub_distrib, prefixMask b hat, prefixMask b hlt,
        prefixMask b hmt, prefixMask b hut]
      change mass b a + (mass b l - mass b m) + (mass b t - mass b u) ≤ _
      linarith

open Classical in
/-- The disjoint part costs order s in squared mass. The rest is
estimated by Cauchy-Schwarz. -/
lemma profileBound {s : ℕ} (b : Fin s → ℕ → ℝ) (E : Fin s → ℕ → Prop)
    (δ : ℝ) (hex : ∀ i j k, E i k → E j k → i = j)
    (hc : ∀ i N, mass (b i) N ≤ 1)
    (hsm : ∀ i N, (∑ k ∈ range N, (if E i k then 0 else b i k) ^ 2) ≤ 10 * δ ^ 2)
    (N : ℕ) :
    (∑ j ∈ range N, (∑ i, b i j) ^ 2) ≤ 2 * (s : ℝ) + 20 * (s : ℝ) ^ 2 * δ ^ 2 := by
  let r i j : ℝ := if E i j then 0 else b i j
  let p i j : ℝ := if E i j then b i j else 0
  have hp (j : ℕ) : (∑ i, p i j) ^ 2 ≤ ∑ i, (b i j) ^ 2 := by
    by_cases h : ∃ i, E i j
    · obtain ⟨i, hi⟩ := h
      rw [sum_eq_single_of_mem i (mem_univ i) (fun i' _ hne =>
        show p i' j = 0 from if_neg (fun h' => hne (hex i' i j h' hi)))]
      rw [show p i j = b i j from if_pos hi]
      exact single_le_sum (f := fun i => (b i j) ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ i)
    · push Not at h
      have hzero (i : Fin s) : p i j = 0 := if_neg (h i)
      simp only [hzero, sum_const_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      exact sum_nonneg fun _ _ => sq_nonneg _
  have hr (j : ℕ) : (∑ i, r i j) ^ 2 ≤ (s : ℝ) * ∑ i, (r i j) ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => r i j))
  have hpoint (j : ℕ) :
      (∑ i, b i j) ^ 2 ≤ 2 * (∑ i, (b i j) ^ 2) + (2 * (s : ℝ)) * ∑ i, (r i j) ^ 2 := by
    have h : (∑ i, b i j) = (∑ i, p i j) + (∑ i, r i j) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by simp only [p, r]; split <;> simp
    rw [h]
    linarith only [hp j, hr j, sq_nonneg ((∑ i, p i j) - ∑ i, r i j)]
  have hb : (∑ j ∈ range N, ∑ i, (b i j) ^ 2) ≤ (s : ℝ) := by
    rw [sum_comm]
    simpa [mass] using (sum_le_sum (s := univ) (fun i _ => hc i N))
  have ht : (∑ j ∈ range N, ∑ i, (r i j) ^ 2) ≤ (s : ℝ) * (10 * δ ^ 2) := by
    rw [sum_comm]
    simpa [r] using (sum_le_sum (s := univ) (fun i _ => hsm i N))
  refine (sum_le_sum (s := range N) (fun j _ => hpoint j)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  linarith only [hb, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) s)]

lemma tail (b : ℕ → ℝ) (δ : ℝ) (hd : 0 < δ) (hb : ∀ n, mass b n ≤ 1) :
    ∃ m, ∀ n, mass b n - mass b m ≤ δ ^ 2 := by
  let S := Set.range (mass b)
  have bounded : BddAbove S := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hb n
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := exists_lt_of_lt_csSup (show S.Nonempty from Set.range_nonempty _)
    (show sSup S - δ ^ 2 < sSup S from sub_lt_self _ (sq_pos_of_pos hd))
  refine ⟨m, fun n => ?_⟩
  have hn := le_csSup bounded (show mass b n ∈ S from Set.mem_range_self n)
  linarith

end Profile

open Profile

open Classical in
/-- Select finitely many successive blocks after the complete support budget is
known. Two disjoint windows per profile carry all but a small squared mass. -/
theorem profile_selection {α : Type} (p : α → ℕ → ℝ) (I : α → Finset ℕ)
    (s : ℕ) (δ : ℝ) (_hs : 0 < s) (hd : 0 < δ)
    (hb : ∀ x N, (∑ j ∈ range N, (p x j) ^ 2) ≤ 1)
    (h : ∀ M : ℕ, ∃ D : ℕ, ∀ start : ℕ, ∃ x : α, (I x).card ≤ D ∧
      (∀ i ∈ I x, start ≤ i) ∧ (∑ j ∈ range M, (p x j) ^ 2) ≤ 8 * δ ^ 2) :
    ∀ extra : ℕ, ∃ xs : Fin s → α,
      (∀ i j, i < j → ∀ a ∈ I (xs i), ∀ b ∈ I (xs j), a < b) ∧
      (∀ i a, a ∈ I (xs i) → (∑ j : Fin s, (I (xs j)).card) + extra ≤ a) ∧
      (∀ N, (∑ j ∈ range N, (∑ i : Fin s, p (xs i) j) ^ 2) ≤
        2 * (s : ℝ) + 20 * (s : ℝ) ^ 2 * δ ^ 2) := by
  intro extra
  have plan (a : ℕ) : ∃ d m : ℕ, a ≤ m ∧ ∀ l : ℕ, ∃ x : α, (I x).card ≤ d ∧
      (∀ i ∈ I x, l ≤ i) ∧ mass (p x) a ≤ 8 * δ ^ 2 ∧
      mass (p x) l - mass (p x) m ≤ δ ^ 2 := by
    obtain ⟨d, hd'⟩ := h a
    let R := fun (n : ℕ) (x : α) =>
      (I x).card ≤ d ∧ (∀ i ∈ I x, n ≤ i) ∧ mass (p x) a ≤ 8 * δ ^ 2
    have monoR : ∀ n n' x, n ≤ n' → R n' x → R n x :=
      fun _ _ _ le hr => ⟨hr.1, fun i hi => le.trans (hr.2.1 i hi), hr.2.2⟩
    obtain ⟨m, hma, hm⟩ := window p R δ hd a hd' monoR hb
    refine ⟨d, m, hma, fun l => ?_⟩
    obtain ⟨x, ⟨hc, hstart, hhead⟩, hgap⟩ := hm l l
    exact ⟨x, hc, hstart, hhead, hgap⟩
  choose D cutoff hcutoff hp using plan
  choose pick hpick using hp
  let M : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun _ prev => cutoff prev)
  have hm : Monotone M := monotone_nat_of_le_succ fun i => hcutoff (M i)
  let total := (∑ i : Fin s, D (M i.val)) + extra
  choose U hU using fun x => Profile.tail (p x) δ hd (hb x)
  let bound (x : α) := (I x).sup id + 1
  let L : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) (max (M s) total)
    (fun i l => max l (max (U (pick (M i) l)) (bound (pick (M i) l))))
  have hl : Monotone L := monotone_nat_of_le_succ fun _ => le_max_left _ _
  let xs (i : Fin s) := pick (M i.val) (L i.val)
  have hspec (i : Fin s) :
      (I (xs i)).card ≤ D (M i.val) ∧ (∀ a ∈ I (xs i), L i.val ≤ a) ∧
      mass (p (xs i)) (M i.val) ≤ 8 * δ ^ 2 ∧
      mass (p (xs i)) (L i.val) - mass (p (xs i)) (M (i.val + 1)) ≤ δ ^ 2 :=
    hpick (M i.val) (L i.val)
  have hsep (i : Fin s) : M (i.val + 1) ≤ L i.val :=
    (hm i.isLt).trans ((le_max_left (M s) total).trans (hl (Nat.zero_le i.val)))
  have hstep (i : Fin s) : max (U (xs i)) (bound (xs i)) ≤ L (i.val + 1) :=
    le_max_right _ _
  refine ⟨xs, ?_, ?_, ?_⟩
  · intro i j hij a ha b hbj
    have hsub : a ≤ (I (xs i)).sup id := le_sup (f := id) ha
    have ha' : a < bound (xs i) := Nat.lt_succ_of_le hsub
    exact ha'.trans_le ((le_max_right _ _).trans ((hstep i).trans
      ((hl (show i.val + 1 ≤ j.val from hij)).trans ((hspec j).2.1 b hbj))))
  · intro i a ha
    have hc : (∑ j : Fin s, (I (xs j)).card) + extra ≤ total :=
      Nat.add_le_add_right (sum_le_sum fun j _ => (hspec j).1) _
    exact hc.trans ((le_max_right (M s) total).trans ((hl (Nat.zero_le i.val)).trans
      ((hspec i).2.1 a ha)))
  · let E (i : Fin s) := band (M i.val) (M (i.val + 1)) (L i.val) (L (i.val + 1))
    have hdisj (i j : Fin s) (hij : i < j) (k : ℕ) (hi : E i k) (hj : E j k) : False := by
      have h₁ := hm (show i.val + 1 ≤ j.val from hij)
      have h₂ := hl (show i.val + 1 ≤ j.val from hij)
      have h₃ : M (j.val + 1) ≤ L i.val :=
        (hm j.isLt).trans ((le_max_left (M s) total).trans (hl (Nat.zero_le i.val)))
      have h₄ : M (i.val + 1) ≤ L j.val := (hsep i).trans (hl (Fin.le_of_lt hij))
      unfold E band at hi hj
      omega
    have hex (i j : Fin s) (k : ℕ) (hi : E i k) (hj : E j k) : i = j := by
      rcases lt_trichotomy i j with hl' | he | hg
      · exact (hdisj i j hl' k hi hj).elim
      · exact he
      · exact (hdisj j i hg k hj hi).elim
    apply profileBound (fun i => p (xs i)) E δ hex (fun i => hb (xs i))
    intro i N
    have ht (t : ℕ) : mass (p (xs i)) t - mass (p (xs i)) (L (i.val + 1)) ≤ δ ^ 2 :=
      (sub_le_sub_left (mass_mono _ ((le_max_left _ _).trans (hstep i))) _).trans
        (hU (xs i) t)
    exact smallOff (p (xs i)) δ (hm (Nat.le_succ i.val)) (hsep i) (hl (Nat.le_succ i.val))
      (hspec i).2.2.1 (hspec i).2.2.2 ht N

end Dodos
end

section
namespace Dodos

open Filter
open scoped Topology

/-- At the maximizing point the directional derivative towards every other
member of the convex set is nonpositive. -/
private theorem entropy_dual (A : Set (ℕ → ℝ)) (hconv : Convex ℝ A)
    (hb : ∀ u ∈ A, ∀ i, 0 ≤ u i ∧ u i ≤ 1)
    (S : Finset ℕ) (p : ℕ → ℝ) (h1 : ∑ i ∈ S, p i = 1)
    (u : ℕ → ℝ) (hu : u ∈ A) (hu' : ∀ i ∈ S, 0 < u i)
    (hmax : ∀ v ∈ A, (∀ i ∈ S, 0 < v i) →
      ∑ i ∈ S, p i * Real.log (v i) ≤ ∑ i ∈ S, p i * Real.log (u i))
    (v : ℕ → ℝ) (hv : v ∈ A) : ∑ i ∈ S, v i * (p i / u i) ≤ 1 := by
  let f : ℝ → ℝ := fun t => ∑ i ∈ S, p i * Real.log ((1 - t) * u i + t * v i)
  have hd : HasDerivAt f (∑ i ∈ S, (v i * (p i / u i) - p i)) 0 := by
    apply HasDerivAt.fun_sum (A := fun i t => p i * Real.log ((1 - t) * u i + t * v i))
    intro i hi
    have h : HasDerivAt (fun t : ℝ => (1 - t) * u i + t * v i)
        (v i - u i) 0 := by
      rw [show v i - u i = -(1 : ℝ) * u i + 1 * v i by ring]
      exact
        ((((hasDerivAt_id' (0 : ℝ)).const_sub 1).mul_const (u i)).add
          ((hasDerivAt_id' (0 : ℝ)).mul_const (v i)))
    have h0 := (hu' i hi).ne'
    have hx := (h.log (by simpa using h0)).const_mul (p i)
    simp only [sub_zero, one_mul, zero_mul, add_zero] at hx
    rw [show v i * (p i / u i) - p i = p i * ((v i - u i) / u i) by
          field_simp]
    exact hx
  have hle : ∑ i ∈ S, (v i * (p i / u i) - p i) ≤ 0 := by
    apply le_of_tendsto hd.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))] with t ht ht'
    change 0 < t at ht
    change t < 1 at ht'
    have hm := hconv hu hv (sub_nonneg.mpr ht'.le) ht.le (sub_add_cancel 1 t)
    have hp : ∀ i ∈ S, 0 < ((1 - t) • u + t • v) i := by
      intro i hi
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht') (hu' i hi))
        (mul_nonneg ht.le (hb v hv i).1)
    rw [zero_add, smul_eq_mul]
    apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le)
    apply sub_nonpos.mpr
    simpa only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_zero, one_mul,
      zero_mul, add_zero] using hmax _ hm hp
  rwa [Finset.sum_sub_distrib, h1, sub_nonpos] at hle

/-- Maximize the weighted geometric mean on the product-compact set. The
logarithmic objective then supplies a nonnegative dual factor on the support. -/
theorem entropy_factor (A : Set (ℕ → ℝ)) (hclosed : IsClosed A) (hconv : Convex ℝ A)
    (hb : ∀ u ∈ A, ∀ i, 0 ≤ u i ∧ u i ≤ 1)
    (ha : ∀ T : Finset ℕ, ∃ u ∈ A, ∀ i ∈ T, 0 < u i)
    (S : Finset ℕ) (p : ℕ → ℝ) (hp : ∀ i ∈ S, 0 < p i) (h1 : ∑ i ∈ S, p i = 1) :
    ∃ u ∈ A, (∀ i ∈ S, 0 < u i) ∧
      (∀ v ∈ A, (∀ i ∈ S, 0 < v i) →
        ∑ i ∈ S, p i * Real.log (v i) ≤ ∑ i ∈ S, p i * Real.log (u i)) ∧
      (∀ v ∈ A, ∑ i ∈ S, v i * (p i / u i) ≤ 1) := by
  let g : (ℕ → ℝ) → ℝ := fun u => ∏ i ∈ S, (u i) ^ (p i)
  have hc : Continuous g := by
    exact continuous_finsetProd S fun i hi =>
      (Real.continuous_rpow_const (hp i hi).le).comp (continuous_apply i)
  have hk : IsCompact A :=
    (isCompact_Icc (a := (0 : ℕ → ℝ)) (b := 1)).of_isClosed_subset hclosed
      fun u hu => ⟨fun i => (hb u hu i).1, fun i => (hb u hu i).2⟩
  obtain ⟨w, hw, hw'⟩ := ha S
  obtain ⟨u, hu, hum⟩ := hk.exists_isMaxOn ⟨w, hw⟩ hc.continuousOn
  have gpos (v : ℕ → ℝ) (hv : ∀ i ∈ S, 0 < v i) : 0 < g v :=
    Finset.prod_pos fun i hi => Real.rpow_pos_of_pos (hv i hi) _
  have hgu : 0 < g u := (gpos w hw').trans_le (hum hw)
  have hu' : ∀ i ∈ S, 0 < u i := by
    intro i hi
    apply lt_of_le_of_ne (hb u hu i).1
    intro h
    have hn : (u i) ^ (p i) ≠ 0 :=
      (Finset.prod_ne_zero_iff (f := fun j => (u j) ^ (p j))).mp hgu.ne' i hi
    exact hn (by rw [← h, Real.zero_rpow (hp i hi).ne'])
  have logg (v : ℕ → ℝ) (hv : ∀ i ∈ S, 0 < v i) :
      Real.log (g v) = ∑ i ∈ S, p i * Real.log (v i) := by
    unfold g
    rw [Real.log_prod (fun i hi => (Real.rpow_pos_of_pos (hv i hi) _).ne')]
    exact Finset.sum_congr rfl fun i hi => Real.log_rpow (hv i hi) _
  have hmax : ∀ v ∈ A, (∀ i ∈ S, 0 < v i) →
      ∑ i ∈ S, p i * Real.log (v i) ≤ ∑ i ∈ S, p i * Real.log (u i) := by
    intro v hv hv'
    rw [← logg v hv', ← logg u hu']
    exact Real.log_le_log (gpos v hv') (hum hv)
  exact ⟨u, hu, hu', hmax, entropy_dual A hconv hb S p h1 u hu hu' hmax⟩

end Dodos
end

section
open Finset
noncomputable section
namespace Dodos
structure Pack where
  S : Finset ℕ
  p : ℕ → ℝ
  pos : ∀ a ∈ S, 0 < p a
  one : ∑ a ∈ S, p a = 1
namespace Pack
variable {n : ℕ}
theorem ne (x : Pack) : x.S.Nonempty := by
  by_contra! h
  have := x.one
  simp [h] at this
theorem dj {E : Fin n → Finset ℕ} (h : Ordered E) :
    (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint E := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro a hi hj
  rcases lt_or_gt_of_ne hij with hlt|hlt
  · exact (lt_irrefl a) (h i j hlt a hi a hj)
  · exact (lt_irrefl a) (h j i hlt a hj a hi)
theorem sum_on {E : Fin n → Finset ℕ} (h : Ordered E)
    (x : Fin n → ℕ → ℝ) (hx : ∀ i, Lives (x i) (E i))
    (i : Fin n) (a : ℕ) (ha : a ∈ E i) :
    ∑ j, x j a = x i a := by
  refine sum_eq_single_of_mem i (mem_univ i) ?_
  intro j _ hji
  exact hx j a (fun hj => disjoint_left.mp (dj h (mem_univ j) (mem_univ i) hji) hj ha)
def restrict (x : Pack) (a : ℕ) := if a ∈ x.S then x.p a else 0
theorem restrict_live (x : Pack) : Lives x.restrict x.S := fun _ h => if_neg h
theorem restrict_eq (x : Pack) (a : ℕ) (ha : a ∈ x.S) : x.restrict a = x.p a := if_pos ha
def mix (hn : 0 < n) (x : Fin n → Pack) (ho : Ordered (fun i => (x i).S)) : Pack where
  S := univ.biUnion fun i => (x i).S
  p a := (∑ i, (x i).restrict a) / (n : ℝ)
  pos a ha := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
    rw [sum_on ho _ (fun j => (x j).restrict_live) i a hi, restrict_eq _ _ hi]
    exact div_pos ((x i).pos a hi) (by positivity)
  one := by
    rw [sum_biUnion (dj ho)]
    have inner (i : Fin n) : (∑ a ∈ (x i).S, (∑ j, (x j).restrict a) / (n:ℝ)) = 1 / n := by
      rw [← sum_div, ← (x i).one]
      congr 1
      refine sum_congr rfl fun a ha => ?_
      rw [sum_on ho _ (fun j => (x j).restrict_live) i a ha, restrict_eq _ _ ha]
    simp [inner, hn.ne']

theorem on_mix (hn : 0 < n) (x : Fin n → Pack) (ho : Ordered (fun i => (x i).S))
    (i : Fin n) (a : ℕ) (ha : a ∈ (x i).S) :
    (mix hn x ho).p a = (x i).p a / n := by
  change (∑ j, (x j).restrict a) / (n:ℝ) = _
  rw [sum_on ho _ (fun j => (x j).restrict_live) i a ha, restrict_eq _ _ ha]

def cost (x : Pack) (u : ℕ → ℝ) := ∑ i ∈ x.S, x.p i * Real.log (u i)

theorem cost_mix (hn : 0 < n) (x : Fin n → Pack) (ho : Ordered (fun i => (x i).S))
    (u : ℕ → ℝ) : (mix hn x ho).cost u = (∑ i, (x i).cost u) / n := by
  unfold cost
  rw [show (mix hn x ho).S = univ.biUnion (fun i => (x i).S) from rfl,
    sum_biUnion (dj ho), sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_div]
  refine sum_congr rfl fun a ha => ?_
  rw [on_mix hn x ho i a ha, div_mul_eq_mul_div]

variable (f : ℕ → Pack) (hf : ∀ i j, i < j → ∀ a ∈ (f i).S, ∀ b ∈ (f j).S, a < b)
    (b m : ℕ) (hm : 0 < m)
def seg := mix hm (fun i : Fin m => f (b+i.val))
  (fun i j hij => hf (b+i.val) (b+j.val) (Nat.add_lt_add_left hij b))

theorem cost_seg (u : ℕ → ℝ) : (seg f hf b m hm).cost u =
    (∑ i : Fin m, (f (b+i.val)).cost u) / (m:ℝ) := cost_mix _ _ _ _
theorem mem_seg (a : ℕ) : a ∈ (seg f hf b m hm).S ↔ ∃ i : Fin m, a ∈ (f (b+i.val)).S := by
  simp [seg, mix]
end Pack
end Dodos
end
end

section
open Finset
noncomputable section
namespace Dodos
namespace Ent

/-- The mean of a sequence on a finite interval. -/
def mu (g : ℕ → ℝ) (b n : ℕ) : ℝ := (∑ i : Fin n, g (b + i.val)) / n

theorem partition_mu (g : ℕ → ℝ) (b n m : ℕ) :
    mu g b (n*m) = (∑ i : Fin n, mu g (b + m * i.val) m) / n := by
  unfold mu
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin n × Fin m ≃ Fin (n*m)),
    Fintype.sum_prod_type, ← sum_div, Nat.cast_mul, mul_comm (n : ℝ),
    div_mul_eq_div_div]
  congr 2
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change g (b + (j.val + m * i.val)) = _
  rw [add_comm j.val, ← add_assoc]

theorem mean_shift {n : ℕ} (hn : 0 < n) (X Y : Fin n → ℝ) (c : ℝ)
    (h : ∀ i, X i + c ≤ Y i) :
    (∑ i, X i) / n + c ≤ (∑ i, Y i) / n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  apply (le_div_iff₀ hn').2
  rw [add_mul, div_mul_cancel₀ _ hn'.ne', mul_comm c]
  exact hs

/-- If every merge had excessive gain, the top level would exceed its budget. -/
theorem small_gain (H : ℕ → ℕ → ℝ) (n t : ℕ) (hn : 0 < n)
    (η : ℝ) (start : ℕ)
    (cap : H start t + t * Real.log n < mu (fun i => H i 0) start (n^t) + t * η) :
    ∃ d < t, ∃ b ≥ start,
      H b (d+1) + Real.log n ≤
        (∑ i : Fin n, H (b + n^d * i.val) d) / n + η := by
  by_contra! h
  have growth (d : ℕ) (hd : d ≤ t) (b : ℕ) (hb : start ≤ b) :
      mu (fun i => H i 0) b (n^d) + d * η ≤ H b d + d * Real.log n := by
    induction d generalizing b with
    | zero => rw [pow_zero, mu, Fin.sum_univ_one]; simp
    | succ d ih =>
      have step (i : Fin n) :
          mu (fun a => H a 0) (b + n^d*i.val) (n^d) +
              (d * η - d * Real.log n) ≤ H (b + n^d*i.val) d := by
        have hi := ih (by omega) (b + n^d*i.val) (by omega)
        linarith
      have hs := mean_shift hn _ _ _ step
      rw [pow_succ', partition_mu, Nat.cast_succ]
      linarith [h d hd b hb]
  exact cap.not_ge (growth t le_rfl start le_rfl)

theorem avg_mem (A : Set (ℕ → ℝ)) (hc : Convex ℝ A) {n : ℕ} (hn : 0 < n)
    (x : Fin n → ℕ → ℝ) (hx : ∀ i, x i ∈ A) :
    (fun a => (∑ i, x i a) / (n:ℝ)) ∈ A := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs : ∑ _i : Fin n, (n:ℝ)⁻¹ = 1 := by simp [hn'.ne']
  have hm := hc.sum_mem (fun _ _ => inv_nonneg.mpr hn'.le) hs (fun i _ => hx i)
  convert hm using 1
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, div_eq_mul_inv, mul_comm (n:ℝ)⁻¹]


variable {w : ℕ → ℝ} {k : ℕ → ℕ} (B : BallData w k)

/-- Restrict maximizers to their finite supports. -/
theorem maxima : ∃ U : Pack → ℕ → ℝ, ∀ x, U x ∈ B.A ∧
    (∀ a ∈ x.S, 0 < U x a) ∧ Lives (U x) x.S ∧
    (∀ v ∈ B.A, (∀ a ∈ x.S, 0 < v a) → x.cost v ≤ x.cost (U x)) := by
  refine Classical.axiomOfChoice (r := fun (x : Pack) (u : ℕ → ℝ) =>
    u ∈ B.A ∧ (∀ a ∈ x.S, 0 < u a) ∧ Lives u x.S ∧
    (∀ v ∈ B.A, (∀ a ∈ x.S, 0 < v a) → x.cost v ≤ x.cost u)) ?_
  intro x
  obtain ⟨u, hu, hp, hm, _⟩ :=
    entropy_factor B.A B.closed B.convex B.bounds B.pos x.S x.p x.pos x.one
  let z : ℕ → ℝ := fun a => if a ∈ x.S then u a else 0
  have hz (a : ℕ) (ha : a ∈ x.S) : z a = u a := if_pos ha
  refine ⟨z, B.down u hu z ?_, fun a ha => (hz a ha).symm ▸ hp a ha,
    fun _ h => if_neg h, ?_⟩
  · intro a
    by_cases ha : a ∈ x.S
    · rw [hz a ha]
      exact ⟨(B.bounds u hu a).1, le_rfl⟩
    · simp only [z, if_neg ha]
      exact ⟨le_rfl, (B.bounds u hu a).1⟩
  · intro v hv hv'
    refine (hm v hv hv').trans_eq (sum_congr rfl ?_)
    intro a ha
    rw [hz a ha]

theorem scale_cost (x : Pack) (u v : ℕ → ℝ) (r : ℝ)
    (hr : 0 < r) (hu : ∀ a ∈ x.S, 0 < u a)
    (hv : ∀ a ∈ x.S, 0 < v a) (hle : ∀ a ∈ x.S, u a ≤ r * v a) :
    x.cost u ≤ x.cost v + Real.log r := by
  calc
    x.cost u ≤ ∑ a ∈ x.S, (x.p a * Real.log (v a) + x.p a * Real.log r) := by
      refine sum_le_sum fun a ha => ?_
      rw [← mul_add, add_comm (Real.log _), ← Real.log_mul hr.ne' (hv a ha).ne']
      exact mul_le_mul_of_nonneg_left (Real.log_le_log (hu a ha) (hle a ha)) (x.pos a ha).le
    _ = _ := by rw [sum_add_distrib, ← sum_mul, x.one, one_mul, Pack.cost]

variable (f : ℕ → Pack) (hf : ∀ i j, i < j → ∀ a ∈ (f i).S, ∀ b ∈ (f j).S, a < b)

theorem cost_one (b : ℕ) (u : ℕ → ℝ) :
    (Pack.seg f hf b 1 one_pos).cost u = (f b).cost u := by
  rw [Pack.cost_seg, Fin.sum_univ_one]
  simp

/-- The loss over an N-term average is at least log N + log w. -/
theorem upper (H : ℕ → ℝ)
    (hh : ∀ i, ∀ v ∈ B.A, (∀ a ∈ (f i).S, 0 < v a) → (f i).cost v ≤ H i)
    (b N : ℕ) (hn : 0 < N) (j : ℕ) (hk : N ≤ k j) (hw : 0 < w j)
    (u : ℕ → ℝ) (hu : u ∈ B.A) (hp : ∀ a ∈ (Pack.seg f hf b N hn).S, 0 < u a) :
    (Pack.seg f hf b N hn).cost u + (Real.log N + Real.log (w j)) ≤ mu H b N := by
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  obtain ⟨r, hr, hbudget, hy⟩ := B.split j hk (fun i : Fin N => (f (b+i.val)).S)
    (fun i l hil => hf _ _ (Nat.add_lt_add_left hil b)) u hu
  have step (i : Fin N) : (f (b+i.val)).cost u + (Real.log N + Real.log (w j)) ≤
      H (b+i.val) + ((N:ℝ) * w j * r i - 1) := by
    obtain ⟨v, hv, hle⟩ := hy i
    have hpu (a : ℕ) (ha : a ∈ (f (b+i.val)).S) : 0 < u a :=
      hp a ((Pack.mem_seg f hf b N hn a).mpr ⟨i,ha⟩)
    have hri : 0 < r i := by
      obtain ⟨a, ha⟩ := (f (b+i.val)).ne
      exact pos_of_mul_pos_left ((hpu a ha).trans_le (hle a ha)) (B.bounds v hv a).1
    have hpv (a : ℕ) (ha : a ∈ (f (b+i.val)).S) : 0 < v a :=
      pos_of_mul_pos_right ((hpu a ha).trans_le (hle a ha)) (hr i)
    have hlog := Real.log_le_sub_one_of_pos (mul_pos (mul_pos hn' hw) hri)
    rw [Real.log_mul (mul_pos hn' hw).ne' hri.ne', Real.log_mul hn'.ne' hw.ne'] at hlog
    linarith [scale_cost (f (b+i.val)) u v (r i) hri hpu hpv hle, hh _ v hv hpv]
  rw [Pack.cost_seg]
  apply (mean_shift hn _ _ _ step).trans
  apply div_le_div_of_nonneg_right _ hn'.le
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, mul_assoc, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact add_le_of_nonpos_right (sub_nonpos.mpr
    (by simpa using mul_le_mul_of_nonneg_left hbudget hn'.le))

/-- Flatten n successive segments of common length m. Their optimizing
vectors have separated supports, so averaging loses exactly log n. -/
theorem combine (b n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (U : Pack → ℕ → ℝ) (hU : ∀ x, U x ∈ B.A ∧
      (∀ a ∈ x.S, 0 < U x a) ∧ Lives (U x) x.S ∧
      (∀ v ∈ B.A, (∀ a ∈ x.S, 0 < v a) → x.cost v ≤ x.cost (U x))) :
    let x := Pack.seg f hf b (n*m) (Nat.mul_pos hn hm)
    let C := fun i : Fin n => Pack.seg f hf (b + m*i.val) m hm
    ∃ y ∈ B.A, (∀ a ∈ x.S, 0 < y a) ∧ Lives y x.S ∧
      (∀ l, k l ≤ n → |B.P y l| ≤ 2 * w l) ∧
      (∑ i, (C i).cost (U (C i))) / n ≤ x.cost y + Real.log n := by
  intro x C
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ord : Ordered (fun i => (C i).S) := by
    intro i j hij a ha c hc
    obtain ⟨r, hr⟩ := (Pack.mem_seg f hf _ m hm _).mp ha
    obtain ⟨s, hs⟩ := (Pack.mem_seg f hf _ m hm _).mp hc
    refine hf _ _ ?_ a hr c hs
    have hi := Nat.mul_le_mul_left m (show i.val + 1 ≤ j.val from hij)
    rw [Nat.mul_succ] at hi
    omega
  have mem (a : ℕ) : a ∈ x.S ↔ ∃ i, a ∈ (C i).S := by
    rw [show x = Pack.seg f hf b (n*m) (Nat.mul_pos hn hm) from rfl, Pack.mem_seg]
    constructor
    · rintro ⟨r, hr⟩
      obtain ⟨⟨i,j⟩, rfl⟩ := (finProdFinEquiv : Fin n × Fin m ≃ Fin (n*m)).surjective r
      refine ⟨i, (Pack.mem_seg f hf (b+m*i.val) m hm _).mpr ⟨j, ?_⟩⟩
      change a ∈ (f (b + (j.val + m * i.val))).S at hr
      rwa [add_comm j.val, ← add_assoc] at hr
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := (Pack.mem_seg f hf (b+m*i.val) m hm _).mp hi
      refine ⟨finProdFinEquiv (i,j), ?_⟩
      change a ∈ (f (b + (j.val + m * i.val))).S
      rwa [add_comm j.val, ← add_assoc]
  let z := fun i => U (C i)
  let y := fun a => (∑ i, z i a) / (n:ℝ)
  have hz (i) : z i ∈ B.A := (hU (C i)).1
  have hl (i) : Lives (z i) (C i).S := (hU (C i)).2.2.1
  have eq (i) (a : ℕ) (ha : a ∈ (C i).S) : y a = z i a / (n:ℝ) := by
    unfold y
    rw [Pack.sum_on ord z hl i a ha]
  have hp (a : ℕ) (ha : a ∈ x.S) : 0 < y a := by
    obtain ⟨i, hi⟩ := (mem a).mp ha
    rw [eq i a hi]
    exact div_pos ((hU (C i)).2.1 a hi) hn'
  refine ⟨y, avg_mem _ B.convex hn z hz, hp, ?_,
    fun l hk => B.avg l hn hk _ ord z hz hl, ?_⟩
  · intro a ha
    have hi (i : Fin n) (_ : i ∈ univ) : z i a = 0 :=
      hl i a (fun h => ha ((mem a).mpr ⟨i,h⟩))
    exact (congrArg (fun q : ℝ => q / n) (sum_eq_zero hi)).trans (zero_div _)
  · have hcost : x.cost y = (∑ i, (C i).cost y) / n := by
      change (Pack.seg f hf b (n*m) (Nat.mul_pos hn hm)).cost y = _
      rw [Pack.cost_seg]
      simpa only [C, Pack.cost_seg, mu] using partition_mu (fun j => (f j).cost y) b n m
    have hx (i : Fin n) : (C i).cost (U (C i)) + (-Real.log n) ≤ (C i).cost y := by
      have hg := scale_cost (C i) (z i) y n hn' (hU (C i)).2.1
        (fun a ha => hp a ((mem a).mpr ⟨i, ha⟩)) (by
          intro a ha
          rw [eq i a ha, mul_div_cancel₀ _ hn'.ne'])
      change (C i).cost (z i) + _ ≤ _
      linarith
    rw [hcost]
    have hsh := mean_shift hn _ _ _ hx
    linarith

end Ent

/-- A fixed number of levels suffices, independently of where the blocks
start and how long their individual supports are. -/
theorem low_defect {w : ℕ → ℝ} {k : ℕ → ℕ} (B : BallData w k)
    (f : ℕ → Pack) (hf : ∀ i j, i < j → ∀ a ∈ (f i).S, ∀ b ∈ (f j).S, a < b)
    (n t j : ℕ) (hn : 0 < n) (hkt : n^t ≤ k j) (hw : 0 < w j)
    (η : ℝ) (_heta : 0 < η) (ht : -Real.log (w j) < t * η) (start : ℕ) :
    ∃ (b m : ℕ) (hm : 0 < m), start ≤ b ∧ m ≤ n^t ∧
      ∃ y ∈ B.A, (∀ a ∈ (Pack.seg f hf b m hm).S, 0 < y a) ∧
        Lives y (Pack.seg f hf b m hm).S ∧
        (∀ l, k l ≤ n → |B.P y l| ≤ 2 * w l) ∧
        (∀ u ∈ B.A, (∀ a ∈ (Pack.seg f hf b m hm).S, 0 < u a) →
          (Pack.seg f hf b m hm).cost u - (Pack.seg f hf b m hm).cost y ≤ η) := by
  obtain ⟨U, hU⟩ := Ent.maxima B
  let X (b d : ℕ) := Pack.seg f hf b (n^d) (pow_pos hn d)
  let H (b d : ℕ) := (X b d).cost (U (X b d))
  have hh (i : ℕ) (v : ℕ → ℝ) (hv : v ∈ B.A)
      (hv' : ∀ a ∈ (f i).S, 0 < v a) : (f i).cost v ≤ H i 0 := by
    refine le_trans ?_ ((hU (X i 0)).2.2.2 v hv ?_)
    · unfold X
      simp only [pow_zero]
      exact (Ent.cost_one f hf i v).symm.le
    · intro a ha
      obtain ⟨l, hl⟩ := (Pack.mem_seg f hf i (n^0) _ a).mp ha
      have : l.val = 0 := by
        have h := l.isLt
        have h0 := pow_zero n
        omega
      rw [this, add_zero] at hl
      exact hv' _ hl
  have cap : H start t + t * Real.log n <
      Ent.mu (fun i => H i 0) start (n^t) + t * η := by
    have up := Ent.upper B f hf (fun i => H i 0) hh start (n^t) (pow_pos hn t) j hkt hw
       (U (X start t)) (hU (X start t)).1 (hU (X start t)).2.1
    rw [Nat.cast_pow, Real.log_pow] at up
    change H start t + _ ≤ _ at up
    linarith
  obtain ⟨d, hd, b, hb, hgain⟩ := Ent.small_gain H n t hn η start cap
  have hm := Nat.mul_pos hn (pow_pos hn d)
  have hm' : n*n^d ≤ n^t := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hn hd
  obtain ⟨y, hy, hp, hs, hP, hc⟩ := Ent.combine B f hf b n (n^d) hn (pow_pos hn d) U hU
  refine ⟨b, n*n^d, hm, hb, hm', y, hy, hp, hs, hP, ?_⟩
  intro u hu hu'
  have hle : (Pack.seg f hf b (n*n^d) hm).cost u ≤ H b (d+1) := by
    simp only [← pow_succ'] at hu' ⊢
    exact (hU (X b (d+1))).2.2.2 u hu hu'
  change (∑ i : Fin n, H (b + n^d*i.val) d) / n ≤
    (Pack.seg f hf b (n*n^d) hm).cost y + Real.log n at hc
  linarith
end Dodos
end
end

section
open Finset

namespace Dodos

/-- Mixtures from the original block family with a specified finite set of labels. -/
inductive Realize (f : ℕ → Pack) : Finset ℕ → Pack → Prop
  | base (i : ℕ) : Realize f {i} (f i)
  | mix {n : ℕ} (hn : 0 < n) (x : Fin n → Pack) (ho : Ordered (fun i => (x i).S))
      (I : Fin n → Finset ℕ) (hx : ∀ i, Realize f (I i) (x i)) :
      Realize f (univ.biUnion I) (Pack.mix hn x ho)

end Dodos
end

section
open Finset
noncomputable section
namespace Dodos

def rootProd (y z : ℕ → ℝ) (a : ℕ) : ℝ := Real.sqrt (y a * z a)

structure Approx (p : Pack) (y z : ℕ → ℝ) (η : ℝ) : Prop where
  yn : ∀ a, 0 ≤ y a
  zn : ∀ a, 0 ≤ z a
  small : ∑ a ∈ p.S, y a * z a ≤ 1
  err : ∑ a ∈ p.S, (Real.sqrt (p.p a) - rootProd y z a)^2 ≤ η

variable {w : ℕ → ℝ} {k : ℕ → ℕ}
structure Good (B : BallData w k) (η : ℝ) where
  p : Pack
  y : ℕ → ℝ
  z : ℕ → ℝ
  mem : y ∈ B.A
  yl : Lives y p.S
  zl : Lives z p.S
  dual : ∀ v ∈ B.A, ∑ a ∈ p.S, v a * z a ≤ 1
  near : Approx p y z η

theorem log_error (p u y : ℝ) (hp : 0 < p) (hu : 0 < u) (hy : 0 < y) :
    (Real.sqrt p - Real.sqrt (y * (p / u)))^2 ≤
      p * Real.log u - p * Real.log y + (y * (p / u) - p) := by
  have he : y * (p / u) = p * (y / u) := by ring
  have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (div_pos hy hu))
  rw [Real.log_sqrt (by positivity), Real.log_div hy.ne' hu.ne'] at hl
  have hmul : Real.sqrt p * Real.sqrt (y * (p / u)) = p * Real.sqrt (y / u) := by
    rw [he, Real.sqrt_mul hp.le, ← mul_assoc, Real.mul_self_sqrt hp.le]
  rw [sub_sq, Real.sq_sqrt hp.le, Real.sq_sqrt (by positivity), mul_assoc, hmul]
  nlinarith [mul_le_mul_of_nonneg_left hl hp.le]

theorem get_good (B : BallData w k) (p : Pack) (η : ℝ) (y : ℕ → ℝ)
    (hy : y ∈ B.A) (hyp : ∀ a ∈ p.S, 0 < y a) (hyl : Lives y p.S)
    (h : ∀ u ∈ B.A, (∀ a ∈ p.S, 0 < u a) → p.cost u - p.cost y ≤ η) :
    ∃ g : Good B η, g.p = p ∧ g.y = y := by
  obtain ⟨u,hu,hup,_,hdual⟩ := entropy_factor B.A B.closed B.convex B.bounds B.pos p.S p.p p.pos p.one
  let z (a : ℕ) := if a ∈ p.S then p.p a / u a else 0
  have hz (a) (ha : a ∈ p.S) : z a = p.p a / u a := if_pos ha
  have hd (v : ℕ → ℝ) (hv : v ∈ B.A) : (∑ a ∈ p.S, v a * z a) ≤ 1 := by
    refine le_trans (sum_congr rfl (g := fun a => v a * (p.p a / u a)) ?_).le (hdual v hv)
    intro a ha
    rw [hz a ha]
  have he : Approx p y z η := by
    refine ⟨fun i => (B.bounds y hy i).1, ?_, hd y hy, ?_⟩
    · intro a
      unfold z
      split_ifs with ha
      · exact (div_pos (p.pos a ha) (hup a ha)).le
      · exact le_rfl
    calc
      _ ≤ ∑ a ∈ p.S, (p.p a * Real.log (u a) - p.p a * Real.log (y a) + (y a * z a - p.p a)) := by
        refine sum_le_sum fun a ha => ?_
        rw [rootProd, hz a ha]
        exact log_error _ _ _ (p.pos a ha) (hup a ha) (hyp a ha)
      _ ≤ η := by
        rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, p.one]
        have h₁ := h u hu hup
        unfold Pack.cost at h₁
        linarith [hd y hy]
  exact ⟨⟨p,y,z,hy,hyl,fun _ ha => if_neg ha,hd,he⟩,rfl,rfl⟩

theorem cross_cs (S : Finset ℕ) (f g : ℕ → ℝ) (a b r : ℝ)
    (hf : ∑ i ∈ S, (f i)^2 ≤ a) (hg : ∑ i ∈ S, (g i)^2 ≤ b)
    (hr : 0 < r) (hab : a * b ≤ r^2) : ∑ i ∈ S, f i * g i ≤ r := by
  have h := (sum_mul_sq_le_sq_mul_sq S f g).trans <|
    (mul_le_mul hf hg (sum_nonneg fun _ _ => sq_nonneg _) ((sum_nonneg fun _ _ => sq_nonneg _).trans hf)).trans hab
  exact le_of_sq_le_sq h hr.le

theorem separated {p q : Pack} {y z Y Z : ℕ → ℝ} {r a b : ℝ}
    (hp : Approx p y z (r^2)) (hq : Approx q Y Z (r^2))
    (hr : 0 < r) (hab : a * b ≤ r^2)
    (h₁ : ∑ i ∈ q.S, y i * Z i ≤ a) (h₂ : ∑ i ∈ p.S, Y i * z i ≤ b) :
    ∑ i ∈ p.S ∩ q.S, Real.sqrt (p.p i) * Real.sqrt (q.p i) ≤ 3*r := by
  let T := p.S ∩ q.S
  have l : T ⊆ p.S := inter_subset_left
  have h : T ⊆ q.S := inter_subset_right
  have h₃ := cross_cs T (fun i => Real.sqrt (p.p i) - rootProd y z i)
      (fun i => Real.sqrt (q.p i)) (r^2) 1 r
      ((sum_le_sum_of_subset_of_nonneg l (fun _ _ _ => sq_nonneg _)).trans hp.err)
      ((sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)).trans
        ((sum_congr rfl (fun i hi => Real.sq_sqrt (q.pos i hi).le)).trans q.one).le)
      hr (by simp)
  have h₄ := cross_cs T (rootProd y z) (fun i => Real.sqrt (q.p i) - rootProd Y Z i) 1 (r^2) r
      ((sum_le_sum_of_subset_of_nonneg l (fun _ _ _ => sq_nonneg _)).trans
        ((sum_congr rfl (fun i _ => Real.sq_sqrt (mul_nonneg (hp.yn i) (hp.zn i)))).le.trans hp.small))
      ((sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)).trans hq.err)
      hr (by simp)
  have h₅ := cross_cs T (rootProd y Z) (rootProd Y z) a b r
      ((sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)).trans
        ((sum_congr rfl (fun i _ => Real.sq_sqrt (mul_nonneg (hp.yn i) (hq.zn i)))).le.trans h₁))
      ((sum_le_sum_of_subset_of_nonneg l (fun _ _ _ => sq_nonneg _)).trans
        ((sum_congr rfl (fun i _ => Real.sq_sqrt (mul_nonneg (hq.yn i) (hp.zn i)))).le.trans h₂))
      hr hab
  rw [show 3*r = r+r+r by ring]
  refine le_trans ?_ (add_le_add (add_le_add h₃ h₄) h₅)
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine (sum_congr rfl ?_).le
  intro i _
  dsimp [rootProd]
  rw [Real.sqrt_mul (hp.yn i), Real.sqrt_mul (hq.yn i), Real.sqrt_mul (hp.yn i),
    Real.sqrt_mul (hq.yn i)]
  ring

end Dodos
end
end

section
open Finset
noncomputable section
namespace Dodos
variable {w : ℕ → ℝ} {k : ℕ → ℕ} {B : BallData w k} {η : ℝ} {s : ℕ}

def Strong (B : BallData w k) : Prop :=
  ∀ j, ∀ {n : ℕ}, n ≤ k j → ∀ E : Fin n → Finset ℕ, Ordered E →
  ∀ x ∈ B.A, ∃ r : Fin n → ℝ, (∀ i, 0 ≤ r i) ∧ w j * (∑ i, r i) ≤ B.P x j ∧
    ∀ i, ∃ y ∈ B.A, ∀ a ∈ E i, x a ≤ r i * y a

def Ysum (g : Fin s → Good B η) (a : ℕ) := ∑ i, (g i).y a
def Zavg (g : Fin s → Good B η) (a : ℕ) := (∑ i, (g i).z a) / (s:ℝ)

variable (hs : 0 < s) (g : Fin s → Good B η)
    (ho : Ordered (fun i => (g i).p.S))

theorem near_mix :
    Approx (Pack.mix hs (fun i => (g i).p) ho) (Ysum g) (Zavg g) η := by
  have sr : 0 < (s:ℝ) := by positivity
  refine ⟨fun a => sum_nonneg (fun i _ => (g i).near.yn a),
    fun a => div_nonneg (sum_nonneg (fun i _ => (g i).near.zn a)) sr.le, ?_, ?_⟩
  · rw [show (Pack.mix hs (fun i => (g i).p) ho).S =
      univ.biUnion (fun i => (g i).p.S) from rfl, sum_biUnion (Pack.dj ho)]
    calc
      _ ≤ ∑ _i : Fin s, (1 / (s:ℝ)) := by
        refine sum_le_sum fun i _ => ?_
        refine le_trans ?_ (div_le_div_of_nonneg_right (g i).near.small sr.le)
        rw [sum_div]
        refine sum_le_sum fun a ha => ?_
        rw [Ysum,Zavg,Pack.sum_on ho _ (fun j => (g j).yl) i a ha,
          Pack.sum_on ho _ (fun j => (g j).zl) i a ha, mul_div_assoc]
      _ = 1 := by simp [hs.ne']
  · rw [show (Pack.mix hs (fun i => (g i).p) ho).S =
      univ.biUnion (fun i => (g i).p.S) from rfl, sum_biUnion (Pack.dj ho)]
    calc
      _ ≤ ∑ _i : Fin s, η / (s:ℝ) := by
        refine sum_le_sum fun i _ => ?_
        refine le_trans ?_ (div_le_div_of_nonneg_right (g i).near.err sr.le)
        rw [sum_div]
        refine sum_le_sum fun a ha => ?_
        rw [Pack.on_mix hs _ ho i a ha, rootProd, Ysum, Zavg,
          Pack.sum_on ho _ (fun j => (g j).yl) i a ha,
          Pack.sum_on ho _ (fun j => (g j).zl) i a ha,
          ← mul_div_assoc, Real.sqrt_div ((g i).p.pos a ha).le,
          Real.sqrt_div (mul_nonneg ((g i).near.yn a) ((g i).near.zn a)),
          ← sub_div, div_pow, Real.sq_sqrt sr.le, rootProd]
      _ = η := by simp [mul_div_cancel₀ _ sr.ne']

theorem left_pair (st : Strong B) (hw : 0 < w 0) (hk : s ≤ k 0)
    (a : Good B η) (ha : B.P a.y 0 ≤ 2 * w 0) :
    (∑ i ∈ (Pack.mix hs (fun i => (g i).p) ho).S, a.y i * Zavg g i) ≤ 2 / (s:ℝ) := by
  obtain ⟨t, ht, hu, hv⟩ := st 0 hk _ ho a.y a.mem
  have hb : ∑ i, t i ≤ 2 := by
    apply le_of_mul_le_mul_left _ hw
    rw [mul_comm (w 0) 2]
    exact hu.trans ha
  rw [show (Pack.mix hs (fun i => (g i).p) ho).S =
      univ.biUnion (fun i => (g i).p.S) from rfl, sum_biUnion (Pack.dj ho)]
  refine le_trans ?_ (div_le_div_of_nonneg_right hb (by positivity))
  rw [sum_div]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨y, hy, hy'⟩ := hv i
  have bound : (∑ b ∈ (g i).p.S, t i * (y b * (g i).z b)) ≤ t i := by
    rw [← mul_sum]
    exact mul_le_of_le_one_right (ht i) ((g i).dual y hy)
  refine le_trans ?_ (div_le_div_of_nonneg_right bound (by positivity))
  rw [sum_div]
  refine sum_le_sum fun b h => ?_
  rw [Zavg, Pack.sum_on ho _ (fun j => (g j).zl) i b h, ← mul_div_assoc, ← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hy' b h)
    ((g i).near.zn b)) (by positivity)


include ho in
theorem right_pair (L : ℝ) (hl : 1 ≤ L)
    (hp : ∀ N, (∑ j ∈ range N, (∑ i, B.P (g i).y j)^2) ≤ L^2) (a : Good B η) :
    ∑ b ∈ a.p.S, Ysum g b * a.z b ≤ L := by
  have hL : 0 < L := by linarith
  have hub (b : ℕ) : (∑ i, (g i).y b) ≤ L := by
    by_cases H : ∃ i, b ∈ (g i).p.S
    · obtain ⟨i,hb⟩ := H
      rw [Pack.sum_on ho _ (fun j => (g j).yl) i b hb]
      exact (B.bounds _ (g i).mem b).2.trans hl
    push Not at H
    rw [sum_eq_zero fun i _ => (g i).yl b (H i)]
    exact hL.le
  have hy := B.assemble (fun i => (g i).y) (fun i => (g i).mem) L hL hub hp
  have h := a.dual _ hy
  rw [← div_le_one hL, sum_div]
  unfold Ysum
  simpa only [div_mul_eq_mul_div] using h

end Dodos
end
end

section
open Finset OMA.S_mo_12420

noncomputable section

namespace Dodos

namespace Transport

lemma energy (x : Hilbert) (S : Finset ℕ) (h : Lives x S) :
    ∑ i ∈ S, x i ^ 2 = ‖x‖ ^ 2 := by
  have hx := lp.hasSum_norm (p := 2) (by norm_num) x
  have he : HasSum (fun i => x i ^ 2) (‖x‖ ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using hx
  exact (hasSum_sum_of_ne_finset_zero (s := S)
    (f := fun i => x i ^ 2) (fun i hi => by simp [h i hi])).unique he

def test (a : Pack) (x : Hilbert) : ℝ := ∑ i ∈ a.S, Real.sqrt (a.p i) * |x i|

lemma test_le (a : Pack) (x : Hilbert) : test a x ≤ ‖x‖ := by
  have hy : (∑ i ∈ a.S, Real.sqrt (a.p i) ^ 2) = 1 := by
    refine (sum_congr rfl fun i hi => Real.sq_sqrt (a.pos i hi).le).trans a.one
  have hx : (∑ i ∈ a.S, |x i| ^ 2) ≤ ‖x‖ ^ 2 := by
    simpa [Real.norm_eq_abs, sq_abs] using lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) x a.S
  have hcs := sum_mul_sq_le_sq_mul_sq a.S (fun i => Real.sqrt (a.p i)) (fun i => |x i|)
  rw [hy, one_mul] at hcs
  exact le_of_sq_le_sq (hcs.trans hx) (norm_nonneg _)

lemma test_add (a : Pack) (x y : Hilbert) : test a (x+y) ≤ test a x + test a y := by
  unfold test
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [lp.coeFn_add, Pi.add_apply, ← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.sqrt_nonneg _)

lemma test_scale (a : Pack) (c : ℝ) (x : Hilbert) : test a (c • x) = ‖c‖ * test a x := by
  unfold test
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs]
  ring

def scores (H : Set Pack) (d : ℝ) (x : Hilbert) : Set ℝ :=
  insert (d * ‖x‖) ((fun a => test a x) '' H)

def val (H : Set Pack) (d : ℝ) (x : Hilbert) : ℝ := sSup (scores H d x)

lemma floor_mem (H : Set Pack) (d : ℝ) (x : Hilbert) :
    d * ‖x‖ ∈ scores H d x := Set.mem_insert _ _

lemma val_le {H : Set Pack} {d z : ℝ} {x : Hilbert} (hl : d * ‖x‖ ≤ z)
    (ht : ∀ a ∈ H, test a x ≤ z) : val H d x ≤ z := by
  apply csSup_le (Set.nonempty_of_mem (floor_mem H d x))
  rintro _ (rfl | ⟨a, ha, rfl⟩)
  · exact hl
  · exact ht a ha

lemma scores_bound (H : Set Pack) {d : ℝ} (hd : d ≤ 1) (x : Hilbert) :
    ‖x‖ ∈ upperBounds (scores H d x) := by
  rintro _ (rfl | ⟨a, _, rfl⟩)
  · exact mul_le_of_le_one_left (norm_nonneg _) hd
  · exact test_le a x

lemma floor_le (H : Set Pack) {d : ℝ} (hd : d ≤ 1) (x : Hilbert) :
    d * ‖x‖ ≤ val H d x := le_csSup ⟨_, scores_bound H hd x⟩ (floor_mem H d x)

lemma test_le_val {H : Set Pack} {d : ℝ} (hd : d ≤ 1) (x : Hilbert) {a : Pack}
    (ha : a ∈ H) : test a x ≤ val H d x :=
  le_csSup ⟨_, scores_bound H hd x⟩ (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ ha))

lemma val_upper (H : Set Pack) {d : ℝ} (hd : d ≤ 1) (x : Hilbert) :
    val H d x ≤ ‖x‖ :=
  val_le (mul_le_of_le_one_left (norm_nonneg _) hd) (fun a _ => test_le a x)

def q (H : Set Pack) (d : ℝ) (hd : d ≤ 1) (hpos : 0 < d) : Seminorm ℝ Hilbert := by
  refine Seminorm.ofSMulLE (val H d) ?_ ?_ ?_
  · have hl := floor_le H hd 0
    have hu := val_upper H hd 0
    rw [norm_zero, mul_zero] at hl
    rw [norm_zero] at hu
    exact le_antisymm hu hl
  · intro x y
    refine val_le ?_ fun a ha => (test_add a x y).trans
      (add_le_add (test_le_val hd x ha) (test_le_val hd y ha))
    refine (mul_le_mul_of_nonneg_left (norm_add_le x y) hpos.le).trans ?_
    rw [mul_add]
    exact add_le_add (floor_le H hd x) (floor_le H hd y)
  · intro c x
    refine val_le ?_ ?_
    · rw [norm_smul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (floor_le H hd x) (norm_nonneg _)
    · intro a ha
      rw [test_scale]
      exact mul_le_mul_of_nonneg_left (test_le_val hd x ha) (norm_nonneg _)

/-- The entries of a pack specify the squared coordinates of a unit vector. -/
def Carries (x : Hilbert) (a : Pack) := ∀ i, x i ^ 2 = a.restrict i

lemma Carries.lives {x : Hilbert} {a : Pack} (h : Carries x a) : Lives x a.S := by
  intro i hi
  have hs := (h i).trans (a.restrict_live i hi)
  exact sq_eq_zero_iff.mp hs

lemma Carries.unit {x : Hilbert} {a : Pack} (h : Carries x a) : ‖x‖ = 1 := by
  have hs : ‖x‖ ^ 2 = 1 := by
    rw [← energy x a.S h.lives, ← a.one]
    exact sum_congr rfl (fun i hi => (h i).trans (a.restrict_eq i hi))
  nlinarith [norm_nonneg x]

lemma Carries.self {x : Hilbert} {a : Pack} (h : Carries x a) : test a x = 1 := by
  unfold test
  refine (sum_congr rfl ?_).trans a.one
  intro i hi
  rw [← Real.sqrt_sq_eq_abs, h i, a.restrict_eq i hi, Real.mul_self_sqrt (a.pos i hi).le]

lemma Carries.cross {x : Hilbert} {b : Pack} (h : Carries x b) (a : Pack) :
    test a x = ∑ i ∈ a.S ∩ b.S, Real.sqrt (a.p i) * Real.sqrt (b.p i) := by
  unfold test
  refine (sum_subset (inter_subset_left (s₁ := a.S) (s₂ := b.S)) ?_).symm.trans ?_
  · intro i hi hmiss
    have hout : i ∉ b.S := fun h' => hmiss (mem_inter.mpr ⟨hi,h'⟩)
    simp [h.lives i hout]
  · refine sum_congr rfl fun i hi => ?_
    rw [← Real.sqrt_sq_eq_abs, h i, b.restrict_eq i (mem_inter.mp hi).2]

lemma carries_mix {n : ℕ} (hn : 0 < n) (x : Fin n → Pack)
    (ho : Ordered (fun i => (x i).S)) (v : Fin n → Hilbert) (hv : ∀ i, Carries (v i) (x i)) :
    Carries ((Real.sqrt n)⁻¹ • ∑ i, v i) (Pack.mix hn x ho) := by
  intro a
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_sum, Finset.sum_apply,
      mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  by_cases h : a ∈ (Pack.mix hn x ho).S
  · rw [Pack.restrict_eq _ _ h]
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
    rw [Pack.sum_on ho (fun j => ⇑(v j)) (fun j => (hv j).lives) i a hi, hv i a,
      Pack.restrict_eq _ _ hi, Pack.on_mix hn x ho i a hi, div_eq_mul_inv, mul_comm]
  · rw [Pack.restrict_live _ _ h]
    have h0 (i : Fin n) : v i a = 0 :=
      (hv i).lives a (fun ha => h (mem_biUnion.mpr ⟨i, mem_univ i, ha⟩))
    simp [h0]

def spanAt (v : ℕ → Hilbert) (I : Finset ℕ) := Submodule.span ℝ (v '' (I : Set ℕ))

lemma spanAt_mono (v : ℕ → Hilbert) {I J : Finset ℕ} (h : I ⊆ J) :
    spanAt v I ≤ spanAt v J :=
  Submodule.span_mono (Set.image_mono (show (I : Set ℕ) ⊆ (J : Set ℕ) from h))

lemma realization {f : ℕ → Pack} {v : ℕ → Hilbert}
    (hbase : ∀ i, ∃ w ∈ spanAt v {i}, Carries w (f i))
    {I : Finset ℕ} {a : Pack} (h : Realize f I a) :
    ∃ x ∈ spanAt v I, Carries x a := by
  induction h with
  | base i => exact hbase i
  | mix hn x ho I _ ih =>
    choose w hw hs using ih
    refine ⟨_, ?_, carries_mix hn x ho w hs⟩
    apply Submodule.smul_mem
    refine Submodule.sum_mem _ fun i _ => ?_
    have hsub : I i ⊆ univ.biUnion I := fun a ha => mem_biUnion.mpr ⟨i, mem_univ i, ha⟩
    exact spanAt_mono v hsub (hw i)

lemma block_packs (v : ℕ → Hilbert) (hv : SeminormalizedBlocks v) :
    ∃ f : ℕ → Pack,
      (∀ i j, i < j → ∀ a ∈ (f i).S, ∀ b ∈ (f j).S, a < b) ∧
      ∀ i, ∃ w ∈ spanAt v {i}, Carries w (f i) := by
  obtain ⟨⟨_, _, hlo, hbounds⟩, cut, hc, hcut⟩ := hv
  let w (i : ℕ) := ‖v i‖⁻¹ • v i
  have hw (i : ℕ) : ‖w i‖ = 1 := by
    have hvpos := hlo.trans_le (hbounds i).1
    rw [show w i = ‖v i‖⁻¹ • v i from rfl, norm_smul, norm_inv, Real.norm_of_nonneg hvpos.le,
      inv_mul_cancel₀ hvpos.ne']
  let S (i : ℕ) := (Ico (cut i) (cut (i + 1))).filter (fun j => w i j ≠ 0)
  have hl (i : ℕ) : Lives (w i) (S i) := by
    intro j hj
    by_contra hne
    have hvnz : v i j ≠ 0 := by
      intro hz
      apply hne
      simp [w, lp.coeFn_smul, hz]
    exact hj (mem_filter.mpr ⟨mem_Ico.mpr (hcut i j hvnz), hne⟩)
  let f : ℕ → Pack := fun i =>
    { S := S i
      p := fun j => (w i j) ^ 2
      pos := fun _ hj => sq_pos_of_ne_zero (mem_filter.mp hj).2
      one := by
        rw [energy (w i) (S i) (hl i), hw, one_pow] }
  refine ⟨f, ?_, ?_⟩
  · intro i j hij a ha b hb
    have hia := mem_Ico.mp (mem_filter.mp (show a ∈ S i from ha)).1
    have hjb := mem_Ico.mp (mem_filter.mp (show b ∈ S j from hb)).1
    exact hia.2.trans_le ((hc.monotone (show i + 1 ≤ j from hij)).trans hjb.1)
  · intro i
    refine ⟨w i, ?_, ?_⟩
    · apply Submodule.smul_mem
      exact Submodule.subset_span (Set.mem_image_of_mem v (by simp))
    · intro j
      by_cases hj : j ∈ (f i).S
      · exact ((f i).restrict_eq j hj).symm
      · rw [(f i).restrict_live j hj, hl i j hj, zero_pow two_ne_zero]

end Transport

open Transport

/-- Turn the separation of two classes of probability lists into distortion on
a single admissible set of positions in an arbitrary block sequence. -/
theorem transport (C : ℝ) (hc : 1 ≤ C) (H L : Set Pack)
    (hsep : ∀ a ∈ H, ∀ b ∈ L,
      (∑ i ∈ a.S ∩ b.S, Real.sqrt (a.p i) * Real.sqrt (b.p i)) < 1 / (2 * C))
    (hreach : ∀ (f : ℕ → Pack)
        (_hf : ∀ i j, i < j → ∀ a ∈ (f i).S, ∀ b ∈ (f j).S, a < b),
        ∃ I J : Finset ℕ, ∃ a ∈ H, ∃ b ∈ L,
          (∀ i ∈ I ∪ J, (I ∪ J).card ≤ i + 1) ∧ Realize f I a ∧ Realize f J b) :
    ¬ AsymptoticallyNondistortable C := by
  let d := 1 / (2 * C)
  have hC : 0 < C := zero_lt_one.trans_le hc
  have hd : d ≤ 1 := (div_le_iff₀ (by positivity : 0 < 2 * C)).mpr (by linarith)
  have hdpos : 0 < d := by unfold d; positivity
  let Q := q H d hd hdpos
  have hQ : EquivalentNorm Q :=
    ⟨d, 1, hdpos, zero_lt_one, fun x => ⟨floor_le H hd x, by
      rw [one_mul]
      exact val_upper H hd x⟩⟩
  intro h
  obtain ⟨v, hv, htest⟩ := h Q hQ
  obtain ⟨f, hf, hbase⟩ := block_packs v hv
  obtain ⟨I, J, a, ha, b, hb, hs, hra, hrb⟩ := hreach f hf
  obtain ⟨x, hx, hx'⟩ := realization hbase hra
  obtain ⟨y, hy, hy'⟩ := realization hbase hrb
  have hi : I ⊆ I ∪ J := subset_union_left
  have hj : J ⊆ I ∪ J := subset_union_right
  have hratio := htest (I ∪ J) hs x (spanAt_mono v hi hx) y (spanAt_mono v hj hy)
    hx'.unit hy'.unit
  have hxq : 1 ≤ Q x := hx'.self.symm.le.trans (test_le_val hd x ha)
  have hyq : Q y ≤ d := by
    refine val_le (by rw [hy'.unit, mul_one]) ?_
    intro a' ha'
    rw [hy'.cross a']
    exact (hsep a' ha' b hb).le
  have hypos : 0 < Q y := by
    have hs' := floor_le H hd y
    rw [hy'.unit, mul_one] at hs'
    exact hdpos.trans_le hs'
  have hu := (div_le_iff₀ hypos).mp hratio
  have hmid : C * d = 1 / 2 := by
    unfold d
    field_simp
  linarith only [hxq, hu, hmid, mul_le_mul_of_nonneg_left hyq hC.le]

end Dodos
end
end

section
open Finset OMA.S_mo_12420
noncomputable section
namespace Dodos

variable {w : ℕ → ℝ} {k : ℕ → ℕ} {r L : ℝ} {s : ℕ}
structure Piece (B : BallData w k) (r : ℝ) (f : ℕ → Pack) where
  g : Good B (r^2)
  I : Finset ℕ
  real : Realize f I g.p
  cover : ∀ a ∈ g.p.S, ∃ i ∈ I, a ∈ (f i).S

def High (B : BallData w k) (r : ℝ) : Set Pack :=
  {p | ∃ a : Good B (r^2), a.p = p ∧ B.P a.y 0 ≤ 2 * w 0}

def Low (B : BallData w k) (r L : ℝ) (s : ℕ) (hs : 0 < s) : Set Pack :=
  {p | ∃ g : Fin s → Good B (r^2), ∃ ho : Ordered (fun i => (g i).p.S),
    Pack.mix hs (fun i => (g i).p) ho = p ∧
    (∀ N, (∑ j ∈ range N, (∑ i, B.P (g i).y j)^2) ≤ L^2)}

def Scales (w : ℕ → ℝ) (k : ℕ → ℕ) (r : ℝ) : Prop :=
  ∀ M : ℕ, ∃ n t j : ℕ, 0 < n ∧ n^t ≤ k j ∧ -Real.log (w j) < t * r^2 ∧
    ∀ l < M, k l ≤ n

variable (B : BallData w k) (hr : 0 < r) (hw : ∀ j, 0 < w j) (scale : Scales w k r)
    (f : ℕ → Pack) (hf : ∀ i j, i < j → ∀ a ∈ (f i).S, ∀ b ∈ (f j).S, a < b)

include hr hw scale hf in
theorem get_piece (M : ℕ) : ∃ D : ℕ, ∀ start : ℕ, ∃ x : Piece B r f,
    x.I.card ≤ D ∧ (∀ i ∈ x.I, start ≤ i) ∧
    ∀ l < M, |B.P x.g.y l| ≤ 2 * w l := by
  obtain ⟨n,t,j,hn,hk,ht,hl⟩ := scale M
  refine ⟨n^t, fun start => ?_⟩
  obtain ⟨b,m,hm,hb,hmt,y,hy,hyp,hyl,head,defect⟩ :=
    low_defect B f hf n t j hn hk (hw j) (r^2) (by positivity) ht start
  obtain ⟨g,hg,hgy⟩ := get_good B _ (r^2) y hy hyp hyl defect
  let I : Fin m → Finset ℕ := fun i => {b+i.val}
  let T := univ.biUnion I
  have hmT (a) : a ∈ T ↔ ∃ i : Fin m, a = b+i.val := by simp [T, I]
  have real : Realize f T g.p := by
    rw [hg]
    exact .mix hm (fun i => f (b+i.val))
      (fun i j hij => hf (b+i.val) (b+j.val) (Nat.add_lt_add_left hij b)) I
      (fun i => .base _)
  have cov : ∀ a ∈ g.p.S, ∃ i ∈ T, a ∈ (f i).S := by
    rw [hg]
    intro a ha
    obtain ⟨i,hi⟩ := (Pack.mem_seg _ _ _ _ _ _).mp ha
    exact ⟨_,(hmT _).mpr ⟨i,rfl⟩,hi⟩
  refine ⟨⟨g,T,real,cov⟩, ?_, ?_, ?_⟩
  · refine le_trans (card_biUnion_le) ?_
    simpa [I] using hmt
  · intro a ha
    obtain ⟨i,rfl⟩ := (hmT a).mp ha
    omega
  · intro l h
    change |B.P g.y l| ≤ _
    rw [hgy]
    exact head _ (hl l h)


include hr hw scale hf in
theorem reachable (δ : ℝ) (hs : 0 < s) (hd : 0 < δ)
    (hw2 : ∀ N, ∑ j ∈ range N, (w j)^2 ≤ 2*δ^2)
    (hb : 2 * (s : ℝ) + 20 * (s : ℝ)^2 * δ^2 ≤ L^2) :
    ∃ I J : Finset ℕ, ∃ a ∈ High B r, ∃ b ∈ Low B r L s hs,
      (∀ i ∈ I ∪ J, (I ∪ J).card ≤ i+1) ∧ Realize f I a ∧ Realize f J b := by
  have gen := get_piece B hr hw scale f hf
  obtain ⟨extra, first⟩ := gen 1
  let p (x : Piece B r f) := B.P x.g.y
  have small : ∀ M : ℕ, ∃ D : ℕ, ∀ start : ℕ, ∃ x : Piece B r f,
      x.I.card ≤ D ∧ (∀ i ∈ x.I, start ≤ i) ∧
      ∑ j ∈ range M, (p x j)^2 ≤ 8 * δ^2 := by
    intro M
    obtain ⟨D,hD⟩ := gen M
    refine ⟨D, fun start => ?_⟩
    obtain ⟨x,hx,hx',h⟩ := hD start
    refine ⟨x,hx,hx',?_⟩
    calc
      _ ≤ ∑ j ∈ range M, 4 * (w j)^2 := by
        refine sum_le_sum fun j hj => ?_
        have hh := h j (mem_range.mp hj)
        have hj' := sq_le_sq.mpr (hh.trans (le_abs_self _))
        unfold p
        nlinarith
      _ ≤ _ := by rw [← mul_sum]; linarith [hw2 M]
  obtain ⟨xs,order,far,ps⟩ := profile_selection p Piece.I s δ hs hd
    (fun x => B.budget _ x.g.mem) small extra
  let g := fun i => (xs i).g
  let J := univ.biUnion fun i => (xs i).I
  let start := (∑ i, (xs i).I.card) + extra
  obtain ⟨u,hu,hu',hu0⟩ := first start
  have ho : Ordered (fun i => (g i).p.S) := by
    intro i j hij a ha b' hb'
    obtain ⟨a',hia,hfa⟩ := (xs i).cover a ha
    obtain ⟨b'',hjb,hfb⟩ := (xs j).cover b' hb'
    exact hf _ _ (order i j hij _ hia _ hjb) _ hfa _ hfb
  refine ⟨u.I,J,u.g.p,⟨u.g,rfl,(le_abs_self _).trans (hu0 0 (by decide))⟩,
    Pack.mix hs (fun i => (g i).p) ho, ⟨g,ho,rfl,fun N => (ps N).trans hb⟩,
    ?_,u.real,.mix hs _ ho (fun i => (xs i).I) (fun i => (xs i).real)⟩
  intro a ha
  have hc : (u.I ∪ J).card ≤ start := by
    refine (card_union_le _ _).trans ?_
    unfold start
    rw [Nat.add_comm _ extra]
    exact Nat.add_le_add hu card_biUnion_le
  refine hc.trans (Nat.le_succ_of_le ?_)
  rcases mem_union.mp ha with h|h
  · exact hu' a h
  · obtain ⟨i,_,hi⟩ := mem_biUnion.mp h
    exact far i a hi


/-- Every proposed uniform constant fails, even on these admissible block spans. -/
theorem arbitrary (C : ℝ) (hc : 1 ≤ C) : ¬ AsymptoticallyNondistortable C := by
  obtain ⟨s,δ,ρ,R,w',k',hs,hd,hρ,hR,hc',hscale,hsize,hw',hw1,hw2,hk,hpow⟩ := params C hc
  obtain ⟨D, hD⟩ := makeBallStrong w' k' hw' hw1
  refine transport C hc (High D ρ) (Low D ρ R s hs) ?_
    (fun f' hf' => reachable D hρ hw' hpow f' hf' δ hs hd hw2 hsize)
  rintro _ ⟨a,rfl,ha⟩ _ ⟨g,ho,rfl,hg⟩
  exact lt_of_le_of_lt (separated a.near (near_mix hs g ho) hρ hscale
    (left_pair hs g ho hD (hw' 0) hk a ha) (right_pair g ho R hR hg a)) hc'

theorem negative : ¬ ((∃ C : ℝ, 1 ≤ C ∧ AsymptoticallyNondistortable C) ∧
    (∀ ε : ℝ, 0 < ε → AsymptoticallyNondistortable (1 + ε))) := by
  rintro ⟨⟨C,hc,h⟩,_⟩
  exact arbitrary C hc h

end Dodos
end
end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_12420.main) := by
  exact Dodos.negative
