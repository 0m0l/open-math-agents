import OMAStatements.S_wp_rota_s_basis_conjecture

-- Credit: @yuka30240

/-!
# Rota via two levels of donor choice and contraction of the exceptional rank

A proper flat containing at most n^2 / 1000 of the inputs can be
quadratically larger than in a linear excess criterion. Choose F of
maximum 25 times size minus n times rank among nonspanning subsets
of the input. H1 is the rectangular seed. H2 concerns activating a
single new token with this seed in place. H3 is the residual problem.
The arithmetic, optimization over F, iteration, and transfer are below.

Here is the intended construction for H2. Use freely added placeholders
for inactive tokens, truncated to rank n. Keep F fixed. An auxiliary
operation on a cell of row i replaces its token by another one of row i,
restoring all auxiliary columns to bases. Ban all fixed positions as
donors, and charge a budget for any further forbidden columns. At level
zero use a single exchange or a cycle in i through two columns z,w
together with a second row exchange between z,w.

All proportions are measured in thousandths. In row i count the nonfixed
cells failing at budget 165 or 410, subtract the fixed count in this row
and truncate below at zero, giving x i and y i. Count ordered pairs v,z
in the row with v failing at its smaller available budget, z failing at
410. Outside the excluded columns, a third column w and a second row
supply the cycle unless one of four off-diagonal cell tests is blocked
by a hyperplane. This gives the joint cost in H2. Let g,h count regular
auxiliary columns with at most 151 or 400 exceptional cells respectively,
including fixed ones. The activation column is counted as irregular.
Charge one extra column to the first moment estimates. A uniform
allowance of 2.1 in thousandths covers this and the two fixed counts.

The numbers r i are normalized ranks over F of cells still blocked at
level i+1 with budget 73. An arrival in a regular column must be spanned
by the blocked positions there. Otherwise refresh a supporting position,
then if necessary a second one avoiding the hyperplane. Count independent
arrivals over F to get the rank inequalities. The next fractions u,v of
regular columns use cutoff 50. Use the second of these pools thereafter.
This costs 2,5,11,23,35,47,... auxiliary columns. At activation the two
operations can have levels 5+j and 3. Three extra slots cover the
activation column and rounding.

The rectangular result is Theorem 1.1 of S. Mani and P. Mittal,
A linear bound for the rectangular Rota basis problem (2026).
The activation idea is related to S. G. Creadore, Transversal bases
in matroids with small proper flats, doi:10.5281/zenodo.25288935.
-/

namespace OMA.R_wp_rota_s_basis_conjecture_R3

/-- Arrange a prescribed low rank part of the input. Extend its
row intersections to bases of its restriction and use the rectangular
rainbow bases theorem, then discard the padding. -/
def H1 : Prop :=
  ∀ (M : Matroid ℕ) (n : ℕ), 10000 ≤ n → M.eRank = n →
    ∀ B : Fin n → Set ℕ, (∀ i, M.IsBase (B i)) → Pairwise (Function.onFun Disjoint B) →
    ∀ F ⊆ ⋃ i, B i, 40*(M.eRk F).toNat ≤ n →
    ∃ A : Fin n → Fin n → ℕ, (∀ i, Set.range (A i) = B i) ∧
      ∀ z, M.Indep (F ∩ Set.range fun i => A i z)

/-- For a single activation, construct the two sets of failed exchanges
and the incidence bounds for the successive pools of regular columns.
The final implication uses the two available ranks to lift the activation. -/
def H2 : Prop :=
  ∀ (M : Matroid ℕ) (n j : ℕ), 10000 ≤ n → 10000*(70+12*j+3) ≤ 73*n →
    M.eRank = n → ∀ B : Fin n → Set ℕ, (∀ i, M.IsBase (B i)) →
    Pairwise (Function.onFun Disjoint B) →
    (∀ T ⊆ ⋃ i, B i, (M.eRk T).toNat < n → 1000*T.ncard ≤ n^2) →
    ∀ F ⊆ ⋃ i, B i, 40*(M.eRk F).toNat ≤ n →
    (∀ T ⊆ ⋃ i, B i, (M.eRk T).toNat < n →
        25*T.ncard + n*(M.eRk F).toNat ≤ 25*F.ncard + n*(M.eRk T).toNat) →
    ∀ S ⊆ ⋃ i, B i, F ⊆ S →
    ∀ A : Fin n → Fin n → ℕ, (∀ i, Set.range (A i) = B i) →
    (∀ z, M.Indep (S ∩ Set.range fun i => A i z)) →
    ∀ a ∈ (⋃ i, B i) \ S,
    ∃ (x y : Fin n → ℚ) (g h : ℚ), (∀ i, 0 ≤ x i ∧ x i ≤ y i) ∧
      949 * (∑ i, (375 * x i * max 0 (y i - 165) +
        130 * (y i-x i) * max 0 (y i - 410))) ≤ 4000000000 * n ∧
      151 * (1000-g) * n ≤ 1000 * (∑ i, x i) + 2100*n ∧
      400 * (1000-h) * n ≤ 1000 * (∑ i, y i) + 2100*n ∧
      ∀ (b k : ℚ), ((b = 151 ∧ k = g) ∨ (b = 400 ∧ k = h)) →
      ∃ (r : ℕ → ℚ) (u v : ℚ), (∀ i, 0 ≤ r i) ∧
        (k-98)*r 0 ≤ k*b ∧
        (r 0 ≤ 930 →
          5*1000 ≤ 5*u + 4*r 0 ∧ (u-98)*r 1 ≤ 40*r 0 ∧
          (r 1 ≤ 240 →
            5*1000 ≤ 5*v + 4*r 1 ∧
            (∀ i, 1 ≤ i → i < 4+j → (v-98)*r (i+1) ≤ 40*r i) ∧
            (r (4+j) = 0 ∨ 1000 ≤ n*r (4+j)) ∧
            (r 2 ≤ 14 → r (4+j) = 0 →
              ∃ D : Fin n → Fin n → ℕ, (∀ i, Set.range (D i) = B i) ∧
                ∀ z, M.Indep (insert a S ∩ Set.range fun i => D i z))))

/-- Only small ranks or inputs with more than n^2 / 1000 elements
in some proper flat remain. -/
def H3 : Prop :=
  ∀ (M : Matroid ℕ) (n : ℕ), M.eRank = n →
    ∀ B : Fin n → Set ℕ, (∀ i, M.IsBase (B i)) → Pairwise (Function.onFun Disjoint B) →
    (n < 10000 ∨ ∃ T ⊆ ⋃ i, B i, (M.eRk T).toNat < n ∧ n^2 < 1000*T.ncard) →
    ∃ A : Fin n → Fin n → ℕ, (∀ i, Set.range (A i) = B i) ∧
      ∀ z, M.IsBase (Set.range fun i => A i z)


/-- The two possible endpoints for a nested pair of exceptional sets. -/
lemma joint_cost (x y : ℚ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    25000 * (123 * x + 100 * y - 41000) ≤
    47 * (375 * x * max 0 (y - 165) + 130 * (y-x) * max 0 (y - 410)) := by
  have hy := hx.trans hxy
  have left : 25000 * (100*y - 41000) ≤ 47 * 130 * y * max 0 (y - 410) := by
    rcases le_total y 410 with h | h
    · rw [max_eq_left (by linarith : y - 410 ≤ 0)]
      linarith
    · rw [max_eq_right (by linarith : 0 ≤ y - 410)]
      nlinarith [sq_nonneg (y-410)]
  have right : 25000 * (223*y - 41000) ≤ 47 * 375 * y * max 0 (y - 165) := by
    have hq : 25000 * (223*y - 41000) ≤ 47 * 375 * y * (y-165) := by
      nlinarith [sq_nonneg (35250 * y - 8483125)]
    exact hq.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  rcases eq_or_lt_of_le hy with h | h
  · have : x = 0 := by linarith
    subst y x
    norm_num
  apply le_of_mul_le_mul_left _ h
  linarith only [mul_le_mul_of_nonneg_left left (sub_nonneg.mpr hxy),
    mul_le_mul_of_nonneg_left right hx]

set_option maxHeartbeats 500000 in
/-- Either 11.9% or 17.3% of the columns support a lift, at the respective budgets. -/
lemma choose_columns {n : ℕ} (hn : 0 < n) (x y : Fin n → ℚ) (g h : ℚ)
    (nested : ∀ i, 0 ≤ x i ∧ x i ≤ y i)
    (cross : 949 * (∑ i, (375 * x i * max 0 (y i - 165) +
        130 * (y i-x i) * max 0 (y i - 410))) ≤ 4000000000 * n)
    (thin : 151 * (1000-g) * n ≤ 1000 * (∑ i, x i) + 2100*n)
    (thick : 400 * (1000-h) * n ≤ 1000 * (∑ i, y i) + 2100*n) :
    119 ≤ g ∨ 173 ≤ h := by
  have agg := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    joint_cost (x i) (y i) (nested i).1 (nested i).2
  rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at agg
  by_contra! bad
  have np : 0 < (n : ℚ) := by exact_mod_cast hn
  linarith only [agg, thin, thick, cross, np,
    mul_lt_mul_of_pos_right bad.1 np, mul_lt_mul_of_pos_right bad.2 np]


/-- The number of further levels is logarithmic. At each level the long
branch uses twelve more columns, while the other branch has fixed size. -/
lemma choose_depth {n : ℕ} (hn : 10000 ≤ n) :
    ∃ j : ℕ, 10000*(70+12*j+3) ≤ 73*n ∧ n < 20000*2^j := by
  have aux (i : ℕ) : i + 1 ≤ (2:ℕ)^i := by
    induction i with
    | zero => norm_num
    | succ i hi => rw [pow_succ]; omega
  let k := n/10000
  let j := Nat.log 2 k
  have low : 2^j ≤ k := Nat.pow_log_le_self 2 (by unfold k; omega)
  have high : k < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) k
  rw [pow_succ] at high
  refine ⟨j, ?_, ?_⟩
  · have := (aux j).trans low
    unfold k at this
    omega
  · unfold k at high
    omega

/-- If a fraction of the columns witnesses a rank comparison, a source
of excessive rank would overload those columns, even after the losses. -/
lemma count_rank (r b g k : ℚ) (r0 : 0 ≤ r) (floor : k ≤ g)
    (bound : (g-98)*r ≤ g*b) (hk : 98 < k) :
    (k-98)*r ≤ k*b := by
  rcases le_total r b with h | h
  · nlinarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr floor) (sub_nonneg.mpr h)]

lemma start_rank (r b g : ℚ) (r0 : 0 ≤ r)
    (seed : (b = 151 ∧ 119 ≤ g) ∨ (b = 400 ∧ 173 ≤ g))
    (bound : (g-98)*r ≤ g*b) : r ≤ 930 := by
  rcases seed with ⟨rfl, hg⟩ | ⟨rfl, hg⟩
  · linarith [count_rank _ _ _ _ r0 hg bound (by norm_num)]
  · linarith [count_rank _ _ _ _ r0 hg bound (by norm_num)]

lemma shrink (r t u : ℚ) (floor : 5*1000 ≤ 5*u+4*r)
    (bound : (u-98)*t ≤ 40*r) (hr : r ≤ 930) (ht : 0 ≤ t) :
    t ≤ 240 := by
  have hu : 256 ≤ u := by linarith
  nlinarith

/-- The second set of usable columns can be kept for every remaining level. -/
lemma contract {j : ℕ} (r : ℕ → ℚ) (u v : ℚ)
    (pos : ∀ i, 0 ≤ r i)
    (first : r 0 ≤ 930)
    (cols : 5*1000 ≤ 5*u + 4*r 0)
    (second : (u-98)*r 1 ≤ 40*r 0)
    (cols' : 5*1000 ≤ 5*v + 4*r 1)
    (steps : ∀ i, 1 ≤ i → i < 4+j → (v-98)*r (i+1) ≤ 40*r i) :
    r 2 ≤ 14 ∧ r (4+j) * 2^j ≤ 14/289 := by
  have h2 := shrink _ _ _ cols second first (pos 1)
  have hv : 808 ≤ v := by linarith
  have h3 : r 2 ≤ 14 := by
    have h := steps 1 le_rfl (by omega)
    change (v - 98) * r 2 ≤ 40 * r 1 at h
    nlinarith [pos 2]
  have drop (i : ℕ) (hi : 1 ≤ i) (hil : i < 4+j) : 17*r (i+1) ≤ r i := by
    nlinarith [steps i hi hil, pos (i+1)]
  have decay (a : ℕ) (ha : a ≤ j) : r (4+a)*2^a ≤ 14/289 := by
    induction a with
    | zero =>
      norm_num
      linarith [drop 2 (by omega) (by omega), drop 3 (by omega) (by omega)]
    | succ a prev =>
      have dp : 2*r (4+a+1) ≤ r (4+a) := by
        linarith [drop (4+a) (by omega) (by omega), pos (4+a+1)]
      rw [pow_succ, ← Nat.add_assoc]
      linarith only [prev (by omega), mul_le_mul_of_nonneg_right dp (by positivity : (0:ℚ) ≤ 2^a)]
  exact ⟨h3, decay _ le_rfl⟩

lemma round_rank {j n : ℕ} {r : ℚ} (high : n < 20000 * 2^j)
    (pos : 0 ≤ r) (b : r*2^j ≤ 14/289)
    (unit : r = 0 ∨ 1000 ≤ n*r) : r = 0 := by
  rcases unit with h|h
  · exact h
  have hc : (n : ℚ) < 20000 * 2^j := by exact_mod_cast high
  nlinarith [mul_le_mul_of_nonneg_right hc.le pos]


/-- Select the densest part for the linear weight. Its rank is small
and every nonspanning extension has density at most n/25 over it. -/
lemma select_core (M : Matroid ℕ) (X : Set ℕ) (n : ℕ) (hn : 0 < n)
    (fin : X.Finite)
    (cap : ∀ T ⊆ X, (M.eRk T).toNat < n → 1000*T.ncard ≤ n^2) :
    ∃ F ⊆ X, 40*(M.eRk F).toNat ≤ n ∧
      ∀ T ⊆ X, (M.eRk T).toNat < n →
        25*T.ncard + n*(M.eRk F).toNat ≤ 25*F.ncard + n*(M.eRk T).toNat := by
  let U := {T : Set ℕ | T ⊆ X ∧ (M.eRk T).toNat < n}
  have emp : ∅ ∈ U := ⟨Set.empty_subset _, by simpa using hn⟩
  have uf : U.Finite := fin.powerset.subset (fun _ h => Set.mem_powerset h.1)
  obtain ⟨F, hF, best⟩ := Set.exists_max_image U
    (fun T => (25:ℤ)*T.ncard - (n:ℤ)*(M.eRk T).toNat) uf ⟨∅, emp⟩
  have win (T : Set ℕ) (s : T ⊆ X) (h : (M.eRk T).toNat < n) :
      25*T.ncard + n*(M.eRk F).toNat ≤ 25*F.ncard + n*(M.eRk T).toNat := by
    have t := best T ⟨s,h⟩
    have hh : (25:ℤ)*T.ncard + (n:ℤ)*(M.eRk F).toNat ≤
        25*F.ncard + (n:ℤ)*(M.eRk T).toNat := by linarith only [t]
    exact_mod_cast hh
  refine ⟨F, hF.1, ?_, win⟩
  have base := win ∅ emp.1 emp.2
  simp at base
  apply Nat.le_of_mul_le_mul_left _ hn
  nlinarith [cap F hF.1 hF.2]

/-- Any feasible set of input tokens can be grown to the full set if
one can restore feasibility when a single token is activated. -/
lemma extend_tokens (X F : Set ℕ) (fin : X.Finite) (inc : F ⊆ X)
    (P : Set ℕ → Prop) (init : P F)
    (add : ∀ S ⊆ X, F ⊆ S → P S → ∀ a ∈ X \ S, P (insert a S)) :
    P X := by
  let U := {S : Set ℕ | S ⊆ X ∧ F ⊆ S ∧ P S}
  have fu : U.Finite := fin.powerset.subset (fun _ h => Set.mem_powerset h.1)
  obtain ⟨S, hS, best⟩ := Set.exists_max_image U Set.ncard fu ⟨F, inc, Set.Subset.rfl, init⟩
  have h : X ⊆ S := by
    intro a ha
    by_contra hs
    have hit : insert a S ∈ U := ⟨Set.insert_subset ha hS.1,
      hS.2.1.trans (Set.subset_insert _ _), add S hS.1 hS.2.1 hS.2.2 a ⟨ha,hs⟩⟩
    have hmax := best _ hit
    rw [Set.ncard_insert_of_notMem hs (fin.subset hS.1)] at hmax
    omega
  exact Set.Subset.antisymm h hS.1 ▸ hS.2.2

lemma full_columns (M : Matroid ℕ) (n : ℕ) (rank : M.eRank = n)
    (B : Fin n → Set ℕ) (dis : Pairwise (Function.onFun Disjoint B))
    (A : Fin n → Fin n → ℕ) (rows : ∀ i, Set.range (A i) = B i)
    (cols : ∀ z, M.Indep ((⋃ i, B i) ∩ Set.range (fun i => A i z))) :
    ∀ z, M.IsBase (Set.range fun i => A i z) := by
  intro z
  have mem (i) : A i z ∈ B i := rows i ▸ Set.mem_range_self z
  have sub : Set.range (fun i => A i z) ⊆ ⋃ i, B i := by
    rintro _ ⟨i, rfl⟩
    exact Set.mem_iUnion.mpr ⟨i,mem i⟩
  have inj : Function.Injective (fun i => A i z) := by
    intro i j h
    by_contra hne
    change A i z = A j z at h
    exact Set.disjoint_left.mp (dis hne) (mem i) (h.symm ▸ mem j)
  have ind := cols z
  rw [Set.inter_eq_self_of_subset_right sub] at ind
  apply ind.isBase_of_eRk_ge (Set.finite_range _)
  rw [rank, ind.eRk_eq_encard]
  simpa using inj.encard_range

-- The transfer lemma is by @bigdegenenergy.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/wp-rota-s-basis-conjecture.R1.lean
/-- Moving the statement from matroids on `ℕ` to matroids on any type. -/
lemma transfer {β : Type*} (P : ℕ → Prop)
    (H : ∀ (N : Matroid ℕ) (n : ℕ), P n → N.eRank = n →
      ∀ C : Fin n → Set ℕ, (∀ i, N.IsBase (C i)) → Pairwise (Function.onFun Disjoint C) →
        ∃ A : Fin n → Fin n → ℕ, (∀ i, Set.range (A i) = C i) ∧
          ∀ j, N.IsBase (Set.range fun i => A i j))
    (M : Matroid β) (n : ℕ) (hp : P n) (hn : M.eRank = n) (B : Fin n → Set β)
    (hB : ∀ i, M.IsBase (B i)) (hD : Pairwise (Function.onFun Disjoint B)) :
    ∃ A : Fin n → Fin n → β, (∀ i, Set.range (A i) = B i) ∧
      ∀ j, M.IsBase (Set.range fun i => A i j) := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · exact ⟨fun i => i.elim0, fun i => i.elim0, fun j => j.elim0⟩
  set X : Set β := ⋃ i, B i with hXdef
  have hXE : X ⊆ M.E := Set.iUnion_subset fun i => (hB i).subset_ground
  have hfin : X.Finite :=
    Set.finite_iUnion fun i => Set.finite_of_encard_eq_coe ((hB i).encard_eq_eRank.trans hn)
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_injOn.1 hfin.countable
  have hBX : ∀ i, B i ⊆ X := fun i => Set.subset_iUnion B i
  have hsp : M.Spanning X := (hB ⟨0, hpos⟩).spanning_of_superset (hBX _) hXE
  have hf' : Set.InjOn f (M.restrict X).E := hf
  have hNr : ((M.restrict X).map f hf').eRank = n := by
    rw [Matroid.eRank_map, hsp.eRank_restrict, hn]
  have hNB : ∀ i, ((M.restrict X).map f hf').IsBase (f '' B i) := fun i =>
    Matroid.IsBase.map ((hsp.isBase_restrict_iff).2 ⟨hB i, hBX i⟩) hf'
  have hND : Pairwise (Function.onFun Disjoint fun i => f '' B i) := by
    intro i k hik
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have := hf (hBX k hy) (hBX i hx) hxy
    subst this
    exact Set.disjoint_left.1 (hD hik) hx hy
  obtain ⟨A', hrow, hcol⟩ := H _ n hp hNr _ hNB hND
  have hex : ∀ i j, ∃ x ∈ B i, f x = A' i j := by
    intro i j
    have : A' i j ∈ f '' B i := hrow i ▸ Set.mem_range_self j
    exact this
  choose g hg hgf using hex
  refine ⟨g, fun i => ?_, fun j => ?_⟩
  · apply Set.Subset.antisymm
    · rintro _ ⟨j, rfl⟩
      exact hg i j
    · intro x hx
      have : f x ∈ Set.range (A' i) := by
        rw [hrow i]
        exact Set.mem_image_of_mem f hx
      obtain ⟨j, hj⟩ := this
      exact ⟨j, hf (hBX i (hg i j)) (hBX i hx) ((hgf i j).trans hj)⟩
  · have hD' := hcol j
    rw [Matroid.map_isBase_iff] at hD'
    obtain ⟨D0, hD0, hD0eq⟩ := hD'
    have hD0X : D0 ⊆ X := hD0.subset_ground
    have hD0M : M.IsBase D0 := (hsp.isBase_restrict_iff.1 hD0).1
    convert hD0M using 1
    apply Set.Subset.antisymm
    · rintro _ ⟨i, rfl⟩
      have : A' i j ∈ f '' D0 := by
        rw [← hD0eq]
        exact ⟨i, rfl⟩
      obtain ⟨y, hy, hyf⟩ := this
      have := hf (hD0X hy) (hBX i (hg i j)) (hyf.trans (hgf i j).symm)
      show g i j ∈ D0
      rw [← this]
      exact hy
    · intro y hy
      have : f y ∈ Set.range fun i => A' i j := by
        rw [hD0eq]
        exact Set.mem_image_of_mem f hy
      obtain ⟨i, hi⟩ := this
      exact ⟨i, hf (hBX i (hg i j)) (hD0X hy) ((hgf i j).trans hi)⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_wp_rota_s_basis_conjecture.main := by
  intro rect one dense α N m hm C hC hCdis
  refine transfer (fun _ => True) ?_ N m trivial hm C hC hCdis
  intro M n _ rank B base dis
  rcases lt_or_ge n 10000 with small | large
  · exact dense _ _ rank B base dis (.inl small)
  by_cases cap : ∀ T ⊆ ⋃ i, B i, (M.eRk T).toNat < n → 1000*T.ncard ≤ n^2
  · have fin : (⋃ i, B i).Finite :=
      Set.finite_iUnion fun i =>
        Set.finite_of_encard_eq_coe ((base i).encard_eq_eRank.trans rank)
    obtain ⟨F, inside, low, best⟩ := select_core M _ n (by omega) fin cap
    obtain ⟨j, size, high⟩ := choose_depth large
    let P := fun S : Set ℕ => ∃ A : Fin n → Fin n → ℕ, (∀ i, Set.range (A i) = B i) ∧
      ∀ z, M.Indep (S ∩ Set.range fun i => A i z)
    have add : ∀ S ⊆ ⋃ i, B i, F ⊆ S → P S → ∀ a ∈ (⋃ i, B i) \ S, P (insert a S) := by
      rintro S sub act ⟨A, rows, cols⟩ a ha
      obtain ⟨x,y,g,h,nested,cross,thin,thick,hs⟩ :=
        one M n j large size rank B base dis cap F inside low best S sub act A rows cols a ha
      have alt := choose_columns (by omega) x y g h nested cross thin thick
      have start : ∃ b k : ℚ, ((b = 151 ∧ k = g) ∨ (b = 400 ∧ k = h)) ∧
          ((b = 151 ∧ 119 ≤ k) ∨ (b = 400 ∧ 173 ≤ k)) := by
        rcases alt with h'|h'
        · exact ⟨151, g, .inl ⟨rfl,rfl⟩, .inl ⟨rfl,h'⟩⟩
        · exact ⟨400, h, .inr ⟨rfl,rfl⟩, .inr ⟨rfl,h'⟩⟩
      obtain ⟨b,k,hbk,seed⟩ := start
      obtain ⟨r,u,v,pos,hit,grow⟩ := hs b k hbk
      have hr := start_rank _ b k (pos 0) seed hit
      obtain ⟨pool,second,cont⟩ := grow hr
      obtain ⟨pool',tail,unit,lift⟩ := cont (shrink _ _ _ pool second hr (pos 1))
      obtain ⟨short,last⟩ := contract r u v pos hr pool second pool' tail
      exact lift short (round_rank high (pos _) last unit)
    obtain ⟨A, rows, cols⟩ :=
      extend_tokens _ _ fin inside P (rect M n large rank B base dis F inside low) add
    exact ⟨A,rows,full_columns M n rank B dis A rows cols⟩
  · push Not at cap
    exact dense M n rank B base dis (.inr cap)

end OMA.R_wp_rota_s_basis_conjecture_R3

