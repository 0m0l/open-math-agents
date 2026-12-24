import OMAStatements.S_arxiv_2511_18952

/-!
# Marked subpartitions and mixed arborescences

Hui Gao, Packing spanning arborescences with extra large one,
arXiv:2511.18952, Conjecture 3. Credit to Cameron-Lyons (Codex).

The theorem total_size proves the whole strict size bound for mixed graphs.
We count an undirected edge by choosing a temporary orientation. It contributes
one if it enters a part or if it leaves the support of the subpartition.
These are disjoint alternatives. See one_link and plain_count.

For a subpartition P mark a subfamily of its parts and demand
  k (|P| - 1) + #marked - crossing G P
roots in their union. A state vector is 0 outside the support, 1 at
vertices available for marks and 2 at all remaining vertices. A part can
be marked if all its entries are 1. For fixed states maximize the demand.
This is the envelope below. It is supermodular on the product of these
three-element chains, also after paying for a complete orientation.

To see this, pool two subpartitions. As long as two parts meet, merge
them and set aside their intersection. Put a single ticket on the
intersection if either part had one, and on the union only if both did.
The intersections are disjoint because every vertex started in at most
two parts. They form the meet layer, while the remaining parts form
the join layer. This proves sort_rows. The crossing terms have the right
sign by submodularity of the directed cuts.

In any finite list we can sort all coordinates by meet/join while keeping
the total marked load and without decreasing demand. The 1s of each
coordinate then occupy consecutive positions. For load at most t, periodic
coloring decomposes the bound into t copies of a unit-load bound. If no
vertex decreased a positive unit-load bound, we could pool n extremal
lists, each avoiding a different vertex, with load at most n-1. This is
the contradiction in remove_one. No linear programming is needed.

Strict density bounds all unit-load lists. This yields a small root set
for the extra branching. Orient the edges one by one while keeping the
resulting fixed-root inequalities. Here the original fractional condition
need not survive. Choose the roots of the remaining trees by minimizing
the supports of tight subpartitions, and use the classical growing proof
of the disjoint branchings theorem, included here for arbitrary prescribed
root sets. See also LeftToSolve notes 2958181, 2958182 and 2958304.

The component requirement can only fail for a packing with exactly
c = 1 + floor ((n-2)/d) roots and n ≤ dc. In this range the marked
obstructions coalesce into a SINGLE subpartition. Indeed let f be the
number of marked blocks, p the total and v the demand in one row.
Strict density gives d v + (d-1)(p-1) ≤ d f, strictly if p ≥ 2.
If d times the combined demand reaches n, the sum of p-1 is at most
the total number of marked blocks minus one, unless that sum is zero.
Pooling just the marked blocks does not increase total crossing, hence
keeps at least the same demand. This proves condense. We obtain a
critical subpartition of p ≥ d(c-1)+2 parts. Every smaller subpartition
satisfies the stronger integral inequality in critical_parts.

H1 and H2 ask for a selection on this critical class, in the singleton
and smaller cases. Select d links W as an oriented rooted tree and c
vertices Z including its root and missing its nonroot vertices Y.
Only a mixed cut inequality with Z ∪ Y is required off W. No trees
spanning the rest of the graph or orientation of the residual links
have to be supplied. The lemmas reserve and finish_seed prove sufficiency.
The case k = 0 follows from lower_crossing.
-/

namespace OMA.R_arxiv_2511_18952_R3

section
open OMA.S_arxiv_2511_18952 Finset
open scoped BigOperators

variable {n e a k d m : ℕ}

/- The three levels of a vertex in one row are
   0 (outside), 1 (marked), and 2 (covered but unmarked).
   Ordering coordinates in this order preserves marked load exactly. -/
lemma two_terms {ι : Type} [Fintype ι] {i j : ι} (h : i ≠ j)
    (f g : ι → ℤ) (he : ∀ a, a ≠ i → a ≠ j → f a = g a) :
    (∑ a, f a) - ∑ a, g a = f i - g i + (f j - g j) := by
  classical
  rw [← sum_sub_distrib]
  have e : (∑ a, (f a - g a)) = ∑ a ∈ ({i,j} : Finset ι), (f a - g a) := by
    symm
    refine sum_subset (subset_univ _) ?_
    intro a _ ha
    simp at ha
    exact sub_eq_zero.mpr (he a ha.1 ha.2)
  rw [e, sum_pair h]

lemma mark_two (x y : Fin 3) :
    (if (x ⊓ y) = 1 then (1 : ℤ) else 0) + (if (x ⊔ y) = 1 then (1 : ℤ) else 0) =
    (if x = 1 then (1 : ℤ) else 0) + (if y = 1 then (1 : ℤ) else 0) := by
  rcases le_total x y with h|h
  · rw [inf_eq_left.mpr h,sup_eq_right.mpr h]
  rw [inf_eq_right.mpr h,sup_eq_left.mpr h,add_comm]

lemma increase_rank (u v : Fin n → Fin 3) (h : ¬ u ≤ v) (i j : Fin m) (hij : i < j) :
    (i.val : ℤ) * (∑ x, ((u x).val : ℤ)) + (j.val : ℤ) * (∑ x, ((v x).val : ℤ)) <
    (i.val : ℤ) * (∑ x, (((u ⊓ v) x).val : ℤ)) +
    (j.val : ℤ) * (∑ x, (((u ⊔ v) x).val : ℤ)) := by
  simp only [mul_sum,← sum_add_distrib,Pi.inf_apply, Pi.sup_apply]
  rw [Pi.le_def] at h
  obtain ⟨z,hz⟩ := not_forall.mp h
  have ij : (i.val : ℤ) < j.val := by exact_mod_cast (show i.val < j.val from hij)
  have imp (x) (hx : ¬u x ≤ v x) :
      (i.val : ℤ) * (u x).val + (j.val : ℤ) * (v x).val <
      (i.val : ℤ) * (u x ⊓ v x).val + (j.val : ℤ) * (u x ⊔ v x).val := by
    have hx' := lt_of_not_ge hx
    rw [inf_eq_right.mpr hx'.le,sup_eq_left.mpr hx'.le]
    have xl : ((v x).val : ℤ) < (u x).val := by exact_mod_cast
      (show (v x).val < (u x).val from hx')
    linarith only [mul_pos (sub_pos.mpr ij) (sub_pos.mpr xl)]
  refine sum_lt_sum ?_ ⟨z,mem_univ _,imp z hz⟩
  intro x _
  by_cases hx : u x ≤ v x
  · rw [inf_eq_left.mpr hx,sup_eq_right.mpr hx]
  exact (imp x hx).le

set_option maxHeartbeats 900000 in
lemma arrange (r : (Fin n → Fin 3) → ℤ)
    (hs : ∀ u v, r u + r v ≤ r (u ⊓ v) + r (u ⊔ v))
    (f : Fin m → Fin n → Fin 3) :
    ∃ g : Fin m → Fin n → Fin 3, Monotone g ∧
      (∑ i, r (f i)) ≤ ∑ i, r (g i) ∧
      ∀ x, (∑ i, if g i x = 1 then (1:ℤ) else 0) =
        ∑ i, if f i x = 1 then (1:ℤ) else 0 := by
  classical
  let S := univ.filter fun g : Fin m → Fin n → Fin 3 =>
    (∑ i, r (f i)) ≤ ∑ i, r (g i) ∧
    ∀ x, (∑ i, if g i x = 1 then (1:ℤ) else 0) =
        ∑ i, if f i x = 1 then (1:ℤ) else 0
  let w (g : Fin m → Fin n → Fin 3) (i : Fin m) :=
    (i.val : ℤ) * ∑ x, ((g i x).val : ℤ)
  obtain ⟨g,hg,hm⟩ := exists_max_image S (fun g => ∑ i, w g i)
    ⟨f, mem_filter.mpr ⟨mem_univ _,le_rfl,fun _ => rfl⟩⟩
  have hp := (mem_filter.mp hg).2
  refine ⟨g,?_,hp⟩
  intro i j h
  rcases h.eq_or_lt with rfl|hlt
  · exact le_rfl
  by_contra hbad
  let G (a : Fin m) := if a = i then g i ⊓ g j else if a = j then g i ⊔ g j else g a
  have gi : G i = g i ⊓ g j := by simp [G]
  have gj : G j = g i ⊔ g j := by simp [G,hlt.ne.symm]
  have other (a) (hai : a ≠ i) (haj : a ≠ j) : G a = g a := by simp [G,hai,haj]
  have hG : G ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _,le_trans hp.1 ?_,?_⟩
    · have e := two_terms hlt.ne (fun a => r (G a)) (fun a => r (g a))
        (fun a ha hb => congrArg r (other a ha hb))
      rw [gi,gj] at e
      linarith only [e,hs (g i) (g j)]
    intro x
    rw [← hp.2 x]
    have e := two_terms hlt.ne (fun a => if G a x = 1 then (1:ℤ) else 0)
      (fun a => if g a x = 1 then (1:ℤ) else 0)
      (fun a ha hb => by rw [other a ha hb])
    simp only [gi,gj,Pi.inf_apply,Pi.sup_apply] at e
    linarith only [e,mark_two (g i x) (g j x)]
  have e := two_terms hlt.ne (w G) (w g)
    (fun a ha hb => by simp only [w,other a ha hb])
  have hb := hm G hG
  simp only [w,gi,gj] at e hb
  linarith only [e,hb,increase_rank (g i) (g j) hbad i j hlt]

end

section
open OMA.S_arxiv_2511_18952 Finset
open scoped BigOperators

variable {n e a k d m : ℕ}

/-- A vertex occurs in state 1 on a consecutive interval. -/
lemma short_interval (g : Fin m → Fin n → Fin 3) (hg : Monotone g)
    (x : Fin n) (t : ℕ)
    (ht : (∑ i, if g i x = 1 then (1:ℤ) else 0) ≤ (t:ℤ))
    {i j : Fin m} (hi : g i x = 1) (hj : g j x = 1)
    (hr : i.val % t = j.val % t) : i ≤ j := by
  by_contra! h
  have inc : Icc j i ⊆ (univ.filter fun a => g a x = 1) := by
    intro a ha
    obtain ⟨hja,hai⟩ := mem_Icc.mp ha
    have h₁ := hg hja x
    have h₂ := hg hai x
    rw [hj] at h₁
    rw [hi] at h₂
    exact mem_filter.mpr ⟨mem_univ _,le_antisymm h₂ h₁⟩
  rw [sum_boole] at ht
  have hc := card_le_card inc
  rw [Fin.card_Icc] at hc
  have hmod : i.val ≡ j.val [MOD t] := hr
  have := hmod.le_of_lt_add (by omega)
  omega

/-- Color the ordered layers periodically to decompose an integral capacity. -/
lemma periodic (r : (Fin n → Fin 3) → ℤ) (b : ℕ)
    (hb : ∀ m (g : Fin m → Fin n → Fin 3), Monotone g →
      ∀ S : Finset (Fin m),
      (∀ x, (∑ i ∈ S, if g i x = 1 then (1:ℤ) else 0) ≤ 1) →
      (∑ i ∈ S, r (g i)) ≤ (b : ℤ))
    (g : Fin m → Fin n → Fin 3) (hg : Monotone g)
    (t : ℕ) (ht : 0 < t)
    (hc : ∀ x, (∑ i, if g i x = 1 then (1:ℤ) else 0) ≤ (t:ℤ)) :
    (∑ i, r (g i)) ≤ (t:ℤ) * b := by
  let color (i : Fin m) : Fin t := ⟨i.val % t,Nat.mod_lt _ ht⟩
  rw [← sum_fiberwise univ color (fun i => r (g i))]
  calc
    _ ≤ ∑ _j : Fin t, (b:ℤ) := by
      refine sum_le_sum fun j _ => hb m g hg _ ?_
      intro x
      rw [sum_boole]
      suffices h : ((univ.filter fun a => color a = j).filter fun i => g i x = 1).card ≤ 1 by
        exact_mod_cast h
      refine card_le_one.mpr ?_
      intro u hu v hv
      obtain ⟨hu,ux⟩ := mem_filter.mp hu
      obtain ⟨hv,vx⟩ := mem_filter.mp hv
      have eq : u.val % t = v.val % t :=
        congrArg Fin.val ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
      exact le_antisymm (short_interval g hg x t (hc x) ux vx eq)
        (short_interval g hg x t (hc x) vx ux eq.symm)
    _ = _ := by simp

lemma pooled (r : (Fin n → Fin 3) → ℤ)
    (hs : ∀ u v, r u + r v ≤ r (u ⊓ v) + r (u ⊔ v))
    (b : ℕ)
    (hb : ∀ m (g : Fin m → Fin n → Fin 3), Monotone g →
      ∀ S : Finset (Fin m),
      (∀ x, (∑ i ∈ S, if g i x = 1 then (1:ℤ) else 0) ≤ 1) →
      (∑ i ∈ S, r (g i)) ≤ (b : ℤ))
    {ι : Type} [Fintype ι] (f : ι → Fin n → Fin 3) (t : ℕ) (ht : 0 < t)
    (hc : ∀ x, (∑ i, if f i x = 1 then (1:ℤ) else 0) ≤ (t:ℤ)) :
    (∑ i, r (f i)) ≤ (t:ℤ) * b := by
  let E := (Fintype.equivFin ι).symm
  obtain ⟨g,hg,hr,hload⟩ := arrange r hs (fun i => f (E i))
  rw [← E.sum_comp (fun i => r (f i))]
  refine hr.trans (periodic r b hb g hg t ht ?_)
  intro x
  rw [hload x, E.sum_comp (fun i => if f i x = 1 then (1:ℤ) else 0)]
  exact hc x

end

section
open OMA.S_arxiv_2511_18952 Finset
open scoped BigOperators

variable {n e a k d m : ℕ}

/- If the upper bound is positive, lowering all rows marked at one
    well-chosen vertex decreases the bound. Pooling n lists with one
    different missing vertex each would contradict periodic coloring. -/
set_option maxHeartbeats 1000000 in
lemma remove_one (hn : 2 ≤ n) (r : (Fin n → Fin 3) → ℤ)
    (hs : ∀ u v, r u + r v ≤ r (u ⊓ v) + r (u ⊔ v)) (b : ℕ)
    (hb : ∀ m (g : Fin m → Fin n → Fin 3), Monotone g →
      ∀ S : Finset (Fin m),
      (∀ x, (∑ i ∈ S, if g i x = 1 then (1:ℤ) else 0) ≤ 1) →
      (∑ i ∈ S, r (g i)) ≤ ((b+1 : ℕ) : ℤ)) :
    ∃ x : Fin n, ∀ m (g : Fin m → Fin n → Fin 3), Monotone g →
      ∀ S : Finset (Fin m),
      (∀ y, (∑ i ∈ S, if g i y = 1 then (1:ℤ) else 0) ≤ 1) →
      (∑ i ∈ S, (r (g i) - if g i x = 1 then (1:ℤ) else 0)) ≤ (b:ℤ) := by
  classical
  by_contra! he
  choose m g hg S hS hbad using he
  have heq (x) : (∑ i ∈ S x, r (g x i)) = ((b+1:ℕ) : ℤ) ∧
      (∑ i ∈ S x, if g x i x = 1 then (1:ℤ) else 0) = 0 := by
    have h₁ := hb _ (g x) (hg x) (S x) (hS x)
    have h₂ := hbad x
    rw [sum_sub_distrib] at h₂
    have h₃ : 0 ≤ (∑ i ∈ S x, if g x i x = 1 then (1:ℤ) else 0) := by
      rw [sum_boole]
      omega
    omega
  let I := (x : Fin n) × ↥(S x)
  let f (i : I) := g i.1 i.2.val
  have load (y : Fin n) :
      (∑ i : I, if f i y = 1 then (1:ℤ) else 0) ≤ ((n - 1 : ℕ):ℤ) := by
    rw [Fintype.sum_sigma]
    calc
      _ ≤ ∑ x : Fin n, if x = y then (0:ℤ) else 1 := by
        refine sum_le_sum fun x _ => ?_
        change (∑ i : ↥(S x), if g x i.val y = 1 then (1:ℤ) else 0) ≤ _
        rw [Finset.sum_coe_sort (S x) (fun i => if g x i y = 1 then (1:ℤ) else 0)]
        by_cases h : x = y
        · subst x
          simp only [if_true, (heq y).2]
          exact le_rfl
        simpa only [if_neg h] using hS x y
      _ ≤ _ := by
        have h : (∑ x : Fin n, if x = y then (0:ℤ) else 1) =
            ∑ x : Fin n, ((1:ℤ) - if x = y then 1 else 0) := by
          exact sum_congr rfl fun x _ => by split <;> omega
        rw [h,sum_sub_distrib]
        simp
        omega
  have hp := pooled r hs (b+1) hb f (n-1) (by omega) load
  have val : (∑ i : I, r (f i)) = (n:ℤ) * ((b+1:ℕ):ℤ) := by
    rw [Fintype.sum_sigma]
    calc
      _ = ∑ _x : Fin n, ((b+1:ℕ):ℤ) := by
        refine sum_congr rfl fun x _ => ?_
        change (∑ i : ↥(S x), r (g x i.val)) = _
        rw [Finset.sum_coe_sort (S x) (fun i => r (g x i)), (heq x).1]
      _ = _ := by simp
  rw [val] at hp
  have hh : ((n-1:ℕ):ℤ) < n := by omega
  exact (not_lt_of_ge hp) (mul_lt_mul_of_pos_right hh (by omega))

/-- An integral cover theorem for supermodular functions on a product of
    three-element chains. This version returns only the support of the cover. -/
lemma integral_cover (hn : 2 ≤ n) (r : (Fin n → Fin 3) → ℤ)
    (hs : ∀ u v, r u + r v ≤ r (u ⊓ v) + r (u ⊔ v)) (b : ℕ)
    (hb : ∀ m (g : Fin m → Fin n → Fin 3), Monotone g →
      ∀ S : Finset (Fin m),
      (∀ x, (∑ i ∈ S, if g i x = 1 then (1:ℤ) else 0) ≤ 1) →
      (∑ i ∈ S, r (g i)) ≤ (b:ℤ)) :
    ∃ Z : Finset (Fin n), Z.card ≤ b ∧
      ∀ u : Fin n → Fin 3, (∀ x ∈ Z, u x ≠ 1) → r u ≤ 0 := by
  induction b generalizing r with
  | zero =>
    refine ⟨∅,by simp,?_⟩
    intro u _
    have h := hb 1 (fun _ => u) (fun _ _ _ => le_rfl) univ
      (by intro x; simp; split <;> omega)
    simpa using h
  | succ b ih =>
    obtain ⟨x,hx⟩ := remove_one hn r hs b hb
    let r' (u : Fin n → Fin 3) := r u - if u x = 1 then (1:ℤ) else 0
    have hs' (u v) : r' u + r' v ≤ r' (u ⊓ v) + r' (u ⊔ v) := by
      simp only [r',Pi.inf_apply, Pi.sup_apply]
      linarith only [hs u v, mark_two (u x) (v x)]
    obtain ⟨Z,hsz,hz⟩ := ih r' hs' hx
    refine ⟨insert x Z, (card_insert_le _ _).trans (by omega),?_⟩
    intro u hu
    have he := hz u (fun y hy => hu y (mem_insert_of_mem hy))
    simpa [r',hu x (mem_insert_self _ _)] using he

end

section
open OMA.S_arxiv_2511_18952 Finset
open scoped BigOperators

variable {n e a k d m : ℕ}

/-- The mark load is at most one at any vertex. -/
lemma mark_sum_bound (g : Fin m → Fin n → Fin 3) (S : Finset (Fin m))
    (hs : ∀ x, (∑ i ∈ S, if g i x = 1 then (1:ℤ) else 0) ≤ 1) :
    (∑ i ∈ S, (#{x | g i x = 1} : ℤ)) ≤ n := by
  have h := sum_le_sum (s := (univ : Finset (Fin n))) fun x _ => hs x
  rw [sum_comm] at h
  simpa only [sum_boole, sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin] using h

/-- An earlier marked vertex has to be unmarked in every later layer. -/
lemma later_state (g : Fin m → Fin n → Fin 3) (hg : Monotone g)
    (S : Finset (Fin m))
    (hs : ∀ x, (∑ i ∈ S, if g i x = 1 then (1:ℤ) else 0) ≤ 1)
    {i j : Fin m} (hi : i ∈ S) (hj : j ∈ S) (hij : i < j) (x : Fin n)
    (hx : g i x = 1) : g j x = 2 := by
  have hv := hg hij.le x
  have hn : g j x ≠ 1 := by
    intro h
    have h₁ := hs x
    rw [sum_boole] at h₁
    have he : (S.filter fun l => g l x = 1).card ≤ 1 := by omega
    exact hij.ne (card_le_one.mp he i (mem_filter.mpr ⟨hi,hx⟩) j (mem_filter.mpr ⟨hj,h⟩))
  rw [hx] at hv
  generalize g j x = y at hv hn ⊢
  fin_cases y <;> first | rfl | exact (hn rfl).elim | exact False.elim ((by decide : ¬ (1:Fin 3) ≤ 0) hv)

/- A positive row uses at least one mark. Its score is paid for at
   rate d by the marked vertices, with one possible overdraft in
   the first positive row and a strict saving in every later one. -/
set_option maxHeartbeats 800000 in
lemma budget (r : (Fin n → Fin 3) → ℤ) (hn : 2 ≤ n) (hd : 1 ≤ d)
    (hp : ∀ u, 0 < r u →
      (∃ x, u x = 1) ∧
      (d:ℤ) * r u ≤ (#{x | u x = 1} : ℤ) + d - 1 ∧
      (d:ℤ) * r u ≤ (n:ℤ) + d - 2 ∧
      ((∃ x, u x = 2) → (d:ℤ) * r u ≤ (#{x | u x = 1} : ℤ) - 1))
    (g : Fin m → Fin n → Fin 3) (hg : Monotone g)
    (S : Finset (Fin m))
    (hs : ∀ x, (∑ i ∈ S, if g i x = 1 then (1:ℤ) else 0) ≤ 1) :
    (d:ℤ) * (∑ i ∈ S, r (g i)) ≤ (n:ℤ) + d - 2 := by
  let T := S.filter fun i => 0 < r (g i)
  have ht : T ⊆ S := filter_subset _ _
  have bound : (∑ i ∈ S, r (g i)) ≤ ∑ i ∈ T, r (g i) := by
    rw [show T = S.filter (fun i => 0 < r (g i)) from rfl, sum_filter]
    exact sum_le_sum fun i _ => by split <;> omega
  refine (mul_le_mul_of_nonneg_left bound (by omega : (0:ℤ) ≤ d)).trans ?_
  by_cases he : T.Nonempty
  · let i := T.min' he
    have hi : i ∈ T := min'_mem _ _
    obtain ⟨⟨x,hx⟩,hfirst,hone,_⟩ := hp (g i) (mem_filter.mp hi).2
    by_cases hmore : (T.erase i).Nonempty
    · have hrest : (d:ℤ) * ∑ j ∈ T.erase i, r (g j) ≤
          (∑ j ∈ T.erase i, (#{y | g j y = 1} : ℤ)) - (T.erase i).card := by
        rw [mul_sum]
        have heq : ((T.erase i).card:ℤ) = ∑ _j ∈ T.erase i, (1:ℤ) := by simp
        rw [heq,← sum_sub_distrib]
        refine sum_le_sum fun j hj => ?_
        obtain ⟨hne,hj⟩ := mem_erase.mp hj
        have hij : i < j := lt_of_le_of_ne (min'_le _ _ hj) hne.symm
        exact (hp (g j) (mem_filter.mp hj).2).2.2.2
          ⟨x,later_state g hg S hs (ht hi) (ht hj) hij x hx⟩
      have hmark := mark_sum_bound g T fun y => le_trans
        (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => by split <;> omega)) (hs y)
      rw [← sum_erase_add _ _ hi] at hmark ⊢
      rw [mul_add]
      have hel := card_pos.mpr hmore
      omega
    rw [← sum_erase_add _ _ hi, not_nonempty_iff_eq_empty.mp hmore,sum_empty,zero_add]
    exact hone
  rw [not_nonempty_iff_eq_empty.mp he, sum_empty, mul_zero]
  omega

lemma quotient_bound (n d : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d) (u : ℤ) :
    (d:ℤ) * u ≤ (n:ℤ) + d - 2 ↔ u ≤ ((1 + (n-2)/d : ℕ):ℤ) := by
  have e : (n:ℤ) + d - 2 = (n-2:ℕ) + (d:ℤ) := by omega
  rw [e]
  by_cases h : u ≤ 0
  · have h' := mul_nonpos_of_nonneg_of_nonpos (by omega : (0:ℤ) ≤ d) h
    have hu : u ≤ ((1 + (n-2)/d : ℕ):ℤ) := h.trans (by positivity)
    exact iff_of_true (by omega) hu
  have hc : u = ((u.toNat:ℕ):ℤ) := by omega
  rw [hc]
  norm_cast
  have hpos : u.toNat = (u.toNat - 1) + 1 := by omega
  calc
    _ ↔ d * (u.toNat - 1) ≤ n - 2 := by
      conv_lhs => lhs; rhs; rw [hpos]
      rw [mul_add,mul_one]
      omega
    _ ↔ u.toNat - 1 ≤ (n - 2)/d := by
      rw [Nat.le_div_iff_mul_le hd,mul_comm]
    _ ↔ _ := by omega

end

section
open OMA.S_arxiv_2511_18952 Finset
open scoped BigOperators

variable {n e a k d m : ℕ}

lemma marked_count (hn : 2 ≤ n) (P : Finset (Finset (Fin n))) (hp : subpartition P)
    (u : Fin n → Fin 3) :
    (P.filter fun X => ∀ x ∈ X, u x = 1).card ≤ #{x | u x = 1} := by
  classical
  have h : ∀ X ∈ P, ∃ x, x ∈ X := hp.1
  let _ : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  choose! w hw using h
  refine card_le_card_of_injOn w ?_ ?_
  · intro X hX
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hX
    exact mem_filter.mpr ⟨mem_univ _,h₂ _ (hw X h₁)⟩
  intro X hX Y hY he
  have hx := (mem_filter.mp hX).1
  have hy := (mem_filter.mp hY).1
  by_contra hn
  have hh := hw X hx
  rw [he] at hh
  exact disjoint_left.mp (hp.2 X hx Y hy hn) hh (hw _ hy)

lemma row_estimate (hn : 2 ≤ n) (hd : 1 ≤ d)
    (p f m μ k : ℕ) (hfp : f ≤ p) (hfm : f ≤ m) (hmn : m ≤ n)
    (h : 2 ≤ p → (k*d+(d-1))*(p-1) < d*μ) (b : ℤ)
    (hb : b = (k:ℤ) * (p-1:ℕ) + f - μ) (hpos : 0 < b) :
    0 < f ∧ (d:ℤ)*b ≤ (m:ℤ)+d-1 ∧ (d:ℤ)*b ≤ (n:ℤ)+d-2 ∧
      (f < p → (d:ℤ)*b ≤ (m:ℤ)-1) := by
  rcases lt_or_ge p 2 with h₀|h₀
  · have h₁ : p-1=0 := by omega
    rw [h₁, Nat.cast_zero, mul_zero] at hb
    have he : b = 1 := by omega
    rw [he,mul_one]
    omega
  have hh : ((k:ℤ)*d+(d-1:ℕ))*(p-1:ℕ) < (d:ℤ)*μ := by exact_mod_cast h h₀
  have e : (d:ℤ)*b < (f:ℤ) + ((d:ℤ)-1)*(1-((p:ℤ)-f)) := by
    rw [hb]
    rw [Nat.cast_sub hd,Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one] at hh
    rw [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]
    linarith only [hh]
  have hbp : (d:ℤ) ≤ (d:ℤ)*b := by
    exact le_mul_of_one_le_right (by omega) (by omega)
  have hu : (d:ℤ)*b < (f:ℤ)+d-1 := by
    have z := mul_nonneg (show (0:ℤ) ≤ d-1 by omega) (show (0:ℤ) ≤ (p:ℤ)-f by omega)
    linarith only [z,e]
  refine ⟨by omega,by omega,by omega,?_⟩
  intro hlt
  have z := mul_nonpos_of_nonneg_of_nonpos (show (0:ℤ) ≤ d-1 by omega)
    (show 1-((p:ℤ)-f) ≤ 0 by omega)
  omega

lemma cost_from_density (G : MixedGraph n e a) (k : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d)
    (h : ∀ P : Finset (Finset (Fin n)), subpartition P → 2 ≤ P.card →
      (k*d+(d-1))*(P.card-1) < d*crossing G P)
    (u : Fin n → Fin 3) (P : Finset (Finset (Fin n)))
    (hp : subpartition P) (ho : ∀ x, (∃ X ∈ P, x ∈ X) ↔ u x ≠ 0)
    (b : ℤ) (hb : b = (k:ℤ) * (P.card-1:ℕ) +
      (P.filter fun X => ∀ x ∈ X, u x = 1).card - crossing G P) (hpos : 0 < b) :
    (∃ x, u x = 1) ∧
    (d:ℤ) * b ≤ (#{x | u x = 1} : ℤ) + d - 1 ∧
    (d:ℤ) * b ≤ (n:ℤ) + d - 2 ∧
    ((∃ x, u x = 2) → (d:ℤ) * b ≤ (#{x | u x = 1} : ℤ) - 1) := by
  let R := P.filter fun X => ∀ x ∈ X, u x = 1
  have hf : R.card ≤ P.card := card_filter_le _ _
  have hm := marked_count hn P hp u
  have hn' : #{x | u x = 1} ≤ n := by simpa using card_filter_le univ (fun x => u x = 1)
  obtain ⟨hf',h₁,h₂,h₃⟩ := row_estimate hn hd _ _ _ _ k hf hm hn' (h _ hp) b hb hpos
  refine ⟨?_,h₁,h₂,?_⟩
  · obtain ⟨x,hx⟩ := card_pos.mp (hf'.trans_le hm)
    exact ⟨x,(mem_filter.mp hx).2⟩
  rintro ⟨x,hx⟩
  obtain ⟨X,hp,hx'⟩ := (ho x).mpr (by rw [hx]; decide)
  apply h₃
  refine card_lt_card ⟨filter_subset _ _,?_⟩
  intro hsub
  have hh := (mem_filter.mp (hsub hp)).2 x hx'
  rw [hx] at hh
  exact absurd hh (by decide)

end

section
open OMA.S_arxiv_2511_18952 Finset
open scoped BigOperators

variable {n e a k d m : ℕ}

/-- Insert a part which avoids the support. -/
lemma fresh_block {P : Finset (Finset (Fin n))} (hp : subpartition P)
    {X : Finset (Fin n)} (hx : X.Nonempty)
    (hd : ∀ x ∈ X, ¬ ∃ Y ∈ P, x ∈ Y) : X ∉ P ∧ subpartition (insert X P) := by
  have hh : ∀ Y ∈ P, Disjoint X Y :=
    fun Y hy => disjoint_left.mpr fun z hz hz' => hd z hz ⟨Y,hy,hz'⟩
  constructor
  · rcases hx with ⟨x,hx⟩
    exact fun h => hd x hx ⟨_,h,hx⟩
  constructor
  · intro Y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact hx
    exact hp.1 _ hy
  intro Y hy Z hz hne
  rcases mem_insert.mp hy with rfl|hy' <;> rcases mem_insert.mp hz with rfl|hz'
  · exact (hne rfl).elim
  · exact hh _ hz'
  · exact (hh _ hy').symm
  exact hp.2 _ hy' _ hz' hne

lemma ticket_le (M : Multiset (Finset (Fin n) × Bool)) (x : Fin n) :
    M.countP (fun b => x ∈ b.1 ∧ b.2 = true) ≤ M.countP (fun b => x ∈ b.1) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons b M ih =>
    simp only [Multiset.countP_cons]
    split_ifs <;> first | omega | tauto

/- If there is only one layer left, every ticket is allowed on it.
   We may even claim the bonus on more parts if their vertices allow it. -/
set_option maxHeartbeats 650000 in
lemma one_layer (w : Finset (Fin n) → ℤ) (u : Fin n → Fin 3)
    (M : Multiset (Finset (Fin n) × Bool))
    (h : ∀ a ∈ M, a.1.Nonempty)
    (hc : ∀ x, M.countP (fun b => x ∈ b.1) ≤ 1)
    (ht : ∀ x, 0 < M.countP (fun b => x ∈ b.1 ∧ b.2 = true) → u x = 1) :
    ∃ P : Finset (Finset (Fin n)), subpartition P ∧
      (∀ x, (∃ X ∈ P, x ∈ X) ↔ 0 < M.countP (fun b => x ∈ b.1)) ∧
      (M.map (fun a => w a.1 + if a.2 then 1 else 0)).sum ≤
        ∑ X ∈ P, (w X + if ∀ x ∈ X, u x = 1 then 1 else 0) := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨∅,by simp [subpartition],by simp,by simp⟩
  | cons a M ih =>
    have ho (x) : M.countP (fun b => x ∈ b.1) + (if x ∈ a.1 then 1 else 0) ≤ 1 := by
      simpa only [Multiset.countP_cons] using hc x
    have hu (x) : 0 < M.countP (fun b => x ∈ b.1 ∧ b.2 = true) +
        (if x ∈ a.1 ∧ a.2 = true then 1 else 0) → u x = 1 := by
      simpa only [Multiset.countP_cons] using ht x
    obtain ⟨P,hp,he,hw⟩ := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
      (fun x => by have := ho x; omega)
      (fun x hx => hu x (by omega))
    have ha := h a (Multiset.mem_cons_self a M)
    obtain ⟨hn,hq⟩ := fresh_block hp ha (by
      intro x hx
      rw [he]
      have := ho x
      rw [if_pos hx] at this
      omega)
    refine ⟨insert a.1 P,hq,?_,?_⟩
    · intro x
      rw [Multiset.countP_cons]
      simp only [mem_insert,exists_eq_or_imp,he]
      by_cases hxa : x ∈ a.1 <;> simp [hxa]
    rw [Multiset.map_cons,Multiset.sum_cons,sum_insert hn]
    refine add_le_add (add_le_add le_rfl ?_) hw
    by_cases hb : a.2 = true
    · have he : ∀ x ∈ a.1, u x = 1 := by
        intro x hx
        apply hu x
        rw [if_pos ⟨hx,hb⟩]
        omega
      rw [if_pos he,if_pos hb]
    rw [if_neg hb]
    split <;> omega

end

section
open OMA.S_arxiv_2511_18952 Finset
open scoped BigOperators

variable {n e a k d m : ℕ}

/- Counting at a point. The last two conclusions say when the
   intersection may be peeled off for good. -/
set_option maxHeartbeats 800000 in
lemma merge_point (p q : Prop) [Decidable p] [Decidable q]
    (a b : Bool) (c t : ℕ) (ht : t ≤ c) (U V : Prop) :
    let o := c + (if q then 1 else 0) + (if p then 1 else 0)
    let m := t + (if q ∧ b = true then 1 else 0) + (if p ∧ a = true then 1 else 0)
    let o' := c + (if p ∨ q then 1 else 0)
    let m' := t + (if (p ∨ q) ∧ (a && b) = true then 1 else 0)
    (o ≤ 2 ∧ (0 < m → o = 1 → U) ∧ (0 < m → o = 2 → V) ∧ (2 ≤ m → U)) →
    (o' ≤ 2 ∧ (0 < m' → o' = 1 → U) ∧ (0 < m' → o' = 2 → V) ∧ (2 ≤ m' → U)) ∧
    (0 < o' ↔ 0 < o) ∧ (p ∧ q ∨ o' = 2 ↔ o = 2) ∧
    (p → q → o' ≠ 2) ∧ (p → q → (a || b) = true → V) := by
  intro o m o' m' h
  by_cases hboth : p ∧ q
  · have ho : o = c + 2 := by simp [o,hboth.1,hboth.2, Nat.add_assoc]
    have ho' : o' = c + 1 := by simp [o',hboth.1]
    have hc : c = 0 := by have := h.1; omega
    have he : m' > 0 → 2 ≤ m := by
      have ht' : t = 0 := by omega
      cases a <;> cases b <;> simp [m,m',ht',hboth.1,hboth.2]
    have hd : (a || b) = true → 0 < m := by
      simp only [Bool.or_eq_true]
      rintro (ha|hb)
      · simp [m,hboth.1,hboth.2,ha]
      · have : 0 < t+1 := by omega
        simp only [m,hboth.2,hb,and_self,if_true]
        omega
    refine ⟨⟨by omega,fun h' _ => h.2.2.2 (he h'),fun _ h' => by omega,
        fun h' => h.2.2.2 (he (by omega))⟩,by omega,?_,fun _ _ => by omega,?_⟩
    · exact iff_of_true (.inl hboth) (by omega)
    · exact fun _ _ h' => h.2.2.1 (hd h') (by omega)
  have ho : o = o' := by
    simp only [o,o']
    split_ifs <;> first | omega | tauto
  have hm : m' ≤ m := by
    simp only [m,m',Bool.and_eq_true]
    split_ifs <;> first | omega | tauto
  refine ⟨⟨ho ▸ h.1,fun hm' he => h.2.1 (by omega) (ho.trans he),
    fun hm' he => h.2.2.1 (by omega) (ho.trans he),fun hm' => h.2.2.2 (by omega)⟩,
    by omega, by simp [hboth,ho],?_,?_⟩
  · exact fun h₁ h₂ => (hboth ⟨h₁,h₂⟩).elim
  · exact fun h₁ h₂ => (hboth ⟨h₁,h₂⟩).elim

lemma two_blocks (M : Multiset (Finset (Fin n) × Bool)) (x : Fin n)
    (h : 1 < M.countP (fun b => x ∈ b.1)) :
    ∃ A B : Finset (Fin n) × Bool, ∃ S : Multiset (Finset (Fin n) × Bool),
      M = A ::ₘ B ::ₘ S ∧ x ∈ A.1 ∧ x ∈ B.1 := by
  obtain ⟨A,ha,hx⟩ := Multiset.countP_pos.mp (Nat.zero_lt_of_lt h)
  obtain ⟨T,rfl⟩ := Multiset.exists_cons_of_mem ha
  rw [Multiset.countP_cons,if_pos hx] at h
  obtain ⟨B,hb,hy⟩ := Multiset.countP_pos.mp (show 0 < T.countP (fun b => x ∈ b.1) by omega)
  obtain ⟨S,rfl⟩ := Multiset.exists_cons_of_mem hb
  exact ⟨A,B,S,rfl,hx,hy⟩

end

section
open OMA.S_arxiv_2511_18952 Finset
open scoped BigOperators

variable {n e a k d m : ℕ}

lemma ticket_score (w : Finset (Fin n) → ℤ)
    (hw : ∀ X Y, w X + w Y ≤ w (X ∪ Y) + w (X ∩ Y))
    (A B : Finset (Fin n) × Bool) (v : Fin n → Fin 3)
    (hv : ∀ x ∈ A.1 ∩ B.1, (A.2 || B.2) = true → v x = 1) :
    (w A.1 + if A.2 then 1 else 0) + (w B.1 + if B.2 then 1 else 0) ≤
      (w (A.1 ∪ B.1) + if A.2 && B.2 then 1 else 0) +
      (w (A.1 ∩ B.1) + if ∀ x ∈ A.1 ∩ B.1, v x = 1 then 1 else 0) := by
  have hh := hw A.1 B.1
  by_cases h : (A.2 || B.2) = true
  · rw [if_pos (show ∀ x ∈ A.1 ∩ B.1, v x = 1 from fun x hx => hv x hx h)]
    simp only [Bool.and_eq_true]
    split_ifs <;> first | omega | tauto
  simp only [Bool.or_eq_true,not_or] at h
  simp only [if_neg h.1,if_neg h.2,Bool.and_eq_true]
  split_ifs <;> omega

/- When two parts meet, keep their union in the pool and put their
   intersection into the second layer. At most two parts cover any
   vertex, so this intersection cannot meet another second-layer part.
   Here u, v describe the desired first and second layers. -/
set_option maxHeartbeats 1800000 in
lemma two_layers (w : Finset (Fin n) → ℤ)
    (hw : ∀ X Y, w X + w Y ≤ w (X ∪ Y) + w (X ∩ Y))
    (u v : Fin n → Fin 3) (M : Multiset (Finset (Fin n) × Bool))
    (h : ∀ a ∈ M, a.1.Nonempty)
    (ht : ∀ x,
      let o := M.countP (fun b => x ∈ b.1)
      let m := M.countP (fun b => x ∈ b.1 ∧ b.2 = true)
      o ≤ 2 ∧ (0 < m → o = 1 → u x = 1) ∧
      (0 < m → o = 2 → v x = 1) ∧ (2 ≤ m → u x = 1)) :
    ∃ P Q : Finset (Finset (Fin n)), subpartition P ∧ subpartition Q ∧
      (∀ x, (∃ X ∈ P, x ∈ X) ↔ 0 < M.countP (fun b => x ∈ b.1)) ∧
      (∀ x, (∃ X ∈ Q, x ∈ X) ↔ M.countP (fun b => x ∈ b.1) = 2) ∧
      (M.map (fun a => w a.1 + if a.2 then 1 else 0)).sum ≤
        (∑ X ∈ P, (w X + if ∀ x ∈ X, u x = 1 then 1 else 0)) +
        ∑ X ∈ Q, (w X + if ∀ x ∈ X, v x = 1 then 1 else 0) := by
  by_cases hc : ∀ x, M.countP (fun b => x ∈ b.1) ≤ 1
  · have hm (x) (hx : 0 < M.countP (fun b => x ∈ b.1 ∧ b.2 = true)) : u x = 1 :=
      (ht x).2.1 hx (by have := ticket_le M x; have := hc x; omega)
    obtain ⟨P,hp,he,hw'⟩ := one_layer w u M h hc hm
    refine ⟨P,∅,hp,by simp [subpartition],he,?_,by simpa using hw'⟩
    intro x
    simp only [notMem_empty, false_and, exists_false, false_iff]
    have := hc x
    omega
  push Not at hc
  obtain ⟨x,hx⟩ := hc
  obtain ⟨A,B,S,rfl,ha,hb⟩ := two_blocks M x hx
  let D : Finset (Fin n) × Bool := (A.1 ∪ B.1, A.2 && B.2)
  have hx' (y) := merge_point (y ∈ A.1) (y ∈ B.1) A.2 B.2 _ _ (ticket_le S y)
    (u y = 1) (v y = 1) (by simpa only [Multiset.countP_cons] using ht y)
  have hn : ∀ a ∈ D ::ₘ S, a.1.Nonempty := by
    intro a hm
    rcases Multiset.mem_cons.mp hm with rfl|hm
    · exact ⟨x,mem_union_left _ ha⟩
    exact h a (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hm))
  obtain ⟨P,Q,hp,hq,ep,eq,hw'⟩ := two_layers w hw u v (D ::ₘ S) hn
    (fun y => by simpa only [Multiset.countP_cons,D,mem_union] using (hx' y).1)
  have hwq : ∀ y ∈ A.1 ∩ B.1, ¬ ∃ Y ∈ Q, y ∈ Y := by
    intro y hy
    obtain ⟨hy₁,hy₂⟩ := mem_inter.mp hy
    rw [eq]
    simpa only [Multiset.countP_cons,D,mem_union] using (hx' y).2.2.2.1 hy₁ hy₂
  obtain ⟨hne,hQ⟩ := fresh_block hq ⟨x,mem_inter.mpr ⟨ha,hb⟩⟩ hwq
  refine ⟨P,insert (A.1 ∩ B.1) Q,hp,hQ,?_,?_,?_⟩
  · intro y
    rw [ep]
    simpa only [Multiset.countP_cons,D,mem_union] using (hx' y).2.1
  · intro y
    simp only [mem_insert,exists_eq_or_imp,eq,mem_inter,Multiset.countP_cons,D,mem_union]
    exact (hx' y).2.2.1
  have ht' := ticket_score w hw A B v (fun y hy =>
    (hx' y).2.2.2.2 (mem_inter.mp hy).1 (mem_inter.mp hy).2)
  rw [sum_insert hne]
  simp only [Multiset.map_cons,Multiset.sum_cons,D] at hw' ⊢
  linarith only [hw',ht']
termination_by M.card
decreasing_by subst M; simp

end

section
open OMA.S_arxiv_2511_18952 Finset
open scoped BigOperators

variable {n e a k d m : ℕ}

lemma count_block (P : Finset (Finset (Fin n))) (hp : subpartition P)
    (x : Fin n) : #{X ∈ P | x ∈ X} ≤ 1 := by
  refine card_le_one.mpr ?_
  intro X hx Y hy
  obtain ⟨hX,hx⟩ := mem_filter.mp hx
  obtain ⟨hY,hy⟩ := mem_filter.mp hy
  by_contra hn
  exact disjoint_left.mp (hp.2 X hX Y hY hn) hx hy

lemma realize_row (w : Finset (Fin n) → ℤ) (u : Fin n → Fin 3)
    (P : Finset (Finset (Fin n))) (hp : subpartition P)
    (ho : ∀ x, (∃ X ∈ P, x ∈ X) ↔ u x ≠ 0) :
    ∃ M : Multiset (Finset (Fin n) × Bool), (∀ a ∈ M, a.1.Nonempty) ∧
      (∀ x, M.countP (fun b => x ∈ b.1) = (if u x = 0 then 0 else 1)) ∧
      (∀ x, M.countP (fun b => x ∈ b.1 ∧ b.2 = true) ≤ (if u x = 1 then 1 else 0)) ∧
      (M.map (fun a => w a.1 + if a.2 then 1 else 0)).sum =
        ∑ X ∈ P, (w X + if ∀ x ∈ X, u x = 1 then 1 else 0) := by
  let M := P.val.map (fun X => (X,decide (∀ x ∈ X, u x = 1)))
  have hmem : ∀ a ∈ M, a.1 ∈ P ∧ (a.2 = true ↔ ∀ x ∈ a.1, u x = 1) := by
    intro a ha
    obtain ⟨X,hX,rfl⟩ := Multiset.mem_map.mp ha
    exact ⟨hX,decide_eq_true_iff⟩
  have hle (x) : M.countP (fun b => x ∈ b.1) ≤ 1 := by
    rw [show M = _ from rfl, Multiset.countP_map]
    exact count_block P hp x
  have hov (x) : M.countP (fun b => x ∈ b.1) = (if u x = 0 then 0 else 1) := by
    have ht : 0 < M.countP (fun b => x ∈ b.1) ↔ u x ≠ 0 := by
      rw [Multiset.countP_pos,← ho x]
      constructor
      · rintro ⟨a,ha,hx⟩
        exact ⟨_,(hmem _ ha).1,hx⟩
      rintro ⟨X,hX,hx⟩
      exact ⟨_,Multiset.mem_map.mpr ⟨X,hX,rfl⟩,hx⟩
    have := hle x
    split <;> omega
  refine ⟨M,fun a ha => hp.1 _ (hmem a ha).1,hov,?_,?_⟩
  · intro x
    by_cases hx : u x = 1
    · rw [if_pos hx]
      exact (ticket_le M x).trans (hle x)
    rw [if_neg hx]
    exact le_of_eq (Multiset.countP_eq_zero.mpr (fun a ha h =>
      hx ((hmem a ha).2.mp h.2 x h.1)))
  simp only [M,Multiset.map_map,Function.comp_def,decide_eq_true_eq]
  rfl

lemma state_merge (x y : Fin 3) (m t : ℕ)
    (hm : m ≤ if x = 1 then 1 else 0) (ht : t ≤ if y = 1 then 1 else 0) :
    let o : ℕ := (if x = 0 then 0 else 1) + (if y = 0 then 0 else 1)
    (o ≤ 2 ∧ (0 < m+t → o = 1 → x ⊔ y = 1) ∧ (0 < m+t → o = 2 → x ⊓ y = 1) ∧
      (2 ≤ m+t → x ⊔ y = 1)) ∧
      (0 < o ↔ x ⊔ y ≠ 0) ∧ (o = 2 ↔ x ⊓ y ≠ 0) := by
  fin_cases x <;> fin_cases y <;> simp_all

set_option maxHeartbeats 600000 in
lemma sort_rows (w : Finset (Fin n) → ℤ)
    (hw : ∀ X Y, w X + w Y ≤ w (X ∪ Y) + w (X ∩ Y))
    (u v : Fin n → Fin 3) (P Q : Finset (Finset (Fin n)))
    (hp : subpartition P) (hq : subpartition Q)
    (hu : ∀ x, (∃ X ∈ P, x ∈ X) ↔ u x ≠ 0)
    (hv : ∀ x, (∃ X ∈ Q, x ∈ X) ↔ v x ≠ 0) :
    ∃ R S : Finset (Finset (Fin n)), subpartition R ∧ subpartition S ∧
      (∀ x, (∃ X ∈ R, x ∈ X) ↔ (u ⊔ v) x ≠ 0) ∧
      (∀ x, (∃ X ∈ S, x ∈ X) ↔ (u ⊓ v) x ≠ 0) ∧
      (∑ X ∈ P, (w X + if ∀ x ∈ X, u x = 1 then 1 else 0)) +
        (∑ X ∈ Q, (w X + if ∀ x ∈ X, v x = 1 then 1 else 0)) ≤
      (∑ X ∈ R, (w X + if ∀ x ∈ X, (u ⊔ v) x = 1 then 1 else 0)) +
        ∑ X ∈ S, (w X + if ∀ x ∈ X, (u ⊓ v) x = 1 then 1 else 0) := by
  obtain ⟨M,hm,eo,em,ew⟩ := realize_row w u P hp hu
  obtain ⟨N,hn,fo,fm,fw⟩ := realize_row w v Q hq hv
  have hh (a) (ha : a ∈ M + N) : a.1.Nonempty :=
    (Multiset.mem_add.mp ha).elim (hm a) (hn a)
  have hst (x) := state_merge (u x) (v x) _ _ (em x) (fm x)
  obtain ⟨R,S,hr,hs,er,es,hb⟩ := two_layers w hw (u ⊔ v) (u ⊓ v) (M + N) hh
    (fun x => by simpa only [Multiset.countP_add,eo,fo,Pi.sup_apply,Pi.inf_apply] using (hst x).1)
  rw [Multiset.map_add,Multiset.sum_add,ew,fw] at hb
  refine ⟨R,S,hr,hs,?_,?_,hb⟩
  · intro x
    rw [er,Multiset.countP_add,eo,fo]
    exact (hst x).2.1
  intro x
  rw [es,Multiset.countP_add,eo,fo]
  exact (hst x).2.2

end

section
open OMA.S_arxiv_2511_18952 Finset
open scoped BigOperators

variable {n e a k d m : ℕ}

/- The following orientation lemma is about functions on a lattice.
   Each orientation loses a zero-one amount. For opposite losses the
   first direction loses nothing at either meet or join. -/
lemma remove_losses {α ι : Type} [Lattice α] (F : Finset ι)
    (r : α → ℤ) (L : ι → Bool → α → ℤ)
    (hs : ∀ i b u v, L i b (u ⊓ v) + L i b (u ⊔ v) ≤ L i b u + L i b v)
    (h : ∀ z : ι → Bool, ∀ u v,
      (r u + ∑ i ∈ F, L i (z i) u) + (r v + ∑ i ∈ F, L i (z i) v) ≤
      (r (u ⊓ v) + ∑ i ∈ F, L i (z i) (u ⊓ v)) +
      (r (u ⊔ v) + ∑ i ∈ F, L i (z i) (u ⊔ v))) :
    ∀ u v, r u + r v ≤ r (u ⊓ v) + r (u ⊔ v) := by
  intro u v
  have h₁ := sum_le_sum (s := F) fun i _ => hs i false u v
  rw [sum_add_distrib,sum_add_distrib] at h₁
  linarith only [h (fun _ => false) u v, h₁]

lemma patch_losses {α ι : Type} [Lattice α] [DecidableEq ι] {F : Finset ι} {j : ι} (hj : j ∉ F)
    (r : α → ℤ) (L : ι → Bool → α → ℤ)
    (h : ∀ z : ι → Bool, ∀ u v,
      (r u + ∑ i ∈ insert j F, L i (z i) u) + (r v + ∑ i ∈ insert j F, L i (z i) v) ≤
      (r (u ⊓ v) + ∑ i ∈ insert j F, L i (z i) (u ⊓ v)) +
      (r (u ⊔ v) + ∑ i ∈ insert j F, L i (z i) (u ⊔ v))) (b : Bool) :
    ∀ z : ι → Bool, ∀ u v,
      (r u + L j b u + ∑ i ∈ F, L i (z i) u) + (r v + L j b v + ∑ i ∈ F, L i (z i) v) ≤
      (r (u ⊓ v) + L j b (u ⊓ v) + ∑ i ∈ F, L i (z i) (u ⊓ v)) +
      (r (u ⊔ v) + L j b (u ⊔ v) + ∑ i ∈ F, L i (z i) (u ⊔ v)) := by
  classical
  intro z u v
  let y (i : ι) := if i = j then b else z i
  have he (x) : (∑ i ∈ insert j F, L i (y i) x) = L j b x + ∑ i ∈ F, L i (z i) x := by
    rw [sum_insert hj, show y j = b by simp [y]]
    refine congrArg (L j b x + ·) (sum_congr rfl ?_)
    intro i hi
    simp only [y,if_neg (ne_of_mem_of_not_mem hi hj)]
  simpa only [he,add_assoc] using h y u v

set_option maxHeartbeats 700000 in
lemma orientation_choice {α ι : Type} [Lattice α] [DecidableEq ι] (F : Finset ι)
    (C : α → Prop) (hc : ∀ u v, C u → C v → C (u ⊓ v) ∧ C (u ⊔ v))
    (L : ι → Bool → α → ℤ)
    (hs : ∀ i b u v, L i b (u ⊓ v) + L i b (u ⊔ v) ≤ L i b u + L i b v)
    (hzero : ∀ i b u, 0 ≤ L i b u ∧ L i b u ≤ 1)
    (hopp : ∀ i u v, 0 < L i false u → 0 < L i true v →
      L i false (u ⊓ v) = 0 ∧ L i false (u ⊔ v) = 0)
    (r : α → ℤ) (hr : ∀ u, C u → r u ≤ 0)
    (h : ∀ z : ι → Bool, ∀ u v,
      (r u + ∑ i ∈ F, L i (z i) u) + (r v + ∑ i ∈ F, L i (z i) v) ≤
      (r (u ⊓ v) + ∑ i ∈ F, L i (z i) (u ⊓ v)) +
      (r (u ⊔ v) + ∑ i ∈ F, L i (z i) (u ⊔ v))) :
    ∃ z : ι → Bool, ∀ u, C u → r u + ∑ i ∈ F, L i (z i) u ≤ 0 := by
  induction F using Finset.induction_on generalizing r with
  | empty => exact ⟨fun _ => false,fun u hu => by simpa using hr u hu⟩
  | @insert j F hj ih =>
    have ex : ∃ b : Bool, ∀ u, C u → r u + L j b u ≤ 0 := by
      by_contra! hbad
      obtain ⟨u,hu,h₁⟩ := hbad false
      obtain ⟨v,hv,h₂⟩ := hbad true
      have h₃ := hr u hu
      have h₄ := hr v hv
      have h₅ := hzero j true v
      have h₆ := hzero j false v
      obtain ⟨hl,hh⟩ := hopp j u v (by omega) (by omega)
      have hh' := remove_losses F (fun a => r a + L j false a) L hs
        (patch_losses hj r L h false) u v
      obtain ⟨h₇,h₈⟩ := hc u v hu hv
      have hm := hr _ h₇
      have hj' := hr _ h₈
      omega
    obtain ⟨b,hb⟩ := ex
    obtain ⟨z,hz⟩ := ih (fun a => r a + L j b a) hb (patch_losses hj r L h b)
    refine ⟨fun i => if i = j then b else z i,?_⟩
    intro u hu
    simp only [sum_insert hj, if_true,← add_assoc]
    have he : (∑ i ∈ F, L i (if i = j then b else z i) u) = ∑ i ∈ F, L i (z i) u :=
      sum_congr rfl fun i hi => by rw [if_neg (ne_of_mem_of_not_mem hi hj)]
    rw [he]
    exact hz u hu

end

section
open OMA.S_arxiv_2511_18952 Finset
open scoped BigOperators

variable {n e a k d m : ℕ}

open scoped Classical

/- Count one edge by orienting it temporarily from x to y. It either
   enters a part or leaves the entire support, never both. -/
lemma one_link (u : Fin n → Fin 3) (P : Finset (Finset (Fin n)))
    (hp : subpartition P) (ho : ∀ x, (∃ X ∈ P, x ∈ X) ↔ u x ≠ 0)
    (x y : Fin n) :
    (if ∃ X ∈ P, (x ∈ X) ≠ (y ∈ X) then (1:ℤ) else 0) =
      (∑ X ∈ P, if x ∉ X ∧ y ∈ X then (1:ℤ) else 0) +
      if u x ≠ 0 ∧ u y = 0 then (1:ℤ) else 0 := by
  rw [sum_boole]
  let D := P.filter fun X => x ∉ X ∧ y ∈ X
  have hl : D.card ≤ 1 := (card_le_card (show D ⊆ P.filter fun X => y ∈ X from
    fun X hx => by
      obtain ⟨hX,_,hy⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hX,hy⟩)).trans (count_block P hp y)
  by_cases he : ∃ X ∈ P, (x ∈ X) ≠ (y ∈ X)
  · rw [if_pos he]
    obtain ⟨X,hX,hd⟩ := he
    by_cases hy : u y = 0
    · have hz (Z) (hZ : Z ∈ P) : y ∉ Z := fun h => (ho y).mp ⟨Z,hZ,h⟩ hy
      have hx : x ∈ X := by by_contra hh; exact hd (propext (iff_of_false hh (hz X hX)))
      have hem : D = ∅ := eq_empty_iff_forall_notMem.mpr fun Z h => by
        obtain ⟨hZ,_,hY⟩ := mem_filter.mp h
        exact hz Z hZ hY
      rw [if_pos ⟨(ho x).mp ⟨X,hX,hx⟩,hy⟩]
      change (1:ℤ) = D.card + 1
      simp [hem]
    rw [if_neg (fun h => hy h.2)]
    obtain ⟨Y,hY,hy'⟩ := (ho y).mpr hy
    have hx : x ∉ Y := by
      intro hx
      by_cases hn : X = Y
      · subst Y
        exact hd (propext (iff_of_true hx hy'))
      have hxy := disjoint_left.mp (hp.2 X hX Y hY hn)
      exact hd (propext (iff_of_false (fun h => hxy h hx) (fun h => hxy h hy')))
    have hn : 0 < D.card := card_pos.mpr ⟨Y,mem_filter.mpr ⟨hY,hx,hy'⟩⟩
    change (1:ℤ) = D.card + 0
    omega
  rw [if_neg he]
  have hem : D = ∅ := eq_empty_iff_forall_notMem.mpr fun Z h => by
    obtain ⟨hZ,hx,hy⟩ := mem_filter.mp h
    exact he ⟨Z,hZ,fun h => hx (h.mpr hy)⟩
  have hcut : ¬(u x ≠ 0 ∧ u y = 0) := by
    rintro ⟨hx,hy⟩
    obtain ⟨X,hX,hx⟩ := (ho x).mpr hx
    exact he ⟨X,hX,fun h => (ho y).mp ⟨X,hX,h.mp hx⟩ hy⟩
  rw [if_neg hcut]
  change (0:ℤ) = D.card + 0
  simp [hem]

end

section
open OMA.S_arxiv_2511_18952 Finset
open scoped BigOperators

variable {n e a k d m : ℕ}

open scoped Classical

lemma cut_bit (X Y : Finset (Fin n)) (a b : Fin n) :
    (if a ∉ X ∪ Y ∧ b ∈ X ∪ Y then (1:ℤ) else 0) +
    (if a ∉ X ∩ Y ∧ b ∈ X ∩ Y then (1:ℤ) else 0) ≤
    (if a ∉ X ∧ b ∈ X then (1:ℤ) else 0) +
    (if a ∉ Y ∧ b ∈ Y then (1:ℤ) else 0) := by
  simp only [mem_union,mem_inter]
  split_ifs <;> first | omega | tauto

lemma split_cut {ι : Type} [Fintype ι] (E : ι → Fin n × Fin n) (k : ℕ) :
    let w := fun X : Finset (Fin n) => (k:ℤ) -
      ∑ i, if (E i).1 ∉ X ∧ (E i).2 ∈ X then (1:ℤ) else 0
    ∀ X Y, w X + w Y ≤ w (X ∪ Y) + w (X ∩ Y) := by
  intro w X Y
  have h := sum_le_sum (s := univ) fun i _ => cut_bit X Y (E i).1 (E i).2
  rw [sum_add_distrib,sum_add_distrib] at h
  dsimp only [w]
  linarith only [h]

lemma sorted_cut (u v : Fin n → Fin 3) (x y : Fin n) :
    (if (u ⊓ v) x ≠ 0 ∧ (u ⊓ v) y = 0 then (1:ℤ) else 0) +
    (if (u ⊔ v) x ≠ 0 ∧ (u ⊔ v) y = 0 then (1:ℤ) else 0) ≤
    (if u x ≠ 0 ∧ u y = 0 then (1:ℤ) else 0) +
    (if v x ≠ 0 ∧ v y = 0 then (1:ℤ) else 0) := by
  have h : ∀ a b c d : Fin 3,
      (if a ⊓ b ≠ 0 ∧ c ⊓ d = 0 then (1:ℤ) else 0) +
      (if a ⊔ b ≠ 0 ∧ c ⊔ d = 0 then (1:ℤ) else 0) ≤
      (if a ≠ 0 ∧ c = 0 then (1:ℤ) else 0) +
      (if b ≠ 0 ∧ d = 0 then (1:ℤ) else 0) := by decide
  exact h _ _ _ _

lemma empty_fee (u v : Fin n → Fin 3) (k : ℕ) :
    (if (u ⊓ v) = 0 then (0:ℤ) else k) + (if (u ⊔ v) = 0 then (0:ℤ) else k) ≤
      (if u = 0 then (0:ℤ) else k) + (if v = 0 then (0:ℤ) else k) := by
  have hl (u : Fin n → Fin 3) : 0 ≤ u := fun x => Fin.zero_le _
  by_cases hu : u = 0
  · subst u
    rw [inf_eq_left.mpr (hl v),sup_eq_right.mpr (hl v)]
  by_cases hv : v = 0
  · subst v
    rw [inf_eq_right.mpr (hl u),sup_eq_left.mpr (hl u),add_comm]
  rw [if_neg hu,if_neg hv]
  split_ifs <;> omega

lemma fixed_fee (u : Fin n → Fin 3) (P : Finset (Finset (Fin n)))
    (hp : subpartition P) (ho : ∀ x, (∃ X ∈ P, x ∈ X) ↔ u x ≠ 0) (k : ℕ) :
    (k:ℤ) * (P.card - 1:ℕ) = (k:ℤ) * P.card - if u = 0 then (0:ℤ) else k := by
  by_cases hu : u = 0
  · have hem : P = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      intro X hX
      obtain ⟨x,hx⟩ := hp.1 X hX
      exact (ho x).mp ⟨X,hX,hx⟩ (by rw [hu];rfl)
    simp [hem,hu]
  have hpos : 1 ≤ P.card := by
    by_contra! h
    have he := card_eq_zero.mp (by omega : P.card = 0)
    apply hu
    funext x
    have h' := ho x
    simp [he] at h'
    exact h'
  rw [if_neg hu,Nat.cast_sub hpos,Nat.cast_one,mul_sub,mul_one]

end

section
open OMA.S_arxiv_2511_18952 Finset
open scoped BigOperators

variable {n e a k d m : ℕ}

open scoped Classical

/- Maximize the marked-row surplus for each prescribed state vector.
   The empty subpartition has surplus zero. -/
lemma abstract_envelope (C : Finset (Finset (Fin n)) → ℕ) (k : ℕ) :
    ∃ r : (Fin n → Fin 3) → ℤ,
    (∀ (u : Fin n → Fin 3), ∃ P : Finset (Finset (Fin n)), subpartition P ∧
      (∀ x, (∃ X ∈ P, x ∈ X) ↔ u x ≠ 0) ∧
      r u = (k:ℤ) * (P.card-1:ℕ) +
        (P.filter fun X => ∀ x ∈ X, u x = 1).card - C P) ∧
    (∀ (u : Fin n → Fin 3) (P : Finset (Finset (Fin n))), subpartition P →
      (∀ x, (∃ X ∈ P, x ∈ X) ↔ u x ≠ 0) →
      (k:ℤ) * (P.card-1:ℕ) +
        (P.filter fun X => ∀ x ∈ X, u x = 1).card - C P ≤ r u) := by
  let A (u : Fin n → Fin 3) := univ.filter (fun P : Finset (Finset (Fin n)) =>
    subpartition P ∧ (∀ x, (∃ X ∈ P, x ∈ X) ↔ u x ≠ 0))
  let B (u : Fin n → Fin 3) (P : Finset (Finset (Fin n))) := (k:ℤ) * (P.card-1:ℕ) +
    (P.filter fun X => ∀ x ∈ X, u x = 1).card - C P
  have hn (u) : (A u).Nonempty := by
    let X := univ.filter fun x => u x ≠ 0
    by_cases he : X.Nonempty
    · refine ⟨{X},mem_filter.mpr ⟨mem_univ _,?_,?_⟩⟩
      · simp [subpartition,he]
      intro x
      simp [X]
    refine ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [subpartition],?_⟩⟩
    intro x
    have hx : u x = 0 := by
      by_contra h
      exact he ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    simp [hx]
  choose P hp hm using (fun u => exists_max_image (A u) (B u) (hn u))
  refine ⟨fun u => B u (P u),?_,?_⟩
  · intro u
    obtain ⟨hs,ho⟩ := (mem_filter.mp (hp u)).2
    exact ⟨_,hs,ho,rfl⟩
  exact fun u Q hs ho => hm u Q (mem_filter.mpr ⟨mem_univ _,hs,ho⟩)

lemma abstract_row (C : Finset (Finset (Fin n)) → ℕ)
    (E : Sum (Fin e) (Fin a) → Fin n × Fin n)
    (L : (Fin n → Fin 3) → ℤ)
    (hc : ∀ (u : Fin n → Fin 3) (P : Finset (Finset (Fin n))), subpartition P →
      (∀ x, (∃ X ∈ P, x ∈ X) ↔ u x ≠ 0) →
      (C P : ℤ) = (∑ X ∈ P, ∑ i : Sum (Fin e) (Fin a),
        if (E i).1 ∉ X ∧ (E i).2 ∈ X then (1:ℤ) else 0) + L u)
    (u : Fin n → Fin 3) (P : Finset (Finset (Fin n)))
    (hp : subpartition P) (ho : ∀ x, (∃ X ∈ P, x ∈ X) ↔ u x ≠ 0) (k : ℕ) :
    (k:ℤ) * (P.card - 1:ℕ) +
      (P.filter fun X => ∀ x ∈ X, u x = 1).card - C P +
      L u =
      (∑ X ∈ P, ((k:ℤ) - (∑ i : Sum (Fin e) (Fin a),
        if (E i).1 ∉ X ∧ (E i).2 ∈ X then (1:ℤ) else 0) +
        if ∀ x ∈ X, u x = 1 then 1 else 0)) - if u = 0 then (0:ℤ) else k := by
  rw [fixed_fee u P hp ho k, hc u P hp ho, sum_add_distrib,
    sum_sub_distrib, sum_const,nsmul_eq_mul, sum_boole (fun X => ∀ x ∈ X, u x = 1) P]
  ring

set_option maxHeartbeats 1100000 in
lemma lifted_super (C : Finset (Finset (Fin n)) → ℕ) (k : ℕ)
    (r : (Fin n → Fin 3) → ℤ)
    (ha : (∀ (u : Fin n → Fin 3), ∃ P : Finset (Finset (Fin n)), subpartition P ∧
      (∀ x, (∃ X ∈ P, x ∈ X) ↔ u x ≠ 0) ∧
      r u = (k:ℤ) * (P.card-1:ℕ) +
        (P.filter fun X => ∀ x ∈ X, u x = 1).card - C P))
    (hb : (∀ (u : Fin n → Fin 3) (P : Finset (Finset (Fin n))), subpartition P →
      (∀ x, (∃ X ∈ P, x ∈ X) ↔ u x ≠ 0) →
      (k:ℤ) * (P.card-1:ℕ) +
        (P.filter fun X => ∀ x ∈ X, u x = 1).card - C P ≤ r u))
    (E : Sum (Fin e) (Fin a) → Fin n × Fin n)
    (L : (Fin n → Fin 3) → ℤ)
    (hc : ∀ (u : Fin n → Fin 3) (P : Finset (Finset (Fin n))), subpartition P →
      (∀ x, (∃ X ∈ P, x ∈ X) ↔ u x ≠ 0) →
      (C P : ℤ) = (∑ X ∈ P, ∑ i : Sum (Fin e) (Fin a),
        if (E i).1 ∉ X ∧ (E i).2 ∈ X then (1:ℤ) else 0) + L u) :
    ∀ u v, r u + L u + (r v + L v) ≤ r (u ⊓ v) + L (u ⊓ v) + (r (u ⊔ v) + L (u ⊔ v)) := by
  intro u v
  let w (X : Finset (Fin n)) := (k:ℤ) - (∑ i : Sum (Fin e) (Fin a),
    if (E i).1 ∉ X ∧ (E i).2 ∈ X then (1:ℤ) else 0)
  let F (u : Fin n → Fin 3) (P : Finset (Finset (Fin n))) :=
    ∑ X ∈ P, (w X + if ∀ x ∈ X, u x = 1 then 1 else 0)
  let fee (u : Fin n → Fin 3) := if u = 0 then (0:ℤ) else k
  have hw : ∀ X Y, w X + w Y ≤ w (X ∪ Y) + w (X ∩ Y) := split_cut (E) k
  obtain ⟨P,hp,hu,he⟩ := ha u
  obtain ⟨Q,hq,hv,hf⟩ := ha v
  obtain ⟨R,S,hr,hs,hm,hn,hg⟩ := sort_rows w hw u v P Q hp hq hu hv
  have h₁ : r u + L u = F u P - fee u := by
    rw [he]
    exact abstract_row C E L hc u P hp hu k
  have h₂ : r v + L v = F v Q - fee v := by
    rw [hf]
    exact abstract_row C E L hc v Q hq hv k
  have hi (a : Fin n → Fin 3) (B : Finset (Finset (Fin n))) (ht : subpartition B)
      (ho : ∀ x, (∃ X ∈ B, x ∈ X) ↔ a x ≠ 0) :
      F a B - fee a ≤ r a + L a := by
    exact (abstract_row C E L hc a B ht ho k).symm.le.trans (add_le_add (hb a B ht ho) le_rfl)
  change F u P + F v Q ≤ F (u ⊔ v) R + F (u ⊓ v) S at hg
  have hf' : fee (u ⊓ v) + fee (u ⊔ v) ≤ fee u + fee v := empty_fee u v k
  linarith only [h₁,h₂,hi _ _ hr hm,hi _ _ hs hn,hg,hf']

end

section
open OMA.S_arxiv_2511_18952 Finset
open scoped BigOperators

variable {n e a k d m : ℕ}

open scoped Classical

lemma plain_count (D : Sum (Fin e) (Fin a) → Fin n × Fin n)
    (C : Finset (Finset (Fin n)) → ℕ)
    (E : (Fin e → Bool) → Sum (Fin e) (Fin a) → Fin n × Fin n)
    (hc : ∀ P, C P =
      (Finset.univ.filter fun i : Fin e =>
        ∃ X ∈ P, ((D (.inl i)).1 ∈ X) ≠ ((D (.inl i)).2 ∈ X)).card +
        ∑ X ∈ P, (Finset.univ.filter fun i : Fin a =>
          (D (.inr i)).1 ∉ X ∧ (D (.inr i)).2 ∈ X).card)
    (he : ∀ z i, E z (.inl i) = if z i then (D (.inl i)).swap else D (.inl i))
    (ha : ∀ z i, E z (.inr i) = D (.inr i)) (z : Fin e → Bool)
    (u : Fin n → Fin 3) (P : Finset (Finset (Fin n)))
    (hp : subpartition P) (ho : ∀ x, (∃ X ∈ P, x ∈ X) ↔ u x ≠ 0) :
    (C P : ℤ) =
      (∑ X ∈ P, ∑ i : Sum (Fin e) (Fin a),
        if (E z i).1 ∉ X ∧ (E z i).2 ∈ X then (1:ℤ) else 0) +
      (∑ i : Fin e, if u (E z (.inl i)).1 ≠ 0 ∧
        u (E z (.inl i)).2 = 0 then (1:ℤ) else 0) := by
  have hem (i : Fin e) :
      (if ∃ X ∈ P, ((D (.inl i)).1 ∈ X) ≠ ((D (.inl i)).2 ∈ X) then (1:ℤ) else 0) =
      (∑ X ∈ P, if (E z (.inl i)).1 ∉ X ∧
        (E z (.inl i)).2 ∈ X then (1:ℤ) else 0) +
      if u (E z (.inl i)).1 ≠ 0 ∧ u (E z (.inl i)).2 = 0
        then (1:ℤ) else 0 := by
    rw [← one_link u P hp ho]
    by_cases h : z i = true
    · simp only [he,h,if_true,Prod.fst_swap,Prod.snd_swap]
      simp only [ne_comm]
    simp only [he,h,if_false,Bool.false_eq_true]
  have he := sum_congr (s₁ := univ) rfl (fun i _ => hem i)
  rw [sum_boole,sum_add_distrib,sum_comm] at he
  simp only [hc,Nat.cast_add,Nat.cast_sum,Fintype.sum_sum_type,sum_add_distrib]
  rw [he]
  have ha (X : Finset (Fin n)) :
      (∑ i : Fin a, if (E z (.inr i)).1 ∉ X ∧
        (E z (.inr i)).2 ∈ X then (1:ℤ) else 0) =
       ((univ.filter fun i : Fin a => (D (.inr i)).1 ∉ X ∧ (D (.inr i)).2 ∈ X).card:ℤ) := by
    rw [sum_boole]
    simp only [ha]
  simp only [ha]
  ring

set_option maxHeartbeats 1300000 in
lemma orient_fixed (D : Sum (Fin e) (Fin a) → Fin n × Fin n)
    (C : Finset (Finset (Fin n)) → ℕ)
    (E : (Fin e → Bool) → Sum (Fin e) (Fin a) → Fin n × Fin n)
    (hc : ∀ P, C P =
      (Finset.univ.filter fun i : Fin e =>
        ∃ X ∈ P, ((D (.inl i)).1 ∈ X) ≠ ((D (.inl i)).2 ∈ X)).card +
        ∑ X ∈ P, (Finset.univ.filter fun i : Fin a =>
          (D (.inr i)).1 ∉ X ∧ (D (.inr i)).2 ∈ X).card)
    (he : ∀ z i, E z (.inl i) = if z i then (D (.inl i)).swap else D (.inl i))
    (ha : ∀ z i, E z (.inr i) = D (.inr i))
    (k : ℕ) (Z : Finset (Fin n))
    (h : ∀ P, subpartition P →
      k*(P.card-1) + (P.filter fun X => Disjoint X Z).card ≤ C P) :
    ∃ z : Fin e → Bool, ∀ P : Finset (Finset (Fin n)), subpartition P →
      (k:ℤ)*(P.card-1:ℕ) + (P.filter fun X => Disjoint X Z).card ≤
      ∑ X ∈ P, ∑ i : Sum (Fin e) (Fin a),
        if (E z i).1 ∉ X ∧ (E z i).2 ∈ X then (1:ℤ) else 0 := by
  obtain ⟨r,hr,hb⟩ := abstract_envelope C k
  have hR : ∀ u, (∀ x ∈ Z, u x ≠ 1) → r u ≤ 0 := by
    intro u hu
    obtain ⟨P,hp,_,hu'⟩ := hr u
    have hm : (P.filter fun X => ∀ x ∈ X, u x = 1) ⊆ P.filter fun X => Disjoint X Z := by
      intro X hX
      obtain ⟨hX,h₁⟩ := mem_filter.mp hX
      exact mem_filter.mpr ⟨hX,disjoint_left.mpr fun x hx hz => hu _ hz (h₁ _ hx)⟩
    rw [hu',sub_nonpos,← Nat.cast_mul,← Nat.cast_add,Nat.cast_le]
    exact (Nat.add_le_add_left (card_le_card hm) _).trans (h _ hp)
  let L (i : Fin e) (b : Bool) (u : Fin n → Fin 3) : ℤ :=
    let p := if b then (D (.inl i)).swap else D (.inl i)
    if u p.1 ≠ 0 ∧ u p.2 = 0 then 1 else 0
  have hl (i b u v) : L i b (u ⊓ v) + L i b (u ⊔ v) ≤ L i b u + L i b v :=
    sorted_cut u v _ _
  let K (u : Fin n → Fin 3) := ∀ x ∈ Z, u x ≠ 1
  have hclosed (u v) (hu : K u) (hv : K v) : K (u ⊓ v) ∧ K (u ⊔ v) := by
    have haux (a b : Fin 3) (ha : a ≠ 1) (hb : b ≠ 1) : a ⊓ b ≠ 1 ∧ a ⊔ b ≠ 1 := by
      rcases le_total a b with h|h
      · rw [inf_eq_left.mpr h,sup_eq_right.mpr h]
        exact ⟨ha,hb⟩
      rw [inf_eq_right.mpr h,sup_eq_left.mpr h]
      exact ⟨hb,ha⟩
    exact ⟨fun x hx => (haux _ _ (hu x hx) (hv x hx)).1,
      fun x hx => (haux _ _ (hu x hx) (hv x hx)).2⟩
  have hl' (i b u) : 0 ≤ L i b u ∧ L i b u ≤ 1 := by
    dsimp only [L]
    split <;> omega
  have hopp (i u v) (hu : 0 < L i false u) (hv : 0 < L i true v) :
      L i false (u ⊓ v) = 0 ∧ L i false (u ⊔ v) = 0 := by
    have haux : ∀ x y w t : Fin 3,
        (0 < if x ≠ 0 ∧ y = 0 then (1:ℤ) else 0) →
        (0 < if t ≠ 0 ∧ w = 0 then (1:ℤ) else 0) →
        (if x ⊓ w ≠ 0 ∧ y ⊓ t = 0 then (1:ℤ) else 0) = 0 ∧
        (if x ⊔ w ≠ 0 ∧ y ⊔ t = 0 then (1:ℤ) else 0) = 0 := by decide
    exact haux (u (D (.inl i)).1) (u (D (.inl i)).2)
      (v (D (.inl i)).1) (v (D (.inl i)).2) hu hv
  have lift (z : Fin e → Bool) :
      ∀ u v, (r u + ∑ i, L i (z i) u) + (r v + ∑ i, L i (z i) v) ≤
        (r (u ⊓ v) + ∑ i, L i (z i) (u ⊓ v)) +
        (r (u ⊔ v) + ∑ i, L i (z i) (u ⊔ v)) := by
    apply lifted_super C k r hr hb (E z) (fun u => ∑ i, L i (z i) u)
    intro u P hp ho
    rw [plain_count D C E hc he ha z u P hp ho]
    simp only [he,L]
  obtain ⟨z,hz⟩ := orientation_choice univ K hclosed L hl hl' hopp r hR (lift)
  refine ⟨z,?_⟩
  intro P hP
  let u (x : Fin n) : Fin 3 :=
    if ∃ X ∈ P, x ∈ X then (if x ∈ Z then 2 else 1) else 0
  have hc' : K u := by
    intro x hx
    simp only [u,if_pos hx]
    split <;> decide
  have ho (x) : (∃ X ∈ P, x ∈ X) ↔ u x ≠ 0 := by
    dsimp only [u]
    by_cases h₀ : ∃ X ∈ P, x ∈ X <;> by_cases hx : x ∈ Z <;> simp [h₀,hx]
  have ht : (P.filter fun X => ∀ x ∈ X, u x = 1) = P.filter fun X => Disjoint X Z := by
    apply filter_congr
    intro X hX
    rw [disjoint_left]
    constructor
    · intro h x hx hx'
      have hv := h x hx
      simp [u,show ∃ Y ∈ P, x ∈ Y from ⟨X,hX,hx⟩,hx'] at hv
    intro h x hx
    simp [u,show ∃ Y ∈ P, x ∈ Y from ⟨X,hX,hx⟩,h hx]
  have h₁ := hb u P hP ho
  rw [ht, plain_count D C E hc he ha z u P hP ho] at h₁
  have h₂ := hz u hc'
  simp only [he] at h₁
  simp only [L] at h₂
  have trans (A B C D : ℤ) (h₁ : A - (B+C) ≤ D) (h₂ : D + C ≤ 0) : A ≤ B := by omega
  exact trans _ _ _ _ h₁ h₂

end

section
open OMA.S_arxiv_2511_18952 Finset
open scoped BigOperators

variable {n e a k d m : ℕ}

/-- The bonus for missing a root set is supermodular. -/
lemma misses (X Y Z : Finset (Fin n)) :
    (if Disjoint X Z then (1:ℤ) else 0) + (if Disjoint Y Z then (1:ℤ) else 0) ≤
    (if Disjoint (X ∪ Y) Z then (1:ℤ) else 0) +
      (if Disjoint (X ∩ Y) Z then (1:ℤ) else 0) := by
  simp only [disjoint_union_left]
  have h₁ : Disjoint X Z → Disjoint (X ∩ Y) Z :=
    fun h => h.mono_left inter_subset_left
  have h₂ : Disjoint Y Z → Disjoint (X ∩ Y) Z :=
    fun h => h.mono_left inter_subset_right
  split_ifs <;> first | omega | tauto

lemma without_bonus (w : Finset (Fin n) → ℤ) (P : Finset (Finset (Fin n)))
    (hp : subpartition P) (u : Fin n → Fin 3) (hu : ∀ x, u x ≠ 1) :
    (∑ X ∈ P, (w X + if ∀ x ∈ X, u x = 1 then 1 else 0)) = ∑ X ∈ P, w X := by
  refine sum_congr rfl fun X hx => ?_
  obtain ⟨x,h⟩ := hp.1 X hx
  have h' : ¬∀ y ∈ X, u y = 1 := fun ht => hu x (ht x h)
  rw [if_neg h',add_zero]

/- Intersections of supports of tight subpartitions are tight supports. -/
set_option maxHeartbeats 700000 in
lemma tight_inter (w : Finset (Fin n) → ℤ)
    (hw : ∀ X Y, w X + w Y ≤ w (X ∪ Y) + w (X ∩ Y))
    (b : ℤ) (hb : ∀ P, subpartition P → ∑ X ∈ P, w X ≤ b)
    (P Q : Finset (Finset (Fin n))) (hp : subpartition P) (hq : subpartition Q)
    (he : ∑ X ∈ P, w X = b) (hf : ∑ X ∈ Q, w X = b) :
    ∃ S, subpartition S ∧ (∑ X ∈ S, w X) = b ∧
      S.biUnion id = P.biUnion id ∩ Q.biUnion id := by
  let u (x) : Fin 3 := if x ∈ P.biUnion id then 2 else 0
  let v (x) : Fin 3 := if x ∈ Q.biUnion id then 2 else 0
  have hu (x) : (∃ X ∈ P, x ∈ X) ↔ u x ≠ 0 := by
    have heq : (∃ X ∈ P, x ∈ X) ↔ x ∈ P.biUnion id := by simp
    rw [heq]
    dsimp only [u]
    split <;> simp [*]
  have hv (x) : (∃ X ∈ Q, x ∈ X) ↔ v x ≠ 0 := by
    have heq : (∃ X ∈ Q, x ∈ X) ↔ x ∈ Q.biUnion id := by simp
    rw [heq]
    dsimp only [v]
    split <;> simp [*]
  obtain ⟨R,S,hr,hs,_,hS,hc⟩ := sort_rows w hw u v P Q hp hq hu hv
  rw [without_bonus w P hp u (by intro x; dsimp only [u]; split <;> decide),
      without_bonus w Q hq v (by intro x; dsimp only [v]; split <;> decide),
      without_bonus w R hr (u ⊔ v) (by
        intro x; simp only [Pi.sup_apply,u,v]; split_ifs <;> decide),
      without_bonus w S hs (u ⊓ v) (by
        intro x; simp only [Pi.inf_apply,u,v]; split_ifs <;> decide)] at hc
  refine ⟨S,hs,by linarith only [hc,he,hf,hb R hr,hb S hs],?_⟩
  ext x
  rw [mem_biUnion,mem_inter]
  simp only [id_eq,hS,Pi.inf_apply,u,v]
  by_cases h : x ∈ P.biUnion id <;> by_cases j : x ∈ Q.biUnion id <;> simp only [h,j,if_true,if_false] <;> decide

lemma tight_member (hn : 2 ≤ n) (w : Finset (Fin n) → ℤ)
    (hw : ∀ X Y, w X + w Y ≤ w (X ∪ Y) + w (X ∩ Y))
    (b : ℤ) (hpos : 0 < b) (hb : ∀ P, subpartition P → ∑ X ∈ P, w X ≤ b) :
    ∃ x : Fin n, ∀ P, subpartition P → (∑ X ∈ P, w X) = b → x ∈ P.biUnion id := by
  classical
  let T := univ.filter fun P : Finset (Finset (Fin n)) =>
    subpartition P ∧ (∑ X ∈ P, w X) = b
  by_cases ht : T.Nonempty
  · obtain ⟨P,hP,hm⟩ := exists_min_image T (fun P => (P.biUnion id).card) ht
    obtain ⟨hp,he⟩ := (mem_filter.mp hP).2
    have hn' : P.Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at he
      omega
    obtain ⟨X,hx⟩ := hn'
    obtain ⟨x,hy⟩ := hp.1 X hx
    refine ⟨x,?_⟩
    intro Q hq hf
    obtain ⟨S,hs,hh,hS⟩ := tight_inter w hw b hb P Q hp hq he hf
    have hsub : S.biUnion id ⊆ P.biUnion id := by rw [hS]; exact inter_subset_left
    have heq := eq_of_subset_of_card_le hsub (hm S (mem_filter.mpr ⟨mem_univ _,hs,hh⟩))
    have hx' : x ∈ P.biUnion id := mem_biUnion.mpr ⟨X,hx,hy⟩
    have ha : x ∈ S.biUnion id := heq.symm ▸ hx'
    rw [hS] at ha
    exact (mem_inter.mp ha).2
  exact ⟨⟨0,by omega⟩,fun P hp he => (ht ⟨P,mem_filter.mpr ⟨mem_univ _,hp,he⟩⟩).elim⟩

end

section
open OMA.S_arxiv_2511_18952 Finset
open scoped BigOperators

variable {n e a k d m : ℕ}

/- Greedily pay for an integral supermodular demand using k roots.
   Several of the roots can be the same vertex. -/
lemma distribute (hn : 2 ≤ n) (k : ℕ) (w : Finset (Fin n) → ℤ)
    (hw : ∀ X Y, w X + w Y ≤ w (X ∪ Y) + w (X ∩ Y))
    (hb : ∀ P, subpartition P → (∑ X ∈ P, w X) ≤ k) :
    ∃ f : Fin k → Fin n, ∀ X : Finset (Fin n), X.Nonempty →
      w X ≤ ∑ i, if f i ∈ X then (1:ℤ) else 0 := by
  induction k generalizing w with
  | zero =>
    refine ⟨Fin.elim0,?_⟩
    intro X hx
    simpa using hb {X} (by simp [subpartition,hx])
  | succ k ih =>
    obtain ⟨x,hx⟩ := tight_member hn w hw _ (by omega) hb
    let w' (X : Finset (Fin n)) := w X - if x ∈ X then 1 else 0
    have hw' (X Y) : w' X + w' Y ≤ w' (X ∪ Y) + w' (X ∩ Y) := by
      have h := hw X Y
      simp only [w',mem_inter,mem_union]
      by_cases h₁ : x ∈ X <;> by_cases h₂ : x ∈ Y <;> simp [h₁,h₂] <;> omega
    have hb' (P) (hp : subpartition P) : (∑ X ∈ P, w' X) ≤ k := by
      simp only [w',sum_sub_distrib,sum_boole]
      rcases (hb P hp).eq_or_lt with h|h
      · obtain ⟨X,hX,hxx⟩ := mem_biUnion.mp (hx P hp h)
        have hm := card_pos.mpr (show (P.filter fun Y => x ∈ Y).Nonempty from
          ⟨X,mem_filter.mpr ⟨hX,hxx⟩⟩)
        omega
      omega
    obtain ⟨f,hf⟩ := ih w' hw' hb'
    refine ⟨Fin.cons x f,?_⟩
    intro X hX
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    have h := hf X hX
    dsimp only [w'] at h
    omega

end

section
open OMA.S_arxiv_2511_18952 Finset
open scoped BigOperators

variable {n e a k d m : ℕ}

open scoped Classical

lemma raw_roots (E : Sum (Fin e) (Fin a) → Fin n × Fin n) (k : ℕ) (hn : 2 ≤ n)
    (Z : Finset (Fin n)) (h : ∀ P : Finset (Finset (Fin n)), subpartition P →
      (k:ℤ)*(P.card-1:ℕ) + (P.filter fun X => Disjoint X Z).card ≤
      ∑ X ∈ P, ∑ i : Sum (Fin e) (Fin a),
        if (E i).1 ∉ X ∧ (E i).2 ∈ X then (1:ℤ) else 0) :
    ∃ f : Fin k → Fin n,
      let R : Option (Fin k) → Finset (Fin n) := fun j => j.elim Z (fun i => {f i})
      ∀ X : Finset (Fin n), X.Nonempty →
        (∑ i, if Disjoint X (R i) then (1:ℤ) else 0) ≤
        ∑ l, if (E l).1 ∉ X ∧ (E l).2 ∈ X then (1:ℤ) else 0 := by
  let w (X : Finset (Fin n)) := (k:ℤ) -
      (∑ l, if (E l).1 ∉ X ∧ (E l).2 ∈ X then (1:ℤ) else 0) +
      if Disjoint X Z then 1 else 0
  have hw (X Y) : w X + w Y ≤ w (X ∪ Y) + w (X ∩ Y) := by
    simp only [w]
    linarith only [split_cut (E) k X Y,misses X Y Z]
  have hb (P) (hp : subpartition P) : (∑ X ∈ P, w X) ≤ k := by
    by_cases hn : P.Nonempty
    · have he := h P hp
      have ht : 1 ≤ P.card := card_pos.mpr hn
      rw [Nat.cast_sub ht,Nat.cast_one] at he
      simp only [w,sum_add_distrib,sum_sub_distrib,
        sum_boole (fun X => Disjoint X Z) P,sum_const,nsmul_eq_mul]
      linarith only [he]
    simp [not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨f,hf⟩ := distribute hn k w hw hb
  refine ⟨f,?_⟩
  intro R X hX
  have hsum : (∑ i, if Disjoint X (R i) then (1:ℤ) else 0) =
      (if Disjoint X Z then (1:ℤ) else 0) +
      ((k:ℤ) - ∑ i, if f i ∈ X then (1:ℤ) else 0) := by
    rw [Fintype.sum_option]
    have he : (∑ i : Fin k, if Disjoint X {f i} then (1:ℤ) else 0) =
        ∑ i : Fin k, ((1:ℤ) - if f i ∈ X then 1 else 0) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases hh : f i ∈ X <;> simp [hh]
    rw [sum_sub_distrib] at he
    simp only [R,Option.elim]
    congr 1
    simpa using he
  rw [hsum]
  have hr := hf X hX
  dsimp only [w] at hr
  omega

/- For applying the abstract orientation theorem only, a reserved label
   contributes zero to every cut, represented by a pair of equal endpoints.
   We restore the prescribed directions on these labels on output. -/
set_option maxHeartbeats 1600000 in
lemma reserve (G : MixedGraph n e a) (k : ℕ) (hn : 2 ≤ n)
    (Z : Finset (Fin n)) (W : Links e a) (z₀ : Fin e → Bool)
    (h : ∀ Q, subpartition Q →
        k*(Q.card-1) + (Q.filter fun X => Disjoint X Z).card ≤
        (Finset.univ.filter fun i : Fin e => Sum.inl i ∉ W ∧
          ∃ X ∈ Q, ((G.ends (.inl i)).1 ∈ X) ≠ ((G.ends (.inl i)).2 ∈ X)).card +
        ∑ X ∈ Q, (Finset.univ.filter fun i : Fin a => Sum.inr i ∉ W ∧
          (G.ends (.inr i)).1 ∉ X ∧ (G.ends (.inr i)).2 ∈ X).card) :
    ∃ (z : Fin e → Bool) (f : Fin k → Fin n),
      (∀ l ∈ W, direction G z l = direction G z₀ l) ∧
      let R : Option (Fin k) → Finset (Fin n) := fun j => j.elim Z (fun i => {f i})
      ∀ X : Finset (Fin n), X.Nonempty →
        (∑ i, if Disjoint X (R i) then (1:ℤ) else 0) ≤
        ∑ l ∈ (univ \ W), if (direction G z l).1 ∉ X ∧ (direction G z l).2 ∈ X then (1:ℤ) else 0 := by
  let D (l : Sum (Fin e) (Fin a)) :=
    if l ∈ W then ((G.ends l).1,(G.ends l).1) else G.ends l
  let E (z : Fin e → Bool) (l : Sum (Fin e) (Fin a)) :=
    Sum.elim (fun i => if z i then (D (.inl i)).swap else D (.inl i)) (fun i => D (.inr i)) l
  let C (Q : Finset (Finset (Fin n))) := (Finset.univ.filter fun i : Fin e => Sum.inl i ∉ W ∧
          ∃ X ∈ Q, ((G.ends (.inl i)).1 ∈ X) ≠ ((G.ends (.inl i)).2 ∈ X)).card +
        ∑ X ∈ Q, (Finset.univ.filter fun i : Fin a => Sum.inr i ∉ W ∧
          (G.ends (.inr i)).1 ∉ X ∧ (G.ends (.inr i)).2 ∈ X).card
  have hc (P) : C P =
      (Finset.univ.filter fun i : Fin e =>
        ∃ X ∈ P, ((D (.inl i)).1 ∈ X) ≠ ((D (.inl i)).2 ∈ X)).card +
        ∑ X ∈ P, (Finset.univ.filter fun i : Fin a =>
          (D (.inr i)).1 ∉ X ∧ (D (.inr i)).2 ∈ X).card := by
    apply congrArg₂ (· + ·)
    · apply congrArg card
      apply filter_congr
      intro i _
      by_cases hi : Sum.inl i ∈ W <;> simp [D,hi]
    apply sum_congr rfl
    intro X _
    apply congrArg card
    apply filter_congr
    intro i _
    by_cases hi : Sum.inr i ∈ W
    · simp [D,hi]
    simp [D,hi]
  obtain ⟨u,hu⟩ := orient_fixed D C E hc (fun _ _ => rfl) (fun _ _ => rfl) k Z h
  obtain ⟨f,hf⟩ := raw_roots (E u) k hn Z hu
  let z := fun i => if Sum.inl i ∈ W then z₀ i else u i
  refine ⟨z,f,?_,?_⟩
  · intro l hl
    cases l <;> simp [direction,z,hl]
  intro R X hx
  apply le_trans (hf X hx)
  have hfilter : (univ \ W) = univ.filter fun l => l ∉ W := by ext; simp
  rw [hfilter,sum_filter]
  apply le_of_eq
  apply sum_congr rfl
  intro l _
  cases l with
  | inl i =>
    by_cases hi : Sum.inl i ∈ W
    · cases hui : u i <;> simp [E,D,hi,hui]
    simp [E,D,direction,z,hi]
  | inr i =>
    by_cases hi : Sum.inr i ∈ W
    · simp [E,D,hi]
    rw [if_pos hi,show E u (.inr i) = direction G z (.inr i) from if_neg hi]

end

section
open OMA.S_arxiv_2511_18952 Finset
open scoped BigOperators

variable {n e a k d m : ℕ}
variable {ι β : Type} [Fintype ι]

/- We prove the disjoint branchings criterion by growing their
   root sets. In a tight intersection there is no room to lose
   a previously represented root set. -/
lemma tight_meet (E : β → Fin n × Fin n) (A : Finset β) (R : ι → Finset (Fin n))
    (hs : (∀ X : Finset (Fin n), X.Nonempty →
      (∑ i, if Disjoint X (R i) then (1:ℤ) else 0) ≤
        ∑ l ∈ A, if (E l).1 ∉ X ∧ (E l).2 ∈ X then (1:ℤ) else 0))
    (j : ι) (X Y : Finset (Fin n)) (hne : (X ∩ Y).Nonempty)
    (hx : ¬Disjoint X (R j)) (hy : ¬Disjoint Y (R j))
    (ex : (∑ i, if Disjoint X (R i) then (1:ℤ) else 0) = (∑ l ∈ A, if (E l).1 ∉ X ∧ (E l).2 ∈ X then (1:ℤ) else 0))
    (ey : (∑ i, if Disjoint Y (R i) then (1:ℤ) else 0) = (∑ l ∈ A, if (E l).1 ∉ Y ∧ (E l).2 ∈ Y then (1:ℤ) else 0)) :
    ¬Disjoint (X ∩ Y) (R j) ∧
    (∑ i, if Disjoint (X ∩ Y) (R i) then (1:ℤ) else 0) =
    ∑ l ∈ A, if (E l).1 ∉ X ∩ Y ∧ (E l).2 ∈ X ∩ Y then (1:ℤ) else 0 := by
  have h₁ := sum_le_sum (s := univ) fun i _ => misses X Y (R i)
  have h₂ := sum_le_sum (s := A) fun l _ => cut_bit X Y (E l).1 (E l).2
  simp only [sum_add_distrib] at h₁ h₂
  obtain ⟨x,hxx⟩ := hne
  have hu := hs (X ∪ Y) ⟨x,mem_union_left _ (mem_inter.mp hxx).1⟩
  have hi := hs (X ∩ Y) ⟨x,hxx⟩
  constructor
  · intro hz
    have htt := sum_lt_sum (s := univ) (fun i _ => misses X Y (R i))
      (show ∃ i ∈ (univ : Finset ι),
        (if Disjoint X (R i) then (1:ℤ) else 0) + (if Disjoint Y (R i) then (1:ℤ) else 0) <
        (if Disjoint (X ∪ Y) (R i) then (1:ℤ) else 0) +
          (if Disjoint (X ∩ Y) (R i) then (1:ℤ) else 0) from
        ⟨j,mem_univ _,by rw [if_neg hx,if_neg hy,if_pos hz]; split <;> omega⟩)
    simp only [sum_add_distrib] at htt
    linarith only [htt,h₂,hu,hi,ex,ey]
  linarith only [h₁,h₂,hu,hi,ex,ey]

lemma all_tight (E : β → Fin n × Fin n) (A : Finset β) (R : ι → Finset (Fin n))
    (hn : 2 ≤ n)
    (hs : (∀ X : Finset (Fin n), X.Nonempty →
      (∑ i, if Disjoint X (R i) then (1:ℤ) else 0) ≤
        ∑ l ∈ A, if (E l).1 ∉ X ∧ (E l).2 ∈ X then (1:ℤ) else 0)) :
    (∀ i, (R i).Nonempty) ∧
    (∑ i, if Disjoint univ (R i) then (1:ℤ) else 0) =
    ∑ l ∈ A, if (E l).1 ∉ (univ : Finset (Fin n)) ∧ (E l).2 ∈ (univ : Finset (Fin n)) then (1:ℤ) else 0 := by
  have hu := hs univ ⟨⟨0,by omega⟩,mem_univ _⟩
  have he : (∑ l ∈ A, if (E l).1 ∉ (univ : Finset (Fin n)) ∧
      (E l).2 ∈ (univ : Finset (Fin n)) then (1:ℤ) else 0) = 0 := by simp
  rw [he] at hu ⊢
  rw [sum_boole] at hu ⊢
  refine ⟨?_,by omega⟩
  intro i
  by_contra hi
  have hd : Disjoint univ (R i) := by simp [not_nonempty_iff_eq_empty.mp hi]
  have hh : 0 < (univ.filter fun j => Disjoint univ (R j)).card :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hd⟩⟩
  omega

lemma internal_link (E : β → Fin n × Fin n) (A : Finset β) (R : ι → Finset (Fin n))
    (hs : (∀ X : Finset (Fin n), X.Nonempty →
      (∑ i, if Disjoint X (R i) then (1:ℤ) else 0) ≤
        ∑ l ∈ A, if (E l).1 ∉ X ∧ (E l).2 ∈ X then (1:ℤ) else 0))
    (j : ι) (X : Finset (Fin n)) (hx : ¬Disjoint X (R j))
    (hy : (X \ R j).Nonempty)
    (ex : (∑ i, if Disjoint X (R i) then (1:ℤ) else 0) = (∑ l ∈ A, if (E l).1 ∉ X ∧ (E l).2 ∈ X then (1:ℤ) else 0)) :
    ∃ l ∈ A, (E l).1 ∈ X ∧ (E l).1 ∈ R j ∧ (E l).2 ∈ X \ R j := by
  have hle (i) (_ : i ∈ (univ : Finset ι)) :
      (if Disjoint X (R i) then (1:ℤ) else 0) ≤
      (if Disjoint (X \ R j) (R i) then (1:ℤ) else 0) := by
    by_cases he : Disjoint X (R i)
    · rw [if_pos he,if_pos (he.mono_left sdiff_subset)]
    rw [if_neg he]
    split <;> omega
  have hlt := sum_lt_sum hle ⟨j,mem_univ _,by
    rw [if_neg hx, if_pos sdiff_disjoint]
    norm_num⟩
  have h₁ := hs _ hy
  by_contra! hb
  have h₂ : (∑ l ∈ A, if (E l).1 ∉ X \ R j ∧ (E l).2 ∈ X \ R j then (1:ℤ) else 0) ≤
      ∑ l ∈ A, if (E l).1 ∉ X ∧ (E l).2 ∈ X then (1:ℤ) else 0 := by
    refine sum_le_sum fun l hl => ?_
    by_cases he : (E l).1 ∉ X \ R j ∧ (E l).2 ∈ X \ R j
    · have ha : (E l).1 ∉ X := by
        intro h
        exact he.1 (mem_sdiff.mpr ⟨h,fun h' => hb l hl h h' he.2⟩)
      rw [if_pos he,if_pos ⟨ha,(mem_sdiff.mp he.2).1⟩]
    rw [if_neg he]
    split <;> omega
  exact (not_lt_of_ge (h₁.trans (h₂.trans ex.ge))) hlt

end

section
open OMA.S_arxiv_2511_18952 Finset
open scoped BigOperators

variable {n e a k d m : ℕ}
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq β]

/- Lovász's growing argument. Take a smallest tight set meeting
   both sides of the chosen root set. A link supplied inside it
   has no tight obstruction, by the tight intersection lemma. -/
set_option maxHeartbeats 850000 in
omit [DecidableEq ι] [DecidableEq β] in
lemma good_arc (hn : 2 ≤ n) (E : β → Fin n × Fin n) (A : Finset β)
    (R : ι → Finset (Fin n))
    (hs : (∀ X : Finset (Fin n), X.Nonempty →
      (∑ i, if Disjoint X (R i) then (1:ℤ) else 0) ≤
        ∑ l ∈ A, if (E l).1 ∉ X ∧ (E l).2 ∈ X then (1:ℤ) else 0)) (j : ι) (hj : R j ≠ univ) :
    ∃ l ∈ A, (E l).1 ∈ R j ∧ (E l).2 ∉ R j ∧
      ∀ X : Finset (Fin n), (E l).1 ∉ X → (E l).2 ∈ X →
      (∑ i, if Disjoint X (R i) then (1:ℤ) else 0) = (∑ l ∈ A, if (E l).1 ∉ X ∧ (E l).2 ∈ X then (1:ℤ) else 0) → Disjoint X (R j) := by
  classical
  let T := univ.filter fun X : Finset (Fin n) =>
    (¬ Disjoint X (R j)) ∧ (X \ R j).Nonempty ∧ (∑ i, if Disjoint X (R i) then (1:ℤ) else 0) = (∑ l ∈ A, if (E l).1 ∉ X ∧ (E l).2 ∈ X then (1:ℤ) else 0)
  obtain ⟨hR,he⟩ := all_tight E A R hn hs
  have ht : T.Nonempty := by
    obtain ⟨x,hx⟩ := hR j
    have hnu : (univ \ R j).Nonempty := by
      by_contra h
      exact hj (eq_univ_of_forall fun y => by
        by_contra hh
        exact h ⟨y,mem_sdiff.mpr ⟨mem_univ _,hh⟩⟩)
    exact ⟨univ,mem_filter.mpr ⟨mem_univ _,not_disjoint_iff.mpr ⟨x,mem_univ _,hx⟩,hnu,he⟩⟩
  obtain ⟨W,hw,hm⟩ := exists_min_image T Finset.card ht
  obtain ⟨hW,hc,hee⟩ := (mem_filter.mp hw).2
  obtain ⟨l,hl,ha,hb,hd⟩ := internal_link E A R hs j W hW hc hee
  obtain ⟨hv,hr⟩ := mem_sdiff.mp hd
  refine ⟨l,hl,hb,hr,?_⟩
  intro X h₁ h₂ h₃
  by_contra hh
  have hm' := mem_inter.mpr ⟨hv,h₂⟩
  obtain ⟨h₄,h₅⟩ := tight_meet E A R hs j W X ⟨_,hm'⟩ hW hh hee h₃
  have hi : W ∩ X ∈ T :=
    mem_filter.mpr ⟨mem_univ _,h₄,⟨_,mem_sdiff.mpr ⟨hm',hr⟩⟩,h₅⟩
  have heq := eq_of_subset_of_card_le (show W ∩ X ⊆ W from inter_subset_left) (hm _ hi)
  exact h₁ (mem_inter.mp (show (E l).1 ∈ W ∩ X by rw [heq]; exact ha)).2

lemma grow_roots (hn : 2 ≤ n) (E : β → Fin n × Fin n) (A : Finset β)
    (R : ι → Finset (Fin n))
    (hs : (∀ X : Finset (Fin n), X.Nonempty →
      (∑ i, if Disjoint X (R i) then (1:ℤ) else 0) ≤
        ∑ l ∈ A, if (E l).1 ∉ X ∧ (E l).2 ∈ X then (1:ℤ) else 0)) (j : ι) (hj : R j ≠ univ) :
    ∃ l ∈ A, (E l).1 ∈ R j ∧ (E l).2 ∉ R j ∧
      let R' : ι → Finset (Fin n) := fun i => if i = j then insert (E l).2 (R i) else R i
      ∀ X : Finset (Fin n), X.Nonempty →
        (∑ i, if Disjoint X (R' i) then (1:ℤ) else 0) ≤
          ∑ b ∈ A.erase l, if (E b).1 ∉ X ∧ (E b).2 ∈ X then (1:ℤ) else 0 := by
  obtain ⟨l,hl,ha,hb,hc⟩ := good_arc hn E A R hs j hj
  refine ⟨l,hl,ha,hb,?_⟩
  intro R' X hx
  have h₁ := hs X hx
  have h₂ := sum_erase_add A (fun b => if (E b).1 ∉ X ∧ (E b).2 ∈ X then (1:ℤ) else 0) hl
  have he : (∑ i ∈ univ.erase j, if Disjoint X (R' i) then (1:ℤ) else 0) =
      ∑ i ∈ univ.erase j, if Disjoint X (R i) then (1:ℤ) else 0 := by
    refine sum_congr rfl fun i hi => ?_
    simp only [R',if_neg (mem_erase.mp hi).1]
  rw [← sum_erase_add univ _ (mem_univ j),he]
  have h₃ := sum_erase_add univ (fun i => if Disjoint X (R i) then (1:ℤ) else 0) (mem_univ j)
  have h₄ : (if Disjoint X (R' j) then (1:ℤ) else 0) ≤
      (if Disjoint X (R j) then (1:ℤ) else 0) := by
    by_cases h : Disjoint X (R' j)
    · have hsub : R j ⊆ R' j := by simp [R']
      rw [if_pos h,if_pos (h.mono_right hsub)]
    rw [if_neg h]
    split <;> omega
  by_cases he' : (E l).1 ∉ X ∧ (E l).2 ∈ X
  · rw [if_pos he'] at h₂
    rcases h₁.eq_or_lt with h|h
    · have hh := hc X he'.1 he'.2 h
      have nn : ¬ Disjoint X (R' j) :=
        not_disjoint_iff.mpr ⟨_,he'.2,by simp [R']⟩
      rw [if_pos hh] at h₃
      rw [if_neg nn]
      omega
    omega
  rw [if_neg he'] at h₂
  omega

end

section
open OMA.S_arxiv_2511_18952 Finset
open scoped BigOperators

variable {n e a k d m : ℕ}
variable {ι β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq β]

/- Restore one growth link. The old height function shifted by one
   above the old roots makes the acyclicity assertion elementary. -/
omit [Fintype ι] [DecidableEq ι] in
lemma graft_link (E : β → Fin n × Fin n) (B : Finset β) (X : Finset (Fin n))
    (edge : β) (h₀ : edge ∉ B) (h₁ : (E edge).1 ∈ X) (h₂ : (E edge).2 ∉ X)
    (h : (B).card + (insert (E edge).2 X).card = n ∧
      (∀ l ∈ (B), (E l).2 ∉ (insert (E edge).2 X)) ∧
      (∀ l ∈ (B), ∀ j ∈ (B), (E l).2 = (E j).2 → l = j) ∧
      ∃ h : Fin n → ℕ, ∀ l ∈ (B), h (E l).1 < h (E l).2) :
    (insert edge B).card + (X).card = n ∧
      (∀ l ∈ (insert edge B), (E l).2 ∉ (X)) ∧
      (∀ l ∈ (insert edge B), ∀ j ∈ (insert edge B), (E l).2 = (E j).2 → l = j) ∧
      ∃ h : Fin n → ℕ, ∀ l ∈ (insert edge B), h (E l).1 < h (E l).2 := by
  obtain ⟨hs,he,hi,f,hf⟩ := h
  have hh (b) (hb : b ∈ B) : (E b).2 ≠ (E edge).2 ∧ (E b).2 ∉ X := by
    simpa only [mem_insert,not_or] using he b hb
  refine ⟨?_,?_,?_,fun x => if x ∈ X then 0 else f x + 1,?_⟩
  · rw [card_insert_of_notMem h₀]
    rw [card_insert_of_notMem h₂] at hs
    omega
  · intro b hb
    rcases mem_insert.mp hb with rfl|hb'
    · exact h₂
    exact (hh _ hb').2
  · intro b hb c hc heq
    rcases mem_insert.mp hb with hb'|hb' <;> rcases mem_insert.mp hc with hc'|hc'
    · exact hb'.trans hc'.symm
    · subst b
      exact ((hh _ hc').1 heq.symm).elim
    · subst c
      exact ((hh _ hb').1 heq).elim
    exact hi _ hb' _ hc' heq
  intro b hb
  rcases mem_insert.mp hb with hb'|hb'
  · subst b
    simp [h₁,h₂]
  simp only [if_neg (hh _ hb').2]
  have h' := hf _ hb'
  split <;> omega

/- The disjoint branchings theorem for an arbitrary family of prescribed
   root sets, with an explicit topological order for each branching. -/
set_option maxHeartbeats 1300000 in
lemma grow_all (hn : 2 ≤ n) (E : β → Fin n × Fin n) (A : Finset β)
    (R : ι → Finset (Fin n))
    (hs : (∀ X : Finset (Fin n), X.Nonempty →
      (∑ i, if Disjoint X (R i) then (1:ℤ) else 0) ≤
        ∑ l ∈ A, if (E l).1 ∉ X ∧ (E l).2 ∈ X then (1:ℤ) else 0)) :
    ∃ F : ι → Finset β,
    (∀ i, F i ⊆ A) ∧
    (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧
    ∀ i, (F i).card + (R i).card = n ∧
      (∀ l ∈ (F i), (E l).2 ∉ (R i)) ∧
      (∀ l ∈ (F i), ∀ j ∈ (F i), (E l).2 = (E j).2 → l = j) ∧
      ∃ h : Fin n → ℕ, ∀ l ∈ (F i), h (E l).1 < h (E l).2 := by
  by_cases hx : ∀ i, R i = univ
  · refine ⟨fun _ => ∅,fun _ => empty_subset _,by simp,?_⟩
    intro i
    simp [hx]
  push Not at hx
  obtain ⟨j,hj⟩ := hx
  obtain ⟨l,hl,ht,hh,hc⟩ := grow_roots hn E A R hs j hj
  let R' : ι → Finset (Fin n) := fun i => if i = j then insert (E l).2 (R i) else R i
  obtain ⟨F,hF,hD,hw⟩ := grow_all hn E (A.erase l) R' hc
  have ha (i) : l ∉ F i := fun h => notMem_erase _ _ (hF i h)
  let H (i) := if i = j then insert l (F i) else F i
  have hsub (i) : H i ⊆ insert l (F i) := by
    dsimp only [H]
    split
    · exact Subset.rfl
    exact subset_insert _ _
  refine ⟨H,?_,?_,?_⟩
  · intro i
    exact (hsub i).trans (insert_subset hl ((hF i).trans (erase_subset _ _)))
  · intro i k hik
    by_cases hi : i = j
    · have hk : k ≠ j := by exact fun e => hik (hi.trans e.symm)
      simp only [H,if_pos hi,if_neg hk]
      exact disjoint_insert_left.mpr ⟨ha _,hD i k hik⟩
    by_cases hk : k = j
    · simp only [H,if_pos hk,if_neg hi]
      exact disjoint_insert_right.mpr ⟨ha _,hD i k hik⟩
    simp only [H,if_neg hi,if_neg hk]
    exact hD i k hik
  intro i
  by_cases hi : i = j
  · subst i
    simp only [H,if_true]
    apply graft_link E (F j) (R j) l (ha j) ht hh
    simpa only [R',if_true] using hw j
  simpa only [H,R',if_neg hi] using hw i
termination_by A.card
decreasing_by exact card_erase_lt_of_mem hl

end

section
open OMA.S_arxiv_2511_18952 Finset
open scoped BigOperators

variable {n e a k d m : ℕ}

open scoped Classical

/- Combine just the marked parts of a disjoint family of rows.
   The sum of the old crossing counts pays for the new one. -/
lemma gather_parts (G : MixedGraph n e a)
    (P : Fin m → Finset (Finset (Fin n))) (M : Fin m → Finset (Finset (Fin n)))
    (S : Finset (Fin m)) (hp : ∀ i ∈ S, subpartition (P i))
    (hm : ∀ i ∈ S, M i ⊆ P i)
    (hx : ∀ i ∈ S, ∀ X ∈ M i, ∀ j ∈ S, ∀ Y ∈ M j, i ≠ j → Disjoint X Y) :
    subpartition (S.biUnion M) ∧ (S.biUnion M).card = ∑ i ∈ S, (M i).card ∧
      crossing G (S.biUnion M) ≤ ∑ i ∈ S, crossing G (P i) := by
  have hd : Set.PairwiseDisjoint (↑S) M := by
    intro i hi j hj hne
    exact disjoint_left.mpr fun X hiX hjX => by
      obtain ⟨x,hx'⟩ := (hp i hi).1 X (hm i hi hiX)
      exact disjoint_left.mp (hx i hi X hiX j hj X hjX hne) hx' hx'
  refine ⟨⟨?_,?_⟩,card_biUnion hd,?_⟩
  · intro X hX
    obtain ⟨i,hi,hiX⟩ := mem_biUnion.mp hX
    exact (hp i hi).1 X (hm i hi hiX)
  · intro X hX Y hY hne
    obtain ⟨i,hi,hiX⟩ := mem_biUnion.mp hX
    obtain ⟨j,hj,hjY⟩ := mem_biUnion.mp hY
    by_cases he : i = j
    · subst j
      exact (hp i hi).2 X (hm i hi hiX) Y (hm i hi hjY) hne
    exact hx i hi X hiX j hj Y hjY he
  let U (A : Finset (Finset (Fin n))) := univ.filter fun l : Fin e =>
    ∃ X ∈ A, ((G.ends (.inl l)).1 ∈ X) ≠ ((G.ends (.inl l)).2 ∈ X)
  let D (X : Finset (Fin n)) := (univ.filter fun l : Fin a =>
    (G.ends (.inr l)).1 ∉ X ∧ (G.ends (.inr l)).2 ∈ X).card
  have hs : U (S.biUnion M) ⊆ S.biUnion (fun i => U (P i)) := by
    intro l hl
    obtain ⟨h₀,X,hX,h₁⟩ := mem_filter.mp hl
    obtain ⟨i,hi,hiX⟩ := mem_biUnion.mp hX
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨h₀,X,hm i hi hiX,h₁⟩⟩
  change (U (S.biUnion M)).card + ∑ X ∈ S.biUnion M, D X ≤
    ∑ i ∈ S, ((U (P i)).card + ∑ X ∈ P i, D X)
  rw [sum_add_distrib,sum_biUnion hd]
  refine Nat.add_le_add ((card_le_card hs).trans card_biUnion_le) ?_
  exact sum_le_sum fun i hi => sum_le_sum_of_subset (hm i hi)

lemma capacity_line (p t u : ℕ) (hd : 1 ≤ d)
    (h : 2 ≤ p → (k*d+(d-1))*(p-1) < d*u)
    (v : ℤ) (hv : v = (k:ℤ)*(p-1:ℕ) + t - u) :
    (d:ℤ)*v + (d-1:ℤ)*(p-1:ℕ) + (if 2 ≤ p then 1 else 0) ≤ (d:ℤ)*t := by
  by_cases he : 2 ≤ p
  · rw [if_pos he]
    have ht : ((k:ℤ)*d+((d-1:ℕ):ℤ))*(p-1:ℕ) < (d:ℤ)*u := by exact_mod_cast h he
    rw [Nat.cast_sub hd,Nat.cast_one] at ht
    rw [hv]
    linarith only [ht]
  rw [hv,if_neg he,show p-1=0 by omega,Nat.cast_zero]
  have hmul : 0 ≤ (d:ℤ)*u := by positivity
  linarith only [hmul]

end

section
open OMA.S_arxiv_2511_18952 Finset
open scoped BigOperators

variable {n e a k d m : ℕ}

open scoped Classical

/- Above n/d, one unmarked subpartition suffices to witness a
    violation of the proposed root bound. -/
set_option maxHeartbeats 1200000 in
lemma condense (G : MixedGraph n e a)
    (P : Fin m → Finset (Finset (Fin n))) (M : Fin m → Finset (Finset (Fin n)))
    (S : Finset (Fin m)) (hp : ∀ i ∈ S, subpartition (P i))
    (hm : ∀ i ∈ S, M i ⊆ P i)
    (hx : ∀ i ∈ S, ∀ X ∈ M i, ∀ j ∈ S, ∀ Y ∈ M j, i ≠ j → Disjoint X Y)
    (v : Fin m → ℤ)
    (hv : ∀ i ∈ S, v i = (k:ℤ) * ((P i).card-1:ℕ) + (M i).card - crossing G (P i))
    (hn : 2 ≤ n) (hd : 1 ≤ d) (h : (∀ P : Finset (Finset (Fin n)), subpartition P → 2 ≤ P.card →
      (k*d+(d-1))*(P.card-1) < d*crossing G P))
    (hbig : (n:ℤ) ≤ (d:ℤ) * ∑ i ∈ S, v i) :
    ∃ Q, subpartition Q ∧
      (∑ i ∈ S, v i) ≤ (k:ℤ) * (Q.card-1:ℕ) + Q.card - crossing G Q := by
  obtain ⟨hq,he,hμ⟩ := gather_parts G P M S hp hm hx
  let Q := S.biUnion M
  have hnq : Q.card ≤ n := by
    have ht := marked_count hn Q hq (fun _ => 1)
    simpa using ht
  have hb := sum_le_sum (s := S) fun i hi =>
    capacity_line (P i).card (M i).card (crossing G (P i)) hd
      (h (P i) (hp i hi)) (v i) (hv i hi)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum, sum_boole,
    ← Nat.cast_sum,← Nat.cast_sum,← he] at hb
  have hs : (∑ i ∈ S, ((P i).card-1)) ≤ Q.card-1 := by
    by_contra hbad
    have hl : Q.card ≤ (∑ i ∈ S, ((P i).card-1)) := by omega
    have hp' : (S.filter (fun i => 2 ≤ (P i).card)).Nonempty := by
      by_contra hnone
      have hz : (∑ i ∈ S, ((P i).card-1)) = 0 := by
        apply sum_eq_zero
        intro i hi
        exact Nat.sub_eq_zero_of_le (by
          by_contra h'
          exact hnone ⟨i,mem_filter.mpr ⟨hi, by omega⟩⟩)
      omega
    have hm' := mul_le_mul_of_nonneg_left (show (Q.card:ℤ) ≤
        ((∑ i ∈ S, ((P i).card-1):ℕ):ℤ) by exact_mod_cast hl)
      (show (0:ℤ) ≤ (d:ℤ)-1 by omega)
    dsimp only [Q] at hnq hm'
    linarith only [hbig,hb,hm',show ((S.biUnion M).card:ℤ) ≤ n by exact_mod_cast hnq,
      show (0:ℤ) < ((S.filter (fun i => 2 ≤ (P i).card)).card:ℤ)
        by exact_mod_cast card_pos.mpr hp']
  refine ⟨Q,hq,?_⟩
  rw [sum_congr (s₁ := S) (s₂ := S) rfl hv, sum_sub_distrib,sum_add_distrib,
    ← mul_sum,← Nat.cast_sum,← Nat.cast_sum,← Nat.cast_sum,← he]
  apply sub_le_sub
  · exact add_le_add_left (mul_le_mul_of_nonneg_left
      (by exact_mod_cast hs) (by positivity)) _
  exact_mod_cast hμ

end

section
open OMA.S_arxiv_2511_18952 Finset
open scoped BigOperators

variable {n e a k d m : ℕ}

open scoped Classical

/- Uniformly choose the extra roots and orient all edges for those roots. -/
set_option maxHeartbeats 1600000 in
lemma select_roots (G : MixedGraph n e a) (k : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d)
    (h : (∀ P : Finset (Finset (Fin n)), subpartition P → 2 ≤ P.card →
      (k*d+(d-1))*(P.card-1) < d*crossing G P))
    (b : ℕ) (hbnd : b = 1 + (n-2)/d ∨
      n ≤ d*(b+1) ∧ (∀ Q : Finset (Finset (Fin n)), subpartition Q →
      (k:ℤ) * (Q.card-1:ℕ) + Q.card - crossing G Q ≤ (b:ℤ))) :
    ∃ (Z : Finset (Fin n)) (z : Fin e → Bool), Z.card ≤ b ∧
    ∀ P : Finset (Finset (Fin n)), subpartition P →
      (k:ℤ)*(P.card-1:ℕ) + (P.filter fun X => Disjoint X Z).card ≤
      ∑ X ∈ P, ∑ i : Sum (Fin e) (Fin a),
        if (direction G z i).1 ∉ X ∧ (direction G z i).2 ∈ X then (1:ℤ) else 0 := by
  obtain ⟨r,ha,hb⟩ := abstract_envelope (crossing G) k
  let L (i : Fin e) (b : Bool) (u : Fin n → Fin 3) : ℤ :=
    let p := if b then (G.ends (.inl i)).swap else G.ends (.inl i)
    if u p.1 ≠ 0 ∧ u p.2 = 0 then 1 else 0
  have hl (i b u v) : L i b (u ⊓ v) + L i b (u ⊔ v) ≤ L i b u + L i b v :=
    sorted_cut u v _ _
  have hs : ∀ u v, r u + r v ≤ r (u ⊓ v) + r (u ⊔ v) :=
    remove_losses univ r L hl (fun z =>
      lifted_super (crossing G) k r ha hb (direction G z)
        (fun u => ∑ i, L i (z i) u)
        (plain_count G.ends (crossing G) (direction G) (fun _ => rfl)
          (fun _ _ => rfl) (fun _ _ => rfl) z))
  have hp (u : Fin n → Fin 3) (hu : 0 < r u) :
      (∃ x, u x = 1) ∧
      (d:ℤ) * r u ≤ (#{x | u x = 1} : ℤ) + d - 1 ∧
      (d:ℤ) * r u ≤ (n:ℤ) + d - 2 ∧
      ((∃ x, u x = 2) → (d:ℤ) * r u ≤ (#{x | u x = 1} : ℤ) - 1) := by
    obtain ⟨P,hp,ho,he⟩ := ha u
    exact cost_from_density G k hn hd h u P hp ho _ he hu
  have hw : ∀ m (g : Fin m → Fin n → Fin 3), Monotone g →
      ∀ S : Finset (Fin m),
      (∀ x, (∑ i ∈ S, if g i x = 1 then (1:ℤ) else 0) ≤ 1) →
      (∑ i ∈ S, r (g i)) ≤ (b:ℤ) := by
    intro m g hg S ht
    rcases hbnd with hbnd | ⟨hbn,hbnd⟩
    · subst b
      exact (quotient_bound n d hn hd _).mp (budget r hn hd hp g hg S ht)
    by_contra! hlarge
    have hbig : (n:ℤ) ≤ (d:ℤ) * ∑ i ∈ S, r (g i) := by
      have haux : (n:ℤ) ≤ (d:ℤ)*((b:ℤ)+1) := by exact_mod_cast hbn
      exact haux.trans (mul_le_mul_of_nonneg_left (by omega) (by positivity))
    choose P hP _ he using fun i => ha (g i)
    let M := fun i => (P i).filter fun X => ∀ x ∈ X, g i x = 1
    have hx : ∀ i ∈ S, ∀ X ∈ M i, ∀ j ∈ S, ∀ Y ∈ M j, i ≠ j → Disjoint X Y := by
      intro i hi X hiX j hj Y hjY hne
      refine disjoint_left.mpr fun x hx hy => ?_
      have hᵢ := (mem_filter.mp hiX).2 x hx
      have hⱼ := (mem_filter.mp hjY).2 x hy
      rcases lt_or_gt_of_ne hne with hlt|hlt
      · have := later_state g hg S ht hi hj hlt x hᵢ
        exact (by decide : (1 : Fin 3) ≠ 2) (hⱼ.symm.trans this)
      have := later_state g hg S ht hj hi hlt x hⱼ
      exact (by decide : (1 : Fin 3) ≠ 2) (hᵢ.symm.trans this)
    obtain ⟨Q,hq,hlow⟩ := condense G P M S (fun i _ => hP i)
      (fun _ _ => filter_subset _ _) hx (fun i => r (g i)) (fun i _ => he i) hn hd h hbig
    exact (not_le.mpr hlarge) (hlow.trans (hbnd Q hq))
  obtain ⟨Z,hZ,hR⟩ := integral_cover hn r hs b hw
  have hfixed : ∀ P, subpartition P →
      k*(P.card-1) + (P.filter fun X => Disjoint X Z).card ≤ crossing G P := by
    intro P hP
    let u (x : Fin n) : Fin 3 :=
      if ∃ X ∈ P, x ∈ X then (if x ∈ Z then 2 else 1) else 0
    have hc' : ∀ x ∈ Z, u x ≠ 1 := by
      intro x hx
      simp only [u,if_pos hx]
      split <;> decide
    have ho (x) : (∃ X ∈ P, x ∈ X) ↔ u x ≠ 0 := by
      dsimp only [u]
      by_cases h₀ : ∃ X ∈ P, x ∈ X <;> by_cases hx : x ∈ Z <;> simp [h₀,hx]
    have ht : (P.filter fun X => ∀ x ∈ X, u x = 1) = P.filter fun X => Disjoint X Z := by
      apply filter_congr
      intro X hX
      rw [disjoint_left]
      constructor
      · intro h x hx hx'
        have hv := h x hx
        simp [u,show ∃ Y ∈ P, x ∈ Y from ⟨X,hX,hx⟩,hx'] at hv
      intro h x hx
      simp [u,show ∃ Y ∈ P, x ∈ Y from ⟨X,hX,hx⟩,h hx]
    have h₁ := hb u P hP ho
    rw [ht] at h₁
    have hx := sub_nonpos.mp (h₁.trans (hR u hc'))
    exact_mod_cast hx
  obtain ⟨z,hz⟩ := orient_fixed G.ends (crossing G) (direction G)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) k Z hfixed
  exact ⟨Z,z,hZ,hz⟩

end

section
open OMA.S_arxiv_2511_18952 Finset
open scoped BigOperators

variable {n e a k d m : ℕ}

/-- An injective head map and a strictly increasing height supply the
    two conditions in the definition of a branching. -/
lemma branching_of_height (G : MixedGraph n e a) (z : Fin e → Bool)
    (F : Links e a) (h : Fin n → ℕ)
    (hi : ∀ l ∈ F, ∀ j ∈ F, (direction G z l).2 = (direction G z j).2 → l = j)
    (hh : ∀ l ∈ F, h (direction G z l).1 < h (direction G z l).2) :
    branching G F := by
  refine ⟨z,?_,?_⟩
  · intro x
    refine card_le_one.mpr ?_
    intro l hl j hj
    obtain ⟨hl,h₁⟩ := mem_filter.mp hl
    obtain ⟨hj,h₂⟩ := mem_filter.mp hj
    exact hi _ hl _ hj (h₁.trans h₂.symm)
  have inc (x y) (ha : follows G z F x y) : h x < h y := by
    obtain ⟨l,hl,he⟩ := ha
    have hb := hh _ hl
    rw [he] at hb
    exact hb
  have path (x y) (hp : Relation.TransGen (follows G z F) x y) : h x < h y := by
    induction hp with
    | single he => exact inc _ _ he
    | tail _ he ih => exact ih.trans (inc _ _ he)
  exact fun x hx => (lt_irrefl _) (path _ _ hx)

lemma prescribed (G : MixedGraph n e a) (k : ℕ) (hn : 2 ≤ n)
    (Z : Finset (Fin n)) (z : Fin e → Bool) (h : ∀ P : Finset (Finset (Fin n)), subpartition P →
      (k:ℤ)*(P.card-1:ℕ) + (P.filter fun X => Disjoint X Z).card ≤
      ∑ X ∈ P, ∑ i : Sum (Fin e) (Fin a),
        if (direction G z i).1 ∉ X ∧ (direction G z i).2 ∈ X then (1:ℤ) else 0) :
    ∃ (T : Fin k → Links e a) (F : Links e a),
    (∀ i, spanningTree G (T i)) ∧
    (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
    (∀ i, Disjoint (T i) F) ∧ branching G F ∧ F.card + Z.card = n ∧
    (∀ l ∈ F, (direction G z l).2 ∉ Z) ∧
    (∀ l ∈ F, ∀ j ∈ F, (direction G z l).2 = (direction G z j).2 → l = j) ∧
    ∃ h : Fin n → ℕ, ∀ l ∈ F, h (direction G z l).1 < h (direction G z l).2 := by
  obtain ⟨f,hf⟩ := raw_roots (direction G z) k hn Z h
  let R : Option (Fin k) → Finset (Fin n) := fun j => j.elim Z (fun i => {f i})
  obtain ⟨B,_,hd,hb⟩ := grow_all hn (direction G z) univ R hf
  have hbr (j) : branching G (B j) := by
    obtain ⟨_,_,hi,u,hu⟩ := hb j
    exact branching_of_height G z _ u hi hu
  refine ⟨fun i => B (some i),B none,?_,?_,?_,hbr none,hb none⟩
  · intro i
    refine ⟨hbr _,?_⟩
    have he := (hb (some i)).1
    simp [R] at he
    change (B (some i)).card = n - 1
    omega
  · exact fun i j hij => hd _ _ (by simpa using hij)
  exact fun i => hd _ _ (by simp)

lemma sharp_size (n d c f : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d)
    (hc : c ≤ 1 + (n-2)/d) (hf : f + c = n) :
    (d - 1)*(n - 1) < d*f := by
  have h := (quotient_bound n d hn hd c).mpr (by exact_mod_cast hc)
  have he : (n:ℤ) = f + (c:ℤ) := by omega
  have h' : ((d:ℤ)-1)*((n:ℤ)-1) < (d:ℤ)*f := by
    nlinarith only [h,congrArg ((d:ℤ)*·) he]
  have hz : ((d-1:ℕ):ℤ) * ((n-1:ℕ):ℤ) < (d:ℤ)*f := by
    rw [Nat.cast_sub hd,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    exact h'
  exact_mod_cast hz

/-- The full strict lower bound on the size of the extra branching
    for mixed multigraphs. No packing theorem is assumed. -/
theorem total_size (G : MixedGraph n e a) (k : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d)
    (h : (∀ P : Finset (Finset (Fin n)), subpartition P → 2 ≤ P.card →
      (k*d+(d-1))*(P.card-1) < d*crossing G P)) :
    ∃ (T : Fin k → Links e a) (F : Links e a),
    (∀ i, spanningTree G (T i)) ∧
    (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
    (∀ i, Disjoint (T i) F) ∧ branching G F ∧ (d-1)*(n-1) < d*F.card := by
  obtain ⟨Z,z,hz,he⟩ := select_roots G k hn hd h _ (.inl rfl)
  obtain ⟨T,F,ht,hd',hF,hb,hc,_⟩ := prescribed G k hn Z z he
  exact ⟨T,F,ht,hd',hF,hb,sharp_size n d Z.card F.card hn hd hz hc⟩

end

section
open OMA.S_arxiv_2511_18952 Finset
open scoped BigOperators

variable {n e a k d m : ℕ}


lemma edge_adjacent (G : MixedGraph n e a) (z : Fin e → Bool)
    (F : Links e a) (l) (hl : l ∈ F) :
    adjacent G F (direction G z l).1 (direction G z l).2 := by
  refine ⟨l,hl,?_⟩
  cases l with
  | inr i => exact Or.inl rfl
  | inl i =>
    cases h : z i <;> simp [direction,h]

/-- Every vertex is reachable in the forest from one of its specified roots. -/
lemma covered (G : MixedGraph n e a) (z : Fin e → Bool)
    (F : Links e a) (Z : Finset (Fin n)) (h : F.card + Z.card = n ∧
    (∀ l ∈ F, (direction G z l).2 ∉ Z) ∧
    (∀ l ∈ F, ∀ j ∈ F, (direction G z l).2 = (direction G z j).2 → l = j) ∧
    ∃ h : Fin n → ℕ, ∀ l ∈ F, h (direction G z l).1 < h (direction G z l).2) :
    ∀ x, ∃ r ∈ Z, Relation.ReflTransGen (adjacent G F) r x := by
  obtain ⟨hc,he,hi,H,hH⟩ := h
  let E := fun l => (direction G z l).2
  have hs : F.image E ⊆ Zᶜ := by
    intro y hy
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hy
    exact mem_compl.mpr (he _ hl)
  have him : F.image E = Zᶜ := by
    apply eq_of_subset_of_card_le hs
    rw [card_compl, Fintype.card_fin, card_image_iff.mpr (show Set.InjOn E ↑F from
      fun _ hl _ hj h => hi _ hl _ hj h)]
    omega
  have aux (t : ℕ) (x : Fin n) (hx : H x ≤ t) :
      ∃ r ∈ Z, Relation.ReflTransGen (adjacent G F) r x := by
    induction t using Nat.strong_induction_on generalizing x with
    | h t ih =>
      by_cases hm : x ∈ Z
      · exact ⟨x,hm,.refl⟩
      have hx' : x ∈ F.image E := him.symm ▸ mem_compl.mpr hm
      obtain ⟨l,hl,heq⟩ := mem_image.mp hx'
      subst x
      obtain ⟨r,hr,hp⟩ := ih _ (lt_of_lt_of_le (hH _ hl) hx) _ le_rfl
      exact ⟨r,hr,hp.tail (edge_adjacent G z F _ hl)⟩
  exact fun x => aux _ x le_rfl

lemma small_components (G : MixedGraph n e a) (z : Fin e → Bool)
    (F : Links e a) (Z : Finset (Fin n)) (h : F.card + Z.card = n ∧
    (∀ l ∈ F, (direction G z l).2 ∉ Z) ∧
    (∀ l ∈ F, ∀ j ∈ F, (direction G z l).2 = (direction G z j).2 → l = j) ∧
    ∃ h : Fin n → ℕ, ∀ l ∈ F, h (direction G z l).1 < h (direction G z l).2)
    (hs : ∀ x, componentSize G F x < d) :
    n ≤ d * Z.card := by
  classical
  let C := fun r => F.filter fun i => Relation.ReflTransGen (adjacent G F) r (G.ends i).1
  have hsub : F ⊆ Z.biUnion C := by
    intro l hl
    obtain ⟨r,hr,hp⟩ := covered G z F Z h (G.ends l).1
    exact mem_biUnion.mpr ⟨r,hr,mem_filter.mpr ⟨hl,hp⟩⟩
  have hb : F.card + Z.card ≤ ∑ r ∈ Z, d := by
    calc
      F.card + Z.card ≤ (∑ r ∈ Z, (C r).card) + ∑ _ ∈ Z, (1:ℕ) := by
        simpa using (Nat.add_le_add_right
          ((card_le_card hsub).trans (card_biUnion_le)) Z.card)
      _ = ∑ r ∈ Z, ((C r).card + 1) := (sum_add_distrib).symm
      _ ≤ ∑ _ ∈ Z, d := sum_le_sum fun r _ => hs r
  rw [h.1, sum_const, smul_eq_mul,mul_comm] at hb
  exact hb

theorem average_case (G : MixedGraph n e a) (k : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d)
    (h : (∀ P : Finset (Finset (Fin n)), subpartition P → 2 ≤ P.card →
      (k*d+(d-1))*(P.card-1) < d*crossing G P))
    (hc : d * (1 + (n-2)/d) < n ∨ (n-2)/d = 0) :
    ∃ (T : Fin k → Links e a) (F : Links e a),
    (∀ i, spanningTree G (T i)) ∧
    (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
    (∀ i, Disjoint (T i) F) ∧ branching G F ∧ (d - 1) * (n - 1) < d * F.card ∧
    (¬ spanningTree G F → ∃ x, d ≤ componentSize G F x) := by
  obtain ⟨Z,z,hz,he⟩ := select_roots G k hn hd h _ (.inl rfl)
  obtain ⟨T,F,ht,hd',hF,hb,hr⟩ := prescribed G k hn Z z he
  refine ⟨T,F,ht,hd',hF,hb,sharp_size n d _ _ hn hd hz hr.1,?_⟩
  intro hnt
  have hs : Z.Nonempty := by
    obtain ⟨r,hr,_⟩ := covered G z F Z hr ⟨0,by omega⟩
    exact ⟨r,hr⟩
  have hZ := card_pos.mpr hs
  rcases hc with hc | hc
  · by_contra! hsmall
    exact (not_le.mpr hc) ((small_components G z F Z hr hsmall).trans
      (Nat.mul_le_mul_left d hz))
  exact (hnt ⟨hb,by have := hr.1; omega⟩).elim

end

section
open OMA.S_arxiv_2511_18952 Finset
open scoped BigOperators

variable {n e a k d m : ℕ}

open scoped Classical

lemma size_bound_parts (hn : 2 ≤ n) (P : Finset (Finset (Fin n))) (hp : subpartition P) :
    P.card ≤ n := by
  simpa using marked_count hn P hp (fun _ => 1)

/- If no solution exists, there is a single critical subpartition.
   Choose it with a minimum number of parts. Every subpartition
   with fewer parts admits an improved integer lower bound. -/
set_option maxHeartbeats 1200000 in
lemma critical_parts (G : MixedGraph n e a) (k : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d)
    (h : (∀ P : Finset (Finset (Fin n)), subpartition P → 2 ≤ P.card →
      (k*d+(d-1))*(P.card-1) < d*crossing G P)) (hbad : ¬ (∃ (T : Fin k → Links e a) (F : Links e a),
    (∀ i, spanningTree G (T i)) ∧
    (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
    (∀ i, Disjoint (T i) F) ∧ branching G F ∧ (d - 1) * (n - 1) < d * F.card ∧
    (¬ spanningTree G F → ∃ x, d ≤ componentSize G F x))) :
    2 ≤ d ∧ 1 ≤ (n-2)/d ∧ n ≤ d*(1+(n-2)/d) ∧
    ∃ P : Finset (Finset (Fin n)), subpartition P ∧ d*((n-2)/d) + 2 ≤ P.card ∧ P.card ≤ n ∧
      k*(P.card-1) + P.card = crossing G P + (1+(n-2)/d) ∧
      ∀ Q : Finset (Finset (Fin n)), subpartition Q → Q.card < P.card →
        k*(Q.card-1) + Q.card ≤ crossing G Q + (n-2)/d := by
  have hno : ¬(d * (1 + (n-2)/d) < n ∨ (n-2)/d = 0) :=
    fun hh => hbad (average_case G k hn hd h hh)
  have hdd : 2 ≤ d := by
    by_contra h'
    have hd' : d = 1 := by omega
    rw [hd',Nat.div_one,one_mul] at hno
    omega
  let b := (n-2)/d
  have he : d*b ≤ n-2 := Nat.mul_div_le _ _
  have hb : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr (fun hx => hno (.inr hx))
  have hn' : n ≤ d*(b+1) := by rw [add_comm b]; exact le_of_not_gt fun hx => hno (.inl hx)
  refine ⟨hdd,hb,by rw [add_comm 1];exact hn',?_⟩
  let D (Q : Finset (Finset (Fin n))) := (k:ℤ) * (Q.card-1:ℕ) + Q.card - crossing G Q
  let A := univ.filter fun Q => subpartition Q ∧ (b:ℤ) < D Q
  have ha : A.Nonempty := by
    by_contra hx
    have hh : ∀ Q, subpartition Q → D Q ≤ b := by
      intro Q hq
      exact le_of_not_gt fun h' => hx ⟨Q,mem_filter.mpr ⟨mem_univ _,hq,h'⟩⟩
    obtain ⟨Z,z,hz,ho⟩ := select_roots G k hn hd h b (.inr ⟨hn',hh⟩)
    obtain ⟨T,F,ht,htd,hF,hbr,hr⟩ := prescribed G k hn Z z ho
    refine hbad ⟨T,F,ht,htd,hF,hbr,sharp_size n d _ _ hn hd (hz.trans
      (Nat.le_add_left _ _)) hr.1,?_⟩
    intro _
    by_contra! hsmall
    have := (small_components G z F Z hr hsmall).trans ((Nat.mul_le_mul_left d hz).trans he)
    omega
  obtain ⟨P,hp',hmin⟩ := exists_min_image A card ha
  obtain ⟨hp,hv⟩ := (mem_filter.mp hp').2
  have hnP := size_bound_parts hn P hp
  have htwo : 2 ≤ P.card := by
    by_contra h'
    simp only [D,show P.card-1=0 by omega,Nat.cast_zero,mul_zero] at hv
    omega
  have hbound : D P ≤ ((1 + b:ℕ):ℤ) := by
    apply (quotient_bound n d hn hd _).mp
    exact (row_estimate hn hd P.card P.card P.card (crossing G P) k
      le_rfl le_rfl hnP (h P hp) (D P) rfl (by omega)).2.2.1
  have heq : k*(P.card-1) + P.card = crossing G P + (1+b) := by
    dsimp only [D] at hv hbound
    rw [← Nat.cast_mul,← Nat.cast_add] at hv hbound
    omega
  refine ⟨P,hp,?_,hnP,heq,?_⟩
  · have hu := h P hp htwo
    rw [Nat.add_mul,Nat.sub_mul] at hu
    have h' : d * (k * (P.card-1) + P.card) = d*(crossing G P + (1+b)) :=
      congrArg (d * ·) heq
    have hs : 1 * (P.card-1) ≤ d * (P.card-1) := Nat.mul_le_mul_right _ hd
    change d*b + 2 ≤ _
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_one] at h'
    have ha := Nat.sub_add_cancel hs
    rw [one_mul] at hu ha
    rw [mul_comm k d] at hu
    rw [← mul_assoc] at h'
    have hdP : d * (P.card-1) + d = d * P.card := by
      rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ P.card)]
    omega
  intro Q hq hlt
  have hl : D Q ≤ b := le_of_not_gt fun hu =>
    not_le.mpr hlt (hmin Q (mem_filter.mpr ⟨mem_univ _,hq,hu⟩))
  dsimp only [D] at hl
  rw [← Nat.cast_mul,← Nat.cast_add] at hl
  change _ ≤ _ + b
  omega

end

section
open OMA.S_arxiv_2511_18952 Finset
open scoped BigOperators

variable {n e a k d m : ℕ}


lemma seed_component (G : MixedGraph n e a) (z : Fin e → Bool)
    (W F : Links e a) (r : Fin n) (t : Fin n → ℕ) (Y : Finset (Fin n))
    (he : Y = W.image fun l => (direction G z l).2)
    (hw : ∀ l ∈ W, (direction G z l).1 ∈ insert r Y ∧
      t (direction G z l).1 < t (direction G z l).2) :
    W.card ≤ componentSize G (W ∪ F) r := by
  classical
  have ha (j : ℕ) (x : Fin n) (hx : x ∈ insert r Y) (ht : t x ≤ j) :
      Relation.ReflTransGen (adjacent G (W ∪ F)) r x := by
    induction j using Nat.strong_induction_on generalizing x with
    | h j ih =>
      rcases mem_insert.mp hx with rfl|hy
      · exact .refl
      rw [he] at hy
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hy
      exact (ih _ (lt_of_lt_of_le (hw _ hl).2 ht) _ (hw _ hl).1 le_rfl).tail
        (edge_adjacent G z _ _ (mem_union_left F hl))
  apply card_le_card
  intro l hl
  refine mem_filter.mpr ⟨mem_union_left _ hl,ha _ _ ?_ le_rfl⟩
  have h₁ := (hw l hl).1
  have h₂ : (direction G z l).2 ∈ insert r Y := mem_insert_of_mem (by
    rw [he]
    exact mem_image_of_mem (fun i => (direction G z i).2) hl)
  cases l with
  | inr i => exact h₁
  | inl i =>
    cases hi : z i
    · simpa [direction,hi] using h₁
    simpa [direction,hi] using h₂

lemma attach_seed (G : MixedGraph n e a) (z : Fin e → Bool)
    (W F : Links e a) (r : Fin n) (t : Fin n → ℕ) (Y : Finset (Fin n))
    (he : Y = W.image fun l => (direction G z l).2)
    (hw : ∀ l ∈ W, (direction G z l).1 ∈ insert r Y ∧
      t (direction G z l).1 < t (direction G z l).2)
    (Z : Finset (Fin n)) (hr : r ∈ Z) (hc : Y.card = W.card)
    (hf : ∀ l ∈ F, (direction G z l).2 ∉ Z ∪ Y)
    (hi : ∀ l ∈ F, ∀ j ∈ F, (direction G z l).2 = (direction G z j).2 → l = j)
    (H : Fin n → ℕ) (hH : ∀ l ∈ F, H (direction G z l).1 < H (direction G z l).2) :
    branching G (W ∪ F) := by
  let q := ∑ x, t x
  let h (x) := if x ∈ Z ∪ Y then t x else q + 1 + H x
  have hhead (l) (hl : l ∈ W) : (direction G z l).2 ∈ Z ∪ Y := by
    apply mem_union_right
    rw [he]
    exact mem_image_of_mem (fun i => (direction G z i).2) hl
  have hwi : Set.InjOn (fun i => (direction G z i).2) ↑W := by
    apply card_image_iff.mp
    rw [← he,hc]
  refine branching_of_height G z _ h ?_ ?_
  · intro l hl j hj h'
    rcases mem_union.mp hl with hl|hl <;> rcases mem_union.mp hj with hj|hj
    · exact hwi hl hj h'
    · exact (hf _ hj (h' ▸ hhead _ hl)).elim
    · exact (hf _ hl (h'.symm ▸ hhead _ hj)).elim
    exact hi _ hl _ hj h'
  intro l hl
  rcases mem_union.mp hl with hl|hl
  · have ht : (direction G z l).1 ∈ Z ∪ Y := by
      rcases mem_insert.mp (hw _ hl).1 with hh|hh
      · exact mem_union_left _ (hh.symm ▸ hr)
      exact mem_union_right _ hh
    simp only [h,if_pos ht,if_pos (hhead _ hl)]
    exact (hw _ hl).2
  have hu : t (direction G z l).1 ≤ q :=
    single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (mem_univ _)
  have hv := hH l hl
  simp only [h,if_neg (hf _ hl)]
  split <;> omega

end

section
open OMA.S_arxiv_2511_18952 Finset
open scoped BigOperators

variable {n e a k d m : ℕ}


/- Complete a reserved d-link tree using only inequalities on the
   residual mixed graph. Its orientation off the tree is immaterial. -/
set_option maxHeartbeats 1500000 in
lemma finish_seed (G : MixedGraph n e a) (k : ℕ) (hn : 2 ≤ n) (hd : 1 ≤ d)
    (seed : ∃ (W : Links e a) (z : Fin e → Bool) (r : Fin n) (t : Fin n → ℕ)
        (Z : Finset (Fin n)),
      let E := direction G z
      let Y := W.image fun i => (E i).2
      W.card = d ∧ Y.card = d ∧ Z.card = 1+(n-2)/d ∧ r ∈ Z ∧ Disjoint Y Z ∧
      (∀ i ∈ W, (E i).1 ∈ insert r Y ∧ t (E i).1 < t (E i).2) ∧
      ∀ Q, subpartition Q →
        k*(Q.card-1) + (Q.filter fun X => Disjoint X (Z ∪ Y)).card ≤
        (Finset.univ.filter fun i : Fin e => Sum.inl i ∉ W ∧
          ∃ X ∈ Q, ((G.ends (.inl i)).1 ∈ X) ≠ ((G.ends (.inl i)).2 ∈ X)).card +
        ∑ X ∈ Q, (Finset.univ.filter fun i : Fin a => Sum.inr i ∉ W ∧
          (G.ends (.inr i)).1 ∉ X ∧ (G.ends (.inr i)).2 ∈ X).card) :
    ∃ (T : Fin k → Links e a) (F : Links e a),
    (∀ i, spanningTree G (T i)) ∧
    (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
    (∀ i, Disjoint (T i) F) ∧ branching G F ∧ (d - 1) * (n - 1) < d * F.card ∧
    (¬ spanningTree G F → ∃ x, d ≤ componentSize G F x) := by
  obtain ⟨W,z₀,r,t,Z,hseed⟩ := seed
  let Y := W.image fun i => (direction G z₀ i).2
  obtain ⟨hw,hy,hz,hr,hdz,ht,hs⟩ := hseed
  obtain ⟨z,f,h₀,hf⟩ := reserve G k hn (Z ∪ Y) W z₀ hs
  let R : Option (Fin k) → Finset (Fin n) := fun i => i.elim (Z ∪ Y) (fun j => {f j})
  obtain ⟨B,hB,hBD,hbr⟩ := grow_all hn (direction G z) (univ \ W) R hf
  have hBW (i) : Disjoint (B i) W :=
    disjoint_left.mpr fun l hl => (mem_sdiff.mp (hB _ hl)).2
  have heq : Y = W.image fun i => (direction G z i).2 := by
    apply image_congr
    exact fun i hi => congrArg Prod.snd (h₀ _ hi).symm
  have hh : ∀ l ∈ W, (direction G z l).1 ∈ insert r Y ∧
      t (direction G z l).1 < t (direction G z l).2 := by
    intro l hl
    rw [h₀ _ hl]
    exact ht _ hl
  obtain ⟨hb,hbh,hbi,H,hH⟩ := hbr none
  change (B none).card + (Z ∪ Y).card = n at hb
  change Y.card = d at hy
  refine ⟨fun i => B (some i),W ∪ B none,?_,?_,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨hc,_,hi,g,hg⟩ := hbr (some i)
    refine ⟨branching_of_height G z _ g hi hg,?_⟩
    simp [R] at hc
    change (B (some i)).card = n-1
    omega
  · exact fun i j hij => hBD _ _ (by simpa using hij)
  · exact fun i => disjoint_union_right.mpr ⟨hBW _,hBD _ _ (by simp)⟩
  · exact attach_seed G z W (B none) r t Y heq hh Z hr (hy.trans hw.symm) hbh hbi H hH
  · apply sharp_size n d Z.card _ hn hd hz.le
    rw [card_union_of_disjoint (hBW none).symm]
    change Disjoint Y Z at hdz
    rw [card_union_of_disjoint (Disjoint.symm hdz)] at hb
    omega
  intro _
  exact ⟨r,hw ▸ seed_component G z W (B none) r t Y heq hh⟩

end

section
open OMA.S_arxiv_2511_18952 Finset
open scoped BigOperators

variable {n e a k d m : ℕ}

open scoped Classical

lemma smaller_family (P Q : Finset (Finset (Fin n))) (hp : subpartition P) (hs : Q ⊆ P) :
    subpartition Q :=
  ⟨fun _ hx => hp.1 _ (hs hx),fun _ hx _ hy h => hp.2 _ (hs hx) _ (hs hy) h⟩

/- Any positive mixed crossing number can be lowered by deleting a
   block or merging two blocks. This rules out k = 0 at a critical row. -/
set_option maxHeartbeats 1500000 in
lemma lower_crossing (G : MixedGraph n e a) (P : Finset (Finset (Fin n)))
    (hp : subpartition P) (h : 0 < crossing G P) :
    ∃ Q, subpartition Q ∧ Q.card + 1 = P.card ∧ crossing G Q < crossing G P := by
  let U (A : Finset (Finset (Fin n))) := univ.filter fun l : Fin e =>
    ∃ X ∈ A, ((G.ends (.inl l)).1 ∈ X) ≠ ((G.ends (.inl l)).2 ∈ X)
  let D (X : Finset (Fin n)) := (univ.filter fun l : Fin a =>
    (G.ends (.inr l)).1 ∉ X ∧ (G.ends (.inr l)).2 ∈ X).card
  have de (X) (hx : X ∈ P) : subpartition (P.erase X) ∧ (P.erase X).card+1=P.card ∧
      U (P.erase X) ⊆ U P ∧
      crossing G (P.erase X) + D X ≤ crossing G P := by
    have hs : U (P.erase X) ⊆ U P := by
      intro i hi
      obtain ⟨h₀,Y,hY,h₁⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨h₀,Y,mem_of_mem_erase hY,h₁⟩
    refine ⟨smaller_family _ _ hp (erase_subset _ _),card_erase_add_one hx,hs,?_⟩
    change (U (P.erase X)).card + (∑ Y ∈ P.erase X, D Y) + D X ≤ (U P).card + ∑ Y ∈ P, D Y
    rw [add_assoc,sum_erase_add _ _ hx]
    exact Nat.add_le_add_right (card_le_card hs) _
  by_cases ha : ∃ X ∈ P, 0 < D X
  · obtain ⟨X,hx,hd⟩ := ha
    obtain ⟨hs,hc,_,hl⟩ := de X hx
    exact ⟨_,hs,hc,by omega⟩
  have hD (X) (hx : X ∈ P) : D X = 0 := Nat.eq_zero_of_not_pos (fun h => ha ⟨_,hx,h⟩)
  have hμ : crossing G P = (U P).card := by
    change (U P).card + ∑ X ∈ P, D X = _
    rw [sum_eq_zero hD,add_zero]
  obtain ⟨i,hi⟩ := card_pos.mp (hμ ▸ h : 0 < (U P).card)
  obtain ⟨_,X,hx,he⟩ := mem_filter.mp hi
  obtain ⟨h₁,h₂,h₃,_⟩ := de _ hx
  by_cases he' : i ∈ U (P.erase X)
  case neg =>
    refine ⟨_,h₁,h₂,?_⟩
    have hlt := card_lt_card (show U (P.erase X) ⊂ U P from
      ⟨h₃,fun h' => he' (h' hi)⟩)
    rw [hμ]
    change (U (P.erase X)).card + ∑ Y ∈ P.erase X, D Y < _
    rw [sum_eq_zero (fun Y hy => hD Y (mem_of_mem_erase hy)),add_zero]
    exact hlt
  obtain ⟨_,Y,hy,hf⟩ := mem_filter.mp he'
  obtain ⟨hxy,hyp⟩ := mem_erase.mp hy
  let S := (P.erase X).erase Y
  have hs : S ⊆ P := (erase_subset _ _).trans (erase_subset _ _)
  have hsep (Z) (hz : Z ∈ S) : Disjoint (X ∪ Y) Z := by
    obtain ⟨hzy,hz'⟩ := mem_erase.mp hz
    obtain ⟨hzx,hz''⟩ := mem_erase.mp hz'
    exact disjoint_union_left.mpr ⟨hp.2 _ hx _ hz'' hzx.symm,hp.2 _ hyp _ hz'' hzy.symm⟩
  obtain ⟨hfresh,hq⟩ := fresh_block (smaller_family _ S hp hs)
    ((hp.1 _ hx).mono (subset_union_left (s₂ := Y))) (by
      rintro x hx' ⟨Z,hZ,hZ'⟩
      exact disjoint_left.mp (hsep Z hZ) hx' hZ')
  let Q := insert (X ∪ Y) S
  have hqD (Z) (hz : Z ∈ Q) : D Z = 0 := by
    rcases mem_insert.mp hz with rfl|hz
    · refine card_eq_zero.mpr ?_
      ext l
      simp only [notMem_empty,iff_false,mem_filter,mem_union]
      rintro ⟨hl,hout,hin⟩
      have hnn (B) (hb : B ∈ P) (hu : (G.ends (.inr l)).1 ∉ B) (hv : (G.ends (.inr l)).2 ∈ B) :
          False := by
        have hpos : 0 < D B := card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,hu,hv⟩⟩
        exact ha ⟨B,hb,hpos⟩
      rcases hin with h'|h'
      · exact hnn _ hx (fun h' => hout (.inl h')) h'
      exact hnn _ hyp (fun h' => hout (.inr h')) h'
    exact hD _ (hs hz)
  have hsub : U Q ⊆ U P := by
    intro l hl
    obtain ⟨hu,Z,hz,hz'⟩ := mem_filter.mp hl
    refine mem_filter.mpr ⟨hu,?_⟩
    rcases mem_insert.mp hz with rfl|hz
    · by_contra! hno
      exact hz' (propext (by simp only [mem_union,hno X hx,hno Y hyp]))
    exact ⟨_,hs hz,hz'⟩
  have hni : i ∉ U Q := by
    intro hmem
    obtain ⟨_,Z,hz,hz'⟩ := mem_filter.mp hmem
    have hdis := disjoint_left.mp (hp.2 Y hyp X hx hxy)
    let u := (G.ends (.inl i)).1
    let v := (G.ends (.inl i)).2
    have hu : u ∈ X ∪ Y ∧ v ∈ X ∪ Y := by
      change (u ∈ X) ≠ (v ∈ X) at he
      change (u ∈ Y) ≠ (v ∈ Y) at hf
      have h₄ : ¬(u ∈ Y ∧ u ∈ X) := fun h => hdis h.1 h.2
      have h₅ : ¬(v ∈ Y ∧ v ∈ X) := fun h => hdis h.1 h.2
      simp only [mem_union]
      simp only [ne_eq,eq_iff_iff] at he hf
      tauto
    apply hz'
    rcases mem_insert.mp hz with rfl | hz
    · exact propext (iff_of_true hu.1 hu.2)
    exact propext (iff_of_false (disjoint_left.mp (hsep _ hz) hu.1)
      (disjoint_left.mp (hsep _ hz) hu.2))
  refine ⟨Q,hq,?_,?_⟩
  · rw [show Q = insert (X ∪ Y) S from rfl,card_insert_of_notMem hfresh]
    exact congrArg (· + 1) (card_erase_add_one hy) |>.trans h₂
  rw [hμ]
  change (U Q).card + ∑ Z ∈ Q, D Z < _
  rw [sum_eq_zero hqD,add_zero]
  exact card_lt_card ⟨hsub,fun h' => hni (h' hi)⟩

end

open OMA.S_arxiv_2511_18952 Finset
open scoped BigOperators


open scoped Classical

/-- The sparse case. A smallest critical subpartition consists of
    all singletons. Reserve a rooted tree of d links, and request
    only the fixed-root inequalities on the remaining links. -/
def H1 : Prop :=
  ∀ (n e a k d : ℕ) (G : MixedGraph n e a), 2 ≤ n → 1 ≤ k → 2 ≤ d →
    1 ≤ (n-2)/d → n ≤ d*(1+(n-2)/d) →
    (∀ P : Finset (Finset (Fin n)), subpartition P → 2 ≤ P.card →
      (k*d+(d-1))*(P.card-1) < d*crossing G P) →
    ∀ P : Finset (Finset (Fin n)), P.card = n →
    (subpartition P ∧ d*((n-2)/d) + 2 ≤ P.card ∧ P.card ≤ n ∧
      k*(P.card-1) + P.card = crossing G P + (1+(n-2)/d) ∧
      ∀ Q : Finset (Finset (Fin n)), subpartition Q → Q.card < P.card →
        k*(Q.card-1) + Q.card ≤ crossing G Q + (n-2)/d) →
    ∃ (W : Links e a) (z : Fin e → Bool) (r : Fin n) (t : Fin n → ℕ)
        (Z : Finset (Fin n)),
      let E := direction G z
      let Y := W.image fun i => (E i).2
      W.card = d ∧ Y.card = d ∧ Z.card = 1+(n-2)/d ∧ r ∈ Z ∧ Disjoint Y Z ∧
      (∀ i ∈ W, (E i).1 ∈ insert r Y ∧ t (E i).1 < t (E i).2) ∧
      ∀ Q, subpartition Q →
        k*(Q.card-1) + (Q.filter fun X => Disjoint X (Z ∪ Y)).card ≤
        (Finset.univ.filter fun i : Fin e => Sum.inl i ∉ W ∧
          ∃ X ∈ Q, ((G.ends (.inl i)).1 ∈ X) ≠ ((G.ends (.inl i)).2 ∈ X)).card +
        ∑ X ∈ Q, (Finset.univ.filter fun i : Fin a => Sum.inr i ∉ W ∧
          (G.ends (.inr i)).1 ∉ X ∧ (G.ends (.inr i)).2 ∈ X).card

/-- A smaller critical subpartition. Its deficit in number of blocks
    is at most d-2. The same finite selection problem is asked here. -/
def H2 : Prop :=
  ∀ (n e a k d : ℕ) (G : MixedGraph n e a), 2 ≤ n → 1 ≤ k → 2 ≤ d →
    1 ≤ (n-2)/d → n ≤ d*(1+(n-2)/d) →
    (∀ P : Finset (Finset (Fin n)), subpartition P → 2 ≤ P.card →
      (k*d+(d-1))*(P.card-1) < d*crossing G P) →
    ∀ P : Finset (Finset (Fin n)), P.card < n →
    (subpartition P ∧ d*((n-2)/d) + 2 ≤ P.card ∧ P.card ≤ n ∧
      k*(P.card-1) + P.card = crossing G P + (1+(n-2)/d) ∧
      ∀ Q : Finset (Finset (Fin n)), subpartition Q → Q.card < P.card →
        k*(Q.card-1) + Q.card ≤ crossing G Q + (n-2)/d) →
    ∃ (W : Links e a) (z : Fin e → Bool) (r : Fin n) (t : Fin n → ℕ)
        (Z : Finset (Fin n)),
      let E := direction G z
      let Y := W.image fun i => (E i).2
      W.card = d ∧ Y.card = d ∧ Z.card = 1+(n-2)/d ∧ r ∈ Z ∧ Disjoint Y Z ∧
      (∀ i ∈ W, (E i).1 ∈ insert r Y ∧ t (E i).1 < t (E i).2) ∧
      ∀ Q, subpartition Q →
        k*(Q.card-1) + (Q.filter fun X => Disjoint X (Z ∪ Y)).card ≤
        (Finset.univ.filter fun i : Fin e => Sum.inl i ∉ W ∧
          ∃ X ∈ Q, ((G.ends (.inl i)).1 ∈ X) ≠ ((G.ends (.inl i)).2 ∈ X)).card +
        ∑ X ∈ Q, (Finset.univ.filter fun i : Fin a => Sum.inr i ∉ W ∧
          (G.ends (.inr i)).1 ∉ X ∧ (G.ends (.inr i)).2 ∈ X).card

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2511_18952.main := by
  intro h₁ h₂ n e a k d G hn hd h
  by_contra hbad
  obtain ⟨hdd,hb,hl,P,hp⟩ := critical_parts G k hn hd h hbad
  have hk : 1 ≤ k := by
    by_contra hz
    have hk : k = 0 := by omega
    obtain ⟨hs,hp',_,he,hm⟩ := hp
    have ht : 2 ≤ P.card := by omega
    have hpos : 0 < crossing G P := by
      by_contra! h'
      have hh := h P hs ht
      rw [Nat.eq_zero_of_le_zero h',mul_zero] at hh
      omega
    obtain ⟨Q,hq,hc,hu⟩ := lower_crossing G P hs hpos
    have ht' := hm Q hq (by omega)
    rw [hk,zero_mul] at he ht'
    omega
  rcases hp.2.2.1.eq_or_lt with hc | hc
  · exact hbad (finish_seed G k hn hd (h₁ n e a k d G hn hk hdd hb hl h P hc hp))
  exact hbad (finish_seed G k hn hd (h₂ n e a k d G hn hk hdd hb hl h P hc hp))

end OMA.R_arxiv_2511_18952_R3
