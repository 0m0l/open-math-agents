import OMAReductions.R_mo_264127_R3
import Mathlib.Algebra.Group.Fin.Basic

/-!
# A finite integer certificate for the contact-table inequality

Use survival rather than success. At stage n we remove a factor k + 2 + c n
from the resolvent. The coefficients of this expansion evolve independently
of k by applying the generator shifted by c n. We take the shifts from N²
down to zero, each repeated N times, where N bounds the height of a chain
of strict transitions. This annihilates the residual after N(N² + 1) steps.

The shifts need not dominate all exit rates. For a triangular joint chain,
commuting a matching factor to the end proves positivity for every prefix.
This turns a local coupling (H1) into monotonicity under graph inclusions.
A regular completion and a count of clique transitions then leave H2,
a finite list of integer inequalities for each regular graph and marked edge.

These are sufficient conditions. The last step from the signed coefficients
to polynomial squares uses rational elimination on finite Hankel forms.
-/

namespace OMA.R_mo_264127_R3_H2_R1

open OMA.S_mo_264127 Polynomial
open scoped Classical

/-- Local coupling on nested pairs. The two marginal generators must
be reproduced by forward moves. Only one-step identities are requested:
there is no time, shift, or distinguished target in this problem. -/
def H1 : Prop := by
  classical
  exact ∀ (A B : Type) [Fintype A] [Fintype B] (K : SimpleGraph A) (G : SimpleGraph B)
      (e : A → B), Function.Injective e → (∀ u v, K.Adj u v → G.Adj (e u) (e v)) →
    let S := {p : Finset A × Finset B // ∀ u ∈ p.1, e u ∈ p.2}
    let D (V : Type) [Fintype V] (R : V → V → Prop) (f : Finset V → ℤ) (U : Finset V) :=
      ∑ v ∈ Finset.univ \ U, ((U.filter fun u => R u v).card : ℤ) * (f (insert v U) - f U)
    ∃ w : S → S → ℕ, (∀ s, ∑ t, w s t ≤ (2 * Fintype.card B) ^ 2) ∧
      (∀ s t, w s t ≠ 0 → s.val.1.card + s.val.2.card < t.val.1.card + t.val.2.card) ∧
      ∀ (s : S) (f : Finset A → ℤ) (g : Finset B → ℤ),
        D A K.Adj f s.val.1 - D B G.Adj g s.val.2 =
          ∑ t, (w s t : ℤ) * ((f t.val.1 - g t.val.2) - (f s.val.1 - g s.val.2))

/-- Finite comparison with a scalar birth chain. No spectral variable,
polynomial, arbitrary starting state, or second graph is involved.
Each instance asks only for finitely many integer comparisons. -/
def H2 : Prop := by
  classical
  exact ∀ (A : Type) [Fintype A] (K : SimpleGraph A) [K.LocallyFinite] (i j : A),
    K.Adj i j → (∀ a, K.degree a = K.degree i) →
    let N := 2 * Fintype.card A
    let d := K.degree i
    let c (n : ℕ) : ℤ := ((N ^ 2 - n / N : ℕ) : ℤ)
    let Z (V : Type) [Fintype V] (R : V → V → Prop) (t : V) : ℕ → Finset V → ℤ :=
      let r (U : Finset V) (v : V) : ℤ := ((U.filter fun u => R u v).card : ℤ)
      Nat.rec (fun U => if t ∈ U then 0 else 1) (fun n x U => if t ∈ U then 0 else
        (c n - ∑ v ∈ Finset.univ \ U, r U v) * x U +
          ∑ v ∈ Finset.univ \ U, r U v * x (insert v U))
    let Y : ℕ → ℕ → ℤ := Nat.rec (fun _ => 1) (fun n y m =>
      (c n - (m : ℤ) * ((d : ℤ) + 1 - m)) * y m + (m : ℤ) * ((d : ℤ) - m) * y (m+1))
    ∀ n < N * (N ^ 2 + 1), Y n 1 ≤ Z A K.Adj j n {i}

/-- Remove one factor from a positive Hankel form, entirely over the rationals.
The new weights u vanish at the index being eliminated. -/
lemma remove_factor (f : ℕ → ℚ) (a : ℚ) (ha : 0 < a)
    (h : ∀ (t : Finset ℕ) (v : ℕ → ℚ), 0 ≤ ∑ i ∈ t, ∑ j ∈ t,
      v i * v j * (((↑(i + j) : ℚ) + a) * f (i + j))) :
    ∀ (t : Finset ℕ) (w : ℕ → ℚ), 0 ≤ ∑ i ∈ t, ∑ j ∈ t, w i * w j * f (i + j) := by
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert d t hd ih =>
    intro w
    let v (i : ℕ) := w i / ((i : ℚ) + d + a)
    let u (i : ℕ) := ((i : ℚ) - d) * v i
    have hu : u d = 0 := by simp [u]
    have hw (i : ℕ) : w i = ((i : ℚ) + d + a) * v i :=
      (mul_div_cancel₀ _ (by positivity : (i : ℚ) + d + a ≠ 0)).symm
    have he (i j : ℕ) : w i * w j * f (i + j) =
        u i * u j * f (i + j) +
        (2 * (d : ℚ) + a) * (v i * v j * (((↑(i + j) : ℚ) + a) * f (i + j))) := by
      rw [hw i, hw j, Nat.cast_add]
      dsimp only [u]
      ring
    simp_rw [he, Finset.sum_add_distrib, ← Finset.mul_sum]
    apply add_nonneg
    · simpa [Finset.sum_insert hd, hu] using ih u
    · exact mul_nonneg (by positivity) (h _ v)

lemma to_squares (f : ℕ → ℚ)
    (h : ∀ (t : Finset ℕ) (w : ℕ → ℚ), 0 ≤ ∑ i ∈ t, ∑ j ∈ t, w i * w j * f (i + j))
    (p : Polynomial ℚ) :
    0 ≤ ∑ k ∈ Finset.range ((p ^ 2).natDegree + 1), (p ^ 2).coeff k * f k := by
  let F : Polynomial ℚ →ₗ[ℚ] ℚ := Polynomial.lsum fun i => (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (f i)
  have hF (q : Polynomial ℚ) : F q = q.sum (fun i b => b * f i) := rfl
  have hm (i : ℕ) (b : ℚ) : F (monomial i b) = b * f i := by
    rw [hF, Polynomial.sum_monomial_index]
    simp
  rw [← Polynomial.sum_over_range (p ^ 2) (f := fun i b => b * f i) (by simp), ← hF,
    pow_two, p.as_sum_range]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, map_sum, monomial_mul_monomial, hm]
  exact h (Finset.range (p.natDegree + 1)) p.coeff

/-- Back-substitution for the moment gap. Nonnegative constants enter
as rank-one forms; removal of each linear factor preserves positivity. -/
lemma transfer (N : ℕ) (c : ℕ → ℚ) (hc : ∀ n, 0 ≤ c n)
    (F : ℕ → ℕ → ℚ) (z : ℕ → ℚ)
    (hzero : ∀ k, F N k = 0) (hz : ∀ n < N, 0 ≤ z n)
    (hrec : ∀ n k, F (n+1) k = ((k : ℚ) + 2 + c n) * F n k - z n) :
    ∀ (t : Finset ℕ) (w : ℕ → ℚ), 0 ≤ ∑ i ∈ t, ∑ j ∈ t, w i * w j * F 0 (i+j) := by
  have aux (n : ℕ) (hn : n ≤ N) :
      ∀ (t : Finset ℕ) (w : ℕ → ℚ), 0 ≤ ∑ i ∈ t, ∑ j ∈ t, w i * w j * F n (i+j) := by
    induction hn using Nat.decreasingInduction with
    | self => simp [hzero]
    | of_succ n hn ih =>
      apply remove_factor (F n) (2 + c n) (by linarith [hc n])
      intro t w
      have eq (k : ℕ) : ((k : ℚ) + (2 + c n)) * F n k = F (n+1) k + z n := by
        rw [hrec, ← add_assoc, sub_add_cancel]
      simp_rw [eq, mul_add, Finset.sum_add_distrib]
      apply add_nonneg (ih t w)
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [← Finset.sum_mul]
      simpa [pow_two] using mul_nonneg (sq_nonneg (∑ i ∈ t, w i)) (hz n hn)
  exact aux 0 (Nat.zero_le _)

/-- A whole block with shift b has occurred by the indicated index. -/
lemma copies (N n b : ℕ) (hb : b ≤ N ^ 2) (small : N * (N ^ 2 - b + 1) ≤ n) :
    N ≤ (((List.range n).map (fun t => N ^ 2 - t / N)).count b) := by
  rw [List.count_eq_countP, List.countP_map]
  have test (x : ℕ) : (x == b) = decide (x = b) := by
    by_cases h : x = b <;> simp [h]
  simp only [Function.comp_def, test]
  rw [← List.Nodup.card_eq_countP (P := fun k => N ^ 2 - k / N = b) List.nodup_range,
    List.toFinset_range]
  conv_lhs => rw [← Finset.card_range N]
  apply Finset.card_le_card_of_injOn (fun u => N * (N ^ 2 - b) + u)
  · intro u hu
    have h := Finset.mem_range.mp hu
    apply Finset.mem_filter.mpr
    constructor
    · rw [Finset.mem_range]
      change N * (N ^ 2 - b) + u < n
      rw [Nat.mul_add, Nat.mul_one] at small
      omega
    · rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h]
      omega
  · intro x _ y _ h
    exact Nat.add_left_cancel h

/-- Move one specified factor to the end of a product of shifted operators. -/
lemma move_factor {S T R : Type} [CommRing R] (b : S → ℕ) (I : S → Finset T)
    (r : S → T → ℕ) (nextState : S → T → S) (l : List ℕ) (a : ℕ) (ha : a ∈ l) (x : S → R) :
    let op (y : S → R) (d : ℕ) (s : S) :=
      ((d : R) - b s) * y s + ∑ t ∈ I s, (r s t : R) * y (nextState s t)
    l.foldl op x = op ((l.erase a).foldl op x) a := by
  intro op
  have commute (u d : ℕ) (y : S → R) : op (op y u) d = op (op y d) u := by
    funext s
    have e (t : T) : (r s t : R) * op y u (nextState s t) =
        (r s t : R) * op y d (nextState s t) +
          ((u : R) - d) * ((r s t : R) * y (nextState s t)) := by
      dsimp only [op]
      ring
    have es := Finset.sum_congr (s₁ := I s) rfl (fun t _ => e t)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at es
    dsimp only [op] at es ⊢
    rw [es]
    ring
  have perm : l.Perm (l.erase a ++ [a]) :=
    (List.perm_cons_erase ha).trans (List.perm_append_comm (l₁ := [a]) (l₂ := l.erase a))
  rw [perm.foldl_eq' (f := op) (fun y _ z _ => commute y z), List.foldl_append]
  rfl

/-- The factors commute. A factor matching the current cut can therefore
be moved to the end; it then forces a strict increase in cardinality. -/
lemma extinct {A : Type} [Fintype A] (N : ℕ) (hN : Fintype.card A ≤ N)
    (R : A → A → Prop) (j : A)
    (X : ℕ → Finset A → ℚ) (hit : ∀ n U, j ∈ U → X n U = 0)
    (step : ∀ n U, j ∉ U → X (n+1) U =
      (((N ^ 2 - n / N : ℕ) : ℚ) -
        ∑ v ∈ Finset.univ \ U, ((U.filter fun u => R u v).card : ℚ)) * X n U +
        ∑ v ∈ Finset.univ \ U, ((U.filter fun u => R u v).card : ℚ) * X n (insert v U)) :
    ∀ U, X (N * (N ^ 2 + 1)) U = 0 := by
  let r (U : Finset A) (v : A) := (U.filter fun u => R u v).card
  let b (U : Finset A) := ∑ v ∈ Finset.univ \ U, r U v
  have bound (U : Finset A) : b U ≤ N ^ 2 := by
    have hu : U.card ≤ N := (Finset.card_le_univ U).trans hN
    refine (Finset.sum_le_card_nsmul _ (r U) N
      (fun v _ => (Finset.card_filter_le _ _).trans hu)).trans ?_
    rw [smul_eq_mul, sq]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans hN)
  let op (x : Finset A → ℚ) (a : ℕ) (U : Finset A) :=
    ((a : ℚ) - b U) * x U + ∑ v ∈ Finset.univ \ U, (r U v : ℚ) * x (insert v U)
  have last (l : List ℕ) (a : ℕ) (ha : a ∈ l) (x : Finset A → ℚ) :
      l.foldl op x = op ((l.erase a).foldl op x) a :=
    move_factor b (fun U => Finset.univ \ U) r (fun U v => insert v U) l a ha x
  have keep (l : List ℕ) (x : Finset A → ℚ) (hx : ∀ U, j ∈ U → x U = 0) :
      ∀ U, j ∈ U → l.foldl op x U = 0 := by
    induction l generalizing x with
    | nil => exact hx
    | cons a l ih =>
      rw [List.foldl_cons]
      apply ih
      intro U hj
      simp [op, hx U hj, fun v => hx (insert v U) (Finset.mem_insert_of_mem hj)]
  have zero (q : ℕ) (l : List ℕ) (hl : ∀ a ≤ N ^ 2, q ≤ l.count a)
      (U : Finset A) (hq : Fintype.card A ≤ U.card + q) :
      l.foldl op (X 0) U = 0 := by
    by_cases hj : j ∈ U
    · exact keep l _ (hit 0) _ hj
    induction q generalizing l U with
    | zero => have := Finset.card_lt_univ_of_notMem hj; omega
    | succ q ih =>
      have ha := List.count_pos_iff.mp (lt_of_lt_of_le (Nat.succ_pos q) (hl (b U) (bound U)))
      rw [last l (b U) ha]
      dsimp only [op]
      rw [sub_self, zero_mul, zero_add]
      apply Finset.sum_eq_zero
      intro v hv
      apply mul_eq_zero_of_right
      by_cases h : j ∈ insert v U
      · exact keep _ _ (hit 0) _ h
      apply ih
      · intro a h
        rw [List.count_erase]
        specialize hl a h
        split <;> omega
      · rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hv).2]
        omega
      · exact h
  have run (n : ℕ) : X n =
      ((List.range n).map (fun t => N ^ 2 - t / N)).foldl op (X 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.foldl_append, ← ih]
      funext U
      change X (n+1) U = op (X n) (N ^ 2 - n / N) U
      by_cases hj : j ∈ U
      · simp [op, hit _ U hj, fun v => hit n (insert v U) (Finset.mem_insert_of_mem hj)]
      · rw [step n U hj]
        simp only [op, b, r, Nat.cast_sum]
  intro U
  rw [run]
  apply zero N _ _ U (by omega)
  intro a ha
  exact copies N _ a ha (Nat.mul_le_mul_left N (Nat.succ_le_succ (Nat.sub_le _ _)))

/-- A prefix includes the entire block at any strictly larger shift. -/
lemma blocks (N n : ℕ) (a : ℕ)
    (ha : a ∈ (List.range n).map (fun t => N ^ 2 - t / N))
    (b : ℕ) (hb : b ≤ N ^ 2) (hab : a < b) :
    N ≤ (((List.range n).map (fun t => N ^ 2 - t / N)).count b) := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  have ht' := List.mem_range.mp ht
  by_cases hN : N = 0
  · simp [hN]
  have pos : 0 < N := Nat.pos_of_ne_zero hN
  have small : N * (N ^ 2 - b + 1) ≤ t := by
    apply le_trans (Nat.mul_le_mul_left N (show N ^ 2 - b + 1 ≤ t / N by omega))
    exact Nat.mul_div_le t N
  exact copies N n b hb (small.trans ht'.le)

/-- Positivity for a triangular process even when the current shift is
below some exit rates. If a matching factor occurs, put it last and
decrease the remaining height. Otherwise remove the smallest shift. -/
lemma prefix_nonneg {S : Type} [Fintype S] (N : ℕ) (r : S → S → ℕ) (rank : S → ℕ)
    (size : ∀ s, rank s ≤ N) (bound : ∀ s, ∑ t, r s t ≤ N ^ 2)
    (rise : ∀ s t, r s t ≠ 0 → rank s < rank t)
    (X : ℕ → S → ℤ) (base : ∀ s, 0 ≤ X 0 s)
    (step : ∀ n s, X (n+1) s = ((N ^ 2 - n / N : ℕ) : ℤ) * X n s +
      ∑ t, (r s t : ℤ) * (X n t - X n s)) :
    ∀ n s, 0 ≤ X n s := by
  let b (s : S) := ∑ t, r s t
  let op (x : S → ℤ) (a : ℕ) (s : S) :=
    ((a : ℤ) - b s) * x s + ∑ t, (r s t : ℤ) * x t
  have last (l : List ℕ) (a : ℕ) (ha : a ∈ l) :
      l.foldl op (X 0) = op ((l.erase a).foldl op (X 0)) a :=
    move_factor b (fun _ => Finset.univ) r (fun _ t => t) l a ha (X 0)
  have aux (k : ℕ) (l : List ℕ) (len : l.length ≤ k) (s : S)
      (good : ∀ a ∈ l, ∀ d ≤ N ^ 2, a < d → N ≤ rank s + l.count d) :
      0 ≤ l.foldl op (X 0) s := by
    induction k generalizing l s with
    | zero =>
      have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst l
      exact base s
    | succ k ih =>
      by_cases empty : l = []
      · subst l; exact base s
      have smaller (a : ℕ) (ha : a ∈ l) : (l.erase a).length ≤ k := by
        rw [List.length_erase_of_mem ha]
        omega
      have other (a : ℕ) (ha : a ∈ l) :
          0 ≤ ∑ t, (r s t : ℤ) * (l.erase a).foldl op (X 0) t := by
        apply Finset.sum_nonneg
        intro t _
        by_cases h : r s t = 0
        · simp [h]
        apply mul_nonneg (by positivity)
        apply ih _ (smaller a ha)
        intro u hu d hd hud
        have := good u (List.mem_of_mem_erase hu) d hd hud
        have up := rise s t h
        rw [List.count_erase]
        split <;> omega
      by_cases hit : b s ∈ l
      · rw [last l (b s) hit]
        dsimp only [op]
        rw [sub_self, zero_mul, zero_add]
        exact other _ hit
      obtain ⟨a,ha,minimal⟩ : ∃ a ∈ l, ∀ d ∈ l, a ≤ d := by
        have hne : l.toFinset.Nonempty := by
          obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil l empty
          exact ⟨x,List.mem_toFinset.mpr hx⟩
        exact ⟨_,List.mem_toFinset.mp (Finset.min'_mem _ hne),
          fun _ h => Finset.min'_le _ _ (List.mem_toFinset.mpr h)⟩
      have le : b s ≤ a := by
        by_contra! lt
        have need := good a ha (b s) (bound s) lt
        rw [List.count_eq_zero_of_not_mem hit, add_zero] at need
        have z : b s = 0 := by
          apply Finset.sum_eq_zero
          intro t _
          by_contra h
          exact (not_lt_of_ge ((size t).trans need)) (rise s t h)
        omega
      rw [last l a ha]
      apply add_nonneg _ (other a ha)
      apply mul_nonneg (sub_nonneg.mpr (by exact_mod_cast le))
      apply ih _ (smaller a ha)
      intro u hu d hd hud
      have hu' := List.mem_of_mem_erase hu
      have ne : a ≠ d := ne_of_lt (lt_of_le_of_lt (minimal u hu') hud)
      simpa only [List.count_erase, beq_eq_false_iff_ne.mpr ne, Bool.false_eq_true, if_false,
        Nat.sub_zero] using good u hu' d hd hud
  have run (n : ℕ) : X n =
      ((List.range n).map (fun t => N ^ 2 - t / N)).foldl op (X 0) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.foldl_append, ← ih]
      funext s
      change X (n+1) s = op (X n) (N ^ 2 - n / N) s
      rw [step]
      simp only [op, b, Nat.cast_sum, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
  intro n s
  rw [run]
  exact aux _ _ le_rfl s (fun a ha d hd h => (blocks N n a ha d hd h).trans (Nat.le_add_left _ _))

/-- A local coupling suffices for the whole comparison of shifted prefixes.
This is not ordinary stochastic monotonicity: the last shifts can be
smaller than the total exit rate. -/
lemma embedded (couple : H1) (A B : Type) [Fintype A] [Fintype B]
    (K : SimpleGraph A) (G : SimpleGraph B) (e : A → B) (inj : Function.Injective e)
    (hom : ∀ u v, K.Adj u v → G.Adj (e u) (e v)) (i j : A) :
    let N := 2 * Fintype.card B
    let c (n : ℕ) : ℤ := ((N ^ 2 - n / N : ℕ) : ℤ)
    let Z (V : Type) [Fintype V] (R : V → V → Prop) (t : V) : ℕ → Finset V → ℤ :=
      let r (U : Finset V) (v : V) : ℤ := ((U.filter fun u => R u v).card : ℤ)
      Nat.rec (fun U => if t ∈ U then 0 else 1) (fun n x U => if t ∈ U then 0 else
        (c n - ∑ v ∈ Finset.univ \ U, r U v) * x U +
          ∑ v ∈ Finset.univ \ U, r U v * x (insert v U))
    ∀ n, Z B G.Adj (e j) n {e i} ≤ Z A K.Adj j n {i} := by
  intro N c Z
  let S := {p : Finset A × Finset B // ∀ u ∈ p.1, e u ∈ p.2}
  let D (V : Type) [Fintype V] (R : V → V → Prop) (f : Finset V → ℤ) (U : Finset V) :=
    ∑ v ∈ Finset.univ \ U, ((U.filter fun u => R u v).card : ℤ) * (f (insert v U) - f U)
  obtain ⟨w,bound,rise,marg⟩ := couple A B K G e inj hom
  let rank (s : S) := s.val.1.card + s.val.2.card
  have size (s : S) : rank s ≤ N := by
    have hl := (Finset.card_le_univ s.val.1).trans (Fintype.card_le_of_injective e inj)
    have hr := Finset.card_le_univ s.val.2
    unfold rank N
    omega
  have evolve (V : Type) [Fintype V] (R : V → V → Prop) (t : V) (n : ℕ) (U : Finset V) :
      Z V R t (n+1) U = c n * Z V R t n U + D V R (Z V R t n) U := by
    have hit (m : ℕ) (T : Finset V) (h : t ∈ T) : Z V R t m T = 0 := by
      cases m <;> exact if_pos h
    by_cases ht : t ∈ U
    · simp [D, hit _ U ht, fun v => hit n (insert v U) (Finset.mem_insert_of_mem ht)]
    have eq : Z V R t (n+1) U =
        (c n - ∑ v ∈ Finset.univ \ U, ((U.filter fun u => R u v).card : ℤ)) *
        Z V R t n U + ∑ v ∈ Finset.univ \ U,
          ((U.filter fun u => R u v).card : ℤ) * Z V R t n (insert v U) := if_neg ht
    rw [eq]
    simp only [D, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  let gap (n : ℕ) (s : S) := Z A K.Adj j n s.val.1 - Z B G.Adj (e j) n s.val.2
  have base (s : S) : 0 ≤ gap 0 s := by
    by_cases hj : j ∈ s.val.1
    · simp [gap, Z, hj, s.property j hj]
    · by_cases h : e j ∈ s.val.2 <;> simp [gap, Z, hj, h]
  have step (n : ℕ) (s : S) : gap (n+1) s = c n * gap n s +
      ∑ t, (w s t : ℤ) * (gap n t - gap n s) := by
    unfold gap
    rw [evolve, evolve, ← marg s (Z A K.Adj j n) (Z B G.Adj (e j) n)]
    ring
  let start : S := ⟨({i},{e i}),by simp⟩
  intro n
  exact sub_nonneg.mp (prefix_nonneg N w rank size bound rise gap base step n start)

/-- Complete a degree-bounded graph using 2(d+1) layers. Vertical
neighbours are indexed by the degree deficit, using reflections on a
cyclic group between the two halves of the layers. -/
lemma regularize {A : Type} [Fintype A] (K : SimpleGraph A) [K.LocallyFinite]
    (d : ℕ) (h : ∀ x, K.degree x ≤ d) :
    ∃ (B : Type) (_ : Fintype B) (G : SimpleGraph B) (_ : G.LocallyFinite) (e : A → B),
      Function.Injective e ∧ (∀ u v, K.Adj u v → G.Adj (e u) (e v)) ∧
        ∀ b, G.degree b = d := by
  let B := A × Bool × Fin (d + 1)
  let D (x : A) := d - K.degree x
  let slot (x : A) (k : Fin (D x)) : Fin (d+1) := ⟨k.val, by have := k.isLt; unfold D at *; omega⟩
  let R (x y : B) := (K.Adj x.1 y.1 ∧ x.2 = y.2) ∨
    (x.1 = y.1 ∧ x.2.1 ≠ y.2.1 ∧ ∃ k : Fin (D x.1), x.2.2 + y.2.2 = slot x.1 k)
  have sym : Std.Symm R := by
    constructor
    rintro ⟨u,b,z⟩ ⟨v,b',z'⟩ (⟨a,e⟩|⟨e,ne,k,hk⟩)
    · exact Or.inl ⟨a.symm,e.symm⟩
    · change u = v at e
      subst v
      exact Or.inr ⟨rfl,Ne.symm ne,k,(add_comm z' z).trans hk⟩
  have irr : Std.Irrefl R := by
    constructor
    rintro x (⟨a,_⟩|⟨_,ne,_⟩)
    · exact a.ne rfl
    · exact ne rfl
  let G : SimpleGraph B := ⟨R,sym,irr⟩
  let loc : G.LocallyFinite := fun _ => Fintype.ofFinite _
  refine ⟨B, inferInstance, G, loc, fun u => (u, false, 0),
    fun _ _ e => congrArg Prod.fst e, fun _ _ a => Or.inl ⟨a,rfl⟩, ?_⟩
  rintro ⟨u,b,z⟩
  let f : K.neighborSet u ⊕ Fin (D u) → G.neighborSet (u,b,z) :=
    Sum.elim (fun v => ⟨(v.val,b,z), Or.inl ⟨v.property,rfl⟩⟩)
      (fun k => ⟨(u,!b,slot u k - z), Or.inr ⟨rfl, by simp, k,
        (add_comm z (slot u k - z)).trans (sub_add_cancel _ _)⟩⟩)
  have bij : Function.Bijective f := by
    constructor
    · rintro (v|k) (w|l) he
      · exact congrArg Sum.inl (Subtype.ext (congrArg (fun x => x.val.1) he))
      · exact False.elim ((show K.Adj u v.val from v.property).ne
          (congrArg (fun x => x.val.1) he).symm)
      · exact False.elim ((show K.Adj u w.val from w.property).ne
          (congrArg (fun x => x.val.1) he))
      · have hz : slot u k - z = slot u l - z := congrArg (fun x => x.val.2.2) he
        have eq : slot u k = slot u l := sub_left_inj.mp hz
        have val : k.val = l.val := congrArg (fun x : Fin (d+1) => x.val) eq
        exact congrArg Sum.inr (Fin.ext val)
    · rintro ⟨⟨v,c,t⟩,hv⟩
      change (K.Adj u v ∧ (b,z) = (c,t)) ∨
        (u = v ∧ b ≠ c ∧ ∃ k : Fin (D u), z + t = slot u k) at hv
      rcases hv with ⟨a,he⟩|⟨rfl,ne,k,hk⟩
      · refine ⟨Sum.inl ⟨v,a⟩, Subtype.ext ?_⟩
        exact congrArg (fun q => (v,q)) he
      · refine ⟨Sum.inr k, Subtype.ext ?_⟩
        have hb : (!b) = c := by
          cases b <;> cases c <;> simp_all only [ne_eq, not_true_eq_false, Bool.not_true, Bool.not_false]
        change (u,!b,slot u k - z) = (u,c,t)
        rw [hb, ← hk, add_sub_cancel_left]
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Fintype.card_congr (Equiv.ofBijective f bij),
    Fintype.card_sum, Fintype.card_fin, K.card_neighborSet_eq_degree]
  exact Nat.add_sub_of_le (h u)

/-- Strip factors from a survival table. The same shifted operator acts on
every residual, even though the initial residual depends on the sample k. -/
lemma peel (A : Type) [Fintype A] (N : ℕ) (hN : Fintype.card A ≤ N)
    (R : A → A → Prop) (i j : A)
    (L : ℕ → Finset A → ℚ) : by
  classical
  exact
    let c (n : ℕ) : ℚ := ((N ^ 2 - n / N : ℕ) : ℚ)
    let r (U : Finset A) (v : A) : ℚ := ((U.filter fun u => R u v).card : ℚ)
    (∀ k U, if j ∈ U then L k U = 1 / ((k : ℚ) + 2) else
      (((k : ℚ) + 2) + ∑ v ∈ Finset.univ \ U, r U v) * L k U =
        ∑ v ∈ Finset.univ \ U, r U v * L k (insert v U)) →
    ∃ (X : ℕ → Finset A → ℚ) (T : ℕ → ℕ → ℚ),
      (∀ U, j ∉ U → X 0 U = 1) ∧
      (∀ n U, j ∈ U → X n U = 0) ∧
      (∀ n U, j ∉ U → X (n+1) U =
        (c n - ∑ v ∈ Finset.univ \ U, r U v) * X n U +
          ∑ v ∈ Finset.univ \ U, r U v * X n (insert v U)) ∧
      (∀ k, T 0 k = 1 / ((k : ℚ) + 2) - L k {i}) ∧
      (∀ n k, T (n+1) k = ((k : ℚ) + 2 + c n) * T n k - X n {i}) ∧
      (∀ k, T (N * (N ^ 2 + 1)) k = 0) := by
  classical
  intro c r hL
  let b (U : Finset A) := ∑ v ∈ Finset.univ \ U, r U v
  let X : ℕ → Finset A → ℚ := Nat.rec (fun U => if j ∈ U then 0 else 1)
    (fun n x U => if j ∈ U then 0 else
      (c n - b U) * x U + ∑ v ∈ Finset.univ \ U, r U v * x (insert v U))
  have xzero (U) (h : j ∉ U) : X 0 U = 1 := if_neg h
  have xhit (n U) (h : j ∈ U) : X n U = 0 := by
    cases n <;> exact if_pos h
  have xstep (n U) (h : j ∉ U) : X (n+1) U = (c n - b U) * X n U +
      ∑ v ∈ Finset.univ \ U, r U v * X n (insert v U) := if_neg h
  let s (k : ℕ) := (k : ℚ) + 2
  let W (k : ℕ) : ℕ → Finset A → ℚ := Nat.rec (fun U => 1 / s k - L k U)
    (fun n w U => (s k + c n) * w U - X n U)
  have step (k n U) : W k (n+1) U = (s k + c n) * W k n U - X n U := rfl
  refine ⟨X, fun n k => W k n {i}, xzero, xhit, xstep, fun k => rfl,
    fun n k => step k n {i}, ?_⟩
  intro k
  refine extinct N hN R j (W k) ?_ ?_ {i}
  · intro n U hj
    induction n with
    | zero =>
      change 1 / s k - L k U = 0
      apply sub_eq_zero.mpr
      symm
      simpa only [if_pos hj] using hL k U
    | succ n ih => rw [step, ih, xhit n U hj, mul_zero, sub_zero]
  · intro n U hj
    have inv (n : ℕ) (U : Finset A) (hj : j ∉ U) :
        (s k + b U) * W k n U =
          X n U + ∑ v ∈ Finset.univ \ U, r U v * W k n (insert v U) := by
      induction n generalizing U with
      | zero =>
        have hl : (s k + b U) * L k U =
            ∑ v ∈ Finset.univ \ U, r U v * L k (insert v U) := by
          simpa only [if_neg hj] using hL k U
        have hs : s k ≠ 0 := by unfold s; positivity
        rw [xzero U hj]
        change (s k + b U) * (1 / s k - L k U) =
          1 + ∑ v ∈ Finset.univ \ U, r U v * (1 / s k - L k (insert v U))
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← hl]
        rw [add_mul, mul_div_cancel₀ _ hs, add_sub_assoc]
      | succ n ih =>
        rw [step, xstep n U hj, mul_sub, mul_left_comm (s k + b U), ih U hj]
        have shift : (∑ v ∈ Finset.univ \ U, r U v * W k (n+1) (insert v U)) =
            (s k + c n) * (∑ v ∈ Finset.univ \ U, r U v * W k n (insert v U)) -
            ∑ v ∈ Finset.univ \ U, r U v * X n (insert v U) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro v _
          rw [step]
          ring
        rw [shift]
        ring
    change W k (n+1) U = (c n - b U) * W k n U +
      ∑ v ∈ Finset.univ \ U, r U v * W k n (insert v U)
    rw [step]
    linarith only [inv n U hj]

/-- Only the uninfected vertices of the closed neighbourhood contribute,
and they all have the same incoming weight. -/
lemma clique_sum {A : Type} [Fintype A] (K : SimpleGraph A) [K.LocallyFinite] (i : A)
    (U : Finset A) (hU : U ⊆ insert i (K.neighborFinset i)) (g : A → ℚ) :
    (∑ v ∈ Finset.univ \ U,
      ((U.filter fun u => clique K.Adj i u v).card : ℚ) * g v) =
    ∑ v ∈ (insert i (K.neighborFinset i)) \ U, (U.card : ℚ) * g v := by
  let B := insert i (K.neighborFinset i)
  have mem (v) : v ∈ B ↔ v = i ∨ K.Adj i v := by simp [B]
  have sub : B \ U ⊆ Finset.univ \ U :=
    fun v hv => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hv).2⟩
  rw [← Finset.sum_subset sub]
  · apply Finset.sum_congr rfl
    intro v hv
    obtain ⟨hvB,hvU⟩ := Finset.mem_sdiff.mp hv
    have eq : (U.filter fun u => clique K.Adj i u v) = U := by
      apply Finset.filter_true_of_mem
      intro u hu
      exact ⟨fun e => hvU (e ▸ hu), (mem u).mp (hU hu), (mem v).mp hvB⟩
    rw [eq]
  · intro v hv hn
    have outside : v ∉ B := fun h => hn (Finset.mem_sdiff.mpr ⟨h, (Finset.mem_sdiff.mp hv).2⟩)
    have eq : (U.filter fun u => clique K.Adj i u v) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      exact fun _ _ h => outside ((mem v).mpr h.2.2)
    simp [eq]

/-- Lump the shifted clique evolution by cardinality. In a size m state,
m(d+1-m) clocks cross the cut and m(d-m) avoid the target. -/
lemma lump {A : Type} [Fintype A] (K : SimpleGraph A) [K.LocallyFinite] (i j : A)
    (hij : K.Adj i j) (c : ℕ → ℚ) (X : ℕ → Finset A → ℚ)
    (xzero : ∀ U, j ∉ U → X 0 U = 1)
    (xhit : ∀ n U, j ∈ U → X n U = 0)
    (xstep : ∀ n U, j ∉ U → X (n+1) U =
      (c n - ∑ v ∈ Finset.univ \ U, ((U.filter fun u => clique K.Adj i u v).card : ℚ)) *
        X n U + ∑ v ∈ Finset.univ \ U,
          ((U.filter fun u => clique K.Adj i u v).card : ℚ) * X n (insert v U)) :
    let d := K.degree i
    ∃ Y : ℕ → ℕ → ℚ, (∀ m, Y 0 m = 1) ∧
      (∀ n m, m ≤ d → Y (n+1) m =
        (c n - (m : ℚ) * ((d : ℚ) + 1 - m)) * Y n m +
          (m : ℚ) * ((d : ℚ) - m) * Y n (m+1)) ∧
      (∀ n, X n {i} = Y n 1) := by
  intro d
  let B := insert i (K.neighborFinset i)
  have size : B.card = d + 1 := by
    unfold B
    rw [Finset.card_insert_of_notMem (K.notMem_neighborFinset_self i),
      K.card_neighborFinset_eq_degree]
  have hj : j ∈ B := Finset.mem_insert_of_mem ((K.mem_neighborFinset i j).mpr hij)
  let Y : ℕ → ℕ → ℚ := Nat.rec (fun _ => 1) (fun n y m =>
    (c n - (m : ℚ) * ((d : ℚ) + 1 - m)) * y m + (m : ℚ) * ((d : ℚ) - m) * y (m+1))
  refine ⟨Y, fun _ => rfl, fun _ _ _ => rfl, ?_⟩
  have card (U : Finset A) (hu : U ⊆ B) (hn : j ∉ U) : U.card ≤ d := by
    have lt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hu).mpr ⟨j,hj,hn⟩)
    omega
  have h (n : ℕ) (U : Finset A) (hu : U ⊆ B) (hn : j ∉ U) : X n U = Y n U.card := by
    induction n generalizing U with
    | zero => exact xzero U hn
    | succ n ih =>
      have le := card U hu hn
      have rem : (B \ U).card = d + 1 - U.card := by
        rw [Finset.card_sdiff_of_subset hu, size]
      have jmem : j ∈ B \ U := Finset.mem_sdiff.mpr ⟨hj, hn⟩
      have total : (∑ v ∈ Finset.univ \ U, ((U.filter fun u => clique K.Adj i u v).card : ℚ)) =
          (U.card : ℚ) * ((d : ℚ) + 1 - U.card) := by
        have eq := clique_sum K i U hu (fun _ => 1)
        simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at eq
        rw [eq, rem, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one, mul_comm]
      have nextSum : (∑ v ∈ B \ U, (U.card : ℚ) * X n (insert v U)) =
          (U.card : ℚ) * ((d : ℚ) - U.card) * Y n (U.card + 1) := by
        rw [← Finset.sum_erase_add _ _ jmem, xhit n _ (Finset.mem_insert_self _ _), mul_zero,
          add_zero]
        have eq : (∑ v ∈ (B \ U).erase j, (U.card : ℚ) * X n (insert v U)) =
            ∑ _v ∈ (B \ U).erase j, (U.card : ℚ) * Y n (U.card + 1) := by
          apply Finset.sum_congr rfl
          intro v hv
          obtain ⟨hne,hv⟩ := Finset.mem_erase.mp hv
          obtain ⟨hvB,hvU⟩ := Finset.mem_sdiff.mp hv
          rw [ih (insert v U) (Finset.insert_subset hvB hu)
            (by simp [hn, Ne.symm hne]), Finset.card_insert_of_notMem hvU]
        have cnt : ((B \ U).erase j).card = d - U.card := by
          rw [Finset.card_erase_of_mem jmem, rem]
          omega
        rw [eq, Finset.sum_const, nsmul_eq_mul, cnt, Nat.cast_sub le]
        ring
      rw [xstep n U hn, total, ih U hu hn, clique_sum K i U hu (fun v => X n (insert v U)),
        nextSum]
  intro n
  exact h n {i} (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
    (by simpa using hij.ne.symm)

/-- The integer hypotheses determine the sign of every required rational
coefficient. The intermediate regular graph cancels from the comparison. -/
lemma coefficients (incl : H1) (regular : H2) {A B : Type} [Fintype A] [Fintype B]
    (K : SimpleGraph A) [K.LocallyFinite] (G : SimpleGraph B) [G.LocallyFinite]
    (e : A → B) (inj : Function.Injective e) (hom : ∀ u v, K.Adj u v → G.Adj (e u) (e v))
    (i j : A) (hij : K.Adj i j) (reg : ∀ b, G.degree b = K.degree i) :
    let N := 2 * Fintype.card B
    let d := K.degree i
    let c (n : ℕ) : ℚ := ((N ^ 2 - n / N : ℕ) : ℚ)
    let r (U : Finset A) (v : A) : ℚ := ((U.filter fun u => K.Adj u v).card : ℚ)
    ∀ (X : ℕ → Finset A → ℚ) (Y : ℕ → ℕ → ℚ),
      (∀ U, j ∉ U → X 0 U = 1) →
      (∀ n U, j ∈ U → X n U = 0) →
      (∀ n U, j ∉ U → X (n+1) U =
        (c n - ∑ v ∈ Finset.univ \ U, r U v) * X n U +
          ∑ v ∈ Finset.univ \ U, r U v * X n (insert v U)) →
      (∀ m, Y 0 m = 1) →
      (∀ n m, m ≤ d → Y (n+1) m =
        (c n - (m : ℚ) * ((d : ℚ) + 1 - m)) * Y n m +
          (m : ℚ) * ((d : ℚ) - m) * Y n (m+1)) →
      ∀ n < N * (N ^ 2 + 1), Y n 1 ≤ X n {i} := by
  intro N d c r X Y xzero xhit xstep yzero ystep
  let shift (n : ℕ) : ℤ := ((N ^ 2 - n / N : ℕ) : ℤ)
  let Z (V : Type) [Fintype V] (R : V → V → Prop) (t : V) : ℕ → Finset V → ℤ :=
      let r (U : Finset V) (v : V) : ℤ := ((U.filter fun u => R u v).card : ℤ)
      Nat.rec (fun U => if t ∈ U then 0 else 1) (fun n x U => if t ∈ U then 0 else
        (shift n - ∑ v ∈ Finset.univ \ U, r U v) * x U +
          ∑ v ∈ Finset.univ \ U, r U v * x (insert v U))
  let W : ℕ → ℕ → ℤ := Nat.rec (fun _ => 1) (fun n y m =>
      (shift n - (m : ℤ) * ((d : ℤ) + 1 - m)) * y m + (m : ℤ) * ((d : ℤ) - m) * y (m+1))
  have less (n) (hn : n < N * (N ^ 2 + 1)) : W n 1 ≤ Z A K.Adj j n {i} := by
    have lift : Z B G.Adj (e j) n {e i} ≤ Z A K.Adj j n {i} :=
      embedded incl A B K G e inj hom i j n
    apply le_trans _ lift
    have h := regular B G (e i) (e j) (hom i j hij)
      (fun a => (reg a).trans (reg (e i)).symm) n hn
    change (let q := G.degree (e i)
            (Nat.rec (motive := fun _ => ℕ → ℤ) (fun _ => 1) (fun t y m =>
              (shift t - (m : ℤ) * ((q : ℤ) + 1 - m)) * y m +
                (m : ℤ) * ((q : ℤ) - m) * y (m+1)) n) 1) ≤ Z B G.Adj (e j) n {e i} at h
    rw [reg (e i)] at h
    exact h
  have acl (n U) : X n U = (Int.cast (Z A K.Adj j n U) : ℚ) := by
    induction n generalizing U with
    | zero =>
      by_cases hj : j ∈ U
      · simp [xhit 0 U hj, Z, hj]
      · simp [xzero U hj, Z, hj]
    | succ n ih =>
      by_cases hj : j ∈ U
      · rw [xhit _ _ hj]
        have eq : Z A K.Adj j (n+1) U = 0 := if_pos hj
        rw [eq, Int.cast_zero]
      rw [xstep n U hj]
      have eq : Z A K.Adj j (n+1) U =
          (shift n - ∑ v ∈ Finset.univ \ U, ((U.filter fun u => K.Adj u v).card : ℤ)) *
            Z A K.Adj j n U + ∑ v ∈ Finset.univ \ U,
              ((U.filter fun u => K.Adj u v).card : ℤ) * Z A K.Adj j n (insert v U) := if_neg hj
      rw [eq]
      simp only [ih, c, r, shift, Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_sum,
        Int.cast_natCast]
  have scl (n m) (hm : m ≤ d) : Y n m = (Int.cast (W n m) : ℚ) := by
    induction n generalizing m with
    | zero => rw [yzero]; exact (Int.cast_one).symm
    | succ n ih =>
      have eq : W (n+1) m = (shift n - (m : ℤ) * ((d : ℤ) + 1 - m)) * W n m +
          (m : ℤ) * ((d : ℤ) - m) * W n (m+1) := rfl
      rw [ystep n m hm, eq, ih m hm]
      simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one, shift, c]
      rcases hm.eq_or_lt with h|h
      · rw [h, sub_self, mul_zero, zero_mul, zero_mul]
      · rw [ih _ h]
  have hd : 1 ≤ d := by
    have hj : j ∈ K.neighborFinset i := (K.mem_neighborFinset i j).mpr hij
    unfold d
    rw [← K.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨j,hj⟩
  intro n hn
  rw [acl, scl n 1 hd]
  exact_mod_cast less n hn

theorem main : H1 → H2 → OMA.R_mo_264127_R3.H2 := by
  classical
  intro monotone compareSteps A _ K _ i j hij hmax rate table L M hL hM p
  obtain ⟨B,fB,G,loc,e,inj,hom,reg⟩ := regularize K (K.degree i) hmax
  let N := 2 * Fintype.card B
  have hN : Fintype.card A ≤ N := by
    have := Fintype.card_le_of_injective e inj
    unfold N
    omega
  let c (n : ℕ) : ℚ := ((N ^ 2 - n / N : ℕ) : ℚ)
  obtain ⟨X,T,xzero,xhit,xstep,tzero,tstep,tend⟩ := peel A N hN K.Adj i j L hL
  obtain ⟨Z,V,zzero,zhit,zstep,vzero,vstep,vend⟩ := peel A N hN (clique K.Adj i) i j M hM
  obtain ⟨Y,yzero,ystep,hy⟩ := lump K i j hij c Z zzero zhit zstep
  have cmp := coefficients monotone compareSteps K G e inj hom i j hij reg
    X Y xzero xhit xstep yzero ystep
  let F (n k : ℕ) := T n k - V n k
  have h0 (k) : M k {i} - L k {i} = F 0 k := by
    rw [show F 0 k = T 0 k - V 0 k from rfl, tzero, vzero]
    ring
  refine to_squares (fun k => M k {i} - L k {i}) ?_ p
  simp_rw [h0]
  apply transfer (N * (N ^ 2 + 1)) c (fun n => by unfold c; positivity) F
    (fun n => X n {i} - Z n {i})
  · intro k
    exact sub_eq_zero.mpr ((tend k).trans (vend k).symm)
  · intro n hn
    rw [hy]
    exact sub_nonneg.mpr (cmp n hn)
  · intro n k
    unfold F
    rw [tstep, vstep]
    ring

end OMA.R_mo_264127_R3_H2_R1
