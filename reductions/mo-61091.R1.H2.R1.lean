import OMAReductions.R_mo_61091_R1
import Mathlib

-- Reduction mo-61091.R1.H2.R1
-- Credit: @neurofoo
-- Source: https://mathoverflow.net/questions/61091
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/257404
-- Related finite-set norms: https://egg.epfl.ch/~nmonod/articles/ggmt.pdf

/-!
# Infinite Littlewood sets via finite square sums

Test the two kernels on F × F for arbitrary finite F. A label occurring
with weight at least 1/n costs at most n times its original weight, so
only functions with finite superlevel sets require an extraction theorem.
After deleting both an arbitrary finite set and the entire superlevel set,
we can still find a finite block with squared mass exceeding n. Iteration
therefore supplies disjoint blocks of arbitrarily small individual weights.
Each such block B expands every finite set F: K |F ∪ FB| ≥ n² |F|.
Indeed the total weight on B is at least n², and we can place one copy
in each row indexed by F inside the square on F ∪ FB.

The first question below uses only finite sums on the group. The second
is independent of groups: allocate each edge to one of its two ends.
One route is to give each vertex on each side a finite number of slots
and apply Hall to the edges. For row set A and column set B, test A ∪ B.
The union has at most |A|+|B| elements. A bounded allocation gives the
two kernels of the indicator directly, even on an uncountable group.
-/

namespace OMA.R_mo_61091_R1_H2_R1

open OMA.S_mo_61091

/-- Extract a sparse infinite set in the case of weights vanishing at infinity.
The input has unbounded finite quadratic sums but bounded internal weighted degree. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], (∃ A : Finset G, Infinite (Subgroup.closure (A : Set G))) →
    ∀ w : G → ENNReal, (∀ n : ℕ, {g | 1 ≤ (n : ENNReal) * w g}.Finite) →
    ∀ K : ENNReal, K < ⊤ → (∀ F : Finset G,
      (∑ s ∈ F, ∑ t ∈ F, w (s⁻¹ * t)) ≤ (F.card : ENNReal) * K) →
    (∀ (n : ℕ) (D : Finset G), ∃ B : Finset G,
      (∀ g ∈ B, g ∉ D ∧ (n : ENNReal) * w g < 1) ∧
      (n : ENNReal) < (∑ g ∈ B, w g ^ 2) ∧
      ∀ F U : Finset G, F ⊆ U → (∀ s ∈ F, ∀ g ∈ B, s * g ∈ U) →
        (F.card : ENNReal) * (n : ENNReal) ^ 2 ≤ (U.card : ENNReal) * K) →
    ∃ S : Set G, S.Infinite ∧ ∃ L : ENNReal, L < ⊤ ∧ ∀ F : Finset G,
      (∑ s ∈ F, ∑ t ∈ F, S.indicator (fun _ => (1 : ENNReal)) (s⁻¹ * t)) ≤
        (F.card : ENNReal) * L

/-- Bipartite allocation. Left and right vertices are separate copies of X.
The input is a finite induced-edge bound and each output bound is a finite sum. -/
def H2 : Prop := by
  classical
  exact ∀ (X : Type) (E : X → X → Prop) (L : ENNReal), L < ⊤ →
    (∀ F : Finset X, (∑ s ∈ F, ∑ t ∈ F, if E s t then (1 : ENNReal) else 0) ≤
      (F.card : ENNReal) * L) →
    ∃ (R : X → X → Prop) (K : ENNReal), K < ⊤ ∧
      (∀ s : X, ∀ B : Finset X,
        (∑ t ∈ B, if E s t ∧ R s t then (1 : ENNReal) else 0) ≤ K) ∧
      (∀ t : X, ∀ A : Finset X,
        (∑ s ∈ A, if E s t ∧ ¬ R s t then (1 : ENNReal) else 0) ≤ K)

lemma finite_subsum {X : Type} (w : X → ENNReal) (F : Finset X) :
    (∑ x ∈ F, w x) ≤ ∑' x, w x := by
  rw [ENNReal.tsum_eq_iSup_sum]
  exact le_iSup (fun A : Finset X => ∑ x ∈ A, w x) F

lemma finite_cost {C : Set ENNReal} (h : sInf C < ⊤) :
    ∃ r ∈ C, r < ⊤ := by
  by_contra hn
  exact h.not_ge (le_sInf fun r hr => le_of_not_gt fun ht => hn ⟨r, hr, ht⟩)

lemma square_test {G : Type} [Group G] (f : G → ℂ) (hf : t1Norm G f < ⊤) :
    ∃ K : ENNReal, K < ⊤ ∧ ∀ F : Finset G,
      (∑ s ∈ F, ∑ t ∈ F, (‖f (s⁻¹ * t)‖₊ : ENNReal)) ≤ (F.card : ENNReal) * K := by
  classical
  unfold t1Norm at hf
  obtain ⟨r, hr, ht⟩ := finite_cost hf
  refine ⟨r, ht, ?_⟩
  obtain ⟨a, b, hab, rfl⟩ := hr
  intro F
  let U : ENNReal := ⨆ s : G, ∑' t : G, (‖a s t‖₊ : ENNReal)
  let V : ENNReal := ⨆ t : G, ∑' s : G, (‖b s t‖₊ : ENNReal)
  have row (s : G) : (∑ t ∈ F, (‖a s t‖₊ : ENNReal)) ≤ U :=
    (finite_subsum (fun t => (‖a s t‖₊ : ENNReal)) F).trans
      (le_iSup (fun x : G => ∑' y, (‖a x y‖₊ : ENNReal)) s)
  have col (t : G) : (∑ s ∈ F, (‖b s t‖₊ : ENNReal)) ≤ V :=
    (finite_subsum (fun s => (‖b s t‖₊ : ENNReal)) F).trans
      (le_iSup (fun y : G => ∑' x, (‖b x y‖₊ : ENNReal)) t)
  calc
    _ ≤ ∑ s ∈ F, ∑ t ∈ F, ((‖a s t‖₊ : ENNReal) + (‖b s t‖₊ : ENNReal)) := by
      refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => ?_
      rw [hab, ← ENNReal.coe_add]
      exact ENNReal.coe_le_coe.mpr (nnnorm_add_le _ _)
    _ = (∑ s ∈ F, ∑ t ∈ F, (‖a s t‖₊ : ENNReal)) +
        (∑ t ∈ F, ∑ s ∈ F, (‖b s t‖₊ : ENNReal)) := by
      simp only [Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm
    _ ≤ (∑ _s ∈ F, U) + (∑ _t ∈ F, V) :=
      add_le_add (Finset.sum_le_sum fun s _ => row s) (Finset.sum_le_sum fun t _ => col t)
    _ = (F.card : ENNReal) * (U + V) := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_add]

lemma high_level {G : Type} [Group G] (w : G → ENNReal)
    (ht : ∃ K : ENNReal, K < ⊤ ∧ ∀ F : Finset G,
      (∑ s ∈ F, ∑ t ∈ F, w (s⁻¹ * t)) ≤ (F.card : ENNReal) * K)
    (n : ℕ) :
    ∃ L : ENNReal, L < ⊤ ∧ ∀ F : Finset G,
      (∑ s ∈ F, ∑ t ∈ F,
        {g | 1 ≤ (n : ENNReal) * w g}.indicator (fun _ => (1 : ENNReal)) (s⁻¹ * t)) ≤
          (F.card : ENNReal) * L := by
  classical
  let S : Set G := {g | 1 ≤ (n : ENNReal) * w g}
  have hpoint (x : G) :
      S.indicator (fun _ => (1 : ENNReal)) x ≤ (n : ENNReal) * w x := by
    by_cases h : x ∈ S
    · have hp : 1 ≤ (n : ENNReal) * w x := h
      simpa only [Set.indicator, if_pos h] using hp
    · simp [Set.indicator, h]
  obtain ⟨K, hk, hb⟩ := ht
  refine ⟨(n : ENNReal) * K, ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top n)) hk, ?_⟩
  intro F
  calc
    _ ≤ ∑ s ∈ F, ∑ t ∈ F, (n : ENNReal) * w (s⁻¹ * t) :=
      Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => hpoint (s⁻¹ * t)
    _ = (n : ENNReal) * ∑ s ∈ F, ∑ t ∈ F, w (s⁻¹ * t) := by
      simp only [Finset.mul_sum]
    _ ≤ (n : ENNReal) * ((F.card : ENNReal) * K) :=
      mul_le_mul_of_nonneg_left (hb F) bot_le
    _ = (F.card : ENNReal) * ((n : ENNReal) * K) := mul_left_comm _ _ _

lemma finite_quadratic_witness {G : Type} (w : G → ENNReal)
    (h : (∑' x, w x ^ 2) = ⊤) (M : ENNReal) (hm : M < ⊤) :
    ∃ F : Finset G, M < ∑ x ∈ F, w x ^ 2 := by
  by_contra hn
  apply hm.not_ge
  rw [← h, ENNReal.tsum_eq_iSup_sum]
  exact iSup_le fun F => le_of_not_gt fun hF => hn ⟨F, hF⟩

lemma small_block {G : Type} (w : G → ENNReal)
    (hw : ∀ g, w g < ⊤) (hv : ∀ n : ℕ, {g | 1 ≤ (n : ENNReal) * w g}.Finite)
    (h : (∑' x, w x ^ 2) = ⊤) (n : ℕ) (D : Finset G) :
    ∃ B : Finset G, (∀ g ∈ B, g ∉ D ∧ (n : ENNReal) * w g < 1) ∧
      (n : ENNReal) < ∑ g ∈ B, w g ^ 2 := by
  classical
  let A := D ∪ (hv n).toFinset
  have hsum (T : Finset G) : (∑ g ∈ T, w g ^ 2) < ⊤ := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert g t hg ih =>
      rw [Finset.sum_insert hg, pow_two]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (hw g) (hw g), ih⟩
  have hn : (n : ENNReal) < ⊤ := lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top n)
  obtain ⟨F, hF⟩ := finite_quadratic_witness w h
    ((n : ENNReal) + ∑ g ∈ A, w g ^ 2) (ENNReal.add_lt_top.mpr ⟨hn, hsum A⟩)
  refine ⟨F \ A, ?_, ?_⟩
  · intro g hg
    have hga := (Finset.mem_sdiff.mp hg).2
    refine ⟨fun hd => hga (Finset.mem_union.mpr (Or.inl hd)), ?_⟩
    apply lt_of_not_ge
    intro he
    exact hga (Finset.mem_union.mpr (Or.inr ((hv n).mem_toFinset.mpr he)))
  · have hsub : F ⊆ (F \ A) ∪ A := by
      intro g hg
      by_cases ha : g ∈ A
      · exact Finset.mem_union.mpr (Or.inr ha)
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hg, ha⟩))
    have hd : Disjoint (F \ A) A :=
      Finset.disjoint_left.mpr fun _ hg => (Finset.mem_sdiff.mp hg).2
    apply lt_of_not_ge
    intro he
    apply hF.not_ge
    calc
      _ ≤ ∑ g ∈ (F \ A) ∪ A, w g ^ 2 := Finset.sum_le_sum_of_subset hsub
      _ = (∑ g ∈ F \ A, w g ^ 2) + ∑ g ∈ A, w g ^ 2 := Finset.sum_union hd
      _ ≤ _ := add_le_add he le_rfl

/- High quadratic mass in a block of small labels forces uniform expansion.
Here U is any finite set covering both F and all its B-translates. -/
set_option maxHeartbeats 500000 in
lemma block_expansion {G : Type} [Group G] (w : G → ENNReal)
    (K : ENNReal) (ht : ∀ F : Finset G,
      (∑ s ∈ F, ∑ t ∈ F, w (s⁻¹ * t)) ≤ (F.card : ENNReal) * K)
    (n : ℕ) (B : Finset G) (hsmall : ∀ g ∈ B, (n : ENNReal) * w g < 1)
    (hm : (n : ENNReal) < ∑ g ∈ B, w g ^ 2)
    (F U : Finset G) (hf : F ⊆ U) (hu : ∀ s ∈ F, ∀ g ∈ B, s * g ∈ U) :
    (F.card : ENNReal) * (n : ENNReal) ^ 2 ≤ (U.card : ENNReal) * K := by
  classical
  have hmass : (n : ENNReal) ^ 2 ≤ ∑ g ∈ B, w g := by
    calc
      (n : ENNReal) ^ 2 = (n : ENNReal) * n := pow_two _
      _ ≤ (n : ENNReal) * ∑ g ∈ B, w g ^ 2 := mul_le_mul_of_nonneg_left hm.le bot_le
      _ = ∑ g ∈ B, (n : ENNReal) * w g ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ g ∈ B, w g := by
        refine Finset.sum_le_sum fun g hg => ?_
        rw [pow_two, ← mul_assoc]
        have hl := mul_le_mul_of_nonneg_right (hsmall g hg).le (show 0 ≤ w g from bot_le)
        simpa only [one_mul] using hl
  have hrow (s : G) (hs : s ∈ F) : (n : ENNReal) ^ 2 ≤ ∑ t ∈ U, w (s⁻¹ * t) := by
    let e : G ↪ G := ⟨fun g => s * g, fun _ _ h => mul_left_cancel h⟩
    have hsub : B.map e ⊆ U := by
      intro t ht'
      obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp ht'
      exact hu s hs g hg
    calc
      _ ≤ ∑ g ∈ B, w g := hmass
      _ = ∑ t ∈ B.map e, w (s⁻¹ * t) := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun g _ => ?_
        change w g = w (s⁻¹ * (s * g))
        rw [inv_mul_cancel_left]
      _ ≤ _ := Finset.sum_le_sum_of_subset hsub
  calc
    _ = ∑ _s ∈ F, (n : ENNReal) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ s ∈ F, ∑ t ∈ U, w (s⁻¹ * t) := Finset.sum_le_sum hrow
    _ ≤ ∑ s ∈ U, ∑ t ∈ U, w (s⁻¹ * t) := Finset.sum_le_sum_of_subset hf
    _ ≤ _ := ht U

lemma kernel_bound {G : Type} (a : G → G → ℂ) (K : ENNReal)
    (h : ∀ s : G, ∀ B : Finset G, (∑ t ∈ B, (‖a s t‖₊ : ENNReal)) ≤ K) :
    (⨆ s : G, ∑' t : G, (‖a s t‖₊ : ENNReal)) ≤ K := by
  apply iSup_le
  intro s
  rw [ENNReal.tsum_eq_iSup_sum]
  exact iSup_le (h s)

set_option maxHeartbeats 600000 in
lemma from_edges (h2 : H2) {G : Type} [Group G] (S : Set G) (L : ENNReal)
    (hl : L < ⊤) (hS : ∀ F : Finset G,
      (∑ s ∈ F, ∑ t ∈ F, S.indicator (fun _ => (1 : ENNReal)) (s⁻¹ * t)) ≤
        (F.card : ENNReal) * L) :
    t1Norm G (S.indicator (fun _ => (1 : ℂ))) < ⊤ := by
  classical
  let E : G → G → Prop := fun s t => s⁻¹ * t ∈ S
  have hedge : ∀ F : Finset G,
      (∑ s ∈ F, ∑ t ∈ F, if E s t then (1 : ENNReal) else 0) ≤ (F.card : ENNReal) * L := by
    intro F
    refine le_trans (le_of_eq ?_) (hS F)
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    by_cases h : s⁻¹ * t ∈ S <;> simp [E, Set.indicator, h]
  obtain ⟨R, K, hk, hr, hc⟩ := h2 G E L hl hedge
  let a : G → G → ℂ := fun s t => if E s t ∧ R s t then 1 else 0
  let b : G → G → ℂ := fun s t => if E s t ∧ ¬ R s t then 1 else 0
  have hab (s t : G) :
      S.indicator (fun _ => (1 : ℂ)) (s⁻¹ * t) = a s t + b s t := by
    by_cases he : s⁻¹ * t ∈ S <;> by_cases hd : R s t <;>
      simp [a, b, E, Set.indicator, he, hd]
  have ha : (⨆ s : G, ∑' t : G, (‖a s t‖₊ : ENNReal)) ≤ K := by
    apply kernel_bound
    intro s B
    refine le_trans (le_of_eq ?_) (hr s B)
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases he : E s t <;> by_cases hd : R s t <;> simp [a, he, hd]
  have hb : (⨆ t : G, ∑' s : G, (‖b s t‖₊ : ENNReal)) ≤ K := by
    apply kernel_bound (fun t s => b s t)
    intro t A
    refine le_trans (le_of_eq ?_) (hc t A)
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases he : E s t <;> by_cases hd : R s t <;> simp [b, he, hd]
  unfold t1Norm
  refine lt_of_le_of_lt ?_ (ENNReal.add_lt_top.mpr ⟨hk, hk⟩)
  refine le_trans ?_ (add_le_add ha hb)
  apply sInf_le
  exact ⟨a, b, hab, rfl⟩

theorem main : H1 → H2 → OMA.R_mo_61091_R1.H2 := by
  classical
  intro h1 h2 G _ hg f ht hd
  let w : G → ENNReal := fun g => ‖f g‖₊
  have hb := square_test f ht
  by_cases hv : ∀ n : ℕ, {g | 1 ≤ (n : ENNReal) * w g}.Finite
  · have hw (g : G) : w g < ⊤ := by simp [w]
    obtain ⟨K, hk, htest⟩ := hb
    have extract := h1 G hg w hv K hk htest
    suffices h : ∃ S : Set G, S.Infinite ∧ ∃ L : ENNReal, L < ⊤ ∧ ∀ F : Finset G,
        (∑ s ∈ F, ∑ t ∈ F, S.indicator (fun _ => (1 : ENNReal)) (s⁻¹ * t)) ≤
          (F.card : ENNReal) * L by
      obtain ⟨S, hi, L, hl, hS⟩ := h
      exact ⟨S, hi, from_edges h2 S L hl hS⟩
    apply extract
    intro n D
    obtain ⟨B, hs, hm⟩ := small_block w hw hv hd n D
    exact ⟨B, hs, hm, block_expansion w K htest n B (fun g hg' => (hs g hg').2) hm⟩
  · obtain ⟨n, hn⟩ := not_forall.mp hv
    obtain ⟨L, hl, hS⟩ := high_level w hb n
    exact ⟨{g | 1 ≤ (n : ENNReal) * w g}, hn, from_edges h2 _ L hl hS⟩

end OMA.R_mo_61091_R1_H2_R1
