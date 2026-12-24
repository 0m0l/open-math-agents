import OMAStatements.S_mo_254269
import Mathlib

namespace OMA.P_mo_254269

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N)

/-- The linear automorphism of the weight space given by a word in reflections. -/
noncomputable def act (L : List ι) : M ≃ₗ[ℝ] M := (L.map P.reflection).prod

/-- The permutation of the index set given by a word in reflections. -/
noncomputable def perm (L : List ι) : Equiv.Perm ι := (L.map P.reflectionPerm).prod

lemma act_nil : act P ([] : List ι) = 1 := by simp [act]

lemma act_cons (j : ι) (L : List ι) : act P (j :: L) = P.reflection j * act P L := by
  simp [act]

lemma act_append (L₁ L₂ : List ι) : act P (L₁ ++ L₂) = act P L₁ * act P L₂ := by
  simp [act]

lemma perm_nil : perm P ([] : List ι) = 1 := by simp [perm]

lemma perm_cons (j : ι) (L : List ι) : perm P (j :: L) = P.reflectionPerm j * perm P L := by
  simp [perm]

lemma refl_mul_self (j : ι) : P.reflection j * P.reflection j = 1 := by
  ext x; simp

lemma root_perm (L : List ι) (k : ι) : P.root (perm P L k) = act P L (P.root k) := by
  induction L with
  | nil => simp [act_nil, perm_nil]
  | cons j L ih => simp [act_cons, perm_cons, ih]

/-- Conjugating a reflection by a word gives the reflection in the image root. -/
lemma conj (L : List ι) (k : ι) :
    P.reflection (perm P L k) * act P L = act P L * P.reflection k := by
  induction L with
  | nil => simp [act_nil, perm_nil]
  | cons j L ih =>
    rw [perm_cons, act_cons, Equiv.Perm.mul_apply, P.reflection_reflectionPerm]
    calc P.reflection j * P.reflection (perm P L k) * P.reflection j * (P.reflection j * act P L)
        = P.reflection j * P.reflection (perm P L k) * (P.reflection j * P.reflection j)
            * act P L := by simp only [mul_assoc]
      _ = P.reflection j * (P.reflection (perm P L k) * act P L) := by
          rw [refl_mul_self, mul_one, mul_assoc]
      _ = P.reflection j * act P L * P.reflection k := by rw [ih, mul_assoc]

/-- The cone of non-negative combinations of the simple roots. -/
def Cone (b : P.Base) (v : M) : Prop :=
  ∃ c : ι → ℝ, (∀ j, 0 ≤ c j) ∧ v = ∑ j ∈ b.support, c j • P.root j

lemma cone_zero (b : P.Base) : Cone P b 0 := ⟨0, fun _ => le_rfl, by simp⟩

lemma cone_add (b : P.Base) {u v : M} (hu : Cone P b u) (hv : Cone P b v) :
    Cone P b (u + v) := by
  obtain ⟨c, hc, rfl⟩ := hu
  obtain ⟨d, hd, rfl⟩ := hv
  exact ⟨c + d, fun j => add_nonneg (hc j) (hd j), by
    simp [add_smul, Finset.sum_add_distrib]⟩

lemma cone_smul (b : P.Base) {t : ℝ} (ht : 0 ≤ t) {v : M} (hv : Cone P b v) :
    Cone P b (t • v) := by
  obtain ⟨c, hc, rfl⟩ := hv
  exact ⟨fun j => t * c j, fun j => mul_nonneg ht (hc j), by
    simp [Finset.smul_sum, mul_smul]⟩

lemma cone_root (b : P.Base) {k : ι} (hk : b.IsPos k) : Cone P b (P.root k) := by
  obtain ⟨f, -, h | h⟩ := b.exists_root_eq_sum_nat_or_neg k
  · exact ⟨fun j => (f j : ℝ), fun j => Nat.cast_nonneg _, by
      rw [h]; simp [Nat.cast_smul_eq_nsmul]⟩
  · exfalso
    have h' : P.root k = ∑ j ∈ b.support, (-(f j : ℤ)) • P.root j := by
      rw [h]; simp [Finset.sum_neg_distrib]
    have hh := RootPairing.Base.height_eq_sum (f := fun j => -(f j : ℤ)) h'
    rw [RootPairing.Base.isPos_iff, hh] at hk
    have : ∑ j ∈ b.support, (-(f j : ℤ)) ≤ 0 :=
      Finset.sum_nonpos fun j _ => by simp
    omega

section Reduced

variable [Finite ι] [P.IsCrystallographic] [P.IsReduced] (b : P.Base)

/-- Exchange: if a word of simple reflections sends the simple root `i` to a non-positive root,
then the word followed by the reflection in `i` equals a word that is shorter by one. -/
lemma exchange (L : List ι) (hL : ∀ j ∈ L, j ∈ b.support) (i : ι) (hi : i ∈ b.support)
    (hneg : ¬ b.IsPos (perm P L i)) :
    ∃ L' : List ι, (∀ j ∈ L', j ∈ b.support) ∧ L'.length + 1 = L.length ∧
      act P L' = act P L * P.reflection i := by
  induction L with
  | nil =>
    exact absurd (by simpa [perm_nil] using RootPairing.Base.isPos_of_mem_support hi) hneg
  | cons j L ih =>
    have hj : j ∈ b.support := hL j (by simp)
    have hL0 : ∀ k ∈ L, k ∈ b.support := fun k hk => hL k (by simp [hk])
    by_cases h : b.IsPos (perm P L i)
    · have hji : perm P L i = j := by
        by_contra hne
        exact hneg (by simpa [perm_cons] using h.reflectionPerm hj hne)
      refine ⟨L, hL0, by simp, ?_⟩
      have hc := conj P L i
      rw [hji] at hc
      rw [act_cons, mul_assoc, ← hc, ← mul_assoc, refl_mul_self, one_mul]
    · obtain ⟨L', hL', hlen, hact⟩ := ih hL0 h
      refine ⟨j :: L', ?_, by simp [hlen], ?_⟩
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk
        · exact hj
        · exact hL' k hk
      · rw [act_cons, act_cons, hact, mul_assoc]

/-- For a dominant weight, the difference with its image under a word of simple reflections is
a non-negative combination of simple roots. -/
lemma dominant_sub_act (lam : M)
    (hdom : ∀ j ∈ b.support, 0 ≤ P.toLinearMap lam (P.coroot j)) :
    ∀ n : ℕ, ∀ L : List ι, L.length = n → (∀ j ∈ L, j ∈ b.support) →
      Cone P b (lam - act P L lam) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro L hLn hL
    rcases L.eq_nil_or_concat with rfl | ⟨L0, i, hLeq⟩
    on_goal 2 => rw [List.concat_eq_append] at hLeq; subst hLeq
    · simpa [act_nil] using cone_zero P b
    · have hi : i ∈ b.support := hL i (by simp)
      have hL0 : ∀ k ∈ L0, k ∈ b.support := fun k hk => hL k (by simp [hk])
      have hlen : L0.length + 1 = n := by simpa using hLn
      by_cases hp : b.IsPos (perm P L0 i)
      · have key : lam - act P (L0 ++ [i]) lam =
            (lam - act P L0 lam) + P.toLinearMap lam (P.coroot i) • P.root (perm P L0 i) := by
          rw [act_append, root_perm]
          simp only [act_cons, act_nil, mul_one, LinearEquiv.mul_apply, reflection_apply,
            LinearMap.flip_apply, map_sub, map_smul]
          abel
        rw [key]
        exact cone_add P b (ih L0.length (by omega) L0 rfl hL0)
          (cone_smul P b (hdom i hi) (cone_root P b hp))
      · obtain ⟨L', hL', hlen', hact⟩ := exchange P b L0 hL0 i hi hp
        have : act P (L0 ++ [i]) = act P L' := by
          rw [act_append, hact]; simp [act_cons, act_nil]
        rw [this]
        exact ih L'.length (by omega) L' rfl hL'

/-- Every reflection is a word in simple reflections. -/
lemma reflection_eq_act (k : ι) :
    ∃ L : List ι, (∀ j ∈ L, j ∈ b.support) ∧ P.reflection k = act P L := by
  refine b.induction_reflect k (p := fun k => ∃ L : List ι, (∀ j ∈ L, j ∈ b.support) ∧
    P.reflection k = act P L) ?_ ?_ ?_
  · rintro i ⟨L, hL, h⟩
    refine ⟨L, hL, ?_⟩
    rw [P.reflection_reflectionPerm, refl_mul_self, one_mul, h]
  · intro i hi
    exact ⟨[i], by simpa using hi, by simp [act_cons, act_nil]⟩
  · rintro i j ⟨L, hL, h⟩ hj
    refine ⟨j :: (L ++ [j]), ?_, ?_⟩
    · intro k hk
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | hk | rfl
      · exact hj
      · exact hL k hk
      · exact hj
    · rw [P.reflection_reflectionPerm, act_cons, act_append, act_cons, act_nil, h, mul_one,
        mul_assoc]

/-- Every element of the Weyl group acts on the weight space as a word in simple reflections. -/
lemma weyl_eq_act (g : P.Aut) (hg : g ∈ P.weylGroup) :
    ∃ L : List ι, (∀ j ∈ L, j ∈ b.support) ∧ ∀ m : M, g • m = act P L m := by
  induction hg using RootPairing.weylGroup.induction with
  | mem i =>
    obtain ⟨L, hL, h⟩ := reflection_eq_act P b i
    exact ⟨L, hL, fun m => by rw [← h]; rfl⟩
  | one => exact ⟨[], by simp, fun m => by simp [act_nil]⟩
  | mul x y hx hy ihx ihy =>
    obtain ⟨L₁, hL₁, h₁⟩ := ihx
    obtain ⟨L₂, hL₂, h₂⟩ := ihy
    refine ⟨L₁ ++ L₂, ?_, fun m => ?_⟩
    · intro k hk
      rcases List.mem_append.mp hk with hk | hk
      · exact hL₁ k hk
      · exact hL₂ k hk
    · rw [mul_smul, h₂, h₁, act_append]; rfl

end Reduced

end OMA.P_mo_254269

theorem OMA.solution : type_of% @OMA.S_mo_254269.main := by
  intro ι M N _ _ _ _ _ P _ _ _ b i ϖ hi h1 h0 w
  obtain ⟨L, hL, hw⟩ := OMA.P_mo_254269.weyl_eq_act P b w.1 w.2
  have hdom : ∀ j ∈ b.support, 0 ≤ P.toLinearMap ϖ (P.coroot j) := by
    intro j hj
    by_cases hji : j = i
    · rw [hji, h1]; exact zero_le_one
    · rw [h0 j hj hji]
  have hw' : w • ϖ = OMA.P_mo_254269.act P L ϖ := hw ϖ
  rw [hw']
  exact OMA.P_mo_254269.dominant_sub_act P b ϖ hdom L.length L rfl hL
