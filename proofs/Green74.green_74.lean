import FormalConjectures.GreensOpenProblems.«74»
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.Nat.Log

/-! An exact inclusion-exclusion formula for the extremal size. -/

open scoped BigOperators Pointwise Matrix

namespace OMA

abbrev Point (d : ℕ) := Fin d → ℕ

def grid (d N : ℕ) : Finset (Point d) :=
  Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc 1 N)

def diffs {d : ℕ} (p : Fin 3 → Point d × Point d) : Matrix (Fin d) (Fin 3) ℤ :=
  Matrix.of fun i j ↦ ((p j).1 i : ℤ) - ((p j).2 i : ℤ)

def flat {d : ℕ} (S : Finset (Point d)) : Prop :=
  ∀ p ∈ Fintype.piFinset (fun _ : Fin 3 ↦ S ×ˢ S),
    ((diffs p).transpose * diffs p).det = 0

instance {d : ℕ} (S : Finset (Point d)) : Decidable (flat S) := by
  unfold flat
  infer_instance

def forbidden {d : ℕ} (G : Finset (Point d)) : Finset (Finset (Point d)) :=
  (G.powersetCard 5).filter flat

def sieve {α : Type} [DecidableEq α] (G : Finset α) (E : Finset (Finset α)) (b : ℕ) : ℤ :=
  ∑ T ∈ E.powerset, let k := (T.biUnion id).card
    (-1 : ℤ) ^ T.card * (b : ℤ) ^ k * (1 + (b : ℤ)) ^ (G.card - k)

lemma gram_zero_iff {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) : (M.transpose * M).det = 0 ↔ ¬ LinearIndependent ℝ M.col := by
  classical
  rw [← Matrix.exists_mulVec_eq_zero_iff, ← Matrix.mulVec_injective_iff]
  constructor
  · rintro ⟨v, hv, hz⟩ hi
    rw [← Matrix.mulVec_mulVec] at hz
    have hp : M.mulVec v ⬝ᵥ M.mulVec v = 0 := by
      rw [← Matrix.dotProduct_transpose_mulVec M v (M.mulVec v), hz, dotProduct_zero]
    exact hv (hi (by simpa using dotProduct_self_eq_zero.mp hp))
  · intro h
    have hex : ∃ x y, M.mulVec x = M.mulVec y ∧ x ≠ y := by
      simpa [Function.Injective] using h
    obtain ⟨x, y, hxy, hne⟩ := hex
    refine ⟨x - y, sub_ne_zero.mpr hne, ?_⟩
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, hxy, sub_self, Matrix.mulVec_zero]

lemma gram_diffs {d : ℕ} (p : Fin 3 → Point d × Point d) :
    ((diffs p).transpose * diffs p).det = 0 ↔
    ¬ LinearIndependent ℝ (fun j ↦ Green74.embed (p j).1 - Green74.embed (p j).2) := by
  let M := (diffs p).map (Int.castRingHom ℝ)
  have he : M.col = (fun j ↦ Green74.embed (p j).1 - Green74.embed (p j).2) := by
    funext j i
    simp [M, diffs, Matrix.col, Green74.embed]
  rw [← he, ← gram_zero_iff]
  have hc : (((diffs p).transpose * diffs p).det : ℝ) = (M.transpose * M).det := by
    change Int.castRingHom ℝ _ = _
    rw [RingHom.map_det]
    change (((diffs p).transpose * diffs p).map (Int.castRingHom ℝ)).det = _
    rw [Matrix.map_mul] <;> rfl
  rw [← hc]
  exact_mod_cast Iff.rfl

lemma flat_iff {d : ℕ} (S : Finset (Point d)) :
    flat S ↔ Coplanar ℝ (Green74.embed '' (S : Set (Point d))) := by
  classical
  let s := Green74.embed '' (S : Set (Point d))
  change flat S ↔ Coplanar ℝ s
  rw [coplanar_iff_finrank_le_two]
  let D := s -ᵥ s
  change flat S ↔ Module.finrank ℝ (Submodule.span ℝ D) ≤ 2
  constructor
  · intro hf
    by_contra! hdim
    obtain ⟨f, hfD, -, hlin⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ D
    let e : Fin 3 → Fin (Module.finrank ℝ (Submodule.span ℝ D)) :=
      fun i ↦ ⟨i, lt_of_lt_of_le i.isLt hdim⟩
    have he : Function.Injective e := fun _ _ hij ↦ Fin.ext (congrArg (fun k ↦ k.val) hij)
    have hpair (j : Fin 3) : ∃ a b, a ∈ S ∧ b ∈ S ∧
        Green74.embed a - Green74.embed b = f (e j) := by
      rcases Set.mem_vsub.mp (hfD (e j)) with ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩
      exact ⟨a, b, ha, hb, hab⟩
    choose a b ha hb hab using hpair
    let p : Fin 3 → Point d × Point d := fun j ↦ (a j, b j)
    have hp : p ∈ Fintype.piFinset (fun _ : Fin 3 ↦ S ×ˢ S) := by
      simp [p, Fintype.mem_piFinset, ha, hb]
    exact (gram_diffs p).mp (hf p hp) (by simpa [p, hab, Function.comp_def] using hlin.comp e he)
  · intro hdim p hp
    apply (gram_diffs p).mpr
    intro hi
    let q : Fin 3 → (Submodule.span ℝ D) := fun j ↦
      ⟨Green74.embed (p j).1 - Green74.embed (p j).2, Submodule.subset_span (by
        have hj := Fintype.mem_piFinset.mp hp j
        rw [Finset.mem_product] at hj
        exact Set.mem_vsub.mpr ⟨_, ⟨_, hj.1, rfl⟩, _, ⟨_, hj.2, rfl⟩, rfl⟩)⟩
    have hq : LinearIndependent ℝ q := hi.of_comp (Submodule.span ℝ D).subtype
    have hc := hq.fintype_card_le_finrank
    simp at hc
    omega

lemma prod_indicator {α : Type} (G : Finset α) (P : α → Prop) [DecidablePred P] :
    (∏ x ∈ G, if P x then (1 : ℤ) else 0) = if ∀ x ∈ G, P x then 1 else 0 := by
  classical
  by_cases h : ∀ x ∈ G, P x
  · rw [if_pos h]
    exact Finset.prod_eq_one (fun x hx ↦ if_pos (h x hx))
  · rw [if_neg h]
    push Not at h
    obtain ⟨x, hx, hPx⟩ := h
    exact Finset.prod_eq_zero hx (if_neg hPx)

lemma weighted_supersets {α : Type} [DecidableEq α] (G U : Finset α) (hU : U ⊆ G) (b : ℤ) :
    b ^ U.card * (1 + b) ^ (G.card - U.card) =
      ∑ A ∈ G.powerset, if U ⊆ A then b ^ A.card else 0 := by
  let g : α → ℤ := fun x ↦ if x ∈ U then 0 else 1
  have hp := Finset.prod_add (fun _ : α ↦ b) g G
  have hleft : (∏ x ∈ G, (b + g x)) = b ^ U.card * (1 + b) ^ (G.card - U.card) := by
    have hfilter : G.filter (fun x ↦ x ∈ U) = U := by
      ext x
      exact Finset.mem_filter.trans ⟨fun hx ↦ hx.2, fun hx ↦ ⟨hU hx, hx⟩⟩
    have hpos : (∏ x ∈ G.filter (fun x ↦ x ∈ U), (b + g x)) = b ^ U.card := by
      rw [hfilter]
      calc
        _ = ∏ _x ∈ U, b := Finset.prod_congr rfl (by intro x hx; simp [g, hx])
        _ = _ := by simp
    have hneg : (∏ x ∈ G.filter (fun x ↦ x ∉ U), (b + g x)) = (1 + b) ^ (G.card - U.card) := by
      have hfilter' : G.filter (fun x ↦ x ∉ U) = G \ U := by ext x; simp
      rw [hfilter']
      calc
        _ = ∏ _x ∈ G \ U, (1 + b) := Finset.prod_congr rfl (by
          intro x hx
          simp [g, (Finset.mem_sdiff.mp hx).2, add_comm])
        _ = _ := by simp [Finset.card_sdiff_of_subset hU]
    rw [← Finset.prod_filter_mul_prod_filter_not G (fun x ↦ x ∈ U) (fun x ↦ b + g x), hpos, hneg]
  rw [← hleft, hp]
  refine Finset.sum_congr rfl (fun A _ ↦ ?_)
  have hprod : (∏ x ∈ G \ A, g x) = if U ⊆ A then 1 else 0 := by
    by_cases h : U ⊆ A
    · rw [if_pos h]
      refine Finset.prod_eq_one (fun x hx ↦ ?_)
      exact if_neg (fun hu ↦ (Finset.mem_sdiff.mp hx).2 (h hu))
    · rw [if_neg h]
      have hex : ∃ x ∈ U, x ∉ A := by simpa [Finset.subset_iff] using h
      obtain ⟨x, hx, hxa⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hU hx, hxa⟩) (if_pos hx)
  simp [hprod, mul_ite]

lemma alternating {α : Type} [DecidableEq α] (E : Finset (Finset α)) (A : Finset α) :
    (∑ T ∈ E.powerset, if T.biUnion id ⊆ A then (-1 : ℤ) ^ T.card else 0) =
      if ∀ e ∈ E, ¬ e ⊆ A then 1 else 0 := by
  let g : Finset α → ℤ := fun e ↦ if e ⊆ A then 1 else 0
  have hp := Finset.prod_sub (fun _ : Finset α ↦ (1 : ℤ)) g E
  have hleft : (∏ e ∈ E, (1 - g e)) = if ∀ e ∈ E, ¬ e ⊆ A then 1 else 0 := by
    rw [← prod_indicator E (fun e ↦ ¬ e ⊆ A)]
    refine Finset.prod_congr rfl (fun e _ ↦ ?_)
    by_cases he : e ⊆ A <;> simp [g, he]
  rw [← hleft, hp]
  refine Finset.sum_congr rfl (fun T _ ↦ ?_)
  have hprod : (∏ e ∈ T, g e) = if T.biUnion id ⊆ A then 1 else 0 := by
    rw [show (∏ e ∈ T, g e) = _ from prod_indicator T (fun e ↦ e ⊆ A)]
    have hh : T.biUnion id ⊆ A ↔ ∀ e ∈ T, e ⊆ A := Finset.biUnion_subset_iff_forall_subset
    by_cases ht : T.biUnion id ⊆ A
    · rw [if_pos ht, if_pos (hh.mp ht)]
    · rw [if_neg ht, if_neg (mt hh.mpr ht)]
  simp [hprod, mul_ite]

lemma sieve_eq {α : Type} [DecidableEq α] (G : Finset α) (E : Finset (Finset α))
    (hE : ∀ e ∈ E, e ⊆ G) (b : ℕ) :
    sieve G E b = ↑(∑ A ∈ G.powerset.filter (fun A ↦ ∀ e ∈ E, ¬ e ⊆ A), b ^ A.card) := by
  calc
    sieve G E b = ∑ T ∈ E.powerset, ∑ A ∈ G.powerset,
        (if T.biUnion id ⊆ A then (-1 : ℤ) ^ T.card else 0) * (b : ℤ) ^ A.card := by
      unfold sieve
      refine Finset.sum_congr rfl (fun T hT ↦ ?_)
      have hU : T.biUnion id ⊆ G := Finset.biUnion_subset_iff_forall_subset.mpr
        (fun e he ↦ hE e (Finset.mem_powerset.mp hT he))
      rw [mul_assoc, weighted_supersets G _ hU, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun A _ ↦ by split_ifs <;> simp)
    _ = ∑ A ∈ G.powerset, (if ∀ e ∈ E, ¬ e ⊆ A then (1 : ℤ) else 0) * (b : ℤ) ^ A.card := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun A _ ↦ ?_)
      rw [← Finset.sum_mul, alternating]
    _ = _ := by
      simp only [Nat.cast_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl (fun A _ ↦ by split_ifs <;> simp)

lemma good_iff {d : ℕ} {G A : Finset (Point d)} (hA : A ⊆ G) :
    (∀ e ∈ forbidden G, ¬ e ⊆ A) ↔ Green74.NoFiveCoplanar A := by
  constructor
  · intro h S hS hcard hc
    exact h S (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hS.trans hA, hcard⟩,
      (flat_iff S).mpr hc⟩) hS
  · intro h e he hea
    obtain ⟨he₁, he₂⟩ := Finset.mem_filter.mp he
    exact h e hea (Finset.mem_powersetCard.mp he₁).2 ((flat_iff e).mp he₂)

end OMA

/-- Evaluate the inclusion-exclusion sum in a base larger than the total
number of subsets, then read off its leading exponent. -/
def OMA.answer : ℕ → ℕ → ℕ := fun d N ↦
  let G := OMA.grid d N
  let b := 2 ^ G.card + 1
  Nat.log b (OMA.sieve G (OMA.forbidden G) b).toNat

open OMA

theorem OMA.solution : Green74.green_74.answer = OMA.answer → type_of% @Green74.green_74 := by
  intro h
  rw [h]
  intro d N
  let G := grid d N
  let E := forbidden G
  let b : ℕ := 2 ^ G.card + 1
  let F := G.powerset.filter (fun A ↦ ∀ e ∈ E, ¬ e ⊆ A)
  let s : Set ℕ := {m | ∃ A ⊆ G, A.card = m ∧ Green74.NoFiveCoplanar A}
  change sSup s = Nat.log b (sieve G E b).toNat
  have hEs : ∀ e ∈ E, e ⊆ G := fun e he ↦
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).1
  rw [sieve_eq G E hEs, Int.toNat_natCast]
  change sSup s = Nat.log b (∑ A ∈ F, b ^ A.card)
  have hne : s.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, rfl, ?_⟩
    intro S hS hc
    rw [Finset.subset_empty.mp hS] at hc
    simp at hc
  have hbdd : BddAbove s := ⟨G.card, by
    rintro _ ⟨A, hA, rfl, _⟩
    exact Finset.card_le_card hA⟩
  have hmem : ∀ A, A ∈ F ↔ A ⊆ G ∧ Green74.NoFiveCoplanar A := by
    intro A
    simp only [F, Finset.mem_filter, Finset.mem_powerset]
    exact and_congr_right (fun ha ↦ good_iff ha)
  obtain ⟨A, hA, hcard, hgood⟩ := Nat.sSup_mem hne hbdd
  have hAF := (hmem A).mpr ⟨hA, hgood⟩
  have hlo : b ^ sSup s ≤ ∑ A ∈ F, b ^ A.card := by
    rw [← hcard]
    exact Finset.single_le_sum (f := fun A ↦ b ^ A.card) (fun _ _ ↦ Nat.zero_le _) hAF
  have hb : 0 < b := by simp [b]
  have hu : (∑ A ∈ F, b ^ A.card) ≤ F.card * b ^ sSup s := by
    calc
      _ ≤ ∑ _A ∈ F, b ^ sSup s := Finset.sum_le_sum (fun A hAF' ↦ by
        obtain ⟨hAG, hgoodA⟩ := (hmem A).mp hAF'
        exact Nat.pow_le_pow_right hb (le_csSup hbdd ⟨A, hAG, rfl, hgoodA⟩))
      _ = _ := by simp
  have hF : F.card < b := by
    have hle := Finset.card_le_card (Finset.filter_subset (fun A ↦ ∀ e ∈ E, ¬ e ⊆ A) G.powerset)
    rw [Finset.card_powerset] at hle
    exact Nat.lt_succ_of_le hle
  refine (Nat.log_eq_of_pow_le_of_lt_pow hlo ?_).symm
  rw [pow_succ, mul_comm]
  exact hu.trans_lt (Nat.mul_lt_mul_of_pos_right hF (pow_pos hb _))