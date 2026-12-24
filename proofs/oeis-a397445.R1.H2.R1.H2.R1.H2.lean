import OMAReductions.R_oeis_a397445_R1_H2_R1_H2_R1
import Mathlib
open OMA.S_oeis_a397445

/-! Block and subset evaluation of Krawtchouk permanents. -/
namespace KrawFinite

-- Ryser's formula and its supporting lemmas.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/proofs/mo-404768.lean#L288-L495 (via LTS Wiki)
section
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {R : Type*} [CommRing R]

/- Supersets of `T` inside `univ` are in bijection with subsets of `Tᶜ`, via `U ↦ T ∪ U`. -/
theorem superset_filter_eq_image (T : Finset α) :
    (Finset.univ : Finset α).powerset.filter (fun S => T ⊆ S)
      = Tᶜ.powerset.image (fun U => T ∪ U) := by
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image, Finset.subset_univ,
    true_and]
  constructor
  · intro hTS
    refine ⟨S \ T, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_sdiff] at hx
      simpa using hx.2
    · ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro (h | h)
        · exact hTS h
        · exact h.1
      · intro hx
        by_cases hT : x ∈ T
        · exact Or.inl hT
        · exact Or.inr ⟨hx, hT⟩
  · rintro ⟨U, -, rfl⟩
    exact Finset.subset_union_left

/- Mathlib's `sum_powerset_neg_one_pow_card` is stated over `ℤ` only. This is the same identity
over an arbitrary commutative ring, via `Finset.prod_add` with `f = -1`, `g = 1`. -/
omit [Fintype α] in
theorem sum_powerset_neg_one_pow_card_ring (s : Finset α) :
    ∑ U ∈ s.powerset, (-1 : R) ^ U.card = if s = ∅ then 1 else 0 := by
  classical
  have h := Finset.prod_add (fun _ : α => (-1 : R)) (fun _ : α => (1 : R)) s
  simp only [Finset.prod_const, mul_one, neg_add_cancel, one_pow] at h
  rw [← h]
  by_cases hs : s = ∅
  · simp [hs]
  · rw [if_neg hs]
    have hc : s.card ≠ 0 := by simpa [Finset.card_eq_zero] using hs
    exact zero_pow hc

/- **The combinatorial core of Ryser.** The alternating sum over all supersets of `T` vanishes
unless `T` is everything. This is where inclusion–exclusion does its work; every other step of Ryser
is bookkeeping. -/
theorem alternating_sum_superset (T : Finset α) :
    ∑ S ∈ (Finset.univ : Finset α).powerset.filter (fun S => T ⊆ S), (-1 : R) ^ S.card
      = if T = Finset.univ then (-1 : R) ^ Fintype.card α else 0 := by
  classical
  rw [superset_filter_eq_image T]
  rw [Finset.sum_image]
  · have hcard : ∀ U ∈ Tᶜ.powerset, (T ∪ U).card = T.card + U.card := by
      intro U hU
      rw [Finset.mem_powerset] at hU
      refine Finset.card_union_of_disjoint ?_
      refine Finset.disjoint_left.mpr fun x hxT hxU => ?_
      have := hU hxU
      simp only [Finset.mem_compl] at this
      exact this hxT
    have hrw : ∑ U ∈ Tᶜ.powerset, (-1 : R) ^ (T ∪ U).card
        = ∑ U ∈ Tᶜ.powerset, (-1 : R) ^ T.card * (-1 : R) ^ U.card := by
      refine Finset.sum_congr rfl fun U hU => ?_
      rw [hcard U hU, pow_add]
    rw [hrw, ← Finset.mul_sum, sum_powerset_neg_one_pow_card_ring]
    by_cases hT : T = Finset.univ
    · subst hT
      simp [Finset.card_univ]
    · rw [if_neg hT]
      have hne : Tᶜ ≠ ∅ := by
        intro h
        exact hT (by simpa using congrArg (fun s : Finset α => sᶜ) h)
      rw [if_neg hne, mul_zero]
  · intro U hU V hV huv
    have huv' : T ∪ U = T ∪ V := huv
    rw [Finset.mem_coe, Finset.mem_powerset] at hU hV
    have hdU : Disjoint T U := Finset.disjoint_left.mpr fun x hxT hxU => by
      have := hU hxU; simp only [Finset.mem_compl] at this; exact this hxT
    have hdV : Disjoint T V := Finset.disjoint_left.mpr fun x hxT hxV => by
      have := hV hxV; simp only [Finset.mem_compl] at this; exact this hxT
    ext x
    constructor
    · intro hx
      have hxu : x ∈ T ∪ U := Finset.mem_union_right _ hx
      rw [huv'] at hxu
      rcases Finset.mem_union.mp hxu with h | h
      · exact absurd hx (Finset.disjoint_left.mp hdU h)
      · exact h
    · intro hx
      have hxv : x ∈ T ∪ V := Finset.mem_union_right _ hx
      rw [← huv'] at hxv
      rcases Finset.mem_union.mp hxv with h | h
      · exact absurd hx (Finset.disjoint_left.mp hdV h)
      · exact h

/-! ## The assembly: from the alternating sum to a sum over surjections

Expand `∏_i ∑_{j∈S} A i j` over `Fintype.piFinset`, swap the two summations, and apply the core
lemma with `T = image f`. Every non-surjective `f` is annihilated. -/

/- `piFinset (fun _ => S)` is the slice of all functions landing in `S`. -/
theorem piFinset_const_eq_filter (S : Finset α) :
    Fintype.piFinset (fun _ : α => S)
      = (Fintype.piFinset (fun _ : α => (Finset.univ : Finset α))).filter
          (fun f => ∀ i, f i ∈ S) := by
  ext f
  simp [Fintype.mem_piFinset, Finset.mem_filter]

/- Landing in `S` is the same as having image inside `S`. -/
theorem forall_mem_iff_image_subset (f : α → α) (S : Finset α) :
    (∀ i, f i ∈ S) ↔ Finset.image f Finset.univ ⊆ S := by
  constructor
  · intro h x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact h i
  · intro h i
    exact h (Finset.mem_image_of_mem f (Finset.mem_univ i))

/- **Ryser, surjection form.** The alternating subset sum collapses onto the surjective `f`. -/
theorem ryser_surjective_form (A : α → α → R) :
    ∑ S ∈ (Finset.univ : Finset α).powerset, (-1 : R) ^ S.card * ∏ i, ∑ j ∈ S, A i j
      = ∑ f ∈ (Fintype.piFinset (fun _ : α => (Finset.univ : Finset α))).filter
            (fun f => Finset.image f Finset.univ = Finset.univ),
          (-1 : R) ^ Fintype.card α * ∏ i, A i (f i) := by
  classical
  -- expand each product of sums over the pi-finset, as a filtered sum over ALL functions
  have hexp : ∀ S : Finset α, (∏ i, ∑ j ∈ S, A i j)
      = ∑ f ∈ (Fintype.piFinset (fun _ : α => (Finset.univ : Finset α))),
          if ∀ i, f i ∈ S then ∏ i, A i (f i) else 0 := by
    intro S
    rw [← Finset.sum_prod_piFinset S A, piFinset_const_eq_filter S, Finset.sum_filter]
  simp only [hexp, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun f _ => ?_
  -- inner sum over S, with the indicator, is the alternating superset sum
  have hind : ∀ S ∈ (Finset.univ : Finset α).powerset,
      (if ∀ i, f i ∈ S then (-1 : R) ^ S.card * ∏ i, A i (f i) else 0)
        = (if Finset.image f Finset.univ ⊆ S then (-1 : R) ^ S.card * ∏ i, A i (f i) else 0) := by
    intro S _
    by_cases h : ∀ i, f i ∈ S
    · rw [if_pos h, if_pos ((forall_mem_iff_image_subset f S).mp h)]
    · rw [if_neg h, if_neg (fun hc => h ((forall_mem_iff_image_subset f S).mpr hc))]
  rw [Finset.sum_congr rfl hind, ← Finset.sum_filter, ← Finset.sum_mul,
    alternating_sum_superset (R := R) (Finset.image f Finset.univ)]
  by_cases hs : Finset.image f Finset.univ = Finset.univ
  · rw [if_pos hs, if_pos hs]
  · rw [if_neg hs, if_neg hs, zero_mul]

/-! ## From surjections to permutations, and Ryser's formula

On a finite type a surjective self-map is bijective, so the surjective `f` are exactly the
coercions of permutations. That converts the surjection form into the classical statement. -/

theorem surjective_of_image_univ {f : α → α}
    (h : Finset.image f Finset.univ = Finset.univ) : Function.Surjective f := by
  intro b
  have hb : b ∈ Finset.image f Finset.univ := by rw [h]; exact Finset.mem_univ b
  obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hb
  exact ⟨a, ha⟩

theorem image_univ_of_surjective {f : α → α} (h : Function.Surjective f) :
    Finset.image f Finset.univ = Finset.univ := by
  refine Finset.eq_univ_of_forall fun b => ?_
  obtain ⟨a, ha⟩ := h b
  exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩

/- The surjective self-maps are exactly the underlying functions of permutations.

This is the finite pigeonhole step: on a `Fintype`, surjective self-maps are bijective, so the
filter on the left is literally the image of `Equiv.Perm α`. -/
theorem filter_surj_eq_image_perm :
    (Fintype.piFinset (fun _ : α => (Finset.univ : Finset α))).filter
        (fun f => Finset.image f Finset.univ = Finset.univ)
      = (Finset.univ : Finset (Equiv.Perm α)).image (fun σ : Equiv.Perm α => (σ : α → α)) := by
  classical
  ext f
  constructor
  · intro hf
    rw [Finset.mem_filter] at hf
    have hsurj : Function.Surjective f := surjective_of_image_univ hf.2
    have hbij : Function.Bijective f :=
      ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
    exact Finset.mem_image.mpr ⟨Equiv.ofBijective f hbij, Finset.mem_univ _, rfl⟩
  · intro hf
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp hf
    refine Finset.mem_filter.mpr ⟨?_, image_univ_of_surjective σ.surjective⟩
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_univ _

/- Reindexing an injective image sum: `σ ↦ ⇑σ` is injective on permutations. -/
omit [Fintype α] [DecidableEq α] in
theorem perm_coe_injective : Function.Injective (fun σ : Equiv.Perm α => (σ : α → α)) :=
  fun _ _ h => Equiv.ext fun a => congrFun h a

/- **Ryser's formula.** Mathlib has `Matrix.permanent` but not this. -/
theorem ryser (A : α → α → R) :
    ∑ S ∈ (Finset.univ : Finset α).powerset, (-1 : R) ^ S.card * ∏ i, ∑ j ∈ S, A i j
      = (-1 : R) ^ Fintype.card α * (Matrix.of A).permanent := by
  classical
  rw [ryser_surjective_form A, filter_surj_eq_image_perm,
    Finset.sum_image (fun x _ y _ h => perm_coe_injective h),
    ← Matrix.permanent_transpose (Matrix.of A)]
  unfold Matrix.permanent
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [Matrix.transpose_apply]

end
open Matrix Equiv Finset

section
variable {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [CommSemiring R]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/Green26.green_26.variants.open.R1.H2.R1.lean#L36-L73 (via LTS Wiki)
theorem permanent_fromBlocks_zero₂₁ (A : Matrix α α R) (B : Matrix α β R)
    (D : Matrix β β R) :
    (Matrix.fromBlocks A B 0 D).permanent = A.permanent * D.permanent := by
  classical
  simp_rw [Matrix.permanent]
  rw [sum_mul_sum, ← sum_product', univ_product_univ]
  symm
  let blockPerms := ((Perm.sumCongrHom α β).range : Set (Perm (α ⊕ β))).toFinset
  have hvanish (σ : Perm (α ⊕ β)) (hσ : σ ∉ blockPerms) :
      ∏ i, Matrix.fromBlocks A B 0 D (σ i) i = 0 := by
    have hcross : ¬ ∀ x, ∃ y, Sum.inl y = σ (Sum.inl x) := by
      intro h
      apply hσ
      apply Set.mem_toFinset.mpr
      apply Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
      rintro _ ⟨x, rfl⟩
      exact h x
    obtain ⟨a, ha⟩ := not_forall.mp hcross
    rcases hx : σ (Sum.inl a) with a' | b
    · exact (ha ⟨a', hx.symm⟩).elim
    · refine prod_eq_zero (mem_univ (Sum.inl a)) ?_
      rw [hx, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
  rw [← sum_subset (subset_univ blockPerms) (fun σ _ hσ => hvanish σ hσ)]
  refine sum_nbij (fun σ : Perm α × Perm β => σ.1.sumCongr σ.2) ?_ ?_ ?_ ?_
  · intro σ _
    exact Set.mem_toFinset.mpr ⟨σ, rfl⟩
  · intro σ _ τ _ h
    have h' := DFunLike.congr_fun h
    apply Prod.ext
    · exact Equiv.ext fun i => Sum.inl.inj (h' (Sum.inl i))
    · exact Equiv.ext fun i => Sum.inr.inj (h' (Sum.inr i))
  · intro σ hσ
    obtain ⟨τ, rfl⟩ := Set.mem_toFinset.mp hσ
    exact ⟨τ, mem_univ _, rfl⟩
  · rintro ⟨σ, τ⟩ _
    rw [Fintype.prod_sum_type]
    simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₂]

end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/052aae384babc286988973db5f57100fba00c07a/reductions/oeis-a397445.R1.H2.R1.lean#L940-L951 (via LTS Wiki)
private lemma permanent_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : β ≃ α) (M : Matrix α α ℤ) :
    (M.submatrix e e).permanent = M.permanent := by
  classical
  unfold Matrix.permanent
  apply Fintype.sum_equiv e.permCongr
  intro σ
  calc
    (∏ i, M.submatrix e e (σ i) i) = ∏ i : β, M ((e.permCongr σ) (e i)) (e i) := by
      simp [Equiv.permCongr_apply]
    _ = ∏ i : α, M ((e.permCongr σ) i) i :=
      e.prod_comp (fun i : α => M ((e.permCongr σ) i) i)


def scan : List (List ℤ) → List ℤ → ℤ
  | [], v => v.prod
  | x :: xs, v => scan xs v - scan xs (List.zipWith (· + ·) v x)


theorem zipped {n : ℕ} (f g : Fin n → ℤ) :
    List.zipWith (· + ·) (List.ofFn f) (List.ofFn g) =
      List.ofFn (fun i => f i + g i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,List.zipWith_cons_cons]
    exact congrArg (List.cons _) (ih _ _)

theorem scan_spec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (L : List (Fin n))
    (h : L.Nodup) (v : Fin n → ℤ) :
    scan (L.map fun j => List.ofFn (fun i => A i j)) (List.ofFn v) =
      ∑ S ∈ L.toFinset.powerset, (-1:ℤ)^S.card * ∏ i, (v i + ∑ j ∈ S, A i j) := by
  induction L generalizing v with
  | nil => simp [scan,List.prod_ofFn]
  | cons a L ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp h
    have hm : a ∉ L.toFinset := by simpa
    rw [List.map_cons,scan,zipped,ih ht,ih ht,List.toFinset_cons,sum_powerset_insert hm]
    rw [sub_eq_add_neg,← sum_neg_distrib]
    apply congrArg (_ + ·)
    apply sum_congr rfl
    intro S hS
    have hnot : a ∉ S := fun he => hm (mem_powerset.mp hS he)
    rw [card_insert_of_notMem hnot,pow_succ]
    simp only [sum_insert hnot,add_assoc]
    ring

theorem computed {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    scan (List.ofFn (fun j => List.ofFn (fun i => A i j))) (List.replicate n 0) =
      (-1:ℤ)^n * A.permanent := by
  have h := scan_spec A (List.finRange n) (List.nodup_finRange _) (fun _ => 0)
  have he : (List.finRange n).toFinset = univ := by ext; simp
  rw [he] at h
  simp only [zero_add,List.finRange,List.map_ofFn,Function.comp_def,List.ofFn_const] at h
  refine h.trans ?_
  have hh := ryser (α := Fin n) (R := ℤ) (fun i j => A i j)
  rw [Fintype.card_fin] at hh
  exact hh

theorem per_mod {α : Type} [Fintype α] [DecidableEq α] (p : ℕ) (M : Matrix α α ℤ) :
    M.permanent ≡ (M.map (· % (p:ℤ))).permanent [ZMOD p] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ p).mp
  simp only [Matrix.permanent,Int.cast_sum,Int.cast_prod,Matrix.map_apply]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.prod_congr rfl
  intro i _
  exact (ZMod.intCast_eq_intCast_iff _ _ p).mpr (show _ % (p:ℤ) = _ % (p:ℤ) by simp)



def cols0 : List (List ℤ) := [[1,3,3,1,1,3,3,1],[1,1,16,16,1,1,16,16],[1,16,16,1,1,16,16,1],[1,14,3,16,1,14,3,16],[1,3,3,1,16,14,14,16],[1,1,16,16,16,16,1,1],[1,16,16,1,16,1,1,16],[1,14,3,16,16,3,14,1]]
set_option maxHeartbeats 6000000 in
theorem test0 : scan cols0 (List.replicate 8 0) % 17 = 9 := by decide +kernel

def cols1 : List (List ℤ) := [[16,1,16,1,16,1,16,1,16,1,16,1,16],[12,7,8,11,4,15,0,2,13,6,9,10,5],[2,10,8,12,15,13,6,13,15,12,8,10,2],[16,9,6,15,5,10,0,7,12,2,11,8,1],[15,12,2,7,0,5,2,5,0,7,2,12,15],[10,4,3,2,8,14,0,3,9,15,14,13,7],[11,0,16,0,6,0,3,0,6,0,16,0,11],[10,13,3,15,8,3,0,14,9,2,14,4,7],[15,5,2,10,0,12,2,12,0,10,2,5,15],[16,8,6,2,5,7,0,10,12,15,11,9,1],[2,7,8,5,15,4,6,4,15,5,8,7,2],[12,10,8,6,4,2,0,15,13,11,9,7,5],[16,16,16,16,16,16,16,16,16,16,16,16,16]]
set_option maxHeartbeats 6000000 in
theorem test1 : scan cols1 (List.replicate 13 0) % 17 = 15 := by decide +kernel

def idx : Fin 8 ⊕ Fin 13 → Fin 21
  | .inl i => ![0,1,2,3,17,18,19,20] i
  | .inr i => ⟨i.val+4,by omega⟩

noncomputable def reorder : (Fin 8 ⊕ Fin 13) ≃ Fin 21 :=
  Equiv.ofBijective idx ((Fintype.bijective_iff_injective_and_card idx).mpr
    ⟨by unfold Function.Injective; decide +kernel,by simp⟩)

def reordered : Matrix (Fin 8 ⊕ Fin 13) (Fin 8 ⊕ Fin 13) ℤ :=
  ((krawtchouk 21).map (· % 17)).submatrix idx idx

def A := reordered.submatrix Sum.inl Sum.inl
def D := reordered.submatrix Sum.inr Sum.inr
def B := reordered.submatrix Sum.inl Sum.inr

set_option maxHeartbeats 4000000 in
theorem cross : ∀ i : Fin 13, ∀ j : Fin 8,
    reordered (.inr i) (.inl j) = 0 := by decide +kernel

theorem colA : List.ofFn (fun j => List.ofFn (fun i => A i j)) = cols0 := by decide +kernel
theorem colD : List.ofFn (fun j => List.ofFn (fun i => D i j)) = cols1 := by decide +kernel

theorem decomposition : reordered.permanent = A.permanent*D.permanent := by
  have he : reordered = Matrix.fromBlocks A B 0 D := by
    ext i j
    cases i <;> cases j
    · rfl
    · rfl
    · exact cross _ _
    · rfl
  rw [he,permanent_fromBlocks_zero₂₁]

private theorem combine (x y : ℤ)
    (hx : ((-1:ℤ)^8 * x) % 17 = 9)
    (hy : ((-1:ℤ)^13 * y) % 17 = 15) : (x*y)%17 = 1 := by
  norm_num at hx hy
  have hh : y % 17 = 2 := by omega
  rw [Int.mul_emod,hx,hh]
  decide

theorem residue : (krawtchouk 21).permanent % 17 = 1 := by
  have h := per_mod 17 (krawtchouk 21)
  change (krawtchouk 21).permanent % 17 = ((krawtchouk 21).map (· % 17)).permanent % 17 at h
  have hu : reordered.permanent = ((krawtchouk 21).map (· % 17)).permanent :=
    permanent_submatrix_equiv reorder _
  rw [h,← hu,decomposition]
  have hA := computed A
  have hD := computed D
  rw [colA] at hA
  rw [colD] at hD
  have h₁ := test0
  have h₂ := test1
  rw [hA] at h₁
  rw [hD] at h₂
  exact combine A.permanent D.permanent h₁ h₂

theorem nonzero : (krawtchouk 21).permanent ≠ 0 := by
  intro h
  have := residue
  exact (by decide : (0:ℤ)%17 ≠ 1) ((congrArg (· % 17) h.symm).trans this)

end KrawFinite

theorem OMA.solution : OMA.R_oeis_a397445_R1_H2_R1_H2_R1.H2 := KrawFinite.residue
