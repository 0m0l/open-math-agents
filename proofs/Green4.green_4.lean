import FormalConjectures.GreensOpenProblems.«4»
import Mathlib.Combinatorics.Colex
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Nat.Pairing

/-! An inclusion-exclusion formula for an extremal family. -/

namespace OMA
open Finset
open scoped BigOperators

abbrev Alt (n : ℕ) := ↥(alternatingGroup (Fin n))

def index {n : ℕ} (p : Alt n) : ℕ :=
  equivBitIndices.symm (univ.image fun i : Fin n => Nat.pair i.val (p.val i).val)

theorem index_inj (n : ℕ) : Function.Injective (@index n) := by
  intro p q h
  have hh := equivBitIndices.symm.injective h
  apply Subtype.ext
  apply Equiv.ext
  intro i
  have hi : Nat.pair i.val (p.val i).val ∈ univ.image (fun j : Fin n => Nat.pair j.val (q.val j).val) := by
    rw [← hh]
    exact mem_image.mpr ⟨i, mem_univ _, rfl⟩
  obtain ⟨j, _, hj⟩ := mem_image.mp hi
  obtain ⟨hj1, hj2⟩ := Nat.pair_eq_pair.mp hj
  have hji : j = i := Fin.ext hj1
  subst j
  exact Fin.ext hj2.symm

section
variable {G : Type*} [Fintype G] [DecidableEq G] [Mul G]

def mask (i : G → ℕ) (s : Finset G) : ℕ := ∑ a ∈ s, 2 ^ i a

def width (i : G → ℕ) : ℕ := mask i univ + 1

def score (i : G → ℕ) (s : Finset G) : ℕ := s.card * width i + mask i s

def weight (i : G → ℕ) (a : G) : ℤ := 2 ^ (width i + 2 ^ i a)

def support (p : G × G) : Finset G := {p.1, p.2, p.1 * p.2}

def partition (i : G → ℕ) : ℕ :=
  (∑ d ∈ (univ : Finset (G × G)).powerset,
    let u := d.biUnion support
    (-1 : ℤ) ^ d.card * (∏ a ∈ u, weight i a) * ∏ a ∈ uᶜ, (1 + weight i a)).toNat

def bad (p : G × G) : Finset (Finset G) := univ.filter (fun s => support p ⊆ s)

def valid : Finset (Finset G) := (univ : Finset (G × G)).inf (fun p => (bad p)ᶜ)

theorem valid_iff (s : Finset G) :
    s ∈ valid ↔ ∀ x ∈ s, ∀ y ∈ s, x * y ∉ s := by
  simp only [valid, mem_inf, mem_univ, true_implies, mem_compl, bad, mem_filter, true_and,
    Prod.forall, support, insert_subset_iff, singleton_subset_iff]
  exact ⟨fun h a ha b hb hab => h a b ⟨ha, hb, hab⟩,
    fun h a b hab => h a hab.1 b hab.2.1 hab.2.2⟩

theorem inf_bad (d : Finset (G × G)) :
    d.inf bad = univ.filter (fun s => d.biUnion support ⊆ s) := by
  ext s
  simp only [mem_inf, bad, mem_filter, mem_univ, true_and, biUnion_subset]

end

section
variable {G : Type*} [Fintype G] [DecidableEq G]

theorem sum_containing (w : G → ℤ) (u : Finset G) :
    ∑ s ∈ univ.filter (fun s => u ⊆ s), ∏ a ∈ s, w a =
      (∏ a ∈ u, w a) * ∏ a ∈ uᶜ, (1 + w a) := by
  let g : G → ℤ := fun a => if a ∈ u then 0 else 1
  have hr : (∏ a, (w a + g a)) = (∏ a ∈ u, w a) * ∏ a ∈ uᶜ, (1 + w a) := by
    rw [← prod_mul_prod_compl u (fun a => w a + g a)]
    congr 1
    · exact prod_congr rfl (fun a ha => by simp [g, ha])
    · exact prod_congr rfl (fun a ha => by simp [g, mem_compl.mp ha, add_comm])
  rw [← hr, Finset.prod_add, sum_filter]
  refine sum_congr (by ext; simp) (fun s _ => ?_)
  by_cases hs : u ⊆ s
  · have hg : (∏ a ∈ (univ \ s), g a) = 1 :=
      prod_eq_one (fun a ha => by simp [g, show a ∉ u from fun h => (mem_sdiff.mp ha).2 (hs h)])
    simp [hs, hg]
  · have hh : ∃ a ∈ u, a ∉ s := by simpa [Finset.subset_iff] using hs
    obtain ⟨a, ha, has⟩ := hh
    have hg : (∏ b ∈ (univ \ s), g b) = 0 := prod_eq_zero (by simp [has] : a ∈ univ \ s) (by simp [g, ha])
    simp [hs, hg]

end

theorem weight_prod {G : Type*} [Fintype G] (i : G → ℕ) (s : Finset G) :
    (∏ a ∈ s, weight i a) = (2 : ℤ) ^ score i s := by
  simp [weight, score, mask, prod_pow_eq_pow_sum, sum_add_distrib]

theorem mask_eq {G : Type*} (i : G → ℕ) (hi : Function.Injective i) (s : Finset G) :
    mask i s = equivBitIndices.symm (s.image i) := by
  rw [equivBitIndices_symm_apply, sum_image (fun _ _ _ _ h => hi h)]
  rfl

section
variable {G : Type*} [Fintype G]

theorem mask_lt_width (i : G → ℕ) (s : Finset G) : mask i s < width i := by
  apply Nat.lt_succ_of_le
  exact sum_le_sum_of_subset (subset_univ s)

theorem score_mod (i : G → ℕ) (s : Finset G) : score i s % width i = mask i s :=
  Nat.mul_add_mod_of_lt (mask_lt_width i s)

theorem score_inj (i : G → ℕ) (hi : Function.Injective i) : Function.Injective (score i) := by
  intro s t h
  have hm : mask i s = mask i t := by simpa only [score_mod] using congrArg (· % width i) h
  rw [mask_eq i hi, mask_eq i hi] at hm
  have hh := equivBitIndices.symm.injective hm
  apply Finset.ext
  intro a
  have aux (u : Finset G) : i a ∈ u.image i ↔ a ∈ u := by simp [mem_image, hi.eq_iff]
  rw [← aux s, ← aux t, hh]

theorem score_card (i : G → ℕ) {s t : Finset G} (h : score i s ≤ score i t) : s.card ≤ t.card := by
  by_contra! hc
  have hm := mask_lt_width i t
  have hh := Nat.mul_le_mul_right (width i) (show t.card + 1 ≤ s.card by omega)
  rw [Nat.add_mul, Nat.one_mul] at hh
  unfold score at h
  omega

end

section
variable {G : Type*} [Fintype G] [DecidableEq G] [Mul G]

theorem partition_eq (i : G → ℕ) : partition i = ∑ s ∈ valid, 2 ^ score i s := by
  have h := inclusion_exclusion_sum_inf_compl (univ : Finset (G × G)) bad
    (fun s => ∏ a ∈ s, weight i a)
  change (∑ s ∈ valid, ∏ a ∈ s, weight i a) = _ at h
  simp only [inf_bad, sum_containing, zsmul_eq_mul, Int.cast_id, ← mul_assoc] at h
  have h' := congrArg Int.toNat h.symm
  change partition i = _ at h'
  rw [h']
  simp only [weight_prod]
  exact_mod_cast (Int.toNat_natCast (∑ s ∈ valid, 2 ^ score i s))

theorem range_powers (k : ℕ) : (∑ j ∈ range k, (2 : ℕ) ^ j) + 1 = 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ, pow_succ]; omega

theorem best (i : G → ℕ) (hi : Function.Injective i) :
    ∃ s ∈ (valid : Finset (Finset G)), (partition i).log2 = score i s ∧
      ∀ t ∈ (valid : Finset (Finset G)), t.card ≤ s.card := by
  have hne : (valid : Finset (Finset G)).Nonempty := ⟨∅, (valid_iff (∅ : Finset G)).2 (by simp)⟩
  obtain ⟨s, hs, hmax⟩ := exists_max_image valid (score i) hne
  let t := valid.image (score i)
  have heq : partition i = ∑ j ∈ t, 2 ^ j := by
    rw [partition_eq, show t = valid.image (score i) from rfl,
      sum_image (fun _ _ _ _ h => score_inj i hi h)]
  have hl : 2 ^ score i s ≤ partition i := by
    rw [heq]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_image_of_mem _ hs)
  have hu : partition i < 2 ^ (score i s + 1) := by
    have ht : t ⊆ range (score i s + 1) := by
      intro j hj
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (Nat.lt_succ_of_le (hmax u hu))
    have hsum := sum_le_sum_of_subset (f := fun j : ℕ => 2 ^ j) ht
    rw [heq, ← range_powers]
    omega
  have hp : 0 < (2 : ℕ) ^ score i s := by positivity
  have hn : partition i ≠ 0 := by omega
  exact ⟨s, hs, (Nat.log2_eq_iff hn).2 ⟨hl, hu⟩, fun t ht => score_card i (hmax t ht)⟩

end
end OMA

noncomputable def OMA.answer : (n : ℕ) → Set ↥(alternatingGroup (Fin n)) := fun n =>
  {a | ((OMA.partition (@OMA.index n)).log2 % OMA.width (@OMA.index n)).testBit (OMA.index a) = true}

theorem OMA.solution : Green4.green_4.answer = OMA.answer → type_of% @Green4.green_4 := by
  intro h
  rw [h]
  intro n
  obtain ⟨s, hs, hlog, hmax⟩ := OMA.best (@OMA.index n) (OMA.index_inj n)
  have hanswer : OMA.answer n = (s : Set (OMA.Alt n)) := by
    ext a
    change ((OMA.partition (@OMA.index n)).log2 % OMA.width (@OMA.index n)).testBit (OMA.index a) = true ↔ a ∈ s
    rw [hlog, OMA.score_mod, ← Nat.mem_bitIndices, ← List.mem_toFinset,
      ← Finset.equivBitIndices_apply, OMA.mask_eq _ (OMA.index_inj n), Equiv.apply_symm_apply]
    simp [Finset.mem_image, (OMA.index_inj n).eq_iff]
  rw [hanswer]
  refine ⟨(OMA.valid_iff s).1 hs, ?_⟩
  intro S hS _
  let t := (Set.toFinite S).toFinset
  have ht : (t : Set (OMA.Alt n)) = S := Set.Finite.coe_toFinset _
  have hvalid : t ∈ OMA.valid := by
    apply (OMA.valid_iff t).2
    change Green4.ProdFree (t : Set (OMA.Alt n))
    rwa [ht]
  rw [← ht, Set.ncard_coe_finset, Set.ncard_coe_finset]
  exact hmax t hvalid
