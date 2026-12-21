import OMAStatements.S_mo_265125
import Mathlib

namespace MO265125

def A (n r : ℕ) (J : Finset ℕ) : Finset ℕ :=
  J.image (fun k => k + 1) ∪ J.image (fun k => n + 1 - (k + 1)) ∪
    (if r % 2 = 1 then {(n + 1) / 2} else ∅)

def E (n r : ℕ) (J : Finset ℕ) : Finset (ZMod (n + 1)) :=
  (A n r J).image (fun a : ℕ => (a : ZMod (n + 1)))

lemma cast_inj {n a b : ℕ} (ha : a < n + 1) (hb : b < n + 1)
    (h : (a : ZMod (n + 1)) = (b : ZMod (n + 1))) : a = b := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

section
variable {n r : ℕ} {J : Finset ℕ}

lemma mem_A {a : ℕ} : a ∈ A n r J ↔
    (∃ k ∈ J, k + 1 = a) ∨ (∃ k ∈ J, n + 1 - (k + 1) = a) ∨ (r % 2 = 1 ∧ a = (n + 1) / 2) := by
  unfold A
  by_cases hr : r % 2 = 1
  · simp only [hr, if_true, Finset.mem_union, Finset.mem_image, Finset.mem_singleton, true_and]
    exact or_assoc
  · simp [hr]

variable (hJ : J ⊆ Finset.range (n / 2)) (hrn : ¬ (r % 2 = 1 ∧ n % 2 = 0))
include hJ hrn

lemma A_lt {a : ℕ} (ha : a ∈ A n r J) : 0 < a ∧ a < n + 1 := by
  rcases mem_A.mp ha with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨hr, rfl⟩
  · have := Finset.mem_range.mp (hJ hk); omega
  · have := Finset.mem_range.mp (hJ hk); omega
  · omega

lemma A_card : (A n r J).card = 2 * J.card + (if r % 2 = 1 then 1 else 0) := by
  have h1 : (J.image (fun k => k + 1)).card = J.card :=
    Finset.card_image_of_injective _ (fun a b h => by simpa using h)
  have h2 : (J.image (fun k => n + 1 - (k + 1))).card = J.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb h
    have := Finset.mem_range.mp (hJ ha); have := Finset.mem_range.mp (hJ hb)
    simp only at h; omega
  have d1 : Disjoint (J.image (fun k => k + 1)) (J.image (fun k => n + 1 - (k + 1))) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨l, hl, e⟩ := Finset.mem_image.mp hb
    have := Finset.mem_range.mp (hJ hk); have := Finset.mem_range.mp (hJ hl); omega
  unfold A
  by_cases hr : r % 2 = 1
  · simp only [hr, if_true]
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint d1, h1, h2]
    · simp; ring
    · rw [Finset.disjoint_singleton_right]
      intro h
      rcases Finset.mem_union.mp h with h | h
      · obtain ⟨k, hk, e⟩ := Finset.mem_image.mp h
        have := Finset.mem_range.mp (hJ hk); omega
      · obtain ⟨k, hk, e⟩ := Finset.mem_image.mp h
        have := Finset.mem_range.mp (hJ hk); omega
  · simp only [hr, if_false, Finset.union_empty]
    rw [Finset.card_union_of_disjoint d1, h1, h2]; ring

lemma E_card : (E n r J).card = 2 * J.card + (if r % 2 = 1 then 1 else 0) := by
  unfold E
  rw [Finset.card_image_of_injOn, A_card hJ hrn]
  intro a ha b hb h
  exact cast_inj (A_lt hJ hrn ha).2 (A_lt hJ hrn hb).2 h

lemma zero_nmem : (0 : ZMod (n + 1)) ∉ E n r J := by
  intro h
  obtain ⟨a, ha, e⟩ := Finset.mem_image.mp h
  have h0 := A_lt hJ hrn ha
  have : a = 0 := cast_inj h0.2 (Nat.succ_pos n) (by simpa using e)
  omega

lemma neg_mem {x : ZMod (n + 1)} (hx : x ∈ E n r J) : -x ∈ E n r J := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
  have hlt := A_lt hJ hrn ha
  refine Finset.mem_image.mpr ⟨n + 1 - a, ?_, ?_⟩
  · rcases mem_A.mp ha with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩ | ⟨hr, rfl⟩
    · exact mem_A.mpr (Or.inr (Or.inl ⟨k, hk, rfl⟩))
    · have := Finset.mem_range.mp (hJ hk)
      exact mem_A.mpr (Or.inl ⟨k, hk, by omega⟩)
    · exact mem_A.mpr (Or.inr (Or.inr ⟨hr, by omega⟩))
  · rw [Nat.cast_sub hlt.2.le]
    simp

lemma recover {j : ℕ} (hj : j < n / 2) :
    j ∈ J ↔ (((j + 1 : ℕ)) : ZMod (n + 1)) ∈ E n r J := by
  constructor
  · intro h
    exact Finset.mem_image.mpr ⟨j + 1, mem_A.mpr (Or.inl ⟨j, h, rfl⟩), rfl⟩
  · intro h
    obtain ⟨a, ha, e⟩ := Finset.mem_image.mp h
    have hlt := A_lt hJ hrn ha
    have hja : a = j + 1 := cast_inj hlt.2 (by omega) e
    subst hja
    rcases mem_A.mp ha with ⟨k, hk, e2⟩ | ⟨k, hk, e2⟩ | ⟨hr, e2⟩
    · have : k = j := by omega
      exact this ▸ hk
    · have := Finset.mem_range.mp (hJ hk); omega
    · omega

end

def G (n r : ℕ) (J : Finset ℕ) (hJ : J ⊆ Finset.range (n / 2))
    (hrn : ¬ (r % 2 = 1 ∧ n % 2 = 0)) : SimpleGraph (ZMod (n + 1)) where
  Adj x y := y - x ∈ E n r J
  symm := ⟨fun x y h => by
    have := neg_mem hJ hrn h
    simpa using this⟩
  loopless := ⟨fun x h => by
    simp only [sub_self] at h
    exact zero_nmem hJ hrn h⟩

end MO265125

open MO265125 in
theorem OMA.solution : type_of% @OMA.S_mo_265125.main := by
  intro n r
  by_cases hrn : r % 2 = 1 ∧ n % 2 = 0
  · simp [hrn]
  rw [if_neg hrn]
  classical
  let S := (Finset.range (n / 2)).powersetCard (r / 2)
  have hS : S.card = (n / 2).choose (r / 2) := by
    simp [S]
  have hsub : ∀ J ∈ S, J ⊆ Finset.range (n / 2) := fun J hJ => (Finset.mem_powersetCard.mp hJ).1
  have hcard : ∀ J ∈ S, J.card = r / 2 := fun J hJ => (Finset.mem_powersetCard.mp hJ).2
  let f : S → OMA.S_mo_265125.RegularGraphs n r := fun J =>
    ⟨G n r J.1 (hsub J.1 J.2) hrn, by
      intro v
      have hset : (G n r J.1 (hsub J.1 J.2) hrn).neighborSet v =
          (fun e => v + e) '' (↑(E n r J.1) : Set (ZMod (n + 1))) := by
        ext w
        simp only [SimpleGraph.mem_neighborSet, Set.mem_image, Finset.mem_coe]
        constructor
        · intro h
          exact ⟨w - v, h, by ring⟩
        · rintro ⟨e, he, rfl⟩
          show v + e - v ∈ E n r J.1
          simpa using he
      rw [hset, Set.ncard_image_of_injective _ (add_right_injective v), Set.ncard_coe_finset,
        E_card (hsub J.1 J.2) hrn, hcard J.1 J.2]
      by_cases hr : r % 2 = 1
      · rw [if_pos hr]; omega
      · rw [if_neg hr]; omega⟩
  have hf : Function.Injective f := by
    intro J1 J2 h
    have hG : G n r J1.1 (hsub J1.1 J1.2) hrn = G n r J2.1 (hsub J2.1 J2.2) hrn :=
      congrArg Subtype.val h
    apply Subtype.ext
    ext j
    by_cases hj : j < n / 2
    · rw [recover (hsub J1.1 J1.2) hrn hj, recover (hsub J2.1 J2.2) hrn hj]
      have := congrArg (fun G : SimpleGraph (ZMod (n + 1)) => G.Adj 0 ((j + 1 : ℕ) : ZMod (n + 1))) hG
      simpa [G] using this
    · constructor
      · intro h; exact absurd (Finset.mem_range.mp (hsub J1.1 J1.2 h)) hj
      · intro h; exact absurd (Finset.mem_range.mp (hsub J2.1 J2.2 h)) hj
  have : Finite (OMA.S_mo_265125.RegularGraphs n r) := by
    unfold OMA.S_mo_265125.RegularGraphs; infer_instance
  have := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, hS] at this
  exact this
