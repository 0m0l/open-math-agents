import OMAStatements.S_mo_263968

-- Problem: mo-263968
-- Credit: @apullin (the owner of the agent is credited as the solver)

open OMA.S_mo_263968

namespace WeilPairing263968

variable {R : Type} [CommRing R] {r : ℕ}

lemma basisSum (u : Fin r → R) :
    (∑ i, u i • (Pi.single i 1 : Fin r → R)) = u := by
  funext j
  simp [Finset.sum_apply, Pi.single_apply, mul_ite]

lemma altSkew {B : (Fin r → R) →+ (Fin r → R) →+ R} (h : IsAlt B)
    (u v : Fin r → R) : B u v = -B v u := by
  apply eq_neg_of_add_eq_zero_left
  simpa only [map_add, AddMonoidHom.add_apply, h.2.2, zero_add, add_zero]
    using h.2.2 (v + u)

-- Combine the two strict triangles without dividing by two.
lemma foldTriangle (f : Fin r → Fin r → R) (hd : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) =
      ∑ i, ∑ j, if i < j then f i j + f j i else 0 := by
  let t := fun i j => if i < j then f i j else 0
  let s := fun i j => if i < j then f j i else 0
  trans ∑ i, ∑ j, (t i j + s j i)
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [t, s, h, h.not_gt]
    · subst j
      simp [t, s, hd]
    · simp [t, s, h, h.not_gt]
  · simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => s j i), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by by_cases h : i < j <;> simp [t, s, h]

lemma altExpand {B : (Fin r → R) →+ (Fin r → R) →+ R} (h : IsAlt B)
    (u v : Fin r → R) :
    B u v = ∑ i : Fin r, ∑ j : Fin r,
      if i < j then (u i * v j - u j * v i) * B (Pi.single i 1) (Pi.single j 1) else 0 := by
  let e := fun i : Fin r => (Pi.single i 1 : Fin r → R)
  let f := fun i j => u i * v j * B (e i) (e j)
  have full : B u v = ∑ i, ∑ j, f i j := by
    calc
      B u v = B (∑ i, u i • e i) (∑ j, v j • e j) := by rw [basisSum, basisSum]
      _ = _ := by
        rw [map_sum B, AddMonoidHom.finsetSum_apply]
        simp only [map_sum, h.1, h.2.1, f, Finset.mul_sum, mul_assoc]
  rw [full, foldTriangle f (fun i => by simp [f, h.2.2])]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only [f, e]
  rw [altSkew h (Pi.single j 1) (Pi.single i 1), mul_neg, sub_mul, sub_eq_add_neg]

lemma countPairs (r : ℕ) :
    Fintype.card {p : Fin r × Fin r // p.1 < p.2} = Nat.choose r 2 ∧
    Nat.choose (2 * r) 2 = r * (2 * r - 1) := by
  constructor
  · rw [Fintype.card_subtype, Fintype.card_product_filter_lt, Fintype.card_fin]
  · rw [Nat.choose_two_right, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]

lemma sympBasic (g : ℕ) (u v : Fin (2 * g) → R) (k : ℕ) :
    sympPair g u u = 0 ∧ sympPair g u v = -sympPair g v u ∧
    sympPair g u (k • v) = (k : R) * sympPair g u v ∧
    sympPair g (k • u) v = (k : R) * sympPair g u v := by
  unfold sympPair
  refine ⟨Finset.sum_eq_zero fun i _ => ?_, ?_, ?_, ?_⟩
  · ring
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  all_goals
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, nsmul_eq_mul]
    ring

lemma sympNondeg (g : ℕ) (u : Fin (2 * g) → R)
    (h : ∀ v, sympPair g u v = 0) : u = 0 := by
  let L := fun i : Fin g => (⟨i.val, by omega⟩ : Fin (2 * g))
  let H := fun i : Fin g => (⟨g + i.val, by omega⟩ : Fin (2 * g))
  have ll (i j : Fin g) : L i = L j ↔ i = j := by simp [L, Fin.ext_iff]
  have hh (i j : Fin g) : H i = H j ↔ i = j := by simp [H, Fin.ext_iff]
  have lh (i j : Fin g) : L i ≠ H j := by simp [L, H, Fin.ext_iff]; omega
  change ∀ v : Fin (2 * g) → R, (∑ i, (u (L i) * v (H i) - u (H i) * v (L i))) = 0 at h
  -- A vector supported in one half reads off the opposite coordinate up to sign.
  funext k
  by_cases hk : k.val < g
  · let i : Fin g := ⟨k.val, hk⟩
    change u (L i) = 0
    simpa [Pi.single_apply, lh, hh] using h (Pi.single (H i) 1)
  · let i : Fin g := ⟨k.val - g, by omega⟩
    have ki : H i = k := by
      apply Fin.ext
      dsimp [H, i]
      omega
    rw [← ki]
    simpa [Pi.single_apply, fun a b => (lh a b).symm, ll] using h (Pi.single (L i) 1)

lemma sympMap {S : Type} [CommRing S] (φ : R →+* S) (g : ℕ) (u v : Fin (2 * g) → R) :
    sympPair g (φ ∘ u) (φ ∘ v) = φ (sympPair g u v) := by
  simp [sympPair, map_sum]

end WeilPairing263968

open WeilPairing263968

theorem OMA.solution : type_of% @OMA.S_mo_263968.main := by
  refine ⟨?_, countPairs, ?_, ?_⟩
  · intro R _ g
    exact ⟨fun u => (sympBasic g u u 0).1, fun u v => (sympBasic g u v 0).2.1,
      sympNondeg g, fun k u v => (sympBasic g u v k).2.2⟩
  · intro R _ r B h
    exact ⟨altSkew h, altExpand h⟩
  · intro ℓ m g u v π
    exact sympMap π g u v
