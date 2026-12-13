import OMAStatements.S_mo_355698

open OMA.S_mo_355698
open Function

namespace OMA.P_mo_355698

lemma periodic_after {n : ℕ} (f : Fin n → Fin n) (z : Fin n) :
    f^[n] z ∈ periodicPts f := by
  obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (n+1) => f^[k.val] z) (by simp)
  have helper (i j : Fin (n+1)) (hij : i.val < j.val)
      (h : f^[i.val] z = f^[j.val] z) : f^[n] z ∈ periodicPts f := by
    have hp : IsPeriodicPt f (j.val - i.val) (f^[i.val] z) := by
      change f^[j.val - i.val] (f^[i.val] z) = f^[i.val] z
      rw [← iterate_add_apply, Nat.sub_add_cancel hij.le]
      exact h.symm
    have hpn := hp.apply_iterate (n - i.val)
    rw [← iterate_add_apply, Nat.sub_add_cancel (by omega : i.val ≤ n)] at hpn
    exact mk_mem_periodicPts (by omega) hpn
  have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · exact helper a b h heq
  · exact helper b a h heq.symm

lemma orbit_after {n : ℕ} (f : Fin n → Fin n) (a b : Fin n)
    (h : Relation.EqvGen (fun u v => f u = v) a b) :
    periodicOrbit f (f^[n] a) = periodicOrbit f (f^[n] b) := by
  induction h with
  | rel u v h =>
    subst v
    rw [← iterate_succ_apply, iterate_succ_apply']
    exact (periodicOrbit_apply_eq (periodic_after f u)).symm
  | refl u => rfl
  | symm u v h ih => exact ih.symm
  | trans u v w h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

lemma card_image {n : ℕ} (f : Fin n → Fin n)
    (hc : ∀ a b, Relation.EqvGen (fun u v => f u = v) a b)
    (x : Fin n) (hx : x ∈ periodicPts f) :
    (Finset.univ.image (f^[n])).card = minimalPeriod f x := by
  classical
  have he : Finset.univ.image (f^[n]) =
      (Finset.range (minimalPeriod f x)).image (fun k => f^[k] x) := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨z, rfl⟩
      have hm := self_mem_periodicOrbit (periodic_after f z)
      rw [orbit_after f z x (hc z x), periodicOrbit_apply_iterate_eq hx] at hm
      obtain ⟨k, hk⟩ := (mem_periodicOrbit_iff hx).mp hm
      exact ⟨k % minimalPeriod f x, Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts hx),
        (iterate_mod_minimalPeriod_eq).trans hk⟩
    · rintro ⟨j, hj, rfl⟩
      have hjp : f^[j] x ∈ periodicPts f :=
        ((bijOn_periodicPts (f := f)).iterate j).mapsTo hx
      obtain ⟨z, hz, hzi⟩ := ((bijOn_periodicPts (f := f)).iterate n).surjOn hjp
      exact ⟨z, hzi⟩
  rw [he, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  exact iterate_eq_iterate_iff_of_lt_minimalPeriod
    (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) |>.mp hab

end OMA.P_mo_355698

theorem OMA.solution : type_of% @OMA.S_mo_355698.main := by
  classical
  intro n f g hf hg h x y hx hy
  have hn : 1 ≤ n := by have := x.isLt; omega
  have he : Finset.univ.image (f^[n]) = Finset.univ.image (g^[n]) := by
    ext i
    have hh := h i n hn le_rfl
    have key (u : Fin n → Fin n) :
        i ∈ Finset.univ.image (u^[n]) ↔
        0 < (Finset.univ.filter (fun z : Fin n => u^[n] z = i)).card := by
      rw [Finset.card_pos]
      simp [Finset.Nonempty]
    rw [key f, key g, hh]
  rw [← OMA.P_mo_355698.card_image f hf x hx,
    ← OMA.P_mo_355698.card_image g hg y hy, he]
