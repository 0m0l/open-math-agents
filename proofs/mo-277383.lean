import OMAStatements.S_mo_277383
import Mathlib
open OMA.S_mo_277383
open Finset
private def pos {m : ℕ} (i : Fin 4) (x : Fin (m/4)) : Fin m := ⟨i.val*(m/4)+x.val, by have h := x.isLt; have hi := i.isLt; have h' := Nat.mul_le_mul_right (m/4) (show i.val+1 ≤ 4 by omega); simp [Nat.add_mul] at h'; omega⟩
private theorem ltpos {m : ℕ} {i j : Fin 4} (h : i < j) (x y : Fin (m/4)) : pos i x < pos j y := by
  change i.val*(m/4)+x.val < j.val*(m/4)+y.val
  have ht := Nat.mul_le_mul_right (m/4) (show i.val+1 ≤ j.val from h)
  simp [Nat.add_mul] at ht
  omega
theorem OMA.solution : type_of% @OMA.S_mo_277383.main := by
  classical
  intro n m hn P rank hf
  let D := Fin n × (Fin 4 → Fin (m/4))
  let f : D → (Fin 4 → Fin n) := fun z i => P z.1 (pos i (z.2 i))
  have hb (v : Fin 4 → Fin n) : (univ.filter (fun z : D => f z = v)).card ≤ 3 := by
    by_contra! h
    let S := univ.filter (fun z : D => f z = v)
    have hc : Fintype.card (Fin 4) ≤ Fintype.card S := by rw [Fintype.card_fin, Fintype.card_coe]; exact h
    let e := (Fin.castLEEmb (by simpa only [Fintype.card_fin] using hc)).trans (Fintype.equivFin S).symm.toEmbedding
    let z (i : Fin 4) : D := (e i).val
    have hz (i j : Fin 4) : P (z i).1 (pos j ((z i).2 j)) = v j := congrFun (mem_filter.mp (e i).property).2 j
    have hinj : Function.Injective (fun i => (z i).1) := by
      intro i j hij
      apply e.injective
      apply Subtype.ext
      change z i = z j
      apply Prod.ext hij
      funext k
      have hh := (hz i k).trans (hz j k).symm
      change (z i).1 = (z j).1 at hij
      rw [hij] at hh
      have he := congrArg Fin.val ((P _).injective hh)
      exact Fin.ext (by simpa [pos] using he)
    have hv : Function.Injective v := by
      intro i j hh
      have he := (P (z 0).1).injective ((hz 0 i).trans (hh.trans (hz 0 j).symm))
      rcases lt_trichotomy i j with h'|h'|h'
      · exact False.elim ((ltpos h' _ _).ne he)
      · exact h'
      · exact False.elim ((ltpos h' _ _).ne he.symm)
    apply hf
    refine ⟨⟨v,hv⟩, ⟨_,hinj⟩, fun i => ?_⟩
    have hne : rank i ≠ rank (i+1) := fun hh => (by decide : ∀ j : Fin 4, j ≠ j+1) i (rank.injective hh)
    exact ⟨_, _, ltpos (min_lt_max.mpr hne) _ _, hz i _, hz i _⟩
  have hs := sum_fiberwise_of_maps_to (s := (univ : Finset D)) (t := (univ : Finset (Fin 4 → Fin n))) (g := f) (fun _ _ => mem_univ _) (fun _ => 1 : D → ℕ)
  have h := sum_le_sum (fun v (_ : v ∈ (univ : Finset (Fin 4 → Fin n))) => hb v)
  simp [D, Nat.mul_comm] at hs h ⊢
  omega
