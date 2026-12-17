import OMAStatements.S_mo_124261
import Mathlib

namespace OMA.S_mo_124261.Pf

open OMA.S_mo_124261

theorem factor_mem {n r : ℕ} (R : Fin r → Word n) (p : Factor n r) :
    factor R p ∈ Subgroup.normalClosure (rels R) := by
  have hN := Subgroup.normalClosure_normal (s := rels R)
  have hr : FreeGroup.mk (R p.2.1) ∈ Subgroup.normalClosure (rels R) :=
    Subgroup.subset_normalClosure ⟨p.2.1, rfl⟩
  unfold factor
  split_ifs
  · exact hN.conj_mem _ hr _
  · exact hN.conj_mem _ (inv_mem hr) _

theorem prod_mem {n r : ℕ} (R : Fin r → Word n) (l : List (Factor n r)) :
    (l.map (factor R)).prod ∈ Subgroup.normalClosure (rels R) := by
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
  exact factor_mem R p

theorem exists_cert {n r : ℕ} (R : Fin r → Word n) (x : FreeGroup (Fin n))
    (hx : x ∈ Subgroup.normalClosure (rels R)) :
    ∃ l : List (Factor n r), (l.map (factor R)).prod = x := by
  unfold Subgroup.normalClosure at hx
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨b, ⟨j, rfl⟩, hc⟩ := Group.mem_conjugatesOfSet_iff.1 hy
    obtain ⟨c, rfl⟩ := isConj_iff.1 hc
    refine ⟨[(c.toWord, j, true)], ?_⟩
    simp [factor, FreeGroup.mk_toWord]
  | one => exact ⟨[], by simp⟩
  | mul y z _ _ hy hz =>
    obtain ⟨l1, h1⟩ := hy
    obtain ⟨l2, h2⟩ := hz
    exact ⟨l1 ++ l2, by simp [List.prod_append, h1, h2]⟩
  | inv y _ hy =>
    obtain ⟨l, h⟩ := hy
    refine ⟨(l.map (fun p => (p.1, p.2.1, !p.2.2))).reverse, ?_⟩
    rw [← h, List.prod_inv_reverse, List.map_reverse, List.map_map, List.map_map]
    congr 1
    congr 1
    apply List.map_congr_left
    intro p _
    obtain ⟨w, j, b⟩ := p
    cases b <;> simp [factor]

theorem phi_mk {n r : ℕ} (R : Fin r → Word n) (forward : Fin n → Word n)
    (φ : PresentedGroup (rels R) ≃* PresentedGroup (rels R))
    (hφ : ∀ i, φ (PresentedGroup.of i) = PresentedGroup.mk (rels R) (FreeGroup.mk (forward i)))
    (x : FreeGroup (Fin n)) :
    φ (PresentedGroup.mk (rels R) x) =
      PresentedGroup.mk (rels R) (FreeGroup.lift (fun j => FreeGroup.mk (forward j)) x) := by
  have : (φ.toMonoidHom.comp (PresentedGroup.mk (rels R))) =
      (PresentedGroup.mk (rels R)).comp (FreeGroup.lift (fun j => FreeGroup.mk (forward j))) := by
    ext i
    simp
    exact hφ i
  exact DFunLike.congr_fun this x

theorem mk_eq_one {n r : ℕ} (R : Fin r → Word n) (x : FreeGroup (Fin n)) :
    PresentedGroup.mk (rels R) x = 1 ↔ x ∈ Subgroup.normalClosure (rels R) :=
  QuotientGroup.eq_one_iff x

end OMA.S_mo_124261.Pf

open OMA.S_mo_124261 OMA.S_mo_124261.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_124261.main := by
  intro n r R forward φ hφ i
  set f := FreeGroup.lift (fun j => FreeGroup.mk (forward j)) with hf
  constructor
  · obtain ⟨x, hx⟩ := PresentedGroup.mk_surjective (rels R) (φ.symm (PresentedGroup.of i))
    have h1 : φ (PresentedGroup.mk (rels R) x) = PresentedGroup.of i := by
      rw [hx]; simp
    rw [phi_mk R forward φ hφ] at h1
    have h2 : PresentedGroup.mk (rels R) (f x * (FreeGroup.of i)⁻¹) = 1 := by
      rw [map_mul, map_inv, h1]; simp [PresentedGroup.of]
    obtain ⟨cert, hcert⟩ := exists_cert R _ ((mk_eq_one R _).1 h2)
    refine ⟨Encodable.encode (x.toWord, cert), ?_⟩
    simp [candidate, Encodable.encodek, FreeGroup.mk_toWord, ← hf, hcert]
  · intro k w hk
    unfold candidate at hk
    rcases hd : (Encodable.decode k : Option (Word n × List (Factor n r))) with _ | ⟨w', cert⟩
    · simp [hd] at hk
    · simp only [hd] at hk
      split_ifs at hk with hc
      cases hk
      have h2 := (mk_eq_one R _).2 (hc ▸ prod_mem R cert)
      rw [map_mul, map_inv, mul_inv_eq_one] at h2
      rw [MulEquiv.eq_symm_apply, phi_mk R forward φ hφ, h2]
      rfl
