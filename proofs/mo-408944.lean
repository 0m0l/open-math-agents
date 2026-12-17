import OMAStatements.S_mo_408944

/-! A single vertex of maximum out-degree gives the required boundary. -/

-- Credit: @joce

open Finset SimpleGraph

theorem OMA.solution : type_of% @OMA.S_mo_408944.main := by
  intro V E _ _ _ G _ src dst hconn hedges _ hbalance H N
  classical
  let out (v : V) := #{e : E | src e = v}
  obtain ⟨u⟩ := hconn.nonempty
  obtain ⟨v, _, hmax⟩ := (univ : Finset V).exists_max_image out ⟨u, mem_univ _⟩
  let S : Set V := {v}
  have hS : (G.induce S).Connected := by
    let : Nonempty S := ⟨⟨v, rfl⟩⟩
    let : Subsingleton S := ⟨fun a b => Subtype.ext (a.2.trans b.2.symm)⟩
    exact Connected.of_subsingleton
  have hcut : Nat.card {e : E // src e ∈ S ∧ dst e ∉ S} = out v := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    unfold out
    congr 1
    ext e
    simp only [mem_filter, mem_univ, true_and, S, Set.mem_singleton_iff]
    exact ⟨And.left, fun he => ⟨he, fun he' => (hedges e).ne (he.trans he'.symm)⟩⟩
  refine ⟨S, hS, ?_⟩
  rw [hcut]
  calc
    N = ∑ w ∈ H, 2 * out w := by
      unfold N
      apply sum_congr rfl
      intro w _
      rw [← hbalance w, two_mul]
    _ ≤ ∑ _w ∈ H, 2 * out v :=
      sum_le_sum (fun w _ => Nat.mul_le_mul_left _ (hmax w (mem_univ _)))
    _ = 2 * #H * out v := by simp only [sum_const, smul_eq_mul]; ring
