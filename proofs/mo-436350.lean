import OMAStatements.S_mo_436350

open Nat Finset OMA.S_mo_436350

namespace OMA.X_mo_436350

private theorem combine_mod (N : ℕ) (hN : 0 < N) (l : List ℕ) (h : ∀ a ∈ l, a < N) :
    combine N l = l.sum % N := by
  induction l with
  | nil => simp [combine]
  | cons a l ih =>
    have ha := h a (List.mem_cons_self ..)
    have hl : ∀ x ∈ l, x < N := fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [combine, ih hl, List.sum_cons]
    have hm : l.sum % N < N := Nat.mod_lt _ hN
    have he : (a + l.sum % N) % N = (a + l.sum) % N :=
      (Nat.ModEq.refl a).add (Nat.mod_modEq _ _)
    refine Eq.trans ?_ he
    split_ifs with hs
    · calc
        _ = (a + l.sum % N - N) % N := (Nat.mod_eq_of_lt (by omega)).symm
        _ = _ := (Nat.mod_eq_sub_mod hs).symm
    · exact (Nat.mod_eq_of_lt (by omega)).symm

end OMA.X_mo_436350

open OMA.X_mo_436350

theorem OMA.solution : type_of% @OMA.S_mo_436350.main := by
  intro k p hp hc _
  dsimp only
  intro z hz hzN
  let N := (List.ofFn p).prod
  let a (i : Fin k) := lookup p hp hc i (z % p i)
  have hN : 0 < N := hz.trans hzN
  have ha (i : Fin k) : a i < N := by
    unfold a lookup N
    rw [List.ofFn_eq_map]
    exact Nat.chineseRemainderOfList_lt_prod _ p _ hc (fun j _ => hp j)
  have hac (i j : Fin k) :
      Nat.ModEq (p j) (a i) (if j = i then z % p i else 0) :=
    (Nat.chineseRemainderOfList _ p _ hc).property j (List.mem_finRange _)
  have hmod (j : Fin k) : Nat.ModEq (p j) (List.ofFn a).sum z := by
    rw [List.sum_ofFn]
    have hs := Nat.ModEq.sum (s := (univ : Finset (Fin k))) (fun i _ => hac i j)
    simp only [eq_comm (a := j), Finset.sum_ite_eq', Finset.mem_univ, if_true] at hs
    exact hs.trans (Nat.mod_modEq _ _)
  have heq : Nat.ModEq N (List.ofFn a).sum z := by
    unfold N
    rw [List.ofFn_eq_map]
    exact (Nat.modEq_list_map_prod_iff hc).2 fun j _ => hmod j
  have hcombine : combine N (List.ofFn a) = z := by
    rw [combine_mod N hN]
    · exact ((Nat.mod_modEq _ _).trans heq).eq_of_lt_of_lt (Nat.mod_lt _ hN) hzN
    · intro r hr
      rw [List.ofFn_eq_map, List.mem_map] at hr
      obtain ⟨i,_,rfl⟩ := hr
      exact ha i
  change (combine N (List.ofFn a) < (N+1)/2 ↔ 2*z < N)
  rw [hcombine]
  omega
