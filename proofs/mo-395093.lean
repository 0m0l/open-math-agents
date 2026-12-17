import OMAStatements.S_mo_395093
import Mathlib

-- Problem: mo-395093
-- Upstream: https://mathoverflow.net/questions/395093
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_395093
open OMA.S_mo_395093

theorem cancel (G : Grp) (a b : G.carrier) :
    G.mul (G.inv a) (G.mul a b) = b := by
  rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]

theorem right (G : Grp) (a b : G.carrier) :
    G.mul a (G.mul (G.inv a) b) = b := by
  rw [← cancel G (G.inv a) (G.mul a (G.mul (G.inv a) b)),
    cancel G a, cancel G]

theorem unitR (G : Grp) (a : G.carrier) : G.mul a G.one = a := by
  rw [← G.mul_left_inv a, right]

theorem invProd (G : Grp) (a b : G.carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  symm
  rw [← cancel G (G.mul a b) (G.mul (G.inv b) (G.inv a)),
    G.mul_assoc a, right, show G.mul a (G.inv a) = G.one by
      rw [← unitR G (G.inv a), right], unitR]

def conjModule (G : Grp) : CrossedModule where
  H := G
  G := G
  bd := ⟨id, fun _ _ => rfl⟩
  act g h := G.mul (G.mul g h) (G.inv g)
  act_one h := by
    have e := G.mul_left_inv G.one
    rw [unitR] at e
    rw [G.one_mul, e, unitR]
  act_mul a b h := by simp only [invProd, G.mul_assoc]
  act_hom a b c := by simp only [G.mul_assoc, cancel]
  equivariant _ _ := rfl
  peiffer _ _ := rfl

theorem extP {n} {p q : Perm n} (h : ∀ x, p.toFun x = q.toFun x) : p = q := by
  have k : p.invFun = q.invFun := by
    funext x
    calc
      _ = p.invFun (q.toFun (q.invFun x)) := by rw [q.right_inv]
      _ = _ := by rw [← h, p.left_inv]
  cases p
  cases q
  have e := funext h
  simp only [Perm.mk.injEq] at *
  exact ⟨e, k⟩

theorem graph {n} (i : Nat) (x : Fin n) :
    let y := (adjTrans n i).toFun x
    (x.val = i ∧ i+1 < n ∧ y.val = i+1) ∨
    (x.val = i+1 ∧ y.val = i) ∨
    ((x.val ≠ i ∨ n ≤ i+1) ∧ x.val ≠ i+1 ∧ y = x) := by
  dsimp only [adjTrans]
  split
  · rename_i h
    exact Or.inl ⟨h.1, h.2, rfl⟩
  · split
    · rename_i h
      exact Or.inr (Or.inl ⟨h.1, rfl⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega, rfl⟩)

theorem far (n i j : Nat) (h : i + 2 ≤ j ∨ j + 2 ≤ i) :
    Perm.comp (adjTrans n i) (adjTrans n j) = Perm.comp (adjTrans n j) (adjTrans n i) := by
  apply extP
  intro x
  apply Fin.ext
  simp only [Perm.comp]
  have a := graph i x
  have b := graph j x
  have c := graph i ((adjTrans n j).toFun x)
  have d := graph j ((adjTrans n i).toFun x)
  omega

theorem braid (n i : Nat) (h : i + 2 < n) :
    Perm.comp (Perm.comp (adjTrans n i) (adjTrans n (i + 1))) (adjTrans n i) =
      Perm.comp (Perm.comp (adjTrans n (i + 1)) (adjTrans n i)) (adjTrans n (i + 1)) := by
  apply extP
  intro x
  apply Fin.ext
  simp only [Perm.comp]
  have a := graph i x
  have b := graph (i+1) x
  have c := graph i ((adjTrans n (i+1)).toFun x)
  have d := graph (i+1) ((adjTrans n i).toFun x)
  have e := graph i ((adjTrans n (i+1)).toFun ((adjTrans n i).toFun x))
  have f := graph (i+1) ((adjTrans n i).toFun ((adjTrans n (i+1)).toFun x))
  omega

theorem app (n : Nat) (u v : List Nat) :
    evalWord n (u ++ v) = Perm.comp (evalWord n v) (evalWord n u) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [List.cons_append, evalWord, ih]
    rfl

theorem sound {n : Nat} {u v : List Nat} (s : Braid2Step n u v) :
    evalWord n u = evalWord n v := by
  cases s with
  | far a b i j h =>
    simp only [app]
    rw [show evalWord n [i,j] = evalWord n [j,i] from (far n i j h).symm]
  | r3 a b i h =>
    simp only [app]
    rw [show evalWord n [i,i+1,i] = evalWord n [i+1,i,i+1] from braid n i h]

end OMA.Aux_mo_395093

open OMA.S_mo_395093 OMA.Aux_mo_395093

theorem OMA.solution : type_of% @OMA.S_mo_395093.main := by
  refine ⟨?_, ⟨fun G => ⟨conjModule G, rfl⟩, ?_, ?_, far, braid⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro M
    refine ⟨?_, ?_, fun g h => ⟨M.act g h, M.equivariant g h⟩⟩
    · intro a b c d hab hcd
      simp only [TwoMor.tgt] at hab hcd
      simp only [TwoMor.tgt, TwoMor.hcomp, TwoMor.vcomp, ← hab, ← hcd,
        M.bd.map_mul, M.equivariant, M.act_mul, M.peiffer, M.act_hom,
        M.G.mul_assoc, M.H.mul_assoc, cancel, and_self]
    · intro a b ha
      have e := M.peiffer a b
      rw [ha, M.act_one] at e
      exact (show M.H.mul b a = M.H.mul a b by
        conv => lhs; rw [e, M.H.mul_assoc, M.H.mul_left_inv, unitR]).symm
  · intro n
    refine ⟨fun p => ⟨p.invFun, p.toFun, p.right_inv, p.left_inv⟩,
      fun _ _ _ => rfl, fun _ => rfl, fun p => extP p.left_inv⟩
  · intro n i
    exact extP (adjTrans n i).left_inv
  · intro n u v p
    induction p with
    | refl => rfl
    | step s _ ih => exact (sound s).trans ih
  · refine ⟨[1,0,1,2,1,0], [0,1,2,0,1,0], by decide,
      .r3 [] [2,1,0] 0 (by decide), ?_, .far [0,1] [1,0] 0 2 (by decide), ?_⟩
    · exact .step (.r3 [1,0] [0] 1 (by decide))
        (.step (.far [1] [1,2,0] 0 2 (by decide))
        (.step (.far [1,2,0,1] [] 2 0 (by decide))
        (.step (.r3 [1,2] [2] 0 (by decide))
        (.step (.r3 [] [0,1,2] 1 (by decide)) (.refl _)))))
    · exact .step (.r3 [0,1,2] [] 0 (by decide))
        (.step (.r3 [0] [0,1] 1 (by decide))
        (.step (.far [] [1,2,0,1] 0 2 (by decide))
        (.step (.far [2,0,1] [1] 2 0 (by decide))
        (.step (.r3 [2] [2,1] 0 (by decide))
        (.step (.r3 [2,1,0] [] 1 (by decide))
        (.step (.far [2,1] [1,2] 0 2 (by decide)) (.refl _)))))))
  · refine ⟨fun p => (p.1 + 1, p.2), fun p => (p.1 - 1, p.2),
      fun _ => rfl, ?_, ?_, ⟨(0,0,0), by decide⟩, ⟨(0,0,0), by decide⟩⟩
    · intro p
      simp
    · intro p
      simp
  · exact ⟨fun p => (-p.1, p.2), fun _ => rfl, fun p => by simp,
      ⟨(1,0,0), by decide⟩⟩
