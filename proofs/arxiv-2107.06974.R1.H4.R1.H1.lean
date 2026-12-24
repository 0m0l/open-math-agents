import OMAReductions.R_arxiv_2107_06974_R1_H4_R1

open OMA.S_arxiv_2107_06974 Finset Equiv

private theorem endChain {q n k : ℕ} (f : Fin q → Fin n) (x : Fin k → Fin q)
    (j : Fin q) (h : StrictMono (fun i => f (x i))) (lt : ∀ i, f (x i) < f j) :
    StrictMono (fun i => f (Fin.snoc (α := fun _ => Fin q) x j i)) := by
  intro u v huv
  induction u using Fin.lastCases with
  | last => exact False.elim ((Fin.le_last v).not_gt huv)
  | cast u =>
    induction v using Fin.lastCases with
    | last => simpa only [Fin.snoc_castSucc,Fin.snoc_last] using lt u
    | cast v => simpa only [Fin.snoc_castSucc] using h (show u < v from huv)

theorem OMA.solution : OMA.R_arxiv_2107_06974_R1_H4_R1.H1 := by
  intro n r q e m u hr hm size cover
  classical
  by_contra fail
  have short (d : Fin e) {k : ℕ} (x : Fin k → Fin q)
      (hx : ∀ a, StrictMono (fun i => u d a (x i))) : k < m := by
    by_contra! h
    let y : Fin m → Fin q := fun i => x (Fin.castLE h i)
    have hy (a : Fin r) : StrictMono (fun i => u d a (y i)) :=
      (hx a).comp (Fin.strictMono_castLE h)
    apply fail
    refine ⟨d,y,?_,hy⟩
    exact fun i j eq => (hy ⟨0,hr⟩).injective (congrArg (u d ⟨0,hr⟩) eq)
  let A (d : Fin e) (j : Fin q) : Set ℕ := {k | ∃ x : Fin k → Fin q,
    (∀ a, StrictMono (fun i => u d a (x i))) ∧ (∀ a i, u d a (x i) < u d a j)}
  have bound (d : Fin e) (j : Fin q) : BddAbove (A d j) := by
    refine ⟨m,?_⟩
    rintro k ⟨x,hx,_⟩
    exact (short d x hx).le
  let f (d : Fin e) (j : Fin q) := sSup (A d j)
  have extend (d : Fin e) (j : Fin q) :
      ∃ y : Fin (f d j + 1) → Fin q,
        (∀ a, StrictMono (fun i => u d a (y i))) ∧ (∀ a i, u d a (y i) ≤ u d a j) := by
    have ne : (A d j).Nonempty :=
      ⟨0,fun i => i.elim0,fun _ i => i.elim0,fun _ i => i.elim0⟩
    obtain ⟨x,xo,xl⟩ := (show f d j ∈ A d j from Nat.sSup_mem ne (bound d j))
    refine ⟨Fin.snoc (α := fun _ => Fin q) x j, fun a => endChain _ _ _ (xo a) (xl a),?_⟩
    intro a i
    induction i using Fin.lastCases with
    | last => simp only [Fin.snoc_last,le_refl]
    | cast i => simpa only [Fin.snoc_castSucc] using (xl a i).le
  have small (d : Fin e) (j : Fin q) : f d j < m-1 := by
    obtain ⟨y,yo,_⟩ := extend d j
    have := short d y yo
    omega
  have more (d : Fin e) (i j : Fin q) (h : ∀ a, u d a i < u d a j) : f d i < f d j := by
    obtain ⟨y,yo,yl⟩ := extend d i
    exact le_csSup (bound d j) (show f d i + 1 ∈ A d j from
      ⟨y,yo,fun a l => (yl a l).trans_lt (h a)⟩)
  let v : Fin q → Fin e → Fin (m-1) := fun i d => ⟨f d i, small d i⟩
  have inj : Function.Injective v := by
    intro i j eq
    by_contra h
    obtain ⟨d,c⟩ := cover i j h
    have t : f d i = f d j := congrArg Fin.val (congrFun eq d)
    exact c.elim (fun l => (more d i j l).ne t) (fun l => (more d j i l).ne t.symm)
  exact size.not_ge (by simpa only [Fintype.card_fin,Fintype.card_fun] using
    Fintype.card_le_of_injective v inj)
