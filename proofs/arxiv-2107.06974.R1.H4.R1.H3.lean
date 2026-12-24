import OMAReductions.R_arxiv_2107_06974_R1_H4_R1

open OMA.S_arxiv_2107_06974 Finset Equiv

private theorem appendRows {n r m k w : ℕ} (π : Perm (Fin n)) (S : Finset (Fin n))
    (p : Fin r → Fin m → Fin n) (y : Fin r → Fin k → Fin n)
    (pm : ∀ a i, p a i ∈ S) (ym : ∀ a i, y a i ∈ S)
    (po : ∀ a, StrictMono (p a)) (yo : ∀ a, StrictMono (y a))
    (pi : Function.Injective (fun u : Fin r × Fin m => p u.1 u.2))
    (yi : Function.Injective (fun u : Fin r × Fin k => y u.1 u.2))
    (pp : ∀ a b i j, π (p a i) < π (p a j) ↔ π (p b i) < π (p b j))
    (yp : ∀ a b i j, π (y a i) < π (y a j) ↔ π (y b i) < π (y b j))
    (pb : ∀ a b i, (π (p a i)).val / w = (π (p b i)).val / w)
    (yb : ∀ a b i, (π (y a i)).val / w = (π (y b i)).val / w)
    (sep : ∀ a b i j, p a i < y b j)
    (dif : ∀ a i j, (π (p a i)).val / w ≠ (π (y a j)).val / w) :
    ∃ z : Fin r → Fin (m+k) → Fin n, (∀ a i, z a i ∈ S) ∧ (∀ a, StrictMono (z a)) ∧
      Function.Injective (fun u : Fin r × Fin (m+k) => z u.1 u.2) ∧
      (∀ a b i j, π (z a i) < π (z a j) ↔ π (z b i) < π (z b j)) ∧
      (∀ a b i, (π (z a i)).val / w = (π (z b i)).val / w) := by
  have cmp (a i j) : π (p a i) < π (y a j) ↔
      (π (p a i)).val / w < (π (y a j)).val / w := by
    exact ⟨fun h => (Nat.div_le_div_right h.le).lt_of_ne (dif a i j),
      fun h => lt_of_not_ge fun g => h.not_ge (Nat.div_le_div_right g)⟩
  have rev (a i j) : π (y a j) < π (p a i) ↔ ¬π (p a i) < π (y a j) := by
    rw [not_lt]
    exact ⟨fun h => h.le,fun h => h.lt_of_ne (π.injective.ne (sep a a i j).ne.symm)⟩
  refine ⟨fun a => Fin.append (p a) (y a),?_,?_,?_,?_,?_⟩
  · intro a i
    cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right,pm,ym]
  · intro a i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [Fin.append_left,Fin.append_right]
    · exact fun h => po a h
    · exact fun _ => sep _ _ _ _
    · rename_i x z
      intro h
      change m + x.val < z.val at h
      omega
    · exact fun h => yo a ((Fin.natAdd_lt_natAdd_iff _).mp h)
  · rintro ⟨a,i⟩ ⟨b,j⟩
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [Fin.append_left,Fin.append_right]
    · intro h
      exact congrArg (fun u : Fin r × Fin m => (u.1,Fin.castAdd k u.2))
        (@pi (a,_) (b,_) h)
    · exact fun h => False.elim ((sep _ _ _ _).ne h)
    · exact fun h => False.elim ((sep _ _ _ _).ne h.symm)
    · intro h
      exact congrArg (fun u : Fin r × Fin k => (u.1,Fin.natAdd m u.2))
        (@yi (a,_) (b,_) h)
  · intro a b i j
    cases i using Fin.addCases <;> cases j using Fin.addCases <;>
      simp only [Fin.append_left,Fin.append_right]
    · exact pp _ _ _ _
    · rw [cmp,cmp,pb a b,yb a b]
    · rw [rev,rev,cmp,cmp,pb a b,yb a b]
    · exact yp _ _ _ _
  · intro a b i
    cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right]
    · exact pb _ _ _
    · exact yb _ _ _

theorem OMA.solution : OMA.R_arxiv_2107_06974_R1_H4_R1.H3 := by
  intro n r m w D L π hr hw budget pick
  classical
  let bin (x : Fin n) := (π x).val / w
  have cap (b : ℕ) : (univ.filter (fun x => bin x = b)).card ≤ w := by
    rw [← card_range w]
    apply card_le_card_of_injOn (fun x => (π x).val % w)
    · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ hw)
    · intro x hx y hy eq
      have same : (π x).val / w = (π y).val / w :=
        (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      apply π.injective
      apply Fin.ext
      have t := Nat.mod_add_div (π x).val w
      change (π x).val % w = (π y).val % w at eq
      rw [eq,same,Nat.mod_add_div] at t
      exact t.symm
  suffices ∀ (k : ℕ) (T : Finset (Fin n)), (D + m*w)*k ≤ T.card →
      ∃ z : Fin r → Fin (m*k) → Fin n, (∀ a i, z a i ∈ T) ∧ (∀ a, StrictMono (z a)) ∧
        Function.Injective (fun u : Fin r × Fin (m*k) => z u.1 u.2) ∧
        (∀ a b i j, π (z a i) < π (z a j) ↔ π (z b i) < π (z b j)) ∧
        (∀ a b i, bin (z a i) = bin (z b i)) by
    obtain ⟨z,_,o,i,p,_⟩ := this L univ (by simpa using budget)
    exact ⟨z,o,i,p⟩
  intro k
  induction k with
  | zero =>
    intro T _
    rw [mul_zero]
    exact ⟨fun _ i => i.elim0,fun _ i => i.elim0,fun _ i => i.elim0,
      fun u => u.2.elim0,fun _ _ i => i.elim0,fun _ _ i => i.elim0⟩
  | succ k ih =>
    intro T ht
    rw [Nat.mul_succ] at ht
    have d : D ≤ T.card := by omega
    let a := T.orderEmbOfFin rfl
    let f := fun i : Fin D => a (Fin.castLE d i)
    let S := univ.image f
    have sub : S ⊆ T := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact T.orderEmbOfFin_mem rfl _
    have sz : S.card = D := by
      have fi : Function.Injective f := a.injective.comp (Fin.strictMono_castLE d).injective
      rw [card_image_of_injective _ fi,card_univ,Fintype.card_fin]
    have before (x y) (hx : x ∈ S) (hy : y ∈ T) (out : y ∉ S) : x < y := by
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      have h : y ∈ Set.range a := by rw [range_orderEmbOfFin]; exact hy
      obtain ⟨j,rfl⟩ := h
      have jd : D ≤ j.val := by
        by_contra! h
        exact out (mem_image.mpr ⟨⟨j,h⟩,mem_univ _,rfl⟩)
      exact a.strictMono (show (Fin.castLE d i).val < j.val from i.isLt.trans_le jd)
    obtain ⟨p,pm,po,pi,pp,pb⟩ := pick S sz
    let b := fun i => bin (p ⟨0,hr⟩ i)
    let U := (univ : Finset (Fin m)).biUnion fun i => univ.filter (fun x => bin x = b i)
    have small : U.card ≤ m*w := by
      refine card_biUnion_le.trans ?_
      exact (sum_le_sum (fun i _ => cap (b i))).trans (by simp)
    let V := T \ (S ∪ U)
    have large : (D + m*w)*k ≤ V.card := by
      refine le_trans ?_ (le_card_sdiff (S ∪ U) T)
      have := card_union_le S U
      omega
    obtain ⟨y,ym,yo,yi,yp,yb⟩ := ih V large
    rw [Nat.mul_succ, Nat.add_comm]
    refine appendRows π T p y (fun a i => sub (pm a i))
      (fun a i => (mem_sdiff.mp (ym a i)).1) po yo pi yi pp yp pb yb ?_ ?_
    · intro a c i j
      obtain ⟨h,out⟩ := mem_sdiff.mp (ym c j)
      exact before _ _ (pm a i) h (fun u => out (mem_union_left _ u))
    · intro a i j eq
      apply (mem_sdiff.mp (ym a j)).2
      apply mem_union_right
      exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr
        ⟨mem_univ _,eq.symm.trans (pb a ⟨0,hr⟩ i)⟩⟩
