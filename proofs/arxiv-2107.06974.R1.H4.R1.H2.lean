import OMAReductions.R_arxiv_2107_06974_R1_H4_R1

open OMA.S_arxiv_2107_06974 Finset Equiv

theorem OMA.solution : OMA.R_arxiv_2107_06974_R1_H4_R1.H2 := by
  intro n v q w π S hv hw hn hs
  classical
  let T := S.image π
  have ht : T.card = 4*q*v := by rw [card_image_of_injective _ π.injective,hs]
  let a := T.orderEmbOfFin ht
  let ix (i : Fin (4*q)) (j : Fin v) : Fin (4*q*v) :=
    ⟨i.val * v + j.val,by
      have := Nat.mul_le_mul_right v i.isLt
      rw [Nat.succ_mul] at this
      omega⟩
  let z (i : Fin (4*q)) (j : Fin v) := a (ix i j)
  have mono (i : Fin (4*q)) : StrictMono (z i) := by
    intro b c h
    exact a.strictMono (show (ix i b).val < (ix i c).val from Nat.add_lt_add_left h _)
  have sep (i j : Fin (4*q)) (h : i < j) (b c : Fin v) : z i b < z j c := by
    apply a.strictMono
    change i.val*v+b.val < j.val*v+c.val
    have hh := Nat.mul_le_mul_right v (show i.val+1 ≤ j.val from h)
    rw [Nat.succ_mul] at hh
    omega
  let b (i : Fin (4*q)) (j : Fin v) := (z i j).val / w
  let l : Fin v := ⟨0,hv⟩
  let r : Fin v := ⟨v-1,by omega⟩
  have left (i : Fin (4*q)) (j : Fin v) : b i l ≤ b i j :=
    Nat.div_le_div_right ((mono i).monotone (show l ≤ j from Nat.zero_le _))
  have right (i : Fin (4*q)) (j : Fin v) : b i j ≤ b i r :=
    Nat.div_le_div_right ((mono i).monotone (show j ≤ r by change j.val ≤ v-1; omega))
  let G := univ.filter (fun i => b i l = b i r)
  let B := univ.filter (fun i => ¬b i l = b i r)
  have step (i : Fin (4*q)) (hi : i ∈ B) (j : Fin (4*q)) (lt : i < j) :
      b i l < b j l :=
    ((left i r).lt_of_ne (mem_filter.mp hi).2).trans_le
      (Nat.div_le_div_right (sep i j lt r l).le)
  have bound : B.card ≤ 2*q := by
    rw [← card_range (2*q)]
    apply card_le_card_of_injOn (fun i => b i l)
    · intro i _
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hw).mpr ((z i l).isLt.trans_le hn))
    · intro i hi j hj eq
      exact le_antisymm (le_of_not_gt fun h => (step j hj i h).ne eq.symm)
        (le_of_not_gt fun h => (step i hi j h).ne eq)
  have len : q ≤ G.card := by
    have s : G.card + B.card = 4*q := by
      unfold G B
      rw [card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
    omega
  let t (i : Fin q) := G.orderEmbOfFin rfl (Fin.castLE len i)
  have ti : StrictMono t := (G.orderEmbOfFin rfl).strictMono.comp (Fin.strictMono_castLE len)
  have eq (i : Fin q) (j : Fin v) : b (t i) j = b (t i) l := by
    have h : b (t i) l = b (t i) r :=
      (mem_filter.mp (G.orderEmbOfFin_mem rfl (Fin.castLE len i))).2
    exact le_antisymm ((right _ _).trans h.ge) (left _ _)
  refine ⟨fun i j => π.symm (z (t i) j), ?_, fun i =>
    π.symm.injective.comp (mono _).injective, ?_, ?_⟩
  · intro i j
    have hz : z (t i) j ∈ T := T.orderEmbOfFin_mem ht _
    obtain ⟨x,hx,h⟩ := mem_image.mp hz
    change π.symm (z (t i) j) ∈ S
    rwa [← h,π.symm_apply_apply]
  · intro i j h x y
    simpa only [π.apply_symm_apply] using sep _ _ (ti h) x y
  · intro i x y
    simp only [π.apply_symm_apply]
    exact (eq i x).trans (eq i y).symm
