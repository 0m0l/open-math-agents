import OMAStatements.S_mo_130123

open OMA.S_mo_130123

namespace OMA.P_mo_130123

private lemma consBit_zero (b : Bool) (s : Stream) : consBit b s 0 = b := rfl

private lemma tail_consBit (b : Bool) (s : Stream) : tail (consBit b s) = s := rfl

private lemma consBit_eta (s : Stream) : consBit (s 0) (tail s) = s := by
  funext n
  cases n <;> rfl

private lemma consBit_inj {b₁ b₂ : Bool} {s₁ s₂ : Stream}
    (h : consBit b₁ s₁ = consBit b₂ s₂) : b₁ = b₂ ∧ s₁ = s₂ := by
  constructor
  · exact congrFun h 0
  · funext n
    exact congrFun h (n + 1)

private lemma consBit_false_allZeros : consBit false allZeros = allZeros := by
  funext n
  cases n <;> rfl

private lemma boundary_ne_allZeros : ∀ p : List Bool, boundary p ≠ allZeros
  | [] => fun h => by
    have h0 := congrFun h 0
    simp [boundary, consBit, allZeros] at h0
  | b :: p => fun h => by
    have ht : tail (boundary (b :: p)) = tail allZeros := congrArg tail h
    exact boundary_ne_allZeros p ht

private lemma boundary_injective : Function.Injective boundary := by
  intro a₁
  induction a₁ with
  | nil =>
    intro a₂ h
    cases a₂ with
    | nil => rfl
    | cons b p =>
      rcases consBit_inj h with ⟨_, hs⟩
      exact False.elim (boundary_ne_allZeros p hs.symm)
  | cons b₁ p₁ ih =>
    intro a₂ h
    cases a₂ with
    | nil =>
      rcases consBit_inj h with ⟨_, hs⟩
      exact False.elim (boundary_ne_allZeros p₁ hs)
    | cons b₂ p₂ =>
      rcases consBit_inj h with ⟨hb, hs⟩
      subst hb
      exact congrArg (List.cons b₁) (ih hs)

private lemma numLeaves_pos : ∀ t : Shape, 0 < t.numLeaves
  | .nil => Nat.zero_lt_one
  | .node _ l r => Nat.add_pos_left (numLeaves_pos l) r.numLeaves

private lemma codec_node_consBit_false (l r : Shape) (s : Stream) :
    codec (node l r) (consBit false s) =
      (finSumFinEquiv (.inl (codec l s).1), (codec l s).2) := rfl

private lemma codec_node_consBit_true (l r : Shape) (s : Stream) :
    codec (node l r) (consBit true s) =
      (finSumFinEquiv (.inr (codec r s).1), (codec r s).2) := rfl

private lemma codec_node_symm_inl (l r : Shape) (i : Fin l.numLeaves) (s : Stream) :
    (codec (node l r)).symm (finSumFinEquiv (.inl i), s) =
      consBit false ((codec l).symm (i, s)) := by
  apply (codec (node l r)).injective
  rw [Equiv.apply_symm_apply, codec_node_consBit_false, Equiv.apply_symm_apply]
  rfl

private lemma codec_node_symm_inr (l r : Shape) (i : Fin r.numLeaves) (s : Stream) :
    (codec (node l r)).symm (finSumFinEquiv (.inr i), s) =
      consBit true ((codec r).symm (i, s)) := by
  apply (codec (node l r)).injective
  rw [Equiv.apply_symm_apply, codec_node_consBit_true, Equiv.apply_symm_apply]
  rfl

private lemma focus_consBit_false (b : Bool) (g : Equiv.Perm Stream) (s : Stream) :
    focus b g (consBit false s) = consBit false (if b then s else g s) := by
  cases b <;> simp [focus, splitBit, consBit, tail_consBit]

private lemma focus_consBit_true (b : Bool) (g : Equiv.Perm Stream) (s : Stream) :
    focus b g (consBit true s) = consBit true (if b then g s else s) := by
  cases b <;> simp [focus, splitBit, consBit, tail_consBit]

private lemma focus_one (b : Bool) : focus b (1 : Equiv.Perm Stream) = 1 := by
  ext s
  rw [← consBit_eta s]
  cases h : s 0 <;> simp [focus_consBit_false, focus_consBit_true]

private lemma focus_mul (b : Bool) (g h : Equiv.Perm Stream) :
    focus b (g * h) = focus b g * focus b h := by
  ext s
  rw [← consBit_eta s]
  cases h0 : s 0 <;> cases b <;>
    simp [focus_consBit_false, focus_consBit_true, Equiv.Perm.mul_apply]

private lemma focus_inv (b : Bool) (g : Equiv.Perm Stream) :
    focus b g⁻¹ = (focus b g)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← focus_mul, inv_mul_cancel, focus_one]

private lemma focus_mem_thompsonF (b : Bool) {g : Equiv.Perm Stream} (hg : g ∈ thompsonF) :
    focus b g ∈ thompsonF := by
  refine Subgroup.closure_induction
    (p := fun x _ => focus b x ∈ thompsonF) ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨p, rfl⟩
    exact Subgroup.subset_closure ⟨b :: p, rfl⟩
  · rw [focus_one]
    exact thompsonF.one_mem
  · intro x y _ _ hx hy
    rw [focus_mul]
    exact thompsonF.mul_mem hx hy
  · intro x _ hx
    rw [focus_inv]
    exact thompsonF.inv_mem hx

private lemma treePair_refl (T : Shape) : treePair T T rfl = Equiv.refl Stream := by
  ext s
  simp [treePair]

private lemma treePair_trans (T U V : Shape)
    (h₁ : T.numLeaves = U.numLeaves) (h₂ : U.numLeaves = V.numLeaves) :
    (treePair T U h₁).trans (treePair U V h₂) = treePair T V (h₁.trans h₂) := by
  apply Equiv.ext
  intro s
  simp only [treePair, Equiv.trans_apply, Equiv.apply_symm_apply]
  congr 1

private lemma treePair_symm (T U : Shape) (h : T.numLeaves = U.numLeaves) :
    (treePair T U h).symm = treePair U T h.symm := by
  ext s
  simp [treePair]

private lemma treePair_node_left (L L' R : Shape) (h : L.numLeaves = L'.numLeaves)
    (h' : (node L R).numLeaves = (node L' R).numLeaves) :
    treePair (node L R) (node L' R) h' = focus false (treePair L L' h) := by
  apply Equiv.ext
  intro s
  rw [← consBit_eta s]
  cases s 0
  · rw [focus_consBit_false]
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply (codec (node L' R)).injective
    simp only [treePair, Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [codec_node_consBit_false, codec_node_consBit_false, Equiv.apply_symm_apply]
    apply Prod.ext
    · apply Fin.ext
      rfl
    · rfl
  · rw [focus_consBit_true]
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply (codec (node L' R)).injective
    simp only [treePair, Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [codec_node_consBit_true, codec_node_consBit_true]
    apply Prod.ext
    · apply Fin.ext
      exact congrArg (· + ((codec R (tail s)).1.val)) h
    · rfl

private lemma treePair_node_right (L R R' : Shape) (h : R.numLeaves = R'.numLeaves)
    (h' : (node L R).numLeaves = (node L R').numLeaves) :
    treePair (node L R) (node L R') h' = focus true (treePair R R' h) := by
  apply Equiv.ext
  intro s
  rw [← consBit_eta s]
  cases s 0
  · rw [focus_consBit_false]
    simp only [↓reduceIte]
    apply (codec (node L R')).injective
    simp only [treePair, Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [codec_node_consBit_false, codec_node_consBit_false]
    apply Prod.ext
    · apply Fin.ext
      rfl
    · rfl
  · rw [focus_consBit_true]
    simp only [↓reduceIte]
    apply (codec (node L R')).injective
    simp only [treePair, Equiv.trans_apply, Equiv.apply_symm_apply]
    rw [codec_node_consBit_true, codec_node_consBit_true, Equiv.apply_symm_apply]
    apply Prod.ext
    · apply Fin.ext
      rfl
    · rfl

private lemma treePair_assoc_00 (L M R : Shape)
    (h : (node (node L M) R).numLeaves = (node L (node M R)).numLeaves) (t : Stream) :
    treePair (node (node L M) R) (node L (node M R)) h
      (consBit false (consBit false t)) = consBit false t := by
  apply (codec (node L (node M R))).injective
  rw [treePair, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [codec_node_consBit_false, codec_node_consBit_false, codec_node_consBit_false]
  apply Prod.ext
  · apply Fin.ext
    rfl
  · rfl

private lemma treePair_assoc_01 (L M R : Shape)
    (h : (node (node L M) R).numLeaves = (node L (node M R)).numLeaves) (t : Stream) :
    treePair (node (node L M) R) (node L (node M R)) h
      (consBit false (consBit true t)) = consBit true (consBit false t) := by
  apply (codec (node L (node M R))).injective
  rw [treePair, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [codec_node_consBit_false, codec_node_consBit_true]
  rw [codec_node_consBit_true, codec_node_consBit_false]
  apply Prod.ext
  · apply Fin.ext
    rfl
  · rfl

private lemma treePair_assoc_1 (L M R : Shape)
    (h : (node (node L M) R).numLeaves = (node L (node M R)).numLeaves) (t : Stream) :
    treePair (node (node L M) R) (node L (node M R)) h
      (consBit true t) = consBit true (consBit true t) := by
  apply (codec (node L (node M R))).injective
  rw [treePair, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [codec_node_consBit_true, codec_node_consBit_true, codec_node_consBit_true]
  apply Prod.ext
  · apply Fin.ext
    exact Nat.add_assoc L.numLeaves M.numLeaves ((codec R t).1.val)
  · rfl

private lemma treePair_assoc (L M R : Shape)
    (h : (node (node L M) R).numLeaves = (node L (node M R)).numLeaves) :
    treePair (node (node L M) R) (node L (node M R)) h = rootAssociator := by
  apply Equiv.ext
  intro s
  cases h0 : s 0
  · cases h1 : s 1
    · have hs : s = consBit false (consBit false (tail (tail s))) := by
        funext n
        cases n with
        | zero => exact h0
        | succ n =>
          cases n with
          | zero => exact h1
          | succ n => rfl
      rw [hs, treePair_assoc_00 L M R h, rootAssociator, treePair_assoc_00]
    · have hs : s = consBit false (consBit true (tail (tail s))) := by
        funext n
        cases n with
        | zero => exact h0
        | succ n =>
          cases n with
          | zero => exact h1
          | succ n => rfl
      rw [hs, treePair_assoc_01 L M R h, rootAssociator, treePair_assoc_01]
  · have hs : s = consBit true (tail s) := by
      funext n
      cases n with
      | zero => exact h0
      | succ n => rfl
    rw [hs, treePair_assoc_1 L M R h, rootAssociator, treePair_assoc_1]

private lemma RightRotation_numLeaves {a : List Bool} {T U : Shape}
    (h : RightRotation a T U) : T.numLeaves = U.numLeaves := by
  induction h with
  | top L M R => simp [BinaryTree.numLeaves, Nat.add_assoc]
  | left R _ ih => simp [BinaryTree.numLeaves, ih]
  | right L _ ih => simp [BinaryTree.numLeaves, ih]

private lemma RightRotation_treePair {a : List Bool} {T U : Shape}
    (h : RightRotation a T U) : treePair T U (RightRotation_numLeaves h) = atAddress a := by
  induction h with
  | top L M R => exact treePair_assoc L M R _
  | left R h' ih =>
    rw [treePair_node_left _ _ R (RightRotation_numLeaves h'), ih]
    rfl
  | right L h' ih =>
    rw [treePair_node_right L _ _ (RightRotation_numLeaves h'), ih]
    rfl

private def rightComb : ℕ → Shape
  | 0 => .nil
  | n + 1 => node .nil (rightComb n)

private lemma rightComb_numLeaves (n : ℕ) : (rightComb n).numLeaves = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [rightComb, BinaryTree.numLeaves, ih]
    omega

private lemma treePair_rightComb_append (a b : ℕ) :
    treePair (node (rightComb a) (rightComb b)) (rightComb (a + b + 1))
      (by simp [BinaryTree.numLeaves, rightComb_numLeaves]; omega) ∈ thompsonF := by
  induction a with
  | zero =>
    have h1 : rightComb (0 + b + 1) = node (rightComb 0) (rightComb b) := by
      simp [rightComb]
    have h2 : treePair (node (rightComb 0) (rightComb b))
        (node (rightComb 0) (rightComb b)) rfl ∈ thompsonF := by
      rw [treePair_refl]
      exact thompsonF.one_mem
    convert h2 using 2
  | succ a ih =>
    have hstep1 : treePair (node (node .nil (rightComb a)) (rightComb b))
        (node .nil (node (rightComb a) (rightComb b)))
        (by simp [BinaryTree.numLeaves, Nat.add_assoc]) = rootAssociator :=
      treePair_assoc .nil (rightComb a) (rightComb b) _
    have hmem1 : treePair (node (node .nil (rightComb a)) (rightComb b))
        (node .nil (node (rightComb a) (rightComb b)))
        (by simp [BinaryTree.numLeaves, Nat.add_assoc]) ∈ thompsonF := by
      rw [hstep1]
      exact Subgroup.subset_closure ⟨[], rfl⟩
    have hmem2 : treePair (node .nil (node (rightComb a) (rightComb b)))
        (node .nil (rightComb (a + b + 1)))
        (by simp [BinaryTree.numLeaves, rightComb_numLeaves]; omega) ∈ thompsonF := by
      rw [treePair_node_right .nil _ _ (by simp [BinaryTree.numLeaves, rightComb_numLeaves]; omega)]
      exact focus_mem_thompsonF true ih
    have hcomp := treePair_trans
      (node (node .nil (rightComb a)) (rightComb b))
      (node .nil (node (rightComb a) (rightComb b)))
      (node .nil (rightComb (a + b + 1)))
      (by simp [BinaryTree.numLeaves, Nat.add_assoc])
      (by simp [BinaryTree.numLeaves, rightComb_numLeaves]; omega)
    have htarget : node .nil (rightComb (a + b + 1)) = rightComb (a + 1 + b + 1) := by
      have : a + 1 + b + 1 = (a + b + 1) + 1 := by omega
      rw [this]
      rfl
    have hprod : (treePair (node (node .nil (rightComb a)) (rightComb b))
        (node .nil (node (rightComb a) (rightComb b)))
        (by simp [BinaryTree.numLeaves, Nat.add_assoc])).trans
        (treePair (node .nil (node (rightComb a) (rightComb b)))
          (node .nil (rightComb (a + b + 1)))
          (by simp [BinaryTree.numLeaves, rightComb_numLeaves]; omega)) ∈ thompsonF := by
      exact thompsonF.mul_mem hmem2 hmem1
    rw [hcomp] at hprod
    convert hprod using 2
    · rfl
    · exact htarget.symm

private lemma treePair_to_rightComb (T : Shape) :
    treePair T (rightComb (T.numLeaves - 1))
      (by rw [rightComb_numLeaves]; have := numLeaves_pos T; omega) ∈ thompsonF := by
  induction T with
  | nil =>
    have h : treePair .nil (rightComb ((BinaryTree.nil : Shape).numLeaves - 1))
        (by rw [rightComb_numLeaves]; rfl) = Equiv.refl Stream :=
      treePair_refl .nil
    rw [h]
    exact thompsonF.one_mem
  | node u L R ihL ihR =>
    cases u
    have hLpos := numLeaves_pos L
    have hRpos := numLeaves_pos R
    have h1 : treePair (node L R) (node (rightComb (L.numLeaves - 1)) R)
        (by simp [BinaryTree.numLeaves, rightComb_numLeaves]; omega) ∈ thompsonF := by
      rw [treePair_node_left L _ R (by rw [rightComb_numLeaves]; omega)]
      exact focus_mem_thompsonF false ihL
    have h2 : treePair (node (rightComb (L.numLeaves - 1)) R)
        (node (rightComb (L.numLeaves - 1)) (rightComb (R.numLeaves - 1)))
        (by simp [BinaryTree.numLeaves, rightComb_numLeaves]; omega) ∈ thompsonF := by
      rw [treePair_node_right _ R _ (by rw [rightComb_numLeaves]; omega)]
      exact focus_mem_thompsonF true ihR
    have h3 : treePair (node (rightComb (L.numLeaves - 1)) (rightComb (R.numLeaves - 1)))
        (rightComb ((L.numLeaves - 1) + (R.numLeaves - 1) + 1))
        (by simp [BinaryTree.numLeaves, rightComb_numLeaves]; omega) ∈ thompsonF :=
      treePair_rightComb_append (L.numLeaves - 1) (R.numLeaves - 1)
    have h12 : treePair (node L R)
        (node (rightComb (L.numLeaves - 1)) (rightComb (R.numLeaves - 1)))
        (by simp [BinaryTree.numLeaves, rightComb_numLeaves]; omega) ∈ thompsonF := by
      rw [← treePair_trans (node L R) (node (rightComb (L.numLeaves - 1)) R)
        (node (rightComb (L.numLeaves - 1)) (rightComb (R.numLeaves - 1)))
        (by simp [BinaryTree.numLeaves, rightComb_numLeaves]; omega)
        (by simp [BinaryTree.numLeaves, rightComb_numLeaves]; omega)]
      exact thompsonF.mul_mem h2 h1
    have h123 : treePair (node L R)
        (rightComb ((L.numLeaves - 1) + (R.numLeaves - 1) + 1))
        (by simp [BinaryTree.numLeaves, rightComb_numLeaves]; omega) ∈ thompsonF := by
      rw [← treePair_trans (node L R)
        (node (rightComb (L.numLeaves - 1)) (rightComb (R.numLeaves - 1)))
        (rightComb ((L.numLeaves - 1) + (R.numLeaves - 1) + 1))
        (by simp [BinaryTree.numLeaves, rightComb_numLeaves]; omega)
        (by simp [BinaryTree.numLeaves, rightComb_numLeaves]; omega)]
      exact thompsonF.mul_mem h3 h12
    have hidx : (L.numLeaves - 1) + (R.numLeaves - 1) + 1 = (node L R).numLeaves - 1 := by
      simp [BinaryTree.numLeaves]
      omega
    convert h123 using 2
    exact congrArg rightComb hidx.symm

private lemma treePair_mem_thompsonF (T U : Shape) (h : T.numLeaves = U.numLeaves) :
    treePair T U h ∈ thompsonF := by
  have hT := treePair_to_rightComb T
  have hU := treePair_to_rightComb U
  have hU' : treePair (rightComb (T.numLeaves - 1)) U
      (by rw [rightComb_numLeaves, ← h]; have := numLeaves_pos T; omega) ∈ thompsonF := by
    have hsym := thompsonF.inv_mem hU
    change (treePair U (rightComb (U.numLeaves - 1)) _).symm ∈ thompsonF at hsym
    rw [treePair_symm] at hsym
    convert hsym using 2
    rw [h]
  rw [← treePair_trans T (rightComb (T.numLeaves - 1)) U
    (by rw [rightComb_numLeaves]; have := numLeaves_pos T; omega)
    (by rw [rightComb_numLeaves, ← h]; have := numLeaves_pos T; omega)]
  exact thompsonF.mul_mem hU' hT

private lemma treePair_eq_refl_imp_eq :
    ∀ {T U : Shape} (h : T.numLeaves = U.numLeaves),
      treePair T U h = Equiv.refl Stream → T = U := by
  intro T
  induction T with
  | nil =>
    intro U h _
    cases U with
    | nil => rfl
    | node u L R =>
      have hL := numLeaves_pos L
      have hR := numLeaves_pos R
      simp [BinaryTree.numLeaves] at h
      omega
  | node u₁ L₁ R₁ ihL ihR =>
    intro U h htp
    cases u₁
    cases U with
    | nil =>
      have hL := numLeaves_pos L₁
      have hR := numLeaves_pos R₁
      simp [BinaryTree.numLeaves] at h
      omega
    | node u₂ L₂ R₂ =>
      cases u₂
      have hcodec : ∀ s : Stream,
          (codec (node L₂ R₂) s).1.val = (codec (node L₁ R₁) s).1.val := by
        intro s
        have hs : treePair (node L₁ R₁) (node L₂ R₂) h s = s := by
          rw [htp]; rfl
        have hs' := congrArg (codec (node L₂ R₂)) hs
        simp only [treePair, Equiv.trans_apply, Equiv.apply_symm_apply,
          Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply] at hs'
        have hval := congrArg (fun p => p.1.val) hs'
        change ((finCongr h) ((codec (node L₁ R₁)) s).1).val = ((codec (node L₂ R₂)) s).1.val at hval
        rw [finCongr_apply, Fin.val_cast] at hval
        exact hval.symm
      have hL_le : L₁.numLeaves ≤ L₂.numLeaves := by
        have hL₁pos := numLeaves_pos L₁
        let i₀ : Fin L₁.numLeaves := ⟨L₁.numLeaves - 1, by omega⟩
        let s : Stream := consBit false ((codec L₁).symm (i₀, allZeros))
        have hval := hcodec s
        rw [codec_node_consBit_false, codec_node_consBit_false, Equiv.apply_symm_apply] at hval
        simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, i₀] at hval
        have hlt := (codec L₂ ((codec L₁).symm (i₀, allZeros))).1.isLt
        omega
      have hL_ge : L₂.numLeaves ≤ L₁.numLeaves := by
        have hL₂pos := numLeaves_pos L₂
        let i₀ : Fin L₂.numLeaves := ⟨L₂.numLeaves - 1, by omega⟩
        let s : Stream := consBit false ((codec L₂).symm (i₀, allZeros))
        have hval := hcodec s
        rw [codec_node_consBit_false, codec_node_consBit_false, Equiv.apply_symm_apply] at hval
        simp only [finSumFinEquiv_apply_left, Fin.val_castAdd, i₀] at hval
        have hlt := (codec L₁ ((codec L₂).symm (i₀, allZeros))).1.isLt
        omega
      have hL : L₁.numLeaves = L₂.numLeaves := le_antisymm hL_le hL_ge
      have hR : R₁.numLeaves = R₂.numLeaves := by
        simp [BinaryTree.numLeaves] at h
        omega
      have hLR : (node L₁ R₁).numLeaves = (node L₂ R₁).numLeaves := by
        simp [BinaryTree.numLeaves, hL]
      have hRR : (node L₂ R₁).numLeaves = (node L₂ R₂).numLeaves := by
        simp [BinaryTree.numLeaves, hR]
      have hstep : treePair (node L₁ R₁) (node L₂ R₂) h =
          (treePair (node L₁ R₁) (node L₂ R₁) hLR).trans
            (treePair (node L₂ R₁) (node L₂ R₂) hRR) :=
        (treePair_trans (node L₁ R₁) (node L₂ R₁) (node L₂ R₂) hLR hRR).symm
      have htpL : treePair L₁ L₂ hL = Equiv.refl Stream := by
        apply Equiv.ext
        intro s
        have hs : treePair (node L₁ R₁) (node L₂ R₂) h (consBit false s) = consBit false s := by
          rw [htp]; rfl
        rw [hstep, Equiv.trans_apply, treePair_node_left L₁ L₂ R₁ hL hLR,
          treePair_node_right L₂ R₁ R₂ hR hRR, focus_consBit_false, focus_consBit_false] at hs
        simp only [Bool.false_eq_true, ↓reduceIte] at hs
        exact (consBit_inj hs).2
      have htpR : treePair R₁ R₂ hR = Equiv.refl Stream := by
        apply Equiv.ext
        intro s
        have hs : treePair (node L₁ R₁) (node L₂ R₂) h (consBit true s) = consBit true s := by
          rw [htp]; rfl
        rw [hstep, Equiv.trans_apply, treePair_node_left L₁ L₂ R₁ hL hLR,
          treePair_node_right L₂ R₁ R₂ hR hRR, focus_consBit_true, focus_consBit_true] at hs
        simp only [Bool.false_eq_true, ↓reduceIte] at hs
        exact (consBit_inj hs).2
      rw [ihL hL htpL, ihR hR htpR]

private lemma shapeElement_injective (R : Shape) : Function.Injective (shapeElement R) := by
  intro T U h
  have h1 : treePair T.val U.val (T.property.symm.trans U.property) = Equiv.refl Stream := by
    rw [← treePair_trans T.val R U.val T.property.symm U.property, ← treePair_symm R T.val T.property]
    change (shapeElement R T).symm.trans (shapeElement R U) = Equiv.refl Stream
    rw [h]
    exact Equiv.symm_trans_self _
  exact Subtype.ext (treePair_eq_refl_imp_eq _ h1)

private noncomputable def shapeEquiv (R : Shape) : FixedShape R ≃ GroupShape R :=
  Equiv.ofBijective
    (fun T => ⟨⟨shapeElement R T, treePair_mem_thompsonF R T.val T.property⟩, ⟨T, rfl⟩⟩)
    (by
      constructor
      · intro T U h
        have hval : shapeElement R T = shapeElement R U :=
          congrArg (fun x : GroupShape R => x.val.val) h
        exact shapeElement_injective R hval
      · rintro ⟨⟨f, hf⟩, ⟨T, hT⟩⟩
        refine ⟨T, ?_⟩
        ext : 2
        exact hT)

private lemma shapeEquiv_val (R : Shape) (T : FixedShape R) :
    (shapeEquiv R T).val.val = shapeElement R T := rfl

private lemma shapeElement_keyPoint (R : Shape) (T : FixedShape R) (j : Fin R.numLeaves) :
    shapeElement R T (keyPoint R j) = keyPoint T.val (finCongr T.property j) := by
  simp [shapeElement, treePair, keyPoint]

private lemma keyPoint_zero (T : Shape) :
    keyPoint T ⟨0, numLeaves_pos T⟩ = allZeros := by
  induction T with
  | nil => rfl
  | node u L R ihL _ =>
    cases u
    have h0 : (⟨0, numLeaves_pos (node L R)⟩ : Fin (node L R).numLeaves) =
        finSumFinEquiv (.inl ⟨0, numLeaves_pos L⟩) := by
      ext; simp [finSumFinEquiv]
    rw [keyPoint, h0, codec_node_symm_inl]
    change consBit false (keyPoint L ⟨0, numLeaves_pos L⟩) = allZeros
    rw [ihL, consBit_false_allZeros]

private lemma keyPoint_injective (T : Shape) : Function.Injective (keyPoint T) := by
  intro i j h
  have h1 := (codec T).symm.injective h
  exact (Prod.mk.inj h1).1

private lemma boundary_eq_keyPoint_mem {T : Shape} {i : Fin T.numLeaves} (hi : i.val ≠ 0)
    {a : List Bool} (h : boundary a = keyPoint T i) : a ∈ internalAddresses T := by
  induction T generalizing a with
  | nil =>
    have := i.isLt
    simp [BinaryTree.numLeaves] at this
    omega
  | node u L R ihL ihR =>
    cases u
    by_cases hlt : i.val < L.numLeaves
    · have hi' : i = finSumFinEquiv (.inl ⟨i.val, hlt⟩) := by
        ext; simp [finSumFinEquiv]
      rw [keyPoint, hi', codec_node_symm_inl] at h
      cases a with
      | nil =>
        have h0 := congrFun h 0
        simp [boundary, consBit] at h0
      | cons b p =>
        rcases consBit_inj h with ⟨hb, hp⟩
        subst hb
        exact Set.mem_insert_of_mem _ (Or.inl ⟨p, ihL hi hp, rfl⟩)
    · have hge : L.numLeaves ≤ i.val := Nat.le_of_not_lt hlt
      have hsub : i.val - L.numLeaves < R.numLeaves := by
        have := i.isLt
        simp [BinaryTree.numLeaves] at this
        omega
      have hi' : i = finSumFinEquiv (.inr ⟨i.val - L.numLeaves, hsub⟩) := by
        ext; simp [finSumFinEquiv]; omega
      rw [keyPoint, hi', codec_node_symm_inr] at h
      by_cases heq : i.val = L.numLeaves
      · have hzero : (⟨i.val - L.numLeaves, hsub⟩ : Fin R.numLeaves) =
            ⟨0, numLeaves_pos R⟩ := by
          ext; simp [heq]
        rw [hzero] at h
        change boundary a = consBit true (keyPoint R ⟨0, numLeaves_pos R⟩) at h
        rw [keyPoint_zero R] at h
        have ha : a = [] := boundary_injective h
        subst ha
        exact Set.mem_insert _ _
      · have hne0 : i.val - L.numLeaves ≠ 0 := by omega
        cases a with
        | nil =>
          rcases consBit_inj h with ⟨_, hp⟩
          have heq0 : keyPoint R ⟨i.val - L.numLeaves, hsub⟩ =
              keyPoint R ⟨0, numLeaves_pos R⟩ := by
            rw [keyPoint_zero R]
            exact hp.symm
          have := congrArg Fin.val (keyPoint_injective R heq0)
          exact False.elim (hne0 this)
        | cons b p =>
          rcases consBit_inj h with ⟨hb, hp⟩
          subst hb
          exact Set.mem_insert_of_mem _ (Or.inr ⟨p, ihR hne0 hp, rfl⟩)

private lemma mem_internalAddresses_exists_keyPoint {T : Shape} {a : List Bool}
    (ha : a ∈ internalAddresses T) :
    ∃ i : Fin T.numLeaves, i.val ≠ 0 ∧ boundary a = keyPoint T i := by
  induction T generalizing a with
  | nil => exact False.elim ha
  | node u L R ihL ihR =>
    cases u
    rcases ha with rfl | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · have hlt : L.numLeaves < (node L R).numLeaves := by
        simp [BinaryTree.numLeaves]
        exact numLeaves_pos R
      refine ⟨⟨L.numLeaves, hlt⟩, Nat.ne_of_gt (numLeaves_pos L), ?_⟩
      have hidx : (⟨L.numLeaves, hlt⟩ : Fin (node L R).numLeaves) =
          finSumFinEquiv (.inr ⟨0, numLeaves_pos R⟩) := by
        ext; simp [finSumFinEquiv]
      rw [keyPoint, hidx, codec_node_symm_inr]
      change consBit true allZeros = consBit true (keyPoint R ⟨0, numLeaves_pos R⟩)
      rw [keyPoint_zero R]
    · rcases ihL hp with ⟨iL, hiL, hbd⟩
      have hlt : iL.val < (node L R).numLeaves := by
        simp [BinaryTree.numLeaves]
        omega
      refine ⟨⟨iL.val, hlt⟩, hiL, ?_⟩
      have hidx : (⟨iL.val, hlt⟩ : Fin (node L R).numLeaves) = finSumFinEquiv (.inl iL) := by
        ext; simp [finSumFinEquiv]
      rw [keyPoint, hidx, codec_node_symm_inl]
      exact congrArg (consBit false) hbd
    · rcases ihR hp with ⟨iR, hiR, hbd⟩
      have hlt : L.numLeaves + iR.val < (node L R).numLeaves := by
        simp [BinaryTree.numLeaves]
      refine ⟨⟨L.numLeaves + iR.val, hlt⟩,
        Nat.ne_of_gt (Nat.add_pos_left (numLeaves_pos L) iR.val), ?_⟩
      have hidx : (⟨L.numLeaves + iR.val, hlt⟩ : Fin (node L R).numLeaves) =
          finSumFinEquiv (.inr iR) := by
        ext; simp [finSumFinEquiv]
      rw [keyPoint, hidx, codec_node_symm_inr]
      exact congrArg (consBit true) hbd

private lemma treeAddress_iff_groupAddress (R : Shape) (T : FixedShape R) (j : Key R)
    (a : List Bool) :
    treeAddress R T j a ↔ groupAddress R (shapeEquiv R T) j a := by
  simp only [treeAddress, groupAddress, shapeEquiv_val, shapeElement_keyPoint]
  constructor
  · exact And.right
  · intro h
    refine ⟨boundary_eq_keyPoint_mem ?_ h, h⟩
    simpa using j.property

private lemma groupHasNode_iff (R : Shape) (T : FixedShape R) (a : List Bool) :
    groupHasNode R (shapeEquiv R T) a ↔ a ∈ internalAddresses T.val := by
  constructor
  · rintro ⟨j, hj⟩
    exact ((treeAddress_iff_groupAddress R T j a).mpr hj).1
  · intro ha
    rcases mem_internalAddresses_exists_keyPoint ha with ⟨i, hi, hbd⟩
    let j : Key R := ⟨finCongr T.property.symm i, by simpa using hi⟩
    refine ⟨j, (treeAddress_iff_groupAddress R T j a).mp ⟨ha, ?_⟩⟩
    simpa [j] using hbd

private lemma RightRotation_mem_left {a : List Bool} {T U : Shape}
    (h : RightRotation a T U) :
    a ∈ internalAddresses T ∧ a ++ [false] ∈ internalAddresses T := by
  induction h with
  | top L M R =>
    exact ⟨Set.mem_insert _ _,
      Set.mem_insert_of_mem _ (Or.inl ⟨[], Set.mem_insert _ _, rfl⟩)⟩
  | left R _ ih =>
    exact ⟨Set.mem_insert_of_mem _ (Or.inl ⟨_, ih.1, rfl⟩),
      Set.mem_insert_of_mem _ (Or.inl ⟨_, ih.2, rfl⟩)⟩
  | right L _ ih =>
    exact ⟨Set.mem_insert_of_mem _ (Or.inr ⟨_, ih.1, rfl⟩),
      Set.mem_insert_of_mem _ (Or.inr ⟨_, ih.2, rfl⟩)⟩

private lemma RightRotation_mem_right {a : List Bool} {T U : Shape}
    (h : RightRotation a T U) :
    a ∈ internalAddresses U ∧ a ++ [true] ∈ internalAddresses U := by
  induction h with
  | top L M R =>
    exact ⟨Set.mem_insert _ _,
      Set.mem_insert_of_mem _ (Or.inr ⟨[], Set.mem_insert _ _, rfl⟩)⟩
  | left R _ ih =>
    exact ⟨Set.mem_insert_of_mem _ (Or.inl ⟨_, ih.1, rfl⟩),
      Set.mem_insert_of_mem _ (Or.inl ⟨_, ih.2, rfl⟩)⟩
  | right L _ ih =>
    exact ⟨Set.mem_insert_of_mem _ (Or.inr ⟨_, ih.1, rfl⟩),
      Set.mem_insert_of_mem _ (Or.inr ⟨_, ih.2, rfl⟩)⟩

private lemma exists_rightRotation_of_mem :
    ∀ {a : List Bool} {T : Shape},
      a ∈ internalAddresses T → a ++ [false] ∈ internalAddresses T →
      ∃ U : Shape, RightRotation a T U := by
  intro a
  induction a with
  | nil =>
    intro T h1 h2
    cases T with
    | nil => exact False.elim h1
    | node u L R =>
      cases u
      rcases h2 with h2 | ⟨p, hp, hpeq⟩ | ⟨p, _, hpeq⟩
      · cases h2
      · cases hpeq
        cases L with
        | nil => exact False.elim hp
        | node u' L₁ L₂ =>
          cases u'
          exact ⟨node L₁ (node L₂ R), RightRotation.top L₁ L₂ R⟩
      · cases hpeq
  | cons b p ih =>
    intro T h1 h2
    cases T with
    | nil => exact False.elim h1
    | node u L R =>
      cases u
      cases b
      · rcases h1 with h1 | ⟨p₁, hp₁, hpeq₁⟩ | ⟨_, _, hpeq₁⟩
        · cases h1
        · cases hpeq₁
          rcases h2 with h2 | ⟨p₂, hp₂, hpeq₂⟩ | ⟨_, _, hpeq₂⟩
          · cases h2
          · cases hpeq₂
            rcases ih hp₁ hp₂ with ⟨L', hrot⟩
            exact ⟨node L' R, RightRotation.left R hrot⟩
          · cases hpeq₂
        · cases hpeq₁
      · rcases h1 with h1 | ⟨_, _, hpeq₁⟩ | ⟨p₁, hp₁, hpeq₁⟩
        · cases h1
        · cases hpeq₁
        · cases hpeq₁
          rcases h2 with h2 | ⟨_, _, hpeq₂⟩ | ⟨p₂, hp₂, hpeq₂⟩
          · cases h2
          · cases hpeq₂
          · cases hpeq₂
            rcases ih hp₁ hp₂ with ⟨R', hrot⟩
            exact ⟨node L R', RightRotation.right L hrot⟩

private lemma exists_leftRotation_of_mem :
    ∀ {a : List Bool} {T : Shape},
      a ∈ internalAddresses T → a ++ [true] ∈ internalAddresses T →
      ∃ U : Shape, RightRotation a U T := by
  intro a
  induction a with
  | nil =>
    intro T h1 h2
    cases T with
    | nil => exact False.elim h1
    | node u L R =>
      cases u
      rcases h2 with h2 | ⟨_, _, hpeq⟩ | ⟨p, hp, hpeq⟩
      · cases h2
      · cases hpeq
      · cases hpeq
        cases R with
        | nil => exact False.elim hp
        | node u' M R' =>
          cases u'
          exact ⟨node (node L M) R', RightRotation.top L M R'⟩
  | cons b p ih =>
    intro T h1 h2
    cases T with
    | nil => exact False.elim h1
    | node u L R =>
      cases u
      cases b
      · rcases h1 with h1 | ⟨p₁, hp₁, hpeq₁⟩ | ⟨_, _, hpeq₁⟩
        · cases h1
        · cases hpeq₁
          rcases h2 with h2 | ⟨p₂, hp₂, hpeq₂⟩ | ⟨_, _, hpeq₂⟩
          · cases h2
          · cases hpeq₂
            rcases ih hp₁ hp₂ with ⟨L', hrot⟩
            exact ⟨node L' R, RightRotation.left R hrot⟩
          · cases hpeq₂
        · cases hpeq₁
      · rcases h1 with h1 | ⟨_, _, hpeq₁⟩ | ⟨p₁, hp₁, hpeq₁⟩
        · cases h1
        · cases hpeq₁
        · cases hpeq₁
          rcases h2 with h2 | ⟨_, _, hpeq₂⟩ | ⟨p₂, hp₂, hpeq₂⟩
          · cases h2
          · cases hpeq₂
          · cases hpeq₂
            rcases ih hp₁ hp₂ with ⟨R', hrot⟩
            exact ⟨node L R', RightRotation.right L hrot⟩

private lemma rightRotation_iff_groupRightRotation (R : Shape) (T U : FixedShape R)
    (a : List Bool) :
    RightRotation a T.val U.val ↔
      groupRightRotation R a (shapeEquiv R T) (shapeEquiv R U) := by
  simp only [groupRightRotation, groupHasNode_iff, shapeEquiv_val]
  constructor
  · intro h
    refine ⟨(RightRotation_mem_left h).1, (RightRotation_mem_left h).2, ?_⟩
    rw [← RightRotation_treePair h]
    exact (treePair_trans R T.val U.val T.property (RightRotation_numLeaves h)).symm
  · rintro ⟨h1, h2, htrans⟩
    rcases exists_rightRotation_of_mem h1 h2 with ⟨U', hrot⟩
    let U'fixed : FixedShape R := ⟨U', T.property.trans (RightRotation_numLeaves hrot)⟩
    have heq : shapeElement R U'fixed = shapeElement R U := by
      rw [htrans, ← RightRotation_treePair hrot]
      exact (treePair_trans R T.val U' T.property (RightRotation_numLeaves hrot)).symm
    have hU : U'fixed = U := shapeElement_injective R heq
    have hUval : U' = U.val := congrArg Subtype.val hU
    simpa [hUval] using hrot

private lemma leftRotation_iff_groupLeftRotation (R : Shape) (T U : FixedShape R)
    (a : List Bool) :
    RightRotation a U.val T.val ↔
      groupLeftRotation R a (shapeEquiv R T) (shapeEquiv R U) := by
  simp only [groupLeftRotation, groupHasNode_iff, shapeEquiv_val]
  constructor
  · intro h
    refine ⟨(RightRotation_mem_right h).1, (RightRotation_mem_right h).2, ?_⟩
    have h1 : shapeElement R T = (shapeElement R U).trans (atAddress a) := by
      rw [← RightRotation_treePair h]
      exact (treePair_trans R U.val T.val U.property (RightRotation_numLeaves h)).symm
    rw [h1, Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl]
  · rintro ⟨h1, h2, htrans⟩
    rcases exists_leftRotation_of_mem h1 h2 with ⟨U', hrot⟩
    let U'fixed : FixedShape R := ⟨U', T.property.trans (RightRotation_numLeaves hrot).symm⟩
    have hT : shapeElement R T = (shapeElement R U'fixed).trans (atAddress a) := by
      rw [← RightRotation_treePair hrot]
      exact (treePair_trans R U' T.val U'fixed.property (RightRotation_numLeaves hrot)).symm
    have heq : shapeElement R U'fixed = shapeElement R U := by
      rw [htrans, hT, Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl]
    have hU : U'fixed = U := shapeElement_injective R heq
    have hUval : U' = U.val := congrArg Subtype.val hU
    simpa [hUval] using hrot

private lemma rotate_iff (R : Shape) (T U : FixedShape R) (a : List Bool) (b : Bool) :
    (treeMachine R).rotate T U a b ↔
      (thompsonMachine R).rotate (shapeEquiv R T) (shapeEquiv R U) a b := by
  cases b
  · exact rightRotation_iff_groupRightRotation R T U a
  · exact leftRotation_iff_groupLeftRotation R T U a

private lemma chargedStep_iff {R : Shape} {W₁ W₂ : Machine R} (e : W₁.State ≃ W₂.State)
    (haddr : ∀ s j a, W₁.address s j a ↔ W₂.address (e s) j a)
    (hrot : ∀ s t a b, W₁.rotate s t a b ↔ W₂.rotate (e s) (e t) a b)
    (x y : W₁.State × Key R) :
    chargedStep W₁ x y ↔ chargedStep W₂ (e x.1, x.2) (e y.1, y.2) := by
  simp only [chargedStep, e.injective.eq_iff, haddr, hrot]

private lemma execution_iff {R : Shape} {W₁ W₂ : Machine R} (e : W₁.State ≃ W₂.State)
    (haddr : ∀ s j a, W₁.address s j a ↔ W₂.address (e s) j a)
    (hrot : ∀ s t a b, W₁.rotate s t a b ↔ W₂.rotate (e s) (e t) a b) :
    ∀ (n : ℕ) (x y : W₁.State × Key R),
      Execution W₁ n x y ↔ Execution W₂ n (e x.1, x.2) (e y.1, y.2) := by
  intro n
  induction n with
  | zero =>
    intro x y
    simp only [Execution, Prod.ext_iff, e.injective.eq_iff]
  | succ n ih =>
    intro x z
    constructor
    · rintro ⟨y, hstep, hexec⟩
      exact ⟨(e y.1, y.2), (chargedStep_iff e haddr hrot x y).mp hstep, (ih y z).mp hexec⟩
    · rintro ⟨⟨y₂, k⟩, hstep, hexec⟩
      refine ⟨(e.symm y₂, k), ?_, ?_⟩
      · rw [chargedStep_iff e haddr hrot]
        simpa using hstep
      · rw [ih]
        simpa using hexec

private lemma serves_iff {R : Shape} {W₁ W₂ : Machine R} (e : W₁.State ≃ W₂.State)
    (haddr : ∀ s j a, W₁.address s j a ↔ W₂.address (e s) j a)
    (hrot : ∀ s t a b, W₁.rotate s t a b ↔ W₂.rotate (e s) (e t) a b) :
    ∀ (reqs : List (Key R)) (x y : W₁.State) (cost : ℕ),
      Serves W₁ reqs x y cost ↔ Serves W₂ reqs (e x) (e y) cost := by
  intro reqs
  induction reqs with
  | nil =>
    intro x y cost
    simp only [Serves, e.injective.eq_iff]
  | cons j js ih =>
    intro x z cost
    constructor
    · rintro ⟨k, y, n, m, hroot, hexec, hserves, hcost⟩
      exact ⟨k, e y, n, m, (haddr x k []).mp hroot,
        (execution_iff e haddr hrot n (x, k) (y, j)).mp hexec,
        (ih y z m).mp hserves, hcost⟩
    · rintro ⟨k, y₂, n, m, hroot, hexec, hserves, hcost⟩
      refine ⟨k, e.symm y₂, n, m, (haddr x k []).mpr hroot, ?_, ?_, hcost⟩
      · rw [execution_iff e haddr hrot]
        simpa using hexec
      · rw [ih]
        simpa using hserves

private lemma splayDouble_iff {R : Shape} {W₁ W₂ : Machine R} (e : W₁.State ≃ W₂.State)
    (haddr : ∀ s j a, W₁.address s j a ↔ W₂.address (e s) j a)
    (hrot : ∀ s t a b, W₁.rotate s t a b ↔ W₂.rotate (e s) (e t) a b)
    (j : Key R) (x z : W₁.State) :
    splayDouble W₁ j x z ↔ splayDouble W₂ j (e x) (e z) := by
  constructor
  · rintro ⟨p, a, b, y, h1, h2, h3⟩
    refine ⟨p, a, b, e y, (haddr x j _).mp h1, ?_, (hrot y z p a).mp h3⟩
    split_ifs at h2 ⊢
    · exact (hrot x y p a).mp h2
    · exact (hrot x y (p ++ [a]) b).mp h2
  · rintro ⟨p, a, b, y₂, h1, h2, h3⟩
    refine ⟨p, a, b, e.symm y₂, (haddr x j _).mpr h1, ?_, ?_⟩
    · split_ifs at h2 ⊢
      · rw [hrot]; simpa using h2
      · rw [hrot]; simpa using h2
    · rw [hrot]; simpa using h3

private lemma splayAccess_to {R : Shape} {W₁ W₂ : Machine R} (e : W₁.State ≃ W₂.State)
    (haddr : ∀ s j a, W₁.address s j a ↔ W₂.address (e s) j a)
    (hrot : ∀ s t a b, W₁.rotate s t a b ↔ W₂.rotate (e s) (e t) a b)
    {j : Key R} {x y : W₁.State} {n : ℕ} (h : SplayAccess W₁ j x y n) :
    SplayAccess W₂ j (e x) (e y) n := by
  induction h with
  | atRoot hroot => exact SplayAccess.atRoot ((haddr _ j []).mp hroot)
  | zig h1 h2 => exact SplayAccess.zig ((haddr _ j _).mp h1) ((hrot _ _ [] _).mp h2)
  | double h1 _ ih => exact SplayAccess.double ((splayDouble_iff e haddr hrot j _ _).mp h1) ih

private lemma splayAccess_iff {R : Shape} {W₁ W₂ : Machine R} (e : W₁.State ≃ W₂.State)
    (haddr : ∀ s j a, W₁.address s j a ↔ W₂.address (e s) j a)
    (hrot : ∀ s t a b, W₁.rotate s t a b ↔ W₂.rotate (e s) (e t) a b)
    (j : Key R) (x y : W₁.State) (n : ℕ) :
    SplayAccess W₁ j x y n ↔ SplayAccess W₂ j (e x) (e y) n := by
  constructor
  · exact splayAccess_to e haddr hrot
  · intro h
    have haddr' : ∀ s j a, W₂.address s j a ↔ W₁.address (e.symm s) j a := by
      intro s j a
      simpa using (haddr (e.symm s) j a).symm
    have hrot' : ∀ s t a b, W₂.rotate s t a b ↔ W₁.rotate (e.symm s) (e.symm t) a b := by
      intro s t a b
      simpa using (hrot (e.symm s) (e.symm t) a b).symm
    simpa using splayAccess_to e.symm haddr' hrot' h

private lemma splayRun_iff {R : Shape} {W₁ W₂ : Machine R} (e : W₁.State ≃ W₂.State)
    (haddr : ∀ s j a, W₁.address s j a ↔ W₂.address (e s) j a)
    (hrot : ∀ s t a b, W₁.rotate s t a b ↔ W₂.rotate (e s) (e t) a b) :
    ∀ (reqs : List (Key R)) (x y : W₁.State) (cost : ℕ),
      SplayRun W₁ reqs x y cost ↔ SplayRun W₂ reqs (e x) (e y) cost := by
  intro reqs
  induction reqs with
  | nil =>
    intro x y cost
    simp only [SplayRun, e.injective.eq_iff]
  | cons j js ih =>
    intro x z cost
    constructor
    · rintro ⟨y, n, m, hacc, hrun, hcost⟩
      exact ⟨e y, n, m, (splayAccess_iff e haddr hrot j x y n).mp hacc,
        (ih y z m).mp hrun, hcost⟩
    · rintro ⟨y₂, n, m, hacc, hrun, hcost⟩
      refine ⟨e.symm y₂, n, m, ?_, ?_, hcost⟩
      · rw [splayAccess_iff e haddr hrot]; simpa using hacc
      · rw [ih]; simpa using hrun

private lemma dynamicOptimality_iff {R : Shape} {W₁ W₂ : Machine R} (e : W₁.State ≃ W₂.State)
    (haddr : ∀ s j a, W₁.address s j a ↔ W₂.address (e s) j a)
    (hrot : ∀ s t a b, W₁.rotate s t a b ↔ W₂.rotate (e s) (e t) a b)
    (a b : ℕ) :
    DynamicOptimality W₁ a b ↔ DynamicOptimality W₂ a b := by
  constructor
  · intro h reqs init sf of sc oc hsp hse
    exact h reqs (e.symm init) (e.symm sf) (e.symm of) sc oc
      ((splayRun_iff e haddr hrot reqs _ _ sc).mpr (by simpa using hsp))
      ((serves_iff e haddr hrot reqs _ _ oc).mpr (by simpa using hse))
  · intro h reqs init sf of sc oc hsp hse
    exact h reqs (e init) (e sf) (e of) sc oc
      ((splayRun_iff e haddr hrot reqs _ _ sc).mp hsp)
      ((serves_iff e haddr hrot reqs _ _ oc).mp hse)

end OMA.P_mo_130123

theorem OMA.solution : type_of% @OMA.S_mo_130123.main := by
  have heq : ∀ (R : Shape) (C K : ℕ),
      DynamicOptimality (treeMachine R) C K ↔ DynamicOptimality (thompsonMachine R) C K := by
    intro R C K
    exact OMA.P_mo_130123.dynamicOptimality_iff (OMA.P_mo_130123.shapeEquiv R)
      (OMA.P_mo_130123.treeAddress_iff_groupAddress R)
      (OMA.P_mo_130123.rotate_iff R) C K
  constructor
  · rintro ⟨C, K, h⟩
    exact ⟨C, K, fun R => (heq R C K).mp (h R)⟩
  · rintro ⟨C, K, h⟩
    exact ⟨C, K, fun R => (heq R C K).mpr (h R)⟩
