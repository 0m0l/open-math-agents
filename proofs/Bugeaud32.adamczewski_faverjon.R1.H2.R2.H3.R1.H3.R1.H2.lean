import OMAReductions.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1_H3_R1
import Mathlib

-- Step Bugeaud32.adamczewski_faverjon.R1.H2.R2.H3.R1.H3.R1.H2: hypothesis H2 of reduction Bugeaud32.adamczewski_faverjon.R1.H2.R2.H3.R1.H3.R1
-- Credit: @meishijin10086

private def splitEquiv (n : ℕ) : Fin 2 ⊕ (Fin n ⊕ Fin n) ≃ Fin (n + 1) ⊕ Fin (n + 1) where
  toFun
    | .inl 0 => .inl 0
    | .inl 1 => .inr 0
    | .inr (.inl j) => .inl j.succ
    | .inr (.inr j) => .inr j.succ
  invFun
    | .inl i => Fin.cases (.inl 0) (fun j => .inr (.inl j)) i
    | .inr i => Fin.cases (.inl 1) (fun j => .inr (.inr j)) i
  left_inv := by
    rintro (a | (j | j))
    · fin_cases a <;> rfl
    · rfl
    · rfl
  right_inv := by
    rintro (i | i) <;> exact Fin.cases rfl (fun _ => rfl) i

private lemma eval_split (n : ℕ) (u : Fin 2 → ℝ) (v : Fin n ⊕ Fin n → ℝ)
    (S : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℝ) :
    MvPolynomial.eval u
      (MvPolynomial.map (MvPolynomial.eval v)
        (MvPolynomial.sumRingEquiv ℝ (Fin 2) (Fin n ⊕ Fin n)
          (MvPolynomial.rename (splitEquiv n).symm S))) =
      MvPolynomial.eval (Sum.elim u v ∘ (splitEquiv n).symm) S := by
  let Φ : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℝ →+* ℝ :=
    (MvPolynomial.eval u).comp
      ((MvPolynomial.map (MvPolynomial.eval v)).comp
        ((MvPolynomial.sumRingEquiv ℝ (Fin 2) (Fin n ⊕ Fin n)).toRingHom.comp
          (MvPolynomial.rename (splitEquiv n).symm).toRingHom))
  change Φ S = MvPolynomial.eval (Sum.elim u v ∘ (splitEquiv n).symm) S
  congr 1
  apply MvPolynomial.ringHom_ext'
  · ext r; simp [Φ]
  · intro w
    simp only [Φ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, MvPolynomial.rename_X,
      Function.comp_apply, MvPolynomial.eval_X]
    rcases h : (splitEquiv n).symm w with a | b <;> simp

private lemma fin_sep : ∀ (n : ℕ) (G : Fin n → ℝ → ℝ),
    (∀ i, ∀ R : MvPolynomial (Fin 2) ℝ,
      (∀ z : ℝ, |z| < 1 → MvPolynomial.eval ![z, G i z] R = 0) → R = 0) →
    ∀ R : MvPolynomial (Fin n ⊕ Fin n) ℝ,
      (∀ z : Fin n → ℝ, (∀ i, |z i| < 1) →
        MvPolynomial.eval (Sum.elim z (fun i => G i (z i))) R = 0) →
      R = 0
  | 0, G, _, R, hR => by
    have hC : MvPolynomial.C (MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0 ⊕ Fin 0) R) = R := by
      simpa using (MvPolynomial.isEmptyAlgEquiv ℝ (Fin 0 ⊕ Fin 0)).symm_apply_apply R
    have h0 := hR Fin.elim0 (fun i => i.elim0)
    rw [← hC, MvPolynomial.eval_C] at h0
    rw [← hC, h0, map_zero]
  | n + 1, G, hG, R, hR => by
    let P : MvPolynomial (Fin 2) (MvPolynomial (Fin n ⊕ Fin n) ℝ) :=
      MvPolynomial.sumRingEquiv ℝ (Fin 2) (Fin n ⊕ Fin n)
        (MvPolynomial.rename (splitEquiv n).symm R)
    suffices hP : P = 0 by
      have h1 : MvPolynomial.rename (splitEquiv n).symm R = 0 :=
        (MvPolynomial.sumRingEquiv ℝ (Fin 2) (Fin n ⊕ Fin n)).injective
          (by simpa [P] using hP)
      have h2 := congrArg (MvPolynomial.rename (splitEquiv n)) h1
      simpa [MvPolynomial.rename_rename] using h2
    refine MvPolynomial.ext _ _ (fun m => ?_)
    rw [MvPolynomial.coeff_zero]
    refine fin_sep n (fun j => G j.succ) (fun j => hG j.succ) (MvPolynomial.coeff m P) ?_
    intro z' hz'
    let v : Fin n ⊕ Fin n → ℝ := Sum.elim z' (fun j => G j.succ (z' j))
    have hQ : MvPolynomial.map (MvPolynomial.eval v) P = 0 := by
      refine hG 0 _ (fun x hx => ?_)
      let z : Fin (n + 1) → ℝ := Fin.cases x z'
      have hz : ∀ i, |z i| < 1 := fun i => Fin.cases hx hz' i
      have heval := eval_split n ![x, G 0 x] v R
      have hfun : (Sum.elim ![x, G 0 x] v ∘ (splitEquiv n).symm) =
          Sum.elim z (fun i => G i (z i)) := by
        ext w
        rcases w with i | i <;> refine Fin.cases rfl (fun _ => rfl) i
      rw [hfun] at heval
      simpa [P, heval] using hR z hz
    have hm := congrArg (MvPolynomial.coeff m) hQ
    simpa [MvPolynomial.coeff_map] using hm

theorem OMA.solution : OMA.R_Bugeaud32_adamczewski_faverjon_R1_H2_R2_H3_R1_H3_R1.H2 := by
  intro ι _ G hG R hR
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let es : Fin (Fintype.card ι) ⊕ Fin (Fintype.card ι) ≃ ι ⊕ ι := Equiv.sumCongr e e
  have h0 : MvPolynomial.rename es.symm R = 0 := by
    refine fin_sep (Fintype.card ι) (fun i => G (e i)) (fun i => hG (e i)) _ ?_
    intro z hz
    have hz' : ∀ i : ι, |z (e.symm i)| < 1 := fun i => hz (e.symm i)
    have hval := hR (fun i => z (e.symm i)) hz'
    have hf : ((Sum.elim z fun i => G (e i) (z i)) ∘ es.symm) =
        Sum.elim (fun i => z (e.symm i)) (fun i => G i (z (e.symm i))) := by
      ext w
      rcases w with i | i <;> simp [es]
    rwa [MvPolynomial.eval_rename, hf]
  have h2 := congrArg (MvPolynomial.rename es) h0
  simpa [MvPolynomial.rename_rename] using h2
