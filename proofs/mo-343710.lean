import OMAStatements.S_mo_343710
import Mathlib.Tactic.Ring

namespace OMA.S_mo_343710_Proof

open OMA.S_mo_343710

private lemma f2Add_self {α : Type} (u : α → Bool) : f2Add u u = f2Zero := by
  funext x; simp [f2Add, f2Zero]

private lemma f2Add_zero {α : Type} (u : α → Bool) : f2Add u f2Zero = u := by
  funext x; simp [f2Add, f2Zero]

private lemma f2Add_assoc {α : Type} (u v w : α → Bool) :
    f2Add (f2Add u v) w = f2Add u (f2Add v w) := by
  funext x; simp [f2Add]

private lemma f2Add_comm {α : Type} (u v : α → Bool) : f2Add u v = f2Add v u := by
  funext x; simp [f2Add, Bool.xor_comm]

private lemma addW_zeroW {D F : Type} (u : ChainW D F) : addW u zeroW = u := by
  rcases u with ⟨d, x, y⟩
  simp [addW, zeroW, f2Add_zero]

private lemma addW_self {D F : Type} (u : ChainW D F) : addW u u = zeroW := by
  rcases u with ⟨d, x, y⟩
  simp [addW, zeroW, f2Add_self]

private lemma addW_assoc {D F : Type} (u v w : ChainW D F) :
    addW (addW u v) w = addW u (addW v w) := by
  rcases u with ⟨d1, x1, y1⟩
  rcases v with ⟨d2, x2, y2⟩
  rcases w with ⟨d3, x3, y3⟩
  simp [addW, f2Add_assoc]

private lemma addW_comm {D F : Type} (u v : ChainW D F) : addW u v = addW v u := by
  rcases u with ⟨d1, x1, y1⟩
  rcases v with ⟨d2, x2, y2⟩
  simp [addW, f2Add_comm]

private lemma smithProj_addW {D F : Type} (u v : ChainW D F) :
    smithProj (addW u v) = f2Add (smithProj u) (smithProj v) := by
  funext x
  simp only [smithProj, addW, f2Add]
  cases u.2.1 x <;> cases u.2.2 x <;> cases v.2.1 x <;> cases v.2.2 x <;> rfl

private lemma smithProj_zero_iff {D F : Type} (u : ChainW D F) :
    smithProj u = f2Zero → u = smithTransfer (u.1, u.2.1) := by
  intro h
  rcases u with ⟨d, x, y⟩
  simp only [smithTransfer]
  congr 1
  congr 1
  funext i
  have hi := congrFun h i
  simp only [smithProj, f2Add, f2Zero] at hi
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at hi ⊢

private lemma part1
    (D₀ F₀ D₁ F₁ D₂ F₂ : Type)
    (dW₁ : ChainW D₁ F₁ → ChainW D₀ F₀) (dW₂ : ChainW D₂ F₂ → ChainW D₁ F₁)
    (dB₁ : ChainB D₁ F₁ → ChainB D₀ F₀) (dB₂ : ChainB D₂ F₂ → ChainB D₁ F₁)
    (dR₁ : (F₁ → Bool) → (F₀ → Bool)) (dR₂ : (F₂ → Bool) → (F₁ → Bool))
    (hdW₁_add : ∀ u v, dW₁ (addW u v) = addW (dW₁ u) (dW₁ v))
    (hdW₂_add : ∀ u v, dW₂ (addW u v) = addW (dW₂ u) (dW₂ v))
    (hdW_sq : ∀ w, dW₁ (dW₂ w) = zeroW)
    (hTr₁ : ∀ b, dW₁ (smithTransfer b) = smithTransfer (dB₁ b))
    (hTr₂ : ∀ b, dW₂ (smithTransfer b) = smithTransfer (dB₂ b))
    (hPr₁ : ∀ w, smithProj (dW₁ w) = dR₁ (smithProj w))
    (hPr₂ : ∀ w, smithProj (dW₂ w) = dR₂ (smithProj w))
    (hB_ex : ∀ b, dB₁ b = zeroB → ∃ b', dB₂ b' = b)
    (hR_ex : ∀ r, dR₁ r = f2Zero → ∃ r', dR₂ r' = r)
    (w : ChainW D₁ F₁) (hw : dW₁ w = zeroW) : ∃ w', dW₂ w' = w := by
  have hr : dR₁ (smithProj w) = f2Zero := by
    rw [← hPr₁ w, hw]
    exact f2Add_self f2Zero
  rcases hR_ex (smithProj w) hr with ⟨r', hr'⟩
  let w₁ : ChainW D₂ F₂ := (f2Zero, r', f2Zero)
  have hpw₁ : smithProj w₁ = r' := f2Add_zero r'
  let u : ChainW D₁ F₁ := addW w (dW₂ w₁)
  have hpu : smithProj u = f2Zero := by
    simp only [u, smithProj_addW, hPr₂, hpw₁, hr', f2Add_self]
  let b : ChainB D₁ F₁ := (u.1, u.2.1)
  have hub : u = smithTransfer b := smithProj_zero_iff u hpu
  have hdB₁b : dB₁ b = zeroB := by
    have h1 : smithTransfer (dB₁ b) = zeroW := by
      rw [← hTr₁ b, ← hub]
      simp only [u, hdW₁_add, hw, hdW_sq, addW_zeroW]
    rcases hb : dB₁ b with ⟨bd, bx⟩
    rw [hb] at h1
    simp only [smithTransfer, zeroW, Prod.mk.injEq] at h1
    simp only [zeroB, h1.1, h1.2.1]
  rcases hB_ex b hdB₁b with ⟨b', hb'⟩
  refine ⟨addW w₁ (smithTransfer b'), ?_⟩
  rw [hdW₂_add, hTr₂, hb', ← hub]
  simp only [u]
  rw [addW_comm w (dW₂ w₁), ← addW_assoc, addW_self, addW_comm, addW_zeroW]

private lemma part2
    (I₀ I₁ I₂ : Type)
    (d₁ : (I₁ → Int) → (I₀ → Int)) (d₂ : (I₂ → Int) → (I₁ → Int))
    (d₁_f2 : (I₁ → Bool) → (I₀ → Bool)) (d₂_f2 : (I₂ → Bool) → (I₁ → Bool))
    (hd₁_add : ∀ u v, d₁ (addIntChain u v) = addIntChain (d₁ u) (d₁ v))
    (hd₁_neg : ∀ u, d₁ (negIntChain u) = negIntChain (d₁ u))
    (hd_sq : ∀ w, d₁ (d₂ w) = zeroIntChain)
    (hmod₁ : ∀ z, mod2Chain (d₁ z) = d₁_f2 (mod2Chain z))
    (hmod₂ : ∀ w, mod2Chain (d₂ w) = d₂_f2 (mod2Chain w))
    (hf2_ex : ∀ y, d₁_f2 y = f2Zero → ∃ y', d₂_f2 y' = y)
    (z : I₁ → Int) (hz : d₁ z = zeroIntChain) :
    ∃ (w : I₂ → Int) (z' : I₁ → Int),
      d₁ z' = zeroIntChain ∧ ∀ i, z i = d₂ w i + 2 * z' i := by
  have hy : d₁_f2 (mod2Chain z) = f2Zero := by
    rw [← hmod₁ z, hz]
    funext i
    simp [mod2Chain, zeroIntChain, f2Zero]
  rcases hf2_ex (mod2Chain z) hy with ⟨y', hy'⟩
  let w : I₂ → Int := fun j => if y' j then 1 else 0
  have hmw : mod2Chain w = y' := by
    funext j
    simp only [mod2Chain, w]
    by_cases h : y' j = true <;> simp [h]
  have hmod_eq : mod2Chain (d₂ w) = mod2Chain z := by
    rw [hmod₂ w, hmw, hy']
  let z' : I₁ → Int := fun i => (z i - d₂ w i) / 2
  have hdiv : ∀ i, z i = d₂ w i + 2 * z' i := by
    intro i
    have hi := congrFun hmod_eq i
    simp only [mod2Chain] at hi
    have hpar : (d₂ w i % 2 = 1) ↔ (z i % 2 = 1) := by
      constructor
      · intro h; exact of_decide_eq_true (hi.symm.trans (decide_eq_true h))
      · intro h; exact of_decide_eq_true (hi.trans (decide_eq_true h))
    dsimp only [z']
    omega
  refine ⟨w, z', ?_, hdiv⟩
  have heq : addIntChain z' z' = addIntChain z (negIntChain (d₂ w)) := by
    funext i
    simp only [addIntChain, negIntChain]
    have := hdiv i
    omega
  have hd1_2 : addIntChain (d₁ z') (d₁ z') = zeroIntChain := by
    rw [← hd₁_add, heq, hd₁_add, hd₁_neg, hz, hd_sq]
    funext i
    simp [addIntChain, negIntChain, zeroIntChain]
  funext i
  have hi := congrFun hd1_2 i
  simp only [addIntChain, zeroIntChain] at hi ⊢
  omega

private lemma B_smul {I : Type} (B : (I → Int) → Prop)
    (h0 : B zeroIntChain)
    (hadd : ∀ u v, B u → B v → B (addIntChain u v))
    (hneg : ∀ u, B u → B (negIntChain u))
    (k : Int) (u : I → Int) (hu : B u) : B (smulIntChain k u) := by
  have hnat : ∀ n : Nat, B (smulIntChain (n : Int) u) := by
    intro n
    induction n with
    | zero =>
      have : smulIntChain ((0 : Nat) : Int) u = zeroIntChain := by
        funext i; simp [smulIntChain, zeroIntChain]
      rw [this]; exact h0
    | succ m ih =>
      have : smulIntChain ((m + 1 : Nat) : Int) u = addIntChain (smulIntChain (m : Int) u) u := by
        funext i
        simp only [smulIntChain, addIntChain]
        have hcast : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
        rw [hcast, Int.add_mul, Int.one_mul]
      rw [this]
      exact hadd _ _ ih hu
  cases k with
  | ofNat n => exact hnat n
  | negSucc n =>
    have : smulIntChain (Int.negSucc n) u = negIntChain (smulIntChain ((n + 1 : Nat) : Int) u) := by
      funext i
      simp only [smulIntChain, negIntChain]
      have hcast : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
      rw [hcast, Int.neg_mul]
    rw [this]
    exact hneg _ (hnat (n + 1))

private lemma B_intLinComb {I : Type} (B : (I → Int) → Prop)
    (h0 : B zeroIntChain)
    (hadd : ∀ u v, B u → B v → B (addIntChain u v))
    (hneg : ∀ u, B u → B (negIntChain u))
    (c : Nat → Int) (g : Nat → (I → Int)) :
    ∀ m : Nat, (∀ j, j < m → B (g j)) → B (intLinComb c g m)
  | 0, _ => h0
  | m + 1, hg =>
    hadd _ _ (B_intLinComb B h0 hadd hneg c g m (fun j hj => hg j (by omega)))
      (B_smul B h0 hadd hneg (c m) (g m) (hg m (by omega)))

private lemma intLinComb_add {I : Type} (c₁ c₂ : Nat → Int) (g : Nat → (I → Int)) :
    ∀ m : Nat, intLinComb (fun j => c₁ j + c₂ j) g m =
      addIntChain (intLinComb c₁ g m) (intLinComb c₂ g m)
  | 0 => by funext i; simp [intLinComb, addIntChain, zeroIntChain]
  | m + 1 => by
    simp only [intLinComb, intLinComb_add c₁ c₂ g m]
    funext i
    simp only [addIntChain, smulIntChain]
    rw [Int.add_mul]
    omega

private lemma intLinComb_smul {I : Type} (k : Int) (c : Nat → Int) (g : Nat → (I → Int)) :
    ∀ m : Nat, intLinComb (fun j => k * c j) g m = smulIntChain k (intLinComb c g m)
  | 0 => by funext i; simp [intLinComb, smulIntChain, zeroIntChain]
  | m + 1 => by
    simp only [intLinComb, intLinComb_smul k c g m]
    funext i
    simp only [addIntChain, smulIntChain]
    rw [Int.mul_add, Int.mul_assoc]

private lemma intLinComb_single {I : Type} (a : Int) (k : Nat) (g : Nat → (I → Int)) :
    ∀ m : Nat, k < m →
      intLinComb (fun j => if j = k then a else 0) g m = smulIntChain a (g k)
  | 0, hk => by omega
  | m + 1, hk => by
    simp only [intLinComb]
    by_cases hkm : k = m
    · subst hkm
      have hzero : intLinComb (fun j => if j = k then a else 0) g k = zeroIntChain := by
        clear hk
        suffices ∀ n : Nat, n ≤ k → intLinComb (fun j => if j = k then a else 0) g n = zeroIntChain from
          this k (Nat.le_refl k)
        intro n
        induction n with
        | zero => intro _; rfl
        | succ r ih =>
          intro hr
          simp only [intLinComb, ih (by omega), if_neg (show r ≠ k by omega)]
          funext i; simp [addIntChain, smulIntChain, zeroIntChain]
      rw [hzero, if_pos rfl]
      funext i; simp [addIntChain, zeroIntChain]
    · rw [intLinComb_single a k g m (by omega), if_neg (fun h => hkm h.symm)]
      funext i; simp [addIntChain, smulIntChain]

private lemma part3 {I : Type} (B : (I → Int) → Prop)
    (h0 : B zeroIntChain)
    (hadd : ∀ u v, B u → B v → B (addIntChain u v))
    (hneg : ∀ u, B u → B (negIntChain u)) :
    ∀ (m : Nat) (g : Nat → (I → Int)) (c : Nat → Nat → Int),
      (∀ i, i < m →
        B (addIntChain (g i) (negIntChain (smulIntChain 2 (intLinComb (c i) g m))))) →
      ∃ N : Int, N % 2 = 1 ∧ ∀ i, i < m → B (smulIntChain N (g i))
  | 0, _, _, _ => ⟨1, by decide, fun _ hi => by omega⟩
  | m + 1, g, c, hrel => by
    let q : Int := 1 - 2 * c m m
    have hq_odd : q % 2 = 1 := by omega
    have hm_rel : B (addIntChain (smulIntChain q (g m))
        (negIntChain (smulIntChain 2 (intLinComb (c m) g m)))) := by
      have h := hrel m (by omega)
      have heq : addIntChain (g m) (negIntChain (smulIntChain 2 (intLinComb (c m) g (m + 1)))) =
          addIntChain (smulIntChain q (g m))
            (negIntChain (smulIntChain 2 (intLinComb (c m) g m))) := by
        funext x
        simp only [intLinComb, addIntChain, negIntChain, smulIntChain, q]
        rw [Int.mul_add, Int.sub_mul, Int.one_mul, Int.mul_assoc]
        omega
      rwa [heq] at h
    let c' : Nat → Nat → Int := fun i j =>
      (if j = i then c m m else 0) + (q * c i j + 2 * c i m * c m j)
    have hrel' : ∀ i, i < m →
        B (addIntChain (g i) (negIntChain (smulIntChain 2 (intLinComb (c' i) g m)))) := by
      intro i hi
      have h1 := B_smul B h0 hadd hneg q _ (hrel i (by omega))
      have h2 := B_smul B h0 hadd hneg (2 * c i m) _ hm_rel
      have hcomb := hadd _ _ h1 h2
      have heq : addIntChain (smulIntChain q
            (addIntChain (g i) (negIntChain (smulIntChain 2 (intLinComb (c i) g (m + 1))))))
          (smulIntChain (2 * c i m)
            (addIntChain (smulIntChain q (g m))
              (negIntChain (smulIntChain 2 (intLinComb (c m) g m))))) =
          addIntChain (g i) (negIntChain (smulIntChain 2 (intLinComb (c' i) g m))) := by
        have hlc : intLinComb (c' i) g m =
            addIntChain (smulIntChain (c m m) (g i))
              (addIntChain (smulIntChain q (intLinComb (c i) g m))
                (smulIntChain (2 * c i m) (intLinComb (c m) g m))) := by
          simp only [c']
          rw [intLinComb_add, intLinComb_add, intLinComb_single (c m m) i g m hi,
              intLinComb_smul, intLinComb_smul]
        rw [hlc]
        funext x
        simp only [intLinComb, addIntChain, negIntChain, smulIntChain, q]
        ring
      rwa [heq] at hcomb
    rcases part3 B h0 hadd hneg m g c' hrel' with ⟨N₀, hN₀_odd, hN₀⟩
    refine ⟨q * N₀, ?_, ?_⟩
    · have : (q * N₀) % 2 = ((q % 2) * (N₀ % 2)) % 2 := Int.mul_emod q N₀ 2
      rw [this, hq_odd, hN₀_odd]; decide
    · intro i hi
      by_cases him : i < m
      · have : smulIntChain (q * N₀) (g i) = smulIntChain q (smulIntChain N₀ (g i)) := by
          funext x; simp [smulIntChain, Int.mul_assoc]
        rw [this]
        exact B_smul B h0 hadd hneg q _ (hN₀ i him)
      · have heq_im : i = m := by omega
        rw [heq_im]
        have h1 := B_smul B h0 hadd hneg N₀ _ hm_rel
        have h2 : B (smulIntChain 2 (intLinComb (c m) (fun j => smulIntChain N₀ (g j)) m)) :=
          B_smul B h0 hadd hneg 2 _ (B_intLinComb B h0 hadd hneg (c m) _ m hN₀)
        have h3 := hadd _ _ h1 h2
        have hfin : addIntChain (smulIntChain N₀
              (addIntChain (smulIntChain q (g m))
                (negIntChain (smulIntChain 2 (intLinComb (c m) g m)))))
            (smulIntChain 2 (intLinComb (c m) (fun j => smulIntChain N₀ (g j)) m)) =
            smulIntChain (q * N₀) (g m) := by
          have hlc_comm : ∀ k : Nat, intLinComb (c m) (fun j => smulIntChain N₀ (g j)) k =
              smulIntChain N₀ (intLinComb (c m) g k) := by
            intro k
            induction k with
            | zero => funext x; simp [intLinComb, smulIntChain, zeroIntChain]
            | succ r ih =>
              simp only [intLinComb, ih]
              funext x
              simp only [addIntChain, smulIntChain]
              rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm (c m r) N₀, Int.mul_assoc]
          rw [hlc_comm m]
          funext x
          simp only [addIntChain, negIntChain, smulIntChain]
          rw [Int.mul_add, Int.mul_neg, ← Int.mul_assoc, Int.mul_comm N₀ q,
              ← Int.mul_assoc N₀ 2, Int.mul_comm N₀ 2, Int.mul_assoc 2 N₀]
          omega
        rwa [hfin] at h3

end OMA.S_mo_343710_Proof

theorem OMA.solution : type_of% @OMA.S_mo_343710.main :=
  ⟨OMA.S_mo_343710_Proof.part1,
   OMA.S_mo_343710_Proof.part2,
   fun _ B m g c h0 hadd hneg hrel => OMA.S_mo_343710_Proof.part3 B h0 hadd hneg m g c hrel⟩
