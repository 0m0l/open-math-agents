import OMAStatements.S_mo_291760

namespace MO291760

open scoped Matrix

abbrev Idx := Fin 2 ⊕ Fin 2
abbrev Vec2 := Idx → ZMod 2
abbrev Mat2 := Matrix Idx Idx (ZMod 2)
abbrev Sp4F2 := Matrix.symplecticGroup (Fin 2) (ZMod 2)

def J2 : Mat2 := Matrix.J (Fin 2) (ZMod 2)

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

lemma zmod2_neg_eq (x : ZMod 2) : -x = x := by
  fin_cases x <;> rfl

lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

lemma zmod2_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact (hx rfl).elim
  · rfl

def swapIdx : Idx → Idx
  | Sum.inl i => Sum.inr i
  | Sum.inr i => Sum.inl i

lemma swapIdx_swapIdx (i : Idx) : swapIdx (swapIdx i) = i := by
  cases i <;> rfl

lemma J2_apply (i j : Idx) : J2 i j = if j = swapIdx i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [J2, Matrix.J, swapIdx, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]

lemma J2_transpose : J2ᵀ = J2 := by
  ext i j
  rw [Matrix.transpose_apply, J2_apply, J2_apply]
  fin_cases i <;> fin_cases j <;> rfl

lemma J2_mul_J2 : J2 * J2 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, J2_apply, swapIdx]

def omega (u v : Vec2) : ZMod 2 :=
  u (Sum.inl 0) * v (Sum.inr 0) + u (Sum.inl 1) * v (Sum.inr 1) +
  u (Sum.inr 0) * v (Sum.inl 0) + u (Sum.inr 1) * v (Sum.inl 1)

lemma omega_eq_sum (u v : Vec2) :
    omega u v = ∑ i : Idx, ∑ j : Idx, u i * J2 i j * v j := by
  simp [omega, J2_apply, swapIdx, Fin.sum_univ_two, Fintype.sum_sum_type]
  ring

lemma omega_symm (u v : Vec2) : omega u v = omega v u := by
  unfold omega
  ring

lemma omega_self (u : Vec2) : omega u u = 0 := by
  unfold omega
  have h1 : u (Sum.inl 0) * u (Sum.inr 0) + u (Sum.inr 0) * u (Sum.inl 0) = 0 := by
    rw [mul_comm (u (Sum.inr 0)), zmod2_add_self]
  have h2 : u (Sum.inl 1) * u (Sum.inr 1) + u (Sum.inr 1) * u (Sum.inl 1) = 0 := by
    rw [mul_comm (u (Sum.inr 1)), zmod2_add_self]
  calc
    u (Sum.inl 0) * u (Sum.inr 0) + u (Sum.inl 1) * u (Sum.inr 1) +
        u (Sum.inr 0) * u (Sum.inl 0) + u (Sum.inr 1) * u (Sum.inl 1)
      = (u (Sum.inl 0) * u (Sum.inr 0) + u (Sum.inr 0) * u (Sum.inl 0)) +
        (u (Sum.inl 1) * u (Sum.inr 1) + u (Sum.inr 1) * u (Sum.inl 1)) := by ring
    _ = 0 + 0 := by rw [h1, h2]
    _ = 0 := by ring

lemma omega_zero_left (v : Vec2) : omega 0 v = 0 := by
  simp [omega]

lemma omega_zero_right (u : Vec2) : omega u 0 = 0 := by
  simp [omega]

lemma omega_add_right (u v w : Vec2) : omega u (v + w) = omega u v + omega u w := by
  simp [omega, Pi.add_apply]
  ring

lemma omega_smul_right (u v : Vec2) (c : ZMod 2) : omega u (c • v) = c * omega u v := by
  simp [omega, Pi.smul_apply]
  ring

lemma omega_single_right (u : Vec2) (i : Idx) : omega u (Pi.single i 1) = u (swapIdx i) := by
  fin_cases i <;> simp [omega, swapIdx]

lemma exists_omega_eq_one {u : Vec2} (hu : u ≠ 0) : ∃ v : Vec2, omega u v = 1 := by
  have hne : ∃ i : Idx, u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  rcases hne with ⟨i, hi⟩
  refine ⟨Pi.single (swapIdx i) 1, ?_⟩
  rw [omega_single_right, swapIdx_swapIdx]
  exact zmod2_eq_one_of_ne_zero hi

lemma card_omega_eq_one_of_ne_zero {u : Vec2} (hu : u ≠ 0) :
    Fintype.card {v : Vec2 // omega u v = 1} = 8 := by
  rcases exists_omega_eq_one hu with ⟨w0, hw0⟩
  have heq : Fintype.card {v : Vec2 // omega u v = 1} =
      Fintype.card {v : Vec2 // omega u v = 0} := by
    refine Fintype.card_congr
      { toFun := fun ⟨v, hv⟩ => ⟨v + w0, by rw [omega_add_right, hv, hw0]; rfl⟩
        invFun := fun ⟨v, hv⟩ => ⟨v + w0, by rw [omega_add_right, hv, hw0]; rfl⟩
        left_inv := fun ⟨v, _⟩ => by
          apply Subtype.ext; ext i; simp [Pi.add_apply, add_assoc, zmod2_add_self]
        right_inv := fun ⟨v, _⟩ => by
          apply Subtype.ext; ext i; simp [Pi.add_apply, add_assoc, zmod2_add_self] }
  have htot : Fintype.card {v : Vec2 // omega u v = 1} +
      Fintype.card {v : Vec2 // omega u v = 0} = Fintype.card Vec2 := by
    have hsplit : ∀ v : Vec2, omega u v = 1 ↔ omega u v ≠ 0 := by
      intro v
      constructor
      · intro h; rw [h]; decide
      · exact zmod2_eq_one_of_ne_zero
    calc
      Fintype.card {v : Vec2 // omega u v = 1} + Fintype.card {v : Vec2 // omega u v = 0}
        = Fintype.card {v : Vec2 // ¬ omega u v = 0} + Fintype.card {v : Vec2 // omega u v = 0} := by
            congr 1
            exact Fintype.card_congr (Equiv.subtypeEquivRight hsplit)
      _ = Fintype.card Vec2 := by
            rw [add_comm]
            simpa [Fintype.card_sum] using Fintype.card_congr (Equiv.sumCompl (fun v : Vec2 => omega u v = 0))
  have hcardV : Fintype.card Vec2 = 16 := by
    simp [Vec2, Idx]
  omega

lemma card_perp_and_inner {a b : Vec2} (hab : omega a b = 1) :
    (∑ c : {v : Vec2 // omega a v = 0 ∧ omega b v = 0},
      Fintype.card {v : Vec2 // omega a v = 0 ∧ omega b v = 0 ∧ omega c.1 v = 1}) = 6 := by
  let W := {v : Vec2 // omega a v = 0 ∧ omega b v = 0}
  have hW_card : Fintype.card W = 4 := by
    let e : Vec2 ≃ (ZMod 2 × ZMod 2) × W :=
      { toFun := fun v =>
          ((omega a v, omega b v),
            ⟨v + omega b v • a + omega a v • b, by
              refine ⟨?_, ?_⟩
              · rw [omega_add_right, omega_add_right, omega_smul_right, omega_smul_right,
                  omega_self, hab, mul_zero, mul_one, add_zero, zmod2_add_self]
              · rw [omega_add_right, omega_add_right, omega_smul_right, omega_smul_right,
                  omega_symm b a, hab, omega_self, mul_one, mul_zero, add_zero, zmod2_add_self]⟩)
        invFun := fun ⟨(x, y), w⟩ => w.1 + y • a + x • b
        left_inv := fun v => by
          ext i
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have h1 : omega b v * a i + omega b v * a i = 0 := zmod2_add_self _
          have h2 : omega a v * b i + omega a v * b i = 0 := zmod2_add_self _
          calc
            v i + omega b v * a i + omega a v * b i + omega b v * a i + omega a v * b i
              = v i + (omega b v * a i + omega b v * a i) +
                  (omega a v * b i + omega a v * b i) := by ring
            _ = v i := by rw [h1, h2]; ring
        right_inv := fun ⟨(x, y), ⟨w, hwa, hwb⟩⟩ => by
          apply Prod.ext
          · apply Prod.ext
            · dsimp only
              rw [omega_add_right, omega_add_right, hwa, omega_smul_right, omega_self,
                omega_smul_right, hab]
              ring
            · dsimp only
              rw [omega_add_right, omega_add_right, hwb, omega_smul_right, omega_symm b a, hab,
                omega_smul_right, omega_self]
              ring
          · apply Subtype.ext
            ext i
            dsimp only
            have hax : omega a (w + y • a + x • b) = x := by
              rw [omega_add_right, omega_add_right, hwa, omega_smul_right, omega_self,
                omega_smul_right, hab]; ring
            have hby : omega b (w + y • a + x • b) = y := by
              rw [omega_add_right, omega_add_right, hwb, omega_smul_right, omega_symm b a, hab,
                omega_smul_right, omega_self]; ring
            rw [hax, hby]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have h1 : y * a i + y * a i = 0 := zmod2_add_self _
            have h2 : x * b i + x * b i = 0 := zmod2_add_self _
            calc
              w i + y * a i + x * b i + y * a i + x * b i
                = w i + (y * a i + y * a i) + (x * b i + x * b i) := by ring
              _ = w i := by rw [h1, h2]; ring }
    have hc := Fintype.card_congr e
    simp only [Fintype.card_prod, ZMod.card] at hc
    have hcardV : Fintype.card Vec2 = 16 := by simp [Vec2, Idx]
    omega
  have hfiber : ∀ c : W,
      Fintype.card {v : Vec2 // omega a v = 0 ∧ omega b v = 0 ∧ omega c.1 v = 1} =
      if c.1 = 0 then 0 else 2 := by
    intro ⟨c, hca, hcb⟩
    by_cases hc0 : c = 0
    · subst hc0
      rw [if_pos rfl]
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨v, _, _, hv⟩ => ?_⟩
      rw [omega_zero_left] at hv
      exact absurd hv (by decide)
    · rw [if_neg hc0]
      rcases exists_omega_eq_one hc0 with ⟨u, hu⟩
      let w0 : Vec2 := u + omega b u • a + omega a u • b
      have hw0a : omega a w0 = 0 := by
        dsimp [w0]
        rw [omega_add_right, omega_add_right, omega_smul_right, omega_smul_right,
          omega_self, hab, mul_zero, mul_one, add_zero, zmod2_add_self]
      have hw0b : omega b w0 = 0 := by
        dsimp [w0]
        rw [omega_add_right, omega_add_right, omega_smul_right, omega_smul_right,
          omega_symm b a, hab, omega_self, mul_one, mul_zero, add_zero, zmod2_add_self]
      have hw0c : omega c w0 = 1 := by
        dsimp [w0]
        rw [omega_add_right, omega_add_right, hu, omega_smul_right, omega_smul_right,
          omega_symm c a, hca, omega_symm c b, hcb]
        ring
      have heq1 : Fintype.card {v : Vec2 // omega a v = 0 ∧ omega b v = 0 ∧ omega c v = 1} =
          Fintype.card {w : W // omega c w.1 = 1} := by
        refine Fintype.card_congr
          { toFun := fun ⟨v, ha, hb, hc⟩ => ⟨⟨v, ha, hb⟩, hc⟩
            invFun := fun ⟨⟨v, ha, hb⟩, hc⟩ => ⟨v, ha, hb, hc⟩
            left_inv := fun ⟨_, _, _, _⟩ => rfl
            right_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl }
      have heq2 : Fintype.card {w : W // omega c w.1 = 1} =
          Fintype.card {w : W // omega c w.1 = 0} := by
        refine Fintype.card_congr
          { toFun := fun ⟨⟨w, ha, hb⟩, hc⟩ =>
              ⟨⟨w + w0, by rw [omega_add_right, ha, hw0a, add_zero],
                by rw [omega_add_right, hb, hw0b, add_zero]⟩,
                by rw [omega_add_right, hc, hw0c]; rfl⟩
            invFun := fun ⟨⟨w, ha, hb⟩, hc⟩ =>
              ⟨⟨w + w0, by rw [omega_add_right, ha, hw0a, add_zero],
                by rw [omega_add_right, hb, hw0b, add_zero]⟩,
                by rw [omega_add_right, hc, hw0c]; rfl⟩
            left_inv := fun ⟨⟨w, _, _⟩, _⟩ => by
              apply Subtype.ext; apply Subtype.ext; ext i
              simp [Pi.add_apply, add_assoc, zmod2_add_self]
            right_inv := fun ⟨⟨w, _, _⟩, _⟩ => by
              apply Subtype.ext; apply Subtype.ext; ext i
              simp [Pi.add_apply, add_assoc, zmod2_add_self] }
      have htot : Fintype.card {w : W // omega c w.1 = 1} +
          Fintype.card {w : W // omega c w.1 = 0} = Fintype.card W := by
        have hsplit : ∀ w : W, omega c w.1 = 1 ↔ omega c w.1 ≠ 0 := by
          intro w
          constructor
          · intro h; rw [h]; decide
          · exact zmod2_eq_one_of_ne_zero
        calc
          Fintype.card {w : W // omega c w.1 = 1} + Fintype.card {w : W // omega c w.1 = 0}
            = Fintype.card {w : W // ¬ omega c w.1 = 0} +
                Fintype.card {w : W // omega c w.1 = 0} := by
                congr 1
                exact Fintype.card_congr (Equiv.subtypeEquivRight hsplit)
          _ = Fintype.card W := by
                rw [add_comm]
                simpa [Fintype.card_sum] using Fintype.card_congr (Equiv.sumCompl (fun w : W => omega c w.1 = 0))
      change Fintype.card {v : Vec2 // omega a v = 0 ∧ omega b v = 0 ∧ omega c v = 1} = 2
      omega
  have hsum : (∑ c : W, Fintype.card {v : Vec2 // omega a v = 0 ∧ omega b v = 0 ∧ omega c.1 v = 1}) =
      ∑ c : W, (if c = (⟨0, omega_zero_right a, omega_zero_right b⟩ : W) then 0 else 2) := by
    refine Finset.sum_congr rfl ?_
    intro c _
    rw [hfiber c]
    by_cases h : c.1 = 0
    · have hc : c = ⟨0, omega_zero_right a, omega_zero_right b⟩ := Subtype.ext h
      rw [if_pos h, if_pos hc]
    · have hc : c ≠ ⟨0, omega_zero_right a, omega_zero_right b⟩ := fun heq => h (congrArg Subtype.val heq)
      rw [if_neg h, if_neg hc]
  rw [hsum]
  let z0 : W := ⟨0, omega_zero_right a, omega_zero_right b⟩
  change (∑ c : W, if c = z0 then 0 else 2) = 6
  have hsum2 : (∑ c : W, if c = z0 then 0 else 2) + (∑ c : W, if c = z0 then 2 else 0) =
      ∑ _c : W, 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> rfl
  have hsingle : (∑ c : W, if c = z0 then 2 else 0) = 2 := by
    simp
  simp only [hsingle, Finset.sum_const, Finset.card_univ, smul_eq_mul, hW_card] at hsum2
  omega

lemma mem_sp4_iff_cols (A : Mat2) :
    A ∈ Matrix.symplecticGroup (Fin 2) (ZMod 2) ↔
      omega (fun r => A r (Sum.inl 0)) (fun r => A r (Sum.inr 0)) = 1 ∧
      omega (fun r => A r (Sum.inl 1)) (fun r => A r (Sum.inr 1)) = 1 ∧
      omega (fun r => A r (Sum.inl 0)) (fun r => A r (Sum.inl 1)) = 0 ∧
      omega (fun r => A r (Sum.inl 0)) (fun r => A r (Sum.inr 1)) = 0 ∧
      omega (fun r => A r (Sum.inr 0)) (fun r => A r (Sum.inl 1)) = 0 ∧
      omega (fun r => A r (Sum.inr 0)) (fun r => A r (Sum.inr 1)) = 0 := by
  rw [SymplecticGroup.mem_iff']
  change Aᵀ * J2 * A = J2 ↔ _
  have hentry : ∀ j k : Idx, (Aᵀ * J2 * A) j k = omega (fun r => A r j) (fun s => A s k) := by
    intro j k
    rw [omega_eq_sum]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    trans ∑ s : Idx, ∑ r : Idx, A r j * J2 r s * A s k
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_mul]
    · exact Finset.sum_comm
  constructor
  · intro h
    have hjk : ∀ j k, omega (fun r => A r j) (fun s => A s k) = J2 j k := fun j k => by
      rw [← hentry j k, h]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hjk (Sum.inl 0) (Sum.inr 0)).trans (by decide)
    · exact (hjk (Sum.inl 1) (Sum.inr 1)).trans (by decide)
    · exact (hjk (Sum.inl 0) (Sum.inl 1)).trans (by decide)
    · exact (hjk (Sum.inl 0) (Sum.inr 1)).trans (by decide)
    · exact (hjk (Sum.inr 0) (Sum.inl 1)).trans (by decide)
    · exact (hjk (Sum.inr 0) (Sum.inr 1)).trans (by decide)
  · rintro ⟨h02, h13, h01, h03, h21, h23⟩
    ext j k
    rw [hentry j k, J2_apply]
    fin_cases j <;> fin_cases k
    · simpa [swapIdx] using omega_self (fun r => A r (Sum.inl 0))
    · simpa [swapIdx] using h01
    · simpa [swapIdx] using h02
    · simpa [swapIdx] using h03
    · rw [omega_symm]; simpa [swapIdx] using h01
    · simpa [swapIdx] using omega_self (fun r => A r (Sum.inl 1))
    · rw [omega_symm]; simpa [swapIdx] using h21
    · simpa [swapIdx] using h13
    · rw [omega_symm]; simpa [swapIdx] using h02
    · simpa [swapIdx] using h21
    · simpa [swapIdx] using omega_self (fun r => A r (Sum.inr 0))
    · simpa [swapIdx] using h23
    · rw [omega_symm]; simpa [swapIdx] using h03
    · rw [omega_symm]; simpa [swapIdx] using h13
    · rw [omega_symm]; simpa [swapIdx] using h23
    · simpa [swapIdx] using omega_self (fun r => A r (Sum.inr 1))

theorem card_sp4_zmod2 : Nat.card Sp4F2 = 720 := by
  let T := Σ c0 : Vec2,
    Σ c2 : {v : Vec2 // omega c0 v = 1},
    Σ c1 : {v : Vec2 // omega c0 v = 0 ∧ omega c2.1 v = 0},
      {v : Vec2 // omega c0 v = 0 ∧ omega c2.1 v = 0 ∧ omega c1.1 v = 1}
  let mkMat (c0 c1 c2 c3 : Vec2) : Mat2 := fun r j =>
    match j with
    | Sum.inl 0 => c0 r
    | Sum.inl 1 => c1 r
    | Sum.inr 0 => c2 r
    | Sum.inr 1 => c3 r
  let e : Sp4F2 ≃ T :=
    { toFun := fun ⟨A, hA⟩ =>
        let h := (mem_sp4_iff_cols A).mp hA
        ⟨fun r => A r (Sum.inl 0),
          ⟨fun r => A r (Sum.inr 0), h.1⟩,
          ⟨fun r => A r (Sum.inl 1), h.2.2.1, h.2.2.2.2.1⟩,
          ⟨fun r => A r (Sum.inr 1), h.2.2.2.1, h.2.2.2.2.2, h.2.1⟩⟩
      invFun := fun ⟨c0, ⟨c2, h02⟩, ⟨c1, h01, h21⟩, ⟨c3, h03, h23, h13⟩⟩ =>
        ⟨mkMat c0 c1 c2 c3, (mem_sp4_iff_cols _).mpr ⟨h02, h13, h01, h03, h21, h23⟩⟩
      left_inv := fun ⟨A, _⟩ => by
        apply Subtype.ext; ext r j; fin_cases j <;> rfl
      right_inv := fun ⟨c0, ⟨c2, _⟩, ⟨c1, _, _⟩, ⟨c3, _, _, _⟩⟩ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  simp only [T, Fintype.card_sigma]
  have hinner : ∀ c0 : Vec2,
      (∑ c2 : {v : Vec2 // omega c0 v = 1},
        ∑ c1 : {v : Vec2 // omega c0 v = 0 ∧ omega c2.1 v = 0},
          Fintype.card {v : Vec2 // omega c0 v = 0 ∧ omega c2.1 v = 0 ∧ omega c1.1 v = 1}) =
      if c0 = 0 then 0 else 48 := by
    intro c0
    by_cases h0 : c0 = 0
    · subst h0
      rw [if_pos rfl]
      refine Finset.sum_eq_zero fun ⟨v, hv⟩ _ => ?_
      rw [omega_zero_left] at hv
      exact absurd hv (by decide)
    · rw [if_neg h0]
      have h1 : ∀ c2 : {v : Vec2 // omega c0 v = 1},
          (∑ c1 : {v : Vec2 // omega c0 v = 0 ∧ omega c2.1 v = 0},
            Fintype.card {v : Vec2 // omega c0 v = 0 ∧ omega c2.1 v = 0 ∧ omega c1.1 v = 1}) = 6 :=
        fun c2 => card_perp_and_inner c2.2
      simp only [h1, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        card_omega_eq_one_of_ne_zero h0]
  simp_rw [hinner]
  have hsum : (∑ c0 : Vec2, if c0 = 0 then 0 else 48) +
      (∑ c0 : Vec2, if c0 = 0 then 48 else 0) = ∑ _c0 : Vec2, 48 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c0 _ => ?_
    split_ifs <;> rfl
  have hsingle : (∑ c0 : Vec2, if c0 = 0 then 48 else 0) = 48 := by simp
  have hcardV : Fintype.card Vec2 = 16 := by simp [Vec2, Idx]
  simp only [hsingle, Finset.sum_const, Finset.card_univ, smul_eq_mul, hcardV] at hsum
  omega

-- Explicit symplectic matrices over ZMod 2 generating all symmetric 4x4 matrices.

def matOf4 (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : ZMod 2) : Mat2
  | Sum.inl 0, Sum.inl 0 => a00 | Sum.inl 0, Sum.inl 1 => a01
  | Sum.inl 0, Sum.inr 0 => a02 | Sum.inl 0, Sum.inr 1 => a03
  | Sum.inl 1, Sum.inl 0 => a10 | Sum.inl 1, Sum.inl 1 => a11
  | Sum.inl 1, Sum.inr 0 => a12 | Sum.inl 1, Sum.inr 1 => a13
  | Sum.inr 0, Sum.inl 0 => a20 | Sum.inr 0, Sum.inl 1 => a21
  | Sum.inr 0, Sum.inr 0 => a22 | Sum.inr 0, Sum.inr 1 => a23
  | Sum.inr 1, Sum.inl 0 => a30 | Sum.inr 1, Sum.inl 1 => a31
  | Sum.inr 1, Sum.inr 0 => a32 | Sum.inr 1, Sum.inr 1 => a33

def transv2 (v : Vec2) : Mat2 := fun i j =>
  (if i = j then 1 else 0) + v i * v (swapIdx j)

lemma transv2_mem_sp4 (v : Vec2) : transv2 v ∈ Matrix.symplecticGroup (Fin 2) (ZMod 2) := by
  rw [SymplecticGroup.mem_iff']
  change (transv2 v)ᵀ * J2 * transv2 v = J2
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, transv2, J2_apply, swapIdx,
    Fin.sum_univ_two, Fintype.sum_sum_type]
  fin_cases i <;> fin_cases j <;>
    simp only [reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      zero_ne_one, one_ne_zero, ↓reduceIte, zero_add, add_zero, mul_zero, mul_one] <;>
    ring_nf <;>
    simp [show (2 : ZMod 2) = 0 from rfl]

def P01 : Mat2 := matOf4 0 1 0 0  1 0 0 0  0 0 0 1  0 0 1 0
def M2 : Mat2  := matOf4 1 0 0 0  0 0 0 1  0 0 1 0  0 1 0 1
def B01 : Mat2 := matOf4 1 1 0 0  0 1 0 0  0 0 1 0  0 0 1 1
def B02 : Mat2 := matOf4 1 0 1 0  0 1 0 0  0 0 1 0  0 0 0 1
def B03 : Mat2 := matOf4 1 0 0 1  0 1 1 0  0 0 1 0  0 0 0 1

lemma P01_mem : P01 ∈ Matrix.symplecticGroup (Fin 2) (ZMod 2) := by
  rw [SymplecticGroup.mem_iff']
  decide

lemma J2_mem : J2 ∈ Matrix.symplecticGroup (Fin 2) (ZMod 2) := by
  rw [SymplecticGroup.mem_iff']
  decide

lemma M2_mem : M2 ∈ Matrix.symplecticGroup (Fin 2) (ZMod 2) := by
  rw [SymplecticGroup.mem_iff']
  decide

lemma B01_mem : B01 ∈ Matrix.symplecticGroup (Fin 2) (ZMod 2) := by
  rw [SymplecticGroup.mem_iff']
  decide

lemma B02_mem : B02 ∈ Matrix.symplecticGroup (Fin 2) (ZMod 2) := by
  rw [SymplecticGroup.mem_iff']
  decide

lemma B03_mem : B03 ∈ Matrix.symplecticGroup (Fin 2) (ZMod 2) := by
  rw [SymplecticGroup.mem_iff']
  decide

def v_e0 : Vec2 := Pi.single (Sum.inl 0) 1
def v_e2 : Vec2 := Pi.single (Sum.inr 0) 1
def v_012 : Vec2 := fun i => match i with
  | Sum.inl 0 => 1 | Sum.inl 1 => 1 | Sum.inr 0 => 1 | Sum.inr 1 => 0

def conjT (B S : Mat2) : Mat2 := Bᵀ * S * B
def Dtrans (v : Vec2) (S : Mat2) : Mat2 := conjT (transv2 v) S + S
def avgM2 (S : Mat2) : Mat2 := S + conjT M2 S + conjT (M2 * M2) S

def R0_mat : Mat2 := matOf4 1 0 1 0  0 0 0 0  1 0 0 0  0 0 0 0
def E00 : Mat2 := matOf4 1 0 0 0  0 0 0 0  0 0 0 0  0 0 0 0
def E11 : Mat2 := matOf4 0 0 0 0  0 1 0 0  0 0 0 0  0 0 0 0
def E22 : Mat2 := matOf4 0 0 0 0  0 0 0 0  0 0 1 0  0 0 0 0
def E33 : Mat2 := matOf4 0 0 0 0  0 0 0 0  0 0 0 0  0 0 0 1
def F01 : Mat2 := matOf4 0 1 0 0  1 0 0 0  0 0 0 0  0 0 0 0
def F02 : Mat2 := matOf4 0 0 1 0  0 0 0 0  1 0 0 0  0 0 0 0
def F03 : Mat2 := matOf4 0 0 0 1  0 0 0 0  0 0 0 0  1 0 0 0
def F12 : Mat2 := matOf4 0 0 0 0  0 0 1 0  0 1 0 0  0 0 0 0
def F13 : Mat2 := matOf4 0 0 0 0  0 0 0 1  0 0 0 0  0 1 0 0
def F23 : Mat2 := matOf4 0 0 0 0  0 0 0 0  0 0 0 1  0 0 1 0

lemma D0_symm (S : Mat2) (hS : Sᵀ = S) (h00 : S (Sum.inl 0) (Sum.inl 0) = 1) :
    Dtrans v_e0 S = matOf4 0 0 1 0  0 0 (S (Sum.inl 0) (Sum.inl 1)) 0
      1 (S (Sum.inl 0) (Sum.inl 1)) 1 (S (Sum.inl 0) (Sum.inr 1))
      0 0 (S (Sum.inl 0) (Sum.inr 1)) 0 := by
  have hsym : ∀ i j, S j i = S i j := fun i j => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hS i) j
  have hT0 : transv2 v_e0 = B02 := by decide
  rw [Dtrans, hT0]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [conjT, B02, matOf4, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Fintype.sum_sum_type, h00,
      hsym (Sum.inl 1) (Sum.inl 0), hsym (Sum.inr 0) (Sum.inl 0),
      hsym (Sum.inr 1) (Sum.inl 0), zmod2_add_self]
  all_goals ring_nf
  all_goals simp [show (2 : ZMod 2) = 0 from rfl]

lemma avg_D2_D0_eq_R0 (S : Mat2) (hS : Sᵀ = S) (h00 : S (Sum.inl 0) (Sum.inl 0) = 1) :
    avgM2 (Dtrans v_e2 (Dtrans v_e0 S)) = R0_mat := by
  rw [D0_symm S hS h00]
  generalize S (Sum.inl 0) (Sum.inl 1) = a
  generalize S (Sum.inl 0) (Sum.inr 1) = b
  fin_cases a <;> fin_cases b <;> decide

lemma E00_from_R0 :
    R0_mat + conjT P01 (avgM2 (Dtrans v_012 R0_mat) + conjT (transv2 v_e0) R0_mat) = E00 := by
  decide

lemma basis_from_E00 :
    conjT P01 E00 = E11 ∧
    conjT J2 E00 = E22 ∧
    conjT (J2 * P01) E00 = E33 ∧
    conjT B01 E00 + E00 + E11 = F01 ∧
    conjT B02 E00 + E00 + E22 = F02 ∧
    conjT B03 E00 + E00 + E33 = F03 ∧
    conjT P01 F03 = F12 ∧
    conjT P01 F02 = F13 ∧
    conjT J2 F01 = F23 := by
  decide

lemma symm_decomp (S : Mat2) (hS : Sᵀ = S) :
    S = S (Sum.inl 0) (Sum.inl 0) • E00 +
        S (Sum.inl 1) (Sum.inl 1) • E11 +
        S (Sum.inr 0) (Sum.inr 0) • E22 +
        S (Sum.inr 1) (Sum.inr 1) • E33 +
        S (Sum.inl 0) (Sum.inl 1) • F01 +
        S (Sum.inl 0) (Sum.inr 0) • F02 +
        S (Sum.inl 0) (Sum.inr 1) • F03 +
        S (Sum.inl 1) (Sum.inr 0) • F12 +
        S (Sum.inl 1) (Sum.inr 1) • F13 +
        S (Sum.inr 0) (Sum.inr 1) • F23 := by
  have hsym : ∀ i j, S j i = S i j := fun i j => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hS i) j
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [E00, E11, E22, E33, F01, F02, F03, F12, F13, F23, matOf4,
      hsym (Sum.inl 1) (Sum.inl 0), hsym (Sum.inr 0) (Sum.inl 0),
      hsym (Sum.inr 1) (Sum.inl 0), hsym (Sum.inr 0) (Sum.inl 1),
      hsym (Sum.inr 1) (Sum.inl 1), hsym (Sum.inr 1) (Sum.inr 0)]

theorem symm_addSubgroup_eq_all
    (U : AddSubgroup Mat2)
    (hconj : ∀ B : Sp4F2, ∀ S ∈ U, conjT B.1 S ∈ U)
    (hseed : ∃ S ∈ U, Sᵀ = S ∧ ∃ i : Idx, S i i ≠ 0) :
    ∀ S : Mat2, Sᵀ = S → S ∈ U := by
  have hconj' : ∀ B : Mat2, B ∈ Matrix.symplecticGroup (Fin 2) (ZMod 2) →
      ∀ S ∈ U, conjT B S ∈ U := fun B hB S hS => hconj ⟨B, hB⟩ S hS
  have hD : ∀ v : Vec2, ∀ S ∈ U, Dtrans v S ∈ U := fun v S hS =>
    U.add_mem (hconj' (transv2 v) (transv2_mem_sp4 v) S hS) hS
  have havg : ∀ S ∈ U, avgM2 S ∈ U := fun S hS =>
    U.add_mem (U.add_mem hS (hconj' M2 M2_mem S hS))
      (hconj' (M2 * M2) (Submonoid.mul_mem _ M2_mem M2_mem) S hS)
  rcases hseed with ⟨S0, hS0U, hS0sym, i0, hi0⟩
  have h00_seed : ∃ S ∈ U, Sᵀ = S ∧ S (Sum.inl 0) (Sum.inl 0) = 1 := by
    have hi0_eq : S0 i0 i0 = 1 := zmod2_eq_one_of_ne_zero hi0
    fin_cases i0
    · exact ⟨S0, hS0U, hS0sym, hi0_eq⟩
    · refine ⟨conjT P01 S0, hconj' P01 P01_mem S0 hS0U, ?_, ?_⟩
      · simp [conjT, Matrix.transpose_mul, hS0sym, Matrix.mul_assoc]
      · simpa [conjT, P01, matOf4, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_two, Fintype.sum_sum_type] using hi0_eq
    · refine ⟨conjT J2 S0, hconj' J2 J2_mem S0 hS0U, ?_, ?_⟩
      · simp [conjT, Matrix.transpose_mul, hS0sym, Matrix.mul_assoc]
      · simpa [conjT, J2_apply, swapIdx, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_two, Fintype.sum_sum_type] using hi0_eq
    · refine ⟨conjT (J2 * P01) S0, hconj' (J2 * P01) (Submonoid.mul_mem _ J2_mem P01_mem) S0 hS0U,
        ?_, ?_⟩
      · simp [conjT, Matrix.transpose_mul, hS0sym, Matrix.mul_assoc]
      · simpa [conjT, J2_apply, P01, matOf4, swapIdx, Matrix.mul_apply, Matrix.transpose_apply,
          Fin.sum_univ_two, Fintype.sum_sum_type] using hi0_eq
  rcases h00_seed with ⟨S1, hS1U, hS1sym, hS1_00⟩
  have hR0 : R0_mat ∈ U := by
    rw [← avg_D2_D0_eq_R0 S1 hS1sym hS1_00]
    exact havg _ (hD v_e2 _ (hD v_e0 S1 hS1U))
  have hE00 : E00 ∈ U := by
    rw [← E00_from_R0]
    exact U.add_mem hR0 (hconj' P01 P01_mem _ (U.add_mem (havg _ (hD v_012 R0_mat hR0))
      (hconj' (transv2 v_e0) (transv2_mem_sp4 v_e0) R0_mat hR0)))
  obtain ⟨hE11, hE22, hE33, hF01, hF02, hF03, hF12, hF13, hF23⟩ := basis_from_E00
  have mE11 : E11 ∈ U := hE11 ▸ hconj' P01 P01_mem E00 hE00
  have mE22 : E22 ∈ U := hE22 ▸ hconj' J2 J2_mem E00 hE00
  have mE33 : E33 ∈ U := hE33 ▸ hconj' (J2 * P01) (Submonoid.mul_mem _ J2_mem P01_mem) E00 hE00
  have mF01 : F01 ∈ U := hF01 ▸ U.add_mem (U.add_mem (hconj' B01 B01_mem E00 hE00) hE00) mE11
  have mF02 : F02 ∈ U := hF02 ▸ U.add_mem (U.add_mem (hconj' B02 B02_mem E00 hE00) hE00) mE22
  have mF03 : F03 ∈ U := hF03 ▸ U.add_mem (U.add_mem (hconj' B03 B03_mem E00 hE00) hE00) mE33
  have mF12 : F12 ∈ U := hF12 ▸ hconj' P01 P01_mem F03 mF03
  have mF13 : F13 ∈ U := hF13 ▸ hconj' P01 P01_mem F02 mF02
  have mF23 : F23 ∈ U := hF23 ▸ hconj' J2 J2_mem F01 mF01
  have hsmul : ∀ (c : ZMod 2) (M : Mat2), M ∈ U → c • M ∈ U := by
    intro c M hM
    fin_cases c
    · change (0 : ZMod 2) • M ∈ U
      rw [zero_smul]
      exact U.zero_mem
    · change (1 : ZMod 2) • M ∈ U
      rw [one_smul]
      exact hM
  intro S hS
  rw [symm_decomp S hS]
  repeat apply U.add_mem
  all_goals exact hsmul _ _ (by assumption)

theorem spLie_addSubgroup_eq_all
    (V : AddSubgroup Mat2)
    (hconj : ∀ M : Sp4F2, ∀ X ∈ V, M.1 * X * (M⁻¹).1 ∈ V)
    (hseed : ∃ X ∈ V, (J2 * X)ᵀ = J2 * X ∧ ∃ i : Idx, (J2 * X) i i ≠ 0) :
    ∀ X : Mat2, (J2 * X)ᵀ = J2 * X → X ∈ V := by
  let U : AddSubgroup Mat2 :=
    { carrier := {S : Mat2 | J2 * S ∈ V}
      add_mem' := fun {a b} ha hb => by
        change J2 * (a + b) ∈ V
        rw [Matrix.mul_add]
        exact V.add_mem ha hb
      zero_mem' := by
        change J2 * 0 ∈ V
        rw [Matrix.mul_zero]
        exact V.zero_mem
      neg_mem' := fun {a} ha => by
        change J2 * (-a) ∈ V
        rw [Matrix.mul_neg]
        exact V.neg_mem ha }
  have hU_conj : ∀ B : Sp4F2, ∀ S ∈ U, conjT B.1 S ∈ U := by
    intro B S hS
    change J2 * (B.1ᵀ * S * B.1) ∈ V
    have hBinv : (B⁻¹).1 = J2 * B.1ᵀ * J2 := by
      rw [SymplecticGroup.coe_inv]
      change -J2 * B.1ᵀ * J2 = J2 * B.1ᵀ * J2
      congr 2
      ext i j
      exact zmod2_neg_eq _
    have hJ2B : J2 * B.1ᵀ = (B⁻¹).1 * J2 := by
      rw [hBinv, Matrix.mul_assoc, J2_mul_J2, Matrix.mul_one]
    have hkey : J2 * (B.1ᵀ * S * B.1) = (B⁻¹).1 * (J2 * S) * ((B⁻¹)⁻¹).1 := by
      rw [inv_inv]
      calc
        J2 * (B.1ᵀ * S * B.1) = (J2 * B.1ᵀ) * S * B.1 := by simp [Matrix.mul_assoc]
        _ = ((B⁻¹).1 * J2) * S * B.1 := by rw [hJ2B]
        _ = (B⁻¹).1 * (J2 * S) * B.1 := by simp [Matrix.mul_assoc]
    rw [hkey]
    exact hconj B⁻¹ (J2 * S) hS
  have hU_seed : ∃ S ∈ U, Sᵀ = S ∧ ∃ i : Idx, S i i ≠ 0 := by
    rcases hseed with ⟨X, hXV, hXsym, i, hi⟩
    refine ⟨J2 * X, ?_, hXsym, i, hi⟩
    change J2 * (J2 * X) ∈ V
    rw [← Matrix.mul_assoc, J2_mul_J2, Matrix.one_mul]
    exact hXV
  have hU_all := symm_addSubgroup_eq_all U hU_conj hU_seed
  intro X hX
  have hmem : J2 * X ∈ U := hU_all (J2 * X) hX
  change J2 * (J2 * X) ∈ V at hmem
  rwa [← Matrix.mul_assoc, J2_mul_J2, Matrix.one_mul] at hmem

end MO291760

namespace MO291760

open scoped Padic Matrix

abbrev MatZ := Matrix Idx Idx ℤ_[2]
noncomputable abbrev Sp4Z := Matrix.symplecticGroup (Fin 2) ℤ_[2]

noncomputable def JZ : MatZ := Matrix.J (Fin 2) ℤ_[2]

noncomputable def mapMod2 (M : MatZ) : Mat2 := M.map (PadicInt.toZMod (p := 2))

lemma mapMod2_zero : mapMod2 0 = 0 := by
  ext i j; simp [mapMod2]

lemma mapMod2_one : mapMod2 1 = 1 :=
  Matrix.map_one (PadicInt.toZMod (p := 2)) (map_zero _) (map_one _)

lemma mapMod2_add (A B : MatZ) : mapMod2 (A + B) = mapMod2 A + mapMod2 B := by
  ext i j; simp [mapMod2]

lemma mapMod2_sub (A B : MatZ) : mapMod2 (A - B) = mapMod2 A - mapMod2 B := by
  ext i j; simp [mapMod2]

lemma mapMod2_mul (A B : MatZ) : mapMod2 (A * B) = mapMod2 A * mapMod2 B :=
  Matrix.map_mul (f := PadicInt.toZMod (p := 2))

lemma mapMod2_transpose (A : MatZ) : mapMod2 Aᵀ = (mapMod2 A)ᵀ := by
  ext i j; rfl

lemma mapMod2_smul (c : ℤ_[2]) (A : MatZ) :
    mapMod2 (c • A) = PadicInt.toZMod (p := 2) c • mapMod2 A := by
  ext i j; simp [mapMod2]

lemma toZMod_two : PadicInt.toZMod (p := 2) (2 : ℤ_[2]) = 0 := by
  change PadicInt.toZMod (p := 2) ((2 : ℕ) : ℤ_[2]) = 0
  rw [map_natCast]
  rfl

lemma toZMod_two_pow (k : ℕ) (hk : 1 ≤ k) :
    PadicInt.toZMod (p := 2) ((2 : ℤ_[2]) ^ k) = 0 := by
  rw [map_pow, toZMod_two]
  exact zero_pow (by omega)

lemma mapMod2_two_pow_smul (k : ℕ) (hk : 1 ≤ k) (A : MatZ) :
    mapMod2 (((2 : ℤ_[2]) ^ k) • A) = 0 := by
  rw [mapMod2_smul, toZMod_two_pow k hk, zero_smul]

lemma mapMod2_JZ : mapMod2 JZ = J2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mapMod2, JZ, J2, Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]

lemma padic2_two_ne_zero : (2 : ℤ_[2]) ≠ 0 := by
  intro h
  have hnorm : ‖(2 : ℤ_[2])‖ = 0 := by rw [h, norm_zero]
  have h1 : ‖((2 : ℕ) : ℤ_[2]) ^ 1‖ = ((2 : ℕ) : ℝ) ^ (-(1 : ℤ)) :=
    PadicInt.norm_p_pow (p := 2) 1
  simp only [pow_one, Nat.cast_ofNat] at h1
  rw [hnorm] at h1
  norm_num at h1

lemma padic2_two_pow_ne_zero (k : ℕ) : (2 : ℤ_[2]) ^ k ≠ 0 :=
  pow_ne_zero k padic2_two_ne_zero

lemma smul_two_pow_cancel (k : ℕ) {A B : MatZ}
    (h : ((2 : ℤ_[2]) ^ k) • A = ((2 : ℤ_[2]) ^ k) • B) : A = B := by
  ext i j
  have hij : ((2 : ℤ_[2]) ^ k) * A i j = ((2 : ℤ_[2]) ^ k) * B i j := by
    simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun h i) j
  exact mul_left_cancel₀ (padic2_two_pow_ne_zero k) hij

lemma toZMod_eq_zero_iff_dvd (x : ℤ_[2]) :
    PadicInt.toZMod (p := 2) x = 0 ↔ (2 : ℤ_[2]) ∣ x := by
  constructor
  · intro hx
    have hmem : x ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
      rw [← PadicInt.ker_toZMod (p := 2)]
      exact hx
    have hnu : ¬ IsUnit x := fun hu =>
      Ideal.IsMaximal.ne_top (IsLocalRing.maximalIdeal.isMaximal ℤ_[2])
        (Ideal.eq_top_of_isUnit_mem _ hmem hu)
    have hne1 : ‖x‖ ≠ 1 := fun h1 => hnu ((PadicInt.isUnit_iff).mpr h1)
    have hlt1 : ‖x‖ < 1 := lt_of_le_of_ne (PadicInt.norm_le_one x) hne1
    have hdvd : ((2 : ℕ) : ℤ_[2]) ∣ x := (PadicInt.norm_lt_one_iff_dvd x).mp hlt1
    simpa using hdvd
  · rintro ⟨y, rfl⟩
    rw [map_mul, toZMod_two, zero_mul]

lemma exists_two_smul_of_mapMod2_eq (A B : MatZ) (h : mapMod2 A = mapMod2 B) :
    ∃ U : MatZ, A - B = (2 : ℤ_[2]) • U := by
  have hdvd : ∀ i j, ∃ u : ℤ_[2], A i j - B i j = 2 * u := by
    intro i j
    have h0 : PadicInt.toZMod (p := 2) (A i j - B i j) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact congrFun (congrFun h i) j
    exact (toZMod_eq_zero_iff_dvd _).mp h0
  refine ⟨fun i j => Classical.choose (hdvd i j), ?_⟩
  ext i j
  exact Classical.choose_spec (hdvd i j)

lemma spLie_of_congr (k : ℕ) (hk : 1 ≤ k) (A : Sp4Z) (B : MatZ)
    (hA : A.1 = 1 + ((2 : ℤ_[2]) ^ k) • B) :
    (J2 * mapMod2 B)ᵀ = J2 * mapMod2 B := by
  have hsp : A.1ᵀ * JZ * A.1 = JZ := SymplecticGroup.mem_iff'.mp A.2
  rw [hA] at hsp
  have hexp :
      ((2 : ℤ_[2]) ^ k) • (Bᵀ * JZ + JZ * B + ((2 : ℤ_[2]) ^ k) • (Bᵀ * JZ * B)) = 0 := by
    have h1 : (1 + ((2 : ℤ_[2]) ^ k) • B)ᵀ * JZ * (1 + ((2 : ℤ_[2]) ^ k) • B) =
        JZ + ((2 : ℤ_[2]) ^ k) • (Bᵀ * JZ + JZ * B + ((2 : ℤ_[2]) ^ k) • (Bᵀ * JZ * B)) := by
      simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
        Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
      abel
    rw [h1] at hsp
    exact add_left_cancel (hsp.trans (add_zero JZ).symm)
  have hzero : Bᵀ * JZ + JZ * B + ((2 : ℤ_[2]) ^ k) • (Bᵀ * JZ * B) = 0 := by
    apply smul_two_pow_cancel k
    rw [hexp, smul_zero]
  have hmod := congrArg mapMod2 hzero
  rw [mapMod2_add, mapMod2_add, mapMod2_mul, mapMod2_mul, mapMod2_transpose, mapMod2_JZ,
    mapMod2_two_pow_smul k hk, mapMod2_zero, add_zero] at hmod
  have htr : (J2 * mapMod2 B)ᵀ = (mapMod2 B)ᵀ * J2 := by
    rw [Matrix.transpose_mul, J2_transpose]
  rw [← htr] at hmod
  have heq : (J2 * mapMod2 B)ᵀ = -(J2 * mapMod2 B) := eq_neg_of_add_eq_zero_left hmod
  rw [heq]
  ext i j
  exact zmod2_neg_eq _

def Vk (G : Subgroup Sp4Z) (k : ℕ) (hk : 1 ≤ k) : AddSubgroup Mat2 where
  carrier := {X : Mat2 | ∃ A ∈ G, ∃ B : MatZ, A.1 = 1 + ((2 : ℤ_[2]) ^ k) • B ∧ mapMod2 B = X}
  zero_mem' := ⟨1, G.one_mem, 0, by simp, mapMod2_zero⟩
  add_mem' := by
    rintro X Y ⟨A, hA, B, hAB, rfl⟩ ⟨C, hC, D, hCD, rfl⟩
    refine ⟨A * C, G.mul_mem hA hC, B + D + ((2 : ℤ_[2]) ^ k) • (B * D), ?_, ?_⟩
    · change A.1 * C.1 = _
      rw [hAB, hCD]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
        Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
      abel
    · rw [mapMod2_add, mapMod2_add, mapMod2_two_pow_smul k hk, add_zero]
  neg_mem' := by
    intro X hX
    have hneg : -X = X := by ext i j; exact zmod2_neg_eq _
    rwa [hneg]

lemma Vk_conj (G : Subgroup Sp4Z) (hsurj : G.map (OMA.S_mo_291760.reduceModTwo 2) = ⊤)
    (k : ℕ) (hk : 1 ≤ k) (M : Sp4F2) (X : Mat2) (hX : X ∈ Vk G k hk) :
    M.1 * X * (M⁻¹).1 ∈ Vk G k hk := by
  have hM : M ∈ G.map (OMA.S_mo_291760.reduceModTwo 2) := by rw [hsurj]; trivial
  rcases hM with ⟨C, hCG, hCM⟩
  rcases hX with ⟨A, hAG, B, hAB, rfl⟩
  refine ⟨C * A * C⁻¹, G.mul_mem (G.mul_mem hCG hAG) (G.inv_mem hCG),
    C.1 * B * (C⁻¹).1, ?_, ?_⟩
  · have hCC : C.1 * (C⁻¹).1 = 1 := by
      change (C * C⁻¹).1 = (1 : Sp4Z).1
      rw [mul_inv_cancel]
    change C.1 * A.1 * (C⁻¹).1 = _
    rw [hAB]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
    rw [hCC]
  · have hCmod : mapMod2 C.1 = M.1 := congrArg Subtype.val hCM
    have hCinvmod : mapMod2 (C⁻¹).1 = (M⁻¹).1 := by
      have h1 : OMA.S_mo_291760.reduceModTwo 2 C⁻¹ = M⁻¹ := by
        rw [map_inv, hCM]
      exact congrArg Subtype.val h1
    rw [mapMod2_mul, mapMod2_mul, hCmod, hCinvmod]

def matOf4Z (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : ℤ_[2]) : MatZ
  | Sum.inl 0, Sum.inl 0 => a00 | Sum.inl 0, Sum.inl 1 => a01
  | Sum.inl 0, Sum.inr 0 => a02 | Sum.inl 0, Sum.inr 1 => a03
  | Sum.inl 1, Sum.inl 0 => a10 | Sum.inl 1, Sum.inl 1 => a11
  | Sum.inl 1, Sum.inr 0 => a12 | Sum.inl 1, Sum.inr 1 => a13
  | Sum.inr 0, Sum.inl 0 => a20 | Sum.inr 0, Sum.inl 1 => a21
  | Sum.inr 0, Sum.inr 0 => a22 | Sum.inr 0, Sum.inr 1 => a23
  | Sum.inr 1, Sum.inl 0 => a30 | Sum.inr 1, Sum.inl 1 => a31
  | Sum.inr 1, Sum.inr 0 => a32 | Sum.inr 1, Sum.inr 1 => a33

noncomputable def g1Z : MatZ := matOf4Z 1 0 1 0  0 1 0 0  0 0 1 0  0 0 0 1
noncomputable def g2Z : MatZ := matOf4Z 1 0 0 1  0 1 1 0  0 0 1 0  0 0 0 1
noncomputable def E02Z : MatZ := matOf4Z 0 0 1 0  0 0 0 0  0 0 0 0  0 0 0 0
def E02F : Mat2 := matOf4 0 0 1 0  0 0 0 0  0 0 0 0  0 0 0 0

lemma g1Z_mem : g1Z ∈ Matrix.symplecticGroup (Fin 2) ℤ_[2] := by
  rw [SymplecticGroup.mem_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [g1Z, matOf4Z, Matrix.mul_apply, Matrix.transpose_apply, Matrix.J,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Fin.sum_univ_two, Fintype.sum_sum_type]

lemma g2Z_mem : g2Z ∈ Matrix.symplecticGroup (Fin 2) ℤ_[2] := by
  rw [SymplecticGroup.mem_iff']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [g2Z, matOf4Z, Matrix.mul_apply, Matrix.transpose_apply, Matrix.J,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Fin.sum_univ_two, Fintype.sum_sum_type]

lemma g1Z_mul_g1Z : g1Z * g1Z = 1 + (2 : ℤ_[2]) • E02Z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [g1Z, E02Z, matOf4Z, Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_sum_type]; try ring)

lemma g1Z_mul_g2Z : g1Z * g2Z = g2Z * g1Z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [g1Z, g2Z, matOf4Z, Matrix.mul_apply, Fin.sum_univ_two, Fintype.sum_sum_type]

lemma mapMod2_g1Z : mapMod2 g1Z = B02 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mapMod2, g1Z, B02, matOf4Z, matOf4]

lemma mapMod2_g2Z : mapMod2 g2Z = B03 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mapMod2, g2Z, B03, matOf4Z, matOf4]

lemma mapMod2_E02Z : mapMod2 E02Z = E02F := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mapMod2, E02Z, E02F, matOf4Z, matOf4]

lemma diag_obstruction_X1 (U : Mat2) (hU : (J2 * U)ᵀ = J2 * U) :
    (J2 * (E02F + B02 * U * B02 + U)) (Sum.inr 0) (Sum.inr 0) =
      1 + (J2 * U) (Sum.inl 0) (Sum.inl 0) := by
  have hB : J2 * B02 = B02ᵀ * J2 := by decide
  have h1 : J2 * (E02F + B02 * U * B02 + U) =
      J2 * E02F + B02ᵀ * (J2 * U) * B02 + J2 * U := by
    rw [Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hB,
      Matrix.mul_assoc B02ᵀ J2 U, Matrix.mul_assoc]
  rw [h1]
  set S : Mat2 := J2 * U
  have hsym : S (Sum.inr 0) (Sum.inl 0) = S (Sum.inl 0) (Sum.inr 0) := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hU (Sum.inl 0)) (Sum.inr 0)
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    J2_apply, swapIdx, E02F, B02, matOf4, Fin.sum_univ_two, Fintype.sum_sum_type]
  simp only [reduceCtorEq, Sum.inl.injEq, Fin.isValue, one_ne_zero,
    ↓reduceIte, zero_mul, mul_zero, one_mul, mul_one, add_zero, hsym]
  have hadd1 : S (Sum.inl 0) (Sum.inr 0) + S (Sum.inl 0) (Sum.inr 0) = 0 := zmod2_add_self _
  have hadd2 : S (Sum.inr 0) (Sum.inr 0) + S (Sum.inr 0) (Sum.inr 0) = 0 := zmod2_add_self _
  calc
    1 + (S (Sum.inl 0) (Sum.inl 0) + S (Sum.inl 0) (Sum.inr 0) +
        (S (Sum.inl 0) (Sum.inr 0) + S (Sum.inr 0) (Sum.inr 0))) + S (Sum.inr 0) (Sum.inr 0)
      = 1 + S (Sum.inl 0) (Sum.inl 0) +
        (S (Sum.inl 0) (Sum.inr 0) + S (Sum.inl 0) (Sum.inr 0)) +
        (S (Sum.inr 0) (Sum.inr 0) + S (Sum.inr 0) (Sum.inr 0)) := by ring
    _ = 1 + S (Sum.inl 0) (Sum.inl 0) := by rw [hadd1, hadd2]; ring

lemma J2_mul_conj_eq (M U : Mat2) (hM : J2 * M = Mᵀ * J2) :
    J2 * (M * U * M) = Mᵀ * (J2 * U) * M := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hM, Matrix.mul_assoc Mᵀ J2 U, Matrix.mul_assoc]

lemma diag_obstruction_X3 (U V : Mat2) (hU : (J2 * U)ᵀ = J2 * U) (hV : (J2 * V)ᵀ = J2 * V) :
    (J2 * (B02 * U * B02 + (B02 * B03) * U * (B02 * B03) +
      B03 * V * B03 + (B02 * B03) * V * (B02 * B03))) (Sum.inr 1) (Sum.inr 1) =
      (J2 * U) (Sum.inl 0) (Sum.inl 0) := by
  have hB2 : J2 * B02 = B02ᵀ * J2 := by decide
  have hB3 : J2 * B03 = B03ᵀ * J2 := by decide
  have hB23 : J2 * (B02 * B03) = (B02 * B03)ᵀ * J2 := by
    have hcomm : B02 * B03 = B03 * B02 := by decide
    rw [← Matrix.mul_assoc, hB2, Matrix.mul_assoc, hB3, ← Matrix.mul_assoc,
      ← Matrix.transpose_mul, hcomm]
  have h1 : J2 * (B02 * U * B02 + (B02 * B03) * U * (B02 * B03) +
      B03 * V * B03 + (B02 * B03) * V * (B02 * B03)) =
      B02ᵀ * (J2 * U) * B02 + (B02 * B03)ᵀ * (J2 * U) * (B02 * B03) +
      B03ᵀ * (J2 * V) * B03 + (B02 * B03)ᵀ * (J2 * V) * (B02 * B03) := by
    simp only [Matrix.mul_add, J2_mul_conj_eq B02 U hB2, J2_mul_conj_eq (B02 * B03) U hB23,
      J2_mul_conj_eq B03 V hB3, J2_mul_conj_eq (B02 * B03) V hB23]
  rw [h1]
  have hsymU : (J2 * U) (Sum.inr 1) (Sum.inl 0) = (J2 * U) (Sum.inl 0) (Sum.inr 1) := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hU (Sum.inl 0)) (Sum.inr 1)
  have hsymV : (J2 * V) (Sum.inr 1) (Sum.inl 0) = (J2 * V) (Sum.inl 0) (Sum.inr 1) := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hV (Sum.inl 0)) (Sum.inr 1)
  have hcolB2 : ∀ r, B02 r (Sum.inr 1) = if r = Sum.inr 1 then 1 else 0 := by
    intro r; fin_cases r <;> decide
  have hcolB3 : ∀ r, B03 r (Sum.inr 1) = if r = Sum.inl 0 ∨ r = Sum.inr 1 then 1 else 0 := by
    intro r; fin_cases r <;> decide
  have hcolB23 : ∀ r, (B02 * B03) r (Sum.inr 1) = if r = Sum.inl 0 ∨ r = Sum.inr 1 then 1 else 0 := by
    intro r; fin_cases r <;> decide
  have heval1 : ∀ S : Mat2, (B02ᵀ * S * B02) (Sum.inr 1) (Sum.inr 1) = S (Sum.inr 1) (Sum.inr 1) := by
    intro S
    simp [Matrix.mul_apply, Matrix.transpose_apply, hcolB2]
  have heval2 : ∀ S : Mat2, S (Sum.inr 1) (Sum.inl 0) = S (Sum.inl 0) (Sum.inr 1) →
      (B03ᵀ * S * B03) (Sum.inr 1) (Sum.inr 1) = S (Sum.inl 0) (Sum.inl 0) + S (Sum.inr 1) (Sum.inr 1) := by
    intro S hs
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hcolB3,
      Fin.sum_univ_two, Fintype.sum_sum_type, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
      Fin.isValue, zero_ne_one, one_ne_zero, or_false, false_or, ↓reduceIte,
      zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, hs]
    have ha : S (Sum.inl 0) (Sum.inr 1) + S (Sum.inl 0) (Sum.inr 1) = 0 := zmod2_add_self _
    calc
      S (Sum.inl 0) (Sum.inl 0) + S (Sum.inl 0) (Sum.inr 1) +
          (S (Sum.inl 0) (Sum.inr 1) + S (Sum.inr 1) (Sum.inr 1))
        = S (Sum.inl 0) (Sum.inl 0) + S (Sum.inr 1) (Sum.inr 1) +
          (S (Sum.inl 0) (Sum.inr 1) + S (Sum.inl 0) (Sum.inr 1)) := by ring
      _ = S (Sum.inl 0) (Sum.inl 0) + S (Sum.inr 1) (Sum.inr 1) := by rw [ha]; ring
  have heval3 : ∀ S : Mat2, S (Sum.inr 1) (Sum.inl 0) = S (Sum.inl 0) (Sum.inr 1) →
      ((B02 * B03)ᵀ * S * (B02 * B03)) (Sum.inr 1) (Sum.inr 1) =
        S (Sum.inl 0) (Sum.inl 0) + S (Sum.inr 1) (Sum.inr 1) := by
    intro S hs
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hcolB23,
      Fin.sum_univ_two, Fintype.sum_sum_type, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
      Fin.isValue, zero_ne_one, one_ne_zero, or_false, false_or, ↓reduceIte,
      zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, hs]
    have ha : S (Sum.inl 0) (Sum.inr 1) + S (Sum.inl 0) (Sum.inr 1) = 0 := zmod2_add_self _
    calc
      S (Sum.inl 0) (Sum.inl 0) + S (Sum.inl 0) (Sum.inr 1) +
          (S (Sum.inl 0) (Sum.inr 1) + S (Sum.inr 1) (Sum.inr 1))
        = S (Sum.inl 0) (Sum.inl 0) + S (Sum.inr 1) (Sum.inr 1) +
          (S (Sum.inl 0) (Sum.inr 1) + S (Sum.inl 0) (Sum.inr 1)) := by ring
      _ = S (Sum.inl 0) (Sum.inl 0) + S (Sum.inr 1) (Sum.inr 1) := by rw [ha]; ring
  simp only [Matrix.add_apply]
  rw [heval1 (J2 * U), heval3 (J2 * U) hsymU, heval2 (J2 * V) hsymV, heval3 (J2 * V) hsymV]
  have h1U : (J2 * U) (Sum.inr 1) (Sum.inr 1) + (J2 * U) (Sum.inr 1) (Sum.inr 1) = 0 := zmod2_add_self _
  have h1V : (J2 * V) (Sum.inl 0) (Sum.inl 0) + (J2 * V) (Sum.inl 0) (Sum.inl 0) = 0 := zmod2_add_self _
  have h2V : (J2 * V) (Sum.inr 1) (Sum.inr 1) + (J2 * V) (Sum.inr 1) (Sum.inr 1) = 0 := zmod2_add_self _
  calc
    (J2 * U) (Sum.inr 1) (Sum.inr 1) + ((J2 * U) (Sum.inl 0) (Sum.inl 0) + (J2 * U) (Sum.inr 1) (Sum.inr 1)) +
        ((J2 * V) (Sum.inl 0) (Sum.inl 0) + (J2 * V) (Sum.inr 1) (Sum.inr 1)) +
        ((J2 * V) (Sum.inl 0) (Sum.inl 0) + (J2 * V) (Sum.inr 1) (Sum.inr 1))
      = (J2 * U) (Sum.inl 0) (Sum.inl 0) +
        ((J2 * U) (Sum.inr 1) (Sum.inr 1) + (J2 * U) (Sum.inr 1) (Sum.inr 1)) +
        ((J2 * V) (Sum.inl 0) (Sum.inl 0) + (J2 * V) (Sum.inl 0) (Sum.inl 0)) +
        ((J2 * V) (Sum.inr 1) (Sum.inr 1) + (J2 * V) (Sum.inr 1) (Sum.inr 1)) := by ring
    _ = (J2 * U) (Sum.inl 0) (Sum.inl 0) := by rw [h1U, h1V, h2V]; ring

lemma V1_eq_all (G : Subgroup Sp4Z)
    (hsurj : G.map (OMA.S_mo_291760.reduceModTwo 2) = ⊤) :
    ∀ X : Mat2, (J2 * X)ᵀ = J2 * X → X ∈ Vk G 1 (le_refl 1) := by
  let g1 : Sp4Z := ⟨g1Z, g1Z_mem⟩
  let g2 : Sp4Z := ⟨g2Z, g2Z_mem⟩
  have h1mem : OMA.S_mo_291760.reduceModTwo 2 g1 ∈ G.map (OMA.S_mo_291760.reduceModTwo 2) := by
    rw [hsurj]; trivial
  have h2mem : OMA.S_mo_291760.reduceModTwo 2 g2 ∈ G.map (OMA.S_mo_291760.reduceModTwo 2) := by
    rw [hsurj]; trivial
  rcases h1mem with ⟨A, hAG, hAmod⟩
  rcases h2mem with ⟨B, hBG, hBmod⟩
  have hA1 : mapMod2 (g1⁻¹ * A).1 = mapMod2 1 := by
    rw [mapMod2_one]
    have h := congrArg Subtype.val (show OMA.S_mo_291760.reduceModTwo 2 (g1⁻¹ * A) = 1 by
      rw [map_mul, map_inv, hAmod, inv_mul_cancel])
    exact h
  have hB1 : mapMod2 (g2⁻¹ * B).1 = mapMod2 1 := by
    rw [mapMod2_one]
    have h := congrArg Subtype.val (show OMA.S_mo_291760.reduceModTwo 2 (g2⁻¹ * B) = 1 by
      rw [map_mul, map_inv, hBmod, inv_mul_cancel])
    exact h
  rcases exists_two_smul_of_mapMod2_eq _ _ hA1 with ⟨U, hUsub⟩
  rcases exists_two_smul_of_mapMod2_eq _ _ hB1 with ⟨V, hVsub⟩
  have hUeq : (g1⁻¹ * A).1 = 1 + ((2 : ℤ_[2]) ^ 1) • U := by
    rw [pow_one, ← hUsub]; abel
  have hVeq : (g2⁻¹ * B).1 = 1 + ((2 : ℤ_[2]) ^ 1) • V := by
    rw [pow_one, ← hVsub]; abel
  have hUsym : (J2 * mapMod2 U)ᵀ = J2 * mapMod2 U := spLie_of_congr 1 (le_refl 1) (g1⁻¹ * A) U hUeq
  have hVsym : (J2 * mapMod2 V)ᵀ = J2 * mapMod2 V := spLie_of_congr 1 (le_refl 1) (g2⁻¹ * B) V hVeq
  have hA_eq : A.1 = g1Z * (1 + (2 : ℤ_[2]) • U) := by
    have := congrArg (fun M : Sp4Z => M.1) (mul_inv_cancel_left g1 A)
    change g1Z * (g1⁻¹ * A).1 = A.1 at this
    rw [← this, hUeq, pow_one]
  have hB_eq : B.1 = g2Z * (1 + (2 : ℤ_[2]) • V) := by
    have := congrArg (fun M : Sp4Z => M.1) (mul_inv_cancel_left g2 B)
    change g2Z * (g2⁻¹ * B).1 = B.1 at this
    rw [← this, hVeq, pow_one]
  -- Element 1: A * A ∈ G
  let X1 : MatZ := E02Z + g1Z * U * g1Z + g1Z * g1Z * U + (2 : ℤ_[2]) • (g1Z * U * g1Z * U)
  have hAA_eq : (A * A).1 = 1 + ((2 : ℤ_[2]) ^ 1) • X1 := by
    change A.1 * A.1 = _
    rw [hA_eq, pow_one]
    simp only [X1, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc g1Z g1Z, g1Z_mul_g1Z]
    simp only [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, smul_add]
    abel
  have hX1_mem : mapMod2 X1 ∈ Vk G 1 (le_refl 1) :=
    ⟨A * A, G.mul_mem hAG hAG, X1, hAA_eq, rfl⟩
  have hX1_sym : (J2 * mapMod2 X1)ᵀ = J2 * mapMod2 X1 :=
    spLie_of_congr 1 (le_refl 1) (A * A) X1 hAA_eq
  have hB02_sq : B02 * B02 = 1 := by decide
  have hB03_sq : B03 * B03 = 1 := by decide
  have hB02_B03 : B02 * B03 = B03 * B02 := by decide
  have hX1_mod : mapMod2 X1 = E02F + B02 * mapMod2 U * B02 + mapMod2 U := by
    dsimp [X1]
    rw [mapMod2_add, mapMod2_add, mapMod2_add, mapMod2_E02Z,
      mapMod2_mul, mapMod2_mul, mapMod2_mul, mapMod2_mul, mapMod2_g1Z,
      hB02_sq, Matrix.one_mul]
    have h2 : mapMod2 ((2 : ℤ_[2]) • (g1Z * U * g1Z * U)) = 0 := by
      simpa [pow_one] using mapMod2_two_pow_smul 1 (le_refl 1) (g1Z * U * g1Z * U)
    rw [h2, add_zero]
  -- Element 2: K = A * B * A⁻¹ * B⁻¹ ∈ G
  let K : Sp4Z := A * B * A⁻¹ * B⁻¹
  have hKG : K ∈ G :=
    G.mul_mem (G.mul_mem (G.mul_mem hAG hBG) (G.inv_mem hAG)) (G.inv_mem hBG)
  have hA2 : mapMod2 A.1 = B02 := (congrArg Subtype.val hAmod).trans mapMod2_g1Z
  have hB2 : mapMod2 B.1 = B03 := (congrArg Subtype.val hBmod).trans mapMod2_g2Z
  have hKBA : K.1 * (B.1 * A.1) = A.1 * B.1 := by
    have hgrp : K * (B * A) = A * B := by dsimp [K]; group
    exact congrArg Subtype.val hgrp
  have hKmod : mapMod2 K.1 = mapMod2 1 := by
    rw [mapMod2_one]
    have hKmul : mapMod2 K.1 * (B03 * B02) = B02 * B03 := by
      have h2 := congrArg mapMod2 hKBA
      rw [mapMod2_mul, mapMod2_mul, mapMod2_mul, hA2, hB2] at h2
      exact h2
    have hprod1 : (B03 * B02) * (B02 * B03) = 1 := by decide
    have hprod2 : (B02 * B03) * (B02 * B03) = 1 := by decide
    calc
      mapMod2 K.1 = mapMod2 K.1 * ((B03 * B02) * (B02 * B03)) := by rw [hprod1, Matrix.mul_one]
      _ = (mapMod2 K.1 * (B03 * B02)) * (B02 * B03) := by simp only [Matrix.mul_assoc]
      _ = (B02 * B03) * (B02 * B03) := by rw [hKmul]
      _ = 1 := hprod2
  rcases exists_two_smul_of_mapMod2_eq _ _ hKmod with ⟨X3, hX3sub⟩
  have hK_eq : K.1 = 1 + ((2 : ℤ_[2]) ^ 1) • X3 := by
    rw [pow_one, ← hX3sub]; abel
  have hX3_mem : mapMod2 X3 ∈ Vk G 1 (le_refl 1) := ⟨K, hKG, X3, hK_eq, rfl⟩
  have hX3_sym : (J2 * mapMod2 X3)ᵀ = J2 * mapMod2 X3 :=
    spLie_of_congr 1 (le_refl 1) K X3 hK_eq
  have hX3_lin :
      ((2 : ℤ_[2]) ^ 1) • (X3 * (B.1 * A.1)) =
        ((2 : ℤ_[2]) ^ 1) • (g1Z * U * g2Z + g1Z * g2Z * V - g2Z * V * g1Z - g2Z * g1Z * U +
          (2 : ℤ_[2]) • (g1Z * U * g2Z * V - g2Z * V * g1Z * U)) := by
    have hlhs : ((2 : ℤ_[2]) ^ 1) • (X3 * (B.1 * A.1)) = A.1 * B.1 - B.1 * A.1 := by
      have hsub : ((2 : ℤ_[2]) ^ 1) • X3 = K.1 - 1 := by rw [hK_eq]; abel
      rw [← Matrix.smul_mul, hsub, Matrix.sub_mul, Matrix.one_mul, hKBA]
    rw [hlhs, hA_eq, hB_eq, pow_one]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub, smul_smul, Matrix.mul_assoc]
    rw [g1Z_mul_g2Z]
    abel
  have hX3_eqZ := smul_two_pow_cancel 1 hX3_lin
  have hX3_mod_mul := congrArg mapMod2 hX3_eqZ
  have hBA_mod : mapMod2 (B.1 * A.1) = B03 * B02 := by
    rw [mapMod2_mul, hA2, hB2]
  have hX3_mod : mapMod2 X3 =
      B02 * mapMod2 U * B02 + (B02 * B03) * mapMod2 U * (B02 * B03) +
      B03 * mapMod2 V * B03 + (B02 * B03) * mapMod2 V * (B02 * B03) := by
    have h2z : mapMod2 ((2 : ℤ_[2]) • (g1Z * U * g2Z * V - g2Z * V * g1Z * U)) = 0 := by
      simpa [pow_one] using mapMod2_two_pow_smul 1 (le_refl 1) _
    rw [mapMod2_mul, hBA_mod, mapMod2_add, h2z, add_zero,
      mapMod2_sub, mapMod2_sub, mapMod2_add,
      mapMod2_mul, mapMod2_mul, mapMod2_mul, mapMod2_mul, mapMod2_mul, mapMod2_mul,
      mapMod2_mul, mapMod2_mul, mapMod2_g1Z, mapMod2_g2Z] at hX3_mod_mul
    have hsub_add : ∀ P Q : Mat2, P - Q = P + Q := fun P Q => by
      ext i j; simp [sub_eq_add_neg]
    rw [hsub_add, hsub_add] at hX3_mod_mul
    have hmul_r := congrArg (fun M : Mat2 => M * (B02 * B03)) hX3_mod_mul
    have hrhs_id : (B03 * B02) * (B02 * B03) = 1 := by decide
    rw [Matrix.mul_assoc, hrhs_id, Matrix.mul_one] at hmul_r
    rw [hmul_r]
    simp only [Matrix.add_mul, Matrix.mul_assoc]
    have ht1 : B03 * (B02 * B03) = B02 := by decide
    have ht2 : B02 * (B02 * B03) = B03 := by decide
    rw [ht1, ht2]
    have hc1 : B03 * (B02 * (mapMod2 U * (B02 * B03))) =
        (B02 * B03) * mapMod2 U * (B02 * B03) := by
      rw [← Matrix.mul_assoc B03 B02, ← hB02_B03]
      simp [Matrix.mul_assoc]
    have hc2 : B02 * (B03 * (mapMod2 V * (B02 * B03))) =
        (B02 * B03) * mapMod2 V * (B02 * B03) := by
      simp [Matrix.mul_assoc]
    rw [hc1, hc2]
    simp only [Matrix.mul_assoc]
    abel
  -- Combine diagonal obstructions!
  have hd1 : (J2 * mapMod2 X1) (Sum.inr 0) (Sum.inr 0) =
      1 + (J2 * mapMod2 U) (Sum.inl 0) (Sum.inl 0) := by
    rw [hX1_mod]; exact diag_obstruction_X1 (mapMod2 U) hUsym
  have hd3 : (J2 * mapMod2 X3) (Sum.inr 1) (Sum.inr 1) =
      (J2 * mapMod2 U) (Sum.inl 0) (Sum.inl 0) := by
    rw [hX3_mod]; exact diag_obstruction_X3 (mapMod2 U) (mapMod2 V) hUsym hVsym
  have hseed : ∃ X ∈ Vk G 1 (le_refl 1), (J2 * X)ᵀ = J2 * X ∧ ∃ i : Idx, (J2 * X) i i ≠ 0 := by
    by_cases h0 : (J2 * mapMod2 U) (Sum.inl 0) (Sum.inl 0) = 0
    · refine ⟨mapMod2 X1, hX1_mem, hX1_sym, Sum.inr 0, ?_⟩
      rw [hd1, h0, add_zero]
      decide
    · refine ⟨mapMod2 X3, hX3_mem, hX3_sym, Sum.inr 1, ?_⟩
      rw [hd3]
      exact h0
  exact spLie_addSubgroup_eq_all (Vk G 1 (le_refl 1)) (Vk_conj G hsurj 1 (le_refl 1)) hseed

lemma V2_eq_all (G : Subgroup Sp4Z)
    (hsurj : G.map (OMA.S_mo_291760.reduceModTwo 2) = ⊤) :
    ∀ X : Mat2, (J2 * X)ᵀ = J2 * X → X ∈ Vk G 2 (by omega) := by
  let X0 : Mat2 := J2 * E00
  have hX0_sym : (J2 * X0)ᵀ = J2 * X0 := by decide
  have hX0_sq : X0 * X0 = 0 := by decide
  have hX0_diag : (J2 * X0) (Sum.inl 0) (Sum.inl 0) ≠ 0 := by decide
  have hX0_V1 : X0 ∈ Vk G 1 (le_refl 1) := V1_eq_all G hsurj X0 hX0_sym
  rcases hX0_V1 with ⟨A, hAG, B, hAB, hBmod⟩
  have hAA : (A * A).1 = 1 + ((2 : ℤ_[2]) ^ 2) • (B + B * B) := by
    change A.1 * A.1 = _
    rw [hAB, pow_one]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul]
    have h4 : (2 : ℤ_[2]) ^ 2 = (2 : ℤ_[2]) * 2 := by ring
    have h22 : (2 : ℤ_[2]) • B + (2 : ℤ_[2]) • B = ((2 : ℤ_[2]) * 2) • B := by
      rw [← add_smul]; congr 1; ring
    rw [h4, ← add_assoc, add_assoc (1 : MatZ), h22, add_assoc]
  have hX0_V2 : X0 ∈ Vk G 2 (by omega) := by
    refine ⟨A * A, G.mul_mem hAG hAG, B + B * B, hAA, ?_⟩
    rw [mapMod2_add, mapMod2_mul, hBmod, hX0_sq, add_zero]
  exact spLie_addSubgroup_eq_all (Vk G 2 (by omega)) (Vk_conj G hsurj 2 (by omega))
    ⟨X0, hX0_V2, hX0_sym, Sum.inl 0, hX0_diag⟩

lemma Vk_eq_all (G : Subgroup Sp4Z)
    (hsurj : G.map (OMA.S_mo_291760.reduceModTwo 2) = ⊤) :
    ∀ k : ℕ, (hk : 1 ≤ k) → ∀ X : Mat2, (J2 * X)ᵀ = J2 * X → X ∈ Vk G k hk := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ m ih =>
    intro hk
    cases m with
    | zero => exact V1_eq_all G hsurj
    | succ n =>
      cases n with
      | zero => exact V2_eq_all G hsurj
      | succ r =>
        intro X hX
        have hprev : X ∈ Vk G (r + 2) (by omega) := ih (by omega) X hX
        rcases hprev with ⟨A, hAG, B, hAB, hBmod⟩
        refine ⟨A * A, G.mul_mem hAG hAG, B + ((2 : ℤ_[2]) ^ (r + 1)) • (B * B), ?_, ?_⟩
        · change A.1 * A.1 = _
          rw [hAB]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul,
            Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul]
          have hpow1 : (2 : ℤ_[2]) ^ (r + 2) + (2 : ℤ_[2]) ^ (r + 2) = (2 : ℤ_[2]) ^ (r + 3) := by
            ring
          have hpow2 : (2 : ℤ_[2]) ^ (r + 2) * (2 : ℤ_[2]) ^ (r + 2) =
              (2 : ℤ_[2]) ^ (r + 3) * (2 : ℤ_[2]) ^ (r + 1) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          calc
            1 + (2 : ℤ_[2]) ^ (r + 2) • B + ((2 : ℤ_[2]) ^ (r + 2) • B +
                ((2 : ℤ_[2]) ^ (r + 2) * (2 : ℤ_[2]) ^ (r + 2)) • (B * B))
              = 1 + (((2 : ℤ_[2]) ^ (r + 2) + (2 : ℤ_[2]) ^ (r + 2)) • B +
                ((2 : ℤ_[2]) ^ (r + 2) * (2 : ℤ_[2]) ^ (r + 2)) • (B * B)) := by
                  rw [add_smul]; abel
            _ = 1 + ((2 : ℤ_[2]) ^ (r + 3) • B +
                ((2 : ℤ_[2]) ^ (r + 3) * (2 : ℤ_[2]) ^ (r + 1)) • (B * B)) := by
                  rw [hpow1, hpow2]
        · rw [mapMod2_add, mapMod2_two_pow_smul (r + 1) (by omega), add_zero, hBmod]

lemma approx_by_G (G : Subgroup Sp4Z)
    (hsurj : G.map (OMA.S_mo_291760.reduceModTwo 2) = ⊤) (M : Sp4Z) :
    ∀ k : ℕ, 1 ≤ k → ∃ g ∈ G, ∃ D : MatZ, M.1 - g.1 = ((2 : ℤ_[2]) ^ k) • D := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ m ih =>
    intro hk
    cases m with
    | zero =>
      have hM : OMA.S_mo_291760.reduceModTwo 2 M ∈ G.map (OMA.S_mo_291760.reduceModTwo 2) := by
        rw [hsurj]; trivial
      rcases hM with ⟨g, hgG, hgM⟩
      have hmod : mapMod2 M.1 = mapMod2 g.1 := (congrArg Subtype.val hgM).symm
      rcases exists_two_smul_of_mapMod2_eq M.1 g.1 hmod with ⟨D, hD⟩
      exact ⟨g, hgG, D, by rwa [pow_one]⟩
    | succ n =>
      rcases ih (by omega) with ⟨g, hgG, D, hD⟩
      let Q : Sp4Z := M * g⁻¹
      have hQ : Q.1 = 1 + ((2 : ℤ_[2]) ^ (n + 1)) • (D * (g⁻¹).1) := by
        have hgg : g.1 * (g⁻¹).1 = 1 := by
          change (g * g⁻¹).1 = (1 : Sp4Z).1
          rw [mul_inv_cancel]
        have h1 : Q.1 - 1 = (M.1 - g.1) * (g⁻¹).1 := by
          change M.1 * (g⁻¹).1 - 1 = _
          rw [Matrix.sub_mul, hgg]
        rw [hD, Matrix.smul_mul] at h1
        exact eq_add_of_sub_eq' (by simpa [add_comm] using h1)
      have hXsym : (J2 * mapMod2 (D * (g⁻¹).1))ᵀ = J2 * mapMod2 (D * (g⁻¹).1) :=
        spLie_of_congr (n + 1) (by omega) Q (D * (g⁻¹).1) hQ
      have hXmem := Vk_eq_all G hsurj (n + 1) (by omega) _ hXsym
      rcases hXmem with ⟨h, hhG, C, hCeq, hCmod⟩
      rcases exists_two_smul_of_mapMod2_eq (D * (g⁻¹).1) C hCmod.symm with ⟨R, hR⟩
      refine ⟨h * g, G.mul_mem hhG hgG, R * g.1, ?_⟩
      have hQg : Q.1 * g.1 = M.1 :=
        congrArg Subtype.val (inv_mul_cancel_right M g)
      calc
        M.1 - (h * g).1 = (Q.1 - h.1) * g.1 := by
          change M.1 - h.1 * g.1 = _
          rw [Matrix.sub_mul, hQg]
        _ = (((2 : ℤ_[2]) ^ (n + 1)) • (D * (g⁻¹).1 - C)) * g.1 := by
          rw [hQ, hCeq, smul_sub]
          congr 1; abel
        _ = (((2 : ℤ_[2]) ^ (n + 1)) • ((2 : ℤ_[2]) • R)) * g.1 := by rw [hR]
        _ = ((2 : ℤ_[2]) ^ (n + 2)) • (R * g.1) := by
          rw [smul_smul, ← pow_succ, Matrix.smul_mul]

lemma dense_of_surj_mod_two (G : Subgroup Sp4Z)
    (hclosed : IsClosed (G : Set Sp4Z))
    (hsurj : G.map (OMA.S_mo_291760.reduceModTwo 2) = ⊤) :
    G = ⊤ := by
  ext M
  simp only [Subgroup.mem_top, iff_true]
  have happ : ∀ n : ℕ, ∃ g : Sp4Z, g ∈ G ∧ ∃ D : MatZ, M.1 - g.1 = ((2 : ℤ_[2]) ^ (n + 1)) • D :=
    fun n => approx_by_G G hsurj M (n + 1) (by omega)
  let seq : ℕ → Sp4Z := fun n => Classical.choose (happ n)
  have hseq_mem : ∀ n : ℕ, seq n ∈ G := fun n => (Classical.choose_spec (happ n)).1
  have hseq_eq : ∀ n : ℕ, ∃ D : MatZ, M.1 - (seq n).1 = ((2 : ℤ_[2]) ^ (n + 1)) • D :=
    fun n => (Classical.choose_spec (happ n)).2
  have htend : Filter.Tendsto seq Filter.atTop (nhds M) := by
    rw [tendsto_subtype_rng]
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    have ht0 : Filter.Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    rw [Metric.tendsto_atTop] at ht0
    rcases ht0 ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rcases hseq_eq n with ⟨D, hD⟩
    have hentry : M.1 i j - (seq n).1 i j = ((2 : ℤ_[2]) ^ (n + 1)) * D i j := by
      simpa [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hD i) j
    have hmem_span : M.1 i j - (seq n).1 i j ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ (n + 1)} := by
      rw [Ideal.mem_span_singleton]
      exact ⟨D i j, by simpa using hentry⟩
    have hnorm : ‖M.1 i j - (seq n).1 i j‖ ≤ ((2 : ℕ) : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) :=
      (PadicInt.norm_le_pow_iff_mem_span_pow (p := 2) _ (n + 1)).mpr hmem_span
    have hdist : dist ((seq n).1 i j) (M.1 i j) = ‖M.1 i j - (seq n).1 i j‖ := by
      rw [dist_comm, dist_eq_norm]
    have hpow_le : ((2 : ℕ) : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) ≤ (1 / 2 : ℝ) ^ n := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow, Nat.cast_ofNat]
      gcongr
      · norm_num
      · omega
    have hlt : (1 / 2 : ℝ) ^ n < ε := by
      have := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    exact lt_of_le_of_lt (hdist ▸ hnorm.trans hpow_le) hlt
  exact hclosed.mem_of_tendsto htend (Filter.Eventually.of_forall hseq_mem)

lemma map_eq_top_of_equiv_perm6 (G : Subgroup Sp4Z)
    (heq : G.map (OMA.S_mo_291760.reduceModTwo 2) ≃* Equiv.Perm (Fin 6)) :
    G.map (OMA.S_mo_291760.reduceModTwo 2) = ⊤ := by
  let H := G.map (OMA.S_mo_291760.reduceModTwo 2)
  have hcardH : Nat.card H = 720 := by
    rw [Nat.card_congr heq.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    decide
  have hcardSp : Nat.card Sp4F2 = 720 := card_sp4_zmod2
  have : Finite H := Nat.finite_of_card_ne_zero (by omega)
  have : Finite Sp4F2 := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype H := Fintype.ofFinite H
  let _ : Fintype Sp4F2 := Fintype.ofFinite Sp4F2
  have hfin : Fintype.card H = Fintype.card Sp4F2 := by
    have h1 := Nat.card_eq_fintype_card (α := H)
    have h2 := Nat.card_eq_fintype_card (α := Sp4F2)
    omega
  ext x
  simp only [Subgroup.mem_top, iff_true]
  have hbij : Function.Bijective (Subtype.val : H → Sp4F2) :=
    (Fintype.bijective_iff_injective_and_card (Subtype.val : H → Sp4F2)).mpr
      ⟨Subtype.val_injective, hfin⟩
  rcases hbij.2 x with ⟨⟨y, hy⟩, rfl⟩
  exact hy

end MO291760

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_291760.main) := by
  intro hmain
  rcases hmain 2 2 (le_refl 2) (Or.inr rfl) with ⟨G, hclosed, hinf, ⟨heq⟩⟩
  have hsurj : G.map (OMA.S_mo_291760.reduceModTwo 2) = ⊤ :=
    MO291760.map_eq_top_of_equiv_perm6 G heq
  have htop : G = ⊤ := MO291760.dense_of_surj_mod_two G hclosed hsurj
  have hsub : Subsingleton (Matrix.symplecticGroup (Fin 2) ℤ_[2] ⧸ G) := by
    refine ⟨fun a b => ?_⟩
    induction a using QuotientGroup.induction_on with
    | H x =>
      induction b using QuotientGroup.induction_on with
      | H y =>
        rw [QuotientGroup.eq]
        rw [htop]
        trivial
  have : Finite (Matrix.symplecticGroup (Fin 2) ℤ_[2] ⧸ G) := Finite.of_subsingleton
  exact not_finite (Matrix.symplecticGroup (Fin 2) ℤ_[2] ⧸ G)
