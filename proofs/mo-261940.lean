import OMAStatements.S_mo_261940
import Mathlib
-- Credit: @pankajarm

open Matrix

namespace OMA.P_mo_261940

abbrev Vec (m : ℕ) := Fin m → ZMod 3

abbrev Lin (m : ℕ) := GL (Fin m) (ZMod 3)

noncomputable def act (m : ℕ) : Lin m →* MulAut (Multiplicative (Vec m)) where
  toFun g :=
    { toFun := fun v => Multiplicative.ofAdd ((g : Matrix (Fin m) (Fin m) (ZMod 3)) *ᵥ v.toAdd)
      invFun := fun v =>
        Multiplicative.ofAdd (((g⁻¹ : Lin m) : Matrix (Fin m) (Fin m) (ZMod 3)) *ᵥ v.toAdd)
      left_inv := fun v => by
        simp [Matrix.mulVec_mulVec]
      right_inv := fun v => by
        simp [Matrix.mulVec_mulVec]
      map_mul' := fun v w => by
        simp [Matrix.mulVec_add] }
  map_one' := by ext v; simp
  map_mul' := fun g h => by ext v; simp [Matrix.mulVec_mulVec]

abbrev Grp (m : ℕ) := Multiplicative (Vec m) ⋊[act m] Lin m

theorem negone_inv (m : ℕ) : (-1 : Lin m)⁻¹ = -1 :=
  inv_eq_of_mul_eq_one_right (by rw [neg_one_mul, neg_neg])

def Hsub (m : ℕ) : Subgroup (Grp m) where
  carrier := {p | p.right = 1 ∨ p.right = -1}
  mul_mem' := by
    rintro a b (ha | ha) (hb | hb) <;>
      simp [SemidirectProduct.mul_right, ha, hb]
  one_mem' := by simp
  inv_mem' := by
    rintro a (ha | ha) <;> simp [SemidirectProduct.inv_right, ha, negone_inv]

theorem mem_H {m : ℕ} (p : Grp m) : p ∈ Hsub m ↔ p.right = 1 ∨ p.right = -1 := Iff.rfl

theorem Hnormal (m : ℕ) : (Hsub m).Normal := ⟨fun n hn g => by
  rw [mem_H] at hn ⊢
  rcases hn with h | h
  · left; simp [SemidirectProduct.mul_right, SemidirectProduct.inv_right, h]
  · right; simp [SemidirectProduct.mul_right, SemidirectProduct.inv_right, h]⟩

theorem one_ne_negone {m : ℕ} (hm : 1 ≤ m) : (1 : Lin m) ≠ -1 := by
  intro h
  have h2 := congrArg (fun g : Lin m => (g : Matrix (Fin m) (Fin m) (ZMod 3)) ⟨0, hm⟩ ⟨0, hm⟩) h
  simp at h2
  revert h2; decide

theorem vec_eq {m : ℕ} (u v : Vec m) (h : Multiplicative.ofAdd u = Multiplicative.ofAdd v) :
    u = v := h

theorem cent {m : ℕ} (hm : 1 ≤ m) : Subgroup.centralizer (Hsub m : Set (Grp m)) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_centralizer_iff] at hx
  rw [Subgroup.mem_bot]
  have h1 : ∀ b : Vec m, (x.right : Matrix (Fin m) (Fin m) (ZMod 3)) *ᵥ b = b := fun b => by
    have := congrArg SemidirectProduct.left (hx ⟨Multiplicative.ofAdd b, 1⟩ (Or.inl rfl))
    simp only [SemidirectProduct.mul_left] at this
    simp [act] at this
    rw [mul_comm] at this
    exact (vec_eq _ _ (mul_left_cancel this)).symm
  have h2 := congrArg SemidirectProduct.left (hx ⟨1, -1⟩ (Or.inr rfl))
  simp only [SemidirectProduct.mul_left] at h2
  simp [act, Matrix.neg_mulVec] at h2
  have hr : x.right = 1 := by
    apply Units.ext
    ext i j
    have := congrFun (h1 (Pi.single j 1)) i
    rw [mulVec_single_one] at this
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using this
  have hl : x.left = 1 := by
    have h3 : -Multiplicative.toAdd x.left = Multiplicative.toAdd x.left := h2
    have h4 : Multiplicative.toAdd x.left = 0 := by
      funext i
      have := congrFun h3 i
      simp only [Pi.neg_apply] at this
      have key : ∀ a : ZMod 3, -a = a → a = 0 := by decide
      exact key _ this
    exact h4
  exact SemidirectProduct.ext hl hr

noncomputable def Hequiv {m : ℕ} (hm : 1 ≤ m) : Hsub m ≃ Vec m × Bool := by
  classical
  exact
  { toFun := fun p => (Multiplicative.toAdd p.1.left, decide (p.1.right = 1))
    invFun := fun q => ⟨⟨Multiplicative.ofAdd q.1, if q.2 then 1 else -1⟩, by
      rw [mem_H]; cases q.2 <;> simp⟩
    left_inv := fun p => by
      rcases p with ⟨p, hp⟩
      rw [mem_H] at hp
      rcases hp with h | h
      · apply Subtype.ext; apply SemidirectProduct.ext <;> simp [h]
      · apply Subtype.ext; apply SemidirectProduct.ext <;> simp [h, (one_ne_negone hm).symm]
    right_inv := fun q => by
      rcases q with ⟨v, b⟩
      cases b <;> simp [(one_ne_negone hm).symm] }

theorem card_H {m : ℕ} (hm : 1 ≤ m) : Nat.card (Hsub m) = 2 * 3 ^ m := by
  rw [Nat.card_congr (Hequiv hm), Nat.card_prod]
  simp [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
  ring

theorem card_G {m : ℕ} (hm : 1 ≤ m) : 3 ^ (m * m) ≤ Nat.card (Grp m) := by
  rw [SemidirectProduct.card, Matrix.card_GL_field]
  have hV : Nat.card (Multiplicative (Vec m)) = 3 ^ m := by
    simp [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
  rw [hV, ZMod.card]
  have hle : ∏ _i : Fin m, 3 ^ (m - 1) ≤ ∏ i : Fin m, (3 ^ m - 3 ^ (i : ℕ)) := by
    apply Finset.prod_le_prod' 
    intro i _
    have h1 : 3 ^ (i : ℕ) ≤ 3 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 3 ^ m = 3 * 3 ^ (m - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
  calc 3 ^ (m * m) = 3 ^ m * (3 ^ (m - 1)) ^ m := by
        rw [← pow_mul, ← pow_add]; congr 1
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        simp; ring
    _ ≤ _ := Nat.mul_le_mul_left _ hle

end OMA.P_mo_261940

open OMA.P_mo_261940 in
theorem OMA.solution : type_of% @OMA.S_mo_261940.main := by
  intro m hm
  have hm1 : 1 ≤ m := by omega
  refine ⟨Grp m, inferInstance, Finite.of_equiv _ SemidirectProduct.equivProd.symm, Hsub m,
    (Hnormal m).isSubnormal, ?_, cent hm1, card_H hm1, card_G hm1⟩
  intro htop
  have h1 := card_H hm1
  rw [htop, Subgroup.card_top] at h1
  have h2 := card_G hm1
  have h3 : 3 ^ (m * m) ≥ 3 ^ (m + 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  rw [pow_add] at h3
  have h4 : 0 < 3 ^ m := by positivity
  omega
