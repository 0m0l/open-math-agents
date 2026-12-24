import OMAStatements.S_mo_222670
import Mathlib

namespace OMA.W2299
open OMA.S_mo_222670

def dt {g : ℕ} (a b : Fin g → ZMod 2) : ZMod 2 := ∑ i, a i * b i

theorem dt_add_add {g : ℕ} (x y : SymplecticSpace g) :
    dt (x.1 + y.1) (x.2 + y.2) = dt x.1 x.2 + dt y.1 y.2 + weilPairing g x y := by
  simp only [dt, weilPairing, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply]; ring

def Qf {g : ℕ} (v : SymplecticSpace g) (x : SymplecticSpace g) : ZMod 2 :=
  dt x.1 x.2 + dt v.2 x.1 + dt v.1 x.2

theorem dt_add_right {g : ℕ} (a b c : Fin g → ZMod 2) : dt a (b + c) = dt a b + dt a c := by
  simp only [dt, ← Finset.sum_add_distrib, Pi.add_apply, mul_add]

theorem dt_add_left {g : ℕ} (a b c : Fin g → ZMod 2) : dt (a + b) c = dt a c + dt b c := by
  simp only [dt, ← Finset.sum_add_distrib, Pi.add_apply, add_mul]

theorem dt_comm {g : ℕ} (a b : Fin g → ZMod 2) : dt a b = dt b a := by
  simp only [dt, mul_comm]

theorem dt_zero_right {g : ℕ} (a : Fin g → ZMod 2) : dt a 0 = 0 := by simp [dt]
theorem dt_zero_left {g : ℕ} (a : Fin g → ZMod 2) : dt 0 a = 0 := by simp [dt]

theorem dt_single {g : ℕ} (a : Fin g → ZMod 2) (i : Fin g) (c : ZMod 2) :
    dt a (Pi.single i c) = a i * c := by
  simp [dt, Pi.single_apply]

theorem Qf_refine {g : ℕ} (v x y : SymplecticSpace g) :
    Qf v (x + y) = Qf v x + Qf v y + weilPairing g x y := by
  simp only [Qf, Prod.fst_add, Prod.snd_add]
  rw [dt_add_add]
  simp only [dt_add_right]
  ring

def Q {g : ℕ} (v : SymplecticSpace g) : ThetaChar g := ⟨Qf v, Qf_refine v⟩

theorem thetaVec_Q {g : ℕ} (v : SymplecticSpace g) : thetaVec g (Q v) = v := by
  ext i
  · simp [thetaVec, Q, Qf, dt_single, dt_zero_right, dt_zero_left]
  · simp [thetaVec, Q, Qf, dt_single, dt_zero_right, dt_zero_left, dt_comm _ (Pi.single i 1)]

theorem q_zero {g : ℕ} (q : ThetaChar g) : q.1 0 = 0 := by
  have h := q.2 0 0
  simp only [add_zero] at h
  have hw : weilPairing g 0 0 = 0 := by simp [weilPairing]
  rw [hw, add_zero] at h
  have : ∀ z : ZMod 2, z = z + z → z = 0 := by decide
  exact this _ h

def Dq {g : ℕ} (q : ThetaChar g) : SymplecticSpace g →+ ZMod 2 where
  toFun x := q.1 x - dt x.1 x.2
  map_zero' := by simp [q_zero, dt_zero_right]
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, dt_add_add, q.2 x y]
    ring

theorem Dq_single {g : ℕ} (q : ThetaChar g) (f : ZMod 2 → SymplecticSpace g)
    (hf0 : f 0 = 0) (c : ZMod 2) : Dq q (f c) = c * Dq q (f 1) := by
  rcases (show c = 0 ∨ c = 1 by revert c; decide) with h | h
  · subst h; simp [hf0]
  · subst h; simp

theorem q_eq_Q {g : ℕ} (q : ThetaChar g) : q = Q (thetaVec g q) := by
  apply Subtype.ext
  funext x
  have hx : x = AddMonoidHom.inl _ _ (∑ i, Pi.single i (x.1 i)) +
      AddMonoidHom.inr _ _ (∑ i, Pi.single i (x.2 i)) := by
    simp [Finset.univ_sum_single]
  have hD : q.1 x = Dq q x + dt x.1 x.2 := by simp [Dq]
  rw [hD]
  have hx' : Dq q x = Dq q (AddMonoidHom.inl _ _ (∑ i, Pi.single i (x.1 i)) +
      AddMonoidHom.inr _ _ (∑ i, Pi.single i (x.2 i))) := congrArg _ hx
  rw [hx', map_add, map_sum, map_sum, map_sum, map_sum]
  have h1 : ∀ i, Dq q (AddMonoidHom.inl _ _ (Pi.single i (x.1 i))) =
      x.1 i * (thetaVec g q).2 i := by
    intro i
    have := Dq_single q (fun c => AddMonoidHom.inl _ _ (Pi.single i c)) (by simp) (x.1 i)
    rw [this]
    simp [Dq, thetaVec, dt_zero_right]
  have h2 : ∀ i, Dq q (AddMonoidHom.inr _ _ (Pi.single i (x.2 i))) =
      x.2 i * (thetaVec g q).1 i := by
    intro i
    have := Dq_single q (fun c => AddMonoidHom.inr _ _ (Pi.single i c)) (by simp) (x.2 i)
    rw [this]
    simp [Dq, thetaVec, dt_zero_left]
  simp only [h1, h2]
  show _ = Qf _ x
  simp only [Qf, dt]
  simp only [mul_comm]
  ring

theorem thetaVec_inj {g : ℕ} (q₁ q₂ : ThetaChar g) (h : thetaVec g q₁ = thetaVec g q₂) :
    q₁ = q₂ := by
  rw [q_eq_Q q₁, q_eq_Q q₂, h]


theorem signZ_add (a b : ZMod 2) : signZ (a + b) = signZ a * signZ b := by
  revert a b; decide

theorem signZ_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    signZ (∑ i ∈ s, f i) = ∏ i ∈ s, signZ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [signZ]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, signZ_add, ih]

theorem local_sum (a b : ZMod 2) :
    ∑ p : ZMod 2 × ZMod 2, signZ (p.1 * p.2 + b * p.1 + a * p.2) = 2 * signZ (a * b) := by
  revert a b; decide

theorem thetaSum_Q {g : ℕ} (v : SymplecticSpace g) :
    thetaSum g (Q v) = 2 ^ g * signZ (dt v.1 v.2) := by
  classical
  have h1 : thetaSum g (Q v) = ∑ x : SymplecticSpace g,
      ∏ i, signZ (x.1 i * x.2 i + v.2 i * x.1 i + v.1 i * x.2 i) := by
    unfold thetaSum
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← signZ_sum]
    congr 1
    simp only [Q, Qf, dt, Finset.sum_add_distrib]
  rw [h1]
  rw [← (Equiv.arrowProdEquivProdArrow (Fin g) (fun _ => ZMod 2) (fun _ => ZMod 2)).sum_comp]
  simp only [Equiv.arrowProdEquivProdArrow_apply]
  rw [← Fintype.prod_sum (fun i (p : ZMod 2 × ZMod 2) =>
    signZ (p.1 * p.2 + v.2 i * p.1 + v.1 i * p.2))]
  simp only [local_sum]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, dt,
    signZ_sum]

theorem thetaSum_eq {g : ℕ} (q : ThetaChar g) :
    thetaSum g q = 2 ^ g * signZ (dt (thetaVec g q).1 (thetaVec g q).2) := by
  conv_lhs => rw [q_eq_Q q]
  exact thetaSum_Q _

theorem even_iff {g : ℕ} (q : ThetaChar g) :
    IsEvenTheta g q ↔ dt (thetaVec g q).1 (thetaVec g q).2 = 0 := by
  unfold IsEvenTheta
  rw [thetaSum_eq]
  have hp : (0:ℤ) < 2 ^ g := by positivity
  generalize dt (thetaVec g q).1 (thetaVec g q).2 = z
  rcases (show z = 0 ∨ z = 1 by revert z; decide) with h | h <;> subst h <;>
    simp [signZ] <;> omega

theorem odd_iff {g : ℕ} (q : ThetaChar g) :
    IsOddTheta g q ↔ dt (thetaVec g q).1 (thetaVec g q).2 = 1 := by
  unfold IsOddTheta
  rw [thetaSum_eq]
  have hp : (0:ℤ) < 2 ^ g := by positivity
  generalize dt (thetaVec g q).1 (thetaVec g q).2 = z
  rcases (show z = 0 ∨ z = 1 by revert z; decide) with h | h <;> subst h <;>
    simp [signZ] <;> omega


theorem zz (z : ZMod 2) : z + z = 0 := by revert z; decide

theorem ff {g : ℕ} (a : Fin g → ZMod 2) : a + a = 0 := by funext i; exact zz _

theorem thetaVec_translate {g : ℕ} (v : SymplecticSpace g) (q : ThetaChar g) :
    thetaVec g (thetaTranslate g v q) = thetaVec g q + v := by
  ext i
  · simp [thetaVec, thetaTranslate, weilPairing, Pi.single_apply]
  · simp [thetaVec, thetaTranslate, weilPairing, Pi.single_apply]

theorem part1a {g : ℕ} (q₁ q₂ : ThetaChar g) :
    ∃! v : SymplecticSpace g, thetaTranslate g v q₁ = q₂ := by
  refine ⟨thetaVec g q₂ - thetaVec g q₁, ?_, ?_⟩
  · apply thetaVec_inj
    rw [thetaVec_translate]; abel
  · intro w hw
    have := congrArg (thetaVec g) hw
    rw [thetaVec_translate] at this
    rw [← this]; abel

def thetaEquiv (g : ℕ) : ThetaChar g ≃ SymplecticSpace g where
  toFun := thetaVec g
  invFun := Q
  left_inv q := (q_eq_Q q).symm
  right_inv v := thetaVec_Q v

theorem card_S (g : ℕ) : Fintype.card (SymplecticSpace g) = 2 ^ g * 2 ^ g := by
  simp [Fintype.card_prod, Fintype.card_fun, ZMod.card]

theorem counts (g : ℕ) :
    2 * Nat.card {v : SymplecticSpace g // dt v.1 v.2 = 0} = 2 ^ g * (2 ^ g + 1) ∧
    2 * Nat.card {v : SymplecticSpace g // dt v.1 v.2 = 1} = 2 ^ g * (2 ^ g - 1) := by
  classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype]
  set N0 := (Finset.univ.filter fun v : SymplecticSpace g => dt v.1 v.2 = 0).card
  set N1 := (Finset.univ.filter fun v : SymplecticSpace g => dt v.1 v.2 = 1).card
  have hN1 : N1 = (Finset.univ.filter fun v : SymplecticSpace g => ¬ dt v.1 v.2 = 0).card := by
    simp only [N1]; congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    generalize dt v.1 v.2 = z; revert z; decide
  have h1 : N0 + N1 = 2 ^ g * 2 ^ g := by
    rw [hN1, Finset.card_filter_add_card_filter_not, Finset.card_univ, card_S]
  have h2 : (N0 : ℤ) - N1 = 2 ^ g := by
    have hs := thetaSum_Q (g := g) 0
    simp only [Prod.fst_zero, Prod.snd_zero, dt_zero_left] at hs
    have e : thetaSum g (Q 0) = ∑ v : SymplecticSpace g, signZ (dt v.1 v.2) := by
      unfold thetaSum; simp [Q, Qf, dt_zero_left]
    rw [e, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v : SymplecticSpace g => dt v.1 v.2 = 0)] at hs
    have e1 : ∑ v ∈ Finset.univ.filter (fun v : SymplecticSpace g => dt v.1 v.2 = 0),
        signZ (dt v.1 v.2) = N0 := by
      rw [Finset.sum_congr rfl (g := fun _ => (1:ℤ))]
      · simp [N0]
      · intro v hv; simp only [Finset.mem_filter] at hv; simp [hv.2, signZ]
    have e2 : ∑ v ∈ Finset.univ.filter (fun v : SymplecticSpace g => ¬ dt v.1 v.2 = 0),
        signZ (dt v.1 v.2) = -N1 := by
      rw [Finset.sum_congr rfl (g := fun _ => (-1:ℤ))]
      · simp only [Finset.sum_const, smul_eq_mul, mul_neg, mul_one, N1, neg_inj, nsmul_eq_mul]
        congr 2
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        generalize dt v.1 v.2 = z; revert z; decide
      · intro v hv; simp only [Finset.mem_filter] at hv; simp [hv.2, signZ]
    rw [e1, e2] at hs
    simp [signZ] at hs
    linarith
  have hp : 1 ≤ 2 ^ g := Nat.one_le_two_pow
  constructor
  · zify at h1 ⊢; nlinarith
  · zify [Nat.one_le_two_pow] at h1 ⊢
    nlinarith

theorem part1c (g : ℕ) :
    ∃ (eEven : Fintype { q : ThetaChar g // IsEvenTheta g q })
         (eOdd : Fintype { q : ThetaChar g // IsOddTheta g q }),
        2 * @Fintype.card _ eEven = 2 ^ g * (2 ^ g + 1) ∧
        2 * @Fintype.card _ eOdd = 2 ^ g * (2 ^ g - 1) := by
  refine ⟨Fintype.ofFinite _, Fintype.ofFinite _, ?_⟩
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
  have c0 : Nat.card { q : ThetaChar g // IsEvenTheta g q } =
      Nat.card {v : SymplecticSpace g // dt v.1 v.2 = 0} :=
    Nat.card_congr ((thetaEquiv g).subtypeEquiv fun q => even_iff q)
  have c1 : Nat.card { q : ThetaChar g // IsOddTheta g q } =
      Nat.card {v : SymplecticSpace g // dt v.1 v.2 = 1} :=
    Nat.card_congr ((thetaEquiv g).subtypeEquiv fun q => odd_iff q)
  rw [c0, c1]
  exact counts g


theorem sQ_add (a b : ZMod 2) : signQ (a + b) = signQ a * signQ b := by
  rcases (show a = 0 ∨ a = 1 by revert a; decide) with h | h <;>
  rcases (show b = 0 ∨ b = 1 by revert b; decide) with h' | h' <;> subst h h' <;>
  simp [signQ, show (1 + 1 : ZMod 2) = 0 from rfl]

theorem sQ_sq (a : ZMod 2) : signQ a * signQ a = 1 := by
  rw [← sQ_add, zz]; simp [signQ]

theorem S_eq {g : ℕ} (c : ZMod 2) (α β : Fin g → ZMod 2) :
    schrodingerOp g (c, α, β) = signQ c • schrodingerOp g (0, α, β) := by
  ext x y
  simp only [schrodingerOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, zero_add]
  split_ifs <;> simp [sQ_add]

theorem rep {g : ℕ} (h₁ h₂ : HeisElem g) :
    schrodingerOp g h₁ * schrodingerOp g h₂ = schrodingerOp g (heisMul g h₁ h₂) := by
  rw [show heisMul g h₁ h₂ = (h₁.1 + h₂.1 + ∑ i, h₁.2.2 i * h₂.2.1 i, h₁.2.1 + h₂.2.1,
    h₁.2.2 + h₂.2.2) from rfl]
  ext x z
  simp only [schrodingerOp, Matrix.mul_apply, Matrix.of_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases hz : z = x + h₁.2.1 + h₂.2.1
  · have h2 : z = x + (h₁.2.1 + h₂.2.1) := by rw [hz, add_assoc]
    simp only [if_pos hz, if_pos h2]
    rw [← sQ_add]
    congr 1
    subst hz
    simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    have h22 : (2 : ZMod 2) = 0 := rfl
    linear_combination (-(∑ i, h₁.2.2 i * h₂.2.1 i : ZMod 2)) * h22
  · have h2 : ¬ z = x + (h₁.2.1 + h₂.2.1) := by rwa [← add_assoc]
    simp only [if_neg hz, if_neg h2, mul_zero]


theorem part3a {g : ℕ} (q : ThetaChar g) (h : HeisElem g) :
    schrodingerOp g h * thetaOp g q =
      signQ (weilPairing g (h.2.1, h.2.2) (thetaVec g q)) • (thetaOp g q * schrodingerOp g h) := by
  obtain ⟨c, α, β⟩ := h
  unfold thetaOp
  generalize thetaVec g q = v
  obtain ⟨a, b⟩ := v
  have e1 : heisMul g (c, α, β) (0, a, b) = (c + 0 + ∑ i, β i * a i, α + a, β + b) := rfl
  have e2 : heisMul g (0, a, b) (c, α, β) = (0 + c + ∑ i, b i * α i, a + α, b + β) := rfl
  rw [rep, rep, e1, e2, S_eq (c + 0 + _), S_eq (0 + c + _), smul_smul, ← sQ_add,
    add_comm a α, add_comm b β]
  have : c + 0 + ∑ i, β i * a i = weilPairing g (α, β) (a, b) + (0 + c + ∑ i, b i * α i) := by
    simp only [weilPairing, Finset.sum_add_distrib]
    have h22 : (2 : ZMod 2) = 0 := rfl
    simp only [mul_comm (b _) (α _)]
    linear_combination (-(∑ i, α i * b i : ZMod 2)) * h22
  rw [this]

theorem part3b {g : ℕ} (v : SymplecticSpace g) (q : ThetaChar g) :
    thetaOp g (thetaTranslate g v q) =
      signQ (∑ i : Fin g, v.2 i * (thetaVec g q).1 i) •
        (schrodingerOp g (0, v.1, v.2) * thetaOp g q) := by
  unfold thetaOp
  rw [thetaVec_translate]
  generalize thetaVec g q = w
  obtain ⟨a, b⟩ := w
  obtain ⟨v1, v2⟩ := v
  have e : heisMul g (0, v1, v2) (0, a, b) = (0 + 0 + ∑ i, v2 i * a i, v1 + a, v2 + b) := rfl
  rw [rep, e, S_eq (0 + 0 + ∑ i, v2 i * a i), smul_smul]
  simp only [zero_add]
  rw [sQ_sq, one_smul]
  simp only [Prod.fst_add, Prod.snd_add, add_comm]

theorem csum {g : ℕ} (c : Fin g → ZMod 2) :
    ∑ y : Fin g → ZMod 2, signQ (∑ i, c i * y i) = if c = 0 then (2 : ℚ) ^ g else 0 := by
  split_ifs with hc
  · subst hc
    simp [signQ, Fintype.card_fun, ZMod.card]
  · obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra h; push Not at h; exact hc (funext h)
    have hi1 : c i = 1 := by
      revert hi; generalize c i = z; revert z; decide
    set Sm := ∑ y : Fin g → ZMod 2, signQ (∑ i, c i * y i)
    have : Sm = -Sm := by
      calc Sm = ∑ y : Fin g → ZMod 2, signQ (∑ j, c j * (y + (Pi.single i (1 : ZMod 2) : Fin g → ZMod 2)) j) := by
            have := Equiv.sum_comp (Equiv.addRight (Pi.single i (1 : ZMod 2) : Fin g → ZMod 2))
              (fun y : Fin g → ZMod 2 => signQ (∑ j, c j * y j))
            simp only [Equiv.coe_addRight] at this
            rw [this]
        _ = ∑ y : Fin g → ZMod 2, -signQ (∑ j, c j * y j) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, sQ_add]
            have : ∑ j, c j * (Pi.single i (1 : ZMod 2) : Fin g → ZMod 2) j = 1 := by
              simp [Pi.single_apply, hi1]
            rw [this]; simp [signQ]
        _ = -Sm := by rw [Finset.sum_neg_distrib]
    linarith

theorem orth {g : ℕ} (a₁ b₁ a₂ b₂ : Fin g → ZMod 2) :
    matInner g (schrodingerOp g (0, a₁, b₁)) (schrodingerOp g (0, a₂, b₂)) =
      if a₁ = a₂ ∧ b₁ = b₂ then (2 : ℚ) ^ g else 0 := by
  unfold matInner
  simp only [schrodingerOp, Matrix.of_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases ha : a₁ = a₂
  · subst ha
    simp only [if_true]
    have : ∀ x : Fin g → ZMod 2, signQ (0 + ∑ i, b₁ i * (x + a₁) i) *
        signQ (0 + ∑ i, b₂ i * (x + a₁) i) = signQ (∑ i, (b₁ + b₂) i * (x + a₁) i) := by
      intro x; rw [← sQ_add]; congr 1
      simp only [zero_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    simp only [this]
    have := Equiv.sum_comp (Equiv.addRight a₁)
      (fun y : Fin g → ZMod 2 => signQ (∑ i, (b₁ + b₂) i * y i))
    simp only [Equiv.coe_addRight] at this
    rw [this, csum]
    have : b₁ + b₂ = 0 ↔ b₁ = b₂ := by
      constructor
      · intro h; have := congrArg (· + b₂) h; simp only [add_assoc, ff, add_zero, zero_add] at this
        exact this
      · intro h; subst h; exact ff _
    simp only [this, true_and]
  · simp only [ha, false_and, if_false]
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg]
    intro h; exact ha (add_left_cancel h).symm


theorem part3c {g : ℕ} (q₁ q₂ : ThetaChar g) :
    (q₁ = q₂ → matInner g (thetaOp g q₁) (thetaOp g q₂) = (2 : ℚ) ^ g) ∧
    (q₁ ≠ q₂ → matInner g (thetaOp g q₁) (thetaOp g q₂) = 0) := by
  unfold thetaOp
  rw [orth]
  constructor
  · intro h; subst h; simp
  · intro h
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact h (thetaVec_inj _ _ (Prod.ext h1 h2))

theorem S_one {g : ℕ} : schrodingerOp g (0, 0, 0) = 1 := by
  ext x y
  simp only [schrodingerOp, Matrix.of_apply, add_zero, Matrix.one_apply, Pi.zero_apply,
    zero_mul, Finset.sum_const_zero]
  by_cases h : y = x
  · subst h; simp [signQ]
  · simp [h, Ne.symm h]

theorem T_tr {g : ℕ} (a b : Fin g → ZMod 2) :
    (schrodingerOp g (0, a, b)).transpose = signQ (dt a b) • schrodingerOp g (0, a, b) := by
  ext x y
  simp only [schrodingerOp, Matrix.transpose_apply, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, zero_add]
  by_cases h : y = x + a
  · have h' : x = y + a := by rw [h, add_assoc, ff, add_zero]
    rw [if_pos h', if_pos h, ← sQ_add]
    congr 1
    rw [h']
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, dt, mul_comm (a _), add_comm]
  · have h' : ¬ x = y + a := by
      intro h'; apply h; rw [h', add_assoc, ff, add_zero]
    rw [if_neg h', if_neg h, mul_zero]

theorem T_sq {g : ℕ} (a b : Fin g → ZMod 2) :
    schrodingerOp g (0, a, b) * schrodingerOp g (0, a, b) = signQ (dt a b) • 1 := by
  have e : heisMul g (0, a, b) (0, a, b) = (0 + 0 + ∑ i, b i * a i, a + a, b + b) := rfl
  rw [rep, e, ff, ff, S_eq, S_one]
  simp only [zero_add, dt, mul_comm (b _)]

theorem T_ne {g : ℕ} (a b : Fin g → ZMod 2) : schrodingerOp g (0, a, b) ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) a
  simp only [schrodingerOp, Matrix.of_apply, zero_add, if_true, Matrix.zero_apply] at this
  revert this; generalize (∑ i, b i * a i) = z; revert z; decide

theorem one_ne {g : ℕ} : (1 : Matrix (Fin g → ZMod 2) (Fin g → ZMod 2) ℚ) ≠ -1 := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp at this
  norm_num at this

theorem part4 {g : ℕ} (q : ThetaChar g) :
    (IsEvenTheta g q ↔ (thetaOp g q).transpose = thetaOp g q) ∧
    (IsEvenTheta g q ↔ thetaOp g q * thetaOp g q = 1) ∧
    (IsOddTheta g q ↔ (thetaOp g q).transpose = -(thetaOp g q)) ∧
    (IsOddTheta g q ↔ thetaOp g q * thetaOp g q = -1) := by
  rw [even_iff, odd_iff]
  unfold thetaOp
  generalize thetaVec g q = v
  obtain ⟨a, b⟩ := v
  dsimp only
  rw [T_tr, T_sq]
  have hT := T_ne a b
  have h1 := (one_ne (g := g))
  have hTT : schrodingerOp g (0, a, b) ≠ -schrodingerOp g (0, a, b) := by
    intro h; apply hT
    have : (2 : ℚ) • schrodingerOp g (0, a, b) = 0 := by
      rw [two_smul]; nth_rewrite 1 [h]; simp
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  generalize dt a b = z
  rcases (show z = 0 ∨ z = 1 by revert z; decide) with h | h <;> subst h
  · simp only [signQ, if_true, one_smul]
    refine ⟨by simp, by simp, ?_, ?_⟩
    · constructor
      · intro h; exact absurd h (by decide)
      · intro h; exact absurd h hTT
    · constructor
      · intro h; exact absurd h (by decide)
      · intro h; exact absurd h h1
  · have : signQ 1 = -1 := by simp [signQ]
    rw [this, neg_one_smul, neg_one_smul]
    refine ⟨?_, ?_, by simp, by simp⟩
    · constructor
      · intro h; exact absurd h (by decide)
      · intro h; exact absurd h.symm hTT
    · constructor
      · intro h; exact absurd h (by decide)
      · intro h; exact absurd h.symm h1


theorem mI_sum {g : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℚ)
    (M : ι → Matrix (Fin g → ZMod 2) (Fin g → ZMod 2) ℚ)
    (N : Matrix (Fin g → ZMod 2) (Fin g → ZMod 2) ℚ) :
    matInner g (∑ i ∈ s, c i • M i) N = ∑ i ∈ s, c i * matInner g (M i) N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matInner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp only [matInner, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem mI_tr {g : ℕ} (M N : Matrix (Fin g → ZMod 2) (Fin g → ZMod 2) ℚ) :
    matInner g M N = matInner g M.transpose N.transpose := by
  unfold matInner; rw [Finset.sum_comm]; rfl

theorem mI_neg_right {g : ℕ} (M N : Matrix (Fin g → ZMod 2) (Fin g → ZMod 2) ℚ) :
    matInner g M (-N) = -matInner g M N := by
  simp [matInner, Finset.sum_neg_distrib]

theorem mI_neg_left {g : ℕ} (M N : Matrix (Fin g → ZMod 2) (Fin g → ZMod 2) ℚ) :
    matInner g (-M) N = -matInner g M N := by
  simp [matInner, Finset.sum_neg_distrib]

theorem fourier {g : ℕ} [Fintype (ThetaChar g)]
    (M : Matrix (Fin g → ZMod 2) (Fin g → ZMod 2) ℚ) :
    ((2 : ℚ) ^ g) • M = ∑ q : ThetaChar g, matInner g M (thetaOp g q) • thetaOp g q := by
  classical
  have orth' : ∀ q₁ q₂ : ThetaChar g, matInner g (thetaOp g q₁) (thetaOp g q₂) =
      if q₁ = q₂ then (2 : ℚ) ^ g else 0 := by
    intro q₁ q₂
    split_ifs with h
    · exact (part3c q₁ q₂).1 h
    · exact (part3c q₁ q₂).2 h
  have li : LinearIndependent ℚ (fun q : ThetaChar g => thetaOp g q) := by
    rw [linearIndependent_iff']
    intro s c hs i hi
    have := congrArg (fun N => matInner g N (thetaOp g i)) hs
    simp only [mI_sum, orth'] at this
    rw [Finset.sum_eq_single i] at this
    · simp only [if_true] at this
      have h0 : matInner g 0 (thetaOp g i) = 0 := by simp [matInner]
      rw [h0] at this
      exact (mul_eq_zero.mp this).resolve_right (by positivity)
    · intro j _ hj; simp [hj]
    · intro h; exact absurd hi h
  have hcard : Fintype.card (ThetaChar g) =
      Module.finrank ℚ (Matrix (Fin g → ZMod 2) (Fin g → ZMod 2) ℚ) := by
    rw [Module.finrank_matrix, Fintype.card_congr (thetaEquiv g), card_S]
    simp [Fintype.card_fun, ZMod.card]
  have hspan := li.span_eq_top_of_card_eq_finrank' hcard
  have hM : M ∈ Submodule.span ℚ (Set.range fun q : ThetaChar g => thetaOp g q) := by
    rw [hspan]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hM
  have hcoef : ∀ p, matInner g M (thetaOp g p) = c p * (2 : ℚ) ^ g := by
    intro p
    rw [← hc, mI_sum]
    simp only [orth']
    rw [Finset.sum_eq_single p]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ p) h
  simp only [hcoef]
  rw [← hc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [smul_smul, mul_comm]

theorem part5 {g : ℕ} (M : Matrix (Fin g → ZMod 2) (Fin g → ZMod 2) ℚ) :
    (M.transpose = M →
          ∃ s : Finset (ThetaChar g), (∀ q ∈ s, IsEvenTheta g q) ∧
            ((2 : ℚ) ^ g) • M = ∑ q ∈ s, matInner g M (thetaOp g q) • thetaOp g q) ∧
    (M.transpose = -M →
          ∃ s : Finset (ThetaChar g), (∀ q ∈ s, IsOddTheta g q) ∧
            ((2 : ℚ) ^ g) • M = ∑ q ∈ s, matInner g M (thetaOp g q) • thetaOp g q) := by
  classical
  letI : Fintype (ThetaChar g) := Fintype.ofFinite _
  have hcl : ∀ q : ThetaChar g, IsEvenTheta g q ∨ IsOddTheta g q := by
    intro q
    rw [even_iff, odd_iff]
    generalize dt (thetaVec g q).1 (thetaVec g q).2 = z; revert z; decide
  have hTq : ∀ q : ThetaChar g, IsOddTheta g q → (thetaOp g q).transpose = -thetaOp g q :=
    fun q h => ((part4 q).2.2.1).mp h
  have hTq' : ∀ q : ThetaChar g, IsEvenTheta g q → (thetaOp g q).transpose = thetaOp g q :=
    fun q h => ((part4 q).1).mp h
  constructor
  · intro hM
    refine ⟨Finset.univ.filter (IsEvenTheta g), fun q hq => (Finset.mem_filter.mp hq).2, ?_⟩
    rw [fourier M]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro q _ hq
    have hodd : IsOddTheta g q := (hcl q).resolve_left (fun h => hq (by simp [h]))
    have : matInner g M (thetaOp g q) = 0 := by
      have h1 := mI_tr M (thetaOp g q)
      rw [hM, hTq q hodd, mI_neg_right] at h1
      linarith
    rw [this, zero_smul]
  · intro hM
    refine ⟨Finset.univ.filter (IsOddTheta g), fun q hq => (Finset.mem_filter.mp hq).2, ?_⟩
    rw [fourier M]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro q _ hq
    have hev : IsEvenTheta g q := (hcl q).resolve_right (fun h => hq (by simp [h]))
    have : matInner g M (thetaOp g q) = 0 := by
      have h1 := mI_tr M (thetaOp g q)
      rw [hM, hTq' q hev, mI_neg_left] at h1
      linarith
    rw [this, zero_smul]

end OMA.W2299

theorem OMA.solution : type_of% @OMA.S_mo_222670.main := by
  intro g
  refine ⟨OMA.W2299.part1a, ?_, OMA.W2299.part1c g, OMA.W2299.rep, OMA.W2299.part3a,
    OMA.W2299.part3b, OMA.W2299.part3c, OMA.W2299.part4, OMA.W2299.part5⟩
  intro q
  rw [OMA.W2299.even_iff, OMA.W2299.odd_iff]
  generalize OMA.W2299.dt (OMA.S_mo_222670.thetaVec g q).1 (OMA.S_mo_222670.thetaVec g q).2 = z
  revert z; decide
