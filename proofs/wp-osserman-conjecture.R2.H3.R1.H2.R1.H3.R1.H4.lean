import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H2_R1_H3_R1
import Mathlib

/-
Nine anticommuting complex structures do not exist in dimension sixteen. Four commuting involutions
halve the space four times. The products of the eighth structure with the later ones act on the
last summand and are independent there, so its dimension is at least m - 7.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H3_R1_H2_R1_H3_R1_H4

section dimension
open Module
open scoped Quaternion

variable {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- A quaternionic space has real dimension divisible by four. -/
lemma four (I K : Module.End ℝ V) (h1 : I * I = -1) (h2 : K * K = -1) (h3 : I * K = -(K * I)) :
    4 ∣ finrank ℝ V := by
  let q : QuaternionAlgebra.Basis (Module.End ℝ V) (-1 : ℝ) 0 (-1) :=
    { i := I, j := K, k := I * K,
      i_mul_i := by rw [h1]; simp
      j_mul_j := by rw [h2]; simp
      i_mul_j := rfl
      j_mul_i := by rw [h3]; simp }
  let φ : ℍ[ℝ] →ₐ[ℝ] Module.End ℝ V := q.liftHom
  letI : Module ℍ[ℝ] V := Module.compHom V φ.toRingHom
  have hs : ∀ (a : ℍ[ℝ]) (v : V), a • v = φ a v := fun _ _ => rfl
  haveI : IsScalarTower ℝ ℍ[ℝ] V := ⟨fun r a v => by rw [hs, hs, map_smul]; rfl⟩
  have := Module.finrank_mul_finrank ℝ ℍ[ℝ] V
  rw [Quaternion.finrank_eq_four] at this
  exact ⟨_, this.symm⟩

/-- A quaternionic pair that commutes with a projection. -/
lemma four_range (I K P : Module.End ℝ V) (h1 : I * I = -1) (h2 : K * K = -1)
    (h3 : I * K = -(K * I)) (p1 : I * P = P * I) (p2 : K * P = P * K) :
    4 ∣ finrank ℝ (LinearMap.range P) := by
  have r1 : ∀ x ∈ LinearMap.range P, I x ∈ LinearMap.range P := by
    rintro _ ⟨y, rfl⟩
    exact ⟨I y, (LinearMap.congr_fun p1 y).symm⟩
  have r2 : ∀ x ∈ LinearMap.range P, K x ∈ LinearMap.range P := by
    rintro _ ⟨y, rfl⟩
    exact ⟨K y, (LinearMap.congr_fun p2 y).symm⟩
  refine four (I.restrict r1) (K.restrict r2) ?_ ?_ ?_
  · ext x; exact LinearMap.congr_fun h1 (x : V)
  · ext x; exact LinearMap.congr_fun h2 (x : V)
  · ext x; exact LinearMap.congr_fun h3 (x : V)

lemma tr0 (P E U : Module.End ℝ V) (h1 : U * U = -1) (h2 : U * P = P * U)
    (h3 : U * E = -(E * U)) : LinearMap.trace ℝ V (P * E) = 0 := by
  have a : LinearMap.trace ℝ V (U * (P * E * U)) = LinearMap.trace ℝ V (P * E * U * U) :=
    LinearMap.trace_mul_comm ℝ _ _
  have b : U * (P * E * U) = P * E := by
    calc U * (P * E * U) = (U * P) * E * U := by noncomm_ring
      _ = P * (U * E) * U := by rw [h2]; noncomm_ring
      _ = -(P * E * (U * U)) := by rw [h3]; noncomm_ring
      _ = P * E := by rw [h1]; simp
  have c : P * E * U * U = -(P * E) := by rw [mul_assoc, h1]; simp
  rw [b, c, map_neg] at a
  linarith

lemma rk (P : Module.End ℝ V) (h : P * P = P) :
    LinearMap.trace ℝ V P = (finrank ℝ (LinearMap.range P) : ℝ) :=
  (LinearMap.IsIdempotentElem.isProj_range P h).trace

/-- One halving step. -/
lemma halve (P E U : Module.End ℝ V) (hP : P * P = P) (hE : E * E = 1) (hPE : E * P = P * E)
    (h1 : U * U = -1) (h2 : U * P = P * U) (h3 : U * E = -(E * U)) :
    ∃ Q : Module.End ℝ V, Q * Q = Q ∧
      finrank ℝ (LinearMap.range P) = 2 * finrank ℝ (LinearMap.range Q) ∧
      ∀ X : Module.End ℝ V, X * P = P * X → X * E = E * X → X * Q = Q * X := by
  have e1 : P * E * (P * E) = P := by
    calc P * E * (P * E) = P * (E * P) * E := by noncomm_ring
      _ = P * P * (E * E) := by rw [hPE]; noncomm_ring
      _ = P := by rw [hP, hE, mul_one]
  have e2 : P * (P * E) = P * E := by rw [← mul_assoc, hP]
  have e3 : P * E * P = P * E := by rw [mul_assoc, hPE, ← mul_assoc, hP]
  have hQ : ((1 / 2 : ℝ) • (P + P * E)) * ((1 / 2 : ℝ) • (P + P * E)) = (1 / 2 : ℝ) • (P + P * E) := by
    rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, hP, e1, e2, e3, add_comm (P * E) P,
      ← two_smul ℝ (P + P * E), smul_smul]
    norm_num
  refine ⟨(1 / 2 : ℝ) • (P + P * E), hQ, ?_, ?_⟩
  · have a := rk P hP
    have b := rk _ hQ
    rw [map_smul, map_add, tr0 P E U h1 h2 h3, a] at b
    have : (finrank ℝ (LinearMap.range P) : ℝ) =
        2 * (finrank ℝ (LinearMap.range ((1 / 2 : ℝ) • (P + P * E))) : ℝ) := by
      rw [← b]; simp
    exact_mod_cast this
  · intro X x1 x2
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, x1, ← mul_assoc, x1, mul_assoc, x2,
      mul_assoc]

/-- Commutation up to a sign. -/
def Sg (e : ℤ) (x y : Module.End ℝ V) : Prop := x * y = e • (y * x)

lemma Sg.mul {e f : ℤ} {x x' y : Module.End ℝ V} (h : Sg e x y) (h' : Sg f x' y) :
    Sg (e * f) (x * x') y := by
  unfold Sg at *
  rw [mul_assoc, h', mul_smul_comm, ← mul_assoc, h, smul_mul_assoc, smul_smul, mul_assoc,
    mul_comm f e]

lemma Sg.symm {e : ℤ} (he : e * e = 1) {x y : Module.End ℝ V} (h : Sg e x y) : Sg e y x := by
  unfold Sg at *
  rw [h, smul_smul, he, one_smul]

lemma trip {a b c : Module.End ℝ V} (ha : a * a = -1) (hb : b * b = -1) (hc : c * c = -1)
    (hab : b * a = -(a * b)) (hac : c * a = -(a * c)) (hbc : c * b = -(b * c)) :
    a * b * c * (a * b * c) = 1 := by
  calc a * b * c * (a * b * c) = a * b * (c * a) * b * c := by noncomm_ring
    _ = -(a * (b * a) * (c * b) * c) := by rw [hac]; noncomm_ring
    _ = -(a * a * (b * b) * (c * c)) := by rw [hab, hbc]; noncomm_ring
    _ = 1 := by rw [ha, hb, hc]; noncomm_ring

variable {m : ℕ} {j : Fin m → Module.End ℝ V}

def sg (s t : Fin m) : ℤ := if s = t then 1 else -1

lemma hsg (h1 : ∀ s, j s * j s = -1) (h2 : ∀ s t, s ≠ t → j s * j t = -(j t * j s)) (s t : Fin m) :
    Sg (sg s t) (j s) (j t) := by
  unfold Sg sg
  split_ifs with h
  · rw [h, one_smul]
  · rw [h2 s t h, neg_smul, one_smul]

/-- The number of structures is small. -/
theorem bound (h1 : ∀ s, j s * j s = -1) (h2 : ∀ s t, s ≠ t → j s * j t = -(j t * j s))
    (h16 : finrank ℝ V = 16)
    (inj : ∀ (a : Fin m → ℝ) (v : V), v ≠ 0 → ∑ s, a s • j s v = 0 → ∀ s, a s = 0) :
    m ≤ 8 := by
  have hT : ∀ a b c : Fin m, a ≠ b → a ≠ c → b ≠ c → j a * j b * j c * (j a * j b * j c) = 1 :=
    fun a b c hab hac hbc => trip (h1 a) (h1 b) (h1 c) (h2 _ _ hab.symm) (h2 _ _ hac.symm)
      (h2 _ _ hbc.symm)
  have S1 : ∀ d a b c : Fin m, Sg (sg a d * sg b d * sg c d) (j a * j b * j c) (j d) :=
    fun d a b c => ((hsg h1 h2 a d).mul (hsg h1 h2 b d)).mul (hsg h1 h2 c d)
  have sq : ∀ s t : Fin m, sg s t * sg s t = 1 := fun s t => by unfold sg; split_ifs <;> rfl
  have S2 : ∀ d a b c : Fin m, Sg (sg a d * sg b d * sg c d) (j d) (j a * j b * j c) :=
    fun d a b c => (S1 d a b c).symm (by linear_combination (sq a d) * (sg b d * sg b d) * (sg c d * sg c d) + (sq b d) * (sg c d * sg c d) + sq c d)
  have one : (1 : Module.End ℝ V) * 1 = 1 := one_mul 1
  have r1 : finrank ℝ (LinearMap.range (1 : Module.End ℝ V)) = finrank ℝ V := by
    rw [Module.End.one_eq_id, LinearMap.range_id, finrank_top]
  have com : ∀ {x y : Module.End ℝ V} {e : ℤ}, Sg e x y → e = 1 → x * y = y * x := by
    intro x y e h he
    unfold Sg at h
    rw [h, he, one_smul]
  have ant : ∀ {x y : Module.End ℝ V} {e : ℤ}, Sg e x y → e = -1 → x * y = -(y * x) := by
    intro x y e h he
    unfold Sg at h
    rw [h, he, neg_smul, one_smul]
  rcases Nat.lt_or_ge m 8 with hm8 | hm8
  · omega
  · let i : Fin 8 → Fin m := Fin.castLE hm8
    have hi : Function.Injective i := Fin.castLE_injective hm8
    have es : ∀ s t, sg (i s) (i t) = sg s t := fun s t => by simp [sg, hi.eq_iff]
    have ne : ∀ s t, s ≠ t → i s ≠ i t := fun s t h => hi.ne h
    have ST : ∀ a b c a' b' c', Sg ((sg a a' * sg b a' * sg c a') * (sg a b' * sg b b' * sg c b') *
        (sg a c' * sg b c' * sg c c')) (j (i a') * j (i b') * j (i c'))
        (j (i a) * j (i b) * j (i c)) := by
      intro a b c a' b' c'
      simp only [← es]
      exact ((S2 _ _ _ _).mul (S2 _ _ _ _)).mul (S2 _ _ _ _)
    obtain ⟨P1, a1, b1, c1⟩ := halve 1 (j (i 0) * j (i 1) * j (i 2)) (j (i 3)) one
      (hT _ _ _ (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide)))
      (by rw [one_mul, mul_one]) (h1 _) (by rw [one_mul, mul_one])
      (ant (S2 _ _ _ _) (by simp only [es]; decide))
    replace c1 := fun X => c1 X (by rw [one_mul, mul_one])
    obtain ⟨P2, a2, b2, c2⟩ := halve P1 (j (i 0) * j (i 3) * j (i 4)) (j (i 1)) a1
      (hT _ _ _ (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide)))
      (c1 _ (com (ST _ _ _ _ _ _) (by decide))) (h1 _)
      (c1 _ (com (S2 _ _ _ _) (by simp only [es]; decide)))
      (ant (S2 _ _ _ _) (by simp only [es]; decide))
    replace c2 := fun X h h' => c2 X (c1 X h) h'
    obtain ⟨P3, a3, b3, c3⟩ := halve P2 (j (i 0) * j (i 5) * j (i 6)) (j (i 5) * j (i 7)) a2
      (hT _ _ _ (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide)))
      (c2 _ (com (ST _ _ _ _ _ _) (by decide)) (com (ST _ _ _ _ _ _) (by decide)))
      (by
        calc j (i 5) * j (i 7) * (j (i 5) * j (i 7)) = j (i 5) * (j (i 7) * j (i 5)) * j (i 7) := by
              noncomm_ring
          _ = -((j (i 5) * j (i 5)) * (j (i 7) * j (i 7))) := by
              rw [h2 (i 7) (i 5) (ne _ _ (by decide))]; noncomm_ring
          _ = -1 := by rw [h1, h1]; noncomm_ring)
      (c2 _ (com ((S2 _ _ _ _).mul (S2 _ _ _ _)) (by simp only [es]; decide))
        (com ((S2 _ _ _ _).mul (S2 _ _ _ _)) (by simp only [es]; decide)))
      (ant ((S2 _ _ _ _).mul (S2 _ _ _ _)) (by simp only [es]; decide))
    replace c3 := fun X h h' h'' => c3 X (c2 X h h') h''
    obtain ⟨P4, a4, b4, c4⟩ := halve P3 (j (i 1) * j (i 3) * j (i 5)) (j (i 0)) a3
      (hT _ _ _ (ne _ _ (by decide)) (ne _ _ (by decide)) (ne _ _ (by decide)))
      (c3 _ (com (ST _ _ _ _ _ _) (by decide)) (com (ST _ _ _ _ _ _) (by decide))
        (com (ST _ _ _ _ _ _) (by decide))) (h1 _)
      (c3 _ (com (S2 _ _ _ _) (by simp only [es]; decide))
        (com (S2 _ _ _ _) (by simp only [es]; decide)) (com (S2 _ _ _ _) (by simp only [es]; decide)))
      (ant (S2 _ _ _ _) (by simp only [es]; decide))
    replace c4 := fun X h h' h'' h3 => c4 X (c3 X h h' h'') h3
    have far : ∀ r : Fin (m - 7), ∀ s : Fin 7,
        sg (i (Fin.castSucc s)) (⟨r.1 + 7, by omega⟩ : Fin m) = -1 := by
      intro r s
      unfold sg
      rw [if_neg]
      intro e
      have := congrArg Fin.val e
      simp only [i, Fin.val_castLE, Fin.val_castSucc] at this
      omega
    have pass : ∀ r : Fin (m - 7), ∀ a b c : Fin 7,
        j (i 7) * j (⟨r.1 + 7, by omega⟩ : Fin m) *
          (j (i (Fin.castSucc a)) * j (i (Fin.castSucc b)) * j (i (Fin.castSucc c))) =
        (j (i (Fin.castSucc a)) * j (i (Fin.castSucc b)) * j (i (Fin.castSucc c))) *
          (j (i 7) * j (⟨r.1 + 7, by omega⟩ : Fin m)) := by
      intro r a b c
      have h7 := far ⟨0, by omega⟩
      have e7 : (⟨(⟨0, by omega⟩ : Fin (m - 7)).1 + 7, by omega⟩ : Fin m) = i 7 := by
        ext; simp [i]
      simp only [e7] at h7
      exact com ((S2 _ _ _ _).mul (S2 _ _ _ _)) (by rw [far, far, far, h7, h7, h7]; rfl)
    have cP : ∀ r : Fin (m - 7), j (i 7) * j (⟨r.1 + 7, by omega⟩ : Fin m) * P4 =
        P4 * (j (i 7) * j (⟨r.1 + 7, by omega⟩ : Fin m)) := fun r =>
      c4 _ (pass r 0 1 2) (pass r 0 3 4) (pass r 0 5 6) (pass r 1 3 5)
    have hpos : 0 < finrank ℝ (LinearMap.range P4) := by omega
    obtain ⟨⟨_, y, rfl⟩, hy⟩ := (finrank_pos_iff_exists_ne_zero (R := ℝ)).1 hpos
    have hy0 : P4 y ≠ 0 := fun h => hy (Subtype.ext h)
    let f : (Fin (m - 7) → ℝ) →ₗ[ℝ] LinearMap.range P4 :=
      ∑ r, (LinearMap.proj r : (Fin (m - 7) → ℝ) →ₗ[ℝ] ℝ).smulRight
        (⟨j (i 7) (j (⟨r.1 + 7, by omega⟩ : Fin m) (P4 y)),
          ⟨j (i 7) (j (⟨r.1 + 7, by omega⟩ : Fin m) y), (LinearMap.congr_fun (cP r) y).symm⟩⟩ :
          LinearMap.range P4)
    have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro a ha
      have h3 : ∑ r, a r • j (i 7) (j (⟨r.1 + 7, by omega⟩ : Fin m) (P4 y)) = 0 := by
        have := congrArg Subtype.val ha
        simpa [f, LinearMap.sum_apply] using this
      have h4 : ∑ r, a r • j (⟨r.1 + 7, by omega⟩ : Fin m) (P4 y) = 0 := by
        have h5 := congrArg (j (i 7)) h3
        have h6 : ∀ v, j (i 7) (j (i 7) v) = -v := fun v => LinearMap.congr_fun (h1 (i 7)) v
        simp only [map_sum, map_smul, h6, smul_neg, Finset.sum_neg_distrib, map_zero] at h5
        exact neg_eq_zero.1 h5
      let a' : Fin m → ℝ := fun s => if h : 7 ≤ s.1 then a ⟨s.1 - 7, by omega⟩ else 0
      have h7 := inj a' (P4 y) hy0 (by
        rw [← h4]
        refine (Finset.sum_of_injOn (fun r : Fin (m - 7) => (⟨r.1 + 7, by omega⟩ : Fin m)) ?_ ?_ ?_ ?_).symm
        · intro r _ r' _ h
          have := congrArg Fin.val h
          ext
          simpa using this
        · intro r _; simp
        · intro s _ hs
          have : ¬ 7 ≤ s.1 := fun h => hs ⟨⟨s.1 - 7, by omega⟩, by simp, by ext; simp; omega⟩
          simp [a', this]
        · intro r _
          simp [a'])
      funext r
      have := h7 ⟨r.1 + 7, by omega⟩
      simpa [a'] using this
    have := LinearMap.finrank_le_finrank_of_injective hf
    rw [finrank_fin_fun] at this
    omega

end dimension

open scoped BigOperators
open Matrix

theorem last : OMA.R_wp_osserman_conjecture_R2_H3_R1_H2_R1_H3_R1.H4 := by
  intro J hJ1 hJ2 hJ3
  have hsq : ∀ s (v : Fin 16 → ℝ), J s *ᵥ (J s *ᵥ v) = -v := fun s v => by
    rw [Matrix.mulVec_mulVec, hJ2, Matrix.neg_mulVec, Matrix.one_mulVec]
  have m8 : 9 ≤ 8 := by
    refine bound (j := fun s => ((J s).mulVecLin : Module.End ℝ (Fin 16 → ℝ))) ?_ ?_
      (Module.finrank_fin_fun ℝ) ?_
    · intro s
      exact LinearMap.ext fun v => hsq s v
    · intro s t hst
      refine LinearMap.ext fun v => ?_
      change J s *ᵥ (J t *ᵥ v) = -(J t *ᵥ (J s *ᵥ v))
      rw [Matrix.mulVec_mulVec, hJ3 s t hst, Matrix.neg_mulVec, Matrix.mulVec_mulVec]
    · intro b v hv h
      have hT : ∀ s t : Fin 9, (J s *ᵥ v) ⬝ᵥ (J t *ᵥ v) = if s = t then v ⬝ᵥ v else 0 := by
        intro s t
        have e : (J s *ᵥ v) ⬝ᵥ (J t *ᵥ v) = -(v ⬝ᵥ ((J s * J t) *ᵥ v)) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v, ← Matrix.mulVec_transpose, hJ1,
            Matrix.neg_mulVec, neg_dotProduct, neg_neg]
        split_ifs with hst
        · subst hst
          rw [e, hJ2, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg, neg_neg]
        · have e' : (J t *ᵥ v) ⬝ᵥ (J s *ᵥ v) = -(v ⬝ᵥ ((J t * J s) *ᵥ v)) := by
            rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v, ← Matrix.mulVec_transpose, hJ1,
              Matrix.neg_mulVec, neg_dotProduct, neg_neg]
          rw [hJ3 s t hst, Matrix.neg_mulVec, dotProduct_neg, neg_neg] at e
          rw [dotProduct_comm] at e'
          linarith
      intro t
      have h' : (∑ s, b s • (J s *ᵥ v)) ⬝ᵥ (J t *ᵥ v) = 0 := by
        have : ∑ s, b s • (J s *ᵥ v) = 0 := h
        rw [this, zero_dotProduct]
      rw [sum_dotProduct] at h'
      simp only [smul_dotProduct, hT, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        if_true] at h'
      exact (mul_eq_zero.1 h').resolve_right fun h0 => hv (dotProduct_self_eq_zero.1 h0)
  omega

end OMA.P_wp_osserman_conjecture_R2_H3_R1_H2_R1_H3_R1_H4

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H3_R1_H2_R1_H3_R1.H4 :=
  OMA.P_wp_osserman_conjecture_R2_H3_R1_H2_R1_H3_R1_H4.last
