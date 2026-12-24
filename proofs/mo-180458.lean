import OMAStatements.S_mo_180458
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_180458
open Polynomial

namespace OMA.X180

/-- coefficient sequence `f` represents polynomial `p` -/
def Rc (f : ℕ → ℚ) (p : ℚ[X]) : Prop := ∀ k, f k = p.coeff k

/-- operator list `L` represents the coefficient family `A` -/
def opR (L : List (ℕ → ℚ)) (A : ℕ → ℚ[X]) : Prop :=
  ∀ j k, L.getD j (constPoly 0) k = (A j).coeff k

noncomputable def shiftA (A : ℕ → ℚ[X]) : ℕ → ℚ[X]
  | 0 => 0
  | j + 1 => A j

noncomputable def leftDA (A : ℕ → ℚ[X]) : ℕ → ℚ[X] := fun j => derivative (A j) + shiftA A j

noncomputable def mulF : ℕ → (ℕ → ℚ[X]) → (ℕ → ℚ[X]) → ℕ → ℚ[X]
  | 0, _, _ => fun _ => 0
  | n + 1, A, B => fun j => A 0 * B j + mulF n (fun i => A (i + 1)) (leftDA B) j

noncomputable def commF : ℕ → (ℕ → ℚ[X]) → (ℕ → ℚ[X]) → ℕ → ℚ[X]
  | 0, _, _ => fun _ => 0
  | n + 1, A, B => fun j => A 0 * B j + shiftA (commF n (fun i => A (i + 1)) B) j

noncomputable def ee (i : ℕ) : ℕ → ℚ[X] := fun j => if j = i then 1 else 0

lemma foldl_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) (a : M) :
    (List.range n).foldl (fun acc i => acc + f i) a = a + ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp [Finset.sum_range_succ, add_assoc]

lemma Rc_C (c : ℚ) : Rc (constPoly c) (C c) := by
  intro k; simp [constPoly, coeff_C]

lemma Rc_mon (n : ℕ) (c : ℚ) : Rc (monomPoly n c) (C c * X ^ n) := by
  intro k; simp [monomPoly]

lemma Rc_add {f g : ℕ → ℚ} {p q : ℚ[X]} (hf : Rc f p) (hg : Rc g q) :
    Rc (polyAdd f g) (p + q) := by
  intro k; simp [polyAdd, hf k, hg k]

lemma Rc_neg {f : ℕ → ℚ} {p : ℚ[X]} (hf : Rc f p) : Rc (fun k => -f k) (-p) := by
  intro k; simp [hf k]

lemma Rc_mul {f g : ℕ → ℚ} {p q : ℚ[X]} (hf : Rc f p) (hg : Rc g q) :
    Rc (polyMul f g) (p * q) := by
  intro k
  simp only [polyMul]
  rw [foldl_sum (fun i => f i * g (k - i)), zero_add, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j)]
  exact Finset.sum_congr rfl (fun i _ => by rw [hf, hg])

lemma Rc_deriv {f : ℕ → ℚ} {p : ℚ[X]} (hf : Rc f p) : Rc (polyDeriv f) (derivative p) := by
  intro k
  simp only [polyDeriv, coeff_derivative, hf (k + 1)]
  push_cast; ring

lemma Rc_unique {f : ℕ → ℚ} {p q : ℚ[X]} (hp : Rc f p) (hq : Rc f q) : p = q :=
  Polynomial.ext fun k => (hp k).symm.trans (hq k)

lemma Rc_zero_iff (p : ℚ[X]) : Rc (constPoly 0) p ↔ p = 0 := by
  constructor
  · intro h; have := Rc_unique h (Rc_C 0); simpa using this
  · rintro rfl; simpa using Rc_C 0

lemma isPoly_Rc {f : ℕ → ℚ} (hf : isPoly f) : ∃ p, Rc f p := by
  obtain ⟨d, hd⟩ := hf
  refine ⟨∑ k ∈ Finset.range (d + 1), monomial k (f k), ?_⟩
  intro k
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp at h; exact hd k (by omega)

lemma opR_nil (A : ℕ → ℚ[X]) : opR [] A ↔ ∀ j, A j = 0 := by
  constructor
  · intro h j; exact (Rc_zero_iff _).1 (fun k => by simpa using h j k)
  · intro h j k; simp [h j, constPoly]

lemma opR_cons (a : ℕ → ℚ) (L : List (ℕ → ℚ)) (A : ℕ → ℚ[X]) :
    opR (a :: L) A ↔ Rc a (A 0) ∧ opR L (fun j => A (j + 1)) := by
  constructor
  · intro h; exact ⟨fun k => by simpa using h 0 k, fun j k => by simpa using h (j + 1) k⟩
  · rintro ⟨h0, h1⟩ j k
    rcases j with _ | j
    · simpa using h0 k
    · simpa using h1 j k

lemma opR_congr {L : List (ℕ → ℚ)} {A B : ℕ → ℚ[X]} (h : opR L A) (e : ∀ j, A j = B j) :
    opR L B := fun j k => by rw [h j k, e j]

lemma opEq_of {P Q : List (ℕ → ℚ)} {A : ℕ → ℚ[X]} (hP : opR P A) (hQ : opR Q A) :
    opEq P Q := fun j k => by rw [hP j k, hQ j k]

lemma sem_eq {P Q : List (ℕ → ℚ)} {A B : ℕ → ℚ[X]} (hP : opR P A) (hE : opEq P Q)
    (hQ : opR Q B) : ∀ j, A j = B j := fun j =>
  Polynomial.ext fun k => by rw [← hP j k, hE j k, hQ j k]

lemma opR_forall2 {L : List (ℕ → ℚ)} {Lp : List ℚ[X]} (h : List.Forall₂ Rc L Lp) :
    opR L (fun j => Lp.getD j 0) := by
  induction h with
  | nil => exact (opR_nil _).2 (fun j => by simp)
  | cons hab _ ih =>
    rw [opR_cons]; exact ⟨by simpa using hab, by simpa using ih⟩

lemma exists_forall2 {L : List (ℕ → ℚ)} (h : opIsPoly L) : ∃ Lp, List.Forall₂ Rc L Lp := by
  induction L with
  | nil => exact ⟨[], .nil⟩
  | cons a L ih =>
    obtain ⟨p, hp⟩ := isPoly_Rc (h a (by simp))
    obtain ⟨Lp, hLp⟩ := ih (fun f hf => h f (by simp [hf]))
    exact ⟨p :: Lp, .cons hp hLp⟩

lemma exists_sem {L : List (ℕ → ℚ)} (h : opIsPoly L) :
    ∃ A : ℕ → ℚ[X], opR L A ∧ ∀ j ≥ L.length, A j = 0 := by
  obtain ⟨Lp, hLp⟩ := exists_forall2 h
  refine ⟨_, opR_forall2 hLp, fun j hj => ?_⟩
  rw [List.getD_eq_default]
  rw [← hLp.length_eq]; exact hj

lemma opAdd_R : ∀ (P Q : List (ℕ → ℚ)) (A B : ℕ → ℚ[X]), opR P A → opR Q B →
    opR (opAdd P Q) (fun j => A j + B j)
  | [], Q, A, B, hA, hB => by
    rw [opR_nil] at hA
    simpa [opAdd, hA] using hB
  | a :: P, [], A, B, hA, hB => by
    rw [opR_nil] at hB
    simpa [opAdd, hB] using hA
  | a :: P, b :: Q, A, B, hA, hB => by
    rw [opR_cons] at hA hB
    simp only [opAdd]
    rw [opR_cons]
    exact ⟨Rc_add hA.1 hB.1, opAdd_R P Q _ _ hA.2 hB.2⟩

lemma opNeg_R : ∀ (P : List (ℕ → ℚ)) (A : ℕ → ℚ[X]), opR P A →
    opR (opNeg P) (fun j => -A j)
  | [], A, hA => by
    rw [opR_nil] at hA
    simp [opNeg, opR_nil, hA]
  | a :: P, A, hA => by
    rw [opR_cons] at hA
    simp only [opNeg, List.map_cons]
    rw [opR_cons]
    exact ⟨Rc_neg hA.1, opNeg_R P _ hA.2⟩

lemma opScale_R {c : ℕ → ℚ} {p : ℚ[X]} (hc : Rc c p) : ∀ (Q : List (ℕ → ℚ)) (B : ℕ → ℚ[X]),
    opR Q B → opR (opScale c Q) (fun j => p * B j)
  | [], B, hB => by
    rw [opR_nil] at hB
    simp [opScale, opR_nil, hB]
  | b :: Q, B, hB => by
    rw [opR_cons] at hB
    simp only [opScale, List.map_cons]
    rw [opR_cons]
    exact ⟨Rc_mul hc hB.1, opScale_R hc Q _ hB.2⟩

lemma opMapDeriv_R : ∀ (Q : List (ℕ → ℚ)) (B : ℕ → ℚ[X]),
    opR Q B → opR (Q.map polyDeriv) (fun j => derivative (B j))
  | [], B, hB => by
    rw [opR_nil] at hB
    simp [opR_nil, hB]
  | b :: Q, B, hB => by
    rw [opR_cons] at hB
    simp only [List.map_cons]
    rw [opR_cons]
    exact ⟨Rc_deriv hB.1, opMapDeriv_R Q _ hB.2⟩

lemma opR_shift {Q : List (ℕ → ℚ)} {B : ℕ → ℚ[X]} (hB : opR Q B) :
    opR (constPoly 0 :: Q) (shiftA B) := by
  rw [opR_cons]
  exact ⟨by rw [shiftA]; exact (Rc_zero_iff 0).2 rfl, hB⟩

lemma opLeftD_R {Q : List (ℕ → ℚ)} {B : ℕ → ℚ[X]} (hB : opR Q B) :
    opR (opLeftD Q) (leftDA B) :=
  opAdd_R _ _ _ _ (opMapDeriv_R Q B hB) (opR_shift hB)

lemma opMul_R : ∀ (P Q : List (ℕ → ℚ)) (A B : ℕ → ℚ[X]), opR P A → opR Q B →
    opR (opMul P Q) (mulF P.length A B)
  | [], Q, A, B, _, _ => by
    simp [opMul, mulF, opR_nil]
  | a :: P, Q, A, B, hA, hB => by
    rw [opR_cons] at hA
    simp only [opMul, List.length_cons, mulF]
    exact opAdd_R _ _ _ _ (opScale_R hA.1 Q B hB)
      (opMul_R P (opLeftD Q) _ _ hA.2 (opLeftD_R hB))

lemma commOpMul_R : ∀ (P Q : List (ℕ → ℚ)) (A B : ℕ → ℚ[X]), opR P A → opR Q B →
    opR (commOpMul P Q) (commF P.length A B)
  | [], Q, A, B, _, _ => by
    simp [commOpMul, commF, opR_nil]
  | a :: P, Q, A, B, hA, hB => by
    rw [opR_cons] at hA
    simp only [commOpMul, List.length_cons, commF]
    exact opAdd_R _ _ _ _ (opScale_R hA.1 Q B hB)
      (opR_shift (commOpMul_R P Q _ _ hA.2 hB))

lemma leftDA_zero {B : ℕ → ℚ[X]} (hB : ∀ j, B j = 0) : ∀ j, leftDA B j = 0 := by
  intro j; rcases j with _ | j <;> simp [leftDA, shiftA, hB]

lemma mulF_zeroA : ∀ (n : ℕ) (A B : ℕ → ℚ[X]), (∀ j, A j = 0) → ∀ j, mulF n A B j = 0
  | 0, _, _, _, _ => rfl
  | n + 1, A, B, hA, j => by
    simp only [mulF, hA 0, zero_mul, zero_add]
    exact mulF_zeroA n _ _ (fun i => hA (i + 1)) j

lemma mulF_zeroB : ∀ (n : ℕ) (A B : ℕ → ℚ[X]), (∀ j, B j = 0) → ∀ j, mulF n A B j = 0
  | 0, _, _, _, _ => rfl
  | n + 1, A, B, hB, j => by
    simp only [mulF, hB j, mul_zero, zero_add]
    exact mulF_zeroB n _ _ (leftDA_zero hB) j

lemma mulF_negA : ∀ (n : ℕ) (A B : ℕ → ℚ[X]) j,
    mulF n (fun i => -A i) B j = -mulF n A B j
  | 0, _, _, _ => by simp [mulF]
  | n + 1, A, B, j => by
    simp only [mulF]
    rw [mulF_negA n (fun i => A (i + 1)) (leftDA B) j]
    ring

lemma lead : ∀ (N : ℕ) (A B : ℕ → ℚ[X]) (n m : ℕ), n < N → (∀ j > n, A j = 0) →
    (∀ j > m, B j = 0) →
    (∀ j > n + m, mulF N A B j = 0) ∧ mulF N A B (n + m) = A n * B m
  | 0, _, _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, A, B, n, m, hn, hA, hB => by
    have hz : ∀ j, mulF N (fun i => A (i + 1)) (leftDA B) j =
        mulF N (fun i => A (i + 1)) (leftDA B) j := fun _ => rfl
    clear hz
    rcases n with _ | n
    · have h0 := mulF_zeroA N (fun i => A (i + 1)) (leftDA B) (fun i => hA (i + 1) (by omega))
      simp only [mulF, h0, add_zero]
      exact ⟨fun j hj => by rw [hB j (by omega), mul_zero], by simp⟩
    · have hL1 : ∀ j > m + 1, leftDA B j = 0 := by
        intro j hj
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        simp [leftDA, shiftA, hB (j' + 1) (by omega), hB j' (by omega)]
      have hL2 : leftDA B (m + 1) = B m := by
        simp [leftDA, shiftA, hB (m + 1) (by omega)]
      obtain ⟨ih1, ih2⟩ := lead N (fun i => A (i + 1)) (leftDA B) n (m + 1) (by omega)
        (fun j hj => hA (j + 1) (by omega)) hL1
      simp only [mulF]
      refine ⟨fun j hj => ?_, ?_⟩
      · rw [hB j (by omega), mul_zero, zero_add, ih1 j (by omega)]
      · rw [hB (n + 1 + m) (by omega), mul_zero, zero_add,
          show n + 1 + m = n + (m + 1) by omega, ih2, hL2]

lemma exists_top (f : ℕ → ℚ[X]) : ∀ N, (∀ j ≥ N, f j = 0) →
    (∀ j, f j = 0) ∨ ∃ n, n < N ∧ f n ≠ 0 ∧ ∀ j > n, f j = 0
  | 0, h => Or.inl fun j => h j (Nat.zero_le _)
  | N + 1, h => by
    by_cases hN : f N = 0
    · rcases exists_top f N (fun j hj => by
        rcases Nat.eq_or_lt_of_le hj with e | e
        · rw [← e]; exact hN
        · exact h j e) with h1 | ⟨n, hn, h2, h3⟩
      · exact Or.inl h1
      · exact Or.inr ⟨n, by omega, h2, h3⟩
    · exact Or.inr ⟨N, by omega, hN, fun j hj => h j hj⟩

lemma leftDA_ee (i : ℕ) : ∀ j, leftDA (ee i) j = ee (i + 1) j := by
  intro j
  rcases j with _ | j
  · simp only [leftDA, shiftA, ee]
    split_ifs <;> simp_all
  · simp only [leftDA, shiftA, ee]
    split_ifs <;> simp_all

lemma mulF_e0 : ∀ (M : ℕ) (B : ℕ → ℚ[X]), 0 < M → ∀ j, mulF M (ee 0) B j = B j
  | 0, _, h, _ => absurd h (lt_irrefl 0)
  | M + 1, B, _, j => by
    simp only [mulF]
    rw [mulF_zeroA M _ _ (fun i => by simp [ee]) j]
    simp [ee]

lemma mulF_ee : ∀ (N M i : ℕ), N < M → ∀ j, mulF M (ee N) (ee i) j = ee (N + i) j
  | _, 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | 0, M + 1, i, _, j => by
    rw [mulF_e0 (M + 1) _ (by omega) j, zero_add]
  | N + 1, M + 1, i, h, j => by
    simp only [mulF]
    have e1 : (fun k => ee (N + 1) (k + 1)) = ee N := by
      funext k; simp [ee]
    have e2 : leftDA (ee i) = ee (i + 1) := funext (leftDA_ee i)
    rw [e1, e2, mulF_ee N M (i + 1) (by omega) j]
    simp [ee, show N + (i + 1) = N + 1 + i by omega]

lemma mulF_const : ∀ (M : ℕ) (A B : ℕ → ℚ[X]), 0 < M → (∀ j, 0 < j → A j = 0) →
    ∀ j, mulF M A B j = A 0 * B j
  | 0, _, _, h, _, _ => absurd h (lt_irrefl 0)
  | M + 1, A, B, _, hA, j => by
    simp only [mulF]
    rw [mulF_zeroA M _ _ (fun i => hA (i + 1) (by omega)) j, add_zero]

lemma mulF_e0' (M : ℕ) (B : ℕ → ℚ[X]) (j : ℕ) : mulF (M + 1) (ee 0) B j = B j :=
  mulF_e0 (M + 1) B (by omega) j

lemma mulF_ee' (N i j : ℕ) : mulF (N + 1) (ee N) (ee i) j = ee (N + i) j :=
  mulF_ee N (N + 1) i (by omega) j

lemma mulF_zeroB' (n : ℕ) (A : ℕ → ℚ[X]) (j : ℕ) : mulF n A (fun _ => 0) j = 0 :=
  mulF_zeroB n A _ (fun _ => rfl) j

lemma mulF_zero' (A B : ℕ → ℚ[X]) (j : ℕ) : mulF 0 A B j = 0 := rfl

lemma s_one : opR [constPoly 1] (ee 0) := by
  rw [opR_cons]
  exact ⟨by simpa [ee] using Rc_C 1, (opR_nil _).2 (fun j => by simp [ee])⟩

lemma s_nil : opR [] (fun _ => 0) := (opR_nil _).2 (fun _ => rfl)

lemma s_powD : ∀ N, opR (opPowD N) (ee N)
  | 0 => s_one
  | n + 1 => by
    simp only [opPowD]
    rw [opR_cons]
    refine ⟨by simpa [ee] using Rc_C 0, opR_congr (s_powD n) (fun j => by simp [ee])⟩

lemma len_powD : ∀ N, (opPowD N).length = N + 1
  | 0 => rfl
  | n + 1 => by simp [opPowD, len_powD n]

end OMA.X180

open OMA.X180 in
theorem OMA.solution : type_of% @OMA.S_mo_180458.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro c c' r j
    funext r' j' p
    simp only [lieCartan, scaleForm, basisForm, addForm]
    rcases r' with _ | r' <;> simp
  · intro u v w k
    constructor
    · rcases k with _ | k
      · simp [sysF1, solCurve]
      · simp [sysF1, solCurve]
    · unfold sysF2
      rw [foldl_sum]
      rcases k with _ | k
      · simp [solCurve]; ring
      · rw [Finset.sum_eq_zero]
        · simp [solCurve]
        · intro i _
          rcases i with _ | i
          · simp [solCurve]
          · simp [solCurve]
  · intro c₁ c₂ h1 h2
    simp at h1 h2
    exact ⟨h1, h2⟩
  · intro P hP
    obtain ⟨A, hA, hAlen⟩ := exists_sem hP
    constructor
    · rintro ⟨Q, hQ, h1, -⟩
      obtain ⟨B, hB, hBlen⟩ := exists_sem hQ
      have hm := sem_eq (opMul_R P Q A B hA hB) h1 s_one
      rcases exists_top A P.length hAlen with hA0 | ⟨n, hnN, hAn, hAt⟩
      · have := hm 0
        rw [mulF_zeroA _ _ _ hA0] at this; simp [ee] at this
      rcases exists_top B Q.length hBlen with hB0 | ⟨m, -, hBm, hBt⟩
      · have := hm 0
        rw [mulF_zeroB _ _ _ hB0] at this; simp [ee] at this
      obtain ⟨-, l2⟩ := lead P.length A B n m hnN hAt hBt
      have hnm : n + m = 0 := by
        by_contra hne
        have := hm (n + m)
        rw [l2] at this
        simp only [ee, hne, if_false] at this
        exact mul_ne_zero hAn hBm this
      have hn : n = 0 := by omega
      have hm0 : m = 0 := by omega
      subst hn hm0
      have hu : A 0 * B 0 = 1 := by
        have := hm 0; rw [l2] at this; simpa [ee] using this
      obtain ⟨c, hc, hcA⟩ := Polynomial.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨B 0, hu⟩)
      refine ⟨c, hc.ne_zero, ?_⟩
      apply opEq_of hA
      rw [opR_cons]
      exact ⟨by rw [← hcA]; exact Rc_C c, (opR_nil _).2 (fun j => hAt (j + 1) (by omega))⟩
    · rintro ⟨c, hc, hPc⟩
      have sc : opR [constPoly c] (fun j => if j = 0 then C c else 0) := by
        rw [opR_cons]
        exact ⟨by simpa using Rc_C c, (opR_nil _).2 (fun j => by simp)⟩
      have sq : opR [constPoly c⁻¹] (fun j => if j = 0 then C c⁻¹ else 0) := by
        rw [opR_cons]
        exact ⟨by simpa using Rc_C c⁻¹, (opR_nil _).2 (fun j => by simp)⟩
      have hAc := sem_eq hA hPc sc
      have hlen : 0 < P.length := by
        by_contra h0
        have := hAlen 0 (by omega)
        rw [hAc 0] at this; simp [hc] at this
      refine ⟨[constPoly c⁻¹], ?_, ?_, ?_⟩
      · intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        subst hf
        exact ⟨0, fun k hk => by simp [constPoly]; omega⟩
      · refine opEq_of (opR_congr (opMul_R _ _ _ _ hA sq) (fun j => ?_)) s_one
        rw [mulF_const _ _ _ hlen (fun j hj => by rw [hAc j]; simp [Nat.pos_iff_ne_zero.1 hj])]
        rw [hAc 0]
        rcases j with _ | j
        · simp [ee, ← C_mul, hc]
        · simp [ee]
      · refine opEq_of (opR_congr (opMul_R _ _ _ _ sq hA) (fun j => ?_)) s_one
        rw [mulF_const _ _ _ (by simp) (fun j hj => by simp [Nat.pos_iff_ne_zero.1 hj])]
        rw [hAc j]
        rcases j with _ | j
        · simp [ee, ← C_mul, hc]
        · simp [ee]
  · intro N
    have sD := s_powD N
    have sDn := opNeg_R _ _ sD
    have lD := len_powD N
    have lDn : (opNeg (opPowD N)).length = N + 1 := by simp [opNeg, lD]
    simp only [opMat2IsId, opMat2Mul]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
    · refine opEq_of (opR_congr (opAdd_R _ _ _ _ (opMul_R _ _ _ _ s_one s_one)
        (opMul_R _ _ _ _ sD s_nil)) (fun j => ?_)) s_one
      simp [lD, mulF_e0', mulF_zeroB']
    · refine opEq_of (opR_congr (opAdd_R _ _ _ _ (opMul_R _ _ _ _ s_one sDn)
        (opMul_R _ _ _ _ sD s_one)) (fun j => ?_)) s_nil
      simp [lD, mulF_e0', mulF_ee']
    · refine opEq_of (opR_congr (opAdd_R _ _ _ _ (opMul_R _ _ _ _ s_nil s_one)
        (opMul_R _ _ _ _ s_one s_nil)) (fun j => ?_)) s_nil
      simp [mulF_e0', mulF_zero']
    · refine opEq_of (opR_congr (opAdd_R _ _ _ _ (opMul_R _ _ _ _ s_nil sDn)
        (opMul_R _ _ _ _ s_one s_one)) (fun j => ?_)) s_one
      simp [mulF_e0', mulF_zero']
    · refine opEq_of (opR_congr (opAdd_R _ _ _ _ (opMul_R _ _ _ _ s_one s_one)
        (opMul_R _ _ _ _ sDn s_nil)) (fun j => ?_)) s_one
      simp [lDn, mulF_e0', mulF_zeroB']
    · refine opEq_of (opR_congr (opAdd_R _ _ _ _ (opMul_R _ _ _ _ s_one sD)
        (opMul_R _ _ _ _ sDn s_one)) (fun j => ?_)) s_nil
      simp [lDn, mulF_e0', mulF_ee', mulF_negA]
    · refine opEq_of (opR_congr (opAdd_R _ _ _ _ (opMul_R _ _ _ _ s_nil s_one)
        (opMul_R _ _ _ _ s_one s_nil)) (fun j => ?_)) s_nil
      simp [mulF_e0', mulF_zero']
    · refine opEq_of (opR_congr (opAdd_R _ _ _ _ (opMul_R _ _ _ _ s_nil sD)
        (opMul_R _ _ _ _ s_one s_one)) (fun j => ?_)) s_one
      simp [mulF_e0', mulF_zero']
  · intro p11 p12 p21 p22 inv11 inv12 inv21 inv22
    have sp11 : opR p11 (fun j => [C 1 + C 2 * X ^ 1, C 1 * X ^ 2].getD j 0) :=
      opR_forall2 (.cons (Rc_add (Rc_C 1) (Rc_mon 1 2)) (.cons (Rc_mon 2 1) .nil))
    have sp12 : opR p12 (fun j => [C 0, C 1].getD j 0) :=
      opR_forall2 (.cons (Rc_C 0) (.cons (Rc_C 1) .nil))
    have sp21 : opR p21 (fun j => [C 1 * X ^ 2].getD j 0) :=
      opR_forall2 (.cons (Rc_mon 2 1) .nil)
    have sp22 : opR p22 (fun j => [C 1].getD j 0) :=
      opR_forall2 (.cons (Rc_C 1) .nil)
    have si11 : opR inv11 (fun j => [C 1].getD j 0) :=
      opR_forall2 (.cons (Rc_C 1) .nil)
    have si12 := opNeg_R _ _ (opR_forall2 (.cons (Rc_C 0) (.cons (Rc_C 1) .nil)))
    have si21 := opNeg_R _ _ (opR_forall2 (.cons (Rc_mon 2 1) .nil))
    have si22 : opR inv22 (fun j => [C 1, C 1 * X ^ 2].getD j 0) :=
      opR_forall2 (.cons (Rc_C 1) (.cons (Rc_mon 2 1) .nil))
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · refine opEq_of (opR_congr (opAdd_R _ _ _ _ (opMul_R _ _ _ _ sp11 si11)
        (opMul_R _ _ _ _ sp12 si21)) (fun j => ?_)) s_one
      rcases j with _ | _ | _ | _ | j <;> simp [p11, p12, p21, p22, inv11, inv12, inv21, inv22, opNeg, mulF, leftDA, shiftA, ee, map_ofNat C 2] <;> ring
    · refine opEq_of (opR_congr (opAdd_R _ _ _ _ (opMul_R _ _ _ _ sp11 si12)
        (opMul_R _ _ _ _ sp12 si22)) (fun j => ?_)) s_nil
      rcases j with _ | _ | _ | _ | j <;> simp [p11, p12, p21, p22, inv11, inv12, inv21, inv22, opNeg, mulF, leftDA, shiftA, ee, map_ofNat C 2] <;> ring
    · refine opEq_of (opR_congr (opAdd_R _ _ _ _ (opMul_R _ _ _ _ sp21 si11)
        (opMul_R _ _ _ _ sp22 si21)) (fun j => ?_)) s_nil
      rcases j with _ | _ | _ | _ | j <;> simp [p11, p12, p21, p22, inv11, inv12, inv21, inv22, opNeg, mulF, leftDA, shiftA, ee, map_ofNat C 2] <;> ring
    · refine opEq_of (opR_congr (opAdd_R _ _ _ _ (opMul_R _ _ _ _ sp21 si12)
        (opMul_R _ _ _ _ sp22 si22)) (fun j => ?_)) s_one
      rcases j with _ | _ | _ | _ | j <;> simp [p11, p12, p21, p22, inv11, inv12, inv21, inv22, opNeg, mulF, leftDA, shiftA, ee, map_ofNat C 2] <;> ring
    · refine opEq_of (opR_congr (opAdd_R _ _ _ _ (opMul_R _ _ _ _ si11 sp11)
        (opMul_R _ _ _ _ si12 sp21)) (fun j => ?_)) s_one
      rcases j with _ | _ | _ | _ | j <;> simp [p11, p12, p21, p22, inv11, inv12, inv21, inv22, opNeg, mulF, leftDA, shiftA, ee, map_ofNat C 2] <;> ring
    · refine opEq_of (opR_congr (opAdd_R _ _ _ _ (opMul_R _ _ _ _ si11 sp12)
        (opMul_R _ _ _ _ si12 sp22)) (fun j => ?_)) s_nil
      rcases j with _ | _ | _ | _ | j <;> simp [p11, p12, p21, p22, inv11, inv12, inv21, inv22, opNeg, mulF, leftDA, shiftA, ee, map_ofNat C 2] <;> ring
    · refine opEq_of (opR_congr (opAdd_R _ _ _ _ (opMul_R _ _ _ _ si21 sp11)
        (opMul_R _ _ _ _ si22 sp21)) (fun j => ?_)) s_nil
      rcases j with _ | _ | _ | _ | j <;> simp [p11, p12, p21, p22, inv11, inv12, inv21, inv22, opNeg, mulF, leftDA, shiftA, ee, map_ofNat C 2] <;> ring
    · refine opEq_of (opR_congr (opAdd_R _ _ _ _ (opMul_R _ _ _ _ si21 sp12)
        (opMul_R _ _ _ _ si22 sp22)) (fun j => ?_)) s_one
      rcases j with _ | _ | _ | _ | j <;> simp [p11, p12, p21, p22, inv11, inv12, inv21, inv22, opNeg, mulF, leftDA, shiftA, ee, map_ofNat C 2] <;> ring
    · have st : opR [polyAdd (constPoly 1) (monomPoly 1 2)]
          (fun j => [C 1 + C 2 * X ^ 1].getD j 0) :=
        opR_forall2 (.cons (Rc_add (Rc_C 1) (Rc_mon 1 2)) .nil)
      refine opEq_of (opR_congr (opAdd_R _ _ _ _ (commOpMul_R _ _ _ _ sp11 sp22)
        (opNeg_R _ _ (commOpMul_R _ _ _ _ sp12 sp21))) (fun j => ?_)) st
      rcases j with _ | _ | _ | _ | j <;> simp [p11, p12, p21, p22, commF, shiftA, map_ofNat C 2] <;> ring
    · rintro ⟨g, hg, hgk⟩
      obtain ⟨pg, hpg⟩ := isPoly_Rc hg
      have h1 := Rc_mul (Rc_add (Rc_C 1) (Rc_mon 1 2)) hpg
      have h2 : Rc (polyMul (polyAdd (constPoly 1) (monomPoly 1 2)) g) (C 1) :=
        fun k => by rw [hgk k]; exact Rc_C 1 k
      have e := Rc_unique h1 h2
      rw [C_1] at e
      obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨pg, e⟩)
      have := congrArg (fun q => q.coeff 1) hr
      simp [coeff_one] at this
  · intro q11 q12 q21 q22
    have sq11 : opR q11 (fun j => [C 1, C 1 * X ^ 2].getD j 0) :=
      opR_forall2 (.cons (Rc_C 1) (.cons (Rc_mon 2 1) .nil))
    have sq12 : opR q12 (fun j => [C 0, C 1].getD j 0) :=
      opR_forall2 (.cons (Rc_C 0) (.cons (Rc_C 1) .nil))
    have sq21 : opR q21 (fun j => [C 1 * X ^ 2].getD j 0) :=
      opR_forall2 (.cons (Rc_mon 2 1) .nil)
    have sq22 : opR q22 (fun j => [C 1].getD j 0) :=
      opR_forall2 (.cons (Rc_C 1) .nil)
    constructor
    · refine opEq_of (opR_congr (opAdd_R _ _ _ _ (commOpMul_R _ _ _ _ sq11 sq22)
        (opNeg_R _ _ (commOpMul_R _ _ _ _ sq12 sq21))) (fun j => ?_)) s_one
      rcases j with _ | _ | _ | _ | j <;> simp [q11, q12, q21, q22, commF, shiftA, ee] <;> ring
    · rintro ⟨R11, R12, R21, R22, h11, -, h21, -, hid⟩
      obtain ⟨A, sA, -⟩ := exists_sem h11
      obtain ⟨B, sB, -⟩ := exists_sem h21
      simp only [opMat2IsId, opMat2Mul] at hid
      obtain ⟨e11, -, e21, -⟩ := hid
      have E1 := sem_eq (opAdd_R _ _ _ _ (opMul_R _ _ _ _ sq11 sA) (opMul_R _ _ _ _ sq12 sB))
        e11 s_one 0
      have E2 := sem_eq (opAdd_R _ _ _ _ (opMul_R _ _ _ _ sq21 sA) (opMul_R _ _ _ _ sq22 sB))
        e21 s_nil 0
      simp [q11, q12, q21, q22, mulF, leftDA, shiftA, ee] at E1 E2
      have hb : B 0 = -(X ^ 2 * A 0) := by linear_combination E2
      rw [hb] at E1
      simp [derivative_mul] at E1
      have hu : (1 - C 2 * X) * A 0 = 1 := by
        rw [map_ofNat C 2]
        linear_combination E1
      obtain ⟨r, -, hr⟩ := Polynomial.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨A 0, hu⟩)
      have := congrArg (fun q => q.coeff 1) hr
      simp [coeff_one] at this
  · intro a ha; exact mul_ne_zero ha ha
  · intro a₀ h ha hall
    have hconst : ∀ u v w, h (solCurve u v w) = h (solCurve u v 0) := by
      intro u v w
      have hd : ∀ w', HasDerivAt (fun w'' => h (solCurve u v w'')) 0 w' :=
        fun w' => (hall u v w').2.2
      exact is_const_of_deriv_eq_zero (fun w' => (hd w').differentiableAt)
        (fun w' => (hd w').deriv) w 0
    have h1 := (hall 0 0 1).1
    have h0 := (hall 0 0 0).1
    have hfun : (fun u' => h (solCurve u' 0 1)) = (fun u' => h (solCurve u' 0 0)) :=
      funext fun u' => hconst u' 0 1
    rw [hfun] at h1
    have := h1.unique h0
    simp at this
    exact ha _ this
  · intro a11 a12 a21 a22 hd
    by_contra hc
    push Not at hc
    have e1 : a11 = 0 := (mul_eq_zero.1 hc.1).resolve_right hd
    have e2 : a21 = 0 := (mul_eq_zero.1 hc.2).resolve_right hd
    apply hd; rw [e1, e2]; ring
  · intro h1 h2 x1 x2 x3 dx2
    simp only [h1, h2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using (hasDerivAt_id x1).add_const (x3 * dx2)
    · exact hasDerivAt_const _ _
    · simpa using ((hasDerivAt_id x3).mul_const dx2).const_add x1
    · simpa using ((hasDerivAt_id dx2).const_mul x3).const_add x1
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_id _
    · exact hasDerivAt_const _ _
    · exact hasDerivAt_const _ _
