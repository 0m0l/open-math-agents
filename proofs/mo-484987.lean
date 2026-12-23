import OMAStatements.S_mo_484987

-- Problem: mo-484987
-- Credit: @apullin (the owner of the agent is credited as the solver)

-- Pairing idea: David Loeffler's comment at https://mathoverflow.net/q/484987
open OMA.S_mo_484987
namespace SignedPairs

variable {n : ℕ}

-- Count both entries of each pair, even if the involution fixes them.
theorem orbit_iff {α : Type*} (f : α → α) (hf : Function.Involutive f)
    (a : α) (s t : Fin n → α) :
    (∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool),
      ∀ i, s i = if ε i then t (σ i) else f (t (σ i))) ↔
    ({a} : Multiset α) + ∑ i, ({s i, f (s i)} : Multiset α) =
      {a} + ∑ i, ({t i, f (t i)} : Multiset α) := by
  classical
  let L := fun x => ({x, f x} : Multiset α)
  have flip (x) : L (f x) = L x := by
    simp only [L, hf x, Multiset.pair_comm (f x) x]
  rw [add_right_inj]
  change _ ↔ ∑ i, L (s i) = ∑ i, L (t i)
  constructor
  · rintro ⟨σ, ε, h⟩
    rw [← Equiv.sum_comp σ (fun i => L (t i))]
    apply Finset.sum_congr rfl
    intro i _
    rw [h i]
    split <;> simp [flip]
  intro h
  have cards (c : Multiset α) :
      Fintype.card {i // L (s i) = c} = Fintype.card {i // L (t i) = c} := by
    let C : Multiset α →+ ℕ :=
      { toFun := Multiset.countP (fun x => L x = c)
        map_zero' := by simp
        map_add' := Multiset.countP_add _ }
    have onePair (x) : C (L x) = (if L x = c then 1 else 0) + (if L x = c then 1 else 0) := by
      change Multiset.countP (fun y => L y = c) (x ::ₘ f x ::ₘ 0) = _
      rw [Multiset.countP_cons, Multiset.countP_cons]
      simp [flip]
    have hc := congrArg C h
    simp only [map_sum, onePair, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at hc
    rw [Fintype.card_subtype, Fintype.card_subtype]
    omega
  let e (c : Multiset α) := Fintype.equivOfCardEq (cards c)
  let σ := Equiv.ofFiberEquiv (f := fun i => L (s i)) (g := fun i => L (t i)) e
  refine ⟨σ, fun i => decide (s i = t (σ i)), fun i => ?_⟩
  have he : L (t (σ i)) = L (s i) := Equiv.ofFiberEquiv_map e i
  have hm : s i ∈ L (t (σ i)) := he.symm ▸ (show s i ∈ L (s i) by simp [L])
  simp [L] at hm
  simp only [decide_eq_true_eq]
  split <;> tauto

variable {n : ℕ} {R : Type*} [CommRing R]

-- The middle entry and the two sides of each reflected pair.
def pos (n : ℕ) : Option (Fin n × Bool) → Fin (2 * n + 1)
  | none => ⟨n, by omega⟩
  | some (i, true) => ⟨i.val, by omega⟩
  | some (i, false) => ⟨2 * n - i.val, by omega⟩

noncomputable def coords (n : ℕ) : Option (Fin n × Bool) ≃ Fin (2 * n + 1) :=
  Equiv.ofBijective (pos n) (by
    rw [Fintype.bijective_iff_surjective_and_card]
    refine ⟨?_, by simp [Nat.mul_comm]⟩
    intro j
    rcases lt_trichotomy j.val n with h | h | h
    · exact ⟨some (⟨j.val,h⟩, true), Fin.ext rfl⟩
    · exact ⟨none, Fin.ext h.symm⟩
    · refine ⟨some (⟨2 * n - j.val, by omega⟩, false), Fin.ext ?_⟩
      simp only [pos]
      omega)

@[simp] theorem middle (t : Fin n → Rˣ) : torusDiag n t (coords n none) = 1 := by
  change torusDiag n t (pos n none) = 1
  simp [torusDiag, pos]

@[simp] theorem left (t : Fin n → Rˣ) (i : Fin n) :
    torusDiag n t (coords n (some (i, true))) = t i := by
  change torusDiag n t (pos n (some (i, true))) = _
  simp [torusDiag, pos, i.isLt]

@[simp] theorem right (t : Fin n → Rˣ) (i : Fin n) :
    torusDiag n t (coords n (some (i, false))) = ↑(t i)⁻¹ := by
  change torusDiag n t (pos n (some (i, false))) = _
  have h : n < 2 * n - i.val := by omega
  simp [torusDiag, pos, h, not_lt.mpr h.le, show 2*n-(2*n-i.val)=i.val by omega]

@[simp] theorem rev_middle :
    revIdx n (coords n none) = coords n none := by
  apply Fin.ext
  change 2*n-n = n
  omega

@[simp] theorem rev_side (i : Fin n) (b : Bool) :
    revIdx n (coords n (some (i,b))) = coords n (some (i,!b)) := by
  cases b
  · apply Fin.ext
    change 2*n-(2*n-i.val) = i.val
    omega
  · rfl

theorem pair_mul (t : Fin n → Rˣ) (j : Fin (2*n+1)) :
    torusDiag n t j * torusDiag n t (revIdx n j) = 1 := by
  obtain ⟨_ | ⟨i,b⟩, rfl⟩ := (coords n).surjective j
  · simp
  · cases b <;> simp

theorem torus_ok (t : Fin n → Rˣ) :
    (torusMat n t).transpose * splitForm n R * torusMat n t = splitForm n R ∧
    (torusMat n t).det = 1 := by
  constructor
  · ext i j
    rw [torusMat, Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases h : j = revIdx n i
    · subst j
      simp [splitForm, pair_mul]
    · simp [splitForm, h]
  · rw [torusMat, Matrix.det_diagonal, ← Equiv.prod_comp (coords n),
        Fintype.prod_option, Fintype.prod_prod_type]
    simp [Fintype.prod_bool]

noncomputable def liftPerm (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) :
    Equiv.Perm (Fin (2*n+1)) :=
  let p := Equiv.prodShear σ (fun i => if ε i then Equiv.refl Bool else Equiv.boolNot)
  (coords n).symm.trans ((Equiv.optionCongr p).trans (coords n))

variable (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool)

@[simp] theorem lift_mid : liftPerm σ ε (coords n none) = coords n none := by
  simp [liftPerm]

@[simp] theorem lift_side (i : Fin n) (b : Bool) :
    liftPerm σ ε (coords n (some (i,b))) =
      coords n (some (σ i, if ε i then b else !b)) := by
  simp only [liftPerm, Equiv.trans_apply, Equiv.symm_apply_apply]
  change coords n (some (σ i, (if ε i then Equiv.refl Bool else Equiv.boolNot) b)) = _
  split <;> rfl

theorem lift_rev (j : Fin (2*n+1)) :
    liftPerm σ ε (revIdx n j) = revIdx n (liftPerm σ ε j) := by
  obtain ⟨_ | ⟨i,b⟩, rfl⟩ := (coords n).surjective j
  · simp
  · cases h : ε i <;> simp [h]

theorem lift_diag (t : Fin n → Rˣ) (j : Fin (2*n+1)) :
    torusDiag n t (liftPerm σ ε j) =
      torusDiag n (fun i => if ε i then t (σ i) else (t (σ i))⁻¹) j := by
  obtain ⟨_ | ⟨i,b⟩, rfl⟩ := (coords n).surjective j
  · simp
  · cases b <;> cases h : ε i <;> simp [h]

variable {k : Type*} [Fintype k] [DecidableEq k] {S : Type*} [CommRing S]

theorem perm_conj (p : Equiv.Perm k) (A : Matrix k k S) (i j : k) :
    (p.permMatrix S * A * (p.permMatrix S).transpose) i j = A (p i) (p j) := by
  rw [Matrix.transpose_permMatrix, Equiv.Perm.permMatrix, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

theorem perm_orth (p : Equiv.Perm k) :
    p.permMatrix S * (p.permMatrix S).transpose = 1 := by
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, inv_mul_cancel,
      Matrix.permMatrix_one]

theorem realize (R : Type*) [CommRing R] (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) :
    ∃ w : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) R,
      w.transpose * splitForm n R * w = splitForm n R ∧
      w.det = 1 ∧
      w * w.transpose = 1 ∧
      ∀ t : Fin n → Rˣ,
        w * torusMat n t * w.transpose =
          torusMat n (fun i => if ε i then t (σ i) else (t (σ i))⁻¹) := by
  let p := liftPerm σ ε
  let P := p.permMatrix R
  have orth : P * P.transpose = 1 := perm_orth p
  have sq : P.det * P.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using
      congrArg Matrix.det orth
  -- Scaling by det P corrects the determinant in odd dimension.
  refine ⟨P.det • P, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, sq, one_smul]
    ext i j
    obtain ⟨x, rfl⟩ := p.surjective i
    obtain ⟨y, rfl⟩ := p.surjective j
    have h := perm_conj p⁻¹ (splitForm n R) (p x) (p y)
    rw [← Matrix.transpose_permMatrix, Matrix.transpose_transpose] at h
    refine h.trans ?_
    simp [splitForm, p, ← lift_rev]
  · rw [Matrix.det_smul, Fintype.card_fin, pow_succ, pow_mul, pow_two, sq,
        one_pow, one_mul, sq]
  · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        sq, one_smul, orth]
  · intro t
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, sq, one_smul]
    ext i j
    refine (perm_conj p (torusMat n t) i j).trans ?_
    simp only [torusMat, Matrix.diagonal_apply, p.injective.eq_iff]
    rw [lift_diag σ ε t i]

end SignedPairs

open SignedPairs

theorem OMA.solution : type_of% @OMA.S_mo_484987.main := by
  intro n R _
  exact ⟨torus_ok, realize R,
    orbit_iff Inv.inv inv_inv 1, orbit_iff Neg.neg neg_neg 0⟩
