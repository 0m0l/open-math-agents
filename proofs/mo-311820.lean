import OMAStatements.S_mo_311820

/-!
# Proof of mo-311820
Lusztig–Kashiwara global bases at a non-root of unity `q ∈ k^\times`:
telescoping quantum integers, non-vanishing of `[n]_q` and `[n]_q!`, root-of-unity collapse,
specialized weight-space basis spanning/independence, and failure of the bar involution at `q = 2`.

All proofs are self-contained in pure `Mathlib.Init`.
-/

open OMA.S_mo_311820

/-! ### Helper Field Identities -/

private theorem f_add_zero {K : Type} (F : FieldData K) (a : K) :
    F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

private theorem f_neg_add_cancel {K : Type} (F : FieldData K) (a b : K) :
    F.add (F.add a (F.neg b)) b = a := by
  rw [F.add_assoc, F.add_comm (F.neg b) b, F.add_neg, f_add_zero]

private theorem f_sub_self {K : Type} (F : FieldData K) (a : K) :
    fSub F a a = F.zero :=
  F.add_neg a

private theorem f_sub_eq_zero_iff {K : Type} (F : FieldData K) (a b : K) :
    fSub F a b = F.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => F.add x b) h
    dsimp only [fSub] at h1
    rw [f_neg_add_cancel, F.zero_add] at h1
    exact h1
  · intro h
    rw [h]
    exact f_sub_self F b

private theorem f_mul_zero {K : Type} (F : FieldData K) (a : K) :
    F.mul a F.zero = F.zero := by
  have h1 : F.add (F.mul a F.zero) (F.mul a F.zero) = F.mul a F.zero := by
    rw [← F.left_distrib, F.zero_add]
  have h2 := congrArg (fun x => F.add x (F.neg (F.mul a F.zero))) h1
  rw [F.add_assoc, F.add_neg, f_add_zero] at h2
  exact h2

private theorem f_mul_one {K : Type} (F : FieldData K) (a : K) :
    F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

private theorem f_right_distrib {K : Type} (F : FieldData K) (a b c : K) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

private theorem f_mul_neg {K : Type} (F : FieldData K) (a b : K) :
    F.mul a (F.neg b) = F.neg (F.mul a b) := by
  have hsum : F.add (F.mul a b) (F.mul a (F.neg b)) = F.zero := by
    rw [← F.left_distrib, F.add_neg, f_mul_zero]
  have h1 := congrArg (fun x => F.add (F.neg (F.mul a b)) x) hsum
  rw [← F.add_assoc, F.add_comm (F.neg (F.mul a b)) (F.mul a b), F.add_neg, F.zero_add,
      f_add_zero] at h1
  exact h1

private theorem f_neg_mul {K : Type} (F : FieldData K) (a b : K) :
    F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, f_mul_neg, F.mul_comm]

private theorem f_mul_ne_zero {K : Type} (F : FieldData K) {a b : K}
    (ha : a ≠ F.zero) (hb : b ≠ F.zero) :
    F.mul a b ≠ F.zero := by
  intro hab
  have h1 := congrArg (fun x => F.mul (F.inv a) x) hab
  rw [← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv_cancel a ha, F.one_mul, f_mul_zero] at h1
  exact hb h1

private theorem f_inv_ne_zero {K : Type} (F : FieldData K) {a : K} (ha : a ≠ F.zero) :
    F.inv a ≠ F.zero := by
  intro hinv
  have h1 := F.mul_inv_cancel a ha
  rw [hinv, f_mul_zero] at h1
  exact F.one_ne_zero h1.symm

private theorem fPow_add {K : Type} (F : FieldData K) (q : K) (a b : Nat) :
    fPow F q (a + b) = F.mul (fPow F q a) (fPow F q b) := by
  induction b with
  | zero =>
    dsimp only [fPow]
    rw [Nat.add_zero, f_mul_one]
  | succ k ih =>
    rw [Nat.add_succ]
    dsimp only [fPow]
    rw [ih, F.mul_assoc]

private theorem fPow_ne_zero {K : Type} (F : FieldData K) {q : K} (hq : q ≠ F.zero) :
    ∀ n : Nat, fPow F q n ≠ F.zero
  | 0 => F.one_ne_zero
  | n + 1 => f_mul_ne_zero F (fPow_ne_zero F hq n) hq

/-! ### Part 1: Quantum Integer Telescoping, Non-Vanishing & Root-of-Unity Collapse -/

private theorem qIntScaled_telescoping {K : Type} (F : FieldData K) (q : K) (n : Nat) :
    F.mul (fSub F (fPow F q 2) F.one) (qIntScaled F q n) = fSub F (fPow F q (2 * n)) F.one := by
  induction n with
  | zero =>
    dsimp only [qIntScaled, fPow]
    rw [f_mul_zero, f_sub_self]
  | succ k ih =>
    dsimp only [qIntScaled]
    rw [F.left_distrib, ih]
    have hstep : F.mul (fSub F (fPow F q 2) F.one) (fPow F q (2 * k)) =
        fSub F (fPow F q (2 * (k + 1))) (fPow F q (2 * k)) := by
      dsimp only [fSub]
      rw [f_right_distrib, f_neg_mul, F.one_mul, ← fPow_add]
      have hexp : 2 + 2 * k = 2 * (k + 1) := by omega
      rw [hexp]
    rw [hstep]
    dsimp only [fSub]
    rw [F.add_comm (F.add (fPow F q (2 * k)) (F.neg F.one)),
        F.add_assoc, ← F.add_assoc (F.neg (fPow F q (2 * k))) (fPow F q (2 * k)),
        F.add_comm (F.neg (fPow F q (2 * k))) (fPow F q (2 * k)),
        F.add_neg, F.zero_add]

private theorem qInt_ne_zero_of_nonRoot {K : Type} (F : FieldData K) (q : K)
    (hnon : IsNonRootOfUnity F q) (n : Nat) (hn : 1 ≤ n) :
    qInt F q n ≠ F.zero := by
  cases n with
  | zero => omega
  | succ m =>
    dsimp only [qInt]
    have hinv : F.inv q ≠ F.zero := f_inv_ne_zero F hnon.1
    have hpow : fPow F (F.inv q) m ≠ F.zero := fPow_ne_zero F hinv m
    have hscaled : qIntScaled F q (m + 1) ≠ F.zero := by
      intro hzero
      have htel := qIntScaled_telescoping F q (m + 1)
      rw [hzero, f_mul_zero] at htel
      have heq : fPow F q (2 * (m + 1)) = F.one :=
        (f_sub_eq_zero_iff F (fPow F q (2 * (m + 1))) F.one).mp htel.symm
      exact hnon.2 (2 * (m + 1)) (by omega) heq
    exact f_mul_ne_zero F hpow hscaled

private theorem qFact_ne_zero_of_nonRoot {K : Type} (F : FieldData K) (q : K)
    (hnon : IsNonRootOfUnity F q) :
    ∀ n : Nat, qFact F q n ≠ F.zero
  | 0 => F.one_ne_zero
  | n + 1 => f_mul_ne_zero F (qFact_ne_zero_of_nonRoot F q hnon n)
      (qInt_ne_zero_of_nonRoot F q hnon (n + 1) (by omega))

private theorem qInt_eq_zero_of_root {K : Type} (F : FieldData K) (q : K) (m : Nat)
    (hm : 1 ≤ m) (_hq : q ≠ F.zero) (hroot : fPow F q m = F.one) (hq2 : fPow F q 2 ≠ F.one) :
    qInt F q m = F.zero := by
  cases m with
  | zero => omega
  | succ k =>
    dsimp only [qInt]
    have h2m : fPow F q (2 * (k + 1)) = F.one := by
      have hexp : 2 * (k + 1) = (k + 1) + (k + 1) := by omega
      rw [hexp, fPow_add, hroot, F.one_mul]
    have htel := qIntScaled_telescoping F q (k + 1)
    rw [h2m, f_sub_self] at htel
    have hsub_ne : fSub F (fPow F q 2) F.one ≠ F.zero := by
      intro h0
      exact hq2 ((f_sub_eq_zero_iff F (fPow F q 2) F.one).mp h0)
    have hscaled : qIntScaled F q (k + 1) = F.zero := by
      have h1 := congrArg (fun x => F.mul (F.inv (fSub F (fPow F q 2) F.one)) x) htel
      rw [← F.mul_assoc, F.mul_comm (F.inv _) _, F.mul_inv_cancel _ hsub_ne,
          F.one_mul, f_mul_zero] at h1
      exact h1
    rw [hscaled, f_mul_zero]

/-! ### Part 2: Specialized Weight-Space Basis Spanning & Linear Independence -/

private theorem fSumFin_zero {K : Type} (F : FieldData K) :
    ∀ {d : Nat} (g : Fin d → K), (∀ j, g j = F.zero) → fSumFin F g = F.zero
  | 0, _, _ => rfl
  | d + 1, g, h => by
    dsimp only [fSumFin]
    rw [fSumFin_zero F (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i => h _),
        h ⟨d, Nat.lt_succ_self d⟩, F.zero_add]

private theorem fSumFin_single {K : Type} (F : FieldData K) :
    ∀ {d : Nat} (g : Fin d → K) (idx : Fin d),
      (∀ j : Fin d, j.val ≠ idx.val → g j = F.zero) →
      fSumFin F g = g idx
  | 0, _, idx, _ => Fin.elim0 idx
  | d + 1, g, idx, h => by
    dsimp only [fSumFin]
    cases heq : Nat.decEq idx.val d with
    | isTrue hidx =>
      have hlast : idx = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext hidx
      rw [fSumFin_zero F (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (fun i =>
            h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ (by dsimp only; omega)),
          F.zero_add, hlast]
    | isFalse hne =>
      have hlt : idx.val < d := by omega
      let idx' : Fin d := ⟨idx.val, hlt⟩
      rw [fSumFin_single F (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) idx' (fun i hi =>
            h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ hi),
          h ⟨d, Nat.lt_succ_self d⟩ (fun hd => hne hd.symm), f_add_zero]

private theorem basisLinComb_eq {K : Type} (F : FieldData K) (d : Nat) (c : Fin d → K) :
    basisLinComb F c = c := by
  funext i
  dsimp only [basisLinComb]
  rw [fSumFin_single F (fun j => F.mul (c j) (stdBasisVec F j i)) i]
  · dsimp only [stdBasisVec]
    rw [if_pos rfl, f_mul_one]
  · intro j hj
    dsimp only [stdBasisVec]
    have hne : i.val ≠ j.val := fun h => hj h.symm
    rw [if_neg hne, f_mul_zero]

private theorem weightSpace_basis_props {K : Type} (F : FieldData K) (d : Nat) (c : Fin d → K) :
    basisLinComb F c = c ∧
    (basisLinComb F c = (fun _ => F.zero) → ∀ j : Fin d, c j = F.zero) := by
  have heq := basisLinComb_eq F d c
  refine ⟨heq, ?_⟩
  intro hzero j
  rw [heq] at hzero
  exact congrArg (fun f => f j) hzero

/-! ### Part 3: Bar-Involution Obstruction at `q = 2` -/

private theorem no_bar_involution_at_two {K : Type} (F : FieldData K)
    (htwo : F.add F.one F.one ≠ F.zero)
    (hfour : F.mul (F.add F.one F.one) (F.add F.one F.one) ≠ F.one)
    (σ : FieldEndo F) :
    σ.fn (F.add F.one F.one) ≠ F.inv (F.add F.one F.one) := by
  intro hbar
  have hfix : σ.fn (F.add F.one F.one) = F.add F.one F.one := by
    rw [σ.map_add, σ.map_one]
  rw [hfix] at hbar
  have h1 := congrArg (fun x => F.mul (F.add F.one F.one) x) hbar
  rw [F.mul_inv_cancel (F.add F.one F.one) htwo] at h1
  exact hfour h1

private theorem twoIntPow_ge_two (m : Nat) (hm : 1 ≤ m) : 2 ≤ twoIntPow m := by
  cases m with
  | zero => omega
  | succ k =>
    induction k with
    | zero =>
      dsimp only [twoIntPow]
      omega
    | succ r ih =>
      have hr : 2 ≤ twoIntPow (r + 1) := ih (by omega)
      change 2 ≤ 2 * twoIntPow (r + 1)
      omega

private theorem twoIntPow_ne_one (m : Nat) (hm : 1 ≤ m) : twoIntPow m ≠ 1 := by
  have h := twoIntPow_ge_two m hm
  omega

/-- Main proof resolving MO-311820. -/
theorem OMA.solution : type_of% @OMA.S_mo_311820.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · intro K F q n
    exact qIntScaled_telescoping F q n
  · intro K F q hnon
    exact ⟨qInt_ne_zero_of_nonRoot F q hnon, qFact_ne_zero_of_nonRoot F q hnon⟩
  · intro K F q m hm hq hroot hq2
    exact qInt_eq_zero_of_root F q m hm hq hroot hq2
  · intro K F d c
    exact weightSpace_basis_props F d c
  · intro K F _two htwo hfour σ
    exact no_bar_involution_at_two F htwo hfour σ
  · intro m hm
    exact twoIntPow_ne_one m hm
