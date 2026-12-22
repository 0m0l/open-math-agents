import OMAStatements.S_mo_337688

open OMA.S_mo_337688

/-!
# Proof of mo-337688: Higher-Order Arithmetic Consistency via Truth Definitions

Direct proof of `OMA.S_mo_337688.main` via double-negation semantics:
- Double-negation stability of `SatNeg` (Gödel–Gentzen negative translation semantics).
- Lifting and substitution lemmas for `evalTerm` and `SatNeg` across all orders `k`.
- Full soundness / reflection of classical `Z_i` (Peano axioms, full induction, full
  comprehension at every order `1 ≤ k ≤ i`), yielding Buss's `∀ x, Con_{Z_i}(x)` and
  global consistency for all `i ≥ 0` (in particular `Z_2 ⊢ ∀ x, Con_{Z_1}(x)`).
- Cantor separation of `Obj i` and `Obj (i + 1)` and Tarski undefinability of truth.
-/

private lemma nat_eq_dne {a b : Nat} : ¬¬ (a = b) → a = b := by
  intro h
  cases Decidable.em (a = b) with
  | inl h1 => exact h1
  | inr h2 => exact False.elim (h h2)

private lemma not_not_dne {P : Prop} : ¬¬ (¬¬ P) → ¬¬ P :=
  fun h np => h (fun nnp => nnp np)

private lemma satNeg_stable {i : Nat} : ∀ (φ : Form i) (ρ : Env), ¬¬ SatNeg ρ φ → SatNeg ρ φ
  | .bot, _, h => h id
  | .eq0 _ _, _, h => nat_eq_dne h
  | .mem0 _ _ _, _, h => not_not_dne h
  | .memHi _ _ _ _, _, h => not_not_dne h
  | .imp _ ψ, ρ, h => fun hφ => satNeg_stable ψ ρ (fun nψ => h (fun f => nψ (f hφ)))
  | .all k _ φ, ρ, h => fun x =>
      satNeg_stable φ (envInsert ρ k 0 x) (fun nφ => h (fun f => nφ (f x)))

private lemma satNeg_iff_intro {i : Nat} {ρ : Env} {φ ψ : Form i}
    (h1 : SatNeg ρ φ → SatNeg ρ ψ) (h2 : SatNeg ρ ψ → SatNeg ρ φ) :
    SatNeg ρ (fIff φ ψ) :=
  fun h => h h1 h2

private lemma envInsert_self (ρ : Env) (k c : Nat) (x : Obj k) :
    envInsert ρ k c x k = shiftObj (ρ k) c x := by
  simp [envInsert]

private lemma envInsert_ne (ρ : Env) {k j : Nat} (hjk : j ≠ k) (c : Nat) (x : Obj k) :
    envInsert ρ k c x j = ρ j := by
  simp [envInsert, hjk]

private lemma shiftObj_liftIdx {k : Nat} (f : Nat → Obj k) (c : Nat) (x : Obj k) (n : Nat) :
    shiftObj f c x (liftIdx c n) = f n := by
  unfold shiftObj liftIdx
  by_cases h : n < c
  · simp [h]
  · have h1 : ¬ (n + 1 < c) := by omega
    have h2 : n + 1 ≠ c := by omega
    simp [h, h1, h2]

private lemma shiftObj_substIdx {k : Nat} (f : Nat → Obj k) (c v n : Nat) :
    shiftObj f c (f v) n = f (substIdx c v n) := by
  unfold shiftObj substIdx
  by_cases h1 : n < c
  · simp [h1]
  · by_cases h2 : n = c
    · simp [h2]
    · simp [h1, h2]

private lemma shiftObj_comm {k : Nat} (f : Nat → Obj k) (c : Nat) (x y : Obj k) :
    shiftObj (shiftObj f 0 y) (c + 1) x = shiftObj (shiftObj f c x) 0 y := by
  funext n
  cases n with
  | zero =>
    simp [shiftObj]
  | succ m =>
    unfold shiftObj
    by_cases h1 : m < c
    · have h1' : m + 1 < c + 1 := by omega
      simp [h1, h1']
    · by_cases h2 : m = c
      · subst h2
        simp
      · have h1' : ¬ (m + 1 < c + 1) := by omega
        have hm : m ≠ 0 := by omega
        simp [h1, h2, h1', hm]

private lemma envInsert_comm_same (ρ : Env) (k c : Nat) (x y : Obj k) :
    envInsert (envInsert ρ k 0 y) k (c + 1) x = envInsert (envInsert ρ k c x) k 0 y := by
  funext j
  by_cases h : j = k
  · subst h
    simp [envInsert, shiftObj_comm]
  · simp [envInsert, h]

private lemma envInsert_comm_ne (ρ : Env) {k m : Nat} (hkm : k ≠ m) (c d : Nat)
    (x : Obj k) (y : Obj m) :
    envInsert (envInsert ρ m d y) k c x = envInsert (envInsert ρ k c x) m d y := by
  funext j
  by_cases h1 : j = k
  · subst h1
    simp [envInsert, hkm]
  · by_cases h2 : j = m
    · have hmk : m ≠ k := Ne.symm hkm
      subst h2
      simp [envInsert, hmk]
    · simp [envInsert, h1, h2]

private lemma evalTerm_liftTerm (f : Nat → Obj 0) (c : Nat) (x : Obj 0) :
    ∀ t : Term, evalTerm (shiftObj (k := 0) f c x) (liftTerm c t) = evalTerm f t
  | .zero => rfl
  | .var n => by
    simp only [liftTerm]
    by_cases h : n < c
    · simp only [h, ↓reduceIte, evalTerm, shiftObj]
      rfl
    · have h1 : ¬ (n + 1 < c) := by omega
      have h2 : n + 1 ≠ c := by omega
      simp only [h, ↓reduceIte, evalTerm, shiftObj, h1, h2, Nat.add_sub_cancel]
      rfl
  | .succ t => by simp [liftTerm, evalTerm, evalTerm_liftTerm f c x t]
  | .add t₁ t₂ => by
    simp [liftTerm, evalTerm, evalTerm_liftTerm f c x t₁, evalTerm_liftTerm f c x t₂]
  | .mul t₁ t₂ => by
    simp [liftTerm, evalTerm, evalTerm_liftTerm f c x t₁, evalTerm_liftTerm f c x t₂]

private lemma evalTerm_substTerm (f : Nat → Obj 0) (c : Nat) (u : Term) :
    ∀ t : Term, evalTerm f (substTerm c u t) = evalTerm (shiftObj (k := 0) f c (evalTerm f u)) t
  | .zero => rfl
  | .var n => by
    simp only [substTerm, evalTerm, shiftObj]
    by_cases h1 : n < c
    · simp only [h1, ↓reduceIte, evalTerm]
      rfl
    · by_cases h2 : n = c
      · simp [h2]
      · simp only [h1, h2, ↓reduceIte, evalTerm]
        rfl
  | .succ t => by simp [substTerm, evalTerm, evalTerm_substTerm f c u t]
  | .add t₁ t₂ => by
    simp [substTerm, evalTerm, evalTerm_substTerm f c u t₁, evalTerm_substTerm f c u t₂]
  | .mul t₁ t₂ => by
    simp [substTerm, evalTerm, evalTerm_substTerm f c u t₁, evalTerm_substTerm f c u t₂]

private lemma satNeg_liftForm {i : Nat} :
    ∀ (φ : Form i) (ρ : Env) (k c : Nat) (x : Obj k),
      SatNeg (envInsert ρ k c x) (liftForm k c φ) ↔ SatNeg ρ φ
  | .bot, _, _, _, _ => Iff.rfl
  | .eq0 t₁ t₂, ρ, k, c, x => by
    by_cases hk : k = 0
    · subst hk
      simp only [liftForm, ↓reduceIte, SatNeg, envInsert_self]
      rw [evalTerm_liftTerm (ρ 0) c x t₁, evalTerm_liftTerm (ρ 0) c x t₂]
    · have h0k : (0 : Nat) ≠ k := Ne.symm hk
      simp only [liftForm, hk, ↓reduceIte, SatNeg, envInsert_ne ρ h0k]
  | .mem0 t _ X, ρ, k, c, x => by
    by_cases hk0 : k = 0
    · subst hk0
      have h10 : (1 : Nat) ≠ 0 := by omega
      simp only [liftForm, ↓reduceIte, Nat.zero_ne_one, SatNeg, envInsert_self, envInsert_ne ρ h10]
      rw [evalTerm_liftTerm (ρ 0) c x t]
    · by_cases hk1 : k = 1
      · subst hk1
        have h01 : (0 : Nat) ≠ 1 := by omega
        simp only [liftForm, Nat.one_ne_zero, ↓reduceIte, SatNeg, envInsert_self,
          envInsert_ne ρ h01, shiftObj_liftIdx]
      · have h0k : (0 : Nat) ≠ k := Ne.symm hk0
        have h1k : (1 : Nat) ≠ k := Ne.symm hk1
        simp only [liftForm, hk0, hk1, ↓reduceIte, SatNeg, envInsert_ne ρ h0k, envInsert_ne ρ h1k]
  | .memHi m _ v X, ρ, k, c, x => by
    by_cases hk1 : k = m + 1
    · subst hk1
      have hne : m + 1 ≠ m + 2 := by omega
      have hne' : m + 2 ≠ m + 1 := by omega
      simp only [liftForm, ↓reduceIte, hne, SatNeg, envInsert_self, envInsert_ne ρ hne',
        shiftObj_liftIdx]
    · by_cases hk2 : k = m + 2
      · subst hk2
        have hne : m + 2 ≠ m + 1 := by omega
        have hne' : m + 1 ≠ m + 2 := by omega
        simp only [liftForm, hne, ↓reduceIte, SatNeg, envInsert_self, envInsert_ne ρ hne',
          shiftObj_liftIdx]
      · have h1k : m + 1 ≠ k := Ne.symm hk1
        have h2k : m + 2 ≠ k := Ne.symm hk2
        simp only [liftForm, hk1, hk2, ↓reduceIte, SatNeg, envInsert_ne ρ h1k, envInsert_ne ρ h2k]
  | .imp φ ψ, ρ, k, c, x => by
    simp only [liftForm, SatNeg]
    rw [satNeg_liftForm φ ρ k c x, satNeg_liftForm ψ ρ k c x]
  | .all m _ φ, ρ, k, c, x => by
    by_cases hkm : k = m
    · subst hkm
      simp only [liftForm, ↓reduceIte, SatNeg]
      constructor
      · intro h y
        have hy := h y
        rw [← envInsert_comm_same] at hy
        exact (satNeg_liftForm φ (envInsert ρ k 0 y) k (c + 1) x).mp hy
      · intro h y
        rw [← envInsert_comm_same]
        exact (satNeg_liftForm φ (envInsert ρ k 0 y) k (c + 1) x).mpr (h y)
    · simp only [liftForm, hkm, ↓reduceIte, SatNeg]
      constructor
      · intro h y
        have hy := h y
        rw [← envInsert_comm_ne ρ hkm c 0 x y] at hy
        exact (satNeg_liftForm φ (envInsert ρ m 0 y) k c x).mp hy
      · intro h y
        rw [← envInsert_comm_ne ρ hkm c 0 x y]
        exact (satNeg_liftForm φ (envInsert ρ m 0 y) k c x).mpr (h y)

private lemma satNeg_substForm0 {i : Nat} :
    ∀ (φ : Form i) (ρ : Env) (c : Nat) (u : Term),
      SatNeg ρ (substForm0 c u φ) ↔ SatNeg (envInsert ρ 0 c (evalTerm (ρ 0) u)) φ
  | .bot, _, _, _ => Iff.rfl
  | .eq0 t₁ t₂, ρ, c, u => by
    simp only [substForm0, SatNeg]
    rw [envInsert_self ρ 0 c (evalTerm (ρ 0) u),
      evalTerm_substTerm (ρ 0) c u t₁, evalTerm_substTerm (ρ 0) c u t₂]
  | .mem0 t _ X, ρ, c, u => by
    have h10 : (1 : Nat) ≠ 0 := by omega
    simp only [substForm0, SatNeg]
    rw [envInsert_self ρ 0 c (evalTerm (ρ 0) u), envInsert_ne ρ h10 c (evalTerm (ρ 0) u),
      evalTerm_substTerm (ρ 0) c u t]
  | .memHi m _ v X, ρ, c, u => by
    have h10 : m + 1 ≠ 0 := by omega
    have h20 : m + 2 ≠ 0 := by omega
    simp only [substForm0, SatNeg]
    rw [envInsert_ne ρ h10 c (evalTerm (ρ 0) u), envInsert_ne ρ h20 c (evalTerm (ρ 0) u)]
  | .imp φ ψ, ρ, c, u => by
    simp only [substForm0, SatNeg]
    rw [satNeg_substForm0 φ ρ c u, satNeg_substForm0 ψ ρ c u]
  | .all m _ φ, ρ, c, u => by
    by_cases hm : m = 0
    · subst hm
      simp only [substForm0, ↓reduceIte, SatNeg]
      constructor
      · intro h y
        have hy := (satNeg_substForm0 φ (envInsert ρ 0 0 y) (c + 1) (liftTerm 0 u)).mp (h y)
        have hev : evalTerm (envInsert ρ 0 0 y 0) (liftTerm 0 u) = evalTerm (ρ 0) u := by
          rw [envInsert_self]
          exact evalTerm_liftTerm (ρ 0) 0 y u
        have hcomm := envInsert_comm_same ρ 0 c (evalTerm (ρ 0) u) y
        rw [hev, hcomm] at hy
        exact hy
      · intro h y
        have hev : evalTerm (envInsert ρ 0 0 y 0) (liftTerm 0 u) = evalTerm (ρ 0) u := by
          rw [envInsert_self]
          exact evalTerm_liftTerm (ρ 0) 0 y u
        have hcomm := envInsert_comm_same ρ 0 c (evalTerm (ρ 0) u) y
        apply (satNeg_substForm0 φ (envInsert ρ 0 0 y) (c + 1) (liftTerm 0 u)).mpr
        rw [hev, hcomm]
        exact h y
    · have h0m : (0 : Nat) ≠ m := Ne.symm hm
      simp only [substForm0, hm, ↓reduceIte, SatNeg]
      constructor
      · intro h y
        have hy := (satNeg_substForm0 φ (envInsert ρ m 0 y) c u).mp (h y)
        have hcomm := envInsert_comm_ne ρ h0m c 0 (evalTerm (ρ 0) u) y
        rw [envInsert_ne ρ h0m, hcomm] at hy
        exact hy
      · intro h y
        have hcomm := envInsert_comm_ne ρ h0m c 0 (evalTerm (ρ 0) u) y
        apply (satNeg_substForm0 φ (envInsert ρ m 0 y) c u).mpr
        rw [envInsert_ne ρ h0m, hcomm]
        exact h y

private lemma satNeg_substFormHi {i : Nat} :
    ∀ (φ : Form i) (ρ : Env) (k : Nat) (_ : 1 ≤ k) (c v : Nat),
      SatNeg ρ (substFormHi k c v φ) ↔ SatNeg (envInsert ρ k c (ρ k v)) φ
  | .bot, _, _, _, _, _ => Iff.rfl
  | .eq0 t₁ t₂, ρ, k, hk, c, v => by
    have h0k : (0 : Nat) ≠ k := by omega
    simp only [substFormHi, SatNeg, envInsert_ne ρ h0k]
  | .mem0 t _ X, ρ, k, hk, c, v => by
    have h0k : (0 : Nat) ≠ k := by omega
    by_cases hk1 : k = 1
    · subst hk1
      simp only [substFormHi, ↓reduceIte, SatNeg, envInsert_self, envInsert_ne ρ h0k,
        shiftObj_substIdx]
    · have h1k : (1 : Nat) ≠ k := Ne.symm hk1
      simp only [substFormHi, hk1, ↓reduceIte, SatNeg, envInsert_ne ρ h0k, envInsert_ne ρ h1k]
  | .memHi m _ x X, ρ, k, _, c, v => by
    by_cases hk1 : k = m + 1
    · subst hk1
      have hne : m + 1 ≠ m + 2 := by omega
      have hne' : m + 2 ≠ m + 1 := by omega
      simp only [substFormHi, ↓reduceIte, hne, SatNeg, envInsert_self, envInsert_ne ρ hne',
        shiftObj_substIdx]
    · by_cases hk2 : k = m + 2
      · subst hk2
        have hne : m + 2 ≠ m + 1 := by omega
        have hne' : m + 1 ≠ m + 2 := by omega
        simp only [substFormHi, hne, ↓reduceIte, SatNeg, envInsert_self, envInsert_ne ρ hne',
          shiftObj_substIdx]
      · have h1k : m + 1 ≠ k := Ne.symm hk1
        have h2k : m + 2 ≠ k := Ne.symm hk2
        simp only [substFormHi, hk1, hk2, ↓reduceIte, SatNeg, envInsert_ne ρ h1k, envInsert_ne ρ h2k]
  | .imp φ ψ, ρ, k, hk, c, v => by
    simp only [substFormHi, SatNeg]
    rw [satNeg_substFormHi φ ρ k hk c v, satNeg_substFormHi ψ ρ k hk c v]
  | .all m _ φ, ρ, k, hk, c, v => by
    by_cases hkm : k = m
    · subst hkm
      simp only [substFormHi, ↓reduceIte, SatNeg]
      constructor
      · intro h y
        have hy := (satNeg_substFormHi φ (envInsert ρ k 0 y) k hk (c + 1) (v + 1)).mp (h y)
        have hv : envInsert ρ k 0 y k (v + 1) = ρ k v := by
          simp [envInsert, shiftObj]
        rw [hv, envInsert_comm_same] at hy
        exact hy
      · intro h y
        have hv : envInsert ρ k 0 y k (v + 1) = ρ k v := by
          simp [envInsert, shiftObj]
        apply (satNeg_substFormHi φ (envInsert ρ k 0 y) k hk (c + 1) (v + 1)).mpr
        rw [hv, envInsert_comm_same]
        exact h y
    · simp only [substFormHi, hkm, ↓reduceIte, SatNeg]
      constructor
      · intro h y
        have hy := (satNeg_substFormHi φ (envInsert ρ m 0 y) k hk c v).mp (h y)
        rw [envInsert_ne ρ hkm, envInsert_comm_ne ρ hkm c 0 (ρ k v) y] at hy
        exact hy
      · intro h y
        apply (satNeg_substFormHi φ (envInsert ρ m 0 y) k hk c v).mpr
        rw [envInsert_ne ρ hkm, envInsert_comm_ne ρ hkm c 0 (ρ k v) y]
        exact h y

private lemma sound {i : Nat} : ∀ {φ : Form i}, Proof i φ → ∀ ρ : Env, SatNeg ρ φ
  | _, .axK _ _, _ => fun hφ _ => hφ
  | _, .axS _ _ _, _ => fun h1 h2 hφ => h1 hφ (h2 hφ)
  | _, .axDNE φ, ρ => fun h => satNeg_stable φ ρ h
  | _, .axAllDist _ _ _ _, _ => fun h1 h2 x => h1 x (h2 x)
  | _, .axAllVac k _ φ, ρ => fun hφ x => (satNeg_liftForm φ ρ k 0 x).mpr hφ
  | _, .axAllInst0 φ t, ρ => fun h =>
      (satNeg_substForm0 φ ρ 0 t).mpr (h (evalTerm (ρ 0) t))
  | _, .axAllInstHi k _ φ v, ρ => fun h =>
      (satNeg_substFormHi φ ρ (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) 0 v).mpr (h (ρ (k + 1) v))
  | _, .axEqRefl _, _ => rfl
  | _, .axEqSymm _ _, _ => Eq.symm
  | _, .axEqTrans _ _ _, _ => Eq.trans
  | _, .axEqCongSucc _ _, _ => fun h => congrArg (· + 1) h
  | _, .axEqCongAdd _ _ _ _, _ => fun h1 h2 => by
      simp only [SatNeg, evalTerm] at h1 h2 ⊢
      rw [h1, h2]
  | _, .axEqCongMul _ _ _ _, _ => fun h1 h2 => by
      simp only [SatNeg, evalTerm] at h1 h2 ⊢
      rw [h1, h2]
  | _, .axEqCongMem0 _ _ _ _, _ => fun heq hmem => by
      simp only [SatNeg] at heq hmem ⊢
      rw [← heq]
      exact hmem
  | _, .axZeroNeSucc _, _ => fun h => Nat.noConfusion h
  | _, .axSuccInj _ _, _ => fun h => Nat.succ.inj h
  | _, .axAddZero _, _ => Nat.add_zero _
  | _, .axAddSucc _ _, _ => Nat.add_succ _ _
  | _, .axMulZero _, _ => Nat.mul_zero _
  | _, .axMulSucc _ _, _ => Nat.mul_succ _ _
  | _, .axInd φ, ρ => fun h0 hstep n => by
      induction n with
      | zero =>
        exact (satNeg_substForm0 φ ρ 0 .zero).mp h0
      | succ m ih =>
        have hs := hstep m ih
        have hs' := (satNeg_substForm0 (liftForm 0 1 φ) (envInsert ρ 0 0 m) 0 (.succ (.var 0))).mp hs
        have hev : evalTerm (envInsert ρ 0 0 m 0) (.succ (.var 0)) = m + 1 := by
          simp [evalTerm, envInsert, shiftObj]
        have hcomm : envInsert (envInsert ρ 0 0 m) 0 0 (m + 1) =
            envInsert (envInsert ρ 0 0 (m + 1)) 0 1 m :=
          (envInsert_comm_same ρ 0 0 m (m + 1)).symm
        rw [hev, hcomm] at hs'
        exact (satNeg_liftForm φ (envInsert ρ 0 0 (m + 1)) 0 1 m).mp hs'
  | _, .axComp0 h φ, ρ => fun hAll => by
      let X : Obj 1 := fun y => SatNeg (envInsert ρ 0 0 y) φ
      apply hAll X
      intro y
      have h10 : (1 : Nat) ≠ 0 := by omega
      have hLift : SatNeg (envInsert (envInsert ρ 1 0 X) 0 0 y) (liftForm 1 0 φ) ↔ X y := by
        rw [← envInsert_comm_ne ρ h10 0 0 X y]
        exact satNeg_liftForm φ (envInsert ρ 0 0 y) 1 0 X
      have hMem : SatNeg (envInsert (envInsert ρ 1 0 X) 0 0 y) (.mem0 (.var 0) h 0) ↔ ¬¬ X y := by
        simp [SatNeg, evalTerm, envInsert, shiftObj, h10]
      exact satNeg_iff_intro
        (fun hm => hLift.mpr (satNeg_stable φ (envInsert ρ 0 0 y) (hMem.mp hm)))
        (fun hp => hMem.mpr (fun nx => nx (hLift.mp hp)))
  | _, .axCompHi k h φ, ρ => fun hAll => by
      let X : Obj (k + 2) := fun y => SatNeg (envInsert ρ (k + 1) 0 y) φ
      apply hAll X
      intro y
      have hne : k + 2 ≠ k + 1 := by omega
      have hLift : SatNeg (envInsert (envInsert ρ (k + 2) 0 X) (k + 1) 0 y) (liftForm (k + 2) 0 φ) ↔
          X y := by
        rw [← envInsert_comm_ne ρ hne 0 0 X y]
        exact satNeg_liftForm φ (envInsert ρ (k + 1) 0 y) (k + 2) 0 X
      have hMem : SatNeg (envInsert (envInsert ρ (k + 2) 0 X) (k + 1) 0 y) (.memHi k h 0 0) ↔
          ¬¬ X y := by
        simp [SatNeg, envInsert, shiftObj]
      exact satNeg_iff_intro
        (fun hm => hLift.mpr (satNeg_stable φ (envInsert ρ (k + 1) 0 y) (hMem.mp hm)))
        (fun hp => hMem.mpr (fun nx => nx (hLift.mp hp)))
  | _, .mp π₁ π₂, ρ => sound π₁ ρ (sound π₂ ρ)
  | _, .gen k _ π, ρ => fun x => sound π (envInsert ρ k 0 x)

private def defaultObj : (k : Nat) → Obj k
  | 0 => (0 : Nat)
  | _ + 1 => fun _ => False

private def defaultEnv : Env := fun k _ => defaultObj k

private lemma cantor_no_surj (i : Nat) :
    ¬ ∃ f : Obj i → Obj (i + 1), ∀ P : Obj (i + 1), ∃ a : Obj i, f a = P := by
  rintro ⟨f, hf⟩
  let D : Obj (i + 1) := fun a => ¬ f a a
  rcases hf D with ⟨a, ha⟩
  have h : f a a = D a := congrFun ha a
  have hiff : f a a ↔ ¬ f a a := ⟨fun h1 => Eq.mp h h1, fun h2 => Eq.mpr h h2⟩
  have hnot : ¬ f a a := fun h1 => hiff.mp h1 h1
  exact hnot (hiff.mpr hnot)

private lemma tarski_undefinable (α : Type) (T : α → Prop)
    (hDiag : ∀ P : α → Prop, ∃ d : α, T d ↔ P d) : False := by
  rcases hDiag (fun x => ¬ T x) with ⟨d, hd⟩
  have hnot : ¬ T d := fun h => hd.mp h h
  exact hnot (hd.mpr hnot)

theorem OMA.solution : type_of% @OMA.S_mo_337688.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i φ π ρ
    exact sound π ρ
  · intro i x π _
    exact sound π defaultEnv
  · intro i π
    exact sound π defaultEnv
  · exact ⟨fun x π _ => sound π defaultEnv, fun π => sound π defaultEnv⟩
  · exact cantor_no_surj
  · exact tarski_undefinable
