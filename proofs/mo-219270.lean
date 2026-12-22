import OMAStatements.S_mo_219270
import Mathlib

-- Problem: mo-219270
-- Upstream: https://mathoverflow.net/questions/219270
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace P219
open OMA.S_mo_219270

section gen
variable {K : Type} {F : KField K} {G : Grp} {M N : Type}

theorem add_zero' (R : GRep F G M) (a : M) : R.add a R.zero = a := by
  rw [R.add_comm, R.zero_add]

theorem cancel (R : GRep F G M) {a b c : M} (h : R.add a b = R.add a c) : b = c := by
  have h2 : ∀ x, R.add (R.neg a) (R.add a x) = x := fun x => by
    rw [← R.add_assoc, R.add_comm (R.neg a), R.add_neg, R.zero_add]
  rw [← h2 b, h, h2]

theorem self_zero (R : GRep F G M) {a : M} (h : R.add a a = a) : a = R.zero :=
  cancel R (h.trans (add_zero' R a).symm)

theorem smul_zero' (R : GRep F G M) (c : K) : R.smul c R.zero = R.zero :=
  self_zero R (by rw [← R.smul_add, R.zero_add])

theorem zero_smul' (R : GRep F G M) (x : M) : R.smul F.zero x = R.zero :=
  self_zero R (by rw [← R.add_smul, F.zero_add])

theorem act_zero' (R : GRep F G M) (g : G.Car) : R.act g R.zero = R.zero :=
  self_zero R (by rw [← R.act_add, R.zero_add])

theorem map_zero' {R₁ : GRep F G M} {R₂ : GRep F G N} (T : Intertwiner R₁ R₂) :
    T.fn R₁.zero = R₂.zero :=
  self_zero R₂ (by rw [← T.map_add, R₁.zero_add])

theorem inj_of_ker {R₁ : GRep F G M} {R₂ : GRep F G N} (T : Intertwiner R₁ R₂)
    (h : ∀ x, T.fn x = R₂.zero → x = R₁.zero) (x y : M) (hxy : T.fn x = T.fn y) : x = y := by
  have h1 : R₁.add x (R₁.neg y) = R₁.zero := by
    apply h
    rw [T.map_add, hxy, ← T.map_add, R₁.add_neg, map_zero']
  have h2 : R₁.add (R₁.neg y) x = R₁.add (R₁.neg y) y := by
    rw [R₁.add_comm, h1, R₁.add_comm, R₁.add_neg]
  exact cancel R₁ h2

theorem schur {R₁ : GRep F G M} {R₂ : GRep F G N} (h1 : IsIrreducible R₁) (h2 : IsIrreducible R₂)
    (T : Intertwiner R₁ R₂) (hT : ∃ v, T.fn v ≠ R₂.zero) : IsBijective T.fn := by
  obtain ⟨v, hv⟩ := hT
  constructor
  · apply inj_of_ker
    rcases h1.2 ⟨fun x => T.fn x = R₂.zero, map_zero' T,
      fun {x y} hx hy => by rw [T.map_add, hx, hy, R₂.zero_add],
      fun c {x} hx => by rw [T.map_smul, hx, smul_zero'],
      fun g {x} hx => by rw [T.map_act, hx, act_zero']⟩ with h | h
    · exact h
    · exact absurd (h v) hv
  · rcases h2.2 ⟨fun y => ∃ x, T.fn x = y, ⟨_, map_zero' T⟩,
      fun {x y} hx hy => by
        obtain ⟨a, rfl⟩ := hx
        obtain ⟨b, rfl⟩ := hy
        exact ⟨_, T.map_add a b⟩,
      fun c {x} hx => by
        obtain ⟨a, rfl⟩ := hx
        exact ⟨_, T.map_smul c a⟩,
      fun g {x} hx => by
        obtain ⟨a, rfl⟩ := hx
        exact ⟨_, T.map_act g a⟩⟩ with h | h
    · exact absurd (h _ ⟨v, rfl⟩) hv
    · exact h

def comp {P : Type} {R₁ : GRep F G M} {R₂ : GRep F G N} {R₃ : GRep F G P}
    (S : Intertwiner R₂ R₃) (T : Intertwiner R₁ R₂) : Intertwiner R₁ R₃ :=
  ⟨fun x => S.fn (T.fn x), fun x y => by rw [T.map_add, S.map_add],
   fun c x => by rw [T.map_smul, S.map_smul], fun g x => by rw [T.map_act, S.map_act]⟩

theorem map_finSum {R₁ : GRep F G M} {R₂ : GRep F G N} (T : Intertwiner R₁ R₂) :
    ∀ {n : Nat} (f : Fin n → M), T.fn (finSum R₁.zero R₁.add f) =
      finSum R₂.zero R₂.add (fun i => T.fn (f i))
  | 0, _ => map_zero' T
  | n + 1, f => by
      simp only [finSum]
      rw [T.map_add, map_finSum T]

theorem finSum_zero (R : GRep F G M) : ∀ {n : Nat} (f : Fin n → M), (∀ i, f i = R.zero) →
      finSum R.zero R.add f = R.zero
  | 0, _, _ => rfl
  | n + 1, f, h => by
      simp only [finSum]
      rw [h, finSum_zero R _ (fun i => h _), R.zero_add]

theorem finSum_single (R : GRep F G M) : ∀ {n : Nat} (f : Fin n → M) (k : Fin n),
      (∀ i, i ≠ k → f i = R.zero) → finSum R.zero R.add f = f k
  | 0, _, k, _ => k.elim0
  | n + 1, f, k, h => by
      simp only [finSum]
      by_cases hk : k.1 = n
      · have hk' : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
        rw [finSum_zero R _ (fun i => h _ (fun e => by
          have h1 : i.1 = k.1 := congrArg Fin.val e
          have h2 := i.2
          omega)), R.zero_add, hk']
      · have hlt : k.1 < n := by have := k.2; omega
        rw [h ⟨n, Nat.lt_succ_self n⟩ (fun e => hk (congrArg Fin.val e).symm), add_zero',
          finSum_single R _ ⟨k.1, hlt⟩ (fun i hi => h _ (fun e =>
            hi (Fin.ext (show i.1 = k.1 from congrArg Fin.val e))))]

theorem smul_cancel (R : GRep F G M) {c c' : K} {v : M} (hv : v ≠ R.zero)
    (h : R.smul c v = R.smul c' v) : c' = c := by
  have h0 : R.smul (F.add c' (F.neg c)) v = R.zero := by
    rw [R.add_smul, ← h, ← R.add_smul, F.add_neg, zero_smul']
  by_contra hne
  have hd : F.add c' (F.neg c) ≠ F.zero := by
    intro e
    apply hne
    have h1 : F.add (F.add c' (F.neg c)) c = F.add F.zero c := by rw [e]
    rw [F.add_assoc, F.add_comm (F.neg c), F.add_neg, F.zero_add, F.add_comm, F.zero_add] at h1
    exact h1
  apply hv
  rw [← R.one_smul v, ← F.mul_inv _ hd, F.mul_comm, R.mul_smul, h0, smul_zero']

theorem part1b {W : Type} (RW : GRep F G W)
      (m : Nat) (V : Fin m → Type) (RV : ∀ k : Fin m, GRep F G (V k))
      (D : DirectSumDecomp RW m V RV) (hV : ∀ k : Fin m, IsIrreducible (RV k))
      (RM : GRep F G M) (hM : IsIrreducible RM)
      (T : Intertwiner RW RM) (hT : ∃ w : W, T.fn w ≠ RM.zero) :
      ∃ (k : Fin m) (Φ : Intertwiner (RV k) RM), IsBijective Φ.fn := by
  by_contra hno
  obtain ⟨w, hw⟩ := hT
  apply hw
  rw [← D.sum_incl_proj w, map_finSum]
  apply finSum_zero
  intro i
  by_contra hi
  exact hno ⟨i, comp T (D.incl i), schur (hV i) hM _ ⟨_, hi⟩⟩

theorem part1c {W : Type} (RW : GRep F G W)
      (m : Nat) (V : Fin m → Type) (RV : ∀ k : Fin m, GRep F G (V k))
      (D : DirectSumDecomp RW m V RV) (hV : ∀ k : Fin m, IsIrreducible (RV k))
      (RM : GRep F G M) (hM : IsIrreducible RM) (hS : HasSchur RM)
      (k₀ : Fin m) (ψ : RepIso (RV k₀) RM)
      (hk : ∀ k : Fin m, k ≠ k₀ → ¬ ∃ Φ : Intertwiner (RV k) RM, IsBijective Φ.fn)
      (T : Intertwiner RW RM) :
        ∃ c : K,
          (∀ w : W, T.fn w = RM.smul c (ψ.toInter.fn ((D.proj k₀).fn w))) ∧
          (∀ c' : K, (∀ w : W, T.fn w = RM.smul c' (ψ.toInter.fn ((D.proj k₀).fn w))) → c' = c) := by
  obtain ⟨c, hc⟩ := hS (comp (comp T (D.incl k₀)) ψ.invInter)
  have key : ∀ w : W, T.fn w = RM.smul c (ψ.toInter.fn ((D.proj k₀).fn w)) := by
    intro w
    rw [← hc]
    simp only [comp]
    rw [ψ.left_inv]
    conv_lhs => rw [← D.sum_incl_proj w, map_finSum]
    apply finSum_single RM (fun i => T.fn ((D.incl i).fn ((D.proj i).fn w))) k₀
    intro i hi
    by_contra h
    exact hk i hi ⟨comp T (D.incl i), schur (hV i) hM _ ⟨_, h⟩⟩
  refine ⟨c, key, fun c' hc' => ?_⟩
  obtain ⟨v, hv⟩ := hM.1
  have h1 := (key ((D.incl k₀).fn (ψ.invInter.fn v))).symm.trans (hc' _)
  rw [D.proj_incl_self, ψ.right_inv] at h1
  exact smul_cancel RM hv h1

end gen

/-! Transfer to the rationals. -/

theorem den_cast (p : QPair) : ((qDen p : ℤ) : ℚ) = (p.denPred : ℚ) + 1 := by
  unfold qDen
  rw [Int.ofNat_eq_natCast]
  push_cast
  ring

theorem den_pos (p : QPair) : (0 : ℚ) < (p.denPred : ℚ) + 1 := by positivity

def phi (x : RatQ) : ℚ :=
  Quot.lift (fun p : QPair => (p.num : ℚ) / ((p.denPred : ℚ) + 1)) (fun p q h => by
    have h' : (p.num : ℚ) * (qDen q : ℤ) = q.num * (qDen p : ℤ) := by exact_mod_cast h
    rw [den_cast, den_cast] at h'
    exact (div_eq_div_iff (den_pos p).ne' (den_pos q).ne').2 h') x

theorem phi_inj {x y : RatQ} (h : phi x = phi y) : x = y := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      apply Quot.sound
      have h' := (div_eq_div_iff (den_pos p).ne' (den_pos q).ne').1 h
      rw [← den_cast, ← den_cast] at h'
      unfold qEquiv
      exact_mod_cast h'

theorem phi_le (x y : RatQ) : qLe x y ↔ phi x ≤ phi y := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      have h' := (div_le_div_iff₀ (a := (p.num : ℚ)) (c := (q.num : ℚ)) (den_pos p) (den_pos q))
      refine Iff.trans ?_ h'.symm
      rw [← den_cast, ← den_cast]
      change p.num * qDen q ≤ q.num * qDen p ↔ _
      norm_cast

theorem phi_zero : phi qZero = 0 := by
  change ((0 : ℤ) : ℚ) / _ = 0
  simp

theorem phi_one : phi qOne = 1 := by
  change ((1 : ℤ) : ℚ) / (((0 : ℕ) : ℚ) + 1) = 1
  norm_num

theorem den_mul (a b : ℕ) : (((a + 1) * (b + 1) - 1 : ℕ) : ℚ) + 1 = ((a : ℚ) + 1) * (b + 1) := by
  have h : (a + 1) * (b + 1) - 1 + 1 = (a + 1) * (b + 1) :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  exact_mod_cast h

theorem phi_add (x y : RatQ) : phi (qAdd x y) = phi x + phi y := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      change ((p.num * qDen q + q.num * qDen p : ℤ) : ℚ) /
        ((((p.denPred + 1) * (q.denPred + 1) - 1 : ℕ) : ℚ) + 1) =
        (p.num : ℚ) / ((p.denPred : ℚ) + 1) + (q.num : ℚ) / ((q.denPred : ℚ) + 1)
      rw [den_mul]
      have h1 := (den_pos p).ne'
      have h2 := (den_pos q).ne'
      push_cast
      rw [den_cast, den_cast, div_add_div _ _ h1 h2]
      congr 1
      ring

theorem phi_mul (x y : RatQ) : phi (qMul x y) = phi x * phi y := by
  induction x using Quot.ind with
  | _ p =>
    induction y using Quot.ind with
    | _ q =>
      change ((p.num * q.num : ℤ) : ℚ) /
        ((((p.denPred + 1) * (q.denPred + 1) - 1 : ℕ) : ℚ) + 1) =
        (p.num : ℚ) / ((p.denPred : ℚ) + 1) * ((q.num : ℚ) / ((q.denPred : ℚ) + 1))
      rw [den_mul]
      push_cast
      rw [div_mul_div_comm]

theorem phi_neg (x : RatQ) : phi (qNeg x) = - phi x := by
  have h := congrArg phi (ratKField.add_neg x)
  change phi (qAdd x (qNeg x)) = phi qZero at h
  rw [phi_add, phi_zero] at h
  linarith

theorem phi_ne {x : RatQ} (h : x ≠ qZero) : phi x ≠ 0 := fun e =>
  h (phi_inj (e.trans phi_zero.symm))

theorem phi_inv {x : RatQ} (hx : x ≠ qZero) : phi (qInv x) = (phi x)⁻¹ := by
  have h := congrArg phi (ratKField.mul_inv x hx)
  change phi (qMul x (qInv x)) = phi qOne at h
  rw [phi_mul, phi_one] at h
  exact eq_inv_of_mul_eq_one_right h

theorem phi_natpow (x : RatQ) (n : ℕ) : phi (qNatPow x n) = phi x ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact phi_one
  | succ n ih => rw [qNatPow, phi_mul, ih, pow_succ]

theorem phi_pow {x : RatQ} (hx : x ≠ qZero) (k : ℤ) : phi (qPow x k) = phi x ^ k := by
  cases k with
  | ofNat n =>
    change phi (qNatPow x n) = phi x ^ ((n : ℕ) : ℤ)
    rw [phi_natpow, zpow_natCast]
  | negSucc n =>
    change phi (qNatPow (qInv x) (n + 1)) = _
    rw [phi_natpow, phi_inv hx, zpow_negSucc, inv_pow]

theorem phi_surj (q : ℚ) : ∃ x, phi x = q := by
  refine ⟨Quot.mk qEquiv ⟨q.num, q.den - 1⟩, ?_⟩
  change (q.num : ℚ) / (((q.den - 1 : ℕ) : ℚ) + 1) = q
  have h : q.den - 1 + 1 = q.den := Nat.sub_add_cancel q.pos
  have h2 : (((q.den - 1 : ℕ) : ℚ) + 1) = q.den := by exact_mod_cast h
  rw [h2, Rat.num_div_den]

noncomputable def psi (q : ℚ) : RatQ := (phi_surj q).choose
theorem phi_psi (q : ℚ) : phi (psi q) = q := (phi_surj q).choose_spec

theorem phi_sum : ∀ {n : ℕ} (f : Fin n → RatQ), phi (finSum qZero qAdd f) = ∑ i, phi (f i)
  | 0, _ => by simpa [finSum] using phi_zero
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    simp only [finSum]
    rw [phi_add, phi_sum]
    rfl

/-! one dimensional representations -/

theorem irr1 {G : Grp} (R : GRep ratKField G RatQ) (hz : R.zero = qZero) (hs : R.smul = qMul) :
    IsIrreducible R := by
  refine ⟨⟨qOne, ?_⟩, fun S => ?_⟩
  · rw [hz]
    exact fun h => ratKField.zero_ne_one h.symm
  · by_cases h : ∀ x, S.mem x → x = R.zero
    · exact Or.inl h
    · right
      intro y
      have h' : ∃ x, S.mem x ∧ x ≠ qZero := by
        by_contra hn
        apply h
        intro x hx
        by_contra hx0
        exact hn ⟨x, hx, by rwa [hz] at hx0⟩
      obtain ⟨x, hx, hx0⟩ := h'
      have h2 := S.smul_mem (psi (phi y / phi x)) hx
      rw [hs] at h2
      have h3 : qMul (psi (phi y / phi x)) x = y := by
        apply phi_inj
        rw [phi_mul, phi_psi, div_mul_cancel₀ _ (phi_ne hx0)]
      rwa [h3] at h2

theorem schur1 {G : Grp} (R : GRep ratKField G RatQ) (hs : R.smul = qMul) : HasSchur R := by
  intro T
  refine ⟨T.fn qOne, fun x => ?_⟩
  have h := T.map_smul x qOne
  rw [hs] at h ⊢
  have h1 : qMul x qOne = x := phi_inj (by rw [phi_mul, phi_one, mul_one])
  rw [h1] at h
  rw [h]
  exact ratKField.mul_comm _ _

/-! finitely supported functions -/

def E (f : FinSupp2) (p : ℤ × ℤ) : ℚ := phi (fsEval f p)

theorem ev_cons (q : ℤ × ℤ) (v : RatQ) (t : List ((ℤ × ℤ) × RatQ)) (p : ℤ × ℤ) :
    phi (evalRaw ((q, v) :: t) p) = (if q = p then phi v else 0) + phi (evalRaw t p) := by
  simp only [evalRaw]
  split_ifs
  · rw [phi_add]
  · rw [zero_add]

theorem ev_app (l₁ l₂ : List ((ℤ × ℤ) × RatQ)) (p : ℤ × ℤ) :
    phi (evalRaw (l₁ ++ l₂) p) = phi (evalRaw l₁ p) + phi (evalRaw l₂ p) := by
  induction l₁ with
  | nil => simp [evalRaw, phi_zero]
  | cons hd tl ih =>
    obtain ⟨q, v⟩ := hd
    rw [List.cons_append, ev_cons, ev_cons, ih, add_assoc]

theorem ev_smul (c : RatQ) (l : List ((ℤ × ℤ) × RatQ)) (p : ℤ × ℤ) :
    phi (evalRaw (l.map (fun kv => (kv.1, qMul c kv.2))) p) = phi c * phi (evalRaw l p) := by
  induction l with
  | nil => simp [evalRaw, phi_zero]
  | cons hd tl ih =>
    obtain ⟨q, v⟩ := hd
    rw [List.map_cons, ev_cons, ev_cons, ih, phi_mul]
    split_ifs <;> ring

theorem ev_act (k : ℤ) (l : List ((ℤ × ℤ) × RatQ)) (p : ℤ × ℤ) :
    phi (evalRaw (l.map (fun kv => ((kv.1.1 + k, kv.1.2 + k), kv.2))) p) =
      phi (evalRaw l (p.1 - k, p.2 - k)) := by
  induction l with
  | nil => simp [evalRaw]
  | cons hd tl ih =>
    obtain ⟨⟨x, y⟩, v⟩ := hd
    obtain ⟨a, b⟩ := p
    rw [List.map_cons, ev_cons, ev_cons, ih]
    congr 1
    apply if_congr _ rfl rfl
    simp only [Prod.mk.injEq]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega

theorem E_add (f g : FinSupp2) (p : ℤ × ℤ) : E (fsAdd f g) p = E f p + E g p := by
  induction f using Quot.ind with
  | _ a =>
    induction g using Quot.ind with
    | _ b => exact ev_app a b p

theorem E_smul (c : RatQ) (f : FinSupp2) (p : ℤ × ℤ) : E (fsSmul c f) p = phi c * E f p := by
  induction f using Quot.ind with
  | _ a => exact ev_smul c a p

theorem E_act (k : ℤ) (f : FinSupp2) (p : ℤ × ℤ) : E (fsAct k f) p = E f (p.1 - k, p.2 - k) := by
  induction f using Quot.ind with
  | _ a => exact ev_act k a p

theorem E_ext {f g : FinSupp2} (h : ∀ p, E f p = E g p) : f = g := by
  induction f using Quot.ind with
  | _ a =>
    induction g using Quot.ind with
    | _ b => exact Quot.sound (fun p => phi_inj (h p))

theorem E_fin (f : FinSupp2) : (Function.support (E f)).Finite := by
  induction f using Quot.ind with
  | _ l =>
    induction l with
    | nil =>
      refine (Set.finite_empty (α := ℤ × ℤ)).subset ?_
      intro p hp
      exact absurd phi_zero hp
    | cons hd tl ih =>
      obtain ⟨q, v⟩ := hd
      refine ((Set.finite_singleton q).union ih).subset ?_
      intro p hp
      by_cases h : q = p
      · left; exact h.symm
      · right
        intro h0
        apply hp
        change phi (evalRaw ((q, v) :: tl) p) = 0
        rw [ev_cons, if_neg h, zero_add]
        exact h0

theorem fin_of {f : FinSupp2} {g : ℤ × ℤ → ℚ} (h : ∀ p, E f p = 0 → g p = 0) :
    (Function.support g).Finite :=
  (E_fin f).subset (fun p hp h0 => hp (h p h0))

/-! norm -/

theorem box_eq (f : FinSupp2) (B : ℕ)
    (h : VanishesOutside (fun p => qMul (fsEval f p) (fsEval f p)) B) :
    phi (boxSum (fun p => qMul (fsEval f p) (fsEval f p)) B) = ∑ᶠ p, E f p ^ 2 := by
  have hinj : Function.Injective (fun x : Fin (2 * B + 1) × Fin (2 * B + 1) =>
      (((x.1.1 : ℤ) - B, (x.2.1 : ℤ) - B) : ℤ × ℤ)) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ hh
    simp only [Prod.mk.injEq] at hh
    have h1 : a = c := Fin.ext (by omega)
    have h2 : b = d := Fin.ext (by omega)
    rw [h1, h2]
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.map ⟨_, hinj⟩) _ ?_, Finset.sum_map,
    Fintype.sum_prod_type]
  · unfold boxSum
    rw [phi_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [phi_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [phi_mul, sq]
    rfl
  · rintro ⟨x, y⟩ hp
    have hb : ¬ (B < x.natAbs ∨ B < y.natAbs) := by
      intro hb
      apply hp
      have h1 := congrArg phi (h (x, y) hb)
      simp only [phi_mul, phi_zero] at h1
      change E f (x, y) ^ 2 = 0
      rw [sq]
      exact h1
    simp only [Finset.coe_map, Function.Embedding.coeFn_mk, Finset.coe_univ, Set.image_univ,
      Set.mem_range, Prod.exists, Prod.mk.injEq]
    exact ⟨⟨(x + B).toNat, by omega⟩, ⟨(y + B).toNat, by omega⟩, by dsimp only; omega,
      by dsimp only; omega⟩

theorem box_ex (f : FinSupp2) :
    ∃ B, VanishesOutside (fun p => qMul (fsEval f p) (fsEval f p)) B := by
  refine ⟨(E_fin f).toFinset.sup (fun p => max p.1.natAbs p.2.natAbs), fun p hp => ?_⟩
  apply phi_inj
  rw [phi_mul, phi_zero]
  change E f p * E f p = 0
  by_contra h
  have hm : p ∈ (E_fin f).toFinset := by
    rw [Set.Finite.mem_toFinset]
    intro h0
    exact h (by rw [h0, zero_mul])
  have := Finset.le_sup (f := fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs) hm
  have h1 := le_trans (le_max_left _ _) this
  have h2 := le_trans (le_max_right _ _) this
  rcases hp with hp | hp
  · exact absurd h1 (not_le.2 hp)
  · exact absurd h2 (not_le.2 hp)

theorem norm_iff (f : FinSupp2) (s : RatQ) : IsNormSq f s ↔ phi s = ∑ᶠ p, E f p ^ 2 := by
  constructor
  · rintro ⟨B, h1, rfl⟩
    exact box_eq f B h1
  · intro h
    obtain ⟨B, hB⟩ := box_ex f
    exact ⟨B, hB, phi_inj (h.trans (box_eq f B hB).symm)⟩

def sh (k : ℤ) : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1 - k, p.2 - k)
  invFun p := (p.1 + k, p.2 + k)
  left_inv p := by simp
  right_inv p := by simp

theorem norm_act (k : ℤ) (f : FinSupp2) (s : RatQ) (h : IsNormSq f s) :
    IsNormSq (fsAct k f) s := by
  rw [norm_iff] at h ⊢
  rw [h, ← finsum_comp_equiv (sh k)]
  apply finsum_congr
  intro p
  rw [E_act]
  rfl

/-! the unbounded intertwiner -/

theorem ex_T (lam : RatQ) (hlam : lam ≠ qZero) :
    ∃ T : Intertwiner finSupp2Rep (charRep lam hlam), ∃ f : FinSupp2, T.fn f ≠ qZero := by
  have hl := phi_ne hlam
  refine ⟨⟨fun f => psi (∑ᶠ p : ℤ × ℤ, phi lam ^ p.1 * E f p), ?_, ?_, ?_⟩,
    Quot.mk _ [((0, 0), qOne)], ?_⟩
  · intro x y
    apply phi_inj
    change phi (psi (∑ᶠ p : ℤ × ℤ, phi lam ^ p.1 * E (fsAdd x y) p)) = phi (qAdd _ _)
    rw [phi_add, phi_psi, phi_psi, phi_psi, ← finsum_add_distrib]
    · apply finsum_congr
      intro p
      rw [E_add]; ring
    · exact fin_of (f := x) (fun p h => by rw [h, mul_zero])
    · exact fin_of (f := y) (fun p h => by rw [h, mul_zero])
  · intro c x
    apply phi_inj
    change phi (psi (∑ᶠ p : ℤ × ℤ, phi lam ^ p.1 * E (fsSmul c x) p)) = phi (qMul _ _)
    rw [phi_mul, phi_psi, phi_psi, mul_finsum]
    · apply finsum_congr
      intro p
      rw [E_smul]; ring
  · intro k x
    change ℤ at k
    apply phi_inj
    change phi (psi (∑ᶠ p : ℤ × ℤ, phi lam ^ p.1 * E (fsAct k x) p)) = phi (qMul (qPow lam k) _)
    rw [phi_mul, phi_psi, phi_psi, phi_pow hlam, mul_finsum,
      ← finsum_comp_equiv (sh k) (f := fun p : ℤ × ℤ => phi lam ^ k * (phi lam ^ p.1 * E x p))]
    · apply finsum_congr
      intro p
      rw [E_act]
      change _ = phi lam ^ k * (phi lam ^ (p.1 - k) * E x (p.1 - k, p.2 - k))
      rw [← mul_assoc, ← zpow_add₀ hl]
      congr 2
      ring
  · intro h
    have h1 := congrArg phi h
    dsimp only at h1
    rw [phi_psi, phi_zero, finsum_eq_single _ ((0, 0) : ℤ × ℤ)] at h1
    · change phi lam ^ (0 : ℤ) * phi (evalRaw [((0, 0), qOne)] (0, 0)) = 0 at h1
      rw [ev_cons] at h1
      simp [evalRaw, phi_zero, phi_one] at h1
    · intro p hp
      change _ * phi (evalRaw [((0, 0), qOne)] p) = 0
      rw [ev_cons, if_neg (Ne.symm hp)]
      simp [evalRaw, phi_zero]

/-! boundedness -/

def dl (p : ℤ × ℤ) : FinSupp2 := Quot.mk _ [(p, qOne)]

theorem E_dl (p q : ℤ × ℤ) : E (dl p) q = if p = q then 1 else 0 := by
  change phi (evalRaw [(p, qOne)] q) = _
  rw [ev_cons, phi_one]
  simp [evalRaw, phi_zero]

/-- test vectors -/
noncomputable def tv (mu : ℚ) (e : ℤ) (p : ℤ × ℤ) : ℕ → FinSupp2
  | 0 => Quot.mk _ []
  | n + 1 => fsAdd (tv mu e p n) (fsSmul (psi (mu ^ n)) (fsAct (e * n) (dl p)))

theorem E_tv_succ (mu : ℚ) (e : ℤ) (p : ℤ × ℤ) (n : ℕ) (q : ℤ × ℤ) :
    E (tv mu e p (n + 1)) q = E (tv mu e p n) q +
      (if q = (p.1 + e * n, p.2 + e * n) then mu ^ n else 0) := by
  rw [tv, E_add, E_smul, E_act, E_dl, phi_psi]
  congr 1
  rw [mul_ite, mul_one, mul_zero]
  apply if_congr _ rfl rfl
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  simp only [Prod.mk.injEq]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem E_tv_supp (mu : ℚ) (e : ℤ) (he : e ≠ 0) (p : ℤ × ℤ) (n m : ℕ) (h : n ≤ m) :
    E (tv mu e p n) (p.1 + e * m, p.2 + e * m) = 0 := by
  induction n with
  | zero => exact phi_zero
  | succ n ih =>
    rw [E_tv_succ, ih (by omega), if_neg, add_zero]
    intro hh
    have h1 := congrArg Prod.fst hh
    dsimp only at h1
    have h2 : e * (m : ℤ) = e * n := by linarith
    have h3 := mul_left_cancel₀ he h2
    omega

theorem norm_tv (mu : ℚ) (e : ℤ) (he : e ≠ 0) (p : ℤ × ℤ) (n : ℕ) :
    ∑ᶠ q, E (tv mu e p n) q ^ 2 = ∑ k ∈ Finset.range n, (mu ^ k) ^ 2 := by
  induction n with
  | zero =>
    rw [Finset.sum_range_zero]
    apply finsum_eq_zero_of_forall_eq_zero
    intro q
    have : E (tv mu e p 0) q = 0 := phi_zero
    rw [this]; norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : ∑ᶠ q : ℤ × ℤ, (if q = (p.1 + e * n, p.2 + e * n) then (mu ^ n) ^ 2 else 0)
        = (mu ^ n) ^ 2 := by
      rw [finsum_eq_single _ (p.1 + e * (n : ℤ), p.2 + e * (n : ℤ)) (fun q hq => if_neg hq), if_pos rfl]
    rw [← h1, ← finsum_add_distrib]
    · apply finsum_congr
      intro q
      rw [E_tv_succ]
      by_cases hq : q = (p.1 + e * n, p.2 + e * n)
      · rw [if_pos hq, if_pos hq, hq, E_tv_supp mu e he p n n le_rfl]
        ring
      · rw [if_neg hq, if_neg hq]
        ring
    · exact fin_of (f := tv mu e p n) (fun q h => by rw [h]; norm_num)
    · refine (Set.finite_singleton (p.1 + e * (n : ℤ), p.2 + e * (n : ℤ))).subset ?_
      intro q hq
      by_contra h
      exact hq (if_neg h)

theorem S_add {lam : RatQ} {hlam : lam ≠ qZero} (S : Intertwiner finSupp2Rep (charRep lam hlam))
    (x y : FinSupp2) : S.fn (fsAdd x y) = qAdd (S.fn x) (S.fn y) := S.map_add x y

theorem S_smul {lam : RatQ} {hlam : lam ≠ qZero} (S : Intertwiner finSupp2Rep (charRep lam hlam))
    (c : RatQ) (x : FinSupp2) : S.fn (fsSmul c x) = qMul c (S.fn x) := S.map_smul c x

theorem S_act {lam : RatQ} {hlam : lam ≠ qZero} (S : Intertwiner finSupp2Rep (charRep lam hlam))
    (k : ℤ) (x : FinSupp2) : S.fn (fsAct k x) = qMul (qPow lam k) (S.fn x) := S.map_act k x

def mkf (l : List ((ℤ × ℤ) × RatQ)) : FinSupp2 := Quot.mk _ l

theorem mkf_cons (q : ℤ × ℤ) (v : RatQ) (tl : List ((ℤ × ℤ) × RatQ)) :
    mkf ((q, v) :: tl) = fsAdd (fsSmul v (dl q)) (mkf tl) := by
  apply E_ext
  intro p
  rw [E_add, E_smul, E_dl]
  change phi (evalRaw ((q, v) :: tl) p) = _ + phi (evalRaw tl p)
  rw [ev_cons]
  simp

theorem S_tv (lam : RatQ) (hlam : lam ≠ qZero) (S : Intertwiner finSupp2Rep (charRep lam hlam))
    (e : ℤ) (p : ℤ × ℤ) (n : ℕ) :
    phi (S.fn (tv (phi lam ^ e) e p n)) =
      (∑ k ∈ Finset.range n, ((phi lam ^ e) ^ k) ^ 2) * phi (S.fn (dl p)) := by
  induction n with
  | zero =>
    rw [Finset.sum_range_zero, zero_mul, ← phi_zero]
    exact congrArg phi (map_zero' S)
  | succ n ih =>
    rw [tv, S_add, S_smul, S_act, phi_add, phi_mul, phi_mul, phi_psi, phi_pow hlam, ih, Finset.sum_range_succ,
      zpow_mul, zpow_natCast]
    ring

theorem S_dl (lam : RatQ) (hlam : lam ≠ qZero) (S : Intertwiner finSupp2Rep (charRep lam hlam))
    (hS : IsL2Bounded S) (p : ℤ × ℤ) : phi (S.fn (dl p)) = 0 := by
  obtain ⟨C, hC⟩ := hS
  have hl := phi_ne hlam
  obtain ⟨e, he, hmu⟩ : ∃ e : ℤ, e ≠ 0 ∧ 1 ≤ (phi lam ^ e) ^ 2 := by
    by_cases h : 1 ≤ phi lam ^ 2
    · exact ⟨1, one_ne_zero, by rwa [zpow_one]⟩
    · refine ⟨-1, by norm_num, ?_⟩
      rw [zpow_neg_one, inv_pow]
      exact (one_le_inv₀ (by positivity)).2 (le_of_lt (not_le.1 h))
  set a := phi (S.fn (dl p)) with ha
  by_contra hne
  have hapos : 0 < a ^ 2 := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (phi C / a ^ 2)
  have hb := hC (tv (phi lam ^ e) e p (n + 1))
    (psi (∑ k ∈ Finset.range (n + 1), ((phi lam ^ e) ^ k) ^ 2))
    ((norm_iff _ _).2 (by rw [phi_psi, norm_tv _ e he]))
  rw [phi_le, phi_mul, phi_mul, phi_psi, S_tv, ← ha] at hb
  have hsN : ((n + 1 : ℕ) : ℚ) ≤ ∑ k ∈ Finset.range (n + 1), ((phi lam ^ e) ^ k) ^ 2 := by
    have : ∑ k ∈ Finset.range (n + 1), (1 : ℚ) ≤
        ∑ k ∈ Finset.range (n + 1), ((phi lam ^ e) ^ k) ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      rw [← pow_mul, mul_comm, pow_mul]
      exact one_le_pow₀ hmu
    simpa using this
  generalize ∑ k ∈ Finset.range (n + 1), ((phi lam ^ e) ^ k) ^ 2 = s at hb hsN
  push_cast at hsN
  have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
  have hspos : 0 < s := by linarith
  have h1 : s * a ^ 2 ≤ phi C := by
    by_contra h
    have := mul_lt_mul_of_pos_right (not_le.1 h) hspos
    nlinarith
  have h2 : phi C < n * a ^ 2 := (div_lt_iff₀ hapos).1 hn
  nlinarith

theorem S_zero (lam : RatQ) (hlam : lam ≠ qZero) (S : Intertwiner finSupp2Rep (charRep lam hlam))
    (hS : IsL2Bounded S) (f : FinSupp2) : S.fn f = qZero := by
  induction f using Quot.ind with
  | _ l =>
    induction l with
    | nil => exact map_zero' S
    | cons hd tl ih =>
      obtain ⟨q, v⟩ := hd
      change S.fn (mkf tl) = qZero at ih
      change S.fn (mkf ((q, v) :: tl)) = qZero
      rw [mkf_cons, S_add, S_smul, ih]
      apply phi_inj
      rw [phi_add, phi_mul, S_dl lam hlam S hS, phi_zero]
      ring

/-! the group with two elements -/

theorem no_iso : ¬ ∃ Φ : Intertwiner z2TrivRep z2SignRep, IsBijective Φ.fn := by
  rintro ⟨T, hT⟩
  have h : ∀ x, phi (T.fn x) = 0 := by
    intro x
    have h1 := congrArg phi (T.map_act true x)
    change phi (T.fn x) = phi (qNeg (T.fn x)) at h1
    rw [phi_neg] at h1
    linarith
  exact ratKField.zero_ne_one (hT.1 qZero qOne (phi_inj ((h _).trans (h _).symm)))

noncomputable def i0 : Intertwiner z2TrivRep z2RegRep where
  fn v := (v, v)
  map_add _ _ := rfl
  map_smul _ _ := rfl
  map_act g x := by
    change Bool at g
    cases g <;> rfl

noncomputable def i1 : Intertwiner z2SignRep z2RegRep where
  fn v := (v, qNeg v)
  map_add x y := Prod.ext rfl (phi_inj (by
    change phi (qNeg (qAdd x y)) = phi (qAdd (qNeg x) (qNeg y))
    simp only [phi_neg, phi_add]; ring))
  map_smul c x := Prod.ext rfl (phi_inj (by
    change phi (qNeg (qMul c x)) = phi (qMul c (qNeg x))
    simp only [phi_neg, phi_mul]; ring))
  map_act g x := by
    change Bool at g
    cases g
    · rfl
    · refine Prod.ext rfl (phi_inj ?_)
      change phi (qNeg (qNeg x)) = phi x
      simp only [phi_neg]; ring

noncomputable def p0 : Intertwiner z2RegRep z2TrivRep where
  fn x := psi ((phi x.1 + phi x.2) / 2)
  map_add x y := phi_inj (by
    change phi (psi ((phi (qAdd x.1 y.1) + phi (qAdd x.2 y.2)) / 2)) = phi (qAdd _ _)
    simp only [phi_psi, phi_add]; ring)
  map_smul c x := phi_inj (by
    change phi (psi ((phi (qMul c x.1) + phi (qMul c x.2)) / 2)) = phi (qMul _ _)
    simp only [phi_psi, phi_mul]; ring)
  map_act g x := by
    change Bool at g
    cases g
    · rfl
    · apply phi_inj
      change phi (psi ((phi x.2 + phi x.1) / 2)) = phi (psi ((phi x.1 + phi x.2) / 2))
      rw [add_comm]

noncomputable def p1 : Intertwiner z2RegRep z2SignRep where
  fn x := psi ((phi x.1 - phi x.2) / 2)
  map_add x y := phi_inj (by
    change phi (psi ((phi (qAdd x.1 y.1) - phi (qAdd x.2 y.2)) / 2)) = phi (qAdd _ _)
    simp only [phi_psi, phi_add]; ring)
  map_smul c x := phi_inj (by
    change phi (psi ((phi (qMul c x.1) - phi (qMul c x.2)) / 2)) = phi (qMul _ _)
    simp only [phi_psi, phi_mul]; ring)
  map_act g x := by
    change Bool at g
    cases g
    · rfl
    · apply phi_inj
      change phi (psi ((phi x.2 - phi x.1) / 2)) = phi (qNeg (psi ((phi x.1 - phi x.2) / 2)))
      simp only [phi_psi, phi_neg]; ring

noncomputable def inc : ∀ k : Fin 2, Intertwiner (z2Summands k) z2RegRep
  | ⟨0, _⟩ => i0
  | ⟨1, _⟩ => i1

noncomputable def prj : ∀ k : Fin 2, Intertwiner z2RegRep (z2Summands k)
  | ⟨0, _⟩ => p0
  | ⟨1, _⟩ => p1

noncomputable def dec : DirectSumDecomp z2RegRep 2 (fun _ => RatQ) z2Summands where
  incl := inc
  proj := prj
  proj_incl_self k v := by
    apply phi_inj
    match k with
    | ⟨0, _⟩ =>
      change phi (psi ((phi v + phi v) / 2)) = phi v
      rw [phi_psi]; ring
    | ⟨1, _⟩ =>
      change phi (psi ((phi v - phi (qNeg v)) / 2)) = phi v
      rw [phi_psi, phi_neg]; ring
  proj_incl_ne {j k} hjk v := by
    apply phi_inj
    match j, k, hjk with
    | ⟨0, _⟩, ⟨0, _⟩, h => exact absurd rfl h
    | ⟨1, _⟩, ⟨1, _⟩, h => exact absurd rfl h
    | ⟨0, _⟩, ⟨1, _⟩, _ =>
      change phi (psi ((phi v + phi (qNeg v)) / 2)) = phi qZero
      rw [phi_psi, phi_neg, phi_zero]; ring
    | ⟨1, _⟩, ⟨0, _⟩, _ =>
      change phi (psi ((phi v - phi v) / 2)) = phi qZero
      rw [phi_psi, phi_zero]; ring
  sum_incl_proj w := by
    refine Prod.ext (phi_inj ?_) (phi_inj ?_)
    · change phi (qAdd (qAdd qZero (psi ((phi w.1 + phi w.2) / 2)))
        (psi ((phi w.1 - phi w.2) / 2))) = phi w.1
      simp only [phi_add, phi_psi, phi_zero]; ring
    · change phi (qAdd (qAdd qZero (psi ((phi w.1 + phi w.2) / 2)))
        (qNeg (psi ((phi w.1 - phi w.2) / 2)))) = phi w.2
      simp only [phi_add, phi_psi, phi_zero, phi_neg]; ring

end P219

theorem OMA.solution : type_of% @OMA.S_mo_219270.main := by
  refine ⟨?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro K F G M N R₁ R₂ h1 h2 T hT
    exact P219.schur h1 h2 T hT
  · intro K F G W RW m V RV D hV M RM hM T hT
    exact P219.part1b RW m V RV D hV RM hM T hT
  · intro K F G W RW m V RV D hV M RM hM hS k₀ ψ hk T
    exact P219.part1c RW m V RV D hV RM hM hS k₀ ψ hk T
  · intro k f s h
    exact P219.norm_act k f s h
  · intro f
    obtain ⟨B, hB⟩ := P219.box_ex f
    exact ⟨_, B, hB, rfl⟩
  · intro lam hlam
    exact ⟨P219.irr1 _ rfl rfl, P219.schur1 _ rfl, P219.ex_T lam hlam, P219.S_zero lam hlam⟩
  · exact ⟨P219.irr1 _ rfl rfl, P219.schur1 _ rfl, P219.irr1 _ rfl rfl, P219.schur1 _ rfl,
      P219.no_iso, ⟨P219.dec⟩⟩
