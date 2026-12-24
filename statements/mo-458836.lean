import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_458836

/-- A field of characteristic zero. -/
structure FieldCharZero where
  α : Type
  zero : α
  one : α
  add : α → α → α
  neg : α → α
  mul : α → α → α
  inv : α → α
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  char_zero : ∀ n : Nat, n ≠ 0 → Nat.rec zero (fun _ acc => add acc one) n ≠ zero

def FieldCharZero.ofNat (F : FieldCharZero) (n : Nat) : F.α :=
  Nat.rec F.zero (fun _ acc => F.add acc F.one) n

def FieldCharZero.sub (F : FieldCharZero) (a b : F.α) : F.α :=
  F.add a (F.neg b)

def FieldCharZero.finSum (F : FieldCharZero) : Nat → (Nat → F.α) → F.α
  | 0, _ => F.zero
  | n + 1, f => F.add (F.finSum n f) (f n)

/-- Univariate polynomials F[s] represented as finitely supported coefficient sequences. -/
structure Poly (F : FieldCharZero) where
  coeff : Nat → F.α
  support : ∃ N, ∀ n ≥ N, coeff n = F.zero

def Poly.zero (F : FieldCharZero) : Poly F :=
  ⟨fun _ => F.zero, ⟨0, fun _ _ => rfl⟩⟩

def Poly.const (F : FieldCharZero) (c : F.α) : Poly F :=
  ⟨fun n => match n with | 0 => c | _ + 1 => F.zero,
   ⟨1, fun n hn => by cases n with | zero => omega | succ _ => rfl⟩⟩

def Poly.one (F : FieldCharZero) : Poly F := Poly.const F F.one

def Poly.varS (F : FieldCharZero) : Poly F :=
  ⟨fun n => match n with | 1 => F.one | _ => F.zero,
   ⟨2, fun n hn => by cases n with | zero => omega | succ k => cases k with | zero => omega | succ _ => rfl⟩⟩

def Poly.add {F : FieldCharZero} (p q : Poly F) : Poly F :=
  ⟨fun n => F.add (p.coeff n) (q.coeff n), by
    obtain ⟨N₁, h₁⟩ := p.support
    obtain ⟨N₂, h₂⟩ := q.support
    exact ⟨max N₁ N₂, fun n hn => by
      rw [h₁ n (Nat.le_trans (Nat.le_max_left _ _) hn),
          h₂ n (Nat.le_trans (Nat.le_max_right _ _) hn), F.zero_add]⟩⟩

def Poly.neg {F : FieldCharZero} (p : Poly F) : Poly F :=
  ⟨fun n => F.neg (p.coeff n), by
    obtain ⟨N, h⟩ := p.support
    exact ⟨N, fun n hn => by
      rw [h n hn]
      have h0 : F.add F.zero (F.neg F.zero) = F.zero := F.add_neg F.zero
      rw [F.zero_add] at h0; exact h0⟩⟩

def Poly.sub {F : FieldCharZero} (p q : Poly F) : Poly F := Poly.add p (Poly.neg q)

def Poly.mul {F : FieldCharZero} (p q : Poly F) : Poly F :=
  ⟨fun n => F.finSum (n + 1) (fun i => F.mul (p.coeff i) (q.coeff (n - i))), by
    obtain ⟨N₁, h₁⟩ := p.support
    obtain ⟨N₂, h₂⟩ := q.support
    refine ⟨N₁ + N₂, fun n hn => ?_⟩
    have hsum : ∀ k, (∀ i < k, F.mul (p.coeff i) (q.coeff (n - i)) = F.zero) →
        F.finSum k (fun i => F.mul (p.coeff i) (q.coeff (n - i))) = F.zero := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        show F.add (F.finSum k _) (F.mul (p.coeff k) (q.coeff (n - k))) = F.zero
        rw [ih (fun i hi => hk i (Nat.lt_succ_of_lt hi)), hk k (Nat.lt_succ_self k), F.zero_add]
    apply hsum
    intro i _
    have hmul0 : ∀ x, F.mul F.zero x = F.zero := fun x => by
      have h1 := F.left_distrib x F.zero F.zero
      rw [F.zero_add] at h1
      have h2 := congrArg (fun t => F.add t (F.neg (F.mul x F.zero))) h1
      rw [F.add_assoc, F.add_neg, F.add_comm (F.mul x F.zero) F.zero, F.zero_add] at h2
      rw [F.mul_comm]; exact h2.symm
    by_cases hi : i ≥ N₁
    · rw [h₁ i hi, hmul0]
    · rw [h₂ (n - i) (by omega), F.mul_comm, hmul0]⟩

def Poly.deriv {F : FieldCharZero} (p : Poly F) : Poly F :=
  ⟨fun n => F.mul (F.ofNat (n + 1)) (p.coeff (n + 1)), by
    obtain ⟨N, h⟩ := p.support
    refine ⟨N, fun n hn => ?_⟩
    rw [h (n + 1) (by omega)]
    have h1 := F.left_distrib (F.ofNat (n + 1)) F.zero F.zero
    rw [F.zero_add] at h1
    have h2 := congrArg (fun t => F.add t (F.neg (F.mul (F.ofNat (n + 1)) F.zero))) h1
    rw [F.add_assoc, F.add_neg, F.add_comm _ F.zero, F.zero_add] at h2
    exact h2.symm⟩

/-- Rational functions F(s) = Frac(F[s]). -/
structure RatF (F : FieldCharZero) where
  num : Poly F
  den : Poly F
  den_ne : den ≠ Poly.zero F

def RatF.Eq {F : FieldCharZero} (x y : RatF F) : Prop :=
  Poly.mul x.num y.den = Poly.mul y.num x.den

def RatF.ofPoly {F : FieldCharZero} (p : Poly F) : RatF F :=
  ⟨p, Poly.one F, fun h => F.zero_ne_one (congrArg (fun r => r.coeff 0) h).symm⟩

def RatF.zero (F : FieldCharZero) : RatF F := RatF.ofPoly (Poly.zero F)
def RatF.one (F : FieldCharZero) : RatF F := RatF.ofPoly (Poly.one F)
def RatF.const (F : FieldCharZero) (c : F.α) : RatF F := RatF.ofPoly (Poly.const F c)
def RatF.varS (F : FieldCharZero) : RatF F := RatF.ofPoly (Poly.varS F)

def RatF.add {F : FieldCharZero} (x y : RatF F) : RatF F :=
  ⟨Poly.add (Poly.mul x.num y.den) (Poly.mul y.num x.den), Poly.mul x.den y.den, by
    intro h
    have hne : ∀ (p q : Poly F), p ≠ Poly.zero F → q ≠ Poly.zero F → Poly.mul p q ≠ Poly.zero F := by
      intro p q hp hq hpq
      have hdeg : ∀ (r : Poly F), r ≠ Poly.zero F → ∃ d, r.coeff d ≠ F.zero ∧ ∀ n > d, r.coeff n = F.zero := by
        intro r hr
        obtain ⟨N, hN⟩ := r.support
        suffices ∀ k, (∀ n ≥ k, r.coeff n = F.zero) → ∃ d, r.coeff d ≠ F.zero ∧ ∀ n > d, r.coeff n = F.zero from this N hN
        intro k
        induction k with
        | zero =>
          intro h0; exfalso; apply hr; cases r with | mk rc rs =>
          congr; funext n; exact h0 n (Nat.zero_le n)
        | succ k ih =>
          intro hk
          by_cases hck : r.coeff k = F.zero
          · exact ih (fun n hn => if hnk : n = k then hnk ▸ hck else hk n (by omega))
          · exact ⟨k, hck, fun n hn => hk n hn⟩
      obtain ⟨dp, hdp, hdp_gt⟩ := hdeg p hp
      obtain ⟨dq, hdq, hdq_gt⟩ := hdeg q hq
      have hmul0l : ∀ a, F.mul F.zero a = F.zero := fun a => by
        have h1 := F.left_distrib a F.zero F.zero; rw [F.zero_add] at h1
        have h2 := congrArg (fun t => F.add t (F.neg (F.mul a F.zero))) h1
        rw [F.add_assoc, F.add_neg, F.add_comm _ F.zero, F.zero_add] at h2
        rw [F.mul_comm]; exact h2.symm
      have hsum_single : ∀ k (f : Nat → F.α) (j : Nat), j < k → (∀ i < k, i ≠ j → f i = F.zero) →
          F.finSum k f = f j := by
        intro k f j hj hf
        induction k with
        | zero => omega
        | succ k ih =>
          show F.add (F.finSum k f) (f k) = f j
          by_cases hjk : j = k
          · subst hjk
            have hz : F.finSum j f = F.zero := by
              clear hj ih
              induction j with
              | zero => rfl
              | succ m ihm =>
                show F.add (F.finSum m f) (f m) = F.zero
                rw [ihm (fun i hi _ => hf i (by omega) (by omega)), hf m (by omega) (by omega), F.zero_add]
            rw [hz, F.zero_add]
          · rw [ih (by omega) (fun i hi hne => hf i (Nat.lt_succ_of_lt hi) hne),
                hf k (Nat.lt_succ_self k) (Ne.symm hjk), F.add_comm, F.zero_add]
      have hcoeff : (Poly.mul p q).coeff (dp + dq) = F.mul (p.coeff dp) (q.coeff dq) := by
        have hs := hsum_single (dp + dq + 1) (fun i => F.mul (p.coeff i) (q.coeff (dp + dq - i))) dp (by omega)
          (fun i hi hne => by
            by_cases hlt : i < dp
            · rw [hdq_gt (dp + dq - i) (by omega), F.mul_comm, hmul0l]
            · rw [hdp_gt i (by omega), hmul0l])
        simpa [Poly.mul, Nat.add_sub_cancel_left] using hs
      have hzero : (Poly.mul p q).coeff (dp + dq) = F.zero := congrArg (fun r => r.coeff (dp + dq)) hpq
      rw [hcoeff] at hzero
      have h1 := congrArg (fun t => F.mul t (F.inv (q.coeff dq))) hzero
      rw [F.mul_assoc, F.mul_inv _ hdq, F.mul_comm (p.coeff dp) F.one, F.one_mul, hmul0l] at h1
      exact hdp h1
    exact hne x.den y.den x.den_ne y.den_ne h⟩

def RatF.neg {F : FieldCharZero} (x : RatF F) : RatF F := ⟨Poly.neg x.num, x.den, x.den_ne⟩
def RatF.sub {F : FieldCharZero} (x y : RatF F) : RatF F := RatF.add x (RatF.neg y)

def RatF.mul {F : FieldCharZero} (x y : RatF F) : RatF F :=
  ⟨Poly.mul x.num y.num, Poly.mul x.den y.den, (RatF.add x y).den_ne⟩

def RatF.deriv {F : FieldCharZero} (x : RatF F) : RatF F :=
  ⟨Poly.sub (Poly.mul (Poly.deriv x.num) x.den) (Poly.mul x.num (Poly.deriv x.den)),
   Poly.mul x.den x.den, (RatF.add x x).den_ne⟩

/-- The Jacobian elliptic differential algebra K = F(s)[c, d] / (c^2 = 1 - s^2, d^2 = 1 - m s^2),
represented in the F(s)-basis (1, c, d, c d). -/
structure EllAlg (F : FieldCharZero) (m : F.α) where
  f0 : RatF F
  f1 : RatF F
  f2 : RatF F
  f3 : RatF F

def EllAlg.Eq {F : FieldCharZero} {m : F.α} (x y : EllAlg F m) : Prop :=
  RatF.Eq x.f0 y.f0 ∧ RatF.Eq x.f1 y.f1 ∧ RatF.Eq x.f2 y.f2 ∧ RatF.Eq x.f3 y.f3

def polyOneSubS2 (F : FieldCharZero) : Poly F :=
  Poly.sub (Poly.one F) (Poly.mul (Poly.varS F) (Poly.varS F))

def polyOneSubMS2 (F : FieldCharZero) (m : F.α) : Poly F :=
  Poly.sub (Poly.one F) (Poly.mul (Poly.const F m) (Poly.mul (Poly.varS F) (Poly.varS F)))

def EllAlg.zero (F : FieldCharZero) (m : F.α) : EllAlg F m :=
  ⟨RatF.zero F, RatF.zero F, RatF.zero F, RatF.zero F⟩

def EllAlg.one (F : FieldCharZero) (m : F.α) : EllAlg F m :=
  ⟨RatF.one F, RatF.zero F, RatF.zero F, RatF.zero F⟩

def EllAlg.const (F : FieldCharZero) (m : F.α) (c : F.α) : EllAlg F m :=
  ⟨RatF.const F c, RatF.zero F, RatF.zero F, RatF.zero F⟩

def EllAlg.sn (F : FieldCharZero) (m : F.α) : EllAlg F m :=
  ⟨RatF.varS F, RatF.zero F, RatF.zero F, RatF.zero F⟩

def EllAlg.cn (F : FieldCharZero) (m : F.α) : EllAlg F m :=
  ⟨RatF.zero F, RatF.one F, RatF.zero F, RatF.zero F⟩

def EllAlg.dn (F : FieldCharZero) (m : F.α) : EllAlg F m :=
  ⟨RatF.zero F, RatF.zero F, RatF.one F, RatF.zero F⟩

def EllAlg.add {F : FieldCharZero} {m : F.α} (x y : EllAlg F m) : EllAlg F m :=
  ⟨RatF.add x.f0 y.f0, RatF.add x.f1 y.f1, RatF.add x.f2 y.f2, RatF.add x.f3 y.f3⟩

def EllAlg.neg {F : FieldCharZero} {m : F.α} (x : EllAlg F m) : EllAlg F m :=
  ⟨RatF.neg x.f0, RatF.neg x.f1, RatF.neg x.f2, RatF.neg x.f3⟩

def EllAlg.mul {F : FieldCharZero} {m : F.α} (x y : EllAlg F m) : EllAlg F m :=
  let P := RatF.ofPoly (polyOneSubS2 F)
  let Q := RatF.ofPoly (polyOneSubMS2 F m)
  let PQ := RatF.mul P Q
  ⟨RatF.add (RatF.add (RatF.mul x.f0 y.f0) (RatF.mul P (RatF.mul x.f1 y.f1)))
            (RatF.add (RatF.mul Q (RatF.mul x.f2 y.f2)) (RatF.mul PQ (RatF.mul x.f3 y.f3))),
   RatF.add (RatF.add (RatF.mul x.f0 y.f1) (RatF.mul x.f1 y.f0))
            (RatF.mul Q (RatF.add (RatF.mul x.f2 y.f3) (RatF.mul x.f3 y.f2))),
   RatF.add (RatF.add (RatF.mul x.f0 y.f2) (RatF.mul x.f2 y.f0))
            (RatF.mul P (RatF.add (RatF.mul x.f1 y.f3) (RatF.mul x.f3 y.f1))),
   RatF.add (RatF.add (RatF.mul x.f0 y.f3) (RatF.mul x.f3 y.f0))
            (RatF.add (RatF.mul x.f1 y.f2) (RatF.mul x.f2 y.f1))⟩

/-- Derivation D = d/du on K = F(sn, cn, dn) with sn' = cn dn, cn' = -sn dn, dn' = -m sn cn. -/
def EllAlg.deriv {F : FieldCharZero} {m : F.α} (x : EllAlg F m) : EllAlg F m :=
  let s := RatF.varS F
  let P := RatF.ofPoly (polyOneSubS2 F)
  let Q := RatF.ofPoly (polyOneSubMS2 F m)
  let A := RatF.mul P Q
  let halfA' := RatF.neg (RatF.mul s (RatF.ofPoly (Poly.sub (Poly.const F (F.add F.one m))
    (Poly.mul (Poly.const F (F.add m m)) (Poly.mul (Poly.varS F) (Poly.varS F))))))
  ⟨RatF.add (RatF.mul (RatF.deriv x.f3) A) (RatF.mul x.f3 halfA'),
   RatF.sub (RatF.mul (RatF.deriv x.f2) Q) (RatF.mul (RatF.const F m) (RatF.mul s x.f2)),
   RatF.sub (RatF.mul (RatF.deriv x.f1) P) (RatF.mul s x.f1),
   RatF.deriv x.f0⟩

def EllAlg.logSum {F : FieldCharZero} {m : F.α} :
    List (F.α × EllAlg F m × EllAlg F m) → EllAlg F m
  | [] => EllAlg.zero F m
  | (c, g, inv) :: rest =>
    EllAlg.add (EllAlg.mul (EllAlg.const F m c) (EllAlg.mul (EllAlg.deriv g) inv))
               (EllAlg.logSum rest)

/-- Main theorem answering MathOverflow #458836:
Over any field F of characteristic zero and any elliptic modulus parameter m = k^2 ∉ {0, 1},
(1) sn, cn, dn satisfy the Jacobian elliptic relations and differential equations in K = F(sn, cn, dn);
(2) sn^2 has no Liouville elementary antiderivative g_0 + ∑ c_i log(g_i) over K = F(sn, cn, dn). -/
theorem main :
    ∀ (F : FieldCharZero) (m : F.α), m ≠ F.zero → m ≠ F.one →
      (EllAlg.Eq (EllAlg.add (EllAlg.mul (EllAlg.sn F m) (EllAlg.sn F m))
                             (EllAlg.mul (EllAlg.cn F m) (EllAlg.cn F m))) (EllAlg.one F m) ∧
       EllAlg.Eq (EllAlg.add (EllAlg.mul (EllAlg.const F m m) (EllAlg.mul (EllAlg.sn F m) (EllAlg.sn F m)))
                             (EllAlg.mul (EllAlg.dn F m) (EllAlg.dn F m))) (EllAlg.one F m) ∧
       EllAlg.Eq (EllAlg.deriv (EllAlg.sn F m)) (EllAlg.mul (EllAlg.cn F m) (EllAlg.dn F m)) ∧
       EllAlg.Eq (EllAlg.deriv (EllAlg.cn F m)) (EllAlg.neg (EllAlg.mul (EllAlg.sn F m) (EllAlg.dn F m))) ∧
       EllAlg.Eq (EllAlg.deriv (EllAlg.dn F m))
                 (EllAlg.neg (EllAlg.mul (EllAlg.const F m m) (EllAlg.mul (EllAlg.sn F m) (EllAlg.cn F m))))) ∧
      (¬ ∃ (g0 : EllAlg F m) (logs : List (F.α × EllAlg F m × EllAlg F m)),
          (∀ t ∈ logs, EllAlg.Eq (EllAlg.mul t.2.1 t.2.2) (EllAlg.one F m)) ∧
          EllAlg.Eq (EllAlg.mul (EllAlg.sn F m) (EllAlg.sn F m))
                    (EllAlg.add (EllAlg.deriv g0) (EllAlg.logSum logs))) := by
  sorry

end OMA.S_mo_458836
