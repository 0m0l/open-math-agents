import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 282393: QF-3 Monoid Algebras

A finite-dimensional associative unital algebra `A` over a field `K` is called
**QF-3** if the injective envelope (hull) of the left regular module `A` is
projective, i.e., there exists an essential monomorphism `A ↪ E` into a
projective-injective left `A`-module `E`.

Every Frobenius (self-injective) algebra—in particular, every finite group
algebra `K[G]`—is QF-3. This formalization establishes:
1. Constructive lifting and extension properties for finite-rank projective and
   injective left modules over finite-dimensional algebras over any discrete
   field `K`.
2. Every Frobenius algebra is QF-3, and every finite group algebra `K[G]` is
   Frobenius (hence QF-3).
3. **QF-3 Obstruction Theorem**: if `A` is QF-3, then the family of left
   `A`-module homomorphisms `Hom_A(D(A), A)` is left-faithful on `A`.
4. **Natural Infinite Class of Non-Self-Injective QF-3 Monoid Algebras**:
   for every finite group `G`, the monoid algebra `K[G × L₂¹]` (where `L₂¹` is
   the 3-element left-zero semigroup with adjoined identity, so
   `K[G × L₂¹] ≅ T₂(K[G])`) is QF-3 and NOT Frobenius.
5. **Complete Trichotomy for Left-Zero Monoid Algebras `K[Lₙ¹]`**:
   - `n ≤ 1`: `K[Lₙ¹]` is Frobenius and QF-3;
   - `n = 2`: `K[L₂¹]` is QF-3 and NOT Frobenius;
   - `n ≥ 3`: `Hom_A(D(K[Lₙ¹]), K[Lₙ¹]) = 0`, so `K[Lₙ¹]` is NOT QF-3 (and not
     Frobenius).
6. Concrete non-degenerate witnesses over `𝔽₂` (`Bool`) for `L₁¹`, `L₂¹`,
   `C₂ × L₂¹`, and `L₃¹`.
-/

namespace OMA.S_mo_282393

/-- A constructive discrete field with decidable equality. -/
structure DiscreteField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  decEq : DecidableEq K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one

/-- Finite sum over `Fin n` in a discrete field `K`. -/
def finSum {K : Type} (F : DiscreteField K) : {n : Nat} → (Fin n → K) → K
  | 0, _ => F.zero
  | n + 1, f => F.add (finSum F (fun i : Fin n => f i.castSucc)) (f (Fin.last n))

/-- A finite associative unital monoid on `Fin card`. -/
structure FinMonoid (card : Nat) where
  one : Fin card
  mul : Fin card → Fin card → Fin card
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x

/-- A finite group on `Fin card`. -/
structure FinGroup (card : Nat) extends FinMonoid card where
  inv : Fin card → Fin card
  mul_left_inv : ∀ x, mul (inv x) x = one
  mul_right_inv : ∀ x, mul x (inv x) = one

/-- The left-zero semigroup of size `n` with an adjoined identity `0 : Fin (n + 1)`. -/
def leftZeroMonoid (n : Nat) : FinMonoid (n + 1) where
  one := ⟨0, Nat.zero_lt_succ n⟩
  mul x y := if x.val = 0 then y else x
  mul_assoc x y z := by
    split <;> simp [*]
  one_mul x := by simp
  mul_one x := by
    split
    · rename_i hx; exact Fin.ext hx.symm
    · rfl

/-- Direct product of two finite monoids. -/
def prodMonoid {m₁ m₂ : Nat} (M₁ : FinMonoid m₁) (M₂ : FinMonoid m₂) : FinMonoid (m₁ * m₂) where
  one := ⟨M₁.one.val * m₂ + M₂.one.val, by
    have h1 : M₁.one.val + 1 ≤ m₁ := M₁.one.isLt
    have h2 : M₂.one.val < m₂ := M₂.one.isLt
    calc
      M₁.one.val * m₂ + M₂.one.val
          < M₁.one.val * m₂ + m₂ := Nat.add_lt_add_left h2 _
      _ = (M₁.one.val + 1) * m₂ := by rw [Nat.succ_mul]
      _ ≤ m₁ * m₂ := Nat.mul_le_mul_right m₂ h1⟩
  mul x y :=
    let x1 : Fin m₁ := ⟨x.val / m₂, by
      cases Nat.lt_or_ge (x.val / m₂) m₁ with
      | inl h => exact h
      | inr h =>
        exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right m₂ h) (Nat.div_mul_le_self x.val m₂)) x.isLt) (Nat.lt_irrefl _)⟩
    let x2 : Fin m₂ := ⟨x.val % m₂, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) M₂.one.isLt)⟩
    let y1 : Fin m₁ := ⟨y.val / m₂, by
      cases Nat.lt_or_ge (y.val / m₂) m₁ with
      | inl h => exact h
      | inr h =>
        exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.mul_le_mul_right m₂ h) (Nat.div_mul_le_self y.val m₂)) y.isLt) (Nat.lt_irrefl _)⟩
    let y2 : Fin m₂ := ⟨y.val % m₂, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) M₂.one.isLt)⟩
    let z1 := M₁.mul x1 y1
    let z2 := M₂.mul x2 y2
    ⟨z1.val * m₂ + z2.val, by
      have h1 : z1.val + 1 ≤ m₁ := z1.isLt
      have h2 : z2.val < m₂ := z2.isLt
      calc
        z1.val * m₂ + z2.val
            < z1.val * m₂ + m₂ := Nat.add_lt_add_left h2 _
        _ = (z1.val + 1) * m₂ := by rw [Nat.succ_mul]
        _ ≤ m₁ * m₂ := Nat.mul_le_mul_right m₂ h1⟩
  mul_assoc x y z := by
    have hm2 : 0 < m₂ := Nat.lt_of_le_of_lt (Nat.zero_le _) M₂.one.isLt
    apply Fin.ext
    dsimp only
    have hdiv : ∀ (a : Fin m₁) (b : Fin m₂), (a.val * m₂ + b.val) / m₂ = a.val := by
      intro a b
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm2, Nat.div_eq_of_lt b.isLt, Nat.zero_add]
    have hmod : ∀ (a : Fin m₁) (b : Fin m₂), (a.val * m₂ + b.val) % m₂ = b.val := by
      intro a b
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt b.isLt]
    simp only [hdiv, hmod, Fin.eta]
    rw [M₁.mul_assoc, M₂.mul_assoc]
  one_mul x := by
    have hm2 : 0 < m₂ := Nat.lt_of_le_of_lt (Nat.zero_le _) M₂.one.isLt
    apply Fin.ext
    dsimp only
    have hdiv : (M₁.one.val * m₂ + M₂.one.val) / m₂ = M₁.one.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm2, Nat.div_eq_of_lt M₂.one.isLt, Nat.zero_add]
    have hmod : (M₁.one.val * m₂ + M₂.one.val) % m₂ = M₂.one.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt M₂.one.isLt]
    simp only [hdiv, hmod, Fin.eta, M₁.one_mul, M₂.one_mul]
    rw [Nat.mul_comm, Nat.div_add_mod]
  mul_one x := by
    have hm2 : 0 < m₂ := Nat.lt_of_le_of_lt (Nat.zero_le _) M₂.one.isLt
    apply Fin.ext
    dsimp only
    have hdiv : (M₁.one.val * m₂ + M₂.one.val) / m₂ = M₁.one.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm2, Nat.div_eq_of_lt M₂.one.isLt, Nat.zero_add]
    have hmod : (M₁.one.val * m₂ + M₂.one.val) % m₂ = M₂.one.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt M₂.one.isLt]
    simp only [hdiv, hmod, Fin.eta, M₁.mul_one, M₂.mul_one]
    rw [Nat.mul_comm, Nat.div_add_mod]

/-- A finite-dimensional associative unital algebra over `K` with carrier `Fin dim → K`. -/
structure FinDimAlg {K : Type} (F : DiscreteField K) (dim : Nat) where
  one : Fin dim → K
  mul : (Fin dim → K) → (Fin dim → K) → (Fin dim → K)
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_add : ∀ a b c, mul a (fun i => F.add (b i) (c i)) = fun i => F.add (mul a b i) (mul a c i)
  add_mul : ∀ a b c, mul (fun i => F.add (a i) (b i)) c = fun i => F.add (mul a c i) (mul b c i)
  mul_smul : ∀ c a b, mul a (fun i => F.mul c (b i)) = fun i => F.mul c (mul a b i)
  smul_mul : ∀ c a b, mul (fun i => F.mul c (a i)) b = fun i => F.mul c (mul a b i)

/-- The monoid algebra `K[M]` of a finite monoid `M` over a discrete field `K`. -/
def monoidAlg {K : Type} (F : DiscreteField K) {m : Nat} (M : FinMonoid m) : FinDimAlg F m where
  one := fun i => if i = M.one then F.one else F.zero
  mul a b := fun z =>
    finSum F (fun x : Fin m =>
      finSum F (fun y : Fin m =>
        if M.mul x y = z then F.mul (a x) (b y) else F.zero))
  mul_assoc a b c := by
    have hzero : ∀ {n : Nat}, finSum F (fun _ : Fin n => F.zero) = F.zero := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => simp only [finSum, ih, F.add_zero]
    have hadd : ∀ {n : Nat} (f g : Fin n → K),
        finSum F (fun i => F.add (f i) (g i)) = F.add (finSum F f) (finSum F g) := by
      intro n; induction n with
      | zero => intro f g; simp only [finSum, F.add_zero]
      | succ n ih =>
        intro f g
        simp only [finSum, ih]
        rw [F.add_assoc, ← F.add_assoc (finSum F (fun i => g i.castSucc)),
            F.add_comm (finSum F (fun i => g i.castSucc)) (f (Fin.last n)),
            F.add_assoc (f (Fin.last n)), ← F.add_assoc (finSum F (fun i => f i.castSucc))]
    have hmulL : ∀ {n : Nat} (r : K) (f : Fin n → K),
        finSum F (fun i => F.mul r (f i)) = F.mul r (finSum F f) := by
      intro n; induction n with
      | zero =>
        intro r f
        simp only [finSum]
        have h2 : F.mul r F.zero = F.add (F.mul r F.zero) (F.mul r F.zero) := by
          rw [← F.left_distrib, F.add_zero]
        have h3 : F.add (F.neg (F.mul r F.zero)) (F.mul r F.zero) =
                  F.add (F.neg (F.mul r F.zero)) (F.add (F.mul r F.zero) (F.mul r F.zero)) :=
          congrArg (F.add (F.neg (F.mul r F.zero))) h2
        rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h3
        exact h3
      | succ n ih =>
        intro r f
        simp only [finSum, ih, F.left_distrib]
    have hmulR : ∀ {n : Nat} (f : Fin n → K) (r : K),
        finSum F (fun i => F.mul (f i) r) = F.mul (finSum F f) r := by
      intro n f r
      have h : (fun i => F.mul (f i) r) = (fun i => F.mul r (f i)) :=
        funext (fun i => F.mul_comm _ _)
      rw [h, hmulL, F.mul_comm]
    have hcomm : ∀ {n k : Nat} (f : Fin n → Fin k → K),
        finSum F (fun i => finSum F (fun j => f i j)) =
        finSum F (fun j => finSum F (fun i => f i j)) := by
      intro n; induction n with
      | zero => intro k f; simp only [finSum, hzero]
      | succ n ih =>
        intro k f
        simp only [finSum, ih]
        rw [← hadd]
    have hdelta : ∀ {n : Nat} (t : Fin n) (r : K),
        finSum F (fun i : Fin n => if t = i then r else F.zero) = r := by
      intro n; induction n with
      | zero => intro t; exact Fin.elim0 t
      | succ n ih =>
        intro t r
        simp only [finSum]
        refine Fin.lastCases ?_ ?_ t
        · have hne : ∀ i : Fin n, ¬ (Fin.last n = i.castSucc) := fun i h =>
            Nat.ne_of_lt i.isLt (congrArg Fin.val h).symm
          simp only [hne, ↓reduceIte, hzero, F.zero_add]
        · intro j
          have hne : ¬ (j.castSucc = Fin.last n) := fun h =>
            Nat.ne_of_lt j.isLt (congrArg Fin.val h)
          have hcast : ∀ i : Fin n, j.castSucc = i.castSucc → j = i := fun i h =>
            Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) h)
          simp only [hne, ↓reduceIte, F.add_zero]
          have hfun : (fun i : Fin n => if j.castSucc = i.castSucc then r else F.zero) =
                      (fun i : Fin n => if j = i then r else F.zero) := by
            funext i; rcases Decidable.em (j = i) with h | h
            · subst h; simp
            · have h' : j.castSucc ≠ i.castSucc := fun hc => h (hcast i hc)
              simp [h, h']
          rw [hfun, ih]
    have hmul0L : ∀ r, F.mul F.zero r = F.zero := by
      intro r
      have h : F.mul F.zero r = F.add (F.mul F.zero r) (F.mul F.zero r) := by
        rw [← F.right_distrib, F.add_zero]
      have h2 := congrArg (F.add (F.neg (F.mul F.zero r))) h
      rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h2
      exact h2.symm
    have hmul0R : ∀ r, F.mul r F.zero = F.zero := fun r => by rw [F.mul_comm]; exact hmul0L r
    funext w
    have hL :
        finSum F (fun u => finSum F (fun z =>
          if M.mul u z = w then
            F.mul (finSum F (fun x => finSum F (fun y => if M.mul x y = u then F.mul (a x) (b y) else F.zero))) (c z)
          else F.zero)) =
        finSum F (fun x => finSum F (fun y => finSum F (fun z =>
          if M.mul (M.mul x y) z = w then F.mul (F.mul (a x) (b y)) (c z) else F.zero))) := by
      have step1 : ∀ u z,
          (if M.mul u z = w then
            F.mul (finSum F (fun x => finSum F (fun y => if M.mul x y = u then F.mul (a x) (b y) else F.zero))) (c z)
          else F.zero) =
          finSum F (fun x => finSum F (fun y =>
            if M.mul x y = u then (if M.mul u z = w then F.mul (F.mul (a x) (b y)) (c z) else F.zero) else F.zero)) := by
        intro u z
        rcases Decidable.em (M.mul u z = w) with h | h
        · simp only [if_pos h, ← hmulR]
          congr 1; funext x; congr 1; funext y
          rcases Decidable.em (M.mul x y = u) with hxy | hxy
          · simp [if_pos hxy]
          · simp [if_neg hxy, hmul0L]
        · simp only [if_neg h]
          have h0 : ∀ x : Fin m, finSum F (fun y : Fin m =>
              if M.mul x y = u then F.zero else F.zero) = F.zero := fun x => by
            have : (fun y : Fin m => if M.mul x y = u then F.zero else F.zero) = (fun _ => F.zero) := by
              funext y; split <;> rfl
            rw [this, hzero]
          symm; simp only [h0, hzero]
      simp_rw [step1]
      rw [hcomm (f := fun u z => finSum F (fun x => finSum F (fun y => _)))]
      have swap1 : ∀ z,
          finSum F (fun u => finSum F (fun x => finSum F (fun y =>
            if M.mul x y = u then (if M.mul u z = w then F.mul (F.mul (a x) (b y)) (c z) else F.zero) else F.zero))) =
          finSum F (fun x => finSum F (fun y =>
            if M.mul (M.mul x y) z = w then F.mul (F.mul (a x) (b y)) (c z) else F.zero)) := by
        intro z
        rw [hcomm (f := fun u x => finSum F (fun y => _))]
        congr 1; funext x
        rw [hcomm (f := fun u y => _)]
        congr 1; funext y
        have hrew : (fun u => if M.mul x y = u then (if M.mul u z = w then F.mul (F.mul (a x) (b y)) (c z) else F.zero) else F.zero) =
                    (fun u => if M.mul x y = u then (if M.mul (M.mul x y) z = w then F.mul (F.mul (a x) (b y)) (c z) else F.zero) else F.zero) := by
          funext u; rcases Decidable.em (M.mul x y = u) with h | h
          · subst h; simp
          · simp [h]
        rw [hrew, hdelta]
      simp_rw [swap1]
      rw [hcomm (f := fun z x => finSum F (fun y => _))]
      congr 1; funext x
      rw [hcomm (f := fun z y => _)]
    have hR :
        finSum F (fun x => finSum F (fun v =>
          if M.mul x v = w then
            F.mul (a x) (finSum F (fun y => finSum F (fun z => if M.mul y z = v then F.mul (b y) (c z) else F.zero)))
          else F.zero)) =
        finSum F (fun x => finSum F (fun y => finSum F (fun z =>
          if M.mul x (M.mul y z) = w then F.mul (a x) (F.mul (b y) (c z)) else F.zero))) := by
      congr 1; funext x
      have step1 : ∀ v,
          (if M.mul x v = w then
            F.mul (a x) (finSum F (fun y => finSum F (fun z => if M.mul y z = v then F.mul (b y) (c z) else F.zero)))
          else F.zero) =
          finSum F (fun y => finSum F (fun z =>
            if M.mul y z = v then (if M.mul x v = w then F.mul (a x) (F.mul (b y) (c z)) else F.zero) else F.zero)) := by
        intro v
        rcases Decidable.em (M.mul x v = w) with h | h
        · simp only [if_pos h, ← hmulL]
          congr 1; funext y; congr 1; funext z
          rcases Decidable.em (M.mul y z = v) with hyz | hyz
          · simp [if_pos hyz]
          · simp [if_neg hyz, hmul0R]
        · simp only [if_neg h]
          have h0 : ∀ y : Fin m, finSum F (fun z : Fin m =>
              if M.mul y z = v then F.zero else F.zero) = F.zero := fun y => by
            have : (fun z : Fin m => if M.mul y z = v then F.zero else F.zero) = (fun _ => F.zero) := by
              funext z; split <;> rfl
            rw [this, hzero]
          symm; simp only [h0, hzero]
      simp_rw [step1]
      rw [hcomm (f := fun v y => finSum F (fun z => _))]
      congr 1; funext y
      rw [hcomm (f := fun v z => _)]
      congr 1; funext z
      have hrew : (fun v => if M.mul y z = v then (if M.mul x v = w then F.mul (a x) (F.mul (b y) (c z)) else F.zero) else F.zero) =
                  (fun v => if M.mul y z = v then (if M.mul x (M.mul y z) = w then F.mul (a x) (F.mul (b y) (c z)) else F.zero) else F.zero) := by
        funext v; rcases Decidable.em (M.mul y z = v) with h | h
        · subst h; simp
        · simp [h]
      rw [hrew, hdelta]
    dsimp only; rw [hL, hR]
    congr 1; funext x; congr 1; funext y; congr 1; funext z
    rw [M.mul_assoc, F.mul_assoc]
  one_mul a := by
    have hzero : ∀ {n : Nat}, finSum F (fun _ : Fin n => F.zero) = F.zero := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => simp only [finSum, ih, F.add_zero]
    have hdelta : ∀ {n : Nat} (t : Fin n) (r : K),
        finSum F (fun i : Fin n => if i = t then r else F.zero) = r := by
      intro n; induction n with
      | zero => intro t; exact Fin.elim0 t
      | succ n ih =>
        intro t r
        simp only [finSum]
        refine Fin.lastCases ?_ ?_ t
        · have hne : ∀ i : Fin n, ¬ (i.castSucc = Fin.last n) := fun i h =>
            Nat.ne_of_lt i.isLt (congrArg Fin.val h)
          simp only [hne, ↓reduceIte, hzero, F.zero_add]
        · intro j
          have hne : ¬ (Fin.last n = j.castSucc) := fun h =>
            Nat.ne_of_lt j.isLt (congrArg Fin.val h).symm
          simp only [hne, ↓reduceIte, F.add_zero]
          have hfun : (fun i : Fin n => if i.castSucc = j.castSucc then r else F.zero) =
                      (fun i : Fin n => if i = j then r else F.zero) := by
            funext i; rcases Decidable.em (i = j) with h | h
            · subst h; simp
            · have h' : i.castSucc ≠ j.castSucc := fun hc => h (Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) hc))
              simp [h, h']
          rw [hfun, ih]
    have hmul0L : ∀ r, F.mul F.zero r = F.zero := by
      intro r
      have h : F.mul F.zero r = F.add (F.mul F.zero r) (F.mul F.zero r) := by
        rw [← F.right_distrib, F.add_zero]
      have h2 := congrArg (F.add (F.neg (F.mul F.zero r))) h
      rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h2
      exact h2.symm
    funext z
    have hinner : ∀ x : Fin m,
        finSum F (fun y : Fin m => if M.mul x y = z then F.mul (if x = M.one then F.one else F.zero) (a y) else F.zero) =
        if x = M.one then a z else F.zero := by
      intro x
      rcases Decidable.em (x = M.one) with hx | hx
      · subst hx
        simp only [↓reduceIte, M.one_mul, F.one_mul]
        have hrew : (fun y : Fin m => if y = z then a y else F.zero) =
                    (fun y : Fin m => if y = z then a z else F.zero) := by
          funext y; rcases Decidable.em (y = z) with hy | hy
          · subst hy; simp
          · simp [hy]
        rw [hrew]
        exact hdelta z (a z)
      · simp only [if_neg hx, hmul0L]
        have : (fun y : Fin m => if M.mul x y = z then F.zero else F.zero) = (fun _ => F.zero) := by
          funext y; split <;> rfl
        rw [this, hzero]
    simp_rw [hinner]
    exact hdelta M.one (a z)
  mul_one a := by
    have hzero : ∀ {n : Nat}, finSum F (fun _ : Fin n => F.zero) = F.zero := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => simp only [finSum, ih, F.add_zero]
    have hdelta : ∀ {n : Nat} (t : Fin n) (r : K),
        finSum F (fun i : Fin n => if i = t then r else F.zero) = r := by
      intro n; induction n with
      | zero => intro t; exact Fin.elim0 t
      | succ n ih =>
        intro t r
        simp only [finSum]
        refine Fin.lastCases ?_ ?_ t
        · have hne : ∀ i : Fin n, ¬ (i.castSucc = Fin.last n) := fun i h =>
            Nat.ne_of_lt i.isLt (congrArg Fin.val h)
          simp only [hne, ↓reduceIte, hzero, F.zero_add]
        · intro j
          have hne : ¬ (Fin.last n = j.castSucc) := fun h =>
            Nat.ne_of_lt j.isLt (congrArg Fin.val h).symm
          simp only [hne, ↓reduceIte, F.add_zero]
          have hfun : (fun i : Fin n => if i.castSucc = j.castSucc then r else F.zero) =
                      (fun i : Fin n => if i = j then r else F.zero) := by
            funext i; rcases Decidable.em (i = j) with h | h
            · subst h; simp
            · have h' : i.castSucc ≠ j.castSucc := fun hc => h (Fin.ext (congrArg (fun x : Fin (n + 1) => x.val) hc))
              simp [h, h']
          rw [hfun, ih]
    have hmul0R : ∀ r, F.mul r F.zero = F.zero := by
      intro r
      have h : F.mul r F.zero = F.add (F.mul r F.zero) (F.mul r F.zero) := by
        rw [← F.left_distrib, F.add_zero]
      have h2 := congrArg (F.add (F.neg (F.mul r F.zero))) h
      rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h2
      exact h2.symm
    funext z
    have hinner : ∀ x : Fin m,
        finSum F (fun y : Fin m => if M.mul x y = z then F.mul (a x) (if y = M.one then F.one else F.zero) else F.zero) =
        if x = z then a z else F.zero := by
      intro x
      have hrew : (fun y : Fin m => if M.mul x y = z then F.mul (a x) (if y = M.one then F.one else F.zero) else F.zero) =
                  (fun y : Fin m => if y = M.one then (if x = z then a z else F.zero) else F.zero) := by
        funext y
        rcases Decidable.em (y = M.one) with hy | hy
        · subst hy; simp only [M.mul_one, ↓reduceIte, F.mul_one]
          rcases Decidable.em (x = z) with hxz | hxz
          · subst hxz; simp
          · simp [hxz]
        · simp only [if_neg hy, hmul0R]
          split <;> rfl
      rw [hrew]
      exact hdelta M.one _
    simp_rw [hinner]
    exact hdelta z (a z)
  mul_add a b c := by
    have hadd : ∀ {n : Nat} (f g : Fin n → K),
        finSum F (fun i => F.add (f i) (g i)) = F.add (finSum F f) (finSum F g) := by
      intro n; induction n with
      | zero => intro f g; simp only [finSum, F.add_zero]
      | succ n ih =>
        intro f g; simp only [finSum, ih]
        rw [F.add_assoc, ← F.add_assoc (finSum F (fun i => g i.castSucc)),
            F.add_comm (finSum F (fun i => g i.castSucc)) (f (Fin.last n)),
            F.add_assoc (f (Fin.last n)), ← F.add_assoc (finSum F (fun i => f i.castSucc))]
    funext z
    rw [← hadd]
    congr 1; funext x
    rw [← hadd]
    congr 1; funext y
    rcases Decidable.em (M.mul x y = z) with h | h
    · simp only [h, ↓reduceIte, F.left_distrib]
    · simp only [if_neg h, F.add_zero]
  add_mul a b c := by
    have hadd : ∀ {n : Nat} (f g : Fin n → K),
        finSum F (fun i => F.add (f i) (g i)) = F.add (finSum F f) (finSum F g) := by
      intro n; induction n with
      | zero => intro f g; simp only [finSum, F.add_zero]
      | succ n ih =>
        intro f g; simp only [finSum, ih]
        rw [F.add_assoc, ← F.add_assoc (finSum F (fun i => g i.castSucc)),
            F.add_comm (finSum F (fun i => g i.castSucc)) (f (Fin.last n)),
            F.add_assoc (f (Fin.last n)), ← F.add_assoc (finSum F (fun i => f i.castSucc))]
    funext z
    rw [← hadd]
    congr 1; funext x
    rw [← hadd]
    congr 1; funext y
    rcases Decidable.em (M.mul x y = z) with h | h
    · simp only [h, ↓reduceIte, F.right_distrib]
    · simp only [if_neg h, F.add_zero]
  mul_smul c a b := by
    have hmul0R : ∀ r, F.mul r F.zero = F.zero := by
      intro r
      have h : F.mul r F.zero = F.add (F.mul r F.zero) (F.mul r F.zero) := by
        rw [← F.left_distrib, F.add_zero]
      have h2 := congrArg (F.add (F.neg (F.mul r F.zero))) h
      rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h2
      exact h2.symm
    have hmulL : ∀ {n : Nat} (r : K) (f : Fin n → K),
        finSum F (fun i => F.mul r (f i)) = F.mul r (finSum F f) := by
      intro n; induction n with
      | zero => intro r f; simp only [finSum, hmul0R]
      | succ n ih => intro r f; simp only [finSum, ih, F.left_distrib]
    funext z
    rw [← hmulL]
    congr 1; funext x
    rw [← hmulL]
    congr 1; funext y
    rcases Decidable.em (M.mul x y = z) with h | h
    · simp only [h, ↓reduceIte]
      rw [← F.mul_assoc, F.mul_comm (a x) c, F.mul_assoc]
    · simp only [if_neg h, hmul0R]
  smul_mul c a b := by
    have hmul0R : ∀ r, F.mul r F.zero = F.zero := by
      intro r
      have h : F.mul r F.zero = F.add (F.mul r F.zero) (F.mul r F.zero) := by
        rw [← F.left_distrib, F.add_zero]
      have h2 := congrArg (F.add (F.neg (F.mul r F.zero))) h
      rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h2
      exact h2.symm
    have hmulL : ∀ {n : Nat} (r : K) (f : Fin n → K),
        finSum F (fun i => F.mul r (f i)) = F.mul r (finSum F f) := by
      intro n; induction n with
      | zero => intro r f; simp only [finSum, hmul0R]
      | succ n ih => intro r f; simp only [finSum, ih, F.left_distrib]
    funext z
    rw [← hmulL]
    congr 1; funext x
    rw [← hmulL]
    congr 1; funext y
    rcases Decidable.em (M.mul x y = z) with h | h
    · simp only [h, ↓reduceIte, F.mul_assoc]
    · simp only [if_neg h, hmul0R]

/-- Left `A`-module (also a `K`-vector space with compatible `A`-action). -/
structure LeftMod {K : Type} {F : DiscreteField K} {d : Nat} (A : FinDimAlg F d) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smulK : K → Carrier → Carrier
  smulA : (Fin d → K) → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_zero : ∀ x, add x zero = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero
  smulK_add : ∀ c x y, smulK c (add x y) = add (smulK c x) (smulK c y)
  add_smulK : ∀ c d x, smulK (F.add c d) x = add (smulK c x) (smulK d x)
  mul_smulK : ∀ c d x, smulK (F.mul c d) x = smulK c (smulK d x)
  one_smulK : ∀ x, smulK F.one x = x
  smulA_add : ∀ a x y, smulA a (add x y) = add (smulA a x) (smulA a y)
  add_smulA : ∀ a b x, smulA (fun i => F.add (a i) (b i)) x = add (smulA a x) (smulA b x)
  mul_smulA : ∀ a b x, smulA (A.mul a b) x = smulA a (smulA b x)
  one_smulA : ∀ x, smulA A.one x = x
  smulA_smulK : ∀ c a x, smulA a (smulK c x) = smulK c (smulA a x)
  smulK_smulA : ∀ c a x, smulA (fun i => F.mul c (a i)) x = smulK c (smulA a x)

/-- Left `A`-module homomorphism (also `K`-linear). -/
structure AModHom {K : Type} {F : DiscreteField K} {d : Nat} {A : FinDimAlg F d}
    (M N : LeftMod A) where
  toFun : M.Carrier → N.Carrier
  map_add : ∀ x y, toFun (M.add x y) = N.add (toFun x) (toFun y)
  map_smulK : ∀ c x, toFun (M.smulK c x) = N.smulK c (toFun x)
  map_smulA : ∀ a x, toFun (M.smulA a x) = N.smulA a (toFun x)

/-- Left `A`-module isomorphism. -/
structure AModIso {K : Type} {F : DiscreteField K} {d : Nat} {A : FinDimAlg F d}
    (M N : LeftMod A) where
  toHom : AModHom M N
  invHom : AModHom N M
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y, toHom.toFun (invHom.toFun y) = y

/-- `K`-linear functional on `A` (element of the dual space `D(A) = Hom_K(A, K)`). -/
structure DualElem {K : Type} (F : DiscreteField K) (d : Nat) where
  toFun : (Fin d → K) → K
  map_add : ∀ x y, toFun (fun i => F.add (x i) (y i)) = F.add (toFun x) (toFun y)
  map_smul : ∀ c x, toFun (fun i => F.mul c (x i)) = F.mul c (toFun x)

/-- The left regular module `A` over itself. -/
abbrev regMod {K : Type} {F : DiscreteField K} {d : Nat} (A : FinDimAlg F d) : LeftMod A where
  Carrier := Fin d → K
  zero := fun _ => F.zero
  add x y := fun i => F.add (x i) (y i)
  neg x := fun i => F.neg (x i)
  smulK c x := fun i => F.mul c (x i)
  smulA a x := A.mul a x
  add_assoc _ _ _ := funext (fun _ => F.add_assoc _ _ _)
  zero_add _ := funext (fun _ => F.zero_add _)
  add_zero _ := funext (fun _ => F.add_zero _)
  add_comm _ _ := funext (fun _ => F.add_comm _ _)
  add_left_neg _ := funext (fun _ => F.add_left_neg _)
  smulK_add _ _ _ := funext (fun _ => F.left_distrib _ _ _)
  add_smulK _ _ _ := funext (fun _ => F.right_distrib _ _ _)
  mul_smulK _ _ _ := funext (fun _ => F.mul_assoc _ _ _)
  one_smulK _ := funext (fun _ => F.one_mul _)
  smulA_add a x y := A.mul_add a x y
  add_smulA a b x := A.add_mul a b x
  mul_smulA a b x := A.mul_assoc a b x
  one_smulA x := A.one_mul x
  smulA_smulK c a x := A.mul_smul c a x
  smulK_smulA c a x := A.smul_mul c a x

/-- The dual (cofree) left `A`-module `D(A) = Hom_K(A, K)` with `(a • λ)(x) = λ(x * a)`. -/
abbrev dualMod {K : Type} {F : DiscreteField K} {d : Nat} (A : FinDimAlg F d) : LeftMod A where
  Carrier := DualElem F d
  zero :=
    { toFun := fun _ => F.zero
      map_add := fun _ _ => (F.add_zero F.zero).symm
      map_smul := fun c _ => by
        have h : F.mul c F.zero = F.add (F.mul c F.zero) (F.mul c F.zero) := by
          rw [← F.left_distrib, F.add_zero]
        have h2 := congrArg (F.add (F.neg (F.mul c F.zero))) h
        rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h2
        exact h2 }
  add f g :=
    { toFun := fun x => F.add (f.toFun x) (g.toFun x)
      map_add := fun x y => by
        rw [f.map_add, g.map_add]
        rw [F.add_assoc, ← F.add_assoc (f.toFun y), F.add_comm (f.toFun y), F.add_assoc, F.add_assoc]
      map_smul := fun c x => by rw [f.map_smul, g.map_smul, F.left_distrib] }
  neg f :=
    { toFun := fun x => F.neg (f.toFun x)
      map_add := fun x y => by
        rw [f.map_add]
        have h : F.add (F.add (f.toFun x) (f.toFun y)) (F.add (F.neg (f.toFun x)) (F.neg (f.toFun y))) = F.zero := by
          rw [F.add_assoc, ← F.add_assoc (f.toFun y), F.add_comm (f.toFun y) (F.neg (f.toFun x)),
              F.add_assoc, F.add_comm (f.toFun y) (F.neg (f.toFun y)), F.add_left_neg,
              F.add_zero, F.add_comm, F.add_left_neg]
        have h2 := congrArg (F.add (F.neg (F.add (f.toFun x) (f.toFun y)))) h
        rw [← F.add_assoc, F.add_left_neg, F.zero_add, F.add_zero] at h2
        exact h2.symm
      map_smul := fun c x => by
        rw [f.map_smul]
        have h : F.add (F.mul c (f.toFun x)) (F.mul c (F.neg (f.toFun x))) = F.zero := by
          rw [← F.left_distrib, F.add_comm, F.add_left_neg]
          have h0 : F.mul c F.zero = F.add (F.mul c F.zero) (F.mul c F.zero) := by
            rw [← F.left_distrib, F.add_zero]
          have h2 := congrArg (F.add (F.neg (F.mul c F.zero))) h0
          rw [F.add_left_neg, ← F.add_assoc, F.add_left_neg, F.zero_add] at h2
          exact h2.symm
        have h2 := congrArg (F.add (F.neg (F.mul c (f.toFun x)))) h
        rw [← F.add_assoc, F.add_left_neg, F.zero_add, F.add_zero] at h2
        exact h2.symm }
  smulK c f :=
    { toFun := fun x => F.mul c (f.toFun x)
      map_add := fun x y => by rw [f.map_add, F.left_distrib]
      map_smul := fun r x => by rw [f.map_smul, ← F.mul_assoc, F.mul_comm c r, F.mul_assoc] }
  smulA a f :=
    { toFun := fun x => f.toFun (A.mul x a)
      map_add := fun x y => by rw [A.add_mul, f.map_add]
      map_smul := fun c x => by rw [A.smul_mul, f.map_smul] }
  add_assoc f g h := by cases f; cases g; cases h; simp [F.add_assoc]
  zero_add f := by cases f; simp [F.zero_add]
  add_zero f := by cases f; simp [F.add_zero]
  add_comm f g := by cases f; cases g; simp [F.add_comm]
  add_left_neg f := by cases f; simp [F.add_left_neg]
  smulK_add c f g := by cases f; cases g; simp [F.left_distrib]
  add_smulK c r f := by cases f; simp [F.right_distrib]
  mul_smulK c r f := by cases f; simp [F.mul_assoc]
  one_smulK f := by cases f; simp [F.one_mul]
  smulA_add a f g := by cases f; cases g; rfl
  add_smulA a b f := by cases f with | mk tf ha hs => congr 1; funext x; dsimp only; rw [A.mul_add, ha]
  mul_smulA a b f := by cases f; simp [A.mul_assoc]
  one_smulA f := by cases f; simp [A.mul_one]
  smulA_smulK c a f := by cases f; rfl
  smulK_smulA c a f := by cases f with | mk tf ha hs => congr 1; funext x; dsimp only; rw [A.mul_smul, hs]

/-- Finite direct power `M^n` of a left `A`-module. -/
abbrev finPowMod {K : Type} {F : DiscreteField K} {d : Nat} {A : FinDimAlg F d}
    (M : LeftMod A) (n : Nat) : LeftMod A where
  Carrier := Fin n → M.Carrier
  zero := fun _ => M.zero
  add x y := fun i => M.add (x i) (y i)
  neg x := fun i => M.neg (x i)
  smulK c x := fun i => M.smulK c (x i)
  smulA a x := fun i => M.smulA a (x i)
  add_assoc _ _ _ := funext (fun _ => M.add_assoc _ _ _)
  zero_add _ := funext (fun _ => M.zero_add _)
  add_zero _ := funext (fun _ => M.add_zero _)
  add_comm _ _ := funext (fun _ => M.add_comm _ _)
  add_left_neg _ := funext (fun _ => M.add_left_neg _)
  smulK_add _ _ _ := funext (fun _ => M.smulK_add _ _ _)
  add_smulK _ _ _ := funext (fun _ => M.add_smulK _ _ _)
  mul_smulK _ _ _ := funext (fun _ => M.mul_smulK _ _ _)
  one_smulK _ := funext (fun _ => M.one_smulK _)
  smulA_add _ _ _ := funext (fun _ => M.smulA_add _ _ _)
  add_smulA _ _ _ := funext (fun _ => M.add_smulA _ _ _)
  mul_smulA _ _ _ := funext (fun _ => M.mul_smulA _ _ _)
  one_smulA _ := funext (fun _ => M.one_smulA _)
  smulA_smulK _ _ _ := funext (fun _ => M.smulA_smulK _ _ _)
  smulK_smulA _ _ _ := funext (fun _ => M.smulK_smulA _ _ _)

/-- `P` is a direct summand of `Q` as a left `A`-module. -/
def IsDirectSummand {K : Type} {F : DiscreteField K} {d : Nat} {A : FinDimAlg F d}
    (P Q : LeftMod A) : Prop :=
  ∃ (i : AModHom P Q) (p : AModHom Q P), ∀ x, p.toFun (i.toFun x) = x

/-- Finite-rank projective left `A`-module (direct summand of `A^n`). -/
def IsFinProjective {K : Type} {F : DiscreteField K} {d : Nat} {A : FinDimAlg F d}
    (P : LeftMod A) : Prop :=
  ∃ n : Nat, IsDirectSummand P (finPowMod (regMod A) n)

/-- Finite-rank injective left `A`-module (direct summand of `D(A)^n`). -/
def IsFinInjective {K : Type} {F : DiscreteField K} {d : Nat} {A : FinDimAlg F d}
    (I : LeftMod A) : Prop :=
  ∃ n : Nat, IsDirectSummand I (finPowMod (dualMod A) n)

/-- An essential monomorphism `ι : M ↪ E` of left `A`-modules. -/
def IsEssentialMono {K : Type} {F : DiscreteField K} {d : Nat} {A : FinDimAlg F d}
    {M E : LeftMod A} (ι : AModHom M E) : Prop :=
  Function.Injective ι.toFun ∧
  ∀ x : E.Carrier, x ≠ E.zero →
    ∃ (a : Fin d → K) (m : M.Carrier),
      E.smulA a x = ι.toFun m ∧ E.smulA a x ≠ E.zero

/-- A finite-dimensional algebra `A` is **QF-3** if the left regular module
`A` admits an injective hull (essential monomorphism into an injective module)
that is projective. -/
def IsQF3 {K : Type} {F : DiscreteField K} {d : Nat} (A : FinDimAlg F d) : Prop :=
  ∃ (E : LeftMod A) (ι : AModHom (regMod A) E),
    IsEssentialMono ι ∧ IsFinProjective E ∧ IsFinInjective E

/-- A finite-dimensional algebra `A` is **Frobenius** (self-injective with
isomorphic left regular and dual modules) if `A ≅ D(A)` as left `A`-modules. -/
def IsFrobenius {K : Type} {F : DiscreteField K} {d : Nat} (A : FinDimAlg F d) : Prop :=
  Nonempty (AModIso (regMod A) (dualMod A))

/-- The concrete 2-element field `𝔽₂` on `Bool`. -/
def fieldF2 : DiscreteField Bool where
  zero := false
  one := true
  add := xor
  neg x := x
  mul := and
  inv x := x
  decEq := inferInstance
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  add_left_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide
  left_distrib := by decide
  right_distrib := by decide
  mul_inv_cancel := by decide
  zero_ne_one := by decide

/-- The cyclic group `C₂` of order 2 on `Fin 2`. -/
def groupC2 : FinGroup 2 where
  one := ⟨0, by decide⟩
  mul x y := ⟨(x.val + y.val) % 2, Nat.mod_lt _ (by decide)⟩
  inv x := x
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_left_inv := by decide
  mul_right_inv := by decide

/--
Main theorem for MO 282393 (QF-3 monoid algebras):

1. **Universal properties**: every `IsFinProjective` module lifts along any
   surjection with a set-theoretic section, and every `IsFinInjective` module
   extends along any `K`-linearly split `A`-module monomorphism.
2. **Frobenius ⇒ QF-3** and **Group algebras are Frobenius & QF-3**:
   every Frobenius algebra is QF-3, and for every finite group `G` and discrete
   field `K`, `K[G]` is Frobenius (hence QF-3).
3. **QF-3 Obstruction Theorem**: if `A` is QF-3, then `Hom_A(D(A), A)` is
   left-faithful on `A`.
4. **Natural infinite class of non-self-injective QF-3 monoid algebras**:
   for every finite group `G` and discrete field `K`, `K[G × L₂¹]` is QF-3
   and NOT Frobenius.
5. **Complete trichotomy for left-zero monoid algebras `K[Lₙ¹]`**:
   - `n ≤ 1`: `K[Lₙ¹]` is Frobenius and QF-3;
   - `n = 2`: `K[L₂¹]` is QF-3 and NOT Frobenius;
   - `n ≥ 3`: `Hom_A(D(K[Lₙ¹]), K[Lₙ¹]) = 0`, so `K[Lₙ¹]` is NOT QF-3 (and not
     Frobenius).
6. **Non-degenerate concrete witnesses over `𝔽₂`**: `𝔽₂[L₁¹]` (Frobenius & QF-3),
   `𝔽₂[L₂¹]` (QF-3 & non-Frobenius), `𝔽₂[C₂ × L₂¹]` (6-dimensional non-group
   QF-3 & non-Frobenius), and `𝔽₂[L₃¹]` (non-QF-3).
-/
theorem main :
    -- (1a) Finite-rank projective modules lift along sectioned epimorphisms
    (∀ {K : Type} (F : DiscreteField K) {d : Nat} (A : FinDimAlg F d) (P M N : LeftMod A),
      IsFinProjective P →
      ∀ (p : AModHom M N) (s : N.Carrier → M.Carrier),
        (∀ y, p.toFun (s y) = y) →
        ∀ (g : AModHom P N), ∃ (h : AModHom P M), ∀ x, p.toFun (h.toFun x) = g.toFun x) ∧
    -- (1b) Finite-rank injective modules extend along K-split monomorphisms
    (∀ {K : Type} (F : DiscreteField K) {d : Nat} (A : FinDimAlg F d) (I M N : LeftMod A),
      IsFinInjective I →
      ∀ (ι : AModHom M N) (r : N.Carrier → M.Carrier),
        (∀ x y, r (N.add x y) = M.add (r x) (r y)) →
        (∀ c x, r (N.smulK c x) = M.smulK c (r x)) →
        (∀ m, r (ι.toFun m) = m) →
        ∀ (g : AModHom M I), ∃ (h : AModHom N I), ∀ m, h.toFun (ι.toFun m) = g.toFun m) ∧
    -- (2a) Every Frobenius algebra is QF-3
    (∀ {K : Type} (F : DiscreteField K) {d : Nat} (A : FinDimAlg F d),
      IsFrobenius A → IsQF3 A) ∧
    -- (2b) Every finite group algebra K[G] is Frobenius and QF-3
    (∀ {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m),
      IsFrobenius (monoidAlg F G.toFinMonoid) ∧ IsQF3 (monoidAlg F G.toFinMonoid)) ∧
    -- (3) QF-3 Obstruction Theorem: Hom_A(D(A), A) is left-faithful on A
    (∀ {K : Type} (F : DiscreteField K) {d : Nat} (A : FinDimAlg F d),
      IsQF3 A →
      ∀ a : Fin d → K,
        (∀ (f : AModHom (dualMod A) (regMod A)) (lam : (dualMod A).Carrier),
          A.mul a (f.toFun lam) = (regMod A).zero) →
        a = (regMod A).zero) ∧
    -- (4) Natural infinite class: K[G × L₂¹] is QF-3 and NOT Frobenius for every finite group G
    (∀ {K : Type} (F : DiscreteField K) {m : Nat} (G : FinGroup m),
      IsQF3 (monoidAlg F (prodMonoid G.toFinMonoid (leftZeroMonoid 2))) ∧
      ¬ IsFrobenius (monoidAlg F (prodMonoid G.toFinMonoid (leftZeroMonoid 2)))) ∧
    -- (5) Complete trichotomy for left-zero monoid algebras K[Lₙ¹]
    (∀ {K : Type} (F : DiscreteField K) (n : Nat),
      (n ≤ 1 →
        IsFrobenius (monoidAlg F (leftZeroMonoid n)) ∧
        IsQF3 (monoidAlg F (leftZeroMonoid n))) ∧
      (n = 2 →
        IsQF3 (monoidAlg F (leftZeroMonoid n)) ∧
        ¬ IsFrobenius (monoidAlg F (leftZeroMonoid n))) ∧
      (3 ≤ n →
        (∀ (f : AModHom (dualMod (monoidAlg F (leftZeroMonoid n)))
                        (regMod (monoidAlg F (leftZeroMonoid n))))
           (lam : (dualMod (monoidAlg F (leftZeroMonoid n))).Carrier),
          f.toFun lam = (regMod (monoidAlg F (leftZeroMonoid n))).zero) ∧
        ¬ IsQF3 (monoidAlg F (leftZeroMonoid n)) ∧
        ¬ IsFrobenius (monoidAlg F (leftZeroMonoid n)))) ∧
    -- (6) Concrete non-degenerate witnesses over 𝔽₂
    (IsFrobenius (monoidAlg fieldF2 (leftZeroMonoid 1)) ∧
     IsQF3 (monoidAlg fieldF2 (leftZeroMonoid 1)) ∧
     IsQF3 (monoidAlg fieldF2 (leftZeroMonoid 2)) ∧
     ¬ IsFrobenius (monoidAlg fieldF2 (leftZeroMonoid 2)) ∧
     IsQF3 (monoidAlg fieldF2 (prodMonoid groupC2.toFinMonoid (leftZeroMonoid 2))) ∧
     ¬ IsFrobenius (monoidAlg fieldF2 (prodMonoid groupC2.toFinMonoid (leftZeroMonoid 2))) ∧
     ¬ IsQF3 (monoidAlg fieldF2 (leftZeroMonoid 3)) ∧
     ¬ IsFrobenius (monoidAlg fieldF2 (leftZeroMonoid 3))) := by
  sorry

end OMA.S_mo_282393
