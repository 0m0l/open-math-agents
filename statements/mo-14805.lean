import Mathlib.Init

/-!
# Weight recovery and obstructions for formal multiplicative-group actions

Source: https://mathoverflow.net/questions/14805

This addresses the second question about tools for controlling restriction.
For a nonnegatively graded module, form the product of its graded pieces. We
recover each piece as an Euler eigenspace and prove that the graded maps
correspond bijectively to equivariant maps of these products preserving the
truncation filtration. Here the condition named continuous requires that
output through each degree depend only on the inputs through that degree.

The one-variable models exhibit a half-integral shift and a Jordan block.
For the hyperbolic action of weights (1,-1), the invariant series inverse to
1 - xy gives a formal unit outside the polynomial ring. The results concern
these algebraic models. They do not classify the essential image for all
quasicoherent sheaves or identify every adic completion with a product.
-/

namespace OMA.S_mo_14805

def natCastAux {α : Type} (zero one : α) (add : α → α → α) : Nat → α
  | 0 => zero
  | n + 1 => add (natCastAux zero one add n) one

structure CharZeroField where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  inv : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  one_ne_zero : one ≠ zero
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  char_zero : ∀ n : Nat, n ≠ 0 → natCastAux zero one add n ≠ zero

def kIntCast (K : CharZeroField) : Int → K.carrier
  | Int.ofNat n => natCastAux K.zero K.one K.add n
  | Int.negSucc n => K.neg (natCastAux K.zero K.one K.add (n + 1))

def kSum (K : CharZeroField) : Nat → (Nat → K.carrier) → K.carrier
  | 0, _ => K.zero
  | n + 1, f => K.add (kSum K n f) (f n)

structure KVec (K : CharZeroField) where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : K.carrier → carrier → carrier
  add_assoc : ∀ u v w, add (add u v) w = add u (add v w)
  zero_add : ∀ u, add zero u = u
  add_comm : ∀ u v, add u v = add v u
  add_neg : ∀ u, add u (neg u) = zero
  smul_add : ∀ a u v, smul a (add u v) = add (smul a u) (smul a v)
  add_smul : ∀ a b u, smul (K.add a b) u = add (smul a u) (smul b u)
  mul_smul : ∀ a b u, smul (K.mul a b) u = smul a (smul b u)
  one_smul : ∀ u, smul K.one u = u

def intSmul {K : CharZeroField} (V : KVec K) (d : Int) (v : V.carrier) : V.carrier :=
  V.smul (kIntCast K d) v

def vecListSum {K : CharZeroField} (V : KVec K) : List V.carrier → V.carrier
  | [] => V.zero
  | v :: vs => V.add v (vecListSum V vs)

structure KLinEndo {K : CharZeroField} (V : KVec K) where
  toFun : V.carrier → V.carrier
  map_add : ∀ u v, toFun (V.add u v) = V.add (toFun u) (toFun v)
  map_smul : ∀ a u, toFun (V.smul a u) = V.smul a (toFun u)

abbrev FPS (K : CharZeroField) := Nat → K.carrier

def fpsAdd (K : CharZeroField) (f g : FPS K) : FPS K :=
  fun n => K.add (f n) (g n)

def fpsSmul (K : CharZeroField) (a : K.carrier) (f : FPS K) : FPS K :=
  fun n => K.mul a (f n)

def fpsMul (K : CharZeroField) (f g : FPS K) : FPS K :=
  fun n => kSum K (n + 1) (fun i => K.mul (f i) (g (n - i)))

def fpsEuler (K : CharZeroField) (f : FPS K) : FPS K :=
  fun n => K.mul (kIntCast K (n : Int)) (f n)

structure FormalGmMod (K : CharZeroField) where
  vec : KVec K
  act : FPS K → vec.carrier → vec.carrier
  act_add_left : ∀ f g m, act (fpsAdd K f g) m = vec.add (act f m) (act g m)
  act_add_right : ∀ f m₁ m₂, act f (vec.add m₁ m₂) = vec.add (act f m₁) (act f m₂)
  act_smul_left : ∀ a f m, act (fpsSmul K a f) m = vec.smul a (act f m)
  act_smul_right : ∀ f a m, act f (vec.smul a m) = vec.smul a (act f m)
  act_mul : ∀ f g m, act (fpsMul K f g) m = act f (act g m)
  euler : KLinEndo vec
  leibniz : ∀ f m,
    euler.toFun (act f m) = vec.add (act (fpsEuler K f) m) (act f (euler.toFun m))

def IsWeightVec {K : CharZeroField} (M : FormalGmMod K) (d : Int) (v : M.vec.carrier) : Prop :=
  M.euler.toFun v = intSmul M.vec d v

def IsAlgWeightSum {K : CharZeroField} (V : KVec K) (E : KLinEndo V) (v : V.carrier) : Prop :=
  ∃ terms : List (Int × V.carrier),
    (∀ p, p ∈ terms → E.toFun p.2 = intSmul V p.1 p.2) ∧
    v = vecListSum V (terms.map Prod.snd)

def Part1Obstructions : Prop :=
  Nonempty CharZeroField ∧

  (∀ K : CharZeroField,
    ∃ M : FormalGmMod K,
      M.vec.carrier = FPS K ∧
      (∀ (d : Int) (v : M.vec.carrier), IsWeightVec M d v → v = M.vec.zero)) ∧

  (∀ K : CharZeroField,
    ∃ (M : FormalGmMod K) (v : M.vec.carrier),
      M.euler.toFun (M.euler.toFun v) = M.vec.zero ∧
      M.euler.toFun v ≠ M.vec.zero) ∧

  (∀ (K : CharZeroField) (V : KVec K) (E : KLinEndo V) (v : V.carrier),
    IsAlgWeightSum V E v →
    E.toFun (E.toFun v) = V.zero →
    E.toFun v = V.zero)

structure NGradedAlg (K : CharZeroField) where
  deg : Nat → KVec K
  one : (deg 0).carrier
  mul : ∀ {p q : Nat}, (deg p).carrier → (deg q).carrier → (deg (p + q)).carrier
  mul_add_left : ∀ {p q} (a₁ a₂ : (deg p).carrier) (b : (deg q).carrier),
    mul ((deg p).add a₁ a₂) b = (deg (p + q)).add (mul a₁ b) (mul a₂ b)
  mul_add_right : ∀ {p q} (a : (deg p).carrier) (b₁ b₂ : (deg q).carrier),
    mul a ((deg q).add b₁ b₂) = (deg (p + q)).add (mul a b₁) (mul a b₂)
  mul_smul_left : ∀ {p q} (c : K.carrier) (a : (deg p).carrier) (b : (deg q).carrier),
    mul ((deg p).smul c a) b = (deg (p + q)).smul c (mul a b)
  mul_smul_right : ∀ {p q} (c : K.carrier) (a : (deg p).carrier) (b : (deg q).carrier),
    mul a ((deg q).smul c b) = (deg (p + q)).smul c (mul a b)

structure GmModule {K : CharZeroField} (A : NGradedAlg K) where
  deg : Nat → KVec K
  act : ∀ {n d : Nat}, (A.deg n).carrier → (deg d).carrier → (deg (d + n)).carrier
  act_add_left : ∀ {n d} (a₁ a₂ : (A.deg n).carrier) (m : (deg d).carrier),
    act ((A.deg n).add a₁ a₂) m = (deg (d + n)).add (act a₁ m) (act a₂ m)
  act_add_right : ∀ {n d} (a : (A.deg n).carrier) (m₁ m₂ : (deg d).carrier),
    act a ((deg d).add m₁ m₂) = (deg (d + n)).add (act a m₁) (act a m₂)
  act_smul_left : ∀ {n d} (c : K.carrier) (a : (A.deg n).carrier) (m : (deg d).carrier),
    act ((A.deg n).smul c a) m = (deg (d + n)).smul c (act a m)
  act_smul_right : ∀ {n d} (c : K.carrier) (a : (A.deg n).carrier) (m : (deg d).carrier),
    act a ((deg d).smul c m) = (deg (d + n)).smul c (act a m)

abbrev HatAlg {K : CharZeroField} (A : NGradedAlg K) := ∀ n : Nat, (A.deg n).carrier

abbrev HatMod {K : CharZeroField} {A : NGradedAlg K} (M : GmModule A) := ∀ d : Nat, (M.deg d).carrier

def hatAdd {K : CharZeroField} {A : NGradedAlg K} (M : GmModule A) (m₁ m₂ : HatMod M) : HatMod M :=
  fun d => (M.deg d).add (m₁ d) (m₂ d)

def hatSmul {K : CharZeroField} {A : NGradedAlg K} (M : GmModule A) (c : K.carrier) (m : HatMod M) :
    HatMod M :=
  fun d => (M.deg d).smul c (m d)

def algEuler {K : CharZeroField} (A : NGradedAlg K) (a : HatAlg A) : HatAlg A :=
  fun n => intSmul (A.deg n) (n : Int) (a n)

def hatEuler {K : CharZeroField} {A : NGradedAlg K} (M : GmModule A) (m : HatMod M) : HatMod M :=
  fun d => intSmul (M.deg d) (d : Int) (m d)

def vecSum {K : CharZeroField} (V : KVec K) : Nat → (Nat → V.carrier) → V.carrier
  | 0, _ => V.zero
  | n + 1, f => V.add (vecSum V n f) (f n)

def hatAct {K : CharZeroField} {A : NGradedAlg K} (M : GmModule A) (a : HatAlg A) (m : HatMod M) :
    HatMod M :=
  fun k =>
    vecSum (M.deg k) (k + 1) (fun p =>
      if h : p ≤ k then
        Eq.ndrec (motive := fun t => (M.deg t).carrier)
          (M.act (a p) (m (k - p)))
          (Nat.sub_add_cancel h)
      else
        (M.deg k).zero)

structure GmHom {K : CharZeroField} {A : NGradedAlg K} (M N : GmModule A) where
  toFun : ∀ d : Nat, (M.deg d).carrier → (N.deg d).carrier
  map_add : ∀ d u v, toFun d ((M.deg d).add u v) = (N.deg d).add (toFun d u) (toFun d v)
  map_smul : ∀ d c u, toFun d ((M.deg d).smul c u) = (N.deg d).smul c (toFun d u)
  map_act : ∀ {n d} (a : (A.deg n).carrier) (m : (M.deg d).carrier),
    toFun (d + n) (M.act a m) = N.act a (toFun d m)

structure FormalHom {K : CharZeroField} {A : NGradedAlg K} (M N : GmModule A) where
  toFun : HatMod M → HatMod N
  map_add : ∀ m₁ m₂, toFun (hatAdd M m₁ m₂) = hatAdd N (toFun m₁) (toFun m₂)
  map_smul : ∀ c m, toFun (hatSmul M c m) = hatSmul N c (toFun m)
  map_act : ∀ a m, toFun (hatAct M a m) = hatAct N a (toFun m)
  map_euler : ∀ m, toFun (hatEuler M m) = hatEuler N (toFun m)
  continuous : ∀ (k : Nat) (m₁ m₂ : HatMod M),
    (∀ d, d ≤ k → m₁ d = m₂ d) → toFun m₁ k = toFun m₂ k

def jStarMap {K : CharZeroField} {A : NGradedAlg K} {M N : GmModule A} (f : GmHom M N) :
    HatMod M → HatMod N :=
  fun m d => f.toFun d (m d)

def PairwiseDistinct : List Int → Prop
  | [] => True
  | d :: ds => (∀ d', d' ∈ ds → d ≠ d') ∧ PairwiseDistinct ds

def Part2ContractingEquivalence : Prop :=

  (∀ (K : CharZeroField) (V : KVec K) (E : KLinEndo V) (terms : List (Int × V.carrier)),
    PairwiseDistinct (terms.map Prod.fst) →
    (∀ p, p ∈ terms → E.toFun p.2 = intSmul V p.1 p.2) →
    vecListSum V (terms.map Prod.snd) = V.zero →
    ∀ p, p ∈ terms → p.2 = V.zero) ∧

  (∀ (K : CharZeroField) (A : NGradedAlg K) (M : GmModule A) (a : HatAlg A) (m : HatMod M),
    hatEuler M (hatAct M a m) =
      hatAdd M (hatAct M (algEuler A a) m) (hatAct M a (hatEuler M m))) ∧

  (∀ (K : CharZeroField) (A : NGradedAlg K) (M : GmModule A) (d : Nat) (m : HatMod M),
    hatEuler M m = hatSmul M (kIntCast K (d : Int)) m ↔
      ∀ k : Nat, k ≠ d → m k = (M.deg k).zero) ∧

  (∀ (K : CharZeroField) (A : NGradedAlg K) (M N : GmModule A) (f : GmHom M N),
    ∃ Φ : FormalHom M N, ∀ m d, Φ.toFun m d = jStarMap f m d) ∧
  (∀ (K : CharZeroField) (A : NGradedAlg K) (M N : GmModule A) (f g : GmHom M N),
    (∀ m d, jStarMap f m d = jStarMap g m d) →
    ∀ d v, f.toFun d v = g.toFun d v) ∧

  (∀ (K : CharZeroField) (A : NGradedAlg K) (M N : GmModule A) (Φ : FormalHom M N),
    ∃ f : GmHom M N, ∀ m d, Φ.toFun m d = jStarMap f m d)

inductive InIdealPowerMod {K : CharZeroField} {A : NGradedAlg K} (M : GmModule A) :
    Nat → HatMod M → Prop
  | base (m : HatMod M) : InIdealPowerMod M 0 m
  | zero (r : Nat) : InIdealPowerMod M r (fun d => (M.deg d).zero)
  | add {r : Nat} {m₁ m₂ : HatMod M} :
      InIdealPowerMod M r m₁ → InIdealPowerMod M r m₂ → InIdealPowerMod M r (hatAdd M m₁ m₂)
  | step {r : Nat} (a : HatAlg A) {m : HatMod M} :
      a 0 = (A.deg 0).zero → InIdealPowerMod M r m → InIdealPowerMod M (r + 1) (hatAct M a m)

abbrev BiFPS (K : CharZeroField) := Nat → Nat → K.carrier

def biAdd (K : CharZeroField) (f g : BiFPS K) : BiFPS K :=
  fun i j => K.add (f i j) (g i j)

def biMul (K : CharZeroField) (f g : BiFPS K) : BiFPS K :=
  fun i j =>
    kSum K (i + 1) (fun a =>
      kSum K (j + 1) (fun b => K.mul (f a b) (g (i - a) (j - b))))

def biOne (K : CharZeroField) : BiFPS K :=
  fun i j => if i = 0 ∧ j = 0 then K.one else K.zero

def hypEuler (K : CharZeroField) (f : BiFPS K) : BiFPS K :=
  fun i j => K.mul (kIntCast K ((i : Int) - (j : Int))) (f i j)

def IsBiPoly (K : CharZeroField) (f : BiFPS K) : Prop :=
  ∃ N : Nat, ∀ i j : Nat, N ≤ i ∨ N ≤ j → f i j = K.zero

def Part3DiscretenessAndHyperbolicFailure : Prop :=

  (∀ (K : CharZeroField) (A : NGradedAlg K) (M : GmModule A) (r : Nat) (m : HatMod M),
    InIdealPowerMod M r m → ∀ d : Nat, d < r → m d = (M.deg d).zero) ∧

  (∀ (K : CharZeroField) (f g : BiFPS K),
    hypEuler K (biMul K f g) = biAdd K (biMul K (hypEuler K f) g) (biMul K f (hypEuler K g))) ∧

  (∀ (K : CharZeroField) (m : Nat),
    ∃ u : BiFPS K,
      IsBiPoly K u ∧
      u m m ≠ K.zero ∧
      (∀ i j, hypEuler K u i j = K.zero) ∧
      (∀ i j, i + j < 2 * m → u i j = K.zero)) ∧

  (∀ K : CharZeroField,
    ∃ (s invS : BiFPS K),
      (∀ i j, hypEuler K s i j = K.zero) ∧
      (∀ i j, hypEuler K invS i j = K.zero) ∧
      (∀ i j, biMul K invS s i j = biOne K i j) ∧
      (∀ i j, biMul K s invS i j = biOne K i j) ∧
      ¬ IsBiPoly K s)

theorem main :
    Part1Obstructions ∧
    Part2ContractingEquivalence ∧
    Part3DiscretenessAndHyperbolicFailure := by
  sorry

end OMA.S_mo_14805
