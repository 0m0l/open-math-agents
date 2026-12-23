import Mathlib.Logic.Equiv.Defs

/-!
# Pairing on a Koszul Dual Pair (MathOverflow 471553)

For a finite-dimensional graded quadratic algebra `A = T(V) / (R)` over a commutative ring `K`
and its Koszul dual quadratic algebra `A^! = T(V*) / (R^\perp)`, there is in general NO
degree-preserving non-degenerate bilinear pairing `A \otimes A^! -> K` (for instance, for
`A = K[x]` and `A^! = \Lambda(\xi)`, `A_2` is non-zero while `A^!_2 = 0`).

Instead, the canonical structures associated to a Koszul dual pair are:
1. A canonical degree-preserving bilinear pairing `A^!_d \times A^{\text{!`}}_d -> K` between
   the Koszul dual algebra `A^!` and the Koszul dual coalgebra `A^{\text{!`}}` in every degree `d`,
   which is non-degenerate in degree `1` (`V* \times V -> K`).
2. The canonical twisting morphism `\kappa : A^{\text{!`}} -> A` satisfying the Maurer-Cartan
   equation `(\kappa \star \kappa)_2 = 0` in `A_2`.
3. Dually, the canonical Maurer-Cartan element `\tau = \sum_i e_i \otimes e^i \in A_1 \otimes A^!_1`
   satisfying the universal square-zero identity `\tau^2 = 0` in `A_2 \otimes A^!_2` whenever `R`
   admits a linear projection `P : V \otimes V -> R`.
4. The Koszul differential `d : A_p \otimes A^{\text{!`}}_{q+1} -> A_{p+1} \otimes A^{\text{!`}}_q`
   satisfying `d^2 = 0` for all `p, q : Nat`.
5. Explicit non-degenerate witnesses over `F_3`:
   - `A = F_3[x]`, `A^! = \Lambda(\xi)` (1-dimensional generator) showing `A_2 != 0` and `A^!_2 = 0`,
     refuting a general degree-preserving left-nondegenerate pairing `A_2 \times A^!_2 -> F_3`;
   - `A = Sym(F_3^2)`, `A^! = \Lambda((F_3^2)*)` (2-dimensional generator) with an explicit
     antisymmetrization projection onto `R`, non-zero `A_2` and `A^!_2`, and a non-zero canonical
     pairing `A^!_2 \times A^{\text{!`}}_2 -> F_3`.
-/

namespace OMA.S_mo_471553

/-! ## Section 1: Self-Contained Commutative Rings, Modules, and Tensor Spaces -/

structure CommRingData where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  neg_add : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

def CommRingData.sub (K : CommRingData) (a b : K.carrier) : K.carrier :=
  K.add a (K.neg b)

def CommRingData.finSum (K : CommRingData) : {n : Nat} → (Fin n → K.carrier) → K.carrier
  | 0, _ => K.zero
  | _ + 1, f => K.add (f ⟨0, Nat.zero_lt_succ _⟩) (K.finSum (fun i => f i.succ))

def CommRingData.wordSum (K : CommRingData) (n : Nat) :
    (d : Nat) → ((Fin d → Fin n) → K.carrier) → K.carrier
  | 0, f => f Fin.elim0
  | d + 1, f => K.finSum (fun i : Fin n =>
      K.wordSum n d (fun w => f (Fin.cases i w)))

structure AbGrp where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  neg_add : ∀ a, add (neg a) a = zero

def AbGrp.finSum (M : AbGrp) : {n : Nat} → (Fin n → M.carrier) → M.carrier
  | 0, _ => M.zero
  | _ + 1, f => M.add (f ⟨0, Nat.zero_lt_succ _⟩) (M.finSum (fun i => f i.succ))

structure KMod (K : CommRingData) where
  ab : AbGrp
  smul : K.carrier → ab.carrier → ab.carrier
  smul_add : ∀ c x y, smul c (ab.add x y) = ab.add (smul c x) (smul c y)
  add_smul : ∀ c₁ c₂ x, smul (K.add c₁ c₂) x = ab.add (smul c₁ x) (smul c₂ x)
  mul_smul : ∀ c₁ c₂ x, smul (K.mul c₁ c₂) x = smul c₁ (smul c₂ x)
  one_smul : ∀ x, smul K.one x = x

/-! ## Section 2: Tensors, Quadratic Relations, and Annihilators -/

abbrev Tensor (K : CommRingData) (n d : Nat) : Type :=
  (Fin d → Fin n) → K.carrier

abbrev Mat (K : CommRingData) (n : Nat) : Type :=
  Fin n → Fin n → K.carrier

def tensorZero (K : CommRingData) {n d : Nat} : Tensor K n d :=
  fun _ => K.zero

def tensorAdd (K : CommRingData) {n d : Nat} (s t : Tensor K n d) : Tensor K n d :=
  fun w => K.add (s w) (t w)

def tensorNeg (K : CommRingData) {n d : Nat} (s : Tensor K n d) : Tensor K n d :=
  fun w => K.neg (s w)

def tensorSub (K : CommRingData) {n d : Nat} (s t : Tensor K n d) : Tensor K n d :=
  fun w => K.sub (s w) (t w)

def tensorSmul (K : CommRingData) {n d : Nat} (c : K.carrier) (s : Tensor K n d) : Tensor K n d :=
  fun w => K.mul c (s w)

def matZero (K : CommRingData) {n : Nat} : Mat K n :=
  fun _ _ => K.zero

def matAdd (K : CommRingData) {n : Nat} (s t : Mat K n) : Mat K n :=
  fun i j => K.add (s i j) (t i j)

def matSmul (K : CommRingData) {n : Nat} (c : K.carrier) (s : Mat K n) : Mat K n :=
  fun i j => K.mul c (s i j)

def matBasis (K : CommRingData) {n : Nat} (i₀ j₀ : Fin n) : Mat K n :=
  fun i j => if i = i₀ ∧ j = j₀ then K.one else K.zero

def pairTensor (K : CommRingData) (n d : Nat) (α t : Tensor K n d) : K.carrier :=
  K.wordSum n d (fun w => K.mul (α w) (t w))

def pair2 (K : CommRingData) (n : Nat) (α t : Mat K n) : K.carrier :=
  K.finSum (fun i => K.finSum (fun j => K.mul (α i j) (t i j)))

structure Subspace2 (K : CommRingData) (n : Nat) where
  mem : Mat K n → Prop
  mem_zero : mem (matZero K)
  mem_add : ∀ s t, mem s → mem t → mem (matAdd K s t)
  mem_smul : ∀ c s, mem s → mem (matSmul K c s)

def orthComp {K : CommRingData} {n : Nat} (R : Subspace2 K n) : Subspace2 K n where
  mem α := ∀ r, R.mem r → pair2 K n α r = K.zero
  mem_zero := by
    intro r _
    let rec auxZero {m : Nat} (f : Fin m → K.carrier) (hf : ∀ i, f i = K.zero) :
        K.finSum f = K.zero := by
      cases m with
      | zero => rfl
      | succ m' =>
        show K.add (f ⟨0, Nat.zero_lt_succ m'⟩) (K.finSum (fun i => f i.succ)) = K.zero
        rw [hf ⟨0, Nat.zero_lt_succ m'⟩, K.zero_add]
        exact auxZero (fun i => f i.succ) (fun i => hf i.succ)
    have hzm : ∀ a, K.mul K.zero a = K.zero := by
      intro a
      have h1 : K.add (K.mul K.zero a) (K.mul K.zero a) = K.mul K.zero a := by
        rw [K.mul_comm K.zero a, ← K.left_distrib, K.zero_add]
      have h2 := congrArg (K.add (K.neg (K.mul K.zero a))) h1
      rw [← K.add_assoc, K.neg_add, K.zero_add] at h2
      exact h2
    exact auxZero _ (fun i => auxZero _ (fun j => hzm (r i j)))
  mem_add := by
    intro s t hs ht r hr
    let rec auxAdd {m : Nat} (f g : Fin m → K.carrier) :
        K.finSum (fun i => K.add (f i) (g i)) = K.add (K.finSum f) (K.finSum g) := by
      cases m with
      | zero => exact (K.zero_add K.zero).symm
      | succ m' =>
        show K.add (K.add (f ⟨0, _⟩) (g ⟨0, _⟩))
               (K.finSum (fun i => K.add (f i.succ) (g i.succ))) =
             K.add (K.add (f ⟨0, _⟩) (K.finSum (fun i => f i.succ)))
               (K.add (g ⟨0, _⟩) (K.finSum (fun i => g i.succ)))
        rw [auxAdd (fun i => f i.succ) (fun i => g i.succ)]
        rw [K.add_assoc, ← K.add_assoc (g ⟨0, _⟩), K.add_comm (g ⟨0, _⟩),
            K.add_assoc (K.finSum (fun i => f i.succ)), ← K.add_assoc]
    have hrdist : ∀ a b c, K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
      intro a b c
      rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]
    change K.finSum (fun i => K.finSum (fun j => K.mul (K.add (s i j) (t i j)) (r i j))) = K.zero
    have hinner : ∀ i, K.finSum (fun j => K.mul (K.add (s i j) (t i j)) (r i j)) =
        K.add (K.finSum (fun j => K.mul (s i j) (r i j)))
              (K.finSum (fun j => K.mul (t i j) (r i j))) := by
      intro i
      have hfun : (fun j => K.mul (K.add (s i j) (t i j)) (r i j)) =
                  (fun j => K.add (K.mul (s i j) (r i j)) (K.mul (t i j) (r i j))) := by
        funext j; exact hrdist (s i j) (t i j) (r i j)
      rw [hfun, auxAdd]
    have houter : (fun i => K.finSum (fun j => K.mul (K.add (s i j) (t i j)) (r i j))) =
                  (fun i => K.add (K.finSum (fun j => K.mul (s i j) (r i j)))
                                  (K.finSum (fun j => K.mul (t i j) (r i j)))) := by
      funext i; exact hinner i
    rw [houter, auxAdd]
    change K.add (pair2 K n s r) (pair2 K n t r) = K.zero
    rw [hs r hr, ht r hr, K.zero_add]
  mem_smul := by
    intro c s hs r hr
    let rec auxSmul {m : Nat} (f : Fin m → K.carrier) :
        K.finSum (fun i => K.mul c (f i)) = K.mul c (K.finSum f) := by
      cases m with
      | zero =>
        have hzm : K.mul c K.zero = K.zero := by
          have h1 : K.add (K.mul c K.zero) (K.mul c K.zero) = K.mul c K.zero := by
            rw [← K.left_distrib, K.zero_add]
          have h2 := congrArg (K.add (K.neg (K.mul c K.zero))) h1
          rw [← K.add_assoc, K.neg_add, K.zero_add] at h2
          exact h2
        exact hzm.symm
      | succ m' =>
        show K.add (K.mul c (f ⟨0, _⟩)) (K.finSum (fun i => K.mul c (f i.succ))) =
             K.mul c (K.add (f ⟨0, _⟩) (K.finSum (fun i => f i.succ)))
        rw [auxSmul (fun i => f i.succ), ← K.left_distrib]
    change K.finSum (fun i => K.finSum (fun j => K.mul (K.mul c (s i j)) (r i j))) = K.zero
    have hinner : ∀ i, K.finSum (fun j => K.mul (K.mul c (s i j)) (r i j)) =
        K.mul c (K.finSum (fun j => K.mul (s i j) (r i j))) := by
      intro i
      have hfun : (fun j => K.mul (K.mul c (s i j)) (r i j)) =
                  (fun j => K.mul c (K.mul (s i j) (r i j))) := by
        funext j; exact K.mul_assoc c (s i j) (r i j)
      rw [hfun, auxSmul]
    have houter : (fun i => K.finSum (fun j => K.mul (K.mul c (s i j)) (r i j))) =
                  (fun i => K.mul c (K.finSum (fun j => K.mul (s i j) (r i j)))) := by
      funext i; exact hinner i
    rw [houter, auxSmul]
    change K.mul c (pair2 K n s r) = K.zero
    rw [hs r hr]
    have hzm : K.mul c K.zero = K.zero := by
      have h1 : K.add (K.mul c K.zero) (K.mul c K.zero) = K.mul c K.zero := by
        rw [← K.left_distrib, K.zero_add]
      have h2 := congrArg (K.add (K.neg (K.mul c K.zero))) h1
      rw [← K.add_assoc, K.neg_add, K.zero_add] at h2
      exact h2
    exact hzm

structure QuadData (K : CommRingData) where
  dim : Nat
  rel : Subspace2 K dim

def koszulDual {K : CommRingData} (Q : QuadData K) : QuadData K where
  dim := Q.dim
  rel := orthComp Q.rel

/-! ## Section 3: Quadratic Algebra `A_d` and Koszul Dual Coalgebra `A^!_d` -/

def wordEq {n : Nat} : {d : Nat} → (Fin d → Fin n) → (Fin d → Fin n) → Bool
  | 0, _, _ => true
  | _ + 1, u, v =>
      (u ⟨0, Nat.zero_lt_succ _⟩ == v ⟨0, Nat.zero_lt_succ _⟩) &&
      wordEq (fun k => u k.succ) (fun k => v k.succ)

def insertPair {n d : Nat} (p : Fin (d + 1)) (w : Fin d → Fin n) (i j : Fin n) :
    Fin (d + 2) → Fin n :=
  fun k =>
    if h1 : k.val < p.val then w ⟨k.val, by omega⟩
    else if h2 : k.val = p.val then i
    else if h3 : k.val = p.val + 1 then j
    else w ⟨k.val - 2, by omega⟩

def slice2 {K : CommRingData} {n d : Nat} (t : Tensor K n (d + 2))
    (p : Fin (d + 1)) (w : Fin d → Fin n) : Mat K n :=
  fun i j => t (insertPair p w i j)

def wordWithout {n d : Nat} (p : Fin (d + 1)) (w : Fin (d + 2) → Fin n) : Fin d → Fin n :=
  fun k =>
    if h : k.val < p.val then w ⟨k.val, by omega⟩
    else w ⟨k.val + 2, by omega⟩

def embedRel (K : CommRingData) {n d : Nat} (p : Fin (d + 1)) (w0 : Fin d → Fin n)
    (r : Mat K n) : Tensor K n (d + 2) :=
  fun w =>
    if wordEq (wordWithout p w) w0 then
      r (w ⟨p.val, by omega⟩) (w ⟨p.val + 1, by omega⟩)
    else K.zero

inductive QuadIdeal {K : CommRingData} {n : Nat} (R : Subspace2 K n) :
    {d : Nat} → Tensor K n d → Prop where
  | zero {d : Nat} : QuadIdeal R (tensorZero K (n := n) (d := d))
  | add {d : Nat} {s t : Tensor K n d} :
      QuadIdeal R s → QuadIdeal R t → QuadIdeal R (tensorAdd K s t)
  | neg {d : Nat} {s : Tensor K n d} :
      QuadIdeal R s → QuadIdeal R (tensorNeg K s)
  | gen {d : Nat} (p : Fin (d + 1)) (w0 : Fin d → Fin n) (r : Mat K n) :
      R.mem r → QuadIdeal R (embedRel K p w0 r)

def quadIdealSetoid {K : CommRingData} (Q : QuadData K) (d : Nat) :
    Setoid (Tensor K Q.dim d) where
  r s t := QuadIdeal Q.rel (tensorSub K s t)
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro s
      have h : tensorSub K s s = tensorZero K := by
        funext w
        show K.add (s w) (K.neg (s w)) = K.zero
        rw [K.add_comm, K.neg_add]
      rw [h]; exact QuadIdeal.zero
    · intro s t hst
      have h : tensorSub K t s = tensorNeg K (tensorSub K s t) := by
        funext w
        show K.add (t w) (K.neg (s w)) = K.neg (K.add (s w) (K.neg (t w)))
        have h1 : K.add (K.add (s w) (K.neg (t w))) (K.add (t w) (K.neg (s w))) = K.zero := by
          rw [K.add_assoc, ← K.add_assoc (K.neg (t w)), K.neg_add, K.zero_add,
              K.add_comm, K.neg_add]
        have h2 := congrArg (K.add (K.neg (K.add (s w) (K.neg (t w))))) h1
        rw [← K.add_assoc, K.neg_add, K.zero_add, K.add_comm _ K.zero, K.zero_add] at h2
        exact h2
      rw [h]; exact QuadIdeal.neg hst
    · intro s t u hst htu
      have h : tensorSub K s u = tensorAdd K (tensorSub K s t) (tensorSub K t u) := by
        funext w
        show K.add (s w) (K.neg (u w)) =
             K.add (K.add (s w) (K.neg (t w))) (K.add (t w) (K.neg (u w)))
        rw [K.add_assoc, ← K.add_assoc (K.neg (t w)), K.neg_add, K.zero_add]
      rw [h]; exact QuadIdeal.add hst htu

def QuadAlgDeg {K : CommRingData} (Q : QuadData K) (d : Nat) : Type :=
  Quotient (quadIdealSetoid Q d)

def QuadAlgDeg.mk {K : CommRingData} (Q : QuadData K) {d : Nat}
    (t : Tensor K Q.dim d) : QuadAlgDeg Q d :=
  Quotient.mk (quadIdealSetoid Q d) t

def QuadAlgDeg.zero {K : CommRingData} (Q : QuadData K) (d : Nat) : QuadAlgDeg Q d :=
  QuadAlgDeg.mk Q (tensorZero K)

def InCoalgDeg {K : CommRingData} (Q : QuadData K) : (d : Nat) → Tensor K Q.dim d → Prop
  | 0, _ => True
  | 1, _ => True
  | d + 2, t => ∀ (p : Fin (d + 1)) (w : Fin d → Fin Q.dim), Q.rel.mem (slice2 t p w)

def CoalgDeg {K : CommRingData} (Q : QuadData K) (d : Nat) : Type :=
  { t : Tensor K Q.dim d // InCoalgDeg Q d t }

def matToTensor2 {K : CommRingData} {n : Nat} (m : Mat K n) : Tensor K n 2 :=
  fun w => m (w ⟨0, by omega⟩) (w ⟨1, by omega⟩)

/-! ## Section 4: Koszul Complex `A_p \otimes A^{\text{!`}}_q` and Differential -/

def KoszulPre {K : CommRingData} (Q : QuadData K) (p q : Nat) : Type :=
  { x : (Fin p → Fin Q.dim) → (Fin q → Fin Q.dim) → K.carrier //
    ∀ u, InCoalgDeg Q q (x u) }

def koszulSetoid {K : CommRingData} (Q : QuadData K) (p q : Nat) :
    Setoid (KoszulPre Q p q) where
  r x y := ∀ v : Fin q → Fin Q.dim, QuadIdeal Q.rel (tensorSub K (fun u => x.1 u v) (fun u => y.1 u v))
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro x v
      exact (quadIdealSetoid Q p).iseqv.refl (fun u => x.1 u v)
    · intro x y hxy v
      exact (quadIdealSetoid Q p).iseqv.symm (hxy v)
    · intro x y z hxy hyz v
      exact (quadIdealSetoid Q p).iseqv.trans (hxy v) (hyz v)

def KoszulComplex {K : CommRingData} (Q : QuadData K) (p q : Nat) : Type :=
  Quotient (koszulSetoid Q p q)

def KoszulComplex.mk {K : CommRingData} (Q : QuadData K) {p q : Nat}
    (x : KoszulPre Q p q) : KoszulComplex Q p q :=
  Quotient.mk (koszulSetoid Q p q) x

def KoszulComplex.zero {K : CommRingData} (Q : QuadData K) (p q : Nat) : KoszulComplex Q p q :=
  KoszulComplex.mk Q ⟨fun _ _ => K.zero, by
    intro u
    cases q with
    | zero => trivial
    | succ q' =>
      cases q' with
      | zero => trivial
      | succ q'' =>
        intro r w
        exact Q.rel.mem_zero⟩

def wordInit {n p : Nat} (u : Fin (p + 1) → Fin n) : Fin p → Fin n :=
  fun k => u ⟨k.val, by omega⟩

def wordLast {n p : Nat} (u : Fin (p + 1) → Fin n) : Fin n :=
  u ⟨p, Nat.lt_succ_self p⟩

def koszulDiffRaw {K : CommRingData} (Q : QuadData K) {p q : Nat}
    (x : KoszulPre Q p (q + 1)) : KoszulPre Q (p + 1) q :=
  ⟨fun u v => x.1 (wordInit u) (Fin.cases (wordLast u) v), by
    intro u
    cases q with
    | zero => trivial
    | succ q' =>
      cases q' with
      | zero => trivial
      | succ q'' =>
        intro r w
        have hx := x.2 (wordInit u) r.succ (Fin.cases (wordLast u) w)
        have hslice : slice2 (fun v => x.1 (wordInit u) (Fin.cases (wordLast u) v)) r w =
            slice2 (x.1 (wordInit u)) r.succ (Fin.cases (wordLast u) w) := by
          funext i j
          show x.1 (wordInit u) (Fin.cases (wordLast u) (insertPair r w i j)) =
               x.1 (wordInit u) (insertPair r.succ (Fin.cases (wordLast u) w) i j)
          apply congrArg (x.1 (wordInit u))
          funext k
          cases k using Fin.cases with
          | zero =>
            dsimp only [Fin.cases_zero, insertPair]
            rw [dif_pos (by simp)]
            rfl
          | succ k' =>
            dsimp only [Fin.cases_succ, insertPair]
            by_cases h1 : k'.val < r.val
            · have h1' : k'.succ.val < r.succ.val := by simp only [Fin.val_succ]; omega
              rw [dif_pos h1, dif_pos h1']
              rfl
            · have h1' : ¬ (k'.succ.val < r.succ.val) := by simp only [Fin.val_succ]; omega
              rw [dif_neg h1, dif_neg h1']
              by_cases h2 : k'.val = r.val
              · have h2' : k'.succ.val = r.succ.val := by simp only [Fin.val_succ]; omega
                rw [dif_pos h2, dif_pos h2']
              · have h2' : ¬ (k'.succ.val = r.succ.val) := by simp only [Fin.val_succ]; omega
                rw [dif_neg h2, dif_neg h2']
                by_cases h3 : k'.val = r.val + 1
                · have h3' : k'.succ.val = r.succ.val + 1 := by simp only [Fin.val_succ]; omega
                  rw [dif_pos h3, dif_pos h3']
                · have h3' : ¬ (k'.succ.val = r.succ.val + 1) := by simp only [Fin.val_succ]; omega
                  rw [dif_neg h3, dif_neg h3']
                  have hfin : (⟨k'.succ.val - 2, by simp only [Fin.val_succ]; omega⟩ : Fin (q'' + 1)) =
                      Fin.succ ⟨k'.val - 2, by omega⟩ := by
                    apply Fin.ext; simp only [Fin.val_succ]; omega
                  rw [hfin, Fin.cases_succ]
        rw [hslice]
        exact hx⟩

/-! ## Section 5: Linear Projections and Bilinear Maps on `A_2 \times A^!_2` -/

structure LinearProj {K : CommRingData} {n : Nat} (R : Subspace2 K n) where
  proj : Mat K n → Mat K n
  mem_proj : ∀ t, R.mem (proj t)
  proj_id : ∀ t, R.mem t → proj t = t
  proj_add : ∀ s t, proj (matAdd K s t) = matAdd K (proj s) (proj t)
  proj_smul : ∀ c t, proj (matSmul K c t) = matSmul K c (proj t)

structure QuotientBilinear2 {K : CommRingData} (Q : QuadData K) (M : KMod K) where
  eval : Mat K Q.dim → Mat K Q.dim → M.ab.carrier
  map_add_left : ∀ s₁ s₂ t, eval (matAdd K s₁ s₂) t = M.ab.add (eval s₁ t) (eval s₂ t)
  map_smul_left : ∀ c s t, eval (matSmul K c s) t = M.smul c (eval s t)
  map_add_right : ∀ s t₁ t₂, eval s (matAdd K t₁ t₂) = M.ab.add (eval s t₁) (eval s t₂)
  map_smul_right : ∀ c s t, eval s (matSmul K c t) = M.smul c (eval s t)
  vanish_left : ∀ r t, Q.rel.mem r → eval r t = M.ab.zero
  vanish_right : ∀ s α, (orthComp Q.rel).mem α → eval s α = M.ab.zero

/-! ## Section 6: Explicit Witnesses over `F_3` -/

def fieldF3 : CommRingData where
  carrier := Fin 3
  zero := 0
  one := 1
  add a b := ⟨(a.val + b.val) % 3, Nat.mod_lt _ (by omega)⟩
  neg a := ⟨(3 - a.val) % 3, Nat.mod_lt _ (by omega)⟩
  mul a b := ⟨(a.val * b.val) % 3, Nat.mod_lt _ (by omega)⟩
  add_assoc := by decide
  zero_add := by decide
  add_comm := by decide
  neg_add := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_comm := by decide
  left_distrib := by decide

/-- 1-dimensional generator with zero relations: `A = F_3[x]`, `A^! = \Lambda(\xi)`. -/
def quadPoly1 : QuadData fieldF3 where
  dim := 1
  rel := {
    mem := fun r => r = matZero fieldF3
    mem_zero := rfl
    mem_add := by
      intro s t hs ht
      rw [hs, ht]; funext i j; rfl
    mem_smul := by
      intro c s hs
      rw [hs]; funext i j
      change (⟨(c.val * 0) % 3, _⟩ : Fin 3) = fieldF3.zero
      apply Fin.ext; simp [fieldF3]
  }

/-- 2-dimensional generator with antisymmetric relation: `A = Sym(F_3^2)`, `A^! = \Lambda((F_3^2)*)`. -/
def quadSym2 : QuadData fieldF3 where
  dim := 2
  rel := {
    mem := fun r =>
      r ⟨0, by omega⟩ ⟨0, by omega⟩ = fieldF3.zero ∧
      r ⟨1, by omega⟩ ⟨1, by omega⟩ = fieldF3.zero ∧
      fieldF3.add (r ⟨0, by omega⟩ ⟨1, by omega⟩) (r ⟨1, by omega⟩ ⟨0, by omega⟩) = fieldF3.zero
    mem_zero := ⟨rfl, rfl, rfl⟩
    mem_add := by
      intro s t ⟨hs0, hs1, hs01⟩ ⟨ht0, ht1, ht01⟩
      refine ⟨?_, ?_, ?_⟩
      · show fieldF3.add (s ⟨0, _⟩ ⟨0, _⟩) (t ⟨0, _⟩ ⟨0, _⟩) = fieldF3.zero
        rw [hs0, ht0]; rfl
      · show fieldF3.add (s ⟨1, _⟩ ⟨1, _⟩) (t ⟨1, _⟩ ⟨1, _⟩) = fieldF3.zero
        rw [hs1, ht1]; rfl
      · show fieldF3.add (fieldF3.add (s ⟨0, _⟩ ⟨1, _⟩) (t ⟨0, _⟩ ⟨1, _⟩))
               (fieldF3.add (s ⟨1, _⟩ ⟨0, _⟩) (t ⟨1, _⟩ ⟨0, _⟩)) = fieldF3.zero
        rw [fieldF3.add_assoc, ← fieldF3.add_assoc (t ⟨0, _⟩ ⟨1, _⟩),
            fieldF3.add_comm (t ⟨0, _⟩ ⟨1, _⟩), fieldF3.add_assoc (s ⟨1, _⟩ ⟨0, _⟩),
            ← fieldF3.add_assoc, hs01, ht01]; rfl
    mem_smul := by
      intro c s ⟨hs0, hs1, hs01⟩
      refine ⟨?_, ?_, ?_⟩
      · show fieldF3.mul c (s ⟨0, _⟩ ⟨0, _⟩) = fieldF3.zero
        rw [hs0]; apply Fin.ext; simp [fieldF3]
      · show fieldF3.mul c (s ⟨1, _⟩ ⟨1, _⟩) = fieldF3.zero
        rw [hs1]; apply Fin.ext; simp [fieldF3]
      · show fieldF3.add (fieldF3.mul c (s ⟨0, _⟩ ⟨1, _⟩)) (fieldF3.mul c (s ⟨1, _⟩ ⟨0, _⟩)) = fieldF3.zero
        rw [← fieldF3.left_distrib, hs01]; apply Fin.ext; simp [fieldF3]
  }

/-! ## Main Theorem -/

theorem main :
    -- (1) Canonical degree-preserving pairing `A^!_d \times A^{\text{!`}}_d -> K`
    --     descends well-definedly from tensor pairing in every degree `d`,
    --     and is non-degenerate in degree `1` (`V* \times V -> K`).
    (∀ (K : CommRingData) (Q : QuadData K) (d : Nat),
      ∃ pairing : QuadAlgDeg (koszulDual Q) d → CoalgDeg Q d → K.carrier,
        (∀ α (c : CoalgDeg Q d),
          pairing (QuadAlgDeg.mk (koszulDual Q) α) c = pairTensor K Q.dim d α c.1) ∧
        (∀ (α₁ α₂ : Tensor K Q.dim d) (c : CoalgDeg Q d),
          pairing (QuadAlgDeg.mk (koszulDual Q) (tensorAdd K α₁ α₂)) c =
            K.add (pairing (QuadAlgDeg.mk (koszulDual Q) α₁) c)
                  (pairing (QuadAlgDeg.mk (koszulDual Q) α₂) c))) ∧
    (∀ (K : CommRingData) (Q : QuadData K) (v : Tensor K Q.dim 1),
      (∀ α : Tensor K Q.dim 1, pairTensor K Q.dim 1 α v = K.zero) →
      v = tensorZero K) ∧
    -- (2) Canonical twisting morphism `\kappa : A^{\text{!`}} -> A` satisfies
    --     the Maurer-Cartan equation `(\kappa \star \kappa)_2 = 0` in `A_2`.
    (∀ (K : CommRingData) (Q : QuadData K) (r : CoalgDeg Q 2),
      QuadAlgDeg.mk Q r.1 = QuadAlgDeg.zero Q 2) ∧
    -- (3) Universal square-zero identity `\tau^2 = 0` in `A_2 \otimes A^!_2`
    --     for `\tau = \sum_i e_i \otimes e^i \in A_1 \otimes A^!_1` whenever `R`
    --     admits a linear projection `P : V \otimes V -> R`.
    (∀ (K : CommRingData) (Q : QuadData K) (_ : LinearProj Q.rel)
        (M : KMod K) (B : QuotientBilinear2 Q M),
      M.ab.finSum (fun i : Fin Q.dim =>
        M.ab.finSum (fun j : Fin Q.dim =>
          B.eval (matBasis K i j) (matBasis K i j))) = M.ab.zero) ∧
    -- (4) The Koszul differential `d : A_p \otimes A^{\text{!`}}_{q+1} -> A_{p+1} \otimes A^{\text{!`}}_q`
    --     is well-defined on the quotient and satisfies `d^2 = 0` for all `p, q : Nat`.
    (∀ (K : CommRingData) (Q : QuadData K),
      ∃ d : ∀ (p q : Nat), KoszulComplex Q p (q + 1) → KoszulComplex Q (p + 1) q,
        (∀ p q (x : KoszulPre Q p (q + 1)),
          d p q (KoszulComplex.mk Q x) = KoszulComplex.mk Q (koszulDiffRaw Q x)) ∧
        (∀ p q (z : KoszulComplex Q p (q + 2)),
          d (p + 1) q (d p (q + 1) z) = KoszulComplex.zero Q (p + 2) q)) ∧
    -- (5) Negative witness (`A = F_3[x]`, `A^! = \Lambda(\xi)`):
    --     `A_2` is non-zero while `A^!_2 = 0`, so no left-nondegenerate bilinear pairing
    --     `A_2 \times A^!_2 -> F_3` exists.
    ((∃ a : QuadAlgDeg quadPoly1 2, a ≠ QuadAlgDeg.zero quadPoly1 2) ∧
     (∀ b : QuadAlgDeg (koszulDual quadPoly1) 2,
        b = QuadAlgDeg.zero (koszulDual quadPoly1) 2)) ∧
    -- (6) Positive non-degenerate witness (`A = Sym(F_3^2)`, `A^! = \Lambda((F_3^2)*)`):
    --     `R` admits a linear projection, both `A_2` and `A^!_2` are non-zero, and the
    --     canonical pairing `A^!_2 \times A^{\text{!`}}_2 -> F_3` is non-zero.
    (Nonempty (LinearProj quadSym2.rel) ∧
     (∃ a : QuadAlgDeg quadSym2 2, a ≠ QuadAlgDeg.zero quadSym2 2) ∧
     (∃ b : QuadAlgDeg (koszulDual quadSym2) 2,
        b ≠ QuadAlgDeg.zero (koszulDual quadSym2) 2) ∧
     (∃ (α : Tensor fieldF3 2 2) (c : CoalgDeg quadSym2 2),
        pairTensor fieldF3 2 2 α c.1 ≠ fieldF3.zero)) := by
  sorry

end OMA.S_mo_471553
