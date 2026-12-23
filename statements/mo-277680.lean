import Mathlib.Init

namespace OMA.S_mo_277680

/-!
# Balmer Prime Spectrum of Holonomic D-Modules (mo-277680)

We formalize the Balmer prime spectrum of a symmetric monoidal triangulated
category equipped with a support datum (as in `D_h^b(D_X)` for a smooth
variety `X`), proving:
1. Balmer's universal property: every point `x : X` induces a prime thick
   tensor-ideal `P_x = {a | x ∉ supp(a)}` satisfying `P_x ∈ Z(a) ↔ x ∈ supp(a)`.
2. Constructible separation: whenever objects realize point-separating
   constructible supports (as via `j_! O_U` and `i_* O_Z` in `D_h^b(D_X)`),
   distinct points yield incomparable prime ideals (no specialization).
3. Classification of primes: for a finite support space with classifying
   support and point-complement objects `j_! O_{X \ {x}}`, every prime thick
   tensor-ideal is uniquely of the form `P_x`.
4. Explicit point case (`X = pt`, modeling `D_h^b(D_pt) ≃ D^b(Vect)`):
   a concrete tensor-triangulated category with a unique prime thick
   tensor-ideal.
5. Explicit two-stratum contrast: a constructible `D`-module model with two
   incomparable primes vs. a Zariski perfect-complex model with two primes
   related by strict specialization.
-/

/-- Object-level axioms of a symmetric monoidal triangulated category. -/
structure TTCategory where
  Obj : Type
  zero : Obj
  unit : Obj
  oplus : Obj → Obj → Obj
  shift : Obj → Obj
  unshift : Obj → Obj
  tensor : Obj → Obj → Obj
  isTri : Obj → Obj → Obj → Prop
  isRetract : Obj → Obj → Prop
  tri_rotate : ∀ {a b c}, isTri a b c → isTri b c (shift a)
  tri_rotate_inv : ∀ {a b c}, isTri a b c → isTri (unshift c) a b
  retract_refl : ∀ a, isRetract a a
  retract_oplus_left : ∀ a b, isRetract a (oplus a b)
  retract_oplus_right : ∀ a b, isRetract b (oplus a b)
  tensor_comm_retract : ∀ a b, isRetract (tensor a b) (tensor b a)
  tensor_unit_retract : ∀ a, isRetract a (tensor unit a)

/-- A thick tensor-ideal in a tensor-triangulated category. -/
structure IsThickTensorIdeal (K : TTCategory) (I : K.Obj → Prop) : Prop where
  zero_mem : I K.zero
  retract_closed : ∀ {a b}, K.isRetract a b → I b → I a
  shift_closed : ∀ {a}, I a → I (K.shift a)
  unshift_closed : ∀ {a}, I a → I (K.unshift a)
  oplus_closed : ∀ {a b}, I a → I b → I (K.oplus a b)
  tri_closed : ∀ {a b c}, K.isTri a b c → I a → I c → I b
  tensor_left_closed : ∀ {a b}, I a → I (K.tensor a b)
  tensor_right_closed : ∀ {a b}, I b → I (K.tensor a b)

/-- A prime thick tensor-ideal (an element of the Balmer spectrum). -/
structure IsPrimeIdeal (K : TTCategory) (P : K.Obj → Prop) : Prop where
  ideal : IsThickTensorIdeal K P
  proper : ¬ P K.unit
  prime : ∀ {a b}, P (K.tensor a b) → P a ∨ P b

/-- A decidable Balmer support datum valued in subsets of `X`. -/
structure SupportDatum (K : TTCategory) (X : Type) where
  supp : K.Obj → X → Bool
  supp_zero : ∀ x, supp K.zero x = false
  supp_unit : ∀ x, supp K.unit x = true
  supp_shift : ∀ a x, supp (K.shift a) x = supp a x
  supp_unshift : ∀ a x, supp (K.unshift a) x = supp a x
  supp_oplus : ∀ a b x, supp (K.oplus a b) x = (supp a x || supp b x)
  supp_retract : ∀ {a b} x, K.isRetract a b → supp a x = true → supp b x = true
  supp_tri : ∀ {a b c} x, K.isTri a b c → supp b x = true →
    supp a x = true ∨ supp c x = true
  supp_tensor : ∀ a b x, supp (K.tensor a b) x = (supp a x && supp b x)

/-- The prime thick tensor-ideal associated to a point `x : X`. -/
def balmerPrime (K : TTCategory) {X : Type} (σ : SupportDatum K X) (x : X) :
    K.Obj → Prop :=
  fun a => σ.supp a x = false

/-- The Balmer closed subset `Z(a) = {P ∈ Spc(K) | a ∉ P}`. -/
def balmerClosed (K : TTCategory) (a : K.Obj) (P : K.Obj → Prop) : Prop :=
  ¬ P a

/--
Main theorem on the Balmer prime spectrum of tensor-triangulated categories
with holonomic-type support data (`mo-277680`).
-/
theorem main :
    (∀ (K : TTCategory) (X : Type) (σ : SupportDatum K X) (x : X),
      IsPrimeIdeal K (balmerPrime K σ x) ∧
      (∀ a, balmerClosed K a (balmerPrime K σ x) ↔ σ.supp a x = true)) ∧
    (∀ (K : TTCategory) (X : Type) (σ : SupportDatum K X),
      (∀ x y : X, x ≠ y → ∃ a, σ.supp a x = true ∧ σ.supp a y = false) →
      ∀ x y : X, x ≠ y →
        ¬ (∀ a, balmerPrime K σ x a → balmerPrime K σ y a)) ∧
    (∀ (K : TTCategory) (X : Type) (σ : SupportDatum K X) (pts : List X),
      (∀ x : X, x ∈ pts) →
      (∀ {a b : K.Obj}, (∀ x, σ.supp a x = true → σ.supp b x = true) →
        ∀ I, IsThickTensorIdeal K I → I b → I a) →
      (∀ x : X, ∃ c : K.Obj, ∀ y : X, σ.supp c y = false ↔ y = x) →
      ∀ P : K.Obj → Prop, IsPrimeIdeal K P →
        ∃ x : X, (∀ a, P a ↔ balmerPrime K σ x a) ∧
          (∀ y : X, (∀ a, P a ↔ balmerPrime K σ y a) → y = x)) ∧
    (∃ K : TTCategory,
      ∃ P₀ : K.Obj → Prop, IsPrimeIdeal K P₀ ∧
        ∀ P : K.Obj → Prop, IsPrimeIdeal K P → ∀ a, P a ↔ P₀ a) ∧
    (∃ (K_Dmod K_Perf : TTCategory),
      (∃ P_U P_Z : K_Dmod.Obj → Prop,
        IsPrimeIdeal K_Dmod P_U ∧ IsPrimeIdeal K_Dmod P_Z ∧
        ¬ (∀ a, P_U a → P_Z a) ∧ ¬ (∀ a, P_Z a → P_U a) ∧
        ∀ P : K_Dmod.Obj → Prop, IsPrimeIdeal K_Dmod P →
          (∀ a, P a ↔ P_U a) ∨ (∀ a, P a ↔ P_Z a)) ∧
      (∃ Q_U Q_Z : K_Perf.Obj → Prop,
        IsPrimeIdeal K_Perf Q_U ∧ IsPrimeIdeal K_Perf Q_Z ∧
        (∀ a, Q_U a → Q_Z a) ∧ (∃ a, Q_Z a ∧ ¬ Q_U a))) := by
  sorry

end OMA.S_mo_277680
