import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1_H2_R1

/- # Tangent spans at all 91 starts for matching positive even gaps

The cases range over even first dimension a from 4 through 12. Each
point count is the dimension prediction at a required width. Ordinary
and coupled augmented splits reduce the starts to matrix tests and
an explicit two by two by three fiber configuration. Shared subtrees
are named. Short single-use chains are written directly at their
parent. The final theorem is FriedlandRectangles.spans_all.

The rank problem is Friedland, Conjecture 5.1, arXiv 0805.3777.
The ordinary split uses Abo, Ottaviani and Peterson, Theorem 3.5,
arXiv math/0607191. -/

namespace CriticalTensor

def Spans (a b c r : ℕ) : Prop :=
  ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

end CriticalTensor

namespace CriticalTensor.Growth

open MvPolynomial

/-- A single surjective specialization gives a polynomial whose nonvanishing
guarantees surjectivity. Its determinant uses a fixed right inverse at that point. -/
lemma surjectivity_polynomial {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (M : Matrix I J (MvPolynomial V ℂ)) (x₀ : V → ℂ)
    (h₀ : Function.Surjective (M.map (eval x₀)).mulVec) :
    ∃ Q : MvPolynomial V ℂ, Q ≠ 0 ∧ ∀ x : V → ℂ,
      eval x Q ≠ 0 → Function.Surjective (M.map (eval x)).mulVec := by
  obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp h₀
  let D := M * B.map (C : ℂ →+* MvPolynomial V ℂ)
  have specialize (x : V → ℂ) : eval x D.det = (M.map (eval x) * B).det := by
    have hconst : (B.map (C : ℂ →+* MvPolynomial V ℂ)).map (eval x) = B := by
      ext i j
      simp [Matrix.map_apply]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, show D = _ from rfl, Matrix.map_mul, hconst]
  have hvalue : eval x₀ D.det = 1 := by rw [specialize, hB, Matrix.det_one]
  refine ⟨D.det, ?_, ?_⟩
  · intro he
    rw [he, map_zero] at hvalue
    exact zero_ne_one hvalue
  · intro x hx
    rw [specialize] at hx
    have hprod : Function.Surjective (M.map (eval x) * B).mulVec :=
      Matrix.mulVec_surjective_iff_isUnit.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx))
    intro y
    obtain ⟨z, hz⟩ := hprod y
    refine ⟨B.mulVec z, ?_⟩
    rw [Matrix.mulVec_mulVec]
    exact hz

lemma avoid_two {V : Type} {P Q : MvPolynomial V ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ x : V → ℂ, eval x P ≠ 0 ∧ eval x Q ≠ 0 := by
  by_contra! h
  apply (mul_ne_zero hP hQ)
  apply MvPolynomial.funext
  intro x
  rw [map_mul, map_zero]
  by_cases hx : eval x P = 0
  · exact mul_eq_zero.mpr (Or.inl hx)
  · exact mul_eq_zero.mpr (Or.inr (h x hx))

end CriticalTensor.Growth

namespace CriticalAugmented

/-- Coordinates for ordinary rank-one tensors and the pairs that define full coordinate fibers. -/
structure Factors (A B C R U V W K : Type) where
  x : R → A → K
  y : R → B → K
  z : R → C → K
  ay : U → B → K
  az : U → C → K
  bx : V → A → K
  bz : V → C → K
  cx : W → A → K
  cy : W → B → K

/-- The full ordinary tangents and the extra coordinate fibers have zero joint annihilator. -/
def Detect {A B C R U V W K : Type} [Fintype A] [Fintype B] [Fintype C] [CommSemiring K]
    (F : Factors A B C R U V W K) : Prop :=
  ∀ H : A → B → C → K,
    (∀ t i, ∑ j, ∑ k, F.y t j * F.z t k * H i j k = 0) →
    (∀ t j, ∑ i, ∑ k, F.x t i * F.z t k * H i j k = 0) →
    (∀ t k, ∑ i, ∑ j, F.x t i * F.y t j * H i j k = 0) →
    (∀ t i, ∑ j, ∑ k, F.ay t j * F.az t k * H i j k = 0) →
    (∀ t j, ∑ i, ∑ k, F.bx t i * F.bz t k * H i j k = 0) →
    (∀ t k, ∑ i, ∑ j, F.cx t i * F.cy t j * H i j k = 0) → H = 0

/-- Existence of full augmented tangent span for three complex vector spaces. -/
def Aug (a b c r α β γ : ℕ) : Prop :=
  ∃ F : Factors (Fin a) (Fin b) (Fin c) (Fin r) (Fin α) (Fin β) (Fin γ) ℂ, Detect F

end CriticalAugmented

namespace CriticalAugmented

variable {A B C R U V W K L : Type}

def Factors.map (F : Factors A B C R U V W K) (p : K → L) : Factors A B C R U V W L :=
  ⟨fun t i => p (F.x t i), fun t j => p (F.y t j), fun t k => p (F.z t k),
   fun t j => p (F.ay t j), fun t k => p (F.az t k), fun t i => p (F.bx t i),
   fun t k => p (F.bz t k), fun t i => p (F.cx t i), fun t j => p (F.cy t j)⟩

abbrev Row (A B C R U V W : Type) := ((R ⊕ U) × A) ⊕ (((R ⊕ V) × B) ⊕ ((R ⊕ W) × C))

/-- Each row tests a single coordinate direction in an ordinary tangent or extra fiber. -/
def rows [DecidableEq A] [DecidableEq B] [DecidableEq C] [CommSemiring K]
    (F : Factors A B C R U V W K) : Matrix (Row A B C R U V W) (A × B × C) K :=
  fun row d => row.elim
    (fun q => if d.1=q.2 then q.1.elim F.y F.ay d.2.1 * q.1.elim F.z F.az d.2.2 else 0)
    (Sum.elim (fun q => if d.2.1=q.2 then q.1.elim F.x F.bx d.1 * q.1.elim F.z F.bz d.2.2 else 0)
      (fun q => if d.2.2=q.2 then q.1.elim F.x F.cx d.1 * q.1.elim F.y F.cy d.2.1 else 0))

theorem rows_map [DecidableEq A] [DecidableEq B] [DecidableEq C] [CommSemiring K] [CommSemiring L]
    (F : Factors A B C R U V W K) (p : K →+* L) : (rows F).map p = rows (F.map p) := by
  ext q d
  rcases q with ⟨t|t,i⟩|⟨t|t,j⟩|⟨t|t,k⟩ <;> simp [Matrix.map_apply,rows,Factors.map,apply_ite] <;> split <;> simp_all

theorem injective_rows_iff [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [Field K]
    (F : Factors A B C R U V W K) : Function.Injective (rows F).mulVec ↔ Detect F := by
  classical
  let pack (H : A → B → C → K) (d : A × B × C) := H d.1 d.2.1 d.2.2
  have testA (H : A → B → C → K) (t : R ⊕ U) (i : A) :
      (rows F).mulVec (pack H) (.inl (t,i)) =
      ∑ j, ∑ k,t.elim F.y F.ay j*t.elim F.z F.az k*H i j k := by
    change (∑ d : A × B × C, (rows F) (.inl (t,i)) d * pack H d) = _
    simp [rows,pack,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel,Finset.sum_ite_eq']
  have testB (H : A → B → C → K) (t : R ⊕ V) (j : B) :
      (rows F).mulVec (pack H) (.inr (.inl (t,j))) =
      ∑ i, ∑ k,t.elim F.x F.bx i*t.elim F.z F.bz k*H i j k := by
    change (∑ d : A × B × C, (rows F) (.inr (.inl (t,j))) d * pack H d) = _
    simp [rows,pack,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel,Finset.sum_ite_eq']
  have testC (H : A → B → C → K) (t : R ⊕ W) (k : C) :
      (rows F).mulVec (pack H) (.inr (.inr (t,k))) =
      ∑ i, ∑ j,t.elim F.x F.cx i*t.elim F.y F.cy j*H i j k := by
    change (∑ d : A × B × C, (rows F) (.inr (.inr (t,k))) d * pack H d) = _
    simp [rows,pack,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_eq']
  constructor
  · intro inject H a b c a' b' c'
    have zero : (rows F).mulVec (pack H)=0 := by
      funext row
      rcases row with ⟨t|t,i⟩|⟨t|t,j⟩|⟨t|t,k⟩
      · exact (testA H _ _).trans (a t i)
      · exact (testA H _ _).trans (a' t i)
      · exact (testB H _ _).trans (b t j)
      · exact (testB H _ _).trans (b' t j)
      · exact (testC H _ _).trans (c t k)
      · exact (testC H _ _).trans (c' t k)
    have vanish := inject (zero.trans (Matrix.mulVec_zero (rows F)).symm)
    exact funext fun i => funext fun j => funext fun k => congrFun vanish (i,j,k)
  · intro detect
    change Function.Injective (rows F).mulVecLin
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro f hf
    let H (i : A) (j : B) (k : C) := f (i,j,k)
    have zero : (rows F).mulVec (pack H)=0 := hf
    have vanish := detect H
      (fun t i => (testA H (.inl t) i).symm.trans (congrFun zero _))
      (fun t j => (testB H (.inl t) j).symm.trans (congrFun zero _))
      (fun t k => (testC H (.inl t) k).symm.trans (congrFun zero _))
      (fun t i => (testA H (.inr t) i).symm.trans (congrFun zero _))
      (fun t j => (testB H (.inr t) j).symm.trans (congrFun zero _))
      (fun t k => (testC H (.inr t) k).symm.trans (congrFun zero _))
    exact funext fun ⟨i,j,k⟩ => congrFun (congrFun (congrFun vanish i) j) k

/-- The open condition on a list of independently named scalar coordinates. -/
theorem eval_rows_iff {Z : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (names : Factors A B C R U V W Z) (p : Z → ℂ) :
    Function.Injective ((rows (names.map (MvPolynomial.X : Z → MvPolynomial Z ℂ))).map
      (MvPolynomial.eval p)).mulVec ↔ Detect (names.map p) := by
  rw [rows_map, injective_rows_iff]
  have coord : (fun t : Z => MvPolynomial.eval p (MvPolynomial.X t))=p := by simp
  change Detect (names.map (fun t => MvPolynomial.eval p (MvPolynomial.X t))) ↔ _
  rw [coord]

end CriticalAugmented

namespace CriticalAugmented

/-- Coordinates belonging to just one side of a first-axis splitting. -/
inductive SideCoord (a b c r β γ : ℕ) where
  | x (t : Fin r) (i : Fin a)
  | y (t : Fin r) (j : Fin b)
  | z (t : Fin r) (k : Fin c)
  | bx (t : Fin β) (i : Fin a)
  | bz (t : Fin β) (k : Fin c)
  | cx (t : Fin γ) (i : Fin a)
  | cy (t : Fin γ) (j : Fin b)

variable {a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂ : ℕ}

abbrev Scalars (a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂ : ℕ) :=
  SideCoord a₁ b c r₁ β₁ γ₁ ⊕ (SideCoord a₂ b c r₂ β₂ γ₂ ⊕ (Fin α × (Fin b ⊕ Fin c)))

/-- The additional A-fibers on the first side share their second and third
factors with exactly the ordinary points on the second side, including their labels. -/
def leftNames : Factors (Fin a₁) (Fin b) (Fin c) (Fin r₁) (Fin (α+r₂)) (Fin β₁) (Fin γ₁) (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) :=
  ⟨fun t i => .inl (.x t i), fun t j => .inl (.y t j), fun t k => .inl (.z t k),
   Fin.append (fun t j => .inr (.inr (t,.inl j))) (fun t j => .inr (.inl (.y t j))),
   Fin.append (fun t k => .inr (.inr (t,.inr k))) (fun t k => .inr (.inl (.z t k))),
   fun t i => .inl (.bx t i), fun t k => .inl (.bz t k),
   fun t i => .inl (.cx t i), fun t j => .inl (.cy t j)⟩

def rightNames : Factors (Fin a₂) (Fin b) (Fin c) (Fin r₂) (Fin (α+r₁)) (Fin β₂) (Fin γ₂) (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) :=
  ⟨fun t i => .inr (.inl (.x t i)), fun t j => .inr (.inl (.y t j)), fun t k => .inr (.inl (.z t k)),
   Fin.append (fun t j => .inr (.inr (t,.inl j))) (fun t j => .inl (.y t j)),
   Fin.append (fun t k => .inr (.inr (t,.inr k))) (fun t k => .inl (.z t k)),
   fun t i => .inr (.inl (.bx t i)), fun t k => .inr (.inl (.bz t k)),
   fun t i => .inr (.inl (.cx t i)), fun t j => .inr (.inl (.cy t j))⟩

def SideCoord.read {a b c r α β γ : ℕ} {K : Type}
    (F : Factors (Fin a) (Fin b) (Fin c) (Fin r) (Fin α) (Fin β) (Fin γ) K) :
    SideCoord a b c r β γ → K
  | .x t i => F.x t i
  | .y t j => F.y t j
  | .z t k => F.z t k
  | .bx t i => F.bx t i
  | .bz t k => F.bz t k
  | .cx t i => F.cx t i
  | .cy t j => F.cy t j

def extendLeft (F : Factors (Fin a₁) (Fin b) (Fin c) (Fin r₁) (Fin (α+r₂)) (Fin β₁) (Fin γ₁) ℂ) :
    (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ
  | .inl q => SideCoord.read F q
  | .inr (.inl (.y t j)) => F.ay (Fin.natAdd α t) j
  | .inr (.inl (.z t k)) => F.az (Fin.natAdd α t) k
  | .inr (.inl _) => 0
  | .inr (.inr (t,.inl j)) => F.ay (Fin.castAdd r₂ t) j
  | .inr (.inr (t,.inr k)) => F.az (Fin.castAdd r₂ t) k

def extendRight (F : Factors (Fin a₂) (Fin b) (Fin c) (Fin r₂) (Fin (α+r₁)) (Fin β₂) (Fin γ₂) ℂ) :
    (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ
  | .inr (.inl q) => SideCoord.read F q
  | .inl (.y t j) => F.ay (Fin.natAdd α t) j
  | .inl (.z t k) => F.az (Fin.natAdd α t) k
  | .inl _ => 0
  | .inr (.inr (t,.inl j)) => F.ay (Fin.castAdd r₁ t) j
  | .inr (.inr (t,.inr k)) => F.az (Fin.castAdd r₁ t) k

theorem left_realizes
    (F : Factors (Fin a₁) (Fin b) (Fin c) (Fin r₁) (Fin (α+r₂)) (Fin β₁) (Fin γ₁) ℂ) :
    leftNames.map (extendLeft (a₂:=a₂) (β₂:=β₂) (γ₂:=γ₂) (α:=α) F) = F := by
  cases F
  unfold Factors.map leftNames
  congr 1 <;> try rfl
  all_goals
    funext t j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) t <;>
      simp [extendLeft]

theorem right_realizes
    (F : Factors (Fin a₂) (Fin b) (Fin c) (Fin r₂) (Fin (α+r₁)) (Fin β₂) (Fin γ₂) ℂ) :
    rightNames.map (extendRight (a₁:=a₁) (β₁:=β₁) (γ₁:=γ₁) (α:=α) F) = F := by
  cases F
  unfold Factors.map rightNames
  congr 1 <;> try rfl
  all_goals
    funext t j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) t <;>
      simp [extendRight]

private theorem transpose_onto_iff {I J K : Type} [Field K] [Fintype I] [Fintype J]
    (M : Matrix I J K) : Function.Surjective M.transpose.mulVec ↔ Function.Injective M.mulVec := by
  classical
  constructor
  · intro onto
    obtain ⟨B,inverse⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp onto
    have left : B.transpose*M = 1 := by simpa using congrArg Matrix.transpose inverse
    intro f g equal
    have both := congrArg B.transpose.mulVec equal
    simpa only [Matrix.mulVec_mulVec,left,Matrix.one_mulVec] using both
  · intro inject
    have eq := LinearMap.finrank_range_of_inj (f:=M.mulVecLin) inject
    change M.rank = Module.finrank K (J → K) at eq
    rw [← Matrix.rank_transpose] at eq
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq eq)

private theorem common_pair {Z I₁ J₁ I₂ J₂ : Type} [Fintype I₁] [Fintype J₁] [Fintype I₂] [Fintype J₂]
    (M₁ : Matrix I₁ J₁ (MvPolynomial Z ℂ)) (M₂ : Matrix I₂ J₂ (MvPolynomial Z ℂ))
    (h₁ : ∃ p : Z → ℂ, Function.Injective (M₁.map (MvPolynomial.eval p)).mulVec)
    (h₂ : ∃ p : Z → ℂ, Function.Injective (M₂.map (MvPolynomial.eval p)).mulVec) :
    ∃ p : Z → ℂ, Function.Injective (M₁.map (MvPolynomial.eval p)).mulVec ∧
      Function.Injective (M₂.map (MvPolynomial.eval p)).mulVec := by
  classical
  obtain ⟨p,hp⟩ := h₁
  obtain ⟨q,hq⟩ := h₂
  obtain ⟨P,nzP,hP⟩ := CriticalTensor.Growth.surjectivity_polynomial M₁.transpose p
    ((transpose_onto_iff _).mpr hp)
  obtain ⟨Q,nzQ,hQ⟩ := CriticalTensor.Growth.surjectivity_polynomial M₂.transpose q
    ((transpose_onto_iff _).mpr hq)
  obtain ⟨x,hx,hy⟩ := CriticalTensor.Growth.avoid_two nzP nzQ
  exact ⟨x,(transpose_onto_iff _).mp (hP x hx),(transpose_onto_iff _).mp (hQ x hy)⟩

/-- The two child witnesses can be chosen with all shared factor coordinates identical. -/
theorem common_children (one : Aug a₁ b c r₁ (α+r₂) β₁ γ₁)
    (two : Aug a₂ b c r₂ (α+r₁) β₂ γ₂) :
    ∃ p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ, Detect (leftNames.map p) ∧ Detect (rightNames.map p) := by
  let X : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → MvPolynomial (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) ℂ := MvPolynomial.X
  let L : Factors (Fin a₁) (Fin b) (Fin c) (Fin r₁) (Fin (α+r₂)) (Fin β₁) (Fin γ₁) (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) := leftNames
  let R : Factors (Fin a₂) (Fin b) (Fin c) (Fin r₂) (Fin (α+r₁)) (Fin β₂) (Fin γ₂) (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) := rightNames
  obtain ⟨F,hF⟩ := one
  obtain ⟨G,hG⟩ := two
  have hL : ∃ p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ, Function.Injective ((rows (L.map X)).map (MvPolynomial.eval p)).mulVec := by
    refine ⟨extendLeft F,(eval_rows_iff L _).mpr ?_⟩
    simpa only [L,left_realizes] using hF
  have hR : ∃ p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ, Function.Injective ((rows (R.map X)).map (MvPolynomial.eval p)).mulVec := by
    refine ⟨extendRight G,(eval_rows_iff R _).mpr ?_⟩
    simpa only [R,right_realizes] using hG
  obtain ⟨p,l,r⟩ := common_pair (rows (L.map X)) (rows (R.map X)) hL hR
  exact ⟨p,(eval_rows_iff L p).mp l,(eval_rows_iff R p).mp r⟩

end CriticalAugmented

namespace CriticalAugmented

variable {a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂ : ℕ}

/-- Place each ordinary mark and each B- or C-fiber on its own summand of the first axis.
The A-fibers retain both first-axis summands. -/
def parentFactors (p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ) :
    Factors (Fin (a₁+a₂)) (Fin b) (Fin c) (Fin (r₁+r₂)) (Fin α) (Fin (β₁+β₂)) (Fin (γ₁+γ₂)) ℂ :=
  ⟨Fin.append (fun t => Fin.append (fun i => p (.inl (.x t i))) 0)
      (fun t => Fin.append 0 (fun i => p (.inr (.inl (.x t i))))),
   Fin.append (fun t j => p (.inl (.y t j))) (fun t j => p (.inr (.inl (.y t j)))),
   Fin.append (fun t k => p (.inl (.z t k))) (fun t k => p (.inr (.inl (.z t k)))),
   (fun t j => p (.inr (.inr (t,.inl j)))), (fun t k => p (.inr (.inr (t,.inr k)))),
   Fin.append (fun t => Fin.append (fun i => p (.inl (.bx t i))) 0)
      (fun t => Fin.append 0 (fun i => p (.inr (.inl (.bx t i))))),
   Fin.append (fun t k => p (.inl (.bz t k))) (fun t k => p (.inr (.inl (.bz t k)))),
   Fin.append (fun t => Fin.append (fun i => p (.inl (.cx t i))) 0)
      (fun t => Fin.append 0 (fun i => p (.inr (.inl (.cx t i))))),
   Fin.append (fun t j => p (.inl (.cy t j))) (fun t j => p (.inr (.inl (.cy t j))))⟩

/-- A normal annihilating the assembled parent restricts to a normal in
each child. Cross directions of ordinary tangents supply the other child's additional A-fibers. -/
theorem detect_parent (p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ) (left : Detect (leftNames.map p)) (right : Detect (rightNames.map p)) :
    Detect (parentFactors p) := by
  intro H ha hb hc hα hβ hγ
  have hl : (fun i : Fin a₁ => H (Fin.castAdd a₂ i))=0 := by
    apply left
    · intro t i
      simpa [parentFactors,Factors.map,leftNames] using ha (Fin.castAdd r₂ t) (Fin.castAdd a₂ i)
    · intro t j
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hb (Fin.castAdd r₂ t) j
    · intro t k
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hc (Fin.castAdd r₂ t) k
    · intro t i
      refine Fin.addCases (fun q => ?_) (fun q => ?_) t
      · simpa [parentFactors,Factors.map,leftNames] using hα q (Fin.castAdd a₂ i)
      · simpa [parentFactors,Factors.map,leftNames] using ha (Fin.natAdd r₁ q) (Fin.castAdd a₂ i)
    · intro t j
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hβ (Fin.castAdd β₂ t) j
    · intro t k
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hγ (Fin.castAdd γ₂ t) k
  have hr : (fun i : Fin a₂ => H (Fin.natAdd a₁ i))=0 := by
    apply right
    · intro t i
      simpa [parentFactors,Factors.map,rightNames] using ha (Fin.natAdd r₁ t) (Fin.natAdd a₁ i)
    · intro t j
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hb (Fin.natAdd r₁ t) j
    · intro t k
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hc (Fin.natAdd r₁ t) k
    · intro t i
      refine Fin.addCases (fun q => ?_) (fun q => ?_) t
      · simpa [parentFactors,Factors.map,rightNames] using hα q (Fin.natAdd a₁ i)
      · simpa [parentFactors,Factors.map,rightNames] using ha (Fin.castAdd r₂ q) (Fin.natAdd a₁ i)
    · intro t j
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hβ (Fin.natAdd β₁ t) j
    · intro t k
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hγ (Fin.natAdd γ₁ t) k
  funext i
  exact Fin.addCases (congrFun hl) (congrFun hr) i

/-- The full-span three-factor superabundance splitting theorem of Abo, Ottaviani and Peterson. -/
theorem split_first (one : Aug a₁ b c r₁ (α+r₂) β₁ γ₁)
    (two : Aug a₂ b c r₂ (α+r₁) β₂ γ₂) :
    Aug (a₁+a₂) b c (r₁+r₂) α (β₁+β₂) (γ₁+γ₂) := by
  obtain ⟨p,left,right⟩ := common_children one two
  exact ⟨parentFactors p,detect_parent p left right⟩

end CriticalAugmented



namespace CriticalAugmented

/-- The primal augmented tangent expression with unrestricted coefficients in every tangent direction. -/
def Full {A B C R U V W K : Type} [Fintype R] [Fintype U] [Fintype V] [Fintype W] [CommSemiring K]
    (F : Factors A B C R U V W K) : Prop :=
  ∀ T : A → B → C → K,
    ∃ u : R → A → K, ∃ v : R → B → K, ∃ w : R → C → K,
    ∃ a : U → A → K, ∃ b : V → B → K, ∃ c : W → C → K, ∀ i j k,
      T i j k = (∑ t, (u t i*(F.y t j*F.z t k) + F.x t i*(v t j*F.z t k) +
        F.x t i*(F.y t j*w t k))) + (∑ t,a t i*(F.ay t j*F.az t k)) +
        (∑ t,F.bx t i*(b t j*F.bz t k)) + (∑ t,F.cx t i*(F.cy t j*c t k))

/-- Finite-dimensional duality identifies the six annihilation tests with
the actual primal spans of ordinary tangents and of all three kinds of extra fibers. -/
theorem detect_iff_full {A B C R U V W K : Type} [Fintype A] [Fintype B] [Fintype C]
    [Fintype R] [Fintype U] [Fintype V] [Fintype W] [Field K]
    (F : Factors A B C R U V W K) : Detect F ↔ Full F := by
  classical
  rw [← injective_rows_iff,← transpose_onto_iff]
  let E := Row A B C R U V W
  let pack (u : R → A → K) (v : R → B → K) (w : R → C → K)
      (a : U → A → K) (b : V → B → K) (c : W → C → K) (q : E) :=
    q.elim (fun p => p.1.elim u a p.2) (Sum.elim (fun p => p.1.elim v b p.2) (fun p => p.1.elim w c p.2))
  have action (f : E → K) (i : A) (j : B) (k : C) :
      (rows F).transpose.mulVec f (i,j,k) =
      (∑ t, (f (.inl (.inl t,i))*(F.y t j*F.z t k) + F.x t i*(f (.inr (.inl (.inl t,j)))*F.z t k) +
        F.x t i*(F.y t j*f (.inr (.inr (.inl t,k)))))) +
        (∑ t,f (.inl (.inr t,i))*(F.ay t j*F.az t k)) +
        (∑ t,F.bx t i*(f (.inr (.inl (.inr t,j)))*F.bz t k)) +
        (∑ t,F.cx t i*(F.cy t j*f (.inr (.inr (.inr t,k))))) := by
    change (∑ q : Row A B C R U V W,rows F q (i,j,k)*f q)=_
    simp only [Row,Fintype.sum_sum_type,Fintype.sum_prod_type,rows,Sum.elim_inl,Sum.elim_inr,ite_mul,
      zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_add_distrib]
    simp only [mul_left_comm,mul_comm]
    abel
  constructor
  · intro onto T
    obtain ⟨f,hf⟩ := onto (fun q => T q.1 q.2.1 q.2.2)
    exact ⟨fun t i => f (.inl (.inl t,i)),fun t j => f (.inr (.inl (.inl t,j))),
      fun t k => f (.inr (.inr (.inl t,k))),fun t i => f (.inl (.inr t,i)),
      fun t j => f (.inr (.inl (.inr t,j))),fun t k => f (.inr (.inr (.inr t,k))),
      fun i j k => (congrFun hf (i,j,k)).symm.trans (action f i j k)⟩
  · intro full T
    obtain ⟨u,v,w,a,b,c,eq⟩ := full fun i j k => T (i,j,k)
    refine ⟨pack u v w a b c,?_⟩
    funext ⟨i,j,k⟩
    exact (action _ i j k).trans (eq i j k).symm

theorem zero_iff_spans {a b c r : ℕ} :
    Aug a b c r 0 0 0 ↔ CriticalTensor.Spans a b c r := by
  constructor
  · rintro ⟨F,detect⟩
    refine ⟨F.x,F.y,F.z,fun T => ?_⟩
    obtain ⟨u,v,w,_,_,_,eq⟩ := (detect_iff_full F).mp detect T
    exact ⟨u,v,w,fun i j k => by simpa using eq i j k⟩
  · rintro ⟨x,y,z,onto⟩
    let F : Factors (Fin a) (Fin b) (Fin c) (Fin r) (Fin 0) (Fin 0) (Fin 0) ℂ :=
      ⟨x,y,z,0,0,0,0,0,0⟩
    refine ⟨F,(detect_iff_full F).mpr (fun T => ?_)⟩
    obtain ⟨u,v,w,eq⟩ := onto T
    exact ⟨u,v,w,0,0,0,fun i j k => by simpa [F] using eq i j k⟩

end CriticalAugmented

namespace CriticalAugmented

/-- Interchange the first and second axes, together with their partial tangent counts. -/
theorem swap_first_second {a b c r α β γ : ℕ} (h : Aug a b c r α β γ) : Aug b a c r β α γ := by
  classical
  obtain ⟨F,detect⟩ := h
  let G : Factors (Fin b) (Fin a) (Fin c) (Fin r) (Fin β) (Fin α) (Fin γ) ℂ :=
    ⟨F.y,F.x,F.z,F.bx,F.bz,F.ay,F.az,F.cy,F.cx⟩
  refine ⟨G,(detect_iff_full G).mpr (fun T => ?_)⟩
  obtain ⟨u,v,w,l,m,n,eq⟩ := (detect_iff_full F).mp detect (fun i j k => T j i k)
  refine ⟨v,u,w,m,l,n,fun j i k => ?_⟩
  rw [eq i j k]
  simp only [G,Finset.sum_add_distrib,mul_comm,mul_left_comm,mul_assoc]
  abel

/-- Interchange the last two axes, together with their partial tangent counts. -/
theorem swap_last_two {a b c r α β γ : ℕ} (h : Aug a b c r α β γ) : Aug a c b r α γ β := by
  classical
  obtain ⟨F,detect⟩ := h
  let G : Factors (Fin a) (Fin c) (Fin b) (Fin r) (Fin α) (Fin γ) (Fin β) ℂ :=
    ⟨F.x,F.z,F.y,F.az,F.ay,F.cx,F.cy,F.bx,F.bz⟩
  refine ⟨G,(detect_iff_full G).mpr (fun T => ?_)⟩
  obtain ⟨u,v,w,l,m,n,eq⟩ := (detect_iff_full F).mp detect (fun i j k => T i k j)
  refine ⟨u,w,v,l,n,m,fun i k j => ?_⟩
  rw [eq i j k]
  simp only [G,Finset.sum_add_distrib,mul_comm,mul_left_comm]
  abel

theorem split_second {a b₁ b₂ c r₁ r₂ α₁ α₂ β γ₁ γ₂ : ℕ}
    (one : Aug a b₁ c r₁ α₁ (β+r₂) γ₁) (two : Aug a b₂ c r₂ α₂ (β+r₁) γ₂) :
    Aug a (b₁+b₂) c (r₁+r₂) (α₁+α₂) β (γ₁+γ₂) :=
  swap_first_second (split_first (swap_first_second one) (swap_first_second two))

theorem split_third {a b c₁ c₂ r₁ r₂ α₁ α₂ β₁ β₂ γ : ℕ}
    (one : Aug a b c₁ r₁ α₁ β₁ (γ+r₂)) (two : Aug a b c₂ r₂ α₂ β₂ (γ+r₁)) :
    Aug a b (c₁+c₂) (r₁+r₂) (α₁+α₂) (β₁+β₂) γ :=
  swap_last_two (split_second (swap_last_two one) (swap_last_two two))

end CriticalAugmented

namespace CriticalAugmented

/-- On a one-dimensional first factor, the ordinary points and the extra
row and column fibers cover the matrix outside one rectangle. One first-axis
fiber for each position of the remaining rectangle suffices. -/
theorem matrix_leaf {b c r α β γ : ℕ} (room : (b-r-γ)*(c-r-β)≤α) :
    Aug 1 b c r α β γ := by
  classical
  let rows := b-r-γ
  let cols := c-r-β
  let coord {n : ℕ} (s : ℕ) (i : Fin n) : ℂ := if i.val=s then 1 else 0
  let F : Factors (Fin 1) (Fin b) (Fin c) (Fin r) (Fin α) (Fin β) (Fin γ) ℂ :=
    { x := fun _ _ => 1
      y := fun t => coord t.val
      z := fun t => coord t.val
      ay := fun t => coord (r+γ+t.val/cols)
      az := fun t => coord (r+β+t.val%cols)
      bx := fun _ _ => 1
      bz := fun t => coord (r+t.val)
      cx := fun _ _ => 1
      cy := fun t => coord (r+t.val) }
  refine ⟨F,?_⟩
  intro H _ ordinaryCol ordinaryRow remaining extraCol extraRow
  have pick {n : ℕ} (j : Fin n) (v : Fin n→ℂ) : (∑ i,coord j.val i*v i)=v j := by
    simp [coord,Fin.val_inj,ite_mul,Finset.sum_ite_eq']
  have row (j : Fin b) (k : Fin c) : (∑ i : Fin 1,∑ x : Fin b,(1:ℂ)*coord j.val x*H i x k)=H 0 j k := by
    simp only [one_mul,Fin.sum_univ_one,pick]
  have col (j : Fin b) (k : Fin c) : (∑ i : Fin 1,∑ x : Fin c,(1:ℂ)*coord k.val x*H i j x)=H 0 j k := by
    simp only [one_mul,Fin.sum_univ_one,pick]
  have cell (j : Fin b) (k : Fin c) :
      (∑ x : Fin b,∑ y : Fin c,coord j.val x*coord k.val y*H 0 x y)=H 0 j k := by
    calc
      _ = ∑ x : Fin b,coord j.val x*(∑ y : Fin c,coord k.val y*H 0 x y) := by
        simp only [Finset.mul_sum,mul_assoc]
      _ = _ := by simp only [pick]
  funext i j k
  have ei : i=0 := Subsingleton.elim _ _
  subst i
  change H 0 j k=0
  by_cases jr : j.val<r
  · exact (row j k).symm.trans (ordinaryRow ⟨j.val,jr⟩ k)
  by_cases jg : j.val<r+γ
  · let t : Fin γ := ⟨j.val-r,by omega⟩
    have index : r+t.val=j.val := by dsimp [t]; omega
    have h := extraRow t k
    change (∑ i : Fin 1,∑ x : Fin b,(1:ℂ)*coord (r+t.val) x*H i x k)=0 at h
    rwa [index,row] at h
  by_cases kr : k.val<r
  · exact (col j k).symm.trans (ordinaryCol ⟨k.val,kr⟩ j)
  by_cases kb : k.val<r+β
  · let t : Fin β := ⟨k.val-r,by omega⟩
    have index : r+t.val=k.val := by dsimp [t]; omega
    have h := extraCol t j
    change (∑ i : Fin 1,∑ x : Fin c,(1:ℂ)*coord (r+t.val) x*H i j x)=0 at h
    rwa [index,col] at h
  let y : Fin rows := ⟨j.val-(r+γ),by have := j.isLt; dsimp [rows]; omega⟩
  let z : Fin cols := ⟨k.val-(r+β),by have := k.isLt; dsimp [cols]; omega⟩
  let t : Fin α := ⟨(finProdFinEquiv (y,z)).val,(finProdFinEquiv (y,z)).isLt.trans_le room⟩
  have positive : 0<cols := Nat.zero_lt_of_lt z.isLt
  have ri : r+γ+t.val/cols=j.val := by
    change r+γ+(z.val+cols*y.val)/cols=j.val
    rw [Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt z.isLt,Nat.zero_add]
    dsimp [y]
    omega
  have ci : r+β+t.val%cols=k.val := by
    change r+β+(z.val+cols*y.val)%cols=k.val
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt z.isLt]
    dsimp [z]
    omega
  have h := remaining t 0
  change (∑ x : Fin b,∑ q : Fin c,coord (r+γ+t.val/cols) x*coord (r+β+t.val%cols) q*H 0 x q)=0 at h
  rwa [ri,ci,cell] at h

end CriticalAugmented

namespace CriticalAugmented

/-- A small configuration whose six partials detect all twelve coordinates. -/
private def tiny : Factors (Fin 2) (Fin 2) (Fin 3) (Fin 0) (Fin 3) (Fin 3) (Fin 0) ℂ where
  x i := i.elim0
  y i := i.elim0
  z i := i.elim0
  ay := ![![1,0], ![0,1], ![1,1]]
  az := ![![1,0,0], ![0,1,0], ![0,0,1]]
  bx := ![![1,0], ![0,1], ![1,1]]
  bz := ![![1,1,0], ![1,0,1], ![0,1,1]]
  cx i := i.elim0
  cy i := i.elim0

theorem two_two_three : Aug 2 2 3 0 3 3 0 := by
  refine ⟨tiny, ?_⟩
  intro H _ _ _ A B _
  have a00 := A 0 0
  have a01 := A 0 1
  have a10 := A 1 0
  have a11 := A 1 1
  have a20 := A 2 0
  have a21 := A 2 1
  have b00 := B 0 0
  have b01 := B 0 1
  have b10 := B 1 0
  have b11 := B 1 1
  have b20 := B 2 0
  have b21 := B 2 1
  simp [tiny, Fin.sum_univ_succ] at a00 a01 a10 a11 a20 a21 b00 b01 b10 b11 b20 b21
  simp only [a00, a01, a10, add_zero, zero_add] at b00 b01 b10
  simp only [b10, zero_add] at a21
  simp only [a21, a10, a11, add_zero, zero_add] at b11 b21
  simp only [b21, add_zero] at a20
  simp only [b00, a20, b10, add_zero, zero_add] at b20
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [a00, a01, a10, a11, a20, a21, b00, b01, b10, b11, b20, b21]

end CriticalAugmented
/- Initial square spans for first dimensions eight, nine and ten.
A pair of fixed points transfers two scalar conditions between summands.
The masked induction below keeps track of the resulting zero entries. -/

namespace CriticalAugmented.Masked

/-- Further prescribed zero entries of the normal, indexed from zero. -/
abbrev Mask := ℕ → ℕ → ℕ → Bool

/-- The full ordinary tangents and the extra coordinate fibers have zero joint annihilator. -/
def Detect {A B C R U V W K : Type} [Fintype A] [Fintype B] [Fintype C] [CommSemiring K]
    (S : A → B → C → Bool) (F : Factors A B C R U V W K) : Prop :=
  ∀ H : A → B → C → K,
    (∀ t i, ∑ j, ∑ k, F.y t j * F.z t k * H i j k = 0) →
    (∀ t j, ∑ i, ∑ k, F.x t i * F.z t k * H i j k = 0) →
    (∀ t k, ∑ i, ∑ j, F.x t i * F.y t j * H i j k = 0) →
    (∀ t i, ∑ j, ∑ k, F.ay t j * F.az t k * H i j k = 0) →
    (∀ t j, ∑ i, ∑ k, F.bx t i * F.bz t k * H i j k = 0) →
    (∀ t k, ∑ i, ∑ j, F.cx t i * F.cy t j * H i j k = 0) →
    (∀ i j k, S i j k = true → H i j k = 0) → H = 0

/-- Existence of full augmented tangent span for three complex vector spaces. -/
def Aug (s : Mask) (a b c r α β γ : ℕ) : Prop :=
  ∃ F : Factors (Fin a) (Fin b) (Fin c) (Fin r) (Fin α) (Fin β) (Fin γ) ℂ,
    Detect (fun i j k => s i.val j.val k.val) F


theorem ordinary {s : Mask} {a b c r x y z : ℕ} (h : CriticalAugmented.Aug a b c r x y z) :
    Aug s a b c r x y z := by
  obtain ⟨F,hF⟩ := h
  exact ⟨F, fun H u v w l m n _ => hF H u v w l m n⟩

variable {A B C R U V W K L : Type}

def entries [DecidableEq A] [DecidableEq B] [DecidableEq C] [CommSemiring K]
    (S : A → B → C → Bool) (F : Factors A B C R U V W K) :
    Matrix (Row A B C R U V W ⊕ (A × B × C)) (A × B × C) K :=
  fun row d => row.elim (fun r => rows F r d)
    (fun t => if S t.1 t.2.1 t.2.2 then if d=t then 1 else 0 else 0)

theorem entries_map [DecidableEq A] [DecidableEq B] [DecidableEq C] [CommSemiring K] [CommSemiring L]
    (S : A → B → C → Bool) (F : Factors A B C R U V W K) (p : K →+* L) :
    (entries S F).map p = entries S (F.map p) := by
  ext (q|d) e
  · exact congrFun (congrFun (rows_map F p) q) e
  · by_cases hi : S d.1 d.2.1 d.2.2 = true <;> by_cases he : e=d <;> simp [Matrix.map_apply,entries,hi,he]

theorem injective_entries_iff [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C] [Field K]
    (S : A → B → C → Bool) (F : Factors A B C R U V W K) : Function.Injective (entries S F).mulVec ↔ Detect S F := by
  classical
  let pack (H : A → B → C → K) (d : A × B × C) := H d.1 d.2.1 d.2.2
  have testA (H : A → B → C → K) (t : R ⊕ U) (i : A) :
      (entries S F).mulVec (pack H) (.inl (.inl (t,i))) =
      ∑ j, ∑ k,t.elim F.y F.ay j*t.elim F.z F.az k*H i j k := by
    change (∑ d : A × B × C, (entries S F) (.inl (.inl (t,i))) d * pack H d) = _
    simp [entries,rows,pack,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel,Finset.sum_ite_eq']
  have testB (H : A → B → C → K) (t : R ⊕ V) (j : B) :
      (entries S F).mulVec (pack H) (.inl (.inr (.inl (t,j)))) =
      ∑ i, ∑ k,t.elim F.x F.bx i*t.elim F.z F.bz k*H i j k := by
    change (∑ d : A × B × C, (entries S F) (.inl (.inr (.inl (t,j)))) d * pack H d) = _
    simp [entries,rows,pack,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_irrel,Finset.sum_ite_eq']
  have testC (H : A → B → C → K) (t : R ⊕ W) (k : C) :
      (entries S F).mulVec (pack H) (.inl (.inr (.inr (t,k)))) =
      ∑ i, ∑ j,t.elim F.x F.cx i*t.elim F.y F.cy j*H i j k := by
    change (∑ d : A × B × C, (entries S F) (.inl (.inr (.inr (t,k)))) d * pack H d) = _
    simp [entries,rows,pack,Fintype.sum_prod_type,ite_mul,Finset.sum_ite_eq']
  have testD (H : A → B → C → K) (i : A) (j : B) (k : C) :
      (entries S F).mulVec (pack H) (.inr (i,j,k)) =
        if S i j k then H i j k else 0 := by
    change (∑ d : A × B × C, entries S F (.inr (i,j,k)) d * pack H d) = _
    simp [entries,pack,ite_mul,Finset.sum_ite_irrel,Finset.sum_ite_eq']
  constructor
  · intro inject H a b c a' b' c' m
    have zero : (entries S F).mulVec (pack H)=0 := by
      funext row
      rcases row with (⟨t|t,i⟩|⟨t|t,j⟩|⟨t|t,k⟩)|⟨i,j,k⟩
      · exact (testA H _ _).trans (a t i)
      · exact (testA H _ _).trans (a' t i)
      · exact (testB H _ _).trans (b t j)
      · exact (testB H _ _).trans (b' t j)
      · exact (testC H _ _).trans (c t k)
      · exact (testC H _ _).trans (c' t k)
      · rw [testD]
        split
        · exact m i j k (by assumption)
        · rfl
    have vanish := inject (zero.trans (Matrix.mulVec_zero (entries S F)).symm)
    exact funext fun i => funext fun j => funext fun k => congrFun vanish (i,j,k)
  · intro detect
    change Function.Injective (entries S F).mulVecLin
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro f hf
    let H (i : A) (j : B) (k : C) := f (i,j,k)
    have zero : (entries S F).mulVec (pack H)=0 := hf
    have vanish := detect H
      (fun t i => (testA H (.inl t) i).symm.trans (congrFun zero _))
      (fun t j => (testB H (.inl t) j).symm.trans (congrFun zero _))
      (fun t k => (testC H (.inl t) k).symm.trans (congrFun zero _))
      (fun t i => (testA H (.inr t) i).symm.trans (congrFun zero _))
      (fun t j => (testB H (.inr t) j).symm.trans (congrFun zero _))
      (fun t k => (testC H (.inr t) k).symm.trans (congrFun zero _))
      (fun i j k e => by simpa only [e, if_true, Pi.zero_apply] using (testD H i j k).symm.trans (congrFun zero _))
    exact funext fun ⟨i,j,k⟩ => congrFun (congrFun (congrFun vanish i) j) k

/-- The open condition on a list of independently named scalar coordinates. -/
theorem eval_entries_iff {Z : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (S : A → B → C → Bool) (names : Factors A B C R U V W Z) (p : Z → ℂ) :
    Function.Injective ((entries S (names.map (MvPolynomial.X : Z → MvPolynomial Z ℂ))).map
      (MvPolynomial.eval p)).mulVec ↔ Detect S (names.map p) := by
  rw [entries_map, injective_entries_iff]
  have coord : (fun t : Z => MvPolynomial.eval p (MvPolynomial.X t))=p := by simp
  change Detect S (names.map (fun t => MvPolynomial.eval p (MvPolynomial.X t))) ↔ _
  rw [coord]

variable {a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂ : ℕ}

private theorem transpose_onto_iff {I J K : Type} [Field K] [Fintype I] [Fintype J]
    (M : Matrix I J K) : Function.Surjective M.transpose.mulVec ↔ Function.Injective M.mulVec := by
  classical
  constructor
  · intro onto
    obtain ⟨B,inverse⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp onto
    have left : B.transpose*M = 1 := by simpa using congrArg Matrix.transpose inverse
    intro f g equal
    have both := congrArg B.transpose.mulVec equal
    simpa only [Matrix.mulVec_mulVec,left,Matrix.one_mulVec] using both
  · intro inject
    have eq := LinearMap.finrank_range_of_inj (f:=M.mulVecLin) inject
    change M.rank = Module.finrank K (J → K) at eq
    rw [← Matrix.rank_transpose] at eq
    exact LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq eq)

private theorem common_pair {Z I₁ J₁ I₂ J₂ : Type} [Fintype I₁] [Fintype J₁] [Fintype I₂] [Fintype J₂]
    (M₁ : Matrix I₁ J₁ (MvPolynomial Z ℂ)) (M₂ : Matrix I₂ J₂ (MvPolynomial Z ℂ))
    (h₁ : ∃ p : Z → ℂ, Function.Injective (M₁.map (MvPolynomial.eval p)).mulVec)
    (h₂ : ∃ p : Z → ℂ, Function.Injective (M₂.map (MvPolynomial.eval p)).mulVec) :
    ∃ p : Z → ℂ, Function.Injective (M₁.map (MvPolynomial.eval p)).mulVec ∧
      Function.Injective (M₂.map (MvPolynomial.eval p)).mulVec := by
  classical
  obtain ⟨p,hp⟩ := h₁
  obtain ⟨q,hq⟩ := h₂
  obtain ⟨P,nzP,hP⟩ := CriticalTensor.Growth.surjectivity_polynomial M₁.transpose p
    ((transpose_onto_iff _).mpr hp)
  obtain ⟨Q,nzQ,hQ⟩ := CriticalTensor.Growth.surjectivity_polynomial M₂.transpose q
    ((transpose_onto_iff _).mpr hq)
  obtain ⟨x,hx,hy⟩ := CriticalTensor.Growth.avoid_two nzP nzQ
  exact ⟨x,(transpose_onto_iff _).mp (hP x hx),(transpose_onto_iff _).mp (hQ x hy)⟩

/-- The two child witnesses can be chosen with all shared factor coordinates identical. -/
theorem common_children {s t : Mask} (one : Aug s a₁ b c r₁ (α+r₂) β₁ γ₁)
    (two : Aug t a₂ b c r₂ (α+r₁) β₂ γ₂) :
    ∃ p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ, Detect (fun i j k => s i.val j.val k.val) (leftNames.map p) ∧ Detect (fun i j k => t i.val j.val k.val) (rightNames.map p) := by
  let S (i : Fin a₁) (j : Fin b) (k : Fin c) := s i.val j.val k.val
  let T (i : Fin a₂) (j : Fin b) (k : Fin c) := t i.val j.val k.val
  let X : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → MvPolynomial (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) ℂ := MvPolynomial.X
  let L : Factors (Fin a₁) (Fin b) (Fin c) (Fin r₁) (Fin (α+r₂)) (Fin β₁) (Fin γ₁) (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) := leftNames
  let R : Factors (Fin a₂) (Fin b) (Fin c) (Fin r₂) (Fin (α+r₁)) (Fin β₂) (Fin γ₂) (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) := rightNames
  obtain ⟨F,hF⟩ := one
  obtain ⟨G,hG⟩ := two
  have hL : ∃ p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ, Function.Injective ((entries S (L.map X)).map (MvPolynomial.eval p)).mulVec := by
    refine ⟨extendLeft F,(eval_entries_iff S L _).mpr ?_⟩
    simpa only [L,left_realizes] using hF
  have hR : ∃ p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ, Function.Injective ((entries T (R.map X)).map (MvPolynomial.eval p)).mulVec := by
    refine ⟨extendRight G,(eval_entries_iff T R _).mpr ?_⟩
    simpa only [R,right_realizes] using hG
  obtain ⟨p,l,r⟩ := common_pair (entries S (L.map X)) (entries T (R.map X)) hL hR
  exact ⟨p,(eval_entries_iff S L p).mp l,(eval_entries_iff T R p).mp r⟩

/-- A normal annihilating the assembled parent restricts to a normal in
each child. Cross directions of ordinary tangents supply the other child's additional A-fibers. -/
theorem detect_parent {s : Mask} (p : (Scalars a₁ a₂ b c r₁ r₂ α β₁ β₂ γ₁ γ₂) → ℂ)
    (left : Detect (fun i j k => s i.val j.val k.val) (leftNames.map p))
    (right : Detect (fun i j k => s (a₁+i.val) j.val k.val) (rightNames.map p)) :
    Detect (fun i j k => s i.val j.val k.val) (parentFactors p) := by
  intro H ha hb hc hα hβ hγ mask
  have hl : (fun i : Fin a₁ => H (Fin.castAdd a₂ i))=0 := by
    apply left
    · intro t i
      simpa [parentFactors,Factors.map,leftNames] using ha (Fin.castAdd r₂ t) (Fin.castAdd a₂ i)
    · intro t j
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hb (Fin.castAdd r₂ t) j
    · intro t k
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hc (Fin.castAdd r₂ t) k
    · intro t i
      refine Fin.addCases (fun q => ?_) (fun q => ?_) t
      · simpa [parentFactors,Factors.map,leftNames] using hα q (Fin.castAdd a₂ i)
      · simpa [parentFactors,Factors.map,leftNames] using ha (Fin.natAdd r₁ q) (Fin.castAdd a₂ i)
    · intro t j
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hβ (Fin.castAdd β₂ t) j
    · intro t k
      simpa [parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hγ (Fin.castAdd γ₂ t) k
    · exact fun i j k => mask (Fin.castAdd a₂ i) j k
  have hr : (fun i : Fin a₂ => H (Fin.natAdd a₁ i))=0 := by
    apply right
    · intro t i
      simpa [parentFactors,Factors.map,rightNames] using ha (Fin.natAdd r₁ t) (Fin.natAdd a₁ i)
    · intro t j
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hb (Fin.natAdd r₁ t) j
    · intro t k
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hc (Fin.natAdd r₁ t) k
    · intro t i
      refine Fin.addCases (fun q => ?_) (fun q => ?_) t
      · simpa [parentFactors,Factors.map,rightNames] using hα q (Fin.natAdd a₁ i)
      · simpa [parentFactors,Factors.map,rightNames] using ha (Fin.castAdd r₂ q) (Fin.natAdd a₁ i)
    · intro t j
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hβ (Fin.natAdd β₁ t) j
    · intro t k
      simpa [parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hγ (Fin.natAdd γ₁ t) k
    · exact fun i j k => mask (Fin.natAdd a₁ i) j k
  funext i
  exact Fin.addCases (congrFun hl) (congrFun hr) i

/-- The full-span three-factor superabundance splitting theorem of Abo, Ottaviani and Peterson. -/
theorem split_first {s : Mask} (one : Aug s a₁ b c r₁ (α+r₂) β₁ γ₁)
    (two : Aug (fun i j k => s (a₁+i) j k) a₂ b c r₂ (α+r₁) β₂ γ₂) :
    Aug s (a₁+a₂) b c (r₁+r₂) α (β₁+β₂) (γ₁+γ₂) := by
  obtain ⟨p,left,right⟩ := common_children one two
  exact ⟨parentFactors p,detect_parent p left right⟩

end CriticalAugmented.Masked

namespace CriticalAugmented.Masked

theorem swap_first_second {s : Mask} {a b c r α β γ : ℕ} (h : Aug s a b c r α β γ) :
    Aug (fun i j k => s j i k) b a c r β α γ := by
  obtain ⟨F,detect⟩ := h
  let G : Factors (Fin b) (Fin a) (Fin c) (Fin r) (Fin β) (Fin α) (Fin γ) ℂ :=
    ⟨F.y,F.x,F.z,F.bx,F.bz,F.ay,F.az,F.cy,F.cx⟩
  refine ⟨G, ?_⟩
  intro H ha hb hc hα hβ hγ mask
  have eq : (fun i j k => H j i k) = 0 := by
    refine detect _ hb ha ?_ hβ hα ?_ (fun i j k => mask j i k)
    · intro t k
      rw [Finset.sum_comm]
      simpa only [G,mul_comm,mul_left_comm] using hc t k
    · intro t k
      rw [Finset.sum_comm]
      simpa only [G,mul_comm,mul_left_comm] using hγ t k
  exact funext fun i => funext fun j => funext fun k => congrFun (congrFun (congrFun eq j) i) k

theorem swap_last_two {s : Mask} {a b c r α β γ : ℕ} (h : Aug s a b c r α β γ) :
    Aug (fun i j k => s i k j) a c b r α γ β := by
  obtain ⟨F,detect⟩ := h
  let G : Factors (Fin a) (Fin c) (Fin b) (Fin r) (Fin α) (Fin γ) (Fin β) ℂ :=
    ⟨F.x,F.z,F.y,F.az,F.ay,F.cx,F.cy,F.bx,F.bz⟩
  refine ⟨G, ?_⟩
  intro H ha hb hc hα hβ hγ mask
  have eq : (fun i j k => H i k j) = 0 := by
    refine detect _ ?_ hc hb ?_ hγ hβ (fun i j k => mask i k j)
    · intro t i
      rw [Finset.sum_comm]
      simpa only [G,mul_comm,mul_left_comm] using ha t i
    · intro t i
      rw [Finset.sum_comm]
      simpa only [G,mul_comm,mul_left_comm] using hα t i
  exact funext fun i => funext fun j => funext fun k => congrFun (congrFun (congrFun eq i) k) j

theorem split_second {s : Mask} {a b₁ b₂ c r₁ r₂ α₁ α₂ β γ₁ γ₂ : ℕ}
    (one : Aug s a b₁ c r₁ α₁ (β+r₂) γ₁)
    (two : Aug (fun i j k => s i (b₁+j) k) a b₂ c r₂ α₂ (β+r₁) γ₂) :
    Aug s a (b₁+b₂) c (r₁+r₂) (α₁+α₂) β (γ₁+γ₂) :=
  swap_first_second (split_first (swap_first_second one) (swap_first_second two))

theorem split_third {s : Mask} {a b c₁ c₂ r₁ r₂ α₁ α₂ β₁ β₂ γ : ℕ}
    (one : Aug s a b c₁ r₁ α₁ β₁ (γ+r₂))
    (two : Aug (fun i j k => s i j (c₁+k)) a b c₂ r₂ α₂ β₂ (γ+r₁)) :
    Aug s a b (c₁+c₂) (r₁+r₂) (α₁+α₂) (β₁+β₂) γ :=
  swap_last_two (split_second (swap_last_two one) (swap_last_two two))

end CriticalAugmented.Masked

namespace CriticalAugmented.Masked

/-- The row and column directions use the last basis vectors. Among the
remaining cells, only those outside the prescribed mask need first-axis fibers. -/
theorem matrix_leaf {s : Mask} {b c r α β γ : ℕ}
    (room : Fintype.card {p : Fin (b-r-γ) × Fin (c-r-β) // s 0 p.1.val p.2.val = false} ≤ α) :
    Aug s 1 b c r α β γ := by
  classical
  let rows := b-r-γ
  let cols := c-r-β
  let U := {p : Fin rows × Fin cols // s 0 p.1.val p.2.val = false}
  let index (u : U) : Fin α := Fin.castLE room (Fintype.equivFin U u)
  have inject : Function.Injective index := by
    intro u v h
    exact (Fintype.equivFin U).injective (Fin.ext (congrArg (Fin.val (n := α)) h))
  let cellAt := Function.extend index (fun u : U => (u.val.1.val,u.val.2.val)) (fun _ => (0,0))
  let coord {n : ℕ} (s : ℕ) (i : Fin n) : ℂ := if i.val=s then 1 else 0
  let F : Factors (Fin 1) (Fin b) (Fin c) (Fin r) (Fin α) (Fin β) (Fin γ) ℂ :=
    { x := fun _ _ => 1
      y := fun t => coord (rows+t.val)
      z := fun t => coord (cols+t.val)
      ay := fun t => coord (cellAt t).1
      az := fun t => coord (cellAt t).2
      bx := fun _ _ => 1
      bz := fun t => coord (cols+r+t.val)
      cx := fun _ _ => 1
      cy := fun t => coord (rows+r+t.val) }
  refine ⟨F,?_⟩
  intro H _ ordinaryCol ordinaryRow remaining extraCol extraRow prescribed
  have pick {n : ℕ} (j : Fin n) (v : Fin n→ℂ) : (∑ i,coord j.val i*v i)=v j := by
    simp [coord,Fin.val_inj,ite_mul,Finset.sum_ite_eq']
  have row (j : Fin b) (k : Fin c) : (∑ i : Fin 1,∑ x : Fin b,(1:ℂ)*coord j.val x*H i x k)=H 0 j k := by
    simp only [one_mul,Fin.sum_univ_one,pick]
  have col (j : Fin b) (k : Fin c) : (∑ i : Fin 1,∑ x : Fin c,(1:ℂ)*coord k.val x*H i j x)=H 0 j k := by
    simp only [one_mul,Fin.sum_univ_one,pick]
  have cell (j : Fin b) (k : Fin c) :
      (∑ x : Fin b,∑ y : Fin c,coord j.val x*coord k.val y*H 0 x y)=H 0 j k := by
    calc
      _ = ∑ x : Fin b,coord j.val x*(∑ y : Fin c,coord k.val y*H 0 x y) := by
        simp only [Finset.mul_sum,mul_assoc]
      _ = _ := by simp only [pick]
  funext i j k
  have ei : i=0 := Subsingleton.elim _ _
  subst i
  change H 0 j k=0

  by_cases jr : rows ≤ j.val
  · by_cases jt : j.val < rows+r
    · let t : Fin r := ⟨j.val-rows, by omega⟩
      have index' : rows+t.val = j.val := by dsimp [t]; omega
      have h := ordinaryRow t k
      change (∑ i : Fin 1,∑ x : Fin b,(1:ℂ)*coord (rows+t.val) x*H i x k)=0 at h
      rwa [index',row] at h
    · let t : Fin γ := ⟨j.val-(rows+r), by dsimp [rows] at *; omega⟩
      have index' : rows+r+t.val=j.val := by dsimp [t]; omega
      have h := extraRow t k
      change (∑ i : Fin 1,∑ x : Fin b,(1:ℂ)*coord (rows+r+t.val) x*H i x k)=0 at h
      rwa [index',row] at h
  by_cases kr : cols ≤ k.val
  · by_cases kt : k.val < cols+r
    · let t : Fin r := ⟨k.val-cols, by omega⟩
      have index' : cols+t.val = k.val := by dsimp [t]; omega
      have h := ordinaryCol t j
      change (∑ i : Fin 1,∑ x : Fin c,(1:ℂ)*coord (cols+t.val) x*H i j x)=0 at h
      rwa [index',col] at h
    · let t : Fin β := ⟨k.val-(cols+r), by dsimp [cols] at *; omega⟩
      have index' : cols+r+t.val=k.val := by dsimp [t]; omega
      have h := extraCol t j
      change (∑ i : Fin 1,∑ x : Fin c,(1:ℂ)*coord (cols+r+t.val) x*H i j x)=0 at h
      rwa [index',col] at h
  cases hmask : s 0 j.val k.val with
  | true => exact prescribed 0 j k hmask
  | false =>
    let u : U := ⟨(⟨j.val,by omega⟩,⟨k.val,by omega⟩),hmask⟩
    have here : cellAt (index u)=(j.val,k.val) := inject.extend_apply _ _ _
    have h := remaining (index u) 0
    change (∑ x : Fin b,∑ y : Fin c,coord (cellAt (index u)).1 x *
      coord (cellAt (index u)).2 y*H 0 x y)=0 at h
    rw [here] at h
    exact (cell j k).symm.trans h

end CriticalAugmented.Masked

namespace CriticalAugmented.Masked

/-- Left block at a fixed first-axis position. The diagonal fibers run
through the whole block. At position zero the first two rows and columns vanish. -/
def firstMask (i j k : ℕ) : Bool :=
  (j < 2 && j == k) || (i == 0 && (j < 2 || k < 2))

/-- On the right, the diagonal fibers and two additional cross entries vanish. -/
def secondMask (i j k : ℕ) : Bool :=
  (j < 2 && j == k) || (i == 0 && (j < 2 && k < 2))

private def unitVec {n : ℕ} (u i : Fin n) : ℂ := if i = u then 1 else 0

private theorem pick {m n : ℕ} (u : Fin m) (v : Fin n) (H : Fin m → Fin n → ℂ) :
    (∑ i, ∑ j, unitVec u i * unitVec v j * H i j) = H u v := by
  simp [unitVec,ite_mul,Finset.sum_ite_eq']

private theorem pick_add {m n : ℕ} (u v : Fin m) (w : Fin n) (H : Fin m → Fin n → ℂ) :
    (∑ i, ∑ j, (unitVec u + unitVec v) i * unitVec w j * H i j) = H u w + H v w := by
  simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,pick]

/-- Use two additional points (u, y₀, z₀) and (u+v, y₁, z₁), with u
and v in different summands. Their cross equations give two entries
on the right before the left normal has been determined. -/
theorem coupled {a₁ a₂ b c r₁ r₂ : ℕ} (size : 0 < a₁ ∧ 0 < a₂ ∧ 2 ≤ b ∧ 2 ≤ c)
    (one : Aug firstMask a₁ b c r₁ r₂ 0 0)
    (two : Aug secondMask a₂ b c r₂ r₁ 0 0) :
    CriticalAugmented.Aug (a₁+a₂) b c (r₁+r₂+2) 0 0 0 := by
  obtain ⟨ha₁,ha₂,hb,hc⟩ := size
  obtain ⟨p,left,right⟩ := common_children (s := firstMask) (t := secondMask)
    (a₁ := a₁) (a₂ := a₂) (b := b) (c := c) (r₁ := r₁) (r₂ := r₂)
    (α := 0) (β₁ := 0) (β₂ := 0) (γ₁ := 0) (γ₂ := 0)
    (by simpa using one) (by simpa using two)
  let G := parentFactors p
  let u : Fin (a₁+a₂) := Fin.castAdd a₂ ⟨0,ha₁⟩
  let v : Fin (a₁+a₂) := Fin.natAdd a₁ ⟨0,ha₂⟩
  let y₀ : Fin b := ⟨0,by omega⟩
  let y₁ : Fin b := ⟨1,by omega⟩
  let z₀ : Fin c := ⟨0,by omega⟩
  let z₁ : Fin c := ⟨1,by omega⟩
  let F : Factors (Fin (a₁+a₂)) (Fin b) (Fin c) (Fin (r₁+r₂+2)) (Fin 0) (Fin 0) (Fin 0) ℂ :=
    ⟨Fin.append G.x ![unitVec u, unitVec u + unitVec v],
     Fin.append G.y ![unitVec y₀, unitVec y₁],
     Fin.append G.z ![unitVec z₀, unitVec z₁], G.ay,G.az,G.bx,G.bz,G.cx,G.cy⟩
  refine ⟨F,?_⟩
  intro H a b' c' _ _ _
  have ha (t : Fin (r₁+r₂)) (i : Fin (a₁+a₂)) :
      ∑ j, ∑ k, G.y t j * G.z t k * H i j k = 0 := by
    simpa [F] using a (Fin.castAdd 2 t) i
  have hy (t : Fin (r₁+r₂)) (j : Fin b) :
      ∑ i, ∑ k, G.x t i * G.z t k * H i j k = 0 := by
    simpa [F] using b' (Fin.castAdd 2 t) j
  have hz (t : Fin (r₁+r₂)) (k : Fin c) :
      ∑ i, ∑ j, G.x t i * G.y t j * H i j k = 0 := by
    simpa [F] using c' (Fin.castAdd 2 t) k
  have d₀ (i) : H i y₀ z₀ = 0 := by
    rw [← pick y₀ z₀ (H i)]
    simpa [F] using a (Fin.natAdd (r₁+r₂) 0) i
  have d₁ (i) : H i y₁ z₁ = 0 := by
    rw [← pick y₁ z₁ (H i)]
    simpa [F] using a (Fin.natAdd (r₁+r₂) 1) i
  have col₀ (j) : H u j z₀ = 0 := by
    exact (pick u z₀ (fun i k => H i j k)).symm.trans (by
      simpa [F] using b' (Fin.natAdd (r₁+r₂) 0) j)
  have row₀ (k) : H u y₀ k = 0 := by
    exact (pick u y₀ (fun i j => H i j k)).symm.trans (by
      simpa [F] using c' (Fin.natAdd (r₁+r₂) 0) k)
  have col₁ (j) : H u j z₁ + H v j z₁ = 0 := by
    exact (pick_add u v z₁ (fun i k => H i j k)).symm.trans (by
      simpa [F] using b' (Fin.natAdd (r₁+r₂) 1) j)
  have row₁ (k) : H u y₁ k + H v y₁ k = 0 := by
    exact (pick_add u v y₁ (fun i j => H i j k)).symm.trans (by
      simpa [F] using c' (Fin.natAdd (r₁+r₂) 1) k)
  have e₀₁ : H v y₀ z₁ = 0 := by simpa only [row₀,zero_add] using col₁ y₀
  have e₁₀ : H v y₁ z₀ = 0 := by simpa only [col₀,zero_add] using row₁ z₀
  have diag (i : Fin (a₁+a₂)) (j : Fin b) (k : Fin c) (h : j.val < 2 ∧ j.val = k.val) :
      H i j k = 0 := by
    rcases (show j.val = 0 ∨ j.val = 1 by omega) with h0|h1
    · have ej : j = y₀ := Fin.ext h0
      have ek : k = z₀ := Fin.ext (h.2.symm.trans h0)
      rw [ej,ek,d₀]
    · have ej : j = y₁ := Fin.ext h1
      have ek : k = z₁ := Fin.ext (h.2.symm.trans h1)
      rw [ej,ek,d₁]
  have hr : (fun i : Fin a₂ => H (Fin.natAdd a₁ i))=0 := by
    apply right
    · intro t i
      simpa [G,parentFactors,Factors.map,rightNames] using ha (Fin.natAdd r₁ t) (Fin.natAdd a₁ i)
    · intro t j
      simpa [G,parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hy (Fin.natAdd r₁ t) j
    · intro t k
      simpa [G,parentFactors,Factors.map,rightNames,Fin.sum_univ_add] using hz (Fin.natAdd r₁ t) k
    · intro t i
      refine Fin.addCases (fun q => Fin.elim0 q) (fun q => ?_) t
      simpa only [G,parentFactors,Factors.map,rightNames,Fin.append_left,Fin.append_right] using ha (Fin.castAdd r₂ q) (Fin.natAdd a₁ i)
    · exact fun t => t.elim0
    · exact fun t => t.elim0
    · intro i j k h
      simp [secondMask] at h
      rcases h with h|⟨hi,hj,hk⟩
      · exact diag _ _ _ ⟨by omega,h.2⟩
      have ei : i = ⟨0,ha₂⟩ := Fin.ext hi
      subst i
      have ys : j=y₀ ∨ j=y₁ := by simp [Fin.ext_iff,y₀,y₁]; omega
      have zs : k=z₀ ∨ k=z₁ := by simp [Fin.ext_iff,z₀,z₁]; omega
      rcases ys with rfl|rfl <;> rcases zs with rfl|rfl
      · exact d₀ _
      · exact e₀₁
      · exact e₁₀
      · exact d₁ _
  have hv (j k) : H v j k=0 := congrFun (congrFun (congrFun hr ⟨0,ha₂⟩) j) k
  have hl : (fun i : Fin a₁ => H (Fin.castAdd a₂ i))=0 := by
    apply left
    · intro t i
      simpa [G,parentFactors,Factors.map,leftNames] using ha (Fin.castAdd r₂ t) (Fin.castAdd a₂ i)
    · intro t j
      simpa [G,parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hy (Fin.castAdd r₂ t) j
    · intro t k
      simpa [G,parentFactors,Factors.map,leftNames,Fin.sum_univ_add] using hz (Fin.castAdd r₂ t) k
    · intro t i
      refine Fin.addCases (fun q => Fin.elim0 q) (fun q => ?_) t
      simpa only [G,parentFactors,Factors.map,leftNames,Fin.append_left,Fin.append_right] using ha (Fin.natAdd r₁ q) (Fin.castAdd a₂ i)
    · exact fun t => t.elim0
    · exact fun t => t.elim0
    · intro i j k h
      simp [firstMask] at h
      rcases h with h|⟨hi,hjk⟩
      · exact diag _ _ _ ⟨by omega,h.2⟩
      have ei : i = ⟨0,ha₁⟩ := Fin.ext hi
      subst i
      rcases hjk with hj|hk
      · have ys : j=y₀ ∨ j=y₁ := by simp [Fin.ext_iff,y₀,y₁]; omega
        rcases ys with rfl|rfl
        · exact row₀ k
        · simpa only [hv,add_zero] using row₁ k
      · have zs : k=z₀ ∨ k=z₁ := by simp [Fin.ext_iff,z₀,z₁]; omega
        rcases zs with rfl|rfl
        · exact col₀ j
        · simpa only [hv,add_zero] using col₁ j
  funext i
  exact Fin.addCases (congrFun hl) (congrFun hr) i

end CriticalAugmented.Masked
/- # Finite seed rule for rectangular pairs of even gap

Write a = 2k and gap = 2g. The predicted rank is a linear function of
the middle side plus the ceiling of k((k−1)²−g²)/(b+g+k−1). This
correction vanishes identically at the largest allowed gap.
-/

namespace CriticalTensor.RectTail

def rank (a b gap : ℕ) : ℕ := a*b*(b+gap) ⌈/⌉ (a+b+(b+gap)-2)

def correction (a gap : ℕ) : ℕ := (a/2)*((a/2-1)^2-(gap/2)^2)

def threshold (a gap : ℕ) : ℕ := correction a gap - (gap/2+(a/2-1))

def Starts (a gap b : ℕ) : Prop := b<a+2 ∨ rank a b gap ≠ rank a (b-2) gap + a

instance (a gap b : ℕ) : Decidable (Starts a gap b) := by unfold Starts; infer_instance

/-- The first dimension, positive gap, middle dimension and rank at
every required start in the five even families. -/
def cases : List (ℕ × ℕ × ℕ × ℕ) := [
  (4,2,4,8), (4,2,5,10), (6,2,6,16), (6,2,7,19),
  (6,4,6,18), (6,4,7,21), (8,2,8,27), (8,2,9,31),
  (8,2,12,42), (8,2,13,46), (8,2,28,105), (8,2,29,109),
  (8,4,8,30), (8,4,9,34), (8,4,15,57), (8,4,16,61),
  (8,6,8,32), (8,6,9,36), (10,2,10,40), (10,2,11,45),
  (10,2,14,59), (10,2,15,64), (10,2,20,88), (10,2,21,93),
  (10,2,33,152), (10,2,34,157), (10,2,70,336), (10,2,71,341),
  (10,4,10,44), (10,4,11,49), (10,4,14,63), (10,4,15,68),
  (10,4,24,112), (10,4,25,117), (10,4,54,261), (10,4,55,266),
  (10,6,10,48), (10,6,11,52), (10,6,12,57), (10,6,28,136),
  (10,6,29,141), (10,8,10,50), (10,8,11,55), (12,2,12,56),
  (12,2,13,62), (12,2,15,73), (12,2,16,79), (12,2,18,90),
  (12,2,19,96), (12,2,23,119), (12,2,24,125), (12,2,30,160),
  (12,2,31,166), (12,2,42,231), (12,2,43,237), (12,2,66,374),
  (12,2,67,380), (12,2,138,805), (12,2,139,811), (12,4,12,61),
  (12,4,13,67), (12,4,14,72), (12,4,15,78), (12,4,19,101),
  (12,4,20,107), (12,4,25,136), (12,4,26,142), (12,4,35,195),
  (12,4,36,201), (12,4,56,320), (12,4,57,326), (12,4,119,697),
  (12,4,120,703), (12,6,12,65), (12,6,13,71), (12,6,16,88),
  (12,6,17,94), (12,6,24,135), (12,6,25,141), (12,6,40,230),
  (12,6,41,236), (12,6,88,517), (12,6,89,523), (12,8,12,69),
  (12,8,13,75), (12,8,18,104), (12,8,19,110), (12,8,45,265),
  (12,8,46,271), (12,10,12,72), (12,10,13,78)
]

theorem distinct_count : cases.Nodup ∧ cases.length = 91 := by decide +kernel

private theorem affine {d n q r : ℕ} (hd : 0<d) (id : n=2*d*q+2*r) :
    n ⌈/⌉ (2*d) = q+(r ⌈/⌉ d) := by
  have dp : 0<2*d := by omega
  apply Nat.le_antisymm
  · apply (ceilDiv_le_iff_le_mul dp).mpr
    have hi : r≤d*(r ⌈/⌉ d) := (ceilDiv_le_iff_le_mul hd).mp le_rfl
    rw [id,Nat.mul_add,Nat.mul_assoc 2 d (r ⌈/⌉ d)]
    omega
  · let z := n ⌈/⌉ (2*d)
    have hi : n≤2*d*z := (ceilDiv_le_iff_le_mul dp).mp le_rfl
    have base : q≤z := Nat.le_of_mul_le_mul_left (by omega : 2*d*q≤2*d*z) dp
    have rest : r≤d*(z-q) := by
      rw [Nat.mul_sub]
      rw [Nat.mul_assoc] at hi id
      omega
    have h := (ceilDiv_le_iff_le_mul hd).mpr rest
    change q+(r ⌈/⌉ d)≤z
    omega

/-- Polynomial division separates the slope from a nonnegative correction.
This formula is exact before and after the stability threshold. -/
theorem rank_formula {a b gap : ℕ} (ha : 4≤a) (ea : Even a) (eg : Even gap)
    (le : gap≤a-2) (hb : a≤b) :
    rank a b gap = (a/2)*(b+gap/2-(a/2-1)) +
      (correction a gap ⌈/⌉ (b+gap/2+(a/2-1))) := by
  let k := a/2
  let g := gap/2
  let h := k-1
  let D := b+g+h
  let q := k*(b+g-h)
  let R := k*(h^2-g^2)
  obtain ⟨x,hx⟩ := ea
  obtain ⟨y,hy⟩ := eg
  have ak : a=2*k := by dsimp [k];omega
  have gg : gap=2*g := by dsimp [g];omega
  have small : g≤h := by dsimp [h];omega
  have base : h≤b+g := by dsimp [h];omega
  have pos : 0<D := by dsimp [D];omega
  have den : a+b+(b+gap)-2=2*D := by dsimp [D,h];omega
  unfold rank
  rw [den]
  change a*b*(b+gap) ⌈/⌉ (2*D) = q+(R ⌈/⌉ D)
  apply affine pos
  have sq : g^2≤h^2 := by nlinarith
  have p := congrArg (fun z : ℕ => 2*(b+g+h)*k*z) (Nat.sub_add_cancel base)
  have s := congrArg (fun z : ℕ => 2*k*z) (Nat.sub_add_cancel sq)
  change a*b*(b+gap) = 2*(b+g+h)*(k*(b+g-h))+2*(k*(h^2-g^2))
  rw [ak,gg]
  nlinarith only [p,s]

theorem threshold_le_iff {a gap b : ℕ} :
    threshold a gap ≤ b ↔ correction a gap ≤ b+gap/2+(a/2-1) := by
  unfold threshold
  omega

private theorem small_ceil {d r : ℕ} (hd : 0<d) (small : r≤d) :
    r ⌈/⌉ d = if r=0 then 0 else 1 := by
  split
  · subst r
    simp
  · have hi : r ⌈/⌉ d ≤ 1 := (ceilDiv_le_iff_le_mul hd).mpr (by simpa using small)
    have pos : ¬r ⌈/⌉ d ≤ 0 := by
      intro bad
      have := (ceilDiv_le_iff_le_mul hd).mp bad
      omega
    omega

theorem rank_stable {a b gap : ℕ} (ha : 4≤a) (ea : Even a) (eg : Even gap)
    (le : gap≤a-2) (hb : a≤b) (high : threshold a gap ≤ b) :
    rank a b gap = (a/2)*(b+gap/2-(a/2-1)) +
      (if correction a gap = 0 then 0 else 1) := by
  rw [rank_formula ha ea eg le hb,small_ceil (by omega) (threshold_le_iff.mp high)]

/-- At the maximal gap the correction is exactly zero for every b. -/
theorem rank_extreme {a b : ℕ} (ha : 4≤a) (ea : Even a) (hb : a≤b) :
    rank a b (a-2) = (a/2)*b := by
  have eg : Even (a-2) := by
    rw [Nat.even_iff]
    obtain ⟨x,hx⟩ := ea
    omega
  rw [rank_formula ha ea eg le_rfl hb]
  simp [correction,show (a-2)/2=a/2-1 by omega]

theorem rank_add_two {a b gap : ℕ} (ha : 4≤a) (ea : Even a) (eg : Even gap)
    (le : gap≤a-2) (hb : a≤b) (high : threshold a gap ≤ b) :
    rank a (b+2) gap = rank a b gap + a := by
  rw [rank_stable ha ea eg le (by omega : a≤b+2) (by omega),rank_stable ha ea eg le hb high]
  have step : b+2+gap/2-(a/2-1) = b+gap/2-(a/2-1)+2 := by omega
  rw [step,Nat.mul_add]
  obtain ⟨x,hx⟩ := ea
  omega

/-- The seed interval is finite even for the vanishing correction. -/
theorem origin {a gap : ℕ} (ha : 4≤a) (ea : Even a) (eg : Even gap)
    (le : gap≤a-2) (m : ℕ) (hm : a≤ m) :
    ∃ d t : ℕ, a≤d ∧ d≤ max a (threshold a gap)+1 ∧ Starts a gap d ∧
      m=d+2*t ∧ rank a m gap=rank a d gap + a*t := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases start : Starts a gap m
    · have bound : m ≤ max a (threshold a gap)+1 := by
        by_contra! big
        rcases start with low|bad
        · omega
        · exact bad (by simpa only [Nat.sub_add_cancel (show 2≤ m by omega)]
            using rank_add_two ha ea eg le (by omega : a≤ m-2) (by omega))
      exact ⟨m,0,hm,bound,start,by simp,by simp⟩
    unfold Starts at start
    push Not at start
    obtain ⟨d,t,hd,bound,first,eq,rk⟩ := ih (m-2) (by omega) (by omega)
    refine ⟨d,t+1,hd,bound,first,by omega,?_⟩
    rw [Nat.mul_succ,← Nat.add_assoc,← rk]
    exact start.2

def seedRow (a gap : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  ((List.range (max a (threshold a gap)+2)).filter fun d => decide (a≤d ∧ Starts a gap d)).map
    fun d => (a,gap,d,rank a d gap)

def seedBlock (a : ℕ) : List (ℕ × ℕ × ℕ × ℕ) :=
  ((List.range (a-1)).filter fun gap => decide (2≤gap ∧ gap%2=0)).flatMap (seedRow a)

def census : List (ℕ × ℕ × ℕ × ℕ) :=
  ((List.range 13).filter fun a => decide (4≤a ∧ a%2=0)).flatMap seedBlock

theorem enumeration : census = cases := by decide +kernel

/-- The table is exact, including both parity starts at every gap. -/
theorem mem_iff (a gap d r : ℕ) : (a,gap,d,r) ∈ cases ↔
    4≤a ∧ a≤12 ∧ Even a ∧ 2≤gap ∧ Even gap ∧ gap≤a-2 ∧
    a≤d ∧ d≤ max a (threshold a gap)+1 ∧ Starts a gap d ∧ r=rank a d gap := by
  rw [← enumeration]
  simp only [census,seedBlock,seedRow,List.mem_flatMap,List.mem_map,List.mem_filter,
    List.mem_range,decide_eq_true_iff,Prod.mk.injEq,Nat.even_iff]
  constructor
  · rintro ⟨u,⟨upper,lo,eu⟩,g,⟨gu,pos,eg⟩,b,⟨bound,hb,first⟩,rfl,rfl,rfl,rfl⟩
    exact ⟨lo,by omega,eu,pos,eg,by omega,hb,by omega,first,rfl⟩
  rintro ⟨ha,hi,ea,pos,eg,le,hd,high,first,rfl⟩
  exact ⟨a,⟨by omega,ha,ea⟩,gap,⟨by omega,pos,eg⟩,d,⟨by omega,hd,first⟩,rfl,rfl,rfl,rfl⟩

end CriticalTensor.RectTail

namespace FriedlandRectangles.Trees
open CriticalAugmented

/-- Split the first, second, or third dimension. The explicit argument
k counts extra partials in the split direction. The other two explicit
arguments count ordinary samples in the two children. -/
theorem X {a d b c m n u v : ℕ} (k r s : ℕ)
    (f : Aug a b c r (k+s) m n) (g : Aug d b c s (k+r) u v) :
    Aug (a+d) b c (r+s) k (m+u) (n+v) := split_first f g

theorem Y {a d b c m n u v : ℕ} (k r s : ℕ)
    (f : Aug a b c r m (k+s) n) (g : Aug a d c s u (k+r) v) :
    Aug a (b+d) c (r+s) (m+u) k (n+v) := split_second f g

theorem Z {a d b c m n u v : ℕ} (k r s : ℕ)
    (f : Aug a b c r m n (k+s)) (g : Aug a b d s u v (k+r)) :
    Aug a b (c+d) (r+s) (m+u) (n+v) k := split_third f g

/-- Adjacent transpositions. -/
theorem U {a b c r x y z : ℕ} (p : Aug a b c r x y z) : Aug b a c r y x z :=
  swap_first_second p

theorem V {a b c r x y z : ℕ} (p : Aug a b c r x y z) : Aug a c b r x z y :=
  swap_last_two p


/-- A rectangular restriction of one of the two prescribed masks.
The final four indices are side, then the three initial offsets. -/
def region (e x y z : ℕ) : Masked.Mask := fun i j k =>
  (if e = 1 then Masked.firstMask else Masked.secondMask) (x+i) (y+j) (z+k)

def M (a b c r l m n e x y z : ℕ) : Prop := Masked.Aug (region e x y z) a b c r l m n

theorem N {a b c r l m n : ℕ} (e x y z : ℕ) (h : Aug a b c r l m n) :
    M a b c r l m n e x y z := Masked.ordinary h

theorem I {a d b c m n u v e x y z : ℕ} (k r s : ℕ)
    (f : M a b c r (k+s) m n e x y z) (g : M d b c s (k+r) u v e (x+a) y z) :
    M (a+d) b c (r+s) k (m+u) (n+v) e x y z := by
  refine Masked.split_first (s := region e x y z) f ?_
  delta M region at g
  simpa only [region,Nat.add_assoc] using g

theorem J {a d b c m n u v e x y z : ℕ} (k r s : ℕ)
    (f : M a b c r m (k+s) n e x y z) (g : M a d c s u (k+r) v e x (y+b) z) :
    M a (b+d) c (r+s) (m+u) k (n+v) e x y z := by
  refine Masked.split_second (s := region e x y z) f ?_
  delta M region at g
  simpa only [region,Nat.add_assoc] using g

theorem K {a d b c m n u v e x y z : ℕ} (k r s : ℕ)
    (f : M a b c r m n (k+s) e x y z) (g : M a b d s u v (k+r) e x y (z+c)) :
    M a b (c+d) (r+s) (m+u) (n+v) k e x y z := by
  refine Masked.split_third (s := region e x y z) f ?_
  delta M region at g
  simpa only [region,Nat.add_assoc] using g

theorem P {b c r l m n e x y z : ℕ}
    (h : Fintype.card {p : Fin (b-r-n) × Fin (c-r-m) // region e x y z 0 p.1.val p.2.val = false} ≤ l) :
    M 1 b c r l m n e x y z := Masked.matrix_leaf h

theorem Q {a c r l m n e x y z : ℕ}
    (h : Fintype.card {p : Fin (a-r-n) × Fin (c-r-l) // region e x y z p.1.val 0 p.2.val = false} ≤ m) :
    M a 1 c r l m n e x y z :=
  Masked.swap_first_second (Masked.matrix_leaf (s := fun i j k => region e x y z j i k) h)

theorem R {a b r l m n e x y z : ℕ}
    (h : Fintype.card {p : Fin (a-r-m) × Fin (b-r-l) // region e x y z p.1.val p.2.val 0 = false} ≤ n) :
    M a b 1 r l m n e x y z :=
  Masked.swap_last_two (Masked.swap_first_second (Masked.matrix_leaf (s := fun i j k => region e x y z j k i) h))

theorem combine {a d b c r s : ℕ} (h : 0 < a ∧ 0 < d ∧ 2 ≤ b ∧ 2 ≤ c)
    (f : M a b c r s 0 0 1 0 0 0) (g : M d b c s r 0 0 0 0 0 0) :
    Aug (a+d) b c (r+s+2) 0 0 0 := by
  delta M region at f g
  apply Masked.coupled h
  · simpa using f
  · simpa using g

/-- Swap the first two axes, then the last two. -/
theorem W {a b c r x y z : ℕ} (p : Aug a b c r x y z) : Aug b c a r y z x :=
  V (U p)

/-- Each lemma checks a short chain of splits or one matrix leaf.
The auxiliary facts in each chain are given in dependency order. -/

lemma pb: Aug 1 2 2 0 2 0 1:= matrix_leaf (by decide)
lemma pc: Aug 1 2 2 1 1 0 0:= matrix_leaf (by decide)
lemma pd: Aug 2 2 2 1 0 1 1:= Z 1 0 1 (W pb) (W pc)
lemma pe: Aug 2 2 3 1 1 1 1:= Z 1 0 1 (W pb) (U pd)
lemma pf: Aug 2 3 4 2 2 2 0:= Z 0 1 1 (V pe) (V pe)
lemma pg: Aug 3 4 4 4 4 0 0:= Z 0 2 2 (W pf) (W pf)
lemma ph: Aug 4 4 6 8 0 0 0:= Z 0 4 4 (W pg) (W pg)
lemma pi: Aug 1 2 4 1 3 0 0:= matrix_leaf (by decide)
lemma pj: Aug 1 2 4 0 4 2 0:= matrix_leaf (by decide)
lemma pk: Aug 2 2 2 0 1 1 2:= Z 2 0 0 (U (W pb)) (W pb)
lemma pl: Aug 2 2 3 0 1 2 2:= Z 2 0 0 (W pb) pk
lemma pm: Aug 2 2 3 1 0 2 1:= Z 1 0 1 (W pb) pd
lemma pn: Aug 2 3 4 1 4 3 0:= Z 0 0 1 (W pl) (W pm)
lemma po: Aug 2 4 4 2 4 0 2:= Z 2 1 1 (W pi) (V pn)
lemma pp: Aug 2 4 5 2 6 0 2:= Z 2 0 2 (W pj) po
lemma pq: Aug 2 4 6 3 6 0 1:= Z 1 1 2 (W pi) pp
lemma pr: Aug 1 3 4 0 6 2 0:= matrix_leaf (by decide)
lemma ps: Aug 1 2 3 1 2 0 0:= matrix_leaf (by decide)
lemma pt: Aug 2 2 3 0 3 3 0:= two_two_three
lemma pu: Aug 2 3 3 1 3 0 2:= Z 2 1 0 (W ps) (V pt)
lemma pv: Aug 2 3 4 2 3 0 1:= Z 1 1 1 (W ps) pu
lemma pw: Aug 2 3 5 3 3 0 0:= Z 0 1 2 (W ps) pv
lemma px: Aug 4 5 7 10 0 0 0:= let a:=Z 0 1 3 (W pi) pq; let b:=Y 0 3 3 (U pw) (U pw); let c:=Z 0 0 6 (W pr) b; let d:=Z 0 0 6 (W pr) c; Y 0 4 6 (U a) (U d)
lemma py: Aug 1 2 6 0 4 4 0:= matrix_leaf (by decide)
lemma pz: Aug 1 2 5 0 4 3 0:= matrix_leaf (by decide)
lemma pA: Aug 2 5 5 4 5 0 0:= let a:=Z 1 1 2 (W pi) (V pf); let b:=Z 0 1 3 (W pi) a; Z 0 0 4 (W pz) (V b)
lemma pB: Aug 2 5 6 4 8 0 0:= Z 0 0 4 (W pz) pA
lemma pC: Aug 2 6 6 4 12 0 0:= Z 0 0 4 (W py) (V pB)
lemma pD: Aug 1 4 6 0 8 4 0:= matrix_leaf (by decide)
lemma pE: Aug 1 4 5 0 8 3 0:= matrix_leaf (by decide)
lemma pF: Aug 6 6 8 16 0 0 0:= let a:=X 1 4 4 pA pA; let b:=Z 0 0 8 (W pE) a; let c:=Z 0 0 8 (W pD) (V b); let d:=Z 4 4 8 (W pC) (W c); Z 0 4 12 (W pC) d
lemma pG: M 4 3 1 0 0 1 4 1 0 0 0:= R (by decide)
lemma pH: M 1 2 2 0 0 0 0 1 0 0 1:= P (by decide)
lemma pI: M 2 2 1 0 0 0 2 1 1 0 1:= R (by decide)
lemma pJ: M 2 2 2 0 0 1 2 1 1 0 1:= K 2 0 0 pI (N 1 1 0 2 (W pb))
lemma pK: M 3 1 2 0 0 1 2 1 0 2 1:= Q (by decide)
lemma pL: M 1 3 2 0 2 0 0 1 0 0 3:= P (by decide)
lemma pM: Aug 1 2 2 0 0 0 2:= matrix_leaf (by decide)
lemma pN: Aug 2 2 2 0 0 2 2:= Z 2 0 0 (W pb) (W pb)
lemma pO: Aug 2 2 3 0 2 4 0:= Z 0 0 0 (W pM) (W pN)
lemma pP: M 3 3 2 0 2 0 4 1 0 0 3:= I 2 0 0 pL (N 1 1 0 3 (V pO))
lemma pQ: M 1 3 4 0 2 3 0 1 3 0 1:= P (by decide)
lemma pR: M 1 3 3 0 3 0 0 1 0 3 0:= P (by decide)
lemma pS: Aug 1 3 3 1 4 0 0:= matrix_leaf (by decide)
lemma pT: Aug 1 2 3 0 2 2 0:= matrix_leaf (by decide)
lemma pU: Aug 2 2 3 2 0 1 0:= Z 0 1 1 (W pc) pd
lemma pV: Aug 2 3 3 2 3 0 0:= Z 0 0 2 (W pT) (W pU)
lemma pW: Aug 3 3 3 3 0 0 2:= Z 2 1 2 (W pS) (W pV)
lemma pX: M 2 1 2 0 0 0 1 1 0 0 5:= Q (by decide)
lemma pY: M 1 2 2 0 2 0 0 1 0 1 5:= P (by decide)
lemma pZ: M 2 1 2 0 0 0 1 1 0 0 7:= Q (by decide)
lemma paa: M 1 2 2 0 2 0 0 1 0 1 7:= P (by decide)
lemma pab: M 2 2 2 0 2 0 1 1 0 1 7:= I 2 0 0 paa (N 1 1 1 7 pb)
lemma pac: Aug 2 3 3 0 3 2 2:= Z 2 0 0 (W pT) (V pl)
lemma pad: Aug 2 3 4 0 5 2 2:= Z 2 0 0 (W pT) pac
lemma pae: Aug 3 4 4 2 2 3 3:= Z 3 0 2 (W pad) (W pv)
lemma paf: M 4 6 9 9 8 0 0 1 0 0 0:= let a:=I 0 0 0 pH pJ; let b:=J 1 0 0 a pK; let c:=K 4 0 0 b pP; let d:=I 2 0 0 c pQ; let e:=K 4 0 0 pG d; let f:=I 0 0 3 pR (N 1 1 3 0 pW); let g:=K 0 3 2 f (N 1 0 3 3 (U (W pv))); let h:=J 0 0 5 e g; let i:=I 2 0 0 pY (N 1 1 1 5 pb); let j:=J 0 0 0 pX i; let k:=J 0 0 0 pZ pab; let l:=K 2 0 0 j k; let m:=I 2 0 2 l (N 1 2 0 5 pf); let n:=J 0 2 2 m (N 1 0 3 5 (U pae)); K 0 5 4 h n
lemma pag: M 1 3 2 0 2 0 0 0 0 0 0:= P (by decide)
lemma pah: M 2 1 2 0 1 0 0 0 1 0 0:= Q (by decide)
lemma pai: M 1 2 2 0 1 0 1 0 1 1 0:= P (by decide)
lemma paj: M 1 2 2 0 1 0 1 0 2 1 0:= P (by decide)
lemma pak: Aug 2 3 3 2 0 1 1:= Z 1 1 1 (W ps) (V pm)
lemma pal: Aug 1 3 3 0 6 0 1:= matrix_leaf (by decide)
lemma pam: Aug 1 2 2 0 1 0 2:= matrix_leaf (by decide)
lemma pan: Aug 2 2 3 1 1 3 0:= Z 0 0 1 (W pam) (W pd)
lemma pao: Aug 2 3 3 1 5 0 1:= Z 1 0 1 (W pT) (W pan)
lemma pap: Aug 3 3 3 1 1 1 5:= Z 5 0 1 (W pal) (U (W pao))
lemma paq: Aug 3 3 4 1 1 2 5:= Z 5 0 1 (W pal) pap
lemma par: Aug 1 3 5 0 5 0 2:= matrix_leaf (by decide)
lemma pas: Aug 1 3 5 0 6 3 0:= matrix_leaf (by decide)
lemma pat: Aug 1 3 3 0 3 0 2:= matrix_leaf (by decide)
lemma pau: Aug 3 3 4 3 2 2 0:= Z 0 0 3 (W pat) (U (V pW))
lemma pav: Aug 3 4 5 5 2 1 0:= Z 0 2 3 (W pv) (V pau)
lemma paw: Aug 3 5 5 5 5 0 1:= Z 1 0 5 (W pas) (V pav)
lemma pax: Aug 3 5 6 5 5 3 0:= Z 0 0 5 (W par) (V paw)
lemma pay: Aug 6 7 9 19 0 0 0:= let a:=I 1 0 0 pai paj; let b:=J 0 0 0 pah a; let c:=I 2 0 0 pag b; let d:=K 0 0 2 c (N 0 0 0 2 (W pak)); let e:=J 0 2 1 d (N 0 0 3 0 paq); let f:=K 0 3 5 e (N 0 0 0 4 (V pax)); (U (combine (by decide) paf f))
lemma paz: Aug 2 2 4 1 1 2 1:= Z 1 0 1 (W pb) pe
lemma paA: Aug 2 2 5 1 2 2 1:= Z 1 0 1 (W pb) (U paz)
lemma paB: Aug 2 3 4 1 2 3 1:= Z 1 0 1 (V pl) (V pe)
lemma paC: Aug 2 4 4 2 2 1 2:= Z 2 1 1 (W pi) (V paB)
lemma paD: Aug 2 4 5 2 4 1 2:= Z 2 0 2 (W pj) paC
lemma paE: Aug 2 5 6 3 6 3 0:= Z 0 1 2 (V paA) (V paD)
lemma paF: Aug 1 4 4 0 8 0 2:= matrix_leaf (by decide)
lemma paG: Aug 4 4 4 4 0 2 4:= Z 4 0 4 (W paF) (W pg)
lemma paH: Aug 5 6 6 9 9 0 0:= let a:=Z 4 0 4 (W paF) (U paG); let b:=Z 0 2 4 (W paD) (V a); Z 0 3 6 (W paE) (W b)
lemma paI: Aug 6 6 10 18 0 0 0:= Z 0 9 9 (W paH) (W paH)
lemma paJ: Aug 1 2 6 1 5 0 0:= matrix_leaf (by decide)
lemma paK: Aug 1 2 6 0 6 3 0:= matrix_leaf (by decide)
lemma paL: Aug 2 2 5 1 1 3 1:= Z 1 0 1 (W pb) paz
lemma paM: Aug 2 4 4 1 4 1 3:= Z 3 0 1 (W pj) (V paB)
lemma paN: Aug 2 4 5 1 6 1 3:= Z 3 0 1 (W pj) paM
lemma paO: Aug 2 5 6 2 9 4 0:= Z 0 1 1 (W paL) (V paN)
lemma paP: Aug 2 6 6 3 9 0 3:= Z 3 1 2 (W paJ) (V paO)
lemma paQ: Aug 1 5 6 0 15 3 0:= matrix_leaf (by decide)
lemma paR: Aug 2 3 6 2 3 4 0:= Z 0 1 1 (V pe) paB
lemma paS: Aug 3 3 5 3 2 4 0:= Z 0 0 3 (W pat) pau
lemma paT: Aug 3 3 6 3 2 6 0:= Z 0 0 3 (W pat) paS
lemma paU: Aug 3 5 6 5 10 0 0:= Y 0 2 3 (U paR) (U paT)
lemma paV: Aug 5 6 6 10 0 0 5:= Z 5 5 5 (W paU) (W paU)
lemma paW: Aug 6 7 11 21 0 0 0:= let a:=Z 3 0 3 (W paK) paP; let b:=Z 2 1 3 (W paJ) a; let c:=Z 2 0 4 (W paK) b; let d:=Z 1 1 4 (W paJ) c; let e:=Z 0 1 5 (W paJ) d; let f:=Z 0 5 10 (W paU) paV; let g:=Z 0 0 15 (W paQ) f; let h:=Z 0 0 15 (W paQ) g; Y 0 6 15 (U e) (U h)
lemma paX: Aug 1 2 3 0 2 1 1:= matrix_leaf (by decide)
lemma paY: Aug 2 3 7 2 5 4 0:= Z 0 0 2 (W pT) paR
lemma paZ: Aug 1 3 6 0 6 4 0:= matrix_leaf (by decide)
lemma pba: Aug 2 3 5 2 4 2 0:= Z 0 0 2 (W pT) pf
lemma pbb: Aug 2 3 6 2 6 2 0:= Z 0 0 2 (W pT) pba
lemma pbc: Aug 1 3 4 0 4 0 2:= matrix_leaf (by decide)
lemma pbd: Aug 3 4 5 4 4 2 0:= Z 0 0 4 (W pbc) pg
lemma pbe: Aug 1 7 8 1 18 4 0:= matrix_leaf (by decide)
lemma pbf: Aug 1 2 7 0 6 4 0:= matrix_leaf (by decide)
lemma pbg: Aug 2 6 6 4 6 0 2:= Z 2 1 3 (W paJ) (V paE)
lemma pbh: Aug 2 6 7 4 10 2 0:= Z 0 0 4 (W py) (V pbg)
lemma pbi: Aug 2 7 7 4 14 0 2:= Z 2 0 4 (W pbf) (V pbh)
lemma pbj: Aug 1 6 7 1 15 3 0:= matrix_leaf (by decide)
lemma pbk: Aug 2 3 6 1 6 5 0:= Z 0 0 1 (W pl) pn
lemma pbl: Aug 3 4 4 3 3 1 2:= Z 2 1 2 (W pn) (W pv)
lemma pbm: Aug 3 6 6 6 8 0 1:= let a:=Z 0 2 3 (W pv) pbl; Z 1 1 5 (W pbk) (V a)
lemma pbn: Aug 2 2 4 0 3 3 1:= Z 1 0 0 (U (V pk)) (V pk)
lemma pbo: Aug 2 2 4 1 2 3 0:= Z 0 0 1 (V pk) (W pd)
lemma pbp: Aug 2 4 4 1 6 1 2:= Z 2 0 1 (V pbn) (W pbo)
lemma pbq: Aug 2 4 6 2 7 2 1:= Z 1 1 1 (V paz) pbp
lemma pbr: Aug 2 4 4 3 4 0 0:= let a:=Z 0 1 1 (W pc) pe; Z 0 1 2 (W pbo) (V a)
lemma pbs: Aug 4 4 6 5 4 5 0:= let a:=Z 3 1 3 (W pbp) (W pbr); Z 0 1 4 (W paM) (U (W a))
lemma pbt: Aug 4 6 6 7 7 1 2:= Z 2 2 5 (W pbq) (W pbs)
lemma pbu: Aug 6 6 7 13 1 3 1:= Z 1 6 7 (W pbm) (W pbt)
lemma pbv: Aug 8 8 10 27 0 0 0:= let a:=Z 0 0 2 (W paX) paY; let b:=Z 0 0 4 (W pbc) pbd; let c:=Z 2 2 4 (W pbb) (V b); let d:=Z 0 0 6 (W paZ) (V c); let e:=Z 0 0 6 (W paZ) d; let f:=Z 0 2 6 (W a) (V e); let g:=Z 2 1 13 (W pbj) (V pbu); let h:=Z 0 4 14 (W pbi) (W g); let i:=Z 0 1 18 (W pbe) (W h); Z 0 8 19 (W f) (W i)
lemma pbw: Aug 1 2 8 1 5 3 0:= matrix_leaf (by decide)
lemma pbx: Aug 1 2 7 0 4 5 0:= matrix_leaf (by decide)
lemma pby: Aug 2 7 8 4 19 2 0:= Z 0 0 4 (W pbx) (V pbi)
lemma pbz: Aug 1 4 7 0 8 5 0:= matrix_leaf (by decide)
lemma pbA: Aug 1 2 4 0 2 3 0:= matrix_leaf (by decide)
lemma pbB: Aug 2 4 7 2 9 4 0:= let a:=Z 0 1 1 (W paz) (V paM); Z 0 0 2 (W pbA) a
lemma pbC: Aug 1 4 5 0 6 0 3:= matrix_leaf (by decide)
lemma pbD: Aug 2 2 4 0 2 2 2:= Z 2 0 0 (U (W pb)) pl
lemma pbE: Aug 1 2 3 0 3 0 1:= matrix_leaf (by decide)
lemma pbF: Aug 2 3 4 1 3 1 2:= Z 2 0 1 (W pbE) pu
lemma pbG: Aug 2 4 5 1 5 4 1:= Z 1 0 1 (V pbD) (V pbF)
lemma pbH: Aug 1 5 8 1 13 4 0:= matrix_leaf (by decide)
lemma pbI: Aug 2 2 5 0 2 3 2:= Z 2 0 0 (W pb) pbD
lemma pbJ: Aug 2 5 6 1 9 5 1:= Z 1 0 1 (W pbI) (V paN)
lemma pbK: Aug 2 5 8 2 12 6 0:= Z 0 1 1 (W paL) pbJ
lemma pbL: Aug 2 4 5 3 2 1 1:= Z 1 1 2 (W pi) paC
lemma pbM: Aug 2 5 5 3 5 1 1:= Z 1 0 3 (W pz) (V pbL)
lemma pbN: Aug 2 5 6 3 8 1 1:= Z 1 0 3 (W pz) pbM
lemma pbO: Aug 2 3 4 0 4 4 1:= Z 1 0 0 (W pl) (W pl)
lemma pbP: Aug 2 4 4 0 6 1 4:= Z 4 0 0 (W pj) (V pbO)
lemma pbQ: Aug 4 4 5 3 3 5 3:= Z 3 0 3 (W pbP) (U (W pbl))
lemma pbR: Aug 4 5 6 5 6 5 1:= Z 1 2 3 (W paD) (W pbQ)
lemma pbS: Aug 8 9 11 31 0 0 0:= let a:=Z 1 1 4 (W pbw) (V pby); let b:=Z 0 1 5 (W pbw) a; let c:=Z 0 1 2 (V paz) pbq; let d:=Z 1 2 3 (W po) (W pbl); let e:=Z 0 1 5 (W pbG) (W d); let f:=Z 0 0 6 (W pbC) e; let g:=Z 3 2 6 (W pbB) (V f); let h:=Z 0 0 8 (W pbz) (V g); let i:=Z 0 3 8 (W c) (V h); let j:=Z 3 3 5 (W pbN) (W pbR); let k:=Z 0 3 8 (W pbN) j; let l:=Z 1 2 11 (W pbK) (V k); let m:=Z 0 1 13 (W pbH) l; let n:=Z 6 11 14 (W i) (W m); Z 0 6 25 (W b) n
lemma pbT: Aug 1 2 8 0 6 5 0:= matrix_leaf (by decide)
lemma pbU: Aug 2 5 6 4 3 2 0:= Z 0 1 3 (V paL) (V pbL)
lemma pbV: Aug 2 7 8 6 11 0 0:= let a:=Z 1 1 4 (W paJ) (V pbU); let b:=Z 0 1 5 (W paJ) a; let c:=Z 0 0 6 (W pbf) (V b); Z 0 0 6 (W pbf) c
lemma pbW: Aug 2 8 8 6 16 0 0:= Z 0 0 6 (W pbT) (V pbV)
lemma pbX: Aug 2 8 9 6 21 0 0:= Z 0 0 6 (W pbT) pbW
lemma pbY: Aug 2 8 10 6 26 0 0:= Z 0 0 6 (W pbT) pbX
lemma pbZ: Aug 2 8 11 6 31 0 0:= Z 0 0 6 (W pbT) pbY
lemma pca: Aug 2 8 12 6 36 0 0:= Z 0 0 6 (W pbT) pbZ
lemma pcb: Aug 1 8 10 0 30 0 5:= matrix_leaf (by decide)
lemma pcc: Aug 1 8 8 0 24 0 5:= matrix_leaf (by decide)
lemma pcd: Aug 2 2 6 1 4 4 0:= Z 0 0 1 (V pk) (U pbo)
lemma pce: Aug 2 2 8 1 5 6 0:= Z 0 0 1 (V pk) pcd
lemma pcf: Aug 2 2 6 1 2 3 1:= Z 1 0 1 (W pb) paA
lemma pcg: Aug 2 4 6 1 8 4 1:= Z 1 0 1 (W pbA) pbG
lemma pch: Aug 2 8 8 4 20 0 3:= let a:=Z 3 1 1 (V pcd) (V pcg); let b:=Z 0 1 2 (W pcf) (V a); Z 3 1 3 (V pce) (V b)
lemma pci: Aug 2 2 4 0 3 5 0:= Z 0 0 0 (W pM) pt
lemma pcj: Aug 2 2 5 0 5 5 0:= Z 0 0 0 (W pM) (U pci)
lemma pck: Aug 2 2 6 0 5 7 0:= Z 0 0 0 (W pM) pcj
lemma pcl: Aug 2 2 7 0 5 9 0:= Z 0 0 0 (W pM) pck
lemma pcm: Aug 2 7 8 5 15 1 0:= let a:=Z 1 1 4 (W paJ) pbg; Z 0 0 5 (W pcl) (V a)
lemma pcn: Aug 2 2 6 1 1 4 1:= Z 1 0 1 (W pb) paL
lemma pco: Aug 2 6 6 2 9 2 3:= Z 3 1 1 (V pcn) (V pcg)
lemma pcp: Aug 2 6 7 2 13 3 2:= Z 2 0 2 (W py) (V pco)
lemma pcq: Aug 8 12 14 42 0 0 0:= let a:=Z 1 6 7 (U (W pbm)) (W pbt); let b:=Z 0 2 13 (W pcp) (V a); let c:=Z 0 5 15 (W pcm) (W b); let d:=Z 0 4 20 (W pch) (W c); let e:=Z 0 0 24 (W pcc) d; let f:=Z 2 6 24 (W pbY) (V e); let g:=Z 0 0 30 (W pcb) (V f); let h:=Z 0 0 30 (W pcb) g; let i:=Z 6 6 30 (W pca) (V h); Z 0 6 36 (W pca) i
lemma pcr: Aug 2 4 7 2 7 5 0:= Z 0 1 1 (W paz) pbG
lemma pcs: Aug 2 4 9 2 9 7 0:= Z 0 0 2 (V pbD) pcr
lemma pct: Aug 2 4 10 2 12 7 0:= Z 0 0 2 (W pbA) pcs
lemma pcu: Aug 1 2 4 1 3 1 0:= matrix_leaf (by decide)
lemma pcv: Aug 2 4 7 3 8 0 1:= Z 1 0 3 (W pj) pq
lemma pcw: Aug 2 4 7 3 6 1 1:= let a:=Z 1 1 2 (W pi) paD; Z 1 0 3 (W pj) a
lemma pcx: Aug 2 4 9 3 10 1 1:= let a:=Z 1 0 3 (W pj) pcw; Z 1 0 3 (W pj) a
lemma pcy: Aug 2 4 9 3 12 0 1:= let a:=Z 1 0 3 (W pj) pcv; Z 1 0 3 (W pj) a
lemma pcz: Aug 1 2 4 0 4 0 1:= matrix_leaf (by decide)
lemma pcA: Aug 2 4 4 1 2 2 3:= Z 3 0 1 (W pcz) (V paB)
lemma pcB: Aug 2 4 5 1 4 2 3:= Z 3 0 1 (W pj) pcA
lemma pcC: Aug 2 4 6 1 6 2 3:= Z 3 0 1 (W pj) pcB
lemma pcD: Aug 1 4 5 0 5 0 3:= matrix_leaf (by decide)
lemma pcE: Aug 2 3 3 0 3 1 3:= Z 3 0 0 (W pbE) (V pt)
lemma pcF: Aug 2 3 4 0 3 2 3:= Z 3 0 0 (W pbE) pcE
lemma pcG: Aug 2 4 5 0 5 5 2:= Z 2 0 0 (V pbD) (V pcF)
lemma pcH: Aug 2 3 3 0 6 1 1:= X 6 0 0 (V pal) pal
lemma pcI: Aug 3 3 3 0 1 2 6:= Z 6 0 0 (W pal) (W pcH)
lemma pcJ: Aug 3 3 4 0 1 3 6:= Z 6 0 0 (W pal) pcI
lemma pcK: Aug 3 4 5 3 2 6 0:= let a:=Z 0 1 2 (W ps) pak; Z 0 3 0 (W a) (V pcJ)
lemma pcL: Aug 4 5 5 3 11 2 2:= Z 2 0 3 (W pcG) (W pcK)
lemma pcM: Aug 4 5 6 3 11 5 2:= Z 2 0 3 (W pcD) pcL
lemma pcN: Aug 4 5 7 3 11 8 2:= Z 2 0 3 (W pcD) pcM
lemma pcO: Aug 4 11 13 17 16 6 0:= let a:=Z 1 0 3 (W pj) pcx; let b:=Z 1 0 3 (W pj) a; let c:=Z 1 0 3 (W pj) pcy; let d:=Z 1 0 3 (W pj) c; let e:=Z 3 0 1 (W pj) pcC; let f:=Z 3 0 1 (W pj) paN; let g:=Z 3 0 1 (W pj) f; let h:=Z 7 1 3 (W g) (V pcN); let i:=Z 4 1 4 (W e) (V h); let j:=Z 7 3 5 (W pcy) (V i); let k:=Z 2 3 8 (W pcx) (V j); let l:=Z 5 3 11 (W d) (V k); Z 0 3 14 (W b) (V l)
lemma pcP: Aug 4 13 15 23 23 0 0:= let a:=Z 0 0 2 (W pbA) pct; let b:=Z 0 0 2 (W pbA) a; let c:=Z 0 0 2 (W pbA) b; let d:=Z 0 1 3 (W pcu) pcv; let e:=Z 0 0 4 (W pj) d; let f:=Z 0 0 4 (W pj) e; let g:=Z 0 0 4 (W pj) f; let h:=Z 0 0 4 (W pj) g; let i:=Z 0 0 4 (W pj) h; let j:=Z 2 4 17 (W i) (V pcO); Z 0 2 21 (W c) j
lemma pcQ: Aug 8 13 15 46 0 0 0:= X 0 23 23 pcP pcP
lemma pcR: Aug 2 2 8 0 7 9 0:= let a:=Z 0 0 0 (W pM) (U pck); Z 0 0 0 (W pM) a
lemma pcS: Aug 2 2 4 0 1 3 2:= Z 2 0 0 (W pb) pl
lemma pcT: Aug 2 2 5 0 1 4 2:= Z 2 0 0 (W pb) pcS
lemma pcU: Aug 2 2 6 0 1 5 2:= Z 2 0 0 (W pb) pcT
lemma pcV: Aug 2 4 4 1 8 0 2:= Z 2 0 1 (W pci) (W pbo)
lemma pcW: Aug 2 4 6 1 11 4 0:= Z 0 0 1 (W pcS) (V pcV)
lemma pcX: Aug 2 6 6 1 18 0 4:= Z 4 0 1 (W pck) (V pcW)
lemma pcY: Aug 2 6 8 1 23 6 0:= Z 0 0 1 (W pcU) (V pcX)
lemma pcZ: Aug 2 8 8 2 28 0 5:= Z 5 1 1 (V pce) (V pcY)
lemma pda: Aug 2 8 16 4 56 0 3:= let a:=Z 5 0 2 (W pcR) pcZ; let b:=Z 4 1 2 (V pce) a; let c:=Z 4 0 3 (W pcR) b; Z 3 1 3 (V pce) c
lemma pdb: Aug 2 8 24 6 84 0 1:= let a:=Z 3 0 4 (W pcR) pda; let b:=Z 2 1 4 (V pce) a; let c:=Z 2 0 5 (W pcR) b; Z 1 1 5 (V pce) c
lemma pdc: Aug 2 8 28 7 98 0 0:= let a:=Z 1 0 6 (W pcR) pdb; Z 0 1 6 (V pce) a
lemma pdd: Aug 1 2 6 0 0 6 0:= matrix_leaf (by decide)
lemma pde: Aug 2 2 5 0 3 7 0:= Z 0 0 0 (W pM) pci
lemma pdf: Aug 2 2 6 0 3 9 0:= Z 0 0 0 (W pM) pde
lemma pdg: Aug 1 2 4 0 0 0 2:= matrix_leaf (by decide)
lemma pdh: Aug 2 4 4 0 6 0 5:= Z 5 0 0 (V pci) (V pci)
lemma pdi: Aug 2 4 5 0 6 7 0:= Z 0 0 0 (W pdg) (V pdh)
lemma pdj: Aug 2 4 6 0 6 9 0:= Z 0 0 0 (W pdg) pdi
lemma pdk: Aug 2 6 6 0 9 0 9:= Z 9 0 0 (V pdf) (V pdj)
lemma pdl: Aug 2 8 8 0 28 0 9:= let a:=Z 0 0 0 (W pdd) (V pdk); let b:=Z 0 0 0 (W pdd) a; Z 9 0 0 (V pcR) (V b)
lemma pdm: Aug 1 2 8 0 8 4 0:= matrix_leaf (by decide)
lemma pdn: Aug 1 2 8 1 7 0 0:= matrix_leaf (by decide)
lemma pdo: Aug 2 2 7 1 2 4 1:= Z 1 0 1 (W pb) pcf
lemma pdp: Aug 2 5 6 2 6 4 1:= Z 1 1 1 (V paA) (V pcB)
lemma pdq: Aug 2 6 6 2 9 1 4:= Z 4 0 2 (W paK) (V pdp)
lemma pdr: Aug 2 7 8 3 16 5 0:= let a:=Z 4 0 2 (W paK) pdq; Z 0 1 2 (W pdo) (V a)
lemma pds: Aug 2 8 8 4 16 0 4:= Z 4 1 3 (W pdn) (V pdr)
lemma pdt: Aug 2 8 21 4 68 0 4:= let a:=Z 4 0 4 (W pdm) pds; let b:=Z 4 0 4 (W pdm) a; let c:=Z 4 0 4 (W pdm) b; let d:=Z 4 0 4 (W pdm) c; let e:=Z 4 0 4 (W pdm) d; let f:=Z 4 0 4 (W pdm) e; let g:=Z 4 0 4 (W pdm) f; let h:=Z 4 0 4 (W pdm) g; let i:=Z 4 0 4 (W pdm) h; let j:=Z 4 0 4 (W pdm) i; let k:=Z 4 0 4 (W pdm) j; let l:=Z 4 0 4 (W pdm) k; Z 4 0 4 (W pdm) l
lemma pdu: Aug 2 3 3 1 0 2 2:= Z 2 0 1 (W pbE) (V pm)
lemma pdv: Aug 3 3 3 0 1 3 5:= Y 3 0 0 (U pat) (U pcE)
lemma pdw: Aug 3 3 6 0 8 8 1:= Z 1 0 0 (W pdv) (U (W pdv))
lemma pdx: Aug 3 3 8 1 10 10 0:= Z 0 1 0 (W pdu) pdw
lemma pdy: Aug 2 3 4 2 0 2 1:= Z 1 1 1 (W ps) pdu
lemma pdz: Aug 2 3 5 2 0 3 1:= Z 1 0 2 (W pbE) pdy
lemma pdA: Aug 2 3 6 2 0 4 1:= Z 1 0 2 (W pbE) pdz
lemma pdB: Aug 3 6 6 0 16 2 8:= Z 8 0 0 (V pdw) (V pdw)
lemma pdC: Aug 3 6 8 2 20 9 0:= Z 0 2 0 (W pdA) (V pdB)
lemma pdD: Aug 3 8 21 7 70 0 4:= let a:=Z 8 1 2 (V pdx) (V pdC); let b:=Z 7 1 3 (V pdx) a; let c:=Z 6 1 4 (V pdx) b; let d:=Z 5 1 5 (V pdx) c; Z 4 1 6 (V pdx) d
lemma pdE: Aug 3 3 3 0 2 3 4:= Y 3 0 0 (U pat) (U pac)
lemma pdF: Aug 3 3 6 0 6 8 2:= Z 2 0 0 (W pdE) (W pdE)
lemma pdG: Aug 1 3 6 0 3 5 0:= matrix_leaf (by decide)
lemma pdH: Aug 2 3 4 0 2 4 2:= Z 2 0 0 (V pl) (V pl)
lemma pdI: Aug 2 3 6 0 3 6 2:= Z 2 0 0 (V pl) pdH
lemma pdJ: Aug 1 3 5 1 8 0 0:= matrix_leaf (by decide)
lemma pdK: Aug 1 3 5 0 9 2 0:= matrix_leaf (by decide)
lemma pdL: Aug 3 3 4 0 2 2 6:= Z 6 0 0 (U (W pal)) pcI
lemma pdM: Aug 3 4 5 2 4 7 0:= Z 0 2 0 (W pdy) (V pdL)
lemma pdN: Aug 3 5 6 3 6 0 6:= let a:=Z 7 0 2 (W pdK) (V pdM); Z 6 1 2 (W pdJ) a
lemma pdO: Aug 3 6 8 3 17 8 0:= let a:=Z 0 0 3 (W pdI) (V pdN); Z 0 0 3 (W pdG) a
lemma pdP: Aug 3 8 18 8 54 0 3:= let a:=Z 0 2 0 (W pak) pdF; let b:=Z 7 1 3 (V pdx) (V pdO); let c:=Z 5 2 4 (V a) b; let d:=Z 4 1 6 (V pdx) c; Z 3 1 7 (V pdx) d
lemma pdQ: Aug 2 8 8 3 20 0 5:= Z 5 0 3 (W pdm) (V pdr)
lemma pdR: Aug 2 8 14 3 44 0 5:= let a:=Z 5 0 3 (W pdm) pdQ; let b:=Z 5 0 3 (W pdm) a; let c:=Z 5 0 3 (W pdm) b; let d:=Z 5 0 3 (W pdm) c; let e:=Z 5 0 3 (W pdm) d; Z 5 0 3 (W pdm) e
lemma pdS: Aug 2 2 7 1 1 5 1:= Z 1 0 1 (W pb) pcn
lemma pdT: Aug 2 6 6 1 12 1 5:= Z 5 0 1 (W paK) (V pbJ)
lemma pdU: Aug 2 7 8 2 20 6 0:= let a:=Z 5 0 1 (W paK) pdT; Z 0 1 1 (W pdS) (V a)
lemma pdV: Aug 2 8 8 2 24 0 6:= Z 6 0 2 (W pdm) (V pdU)
lemma pdW: Aug 2 8 9 2 28 0 6:= Z 6 0 2 (W pdm) pdV
lemma pdX: Aug 2 8 10 2 32 0 6:= Z 6 0 2 (W pdm) pdW
lemma pdY: Aug 2 8 12 2 40 0 6:= let a:=Z 6 0 2 (W pdm) pdX; Z 6 0 2 (W pdm) a
lemma pdZ: Aug 2 8 14 2 48 0 6:= let a:=Z 6 0 2 (W pdm) pdY; Z 6 0 2 (W pdm) a
lemma pea: Aug 1 2 6 0 2 5 0:= matrix_leaf (by decide)
lemma peb: Aug 1 2 5 0 5 0 1:= matrix_leaf (by decide)
lemma pec: Aug 1 2 5 1 4 0 0:= matrix_leaf (by decide)
lemma ped: Aug 1 2 4 0 0 4 0:= matrix_leaf (by decide)
lemma pee: Aug 2 4 5 0 10 5 0:= Z 0 0 0 (W ped) (V pdh)
lemma pef: Aug 2 5 5 1 10 0 4:= Z 4 1 0 (W pec) (V pee)
lemma peg: Aug 2 5 6 1 10 1 4:= Z 4 0 1 (W peb) pef
lemma peh: Aug 2 6 7 2 14 5 0:= Z 0 1 1 (W pcn) (V peg)
lemma pei: Aug 2 6 8 2 19 5 0:= Z 0 0 2 (W pea) peh
lemma pej: Aug 2 8 8 3 24 0 4:= Z 4 1 2 (V pce) (V pei)
lemma pek: Aug 1 2 6 0 6 0 1:= matrix_leaf (by decide)
lemma pel: Aug 2 5 6 1 6 5 2:= Z 2 0 1 (V pbI) (V pcB)
lemma pem: Aug 2 6 6 1 6 3 5:= Z 5 0 1 (W pek) (V pel)
lemma pen: Aug 2 4 4 1 6 0 3:= Z 3 0 1 (W pj) (V pn)
lemma peo: Aug 2 4 5 1 8 0 3:= Z 3 0 1 (W pj) pen
lemma pep: Aug 2 5 6 1 12 5 0:= Z 0 0 1 (W pcT) (V peo)
lemma peq: Aug 2 6 6 1 15 0 5:= Z 5 0 1 (W paK) (V pep)
lemma per: Aug 3 4 4 2 6 1 2:= Z 2 0 2 (W pbO) (W pf)
lemma pes: Aug 4 4 4 2 1 4 6:= Z 6 0 2 (W paF) (W per)
lemma pet: Aug 4 6 6 5 11 1 4:= let a:=Z 0 1 2 (W pcA) (W pes); Z 4 2 3 (W pbq) (W a)
lemma peu: Aug 6 6 6 6 1 9 10:= Z 10 1 5 (W peq) (W pet)
lemma pev: Aug 2 4 6 1 5 4 2:= Z 2 0 1 (V pbn) (V pcA)
lemma pew: Aug 2 6 6 1 15 1 4:= Z 4 0 1 (W pck) (V pcg)
lemma pex: Aug 8 14 14 35 0 12 15:= let a:=Z 3 1 3 (V pce) pej; let b:=Z 2 1 4 (V pce) a; let c:=Z 0 1 6 (W pem) (U (W peu)); let d:=Z 10 3 7 (W pdO) (W c); let e:=Z 7 3 10 (W pdO) d; let f:=Z 0 1 6 (W pem) (W peu); let g:=Z 3 1 1 (V pcn) (V pev); let h:=Z 10 1 5 (W pew) (W pet); let i:=Z 0 2 6 (W g) (W h); let j:=Z 4 7 8 (W f) (W i); let k:=Z 15 13 15 (W e) (W j); let l:=Z 6 5 28 (W b) (V k); Z 15 2 33 (W pdZ) (V l)
lemma pey: Aug 8 21 24 72 0 16 1:= let a:=Z 2 1 8 (V pdx) pdP; let b:=Z 2 1 4 (V pce) pda; let c:=Z 5 0 3 (W pdm) pdR; let d:=Z 5 0 3 (W pdm) c; let e:=Z 6 0 2 (W pdm) pdZ; let f:=Z 6 0 2 (W pdm) e; let g:=Z 9 3 35 (W pdR) (V pex); let h:=Z 18 2 38 (W f) (V g); let i:=Z 12 3 40 (W d) (V h); let j:=Z 18 5 43 (W b) (V i); let k:=Z 6 8 48 (W pdP) (V j); let l:=Z 14 7 56 (W pdD) (V k); Z 1 9 63 (W a) (V l)
lemma pez: Aug 8 26 28 91 0 14 0:= let a:=Z 9 0 0 (V pcR) pdl; let b:=Z 9 0 0 (V pcR) a; let c:=Z 9 0 0 (V pcR) b; let d:=Z 9 0 0 (V pcR) c; let e:=Z 9 0 0 (V pcR) d; let f:=Z 9 0 0 (V pcR) e; let g:=Z 9 0 0 (V pcR) f; let h:=Z 9 0 0 (V pcR) g; let i:=Z 9 0 0 (V pcR) h; let j:=Z 0 1 6 (V pce) pdb; let k:=Z 4 0 4 (W pdm) pdt; let l:=Z 4 0 4 (W pdm) k; let m:=Z 4 0 4 (W pdm) l; let n:=Z 3 1 7 (V pdx) pdD; let o:=Z 8 8 72 (W n) (V pey); let p:=Z 0 4 80 (W m) (V o); let q:=Z 5 7 84 (W j) (V p); Z 0 0 91 (W i) (V q)
lemma peA: Aug 8 28 30 105 0 0 0:= let a:=Z 7 7 91 (W pdc) (V pez); Z 0 7 98 (W pdc) a
lemma peB: M 1 4 4 0 4 0 0 1 0 0 0:= P (by decide)
lemma peC: M 2 2 1 0 0 0 2 1 1 0 0:= R (by decide)
lemma peD: Aug 2 2 4 0 2 4 1:= Z 1 0 0 (V pk) (V pk)
lemma peE: M 2 2 1 0 0 0 2 1 3 0 0:= R (by decide)
lemma peF: M 2 2 1 0 0 0 2 1 3 0 1:= R (by decide)
lemma peG: M 2 2 2 0 0 0 2 1 3 0 0:= K 2 0 0 peE peF
lemma peH: M 1 4 4 0 8 0 0 1 0 0 4:= P (by decide)
lemma peI: Aug 3 4 4 2 6 0 3:= Z 3 1 1 (W pn) (W pn)
lemma peJ: M 1 2 4 0 4 0 0 1 0 4 0:= P (by decide)
lemma peK: M 1 2 4 0 4 0 0 1 0 6 0:= P (by decide)
lemma peL: M 2 2 4 0 4 0 1 1 0 6 0:= I 4 0 0 peK (N 1 1 6 0 pcz)
lemma peM: Aug 1 4 4 1 9 0 0:= matrix_leaf (by decide)
lemma peN: Aug 2 4 4 0 10 0 3:= Z 3 0 0 (W pci) (W pci)
lemma peO: Aug 2 3 4 0 7 2 1:= Y 2 0 0 (U pbA) (U peD)
lemma peP: Aug 2 4 4 0 10 1 2:= Z 2 0 0 (W pbA) (V peO)
lemma peQ: Aug 4 4 4 0 1 5 10:= Z 10 0 0 (W peN) (W peP)
lemma peR: Aug 4 4 5 1 1 5 9:= Z 9 1 0 (W peM) peQ
lemma peS: M 5 8 8 5 25 0 8 1 0 0 0:= let a:=K 2 0 0 peC pI; let b:=K 2 0 0 a (N 1 1 0 2 pN); let c:=J 2 0 0 b (N 1 1 2 0 (U peD)); let d:=K 2 0 0 peG (N 1 3 0 2 pk); let e:=J 1 0 0 d (N 1 3 2 0 (U pcS)); let f:=I 4 0 0 c e; let g:=I 4 0 0 peB f; let h:=Z 6 0 2 (W paF) (W peI); let i:=I 6 0 2 peH (N 1 1 0 4 (U (V h))); let j:=K 5 0 2 g i; let k:=I 4 0 0 peJ (N 1 1 4 0 pcz); let l:=J 0 0 0 k peL; let m:=I 6 0 2 l (N 1 2 4 0 per); let n:=K 3 2 1 m (N 1 0 4 4 (U (V peR))); J 0 2 3 j n
lemma peT: M 3 2 1 0 0 0 3 1 5 0 0:= R (by decide)
lemma peU: M 3 2 1 0 0 0 3 1 5 0 1:= R (by decide)
lemma peV: M 3 2 2 0 0 0 3 1 5 0 0:= K 3 0 0 peT peU
lemma peW: Aug 2 2 3 0 0 3 2:= Z 2 0 0 (W pb) pN
lemma peX: Aug 2 3 3 0 0 3 3:= Z 3 0 0 (W pbE) (V peW)
lemma peY: Aug 2 3 4 0 0 4 3:= Z 3 0 0 (W pbE) peX
lemma peZ: M 3 2 1 0 0 0 3 1 8 0 0:= R (by decide)
lemma pfa: M 3 2 1 0 0 0 3 1 8 0 1:= R (by decide)
lemma pfb: M 3 2 2 0 0 0 3 1 8 0 0:= K 3 0 0 peZ pfa
lemma pfc: Aug 1 3 3 0 0 0 3:= matrix_leaf (by decide)
lemma pfd: Aug 2 3 3 0 6 0 2:= Z 2 0 0 (W pT) (W pO)
lemma pfe: Aug 3 3 3 0 0 3 6:= Z 6 0 0 (W pal) (W pfd)
lemma pff: Aug 3 3 4 0 6 6 0:= Z 0 0 0 (U (W pfc)) (W pfe)
lemma pfg: Aug 3 4 4 0 8 0 6:= Z 6 0 0 (W pr) (V pff)
lemma pfh: Aug 4 4 4 0 0 8 8:= Z 8 0 0 (W paF) (W pfg)
lemma pfi: Aug 4 4 5 0 0 10 8:= Z 8 0 0 (W paF) pfh
lemma pfj: Aug 4 4 6 0 0 12 8:= Z 8 0 0 (W paF) pfi
lemma pfk: Aug 1 4 6 0 12 0 2:= matrix_leaf (by decide)
lemma pfl: Aug 1 4 5 0 10 0 2:= matrix_leaf (by decide)
lemma pfm: Aug 4 5 5 0 0 10 10:= Z 10 0 0 (W pfl) (V pfi)
lemma pfn: Aug 4 5 6 0 0 12 10:= Z 10 0 0 (W pfl) pfm
lemma pfo: Aug 4 6 6 0 0 12 12:= Z 12 0 0 (W pfk) (V pfn)
lemma pfp: M 1 2 2 0 0 0 0 1 0 0 8:= P (by decide)
lemma pfq: M 1 2 2 0 0 0 0 1 0 0 10:= P (by decide)
lemma pfr: M 2 2 2 0 0 0 2 1 0 0 10:= I 0 0 0 pfq (N 1 1 0 10 pM)
lemma pfs: M 2 2 4 0 0 0 2 1 0 0 8:= let a:=I 0 0 0 pfp (N 1 1 0 8 pM); K 2 0 0 a pfr
lemma pft: Aug 1 2 2 0 4 0 0:= matrix_leaf (by decide)
lemma pfu: Aug 2 2 2 0 0 0 4:= Z 4 0 0 (W pft) (W pft)
lemma pfv: Aug 2 2 3 0 0 6 0:= Z 0 0 0 (W pM) (V pfu)
lemma pfw: Aug 2 2 4 0 0 8 0:= Z 0 0 0 (W pM) pfv
lemma pfx: Aug 1 4 4 0 4 0 3:= matrix_leaf (by decide)
lemma pfy: Aug 2 3 3 1 3 1 1:= Z 1 0 1 (W pT) (V pe)
lemma pfz: Aug 2 3 4 1 5 1 1:= Z 1 0 1 (W pT) pfy
lemma pfA: Aug 2 4 4 1 8 1 1:= Z 1 0 1 (W pbA) (V pfz)
lemma pfB: Aug 4 4 5 2 2 10 2:= let a:=Z 7 1 1 (W pfA) (W pfA); Z 2 0 2 (W pfx) (V a)
lemma pfC: M 1 4 5 0 10 0 0 1 0 0 12:= P (by decide)
lemma pfD: Aug 2 3 3 3 0 0 0:= Z 0 1 2 (W ps) (V pU)
lemma pfE: Aug 3 3 4 3 1 3 0:= Z 0 0 3 (W pcE) (W pfD)
lemma pfF: Aug 3 4 4 3 3 0 3:= Z 3 0 3 (W pr) (V pfE)
lemma pfG: Aug 4 4 5 5 0 5 1:= Z 1 2 3 (W po) (W pfF)
lemma pfH: Aug 1 3 4 0 3 3 0:= matrix_leaf (by decide)
lemma pfI: Aug 3 3 4 0 3 5 3:= let a:=Z 3 0 0 (W pat) (U (W pcE)); Z 3 0 0 (W pat) a
lemma pfJ: Aug 3 4 4 0 8 3 3:= Z 3 0 0 (W pfH) (W pfI)
lemma pfK: Aug 2 3 5 2 3 1 1:= Z 1 1 1 (W ps) pbF
lemma pfL: Aug 2 3 6 2 3 2 1:= Z 1 0 2 (W pbE) pfK
lemma pfM: Aug 2 3 5 0 5 5 1:= Z 1 0 0 (W pl) (V pcE)
lemma pfN: Aug 3 5 5 3 9 1 2:= Z 2 0 3 (W pfM) (W paS)
lemma pfO: Aug 3 5 6 3 9 3 2:= Z 2 0 3 (W par) pfN
lemma pfP: Aug 3 6 6 3 13 2 3:= Z 3 0 3 (W paZ) (V pfO)
lemma pfQ: Aug 2 4 5 3 4 0 1:= Z 1 1 2 (W pi) po
lemma pfR: Aug 4 4 4 2 2 4 5:= Z 5 1 1 (W pbp) (W pbp)
lemma pfS: Aug 4 4 5 2 5 7 2:= Z 2 0 2 (W pfx) (U (W pfR))
lemma pfT: Aug 4 5 6 5 7 3 2:= Z 2 3 2 (W pfQ) (W pfS)
lemma pfU: Aug 4 6 6 5 11 2 3:= Z 3 0 5 (W pD) (V pfT)
lemma pfV: M 11 8 9 24 3 0 13 1 0 0 8:= let a:=J 0 0 0 pfs (N 1 0 2 8 (U pfw)); let b:=I 6 0 2 a (N 1 2 0 8 (V per)); let c:=J 0 2 2 b (N 1 0 4 8 (U (V pfB))); let d:=I 5 0 5 pfC (N 1 1 0 12 (U pfG)); let e:=Z 2 0 0 (W pbA) (V pad); let f:=Z 2 0 0 (W pbA) e; let g:=Z 3 0 0 (W pfH) pfJ; let h:=Z 11 0 0 (W f) (W g); let i:=J 0 5 0 d (N 1 0 4 12 (U h)); let j:=K 8 4 5 c i; let k:=Z 0 2 3 (W pfL) (V pfP); let l:=Z 10 1 5 (W pew) (U (W pfU)); let m:=Z 0 4 6 (U (W pbg)) (W l); let n:=Z 5 5 10 (W k) (V m); I 3 9 15 j (N 1 5 0 8 n)
lemma pfW: M 2 2 1 0 0 0 2 1 11 0 0:= R (by decide)
lemma pfX: M 2 2 1 0 0 0 2 1 11 0 1:= R (by decide)
lemma pfY: M 2 2 1 0 0 0 2 1 13 0 0:= R (by decide)
lemma pfZ: M 2 2 1 0 0 0 2 1 13 0 1:= R (by decide)
lemma pga: M 2 2 1 0 0 0 2 1 15 0 0:= R (by decide)
lemma pgb: M 2 2 1 0 0 0 2 1 15 0 1:= R (by decide)
lemma pgc: Aug 2 4 4 0 8 1 3:= Z 3 0 0 (V pbn) (W pci)
lemma pgd: Aug 3 4 4 0 8 1 5:= X 8 0 0 paF pgc
lemma pge: Aug 4 4 4 0 1 7 8:= Z 8 0 0 (W paF) (W pgd)
lemma pgf: Aug 4 4 5 0 1 9 8:= Z 8 0 0 (W paF) pge
lemma pgg: Aug 4 4 6 0 1 11 8:= Z 8 0 0 (W paF) pgf
lemma pgh: Aug 2 4 6 0 13 1 3:= Z 3 0 0 (W pci) pgc
lemma pgi: Aug 4 6 8 2 3 10 11:= let a:=Z 4 0 2 (W pdh) (V pes); let b:=Z 11 0 2 (W pgh) (V a); Z 11 0 2 (W pgh) b
lemma pgj: M 6 8 8 5 20 0 19 1 11 0 0:= let a:=K 2 0 0 pfW pfX; let b:=K 1 0 1 a (N 1 11 0 2 (U pd)); let c:=J 0 1 0 b (N 1 11 2 0 (U pcS)); let d:=K 2 0 0 pfY pfZ; let e:=K 1 0 1 d (N 1 13 0 2 pd); let f:=J 1 1 0 e (N 1 13 2 0 (U peD)); let g:=K 2 0 0 pga pgb; let h:=K 1 0 1 g (N 1 15 0 2 (U pd)); let i:=J 0 1 0 h (N 1 15 2 0 (U pcS)); let j:=I 3 1 1 f i; let k:=I 2 1 2 c j; let l:=K 8 3 0 k (N 1 11 0 4 (U (V pgg))); J 0 3 2 l (N 1 11 4 0 (U pgi))
lemma pgk: M 2 2 1 0 0 0 2 1 17 0 0:= R (by decide)
lemma pgl: M 2 2 1 0 0 0 2 1 17 0 1:= R (by decide)
lemma pgm: M 2 2 2 0 0 0 2 1 17 0 0:= K 2 0 0 pgk pgl
lemma pgn: M 2 2 1 0 0 0 2 1 19 0 0:= R (by decide)
lemma pgo: M 2 2 1 0 0 0 2 1 19 0 1:= R (by decide)
lemma pgp: M 2 2 1 0 0 0 2 1 21 0 0:= R (by decide)
lemma pgq: M 2 2 1 0 0 0 2 1 21 0 1:= R (by decide)
lemma pgr: M 2 2 1 0 0 0 2 1 23 0 0:= R (by decide)
lemma pgs: M 2 2 1 0 0 0 2 1 23 0 1:= R (by decide)
lemma pgt: M 6 8 8 5 20 0 19 1 19 0 0:= let a:=K 2 0 0 pgn pgo; let b:=K 1 0 1 a (N 1 19 0 2 (U pd)); let c:=J 0 1 0 b (N 1 19 2 0 (U pcS)); let d:=K 2 0 0 pgp pgq; let e:=K 1 0 1 d (N 1 21 0 2 pd); let f:=J 1 1 0 e (N 1 21 2 0 (U peD)); let g:=K 2 0 0 pgr pgs; let h:=K 1 0 1 g (N 1 23 0 2 (U pd)); let i:=J 0 1 0 h (N 1 23 2 0 (U pcS)); let j:=I 3 1 1 f i; let k:=I 2 1 2 c j; let l:=K 8 3 0 k (N 1 19 0 4 (U (V pgg))); J 0 3 2 l (N 1 19 4 0 (U pgi))
lemma pgu: Aug 1 2 8 0 7 5 0:= matrix_leaf (by decide)
lemma pgv: Aug 1 3 8 0 12 4 0:= matrix_leaf (by decide)
lemma pgw: Aug 2 3 7 2 0 5 1:= Z 1 0 2 (W pbE) pdA
lemma pgx: Aug 1 3 6 0 9 3 0:= matrix_leaf (by decide)
lemma pgy: Aug 3 3 5 0 2 3 6:= Z 6 0 0 (W pal) pdL
lemma pgz: Aug 3 3 4 0 2 6 3:= Z 3 0 0 (W pat) (V pdE)
lemma pgA: Aug 3 3 5 0 2 8 3:= Z 3 0 0 (W pat) pgz
lemma pgB: Aug 3 5 6 0 11 9 2:= Z 2 0 0 (W pgy) (W pgA)
lemma pgC: Aug 3 6 6 0 14 2 9:= Z 9 0 0 (W pgx) (V pgB)
lemma pgD: Aug 1 8 9 0 36 0 4:= matrix_leaf (by decide)
lemma pgE: Aug 2 4 5 1 2 3 3:= Z 3 0 1 (W pcz) pcA
lemma pgF: Aug 2 4 6 1 2 4 3:= Z 3 0 1 (W pcz) pgE
lemma pgG: Aug 2 4 7 1 2 5 3:= Z 3 0 1 (W pcz) pgF
lemma pgH: Aug 2 4 6 1 9 5 0:= Z 0 0 1 (W pcS) (V pen)
lemma pgI: Aug 2 4 4 0 2 3 4:= Z 4 0 0 (W pcz) (V pdH)
lemma pgJ: Aug 2 4 5 0 2 4 4:= Z 4 0 0 (W pcz) pgI
lemma pgK: Aug 3 3 4 1 3 5 1:= Y 5 0 1 (U pr) (U pfz)
lemma pgL: Aug 3 4 4 1 5 1 5:= Z 5 0 1 (W pr) (V pgK)
lemma pgM: Aug 4 4 5 1 1 10 5:= Z 5 0 1 (W pdh) (W pgL)
lemma pgN: Aug 4 5 6 1 14 9 1:= Z 1 0 1 (W pgJ) (W pgM)
lemma pgO: Aug 4 6 7 2 19 1 8:= Z 8 1 1 (W pgH) (V pgN)
lemma pgP: Aug 4 7 8 3 24 11 0:= Z 0 1 2 (W pgG) (V pgO)
lemma pgQ: M 14 8 17 24 33 0 31 1 11 0 0:= let a:=K 1 0 1 pgm (N 1 17 0 2 pd); let b:=J 1 1 0 a (N 1 17 2 0 pbD); let c:=K 2 1 1 b (N 1 17 0 4 pen); let d:=Z 2 0 1 (W pci) pbp; let e:=Z 2 0 1 (V pbn) d; let f:=J 0 2 1 c (N 1 17 4 0 e); let g:=I 17 3 5 f pgt; let h:=I 12 5 8 pgj g; let i:=Z 4 0 3 (W pgu) pej; let j:=Z 9 0 0 (W pgx) pgC; let k:=Z 0 2 0 (W pgw) (V j); let l:=Z 10 0 2 (W pgv) (V k); let m:=Z 10 0 2 (W pgv) l; let n:=Z 21 3 3 (W pgP) (W pgP); let o:=Z 22 0 6 (W pdl) (W n); let p:=Z 30 0 6 (W pgD) (V o); let q:=Z 24 2 6 (W m) (V p); let r:=Z 21 3 8 (W i) q; K 31 13 11 h (N 1 11 0 8 (U (V r)))
lemma pgR: M 1 2 3 0 0 0 0 1 0 0 17:= P (by decide)
lemma pgS: Aug 1 2 3 0 4 1 0:= matrix_leaf (by decide)
lemma pgT: Aug 2 3 3 0 3 0 4:= Z 4 0 0 (W pgS) (V pO)
lemma pgU: M 1 2 2 0 0 0 0 1 0 0 20:= P (by decide)
lemma pgV: M 1 2 2 0 0 0 0 1 0 0 22:= P (by decide)
lemma pgW: M 2 2 2 0 0 0 2 1 0 0 22:= I 0 0 0 pgV (N 1 1 0 22 pM)
lemma pgX: Aug 4 4 5 2 1 6 6:= Z 6 0 2 (W paF) pes
lemma pgY: Aug 1 7 7 0 7 0 6:= matrix_leaf (by decide)
lemma pgZ: Aug 2 5 5 2 10 1 1:= Z 1 0 2 (W pde) (V pfK)
lemma pha: Aug 1 5 7 0 15 4 0:= matrix_leaf (by decide)
lemma phb: Aug 2 5 6 1 3 5 3:= Z 3 0 1 (V pcT) (V pgE)
lemma phc: Aug 2 3 5 0 7 2 2:= Z 2 0 0 (W pT) pad
lemma phd: Aug 2 3 4 0 6 0 3:= Z 3 0 0 (V pt) (V pt)
lemma phe: Aug 2 3 5 1 6 0 2:= Z 2 1 0 (W ps) phd
lemma phf: Aug 3 4 5 1 2 6 4:= Y 6 0 1 (U phc) (U phe)
lemma phg: Aug 4 5 5 2 9 1 7:= Y 1 1 1 (U pgE) (U phf)
lemma phh: Aug 7 7 8 7 17 19 0:= let a:=Z 0 1 2 (V paA) pgZ; let b:=Z 2 0 3 (W pcl) (V a); let c:=Z 8 1 2 (W pef) (W phg); let d:=Z 0 1 3 (W phb) (W c); let e:=Z 11 0 4 (W pha) (V d); let f:=Z 17 3 4 (W b) (W e); Z 0 0 7 (W pgY) (U (W f))
lemma phi: M 2 2 1 0 0 0 2 1 0 0 24:= R (by decide)
lemma phj: M 1 2 2 0 0 0 0 1 0 0 25:= P (by decide)
lemma phk: M 1 4 4 0 8 0 0 1 0 0 27:= P (by decide)
lemma phl: Aug 3 4 4 0 8 2 4:= Z 4 0 0 (W pbO) (W pbO)
lemma phm: Aug 4 4 4 0 2 6 8:= Z 8 0 0 (W paF) (W phl)
lemma phn: Aug 4 5 5 3 1 5 7:= let a:=Z 3 0 3 (W pdh) (W pbl); Z 7 0 3 (W pfl) (V a)
lemma pho: M 12 8 14 26 24 0 14 1 0 0 17:= let a:=I 0 0 0 pgR (N 1 1 0 17 peW); let b:=J 3 0 0 a (N 1 0 2 17 (U (V pgT))); let c:=I 2 0 2 b (N 1 3 0 17 (V pf)); let d:=I 0 0 0 pgU (N 1 1 0 20 pM); let e:=K 2 0 0 d pgW; let f:=J 0 0 0 e (N 1 0 2 20 (U pfw)); let g:=I 6 0 2 f (N 1 2 0 20 per); let h:=K 2 2 2 c g; let i:=Z 4 2 2 (W pp) (V pgX); let j:=Z 4 0 4 (W pE) i; let k:=J 0 4 4 h (N 1 0 4 17 (U j)); let l:=I 9 8 7 k (N 1 5 0 17 (V phh)); let m:=I 0 0 0 phj (N 1 1 0 25 pM); let n:=K 2 0 0 phi m; let o:=J 0 0 0 n (N 1 0 2 24 (U pfv)); let p:=I 5 0 1 o (N 1 2 0 24 (W pgK)); let q:=I 8 0 0 phk (N 1 1 0 27 (U (V phm))); let r:=K 5 1 0 p q; let s:=Z 7 0 3 (W pfl) phn; let t:=Z 7 0 3 (W pfl) s; let u:=J 0 1 3 r (N 1 0 4 24 (U t)); let v:=I 15 4 7 u (N 1 5 0 24 (W phh)); K 14 15 11 l v
lemma php: Aug 1 8 13 0 52 0 4:= matrix_leaf (by decide)
lemma phq: Aug 1 8 11 0 44 0 4:= matrix_leaf (by decide)
lemma phr: Aug 1 7 8 0 28 4 0:= matrix_leaf (by decide)
lemma phs: Aug 1 2 7 1 6 0 0:= matrix_leaf (by decide)
lemma pht: Aug 2 4 6 0 10 7 0:= Z 0 0 0 (W ped) pdi
lemma phu: Aug 2 6 6 0 15 0 7:= Z 7 0 0 (V pck) (V pht)
lemma phv: Aug 2 6 7 0 21 7 0:= Z 0 0 0 (W pdd) (V phu)
lemma phw: Aug 2 7 7 1 21 0 6:= Z 6 1 0 (W phs) (V phv)
lemma phx: Aug 1 5 6 0 6 0 4:= matrix_leaf (by decide)
lemma phy: Aug 1 4 5 0 4 4 0:= matrix_leaf (by decide)
lemma phz: Aug 1 4 5 0 12 2 0:= matrix_leaf (by decide)
lemma phA: Aug 3 4 4 4 0 1 2:= Y 1 2 2 (U pv) (U pv)
lemma phB: Aug 5 6 6 6 12 0 5:= let a:=X 0 0 4 pfx phA; let b:=Z 0 0 4 (W pfx) (W a); let c:=Z 8 0 4 (W phz) (V b); let d:=Z 0 0 4 (W phy) (V c); Z 5 2 4 (W paO) (W d)
lemma phC: Aug 5 6 7 6 12 9 0:= Z 0 0 6 (W phx) (V phB)
lemma phD: Aug 7 8 8 7 19 0 21:= let a:=Z 9 0 6 (W pha) (V phC); let b:=Z 15 1 6 (W phw) (W a); let c:=Z 0 0 7 (W pgY) (W b); Z 21 0 7 (W phr) (V c)
lemma phE: M 25 8 31 92 15 0 0 1 0 0 0:= let a:=K 3 0 0 peV (N 1 5 0 2 (U (V peW))); let b:=J 0 0 0 a (N 1 5 2 0 (U peY)); let c:=K 3 0 0 pfb (N 1 8 0 2 (U (V peW))); let d:=J 0 0 0 c (N 1 8 2 0 (U peY)); let e:=I 6 0 0 b d; let f:=K 12 0 0 e (N 1 5 0 4 (U (V pfj))); let g:=Z 12 0 0 (W pfk) pfo; let h:=Z 12 0 0 (W pfk) g; let i:=J 0 0 0 f (N 1 5 4 0 (U h)); let j:=I 25 5 0 peS i; let k:=K 8 5 24 j pfV; let l:=I 4 29 24 k pgQ; let m:=Z 17 2 7 (W pdV) (W phD); let n:=Z 27 0 9 (W pgD) (V m); let o:=Z 27 0 9 (W pgD) n; let p:=Z 23 2 9 (W pdX) (V o); let q:=Z 33 0 11 (W phq) (V p); let r:=Z 33 0 11 (W phq) q; let s:=Z 29 2 11 (W pdY) (V r); let t:=Z 39 0 13 (W php) (V s); let u:=Z 39 0 13 (W php) t; let v:=I 11 26 13 pho (N 1 12 0 17 (U u)); K 0 53 39 l v
lemma phF: M 2 1 2 0 0 1 0 0 0 0 0:= Q (by decide)
lemma phG: M 2 1 2 0 0 1 0 0 0 1 0:= Q (by decide)
lemma phH: M 2 2 2 0 0 1 0 0 0 0 0:= J 1 0 0 phF phG
lemma phI: M 2 2 3 0 2 1 0 0 0 0 0:= K 0 0 0 phH (N 0 0 0 2 (U (W pM)))
lemma phJ: M 2 2 1 0 0 0 2 0 2 0 0:= R (by decide)
lemma phK: M 2 1 2 0 1 0 0 0 2 1 1:= Q (by decide)
lemma phL: Aug 1 4 4 0 9 0 2:= matrix_leaf (by decide)
lemma phM: Aug 4 4 4 0 1 6 9:= Y 6 0 0 (U pdh) (U pbP)
lemma phN: Aug 4 4 6 1 2 7 8:= Z 8 1 0 (W pfA) phM
lemma phO: Aug 2 4 8 1 14 6 0:= Z 0 0 1 (W pcS) pcW
lemma phP: Aug 2 4 5 1 7 3 1:= Z 1 0 1 (W pbA) (V paM)
lemma phQ: Aug 2 4 6 1 10 3 1:= Z 1 0 1 (W pbA) phP
lemma phR: Aug 2 3 4 1 0 3 2:= Z 2 0 1 (W pbE) pdu
lemma phS: Aug 2 4 4 1 0 3 3:= Z 3 0 1 (W pcz) (V phR)
lemma phT: Aug 4 4 6 1 10 11 0:= Z 0 1 0 (W phS) (W pge)
lemma phU: Aug 4 6 6 2 14 1 9:= Z 9 1 1 (W phQ) (W phT)
lemma phV: Aug 4 8 8 4 24 0 11:= let a:=Z 0 1 2 (W pgF) (V phU); Z 11 1 3 (W phO) (V a)
lemma phW: M 4 8 31 15 92 0 0 0 0 0 0:= let a:=J 1 0 0 phI (N 0 0 2 0 (U pl)); let b:=J 0 0 0 (N 0 2 0 1 (U pM)) phK; let c:=K 2 0 0 phJ b; let d:=J 0 0 0 c (N 0 2 2 0 (U peW)); let e:=I 4 0 0 a d; let f:=Z 7 1 1 (W pcV) (W pcV); let g:=K 4 0 2 e (N 0 0 0 3 (U (V f))); let h:=Z 8 0 1 (W phL) phN; let i:=J 0 2 1 g (N 0 0 4 0 (U h)); let j:=K 8 3 4 i (N 0 0 0 7 phV); let k:=Z 10 1 4 (W phO) phV; let l:=Z 9 1 5 (W phO) k; let m:=Z 8 1 6 (W phO) l; let n:=Z 7 1 7 (W phO) m; K 0 7 8 j (N 0 0 0 15 n)
lemma phX: Aug 8 29 31 109 0 0 0:= (U (combine (by decide) phE phW))
lemma phY: Aug 1 8 8 3 27 0 0:= matrix_leaf (by decide)
lemma phZ: Aug 1 2 8 0 5 6 0:= matrix_leaf (by decide)
lemma pia: Aug 1 2 7 0 5 5 0:= matrix_leaf (by decide)
lemma pib: Aug 2 4 5 2 5 3 0:= Z 0 1 1 (W paz) (V pbF)
lemma pic: Aug 2 5 5 3 5 0 2:= Z 2 1 2 (W pec) (V pib)
lemma pid: Aug 2 5 6 4 5 0 1:= Z 1 1 3 (W pec) pic
lemma pie: Aug 2 8 8 5 25 0 0:= let a:=Z 0 1 4 (W pec) pid; let b:=Z 0 0 5 (W pcl) (V a); let c:=Z 0 0 5 (W pia) b; Z 0 0 5 (W phZ) (V c)
lemma pif: Aug 2 5 6 2 3 4 2:= Z 2 1 1 (V paL) (V pgE)
lemma pig: Aug 2 6 6 2 6 2 4:= Z 4 0 2 (W paK) (V pif)
lemma pih: Aug 2 6 7 2 9 2 4:= Z 4 0 2 (W paK) pig
lemma pii: Aug 1 6 6 0 18 0 3:= matrix_leaf (by decide)
lemma pij: Aug 2 5 6 3 11 1 0:= Z 0 0 3 (W pde) (V pfQ)
lemma pik: Aug 2 4 4 1 4 2 2:= Z 2 0 1 (V pbn) (V paz)
lemma pil: Aug 2 4 6 2 5 3 1:= Z 1 1 1 (V paz) pik
lemma pim: Aug 4 4 5 4 3 6 0:= let a:=Z 3 1 3 (W pen) (W pbr); Z 0 0 4 (W pfx) (W a)
lemma pin: Aug 8 8 12 30 0 0 0:= let a:=Z 1 0 3 (W py) (V pij); let b:=Z 0 0 4 (W pfx) pim; let c:=Z 1 2 4 (W pil) (W b); let d:=Z 9 3 6 (W a) (W c); let e:=Z 9 0 9 (W pii) (U d); let f:=Z 0 2 9 (W pih) (W e); let g:=Z 0 6 11 (W pbV) (W f); let h:=Z 8 5 17 (W pie) (W g); let i:=Z 3 5 22 (W pie) h; Z 0 3 27 (W phY) i
lemma pio: Aug 1 8 9 3 31 0 0:= matrix_leaf (by decide)
lemma pip: Aug 3 3 6 3 4 4 0:= Z 0 0 3 (W pat) (U paS)
lemma piq: Aug 3 3 7 3 4 6 0:= Z 0 0 3 (W pat) pip
lemma pir: Aug 3 4 6 1 9 7 1:= Z 1 0 1 (W pdH) (V pgL)
lemma pis: Aug 3 6 8 5 11 6 0:= let a:=Z 1 1 1 (W ps) phe; let b:=Z 5 2 1 (W a) (V pir); Z 0 2 3 (W pfL) (V b)
lemma pit: Aug 1 5 6 0 10 4 0:= matrix_leaf (by decide)
lemma piu: Aug 1 4 5 1 8 0 1:= matrix_leaf (by decide)
lemma piv: Aug 2 4 5 2 2 2 2:= Z 2 0 2 (W pcz) paC
lemma piw: Aug 2 4 6 3 2 2 1:= Z 1 1 2 (W pi) piv
lemma pix: Aug 2 5 5 2 5 1 3:= Z 3 1 1 (W pec) (V pbG)
lemma piy: Aug 3 4 5 3 6 3 0:= Z 0 0 3 (W pfH) (V pfF)
lemma piz: Aug 6 6 6 6 4 4 12:= let a:=Z 5 1 3 (W peo) (W piy); let b:=Z 1 2 4 (W pix) (W a); let c:=Z 4 0 6 (W pit) (W b); Z 12 0 6 (W pii) (U (W c))
lemma piA: Aug 8 9 11 28 0 0 6:= let a:=Z 0 0 2 (W paX) pba; let b:=Z 0 0 2 (W pT) a; let c:=Z 0 0 2 (W pT) b; let d:=Z 0 0 3 (W pat) piq; let e:=Z 3 3 5 (V d) (V pis); let f:=Z 1 2 8 (W c) e; let g:=Z 6 1 2 (W piu) (V pfS); let h:=Z 2 3 3 (W pbM) (W g); let i:=Z 4 0 6 (W pit) (W h); let j:=Z 0 2 6 (W pdp) (V i); let k:=Z 1 1 3 (V pcd) (V piw); let l:=Z 0 4 6 (W k) (V piz); let m:=Z 5 8 10 (W j) (V l); Y 0 10 18 (U f) (U m)
lemma piB: Aug 8 9 13 34 0 0 0:= let a:=Z 3 3 28 (W pio) piA; Z 0 3 31 (W pio) a
lemma piC: Aug 2 8 13 6 41 0 0:= Z 0 0 6 (W pbT) pca
lemma piD: Aug 2 8 15 6 51 0 0:= let a:=Z 0 0 6 (W pbT) piC; Z 0 0 6 (W pbT) a
lemma piE: Aug 1 8 13 0 39 0 5:= matrix_leaf (by decide)
lemma piF: Aug 1 8 11 0 33 0 5:= matrix_leaf (by decide)
lemma piG: Aug 1 8 9 0 27 0 5:= matrix_leaf (by decide)
lemma piH: Aug 1 7 8 0 21 5 0:= matrix_leaf (by decide)
lemma piI: Aug 1 5 8 0 15 5 0:= matrix_leaf (by decide)
lemma piJ: Aug 2 5 7 4 11 0 0:= Z 0 0 4 (W pz) pB
lemma piK: Aug 2 5 5 1 10 1 3:= Z 3 0 1 (W pz) (V phP)
lemma piL: Aug 8 11 13 33 0 14 0:= let a:=Z 0 2 5 (W pib) (W pav); let b:=Z 3 1 7 (W piK) (W a); let c:=Z 0 3 8 (W pbN) (V b); let d:=Z 0 4 11 (W piJ) (V c); let e:=Z 0 0 15 (W piI) (V d); let f:=X 1 6 15 pbW e; let g:=Z 0 0 21 (W piH) f; let h:=Z 0 6 21 (W pbX) (W g); let i:=Z 0 0 27 (W piG) h; let j:=Z 0 0 27 (W piG) i; let k:=Z 4 6 27 (W pbZ) (V j); let l:=Z 0 0 33 (W piF) (V k); Z 0 0 33 (W piF) l
lemma piM: Aug 8 15 19 57 0 0 0:= let a:=Z 8 6 33 (W piC) (V piL); let b:=Z 0 0 39 (W piE) (V a); let c:=Z 0 0 39 (W piE) b; let d:=Z 12 6 39 (W piD) (V c); let e:=Z 6 6 45 (W piD) d; Z 0 6 51 (W piD) e
lemma piN: M 2 1 2 0 0 1 0 1 0 0 0:= Q (by decide)
lemma piO: M 2 1 2 0 0 1 0 1 0 1 0:= Q (by decide)
lemma piP: M 2 2 1 0 0 1 0 1 0 0 2:= R (by decide)
lemma piQ: M 2 2 1 0 0 1 0 1 0 2 0:= R (by decide)
lemma piR: M 1 2 2 0 2 0 0 1 0 2 1:= P (by decide)
lemma piS: M 1 4 2 0 4 0 0 1 0 0 3:= P (by decide)
lemma piT: M 3 2 1 0 0 0 3 1 2 0 0:= R (by decide)
lemma piU: M 3 2 1 0 0 0 3 1 2 0 1:= R (by decide)
lemma piV: M 3 2 2 0 0 0 3 1 2 0 0:= K 3 0 0 piT piU
lemma piW: M 1 2 2 0 0 0 0 1 0 4 0:= P (by decide)
lemma piX: M 1 2 2 0 0 0 0 1 0 6 0:= P (by decide)
lemma piY: Aug 1 2 3 0 0 3 0:= matrix_leaf (by decide)
lemma piZ: Aug 2 3 4 0 6 4 0:= Z 0 0 0 (W piY) (V pgT)
lemma pja: M 5 8 5 5 7 0 11 1 0 0 0:= let a:=J 1 0 0 piN piO; let b:=K 0 0 0 a piP; let c:=I 2 0 0 piR (N 1 1 2 1 (V pb)); let d:=K 0 0 0 piQ c; let e:=J 2 0 0 b d; let f:=I 4 0 0 piS (N 1 1 0 3 (V pcz)); let g:=K 0 0 0 e f; let h:=J 0 0 0 piV (N 1 2 2 0 (U (V peW))); let i:=K 5 0 1 h (N 1 2 0 2 (V pgK)); let j:=I 5 0 1 g i; let k:=I 0 0 0 piW (N 1 1 4 0 pM); let l:=I 0 0 0 piX (N 1 1 6 0 pM); let m:=J 0 0 0 k l; let n:=K 4 0 0 m (N 1 0 4 2 (V piZ)); let o:=Z 2 0 4 (W pr) phA; let p:=I 2 0 4 n (N 1 2 4 0 o); J 0 1 4 j p
lemma pjb: M 1 4 5 0 10 0 0 1 0 0 5:= P (by decide)
lemma pjc: Aug 3 4 4 0 4 4 5:= Z 5 0 0 (W pad) (W pad)
lemma pjd: Aug 4 4 4 0 4 5 7:= X 4 0 0 pfx (V pjc)
lemma pje: Aug 4 5 5 0 5 6 10:= let a:=Z 4 0 0 (W pfx) (W pjd); Z 10 0 0 (W pfl) (V a)
lemma pjf: Aug 2 4 5 0 8 1 4:= Z 4 0 0 (W pj) pbP
lemma pjg: Aug 2 5 6 3 3 3 1:= Z 1 1 2 (V paL) (V piv)
lemma pjh: Aug 1 5 6 0 18 0 2:= matrix_leaf (by decide)
lemma pji: Aug 3 4 5 3 3 4 1:= Z 1 0 3 (W pbc) (V pbl)
lemma pjj: Aug 5 5 6 3 3 15 3:= let a:=Z 3 0 3 (W pdi) (W pji); let b:=Z 1 0 3 (W phy) (V a); Y 15 0 3 (U pjh) (U b)
lemma pjk: M 11 8 10 20 8 0 20 1 0 0 0:= let a:=I 5 0 5 pjb (N 1 1 0 5 (U pfG)); let b:=J 0 5 0 a (N 1 0 4 5 (U pje)); let c:=K 6 5 5 pja b; let d:=J 0 0 0 peV (N 1 5 2 0 (U (V peW))); let e:=K 5 0 1 d (N 1 5 0 2 (V pgK)); let f:=J 0 0 0 pfb (N 1 8 2 0 (U (V peW))); let g:=K 5 0 1 f (N 1 8 0 2 (V pgK)); let h:=I 4 1 1 e g; let i:=Z 6 0 2 (W pjf) (V pgX); let j:=J 0 2 2 h (N 1 5 4 0 (U (V i))); let k:=Z 0 3 3 (W pjg) (W pjj); let l:=Z 0 0 6 (W phx) k; let m:=K 14 4 6 j (N 1 5 0 5 (W l)); I 8 10 10 c m
lemma pjl: M 2 2 1 0 0 1 0 1 0 0 12:= R (by decide)
lemma pjm: M 1 2 2 0 0 0 0 1 0 0 13:= P (by decide)
lemma pjn: Aug 3 4 4 0 4 3 6:= Z 6 0 0 (W pr) (V pgz)
lemma pjo: Aug 3 4 5 0 6 3 6:= Z 6 0 0 (W pr) pjn
lemma pjp: M 1 4 5 0 10 0 0 1 0 0 15:= P (by decide)
lemma pjq: Aug 1 6 8 0 24 4 0:= matrix_leaf (by decide)
lemma pjr: Aug 2 5 5 1 5 2 4:= Z 4 0 1 (W peb) (V pbG)
lemma pjs: Aug 2 5 6 1 5 3 4:= Z 4 0 1 (W peb) pjr
lemma pjt: Aug 2 6 7 2 7 5 2:= Z 2 1 1 (V pcf) (V pjs)
lemma pju: Aug 2 4 6 2 9 1 1:= Z 1 1 1 (W pbo) pbp
lemma pjv: Aug 4 4 4 0 2 4 10:= Z 10 0 0 (W peP) (W peP)
lemma pjw: Aug 4 5 6 2 7 12 1:= let a:=Z 9 1 0 (W peM) pjv; Z 1 1 1 (W pgE) (W a)
lemma pjx: M 11 8 10 20 11 0 20 1 0 0 10:= let a:=J 0 0 0 pfr (N 1 0 2 10 (U (V pfu))); let b:=I 0 0 0 pjm (N 1 1 0 13 (V pM)); let c:=K 0 0 0 pjl b; let d:=J 1 0 2 c (N 1 0 2 12 pU); let e:=K 0 0 2 a d; let f:=I 4 2 0 e (N 1 2 0 10 pjo); let g:=Z 3 0 3 (W pbP) (W pbl); let h:=Z 5 1 3 (W piu) (V g); let i:=J 0 2 4 f (N 1 0 4 10 (U (V h))); let j:=I 5 0 5 pjp (N 1 1 0 15 (U pfG)); let k:=J 0 5 0 j (N 1 0 4 15 (U pje)); let l:=K 5 6 5 i k; let m:=Z 1 0 2 (W pdf) (V pju); let n:=Z 4 3 2 (W paE) (W pjw); let o:=Z 13 2 5 (W m) (W n); let p:=Z 0 2 7 (W pjt) (W o); let q:=Z 15 0 9 (W pjq) (V p); let r:=Z 15 0 9 (W pjq) q; let s:=Z 15 0 9 (W pjq) r; I 11 11 9 l (N 1 5 0 10 s)
lemma pjy: M 2 2 1 0 0 0 1 0 0 0 0:= R (by decide)
lemma pjz: M 2 2 1 0 0 0 1 0 0 0 1:= R (by decide)
lemma pjA: M 2 2 2 0 0 0 1 0 0 0 0:= K 1 0 0 pjy pjz
lemma pjB: M 3 2 1 0 0 0 3 0 2 0 0:= R (by decide)
lemma pjC: M 3 2 1 0 0 0 3 0 2 0 1:= R (by decide)
lemma pjD: M 3 2 2 0 0 0 3 0 2 0 0:= K 3 0 0 pjB pjC
lemma pjE: Aug 1 5 5 0 5 0 4:= matrix_leaf (by decide)
lemma pjF: Aug 3 5 5 4 7 0 2:= Z 2 0 4 (W pas) (V pbd)
lemma pjG: Aug 5 5 6 5 6 10 0:= let a:=Z 6 1 4 (W pef) (W pjF); Z 0 0 5 (W pjE) (W a)
lemma pjH: Aug 1 2 5 0 2 4 0:= matrix_leaf (by decide)
lemma pjI: Aug 2 5 8 2 17 4 0:= let a:=Z 0 0 2 (W pjH) paO; Z 0 0 2 (W pjH) a
lemma pjJ: M 5 8 20 19 40 0 0 0 0 0 0:= let a:=J 0 0 0 pjA (N 0 0 2 0 (U pN)); let b:=Z 2 0 0 (W paX) pac; let c:=K 3 0 0 a (N 0 0 0 2 (V b)); let d:=J 0 0 0 pjD (N 0 2 2 0 (U (V peW))); let e:=K 5 0 1 d (N 0 2 0 2 (V pgK)); let f:=I 5 0 1 c e; let g:=J 0 1 3 f (N 0 0 4 0 (U phn)); let h:=Z 0 0 5 (W pjE) (U pjG); let i:=Z 0 0 5 (W pjE) h; let j:=K 10 4 5 g (N 0 0 0 5 (V i)); let k:=Z 0 0 6 (W phx) phC; let l:=Z 11 2 6 (W pjI) (V k); let m:=Z 9 2 8 (W pjI) l; K 0 9 10 j (N 0 0 0 10 m)
lemma pjK: Aug 8 16 20 61 0 0 0:= let a:=K 0 20 20 pjk pjx; (U (combine (by decide) a pjJ))
lemma pjL: Aug 2 2 7 1 3 3 1:= Z 1 0 1 (W pb) (U pcf)
lemma pjM: Aug 2 6 6 3 6 1 3:= Z 3 1 2 (W paJ) (V pdp)
lemma pjN: Aug 2 6 7 3 9 1 3:= Z 3 0 3 (W paK) pjM
lemma pjO: Aug 2 7 8 4 12 4 0:= Z 0 1 3 (V pjL) (V pjN)
lemma pjP: Aug 7 8 8 16 16 0 0:= let a:=Z 9 0 9 (W pii) (W paH); let b:=Z 9 0 9 (W pii) (U a); let c:=Z 0 3 9 (W pjN) (V b); Z 0 4 12 (W pjO) (W c)
lemma pjQ: Aug 8 8 14 32 0 0 0:= Z 0 16 16 (W pjP) (W pjP)
lemma pjR: Aug 2 3 5 1 3 2 2:= Z 2 0 1 (W pbE) pbF
lemma pjS: Aug 3 3 4 2 0 4 2:= Z 2 1 1 (W pu) (W pu)
lemma pjT: Aug 3 4 4 2 2 2 4:= Z 4 0 2 (W pr) (V pjS)
lemma pjU: Aug 3 4 5 2 4 2 4:= Z 4 0 2 (W pr) pjT
lemma pjV: Aug 3 5 6 3 6 6 1:= Z 1 1 2 (W pjR) (V pjU)
lemma pjW: Aug 5 6 6 6 12 2 3:= Z 3 4 2 (W pid) (W pjw)
lemma pjX: Aug 5 8 9 12 24 0 0:= let a:=Z 0 1 3 (W pjR) pjV; let b:=Z 0 2 6 (W pdp) (V pjW); Z 0 4 8 (W a) (V b)
lemma pjY: Aug 8 9 15 36 0 0 0:= let a:=Z 12 12 12 (W pjX) (W pjX); Z 0 12 24 (W pjX) a
lemma pjZ: Aug 2 3 6 1 3 5 1:= Z 1 0 1 (V pl) paB
lemma pka: Aug 2 3 8 2 4 6 0:= Z 0 1 1 (V pe) pjZ
lemma pkb: Aug 2 3 9 2 6 6 0:= Z 0 0 2 (W pT) pka
lemma pkc: Aug 2 3 10 2 8 6 0:= Z 0 0 2 (W pT) pkb
lemma pkd: Aug 1 3 8 0 8 0 2:= matrix_leaf (by decide)
lemma pke: Aug 3 3 5 3 3 3 0:= Z 0 0 3 (W pat) (U pfE)
lemma pkf: Aug 3 3 6 3 3 5 0:= Z 0 0 3 (W pat) pke
lemma pkg: Aug 1 3 4 1 6 0 0:= matrix_leaf (by decide)
lemma pkh: Aug 3 3 4 1 2 6 1:= Y 6 1 0 (U pkg) (U peO)
lemma pki: Aug 3 4 6 1 13 4 1:= let a:=Z 2 0 1 (W pfH) (W pkh); Z 1 0 1 (W pdH) (V a)
lemma pkj: Aug 3 6 6 3 15 2 2:= Z 2 2 1 (W pfL) (V pki)
lemma pkk: Aug 3 8 9 8 24 0 0:= let a:=Z 0 0 3 (W pat) (U pkf); let b:=Z 0 0 3 (W pat) a; let c:=Z 0 2 3 (W pfL) pkj; Z 0 3 5 (W b) (V c)
lemma pkl: Aug 1 2 9 0 6 6 0:= matrix_leaf (by decide)
lemma pkm: Aug 1 2 9 0 8 5 0:= matrix_leaf (by decide)
lemma pkn: Aug 2 8 8 6 8 0 2:= let a:=Z 2 1 3 (W paJ) pjM; let b:=Z 0 1 4 (V pdo) (V a); Z 2 1 5 (W pdn) (V b)
lemma pko: Aug 2 9 10 6 24 2 0:= let a:=Z 0 0 6 (W pbT) (V pkn); let b:=Z 2 0 6 (W pkm) (V a); Z 0 0 6 (W pkl) (V b)
lemma pkp: Aug 1 8 9 0 24 6 0:= matrix_leaf (by decide)
lemma pkq: Aug 2 6 6 3 12 1 1:= Z 1 0 3 (W py) (V pbN)
lemma pkr: Aug 4 4 5 4 4 5 0:= Z 0 0 4 (W pfx) (U (W paG))
lemma pks: Aug 4 4 6 4 5 7 0:= Z 0 0 4 (W pfx) (U pkr)
lemma pkt: Aug 6 6 6 9 2 4 6:= let a:=Z 3 2 4 (W pbq) (W pks); Z 6 3 6 (W pkq) (W a)
lemma pku: Aug 9 10 10 30 10 0 0:= let a:=Z 0 2 9 (W pdq) (W pkt); let b:=Z 0 5 11 (W pis) (W a); let c:=Z 8 8 16 (W pkk) (W b); let d:=Z 0 0 24 (W pkp) (V c); Z 0 6 24 (W pko) (W d)
lemma pkv: Aug 10 10 12 40 0 0 0:= let a:=Z 0 0 8 (W pkd) pkk; let b:=Z 0 2 8 (W pkc) (V a); Z 0 10 30 (W b) (W pku)
lemma pkw: Aug 1 2 10 1 6 3 0:= matrix_leaf (by decide)
lemma pkx: Aug 2 2 10 1 6 8 0:= Z 0 0 1 (V pk) pce
lemma pky: Aug 2 2 8 1 4 7 0:= let a:=Z 0 0 1 (V pk) pbo; Z 0 0 1 (V pk) a
lemma pkz: Aug 2 6 6 3 9 1 2:= Z 2 1 2 (V pcd) (V pil)
lemma pkA: Aug 2 6 7 3 13 2 1:= Z 1 0 3 (W py) (V pkz)
lemma pkB: Aug 2 7 8 4 15 2 1:= Z 1 1 3 (V pdo) (V pkA)
lemma pkC: Aug 2 8 8 4 20 1 2:= Z 2 0 4 (W pbT) (V pkB)
lemma pkD: Aug 2 10 10 6 35 0 1:= let a:=Z 0 1 4 (W pky) (V pkC); Z 1 1 5 (W pkx) (V a)
lemma pkE: Aug 2 10 11 7 38 0 0:= Z 0 1 6 (W pkw) pkD
lemma pkF: Aug 1 2 9 1 7 1 0:= matrix_leaf (by decide)
lemma pkG: Aug 1 2 9 1 6 2 0:= matrix_leaf (by decide)
lemma pkH: Aug 2 6 8 4 7 3 1:= let a:=Z 2 1 2 (V pcn) (V pil); Z 1 1 3 (V pcn) a
lemma pkI: Aug 2 8 9 5 17 2 1:= let a:=Z 2 1 4 (V pce) (V pkH); Z 1 0 5 (W pbT) (V a)
lemma pkJ: Aug 2 6 6 1 9 2 5:= Z 5 0 1 (W paK) (V pel)
lemma pkK: Aug 2 6 7 1 12 2 5:= Z 5 0 1 (W paK) pkJ
lemma pkL: Aug 2 7 8 2 16 6 1:= Z 1 1 1 (W pdo) (V pkK)
lemma pkM: Aug 2 5 7 2 12 3 1:= let a:=Z 2 0 1 (W pde) (V pjR); Z 1 1 1 (V paA) a
lemma pkN: Aug 2 7 7 3 14 2 2:= Z 2 1 2 (V pdo) (V pkM)
lemma pkO: Aug 2 4 4 2 4 1 1:= Z 1 1 1 (V paz) (W pbo)
lemma pkP: Aug 2 6 6 4 9 0 1:= let a:=Z 0 1 2 (V paz) pkO; Z 1 1 3 (V pcd) (V a)
lemma pkQ: Aug 2 6 7 4 13 1 0:= Z 0 0 4 (W py) (V pkP)
lemma pkR: Aug 2 5 5 1 5 3 3:= Z 3 0 1 (W pz) (V pgE)
lemma pkS: Aug 3 4 4 1 1 4 5:= Z 5 0 1 (W phd) (W pfz)
lemma pkT: Aug 4 4 5 1 7 9 1:= Z 1 0 1 (W pgI) (W pkS)
lemma pkU: Aug 9 10 11 31 14 0 0:= let a:=Z 3 1 4 (W pdn) (V pjO); let b:=Z 0 0 5 (W phZ) (V a); let c:=Z 2 1 5 (W pkF) (V b); let d:=Z 0 0 6 (W pkl) (V c); let e:=Z 1 1 5 (W pkG) (V pkI); let f:=Z 1 0 5 (W pbT) (V pcm); let g:=Z 1 0 5 (W pbT) f; let h:=Z 3 0 1 (W pz) pkR; let i:=Z 9 0 1 (W pfl) (V pkT); let j:=Z 4 3 1 (U (W pic)) (W i); let k:=Z 4 1 4 (W h) (W j); let l:=Z 8 4 5 (W pkQ) (W k); let m:=Z 5 3 9 (W pkN) (W l); let n:=Z 4 2 12 (W pkL) (W m); let o:=Z 11 5 14 (W g) (W n); let p:=Z 0 6 19 (W e) (W o); Z 0 6 25 (W d) (W p)
lemma pkV: Aug 10 11 13 45 0 0 0:= let a:=Z 7 7 31 (W pkE) (W pkU); Z 0 7 38 (W pkE) a
lemma pkW: M 2 3 1 0 0 0 2 1 0 0 0:= R (by decide)
lemma pkX: M 2 1 2 0 0 0 1 1 0 0 1:= Q (by decide)
lemma pkY: M 1 2 2 0 1 0 0 1 0 1 1:= P (by decide)
lemma pkZ: M 1 2 2 0 1 0 1 1 1 1 1:= P (by decide)
lemma pla: M 2 1 3 0 1 2 0 1 2 0 0:= Q (by decide)
lemma plb: M 2 2 1 0 0 0 2 1 2 1 1:= R (by decide)
lemma plc: M 4 3 3 0 1 2 4 1 0 0 0:= let a:=I 1 0 0 pkY pkZ; let b:=J 0 0 0 pkX a; let c:=K 2 0 0 pkW b; let d:=K 2 0 0 plb (N 1 2 1 2 (W pb)); let e:=K 2 0 0 (N 1 2 1 0 (W pb)) d; let f:=J 2 0 0 pla e; I 1 0 0 c f
lemma pld: M 4 3 1 0 0 2 4 1 0 0 3:= R (by decide)
lemma ple: M 1 2 2 0 0 0 0 1 0 3 0:= P (by decide)
lemma plf: M 1 2 2 0 0 0 0 1 0 0 4:= P (by decide)
lemma plg: M 2 2 2 0 0 0 2 1 0 0 4:= I 0 0 0 plf (N 1 1 0 4 pM)
lemma plh: M 1 2 2 0 0 0 0 1 0 0 6:= P (by decide)
lemma pli: Aug 2 2 4 0 0 4 2:= Z 2 0 0 (W pb) peW
lemma plj: M 2 2 1 0 0 0 2 1 4 0 0:= R (by decide)
lemma plk: M 2 2 1 0 0 0 2 1 4 0 1:= R (by decide)
lemma pll: M 1 3 3 1 2 0 0 1 6 0 0:= P (by decide)
lemma plm: M 2 1 3 0 1 2 0 1 7 0 0:= Q (by decide)
lemma pln: M 1 2 2 1 0 0 0 1 7 1 1:= P (by decide)
lemma plo: M 1 2 2 0 1 0 1 1 8 1 1:= P (by decide)
lemma plp: Aug 4 4 5 0 2 8 8:= Z 8 0 0 (W paF) phm
lemma plq: M 9 5 8 5 3 15 15 1 0 0 0:= let a:=K 4 0 0 plc pld; let b:=I 0 0 0 ple (N 1 1 3 0 pM); let c:=K 1 0 1 b (N 1 0 3 2 (U pd)); let d:=I 0 1 1 c (N 1 2 3 0 paz); let e:=J 2 0 2 a d; let f:=I 0 0 0 plh (N 1 1 0 6 pM); let g:=K 2 0 0 plg f; let h:=I 0 0 0 g (N 1 2 0 4 pli); let i:=J 4 0 0 h (N 1 0 2 4 (U (V pjc))); let j:=K 6 2 0 e i; let k:=K 2 0 0 plk (N 1 4 0 2 (W pb)); let l:=K 2 0 0 plj k; let m:=J 1 0 0 l (N 1 4 2 0 pcE); let n:=I 0 1 0 pln plo; let o:=K 0 1 1 (N 1 7 1 0 (W pc)) n; let p:=J 0 0 2 plm o; let q:=I 0 1 2 pll p; let r:=J 0 3 0 q (N 1 6 3 0 (U pgT)); let s:=I 0 0 3 m r; let t:=Z 8 0 0 (W pE) (V plp); let u:=X 5 0 0 pjE t; let v:=K 9 3 0 s (N 1 4 0 3 u); I 3 2 3 j v
lemma plr: M 1 2 2 0 0 0 0 1 0 5 0:= P (by decide)
lemma pls: M 1 3 4 0 6 0 0 1 0 7 0:= P (by decide)
lemma plt: Aug 1 2 5 0 5 3 0:= matrix_leaf (by decide)
lemma plu: Aug 4 5 5 3 6 3 5:= Z 5 0 3 (W pE) (V pbQ)
lemma plv: M 1 2 2 0 0 0 0 1 0 0 12:= P (by decide)
lemma plw: M 2 2 2 0 0 0 2 1 0 0 12:= I 0 0 0 plv (N 1 1 0 12 pM)
lemma plx: M 1 2 2 0 0 0 0 1 0 0 14:= P (by decide)
lemma ply: Aug 2 4 5 1 11 1 1:= Z 1 0 1 (W pbA) pfA
lemma plz: Aug 2 5 5 1 15 1 1:= Z 1 0 1 (W pjH) (V ply)
lemma plA: Aug 4 5 5 2 14 2 2:= Z 2 0 2 (W phy) (W pfB)
lemma plB: Aug 1 5 8 0 24 0 2:= matrix_leaf (by decide)
lemma plC: Aug 2 4 5 2 7 2 0:= Z 0 0 2 (W pbA) (V po)
lemma plD: Aug 2 5 5 2 10 0 2:= Z 2 0 2 (W pz) (V plC)
lemma plE: Aug 2 5 6 2 14 2 0:= Z 0 0 2 (W pjH) (V plD)
lemma plF: Aug 4 5 5 4 8 0 4:= Z 4 0 4 (W pE) (W pkr)
lemma plG: M 9 10 8 16 16 0 20 1 0 0 8:= let a:=I 0 0 0 pfs (N 1 2 0 8 pli); let b:=J 2 0 2 a (N 1 0 2 8 (U pjT)); let c:=I 0 0 0 plx (N 1 1 0 14 pM); let d:=K 2 0 0 plw c; let e:=I 0 0 0 d (N 1 2 0 12 pli); let f:=J 2 0 2 e (N 1 0 2 12 (U pjT)); let g:=K 6 2 2 b f; let h:=Z 13 1 2 (W plz) (W plA); let i:=Z 12 1 3 (W plz) h; let j:=I 0 4 4 g (N 1 4 0 8 i); let k:=Z 0 0 2 (W pjH) plE; let l:=Z 0 0 2 (W pjH) k; let m:=Z 0 0 4 (W phy) (V plF); let n:=Z 10 2 4 (W plE) (W m); let o:=Z 0 0 6 (W phx) (V n); let p:=Z 0 0 6 (W phx) o; let q:=Z 16 2 6 (W l) (V p); let r:=Z 16 0 8 (W plB) q; J 0 8 8 j (N 1 0 5 8 (U (V r)))
lemma plH: Aug 3 3 4 2 1 3 2:= Z 2 1 1 (W pu) (W pfy)
lemma plI: Aug 3 4 5 1 6 8 0:= Z 0 1 0 (W phR) (W pcJ)
lemma plJ: Aug 4 5 5 2 9 3 5:= Z 5 1 1 (W paN) (W plI)
lemma plK: Aug 1 5 5 0 10 0 3:= matrix_leaf (by decide)
lemma plL: Aug 3 4 4 2 2 1 5:= Z 5 1 1 (W pkg) (V pkh)
lemma plM: Aug 3 4 5 2 5 5 1:= Z 1 0 2 (W pfH) (V plL)
lemma plN: Aug 5 5 5 5 2 5 5:= let a:=Z 2 3 2 (W pfQ) (W plM); Z 5 0 5 (W plK) (W a)
lemma plO: Aug 1 5 8 0 11 6 0:= matrix_leaf (by decide)
lemma plP: Aug 5 5 5 5 1 4 7:= Z 7 2 3 (W plD) (W pfN)
lemma plQ: M 5 10 16 21 36 0 0 0 0 0 0:= let a:=K 1 0 0 pjA (N 0 0 0 2 (V pk)); let b:=J 1 0 1 a (N 0 0 2 0 pbF); let c:=K 3 0 0 pjD (N 0 2 0 2 (U (V pt))); let d:=J 1 0 2 c (N 0 2 2 0 (U plH)); let e:=I 2 1 2 b d; let f:=K 6 3 2 e (N 0 0 0 4 (U (W plJ))); let g:=Z 5 0 5 (W plK) (U plN); let h:=Z 5 0 5 (W plK) g; let i:=Z 5 0 5 (W plK) h; let j:=J 0 5 5 f (N 0 0 5 0 (U i)); let k:=Z 2 0 2 (W pz) pif; let l:=Z 2 0 2 (W pz) k; let m:=Z 2 1 2 (W pn) peI; let n:=Y 0 0 3 (U pdG) m; let o:=Z 2 0 3 (W par) n; let p:=Z 0 1 5 (W pjr) (W plP); let q:=Z 8 3 6 (W o) (V p); let r:=Z 0 2 9 (W l) (V q); let s:=Z 0 0 11 (W plO) r; K 0 10 11 j (N 0 0 0 8 (V s))
lemma plR: Aug 10 14 16 59 0 0 0:= let a:=I 0 0 0 plr (N 1 1 5 0 pM); let b:=K 2 0 0 a (N 1 0 5 2 pk); let c:=I 1 0 0 b (N 1 2 5 0 pcS); let d:=I 3 0 3 pls (N 1 1 7 0 (U pfE)); let e:=J 1 0 3 c d; let f:=K 0 3 4 e (N 1 0 5 4 (W pim)); let g:=Z 4 0 1 (W plt) (V pbG); let h:=Z 2 4 3 (W pA) (W plu); let i:=Z 1 1 7 (W g) h; let j:=I 2 7 8 f (N 1 4 5 0 (U i)); let k:=J 0 5 15 plq j; let l:=K 0 20 16 k plG; (U (combine (by decide) l plQ))
lemma plS: Aug 2 2 3 0 1 4 1:= Z 1 0 0 (W pam) (V pk)
lemma plT: Aug 2 3 3 0 2 1 4:= Z 4 0 0 (W pgS) (V plS)
lemma plU: Aug 4 4 10 4 11 13 0:= let a:=Z 0 0 4 (W pfx) (U pks); let b:=Z 0 0 4 (W pfx) (U a); let c:=Z 0 0 4 (W pfx) (U b); Z 0 0 4 (W pfx) (U c)
lemma plV: Aug 1 4 8 0 8 6 0:= matrix_leaf (by decide)
lemma plW: Aug 1 4 6 0 12 3 0:= matrix_leaf (by decide)
lemma plX: Aug 2 4 4 2 6 0 1:= Z 1 1 1 (W pbo) (W pbo)
lemma plY: Aug 4 10 15 15 49 0 0:= let a:=Z 4 0 0 (W pgS) plT; let b:=Z 0 0 3 (W a) pcK; let c:=Z 0 0 3 (W pfH) b; let d:=Z 0 0 3 (W pfH) c; let e:=Z 0 0 3 (W pfH) d; let f:=Z 4 2 2 (U (W plX)) (W plX); let g:=Z 4 0 4 (W paF) f; let h:=Z 2 1 4 (W paN) (V g); let i:=Z 7 0 5 (W plW) (V h); let j:=Z 0 2 5 (W pil) (V i); let k:=Z 7 1 7 (W phO) (V j); let l:=Z 0 0 8 (W plV) (V k); let m:=Z 0 0 8 (W plV) l; let n:=Z 3 4 8 (W plU) (V m); Z 0 3 12 (W e) n
lemma plZ: Aug 1 10 13 1 48 0 5:= matrix_leaf (by decide)
lemma pma: Aug 1 2 10 0 9 6 0:= matrix_leaf (by decide)
lemma pmb: Aug 1 2 10 1 8 1 0:= matrix_leaf (by decide)
lemma pmc: Aug 1 2 8 0 4 6 0:= matrix_leaf (by decide)
lemma pmd: Aug 2 2 8 1 3 4 1:= Z 1 0 1 (W pb) pjL
lemma pme: Aug 2 2 6 0 2 4 2:= Z 2 0 0 (W pb) pbI
lemma pmf: Aug 2 6 7 1 14 6 1:= Z 1 0 1 (W pme) (V peg)
lemma pmg: Aug 2 7 7 2 14 1 5:= Z 5 1 1 (W phs) (V pmf)
lemma pmh: Aug 2 8 9 4 18 5 0:= let a:=Z 4 1 2 (W phs) pmg; Z 0 1 3 (W pmd) (V a)
lemma pmi: Aug 2 10 10 5 30 0 4:= let a:=Z 0 0 4 (W pmc) pmh; Z 4 1 4 (V pkx) (V a)
lemma pmj: Aug 1 10 12 0 49 0 6:= matrix_leaf (by decide)
lemma pmk: Aug 2 4 8 2 12 4 0:= Z 0 0 2 (W pbA) pbB
lemma pml: Aug 4 4 4 2 3 3 5:= Z 5 1 1 (U (W pbp)) (W pbp)
lemma pmm: Aug 4 4 6 3 4 8 2:= Z 2 1 2 (W paM) (V pml)
lemma pmn: Aug 4 6 6 4 7 3 7:= Z 7 1 3 (W phQ) (V pmm)
lemma pmo: Aug 1 8 10 0 32 6 0:= matrix_leaf (by decide)
lemma pmp: Aug 1 6 6 0 12 0 4:= matrix_leaf (by decide)
lemma pmq: Aug 2 4 6 3 7 1 0:= Z 0 1 2 (W pbo) pkO
lemma pmr: Aug 8 8 10 23 2 9 0:= let a:=Z 1 1 3 (V pcd) pkz; let b:=Z 2 3 5 (W pmq) (V pbs); let c:=Y 1 4 8 (U pkP) (U b); let d:=Z 0 0 12 (W pmp) (U (W c)); let e:=Z 0 0 12 (W pmp) (U d); let f:=Z 1 4 12 (W a) (W e); let g:=Z 4 4 16 (W pkC) (W f); Z 0 3 20 (W pdQ) (V g)
lemma pms: Aug 10 13 14 48 0 10 1:= let a:=Z 4 0 5 (W pma) pmi; let b:=Z 3 1 5 (W pmb) a; let c:=Z 3 0 6 (W pma) b; let d:=Z 2 0 1 (V pbn) pev; let e:=Z 1 2 4 (W pil) (V pmn); let f:=Z 6 2 6 (W pmk) (V e); let g:=Z 0 1 8 (W d) (V f); let h:=Z 4 4 9 (V plU) (V g); let i:=Z 3 6 23 (W pbY) (V pmr); let j:=Z 3 0 29 (W pmo) i; let k:=Z 3 0 29 (W pmo) j; let l:=Y 1 13 29 (U h) (U k); let m:=Z 7 0 42 (W pmj) l; Z 1 6 42 (W c) (V m)
lemma pmt: Aug 10 15 17 64 0 0 0:= let a:=Z 0 1 48 (W plZ) pms; Z 0 15 49 (W plY) (V a)
lemma pmu: Aug 1 2 10 0 8 6 0:= matrix_leaf (by decide)
lemma pmv: Aug 2 6 7 5 3 1 1:= let a:=Z 2 1 3 (W paJ) (V pjg); Z 1 1 4 (W paJ) a
lemma pmw: Aug 2 9 9 8 9 0 0:= let a:=Z 0 1 5 (V pdS) (V pmv); let b:=Z 1 1 6 (W pdn) (V a); let c:=Z 0 1 7 (W pdn) b; Z 0 0 8 (W pkm) (V c)
lemma pmx: Aug 2 10 11 8 26 0 0:= let a:=Z 0 0 8 (W pkm) pmw; let b:=Z 0 0 8 (W pmu) (V a); Z 0 0 8 (W pmu) b
lemma pmy: Aug 2 10 16 8 56 0 0:= let a:=Z 0 0 8 (W pmu) pmx; let b:=Z 0 0 8 (W pmu) a; let c:=Z 0 0 8 (W pmu) b; let d:=Z 0 0 8 (W pmu) c; Z 0 0 8 (W pmu) d
lemma pmz: Aug 2 10 18 8 68 0 0:= let a:=Z 0 0 8 (W pmu) pmy; Z 0 0 8 (W pmu) a
lemma pmA: Aug 2 10 20 8 80 0 0:= let a:=Z 0 0 8 (W pmu) pmz; Z 0 0 8 (W pmu) a
lemma pmB: Aug 1 10 18 0 72 0 6:= matrix_leaf (by decide)
lemma pmC: Aug 1 10 16 0 64 0 6:= matrix_leaf (by decide)
lemma pmD: Aug 1 10 14 0 56 0 6:= matrix_leaf (by decide)
lemma pmE: Aug 2 2 9 0 7 11 0:= Z 0 0 0 (W pM) pcR
lemma pmF: Aug 2 10 11 7 31 0 1:= let a:=Z 1 1 6 (W pdn) pkn; let b:=Z 0 0 7 (W pmE) (V a); let c:=Z 1 0 7 (W pmu) (V b); Z 1 0 7 (W pmu) c
lemma pmG: Aug 2 10 13 7 43 0 1:= let a:=Z 1 0 7 (W pmu) pmF; Z 1 0 7 (W pmu) a
lemma pmH: Aug 2 10 14 7 49 0 1:= Z 1 0 7 (W pmu) pmG
lemma pmI: Aug 1 10 12 0 48 0 6:= matrix_leaf (by decide)
lemma pmJ: Aug 2 10 10 6 30 0 2:= Z 2 0 6 (W pmu) (V pko)
lemma pmK: Aug 2 10 12 6 42 0 2:= let a:=Z 2 0 6 (W pmu) pmJ; Z 2 0 6 (W pmu) a
lemma pmL: Aug 1 10 10 0 40 0 6:= matrix_leaf (by decide)
lemma pmM: Aug 10 18 20 72 0 16 0:= let a:=Z 10 0 30 (W pmL) (W pku); let b:=Z 0 6 30 (W pmJ) (V a); let c:=Z 6 6 36 (W pmK) (V b); let d:=Z 6 0 42 (W pmI) c; let e:=Z 1 7 42 (W pmG) (V d); let f:=Z 0 7 49 (W pmH) (V e); let g:=Z 0 0 56 (W pmD) f; let h:=Z 0 8 56 (W pmy) (V g); let i:=Z 0 0 64 (W pmC) h; let j:=Z 0 0 64 (W pmC) i; let k:=Z 4 8 64 (W pmz) (V j); let l:=Z 0 0 72 (W pmB) (V k); Z 0 0 72 (W pmB) l
lemma pmN: Aug 10 20 22 88 0 0 0:= let a:=Z 8 8 72 (W pmA) (V pmM); Z 0 8 80 (W pmA) a
lemma pmO: Aug 1 3 10 0 13 6 0:= matrix_leaf (by decide)
lemma pmP: Aug 2 3 9 2 9 4 0:= let a:=Z 0 0 2 (W pT) paY; Z 0 0 2 (W pT) a
lemma pmQ: Aug 2 3 10 2 11 4 0:= Z 0 0 2 (W pT) pmP
lemma pmR: Aug 3 4 8 0 16 10 1:= Z 1 0 0 (V pgd) (V pgd)
lemma pmS: Aug 3 4 10 1 19 12 0:= Z 0 1 0 (W phR) pmR
lemma pmT: Aug 1 4 10 0 16 6 0:= matrix_leaf (by decide)
lemma pmU: Aug 2 4 9 2 13 5 0:= let a:=Z 0 0 2 (W pbA) pcr; Z 0 0 2 (W pbA) a
lemma pmV: Aug 2 4 6 1 10 0 3:= Z 3 0 1 (W pj) peo
lemma pmW: Aug 3 4 5 4 5 0 1:= Z 1 1 3 (W pn) (V pau)
lemma pmX: Aug 4 10 15 15 45 0 1:= let a:=Z 3 0 1 (W pj) pmV; let b:=Z 2 0 2 (W pj) pp; let c:=Z 1 4 4 (W pmW) (W pmW); let d:=Z 0 2 8 (W b) (V c); let e:=Z 2 1 10 (W a) (V d); let f:=Z 1 2 11 (W pmk) (V e); let g:=Z 0 2 13 (W pmU) (V f); let h:=Z 1 0 15 (W pmT) (V g); let i:=Z 1 0 15 (W pmT) h; let j:=Z 1 0 15 (W pmT) i; let k:=Z 1 0 15 (W pmT) j; let l:=Z 1 0 15 (W pmT) k; Z 1 0 15 (W pmT) l
lemma pmY: Aug 4 10 16 15 51 0 1:= Z 1 0 15 (W pmT) pmX
lemma pmZ: Aug 2 3 6 1 9 3 0:= Z 0 1 0 (W pm) peO
lemma pna: Aug 2 3 10 1 13 7 0:= let a:=Z 0 0 1 (W pl) pmZ; Z 0 0 1 (W pl) a
lemma pnb: Aug 1 3 9 0 6 7 0:= matrix_leaf (by decide)
lemma pnc: Aug 2 3 6 1 3 3 2:= Z 2 0 1 (W pbE) pjR
lemma pnd: Aug 2 3 7 1 3 4 2:= Z 2 0 1 (W pbE) pnc
lemma pne: Aug 2 3 5 1 8 2 0:= Z 0 1 0 (W pm) pcH
lemma pnf: Aug 2 3 7 1 10 4 0:= Z 0 0 1 (W pl) pne
lemma png: Aug 1 3 5 0 3 4 0:= matrix_leaf (by decide)
lemma pnh: Aug 3 3 4 1 1 3 4:= Z 4 1 0 (W pS) pdv
lemma pni: Aug 3 3 5 2 1 3 3:= Z 3 1 1 (W pS) pnh
lemma pnj: Aug 2 2 9 1 4 4 1:= Z 1 0 1 (W pb) (U pmd)
lemma pnk: Aug 2 9 10 5 29 3 0:= let a:=Z 2 0 4 (W pbT) pkC; Z 0 1 4 (V pnj) (V a)
lemma pnl: Aug 1 9 9 0 27 0 6:= matrix_leaf (by decide)
lemma pnm: Aug 2 5 5 2 5 2 2:= Z 2 0 2 (W pz) (V piv)
lemma pnn: Aug 2 5 6 2 8 2 2:= Z 2 0 2 (W pz) pnm
lemma pno: Aug 2 5 7 2 11 2 2:= Z 2 0 2 (W pz) pnn
lemma pnp: Aug 3 4 4 1 5 2 4:= Z 4 0 1 (W pad) (W pn)
lemma pnq: Aug 3 4 5 1 8 4 2:= Z 2 0 1 (W pfH) (V pnp)
lemma pnr: Aug 3 5 5 1 8 4 4:= Z 4 0 1 (W par) (V pnq)
lemma pns: Aug 5 5 5 5 4 4 4:= Z 4 4 1 (W pA) (W pnr)
lemma pnt: Aug 10 11 12 39 0 9 1:= let a:=Z 0 0 2 (W pT) pbb; let b:=Z 0 0 2 (W pT) a; let c:=Z 0 0 2 (W pT) b; let d:=Z 1 0 2 (V pgy) (W pni); let e:=Z 1 0 2 (W png) d; let f:=Z 8 1 2 (W pnf) (V e); let g:=Z 0 1 3 (W pnd) (V f); let h:=Z 8 2 4 (W c) (V g); let i:=Z 0 0 6 (W pnb) (V h); let j:=Z 7 1 6 (W pna) (V i); let k:=Z 5 3 3 (W pcv) (V pcN); let l:=Z 0 3 6 (W pcw) (V k); let m:=Z 4 2 9 (W pmU) (V l); let n:=Z 0 1 2 (V paA) pkM; let o:=Z 0 4 5 (W pA) pns; let p:=Z 2 2 9 (W pno) (V o); let q:=Z 0 2 11 (W pno) p; let r:=Z 1 3 13 (W n) (V q); let s:=Y 1 11 16 (U m) (U r); let t:=Z 0 0 27 (W pnl) (U (W s)); let u:=Z 2 5 27 (W pnk) (V t); Z 1 7 32 (W j) (W u)
lemma pnu: Aug 10 19 23 84 0 9 0:= let a:=Z 1 0 2 (W pbE) pgw; let b:=Z 10 0 0 (V pmR) (V pmR); let c:=Z 0 2 0 (W a) (V b); let d:=Z 10 1 2 (V pmS) (V c); let e:=Z 8 2 3 (W pmQ) d; let f:=Z 6 2 5 (W pmQ) e; let g:=Z 4 2 7 (W pmQ) f; let h:=Z 4 0 9 (W pmO) g; let i:=Z 1 0 15 (W pmT) pmY; let j:=Z 1 0 15 (W pmT) i; let k:=Z 1 0 15 (W pmT) j; let l:=Z 3 6 39 (W pmK) (V pnt); let m:=Z 3 0 45 (W pmI) l; let n:=Z 3 0 45 (W pmI) m; let o:=Z 3 0 45 (W pmI) n; let p:=Z 6 15 45 (W pmY) (V o); let q:=Z 4 0 60 (W pmC) (V p); let r:=Z 4 0 60 (W pmC) q; let s:=Z 4 0 60 (W pmC) r; let t:=Z 9 15 60 (W k) (V s); Z 0 9 75 (W h) t
lemma pnv: Aug 10 21 23 93 0 0 0:= let a:=Z 3 1 5 (V pkx) pmi; let b:=Z 2 1 6 (V pkx) a; let c:=Z 1 1 7 (V pkx) b; let d:=Z 0 1 8 (V pkx) c; let e:=Z 0 0 9 (W pma) d; let f:=Z 0 0 9 (W pma) e; let g:=Z 0 0 9 (W pma) f; let h:=Z 0 0 9 (W pma) g; let i:=Z 0 0 9 (W pma) h; Y 0 9 84 (U i) pnu
lemma pnw: Aug 2 4 5 0 9 3 2:= Z 2 0 0 (W peD) (V pad)
lemma pnx: Aug 2 4 5 1 9 2 1:= Z 1 0 1 (W peD) (V pfz)
lemma pny: Aug 2 5 8 1 18 3 2:= Z 2 0 1 (V pnw) (V pnx)
lemma pnz: Aug 2 4 4 0 0 4 4:= Z 4 0 0 (V pli) (V pli)
lemma pnA: Aug 3 4 4 0 0 6 6:= Z 6 0 0 (W phd) (W phd)
lemma pnB: Aug 4 4 5 0 10 10 0:= Z 0 0 0 (W pnz) (W pnA)
lemma pnC: Aug 4 5 6 0 15 0 10:= Z 10 0 0 (W pee) (V pnB)
lemma pnD: Aug 2 3 6 0 9 0 3:= Z 3 0 0 (V pt) phd
lemma pnE: Aug 2 3 6 0 9 2 2:= Z 2 0 0 pac pfd
lemma pnF: Aug 3 4 6 0 2 9 5:= Y 9 0 0 (U pnD) (U pnE)
lemma pnG: Aug 4 5 6 2 13 0 7:= let a:=Z 2 1 1 (V phR) (V phR); Y 0 2 0 (U a) (U pnF)
lemma pnH: Aug 5 6 8 2 0 17 13:= Z 13 0 2 (W pnC) (W pnG)
lemma pnI: Aug 5 8 8 3 3 15 16:= Z 16 1 2 (W pny) (V pnH)
lemma pnJ: Aug 3 4 5 0 10 5 2:= Z 2 0 0 (W pdH) (W pgz)
lemma pnK: Aug 5 8 9 3 4 17 16:= let a:=Z 4 0 1 (V pnJ) (V pnq); Z 16 1 2 (W a) (V pnH)
lemma pnL: Aug 4 4 5 1 8 8 1:= Z 1 0 1 (W pgI) (U (W pkS))
lemma pnM: Aug 4 5 8 2 16 2 7:= Z 7 1 1 (V pnL) (V pnL)
lemma pnN: Aug 4 4 5 5 2 3 1:= Z 1 2 3 (W pkO) (W pbl)
lemma pnO: Aug 2 4 5 0 0 5 4:= Z 4 0 0 (V pli) (V peY)
lemma pnP: Aug 3 4 5 2 0 5 4:= Z 4 0 2 (W phd) (V pjS)
lemma pnQ: Aug 5 5 8 3 2 14 9:= let a:=Z 5 0 0 (V pnO) (V pcG); let b:=Z 4 1 2 (V phf) (V pnP); X 2 0 3 a b
lemma pnR: Aug 3 4 5 2 8 4 0:= Z 0 0 2 (W pdH) (W pjS)
lemma pnS: Aug 4 5 5 2 9 0 8:= Z 8 0 2 (W pee) (W pnR)
lemma pnT: Aug 2 2 5 0 4 6 0:= Z 0 0 0 (W pN) pO
lemma pnU: Aug 2 3 5 0 6 6 0:= Z 0 0 0 (W peW) (V pgT)
lemma pnV: Aug 2 5 5 0 10 0 6:= Z 6 0 0 (V pnT) (V pnU)
lemma pnW: Aug 2 5 5 0 10 1 5:= Z 5 0 0 (V pcj) (V pfM)
lemma pnX: Aug 4 5 5 0 10 1 11:= X 10 0 0 pnV pnW
lemma pnY: Aug 5 9 9 7 3 13 14:= let a:=Z 8 0 2 (V pnB) pnS; let b:=Z 5 0 5 (W pnX) plN; Z 14 2 5 (W a) (V b)
lemma pnZ: Aug 2 4 4 0 4 3 3:= Z 3 0 0 (V pcS) (V pbn)
lemma poa: Aug 4 4 5 0 7 8 4:= Z 4 0 0 (W pnZ) (W pjc)
lemma pob: Aug 2 3 4 0 8 0 2:= Z 2 0 0 (W pO) (W pO)
lemma poc: Aug 3 4 4 0 0 4 8:= Z 8 0 0 (W pob) (W pob)
lemma pod: Aug 4 4 5 0 8 12 0:= Z 0 0 0 (W pnz) (W poc)
lemma poe: Aug 2 4 4 0 6 2 3:= Z 3 0 0 (V pbn) (V pbn)
lemma pof: Aug 3 4 4 1 5 3 3:= Z 3 0 1 (W pbO) (W pbF)
lemma pog: Aug 4 4 5 1 5 6 5:= Z 5 0 1 (W poe) (W pof)
lemma poh: Aug 3 3 4 0 1 7 3:= Z 3 0 0 (W pgT) (W pcE)
lemma poi: Aug 3 4 4 1 1 3 6:= Z 6 1 0 (W pkg) (V poh)
lemma poj: Aug 4 4 5 1 6 10 1:= Z 1 0 1 (W pgI) (W poi)
lemma pok: Aug 5 9 16 9 13 27 10:= let a:=Z 8 0 0 (V poa) (W pod); let b:=Z 7 2 2 (W pnS) (W phg); let c:=Z 15 0 4 (W a) (V b); let d:=Z 5 1 1 (V pog) (W poj); let e:=Z 12 2 3 (W d) (V pnQ); Z 10 4 5 (V c) (V e)
lemma pol: Aug 4 5 5 1 7 4 8:= Z 8 0 1 (W pnw) (W pnq)
lemma pom: Aug 1 2 2 0 1 1 1:= matrix_leaf (by decide)
lemma pon: Aug 2 2 3 0 2 3 1:= Z 1 0 0 (W pom) (V pk)
lemma poo: Aug 3 4 5 1 7 6 1:= Z 1 0 1 (W pdH) (W pnh)
lemma pop: Aug 2 2 4 0 2 6 0:= Z 0 0 0 (V pfu) (W pN)
lemma poq: Aug 2 4 5 2 9 1 0:= Z 0 0 2 (W pop) (V pv)
lemma por: Aug 3 4 5 1 10 5 0:= Z 0 1 0 (W phR) (W poh)
lemma pos: Aug 4 5 5 3 6 0 8:= Z 8 2 1 (W poq) (W por)
lemma pot: Aug 2 3 5 0 4 4 2:= Z 2 0 0 (V pl) pac
lemma pou: Aug 3 3 5 0 3 7 3:= Z 3 0 0 (W pcE) (V pdE)
lemma pov: Aug 3 5 5 0 5 5 7:= Z 7 0 0 (W phc) (V pou)
lemma pow: Aug 4 5 8 0 20 0 10:= Z 10 0 0 (V pnB) (V pnB)
lemma pox: Aug 5 17 18 20 21 18 20:= let a:=Z 6 1 1 (W pol) (W pol); let b:=Z 14 2 2 (W pnM) (V a); let c:=Z 3 0 0 (V pon) (V pt); let d:=Z 1 0 0 (W pcS) (V c); let e:=Z 7 0 1 (W d) (W poo); let f:=Z 6 1 1 (W pkT) e; let g:=Z 4 0 0 (V pcT) (V pot); let h:=X 5 0 0 g pov; let i:=Z 6 3 0 (W pos) (V h); let j:=Z 17 2 3 (W f) (V i); let k:=Z 8 4 5 (V b) (V j); let l:=Z 7 2 2 (W pnS) (W pnS); let m:=Z 16 0 4 (W pow) (V l); let n:=Z 10 4 7 (V m) pnY; Z 20 9 11 (V k) (V n)
lemma poy: Aug 5 33 35 76 76 0 0:= let a:=Z 12 3 3 (V pnI) (V pnI); let b:=Z 14 3 3 (V pnK) (V pnK); let c:=Z 26 6 6 (V a) (V b); let d:=Z 14 2 2 (W pnM) (W pnM); let e:=Z 7 2 2 (W phg) (W phg); let f:=Z 12 2 4 (W pnM) (V e); let g:=Z 8 4 6 d f; let h:=Z 2 1 5 (W pkT) (V pnN); let i:=Z 8 6 3 (W h) (V pnQ); let j:=Z 4 9 7 (V i) (V pnY); let k:=Z 12 10 16 (V g) (V j); let l:=Z 0 12 26 (V c) k; let m:=Z 18 9 9 (V pok) (V pok); let n:=Z 0 18 20 (V m) (V pox); Z 0 38 38 (V l) (V n)
lemma poz: Aug 10 33 35 152 0 0 0:= X 0 76 76 poy poy
lemma poA: Aug 1 8 10 0 35 6 0:= matrix_leaf (by decide)
lemma poB: Aug 1 2 8 0 8 0 1:= matrix_leaf (by decide)
lemma poC: Aug 2 2 7 0 2 5 2:= Z 2 0 0 (W pb) pme
lemma poD: Aug 2 6 7 1 6 4 5:= Z 5 0 1 (W pek) pem
lemma poE: Aug 2 8 8 1 8 5 7:= let a:=Z 4 0 1 (V poC) (V poD); Z 7 0 1 (W poB) (V a)
lemma poF: Aug 2 2 7 0 1 6 2:= Z 2 0 0 (W pb) pcU
lemma poG: Aug 2 8 8 1 28 0 7:= let a:=Z 5 0 1 (W paK) peq; let b:=Z 0 0 1 (W poF) (V a); Z 7 0 1 (W pdm) (V b)
lemma poH: Aug 2 5 6 1 11 3 2:= Z 2 0 1 (W pde) (V pcB)
lemma poI: Aug 2 6 6 1 15 2 3:= Z 3 0 1 (W py) (V poH)
lemma poJ: Aug 2 6 6 2 3 3 4:= Z 4 0 2 (W pek) (V pif)
lemma poK: Aug 2 4 6 0 14 5 0:= Z 0 0 0 (W ped) pee
lemma poL: Aug 3 4 6 0 14 6 1:= Z 1 0 0 (W poh) (W poh)
lemma poM: Aug 4 5 6 0 11 14 1:= Y 14 0 0 (U poK) (U poL)
lemma poN: Aug 5 6 6 3 15 2 8:= Z 8 3 0 (W pbN) (W poM)
lemma poO: Aug 6 6 6 3 2 11 15:= Z 15 0 3 (W pii) (W poN)
lemma poP: Aug 8 8 10 9 26 27 0:= let a:=Z 1 1 1 (W pcf) (V poI); let b:=Z 0 2 3 (U (W poJ)) (W poO); let c:=Z 13 2 5 (W a) (W b); let d:=Z 21 1 7 (W poG) (W c); Z 0 1 8 (W poE) (U (W d))
lemma poQ: Aug 1 8 8 0 8 0 7:= matrix_leaf (by decide)
lemma poR: Aug 2 6 6 1 3 4 5:= Z 5 0 1 (W pek) (V phb)
lemma poS: Aug 2 6 6 2 15 0 3:= Z 3 1 1 (V pcd) (V pcW)
lemma poT: Aug 2 4 6 0 11 5 1:= Z 1 0 0 (W pcS) (V pgc)
lemma poU: Aug 4 6 6 1 16 1 10:= Z 10 0 1 (W poT) (W phT)
lemma poV: Aug 6 6 6 3 1 13 14:= Z 14 2 1 (W poS) (W poU)
lemma poW: Aug 6 6 8 4 17 19 0:= Z 0 1 3 (W poR) (W poV)
lemma poX: Aug 2 2 10 0 9 11 0:= let a:=Z 0 0 0 (W pM) (U pcR); Z 0 0 0 (W pM) a
lemma poY: Aug 1 2 8 0 2 7 0:= matrix_leaf (by decide)
lemma poZ: Aug 2 2 8 0 2 6 2:= Z 2 0 0 (W pb) poC
lemma ppa: Aug 2 8 9 2 27 7 0:= let a:=Z 5 1 1 (W phs) phw; Z 0 0 2 (W poZ) (V a)
lemma ppb: Aug 2 8 10 2 34 7 0:= Z 0 0 2 (W poY) ppa
lemma ppc: Aug 2 10 10 2 45 0 7:= Z 7 0 2 (W poX) (V ppb)
lemma ppd: Aug 2 10 12 3 51 0 6:= Z 6 1 2 (V pkx) ppc
lemma ppe: Aug 2 10 14 3 62 0 6:= Z 6 0 3 (W poX) ppd
lemma ppf: Aug 2 10 18 4 79 0 5:= let a:=Z 5 1 3 (V pkx) ppe; Z 5 0 4 (W poX) a
lemma ppg: Aug 2 10 22 5 96 0 4:= let a:=Z 4 1 4 (V pkx) ppf; Z 4 0 5 (W poX) a
lemma pph: Aug 2 10 24 6 102 0 3:= Z 3 1 5 (V pkx) ppg
lemma ppi: Aug 2 10 28 8 114 0 1:= let a:=Z 2 1 6 (V pkx) pph; Z 1 1 7 (V pkx) a
lemma ppj: Aug 2 10 26 6 113 0 3:= Z 3 0 6 (W poX) pph
lemma ppk: Aug 2 10 28 6 124 0 3:= Z 3 0 6 (W poX) ppj
lemma ppl: Aug 2 4 10 1 17 8 0:= Z 0 0 1 (W pcS) phO
lemma ppm: Aug 2 4 6 1 4 3 3:= Z 3 0 1 (W pcz) pcB
lemma ppn: Aug 4 4 4 2 1 5 5:= Z 5 1 1 (W pen) (W pbp)
lemma ppo: Aug 4 4 6 3 7 8 0:= Z 0 1 2 (W pcA) (W ppn)
lemma ppp: Aug 4 6 6 4 10 1 7:= Z 7 1 3 (W phQ) (V ppo)
lemma ppq: Aug 4 10 14 9 50 0 9:= let a:=Z 3 0 0 (V pcS) pnZ; let b:=Z 3 0 0 (V pcS) a; let c:=Z 0 1 4 (W ppm) (V ppp); let d:=Z 9 1 5 (W phO) (V c); let e:=Z 0 0 6 (W b) (V d); let f:=Z 11 1 6 (W ppl) (V e); let g:=Z 10 1 7 (W ppl) f; Z 9 1 8 (W ppl) g
lemma ppr: Aug 4 10 18 11 66 0 7:= let a:=Z 8 1 9 (W ppl) ppq; Z 7 1 10 (W ppl) a
lemma pps: Aug 4 10 22 13 82 0 5:= let a:=Z 6 1 11 (W ppl) ppr; Z 5 1 12 (W ppl) a
lemma ppt: Aug 2 10 24 5 107 0 4:= Z 4 0 5 (W poX) ppg
lemma ppu: Aug 2 10 20 4 90 0 5:= Z 5 0 4 (W poX) ppf
lemma ppv: Aug 2 10 16 3 73 0 6:= Z 6 0 3 (W poX) ppe
lemma ppw: Aug 2 10 12 2 56 0 7:= Z 7 0 2 (W poX) ppc
lemma ppx: Aug 2 2 8 0 1 7 2:= Z 2 0 0 (W pb) poF
lemma ppy: Aug 2 8 8 1 32 0 6:= Z 6 0 1 (W pcR) (V pcY)
lemma ppz: Aug 1 8 9 0 9 0 7:= matrix_leaf (by decide)
lemma ppA: Aug 1 3 8 0 3 7 0:= matrix_leaf (by decide)
lemma ppB: Aug 1 3 8 0 15 3 0:= matrix_leaf (by decide)
lemma ppC: Aug 2 3 7 3 0 4 0:= let a:=Z 0 1 2 (W ps) pdz; Z 0 0 3 (W pbE) a
lemma ppD: Aug 1 3 6 0 12 2 0:= matrix_leaf (by decide)
lemma ppE: Aug 1 3 6 0 12 0 1:= matrix_leaf (by decide)
lemma ppF: Aug 3 5 6 0 6 12 2:= Z 2 0 0 (W pgy) (W pgy)
lemma ppG: Aug 3 6 7 0 8 3 12:= let a:=Z 12 0 0 (W ppE) (V ppF); Z 12 0 0 (W ppD) a
lemma ppH: Aug 1 6 8 0 6 7 0:= matrix_leaf (by decide)
lemma ppI: Aug 1 6 8 0 30 3 0:= matrix_leaf (by decide)
lemma ppJ: Aug 2 6 6 3 3 2 3:= Z 3 1 2 (W paJ) (V pif)
lemma ppK: Aug 2 6 7 3 3 3 3:= Z 3 0 3 (W pek) ppJ
lemma ppL: Aug 1 6 6 0 24 0 2:= matrix_leaf (by decide)
lemma ppM: Aug 1 4 6 0 18 0 1:= matrix_leaf (by decide)
lemma ppN: Aug 1 4 4 0 0 0 4:= matrix_leaf (by decide)
lemma ppO: Aug 4 4 4 0 0 6 10:= Z 10 0 0 (W peN) (W peN)
lemma ppP: Aug 4 4 5 0 6 14 0:= Z 0 0 0 (W ppN) (W ppO)
lemma ppQ: Aug 4 4 6 0 6 18 0:= Z 0 0 0 (W ppN) ppP
lemma ppR: Aug 6 8 9 6 19 24 0:= let a:=Y 18 0 0 (U ppM) ppQ; let b:=Z 3 3 0 (W pjg) (W a); let c:=Z 21 0 3 (W ppL) (U (W b)); let d:=Z 21 0 3 (W ppL) c; let e:=Z 0 3 3 (W ppK) (W d); let f:=Z 24 0 6 (W ppI) (V e); Z 0 0 6 (W ppH) (V f)
lemma ppS: Aug 8 9 10 9 36 23 0:= let a:=Z 0 3 0 (W ppC) (V ppG); let b:=Z 12 0 3 (W ppB) (V a); let c:=Z 0 0 3 (W ppA) (V b); let d:=Z 16 3 6 (W c) (W ppR); Z 0 0 9 (W ppz) (V d)
lemma ppT: Aug 10 20 22 54 0 41 40:= let a:=Z 0 0 1 (W ppx) (V ppy); let b:=Z 8 0 1 (W poX) (V a); let c:=Z 23 0 9 (W pmo) (V ppS); let d:=Z 41 1 9 (W b) (W c); let e:=Z 25 6 10 (W pkD) (V d); let f:=Z 40 2 16 (W ppw) (V e); let g:=Z 38 2 18 (W ppw) f; let h:=Z 30 9 20 (W ppq) (V g); let i:=Z 44 3 29 (W ppv) (V h); let j:=Z 41 3 32 (W ppv) i; let k:=Z 31 11 35 (W ppr) (V j); let l:=Z 44 4 46 (W ppu) (V k); Z 40 4 50 (W ppu) l
lemma ppU: Aug 10 34 36 157 0 0 0:= let a:=Z 15 2 4 (W pei) (W poW); let b:=Z 22 2 6 (W pcZ) (W a); let c:=Z 0 0 8 (W poQ) (U (W b)); let d:=Z 0 0 8 (W poQ) (U c); let e:=Z 18 8 9 (W d) (W poP); let f:=Z 9 9 17 (W poP) e; let g:=Z 0 9 26 (W poP) f; let h:=Z 0 0 35 (W poA) g; let i:=Z 0 0 35 (W poA) h; let j:=Z 4 1 13 (W ppl) pps; let k:=Z 3 1 14 (W ppl) j; let l:=Z 28 13 54 (W pps) (V ppT); let m:=Z 40 5 67 (W ppt) (V l); let n:=Z 35 5 72 (W ppt) m; let o:=Z 21 15 77 (W k) (V n); let p:=Z 32 6 92 (W ppk) (V o); let q:=Z 16 8 98 (W ppi) (V p); let r:=Z 8 8 106 (W ppi) q; let s:=Z 0 8 114 (W ppi) r; Z 0 35 122 (W i) (V s)
lemma ppV: Aug 2 4 8 0 12 0 5:= Z 5 0 0 pdh pdh
lemma ppW: Aug 4 5 8 0 3 12 11:= let a:=Z 6 0 0 pjn pfg; Y 12 0 0 (U ppV) (U a)
lemma ppX: Aug 4 4 6 0 10 14 0:= Z 0 0 0 (W poc) (W pnA)
lemma ppY: Aug 4 6 8 0 28 0 10:= Z 10 0 0 (W ppX) (W ppX)
lemma ppZ: Aug 2 4 5 1 0 4 3:= Z 3 0 1 (V pli) (V phR)
lemma pqa: Aug 2 2 4 1 0 3 1:= Z 1 0 1 pN pd
lemma pqb: Aug 2 4 5 2 0 3 2:= Z 2 1 1 (V pqa) (V phR)
lemma pqc: Aug 2 5 8 3 0 5 2:= Z 2 1 2 (V ppZ) (V pqb)
lemma pqd: Aug 2 2 3 0 0 0 4:= Z 4 0 0 (W pft) pfu
lemma pqe: Aug 2 3 4 0 3 6 0:= Z 0 0 0 (V pqd) (W peW)
lemma pqf: Aug 6 8 9 3 0 18 25:= let a:=Z 3 0 0 peN peN; let b:=Z 3 0 0 (W pqe) (W pqe); let c:=Z 3 0 0 pfJ b; let d:=Y 20 0 0 (U a) (U c); let e:=Y 0 3 0 (U pqc) (U d); Z 25 0 3 (W ppY) (W e)
lemma pqg: Aug 8 9 10 3 39 37 0:= let a:=Z 10 0 0 ppO ppO; let b:=Z 12 0 0 (V a) (V ppW); Z 0 0 3 (W b) (W pqf)
lemma pqh: Aug 2 4 4 0 4 2 4:= Z 4 0 0 (V peD) (V peD)
lemma pqi: Aug 2 2 4 0 0 0 4:= Z 4 0 0 pfu pfu
lemma pqj: Aug 3 4 5 0 6 8 2:= Z 2 0 0 (W pdH) (V pdL)
lemma pqk: Aug 3 5 5 0 10 1 8:= X 10 0 0 plK pnW
lemma pql: Aug 5 5 5 0 2 10 13:= Y 10 0 0 (U pnW) (U pqk)
lemma pqm: Aug 5 5 9 0 3 24 10:= Z 10 0 0 (W pnX) (V pql)
lemma pqn: Aug 2 3 4 0 4 0 4:= Z 4 0 0 (V pO) (V pO)
lemma pqo: Aug 2 4 5 0 12 4 0:= Z 0 0 0 (W pli) (V pob)
lemma pqp: Aug 3 3 4 0 0 8 3:= Z 3 0 0 (W pgT) (W pgT)
lemma pqq: Aug 3 4 5 0 12 6 0:= Z 0 0 0 (W peY) (W pqp)
lemma pqr: Aug 4 5 5 0 10 0 12:= Z 12 0 0 (W pqo) (W pqq)
lemma pqs: Aug 2 3 5 1 5 4 0:= Z 0 0 1 (W pl) (V pu)
lemma pqt: Aug 3 3 5 2 4 5 0:= Z 0 2 0 (W pak) (W pdE)
lemma pqu: Aug 5 5 5 5 0 5 7:= let a:=Z 3 1 2 (W pqs) (W pqt); Z 7 2 3 (W plD) (W a)
lemma pqv: Aug 9 10 17 12 68 0 30:= let a:=Z 4 0 0 (W pqh) (W pjc); let b:=Z 6 0 0 (W pdi) (W pqj); let c:=Z 6 0 0 (W a) b; let d:=Z 24 0 0 (W c) (V pqm); let e:=Z 4 0 4 (W pod) plF; let f:=Z 5 0 5 (W pqr) (V pqu); let g:=Z 15 4 5 (W e) (V f); let h:=Z 0 0 9 (W d) (U (W g)); Z 30 3 9 (W pqg) (V h)
lemma pqw: Aug 3 3 5 1 5 7 0:= Z 0 1 0 (W pdu) (W pdv)
lemma pqx: Aug 3 5 5 1 13 0 5:= Z 5 0 1 (W pnU) (W pqw)
lemma pqy: Aug 5 9 10 3 39 21 0:= let a:=Z 12 1 1 (W pqx) (W pqx); let b:=Z 11 1 2 (W pqx) a; Z 0 0 3 (W pqm) (W b)
lemma pqz: Aug 9 10 18 9 79 0 33:= let a:=Z 36 3 3 (W pqy) (W pqy); Z 33 3 6 (W pqg) a
lemma pqA: Aug 10 18 35 42 0 126 42:= let a:=Z 56 12 12 (W pqv) (W pqv); let b:=Z 70 9 9 (W pqz) (W pqz); Z 42 24 18 (V a) (V b)
lemma pqB: Aug 10 35 36 84 0 84 84:= Z 84 42 42 (V pqA) (V pqA)
lemma pqC: Aug 10 36 70 168 0 168 0:= Z 0 84 84 (V pqB) (V pqB)
lemma pqD: Aug 10 70 72 336 0 0 0:= Z 0 168 168 (V pqC) (V pqC)
lemma pqE: M 1 5 3 0 3 0 0 1 0 0 0:= P (by decide)
lemma pqF: M 4 1 3 0 1 4 0 1 1 0 0:= Q (by decide)
lemma pqG: M 1 2 2 1 0 0 0 1 1 1 1:= P (by decide)
lemma pqH: M 1 2 2 0 1 0 1 1 2 1 1:= P (by decide)
lemma pqI: M 1 2 2 1 0 0 0 1 3 1 1:= P (by decide)
lemma pqJ: M 1 2 2 0 1 0 1 1 4 1 1:= P (by decide)
lemma pqK: M 2 2 1 0 0 0 2 1 0 0 3:= R (by decide)
lemma pqL: Aug 2 3 3 0 9 0 0:= Z 0 0 0 (W piY) (W pfv)
lemma pqM: Aug 3 3 5 0 6 9 0:= Z 0 0 0 (W pfc) pff
lemma pqN: M 2 2 1 0 0 0 2 1 0 0 6:= R (by decide)
lemma pqO: M 1 2 2 0 0 0 0 1 0 0 7:= P (by decide)
lemma pqP: M 2 2 3 0 0 0 2 1 0 0 6:= let a:=I 0 0 0 pqO (N 1 1 0 7 pM); K 2 0 0 pqN a
lemma pqQ: M 5 5 9 2 19 2 6 1 0 0 0:= let a:=I 0 1 0 pqG pqH; let b:=K 1 0 1 (N 1 1 1 0 (W pb)) a; let c:=J 1 1 0 b (N 1 1 3 0 pl); let d:=I 0 1 0 pqI pqJ; let e:=K 1 0 1 (N 1 3 1 0 (W pb)) d; let f:=J 1 1 0 e (N 1 3 3 0 pl); let g:=I 0 1 1 c f; let h:=J 2 0 2 pqF g; let i:=I 1 0 2 pqE h; let j:=K 2 0 0 pqK plg; let k:=J 0 0 0 j (N 1 0 2 3 pqL); let l:=I 9 0 0 k (N 1 2 0 3 (W pqM)); let m:=J 0 0 0 pqP (N 1 0 2 6 pqL); let n:=I 9 0 0 m (N 1 2 0 6 (W pqM)); let o:=K 8 0 0 l n; K 6 2 0 i o
lemma pqR: M 1 5 4 0 10 0 0 1 0 5 0:= P (by decide)
lemma pqS: Aug 1 3 3 0 4 0 2:= matrix_leaf (by decide)
lemma pqT: Aug 3 3 4 0 2 5 4:= Z 4 0 0 (W pqS) pdE
lemma pqU: Aug 3 5 5 0 12 2 6:= let a:=Z 2 0 0 (W pdH) (W pqT); Z 6 0 0 (W pas) (V a)
lemma pqV: M 2 2 1 0 0 0 2 1 5 0 0:= R (by decide)
lemma pqW: M 2 2 1 0 0 0 2 1 5 0 1:= R (by decide)
lemma pqX: M 2 2 2 0 0 0 2 1 5 0 0:= K 2 0 0 pqV pqW
lemma pqY: M 2 2 1 0 0 0 2 1 7 0 0:= R (by decide)
lemma pqZ: M 2 2 1 0 0 0 2 1 7 0 1:= R (by decide)
lemma pra: M 2 2 2 0 0 0 2 1 7 0 0:= K 2 0 0 pqY pqZ
lemma prb: M 2 2 4 0 2 0 2 1 7 0 0:= K 2 0 0 pra (N 1 7 0 2 (U pN))
lemma prc: Aug 1 3 4 0 8 0 1:= matrix_leaf (by decide)
lemma prd: Aug 4 5 5 0 15 0 8:= Z 8 0 0 (W pE) (W pod)
lemma pre: M 2 2 1 0 0 0 2 1 9 0 0:= R (by decide)
lemma prf: M 2 2 1 0 0 0 2 1 9 0 1:= R (by decide)
lemma prg: M 2 2 4 0 2 0 2 1 9 0 0:= let a:=K 2 0 0 pre prf; K 2 0 0 a (N 1 9 0 2 (U pN))
lemma prh: M 3 2 1 0 0 0 3 1 11 0 0:= R (by decide)
lemma pri: M 3 2 1 0 0 0 3 1 11 0 1:= R (by decide)
lemma prj: Aug 1 5 5 0 15 0 2:= matrix_leaf (by decide)
lemma prk: Aug 5 5 5 0 0 10 15:= Z 15 0 0 (W prj) (W prd)
lemma prl: Aug 1 5 9 0 27 0 2:= matrix_leaf (by decide)
lemma prm: Aug 1 5 8 0 16 0 3:= matrix_leaf (by decide)
lemma prn: Aug 1 5 7 0 14 0 3:= matrix_leaf (by decide)
lemma pro: Aug 1 5 7 0 21 0 2:= matrix_leaf (by decide)
lemma prp: Aug 1 5 6 0 12 0 3:= matrix_leaf (by decide)
lemma prq: Aug 5 7 8 0 0 24 14:= let a:=Z 10 0 0 (W plK) (V prk); let b:=Z 18 0 0 (W pjh) (V a); let c:=Z 12 0 0 (W prp) (V b); let d:=Z 21 0 0 (W pro) (V c); Z 14 0 0 (W prn) (V d)
lemma prr: M 9 10 9 0 43 0 45 1 5 0 0:= let a:=K 2 0 0 pqX (N 1 5 0 2 (U pN)); let b:=I 2 0 0 a prb; let c:=J 0 0 0 b (N 1 5 2 0 (U (V poc))); let d:=K 8 0 0 c (N 1 5 0 4 prd); let e:=J 0 0 0 prg (N 1 9 2 0 pob); let f:=K 3 0 0 prh pri; let g:=K 3 0 0 f (N 1 11 0 2 (U (V peW))); let h:=J 0 0 0 g (N 1 11 2 0 (U pqp)); let i:=I 10 0 0 e h; let j:=K 10 0 0 i (N 1 9 0 4 (U (V prk))); let k:=I 25 0 0 d j; let l:=Z 24 0 0 (W plB) (V prq); let m:=Z 16 0 0 (W prm) (V l); let n:=Z 27 0 0 (W prl) (V m); J 0 0 0 k (N 1 5 5 0 (U n))
lemma prs: M 1 2 2 0 0 0 0 1 0 0 9:= P (by decide)
lemma prt: M 1 2 2 0 0 0 0 1 0 0 11:= P (by decide)
lemma pru: M 1 2 3 0 0 0 0 1 0 0 15:= P (by decide)
lemma prv: Aug 3 3 5 0 0 10 3:= Z 3 0 0 (W pat) pqp
lemma prw: Aug 1 4 5 1 9 1 0:= matrix_leaf (by decide)
lemma prx: Aug 2 5 6 2 13 0 2:= Z 2 0 2 (W pz) plD
lemma pry: Aug 3 4 5 0 7 6 3:= Z 3 0 0 (W pfH) (V pjn)
lemma prz: Aug 3 5 5 0 10 3 6:= Z 6 0 0 (W pas) (V pry)
lemma prA: Aug 5 5 5 0 3 10 12:= let a:=X 10 0 0 plK prz; Y 10 0 0 (U plK) (U a)
lemma prB: Aug 5 7 7 2 3 12 16:= let a:=Z 2 0 2 (W pz) prx; let b:=Z 10 0 0 (W plK) (V prA); let c:=Z 10 0 0 (W plK) b; Z 16 2 0 (W a) (V c)
lemma prC: M 7 10 9 5 37 0 26 1 0 0 9:= let a:=I 0 0 0 prs (N 1 1 0 9 pfu); let b:=I 0 0 0 prt (N 1 1 0 11 pfu); let c:=K 4 0 0 a b; let d:=J 0 0 0 c (N 1 0 2 9 (U pqp)); let e:=I 7 0 1 d (N 1 3 0 9 (V pkT)); let f:=I 0 0 0 pjm (N 1 1 0 13 pfu); let g:=I 0 0 0 pru (N 1 1 0 15 pqd); let h:=K 4 0 0 f g; let i:=J 0 0 0 h (N 1 0 2 13 (U prv)); let j:=Z 8 1 1 (W prw) (V pkT); let k:=I 8 0 2 i (N 1 3 0 13 j); let l:=K 14 1 2 e k; let m:=Z 12 0 2 (W prn) (V prB); let n:=Z 12 0 2 (W prn) m; J 0 3 2 l (N 1 0 5 9 (U n))
lemma prD: Aug 2 4 4 2 0 2 2:= Z 2 1 1 (W pi) (V phR)
lemma prE: Aug 2 5 5 2 0 3 3:= Z 3 0 2 (W peb) (V pqb)
lemma prF: Aug 2 5 6 2 0 4 3:= Z 3 0 2 (W peb) prE
lemma prG: Aug 2 6 7 3 0 4 3:= let a:=Z 3 1 2 (W paJ) (V prF); Z 3 0 3 (W pek) a
lemma prH: Aug 2 7 9 6 0 3 1:= let a:=Z 3 1 3 (W phs) (V prG); let b:=Z 2 1 4 (W phs) a; Z 1 1 5 (W phs) b
lemma prI: Aug 3 3 6 0 2 10 3:= Z 3 0 0 (W pat) pgA
lemma prJ: Aug 2 3 5 0 8 3 1:= Z 1 0 0 (W pl) pcH
lemma prK: Aug 3 7 8 0 25 11 2:= let a:=Z 3 0 0 (W pat) prI; let b:=Z 8 0 0 (W prJ) pqk; Z 2 0 0 (W a) (V b)
lemma prL: Aug 1 3 6 0 6 0 2:= matrix_leaf (by decide)
lemma prM: Aug 4 5 5 0 10 2 10:= Z 10 0 0 (W pfl) (V pnB)
lemma prN: Aug 5 5 6 0 2 16 10:= Z 10 0 0 (W plK) (V pql)
lemma prO: M 14 10 18 15 70 0 48 1 0 0 0:= let a:=I 10 0 0 pqR (N 1 1 5 0 (V pnB)); let b:=Z 10 2 0 (W plD) (W pqU); let c:=K 8 0 2 a (N 1 0 5 4 (U (V b))); let d:=J 0 2 2 pqQ c; let e:=I 39 4 0 d prr; let f:=Z 10 0 0 (V prI) (V prI); let g:=Z 6 0 0 (W prL) (V f); let h:=Z 3 0 0 (W pde) (V pnw); let i:=Z 16 0 0 (W h) (V prN); let j:=Z 4 0 0 (W g) (W i); let k:=Z 25 0 0 (W prK) (W j); let l:=Z 0 6 0 (W prH) (V k); let m:=I 31 5 6 prC (N 1 7 0 9 (V l)); K 48 4 11 e m
lemma prP: M 3 2 1 0 0 0 3 1 14 0 0:= R (by decide)
lemma prQ: M 3 2 1 0 0 0 3 1 14 0 1:= R (by decide)
lemma prR: M 3 2 2 0 0 0 3 1 14 0 0:= K 3 0 0 prP prQ
lemma prS: Aug 1 3 4 0 0 4 0:= matrix_leaf (by decide)
lemma prT: M 3 2 1 0 0 0 3 1 19 0 0:= R (by decide)
lemma prU: M 3 2 1 0 0 0 3 1 19 0 1:= R (by decide)
lemma prV: Aug 5 5 5 0 1 10 14:= Y 10 0 0 (U plK) (U pnX)
lemma prW: Aug 5 5 6 0 1 17 10:= Z 10 0 0 (W plK) (V prV)
lemma prX: Aug 5 5 7 0 1 20 10:= Z 10 0 0 (W plK) prW
lemma prY: Aug 5 5 8 0 1 23 10:= Z 10 0 0 (W plK) prX
lemma prZ: M 8 10 8 2 35 0 37 1 14 0 0:= let a:=K 2 0 1 prR (N 1 14 0 2 (U (V pm))); let b:=J 0 1 0 a (N 1 14 2 0 (U poh)); let c:=K 5 1 0 b (N 1 14 0 4 (V pqq)); let d:=K 2 0 0 pgm (N 1 17 0 2 (U pN)); let e:=J 0 0 0 d (N 1 17 2 0 pob); let f:=K 3 0 0 prT prU; let g:=K 3 0 0 f (N 1 19 0 2 (U (V peW))); let h:=J 0 0 0 g (N 1 19 2 0 (U pqp)); let i:=I 10 0 0 e h; let j:=K 10 0 0 i (N 1 17 0 4 (U (W pnX))); let k:=I 20 1 0 c j; let l:=Z 5 0 1 (W pas) pqx; let m:=Z 5 0 1 (W pas) l; let n:=Z 5 0 1 (W pas) m; let o:=Z 22 1 0 (W n) (V prY); J 0 1 1 k (N 1 14 5 0 (U o))
lemma psa: M 2 2 1 0 0 0 2 1 22 0 0:= R (by decide)
lemma psb: M 2 2 1 0 0 0 2 1 22 0 1:= R (by decide)
lemma psc: M 2 2 1 0 0 0 2 1 24 0 0:= R (by decide)
lemma psd: M 2 2 1 0 0 0 2 1 24 0 1:= R (by decide)
lemma pse: M 2 2 1 0 0 0 2 1 26 0 0:= R (by decide)
lemma psf: M 2 2 1 0 0 0 2 1 26 0 1:= R (by decide)
lemma psg: M 2 2 1 0 0 0 2 1 28 0 0:= R (by decide)
lemma psh: M 2 2 1 0 0 0 2 1 28 0 1:= R (by decide)
lemma psi: Aug 4 5 5 1 12 1 7:= Z 7 0 1 (W pE) (W pkT)
lemma psj: M 8 5 8 2 16 2 16 1 22 0 0:= let a:=K 2 0 0 psa psb; let b:=K 2 0 0 a (N 1 22 0 2 (U pN)); let c:=K 2 0 0 psc psd; let d:=K 2 0 0 c (N 1 24 0 2 (U pN)); let e:=I 2 0 0 b d; let f:=J 0 0 0 e (N 1 22 2 0 (U pnA)); let g:=K 10 0 0 f (N 1 22 0 4 (V pnB)); let h:=K 2 0 0 psf (N 1 26 0 2 (W pb)); let i:=K 2 0 0 pse h; let j:=K 2 0 0 psh (N 1 28 0 2 (W pb)); let k:=K 2 0 0 psg j; let l:=I 0 0 0 i k; let m:=J 1 0 1 l (N 1 26 2 0 (U (V pnh))); let n:=K 6 1 1 m (N 1 26 0 3 psi); I 16 0 2 g n
lemma psk: Aug 2 4 5 0 7 4 2:= Z 2 0 0 (W pbA) (V pqh)
lemma psl: Aug 2 5 5 0 10 2 4:= Z 4 0 0 (W pz) (V psk)
lemma psm: Aug 2 5 6 0 13 2 4:= Z 4 0 0 (W pz) psl
lemma psn: Aug 2 5 7 0 16 2 4:= Z 4 0 0 (W pz) psm
lemma pso: Aug 2 5 6 0 15 0 5:= Z 5 0 0 (V pcj) (V pee)
lemma psp: Aug 2 2 8 1 2 5 1:= Z 1 0 1 (W pb) pdo
lemma psq: Aug 2 2 9 1 2 6 1:= Z 1 0 1 (W pb) psp
lemma psr: Aug 2 8 8 2 28 1 4:= let a:=Z 3 0 1 (W py) poI; let b:=Z 1 1 1 (W pdo) (V a); Z 4 0 2 (W pbT) (V b)
lemma pss: Aug 2 9 10 3 39 5 0:= let a:=Z 4 0 2 (W pbT) psr; Z 0 1 2 (W psq) (V a)
lemma pst: Aug 2 10 10 3 45 0 5:= Z 5 0 3 (W pmu) (V pss)
lemma psu: Aug 1 4 10 0 20 5 0:= matrix_leaf (by decide)
lemma psv: Aug 2 4 6 1 0 5 3:= Z 3 0 1 (W pcz) ppZ
lemma psw: Aug 1 4 8 0 16 4 0:= matrix_leaf (by decide)
lemma psx: Aug 4 4 7 0 1 13 8:= Z 8 0 0 (W paF) pgg
lemma psy: Aug 4 7 8 0 26 16 1:= Z 1 0 0 (W psx) (W psx)
lemma psz: Aug 4 8 8 0 30 1 16:= Z 16 0 0 (W psw) (V psy)
lemma psA: Aug 4 10 10 1 47 0 19:= let a:=Z 3 0 1 (W pcz) psv; let b:=Z 3 0 1 (W pcz) a; let c:=Z 3 0 1 (W pcz) b; let d:=Z 16 0 0 (W psw) psz; let e:=Z 0 1 0 (W c) (V d); Z 19 0 1 (W psu) (V e)
lemma psB: Aug 1 8 10 0 40 5 0:= matrix_leaf (by decide)
lemma psC: Aug 1 2 7 0 7 0 1:= matrix_leaf (by decide)
lemma psD: Aug 2 6 6 2 0 4 4:= Z 4 0 2 (W pek) (V prF)
lemma psE: Aug 2 6 7 2 0 5 4:= Z 4 0 2 (W pek) psD
lemma psF: Aug 2 8 8 2 0 6 6:= let a:=Z 5 0 2 (W psC) (V psE); let b:=Z 5 0 2 (W psC) a; Z 6 0 2 (W poB) (V b)
lemma psG: Aug 1 8 8 0 32 0 4:= matrix_leaf (by decide)
lemma psH: Aug 8 9 10 2 41 38 0:= let a:=Z 6 0 2 (W poB) psF; let b:=Z 26 0 0 (W psy) (W psy); let c:=Z 32 0 0 (W psG) (W b); let d:=Z 32 0 0 (W psG) c; Z 0 2 0 (W a) (W d)
lemma psI: Aug 8 10 10 2 46 0 38:= Z 38 0 2 (W psB) (V psH)
lemma psJ: Aug 10 10 12 3 0 57 45:= Z 45 1 2 (W psA) (W psI)
lemma psK: M 1 2 2 0 0 0 0 1 0 0 18:= P (by decide)
lemma psL: M 1 2 2 0 0 0 0 1 0 0 24:= P (by decide)
lemma psM: Aug 4 5 6 1 12 1 9:= Z 9 0 1 (W pee) (V pkT)
lemma psN: Aug 5 6 8 2 2 18 11:= Z 11 1 1 (W psM) (W psM)
lemma psO: Aug 2 6 6 2 15 1 2:= let a:=Z 1 1 1 (V paA) (V pnx); Z 2 0 2 (W py) (V a)
lemma psP: Aug 6 6 6 3 2 12 14:= Z 14 2 1 (W psO) (W poU)
lemma psQ: Aug 6 6 8 5 16 17 0:= Z 0 2 3 (U (W poJ)) (W psP)
lemma psR: M 14 10 8 12 24 0 51 1 0 0 18:= let a:=I 0 0 0 psK (N 1 1 0 18 pfu); let b:=I 0 0 0 pgU (N 1 1 0 20 pfu); let c:=K 4 0 0 a b; let d:=J 0 0 0 c (N 1 0 2 18 (U pqp)); let e:=I 7 0 1 d (N 1 3 0 18 (V poo)); let f:=I 0 0 0 pgV (N 1 1 0 22 pfu); let g:=I 0 0 0 psL (N 1 1 0 24 pfu); let h:=K 4 0 0 f g; let i:=J 0 0 0 h (N 1 0 2 22 (U pqp)); let j:=I 7 0 1 i (N 1 3 0 22 (V poo)); let k:=K 12 1 1 e j; let l:=J 0 2 2 k (N 1 0 5 18 (U psN)); let m:=Z 14 2 5 (W pei) (W psQ); let n:=Z 21 1 7 (W poG) (W m); let o:=Z 0 0 8 (W poQ) (W n); let p:=Z 0 0 8 (W poQ) (U o); I 24 4 8 l (N 1 6 0 18 (V p))
lemma psS: M 1 2 2 0 0 0 0 1 0 0 26:= P (by decide)
lemma psT: M 1 2 3 0 0 0 0 1 0 0 28:= P (by decide)
lemma psU: Aug 1 3 4 0 0 0 3:= matrix_leaf (by decide)
lemma psV: Aug 3 4 5 0 8 9 0:= Z 0 0 0 (W psU) (V pfg)
lemma psW: Aug 3 5 5 0 10 0 9:= Z 9 0 0 (W pdK) (V psV)
lemma psX: M 1 2 2 0 0 0 0 1 0 0 31:= P (by decide)
lemma psY: M 1 2 3 0 0 0 0 1 0 0 33:= P (by decide)
lemma psZ: Aug 5 6 8 0 0 20 15:= let a:=Z 15 0 0 (W pso) (W pnC); Z 15 0 0 (W pso) a
lemma pta: Aug 5 6 10 0 0 25 15:= Z 15 0 0 (W pso) psZ
lemma ptb: Aug 2 7 8 3 4 5 3:= let a:=Z 4 0 2 (W pek) poJ; Z 3 1 2 (V pdS) (V a)
lemma ptc: Aug 1 6 6 0 6 0 5:= matrix_leaf (by decide)
lemma ptd: Aug 8 10 10 15 30 0 17:= let a:=Z 5 0 3 (W pdm) (V ptb); let b:=Z 5 0 3 (W pdm) a; let c:=Z 1 0 3 (W py) pkA; let d:=Z 1 1 3 (W pky) (V c); let e:=Z 2 0 2 (W py) pcp; let f:=Z 12 0 6 (W pii) (W phB); let g:=Z 0 0 6 (W ptc) (U (W f)); let h:=Z 0 0 6 (W ptc) (U g); let i:=Z 11 2 6 (W e) (W h); let j:=Z 16 4 8 (W d) (W i); let k:=Z 12 0 12 (W pcc) (V j); let l:=Z 0 3 12 (W b) (W k); Z 17 0 15 (W pmo) (V l)
lemma pte: M 14 10 10 15 30 0 48 1 0 0 26:= let a:=I 0 0 0 psS (N 1 1 0 26 pfu); let b:=I 0 0 0 psT (N 1 1 0 28 pqd); let c:=K 4 0 0 a b; let d:=J 0 0 0 c (N 1 0 2 26 (U prv)); let e:=I 10 0 0 d (N 1 3 0 26 psW); let f:=I 0 0 0 psX (N 1 1 0 31 pfu); let g:=I 0 0 0 psY (N 1 1 0 33 pqd); let h:=K 4 0 0 f g; let i:=J 0 0 0 h (N 1 0 2 31 (U prv)); let j:=I 10 0 0 i (N 1 3 0 31 psW); let k:=K 16 0 0 e j; let l:=J 0 0 0 k (N 1 0 5 26 (U pta)); I 30 0 15 l (N 1 6 0 26 ptd)
lemma ptf: Aug 1 2 8 0 0 8 0:= matrix_leaf (by decide)
lemma ptg: Aug 2 2 8 0 5 11 0:= Z 0 0 0 (W pM) pcl
lemma pth: Aug 1 2 6 0 0 0 2:= matrix_leaf (by decide)
lemma pti: Aug 2 6 7 0 9 11 0:= Z 0 0 0 (W pth) (V pdk)
lemma ptj: Aug 2 10 14 0 63 0 11:= let a:=Z 0 0 0 (W pdd) pti; let b:=Z 11 0 0 (V ptg) (V a); let c:=Z 0 0 0 (W ptf) (V b); let d:=Z 0 0 0 (W ptf) c; let e:=Z 11 0 0 (V poX) (V d); let f:=Z 11 0 0 (V poX) e; Z 11 0 0 (V poX) f
lemma ptk: Aug 1 2 9 0 4 7 0:= matrix_leaf (by decide)
lemma ptl: Aug 2 8 9 4 22 4 0:= Z 0 0 4 (W pmc) (V pds)
lemma ptm: Aug 2 9 10 4 34 4 0:= let a:=Z 4 0 4 (W pkm) (V ptl); Z 0 0 4 (W ptk) (V a)
lemma ptn: Aug 2 10 10 4 40 0 4:= Z 4 0 4 (W pmu) (V ptm)
lemma pto: Aug 1 2 10 0 10 5 0:= matrix_leaf (by decide)
lemma ptp: Aug 2 10 10 1 45 0 9:= let a:=Z 2 0 0 (W pb) ppx; let b:=Z 7 0 1 (W pdm) poG; let c:=Z 0 0 1 (W a) (V b); Z 9 0 1 (W pto) (V c)
lemma ptq: Aug 2 8 8 3 4 4 5:= Z 5 0 3 (W poB) (V ptb)
lemma ptr: Aug 2 5 6 0 9 6 2:= let a:=Z 4 0 0 (W pj) pqh; Z 2 0 0 (W pbI) (V a)
lemma pts: Aug 2 6 7 0 17 6 2:= let a:=Z 6 0 0 (W paK) (V ptr); Z 2 0 0 (W pea) (V a)
lemma ptt: Aug 3 3 5 0 1 4 6:= Z 6 0 0 (W pal) pcJ
lemma ptu: Aug 3 3 5 0 1 9 3:= Z 3 0 0 (W pat) poh
lemma ptv: Aug 3 5 6 0 13 9 1:= Z 1 0 0 (W ptt) (W ptu)
lemma ptw: Aug 5 6 6 0 18 2 13:= Z 13 0 0 (W ptv) (W ptv)
lemma ptx: Aug 6 6 6 0 2 16 18:= Z 18 0 0 (W pii) (W ptw)
lemma pty: Aug 6 6 8 2 20 22 0:= Z 0 2 0 (W psD) (W ptx)
lemma ptz: Aug 10 12 14 18 0 47 36:= let a:=Z 4 0 4 (W pmu) ptn; let b:=Z 4 0 4 (W pmu) a; let c:=Z 2 0 0 (W pea) pts; let d:=Z 20 0 2 (W c) (W pty); let e:=Z 26 2 2 (W psr) (W d); let f:=Z 0 3 4 (U (W ptq)) (W e); let g:=Z 27 2 7 (W ppb) (W f); let h:=Z 36 1 9 (W ptp) (W g); let i:=Z 35 1 10 (W ptp) h; let j:=Z 41 4 11 (W b) (V i); Z 36 3 15 (W ppd) (V j)
lemma ptA: M 30 10 36 84 82 0 55 1 0 0 0:= let a:=Z 4 0 0 (W pz) psn; let b:=Z 17 0 2 (W a) (V pnH); let c:=J 0 2 2 psj (N 1 22 5 0 (U b)); let d:=I 31 2 4 prZ c; let e:=Z 42 3 3 (W pst) psJ; let f:=Z 39 3 6 (W pst) e; let g:=K 61 6 9 d (N 1 14 0 8 (U (V f))); let h:=I 55 15 15 prO g; let i:=K 36 12 15 psR pte; let j:=Z 44 3 18 (W ppe) (V ptz); let k:=Z 42 0 21 (W ptj) (V j); let l:=Z 52 3 21 (W ppv) (V k); let m:=Z 49 3 24 (W ppv) l; let n:=I 27 27 27 i (N 1 14 0 18 (U m)); K 55 30 54 h n
lemma ptB: M 3 2 1 0 0 0 3 1 30 0 0:= R (by decide)
lemma ptC: M 3 2 1 0 0 0 3 1 30 0 1:= R (by decide)
lemma ptD: M 1 2 2 0 2 0 0 1 33 0 0:= P (by decide)
lemma ptE: M 1 2 2 0 2 0 0 1 34 0 0:= P (by decide)
lemma ptF: M 1 2 2 0 2 0 0 1 35 0 0:= P (by decide)
lemma ptG: M 1 2 2 0 2 0 0 1 36 0 0:= P (by decide)
lemma ptH: M 7 5 8 4 18 4 6 1 30 0 0:= let a:=K 3 0 0 ptB ptC; let b:=K 3 0 0 a (N 1 30 0 2 (U (V peW))); let c:=J 0 0 0 b (N 1 30 2 0 (U pqp)); let d:=I 2 0 0 ptD ptE; let e:=K 0 0 0 d (N 1 33 0 2 (W pN)); let f:=I 2 0 0 ptF ptG; let g:=K 0 0 0 f (N 1 35 0 2 (W pN)); let h:=I 4 0 0 e g; let i:=J 2 0 2 h (N 1 33 2 0 (U (V pjT))); let j:=I 8 0 2 c i; let k:=Z 10 0 2 (W phz) (V pfB); let l:=Z 10 0 2 (W phz) k; let m:=Z 10 0 2 (W phz) l; K 6 2 2 j (N 1 30 0 4 (U (W m)))
lemma ptI: Aug 2 5 6 1 19 1 1:= Z 1 0 1 (W pjH) plz
lemma ptJ: M 2 2 1 0 0 0 2 1 37 0 0:= R (by decide)
lemma ptK: M 2 2 1 0 0 0 2 1 37 0 1:= R (by decide)
lemma ptL: M 2 2 1 0 0 0 2 1 39 0 0:= R (by decide)
lemma ptM: M 2 2 1 0 0 0 2 1 39 0 1:= R (by decide)
lemma ptN: M 2 2 1 0 0 0 2 1 41 0 0:= R (by decide)
lemma ptO: M 2 2 1 0 0 0 2 1 41 0 1:= R (by decide)
lemma ptP: M 2 2 1 0 0 0 2 1 43 0 0:= R (by decide)
lemma ptQ: M 2 2 1 0 0 0 2 1 43 0 1:= R (by decide)
lemma ptR: M 8 5 8 5 10 5 13 1 37 0 0:= let a:=K 2 0 0 ptJ ptK; let b:=K 2 0 0 a (N 1 37 0 2 pk); let c:=K 2 0 0 ptL ptM; let d:=K 2 0 0 c (N 1 39 0 2 pk); let e:=I 1 0 0 b d; let f:=J 1 0 1 e (N 1 37 2 0 (U (V poi))); let g:=K 7 1 0 f (N 1 37 0 4 (V poa)); let h:=K 2 0 0 ptN ptO; let i:=K 2 0 0 h (N 1 41 0 2 (U pN)); let j:=K 2 0 0 ptP ptQ; let k:=K 2 0 0 j (N 1 43 0 2 (U pN)); let l:=I 2 0 0 i k; let m:=J 0 0 0 l (N 1 41 2 0 (U pnA)); let n:=K 6 0 4 m (N 1 41 0 4 (V pim)); I 10 1 4 g n
lemma ptS: Aug 1 5 8 0 20 4 0:= matrix_leaf (by decide)
lemma ptT: Aug 5 6 7 5 0 10 10:= let a:=Z 5 0 5 (W plK) (V pqu); Z 10 0 5 (W pso) (V a)
lemma ptU: Aug 2 5 7 3 0 4 2:= let a:=Z 2 1 2 (W pec) prE; Z 2 0 3 (W peb) a
lemma ptV: Aug 2 5 9 3 0 6 2:= Z 2 0 3 (W peb) pqc
lemma ptW: Aug 3 5 8 0 19 11 1:= Z 1 0 0 (W ptu) (V pqk)
lemma ptX: Aug 3 5 6 0 2 6 9:= Z 9 0 0 (V ptu) (V ptu)
lemma ptY: Aug 5 6 8 0 22 19 2:= Z 2 0 0 (W ptX) (W prN)
lemma ptZ: Aug 5 8 9 0 33 3 19:= Z 19 0 0 (W ptW) (V ptY)
lemma pua: Aug 3 4 7 0 10 3 6:= let a:=Z 6 0 0 (W pr) pjo; Z 6 0 0 (W pr) a
lemma pub: Aug 4 7 8 0 3 12 16:= Y 12 0 0 (U ppV) ppW
lemma puc: Aug 1 4 8 0 20 3 0:= matrix_leaf (by decide)
lemma pud: Aug 2 4 6 0 15 0 3:= Z 3 0 0 (W pci) peN
lemma pue: Aug 8 8 9 0 3 33 32:= let a:=Z 5 0 0 (V pci) pdh; let b:=Z 6 0 0 (W pdh) (V ppO); let c:=Z 15 0 0 (W pud) (V b); let d:=Z 9 0 0 (W a) (V c); let e:=Y 20 0 0 (U puc) d; let f:=Y 3 0 0 (U pub) (U e); let g:=Z 32 0 0 (W psG) (W f); Z 32 0 0 (W psG) g
lemma puf: M 15 10 17 27 45 0 45 1 30 0 0:= let a:=Z 1 0 1 (W pjH) ptI; let b:=Z 2 0 2 (W phy) plA; let c:=Z 17 1 2 (W ptI) (W b); let d:=Z 3 0 3 (W phx) (V c); let e:=Z 20 1 3 (W a) (V d); let f:=J 0 4 4 ptH (N 1 30 5 0 (U e)); let g:=Z 5 0 0 (W peb) pso; let h:=Z 10 0 5 (W g) (V ptT); let i:=Z 15 0 5 (W ptS) (V h); let j:=J 0 5 5 ptR (N 1 37 5 0 (U i)); let k:=I 12 8 10 f j; let l:=Z 36 3 3 (W pqy) (W pqg); let m:=Z 33 3 6 (W pss) l; K 45 18 9 k (N 1 30 0 8 (U (W m)))
lemma pug: M 2 2 1 0 0 0 2 1 45 0 0:= R (by decide)
lemma puh: M 2 2 1 0 0 0 2 1 45 0 1:= R (by decide)
lemma pui: M 2 2 1 0 0 0 2 1 47 0 0:= R (by decide)
lemma puj: M 2 2 1 0 0 0 2 1 47 0 1:= R (by decide)
lemma puk: M 2 2 1 0 0 0 2 1 49 0 0:= R (by decide)
lemma pul: M 2 2 1 0 0 0 2 1 49 0 1:= R (by decide)
lemma pum: M 2 2 1 0 0 0 2 1 51 0 0:= R (by decide)
lemma pun: M 2 2 1 0 0 0 2 1 51 0 1:= R (by decide)
lemma puo: M 8 5 8 2 15 2 17 1 45 0 0:= let a:=K 2 0 0 pug puh; let b:=K 2 0 0 a (N 1 45 0 2 (U pN)); let c:=J 0 0 0 b (N 1 45 2 0 pob); let d:=K 4 0 0 c (N 1 45 0 4 (V psk)); let e:=K 2 0 0 pui puj; let f:=K 2 0 0 e (N 1 47 0 2 (U pN)); let g:=J 0 0 0 f (N 1 47 2 0 phd); let h:=K 2 0 0 puk pul; let i:=K 2 0 0 h (N 1 49 0 2 (U pN)); let j:=K 2 0 0 pum pun; let k:=K 2 0 0 j (N 1 51 0 2 (U pN)); let l:=I 2 0 0 i k; let m:=J 0 0 0 l (N 1 49 2 0 (U pnA)); let n:=I 8 0 0 g m; let o:=K 13 0 2 n (N 1 47 0 4 (U (W pnG))); I 15 0 2 d o
lemma pup: Aug 3 5 7 2 17 0 4:= let a:=Z 4 0 2 (W pas) (V pnR); let b:=Z 4 0 2 (W pas) a; Z 4 0 2 (W pas) b
lemma puq: Aug 3 5 8 2 20 0 4:= Z 4 0 2 (W pas) pup
lemma pur: M 2 2 1 0 0 0 2 1 53 0 0:= R (by decide)
lemma pus: M 2 2 1 0 0 0 2 1 53 0 1:= R (by decide)
lemma put: M 2 2 1 0 0 0 2 1 55 0 0:= R (by decide)
lemma puu: M 2 2 1 0 0 0 2 1 55 0 1:= R (by decide)
lemma puv: M 2 2 1 0 0 0 2 1 57 0 0:= R (by decide)
lemma puw: M 2 2 1 0 0 0 2 1 57 0 1:= R (by decide)
lemma pux: M 2 2 1 0 0 0 2 1 59 0 0:= R (by decide)
lemma puy: M 2 2 1 0 0 0 2 1 59 0 1:= R (by decide)
lemma puz: M 8 5 8 3 13 3 16 1 53 0 0:= let a:=K 2 0 0 pur pus; let b:=K 2 0 0 a (N 1 53 0 2 pk); let c:=K 2 0 0 put puu; let d:=K 2 0 0 c (N 1 55 0 2 pk); let e:=I 1 0 0 b d; let f:=J 1 0 1 e (N 1 53 2 0 (U (V pkS))); let g:=K 7 1 1 f (N 1 53 0 4 (V pnL)); let h:=K 2 0 0 puv puw; let i:=K 2 0 0 h (N 1 57 0 2 (U pN)); let j:=K 2 0 0 pux puy; let k:=K 2 0 0 j (N 1 59 0 2 (U pN)); let l:=I 2 0 0 i k; let m:=J 0 0 0 l (N 1 57 2 0 (U pnA)); let n:=K 9 0 1 m (N 1 57 0 4 (V pkT)); I 13 2 1 g n
lemma puA: Aug 2 5 6 1 13 1 3:= Z 3 0 1 (W pz) piK
lemma puB: Aug 2 5 7 1 16 1 3:= Z 3 0 1 (W pz) puA
lemma puC: Aug 2 5 8 1 19 1 3:= Z 3 0 1 (W pz) puB
lemma puD: Aug 2 4 8 1 2 6 3:= Z 3 0 1 (W pcz) pgG
lemma puE: Aug 4 4 4 0 3 5 8:= Z 8 0 0 (W paF) (W pfJ)
lemma puF: Aug 4 5 6 1 10 11 2:= let a:=Z 8 0 0 (W paF) puE; Z 2 1 0 (W pgE) (W a)
lemma puG: Aug 4 6 6 1 13 2 11:= Z 11 0 1 (W plW) (V puF)
lemma puH: Aug 4 6 7 1 16 2 11:= Z 11 0 1 (W plW) puG
lemma puI: Aug 4 9 10 3 36 17 0:= let a:=Z 3 0 1 (W pcz) puD; let b:=Z 1 1 1 (W pgG) (V puH); let c:=Z 14 0 2 (W psw) (V b); let d:=Z 14 0 2 (W psw) c; Z 0 1 2 (W a) (V d)
lemma puJ: Aug 1 2 9 0 9 0 1:= matrix_leaf (by decide)
lemma puK: Aug 1 3 9 0 9 0 2:= matrix_leaf (by decide)
lemma puL: Aug 3 3 6 0 1 11 3:= Z 3 0 0 (W pat) ptu
lemma puM: Aug 3 3 7 0 1 13 3:= Z 3 0 0 (W pat) puL
lemma puN: Aug 3 6 6 0 2 6 11:= Z 11 0 0 (V puL) (V puL)
lemma puO: Aug 2 5 8 0 20 0 5:= Z 5 0 0 (V pcj) pso
lemma puP: Aug 2 5 10 0 25 0 5:= Z 5 0 0 (V pcj) puO
lemma puQ: Aug 3 5 6 0 13 3 6:= Z 6 0 0 (W pas) prz
lemma puR: Aug 3 5 7 0 16 3 6:= Z 6 0 0 (W pas) puQ
lemma puS: Aug 5 5 10 0 3 25 11:= let a:=Z 6 0 0 (W pas) puR; let b:=Z 6 0 0 (W pas) a; let c:=Z 6 0 0 (W pas) b; Y 25 0 0 (U puP) (U c)
lemma puT: Aug 5 7 10 0 3 25 16:= Y 25 0 0 (U puP) puS
lemma puU: Aug 5 9 10 0 3 25 21:= Y 25 0 0 (U puP) puT
lemma puV: Aug 9 10 10 3 51 0 36:= let a:=Z 4 0 3 (W psC) (V prG); let b:=Z 4 0 3 (W psC) a; let c:=Z 5 0 3 (W poB) (V b); let d:=Z 5 0 3 (W poB) c; let e:=Z 6 0 3 (W puJ) (V d); let f:=Z 6 0 3 (W puJ) e; let g:=Z 3 0 0 (W pat) puM; let h:=Z 3 0 0 (W pat) g; let i:=Z 6 0 0 (W prL) (V puN); let j:=Z 6 0 0 (W prL) i; let k:=Z 6 0 0 (W prL) j; let l:=Z 17 0 0 (V h) (V k); let m:=Z 9 0 0 (W puK) (V l); let n:=X 3 0 0 m puU; Y 0 3 0 (U f) (U n)
lemma puW: M 31 10 17 49 23 0 103 1 30 0 0:= let a:=Z 10 0 0 (W plK) prN; let b:=Z 10 0 0 (W plK) a; let c:=Z 20 2 0 (W puq) (V b); let d:=J 0 2 2 puo (N 1 45 5 0 (U c)); let e:=Z 17 1 2 (W puC) (V psN); let f:=J 0 3 3 puz (N 1 53 5 0 (U e)); let g:=I 23 4 6 d f; let h:=Z 0 0 6 (W pkl) (V pbX); let i:=Z 0 0 6 (W pkl) h; let j:=Z 33 3 3 (W puI) puV; let k:=Z 27 6 6 (W i) j; let l:=K 58 10 12 g (N 1 45 0 8 (U (W k))); I 23 27 22 puf l
lemma puX: Aug 2 10 10 5 35 0 3:= Z 3 0 5 (W pmu) (V pnk)
lemma puY: Aug 2 3 5 1 0 4 2:= Z 2 0 1 (W pbE) phR
lemma puZ: Aug 2 5 5 1 0 4 4:= Z 4 0 1 (W peb) (V ppZ)
lemma pva: Aug 2 5 6 1 0 5 4:= Z 4 0 1 (W peb) puZ
lemma pvb: Aug 2 5 7 1 0 6 4:= Z 4 0 1 (W peb) pva
lemma pvc: Aug 2 5 8 1 0 7 4:= Z 4 0 1 (W peb) pvb
lemma pvd: Aug 2 6 6 0 18 1 5:= Z 5 0 0 (W pck) (V poT)
lemma pve: Aug 2 6 8 0 23 7 1:= Z 1 0 0 (W pcU) (V pvd)
lemma pvf: Aug 2 8 8 0 32 1 7:= Z 7 0 0 (W pcR) (V pve)
lemma pvg: Aug 3 8 8 0 32 1 11:= X 32 0 0 psG pvf
lemma pvh: Aug 5 8 8 0 32 1 19:= let a:=X 32 0 0 psG pvg; X 32 0 0 psG a
lemma pvi: Aug 5 8 10 1 39 23 0:= Z 0 1 0 (W pvc) (V pvh)
lemma pvj: Aug 2 6 6 1 0 5 5:= Z 5 0 1 (W pek) (V pva)
lemma pvk: Aug 8 10 12 1 58 0 39:= let a:=Z 5 0 1 (W pek) pvj; let b:=Z 6 0 1 (W psC) (V a); let c:=Z 6 0 1 (W psC) b; let d:=Z 7 0 1 (W poB) (V c); let e:=Z 7 0 1 (W poB) d; let f:=X 32 0 0 psG pvh; let g:=X 32 0 0 psG f; let h:=Z 32 0 0 (W psG) (W g); let i:=Z 32 0 0 (W psG) h; let j:=Z 0 1 0 (W e) (W i); let k:=Z 39 0 1 (W psB) (V j); let l:=Z 39 0 1 (W psB) k; Z 39 0 1 (W psB) l
lemma pvl: Aug 8 10 15 1 73 0 39:= let a:=Z 39 0 1 (W psB) pvk; let b:=Z 39 0 1 (W psB) a; Z 39 0 1 (W psB) b
lemma pvm: Aug 1 10 16 0 80 0 5:= matrix_leaf (by decide)
lemma pvn: Aug 10 19 29 6 0 138 88:= let a:=Z 0 1 0 (W puY) ptW; let b:=Z 22 1 1 (V pvi) (V pvi); let c:=Z 21 1 2 (W a) b; let d:=Z 39 0 1 (W psB) pvl; let e:=Z 39 0 1 (W psB) d; let f:=Z 39 0 1 (W psB) e; let g:=Z 39 0 1 (W psB) f; let h:=Z 72 1 1 (W pvl) (W pvl); let i:=Z 78 0 2 (W pvm) (V h); let j:=Z 78 0 2 (W pvm) i; let k:=Z 78 0 2 (W pvm) j; let l:=Z 78 0 2 (W pvm) k; let m:=Z 91 1 2 (W g) (V l); Z 88 3 3 (W c) m
lemma pvo: M 1 2 2 0 0 0 0 1 0 0 36:= P (by decide)
lemma pvp: M 1 2 2 0 0 0 0 1 0 0 38:= P (by decide)
lemma pvq: M 1 2 2 0 0 0 0 1 0 0 40:= P (by decide)
lemma pvr: M 1 2 3 0 0 0 0 1 0 0 42:= P (by decide)
lemma pvs: Aug 4 5 6 1 15 1 7:= Z 7 0 1 (W pE) psi
lemma pvt: Aug 4 5 7 1 18 1 7:= Z 7 0 1 (W pE) pvs
lemma pvu: Aug 5 7 9 3 1 22 11:= let a:=Z 16 2 1 (W pup) (W pvt); let b:=Z 11 0 3 (W prn) (V a); Z 11 0 3 (W prn) b
lemma pvv: M 15 10 9 6 37 0 65 1 0 0 36:= let a:=I 0 0 0 pvo (N 1 1 0 36 pfu); let b:=I 0 0 0 pvp (N 1 1 0 38 pfu); let c:=K 4 0 0 a b; let d:=J 0 0 0 c (N 1 0 2 36 (U pqp)); let e:=I 7 0 1 d (N 1 3 0 36 (V pkT)); let f:=I 0 0 0 pvq (N 1 1 0 40 pfu); let g:=I 0 0 0 pvr (N 1 1 0 42 pqd); let h:=K 4 0 0 f g; let i:=J 0 0 0 h (N 1 0 2 40 (U prv)); let j:=I 10 0 0 i (N 1 3 0 40 prM); let k:=K 16 1 0 e j; let l:=J 0 1 3 k (N 1 0 5 36 (U pvu)); I 37 4 2 l (N 1 7 0 36 (V psH))
lemma pvw: M 1 2 2 0 0 0 0 1 0 0 45:= P (by decide)
lemma pvx: M 1 2 2 0 0 0 0 1 0 0 47:= P (by decide)
lemma pvy: M 1 2 2 0 0 0 0 1 0 0 49:= P (by decide)
lemma pvz: M 1 2 3 0 0 0 0 1 0 0 51:= P (by decide)
lemma pvA: M 15 10 9 6 37 0 65 1 0 0 45:= let a:=I 0 0 0 pvw (N 1 1 0 45 pfu); let b:=I 0 0 0 pvx (N 1 1 0 47 pfu); let c:=K 4 0 0 a b; let d:=J 0 0 0 c (N 1 0 2 45 (U pqp)); let e:=I 7 0 1 d (N 1 3 0 45 (V pkT)); let f:=I 0 0 0 pvy (N 1 1 0 49 pfu); let g:=I 0 0 0 pvz (N 1 1 0 51 pqd); let h:=K 4 0 0 f g; let i:=J 0 0 0 h (N 1 0 2 49 (U prv)); let j:=I 10 0 0 i (N 1 3 0 49 prM); let k:=K 16 1 0 e j; let l:=J 0 1 3 k (N 1 0 5 45 (U pvu)); I 37 4 2 l (N 1 7 0 45 (V psH))
lemma pvB: Aug 1 3 9 0 3 8 0:= matrix_leaf (by decide)
lemma pvC: Aug 1 7 7 0 21 0 4:= matrix_leaf (by decide)
lemma pvD: Aug 3 9 10 3 40 10 0:= let a:=Z 0 0 1 (W pl) pnf; let b:=Z 6 0 0 (W pbf) (V pts); let c:=X 21 0 0 pvC b; let d:=Z 0 2 0 (W pgw) (V c); let e:=Z 10 1 2 (W a) (V d); Z 0 0 3 (W pvB) (V e)
lemma pvE: Aug 2 8 8 2 4 5 6:= let a:=Z 5 0 1 (W pek) poR; let b:=Z 4 1 1 (V pdS) (V a); Z 6 0 2 (W poB) (V b)
lemma pvF: Aug 2 8 9 2 4 6 6:= Z 6 0 2 (W poB) pvE
lemma pvG: Aug 1 3 7 0 3 6 0:= matrix_leaf (by decide)
lemma pvH: Aug 3 5 6 0 16 6 2:= Z 2 0 0 (W pgA) (W pgA)
lemma pvI: Aug 3 4 6 0 10 9 1:= Z 1 0 0 (W pcJ) (W poh)
lemma pvJ: Aug 4 5 6 0 16 10 1:= Y 10 0 0 (U pht) (U pvI)
lemma pvK: Aug 5 6 7 0 16 3 16:= Z 16 0 0 (W pvH) (W pvJ)
lemma pvL: Aug 10 11 12 9 0 51 40:= let a:=Z 17 0 3 (W psu) (V puI); let b:=Z 17 0 3 (W psu) a; let c:=Z 2 0 0 (W pT) pnE; let d:=Z 0 1 0 (W puY) (V pqk); let e:=Z 10 0 1 (W c) (V d); let f:=Z 2 0 1 (W pvG) (V e); let g:=Z 0 3 0 (W ptU) (V pvK); let h:=Z 19 1 3 (W f) (W g); let i:=Z 28 0 4 (W psG) (W h); let j:=Z 28 0 4 (W psG) i; let k:=Z 0 2 4 (W pvF) (W j); let l:=Z 34 0 6 (W psB) (V k); let m:=Z 34 0 6 (W psB) l; Z 40 3 6 (W b) (W m)
lemma pvM: M 30 10 18 33 53 0 107 1 0 0 36:= let a:=K 59 6 6 pvv pvA; let b:=Z 9 1 3 (V pmS) (V pvD); let c:=Z 7 2 4 (W pmQ) b; let d:=Z 19 0 1 (W psu) psA; let e:=Z 19 0 1 (W psu) d; let f:=Z 19 0 1 (W psu) e; let g:=Z 19 0 1 (W psu) f; let h:=Z 19 0 1 (W psu) g; let i:=Z 8 2 3 (W pmQ) (V pvD); let j:=Z 35 5 9 (W i) pvL; let k:=Z 58 1 14 (W h) (V j); let l:=Z 48 6 15 (W c) (V k); I 53 12 21 a (N 1 15 0 36 (U l))
lemma pvN: M 1 2 2 0 0 0 0 1 0 0 54:= P (by decide)
lemma pvO: M 1 2 2 0 0 0 0 1 0 0 56:= P (by decide)
lemma pvP: M 1 2 2 0 0 0 0 1 0 0 58:= P (by decide)
lemma pvQ: M 1 2 3 0 0 0 0 1 0 0 60:= P (by decide)
lemma pvR: M 7 10 9 0 45 0 33 1 0 0 54:= let a:=I 0 0 0 pvN (N 1 1 0 54 pfu); let b:=I 0 0 0 pvO (N 1 1 0 56 pfu); let c:=K 4 0 0 a b; let d:=J 0 0 0 c (N 1 0 2 54 (U pqp)); let e:=I 8 0 0 d (N 1 3 0 54 (V pod)); let f:=I 0 0 0 pvP (N 1 1 0 58 pfu); let g:=I 0 0 0 pvQ (N 1 1 0 60 pqd); let h:=K 4 0 0 f g; let i:=J 0 0 0 h (N 1 0 2 58 (U prv)); let j:=I 10 0 0 i (N 1 3 0 58 pqr); let k:=K 19 0 0 e j; let l:=Z 14 0 0 (W prn) prq; J 0 0 0 k (N 1 0 5 54 (U l))
lemma pvS: M 1 2 2 0 0 0 0 1 0 0 63:= P (by decide)
lemma pvT: M 1 2 3 0 0 0 0 1 0 0 65:= P (by decide)
lemma pvU: M 1 2 2 0 0 0 0 1 0 0 68:= P (by decide)
lemma pvV: M 1 2 3 0 0 0 0 1 0 0 70:= P (by decide)
lemma pvW: M 7 5 10 12 5 5 3 1 0 0 63:= let a:=I 0 0 0 pvS (N 1 1 0 63 pfu); let b:=I 0 0 0 pvT (N 1 1 0 65 pqd); let c:=K 4 0 0 a b; let d:=J 0 0 0 c (N 1 0 2 63 (U prv)); let e:=Z 3 0 5 (W pE) (V pnN); let f:=I 5 0 5 d (N 1 3 0 63 e); let g:=I 0 0 0 pvU (N 1 1 0 68 pN); let h:=I 0 0 0 pvV (N 1 1 0 70 peW); let i:=K 2 0 0 g h; let j:=J 2 0 3 i (N 1 0 2 68 (U paS)); let k:=Z 6 0 4 (W pfl) (V pim); let l:=I 0 3 4 j (N 1 3 0 68 k); K 3 5 7 f l
lemma pvX: Aug 1 5 7 0 10 5 0:= matrix_leaf (by decide)
lemma pvY: Aug 2 5 7 4 6 2 0:= Z 0 0 4 (W pz) pbU
lemma pvZ: Aug 1 5 6 1 20 0 0:= matrix_leaf (by decide)
lemma pwa: Aug 2 5 6 0 21 0 3:= let a:=Z 0 0 0 (W ped) (V peN); Z 3 0 0 (W pde) (V a)
lemma pwb: Aug 5 6 7 1 0 9 20:= let a:=Z 6 0 0 (W pdi) (W ppP); let b:=Z 21 0 0 (W pwa) (W a); Z 20 1 0 (W pvZ) b
lemma pwc: Aug 1 8 9 0 8 8 0:= matrix_leaf (by decide)
lemma pwd: Aug 1 8 9 0 40 4 0:= matrix_leaf (by decide)
lemma pwe: Aug 1 6 8 0 18 5 0:= matrix_leaf (by decide)
lemma pwf: Aug 1 6 7 0 7 0 5:= matrix_leaf (by decide)
lemma pwg: Aug 2 3 5 0 3 3 3:= Z 3 0 0 (W pbE) pcF
lemma pwh: Aug 2 3 6 0 3 4 3:= Z 3 0 0 (W pbE) pwg
lemma pwi: Aug 1 4 6 0 4 5 0:= matrix_leaf (by decide)
lemma pwj: Aug 1 4 6 1 15 0 0:= matrix_leaf (by decide)
lemma pwk: Aug 1 4 4 0 12 0 1:= matrix_leaf (by decide)
lemma pwl: Aug 2 4 4 0 12 1 1:= X 12 0 0 (V pwk) pwk
lemma pwm: Aug 3 4 4 0 12 1 2:= X 12 0 0 pwk pwl
lemma pwn: Aug 4 4 5 0 2 3 12:= let a:=Z 12 0 0 (U (W pwk)) (W pwm); Z 12 0 0 (W pwk) a
lemma pwo: Aug 8 10 10 8 34 0 32:= let a:=Z 0 0 3 (W pwh) (V pdN); let b:=Z 1 1 2 (W pi) prD; let c:=Z 0 3 0 (W b) (V pwn); let d:=Z 12 1 3 (W pwj) (V c); let e:=Z 0 0 4 (W pwi) (V d); let f:=Z 6 3 4 (W a) (W e); let g:=Z 0 0 7 (W pwf) (V f); let h:=Z 11 0 7 (W pwe) (V g); let i:=Z 25 1 7 (W ppy) (W h); let j:=Z 0 0 8 (W poQ) (W i); let k:=Z 32 0 8 (W pwd) (V j); let l:=Z 0 0 8 (W pwc) (V k); Z 32 0 8 (W psB) (V l)
lemma pwp: Aug 1 10 15 0 75 0 5:= matrix_leaf (by decide)
lemma pwq: Aug 2 2 9 0 2 7 2:= Z 2 0 0 (W pb) poZ
lemma pwr: Aug 2 10 10 2 40 0 8:= let a:=Z 0 0 2 (W pwq) (V pdW); Z 8 0 2 (W pto) (V a)
lemma pws: Aug 2 10 12 2 50 0 8:= let a:=Z 8 0 2 (W pto) pwr; Z 8 0 2 (W pto) a
lemma pwt: Aug 2 10 14 2 60 0 8:= let a:=Z 8 0 2 (W pto) pws; Z 8 0 2 (W pto) a
lemma pwu: Aug 1 10 13 0 65 0 5:= matrix_leaf (by decide)
lemma pwv: Aug 1 10 11 0 55 0 5:= matrix_leaf (by decide)
lemma pww: Aug 1 9 10 0 45 5 0:= matrix_leaf (by decide)
lemma pwx: Aug 1 9 9 0 9 0 8:= matrix_leaf (by decide)
lemma pwy: Aug 1 2 9 1 8 0 0:= matrix_leaf (by decide)
lemma pwz: Aug 2 8 9 0 36 9 0:= Z 0 0 0 (W ptf) (V pdl)
lemma pwA: Aug 2 9 9 1 36 0 8:= Z 8 1 0 (W pwy) (V pwz)
lemma pwB: Aug 1 7 9 0 28 5 0:= matrix_leaf (by decide)
lemma pwC: Aug 1 7 8 0 8 0 6:= matrix_leaf (by decide)
lemma pwD: Aug 1 6 7 0 6 6 0:= matrix_leaf (by decide)
lemma pwE: Aug 1 6 7 0 24 3 0:= matrix_leaf (by decide)
lemma pwF: Aug 4 4 4 2 2 3 6:= Z 6 0 2 (W paF) (U (W per))
lemma pwG: Aug 9 10 10 9 33 0 36:= let a:=Z 2 0 2 (W pfx) (W pwF); let b:=Z 0 3 2 (W pbL) (W a); let c:=Z 3 0 5 (W pD) (V b); let d:=Z 13 1 5 (W pcX) (W c); let e:=Z 0 0 6 (W ptc) (W d); let f:=Z 18 0 6 (W pwE) (V e); let g:=Z 0 0 6 (W pwD) (V f); let h:=Z 14 2 6 (W pdU) (W g); let i:=Z 0 0 8 (W pwC) (V h); let j:=Z 20 0 8 (W pwB) (V i); let k:=Z 28 1 8 (W pwA) (W j); let l:=Z 0 0 9 (W pwx) (W k); Z 36 0 9 (W pww) (V l)
lemma pwH: M 30 10 19 49 38 0 91 1 0 0 54:= let a:=I 36 0 9 pvR (N 1 7 0 54 (V ppS)); let b:=Z 5 4 1 (W pvY) (V pwb); let c:=Z 5 0 5 (W pvX) b; let d:=Z 5 0 5 (W pvX) c; let e:=J 0 12 5 pvW (N 1 0 5 63 (U d)); let f:=I 17 17 8 e (N 1 7 0 63 pwo); let g:=K 31 9 25 a f; let h:=Z 31 2 9 (W pwr) (W pwG); let i:=Z 44 0 11 (W pwv) (V h); let j:=Z 44 0 11 (W pwv) i; let k:=Z 39 2 11 (W pws) (V j); let l:=Z 52 0 13 (W pwu) (V k); let m:=Z 52 0 13 (W pwu) l; let n:=Z 47 2 13 (W pwt) (V m); let o:=Z 60 0 15 (W pwp) (V n); let p:=Z 60 0 15 (W pwp) o; let q:=Z 60 0 15 (W pwp) p; let r:=Z 60 0 15 (W pwp) q; let s:=Z 60 0 15 (W pwp) r; I 38 34 15 g (N 1 15 0 54 (U s))
lemma pwI: Aug 2 10 11 1 50 0 9:= Z 9 0 1 (W pto) ptp
lemma pwJ: Aug 2 10 13 1 60 0 9:= let a:=Z 9 0 1 (W pto) pwI; Z 9 0 1 (W pto) a
lemma pwK: Aug 2 10 15 1 70 0 9:= let a:=Z 9 0 1 (W pto) pwJ; Z 9 0 1 (W pto) a
lemma pwL: Aug 2 10 17 1 80 0 9:= let a:=Z 9 0 1 (W pto) pwK; Z 9 0 1 (W pto) a
lemma pwM: Aug 2 10 19 1 90 0 9:= let a:=Z 9 0 1 (W pto) pwL; Z 9 0 1 (W pto) a
lemma pwN: Aug 2 10 21 1 100 0 9:= let a:=Z 9 0 1 (W pto) pwM; Z 9 0 1 (W pto) a
lemma pwO: Aug 2 10 23 1 110 0 9:= let a:=Z 9 0 1 (W pto) pwN; Z 9 0 1 (W pto) a
lemma pwP: Aug 2 10 25 1 120 0 9:= let a:=Z 9 0 1 (W pto) pwO; Z 9 0 1 (W pto) a
lemma pwQ: Aug 2 10 27 1 130 0 9:= let a:=Z 9 0 1 (W pto) pwP; Z 9 0 1 (W pto) a
lemma pwR: Aug 2 10 29 1 140 0 9:= let a:=Z 9 0 1 (W pto) pwQ; Z 9 0 1 (W pto) a
lemma pwS: Aug 2 10 31 1 150 0 9:= let a:=Z 9 0 1 (W pto) pwR; Z 9 0 1 (W pto) a
lemma pwT: Aug 2 8 8 2 20 1 6:= Z 6 0 2 (W pdm) (V pkL)
lemma pwU: Aug 2 8 9 2 24 1 6:= Z 6 0 2 (W pdm) pwT
lemma pwV: Aug 2 9 10 3 30 7 0:= Z 0 1 2 (W psq) (V pwU)
lemma pwW: Aug 2 10 11 3 40 0 7:= let a:=Z 7 0 3 (W pto) (V pwV); Z 7 0 3 (W pto) a
lemma pwX: Aug 2 10 13 3 50 0 7:= let a:=Z 7 0 3 (W pto) pwW; Z 7 0 3 (W pto) a
lemma pwY: Aug 2 10 15 3 60 0 7:= let a:=Z 7 0 3 (W pto) pwX; Z 7 0 3 (W pto) a
lemma pwZ: Aug 2 10 17 3 70 0 7:= let a:=Z 7 0 3 (W pto) pwY; Z 7 0 3 (W pto) a
lemma pxa: Aug 2 10 19 3 80 0 7:= let a:=Z 7 0 3 (W pto) pwZ; Z 7 0 3 (W pto) a
lemma pxb: Aug 2 10 20 3 85 0 7:= Z 7 0 3 (W pto) pxa
lemma pxc: Aug 2 10 21 3 90 0 7:= Z 7 0 3 (W pto) pxb
lemma pxd: Aug 2 10 22 3 95 0 7:= Z 7 0 3 (W pto) pxc
lemma pxe: Aug 2 10 23 3 100 0 7:= Z 7 0 3 (W pto) pxd
lemma pxf: Aug 2 10 25 3 110 0 7:= let a:=Z 7 0 3 (W pto) pxe; Z 7 0 3 (W pto) a
lemma pxg: Aug 2 10 27 3 120 0 7:= let a:=Z 7 0 3 (W pto) pxf; Z 7 0 3 (W pto) a
lemma pxh: Aug 1 9 9 0 18 0 7:= matrix_leaf (by decide)
lemma pxi: Aug 2 3 7 1 7 6 0:= Z 0 0 1 (W pl) pqs
lemma pxj: Aug 2 3 5 1 7 1 1:= Z 1 0 1 (W pT) pfz
lemma pxk: Aug 3 5 5 2 6 1 6:= Z 6 1 1 (W pxj) (V pqw)
lemma pxl: Aug 3 5 6 2 10 6 1:= Z 1 0 2 (W png) (V pxk)
lemma pxm: Aug 2 6 7 2 6 3 4:= Z 4 0 2 (W paK) poJ
lemma pxn: Aug 3 3 5 1 4 8 0:= Z 0 1 0 (W pdu) (W pcI)
lemma pxo: Aug 3 5 5 1 13 1 4:= Z 4 0 1 (W pfM) (W pxn)
lemma pxp: Aug 9 9 10 18 15 23 0:= let a:=Z 1 0 2 (W png) pxl; let b:=Z 5 1 2 (W pxi) (V a); let c:=Z 0 1 3 (W pnd) (V b); let d:=Z 5 2 4 (W pmP) (V c); let e:=Z 0 0 4 (W py) pbh; let f:=Z 0 0 4 (W py) e; let g:=Z 12 1 1 (W pxo) (W pxo); let h:=Z 1 1 2 (W phb) (W g); let i:=Z 10 3 3 (W pkA) (W h); let j:=Z 0 2 6 (W pxm) (V i); let k:=Z 10 4 8 (W f) (V j); let l:=Z 16 6 12 (W d) (W k); Z 0 0 18 (W pxh) (W l)
lemma pxq: Aug 10 21 23 45 0 66 48:= let a:=Z 12 3 18 (W pwV) (W pxp); let b:=Z 29 1 21 (W pwI) (W a); let c:=Z 18 3 22 (W pwW) (V b); let d:=Z 35 1 25 (W pwJ) (V c); let e:=Z 24 3 26 (W pwX) (V d); let f:=Z 41 1 29 (W pwK) (V e); let g:=Z 30 3 30 (W pwY) (V f); let h:=Z 47 1 33 (W pwL) (V g); let i:=Z 36 3 34 (W pwZ) (V h); let j:=Z 53 1 37 (W pwM) (V i); let k:=Z 42 3 38 (W pxa) (V j); let l:=Z 59 1 41 (W pwN) (V k); Z 48 3 42 (W pxc) (V l)
lemma pxr: Aug 10 31 35 64 0 99 87:= let a:=Z 7 0 3 (W pto) pxg; let b:=Z 7 0 3 (W pto) a; let c:=Z 65 1 45 (W pwO) (V pxq); let d:=Z 54 3 46 (W pxe) (V c); let e:=Z 71 1 49 (W pwP) (V d); let f:=Z 60 3 50 (W pxf) (V e); let g:=Z 77 1 53 (W pwQ) (V f); let h:=Z 66 3 54 (W pxg) (V g); let i:=Z 83 1 57 (W pwR) (V h); let j:=Z 72 3 58 (W b) (V i); let k:=Z 89 1 61 (W pwS) (V j); let l:=Z 88 1 62 (W pwS) k; Z 87 1 63 (W pwS) l
lemma pxs: M 61 10 73 291 48 0 0 1 0 0 0:= let a:=Z 3 0 5 (W pmu) puX; let b:=Z 3 0 5 (W pmu) a; let c:=Z 3 0 5 (W pmu) b; let d:=Z 3 0 5 (W pmu) c; let e:=Z 3 0 5 (W pmu) d; let f:=Z 3 0 5 (W pmu) e; let g:=Z 3 0 5 (W pmu) f; let h:=Z 3 0 5 (W pmu) g; let i:=Z 3 0 5 (W pmu) h; let j:=Z 83 5 6 (W i) pvn; let k:=K 92 49 11 puW (N 1 30 0 17 (U (V j))); let l:=I 22 84 60 ptA k; let m:=K 58 33 49 pvM pwH; let n:=Z 86 1 64 (W pwS) pxr; let o:=I 26 82 65 m (N 1 30 0 36 (U n)); K 0 144 147 l o
lemma pxt: M 1 2 2 0 0 0 0 0 0 0 0:= P (by decide)
lemma pxu: M 2 2 1 0 0 0 2 0 1 0 0:= R (by decide)
lemma pxv: M 2 2 1 0 0 0 2 0 1 0 1:= R (by decide)
lemma pxw: M 2 2 2 0 0 0 2 0 1 0 0:= K 2 0 0 pxu pxv
lemma pxx: M 3 2 1 0 0 0 3 0 3 0 0:= R (by decide)
lemma pxy: M 3 2 1 0 0 0 3 0 3 0 1:= R (by decide)
lemma pxz: Aug 3 5 5 1 8 1 7:= Z 7 0 1 (W prJ) (V pqw)
lemma pxA: Aug 2 5 5 0 15 1 3:= Z 3 0 0 (W pde) (V prJ)
lemma pxB: Aug 3 5 5 0 15 1 5:= X 15 0 0 prj pxA
lemma pxC: Aug 4 5 5 0 15 1 7:= X 15 0 0 prj pxB
lemma pxD: Aug 5 5 5 0 1 9 15:= Z 15 0 0 (W prj) (W pxC)
lemma pxE: Aug 5 5 6 0 1 11 15:= Z 15 0 0 (W prj) pxD
lemma pxF: M 6 10 9 5 34 0 23 0 0 0 0:= let a:=I 0 0 0 pxt pxw; let b:=K 2 0 0 a (N 0 0 0 2 (U (V pl))); let c:=J 1 0 0 b (N 0 0 2 0 (U pcJ)); let d:=K 3 0 0 pxx pxy; let e:=K 2 0 1 d (N 0 3 0 2 (U (V pm))); let f:=J 0 1 0 e (N 0 3 2 0 (U pcJ)); let g:=I 4 0 1 c f; let h:=Z 8 0 1 (W pdK) (V plI); let i:=Z 7 1 1 (W h) (W pxz); let j:=K 14 1 2 g (N 0 0 0 4 (U (V i))); let k:=Z 10 1 0 (W peg) (V pxE); let l:=Z 9 1 1 (W peg) k; J 0 3 2 j (N 0 0 5 0 (U l))
lemma pxG: M 2 2 1 0 0 0 2 0 6 0 0:= R (by decide)
lemma pxH: M 2 2 1 0 0 0 2 0 6 0 1:= R (by decide)
lemma pxI: M 2 2 2 0 0 0 2 0 6 0 0:= K 2 0 0 pxG pxH
lemma pxJ: M 2 2 1 0 0 0 2 0 8 0 0:= R (by decide)
lemma pxK: M 2 2 1 0 0 0 2 0 8 0 1:= R (by decide)
lemma pxL: Aug 3 4 5 1 11 3 1:= X 11 0 1 phz ply
lemma pxM: Aug 4 4 5 1 5 11 1:= Y 11 0 1 (U phz) (U pxL)
lemma pxN: Aug 2 3 6 1 0 5 2:= Z 2 0 1 (W pbE) puY
lemma pxO: Aug 2 3 7 1 0 6 2:= Z 2 0 1 (W pbE) pxN
lemma pxP: Aug 2 3 8 1 0 7 2:= Z 2 0 1 (W pbE) pxO
lemma pxQ: Aug 10 10 19 6 0 88 42:= let a:=Z 0 1 0 (W pxP) (V pvg); let b:=Z 12 1 1 (W pna) (V a); let c:=Z 44 1 3 (W psA) psJ; Z 42 2 4 (W b) c
lemma pxR: M 10 10 36 15 158 0 33 0 0 0 0:= let a:=K 2 0 0 pxI (N 0 6 0 2 (U pN)); let b:=K 2 0 0 pxJ pxK; let c:=K 2 0 0 b (N 0 8 0 2 (U pN)); let d:=I 2 0 0 a c; let e:=J 0 0 0 d (N 0 6 2 0 (U poc)); let f:=Z 11 0 1 (W phz) (V pxM); let g:=K 11 0 1 e (N 0 6 0 4 f); let h:=Z 7 0 1 (W pE) pvt; let i:=Z 7 0 1 (W pE) h; let j:=J 0 1 1 g (N 0 6 5 0 i); let k:=I 32 5 2 pxF j; let l:=K 39 7 2 k (N 0 0 0 9 (U (W psI))); K 33 9 6 l (N 0 0 0 17 (U pxQ))
lemma pxS: Aug 10 71 73 341 0 0 0:= let a:=Z 39 3 6 (W pst) pxQ; let b:=Z 36 3 9 (W pst) a; let c:=Z 33 3 12 (W pst) b; let d:=Z 30 3 15 (W pst) c; let e:=Z 27 3 18 (W pst) d; let f:=Z 24 3 21 (W pst) e; let g:=Z 21 3 24 (W pst) f; let h:=Z 18 3 27 (W pst) g; let i:=Z 15 3 30 (W pst) h; let j:=K 0 15 33 pxR (N 0 0 0 36 (U i)); (U (combine (by decide) pxs j))
lemma pxT: Aug 1 3 3 0 4 1 1:= matrix_leaf (by decide)
lemma pxU: Aug 3 3 3 1 2 2 3:= Z 3 0 1 (W pxT) (W pfy)
lemma pxV: Aug 3 3 5 1 4 5 2:= Z 2 0 1 (W pac) (V pxU)
lemma pxW: Aug 4 5 5 4 7 2 3:= let a:=Z 1 0 1 (W pon) (V pe); let b:=Z 1 1 1 (V paz) (V a); Z 3 2 2 (W b) (W plM)
lemma pxX: Aug 2 2 4 0 4 4 0:= Z 0 0 0 (W pN) (W pN)
lemma pxY: Aug 5 7 10 11 11 11 0:= let a:=Z 4 0 1 (W pfM) (W pxV); let b:=Z 6 1 4 (W a) (U (W pxW)); let c:=Z 5 4 2 (U (W pjF)) (W plJ); Z 0 5 6 (V b) (V c)
lemma pxZ: Aug 7 10 10 22 22 0 0:= Z 0 11 11 (W pxY) (W pxY)
lemma pya: Aug 10 10 14 44 0 0 0:= Z 0 22 22 (W pxZ) (W pxZ)
lemma pyb: Aug 2 3 5 1 4 3 1:= Z 1 0 1 (V pl) pfy
lemma pyc: Aug 2 3 3 0 2 2 3:= Z 3 0 0 (W pbE) (V pon)
lemma pyd: Aug 2 3 3 0 5 1 2:= Z 2 0 0 (W pT) (W pon)
lemma pye: Aug 3 3 3 1 1 2 4:= Z 4 1 0 (W pS) (W pyd)
lemma pyf: Aug 3 3 4 1 3 3 3:= let a:=Z 2 0 0 (W paX) (W pon); Z 3 0 1 (W a) (W pfy)
lemma pyg: Aug 4 5 5 3 9 3 3:= let a:=Z 2 1 1 (W pbF) (V pyf); Z 3 1 2 (W pbG) (W a)
lemma pyh: Aug 3 3 5 1 2 5 3:= Z 3 1 0 (W pu) pdE
lemma pyi: Aug 3 5 6 1 12 6 2:= Z 2 0 1 (W pou) (W pyh)
lemma pyj: Aug 4 5 6 5 8 1 3:= Z 3 1 4 (W poo) (W pbd)
lemma pyk: Aug 1 2 3 0 3 2 0:= matrix_leaf (by decide)
lemma pyl: Aug 2 3 3 1 2 1 2:= Z 2 0 1 (W pyk) (V pm)
lemma pym: Aug 3 3 4 1 3 4 2:= Z 2 0 1 (W pac) (W pyl)
lemma pyn: Aug 4 5 6 4 9 3 3:= let a:=Z 2 1 1 (W pbF) (W pym); Z 3 2 2 (W a) (W plM)
lemma pyo: Aug 5 5 8 6 6 7 5:= Z 5 2 4 (W plJ) (U (W pxW))
lemma pyp: Aug 3 4 5 1 5 5 3:= Z 3 0 1 (W pqn) (W pgK)
lemma pyq: Aug 4 5 6 3 11 4 3:= let a:=Z 1 1 1 (W paB) (V paq); Z 3 1 2 (W pyp) (W a)
lemma pyr: Aug 10 11 15 49 0 0 0:= let a:=Z 1 0 1 (W pyc) (W pye); let b:=Z 3 1 1 (W pyb) (W a); let c:=Z 7 2 3 (W b) (W pyg); let d:=Z 5 0 1 (W pnU) (V pxV); let e:=Z 6 1 4 (W d) (U (W pxW)); let f:=Z 0 5 5 (W c) (W e); let g:=Z 7 1 5 (W pyi) (W pyj); let h:=Z 1 1 1 (W pyl) (V pxU); let i:=Z 2 1 2 (W pxV) (W h); let j:=Z 6 3 4 (W i) (W pyn); let k:=Z 0 6 7 (W g) (W j); let l:=Z 0 10 13 (W f) (W k); let m:=Z 0 6 6 (W pyo) (W pyo); let n:=Z 8 3 3 (W pyq) (W pyq); let o:=Z 5 4 4 (W pyn) (W pyn); let p:=Z 0 6 8 (W n) (W o); let q:=Z 0 12 14 (W m) (W p); Z 0 23 26 (W l) (W q)
lemma pys: Aug 4 5 6 3 12 3 3:= Z 3 1 2 (W pyp) (W pdM)
lemma pyt: Aug 3 4 5 2 6 3 2:= Z 2 1 1 (W pbF) (W pgK)
lemma pyu: Aug 4 5 6 3 9 3 5:= Z 5 1 2 (W poo) (W pyt)
lemma pyv: Aug 5 6 8 6 6 10 6:= Z 6 3 3 (W pyu) (W pyu)
lemma pyw: Aug 4 5 8 4 14 4 3:= Z 3 2 2 (W pfS) (W pfS)
lemma pyx: Aug 5 8 8 8 8 6 10:= Z 10 4 4 (W pyw) (W pyw)
lemma pyy: Aug 3 3 6 0 7 9 1:= Z 1 0 0 (W pcI) (U (W pdv))
lemma pyz: Aug 3 6 6 3 13 1 4:= Z 4 0 3 (W pyy) (V pip)
lemma pyA: Aug 3 3 6 0 6 10 1:= Z 1 0 0 (W pdv) (W pdv)
lemma pyB: Aug 3 3 4 2 2 2 2:= Z 2 1 1 (W pfy) (W pfy)
lemma pyC: Aug 3 3 6 3 3 3 1:= Z 1 1 2 (W pfy) pyB
lemma pyD: Aug 3 4 5 1 9 2 3:= Z 3 0 1 (W pbO) (W pgK)
lemma pyE: Aug 4 5 6 3 6 3 7:= Z 7 1 2 (W pyD) (W pnR)
lemma pyF: Aug 6 8 10 12 24 9 0:= let a:=Z 3 3 3 (W pyE) (W pyE); Z 0 6 6 (W pyv) (W a)
lemma pyG: Aug 10 14 18 63 0 0 0:= let a:=Z 9 3 3 (W pys) (W pys); let b:=Z 0 6 6 (W a) (W pyv); let c:=Z 0 8 8 (W pyx) (W pyx); let d:=Z 0 12 16 (W b) (W c); let e:=Z 0 3 3 (V pyu) (V pys); let f:=Z 4 1 1 (W pgL) (W pnp); let g:=Z 8 1 2 (W phQ) (V f); let h:=Z 10 3 3 (W pyz) (W pfP); let i:=Z 0 3 6 (W g) (W h); let j:=Z 12 6 9 (W e) (V i); let k:=Z 0 4 4 (V pyw) (V pyw); let l:=Z 16 8 12 (W k) (W pyF); let m:=Z 0 15 20 (W j) (W l); Z 0 28 35 (W d) (V m)
lemma pyH: Aug 3 5 7 3 12 6 0:= let a:=Y 1 0 2 (U png) (U pni); Z 0 1 2 (W pyh) (V a)
lemma pyI: Aug 4 5 7 4 11 1 5:= Z 5 3 1 (W piy) (V pnL)
lemma pyJ: Aug 7 10 15 25 43 0 0:= let a:=Z 8 3 4 (W pyH) (W pyI); let b:=Z 4 2 1 (V pqt) (V poo); let c:=Z 2 0 2 (W pqh) (W pjT); let d:=Z 2 2 2 (W pjU) (W c); let e:=Z 7 3 4 (W b) (W d); let f:=Z 0 7 7 (W a) (W e); let g:=Z 3 0 1 (W pgS) (V pan); let h:=Z 2 0 1 (W pcE) (W g); let i:=Z 1 0 1 (W pdH) (W h); let j:=Z 9 1 1 (W i) (V poj); let k:=Z 6 1 2 (W pnq) (V pfS); let l:=Z 7 2 3 (W j) (W k); let m:=Z 9 0 1 (W pnJ) (V pkT); let n:=Z 4 4 1 (W pmW) (V pnL); let o:=Z 7 1 5 (W m) (W n); let p:=Z 0 5 6 (W l) (W o); Z 0 14 11 (W f) (V p)
lemma pyK: Aug 3 5 6 2 9 3 4:= Z 4 1 1 (V pyh) (W pqw)
lemma pyL: Aug 3 3 3 1 1 3 3:= Z 3 0 1 (W pqS) (W pfy)
lemma pyM: Aug 3 3 5 1 5 6 1:= Z 1 0 1 (W pyc) (W pyL)
lemma pyN: Aug 2 3 3 0 5 0 3:= Z 3 0 0 (W pyk) (V pt)
lemma pyO: Aug 2 3 5 0 0 5 3:= Z 3 0 0 (V peW) peX
lemma pyP: Aug 3 5 5 0 15 2 4:= let a:=Z 0 0 0 (V pfu) pO; let b:=Z 2 0 0 (W a) (V phc); X 15 0 0 prj b
lemma pyQ: Aug 2 3 5 0 3 8 0:= Z 0 0 0 (V pqd) (V pgT)
lemma pyR: Aug 3 5 5 0 15 3 3:= Z 3 0 0 (W pyQ) (W pou)
lemma pyS: Aug 7 10 12 20 23 0 12:= let a:=Z 8 0 2 (W pnJ) (W pnR); let b:=Z 7 2 2 (W pyK) (W a); let c:=Z 5 1 1 (V pyM) (V pyM); let d:=Z 3 0 2 (W pyN) (W pV); let e:=Z 0 0 2 (W pdH) (W d); let f:=Z 6 1 2 (W pnq) (W e); let g:=Z 7 2 3 (W c) (W f); let h:=Z 0 4 5 (W b) (W g); let i:=Z 5 0 0 (V pyO) (V pfM); let j:=Z 15 0 0 (W pyP) (W pyR); let k:=Z 5 0 0 (W i) (W j); let l:=Z 1 1 5 (W plI) (W pav); let m:=Z 4 5 6 (W paU) (W l); let n:=Z 0 0 11 (W k) (W m); Z 12 9 11 (W h) (W n)
lemma pyT: Aug 4 4 6 2 5 7 4:= Z 4 1 1 (W pnp) (W pof)
lemma pyU: Aug 3 4 6 1 11 4 2:= Z 2 0 1 (W pfI) (W pkh)
lemma pyV: Aug 3 4 6 1 11 7 0:= Z 0 1 0 (W phR) (V pgd)
lemma pyW: Aug 4 6 6 2 11 2 10:= Z 10 1 1 (W pyU) (W pyV)
lemma pyX: Aug 3 4 6 2 8 5 1:= Z 1 0 2 (W pfI) (W plH)
lemma pyY: Aug 3 4 6 3 7 3 1:= Z 1 1 2 (W pgK) (V pyB)
lemma pyZ: Aug 10 15 19 68 0 0 0:= let a:=Z 6 0 2 (W pgd) (W per); let b:=Z 5 2 2 (V a) (V pyT); let c:=Z 5 2 3 (W pyX) (W pyY); let d:=Z 6 2 5 (W pyW) (W c); let e:=Z 0 4 7 (W b) (W d); let f:=Z 13 11 12 (W e) (W pyF); let g:=Z 0 20 23 (W pyS) (W f); Z 0 25 43 (W pyJ) (V g)
lemma pza: Aug 3 3 5 0 4 6 3:= Z 3 0 0 (W pac) (V pdE)
lemma pzb: Aug 4 5 6 3 10 1 6:= Z 6 2 1 (W plC) (V pnL)
lemma pzc: Aug 3 5 6 3 12 0 3:= Z 3 1 2 (W pqw) (W pqt)
lemma pzd: Aug 6 7 10 7 21 21 0:= let a:=Z 10 0 3 (W puQ) (W pzb); let b:=Z 6 0 1 (W pry) (W plI); let c:=Z 11 3 1 (W pzc) (W b); Z 0 3 4 (W a) (W c)
lemma pze: Aug 7 10 12 14 42 0 14:= Z 14 7 7 (W pzd) (W pzd)
lemma pzf: Aug 10 12 14 28 0 28 28:= Z 28 14 14 (W pze) (W pze)
lemma pzg: Aug 10 14 24 56 0 56 0:= Z 0 28 28 (V pzf) (V pzf)
lemma pzh: Aug 10 24 28 112 0 0 0:= Z 0 56 56 (V pzg) (V pzg)
lemma pzi: M 2 2 1 0 0 0 1 1 0 0 0:= R (by decide)
lemma pzj: M 2 2 1 0 0 0 1 1 0 0 1:= R (by decide)
lemma pzk: M 2 1 2 0 0 0 1 1 0 2 0:= Q (by decide)
lemma pzl: M 2 1 2 0 0 0 1 1 0 0 2:= Q (by decide)
lemma pzm: M 1 2 2 0 2 0 0 1 0 1 2:= P (by decide)
lemma pzn: M 2 3 4 0 2 0 2 1 0 0 0:= let a:=K 1 0 0 pzi pzj; let b:=J 0 0 0 a pzk; let c:=I 2 0 0 pzm (N 1 1 1 2 pb); let d:=J 0 0 0 pzl c; K 2 0 0 b d
lemma pzo: M 1 2 4 0 4 0 0 1 0 3 0:= P (by decide)
lemma pzp: M 1 2 4 0 2 2 0 1 2 0 0:= P (by decide)
lemma pzq: M 2 2 1 0 0 1 0 1 0 5 0:= R (by decide)
lemma pzr: M 1 2 2 0 2 0 0 1 0 5 1:= P (by decide)
lemma pzs: M 2 1 3 0 1 2 0 1 0 7 0:= Q (by decide)
lemma pzt: M 2 2 1 0 0 1 0 1 0 8 0:= R (by decide)
lemma pzu: M 1 2 2 0 2 0 0 1 0 8 1:= P (by decide)
lemma pzv: M 5 10 6 5 17 0 14 1 0 0 0:= let a:=I 4 0 0 pzo (N 1 1 3 0 pcz); let b:=J 0 0 0 pzn a; let c:=K 2 0 0 peG (N 1 3 0 2 (U pN)); let d:=I 2 0 0 pzp c; let e:=J 1 0 1 d (N 1 2 2 0 (U pnh)); let f:=I 5 0 1 b e; let g:=J 0 0 0 plg (N 1 0 2 4 (V pt)); let h:=I 1 0 2 g (N 1 2 0 4 (W pfK)); let i:=K 7 1 2 f h; let j:=I 2 0 0 pzr (N 1 1 5 1 (V pb)); let k:=K 0 0 0 pzq j; let l:=I 2 0 0 pzu (N 1 1 8 1 (V pb)); let m:=K 0 0 0 pzt l; let n:=J 2 0 0 pzs m; let o:=J 2 0 0 k n; let p:=I 4 0 1 o (N 1 2 5 0 (V pxn)); let q:=K 7 1 1 p (N 1 0 5 3 (U (W pxz))); J 0 3 2 i q
lemma pzw: M 2 1 2 0 1 0 0 1 7 1 1:= Q (by decide)
lemma pzx: M 2 2 3 0 1 0 2 1 7 0 0:= let a:=J 0 0 0 (N 1 7 0 1 (U pM)) pzw; K 2 0 0 pqY a
lemma pzy: M 2 1 2 0 1 0 0 1 9 1 1:= Q (by decide)
lemma pzz: Aug 2 6 6 2 18 0 2:= Z 2 0 2 (W py) (V plE)
lemma pzA: Aug 4 4 6 1 9 12 0:= Z 0 1 0 (W phS) (W phM)
lemma pzB: Aug 4 6 6 1 19 0 9:= Z 9 0 1 (W pht) (W pzA)
lemma pzC: M 6 10 6 3 19 0 29 1 5 0 0:= let a:=K 2 0 0 pqW (N 1 5 0 2 (W pb)); let b:=K 2 0 0 pqV a; let c:=J 1 0 0 b (N 1 5 2 0 (U pl)); let d:=K 4 0 0 c (N 1 5 0 3 (V piZ)); let e:=J 0 0 0 pzx (N 1 7 2 0 (U peW)); let f:=J 0 0 0 (N 1 9 0 1 (U pM)) pzy; let g:=K 2 0 0 pre f; let h:=J 0 0 0 g (N 1 9 2 0 (U peW)); let i:=I 4 0 0 e h; let j:=K 8 0 0 i (N 1 7 0 3 (U (W phl))); let k:=I 8 0 0 d j; let l:=Z 17 2 1 (W pzz) (W pzB); J 0 0 3 k (N 1 5 4 0 (U l))
lemma pzD: M 2 2 1 0 0 0 2 1 0 0 11:= R (by decide)
lemma pzE: Aug 2 3 5 0 10 0 2:= Z 2 0 0 (W pT) pob
lemma pzF: Aug 5 5 8 3 3 13 9:= let a:=Z 8 0 1 (W pnw) (V pnL); let b:=Y 11 0 1 (U prp) (U a); Z 9 2 1 (W plD) b
lemma pzG: Aug 2 6 8 1 6 5 5:= Z 5 0 1 (W pek) poD
lemma pzH: Aug 2 2 6 0 3 6 1:= Z 1 0 0 (V pk) peD
lemma pzI: Aug 2 4 6 1 12 2 1:= Z 1 0 1 (W pbA) pnx
lemma pzJ: Aug 2 6 6 1 18 2 2:= Z 2 0 1 (W pzH) (V pzI)
lemma pzK: Aug 2 6 8 2 21 3 1:= Z 1 1 1 (W pcf) pzJ
lemma pzL: M 11 10 14 21 33 0 30 1 0 0 0:= let a:=I 14 5 3 pzv pzC; let b:=J 0 0 0 pqP (N 1 0 2 6 pfd); let c:=I 3 0 3 b (N 1 2 0 6 (V pke)); let d:=I 0 0 0 prs (N 1 1 0 9 pM); let e:=K 2 0 0 pzD plw; let f:=K 2 0 0 d e; let g:=J 0 0 0 f (N 1 0 2 9 pzE); let h:=I 10 0 0 g (N 1 2 0 9 prz); let i:=K 7 3 0 c h; let j:=J 0 3 3 i (N 1 0 5 6 (U pzF)); let k:=Z 17 2 4 (W pzK) (V poW); let l:=Z 0 1 6 (W pzG) (V k); let m:=I 19 6 7 j (N 1 5 0 6 (V l)); K 30 8 13 a m
lemma pzM: M 2 1 2 0 0 2 0 1 11 0 0:= Q (by decide)
lemma pzN: M 2 1 2 0 0 2 0 1 11 1 0:= Q (by decide)
lemma pzO: M 3 2 1 0 0 0 3 1 13 0 0:= R (by decide)
lemma pzP: M 3 2 1 0 0 0 3 1 13 0 1:= R (by decide)
lemma pzQ: Aug 4 4 5 2 6 6 2:= Z 2 0 2 (W pfx) (U (W pwF))
lemma pzR: Aug 4 5 5 2 9 2 6:= Z 6 0 2 (W pE) (V pzQ)
lemma pzS: Aug 5 5 6 3 3 9 8:= Z 8 1 2 (W piK) (W pzR)
lemma pzT: M 1 2 3 0 2 1 0 1 16 0 0:= P (by decide)
lemma pzU: M 2 2 1 0 1 0 0 1 17 0 0:= R (by decide)
lemma pzV: M 1 2 2 0 1 1 0 1 17 0 1:= P (by decide)
lemma pzW: M 1 2 2 0 1 1 0 1 18 0 1:= P (by decide)
lemma pzX: Aug 3 3 5 0 5 5 3:= Z 3 0 0 (W pat) (U pfI)
lemma pzY: M 3 1 2 0 1 0 0 1 19 1 1:= Q (by decide)
lemma pzZ: M 6 10 6 6 16 0 22 1 16 0 0:= let a:=I 1 0 0 pzV pzW; let b:=K 0 0 0 pzU a; let c:=I 2 0 0 pzT b; let d:=J 0 0 3 c (N 1 16 2 0 pW); let e:=K 2 3 0 d (N 1 16 0 3 (V pzX)); let f:=J 0 0 0 (N 1 19 0 1 (U (V piY))) pzY; let g:=K 3 0 0 prT f; let h:=J 0 0 0 g (N 1 19 2 0 (U pfe)); let i:=K 9 0 0 h (N 1 19 0 3 (V pqM)); let j:=I 7 3 0 e i; let k:=Z 6 0 2 (W pE) pzR; let l:=Z 11 1 2 (W puA) (W k); J 0 3 3 j (N 1 16 5 0 (U l))
lemma pAa: Aug 1 8 9 0 16 7 0:= matrix_leaf (by decide)
lemma pAb: Aug 1 8 9 0 32 5 0:= matrix_leaf (by decide)
lemma pAc: Aug 1 8 8 0 16 0 6:= matrix_leaf (by decide)
lemma pAd: Aug 1 6 7 0 14 0 4:= matrix_leaf (by decide)
lemma pAe: Aug 6 7 7 14 7 0 0:= let a:=Z 0 0 10 (W pit) (V paV); Z 0 4 10 (W pbh) (W a)
lemma pAf: M 11 10 14 28 26 0 22 1 11 0 0:= let a:=J 2 0 0 pzM pzN; let b:=J 1 0 1 a (N 1 11 2 0 (V pe)); let c:=K 3 0 0 pzO pzP; let d:=J 0 0 0 c (N 1 13 2 0 (U (W pfd))); let e:=I 1 1 0 b d; let f:=K 8 1 2 e (N 1 11 0 2 (U (W pzR))); let g:=J 0 3 3 f (N 1 11 5 0 (U pzS)); let h:=I 10 6 6 g pzZ; let i:=Z 0 0 14 (W pAd) pAe; let j:=Z 4 0 14 (W pwe) (V i); let k:=Z 10 2 14 (W pdV) (W j); let l:=Z 0 0 16 (W pAc) (W k); let m:=Z 16 0 16 (W pAb) (V l); let n:=Z 0 0 16 (W pAa) (V m); let o:=Z 16 0 16 (W pmo) (V n); let p:=Z 16 0 16 (W pmo) o; K 22 12 16 h (N 1 11 0 6 (U (W p)))
lemma pAg: M 2 2 1 0 0 1 0 1 0 0 14:= R (by decide)
lemma pAh: M 1 2 2 0 0 0 0 1 0 0 15:= P (by decide)
lemma pAi: Aug 3 3 5 3 1 5 0:= Z 0 0 3 (W pat) pfE
lemma pAj: M 1 2 2 0 0 0 0 1 0 0 17:= P (by decide)
lemma pAk: M 1 2 2 0 0 0 0 1 0 0 19:= P (by decide)
lemma pAl: M 2 2 4 0 0 0 2 1 0 0 17:= let a:=I 0 0 0 pAj (N 1 1 0 17 pM); let b:=I 0 0 0 pAk (N 1 1 0 19 pM); K 2 0 0 a b
lemma pAm: Aug 1 5 5 1 12 0 1:= matrix_leaf (by decide)
lemma pAn: M 11 10 7 12 17 0 37 1 0 0 14:= let a:=I 0 0 0 pAh (N 1 1 0 15 (V pM)); let b:=K 0 0 0 pAg a; let c:=J 2 0 1 b (N 1 0 2 14 (V pu)); let d:=I 0 1 3 c (N 1 2 0 14 (V pAi)); let e:=J 0 0 0 pAl (N 1 0 2 17 pob); let f:=I 6 0 2 e (N 1 2 0 17 (V pyt)); let g:=K 3 4 2 d f; let h:=Z 5 0 1 (W pdi) (W pyp); let i:=Z 11 1 1 (U (W pAm)) (W h); let j:=Z 3 2 2 (W pnm) (V i); let k:=J 0 6 4 g (N 1 0 5 14 (U j)); let l:=Z 4 0 0 (V ptt) (V ptt); let m:=Z 12 0 0 (W ppE) (V l); let n:=Z 12 0 0 (W ppE) m; let o:=Z 6 0 0 (W pas) pqU; let p:=Y 15 0 0 (U pso) (U o); let q:=Z 15 0 0 (W pso) (V p); let r:=Z 2 0 0 (W n) (W q); let s:=Z 0 2 0 (W psE) r; I 17 10 2 k (N 1 5 0 14 (V s))
lemma pAo: M 2 2 1 0 0 0 2 1 0 0 21:= R (by decide)
lemma pAp: M 2 2 1 0 0 0 2 1 0 0 26:= R (by decide)
lemma pAq: M 1 2 2 0 0 0 0 1 0 0 27:= P (by decide)
lemma pAr: Aug 2 2 6 0 4 5 1:= Z 1 0 0 (V pk) pbn
lemma pAs: Aug 2 6 6 1 6 4 4:= Z 4 0 1 (V pAr) (V pgF)
lemma pAt: Aug 2 6 8 2 7 5 3:= Z 3 1 1 (V pcn) pAs
lemma pAu: M 11 10 8 15 17 0 34 1 0 0 21:= let a:=K 2 0 0 pAo pgW; let b:=J 0 0 0 a (N 1 0 2 21 pfd); let c:=I 3 0 3 b (N 1 2 0 21 (V pke)); let d:=I 0 0 0 psL (N 1 1 0 24 pM); let e:=I 0 0 0 pAq (N 1 1 0 27 pM); let f:=K 2 0 0 pAp e; let g:=K 2 0 0 d f; let h:=J 0 0 0 g (N 1 0 2 24 pzE); let i:=I 10 0 0 h (N 1 2 0 24 prz); let j:=K 7 3 0 c i; let k:=J 0 3 3 j (N 1 0 5 21 (U pzF)); let l:=Z 2 0 2 (W py) (V pnn); let m:=Z 2 0 2 (W py) l; let n:=Z 2 0 2 (W py) m; let o:=Z 15 2 5 (W n) (V psQ); let p:=Z 0 2 7 (W pAt) (V o); I 17 6 9 k (N 1 5 0 21 (V p))
lemma pAv: Aug 1 2 10 0 7 7 0:= matrix_leaf (by decide)
lemma pAw: Aug 2 10 10 5 40 0 2:= let a:=Z 0 0 4 (W pmc) (V pch); let b:=Z 0 0 4 (W pmc) a; Z 2 1 4 (W pkx) (V b)
lemma pAx: Aug 2 3 7 0 5 6 2:= Z 2 0 0 (W pT) pdI
lemma pAy: Aug 2 4 7 1 4 4 3:= Z 3 0 1 (W pcz) ppm
lemma pAz: Aug 2 4 8 1 4 5 3:= Z 3 0 1 (W pcz) pAy
lemma pAA: Aug 1 4 8 0 12 5 0:= matrix_leaf (by decide)
lemma pAB: Aug 4 6 6 3 15 2 5:= Z 5 0 3 (W pD) (V pcM)
lemma pAC: Aug 2 5 6 0 3 6 4:= Z 4 0 0 (V pcT) (V pgJ)
lemma pAD: Aug 2 6 6 0 3 5 6:= Z 6 0 0 (W pek) (V pAC)
lemma pAE: Aug 2 6 7 0 3 6 6:= Z 6 0 0 (W pek) pAD
lemma pAF: Aug 3 6 6 0 16 1 9:= Z 9 0 0 (W pgx) (V ptv)
lemma pAG: Aug 3 6 8 1 21 11 0:= Z 0 1 0 (W pxN) (V pAF)
lemma pAH: Aug 10 11 13 20 0 34 32:= let a:=Z 0 0 1 (W pl) pxi; let b:=Z 0 1 3 (W pjR) (V pfN); let c:=Z 3 1 4 (W pxi) (V b); let d:=Z 0 0 5 (W pAx) (V c); let e:=Z 4 1 5 (W a) (V d); let f:=Z 0 0 6 (W pnb) (V e); let g:=Z 2 2 6 (W pkc) (V f); let h:=Z 3 0 1 (W pcz) pAz; let i:=Z 5 0 3 (W pD) pAB; let j:=Z 1 1 3 (W pAy) (V i); let k:=Z 8 0 4 (W pAA) (V j); let l:=Z 8 0 4 (W pAA) k; let m:=Z 0 1 4 (W h) (V l); let n:=Z 6 0 0 (W pek) pAE; let o:=Z 6 0 0 (W pek) n; let p:=Z 19 1 2 (W pAG) (W pty); let q:=Z 0 0 3 (W o) (V p); let r:=Z 36 5 3 (W m) (W q); let s:=Z 32 4 8 (W ptn) (W r); Z 32 8 12 (W g) (V s)
lemma pAI: M 1 3 3 0 2 1 0 0 0 0 0:= P (by decide)
lemma pAJ: M 2 1 3 0 1 2 0 0 1 0 0:= Q (by decide)
lemma pAK: M 1 2 2 1 0 0 0 0 1 1 1:= P (by decide)
lemma pAL: M 1 2 2 0 1 0 1 0 2 1 1:= P (by decide)
lemma pAM: Aug 2 3 8 0 4 8 2:= Z 2 0 0 (V pl) pdI
lemma pAN: M 3 10 29 14 101 0 0 0 0 0 0:= let a:=I 0 1 0 pAK pAL; let b:=K 1 0 1 (N 0 1 1 0 (W pb)) a; let c:=J 1 0 1 pAJ b; let d:=I 1 0 1 pAI c; let e:=J 2 1 0 d (N 0 0 3 0 (U pgT)); let f:=K 4 1 1 e (N 0 0 0 3 (V por)); let g:=Z 6 1 1 (W pxj) pxz; let h:=J 0 2 2 f (N 0 0 5 0 g); let i:=Z 0 2 0 (W pgw) prK; let j:=K 8 4 2 h (N 0 0 0 7 (V i)); let k:=Z 2 0 0 (W paX) pAM; let l:=Z 4 1 2 (W pkg) plL; let m:=Z 0 1 3 (W pjR) (V l); let n:=Z 5 1 4 (W pmZ) (V m); let o:=Z 0 0 5 (W pAx) (V n); let p:=Z 7 0 5 (W pgv) (V o); let q:=Z 7 0 5 (W pgv) p; let r:=Z 0 0 5 (W k) (V q); let s:=Z 8 1 5 (W pna) (V r); let t:=Z 7 1 6 (W pna) s; let u:=Z 6 1 7 (W pna) t; K 0 6 8 j (N 0 0 0 14 u)
lemma pAO: Aug 10 25 29 117 0 0 0:= let a:=I 5 21 28 pzL pAf; let b:=K 22 12 15 pAn pAu; let c:=Z 2 0 5 (W pAv) pAw; let d:=Z 27 5 20 (W c) pAH; let e:=I 9 27 25 b (N 1 11 0 14 (U d)); let f:=K 0 49 52 a e; (U (combine (by decide) f pAN))
lemma pAP: Aug 2 10 28 7 119 0 2:= Z 2 1 6 (V pkx) ppj
lemma pAQ: Aug 2 10 32 8 136 0 1:= let a:=Z 2 0 7 (W poX) pAP; Z 1 1 7 (V pkx) a
lemma pAR: Aug 2 10 50 9 230 0 0:= let a:=Z 1 0 8 (W poX) pAQ; let b:=Z 0 1 8 (V pkx) a; let c:=Z 0 0 9 (W poX) b; let d:=Z 0 0 9 (W poX) c; let e:=Z 0 0 9 (W poX) d; let f:=Z 0 0 9 (W poX) e; let g:=Z 0 0 9 (W poX) f; let h:=Z 0 0 9 (W poX) g; Z 0 0 9 (W poX) h
lemma pAS: Aug 2 10 52 9 241 0 0:= Z 0 0 9 (W poX) pAR
lemma pAT: Aug 2 10 54 9 252 0 0:= Z 0 0 9 (W poX) pAS
lemma pAU: Aug 2 10 30 0 135 0 11:= let a:=Z 11 0 0 (V poX) ptj; let b:=Z 11 0 0 (V poX) a; let c:=Z 11 0 0 (V poX) b; let d:=Z 11 0 0 (V poX) c; let e:=Z 11 0 0 (V poX) d; let f:=Z 11 0 0 (V poX) e; let g:=Z 11 0 0 (V poX) f; Z 11 0 0 (V poX) g
lemma pAV: Aug 2 10 50 0 225 0 11:= let a:=Z 11 0 0 (V poX) pAU; let b:=Z 11 0 0 (V poX) a; let c:=Z 11 0 0 (V poX) b; let d:=Z 11 0 0 (V poX) c; let e:=Z 11 0 0 (V poX) d; let f:=Z 11 0 0 (V poX) e; let g:=Z 11 0 0 (V poX) f; let h:=Z 11 0 0 (V poX) g; let i:=Z 11 0 0 (V poX) h; Z 11 0 0 (V poX) i
lemma pAW: Aug 1 2 10 1 9 0 0:= matrix_leaf (by decide)
lemma pAX: Aug 2 2 9 1 3 5 1:= Z 1 0 1 (W pb) pmd
lemma pAY: Aug 2 7 8 3 12 5 1:= Z 1 1 2 (V pjL) (V pih)
lemma pAZ: Aug 2 8 8 3 16 1 5:= Z 5 0 3 (W pdm) (V pAY)
lemma pBa: Aug 2 9 10 4 25 6 0:= let a:=Z 5 0 3 (W pdm) pAZ; Z 0 1 3 (W pAX) (V a)
lemma pBb: Aug 2 10 11 5 30 0 5:= let a:=Z 5 1 4 (W pAW) (V pBa); Z 5 0 5 (W pto) a
lemma pBc: Aug 2 10 24 6 90 0 4:= let a:=Z 4 1 5 (W pAW) pBb; let b:=Z 4 0 6 (W pto) a; let c:=Z 4 0 6 (W pto) b; let d:=Z 4 0 6 (W pto) c; let e:=Z 4 0 6 (W pto) d; let f:=Z 4 0 6 (W pto) e; let g:=Z 4 0 6 (W pto) f; let h:=Z 4 0 6 (W pto) g; let i:=Z 4 0 6 (W pto) h; let j:=Z 4 0 6 (W pto) i; let k:=Z 4 0 6 (W pto) j; let l:=Z 4 0 6 (W pto) k; Z 4 0 6 (W pto) l
lemma pBd: Aug 2 10 37 6 155 0 4:= let a:=Z 4 0 6 (W pto) pBc; let b:=Z 4 0 6 (W pto) a; let c:=Z 4 0 6 (W pto) b; let d:=Z 4 0 6 (W pto) c; let e:=Z 4 0 6 (W pto) d; let f:=Z 4 0 6 (W pto) e; let g:=Z 4 0 6 (W pto) f; let h:=Z 4 0 6 (W pto) g; let i:=Z 4 0 6 (W pto) h; let j:=Z 4 0 6 (W pto) i; let k:=Z 4 0 6 (W pto) j; let l:=Z 4 0 6 (W pto) k; Z 4 0 6 (W pto) l
lemma pBe: Aug 2 8 10 1 35 9 0:= Z 0 0 1 (W ppx) (V poG)
lemma pBf: Aug 2 8 8 3 28 1 2:= Z 2 1 2 (W pky) (V pzK)
lemma pBg: Aug 3 6 6 0 18 1 8:= X 18 0 0 pii pvd
lemma pBh: Aug 4 6 6 0 18 1 11:= X 18 0 0 pii pBg
lemma pBi: Aug 5 6 6 0 18 1 14:= X 18 0 0 pii pBh
lemma pBj: Aug 6 6 6 0 1 17 18:= Z 18 0 0 (W pii) (W pBi)
lemma pBk: Aug 8 10 26 19 105 0 17:= let a:=Z 0 1 0 (W pvj) (W pBj); let b:=Z 22 0 1 (W pve) (W a); let c:=Z 27 3 1 (W pBf) (W b); let d:=Z 0 2 4 (U (W pvE)) (W c); let e:=Z 29 1 6 (W pBe) (W d); let f:=Z 27 2 7 (W ppb) e; let g:=Z 26 1 9 (W pBe) f; let h:=Z 24 2 10 (W ppb) g; let i:=Z 23 1 12 (W pBe) h; let j:=Z 21 2 13 (W ppb) i; let k:=Z 20 1 15 (W pBe) j; let l:=Z 18 2 16 (W ppb) k; Z 17 1 18 (W pBe) l
lemma pBl: Aug 8 10 36 27 144 0 9:= let a:=Z 15 2 19 (W ppb) pBk; let b:=Z 14 1 21 (W pBe) a; let c:=Z 12 2 22 (W ppb) b; let d:=Z 11 1 24 (W pBe) c; Z 9 2 25 (W ppb) d
lemma pBm: Aug 2 10 24 5 95 0 5:= let a:=Z 5 0 5 (W pto) pBb; let b:=Z 5 0 5 (W pto) a; let c:=Z 5 0 5 (W pto) b; let d:=Z 5 0 5 (W pto) c; let e:=Z 5 0 5 (W pto) d; let f:=Z 5 0 5 (W pto) e; let g:=Z 5 0 5 (W pto) f; let h:=Z 5 0 5 (W pto) g; let i:=Z 5 0 5 (W pto) h; let j:=Z 5 0 5 (W pto) i; let k:=Z 5 0 5 (W pto) j; let l:=Z 5 0 5 (W pto) k; Z 5 0 5 (W pto) l
lemma pBn: Aug 2 10 37 5 160 0 5:= let a:=Z 5 0 5 (W pto) pBm; let b:=Z 5 0 5 (W pto) a; let c:=Z 5 0 5 (W pto) b; let d:=Z 5 0 5 (W pto) c; let e:=Z 5 0 5 (W pto) d; let f:=Z 5 0 5 (W pto) e; let g:=Z 5 0 5 (W pto) f; let h:=Z 5 0 5 (W pto) g; let i:=Z 5 0 5 (W pto) h; let j:=Z 5 0 5 (W pto) i; let k:=Z 5 0 5 (W pto) j; let l:=Z 5 0 5 (W pto) k; Z 5 0 5 (W pto) l
lemma pBo: Aug 2 10 40 5 175 0 5:= let a:=Z 5 0 5 (W pto) pBn; let b:=Z 5 0 5 (W pto) a; Z 5 0 5 (W pto) b
lemma pBp: Aug 2 10 10 4 30 0 6:= Z 6 0 4 (W pto) (V pBa)
lemma pBq: Aug 2 10 23 4 95 0 6:= let a:=Z 6 0 4 (W pto) pBp; let b:=Z 6 0 4 (W pto) a; let c:=Z 6 0 4 (W pto) b; let d:=Z 6 0 4 (W pto) c; let e:=Z 6 0 4 (W pto) d; let f:=Z 6 0 4 (W pto) e; let g:=Z 6 0 4 (W pto) f; let h:=Z 6 0 4 (W pto) g; let i:=Z 6 0 4 (W pto) h; let j:=Z 6 0 4 (W pto) i; let k:=Z 6 0 4 (W pto) j; let l:=Z 6 0 4 (W pto) k; Z 6 0 4 (W pto) l
lemma pBr: Aug 2 10 30 6 135 0 3:= Z 3 0 6 (W poX) ppk
lemma pBs: Aug 2 10 16 2 70 0 8:= let a:=Z 8 0 2 (W pto) pwt; Z 8 0 2 (W pto) a
lemma pBt: Aug 2 10 22 2 100 0 8:= let a:=Z 8 0 2 (W pto) pBs; let b:=Z 8 0 2 (W pto) a; let c:=Z 8 0 2 (W pto) b; let d:=Z 8 0 2 (W pto) c; let e:=Z 8 0 2 (W pto) d; Z 8 0 2 (W pto) e
lemma pBu: Aug 2 4 8 1 6 4 3:= let a:=Z 3 0 1 (W pj) ppm; Z 3 0 1 (W pcz) a
lemma pBv: Aug 2 4 9 1 6 5 3:= Z 3 0 1 (W pcz) pBu
lemma pBw: Aug 1 4 7 0 7 0 3:= matrix_leaf (by decide)
lemma pBx: Aug 2 4 6 2 8 3 0:= Z 0 0 2 (W pbA) pib
lemma pBy: Aug 4 5 5 4 8 1 3:= Z 3 2 2 (W pib) (W plM)
lemma pBz: Aug 4 5 6 4 8 6 1:= Z 1 0 4 (W pcD) (V pBy)
lemma pBA: Aug 4 10 15 7 54 0 13:= let a:=Z 0 0 2 (W pbA) pBx; let b:=Z 1 0 4 (W pcD) pBz; let c:=Z 7 2 4 (W a) (V b); let d:=Z 1 0 6 (W pBw) (V c); let e:=Z 10 0 6 (W psw) (V d); let f:=Z 10 0 6 (W psw) e; let g:=Z 0 1 6 (W pBv) (V f); let h:=Z 13 0 7 (W psu) (V g); let i:=Z 13 0 7 (W psu) h; let j:=Z 13 0 7 (W psu) i; let k:=Z 13 0 7 (W psu) j; let l:=Z 13 0 7 (W psu) k; Z 13 0 7 (W psu) l
lemma pBB: Aug 2 10 18 7 73 0 1:= let a:=Z 1 0 7 (W pmu) pmH; let b:=Z 1 0 7 (W pmu) a; let c:=Z 1 0 7 (W pmu) b; Z 1 0 7 (W pmu) c
lemma pBC: Aug 2 4 7 0 10 9 0:= Z 0 0 0 (W ped) pdj
lemma pBD: Aug 4 4 6 1 9 9 2:= let a:=Y 6 0 0 (U pbP) (U poe); Z 2 1 0 (U (W pcA)) (W a)
lemma pBE: Aug 4 6 6 1 16 2 9:= Z 9 0 1 (W pht) (V pBD)
lemma pBF: Aug 10 18 18 36 0 44 48:= let a:=Z 2 0 6 (W pmu) pmK; let b:=Z 2 0 6 (W pmu) a; let c:=Z 2 0 6 (W pmu) b; let d:=Z 2 0 6 (W pmu) c; let e:=Z 2 0 6 (W pmu) d; let f:=Z 2 0 6 (W pmu) e; let g:=Z 0 0 0 (W ped) pBC; let h:=Z 1 1 1 (W pgF) (V pBE); let i:=Z 12 0 2 (W g) (V h); let j:=Z 0 1 2 (W puD) (V i); let k:=Z 14 1 3 (W ppl) (V j); let l:=Z 13 1 4 (W ppl) k; let m:=Z 12 1 5 (W ppl) l; let n:=Z 11 1 6 (W ppl) m; let o:=Z 33 3 18 (W ppd) ptz; let p:=Z 46 7 21 (W n) (V o); let q:=Z 42 2 28 (W pBs) (V p); Z 48 6 30 (W f) (V q)
lemma pBG: Aug 10 26 28 75 0 57 41:= let a:=Z 13 0 7 (W psu) pBA; let b:=Z 13 0 7 (W psu) a; let c:=Z 13 0 7 (W psu) b; let d:=Z 13 0 7 (W psu) c; let e:=Z 13 0 7 (W psu) d; let f:=Z 13 0 7 (W psu) e; let g:=Z 13 0 7 (W psu) f; let h:=Z 13 0 7 (W psu) g; let i:=Z 13 0 7 (W psu) h; let j:=Z 13 0 7 (W psu) i; let k:=Z 13 0 7 (W psu) j; let l:=Z 1 0 7 (W pmu) pBB; let m:=Z 1 0 7 (W pmu) l; let n:=Z 37 7 36 (W pBB) (V pBF); let o:=Z 42 7 43 (W m) (V n); let p:=Z 35 3 50 (W pxb) (V o); let q:=Z 47 2 53 (W pBt) (V p); let r:=Z 40 3 55 (W pxd) (V q); let s:=Z 49 5 58 (W ppt) (V r); let t:=Z 44 5 63 (W ppt) s; Z 41 7 68 (W k) (V t)
lemma pBH: Aug 10 32 34 104 0 57 40:= let a:=Z 3 0 6 (W poX) pBr; let b:=Z 8 0 2 (W pto) pBt; let c:=Z 8 0 2 (W pto) b; let d:=Z 8 0 2 (W pto) c; let e:=Z 8 0 2 (W pto) d; let f:=Z 8 0 2 (W pto) e; let g:=Z 8 0 2 (W pto) f; let h:=Z 55 2 75 (W g) (V pBG); let i:=Z 42 7 77 (W pAP) (V h); let j:=Z 51 6 84 (W pBr) (V i); let k:=Z 45 0 90 (W pAU) (V j); let l:=Z 56 6 90 (W a) (V k); Z 40 8 96 (W pAQ) (V l)
lemma pBI: Aug 10 40 40 155 0 25 34:= let a:=Z 7 2 27 (W ppb) pBl; let b:=Z 5 2 29 (W ppb) a; let c:=Z 6 0 4 (W pto) pBq; let d:=Z 6 0 4 (W pto) c; let e:=Z 6 0 4 (W pto) d; let f:=Z 6 0 4 (W pto) e; let g:=Z 6 0 4 (W pto) f; let h:=Z 6 0 4 (W pto) g; let i:=Z 6 0 4 (W pto) h; let j:=Z 6 0 4 (W pto) i; let k:=Z 6 0 4 (W pto) j; let l:=Z 36 4 104 (W k) pBH; let m:=Z 28 8 108 (W pAQ) l; let n:=Z 20 8 116 (W pAQ) m; Z 34 31 124 (W b) (V n)
lemma pBJ: Aug 10 48 50 216 0 23 0:= let a:=Z 4 0 6 (W pto) pBd; let b:=Z 4 0 6 (W pto) a; let c:=Z 4 0 6 (W pto) b; let d:=Z 4 0 6 (W pto) c; let e:=Z 4 0 6 (W pto) d; let f:=Z 4 0 6 (W pto) e; let g:=Z 4 0 6 (W pto) f; let h:=Z 4 0 6 (W pto) g; let i:=Z 4 0 6 (W pto) h; let j:=Z 4 0 6 (W pto) i; let k:=Z 4 0 6 (W pto) j; let l:=Z 8 1 27 (W pBe) pBl; let m:=Z 6 2 28 (W ppb) l; let n:=Z 5 1 30 (W pBe) m; let o:=Z 3 2 31 (W ppb) n; let p:=Z 2 1 33 (W pBe) o; let q:=Z 1 1 34 (W pBe) p; let r:=Z 20 5 155 (W pBo) (V pBI); let s:=Z 15 5 160 (W pBo) r; let t:=Z 10 5 165 (W pBo) s; let u:=Z 5 5 170 (W pBo) t; let v:=Z 19 35 175 (W q) (V u); Z 0 6 210 (W k) (V v)
lemma pBK: Aug 10 54 58 261 0 0 0:= let a:=Z 11 0 0 (V poX) pAV; let b:=Z 14 9 216 (W pAR) (V pBJ); let c:=Z 0 0 225 (W pAV) (V b); let d:=Z 16 9 225 (W pAS) (V c); let e:=Z 0 0 234 (W a) (V d); let f:=Z 18 9 234 (W pAT) (V e); let g:=Z 9 9 243 (W pAT) f; Z 0 9 252 (W pAT) g
lemma pBL: Aug 5 6 7 3 0 13 12:= Z 12 3 0 (W pzc) (W pnC)
lemma pBM: Aug 4 5 7 2 14 0 8:= Z 8 2 0 (W pnR) (V pnB)
lemma pBN: Aug 5 7 13 5 3 26 11:= let a:=Z 14 0 2 (W puR) (W pBM); Z 11 3 2 (V pBL) a
lemma pBO: Aug 2 5 7 1 15 0 4:= Z 4 1 0 (V pqs) (V pee)
lemma pBP: Aug 4 5 7 1 15 2 8:= X 15 0 1 psn pBO
lemma pBQ: Aug 3 5 5 0 15 0 6:= Z 6 0 0 (W pnU) (W pqM)
lemma pBR: Aug 4 5 10 0 25 0 10:= Z 10 0 0 (V pnB) pnC
lemma pBS: Aug 5 7 8 3 2 16 13:= Z 13 1 2 (W pBP) (W pBM)
lemma pBT: Aug 5 14 14 7 7 25 27:= let a:=Z 15 1 0 (W pBP) puT; let b:=Z 10 3 3 (V pBL) pBS; Z 27 1 6 (V a) (V b)
lemma pBU: Aug 5 6 7 0 3 15 15:= let a:=Z 5 0 0 (W pfM) (V pnJ); Z 15 0 0 (W a) (W pnC)
lemma pBV: Aug 4 5 7 0 15 2 10:= Z 10 0 0 (W pnJ) (V pnB)
lemma pBW: Aug 5 7 8 4 3 15 11:= Z 11 0 4 (W pBV) (W pyI)
lemma pBX: Aug 4 5 8 1 19 1 8:= X 19 0 1 puO puC
lemma pBY: Aug 5 8 8 1 1 18 19:= Z 19 0 1 (W pow) (W pBX)
lemma pBZ: Aug 5 14 15 8 8 26 26:= let a:=Z 11 0 4 (V pBU) pBW; let b:=Z 13 0 2 (W pso) (W pnG); let c:=Z 11 1 2 (W puA) (V b); let d:=Z 15 3 1 (V c) (V pBY); Z 26 4 4 (V a) (V d)
lemma pCa: Aug 3 3 4 0 0 4 6:= Z 6 0 0 (W pfd) (W pfd)
lemma pCb: Aug 4 5 7 1 13 5 7:= let a:=Z 5 0 1 (W poe) (W pnp); Z 7 0 1 (W psV) (V a)
lemma pCc: Aug 5 15 27 16 36 48 15:= let a:=Z 3 0 1 (W pot) (V pxL); let b:=Z 14 1 1 (W a) (W pvs); let c:=Z 5 0 1 (W pqM) (V pyp); let d:=Z 5 0 1 (W pqj) (W pog); let e:=Z 13 1 1 (W c) (W d); let f:=Z 8 2 2 (V b) (V e); let g:=Z 14 2 3 (V pnH) (V pBS); let h:=Z 22 4 5 (V f) (V g); let i:=Z 5 1 2 (W poo) (V pzQ); let j:=Z 12 0 3 (W pBV) (W i); let k:=Z 12 0 3 (V pBU) j; let l:=Z 17 1 1 (W pvt) (W pvt); let m:=Z 12 1 1 (W pCb) (W pCb); let n:=Z 12 2 2 (V l) (V m); let o:=Z 26 3 4 (V k) (V n); Z 15 9 7 (V h) (V o)
lemma pCd: Aug 1 3 4 0 1 0 3:= matrix_leaf (by decide)
lemma pCe: Aug 3 4 5 0 8 8 1:= Z 1 0 0 (W pCd) (V pgd)
lemma pCf: Aug 5 8 8 2 2 16 18:= Z 18 1 1 (W pBX) (W pBX)
lemma pCg: Aug 5 15 28 22 15 47 11:= let a:=X 10 0 0 plK psl; let b:=Z 10 0 0 (W a) (W prM); let c:=Z 16 1 0 (W puB) (V b); let d:=Z 11 1 2 (V c) (V prB); let e:=Z 16 2 1 (V pnH) (V pBY); let f:=Z 29 3 3 (V d) (V e); let g:=Z 6 5 4 (V ptT) pBW; let h:=Z 2 2 1 (W pv) (V pkS); let i:=Z 6 0 3 (W pnD) (V h); let j:=X 0 1 3 poR (V i); let k:=Z 9 1 4 (W puA) j; let l:=Z 11 5 2 (V k) (V pCf); let m:=Z 18 9 7 (V g) (V l); Z 11 6 16 (V f) (V m)
lemma pCh: Aug 5 30 55 67 75 66 0:= let a:=Z 12 2 2 (W pBM) (W pBM); let b:=Z 16 0 4 (V psZ) (V a); let c:=Z 22 5 4 (V pBN) (V b); let d:=Y 14 1 1 (U pBO) (U pBP); let e:=Z 11 2 3 (V d) pBS; let f:=Y 19 0 1 (U puO) (U pBX); let g:=Z 18 1 1 (V f) pBY; let h:=Z 26 5 2 (V e) (V g); let i:=Z 20 9 7 (V c) (V h); let j:=Z 32 16 16 (V i) (V pCc); let k:=Z 14 2 0 (W pBM) puT; let l:=Z 7 0 1 (W pCe) (W poo); let m:=Z 14 0 1 (W pnC) (W l); let n:=Z 15 1 2 (V m) (V pCf); let o:=Z 30 2 3 (V k) (V n); let p:=Z 21 5 8 (V o) (V pBZ); let q:=Z 34 13 22 (V p) (V pCg); Z 0 32 35 (V j) (V q)
lemma pCi: Aug 5 55 59 133 133 0 0:= let a:=Z 21 5 5 (V pBN) (V pBN); let b:=Z 15 10 7 (V a) (V pBT); let c:=Z 11 2 2 (W pnG) (W pnG); let d:=Z 14 1 1 (W pBP) (W pBP); let e:=Z 12 4 2 (V c) (V d); let f:=Z 20 5 6 (V pBN) (V e); let g:=Z 15 11 8 (V f) (V pBZ); let h:=Z 29 17 19 (V b) (V g); let i:=Z 18 7 7 (V pBT) (V pBT); let j:=Z 18 8 8 (V pBZ) (V pBZ); let k:=Z 38 14 16 (V i) (V j); let l:=Z 0 36 30 (V h) (V k); Z 0 66 67 (V l) (V pCh)
lemma pCj: Aug 10 55 59 266 0 0 0:= X 0 133 133 pCi pCi
lemma pCk: Aug 5 5 8 6 6 6 6:= Z 6 3 3 (W pyg) (W pyg)
lemma pCl: Aug 5 8 10 12 12 12 0:= Z 0 6 6 (V pCk) (V pCk)
lemma pCm: Aug 8 10 10 24 24 0 0:= Z 0 12 12 (W pCl) (W pCl)
lemma pCn: Aug 10 10 16 48 0 0 0:= Z 0 24 24 (W pCm) (W pCm)
lemma pCo: Aug 3 4 5 2 3 4 3:= Z 3 0 2 (W pad) (V plH)
lemma pCp: Aug 3 3 4 0 4 4 3:= Z 3 0 0 (W pac) (W pac)
lemma pCq: Aug 5 5 6 4 2 12 4:= Z 4 2 2 (W pxk) (W pxk)
lemma pCr: Aug 5 11 17 26 26 0 0:= let a:=Z 3 0 0 (V peW) (V pon); let b:=Z 1 0 1 (W a) (W pnh); let c:=Z 6 0 1 (W psk) (W b); let d:=Z 7 1 4 (W c) (U (W pBy)); let e:=Z 3 2 2 (W plM) (W plM); let f:=Z 7 3 4 (W pcM) (W e); let g:=Z 0 5 7 (V d) (V f); let h:=Z 0 0 0 (W pli) (V pqn); let i:=Z 4 0 0 (W pbO) (V pCp); let j:=Z 8 0 0 (W h) (W i); let k:=Z 5 0 5 (W j) (U plN); let l:=Z 1 2 3 (W pdM) (W pji); let m:=Z 7 5 4 (W l) (V pCq); let n:=Z 0 5 9 (W k) (V m); Z 0 12 14 (V g) (V n)
lemma pCs: Aug 10 11 17 52 0 0 0:= X 0 26 26 pCr pCr
lemma pCt: Aug 3 4 6 2 10 2 2:= Z 2 1 1 (W pgK) (W pgK)
lemma pCu: Aug 4 6 6 3 6 4 9:= Z 9 1 2 (W pyU) (W pCt)
lemma pCv: Aug 2 3 6 1 6 3 1:= Z 1 0 1 pac pfy
lemma pCw: Aug 3 4 6 0 8 12 0:= Z 0 0 0 (W pCa) (W pCa)
lemma pCx: Aug 4 6 6 4 13 2 4:= let a:=Z 2 1 3 (V pgK) (V pfE); Z 4 0 4 (W pCw) (W a)
lemma pCy: Aug 6 6 6 6 3 6 11:= Z 11 2 4 (W psO) (W pCx)
lemma pCz: Aug 3 5 6 1 13 3 4:= Z 4 0 1 (V pzX) (W pxn)
lemma pCA: Aug 3 3 5 1 3 4 3:= Z 3 1 0 (W pfy) pdE
lemma pCB: Aug 3 3 5 2 2 7 0:= Z 0 2 0 (W pak) (V pcI)
lemma pCC: Aug 3 5 6 3 11 3 1:= Z 1 1 2 (W pCA) (W pCB)
lemma pCD: Aug 3 3 5 2 3 3 2:= Z 2 1 1 (W pfy) pxU
lemma pCE: Aug 3 5 6 3 11 2 2:= Z 2 1 2 (W pxn) (V pCD)
lemma pCF: Aug 6 10 12 19 38 0 0:= let a:=Z 0 3 6 (W pCu) (W pCy); let b:=Z 10 1 3 (W pCz) (W pCC); let c:=Z 8 3 3 (W pCE) (W pCE); let d:=Z 0 4 6 (W b) (W c); Z 0 9 10 (W a) (W d)
lemma pCG: Aug 10 12 18 57 0 0 0:= let a:=Z 19 19 19 (W pCF) (W pCF); Z 0 19 38 (W pCF) a
lemma pCH: Aug 4 5 7 2 15 2 6:= Z 6 1 1 (W poo) (W pkT)
lemma pCI: Aug 5 7 8 4 4 12 13:= Z 13 2 2 (W pCH) (W pCH)
lemma pCJ: Aug 7 8 10 8 24 26 0:= Z 0 4 4 (W pCI) (W pCI)
lemma pCK: Aug 5 5 5 0 3 7 15:= Z 15 0 0 (W pxA) (W pyP)
lemma pCL: Aug 7 9 10 9 27 25 0:= let a:=Z 5 1 1 (W plI) (W poj); let b:=Z 5 2 0 (W pix) (V pCK); let c:=Z 16 2 2 (W a) (V b); let d:=Z 7 2 1 (W pnR) (V pkT); let e:=Z 10 2 0 (W plD) prA; let f:=Z 9 3 2 (W d) (V e); Z 0 4 5 (W c) (W f)
lemma pCM: Aug 10 14 17 34 0 34 34:= let a:=Z 16 8 8 (W pCJ) (W pCJ); let b:=Z 18 9 9 (W pCL) (W pCL); Z 34 16 18 (W a) (W b)
lemma pCN: Aug 10 17 28 68 0 68 0:= Z 0 34 34 (V pCM) (V pCM)
lemma pCO: Aug 10 28 34 136 0 0 0:= Z 0 68 68 (V pCN) (V pCN)
lemma pCP: M 1 3 3 0 1 0 0 1 0 0 0:= P (by decide)
lemma pCQ: M 2 1 3 0 1 2 0 1 1 0 0:= Q (by decide)
lemma pCR: M 2 2 1 0 0 0 2 1 1 1 1:= R (by decide)
lemma pCS: M 3 3 3 0 1 2 2 1 0 0 0:= let a:=K 2 0 0 pCR (N 1 1 1 2 (W pb)); let b:=K 2 0 0 (N 1 1 1 0 (W pb)) a; let c:=J 2 0 0 pCQ b; I 1 0 0 pCP c
lemma pCT: M 1 2 3 0 2 0 0 1 0 3 0:= P (by decide)
lemma pCU: M 1 2 2 0 0 0 0 1 0 0 3:= P (by decide)
lemma pCV: M 1 2 3 0 0 0 0 1 0 0 5:= P (by decide)
lemma pCW: Aug 1 3 3 0 9 0 0:= matrix_leaf (by decide)
lemma pCX: M 1 2 4 0 4 0 0 1 0 5 0:= P (by decide)
lemma pCY: M 1 3 2 0 0 0 0 1 0 7 0:= P (by decide)
lemma pCZ: M 3 10 8 2 29 0 10 1 0 0 0:= let a:=I 1 0 1 pCT (N 1 1 3 0 pe); let b:=J 1 0 1 pCS a; let c:=I 0 0 0 pCU (N 1 1 0 3 pfu); let d:=I 0 0 0 pCV (N 1 1 0 5 pqd); let e:=K 4 0 0 c d; let f:=Z 9 0 0 (W pCW) (W pqL); let g:=Z 0 0 0 (W pfc) (V f); let h:=Z 0 0 0 (W pfc) g; let i:=J 0 0 0 e (N 1 0 2 3 (U h)); let j:=K 3 1 0 b i; let k:=I 3 0 1 pCX (N 1 1 5 0 (U pqa)); let l:=I 0 0 0 pCY (N 1 1 7 0 (V pfv)); let m:=K 6 0 0 l (N 1 0 7 2 (W pcH)); let n:=J 0 1 0 k m; let o:=K 7 1 0 n (N 1 0 5 4 (V pCe)); J 0 1 1 j o
lemma pDa: M 1 2 4 0 2 2 0 1 3 0 0:= P (by decide)
lemma pDb: M 3 2 1 0 0 0 3 1 4 0 0:= R (by decide)
lemma pDc: M 3 2 1 0 0 0 3 1 4 0 1:= R (by decide)
lemma pDd: M 4 2 4 0 2 2 3 1 3 0 0:= let a:=K 3 0 0 pDb pDc; let b:=K 3 0 0 a (N 1 4 0 2 (U (V peW))); I 2 0 0 pDa b
lemma pDe: Aug 3 4 4 0 4 2 7:= Z 7 0 0 (W peO) (W peO)
lemma pDf: Aug 3 4 5 1 4 2 6:= Z 6 1 0 (W pkg) pDe
lemma pDg: Aug 3 5 5 1 8 2 6:= Y 2 0 1 (U png) pDf
lemma pDh: M 2 2 1 0 0 0 2 1 0 0 14:= R (by decide)
lemma pDi: Aug 1 6 9 0 6 8 0:= matrix_leaf (by decide)
lemma pDj: Aug 1 6 9 0 30 4 0:= matrix_leaf (by decide)
lemma pDk: M 11 10 9 11 26 0 42 1 0 0 8:= let a:=J 0 0 0 pfs (N 1 0 2 8 phd); let b:=I 3 0 3 a (N 1 2 0 8 (V pji)); let c:=I 0 0 0 pAh (N 1 1 0 15 pM); let d:=K 2 0 0 pDh c; let e:=K 2 0 0 plw d; let f:=J 0 0 0 e (N 1 0 2 12 pzE); let g:=I 10 0 0 f (N 1 2 0 12 pqk); let h:=K 9 3 0 b g; let i:=Y 15 1 0 (U pBO) (U puR); let j:=Z 9 1 1 (W pef) i; let k:=J 0 3 2 h (N 1 0 5 8 (U j)); let l:=Z 24 0 6 (W pDj) (V ppR); let m:=Z 0 0 6 (W pDi) (V l); I 26 5 6 k (N 1 5 0 8 (V m))
lemma pDl: M 2 1 2 0 1 0 0 1 11 1 1:= Q (by decide)
lemma pDm: M 2 2 3 0 1 0 2 1 11 0 0:= let a:=J 0 0 0 (N 1 11 0 1 (U pM)) pDl; K 2 0 0 pfW a
lemma pDn: M 1 2 3 0 2 1 0 1 13 0 0:= P (by decide)
lemma pDo: M 2 2 1 0 1 0 0 1 14 0 0:= R (by decide)
lemma pDp: M 1 2 2 0 1 1 0 1 14 0 1:= P (by decide)
lemma pDq: M 1 2 2 0 1 1 0 1 15 0 1:= P (by decide)
lemma pDr: Aug 4 5 5 0 15 3 5:= X 15 0 0 prj pyR
lemma pDs: Aug 1 5 5 1 16 0 0:= matrix_leaf (by decide)
lemma pDt: Aug 3 4 5 0 3 9 3:= Z 3 0 0 (W pcF) (V pcJ)
lemma pDu: Aug 3 5 5 0 5 3 9:= Z 9 0 0 (W pdK) (V pDt)
lemma pDv: M 5 10 8 6 24 0 18 1 11 0 0:= let a:=J 0 0 0 pDm (N 1 11 2 0 pfd); let b:=I 1 0 0 pDp pDq; let c:=K 0 0 0 pDo b; let d:=I 2 0 0 pDn c; let e:=J 0 0 3 d (N 1 13 2 0 (U (V pW))); let f:=I 4 0 3 a e; let g:=K 4 3 0 f (N 1 11 0 3 (U (V pCK))); let h:=X 5 0 0 pjE pDu; let i:=Y 5 0 0 (U pjE) (U h); let j:=Z 16 1 0 (W pDs) i; let k:=Z 15 1 1 (W pDs) j; let l:=Z 14 1 2 (W pDs) k; J 0 3 3 g (N 1 11 5 0 (U l))
lemma pDw: M 3 2 1 0 0 0 3 1 16 0 0:= R (by decide)
lemma pDx: M 3 2 1 0 0 0 3 1 16 0 1:= R (by decide)
lemma pDy: M 1 2 4 0 2 2 0 1 19 0 0:= P (by decide)
lemma pDz: M 2 2 1 0 0 0 2 1 20 0 0:= R (by decide)
lemma pDA: M 2 2 1 0 0 0 2 1 20 0 1:= R (by decide)
lemma pDB: Aug 4 5 6 2 15 2 4:= Z 4 1 1 (W pbG) (W pxM)
lemma pDC: M 6 10 8 8 22 0 20 1 16 0 0:= let a:=K 3 0 0 pDw pDx; let b:=K 1 0 2 a (N 1 16 0 2 (U (V pU))); let c:=J 0 2 0 b (N 1 16 2 0 pdL); let d:=K 2 0 0 pDz pDA; let e:=K 2 0 0 d (N 1 20 0 2 (U pN)); let f:=I 2 0 0 pDy e; let g:=J 2 0 0 f (N 1 19 2 0 pdL); let h:=I 2 2 0 c g; let i:=K 13 2 2 h (N 1 16 0 4 (U (W pDB))); let j:=Z 8 1 2 (W pef) (W pnS); let k:=Z 12 0 3 (W paQ) (V j); let l:=Z 7 1 3 (W peg) (V k); J 0 4 4 i (N 1 16 5 0 (U l))
lemma pDD: Aug 1 7 8 0 7 7 0:= matrix_leaf (by decide)
lemma pDE: M 22 10 17 46 22 0 59 1 0 0 0:= let a:=J 1 0 1 pDd (N 1 3 2 0 (U pkS)); let b:=K 7 1 1 a (N 1 3 0 4 (V pnL)); let c:=I 2 0 0 prb prg; let d:=J 0 0 0 c (N 1 7 2 0 (U pnA)); let e:=K 9 0 1 d (N 1 7 0 4 (V pkT)); let f:=I 13 2 1 b e; let g:=Z 8 1 0 (W pDg) (V pxD); let h:=Z 19 2 1 (W puq) (V g); let i:=J 0 3 3 f (N 1 3 5 0 (U h)); let j:=I 23 2 6 pCZ i; let k:=K 34 8 11 j pDk; let l:=I 16 6 8 pDv pDC; let m:=Z 0 0 2 (W poY) (V pdV); let n:=Z 6 0 2 (W pkm) (V m); let o:=Z 0 0 7 (W pDD) (V phD); let p:=Z 21 0 7 (W pwB) (V o); let q:=Z 29 2 7 (W n) (W p); let r:=Z 0 0 9 (W pwx) (U (W q)); let s:=Z 25 4 9 (W ptm) (W r); let t:=K 25 14 13 l (N 1 11 0 8 (U (W s))); I 22 19 27 k t
lemma pDF: M 1 2 2 0 0 0 0 1 0 0 21:= P (by decide)
lemma pDG: M 1 2 2 0 0 0 0 1 0 0 23:= P (by decide)
lemma pDH: Aug 4 6 8 3 17 2 8:= Z 8 1 2 (W phQ) phU
lemma pDI: Aug 2 4 6 0 9 6 1:= Z 1 0 0 (W pcS) (V pbP)
lemma pDJ: Aug 4 4 6 1 8 13 0:= Z 0 1 0 (W phS) (W peQ)
lemma pDK: M 10 10 8 12 16 0 39 1 0 0 17:= let a:=J 0 0 0 pAl (N 1 0 2 17 (U pli)); let b:=I 4 0 0 a (N 1 2 0 17 pqh); let c:=I 0 0 0 pDF (N 1 1 0 21 pM); let d:=I 0 0 0 pDG (N 1 1 0 23 pM); let e:=K 2 0 0 c d; let f:=J 0 0 0 e (N 1 0 2 21 (U pli)); let g:=I 2 0 2 f (N 1 2 0 21 paC); let h:=K 6 0 2 b g; let i:=J 0 2 3 h (N 1 0 4 17 pDH); let j:=Z 2 0 1 (W pdf) (V pzI); let k:=Z 1 1 1 (W pcf) j; let l:=Z 8 0 1 (W pDI) (W pDJ); let m:=Z 17 2 1 (W pzz) (W l); let n:=Z 0 1 3 (W poR) (W m); let o:=Z 20 2 4 (W k) (V n); let p:=Z 0 1 6 (W pzG) (V o); I 16 5 7 i (N 1 4 0 17 (V p))
lemma pDL: M 2 4 1 1 0 0 1 1 0 0 25:= R (by decide)
lemma pDM: M 1 2 2 0 0 0 0 1 0 0 28:= P (by decide)
lemma pDN: M 1 2 2 0 0 0 0 1 0 0 30:= P (by decide)
lemma pDO: M 2 2 1 0 0 0 2 1 0 0 32:= R (by decide)
lemma pDP: M 1 2 2 0 0 0 0 1 0 0 33:= P (by decide)
lemma pDQ: M 2 10 10 3 40 0 4 1 0 0 25:= let a:=I 0 0 0 psS (N 1 1 0 26 pM); let b:=I 0 0 0 pDM (N 1 1 0 28 pM); let c:=K 2 0 0 a b; let d:=J 0 0 0 c (N 1 0 2 26 (U pfw)); let e:=K 1 1 0 pDL d; let f:=I 0 0 0 pDN (N 1 1 0 30 (V pM)); let g:=J 2 0 0 f (N 1 0 2 30 pN); let h:=I 0 0 0 pDP (N 1 1 0 33 pM); let i:=K 2 0 0 pDO h; let j:=J 0 0 0 i (N 1 0 2 32 (U pfv)); let k:=K 2 0 0 g j; let l:=K 1 1 0 e k; let m:=Z 3 1 1 (V pcd) pew; let n:=Z 3 0 2 (W pck) m; J 0 1 2 l (N 1 0 4 25 n)
lemma pDR: Aug 2 4 5 0 13 1 2:= Z 2 0 0 (W pbA) peP
lemma pDS: Aug 2 5 6 0 17 4 1:= Z 1 0 0 (W pcT) (V pDR)
lemma pDT: Aug 2 6 6 0 21 1 4:= Z 4 0 0 (W py) (V pDS)
lemma pDU: Aug 2 8 8 0 36 1 6:= let a:=Z 4 0 0 (W py) pDT; let b:=Z 1 0 0 (W poF) (V a); Z 6 0 0 (W pbT) (V b)
lemma pDV: Aug 2 8 8 0 36 0 7:= let a:=Z 0 0 0 (W pdd) phv; Z 7 0 0 (W pcR) (V a)
lemma pDW: Aug 2 10 12 6 48 0 1:= Z 1 1 5 (W pkx) pAw
lemma pDX: Aug 2 6 8 1 19 6 1:= Z 1 0 1 (W pea) pmf
lemma pDY: Aug 2 8 8 2 24 1 5:= Z 5 1 1 (V pce) (V pDX)
lemma pDZ: M 22 10 18 59 12 0 46 1 0 0 17:= let a:=Z 0 0 0 (W ptf) pwz; let b:=X 36 0 0 pDV pDU; let c:=X 36 0 0 pDV b; let d:=Z 36 0 0 (W pDU) (W c); let e:=Z 0 2 0 (W psF) (W d); let f:=Z 42 0 2 (W a) (V e); let g:=I 38 3 2 pDQ (N 1 2 0 25 f); let h:=K 34 12 5 pDK g; let i:=Z 0 1 2 (W psp) (V pDY); let j:=Z 5 1 3 (V pkx) (V i); let k:=Z 25 5 15 (W pAw) (W ptd); let l:=Z 15 4 20 (W j) (V k); let m:=Z 27 3 24 (W ppd) (V l); let n:=Z 21 6 27 (W pDW) m; let o:=Z 18 3 33 (W ppd) n; let p:=Z 12 6 36 (W pDW) o; I 12 17 42 h (N 1 10 0 17 (U p))
lemma pEa: M 1 3 4 0 4 0 1 0 0 0 0:= P (by decide)
lemma pEb: M 2 1 2 0 0 2 0 0 1 0 0:= Q (by decide)
lemma pEc: M 2 1 2 0 0 2 0 0 1 1 0:= Q (by decide)
lemma pEd: M 2 2 1 0 0 0 2 0 3 0 0:= R (by decide)
lemma pEe: M 2 2 1 0 0 0 2 0 3 0 1:= R (by decide)
lemma pEf: M 2 2 1 0 0 0 2 0 5 0 0:= R (by decide)
lemma pEg: M 2 2 1 0 0 0 2 0 5 0 1:= R (by decide)
lemma pEh: M 7 5 8 4 15 3 9 0 0 0 0:= let a:=J 2 0 0 pEc (N 0 1 2 0 (U (V pb))); let b:=J 2 0 0 pEb a; let c:=K 0 0 0 b (N 0 1 0 2 (W peW)); let d:=I 4 0 0 pEa c; let e:=J 2 0 2 d (N 0 0 3 0 (U pf)); let f:=K 2 0 0 pEd pEe; let g:=K 2 0 0 f (N 0 3 0 2 (U pN)); let h:=K 2 0 0 pEf pEg; let i:=K 2 0 0 h (N 0 5 0 2 (U pN)); let j:=I 2 0 0 g i; let k:=J 0 0 0 j (N 0 3 2 0 (U pnA)); let l:=I 6 2 0 e k; let m:=Z 9 2 0 (W poq) pnX; K 9 2 2 l (N 0 0 0 4 (U (W m)))
lemma pEi: Aug 2 5 5 1 15 0 2:= Z 2 0 1 (W pde) (V pne)
lemma pEj: Aug 4 5 5 2 14 1 3:= X 14 1 1 pEi plz
lemma pEk: Aug 1 7 9 0 9 0 6:= matrix_leaf (by decide)
lemma pEl: Aug 2 7 8 2 7 4 5:= let a:=Z 5 0 2 (W psC) (V pjt); Z 5 0 2 (W psC) a
lemma pEm: Aug 1 5 6 0 5 5 0:= matrix_leaf (by decide)
lemma pEn: Aug 4 4 4 0 3 4 9:= Y 4 0 0 (U pfx) (U pjn)
lemma pEo: Aug 4 4 5 0 3 12 4:= Z 4 0 0 (W pfx) (V pEn)
lemma pEp: Aug 4 5 6 1 15 7 2:= Z 2 1 0 (W pgE) (W pEo)
lemma pEq: Aug 5 6 6 3 9 2 13:= Z 13 2 1 (W plE) (W pEp)
lemma pEr: Aug 7 9 9 9 27 0 19:= let a:=Z 2 0 3 (W pEm) (V pEq); let b:=Z 10 4 3 (W pkQ) (W a); let c:=Z 14 0 7 (W pvC) (W b); let d:=Z 14 0 7 (W pvC) c; let e:=Z 0 2 7 (W pEl) (W d); Z 19 0 9 (W pwB) (V e)
lemma pEs: Aug 1 2 7 0 2 6 0:= matrix_leaf (by decide)
lemma pEt: Aug 2 7 10 2 32 6 0:= let a:=Z 0 0 2 (W pEs) pdU; Z 0 0 2 (W pEs) a
lemma pEu: M 7 10 35 34 105 0 0 0 0 0 0:= let a:=Z 5 0 0 (W plt) (V pcG); let b:=Z 5 0 0 (W peb) a; let c:=Z 13 1 2 (W pEi) (W pEj); let d:=Z 5 0 3 (W b) (V c); let e:=Z 18 0 3 (W pro) (V d); let f:=Z 18 0 3 (W pro) e; let g:=J 0 4 3 pEh (N 0 0 5 0 (U f)); let h:=K 18 7 9 g (N 0 0 0 8 (V pCL)); let i:=Z 24 2 8 (W pEt) (V pCJ); let j:=Z 22 2 10 (W pEt) i; let k:=Z 20 2 12 (W pEt) j; let l:=Z 18 2 14 (W pEt) k; let m:=Z 16 2 16 (W pEt) l; K 0 16 18 h (N 0 0 0 17 m)
lemma pEv: Aug 10 29 35 141 0 0 0:= let a:=K 0 46 59 pDE pDZ; (U (combine (by decide) a pEu))
lemma pEw: Aug 5 5 6 5 1 3 10:= let a:=Z 8 0 0 (V pyQ) (V pyQ); let b:=Z 1 2 2 (W pv) (V plH); let c:=Z 2 1 4 (W phe) (V b); X 1 0 5 a c
lemma pEx: Aug 2 2 5 2 1 2 0:= Z 0 1 1 pd pe
lemma pEy: Aug 9 10 10 25 25 0 0:= let a:=Z 4 2 1 (W pib) (W plI); let b:=Z 5 0 0 (V pcj) (V pyO); let c:=X 5 0 0 b pDu; let d:=Z 11 3 0 (W a) c; let e:=Z 10 0 5 (W pBQ) (U pEw); let f:=Z 0 3 5 (W d) (W e); let g:=Z 1 3 5 (W plu) pns; let h:=Z 3 4 5 (W plF) plP; let i:=Z 0 8 9 (V g) (V h); Z 0 8 17 (W f) (W i)
lemma pEz: Aug 10 10 18 50 0 0 0:= Z 0 25 25 (W pEy) (W pEy)
lemma pEA: Aug 3 5 5 2 11 1 3:= Z 3 1 1 (W pyb) (W pxn)
lemma pEB: Aug 3 4 5 1 3 4 5:= Z 5 0 1 (W phd) (V pgK)
lemma pEC: Aug 4 5 6 1 16 5 3:= let a:=Z 6 0 0 (V pfv) (V pfv); let b:=Z 0 0 0 (W a) (W pCa); Z 3 0 1 (W b) (W pEB)
lemma pED: Aug 3 5 5 1 3 3 8:= Z 8 1 0 (W pne) (V ptu)
lemma pEE: Aug 3 5 5 1 3 4 7:= Z 7 1 0 (W pxj) (V pgA)
lemma pEF: Aug 5 5 6 2 7 15 2:= Z 2 1 1 (W pED) (W pEE)
lemma pEG: Aug 5 5 6 7 2 6 2:= let a:=Z 0 3 3 (W pw) (V pke); Z 2 1 6 (W pDg) (W a)
lemma pEH: Aug 3 5 6 2 16 0 3:= Z 3 1 1 (W pxn) (W pxn)
lemma pEI: Aug 10 11 19 55 0 0 0:= let a:=Z 10 0 5 (W pyP) (U pEw); let b:=Z 5 0 5 (W psl) (U (W paw)); let c:=Z 5 0 5 (W prM) b; let d:=Z 0 5 5 (V a) (W c); let e:=Z 0 2 3 (V plJ) pcL; let f:=Z 9 2 2 (W pEA) (W pEA); let g:=Z 6 3 3 (W pfN) (W pfN); let h:=Z 0 4 6 (V f) (V g); let i:=Z 10 5 10 (W e) (V h); let j:=Z 0 10 15 (V d) i; let k:=Z 14 1 2 (W pEC) (V pEF); let l:=Z 1 5 7 (W pyj) (V pEG); let m:=Z 0 3 12 (W k) (W l); let n:=Z 0 3 3 (W pzS) (W pjj); let o:=Z 0 2 7 (W pEF) (W pEG); let p:=Z 15 6 9 (W n) (W o); let q:=Z 0 15 15 (V m) p; Y 0 25 30 (U j) (U q)
lemma pEJ: Aug 1 2 12 0 8 8 0:= matrix_leaf (by decide)
lemma pEK: Aug 1 2 11 0 8 7 0:= matrix_leaf (by decide)
lemma pEL: Aug 2 11 11 8 33 0 0:= Z 0 0 8 (W pEK) (V pmx)
lemma pEM: Aug 2 12 12 8 48 0 0:= let a:=Z 0 0 8 (W pEK) pEL; Z 0 0 8 (W pEJ) (V a)
lemma pEN: Aug 1 10 12 0 40 8 0:= matrix_leaf (by decide)
lemma pEO: Aug 1 10 11 0 40 7 0:= matrix_leaf (by decide)
lemma pEP: Aug 1 8 11 0 32 7 0:= matrix_leaf (by decide)
lemma pEQ: Aug 2 8 9 5 21 1 1:= let a:=Z 1 0 5 (W pbf) (V pmv); let b:=Z 1 0 5 (W pbf) a; let c:=Z 1 0 5 (W pbT) (V b); Z 1 0 5 (W pbT) c
lemma pER: Aug 12 12 12 48 0 0 8:= let a:=Z 0 3 13 (W pkA) (V pbu); let b:=Z 0 3 16 (W pdr) (W a); let c:=Z 5 2 19 (W pDY) (W b); let d:=Z 0 5 21 (W pEQ) (V c); let e:=Z 0 6 26 (W pbY) (V d); let f:=Z 0 0 32 (W pEP) (V e); let g:=X 1 8 32 pEL f; let h:=Z 0 0 40 (W pEO) g; let i:=Z 0 0 40 (W pEN) (V h); Z 8 8 40 (W pEM) (W i)
lemma pES: Aug 12 12 14 56 0 0 0:= Z 0 8 48 (W pEM) pER
lemma pET: Aug 1 4 12 1 16 6 0:= matrix_leaf (by decide)
lemma pEU: Aug 1 2 4 0 3 3 0:= matrix_leaf (by decide)
lemma pEV: Aug 2 4 8 2 8 4 1:= let a:=Z 2 0 1 (V pbn) pik; Z 1 1 1 (V paz) a
lemma pEW: Aug 2 4 6 1 6 5 1:= Z 1 0 1 (V pbD) (V paM)
lemma pEX: Aug 2 4 7 1 9 5 1:= Z 1 0 1 (W pbA) pEW
lemma pEY: Aug 4 4 6 3 2 7 4:= Z 4 1 2 (W pbp) ppn
lemma pEZ: Aug 4 6 7 4 11 6 4:= let a:=Z 6 1 3 (W pgH) (V pEY); Z 4 0 4 (W pD) (V a)
lemma pFa: Aug 4 10 11 12 28 3 2:= let a:=Z 5 1 4 (W pEX) (V pEZ); let b:=Z 3 2 5 (W pEV) (V a); let c:=Z 3 3 7 (W pcx) (V b); Z 2 2 10 (W pct) (V c)
lemma pFb: Aug 1 11 12 0 45 8 0:= matrix_leaf (by decide)
lemma pFc: Aug 2 4 7 3 4 2 1:= Z 1 0 3 (W pj) piw
lemma pFd: Aug 11 12 12 45 9 0 0:= let a:=Z 1 0 3 (W pj) pFc; let b:=Z 1 0 3 (W pj) a; let c:=Z 1 0 3 (W pj) b; let d:=Z 1 0 3 (W pj) c; let e:=Z 0 3 12 (W d) (V pFa); let f:=Z 0 1 3 (W pmd) (V pAZ); let g:=Z 0 0 4 (W pmc) f; let h:=Z 4 1 2 (V pce) pDY; let i:=Z 6 3 23 (W h) (V pmr); let j:=Z 6 0 26 (W pmo) i; let k:=Z 0 4 26 (W g) (V j); Z 0 15 30 (W e) (W k)
lemma pFe: Aug 12 13 15 62 0 0 0:= let a:=Z 0 1 2 (V paz) pEV; let b:=Z 0 0 3 (W pEU) a; let c:=Z 0 3 12 (W b) (V pFa); let d:=Z 1 1 15 (W pET) (V c); let e:=Z 0 1 16 (W pET) d; let f:=Z 0 0 45 (W pFb) pFd; Z 0 17 45 (W e) (W f)
lemma pFf: Aug 1 3 12 0 13 8 0:= matrix_leaf (by decide)
lemma pFg: Aug 2 3 6 1 6 1 2:= Z 2 0 1 (W pbE) phe
lemma pFh: Aug 2 3 7 2 6 1 1:= Z 1 1 1 (W ps) pFg
lemma pFi: Aug 3 11 12 13 28 0 0:= let a:=Z 0 0 3 (W pat) (U piq); let b:=Z 0 0 3 (W pat) a; let c:=Z 0 0 3 (W pat) (U b); let d:=Z 0 0 3 (W pat) c; let e:=Z 1 0 1 (W pT) pjZ; let f:=Z 1 0 1 (W pT) e; let g:=Z 1 0 1 (W pT) f; let h:=Z 2 0 3 (W par) pfO; let i:=Z 3 2 3 (W pFh) (V h); let j:=Z 1 2 5 (W pFh) i; let k:=Z 2 2 7 (W pmP) (V j); let l:=Z 0 1 9 (W g) (V k); Z 0 3 10 (V d) (V l)
lemma pFj: Aug 2 2 12 1 8 9 0:= let a:=Z 0 0 1 (V pk) (U pce); Z 0 0 1 (V pk) a
lemma pFk: Aug 2 8 8 5 8 1 3:= let a:=Z 3 0 3 (W paK) ppJ; let b:=Z 1 1 3 (V pdo) (V a); Z 3 1 4 (W pdn) (V b)
lemma pFl: Aug 2 8 9 6 8 1 2:= Z 2 1 5 (W pdn) pFk
lemma pFm: Aug 2 10 10 6 25 1 2:= let a:=Z 1 0 6 (W pmE) (V pFl); Z 2 0 6 (W pmu) (V a)
lemma pFn: Aug 2 10 12 7 33 2 0:= Z 0 1 6 (W pkx) (V pFm)
lemma pFo: Aug 2 12 13 8 56 0 0:= Z 0 0 8 (W pEJ) pEM
lemma pFp: Aug 1 2 12 0 12 6 0:= matrix_leaf (by decide)
lemma pFq: Aug 2 2 10 1 3 6 1:= Z 1 0 1 (W pb) pAX
lemma pFr: Aug 2 6 7 1 9 3 5:= Z 5 0 1 (W paK) pem
lemma pFs: Aug 2 8 8 2 16 2 6:= let a:=Z 2 1 1 (V pjL) (V pFr); Z 6 0 2 (W pdm) (V a)
lemma pFt: Aug 2 12 12 4 48 0 8:= let a:=Z 1 0 1 (W pb) pFq; let b:=Z 6 0 2 (W pdm) pFs; let c:=Z 1 1 2 (W pAX) (V b); let d:=Z 7 0 3 (W pto) (V c); let e:=Z 7 0 3 (W pto) d; let f:=Z 0 1 3 (W a) (V e); Z 8 0 4 (W pFp) (V f)
lemma pFu: Aug 2 2 10 1 4 5 1:= Z 1 0 1 (W pb) pnj
lemma pFv: Aug 2 2 11 1 4 6 1:= Z 1 0 1 (W pb) pFu
lemma pFw: Aug 2 7 8 3 15 3 2:= Z 2 1 2 (V pdo) (V pcp)
lemma pFx: Aug 2 8 8 3 20 2 3:= Z 3 0 3 (W pbT) (V pFw)
lemma pFy: Aug 2 9 10 4 29 4 1:= let a:=Z 3 0 3 (W pbT) pFx; Z 1 1 3 (V pnj) (V a)
lemma pFz: Aug 2 10 10 4 35 1 4:= Z 4 0 4 (W pmu) (V pFy)
lemma pFA: Aug 2 11 12 5 47 5 0:= let a:=Z 4 0 4 (W pmu) pFz; Z 0 1 4 (W pFv) (V a)
lemma pFB: Aug 1 10 11 0 34 0 7:= matrix_leaf (by decide)
lemma pFC: Aug 1 2 10 0 0 10 0:= matrix_leaf (by decide)
lemma pFD: Aug 2 2 9 0 5 13 0:= Z 0 0 0 (W pM) ptg
lemma pFE: Aug 1 2 8 0 0 0 2:= matrix_leaf (by decide)
lemma pFF: Aug 2 2 8 0 3 13 0:= let a:=Z 0 0 0 (W pM) pdf; Z 0 0 0 (W pM) a
lemma pFG: Aug 2 8 9 0 20 13 0:= let a:=Z 0 0 0 (W pth) pti; let b:=Z 13 0 0 (V pFF) (V a); Z 0 0 0 (W ptf) (V b)
lemma pFH: Aug 2 2 8 2 1 5 0:= let a:=Z 0 0 2 (W pb) pEx; let b:=Z 0 0 2 (W pb) a; Z 0 0 2 (W pb) b
lemma pFI: Aug 2 5 6 3 5 1 2:= Z 2 1 2 (W pec) pix
lemma pFJ: Aug 2 6 7 4 7 3 0:= Z 0 1 3 (V pcf) (V pFI)
lemma pFK: Aug 1 3 7 0 7 0 2:= matrix_leaf (by decide)
lemma pFL: Aug 2 6 6 3 12 0 2:= Z 2 1 2 (V pcd) (V pBx)
lemma pFM: Aug 1 5 6 0 11 4 0:= matrix_leaf (by decide)
lemma pFN: Aug 5 5 6 10 1 1 0:= Z 0 5 5 (U (W paw)) (W paw)
lemma pFO: Aug 9 10 11 34 1 3 0:= let a:=Z 0 0 4 (W py) pFJ; let b:=Z 1 2 4 (V pFH) (V a); let c:=Z 0 0 6 (W pbT) (V b); let d:=Z 1 0 6 (W pmE) (V c); let e:=Z 6 1 2 (W pwy) (V ppa); let f:=Z 0 0 5 (W par) paU; let g:=Z 0 2 5 (W paY) (V f); let h:=Z 0 0 7 (W pFK) g; let i:=Z 1 0 10 (W pFM) (V pFN); let j:=Z 2 3 10 (W pFL) (U (W i)); let k:=Z 1 1 13 (W pmf) (V j); let l:=Z 0 7 14 (W h) (W k); let m:=Z 1 4 21 (W ptl) (W l); let n:=Z 2 3 25 (W e) (U (W m)); Z 0 6 28 (W d) (V n)
lemma pFP: Aug 12 15 17 73 0 0 0:= let a:=Z 0 0 13 (W pFf) (V pFi); let b:=Z 0 0 13 (W pFf) a; let c:=Z 0 0 13 (W pFf) b; let d:=Z 0 0 13 (W pFf) c; let e:=Z 1 1 7 (W pFj) (V pFn); let f:=Z 0 1 8 (W pFj) e; let g:=Z 0 0 0 (W pM) pFD; let h:=Z 0 0 0 (W pFE) pFG; let i:=Z 15 0 0 (V g) (V h); let j:=Z 0 0 0 (W pFC) (V i); let k:=Z 1 0 34 (W j) (W pFO); let l:=Z 0 0 34 (W pFB) (V k); let m:=Z 13 5 34 (W pFA) (W l); let n:=Z 9 4 39 (W pFt) (W m); let o:=Z 13 8 43 (W pFo) (V n); let p:=Z 0 9 51 (W f) (V o); Z 0 13 60 (W d) (V p)
lemma pFQ: Aug 1 2 12 1 8 4 0:= matrix_leaf (by decide)
lemma pFR: Aug 1 2 12 1 8 3 0:= matrix_leaf (by decide)
lemma pFS: Aug 2 6 6 1 12 2 4:= Z 4 0 1 (V pAr) (V pcg)
lemma pFT: Aug 2 6 8 2 15 5 1:= Z 1 1 1 (W pcf) (V pFS)
lemma pFU: Aug 2 12 14 7 63 0 2:= let a:=Z 4 1 2 (V pce) (V pFT); let b:=Z 1 0 3 (W pmc) (V a); let c:=Z 1 0 3 (W pmc) b; let d:=Z 3 1 3 (W pkx) (V c); let e:=Z 0 1 4 (W pFu) (V d); let f:=Z 3 1 5 (W pFj) (V e); Z 2 1 6 (W pFj) f
lemma pFV: Aug 2 12 16 9 70 0 0:= let a:=Z 1 1 7 (W pFR) pFU; Z 0 1 8 (W pFQ) a
lemma pFW: Aug 1 2 12 0 9 8 0:= matrix_leaf (by decide)
lemma pFX: Aug 2 2 7 2 2 3 0:= let a:=Z 0 0 2 (W pb) (U pEx); Z 0 0 2 (W pb) a
lemma pFY: Aug 1 12 14 0 70 0 7:= matrix_leaf (by decide)
lemma pFZ: Aug 1 12 13 0 54 0 8:= matrix_leaf (by decide)
lemma pGa: Aug 1 13 13 0 52 0 9:= matrix_leaf (by decide)
lemma pGb: Aug 2 2 11 0 9 13 0:= Z 0 0 0 (W pM) poX
lemma pGc: Aug 2 5 6 2 5 2 3:= Z 3 0 2 (W peb) pix
lemma pGd: Aug 2 6 7 3 7 4 1:= Z 1 1 2 (V pcf) (V pGc)
lemma pGe: Aug 1 3 11 0 15 6 0:= matrix_leaf (by decide)
lemma pGf: Aug 2 3 8 1 6 3 2:= let a:=Z 2 0 1 (W pbE) pFg; Z 2 0 1 (W pbE) a
lemma pGg: Aug 2 3 10 1 6 5 2:= let a:=Z 2 0 1 (W pbE) pGf; Z 2 0 1 (W pbE) a
lemma pGh: Aug 1 3 9 0 12 5 0:= matrix_leaf (by decide)
lemma pGi: Aug 1 3 7 0 9 4 0:= matrix_leaf (by decide)
lemma pGj: Aug 1 2 10 0 6 7 0:= matrix_leaf (by decide)
lemma pGk: Aug 2 6 8 3 11 4 1:= Z 1 0 3 (W py) pGd
lemma pGl: Aug 2 8 8 4 16 1 3:= Z 3 1 3 (V pce) (V pGk)
lemma pGm: Aug 2 10 11 6 32 3 0:= let a:=Z 0 1 4 (V pmd) (V pGl); let b:=Z 3 1 5 (V pkx) (V a); Z 0 0 6 (W pGj) (V b)
lemma pGn: Aug 2 6 6 1 9 3 4:= Z 4 0 1 (V pAr) (V pev)
lemma pGo: Aug 4 4 4 4 2 2 2:= Z 2 2 2 (W pkO) (W pkO)
lemma pGp: Aug 2 5 8 1 12 7 1:= Z 1 0 1 (W pbI) pbJ
lemma pGq: Aug 3 5 6 4 12 0 1:= Z 1 1 3 (W pxn) (W paS)
lemma pGr: Aug 9 9 10 29 1 3 2:= let a:=Z 1 1 3 (V pdo) pkN; let b:=Z 3 0 4 (W pmE) (V a); let c:=Z 0 1 2 (V paz) pju; let d:=Z 2 0 4 (W pbP) pGo; let e:=Z 3 3 4 (W pmq) (V d); let f:=Z 0 2 7 (W pbq) (V e); let g:=Z 1 3 9 (W c) (V f); let h:=Z 0 0 12 (W pAA) (V g); let i:=Z 1 0 4 (W par) pGq; let j:=Z 7 2 3 (W pgZ) (W pfN); let k:=Z 0 3 5 (W pbM) (V j); let l:=Z 4 4 8 (W i) (V k); let m:=Z 0 1 12 (W pGp) (V l); let n:=Z 0 12 13 (W h) (W m); Z 2 4 25 (W b) (W n)
lemma pGs: Aug 11 11 13 45 0 8 0:= let a:=Z 3 1 3 (W phe) (V pji); let b:=Z 2 1 4 (W pCv) (V a); let c:=Z 4 0 5 (W pGi) (V b); let d:=Z 4 0 5 (W pGi) c; let e:=Z 1 1 5 (W pGf) (V d); let f:=Z 6 0 6 (W pGh) (V e); let g:=Z 6 0 6 (W pGh) f; let h:=Z 0 1 6 (W pGg) (V g); let i:=Z 8 0 7 (W pGe) (V h); let j:=Z 3 0 1 (W py) (V pGn); let k:=Z 3 1 1 (V pdo) (V j); let l:=Z 4 0 2 (W pbT) (V k); let m:=Z 4 0 2 (W pbT) l; let n:=Z 2 1 2 (V pnj) (V m); let o:=Z 0 3 29 (W n) (V pGr); let p:=Z 0 6 32 (W pGm) (W o); Z 0 7 38 (W i) (W p)
lemma pGt: Aug 12 14 16 61 0 18 0:= let a:=Z 0 0 2 (W pb) (U pFX); let b:=Z 0 0 2 (W pb) a; let c:=Z 0 0 2 (W pb) b; let d:=Z 0 0 2 (W pb) c; let e:=Z 0 0 2 (W pb) d; let f:=Z 0 2 7 (V e) (V pFn); let g:=Z 0 0 9 (W pFW) f; let h:=Z 0 0 9 (W pFW) g; let i:=Z 3 1 3 (W phs) (V pGd); let j:=Z 2 1 4 (W phs) i; let k:=Z 0 1 5 (V psp) (V j); let l:=Z 2 1 6 (W pwy) (V k); let m:=Z 0 0 7 (W pmE) (V l); let n:=Z 2 0 7 (W pGb) (V m); let o:=Z 2 0 7 (W pGb) n; let p:=Y 1 7 45 (U o) pGs; let q:=X 0 0 52 pGa (V p); let r:=Z 2 0 52 (W pFZ) (V q); let s:=Z 18 0 52 (W pFY) (V r); Z 0 9 52 (W h) (V s)
lemma pGu: Aug 12 16 18 79 0 0 0:= let a:=Z 9 9 61 (W pFV) (V pGt); Z 0 9 70 (W pFV) a
lemma pGv: Aug 2 12 16 8 72 0 1:= Z 1 1 7 (W pFj) pFU
lemma pGw: Aug 2 12 18 9 81 0 0:= Z 0 1 8 (W pFj) pGv
lemma pGx: Aug 1 2 12 0 10 7 0:= matrix_leaf (by decide)
lemma pGy: Aug 1 2 11 0 10 6 0:= matrix_leaf (by decide)
lemma pGz: Aug 2 12 15 8 57 0 2:= let a:=Z 0 1 6 (V psq) (V pFl); let b:=Z 2 1 7 (W pAW) (V a); let c:=Z 0 0 8 (W pmu) (V b); let d:=Z 2 0 8 (W pGy) (V c); let e:=Z 0 0 8 (W pEK) (V d); let f:=Z 2 0 8 (W pGx) (V e); let g:=Z 2 0 8 (W pGx) f; let h:=Z 2 0 8 (W pGx) g; Z 2 0 8 (W pGx) h
lemma pGA: Aug 2 12 16 8 64 0 2:= Z 2 0 8 (W pGx) pGz
lemma pGB: Aug 1 12 16 0 80 0 7:= matrix_leaf (by decide)
lemma pGC: Aug 2 11 12 7 35 3 0:= let a:=Z 2 0 6 (W pmu) pFm; Z 0 1 6 (V pFv) (V a)
lemma pGD: Aug 2 12 12 7 42 0 3:= Z 3 0 7 (W pGx) (V pGC)
lemma pGE: Aug 1 12 12 0 60 0 7:= matrix_leaf (by decide)
lemma pGF: Aug 2 8 10 5 22 2 1:= Z 1 0 5 (W pbT) pkI
lemma pGG: Aug 2 6 7 3 10 3 1:= Z 1 0 3 (W py) (V pjM)
lemma pGH: Aug 12 12 14 49 0 21 0:= let a:=Z 1 0 3 (W py) pGG; let b:=Z 0 2 9 (W pco) (W pkt); let c:=Z 3 3 11 (W a) (W b); let d:=Z 10 2 14 (W pDY) (U (W c)); let e:=Z 0 4 16 (W pGl) (W d); let f:=Z 2 5 20 (W pGF) (W e); let g:=Z 10 5 25 (W puX) (W f); let h:=Z 10 0 30 (W pmL) (U g); let i:=Z 0 5 30 (W pBb) (W h); let j:=Z 0 7 35 (W pGC) (W i); let k:=Z 18 0 42 (W pGE) (W j); Z 0 7 42 (W pGD) (V k)
lemma pGI: Aug 12 18 20 90 0 0 0:= let a:=Z 14 7 49 (W pFU) (V pGH); let b:=Z 14 0 56 (W pFY) a; let c:=Z 1 8 56 (W pGz) (V b); let d:=Z 16 0 64 (W pGB) (V c); let e:=Z 0 8 64 (W pGA) (V d); let f:=Z 9 9 72 (W pGw) (V e); Z 0 9 81 (W pGw) f
lemma pGJ: Aug 1 3 12 1 13 5 0:= matrix_leaf (by decide)
lemma pGK: Aug 1 3 12 0 14 8 0:= matrix_leaf (by decide)
lemma pGL: Aug 2 3 12 2 12 6 0:= let a:=Z 0 0 2 (W pT) pkc; Z 0 0 2 (W pT) a
lemma pGM: Aug 2 3 10 1 10 9 0:= let a:=Z 0 0 1 (W pl) pbk; Z 0 0 1 (W pl) a
lemma pGN: Aug 1 3 8 0 6 6 0:= matrix_leaf (by decide)
lemma pGO: Aug 2 3 8 1 10 3 1:= let a:=Z 1 0 1 (W pT) pCv; Z 1 0 1 (W pT) a
lemma pGP: Aug 3 6 6 3 11 1 5:= Z 5 2 1 (W pbb) (V pir)
lemma pGQ: Aug 3 6 8 4 14 7 0:= Z 0 1 3 (W pnc) (V pGP)
lemma pGR: Aug 1 2 12 1 9 2 0:= matrix_leaf (by decide)
lemma pGS: Aug 2 12 17 8 71 0 2:= Z 2 0 8 (W pGx) pGA
lemma pGT: Aug 2 2 12 1 7 10 0:= Z 0 0 1 (V pk) pkx
lemma pGU: Aug 2 2 10 1 2 7 1:= Z 1 0 1 (W pb) psq
lemma pGV: Aug 2 2 6 0 3 3 2:= Z 2 0 0 (U (W pb)) pbI
lemma pGW: Aug 2 2 7 0 3 4 2:= Z 2 0 0 (W pb) pGV
lemma pGX: Aug 2 2 8 0 3 5 2:= Z 2 0 0 (W pb) pGW
lemma pGY: Aug 2 10 10 2 40 1 7:= let a:=Z 1 0 2 (W pGX) (V pDY); Z 7 0 2 (W poX) (V a)
lemma pGZ: Aug 2 12 18 7 75 0 4:= let a:=Z 0 1 2 (W pGU) (V pGY); let b:=Z 7 1 3 (V pGT) (V a); let c:=Z 6 1 4 (V pGT) b; let d:=Z 5 1 5 (V pGT) c; Z 4 1 6 (V pGT) d
lemma pHa: Aug 1 12 15 0 75 0 7:= matrix_leaf (by decide)
lemma pHb: Aug 2 3 12 1 12 11 0:= Z 0 0 1 (W pl) pGM
lemma pHc: Aug 2 3 7 1 9 0 2:= Z 2 1 0 (W ps) pnD
lemma pHd: Aug 3 4 4 1 9 0 3:= X 9 1 0 peM peN
lemma pHe: Aug 3 8 9 5 28 3 2:= let a:=Z 1 0 2 (W pbE) pfL; let b:=Y 2 0 1 (U png) pyD; let c:=Z 2 0 1 (W png) (V b); let d:=Z 2 1 1 (W pjZ) (V c); let e:=Z 1 2 2 (W a) (V d); Z 2 1 4 (W pGf) (V e)
lemma pHf: Aug 1 3 12 0 21 5 0:= matrix_leaf (by decide)
lemma pHg: Aug 1 3 11 0 3 10 0:= matrix_leaf (by decide)
lemma pHh: Aug 1 3 11 0 21 4 0:= matrix_leaf (by decide)
lemma pHi: Aug 1 3 9 0 18 3 0:= matrix_leaf (by decide)
lemma pHj: Aug 3 11 12 3 42 18 0:= let a:=Z 0 0 3 (W pbE) ppC; let b:=Z 0 0 3 (W pbE) a; let c:=Z 0 0 3 (W pbE) b; let d:=Z 6 0 0 (U (W pal)) pgy; let e:=Z 6 0 0 (W pal) d; let f:=Z 6 0 0 (W pal) e; let g:=Z 12 0 0 (W ppD) ppG; let h:=Z 3 0 0 (W f) (V g); let i:=Z 18 0 0 (W pHi) (V h); let j:=Z 18 0 0 (W pHi) i; let k:=Z 0 3 0 (W c) (V j); let l:=Z 18 0 3 (W pHh) (V k); Z 0 0 3 (W pHg) (V l)
lemma pHk: Aug 1 2 11 0 6 8 0:= matrix_leaf (by decide)
lemma pHl: Aug 2 10 11 6 27 4 0:= let a:=Z 4 1 3 (W pdn) (V pAY); let b:=Z 4 0 4 (W pdm) a; let c:=Z 0 1 4 (V pnj) (V b); let d:=Z 4 1 5 (W pAW) (V c); Z 0 0 6 (W pGj) (V d)
lemma pHm: Aug 2 12 12 6 48 0 4:= let a:=Z 4 0 6 (W pGy) (V pHl); let b:=Z 0 0 6 (W pHk) (V a); Z 4 0 6 (W pGx) (V b)
lemma pHn: Aug 12 13 15 54 0 21 1:= let a:=Z 18 0 3 (W pHf) (V pHj); let b:=Z 18 0 3 (W pHf) a; let c:=Z 3 6 45 (W pHm) (W pFd); Z 1 3 51 (W b) (V c)
lemma pHo: Aug 12 15 17 66 0 9 9:= let a:=Z 2 0 1 (W pbE) pHc; let b:=Z 2 0 1 (W pbE) a; let c:=Z 2 0 1 (W pbE) b; let d:=Z 2 0 1 (W pbE) c; let e:=Z 1 0 2 (W pbE) pFh; let f:=Z 1 0 2 (W pbE) e; let g:=Z 1 2 5 (W f) (V pHe); let h:=Z 1 2 7 (W pkc) (V g); let i:=Z 0 1 9 (W d) (V h); let j:=Z 2 1 10 (W pHb) (V i); let k:=Z 1 1 11 (W pHb) j; let l:=Z 9 12 54 (W k) (V pHn); Z 9 0 66 (W pHa) l
lemma pHp: Aug 12 19 21 96 0 0 0:= let a:=Z 6 1 4 (W pGO) (V pGQ); let b:=Z 1 0 5 (W pGN) (V a); let c:=Z 1 0 5 (W pGN) b; let d:=Z 5 1 5 (W pGM) (V c); let e:=Z 0 1 6 (W pGg) (V d); let f:=Z 5 2 7 (W pGL) (V e); let g:=Z 3 2 9 (W pGL) f; let h:=Z 1 2 11 (W pGL) g; let i:=Z 1 0 13 (W pGK) h; let j:=Z 1 0 13 (W pGK) i; let k:=Z 0 1 13 (W pGJ) j; let l:=Z 1 1 8 (W pGR) pGS; let m:=Z 9 0 66 (W pHa) pHo; let n:=Y 9 7 66 (U pGZ) m; let o:=Z 0 9 73 (W l) (V n); Z 0 14 82 (W k) (V o)
lemma pHq: M 2 1 3 0 1 2 0 1 0 3 0:= Q (by decide)
lemma pHr: M 2 2 1 0 0 1 0 1 0 4 0:= R (by decide)
lemma pHs: M 1 2 2 0 2 0 0 1 0 4 1:= P (by decide)
lemma pHt: M 2 1 3 0 0 0 1 1 0 0 3:= Q (by decide)
lemma pHu: M 2 2 1 0 1 0 1 1 0 1 3:= R (by decide)
lemma pHv: M 1 2 2 0 2 0 0 1 0 1 4:= P (by decide)
lemma pHw: M 2 2 2 0 2 0 1 1 0 1 4:= I 2 0 0 pHv (N 1 1 1 4 pb)
lemma pHx: M 2 2 1 0 0 0 2 1 6 0 0:= R (by decide)
lemma pHy: M 2 1 2 0 1 0 0 1 6 1 1:= Q (by decide)
lemma pHz: M 8 6 6 3 10 3 17 1 0 0 0:= let a:=I 2 0 0 pHs (N 1 1 4 1 (V pb)); let b:=K 0 0 0 pHr a; let c:=J 2 0 0 pHq b; let d:=I 3 0 0 c (N 1 2 3 0 pgT); let e:=J 2 0 0 plc d; let f:=K 1 0 0 pHu pHw; let g:=J 0 0 0 pHt f; let h:=I 3 0 0 g (N 1 2 0 3 pcE); let i:=J 1 0 0 h (N 1 0 3 3 (U (V pcJ))); let j:=K 8 0 0 e i; let k:=K 1 0 1 plk (N 1 4 0 2 (W pc)); let l:=K 1 0 1 plj k; let m:=J 0 0 0 (N 1 6 0 1 (U pM)) pHy; let n:=K 2 0 0 pHx m; let o:=I 0 1 0 l n; let p:=K 3 1 0 o (N 1 4 0 3 (U (V pdH))); let q:=Z 6 0 2 (W pgd) (W peI); let r:=J 0 1 2 p (N 1 4 2 0 (U q)); I 10 0 3 j r
lemma pHA: M 1 4 3 0 6 0 0 1 0 0 9:= P (by decide)
lemma pHB: Aug 4 6 6 0 15 0 14:= Z 14 0 0 (W poK) (V ppX)
lemma pHC: M 2 2 1 0 0 0 2 1 0 8 0:= R (by decide)
lemma pHD: M 2 1 2 1 0 0 0 1 0 8 1:= Q (by decide)
lemma pHE: M 2 1 2 0 0 1 1 1 0 9 1:= Q (by decide)
lemma pHF: M 2 2 1 0 0 0 2 1 0 10 0:= R (by decide)
lemma pHG: M 1 2 2 0 0 1 0 1 0 10 1:= P (by decide)
lemma pHH: Aug 2 3 6 0 0 6 3:= Z 3 0 0 peX peX
lemma pHI: M 8 6 6 1 12 3 24 1 0 6 0:= let a:=K 1 0 0 peL (N 1 0 6 4 (U (V pk))); let b:=J 0 1 0 pHD pHE; let c:=K 1 0 1 pHC b; let d:=I 0 0 0 pHG (N 1 1 10 1 pM); let e:=K 2 0 0 pHF d; let f:=J 0 1 0 c e; let g:=K 3 1 0 f (N 1 0 8 3 (V piZ)); let h:=J 0 0 1 a g; let i:=Z 2 0 0 (V peO) (V peO); let j:=Z 6 0 0 (W pdh) (V phM); let k:=Z 14 0 0 (W i) (V j); let l:=X 3 0 0 pAD k; I 12 1 0 h (N 1 2 6 0 (U l))
lemma pHJ: M 2 1 3 0 1 2 0 1 8 0 0:= Q (by decide)
lemma pHK: M 1 2 2 1 0 0 0 1 8 1 1:= P (by decide)
lemma pHL: M 1 2 2 0 1 0 1 1 9 1 1:= P (by decide)
lemma pHM: M 2 1 3 0 1 2 0 1 10 0 0:= Q (by decide)
lemma pHN: M 1 2 2 1 0 0 0 1 10 1 1:= P (by decide)
lemma pHO: M 1 2 2 0 1 0 1 1 11 1 1:= P (by decide)
lemma pHP: M 2 1 3 0 1 2 0 1 12 0 0:= Q (by decide)
lemma pHQ: M 1 2 2 1 0 0 0 1 12 1 1:= P (by decide)
lemma pHR: M 1 2 2 0 1 0 1 1 13 1 1:= P (by decide)
lemma pHS: M 3 1 3 0 1 3 0 1 14 0 0:= Q (by decide)
lemma pHT: M 1 2 2 0 1 0 1 1 14 1 1:= P (by decide)
lemma pHU: M 1 2 2 0 1 1 0 1 15 1 1:= P (by decide)
lemma pHV: M 1 2 2 0 1 0 1 1 16 1 1:= P (by decide)
lemma pHW: M 9 6 6 9 5 3 12 1 8 0 0:= let a:=I 0 1 0 pHK pHL; let b:=K 1 0 1 (N 1 8 1 0 (W pb)) a; let c:=J 1 0 1 pHJ b; let d:=I 0 1 0 pHN pHO; let e:=K 1 0 1 (N 1 10 1 0 (W pb)) d; let f:=J 1 0 1 pHM e; let g:=I 0 1 1 c f; let h:=K 1 2 1 g (N 1 8 0 3 (U (V pnh))); let i:=Z 3 0 2 (V pfI) (V plH); let j:=J 1 3 2 h (N 1 8 3 0 (U i)); let k:=I 0 1 0 pHQ pHR; let l:=K 1 0 1 (N 1 12 1 0 (W pb)) k; let m:=J 1 0 1 pHP l; let n:=I 1 0 0 pHU pHV; let o:=I 1 0 0 pHT n; let p:=K 2 0 0 (N 1 14 1 0 (U (W pT))) o; let q:=J 3 0 0 pHS p; let r:=I 1 1 0 m q; let s:=K 3 1 0 r (N 1 12 0 3 (U (V ptt))); let t:=Z 5 0 3 (V pgA) (V pAi); let u:=J 2 1 3 s (N 1 12 3 0 (U t)); I 5 5 4 j u
lemma pHX: Aug 3 3 5 1 3 6 2:= Z 2 0 1 (W pcE) (V pxU)
lemma pHY: Aug 3 5 6 1 10 6 3:= Z 3 0 1 (W pza) (W pCA)
lemma pHZ: Aug 5 6 6 4 12 2 8:= Z 8 2 2 (W pxl) (W pxl)
lemma pIa: M 9 12 12 31 22 0 10 1 8 0 0:= let a:=Z 4 1 2 (W pbp) pfR; let b:=Z 5 1 3 (W pcg) (V a); let c:=Z 5 0 1 (V pza) (W pqw); let d:=Z 2 1 1 (W pCA) (W pHX); let e:=Z 9 1 2 (W c) (W d); let f:=Z 4 4 3 (W b) (W e); let g:=K 5 9 7 pHW (N 1 8 0 6 (U (V f))); let h:=Z 6 1 2 (W pcg) (V pyT); let i:=Z 8 1 2 (W pHY) (W pyK); let j:=Z 6 3 3 (W h) (W i); let k:=Z 7 5 4 (W pfU) (W pHZ); let l:=Z 5 6 9 (V j) (V k); J 0 16 15 g (N 1 8 6 0 (U l))
lemma pIb: M 17 12 12 44 9 0 42 1 0 0 0:= let a:=J 0 0 0 pqP (N 1 0 2 6 (U pfv)); let b:=I 6 0 0 a (N 1 2 0 6 (V phd)); let c:=I 4 0 2 pHA (N 1 1 0 9 (W pjS)); let d:=K 0 0 2 b c; let e:=J 4 2 1 d (N 1 0 4 6 (U pcC)); let f:=I 12 3 0 e (N 1 4 0 6 pHB); let g:=K 14 3 3 pHz f; let h:=Z 14 0 0 (W poL) (W poL); let i:=Z 5 2 4 (W pju) (V pks); let j:=Z 6 0 6 (W h) (W i); let k:=K 18 1 6 pHI (N 1 0 6 6 (U (V j))); let l:=J 0 6 7 g k; I 9 13 31 l pIa
lemma pIc: M 2 1 3 0 0 0 1 1 0 0 12:= Q (by decide)
lemma pId: M 2 2 1 0 1 0 1 1 0 1 12:= R (by decide)
lemma pIe: M 1 2 2 0 2 0 0 1 0 1 13:= P (by decide)
lemma pIf: M 2 2 2 0 2 0 1 1 0 1 13:= I 2 0 0 pIe (N 1 1 1 13 pb)
lemma pIg: M 2 1 3 0 0 0 1 1 0 0 15:= Q (by decide)
lemma pIh: M 2 2 1 0 1 0 1 1 0 1 15:= R (by decide)
lemma pIi: M 1 2 2 0 2 0 0 1 0 1 16:= P (by decide)
lemma pIj: M 2 2 2 0 2 0 1 1 0 1 16:= I 2 0 0 pIi (N 1 1 1 16 pb)
lemma pIk: Aug 3 4 6 0 0 12 4:= Z 4 0 0 (V pCa) (V pCa)
lemma pIl: Aug 3 4 6 0 12 9 0:= Z 0 0 0 (W pCa) (W pqp)
lemma pIm: Aug 4 6 6 0 18 0 12:= Z 12 0 0 (W pIl) (W pIl)
lemma pIn: Aug 6 6 8 0 0 28 15:= Z 15 0 0 (W pHB) (W pHB)
lemma pIo: M 1 3 3 0 3 0 0 1 0 0 18:= P (by decide)
lemma pIp: M 3 3 1 1 0 0 2 1 0 0 21:= R (by decide)
lemma pIq: M 1 3 3 0 3 0 0 1 0 0 22:= P (by decide)
lemma pIr: Aug 3 4 6 1 5 10 1:= Z 1 0 1 (V pdL) (W pnh)
lemma pIs: Aug 4 5 6 1 19 5 1:= Y 5 0 1 (U pdj) (U pIr)
lemma pIt: Aug 2 4 4 0 8 0 4:= Z 4 0 0 (V pxX) (V pxX)
lemma pIu: Aug 4 6 7 2 17 0 10:= Z 10 1 1 (W pyV) (V phT)
lemma pIv: Aug 6 7 8 3 3 19 16:= let a:=Z 9 0 1 (W pvI) (V pBD); Z 16 1 2 (W a) (W pIu)
lemma pIw: M 8 12 13 6 58 0 44 1 0 0 12:= let a:=K 1 0 0 pId pIf; let b:=J 0 0 0 pIc a; let c:=I 3 0 0 b (N 1 2 0 12 pgT); let d:=K 1 0 0 pIh pIj; let e:=J 0 0 0 pIg d; let f:=I 3 0 0 e (N 1 2 0 15 pgT); let g:=K 6 0 0 c f; let h:=J 0 0 0 g (N 1 0 3 12 (U pIk)); let i:=I 18 0 0 h (N 1 4 0 12 pIm); let j:=J 0 0 0 i (N 1 0 6 12 (U (V pIn))); let k:=I 3 0 0 pIo (N 1 1 0 18 pac); let l:=J 2 0 0 k (N 1 0 3 18 pcI); let m:=I 3 0 0 pIq (N 1 1 0 22 pcE); let n:=K 2 1 0 pIp m; let o:=J 0 1 1 n (N 1 0 3 21 (U pnh)); let p:=K 6 0 2 l o; let q:=Z 0 0 0 (W prv) (W prv); let r:=Z 19 0 1 (W q) (W pIs); let s:=I 9 2 1 p (N 1 3 0 18 r); let t:=J 0 3 3 s (N 1 0 6 18 (U (V pIv))); K 44 0 6 j t
lemma pIx: Aug 3 4 6 2 6 5 2:= Z 2 1 1 (V pnh) (W pgK)
lemma pIy: Aug 3 5 6 2 8 6 2:= Z 2 1 1 (W pCA) (W pCA)
lemma pIz: Aug 6 6 9 9 9 9 5:= let a:=Z 4 2 2 (W pIx) (W pIx); let b:=Z 3 1 2 (V pyh) (W pqt); let c:=Z 5 2 3 (W pIy) (W b); Z 5 4 5 (W a) (W c)
lemma pIA: Aug 4 4 6 2 6 9 2:= Z 2 0 2 (W pjn) (W pae)
lemma pIB: Aug 4 6 7 4 14 4 4:= Z 4 2 2 (W pIx) (W pIA)
lemma pIC: Aug 4 5 6 3 7 7 3:= Z 3 1 2 (W pyp) (W pjU)
lemma pID: Aug 6 7 9 9 9 9 9:= let a:=Z 5 2 3 (W pIy) (W pIC); Z 9 4 5 (W pIB) (W a)
lemma pIE: M 2 1 3 0 1 1 0 0 0 0 0:= Q (by decide)
lemma pIF: M 2 2 1 0 1 0 1 0 0 1 0:= R (by decide)
lemma pIG: M 1 2 2 0 1 1 0 0 0 1 1:= P (by decide)
lemma pIH: M 1 2 2 0 1 0 1 0 1 1 1:= P (by decide)
lemma pII: M 1 3 3 1 2 0 0 0 2 0 0:= P (by decide)
lemma pIJ: M 1 3 3 0 4 0 1 0 3 0 0:= P (by decide)
lemma pIK: M 2 1 3 0 2 0 0 0 4 0 0:= Q (by decide)
lemma pIL: M 1 2 2 0 1 0 1 0 4 1 1:= P (by decide)
lemma pIM: M 1 2 2 0 1 0 1 0 5 1 1:= P (by decide)
lemma pIN: M 2 3 3 0 4 0 2 0 4 0 0:= let a:=I 1 0 0 pIL pIM; let b:=K 2 0 0 (N 0 4 1 0 (U (W pb))) a; J 0 0 0 pIK b
lemma pIO: Aug 4 4 6 1 8 10 2:= Z 2 1 0 (U (W pcA)) (W puE)
lemma pIP: Aug 4 6 6 1 16 3 8:= Z 8 0 1 (W pDI) (W pIO)
lemma pIQ: Aug 6 6 6 3 5 9 14:= Z 14 2 1 (U (W psO)) (W pIP)
lemma pIR: Aug 2 3 6 0 9 4 1:= Z 1 0 0 (V pcE) pcH
lemma pIS: Aug 2 6 6 1 18 1 3:= Z 3 0 1 (V pIR) (V pmZ)
lemma pIT: Aug 6 6 6 6 2 5 13:= let a:=Z 0 1 1 pd pd; let b:=Z 0 0 2 (W pop) (W a); let c:=Z 8 0 2 (W peP) (W b); let d:=Z 0 1 2 (W pcA) (W c); let e:=Z 2 2 3 (W pil) (W d); Z 13 1 5 (W pIS) (W e)
lemma pIU: M 6 12 12 16 37 0 15 0 0 0 0:= let a:=I 1 0 0 pIG pIH; let b:=K 1 0 0 pIF a; let c:=J 1 0 0 pIE b; let d:=I 2 0 1 c pII; let e:=K 1 1 0 d (N 0 0 0 3 (W pdE)); let f:=J 5 1 0 e (N 0 0 3 0 (U pdF)); let g:=I 4 0 0 pIJ pIN; let h:=K 3 0 0 g (N 0 3 0 3 (U (V pdE))); let i:=Z 5 0 0 pdv pdv; let j:=J 2 0 0 h (N 0 3 3 0 (U i)); let k:=I 13 1 0 f j; let l:=K 8 1 3 k (N 0 0 0 6 (U (V pIQ))); let m:=Z 7 6 6 pIT pIT; J 0 4 12 l (N 0 0 6 0 (U m))
lemma pIV: Aug 6 6 6 3 3 12 13:= Z 13 0 3 (W pdB) (W pyz)
lemma pIW: Aug 4 4 6 2 7 8 2:= Z 2 0 2 (W pjc) (W pae)
lemma pIX: Aug 4 6 6 3 12 3 6:= Z 6 1 2 (W pcg) (W pIW)
lemma pIY: Aug 4 6 6 2 14 2 8:= Z 8 1 1 (W pir) (W pir)
lemma pIZ: Aug 6 6 7 5 4 11 11:= Z 11 3 2 (W pfP) (W pIY)
lemma pJa: Aug 12 23 25 119 0 0 0:= let a:=Z 0 9 9 (V pIz) (V pIz); let b:=Z 0 9 9 (W pID) (W pID); let c:=Z 0 18 18 (W a) (W b); let d:=I 22 6 36 pIw (N 1 8 0 12 c); let e:=K 0 44 42 pIb d; let f:=Z 0 3 3 (U (W pIV)) (W pIV); let g:=Z 1 0 1 (W pdE) (W pyL); let h:=Z 7 0 1 (V pdw) (V g); let i:=Z 11 1 3 (W h) (W pIX); let j:=Z 0 4 5 (W i) (W pIZ); let k:=Z 16 6 9 (V f) (V j); let l:=K 0 16 15 pIU (N 0 0 0 12 k); (U (combine (by decide) e l))
lemma pJb: Aug 2 3 6 0 12 2 1:= Z 1 0 0 pcH pcH
lemma pJc: Aug 1 3 3 0 1 0 3:= matrix_leaf (by decide)
lemma pJd: Aug 4 5 12 4 20 17 0:= let a:=Z 1 1 2 (W pi) (V pdy); let b:=Z 0 1 3 (W pi) a; let c:=Y 2 0 0 (U pea) pJb; let d:=Z 1 0 0 (W pJc) (W pdv); let e:=Z 3 0 0 (W pfH) (W d); let f:=Z 3 0 0 (W pfH) e; let g:=Z 3 0 0 (W pfH) f; let h:=Y 17 0 0 (U c) (U g); let i:=Z 0 4 0 (W b) h; let j:=Z 0 0 4 (W phy) i; let k:=Z 0 0 4 (W phy) j; let l:=Z 0 0 4 (W phy) k; Z 0 0 4 (W phy) l
lemma pJe: Aug 5 5 6 5 7 9 0:= Z 0 0 5 (W pjE) (U (W pqu))
lemma pJf: Aug 5 5 12 5 19 21 0:= let a:=Z 0 0 5 (W pjE) (U pJe); let b:=Z 0 0 5 (W pjE) (U a); let c:=Z 0 0 5 (W pjE) (U b); let d:=Z 0 0 5 (W pjE) (U c); let e:=Z 0 0 5 (W pjE) (U d); Z 0 0 5 (W pjE) (U e)
lemma pJg: Aug 1 5 10 0 10 8 0:= matrix_leaf (by decide)
lemma pJh: Aug 2 5 7 1 5 4 4:= Z 4 0 1 (W peb) pjs
lemma pJi: Aug 2 5 8 1 5 5 4:= Z 4 0 1 (W peb) pJh
lemma pJj: Aug 3 5 5 1 3 5 6:= Z 6 1 0 (W phe) (V pou)
lemma pJk: Aug 5 5 6 2 9 13 2:= Z 2 1 1 (W pEE) (W pJj)
lemma pJl: Aug 5 6 6 2 12 2 13:= Z 13 0 2 (W paQ) (V pJk)
lemma pJm: Aug 1 12 21 1 100 0 6:= matrix_leaf (by decide)
lemma pJn: Aug 2 7 8 3 8 5 2:= Z 2 1 2 (V pdo) (V pxm)
lemma pJo: Aug 2 11 12 5 36 7 0:= let a:=Z 5 0 3 (W pdm) (V pJn); let b:=Z 5 0 3 (W pdm) a; let c:=Z 1 1 3 (V pnj) (V b); let d:=Z 6 0 4 (W pto) (V c); let e:=Z 6 0 4 (W pto) d; Z 0 1 4 (W pFv) (V e)
lemma pJp: Aug 2 12 21 5 96 0 7:= let a:=Z 7 0 5 (W pFp) (V pJo); let b:=Z 7 0 5 (W pFp) a; let c:=Z 7 0 5 (W pFp) b; let d:=Z 7 0 5 (W pFp) c; let e:=Z 7 0 5 (W pFp) d; let f:=Z 7 0 5 (W pFp) e; let g:=Z 7 0 5 (W pFp) f; let h:=Z 7 0 5 (W pFp) g; let i:=Z 7 0 5 (W pFp) h; Z 7 0 5 (W pFp) i
lemma pJq: Aug 1 4 12 1 18 5 0:= matrix_leaf (by decide)
lemma pJr: Aug 2 4 12 1 18 11 0:= let a:=Z 0 0 1 (W pcS) pgH; let b:=Z 0 0 1 (W pcS) a; Z 0 0 1 (W pcS) b
lemma pJs: Aug 2 4 8 1 12 5 1:= Z 1 0 1 (W pbA) pEX
lemma pJt: Aug 4 12 18 17 71 0 2:= let a:=Z 1 0 2 (V pbn) pEV; let b:=Z 2 0 1 (V pbn) pbp; let c:=Z 6 1 3 (W b) (V pEY); let d:=Z 3 3 4 (W pmq) c; let e:=Z 5 1 7 (W pJs) (V d); let f:=Z 4 0 8 (W pAA) (V e); let g:=Z 2 3 8 (W pcx) (V f); let h:=Z 5 0 11 (W pmT) (V g); let i:=Z 0 2 11 (W a) (V h); let j:=Z 5 1 13 (W pJr) (V i); let k:=Z 4 1 14 (W pJr) j; let l:=Z 3 1 15 (W pJr) k; Z 2 1 16 (W pJr) l
lemma pJu: Aug 2 12 17 4 78 0 8:= let a:=Z 8 0 4 (W pFp) pFt; let b:=Z 8 0 4 (W pFp) a; let c:=Z 8 0 4 (W pFp) b; let d:=Z 8 0 4 (W pFp) c; Z 8 0 4 (W pFp) d
lemma pJv: Aug 2 12 15 7 63 0 3:= let a:=Z 3 0 7 (W pGx) pGD; let b:=Z 3 0 7 (W pGx) a; Z 3 0 7 (W pGx) b
lemma pJw: Aug 1 5 10 0 20 6 0:= matrix_leaf (by decide)
lemma pJx: Aug 2 5 7 2 10 1 3:= Z 3 1 1 (W pec) peg
lemma pJy: Aug 2 5 8 2 10 2 3:= Z 3 0 2 (W peb) pJx
lemma pJz: Aug 5 5 6 6 6 6 1:= let a:=Z 4 0 4 (W paF) paG; let b:=Z 4 0 4 (W pE) (V a); Z 1 2 4 (W pnm) (W b)
lemma pJA: Aug 5 12 15 18 54 0 6:= let a:=Z 6 0 2 (W pE) (V pgX); let b:=Z 3 1 2 (W pkR) (W a); let c:=Z 2 1 3 (W pkR) b; let d:=Z 1 1 4 (W pkR) c; let e:=Z 0 1 5 (W pkR) d; let f:=Z 2 1 1 (V paL) phb; let g:=Z 2 0 2 (W pz) f; let h:=Z 2 0 2 (W pz) g; let i:=Z 3 0 2 (W peb) pJy; let j:=Z 6 0 6 (W prp) (V pJz); let k:=Z 4 0 6 (W pit) (V j); let l:=Z 4 2 6 (W pJx) (V k); let m:=Z 7 0 8 (W piI) (V l); let n:=Z 7 0 8 (W piI) m; let o:=Z 2 2 8 (W i) (V n); let p:=Z 10 0 10 (W pJw) (V o); let q:=Z 0 2 10 (W h) (V p); Z 6 6 12 (V e) (V q)
lemma pJB: Aug 1 5 8 0 8 0 4:= matrix_leaf (by decide)
lemma pJC: Aug 5 10 12 13 33 11 0:= let a:=Z 2 1 2 (W pec) pJy; let b:=Z 2 0 3 (W peb) a; let c:=Z 3 1 1 (W pec) pBO; let d:=Z 2 1 2 (W pec) c; let e:=Z 1 1 3 (W pec) d; let f:=Z 0 1 2 (V paA) pdp; let g:=Z 2 0 3 (W pEm) (V poN); let h:=Z 2 0 3 (W pEm) g; let i:=Z 5 3 3 (W f) (V h); let j:=Z 2 0 6 (W pJB) (V i); let k:=Z 2 0 6 (W pJB) j; let l:=Z 9 4 6 (W e) (V k); Z 0 3 10 (W b) (V l)
lemma pJD: Aug 2 7 7 3 7 2 4:= Z 4 1 2 (W phs) (V pjt)
lemma pJE: Aug 2 10 10 6 20 1 3:= let a:=Z 3 1 3 (W phs) pJD; let b:=Z 1 1 4 (V psp) (V a); let c:=Z 1 0 5 (W pbT) b; Z 3 1 5 (V pkx) (V c)
lemma pJF: Aug 2 8 10 3 28 5 1:= let a:=Z 1 0 3 (W pmc) (V pAZ); Z 1 0 3 (W pmc) a
lemma pJG: Aug 2 2 8 1 1 6 1:= Z 1 0 1 (W pb) pdS
lemma pJH: Aug 2 8 8 3 24 2 2:= Z 2 1 2 (V pmd) (V pzK)
lemma pJI: Aug 4 6 6 2 14 3 7:= Z 7 1 1 (W pcg) (W pIO)
lemma pJJ: Aug 6 6 6 3 4 11 13:= Z 13 1 2 (W pew) (W pJI)
lemma pJK: Aug 12 15 17 64 0 18 6:= let a:=Z 2 0 2 (W py) pjt; let b:=Z 4 1 2 (V pJG) (V a); let c:=Z 2 0 1 (W pzH) (V pFS); let d:=Z 3 1 3 (W pAs) (W pJJ); let e:=Z 14 1 4 (W c) (W d); let f:=Z 19 3 5 (W pJH) (W e); let g:=Z 4 3 8 (U (W b)) (W f); let h:=Z 17 3 11 (W pJF) (W g); let i:=Z 21 6 14 (U (W pkD)) (W h); let j:=Z 0 6 20 (U (W pJE)) (W i); let k:=Z 7 13 26 (W pJC) (W j); let l:=Z 15 18 39 (W pJA) (W k); Z 6 7 57 (W pJv) (V l)
lemma pJL: Aug 12 24 26 125 0 0 0:= let a:=Z 0 0 4 (W pz) piJ; let b:=Z 0 0 4 (W pz) a; let c:=Z 0 0 4 (W pz) b; let d:=Z 1 1 2 (W phb) (V pJl); let e:=Z 14 2 3 (W pjI) (V d); let f:=Z 0 1 5 (W pJi) (V e); let g:=Z 14 4 6 (W c) (V f); let h:=Z 0 0 10 (W pJg) (V g); let i:=Z 0 0 10 (W pJg) h; let j:=Z 9 5 10 (W pJf) (V i); let k:=Z 4 5 15 (W pJf) j; let l:=Z 0 4 20 (W pJd) k; let m:=Z 1 1 17 (W pJr) pJt; let n:=Z 0 1 18 (W pJq) m; let o:=Z 14 4 64 (W pJu) (V pJK); let p:=Z 10 4 68 (W pJu) o; let q:=Z 6 4 72 (W pJu) p; let r:=Z 11 19 76 (W n) (V q); let s:=Z 1 5 95 (W pJp) (V r); let t:=Z 0 1 100 (W pJm) s; Z 0 24 101 (W l) (V t)
lemma pJM: Aug 2 12 15 10 45 0 0:= let a:=Z 0 0 2 (W pb) pFH; let b:=Z 2 1 3 (V pdS) (V ppK); let c:=Z 3 1 4 (W pdn) (V b); let d:=Z 2 1 5 (W pdn) c; let e:=Z 0 2 6 (V a) (V d); let f:=Z 1 1 8 (W pAW) (V e); let g:=Z 0 1 9 (W pAW) f; let h:=Z 0 0 10 (W pGy) (V g); let i:=Z 0 0 10 (W pGy) h; let j:=Z 0 0 10 (W pGx) (V i); let k:=Z 0 0 10 (W pGx) j; let l:=Z 0 0 10 (W pGx) k; Z 0 0 10 (W pGx) l
lemma pJN: Aug 2 12 23 10 101 0 0:= let a:=Z 0 0 10 (W pGx) pJM; let b:=Z 0 0 10 (W pGx) a; let c:=Z 0 0 10 (W pGx) b; let d:=Z 0 0 10 (W pGx) c; let e:=Z 0 0 10 (W pGx) d; let f:=Z 0 0 10 (W pGx) e; let g:=Z 0 0 10 (W pGx) f; Z 0 0 10 (W pGx) g
lemma pJO: Aug 2 12 25 10 115 0 0:= let a:=Z 0 0 10 (W pGx) pJN; Z 0 0 10 (W pGx) a
lemma pJP: Aug 2 12 26 10 122 0 0:= Z 0 0 10 (W pGx) pJO
lemma pJQ: Aug 2 12 27 10 129 0 0:= Z 0 0 10 (W pGx) pJP
lemma pJR: Aug 2 12 28 10 136 0 0:= Z 0 0 10 (W pGx) pJQ
lemma pJS: Aug 2 12 29 10 143 0 0:= Z 0 0 10 (W pGx) pJR
lemma pJT: Aug 2 12 30 10 150 0 0:= Z 0 0 10 (W pGx) pJS
lemma pJU: Aug 1 12 28 0 140 0 7:= matrix_leaf (by decide)
lemma pJV: Aug 1 12 26 0 130 0 7:= matrix_leaf (by decide)
lemma pJW: Aug 1 12 24 0 120 0 7:= matrix_leaf (by decide)
lemma pJX: Aug 2 3 12 1 15 9 0:= Z 0 0 1 (W pl) pna
lemma pJY: Aug 2 3 8 1 3 5 2:= Z 2 0 1 (W pbE) pnd
lemma pJZ: Aug 2 12 15 9 51 0 1:= let a:=Z 0 0 2 (W pb) pFX; let b:=Z 0 0 2 (W pb) a; let c:=Z 0 0 2 (W pb) b; let d:=Z 0 0 2 (W pb) c; let e:=Z 2 1 4 (V pJG) (V pkH); let f:=Z 1 1 5 (V pJG) e; let g:=Z 2 1 6 (V pkx) (V f); let h:=Z 1 0 7 (W pmu) (V g); let i:=Z 0 2 7 (V d) (V h); let j:=Z 1 0 9 (W pGx) (V i); let k:=Z 1 0 9 (W pGx) j; let l:=Z 1 0 9 (W pGx) k; Z 1 0 9 (W pGx) l
lemma pKa: Aug 2 12 21 9 93 0 1:= let a:=Z 1 0 9 (W pGx) pJZ; let b:=Z 1 0 9 (W pGx) a; let c:=Z 1 0 9 (W pGx) b; let d:=Z 1 0 9 (W pGx) c; let e:=Z 1 0 9 (W pGx) d; Z 1 0 9 (W pGx) e
lemma pKb: Aug 1 12 22 0 110 0 7:= matrix_leaf (by decide)
lemma pKc: Aug 1 12 20 0 100 0 7:= matrix_leaf (by decide)
lemma pKd: Aug 2 12 18 8 78 0 2:= Z 2 0 8 (W pGx) pGS
lemma pKe: Aug 2 12 19 8 85 0 2:= Z 2 0 8 (W pGx) pKd
lemma pKf: Aug 2 12 20 8 92 0 2:= Z 2 0 8 (W pGx) pKe
lemma pKg: Aug 2 4 12 1 22 9 0:= let a:=Z 0 1 0 (W pqa) (V peP); let b:=Z 0 0 1 (W pcS) a; let c:=Z 0 0 1 (W pcS) b; Z 0 0 1 (W pcS) c
lemma pKh: Aug 2 4 6 0 15 3 1:= Z 1 0 0 (W pcS) pwl
lemma pKi: Aug 4 12 12 8 47 0 15:= let a:=Z 3 0 1 (W pcz) pBv; let b:=Z 1 0 1 (W pbA) pJs; let c:=Z 1 0 1 (W pbA) b; let d:=Z 0 1 2 (V paz) (V paC); let e:=X 3 0 3 pdj d; let f:=Z 12 0 3 (W pKh) (V e); let g:=Z 1 0 3 (W pwi) (V f); let h:=Z 1 0 3 (W pwi) g; let i:=Z 11 1 3 (W phO) (V h); let j:=Z 0 1 4 (W pAz) (V i); let k:=Z 13 1 5 (W c) (V j); let l:=Z 0 1 6 (W a) (V k); Z 15 1 7 (W pKg) (V l)
lemma pKj: Aug 2 12 16 7 70 0 3:= Z 3 0 7 (W pGx) pJv
lemma pKk: Aug 2 12 12 7 48 0 2:= let a:=Z 0 0 6 (W pGj) pGm; Z 2 1 6 (W pFj) (V a)
lemma pKl: Aug 2 12 14 8 57 0 1:= Z 1 1 7 (W pFj) pKk
lemma pKm: Aug 2 12 13 6 55 0 4:= Z 4 0 6 (W pGx) pHm
lemma pKn: Aug 2 12 14 6 62 0 4:= Z 4 0 6 (W pGx) pKm
lemma pKo: Aug 2 8 10 4 23 4 1:= Z 1 1 3 (V pmd) (V pFx)
lemma pKp: Aug 2 8 8 2 16 3 5:= let a:=Z 2 0 1 (V pGV) (V pFS); Z 5 1 1 (V pJG) (V a)
lemma pKq: Aug 12 12 14 43 0 25 12:= let a:=Z 5 0 5 (W pGx) (V pFA); let b:=Z 0 1 4 (W pFu) (V pFz); let c:=Z 9 3 3 (W pkq) (W pIX); let d:=Z 3 1 6 (W pGn) (W c); let e:=Z 8 2 7 (W pFT) (W d); let f:=Z 15 3 9 (W pJH) (W e); let g:=Z 4 2 12 (W pKp) (W f); let h:=Z 9 4 14 (W pKo) (W g); let i:=Z 22 2 18 (W pGY) (W h); let j:=Z 0 6 20 (U (W pJE)) (W i); let k:=Z 14 5 26 (W b) (W j); let l:=Z 23 5 31 (W a) (W k); Z 12 7 36 (W pKk) (V l)
lemma pKr: Aug 12 22 24 108 0 12 1:= let a:=Z 1 0 9 (W pGx) pKa; let b:=Z 14 1 8 (W pKg) pKi; let c:=Z 13 1 9 (W pKg) b; let d:=Z 12 1 10 (W pKg) c; let e:=Z 19 6 43 (W pKn) (V pKq); let f:=Z 8 8 49 (W pKl) (V e); let g:=Z 13 7 57 (W pKj) (V f); let h:=Z 6 7 64 (W pKj) g; let i:=Z 3 11 71 (W d) (V h); let j:=Z 10 8 82 (W pKf) (V i); let k:=Z 10 0 90 (W pKc) j; let l:=Z 3 9 90 (W pKa) (V k); let m:=Z 11 0 99 (W pKb) (V l); Z 1 9 99 (W a) (V m)
lemma pKs: Aug 12 24 25 120 0 5 0:= let a:=Z 2 0 0 (V pl) pAM; let b:=Z 8 1 2 (W pGO) (V pdC); let c:=Z 0 1 3 (W pJY) (V b); let d:=Z 9 1 4 (W pna) (V c); let e:=Z 0 0 5 (W a) (V d); let f:=Z 10 1 5 (W pJX) (V e); let g:=Z 9 1 6 (W pJX) f; let h:=Z 8 1 7 (W pJX) g; let i:=Z 7 1 8 (W pJX) h; let j:=Z 6 1 9 (W pJX) i; let k:=Z 5 1 10 (W pJX) j; let l:=Z 4 1 11 (W pJX) k; Z 0 12 108 (W l) (V pKr)
lemma pKt: Aug 12 30 32 160 0 0 0:= let a:=Z 0 0 120 (W pJW) pKs; let b:=Z 2 10 120 (W pJP) (V a); let c:=Z 0 0 130 (W pJV) (V b); let d:=Z 0 0 130 (W pJV) c; let e:=Z 6 10 130 (W pJR) (V d); let f:=Z 0 0 140 (W pJU) (V e); let g:=Z 0 0 140 (W pJU) f; let h:=Z 10 10 140 (W pJT) (V g); Z 0 10 150 (W pJT) h
lemma pKu: Aug 6 6 8 2 3 19 15:= Z 15 1 1 (W poU) (W pBE)
lemma pKv: Aug 2 3 6 0 9 6 0:= Z 0 0 0 (V pgT) (V pfd)
lemma pKw: Aug 2 6 6 0 18 0 6:= Z 6 0 0 (V pKv) (V pKv)
lemma pKx: Aug 4 4 6 2 7 11 0:= Z 0 1 1 (W poi) (W pkS)
lemma pKy: Aug 4 6 6 3 15 1 6:= Z 6 1 2 (W pcg) (W pKx)
lemma pKz: Aug 6 6 8 3 2 17 15:= Z 15 0 3 (W pBh) (W pKy)
lemma pKA: Aug 6 8 12 5 36 30 0:= Z 0 2 3 (W pKu) (W pKz)
lemma pKB: Aug 4 6 8 2 20 4 7:= Z 7 1 1 (W pIO) (W pIO)
lemma pKC: Aug 8 12 14 17 58 0 24:= let a:=Z 18 2 2 (W pKB) (W pKB); let b:=Z 7 1 2 (W pzA) (V pIW); let c:=Z 4 0 2 (W poe) (W pkO); let d:=Z 2 1 2 (W pik) (W c); let e:=Z 4 2 3 (W pKx) (V d); let f:=Z 14 3 5 (W b) (W e); let g:=Z 0 4 8 (W a) (U (W f)); Z 24 5 12 (W pKA) (V g)
lemma pKD: Aug 4 6 7 2 21 2 6:= Z 6 0 2 (W pCw) (W pIA)
lemma pKE: Aug 6 7 8 4 4 12 19:= Z 19 2 2 (W pKD) (W pKD)
lemma pKF: Aug 4 4 6 1 7 11 2:= Z 2 1 0 (W pcA) (W puE)
lemma pKG: Aug 3 4 6 1 10 8 0:= let a:=Z 5 0 1 (W pfd) (W pao); Z 0 0 1 (W poh) (W a)
lemma pKH: Aug 4 4 6 2 8 10 0:= Z 0 1 1 (W pkS) (W pkS)
lemma pKI: Aug 4 6 7 3 15 0 9:= Z 9 1 2 (W pyV) (V pKH)
lemma pKJ: Aug 3 3 4 1 2 5 2:= Z 2 0 1 (W pcE) (W pyl)
lemma pKK: Aug 3 4 6 1 6 8 2:= Z 2 0 1 (V pcJ) (W pKJ)
lemma pKL: Aug 4 6 7 3 14 3 7:= Z 7 1 2 (W pir) (V pIW)
lemma pKM: Aug 6 7 8 6 6 14 11:= Z 11 3 3 (W pKL) (W pKL)
lemma pKN: Aug 3 3 5 1 2 2 5:= Z 5 0 1 (W pcH) pap
lemma pKO: Aug 3 5 6 1 9 8 2:= Z 2 0 1 (W pou) (V pKN)
lemma pKP: Aug 4 5 6 2 8 10 2:= Z 2 1 1 (W pEB) (W pEB)
lemma pKQ: Aug 3 5 6 4 7 3 1:= Z 1 1 3 (V pCA) (W paS)
lemma pKR: Aug 5 6 7 5 14 3 6:= Z 6 4 1 (W pKQ) (W puF)
lemma pKS: Aug 6 7 9 6 5 16 13:= let a:=Z 2 0 0 (W pqT) (W pgz); let b:=Z 10 0 1 (W a) (W phT); Z 13 1 5 (W b) (W pKR)
lemma pKT: Aug 9 12 14 21 54 0 24:= let a:=Z 7 1 2 (W pKO) (W pKP); let b:=Z 16 2 3 (W pgO) (W a); let c:=Z 2 2 2 (W pjU) (W pdM); let d:=Z 9 0 4 (W ptv) (W c); let e:=Z 12 1 4 (W puH) (W d); let f:=Z 0 5 5 (W b) (W e); let g:=Z 8 1 1 (W pir) (V pBD); let h:=Z 5 0 1 (W phd) (V pKJ); let i:=Z 1 1 1 (W h) (W phf); let j:=Z 10 1 2 (W pyi) (W i); let k:=Z 13 2 3 (W g) (W j); let l:=Z 0 5 6 (W k) (W pKS); Z 24 10 11 (W f) (W l)
lemma pKU: Aug 4 4 4 0 2 7 7:= X 2 0 0 (V pgI) pgI
lemma pKV: Aug 4 4 6 0 10 11 2:= Z 2 0 0 (W pgI) (W pKU)
lemma pKW: Aug 4 6 8 1 21 2 10:= Z 10 0 1 (V pKV) (W phT)
lemma pKX: Aug 2 3 4 0 6 3 1:= Z 1 0 0 (W pl) (W plS)
lemma pKY: Aug 4 6 8 2 21 2 8:= Z 8 1 1 (V pBD) (W pzA)
lemma pKZ: Aug 2 4 4 0 4 0 6:= Z 6 0 0 (V pop) (V pop)
lemma pLa: Aug 4 4 6 1 6 12 2:= Z 2 1 0 (W pcA) (W pEn)
lemma pLb: Aug 4 4 6 3 5 7 2:= Z 2 1 2 (W pik) (V pml)
lemma pLc: Aug 4 6 8 4 17 2 6:= Z 6 1 3 (W pzA) (V pLb)
lemma pLd: Aug 6 8 8 8 4 12 13:= Z 13 4 4 (W pLc) (W pLc)
lemma pLe: Aug 8 12 16 21 59 0 22:= let a:=Z 19 1 2 (W pKW) (W pKB); let b:=Z 6 0 0 (W phd) (W pKX); let c:=Z 0 0 1 (W pom) (W pd); let d:=Z 2 0 1 (V pt) (V c); let e:=Z 4 1 1 (W d) (W pfz); let f:=Z 1 0 2 (W b) (U (W e)); let g:=Z 5 2 3 (W f) (W ppo); let h:=Z 16 1 5 (W pKW) (W g); let i:=Z 0 3 6 (W a) (U (W h)); let j:=Z 4 1 0 (W pik) (V pjd); let k:=Z 5 1 1 (W j) (W pLa); let l:=Z 19 2 2 (W pKY) (W k); let m:=Z 0 4 8 (W l) (U (W pLd)); Z 22 9 12 (V i) (V m)
lemma pLf: Aug 3 4 5 0 5 5 5:= Z 5 0 0 (W pad) (V pfI)
lemma pLg: Aug 4 5 6 1 12 7 4:= let a:=Z 2 1 0 (W paB) (V pcJ); Z 4 0 1 (W pLf) (W a)
lemma pLh: Aug 3 4 5 0 2 6 6:= Z 6 0 0 (W phd) (V pgz)
lemma pLi: Aug 4 5 6 2 11 10 0:= Z 0 0 2 (W pLh) (W pnP)
lemma pLj: Aug 6 8 9 6 6 18 14:= let a:=Z 10 1 2 (W pLg) (W pLi); Z 14 3 3 (W pDH) (W a)
lemma pLk: Aug 8 9 12 12 36 28 0:= Z 0 6 6 (W pLj) (W pLj)
lemma pLl: Aug 4 6 8 2 20 0 10:= Z 10 1 1 (V phT) (V phT)
lemma pLm: Aug 6 8 8 4 4 17 18:= Z 18 2 2 (W pLl) (W pKB)
lemma pLn: Aug 8 8 12 8 34 36 0:= Z 0 4 4 (W pLm) (W pLm)
lemma pLo: Aug 4 6 8 2 22 4 6:= Z 6 1 1 (W pKF) (W pKF)
lemma pLp: Aug 4 5 6 0 12 12 2:= Z 2 0 0 (W pLh) (W pLh)
lemma pLq: Aug 2 3 4 2 5 0 0:= Z 0 0 2 (W pO) (W pU)
lemma pLr: Aug 3 4 5 2 1 3 5:= Z 5 2 0 (W pLq) (V poh)
lemma pLs: Aug 4 5 6 3 9 9 0:= Z 0 1 2 (W phf) (W pLr)
lemma pLt: Aug 5 6 8 3 21 2 9:= Z 9 0 3 (W pLp) (W pLs)
lemma pLu: Aug 4 4 6 2 5 10 2:= Z 2 0 2 (W pjn) (W pjT)
lemma pLv: Aug 3 4 5 1 1 8 3:= Z 3 0 1 (W pqn) (V pnh)
lemma pLw: Aug 3 4 5 0 4 7 4:= Z 4 0 0 (W pqn) (V pCp)
lemma pLx: Aug 3 4 5 2 2 6 2:= Z 2 1 1 (W pbF) (V pnh)
lemma pLy: Aug 4 5 6 2 13 6 2:= Z 2 0 2 (W pLw) (W pLx)
lemma pLz: Aug 4 6 8 2 24 0 8:= Z 8 1 1 (W pzA) (W pzA)
lemma pLA: Aug 1 3 4 0 5 0 2:= matrix_leaf (by decide)
lemma pLB: Aug 4 5 6 2 12 8 1:= Z 1 1 1 (W phf) (W phf)
lemma pLC: Aug 4 5 6 2 10 6 4:= Z 4 1 1 (W pyp) (W pyp)
lemma pLD: Aug 5 5 6 2 10 12 2:= Z 2 1 1 (W pJj) (W pJj)
lemma pLE: Aug 6 9 9 9 9 13 13:= let a:=Z 5 2 3 (W pKH) (V pIC); let b:=Z 8 2 2 (W pLC) (W pLD); Z 13 5 4 (W a) (W b)
lemma pLF: Aug 9 12 17 27 64 0 17:= let a:=Z 5 0 1 (W pjo) (W pyp); let b:=Z 2 0 0 (W pop) (W pop); let c:=Z 12 0 0 (W b) (W pwm); let d:=Z 0 1 0 (W ppZ) (W c); let e:=Z 7 1 1 (W a) (W d); let f:=Z 22 2 2 (W pLz) (W e); let g:=Z 9 1 1 (V pIO) (W phT); let h:=Z 4 0 1 (W pLA) (V pkS); let i:=Z 1 0 1 (W pLh) (W h); let j:=Z 11 1 2 (W i) (W pLB); let k:=Z 16 2 3 (W g) (W j); let l:=Z 0 4 5 (W f) (W k); let m:=Z 0 9 9 (W pLE) (W pLE); Z 17 9 18 (W l) (V m)
lemma pLG: Aug 12 31 33 166 0 0 0:= let a:=Z 8 1 2 (W pKG) (V pIA); let b:=Z 13 1 3 (W puH) (W a); let c:=Z 0 4 4 (W pKE) (W b); let d:=Z 4 1 2 (W pKK) (W pyT); let e:=Z 12 3 3 (W pKI) (W d); let f:=Z 0 6 6 (W e) (W pKM); let g:=Z 19 8 12 (W c) (W f); let h:=Z 38 17 20 (W pKC) (W g); let i:=Z 37 17 21 (W pKC) (W pKT); let j:=Z 0 37 38 h i; let k:=Z 24 12 12 (W pLk) (W pLk); let l:=Z 35 21 24 (W pLe) (W k); let m:=Z 19 2 3 (W pLo) (W pLt); let n:=Z 9 1 2 (V phT) (V pLu); let o:=Z 12 1 2 (W pgN) (W pLy); let p:=Z 12 3 3 (W n) (W o); let q:=Z 0 5 6 (W m) (W p); let r:=Z 23 8 11 (W pLn) (V q); let s:=Z 45 19 27 (W r) (W pLF); let t:=Z 0 45 46 (V l) s; Y 0 75 91 j t
lemma pLH: Aug 2 3 5 0 5 0 4:= Z 4 0 0 (V pO) pgT
lemma pLI: Aug 3 5 6 1 14 6 1:= Y 6 1 0 (U pbk) (U pyy)
lemma pLJ: Aug 5 5 6 1 12 14 1:= let a:=Z 0 0 0 (V pLH) (V pzE); Y 14 0 1 (U a) (U pLI)
lemma pLK: Aug 5 5 6 2 11 11 2:= Z 2 1 1 (U (W pJj)) (W pJj)
lemma pLL: Aug 5 6 10 3 25 3 10:= Z 10 1 2 (W pLJ) (V pLK)
lemma pLM: Aug 6 10 10 6 6 20 22:= Z 22 3 3 (W pLL) (W pLL)
lemma pLN: Aug 4 5 6 1 11 9 3:= Z 3 0 1 (W pLw) (W pEB)
lemma pLO: Aug 10 10 12 12 41 43 0:= let a:=Z 8 1 1 (V pLN) (V pgN); let b:=Z 13 1 3 (W poU) poV; let c:=Z 21 2 4 (W a) (V b); Z 0 6 6 (W pLM) (W c)
lemma pLP: Aug 3 3 5 0 0 5 6:= Z 6 0 0 (W pfd) pfe
lemma pLQ: Aug 3 5 6 0 15 9 0:= Z 0 0 0 (W pLP) (W prv)
lemma pLR: Aug 5 6 6 1 15 1 14:= Z 14 0 1 (W pLQ) (W pLI)
lemma pLS: Aug 2 5 6 0 14 4 2:= Z 2 0 0 (V phc) (V phc)
lemma pLT: Aug 4 5 6 1 13 11 0:= Z 0 1 0 (W ppZ) (W pgf)
lemma pLU: Aug 5 6 6 1 15 2 13:= Z 13 0 1 (W pLS) (W pLT)
lemma pLV: Aug 6 6 10 2 3 27 14:= Z 14 1 1 (W pLR) (W pLU)
lemma pLW: Aug 6 10 10 4 9 20 25:= let a:=Z 6 1 1 (V pLg) (V pEp); Z 25 2 2 (W a) (V pLV)
lemma pLX: Aug 5 6 10 2 26 2 12:= Z 12 1 1 (W pLT) pLU
lemma pLY: Aug 3 3 5 3 0 6 0:= Z 0 0 3 (W pgT) (V pW)
lemma pLZ: Aug 3 5 5 5 0 0 4:= let a:=Z 0 0 2 (W pO) pV; Z 4 2 3 (W a) (V pLY)
lemma pMa: Aug 10 10 12 13 39 42 0:= let a:=Z 5 2 5 (W pLD) (W pJe); let b:=Z 19 2 7 (W pLX) (W a); Z 0 4 9 (W pLW) (U (W b))
lemma pMb: Aug 2 3 5 0 6 1 3:= Z 3 0 0 (V pt) pcE
lemma pMc: Aug 2 5 6 0 12 6 1:= Z 1 0 0 (V pMb) (V pMb)
lemma pMd: Aug 5 6 6 3 15 1 9:= Z 9 0 3 (W pMc) (W pLs)
lemma pMe: Aug 2 6 6 0 15 1 6:= let a:=Z 1 0 0 (V pcE) (V pcE); Z 6 0 0 (V a) (V pKv)
lemma pMf: Aug 4 6 6 0 15 1 13:= X 15 0 0 phu pMe
lemma pMg: Aug 6 6 10 3 3 27 12:= Z 12 0 3 (W pMf) (V psP)
lemma pMh: Aug 6 10 12 6 49 27 0:= let a:=Z 15 0 3 (W ptw) (W pMd); Z 0 3 3 (W a) (W pMg)
lemma pMi: Aug 10 12 12 12 54 0 43:= Z 43 6 6 (W pMh) (W pMh)
lemma pMj: Aug 6 6 6 3 3 11 14:= Z 14 2 1 (W psO) (W pBE)
lemma pMk: Aug 6 6 10 5 4 21 11:= Z 11 1 4 (W pLU) (W pHZ)
lemma pMl: Aug 6 10 12 9 41 24 0:= let a:=Z 13 1 3 (W pBE) pMj; Z 0 4 5 (W a) (W pMk)
lemma pMm: Aug 10 12 12 18 48 0 32:= Z 32 9 9 (W pMl) (W pMl)
lemma pMn: Aug 6 10 12 5 50 29 0:= let a:=Z 15 0 3 (W pBi) (W pMd); Z 0 2 3 (W pLV) (W a)
lemma pMo: Aug 10 12 12 10 58 0 45:= Z 45 5 5 (W pMn) (W pMn)
lemma pMp: Aug 5 6 6 2 18 1 9:= Z 9 2 0 (W paO) (W poM)
lemma pMq: Aug 6 6 6 0 1 15 20:= Y 15 0 0 (U phu) (U pMf)
lemma pMr: Aug 2 6 6 0 21 0 5:= Z 5 0 0 (W pck) (V poK)
lemma pMs: Aug 2 3 6 0 12 4 0:= Z 0 0 0 (V pfd) (V pfd)
lemma pMt: Aug 6 6 6 0 1 14 21:= let a:=X 21 0 0 pMr pDT; Z 21 0 0 (W pMr) (W a)
lemma pMu: Aug 6 11 12 4 59 30 0:= let a:=Z 18 2 0 (W pMp) pMq; let b:=Z 14 2 0 (W plE) (W pvJ); let c:=Z 12 2 0 (W b) (V pMt); Z 0 2 2 (W a) (W c)
lemma pMv: Aug 11 12 12 8 60 0 55:= Z 55 4 4 (W pMu) (W pMu)
lemma pMw: Aug 5 6 6 1 15 3 12:= Z 12 0 1 (W ptv) (W pyi)
lemma pMx: Aug 3 6 6 0 18 2 7:= Z 7 0 0 (W pyy) (W pyy)
lemma pMy: Aug 3 6 6 3 15 1 3:= Z 3 0 3 (W pyA) (W pkf)
lemma pMz: Aug 6 6 6 3 3 10 15:= Z 15 0 3 (W pMx) (W pMy)
lemma pMA: Aug 6 10 12 10 45 19 0:= let a:=Z 11 1 4 (W pMw) (W pHZ); let b:=Z 8 2 3 (W pyW) (V pMz); Z 0 5 5 (W a) (W b)
lemma pMB: Aug 10 12 12 20 38 0 35:= Z 35 10 10 (W pMA) (W pMA)
lemma pMC: Aug 3 5 6 0 14 6 3:= Z 3 0 0 (W pou) (W pou)
lemma pMD: Aug 5 6 6 3 9 4 11:= Z 11 0 3 (W pMC) (W pCC)
lemma pME: Aug 3 5 6 2 13 3 2:= Z 2 0 2 (W pza) (W pCB)
lemma pMF: Aug 5 6 6 3 9 3 12:= Z 12 1 2 (W pLI) (W pME)
lemma pMG: Aug 3 3 6 0 9 9 0:= Z 0 0 0 (U (W pfe)) (W pfe)
lemma pMH: Aug 6 6 11 4 3 27 12:= let a:=Z 13 0 3 (W pAF) (W pyz); Z 12 1 3 (W pLR) a
lemma pMI: Aug 6 11 12 7 51 27 0:= let a:=Z 15 0 3 (W ptw) poO; Z 0 3 4 (W a) (W pMH)
lemma pMJ: Aug 6 6 11 9 9 20 3:= let a:=Z 9 3 3 (U (W pFL)) (W pIX); Z 3 3 6 (W pMD) (V a)
lemma pMK: Aug 12 24 42 126 0 105 0:= let a:=Z 50 10 8 (W pMo) (W pMv); let b:=Z 6 3 3 (W pMD) (V pIQ); let c:=Z 3 3 6 (W pMF) (V pCy); let d:=Z 0 6 9 (W b) (W c); let e:=Z 44 4 15 (W pMu) (W d); let f:=Z 19 20 19 (W pMB) (W e); let g:=Z 61 18 39 (V a) (V f); let h:=Z 44 7 7 (W pMI) (W pMI); let i:=Z 44 10 14 (W pMo) (W h); let j:=Z 0 9 9 (W pMJ) (W pMJ); let k:=Z 33 7 18 (W pMI) (W j); let l:=Z 13 20 25 (W pMB) (W k); let m:=Z 44 24 45 (V i) (V l); Z 0 57 69 (V g) (V m)
lemma pML: Aug 12 42 44 231 0 0 0:= let a:=Z 29 12 12 (W pLO) (W pLO); let b:=Z 26 13 13 (W pMa) (W pMa); let c:=Z 60 24 26 (W a) (W b); let d:=Z 30 12 13 (V pLO) (V pMa); let e:=Z 36 12 18 (W pMi) (W pMm); let f:=Z 50 25 30 (W d) (V e); let g:=Z 0 50 55 (V c) f; Z 0 105 126 (V g) (V pMK)
lemma pMM: Aug 5 10 12 6 50 20 0:= Z 0 3 3 (V pLL) (V pLL)
lemma pMN: Aug 5 6 10 1 29 6 10:= let a:=Z 10 0 1 (W pgB) (W pHY); Z 10 0 1 (W poM) a
lemma pMO: Aug 5 6 10 2 28 2 11:= Z 11 1 1 (W pLJ) (W pLJ)
lemma pMP: Aug 4 6 10 2 27 1 9:= Z 9 1 1 (W phT) poU
lemma pMQ: Aug 4 4 6 2 9 9 0:= Z 0 1 1 (U (W pkS)) (W pkS)
lemma pMR: Aug 4 6 6 3 12 1 8:= Z 8 1 2 (W phQ) (V pMQ)
lemma pMS: Aug 3 4 6 2 10 5 0:= Z 0 0 2 (W pgz) (W pjS)
lemma pMT: Aug 3 6 6 3 15 0 4:= Z 4 1 2 (W pbk) (V pMS)
lemma pMU: Aug 6 6 6 3 1 12 15:= Z 15 0 3 (W pBg) (W pMT)
lemma pMV: Aug 6 6 10 6 2 23 9:= Z 9 3 3 (W pMR) (V pMU)
lemma pMW: Aug 10 12 15 17 62 0 39:= let a:=Z 27 1 2 (W pMN) (W pMO); let b:=Z 21 2 6 (W pMP) (V pMV); let c:=Z 0 3 8 (W a) (U (W b)); Z 39 6 11 (W pMM) (V c)
lemma pMX: Aug 3 5 5 0 5 6 6:= Z 6 0 0 (W pMb) (V pza)
lemma pMY: Aug 5 10 12 7 47 19 0:= let a:=Z 9 1 5 (V pLJ) (V pjG); Z 0 1 6 (V pMN) (V a)
lemma pMZ: Aug 12 15 20 37 0 73 42:= let a:=Z 7 1 2 (V pgN) (V pLB); let b:=Z 20 3 6 (W a) (V pMV); let c:=Z 0 4 9 (W pLW) (U (W b)); let d:=Z 34 7 13 (W pMY) (V c); Z 42 17 20 (W pMW) (W d)
lemma pNa: Aug 6 6 7 4 3 16 10:= Z 10 3 1 (W pGP) (W puG)
lemma pNb: Aug 3 4 6 0 12 6 2:= Z 2 0 0 (W pgz) (W pgz)
lemma pNc: Aug 3 6 7 0 22 3 6:= Z 6 0 0 (W pyA) (V pNb)
lemma pNd: Aug 3 4 6 0 8 9 2:= Z 2 0 0 (V pdL) (W pgz)
lemma pNe: Aug 4 4 6 0 8 13 2:= Z 2 0 0 (U (W pgI)) (W pjv)
lemma pNf: Aug 6 7 7 0 7 14 22:= let a:=Z 8 0 0 (W pNd) (W pNe); Z 22 0 0 (W pNc) (W a)
lemma pNg: Aug 3 6 7 0 21 0 9:= Z 9 0 0 (V pMG) (V pIl)
lemma pNh: Aug 3 3 4 3 0 4 0:= Z 0 0 3 (W pgT) (W pfD)
lemma pNi: Aug 4 6 7 7 14 0 1:= let a:=Z 0 0 3 (V pcJ) (W pNh); let b:=Z 0 2 2 (W pjT) (W pjT); Z 1 3 4 (W a) (W b)
lemma pNj: Aug 7 7 12 7 28 32 0:= let a:=Z 14 0 7 (W pNg) (W pNi); Z 0 0 7 (W pNf) (U (W a))
lemma pNk: Aug 4 6 6 0 15 2 12:= Z 12 0 0 (W pNb) (W pIl)
lemma pNl: Aug 2 3 3 0 4 1 3:= Z 3 0 0 (W pyk) (V pon)
lemma pNm: Aug 7 8 12 6 38 32 0:= Z 0 3 3 (W pIv) (W pIv)
lemma pNn: Aug 12 15 23 42 0 85 37:= let a:=Z 15 0 3 (W pMx) (W pAB); let b:=Z 0 3 4 (W a) (W pNa); let c:=Z 21 7 7 (W b) (W pNj); let d:=Z 3 0 1 (W pNl) (W pu); let e:=Z 1 0 1 (W pgz) (W d); let f:=Z 10 1 1 (W e) (W pyV); let g:=Z 13 0 2 (W pNk) (W f); let h:=Z 0 2 3 (W g) (W pKz); let i:=Z 33 5 6 (W h) (W pNm); let j:=Z 46 14 11 (W c) (W i); Z 37 17 25 (W pMW) (V j)
lemma pNo: Aug 12 43 45 237 0 0 0:= let a:=Z 0 37 42 pMZ pNn; let b:=Z 36 37 37 (V pMZ) (V pMZ); let c:=Z 43 42 42 (V pNn) (V pNn); let d:=Z 0 74 84 (V b) (V c); Z 0 79 158 (V a) (V d)
lemma pNp: Aug 2 2 12 0 11 13 0:= let a:=Z 0 0 0 (W pM) (U poX); Z 0 0 0 (W pM) a
lemma pNq: Aug 1 2 10 0 2 9 0:= matrix_leaf (by decide)
lemma pNr: Aug 2 10 12 2 53 9 0:= let a:=Z 2 0 0 (W pb) pwq; let b:=Z 7 1 1 (W pwy) pwA; let c:=Z 0 0 2 (W a) (V b); Z 0 0 2 (W pNq) c
lemma pNs: Aug 2 12 12 3 60 0 8:= Z 8 1 2 (V pGT) (V pNr)
lemma pNt: Aug 2 12 16 4 80 0 7:= let a:=Z 8 0 3 (W pNp) pNs; Z 7 1 3 (V pGT) a
lemma pNu: Aug 2 12 18 4 93 0 7:= Z 7 0 4 (W pNp) pNt
lemma pNv: Aug 2 12 26 6 133 0 5:= let a:=Z 6 1 4 (V pGT) pNu; let b:=Z 6 0 5 (W pNp) a; let c:=Z 5 1 5 (V pGT) b; Z 5 0 6 (W pNp) c
lemma pNw: Aug 2 12 38 9 193 0 2:= let a:=Z 4 1 6 (V pGT) pNv; let b:=Z 4 0 7 (W pNp) a; let c:=Z 3 1 7 (V pGT) b; let d:=Z 3 0 8 (W pNp) c; let e:=Z 2 1 8 (V pGT) d; Z 2 0 9 (W pNp) e
lemma pNx: Aug 2 12 62 11 337 0 0:= let a:=Z 1 1 9 (V pGT) pNw; let b:=Z 1 0 10 (W pNp) a; let c:=Z 0 1 10 (V pGT) b; let d:=Z 0 0 11 (W pNp) c; let e:=Z 0 0 11 (W pNp) d; let f:=Z 0 0 11 (W pNp) e; let g:=Z 0 0 11 (W pNp) f; let h:=Z 0 0 11 (W pNp) g; let i:=Z 0 0 11 (W pNp) h; let j:=Z 0 0 11 (W pNp) i; let k:=Z 0 0 11 (W pNp) j; Z 0 0 11 (W pNp) k
lemma pNy: Aug 2 12 64 11 350 0 0:= Z 0 0 11 (W pNp) pNx
lemma pNz: Aug 2 12 66 11 363 0 0:= Z 0 0 11 (W pNp) pNy
lemma pNA: Aug 2 2 10 0 7 13 0:= Z 0 0 0 (W pM) pmE
lemma pNB: Aug 2 12 12 0 66 0 13:= let a:=Z 0 0 0 (W ptf) pFG; let b:=Z 13 0 0 (V pNA) (V a); let c:=Z 0 0 0 (W pFC) (V b); let d:=Z 0 0 0 (W pFC) c; Z 13 0 0 (V pNp) (V d)
lemma pNC: Aug 2 12 16 0 88 0 13:= let a:=Z 13 0 0 (V pNp) pNB; Z 13 0 0 (V pNp) a
lemma pND: Aug 2 12 18 0 99 0 13:= Z 13 0 0 (V pNp) pNC
lemma pNE: Aug 2 12 44 0 242 0 13:= let a:=Z 13 0 0 (V pNp) pND; let b:=Z 13 0 0 (V pNp) a; let c:=Z 13 0 0 (V pNp) b; let d:=Z 13 0 0 (V pNp) c; let e:=Z 13 0 0 (V pNp) d; let f:=Z 13 0 0 (V pNp) e; let g:=Z 13 0 0 (V pNp) f; let h:=Z 13 0 0 (V pNp) g; let i:=Z 13 0 0 (V pNp) h; let j:=Z 13 0 0 (V pNp) i; let k:=Z 13 0 0 (V pNp) j; let l:=Z 13 0 0 (V pNp) k; Z 13 0 0 (V pNp) l
lemma pNF: Aug 2 12 62 0 341 0 13:= let a:=Z 13 0 0 (V pNp) pNE; let b:=Z 13 0 0 (V pNp) a; let c:=Z 13 0 0 (V pNp) b; let d:=Z 13 0 0 (V pNp) c; let e:=Z 13 0 0 (V pNp) d; let f:=Z 13 0 0 (V pNp) e; let g:=Z 13 0 0 (V pNp) f; let h:=Z 13 0 0 (V pNp) g; Z 13 0 0 (V pNp) h
lemma pNG: Aug 1 2 12 1 11 0 0:= matrix_leaf (by decide)
lemma pNH: Aug 2 12 24 6 108 0 6:= let a:=Z 6 1 5 (W pNG) (V pJo); let b:=Z 6 0 6 (W pFp) a; let c:=Z 6 0 6 (W pFp) b; let d:=Z 6 0 6 (W pFp) c; let e:=Z 6 0 6 (W pFp) d; let f:=Z 6 0 6 (W pFp) e; let g:=Z 6 0 6 (W pFp) f; let h:=Z 6 0 6 (W pFp) g; let i:=Z 6 0 6 (W pFp) h; let j:=Z 6 0 6 (W pFp) i; let k:=Z 6 0 6 (W pFp) j; let l:=Z 6 0 6 (W pFp) k; Z 6 0 6 (W pFp) l
lemma pNI: Aug 2 12 37 6 186 0 6:= let a:=Z 6 0 6 (W pFp) pNH; let b:=Z 6 0 6 (W pFp) a; let c:=Z 6 0 6 (W pFp) b; let d:=Z 6 0 6 (W pFp) c; let e:=Z 6 0 6 (W pFp) d; let f:=Z 6 0 6 (W pFp) e; let g:=Z 6 0 6 (W pFp) f; let h:=Z 6 0 6 (W pFp) g; let i:=Z 6 0 6 (W pFp) h; let j:=Z 6 0 6 (W pFp) i; let k:=Z 6 0 6 (W pFp) j; let l:=Z 6 0 6 (W pFp) k; Z 6 0 6 (W pFp) l
lemma pNJ: Aug 2 12 50 6 264 0 6:= let a:=Z 6 0 6 (W pFp) pNI; let b:=Z 6 0 6 (W pFp) a; let c:=Z 6 0 6 (W pFp) b; let d:=Z 6 0 6 (W pFp) c; let e:=Z 6 0 6 (W pFp) d; let f:=Z 6 0 6 (W pFp) e; let g:=Z 6 0 6 (W pFp) f; let h:=Z 6 0 6 (W pFp) g; let i:=Z 6 0 6 (W pFp) h; let j:=Z 6 0 6 (W pFp) i; let k:=Z 6 0 6 (W pFp) j; let l:=Z 6 0 6 (W pFp) k; Z 6 0 6 (W pFp) l
lemma pNK: Aug 5 5 10 0 23 23 2:= Z 2 0 0 (U (W pql)) (W pql)
lemma pNL: Aug 5 5 12 2 26 26 0:= Z 0 2 0 (W prE) pNK
lemma pNM: Aug 5 12 50 20 260 0 8:= let a:=Z 1 1 3 (W pec) ptU; let b:=Z 1 0 4 (W peb) a; let c:=Z 1 0 4 (W peb) b; let d:=Z 23 0 0 (V pNK) (V pNK); let e:=Z 0 4 0 (W c) (V d); let f:=Z 22 2 4 (V pNL) (V e); let g:=Z 20 2 6 (V pNL) f; let h:=Z 18 2 8 (V pNL) g; let i:=Z 16 2 10 (V pNL) h; let j:=Z 14 2 12 (V pNL) i; let k:=Z 12 2 14 (V pNL) j; let l:=Z 10 2 16 (V pNL) k; Z 8 2 18 (V pNL) l
lemma pNN: Aug 5 12 55 22 286 0 6:= Z 6 2 20 (V pNL) pNM
lemma pNO: Aug 3 5 5 2 1 3 7:= Z 7 1 1 (W pdJ) (V pLv)
lemma pNP: Aug 4 5 5 1 2 7 9:= let a:=Z 5 0 1 (W pbP) (W pgL); Z 9 0 1 (W pfl) (V a)
lemma pNQ: Aug 5 5 12 3 23 25 0:= let a:=Z 2 1 0 (U (W pNP)) (W pCK); Z 0 2 1 (U (W pNO)) a
lemma pNR: Aug 1 5 10 0 5 9 0:= matrix_leaf (by decide)
lemma pNS: Aug 2 5 8 3 18 1 0:= Z 0 0 3 (W pde) pij
lemma pNT: Aug 4 5 8 0 23 12 1:= let a:=Z 1 0 0 (W phM) (W phM); Y 12 0 0 (U pAA) (U a)
lemma pNU: Aug 5 10 12 5 49 23 0:= let a:=Z 0 0 3 (W pde) pNS; let b:=Z 3 0 2 (W peb) prF; let c:=Z 3 0 2 (W peb) b; let d:=Z 23 0 0 (W pNT) (W pNT); let e:=Z 0 2 0 (W c) (V d); let f:=Z 23 3 2 (W a) (V e); let g:=Z 0 0 5 (W pNR) (V f); Z 0 0 5 (W pNR) g
lemma pNV: Aug 5 12 20 10 98 0 18:= let a:=Z 21 2 5 (V pNL) (V pNU); Z 18 3 7 (V pNQ) a
lemma pNW: Aug 5 12 50 23 251 0 5:= let a:=Z 16 2 10 (V pNL) pNV; let b:=Z 13 3 12 (V pNQ) a; let c:=Z 11 2 15 (V pNL) b; let d:=Z 9 2 17 (V pNL) c; let e:=Z 7 2 19 (V pNL) d; Z 5 2 21 (V pNL) e
lemma pNX: Aug 2 12 40 9 206 0 2:= Z 2 0 9 (W pNp) pNw
lemma pNY: Aug 2 12 34 5 174 0 7:= let a:=Z 7 0 5 (W pFp) pJp; let b:=Z 7 0 5 (W pFp) a; let c:=Z 7 0 5 (W pFp) b; let d:=Z 7 0 5 (W pFp) c; let e:=Z 7 0 5 (W pFp) d; let f:=Z 7 0 5 (W pFp) e; let g:=Z 7 0 5 (W pFp) f; let h:=Z 7 0 5 (W pFp) g; let i:=Z 7 0 5 (W pFp) h; let j:=Z 7 0 5 (W pFp) i; let k:=Z 7 0 5 (W pFp) j; let l:=Z 7 0 5 (W pFp) k; Z 7 0 5 (W pFp) l
lemma pNZ: Aug 2 12 42 5 222 0 7:= let a:=Z 7 0 5 (W pFp) pNY; let b:=Z 7 0 5 (W pFp) a; let c:=Z 7 0 5 (W pFp) b; let d:=Z 7 0 5 (W pFp) c; let e:=Z 7 0 5 (W pFp) d; let f:=Z 7 0 5 (W pFp) e; let g:=Z 7 0 5 (W pFp) f; Z 7 0 5 (W pFp) g
lemma pOa: Aug 2 12 44 5 234 0 7:= let a:=Z 7 0 5 (W pFp) pNZ; Z 7 0 5 (W pFp) a
lemma pOb: Aug 2 12 46 5 246 0 7:= let a:=Z 7 0 5 (W pFp) pOa; Z 7 0 5 (W pFp) a
lemma pOc: Aug 2 12 30 4 156 0 8:= let a:=Z 8 0 4 (W pFp) pJu; let b:=Z 8 0 4 (W pFp) a; let c:=Z 8 0 4 (W pFp) b; let d:=Z 8 0 4 (W pFp) c; let e:=Z 8 0 4 (W pFp) d; let f:=Z 8 0 4 (W pFp) e; let g:=Z 8 0 4 (W pFp) f; let h:=Z 8 0 4 (W pFp) g; let i:=Z 8 0 4 (W pFp) h; let j:=Z 8 0 4 (W pFp) i; let k:=Z 8 0 4 (W pFp) j; let l:=Z 8 0 4 (W pFp) k; Z 8 0 4 (W pFp) l
lemma pOd: Aug 2 12 42 4 228 0 8:= let a:=Z 8 0 4 (W pFp) pOc; let b:=Z 8 0 4 (W pFp) a; let c:=Z 8 0 4 (W pFp) b; let d:=Z 8 0 4 (W pFp) c; let e:=Z 8 0 4 (W pFp) d; let f:=Z 8 0 4 (W pFp) e; let g:=Z 8 0 4 (W pFp) f; let h:=Z 8 0 4 (W pFp) g; let i:=Z 8 0 4 (W pFp) h; let j:=Z 8 0 4 (W pFp) i; let k:=Z 8 0 4 (W pFp) j; Z 8 0 4 (W pFp) k
lemma pOe: Aug 2 12 44 4 240 0 8:= let a:=Z 8 0 4 (W pFp) pOd; Z 8 0 4 (W pFp) a
lemma pOf: Aug 2 12 46 4 252 0 8:= let a:=Z 8 0 4 (W pFp) pOe; Z 8 0 4 (W pFp) a
lemma pOg: Aug 2 5 9 2 16 6 0:= Z 0 0 2 (W pjH) pbK
lemma pOh: Aug 2 5 10 2 20 6 0:= Z 0 0 2 (W pjH) pOg
lemma pOi: Aug 2 5 8 0 4 8 4:= Z 4 0 0 (V pcT) pAC
lemma pOj: Aug 5 6 8 2 22 16 0:= Z 0 2 0 (W prF) (V ptw)
lemma pOk: Aug 5 10 12 6 48 21 0:= let a:=Z 4 0 1 (W peb) pJi; let b:=Z 4 0 1 (W peb) a; let c:=Z 1 0 1 (W pjH) pbJ; let d:=Z 1 0 1 (W pjH) c; let e:=Z 15 1 2 (W d) (V pOj); let f:=Z 1 0 3 (W pOi) (V e); let g:=Z 17 2 3 (W pOh) (V f); Z 0 1 5 (W b) (V g)
lemma pOl: Aug 1 2 10 0 10 0 1:= matrix_leaf (by decide)
lemma pOm: Aug 10 12 25 27 111 0 27:= let a:=Z 7 0 1 (W poB) poE; let b:=Z 6 0 1 (V pwq) (V a); let c:=Z 9 0 1 (W pOl) (V b); let d:=Z 1 0 2 (W pFF) (V pwT); let e:=Z 21 1 0 (W pAG) (W ptY); let f:=Z 27 3 1 (W pBf) (W e); let g:=Z 0 3 4 (U (W ptq)) (W f); let h:=Z 26 2 7 (W d) (W g); let i:=Z 36 1 9 (W ptp) (W h); let j:=Z 0 1 10 (W c) (U (W i)); let k:=Z 38 5 11 (W pNU) (W j); let l:=Z 32 6 16 (W pOk) k; Z 27 5 22 (W pNU) l
lemma pOn: Aug 2 10 12 3 52 7 0:= let a:=Z 0 0 0 (W pM) pFF; let b:=Z 1 0 2 (W a) (V pwU); let c:=Z 6 0 2 (W pmu) (V b); Z 0 1 2 (W pGU) (V c)
lemma pOo: Aug 2 2 8 0 5 7 1:= Z 1 0 0 (V pk) pAr
lemma pOp: Aug 2 10 10 2 10 7 7:= let a:=Z 1 0 0 (V pk) pOo; let b:=Z 6 0 2 (W poB) pvF; Z 7 0 2 (V a) (V b)
lemma pOq: Aug 2 8 10 2 32 5 2:= let a:=Z 5 1 1 (V pJG) (V pDX); let b:=Z 2 0 2 (W pmc) (V a); Z 2 0 2 (W pmc) b
lemma pOr: Aug 3 6 6 0 20 2 6:= Z 6 0 0 (W paZ) (V pvH)
lemma pOs: Aug 6 6 7 1 2 15 19:= Z 19 0 1 (W pOr) (W pzB)
lemma pOt: Aug 10 10 10 10 2 34 36:= let a:=Z 3 0 3 (W pbf) (V pGG); let b:=Z 1 0 3 (W pbx) (V a); let c:=Z 2 0 1 (W pAE) (W pOs); let d:=Z 18 3 1 (W b) (W c); let e:=Z 28 0 4 (W psG) (W d); let f:=Z 0 3 4 (U (W ptq)) (W e); let g:=Z 25 2 7 (W pOq) (W f); Z 36 1 9 (W ptp) (W g)
lemma pOu: Aug 2 5 5 3 0 2 2:= Z 2 1 2 (W pec) (V pqb)
lemma pOv: Aug 5 5 12 3 24 24 0:= let a:=Z 3 0 0 (W prA) (U (W prA)); Z 0 3 0 (W pOu) a
lemma pOw: Aug 3 4 6 0 6 12 1:= Z 1 0 0 (W pcJ) (W pcJ)
lemma pOx: Aug 1 5 6 0 20 2 0:= matrix_leaf (by decide)
lemma pOy: Aug 5 5 12 2 25 27 0:= let a:=Y 6 0 0 (U pdj) (U pOw); let b:=Y 20 1 0 (U pvZ) (U a); let c:=Y 19 0 1 (U pOx) (U pIs); Z 0 1 1 b (U c)
lemma pOz: Aug 2 5 10 2 5 6 3:= let a:=Z 3 0 2 (W peb) pGc; let b:=Z 3 0 2 (W peb) a; let c:=Z 3 0 2 (W peb) b; Z 3 0 2 (W peb) c
lemma pOA: Aug 2 5 8 1 16 7 0:= Z 0 0 1 (W pcT) pep
lemma pOB: Aug 5 6 7 0 23 3 11:= Z 11 0 0 (W pgB) (W poM)
lemma pOC: Aug 5 10 10 5 41 2 16:= let a:=Z 0 0 1 (W pcT) pOA; let b:=Z 0 3 0 (W ptU) (V pOB); let c:=Z 13 0 3 (W prm) (V b); let d:=Z 2 1 3 (W pJi) (V c); Z 16 1 4 (W a) (V d)
lemma pOD: Aug 2 12 14 4 67 0 7:= Z 7 1 3 (V pGT) pNs
lemma pOE: Aug 1 10 12 0 50 7 0:= matrix_leaf (by decide)
lemma pOF: Aug 2 8 8 2 8 4 6:= let a:=Z 3 1 1 (V pdo) (V poD); Z 6 0 2 (W poB) (V a)
lemma pOG: Aug 8 10 10 10 35 2 24:= let a:=Z 2 0 2 (W py) psO; let b:=Z 0 1 2 (W pdo) (V a); let c:=Z 3 0 3 (W pbT) (V b); let d:=Z 0 0 1 (W pcU) (V peq); let e:=Z 16 1 4 (W d) (W poW); let f:=Z 23 3 5 (W c) (W e); let g:=Z 0 0 8 (W poQ) (U (W f)); let h:=Z 0 0 8 (W poQ) (U g); Z 24 2 8 (W pOq) (W h)
lemma pOH: Aug 10 11 12 18 41 32 0:= let a:=Z 6 0 2 (W poB) pOF; let b:=Z 4 1 2 (V psq) (V a); let c:=Z 7 0 3 (W pOl) (V b); let d:=Z 7 0 3 (W pto) c; let e:=Z 1 0 5 (W pkl) (V pEQ); let f:=Z 1 0 5 (W pkl) e; let g:=Z 1 0 5 (W pGj) (V f); let h:=Z 30 5 10 (W g) (W pOG); let i:=Z 25 0 15 (W pmL) (V h); Z 0 3 15 (W d) (W i)
lemma pOI: Aug 12 18 20 40 0 70 57:= let a:=Z 0 0 0 (W pM) pNA; let b:=Z 0 0 7 (W a) (V pmF); let c:=Z 1 0 7 (W pEJ) (V b); let d:=Z 1 0 7 (W pEJ) c; let e:=Z 1 0 7 (W pEJ) d; let f:=Z 48 0 18 (W pNB) (W pMm); let g:=Z 42 3 18 (W pNs) (V f); let h:=Z 49 7 21 (W e) (V g); let i:=Z 39 4 28 (W pOD) (V h); let j:=Z 56 0 32 (W pNC) (V i); let k:=Z 48 4 32 (W pNt) (V j); let l:=Z 63 0 36 (W pND) (V k); Z 57 4 36 (W pNu) (V l)
lemma pOJ: Aug 12 30 30 99 0 62 67:= let a:=Z 0 0 2 (W pjH) pjI; let b:=Z 0 0 2 (W pjH) a; let c:=Y 3 0 0 (U ppW) (U ppW); let d:=Z 0 3 0 (W pqc) (V c); let e:=Z 22 2 3 (W b) (V d); let f:=Z 0 0 5 (W pNR) (V e); let g:=Z 0 0 5 (W pNR) f; let h:=Z 20 2 5 (W pOy) (V g); let i:=Z 17 3 7 (V pOv) h; let j:=Z 14 3 10 (V pOv) i; let k:=Z 11 3 13 (V pOv) j; let l:=Z 15 3 10 (V pNQ) pNV; let m:=Z 16 3 7 (W pNQ) (V pMY); let n:=Z 13 3 10 (W pNQ) m; let o:=Z 10 3 13 (W pNQ) n; let p:=Z 7 0 4 (W pNp) pNu; let q:=Z 66 4 40 (W p) (V pOI); let r:=Z 54 10 44 (W pNV) (V q); let s:=Z 68 16 54 (W o) (V r); let t:=Z 51 13 70 (W l) (V s); Z 67 16 83 (W k) (V t)
lemma pOK: Aug 12 40 40 176 0 39 45:= let a:=Z 21 6 27 (W pOk) pOm; let b:=Z 16 5 33 (W pNU) a; let c:=Z 11 5 38 (W pNU) b; let d:=Z 40 3 12 (W pOn) (V pLO); let e:=Z 38 2 15 (W pNr) d; let f:=Z 35 3 17 (W pOn) e; let g:=Z 33 2 20 (W pNr) f; let h:=Z 31 2 22 (W pNr) g; let i:=Z 29 2 24 (W pNr) h; let j:=Z 27 2 26 (W pNr) i; let k:=Z 25 2 28 (W pNr) j; let l:=Z 23 2 30 (W pNr) k; let m:=Z 21 2 32 (W pNr) l; let n:=Z 28 34 99 (W m) (V pOJ); Z 45 43 133 (W c) (V n)
lemma pOL: Aug 12 48 50 221 0 59 42:= let a:=Z 7 0 5 (W pFp) pOb; let b:=Z 7 0 5 (W pFp) a; let c:=Z 8 0 4 (W pFp) pOf; let d:=Z 8 0 4 (W pFp) c; let e:=Z 30 9 176 (W pNX) (V pOK); let f:=Z 43 4 185 (W pOd) (V e); let g:=Z 33 5 189 (W pNZ) (V f); let h:=Z 46 4 194 (W pOe) (V g); let i:=Z 36 5 198 (W pOa) (V h); let j:=Z 49 4 203 (W pOf) (V i); let k:=Z 39 5 207 (W pOb) (V j); let l:=Z 52 4 212 (W d) (V k); Z 42 5 216 (W b) (V l)
lemma pOM: Aug 12 60 62 330 0 18 0:= let a:=Z 6 0 6 (W pFp) pNJ; let b:=Z 6 0 6 (W pFp) a; let c:=Z 6 0 6 (W pFp) b; let d:=Z 6 0 6 (W pFp) c; let e:=Z 6 0 6 (W pFp) d; let f:=Z 6 0 6 (W pFp) e; let g:=Z 6 0 6 (W pFp) f; let h:=Z 6 0 6 (W pFp) g; let i:=Z 6 0 6 (W pFp) h; let j:=Z 6 0 6 (W pFp) i; let k:=Z 4 2 22 (V pNL) pNN; let l:=Z 3 2 23 (V pNL) pNW; let m:=Z 2 0 9 (W pNp) pNX; let n:=Z 2 0 9 (W pNp) m; let o:=Z 2 0 9 (W pNp) n; let p:=Z 2 0 9 (W pNp) o; let q:=Z 2 0 9 (W pNp) p; let r:=Z 50 9 221 (W q) (V pOL); let s:=Z 21 23 230 (W pNW) (V r); let t:=Z 33 22 253 (W pNN) (V s); let u:=Z 2 25 275 (W l) (V t); let v:=Z 12 24 300 (W k) (V u); Z 0 6 324 (W j) (V v)
lemma pON: Aug 12 66 68 374 0 0 0:= let a:=Z 13 0 0 (V pNp) pNF; let b:=Z 7 11 330 (W pNx) (V pOM); let c:=Z 0 0 341 (W pNF) (V b); let d:=Z 9 11 341 (W pNy) (V c); let e:=Z 0 0 352 (W a) (V d); let f:=Z 11 11 352 (W pNz) (V e); Z 0 11 363 (W pNz) f
lemma pOO: Aug 4 4 6 0 12 12 0:= Z 0 0 0 (W pnA) (W pnA)
lemma pOP: Aug 4 6 8 0 24 0 12:= Z 12 0 0 (V pOO) (V pOO)
lemma pOQ: Aug 6 8 8 3 2 18 21:= let a:=Z 6 1 2 (W pDJ) (W pIW); Z 21 0 3 (W pOP) (W a)
lemma pOR: Aug 6 8 9 3 2 21 21:= Z 21 0 3 (W pOP) (W pLt)
lemma pOS: Aug 3 4 5 1 6 3 4:= Z 4 1 0 (W pn) (V pfI)
lemma pOT: Aug 4 5 6 1 9 13 1:= Z 1 0 1 (W pgJ) (W peR)
lemma pOU: Aug 5 5 6 1 10 10 6:= let a:=Z 3 0 0 (V pwg) (V prJ); Y 10 0 1 (U a) (U pHY)
lemma pOV: Aug 6 17 33 24 34 69 21:= let a:=Z 15 3 3 (V pOQ) (V pOQ); let b:=Z 18 3 3 (V pOR) (V pOR); let c:=Z 36 6 6 (V a) (V b); let d:=Z 18 3 3 pOQ pOR; let e:=Z 6 0 1 (W pry) (W pOS); let f:=Z 8 1 1 (W e) (W pOT); let g:=Z 19 1 2 (W pKW) (W f); let h:=Z 9 0 1 (W pKV) (V pLN); let i:=Z 9 1 1 (W puF) (V pOU); let j:=Z 20 1 2 (W h) (W i); let k:=Z 15 3 3 (V g) (V j); let l:=Z 33 6 6 (V d) (V k); Z 21 12 12 (V c) l
lemma pOW: Aug 4 6 8 2 22 0 9:= Z 9 1 1 (W phT) (W phT)
lemma pOX: Aug 6 8 8 2 0 21 22:= Z 22 0 2 (W pOP) (W pOW)
lemma pOY: Aug 4 6 8 1 22 0 11:= Z 11 0 1 (V pOO) (V phT)
lemma pOZ: Aug 6 8 8 3 2 19 20:= Z 20 1 2 (W pOY) (W pKY)
lemma pPa: Aug 6 8 9 2 0 24 22:= let a:=Z 12 1 1 (W pLT) (W pLT); Z 22 0 2 (W pOP) (W a)
lemma pPb: Aug 3 4 5 0 0 5 8:= Z 8 0 0 (W pob) (V pqp)
lemma pPc: Aug 3 4 5 0 0 10 4:= Z 4 0 0 (W pqn) (V pCa)
lemma pPd: Aug 4 5 6 0 15 12 0:= Z 0 0 0 (W pPb) (W pPc)
lemma pPe: Aug 5 6 8 1 21 1 14:= Z 14 0 1 (W pPd) (W pgN)
lemma pPf: Aug 6 8 9 2 3 24 20:= Z 20 1 1 (W pKW) (W pPe)
lemma pPg: Aug 6 8 8 0 0 24 24:= Z 24 0 0 (W pOP) (W pOP)
lemma pPh: Aug 6 8 9 1 2 24 23:= let a:=Z 12 0 1 (W ptv) (W pLJ); Z 23 0 1 (W pOP) (W a)
lemma pPi: Aug 6 9 9 6 2 17 21:= let a:=Z 7 1 2 (W pzA) (V pLB); let b:=Z 10 2 1 (W pLi) (W pLJ); Z 21 3 3 (W a) (W b)
lemma pPj: Aug 4 4 6 0 9 12 2:= Z 2 0 0 (W pgI) (W phm)
lemma pPk: Aug 6 8 8 2 4 19 21:= let a:=Z 8 0 1 (W pPj) (W pIO); Z 21 1 1 (W pOY) (W a)
lemma pPl: Aug 6 8 10 2 3 26 21:= let a:=Z 15 0 1 (W pAF) (W pLU); Z 21 1 1 (W pOY) (V a)
lemma pPm: Aug 5 6 8 3 19 1 11:= Z 11 1 2 (W pLT) (W pLB)
lemma pPn: Aug 5 6 8 2 20 3 11:= let a:=Z 7 0 0 (W peO) (V poh); let b:=Z 3 0 0 (W a) (W pDt); Z 11 0 2 (W b) (W pLi)
lemma pPo: Aug 6 9 16 5 5 41 20:= let a:=Z 18 2 2 (W pLl) (W pPn); Z 20 1 4 (V pPh) (V a)
lemma pPp: Aug 6 8 9 3 5 21 19:= Z 19 1 2 (W pKW) (W pPn)
lemma pPq: Aug 6 9 16 6 7 40 18:= Z 18 3 3 (V pOR) (V pPp)
lemma pPr: Aug 5 6 8 0 24 0 15:= Z 15 0 0 (W pPd) (W pPd)
lemma pPs: Aug 6 8 10 3 2 24 21:= Z 21 0 3 (W pPr) (W pLt)
lemma pPt: Aug 6 34 34 43 45 51 54:= let a:=Z 20 2 2 pOX pOX; let b:=Z 17 2 2 (V pPk) (V pPk); let c:=Z 38 4 4 (V a) (V b); let d:=Z 19 2 2 (V pOX) pPk; let e:=Z 16 3 3 (W pPm) (W pPm); let f:=Z 20 2 6 (V pPl) (V e); let g:=Z 33 4 8 (V d) (V f); let h:=Z 25 8 12 (V c) g; let i:=Z 35 5 6 (V pPo) (V pPq); let j:=Z 19 2 1 (W pLl) (W pPe); let k:=Z 16 3 3 j pPp; let l:=Z 10 0 1 (V pKV) poU; let m:=Z 14 1 1 (W pLU) (W pMw); let n:=Z 24 1 2 (W l) (V m); let o:=Z 21 3 3 (V pPs) n; let p:=Z 39 6 6 (V k) (V o); let q:=Z 26 11 12 (V i) (V p); Z 54 20 23 (V h) (V q)
lemma pPu: Aug 4 4 6 1 9 11 1:= let a:=Z 2 0 0 (W pon) (W pon); let b:=Z 6 0 0 (W phd) (W a); Z 1 0 1 (W b) (W pkS)
lemma pPv: Aug 4 6 9 0 24 2 12:= Z 12 0 0 (V pOO) (V pLp)
lemma pPw: Aug 6 8 9 5 1 21 17:= Z 17 2 3 (W pLl) (W pPm)
lemma pPx: Aug 6 6 9 0 1 26 18:= Z 18 0 0 (W pIm) (W pBi)
lemma pPy: Aug 6 9 9 0 3 26 26:= let a:=Z 8 0 0 (V pdw) pBg; Z 26 0 0 (W a) (V pPx)
lemma pPz: Aug 6 33 35 46 60 50 46:= let a:=Z 9 0 1 (W pKV) (W pPu); let b:=Z 21 1 1 (W pOY) (W a); let c:=Z 17 2 3 (V b) (V pOZ); let d:=Z 35 5 6 (V c) (V pPq); let e:=Z 20 1 1 (W pKW) (W pKW); let f:=Z 17 2 3 e pPp; let g:=Z 9 1 2 (W pLN) (W pLD); let h:=Z 21 0 3 (W pPv) (W g); let i:=Z 18 3 3 (V pPp) h; let j:=Z 35 5 6 (V f) (V i); let k:=Z 24 11 11 (V d) j; let l:=Z 18 3 3 (V pPp) (V pPp); let m:=Z 19 2 5 (V pPf) (V pPw); let n:=Z 31 6 7 (V l) (V m); let o:=Z 21 5 0 (V pPw) pPy; let p:=Z 9 0 1 (W ppX) (V pLN); let q:=Z 9 0 0 (V ptu) ptX; let r:=Z 3 0 2 (V pPb) (V pNO); let s:=Y 1 0 2 (U q) (U r); let t:=Z 23 1 2 (W p) (W s); let u:=Z 18 3 3 (V pPp) (V t); let v:=Z 37 5 6 (V o) (V u); let w:=Z 26 13 11 (V n) (V v); Z 46 22 24 (V k) (V w)
lemma pPA: Aug 6 8 8 1 2 21 23:= let a:=Z 9 0 1 (W ppX) (V pBD); Z 23 0 1 (W pOP) (W a)
lemma pPB: Aug 3 6 8 0 22 1 9:= Z 9 0 0 (V pvI) (V pIl)
lemma pPC: Aug 6 6 8 0 2 22 18:= Z 18 0 0 (W pBh) (W pBh)
lemma pPD: Aug 6 8 9 0 3 27 22:= Z 22 0 0 (W pPB) (V pPC)
lemma pPE: Aug 5 6 8 4 18 3 8:= Z 8 0 4 (W pLp) (W pBz)
lemma pPF: Aug 6 8 9 6 3 18 16:= Z 16 2 4 (W pLl) (W pPE)
lemma pPG: Aug 4 5 6 3 10 7 1:= Z 1 1 2 (W pEB) (W pLx)
lemma pPH: Aug 6 9 9 9 3 14 16:= let a:=Z 5 2 3 (W pKH) (V pPG); let b:=Z 9 3 1 (W pPG) (W pLJ); Z 16 5 4 (W a) (W b)
lemma pPI: Aug 6 34 35 50 41 46 48:= let a:=Z 21 1 0 (V pPA) pPD; let b:=Z 12 0 0 (V pOO) (V pPd); let c:=Z 13 0 0 (W ptv) ptw; let d:=Z 27 0 0 (W b) (W c); let e:=Z 24 1 0 (V pPh) (V d); let f:=Z 49 1 1 (V a) (V e); let g:=Z 13 3 6 (V pOZ) pPF; let h:=Z 15 1 9 (V pPh) pPH; let i:=Z 28 9 10 (V g) (V h); let j:=Z 26 2 19 (V f) i; let k:=Z 15 3 6 (V pOR) (V pPF); let l:=Z 32 5 9 (V pPo) (V k); let m:=Z 26 0 0 pPy pPy; let n:=Z 8 6 9 (V pPi) (V pPH); let o:=Z 37 0 15 (V m) (V n); let p:=Z 20 14 15 (V l) (V o); Z 48 21 29 (V j) (V p)
lemma pPJ: Aug 6 67 69 190 190 0 0:= let a:=Z 18 2 3 (V pOX) pOZ; let b:=Z 22 2 2 (V pPa) (V pPf); let c:=Z 37 5 4 (V a) (V b); let d:=Z 23 0 1 pPg pPh; let e:=Z 7 2 2 (V pMQ) (V pMQ); let f:=Z 5 3 4 (W pLs) (W pBz); let g:=Z 11 4 7 (W e) (W f); let h:=Z 6 11 6 (V g) (V pPi); let i:=Z 31 1 17 (V d) (V h); let j:=Z 22 9 18 (V c) i; let k:=Z 42 24 27 (V pOV) (V j); let l:=Z 0 51 43 (V k) (V pPt); let m:=Z 0 46 50 (V pPz) (V pPI); Z 0 94 96 (V l) (V m)
lemma pPK: Aug 12 67 69 380 0 0 0:= X 0 190 190 pPJ pPJ
lemma pPL: Aug 5 6 7 1 18 1 14:= Z 14 0 1 (W pLQ) (W pgN)
lemma pPM: Aug 4 6 7 0 21 0 12:= Z 12 0 0 (W pIl) (V pOO)
lemma pPN: Aug 6 7 8 2 1 20 19:= Z 19 0 2 (W pPM) (W pgO)
lemma pPO: Aug 7 8 12 3 43 37 0:= let a:=Z 9 0 0 (V pMG) (V pvI); let b:=Z 18 0 1 (W a) (W pPL); Z 0 1 2 (W b) (W pPN)
lemma pPP: Aug 8 12 14 6 74 0 40:= Z 40 3 3 (W pPO) (W pPO)
lemma pPQ: Aug 4 4 6 0 8 16 0:= Z 0 0 0 (W poc) (W poc)
lemma pPR: Aug 2 2 5 0 0 5 2:= Z 2 0 0 pN peW
lemma pPS: Aug 2 5 5 0 0 5 5:= Z 5 0 0 (V pPR) (V pyO)
lemma pPT: Aug 4 5 10 0 25 20 0:= Z 0 0 0 (V pqr) (V prd)
lemma pPU: Aug 4 10 10 0 50 0 20:= Z 20 0 0 (V pPT) (V pPT)
lemma pPV: Aug 2 5 10 0 25 10 0:= let a:=Z 0 0 0 (W peW) (V pfd); let b:=Z 4 0 0 (W pnT) (V a); Z 0 0 0 (V pnV) (V b)
lemma pPW: Aug 2 10 10 0 50 0 10:= Z 10 0 0 (V pPV) (V pPV)
lemma pPX: Aug 1 10 10 0 50 0 5:= matrix_leaf (by decide)
lemma pPY: Aug 2 10 10 0 50 1 9:= let a:=Z 0 0 0 pee pqo; let b:=Z 4 0 0 (V pbO) (V piZ); let c:=Z 1 0 0 (V b) (V pvd); Z 9 0 0 (V a) (V c)
lemma pPZ: Aug 3 10 10 0 50 1 14:= X 50 0 0 pPX pPY
lemma pQa: Aug 5 10 10 0 50 1 24:= X 50 0 0 pPW pPZ
lemma pQb: Aug 9 10 12 1 59 52 0:= let a:=Z 5 0 0 (V pnO) pPS; let b:=Z 4 0 1 (V pnO) puZ; let c:=Z 8 0 1 (V a) (V b); let d:=X 50 0 0 pPU pQa; Z 0 1 0 (W c) (V d)
lemma pQc: Aug 4 10 10 0 50 1 19:= X 50 0 0 pPW pPY
lemma pQd: Aug 8 10 12 1 59 46 0:= let a:=Z 5 0 0 (V pnO) (V pnO); let b:=Z 7 0 1 (V a) (V pvc); let c:=X 50 0 0 pPU pQc; Z 0 1 0 (W b) (V c)
lemma pQe: Aug 4 6 9 1 25 0 11:= Z 11 0 1 (V pOO) (V pLT)
lemma pQf: Aug 6 9 10 1 1 29 25:= Z 25 1 0 (W pQe) (V pPx)
lemma pQg: Aug 9 10 12 2 58 50 0:= Z 0 1 1 (W pQf) (W pQf)
lemma pQh: Aug 10 12 17 3 96 0 57:= Z 57 1 2 (W pQd) (W pQg)
lemma pQi: Aug 12 17 34 17 0 183 82:= let a:=Z 10 1 1 (V phT) (V puF); let b:=Z 6 0 2 (W pPQ) (V pLy); let c:=Z 0 2 2 (V a) (V b); let d:=Z 48 4 1 (W c) (V pQb); let e:=Z 69 6 5 (W pPP) (W d); let f:=Z 93 3 3 (W pQh) (W pQh); Z 82 11 6 (V e) f
lemma pQj: Aug 12 34 34 34 0 164 166:= Z 166 17 17 (V pQi) (V pQi)
lemma pQk: Aug 6 8 10 1 1 29 22:= let a:=Z 18 0 0 (W pIm) (W pBh); Z 22 1 0 (W pOY) (V a)
lemma pQl: Aug 8 10 12 2 58 44 0:= Z 0 1 1 (W pQk) (W pQk)
lemma pQm: Aug 10 12 16 4 88 0 56:= Z 56 2 2 (W pQl) (W pQl)
lemma pQn: Aug 12 16 17 10 0 90 82:= let a:=Z 34 3 3 (V pPO) (V pPO); Z 82 6 4 (W a) (W pQm)
lemma pQo: Aug 8 12 17 5 95 0 41:= Z 41 3 2 (W pPO) (V pQl)
lemma pQp: Aug 10 12 17 2 98 0 58:= Z 58 1 1 (W pQd) (W pQb)
lemma pQq: Aug 12 17 18 7 0 99 93:= Z 93 5 2 (W pQo) (W pQp)
lemma pQr: Aug 4 6 7 1 19 0 11:= Z 11 0 1 (W pIl) (V phT)
lemma pQs: Aug 3 4 6 1 7 7 2:= Z 2 0 1 (V pcJ) (W pkh)
lemma pQt: Aug 6 7 8 3 4 17 17:= let a:=Z 6 1 1 (W pQs) (W pKF); Z 17 1 2 (W pQr) (W a)
lemma pQu: Aug 4 6 7 1 14 1 13:= Z 13 0 1 (W poL) (V pDJ)
lemma pQv: Aug 7 8 12 7 39 28 0:= let a:=Z 9 1 2 (W pyV) (V pLu); let b:=Z 11 1 3 (W pQu) (W a); Z 0 3 4 (W pQt) (W b)
lemma pQw: Aug 5 6 7 2 15 2 13:= Z 13 1 1 (W pLI) (W pgN)
lemma pQx: Aug 5 6 7 1 17 3 13:= Z 13 0 1 (W pMC) (W pLT)
lemma pQy: Aug 7 9 12 7 46 28 0:= let a:=Z 14 1 2 (W puH) (W pQw); let b:=Z 14 3 1 (W pKI) (W pQx); Z 0 3 4 (W a) (W b)
lemma pQz: Aug 12 17 17 17 0 78 82:= let a:=Z 21 7 7 (V pQv) (V pQy); Z 82 14 3 (W a) (W pQh)
lemma pQA: Aug 12 17 34 34 0 164 61:= Z 61 17 17 (V pQz) (V pQz)
lemma pQB: Aug 8 9 12 3 45 47 0:= Z 0 0 3 (W pPD) (W pqf)
lemma pQC: Aug 6 6 6 0 3 14 19:= let a:=Z 6 0 0 (W pbP) (V phM); let b:=Z 13 0 0 (W pgh) (V a); X 3 0 0 pAD b
lemma pQD: Aug 6 9 9 0 9 20 28:= let a:=Z 6 0 0 (V pNb) (V pvH); let b:=Z 14 0 0 (W pgC) (V pQC); Z 28 0 0 (W a) (V b)
lemma pQE: Aug 3 4 6 0 0 9 6:= Z 6 0 0 (W phd) pnA
lemma pQF: Aug 6 9 9 9 0 13 19:= let a:=Z 2 1 5 (V pyV) (V pax); let b:=Z 11 0 0 (V puL) puN; let c:=Z 4 1 2 (W phe) (V pnP); let d:=Z 6 0 3 (V pQE) (V c); let e:=X 0 0 3 b d; Y 13 6 3 (U a) e
lemma pQG: Aug 12 17 17 17 0 77 83:= let a:=Z 0 0 9 (W pQD) (U (W pQF)); let b:=Z 36 3 9 (W pQB) (W a); Z 83 5 12 (W pQo) (W b)
lemma pQH: Aug 12 34 34 51 0 142 149:= let a:=Z 60 17 17 (V pQG) (V pQG); Z 149 17 34 (V pQi) (V a)
lemma pQI: Aug 6 8 8 4 0 18 20:= Z 20 2 2 (W pOW) (W pOW)
lemma pQJ: Aug 8 8 12 4 41 42 0:= let a:=Z 9 0 0 (W pPj) (W pPj); let b:=Z 24 0 0 (W pOP) (W a); Z 0 0 4 (W b) (U (W pQI))
lemma pQK: Aug 8 12 16 8 84 0 37:= Z 37 4 4 (W pQJ) (W pQJ)
lemma pQL: Aug 8 9 12 5 45 41 0:= Z 0 2 3 (W pPf) (W pOR)
lemma pQM: Aug 12 16 17 18 0 77 74:= let a:=Z 40 5 5 (W pQL) (W pQL); Z 74 8 10 (W pQK) (W a)
lemma pQN: Aug 2 4 6 0 13 4 1:= Z 1 0 0 (W pcS) (V peP)
lemma pQO: Aug 4 6 6 1 13 1 12:= Z 12 0 1 (W pQN) (V pzA)
lemma pQP: Aug 6 9 12 6 47 24 0:= let a:=Z 13 2 1 (W phU) (W pLU); let b:=Z 11 1 2 (W pQO) (W pJl); Z 0 3 3 (W a) (W b)
lemma pQQ: Aug 9 12 16 7 83 0 46:= Z 46 6 1 (W pQP) (V pQb)
lemma pQR: Aug 8 10 12 5 50 42 0:= Z 0 2 3 (W pPl) (W pPs)
lemma pQS: Aug 4 6 10 1 30 2 9:= Z 9 0 1 (V pvJ) (V pgN)
lemma pQT: Aug 6 6 6 0 2 15 19:= Y 15 0 0 (U pMe) (U pMf)
lemma pQU: Aug 6 10 10 1 6 24 30:= let a:=Z 15 0 0 (W pNk) (V pQT); Z 30 1 0 (W pQS) (V a)
lemma pQV: Aug 5 6 10 1 29 1 13:= Z 13 1 0 (W pLT) pBi
lemma pQW: Aug 5 6 6 3 15 0 10:= Z 10 1 2 (W pep) (W pLi)
lemma pQX: Aug 5 6 10 5 25 0 8:= Z 8 2 3 (W pLi) pQW
lemma pQY: Aug 6 10 10 6 1 21 24:= Z 24 1 5 (W pQV) (W pQX)
lemma pQZ: Aug 10 10 12 7 48 51 0:= Z 0 1 6 (W pQU) (U (W pQY))
lemma pRa: Aug 12 18 18 18 0 83 87:= let a:=Z 40 4 2 (V pQJ) (V pQl); let b:=Z 43 5 7 (W pQR) (W pQZ); Z 87 6 12 (W a) (W b)
lemma pRb: Aug 12 18 34 40 0 155 61:= let a:=Z 33 3 12 (W pQB) (W pLk); let b:=Z 68 7 15 (W pQQ) (W a); Z 61 22 18 (V b) (V pRa)
lemma pRc: Aug 12 16 18 12 0 93 80:= Z 80 8 4 (W pQK) (W pQm)
lemma pRd: Aug 4 4 8 0 14 16 1:= Z 1 0 0 (W pge) (W pge)
lemma pRe: Aug 4 4 8 0 16 16 0:= Z 0 0 0 (W pfh) (W pfh)
lemma pRf: Aug 4 6 8 1 23 14 0:= Z 0 1 0 (W psv) (V pBh)
lemma pRg: Aug 8 10 12 3 57 42 0:= let a:=Z 8 0 0 pfh pge; let b:=Z 6 1 0 (W pen) (V pge); let c:=Z 11 0 1 (V pfj) (V b); let d:=Z 14 0 1 (V a) (V c); let e:=Z 22 1 1 (W pRf) (W pRf); let f:=Z 28 0 2 (W psz) (W e); Z 0 1 2 (W d) (W f)
lemma pRh: Aug 12 18 18 9 0 96 97:= let a:=Z 38 4 3 (W pQJ) (V pRg); let b:=Z 58 1 1 (W pQb) (W pQb); Z 97 7 2 (W a) (W b)
lemma pRi: Aug 12 18 34 21 0 177 84:= Z 84 12 9 (V pRc) (V pRh)
lemma pRj: Aug 12 18 34 30 0 163 75:= Z 75 12 18 (V pRc) pRa
lemma pRk: Aug 12 68 138 391 0 414 0:= let a:=Z 83 10 7 (V pQn) pQq; let b:=Z 147 17 34 (V a) (V pQA); let c:=Z 113 34 51 (V pQj) b; let d:=Z 64 10 18 pQn pQM; let e:=Z 127 28 40 (V d) (V pRb); let f:=Z 74 51 68 (V pQH) (V e); let g:=Z 191 85 119 (V c) (V f); let h:=Z 115 34 51 pQj pQH; let i:=Z 156 21 21 (V pRi) (V pRi); let j:=Z 133 30 30 (V pRj) (V pRj); let k:=Z 108 42 60 (V i) (V j); let l:=Z 204 85 102 (V h) (V k); Z 0 204 187 (V g) l
lemma pRl: Aug 12 18 34 14 0 186 92:= Z 92 7 7 (V pQq) (V pQq)
lemma pRm: Aug 12 34 36 28 0 184 172:= Z 172 14 14 (V pRl) (V pRl)
lemma pRn: Aug 12 18 35 16 0 189 90:= Z 90 7 9 (V pQq) pRh
lemma pRo: Aug 12 35 36 32 0 180 173:= Z 173 16 16 (V pRn) (V pRn)
lemma pRp: Aug 4 6 6 1 16 0 11:= Z 11 0 1 (W pIl) (W pyV)
lemma pRq: Aug 6 6 8 2 0 22 15:= Z 15 1 1 (W pRp) (W pRp)
lemma pRr: Aug 6 8 12 2 44 33 0:= Z 0 0 2 (W pPC) (W pRq)
lemma pRs: Aug 6 6 8 0 2 26 15:= Z 15 0 0 (W pMf) (W pMf)
lemma pRt: Aug 6 8 10 2 2 28 20:= Z 20 1 1 (W pPe) (W pPe)
lemma pRu: Aug 12 18 34 31 0 169 70:= let a:=Z 42 2 2 (W pRr) (V pQl); let b:=Z 24 2 0 (W pLz) (V pRs); let c:=Z 0 2 2 (W b) (W pRt); let d:=Z 46 4 5 (W c) (W pQR); let e:=Z 82 4 9 (W a) (W d); Z 70 13 18 (V e) (V pRa)
lemma pRv: Aug 3 6 6 0 18 0 9:= Z 9 0 0 (V pMG) (V pMG)
lemma pRw: Aug 6 6 7 0 1 20 18:= Z 18 0 0 (W pRv) (W pBh)
lemma pRx: Aug 6 7 9 1 2 25 19:= let a:=Z 7 0 1 (V pdw) (V pyV); Z 19 1 0 (W a) (V pRw)
lemma pRy: Aug 5 6 7 2 19 1 11:= Z 11 0 2 (W ptv) (W pLi)
lemma pRz: Aug 7 9 12 3 48 38 0:= let a:=Z 19 0 2 (W pPM) (W pRy); Z 0 1 2 (W pRx) (W a)
lemma pRA: Aug 4 6 7 0 21 14 0:= Z 0 0 0 (W pQE) (W pfj)
lemma pRB: Aug 4 7 10 0 35 0 14:= let a:=Z 0 0 0 (W pnA) (W pfh); Z 14 0 0 (V a) (V pRA)
lemma pRC: Aug 5 7 10 3 32 0 13:= let a:=Z 2 1 2 puZ prE; Y 0 3 0 (U a) (U puS)
lemma pRD: Aug 9 10 12 3 57 48 0:= let a:=Y 32 0 3 (U pRB) (U pRC); Z 0 0 3 (W puU) (W a)
lemma pRE: Aug 9 12 17 6 95 0 45:= Z 45 3 3 (W pRz) (V pRD)
lemma pRF: Aug 12 17 18 12 0 90 89:= Z 89 6 6 (W pRE) (W pRE)
lemma pRG: Aug 8 9 12 6 45 38 0:= let a:=Z 10 0 1 (W poM) (W puF); let b:=Z 23 2 1 (W pLz) (W a); let c:=Z 12 1 1 (V pDJ) (V pDJ); let d:=Z 15 0 1 (W pvJ) (W pEp); let e:=Z 15 2 1 (W c) (W d); Z 0 3 3 (W b) (W e)
lemma pRH: Aug 9 12 18 9 95 0 42:= Z 42 6 3 (W pRG) (V pRD)
lemma pRI: Aug 6 8 8 4 4 16 19:= Z 19 2 2 (W pKY) (W pKY)
lemma pRJ: Aug 4 4 6 1 5 13 2:= let a:=Z 10 0 0 (U (W peP)) (W peP); Z 2 1 0 (W pcA) (V a)
lemma pRK: Aug 4 4 5 0 2 13 4:= Z 4 0 0 (W pKZ) (W pDe)
lemma pRL: Aug 4 5 6 0 17 8 2:= Z 2 0 0 (W pgJ) (W pRK)
lemma pRM: Aug 5 6 9 1 24 1 14:= Z 14 0 1 (W pPd) (V pLJ)
lemma pRN: Aug 6 9 10 2 2 28 23:= Z 23 1 1 (W pRM) (W pRM)
lemma pRO: Aug 9 10 12 4 56 46 0:= Z 0 2 2 (W pRN) (W pRN)
lemma pRP: Aug 9 12 18 9 97 0 41:= Z 41 5 4 (W pQL) (V pRO)
lemma pRQ: Aug 12 18 35 37 0 168 63:= let a:=Z 0 4 4 (W pRI) (W pRI); let b:=Z 9 1 1 (W puF) (W puF); let c:=Z 20 2 2 (W pOW) (W b); let d:=Z 13 0 1 (V ppX) (V pRJ); let e:=Z 2 0 2 (W pKZ) (W plL); let f:=Z 0 1 2 (W pgE) (W e); let g:=Z 14 0 3 (W pRL) (W f); let h:=Z 12 1 3 (W d) (W g); let i:=Z 0 4 4 (W c) (W h); let j:=Z 24 8 8 (W a) (V i); let k:=Z 80 16 3 (W j) (W pQh); let l:=Z 88 9 9 (W pRP) (W pRP); Z 63 19 18 (V k) (V l)
lemma pRR: Aug 12 35 36 67 0 135 138:= let a:=Z 86 9 9 (W pRH) (W pRH); let b:=Z 72 12 18 (V pRF) (V a); Z 138 30 37 (V b) (V pRQ)
lemma pRS: Aug 9 12 17 8 87 0 45:= Z 45 7 1 (W pQy) (V pQb)
lemma pRT: Aug 12 18 34 23 0 172 83:= let a:=Z 79 8 8 (W pRS) (W pRS); Z 83 7 16 (V pQq) (V a)
lemma pRU: Aug 12 138 140 805 0 0 0:= let a:=Z 152 28 32 (V pRm) (V pRo); let b:=Z 138 31 31 (V pRu) (V pRu); let c:=Z 73 62 67 (V b) (V pRR); let d:=Z 216 60 129 (V a) (V c); let e:=Z 149 23 23 (V pRT) (V pRT); let f:=Z 134 46 32 (V e) (V pRo); let g:=Z 115 40 40 (V pRb) (V pRb); let h:=Z 55 80 67 (V g) (V pRR); let i:=Z 175 78 147 (V f) (V h); let j:=Z 0 189 225 (V d) (V i); Z 0 391 414 (V pRk) (V j)
lemma pRV: M 1 2 3 0 0 0 0 1 0 0 0:= P (by decide)
lemma pRW: M 3 1 3 0 0 1 2 1 0 2 0:= Q (by decide)
lemma pRX: M 3 3 3 0 3 1 3 1 0 3 0:= I 3 0 0 pR (N 1 1 3 0 pcE)
lemma pRY: M 1 3 2 0 2 0 0 1 0 0 5:= P (by decide)
lemma pRZ: M 2 1 3 0 1 2 0 1 3 0 0:= Q (by decide)
lemma pSa: M 2 2 1 0 0 0 2 1 3 1 1:= R (by decide)
lemma pSb: M 2 1 3 0 1 2 0 1 5 0 0:= Q (by decide)
lemma pSc: M 2 2 1 0 0 0 2 1 5 1 1:= R (by decide)
lemma pSd: M 7 6 7 6 9 2 11 1 0 0 0:= let a:=K 2 0 0 peC pJ; let b:=I 0 0 0 pRV a; let c:=J 1 0 0 b pRW; let d:=J 1 0 0 c pRX; let e:=I 2 0 0 pRY (N 1 1 0 5 (V pO)); let f:=K 4 0 0 pP e; let g:=J 0 0 0 f (N 1 0 3 3 (U pqp)); let h:=K 7 0 0 d g; let i:=K 2 0 0 pSa (N 1 3 1 2 (W pb)); let j:=K 2 0 0 (N 1 3 1 0 (W pb)) i; let k:=J 2 0 0 pRZ j; let l:=K 2 0 0 pSc (N 1 5 1 2 (W pb)); let m:=K 2 0 0 (N 1 5 1 0 (W pb)) l; let n:=J 2 0 0 pSb m; let o:=I 1 0 0 k n; let p:=J 1 0 3 o (N 1 3 3 0 (U (V pfE))); let q:=K 4 3 3 p (N 1 3 0 3 (W ppo)); I 9 0 6 h q
lemma pSe: M 1 3 3 0 3 0 0 1 0 6 0:= P (by decide)
lemma pSf: M 1 3 3 0 3 0 0 1 0 9 0:= P (by decide)
lemma pSg: Aug 3 4 6 1 13 1 3:= Z 3 0 1 (W pbO) pHd
lemma pSh: Aug 1 2 3 0 0 0 2:= matrix_leaf (by decide)
lemma pSi: M 2 1 3 0 1 2 0 1 9 0 0:= Q (by decide)
lemma pSj: M 2 2 1 0 0 0 2 1 9 1 1:= R (by decide)
lemma pSk: M 2 1 3 0 1 2 0 1 13 0 0:= Q (by decide)
lemma pSl: M 2 2 1 0 0 0 2 1 13 1 1:= R (by decide)
lemma pSm: M 8 6 7 2 18 2 18 1 7 0 0:= let a:=J 0 0 0 pzx (N 1 7 2 0 (U pSh)); let b:=K 2 0 0 pSj (N 1 9 1 2 (W pb)); let c:=K 2 0 0 (N 1 9 1 0 (W pb)) b; let d:=J 2 0 0 pSi c; let e:=I 1 0 0 a d; let f:=J 1 0 1 e (N 1 7 3 0 (U (V pnh))); let g:=K 9 1 0 f (N 1 7 0 3 (W ppX)); let h:=J 0 0 0 pDm (N 1 11 2 0 (U pSh)); let i:=K 2 0 0 pSl (N 1 13 1 2 (W pb)); let j:=K 2 0 0 (N 1 13 1 0 (W pb)) i; let k:=J 2 0 0 pSk j; let l:=I 1 0 0 h k; let m:=J 1 0 1 l (N 1 11 3 0 (U (V pnh))); let n:=K 9 1 0 m (N 1 11 0 3 (W ppX)); I 18 1 1 g n
lemma pSn: Aug 6 7 8 2 2 26 13:= Z 13 1 1 (W pQu) (W pQu)
lemma pSo: M 1 3 2 0 2 0 0 1 0 0 7:= P (by decide)
lemma pSp: M 1 3 3 0 3 0 0 1 0 0 9:= P (by decide)
lemma pSq: M 1 3 2 0 2 0 0 1 0 0 12:= P (by decide)
lemma pSr: M 1 3 3 0 3 0 0 1 0 0 14:= P (by decide)
lemma pSs: Aug 6 7 10 2 2 28 17:= Z 17 1 1 (W pPL) (W pPL)
lemma pSt: M 15 12 10 9 51 0 70 1 0 0 7:= let a:=I 2 0 0 pSo (N 1 1 0 7 (V pO)); let b:=I 3 0 0 pSp (N 1 1 0 9 pgT); let c:=K 4 0 0 a b; let d:=J 0 0 0 c (N 1 0 3 7 (U prv)); let e:=I 14 0 1 d (N 1 3 0 7 (V pgN)); let f:=I 2 0 0 pSq (N 1 1 0 12 (V pO)); let g:=I 3 0 0 pSr (N 1 1 0 14 pgT); let h:=K 4 0 0 f g; let i:=J 0 0 0 h (N 1 0 3 12 (U prv)); let j:=I 14 0 1 i (N 1 3 0 12 (V pgN)); let k:=K 15 1 1 e j; let l:=J 0 2 2 k (N 1 0 6 7 (U pSs)); let m:=Z 13 0 1 (V ppX) (V pDJ); let n:=Z 18 1 0 (W pIS) pQT; let o:=Z 17 1 1 (W m) (V n); let p:=Z 0 2 3 (W o) (W pPs); I 51 4 5 l (N 1 7 0 7 (V p))
lemma pSu: M 3 2 1 0 0 0 3 1 15 0 0:= R (by decide)
lemma pSv: M 3 2 1 0 0 0 3 1 15 0 1:= R (by decide)
lemma pSw: M 2 1 2 0 1 0 0 1 18 0 0:= Q (by decide)
lemma pSx: M 1 2 2 0 1 0 1 1 18 1 0:= P (by decide)
lemma pSy: M 1 2 2 0 1 0 1 1 19 1 0:= P (by decide)
lemma pSz: M 2 3 2 0 2 0 2 1 18 0 0:= let a:=I 1 0 0 pSx pSy; J 0 0 0 pSw a
lemma pSA: M 1 3 2 0 2 0 1 1 20 0 0:= P (by decide)
lemma pSB: M 2 1 2 0 1 0 0 1 21 0 0:= Q (by decide)
lemma pSC: M 1 2 2 0 1 0 1 1 21 1 0:= P (by decide)
lemma pSD: M 1 2 2 0 1 0 1 1 22 1 0:= P (by decide)
lemma pSE: M 8 6 8 0 22 0 24 1 15 0 0:= let a:=K 3 0 0 pSu pSv; let b:=J 0 0 0 a (N 1 15 2 0 (U (V piY))); let c:=K 6 0 0 b (N 1 15 0 2 (U (W pfd))); let d:=J 0 0 0 c (N 1 15 3 0 (U pqp)); let e:=K 9 0 0 d (N 1 15 0 4 (V pIl)); let f:=K 2 0 0 pSz (N 1 18 0 2 (W pO)); let g:=I 1 0 0 pSC pSD; let h:=J 0 0 0 pSB g; let i:=I 2 0 0 pSA h; let j:=K 3 0 0 i (N 1 20 0 2 (U (W pgT))); let k:=I 6 0 0 f j; let l:=J 0 0 0 k (N 1 18 3 0 (U (V pPc))); let m:=K 15 0 0 l (N 1 18 0 4 (W pPd)); I 22 0 0 e m
lemma pSF: Aug 4 6 8 0 20 0 14:= Z 14 0 0 (V ppX) (V ppX)
lemma pSG: Aug 8 9 12 4 45 44 0:= let a:=Z 8 1 1 (W pOT) (W pOT); let b:=Z 26 0 2 (W ppY) (W a); let c:=Z 13 1 1 (W pgN) (W pgN); let d:=Z 18 0 2 (W pSF) (W c); Z 0 2 2 (W b) (W d)
lemma pSH: M 2 1 2 0 1 0 0 1 23 0 0:= Q (by decide)
lemma pSI: M 1 2 2 0 1 0 1 1 23 1 0:= P (by decide)
lemma pSJ: M 1 2 2 0 1 0 1 1 24 1 0:= P (by decide)
lemma pSK: M 1 3 2 0 2 0 1 1 25 0 0:= P (by decide)
lemma pSL: M 2 1 2 0 1 0 0 1 26 0 0:= Q (by decide)
lemma pSM: M 1 2 2 0 1 0 1 1 26 1 0:= P (by decide)
lemma pSN: M 1 2 2 0 1 0 1 1 27 1 0:= P (by decide)
lemma pSO: M 2 1 2 0 1 0 0 1 28 0 0:= Q (by decide)
lemma pSP: M 1 2 2 0 1 0 1 1 28 1 0:= P (by decide)
lemma pSQ: M 1 2 2 0 1 0 1 1 29 1 0:= P (by decide)
lemma pSR: M 1 3 2 0 2 0 1 1 30 0 0:= P (by decide)
lemma pSS: M 2 1 2 0 1 0 0 1 31 0 0:= Q (by decide)
lemma pST: M 1 2 2 0 1 0 1 1 31 1 0:= P (by decide)
lemma pSU: M 1 2 2 0 1 0 1 1 32 1 0:= P (by decide)
lemma pSV: M 10 6 8 0 22 0 30 1 23 0 0:= let a:=I 1 0 0 pSI pSJ; let b:=J 0 0 0 pSH a; let c:=K 2 0 0 b (N 1 23 0 2 (W pO)); let d:=I 1 0 0 pSM pSN; let e:=J 0 0 0 pSL d; let f:=I 2 0 0 pSK e; let g:=K 3 0 0 f (N 1 25 0 2 (U (W pgT))); let h:=I 6 0 0 c g; let i:=J 0 0 0 h (N 1 23 3 0 (U (V pPc))); let j:=K 15 0 0 i (N 1 23 0 4 (W pPd)); let k:=I 1 0 0 pSP pSQ; let l:=J 0 0 0 pSO k; let m:=K 2 0 0 l (N 1 28 0 2 (W pO)); let n:=I 1 0 0 pST pSU; let o:=J 0 0 0 pSS n; let p:=I 2 0 0 pSR o; let q:=K 3 0 0 p (N 1 30 0 2 (U (W pgT))); let r:=I 6 0 0 m q; let s:=J 0 0 0 r (N 1 28 3 0 (U (V pPc))); let t:=K 15 0 0 s (N 1 28 0 4 (W pPd)); I 22 0 0 j t
lemma pSW: Aug 6 8 10 0 0 30 24:= Z 24 0 0 (W pPr) (W pPr)
lemma pSX: Aug 6 6 9 3 0 22 15:= Z 15 0 3 (W pIm) (W pQW)
lemma pSY: M 33 12 17 30 65 0 157 1 0 0 0:= let a:=I 3 0 0 pSe (N 1 1 6 0 (V pcE)); let b:=I 3 0 0 pSf (N 1 1 9 0 (V pcE)); let c:=J 3 0 0 a b; let d:=K 1 0 1 c (N 1 0 6 3 (V pSg)); let e:=I 18 1 1 d (N 1 3 6 0 pQr); let f:=J 0 6 2 pSd e; let g:=J 0 2 2 pSm (N 1 7 6 0 (U (V pSn))); let h:=I 23 8 4 f g; let i:=K 58 12 9 h pSt; let j:=J 0 0 0 pSE (N 1 15 6 0 (U pPg)); let k:=K 44 0 4 j (N 1 15 0 8 (V pSG)); let l:=J 0 0 0 pSV (N 1 23 6 0 (U (V pSW))); let m:=Z 18 0 0 (W pBh) (W ptw); let n:=Z 24 0 0 (W pPv) (V m); let o:=Z 10 1 1 (V phT) (V pLT); let p:=Z 20 2 3 (W o) (V pSX); let q:=Z 0 0 5 (W n) (W p); let r:=K 55 0 5 l (N 1 23 0 8 (W q)); let s:=I 86 4 5 k r; I 65 21 9 i s
lemma pSZ: M 3 3 1 1 0 0 2 1 0 0 17:= R (by decide)
lemma pTa: M 1 3 2 0 2 0 0 1 0 0 21:= P (by decide)
lemma pTb: M 3 3 2 0 2 0 4 1 0 0 21:= I 2 0 0 pTa (N 1 1 0 21 (V pO))
lemma pTc: M 1 3 3 0 3 0 0 1 0 0 23:= P (by decide)
lemma pTd: Aug 3 3 6 0 5 9 2:= Z 2 0 0 (V pcI) (U (W pdE))
lemma pTe: Aug 3 3 6 0 5 11 1:= Z 1 0 0 (W pcI) (W pdv)
lemma pTf: Aug 9 9 12 9 38 42 0:= let a:=Z 5 0 0 (W pTd) (W pTe); let b:=Z 5 0 0 (W pTd) a; let c:=Z 9 0 0 (W pnD) (V pnF); let d:=X 2 0 0 puN c; let e:=Z 14 0 0 (W pgC) (V d); let f:=Z 29 0 0 (W b) (V e); Z 0 0 9 (W f) (U (W pQF))
lemma pTg: M 2 1 2 0 0 0 1 1 0 0 26:= Q (by decide)
lemma pTh: M 1 2 2 0 2 0 0 1 0 1 26:= P (by decide)
lemma pTi: M 2 3 2 0 2 0 2 1 0 0 26:= let a:=I 2 0 0 pTh (N 1 1 1 26 pb); J 0 0 0 pTg a
lemma pTj: M 2 1 3 0 0 0 1 1 0 0 28:= Q (by decide)
lemma pTk: M 2 2 1 0 1 0 1 1 0 1 28:= R (by decide)
lemma pTl: M 1 2 2 0 2 0 0 1 0 1 29:= P (by decide)
lemma pTm: M 2 3 3 0 3 0 2 1 0 0 28:= let a:=I 2 0 0 pTl (N 1 1 1 29 pb); let b:=K 1 0 0 pTk a; J 0 0 0 pTj b
lemma pTn: M 2 1 2 0 0 0 1 1 0 0 31:= Q (by decide)
lemma pTo: M 1 2 2 0 2 0 0 1 0 1 31:= P (by decide)
lemma pTp: M 2 3 2 0 2 0 2 1 0 0 31:= let a:=I 2 0 0 pTo (N 1 1 1 31 pb); J 0 0 0 pTn a
lemma pTq: M 2 1 3 0 0 0 1 1 0 0 33:= Q (by decide)
lemma pTr: M 2 2 1 0 1 0 1 1 0 1 33:= R (by decide)
lemma pTs: M 1 2 2 0 2 0 0 1 0 1 34:= P (by decide)
lemma pTt: M 2 3 3 0 3 0 2 1 0 0 33:= let a:=I 2 0 0 pTs (N 1 1 1 34 pb); let b:=K 1 0 0 pTr a; J 0 0 0 pTq b
lemma pTu: Aug 8 10 12 4 56 40 0:= Z 0 2 2 (W pRt) (W pRt)
lemma pTv: M 16 12 10 8 52 0 78 1 0 0 26:= let a:=I 2 0 0 pTi (N 1 2 0 26 (V pO)); let b:=I 3 0 0 pTm (N 1 2 0 28 pgT); let c:=K 6 0 0 a b; let d:=J 0 0 0 c (N 1 0 3 26 (U pPc)); let e:=I 14 0 1 d (N 1 4 0 26 (V pgN)); let f:=I 2 0 0 pTp (N 1 2 0 31 (V pO)); let g:=I 3 0 0 pTt (N 1 2 0 33 pgT); let h:=K 6 0 0 f g; let i:=J 0 0 0 h (N 1 0 3 31 (U pPc)); let j:=I 14 0 1 i (N 1 4 0 31 (V pgN)); let k:=K 18 1 1 e j; let l:=J 0 2 2 k (N 1 0 6 26 (U pRt)); I 52 4 4 l (N 1 8 0 26 (V pTu))
lemma pTw: Aug 8 10 12 0 60 48 0:= Z 0 0 0 (W pSW) (W pSW)
lemma pTx: M 33 12 19 27 84 0 160 1 0 0 17:= let a:=I 3 0 0 pIo (N 1 1 0 18 pcE); let b:=K 2 1 0 pSZ a; let c:=J 1 1 0 b (N 1 0 3 17 (U pgz)); let d:=I 8 1 1 c (N 1 3 0 17 (V pzA)); let e:=I 3 0 0 pTc (N 1 1 0 23 pgT); let f:=K 4 0 0 pTb e; let g:=J 0 0 0 f (N 1 0 3 21 (U prv)); let h:=I 15 0 0 g (N 1 3 0 21 (V pPd)); let i:=K 17 2 0 d h; let j:=J 0 2 1 i (N 1 0 6 17 (U pRx)); let k:=I 39 3 9 j (N 1 7 0 17 (W pTf)); let l:=K 66 12 8 k pTv; let m:=Z 59 0 1 (W pTw) (W pQb); let n:=Z 94 6 1 (W pRE) (W m); I 84 20 7 l (N 1 16 0 17 (U n))
lemma pTy: M 2 1 2 0 1 0 0 1 33 0 0:= Q (by decide)
lemma pTz: M 1 2 2 0 1 0 1 1 33 1 0:= P (by decide)
lemma pTA: M 1 2 2 0 1 0 1 1 34 1 0:= P (by decide)
lemma pTB: M 2 1 2 0 1 0 0 1 35 0 0:= Q (by decide)
lemma pTC: M 1 2 2 0 1 0 1 1 35 1 0:= P (by decide)
lemma pTD: M 1 2 2 0 1 0 1 1 36 1 0:= P (by decide)
lemma pTE: M 1 3 2 0 2 0 1 1 37 0 0:= P (by decide)
lemma pTF: M 2 1 2 0 1 0 0 1 38 0 0:= Q (by decide)
lemma pTG: M 1 2 2 0 1 0 1 1 38 1 0:= P (by decide)
lemma pTH: M 1 2 2 0 1 0 1 1 39 1 0:= P (by decide)
lemma pTI: M 7 6 4 0 10 0 21 1 33 0 0:= let a:=I 1 0 0 pTz pTA; let b:=J 0 0 0 pTy a; let c:=K 2 0 0 b (N 1 33 0 2 (W pO)); let d:=J 0 0 0 c (N 1 33 3 0 pqn); let e:=I 1 0 0 pTC pTD; let f:=J 0 0 0 pTB e; let g:=K 2 0 0 f (N 1 35 0 2 (W pO)); let h:=I 1 0 0 pTG pTH; let i:=J 0 0 0 pTF h; let j:=I 2 0 0 pTE i; let k:=K 3 0 0 j (N 1 37 0 2 (U (W pgT))); let l:=I 6 0 0 g k; let m:=J 0 0 0 l (N 1 35 3 0 (U (V pPc))); I 10 0 0 d m
lemma pTJ: Aug 5 6 7 0 21 0 15:= Z 15 0 0 (W pLQ) (W pPd)
lemma pTK: M 3 2 1 0 0 0 3 1 40 0 0:= R (by decide)
lemma pTL: M 3 2 1 0 0 0 3 1 40 0 1:= R (by decide)
lemma pTM: M 2 1 2 0 1 0 0 1 43 0 0:= Q (by decide)
lemma pTN: M 1 2 2 0 1 0 1 1 43 1 0:= P (by decide)
lemma pTO: M 1 2 2 0 1 0 1 1 44 1 0:= P (by decide)
lemma pTP: M 2 3 2 0 2 0 2 1 43 0 0:= let a:=I 1 0 0 pTN pTO; J 0 0 0 pTM a
lemma pTQ: M 1 3 2 0 2 0 1 1 45 0 0:= P (by decide)
lemma pTR: M 2 1 2 0 1 0 0 1 46 0 0:= Q (by decide)
lemma pTS: M 1 2 2 0 1 0 1 1 46 1 0:= P (by decide)
lemma pTT: M 1 2 2 0 1 0 1 1 47 1 0:= P (by decide)
lemma pTU: M 8 6 9 0 25 0 24 1 40 0 0:= let a:=K 3 0 0 pTK pTL; let b:=J 0 0 0 a (N 1 40 2 0 (U (V piY))); let c:=K 6 0 0 b (N 1 40 0 2 (U (W pfd))); let d:=J 0 0 0 c (N 1 40 3 0 (U pqp)); let e:=K 2 0 0 pTP (N 1 43 0 2 (W pO)); let f:=I 1 0 0 pTS pTT; let g:=J 0 0 0 pTR f; let h:=I 2 0 0 pTQ g; let i:=K 3 0 0 h (N 1 45 0 2 (U (W pgT))); let j:=I 6 0 0 e i; let k:=J 0 0 0 j (N 1 43 3 0 (U (V pPc))); let l:=I 10 0 0 d k; K 24 0 0 l (N 1 40 0 4 (U (W pPr)))
lemma pTV: Aug 6 8 9 0 0 27 24:= Z 24 0 0 (W pOP) (W pPr)
lemma pTW: M 2 2 1 0 0 0 2 1 48 0 0:= R (by decide)
lemma pTX: M 2 2 1 0 0 0 2 1 48 0 1:= R (by decide)
lemma pTY: M 2 2 1 0 0 0 2 1 50 0 0:= R (by decide)
lemma pTZ: M 2 2 1 0 0 0 2 1 50 0 1:= R (by decide)
lemma pUa: M 2 1 2 0 1 0 0 1 52 0 0:= Q (by decide)
lemma pUb: M 1 2 2 0 1 0 1 1 52 1 0:= P (by decide)
lemma pUc: M 1 2 2 0 1 0 1 1 53 1 0:= P (by decide)
lemma pUd: M 2 1 2 0 1 0 0 1 54 0 0:= Q (by decide)
lemma pUe: M 1 2 2 0 1 0 1 1 54 1 0:= P (by decide)
lemma pUf: M 1 2 2 0 1 0 1 1 55 1 0:= P (by decide)
lemma pUg: M 8 6 8 0 19 4 24 1 48 0 0:= let a:=K 2 0 0 pTW pTX; let b:=K 2 0 0 a (N 1 48 0 2 pk); let c:=K 2 0 0 pTY pTZ; let d:=K 2 0 0 c (N 1 50 0 2 pk); let e:=I 1 0 0 b d; let f:=J 2 0 0 e (N 1 48 2 0 (U phm)); let g:=K 12 0 0 f (N 1 48 0 4 (V pOO)); let h:=I 1 0 0 pUb pUc; let i:=J 0 0 0 pUa h; let j:=K 2 0 0 i (N 1 52 0 2 (W pO)); let k:=I 1 0 0 pUe pUf; let l:=J 0 0 0 pUd k; let m:=K 2 0 0 l (N 1 54 0 2 (W pO)); let n:=I 6 0 0 j m; let o:=J 0 0 0 n (N 1 52 3 0 (U poc)); let p:=K 12 0 0 o (N 1 52 0 4 (V pPj)); I 19 0 0 g p
lemma pUh: Aug 6 8 8 4 0 19 19:= let a:=Z 8 1 2 (W phT) (V pMQ); Z 19 1 3 (W pOY) (W a)
lemma pUi: M 2 1 3 0 2 0 0 1 56 0 0:= Q (by decide)
lemma pUj: M 1 2 2 0 1 0 1 1 56 1 1:= P (by decide)
lemma pUk: M 1 2 2 0 1 0 1 1 57 1 1:= P (by decide)
lemma pUl: M 2 1 3 0 2 0 0 1 58 0 0:= Q (by decide)
lemma pUm: M 1 2 2 0 1 0 1 1 58 1 1:= P (by decide)
lemma pUn: M 1 2 2 0 1 0 1 1 59 1 1:= P (by decide)
lemma pUo: M 3 2 1 0 0 0 3 1 60 0 0:= R (by decide)
lemma pUp: M 3 2 1 0 0 0 3 1 60 0 1:= R (by decide)
lemma pUq: M 3 2 1 0 0 0 3 1 63 0 0:= R (by decide)
lemma pUr: M 3 2 1 0 0 0 3 1 63 0 1:= R (by decide)
lemma pUs: M 10 6 9 1 23 1 29 1 56 0 0:= let a:=I 1 0 0 pUj pUk; let b:=K 2 0 0 (N 1 56 1 0 (U (W pb))) a; let c:=J 0 0 0 pUi b; let d:=I 1 0 0 pUm pUn; let e:=K 2 0 0 (N 1 58 1 0 (U (W pb))) d; let f:=J 0 0 0 pUl e; let g:=I 4 0 0 c f; let h:=J 0 0 0 g (N 1 56 3 0 (U (V pqp))); let i:=K 11 0 1 h (N 1 56 0 3 pRp); let j:=K 3 0 0 pUo pUp; let k:=J 0 0 0 j (N 1 60 2 0 (U (V piY))); let l:=K 6 0 0 k (N 1 60 0 2 (U (W pfd))); let m:=J 0 0 0 l (N 1 60 3 0 (U pqp)); let n:=K 3 0 0 pUq pUr; let o:=J 0 0 0 n (N 1 63 2 0 (U (V piY))); let p:=K 6 0 0 o (N 1 63 0 2 (U (W pfd))); let q:=J 0 0 0 p (N 1 63 3 0 (U pqp)); let r:=I 10 0 0 m q; let s:=K 18 0 0 r (N 1 60 0 4 (U (W pBi))); I 23 1 0 i s
lemma pUt: M 33 12 18 15 87 0 182 1 33 0 0:= let a:=K 21 0 0 pTI (N 1 33 0 4 (U (W pTJ))); let b:=Z 21 0 0 (W pPM) (W pTJ); let c:=J 0 0 0 a (N 1 33 6 0 (U b)); let d:=J 0 0 0 pTU (N 1 40 6 0 (U pTV)); let e:=I 52 0 0 c d; let f:=Z 0 1 1 (V pRM) (V pRM); let g:=Z 44 2 4 (W f) (V pRO); let h:=K 84 0 6 e (N 1 33 0 9 (U (W g))); let i:=J 0 0 4 pUg (N 1 48 6 0 (U pUh)); let j:=K 42 4 1 i (N 1 48 0 8 (V pQd)); let k:=J 0 1 1 pUs (N 1 56 6 0 (U (V pQf))); let l:=K 56 2 2 k (N 1 56 0 9 (W pQg)); let m:=I 93 5 4 j l; I 87 6 9 h m
lemma pUu: Aug 4 5 7 0 20 12 0:= Z 0 0 0 (W pPc) (W pfi)
lemma pUv: Aug 5 5 7 1 13 19 0:= Z 0 1 0 (W puZ) (W pxD)
lemma pUw: Aug 5 9 12 1 51 29 0:= let a:=Z 10 0 0 (W pqr) (V prV); let b:=Z 19 0 1 (W pUu) (V pUv); Z 0 0 1 (W a) (V b)
lemma pUx: Aug 9 12 15 3 87 0 49:= Z 49 1 2 (W pUw) (V pQg)
lemma pUy: Aug 5 6 8 0 20 2 16:= Z 16 0 0 (W pvJ) (W pvJ)
lemma pUz: Aug 3 5 5 0 0 5 10:= Z 10 0 0 (W pzE) (V prv)
lemma pUA: Aug 5 5 6 0 15 15 0:= Z 0 0 0 (U (W pUz)) (W pUz)
lemma pUB: Aug 5 6 9 0 27 0 15:= Z 15 0 0 (W pPd) (V pUA)
lemma pUC: Aug 6 9 10 0 0 30 27:= Z 27 0 0 (W pUB) (W pUB)
lemma pUD: Aug 12 18 18 9 0 95 98:= let a:=Z 20 0 0 (W pSF) (W pUy); let b:=Z 0 0 2 (W a) (W pPa); let c:=Z 36 2 6 (V b) (V pRG); let d:=Z 0 0 0 (W pUC) (W pUC); let e:=Z 59 0 1 (W d) (W pQb); Z 98 8 1 (W c) (W e)
lemma pUE: M 2 1 2 0 0 0 1 1 0 0 36:= Q (by decide)
lemma pUF: M 1 2 2 0 2 0 0 1 0 1 36:= P (by decide)
lemma pUG: M 2 3 2 0 2 0 2 1 0 0 36:= let a:=I 2 0 0 pUF (N 1 1 1 36 pb); J 0 0 0 pUE a
lemma pUH: M 2 1 2 0 0 0 1 1 0 0 38:= Q (by decide)
lemma pUI: M 1 2 2 0 2 0 0 1 0 1 38:= P (by decide)
lemma pUJ: M 2 1 2 0 0 0 1 1 0 0 40:= Q (by decide)
lemma pUK: M 1 2 2 0 2 0 0 1 0 1 40:= P (by decide)
lemma pUL: M 2 1 3 0 0 0 1 1 0 0 42:= Q (by decide)
lemma pUM: M 2 2 1 0 1 0 1 1 0 1 42:= R (by decide)
lemma pUN: M 1 2 2 0 2 0 0 1 0 1 43:= P (by decide)
lemma pUO: M 2 2 2 0 2 0 1 1 0 1 43:= I 2 0 0 pUN (N 1 1 1 43 pb)
lemma pUP: M 8 6 9 0 27 0 22 1 0 0 36:= let a:=I 2 0 0 pUI (N 1 1 1 38 pb); let b:=J 0 0 0 pUH a; let c:=K 2 0 0 pUG b; let d:=I 4 0 0 c (N 1 2 0 36 pqn); let e:=J 0 0 0 d (N 1 0 3 36 (U (V poc))); let f:=I 12 0 0 e (N 1 4 0 36 (V pOO)); let g:=I 2 0 0 pUK (N 1 1 1 40 pb); let h:=J 0 0 0 pUJ g; let i:=I 2 0 0 h (N 1 2 0 40 (V pO)); let j:=K 1 0 0 pUM pUO; let k:=J 0 0 0 pUL j; let l:=I 3 0 0 k (N 1 2 0 42 pgT); let m:=K 6 0 0 i l; let n:=J 0 0 0 m (N 1 0 3 40 (U pPc)); let o:=I 15 0 0 n (N 1 4 0 40 (V pPd)); K 22 0 0 f o
lemma pUQ: Aug 8 9 12 0 54 48 0:= Z 0 0 0 (W pTV) (W pTV)
lemma pUR: M 1 3 2 0 2 0 0 1 0 0 45:= P (by decide)
lemma pUS: M 3 3 2 0 2 0 4 1 0 0 45:= I 2 0 0 pUR (N 1 1 0 45 (V pO))
lemma pUT: M 1 3 2 0 2 0 0 1 0 0 47:= P (by decide)
lemma pUU: M 3 3 2 0 2 0 4 1 0 0 47:= I 2 0 0 pUT (N 1 1 0 47 (V pO))
lemma pUV: M 1 3 2 0 2 0 0 1 0 0 49:= P (by decide)
lemma pUW: M 1 3 3 0 3 0 0 1 0 0 51:= P (by decide)
lemma pUX: Aug 3 5 6 1 9 9 1:= Y 9 1 0 (U pmZ) pyA
lemma pUY: Aug 5 6 7 2 22 2 8:= Z 8 1 1 (W pUX) (W pOT)
lemma pUZ: Aug 4 5 6 0 10 16 0:= Z 0 0 0 (W pPb) (W pPb)
lemma pVa: M 16 12 9 16 28 0 78 1 0 0 45:= let a:=K 4 0 0 pUS pUU; let b:=J 0 0 0 a (N 1 0 3 45 (U pqp)); let c:=I 12 0 0 b (N 1 3 0 45 (W pPj)); let d:=I 1 0 1 pUV (N 1 1 0 49 (V pe)); let e:=I 3 0 0 pUW (N 1 1 0 51 pac); let f:=K 1 1 0 d e; let g:=J 1 1 2 f (N 1 0 3 49 (U pCB)); let h:=I 10 3 1 g (N 1 3 0 49 (V pLT)); let i:=K 12 0 4 c h; let j:=Z 7 0 1 (W pCw) (W pKF); let k:=Z 21 1 2 (W j) (W pUY); let l:=J 0 4 3 i (N 1 0 6 45 (U k)); let m:=Z 8 0 0 (W pNe) (V pRL); let n:=Z 5 0 0 (W pov) (W pov); let o:=Z 10 0 0 (W pUZ) (W n); let p:=Z 30 0 0 (W m) (W o); let q:=Z 4 3 5 (W pLs) (W pJe); let r:=Z 17 1 8 (W pQe) (W q); let s:=Z 0 0 9 (W p) (U (W r)); I 28 7 9 l (N 1 7 0 45 (V s))
lemma pVb: Aug 2 4 7 3 0 4 1:= Z 1 1 2 (V phR) prD
lemma pVc: Aug 1 4 7 0 16 3 0:= matrix_leaf (by decide)
lemma pVd: Aug 9 12 17 13 84 0 36:= let a:=Z 3 1 2 (V pgH) (V paO); let b:=Z 16 0 0 (W pVc) pub; let c:=X 0 6 0 prH b; let d:=Y 12 3 6 (U a) c; let e:=Z 0 0 9 (W pQD) (U (W d)); Z 36 4 9 (W pSG) (V e)
lemma pVe: Aug 12 17 18 26 0 72 71:= Z 71 13 13 (W pVd) (W pVd)
lemma pVf: M 2 1 2 0 0 0 1 1 0 0 54:= Q (by decide)
lemma pVg: M 1 2 2 0 2 0 0 1 0 1 54:= P (by decide)
lemma pVh: M 2 1 2 0 0 0 1 1 0 0 56:= Q (by decide)
lemma pVi: M 1 2 2 0 2 0 0 1 0 1 56:= P (by decide)
lemma pVj: M 2 2 2 0 2 0 1 1 0 1 56:= I 2 0 0 pVi (N 1 1 1 56 pb)
lemma pVk: M 2 1 2 0 0 0 1 1 0 0 58:= Q (by decide)
lemma pVl: M 1 2 2 0 2 0 0 1 0 1 58:= P (by decide)
lemma pVm: M 2 1 3 0 0 0 1 1 0 0 60:= Q (by decide)
lemma pVn: M 2 2 1 0 1 0 1 1 0 1 60:= R (by decide)
lemma pVo: M 1 2 2 0 2 0 0 1 0 1 61:= P (by decide)
lemma pVp: M 8 6 9 0 27 0 22 1 0 0 54:= let a:=I 2 0 0 pVg (N 1 1 1 54 pb); let b:=J 0 0 0 pVf a; let c:=J 0 0 0 pVh pVj; let d:=K 2 0 0 b c; let e:=I 4 0 0 d (N 1 2 0 54 pqn); let f:=J 0 0 0 e (N 1 0 3 54 (U (V poc))); let g:=I 12 0 0 f (N 1 4 0 54 (V pOO)); let h:=I 2 0 0 pVl (N 1 1 1 58 pb); let i:=J 0 0 0 pVk h; let j:=I 2 0 0 i (N 1 2 0 58 (V pO)); let k:=I 2 0 0 pVo (N 1 1 1 61 pb); let l:=K 1 0 0 pVn k; let m:=J 0 0 0 pVm l; let n:=I 3 0 0 m (N 1 2 0 60 pgT); let o:=K 6 0 0 j n; let p:=J 0 0 0 o (N 1 0 3 58 (U pPc)); let q:=I 15 0 0 p (N 1 4 0 58 (V pPd)); K 22 0 0 g q
lemma pVq: M 2 1 2 0 0 0 1 1 0 0 63:= Q (by decide)
lemma pVr: M 1 2 2 0 2 0 0 1 0 1 63:= P (by decide)
lemma pVs: M 2 1 3 0 0 0 1 1 0 0 65:= Q (by decide)
lemma pVt: M 2 2 1 0 1 0 1 1 0 1 65:= R (by decide)
lemma pVu: M 1 2 2 0 2 0 0 1 0 1 66:= P (by decide)
lemma pVv: M 2 1 2 0 0 0 1 1 0 0 68:= Q (by decide)
lemma pVw: M 1 2 2 0 2 0 0 1 0 1 68:= P (by decide)
lemma pVx: M 2 2 2 0 2 0 1 1 0 1 68:= I 2 0 0 pVw (N 1 1 1 68 pb)
lemma pVy: M 2 1 2 0 0 0 1 1 0 0 70:= Q (by decide)
lemma pVz: M 1 2 2 0 2 0 0 1 0 1 70:= P (by decide)
lemma pVA: M 8 6 9 0 27 0 22 1 0 0 63:= let a:=I 2 0 0 pVr (N 1 1 1 63 pb); let b:=J 0 0 0 pVq a; let c:=I 2 0 0 b (N 1 2 0 63 (V pO)); let d:=I 2 0 0 pVu (N 1 1 1 66 pb); let e:=K 1 0 0 pVt d; let f:=J 0 0 0 pVs e; let g:=I 3 0 0 f (N 1 2 0 65 pgT); let h:=K 6 0 0 c g; let i:=J 0 0 0 h (N 1 0 3 63 (U pPc)); let j:=I 15 0 0 i (N 1 4 0 63 (V pPd)); let k:=J 0 0 0 pVv pVx; let l:=I 2 0 0 pVz (N 1 1 1 70 pb); let m:=J 0 0 0 pVy l; let n:=K 2 0 0 k m; let o:=I 4 0 0 n (N 1 2 0 68 pqn); let p:=J 0 0 0 o (N 1 0 3 68 (U (V poc))); let q:=I 12 0 0 p (N 1 4 0 68 (V pOO)); K 22 0 0 j q
lemma pVB: Aug 8 8 12 0 48 48 0:= Z 0 0 0 (W pPg) (W pPg)
lemma pVC: Aug 12 17 18 9 0 99 88:= let a:=Z 44 0 4 (V pVB) (V pSG); let b:=Z 55 2 3 (W pQl) (W pRD); Z 88 4 5 (W a) (W b)
lemma pVD: Aug 9 12 16 0 96 0 54:= Z 54 0 0 (W pUQ) (W pUQ)
lemma pVE: Aug 9 12 16 8 88 0 41:= Z 41 4 4 (W pSG) (W pSG)
lemma pVF: M 66 12 36 102 104 0 282 1 0 0 36:= let a:=J 0 0 0 pUP (N 1 0 6 36 (U pTV)); let b:=I 54 0 0 a (N 1 8 0 36 (V pUQ)); let c:=K 78 0 16 b pVa; let d:=I 56 16 26 c (N 1 16 0 36 (U pVe)); let e:=J 0 0 0 pVp (N 1 0 6 54 (U pTV)); let f:=I 54 0 0 e (N 1 8 0 54 (V pUQ)); let g:=J 0 0 0 pVA (N 1 0 6 63 (U pTV)); let h:=I 54 0 0 g (N 1 8 0 63 (V pUQ)); let i:=K 94 0 0 f h; let j:=I 99 0 9 i (N 1 16 0 54 (U pVC)); let k:=K 140 42 9 d j; let l:=Z 96 0 0 (W pVD) (W pVD); let m:=Z 99 0 9 (V l) (V pVC); let n:=Z 80 8 8 (W pVE) (W pVE); let o:=Z 56 16 26 (V n) (V pVe); let p:=Z 142 9 42 (V m) (V o); I 104 51 51 k (N 1 33 0 36 (U p))
lemma pVG: M 2 2 1 0 0 0 2 1 66 0 0:= R (by decide)
lemma pVH: M 2 2 1 0 0 0 2 1 66 0 1:= R (by decide)
lemma pVI: M 2 2 1 0 0 0 2 1 68 0 0:= R (by decide)
lemma pVJ: M 2 2 1 0 0 0 2 1 68 0 1:= R (by decide)
lemma pVK: M 2 1 2 0 1 0 0 1 70 0 0:= Q (by decide)
lemma pVL: M 1 2 2 0 1 0 1 1 70 1 0:= P (by decide)
lemma pVM: M 1 2 2 0 1 0 1 1 71 1 0:= P (by decide)
lemma pVN: M 2 1 2 0 1 0 0 1 72 0 0:= Q (by decide)
lemma pVO: M 1 2 2 0 1 0 1 1 72 1 0:= P (by decide)
lemma pVP: M 1 2 2 0 1 0 1 1 73 1 0:= P (by decide)
lemma pVQ: M 8 6 8 4 13 4 20 1 66 0 0:= let a:=K 2 0 0 pVG pVH; let b:=J 0 0 0 a (N 1 66 2 0 (U pM)); let c:=K 4 0 0 b (N 1 66 0 2 (V pO)); let d:=K 2 0 0 pVI pVJ; let e:=J 0 0 0 d (N 1 68 2 0 (U pM)); let f:=K 4 0 0 e (N 1 68 0 2 (V pO)); let g:=I 2 0 0 c f; let h:=J 0 0 0 g (N 1 66 3 0 (U pnA)); let i:=K 13 0 1 h (N 1 66 0 4 (V pDJ)); let j:=I 1 0 0 pVL pVM; let k:=J 0 0 0 pVK j; let l:=K 2 0 0 k (N 1 70 0 2 (V pl)); let m:=I 1 0 0 pVO pVP; let n:=J 0 0 0 pVN m; let o:=K 2 0 0 n (N 1 72 0 2 (V pl)); let p:=I 3 0 0 l o; let q:=J 2 0 2 p (N 1 70 3 0 (U pjT)); let r:=K 7 2 1 q (N 1 70 0 4 (V pBD)); I 13 1 3 i r
lemma pVR: M 2 2 1 0 0 0 2 1 74 0 0:= R (by decide)
lemma pVS: M 2 2 1 0 0 0 2 1 74 0 1:= R (by decide)
lemma pVT: M 2 2 1 0 0 0 2 1 76 0 0:= R (by decide)
lemma pVU: M 2 2 1 0 0 0 2 1 76 0 1:= R (by decide)
lemma pVV: M 2 1 2 0 1 0 0 1 78 0 0:= Q (by decide)
lemma pVW: M 1 2 2 0 1 0 1 1 78 1 0:= P (by decide)
lemma pVX: M 1 2 2 0 1 0 1 1 79 1 0:= P (by decide)
lemma pVY: M 2 1 2 0 1 0 0 1 80 0 0:= Q (by decide)
lemma pVZ: M 1 2 2 0 1 0 1 1 80 1 0:= P (by decide)
lemma pWa: M 1 2 2 0 1 0 1 1 81 1 0:= P (by decide)
lemma pWb: M 8 6 8 4 13 4 20 1 74 0 0:= let a:=K 2 0 0 pVR pVS; let b:=J 0 0 0 a (N 1 74 2 0 (U pM)); let c:=K 4 0 0 b (N 1 74 0 2 (V pO)); let d:=K 2 0 0 pVT pVU; let e:=J 0 0 0 d (N 1 76 2 0 (U pM)); let f:=K 4 0 0 e (N 1 76 0 2 (V pO)); let g:=I 2 0 0 c f; let h:=J 0 0 0 g (N 1 74 3 0 (U pnA)); let i:=K 13 0 1 h (N 1 74 0 4 (V pDJ)); let j:=I 1 0 0 pVW pVX; let k:=J 0 0 0 pVV j; let l:=K 2 0 0 k (N 1 78 0 2 (V pl)); let m:=I 1 0 0 pVZ pWa; let n:=J 0 0 0 pVY m; let o:=K 2 0 0 n (N 1 80 0 2 (V pl)); let p:=I 3 0 0 l o; let q:=J 2 0 2 p (N 1 78 3 0 (U pjT)); let r:=K 7 2 1 q (N 1 78 0 4 (V pBD)); I 13 1 3 i r
lemma pWc: Aug 8 10 12 7 48 38 0:= let a:=Z 19 1 2 (W pPe) (W pPn); let b:=Z 12 0 3 (W pNk) (W pMR); let c:=Z 19 1 3 (W pOY) (V b); Z 0 3 4 (W a) (W c)
lemma pWd: M 2 2 1 0 0 0 2 1 82 0 0:= R (by decide)
lemma pWe: M 2 2 1 0 0 0 2 1 82 0 1:= R (by decide)
lemma pWf: M 2 1 2 0 0 2 0 1 84 0 0:= Q (by decide)
lemma pWg: M 2 1 2 0 0 2 0 1 84 1 0:= Q (by decide)
lemma pWh: M 2 2 1 0 0 0 2 1 86 0 0:= R (by decide)
lemma pWi: M 2 2 1 0 0 0 2 1 86 0 1:= R (by decide)
lemma pWj: M 2 1 2 0 0 2 0 1 88 0 0:= Q (by decide)
lemma pWk: M 2 1 2 0 0 2 0 1 88 1 0:= Q (by decide)
lemma pWl: M 8 6 8 4 10 8 20 1 82 0 0:= let a:=K 2 0 0 pWd pWe; let b:=K 1 0 1 a (N 1 82 0 2 (U pd)); let c:=J 2 0 0 pWf pWg; let d:=K 0 0 0 c (N 1 84 0 2 (W pN)); let e:=I 1 1 0 b d; let f:=J 4 1 0 e (N 1 82 2 0 peQ); let g:=K 10 1 1 f (N 1 82 0 4 (V phT)); let h:=K 2 0 0 pWh pWi; let i:=K 1 0 1 h (N 1 86 0 2 (U pd)); let j:=J 2 0 0 pWj pWk; let k:=K 0 0 0 j (N 1 88 0 2 (W pN)); let l:=I 1 1 0 i k; let m:=J 4 1 0 l (N 1 86 2 0 peQ); let n:=K 10 1 1 m (N 1 86 0 4 (V phT)); I 10 2 2 g n
lemma pWm: M 2 1 2 0 1 0 0 1 90 0 0:= Q (by decide)
lemma pWn: M 1 2 2 0 1 0 1 1 90 1 0:= P (by decide)
lemma pWo: M 1 2 2 0 1 0 1 1 91 1 0:= P (by decide)
lemma pWp: M 2 1 2 0 1 0 0 1 92 0 0:= Q (by decide)
lemma pWq: M 1 2 2 0 1 0 1 1 92 1 0:= P (by decide)
lemma pWr: M 1 2 2 0 1 0 1 1 93 1 0:= P (by decide)
lemma pWs: Aug 4 4 6 2 6 12 0:= Z 0 1 1 (W poi) (W poi)
lemma pWt: M 2 1 2 0 1 0 0 1 94 0 0:= Q (by decide)
lemma pWu: M 1 2 2 0 3 0 0 1 94 1 0:= P (by decide)
lemma pWv: M 1 2 2 0 3 0 0 1 95 1 0:= P (by decide)
lemma pWw: M 3 1 2 0 0 3 0 1 96 0 0:= Q (by decide)
lemma pWx: M 3 1 2 0 0 3 0 1 96 1 0:= Q (by decide)
lemma pWy: Aug 1 2 3 0 6 0 0:= matrix_leaf (by decide)
lemma pWz: Aug 2 3 3 0 0 0 6:= Z 6 0 0 (W pWy) (V pfv)
lemma pWA: Aug 4 5 6 1 5 15 2:= Z 2 1 0 (W pgE) (V pwn)
lemma pWB: M 9 6 8 5 23 5 9 1 90 0 0:= let a:=I 1 0 0 pWn pWo; let b:=J 0 0 0 pWm a; let c:=K 2 0 0 b (N 1 90 0 2 (W pO)); let d:=I 1 0 0 pWq pWr; let e:=J 0 0 0 pWp d; let f:=K 2 0 0 e (N 1 92 0 2 (W pO)); let g:=I 6 0 0 c f; let h:=J 0 0 0 g (N 1 90 3 0 (U (V poc))); let i:=K 6 0 2 h (N 1 90 0 4 (W pWs)); let j:=I 3 0 0 pWu pWv; let k:=J 0 0 0 pWt j; let l:=K 0 0 0 k (N 1 94 0 2 (W peW)); let m:=J 3 0 0 pWx (N 1 96 2 0 (U (V pbE))); let n:=J 3 0 0 pWw m; let o:=K 0 0 0 n (N 1 96 0 2 (U (W pWz))); let p:=I 7 0 0 l o; let q:=J 3 0 2 p (N 1 94 3 0 (U (V pCo))); let r:=K 3 2 1 q (N 1 94 0 4 (W pWA)); I 23 2 3 i r
lemma pWC: Aug 3 4 6 1 1 10 3:= Z 3 0 1 (V pCa) (V pnh)
lemma pWD: Aug 2 3 6 0 15 2 0:= Z 0 0 0 (V pfd) pqL
lemma pWE: Aug 1 6 6 0 30 0 1:= matrix_leaf (by decide)
lemma pWF: Aug 4 6 6 0 30 1 3:= let a:=Z 2 0 0 (V pWD) (V pWD); let b:=X 30 0 0 (V pWE) pWE; X 30 0 0 a b
lemma pWG: M 33 12 18 54 40 0 136 1 66 0 0:= let a:=J 0 4 4 pVQ (N 1 66 6 0 (U (V pLm))); let b:=J 0 4 4 pWb (N 1 74 6 0 (U (V pLm))); let c:=I 23 8 8 a b; let d:=Z 41 7 7 (W pWc) (W pWc); let e:=K 60 16 14 c (N 1 66 0 8 (U (W d))); let f:=J 0 4 8 pWl (N 1 82 6 0 (U pLd)); let g:=Z 1 2 2 (W pV) (W pV); let h:=Z 0 0 4 (V pCa) (V g); let i:=Z 6 1 4 (V pWC) (V h); let j:=Z 30 0 0 (W pWF) (W pWF); let k:=Z 1 5 0 (W i) (V j); let l:=J 0 5 5 pWB (N 1 90 6 0 (U (V k))); let m:=I 12 12 10 f l; let n:=K 76 22 2 m (N 1 82 0 8 (U (W pQp))); I 40 30 24 e n
lemma pWH: Aug 12 18 33 21 0 169 85:= let a:=Z 76 7 7 (W pQQ) (W pQQ); Z 85 14 7 (V a) (V pQq)
lemma pWI: M 2 2 1 0 0 0 2 1 99 0 0:= R (by decide)
lemma pWJ: M 2 2 1 0 0 0 2 1 99 0 1:= R (by decide)
lemma pWK: M 2 2 1 0 0 0 2 1 101 0 0:= R (by decide)
lemma pWL: M 2 2 1 0 0 0 2 1 101 0 1:= R (by decide)
lemma pWM: M 2 1 2 0 1 0 0 1 103 0 0:= Q (by decide)
lemma pWN: M 1 2 2 0 1 0 1 1 103 1 0:= P (by decide)
lemma pWO: M 1 2 2 0 1 0 1 1 104 1 0:= P (by decide)
lemma pWP: M 2 1 2 0 1 0 0 1 105 0 0:= Q (by decide)
lemma pWQ: M 1 2 2 0 1 0 1 1 105 1 0:= P (by decide)
lemma pWR: M 1 2 2 0 1 0 1 1 106 1 0:= P (by decide)
lemma pWS: M 8 6 8 4 13 4 20 1 99 0 0:= let a:=K 2 0 0 pWI pWJ; let b:=J 0 0 0 a (N 1 99 2 0 (U pM)); let c:=K 4 0 0 b (N 1 99 0 2 (V pO)); let d:=K 2 0 0 pWK pWL; let e:=J 0 0 0 d (N 1 101 2 0 (U pM)); let f:=K 4 0 0 e (N 1 101 0 2 (V pO)); let g:=I 2 0 0 c f; let h:=J 0 0 0 g (N 1 99 3 0 (U pnA)); let i:=K 13 0 1 h (N 1 99 0 4 (V pDJ)); let j:=I 1 0 0 pWN pWO; let k:=J 0 0 0 pWM j; let l:=K 2 0 0 k (N 1 103 0 2 (V pl)); let m:=I 1 0 0 pWQ pWR; let n:=J 0 0 0 pWP m; let o:=K 2 0 0 n (N 1 105 0 2 (V pl)); let p:=I 3 0 0 l o; let q:=J 2 0 2 p (N 1 103 3 0 (U pjT)); let r:=K 7 2 1 q (N 1 103 0 4 (V pBD)); I 13 1 3 i r
lemma pWT: M 2 2 1 0 0 0 2 1 107 0 0:= R (by decide)
lemma pWU: M 2 2 1 0 0 0 2 1 107 0 1:= R (by decide)
lemma pWV: M 2 2 1 0 0 0 2 1 109 0 0:= R (by decide)
lemma pWW: M 2 2 1 0 0 0 2 1 109 0 1:= R (by decide)
lemma pWX: M 2 2 1 0 0 0 2 1 111 0 0:= R (by decide)
lemma pWY: M 2 2 1 0 0 0 2 1 111 0 1:= R (by decide)
lemma pWZ: M 2 2 1 0 0 0 2 1 113 0 0:= R (by decide)
lemma pXa: M 2 2 1 0 0 0 2 1 113 0 1:= R (by decide)
lemma pXb: M 8 6 8 0 19 4 24 1 107 0 0:= let a:=K 2 0 0 pWT pWU; let b:=K 2 0 0 a (N 1 107 0 2 pk); let c:=K 2 0 0 pWV pWW; let d:=K 2 0 0 c (N 1 109 0 2 pk); let e:=I 1 0 0 b d; let f:=J 2 0 0 e (N 1 107 2 0 (U phm)); let g:=K 12 0 0 f (N 1 107 0 4 (V pOO)); let h:=K 2 0 0 pWX pWY; let i:=K 2 0 0 h (N 1 111 0 2 pk); let j:=K 2 0 0 pWZ pXa; let k:=K 2 0 0 j (N 1 113 0 2 pk); let l:=I 1 0 0 i k; let m:=J 2 0 0 l (N 1 111 2 0 (U phm)); let n:=K 12 0 0 m (N 1 111 0 4 (V pOO)); I 19 0 0 g n
lemma pXc: M 2 1 2 0 1 0 0 1 115 0 0:= Q (by decide)
lemma pXd: M 1 2 2 0 1 0 1 1 115 1 0:= P (by decide)
lemma pXe: M 1 2 2 0 1 0 1 1 116 1 0:= P (by decide)
lemma pXf: M 1 3 2 0 2 0 1 1 117 0 0:= P (by decide)
lemma pXg: M 2 1 2 0 1 0 0 1 118 0 0:= Q (by decide)
lemma pXh: M 1 2 2 0 1 0 1 1 118 1 0:= P (by decide)
lemma pXi: M 1 2 2 0 1 0 1 1 119 1 0:= P (by decide)
lemma pXj: M 2 1 2 0 1 0 0 1 120 0 0:= Q (by decide)
lemma pXk: M 1 2 2 0 1 0 1 1 120 1 0:= P (by decide)
lemma pXl: M 1 2 2 0 1 0 1 1 121 1 0:= P (by decide)
lemma pXm: M 1 3 2 0 2 0 1 1 122 0 0:= P (by decide)
lemma pXn: M 2 1 2 0 1 0 0 1 123 0 0:= Q (by decide)
lemma pXo: M 1 2 2 0 1 0 1 1 123 1 0:= P (by decide)
lemma pXp: M 1 2 2 0 1 0 1 1 124 1 0:= P (by decide)
lemma pXq: M 10 6 9 2 21 2 28 1 115 0 0:= let a:=I 1 0 0 pXd pXe; let b:=J 0 0 0 pXc a; let c:=K 2 0 0 b (N 1 115 0 2 (W pO)); let d:=I 1 0 0 pXh pXi; let e:=J 0 0 0 pXg d; let f:=I 2 0 0 pXf e; let g:=K 3 0 0 f (N 1 117 0 2 (U (W pgT))); let h:=I 6 0 0 c g; let i:=J 0 0 0 h (N 1 115 3 0 (U (V pPc))); let j:=K 14 0 1 i (N 1 115 0 4 (V pLJ)); let k:=I 1 0 0 pXk pXl; let l:=J 0 0 0 pXj k; let m:=K 2 0 0 l (N 1 120 0 2 (W pO)); let n:=I 1 0 0 pXo pXp; let o:=J 0 0 0 pXn n; let p:=I 2 0 0 pXm o; let q:=K 3 0 0 p (N 1 122 0 2 (U (W pgT))); let r:=I 6 0 0 m q; let s:=J 0 0 0 r (N 1 120 3 0 (U (V pPc))); let t:=K 14 0 1 s (N 1 120 0 4 (V pLJ)); I 21 1 1 j t
lemma pXr: M 2 1 2 0 1 0 0 1 125 0 0:= Q (by decide)
lemma pXs: M 1 2 2 0 1 0 1 1 125 1 0:= P (by decide)
lemma pXt: M 1 2 2 0 1 0 1 1 126 1 0:= P (by decide)
lemma pXu: M 3 2 1 0 0 0 3 1 127 0 0:= R (by decide)
lemma pXv: M 3 2 1 0 0 0 3 1 127 0 1:= R (by decide)
lemma pXw: M 3 2 1 0 0 0 3 1 130 0 0:= R (by decide)
lemma pXx: M 3 2 1 0 0 0 3 1 130 0 1:= R (by decide)
lemma pXy: M 8 6 8 0 21 4 22 1 125 0 0:= let a:=I 1 0 0 pXs pXt; let b:=J 0 0 0 pXr a; let c:=K 2 0 0 b (N 1 125 0 2 (V pl)); let d:=J 2 0 0 c (N 1 125 3 0 pad); let e:=K 4 0 0 d (N 1 125 0 4 (V pQN)); let f:=K 3 0 0 pXu pXv; let g:=J 0 0 0 f (N 1 127 2 0 (U (V piY))); let h:=K 6 0 0 g (N 1 127 0 2 (U (W pfd))); let i:=J 0 0 0 h (N 1 127 3 0 (U pqp)); let j:=K 3 0 0 pXw pXx; let k:=J 0 0 0 j (N 1 130 2 0 (U (V piY))); let l:=K 6 0 0 k (N 1 130 0 2 (U (W pfd))); let m:=J 0 0 0 l (N 1 130 3 0 (U pqp)); let n:=I 10 0 0 i m; let o:=K 18 0 0 n (N 1 127 0 4 (U (W pBh))); I 21 0 0 e o
lemma pXz: M 34 12 36 62 138 0 138 1 99 0 0:= let a:=J 0 4 4 pWS (N 1 99 6 0 (U (V pLm))); let b:=Z 22 2 2 (W pLz) (W pLz); let c:=J 0 0 4 pXb (N 1 107 6 0 (U b)); let d:=I 27 8 4 a c; let e:=Z 59 0 1 (W pTw) (W pQd); let f:=K 82 12 1 d (N 1 99 0 8 (U (W e))); let g:=J 0 2 2 pXq (N 1 115 6 0 (U (V pRN))); let h:=K 53 4 3 g (N 1 115 0 9 (W pRD)); let i:=J 0 0 4 pXy (N 1 125 6 0 (U pUh)); let j:=K 34 4 7 i (N 1 125 0 8 (V pWc)); let k:=I 81 7 11 h j; let l:=I 68 13 18 f k; K 138 31 31 l (N 1 99 0 18 (U (V pRu)))
lemma pXA: M 2 1 2 0 0 0 1 1 0 0 72:= Q (by decide)
lemma pXB: M 1 2 2 0 2 0 0 1 0 1 72:= P (by decide)
lemma pXC: M 2 1 2 0 0 0 1 1 0 0 74:= Q (by decide)
lemma pXD: M 1 2 2 0 2 0 0 1 0 1 74:= P (by decide)
lemma pXE: M 2 1 2 0 0 0 1 1 0 0 76:= Q (by decide)
lemma pXF: M 1 2 2 0 2 0 0 1 0 1 76:= P (by decide)
lemma pXG: M 2 1 2 0 0 0 1 1 0 0 78:= Q (by decide)
lemma pXH: M 1 2 2 0 2 0 0 1 0 1 78:= P (by decide)
lemma pXI: M 2 2 2 0 2 0 1 1 0 1 78:= I 2 0 0 pXH (N 1 1 1 78 pb)
lemma pXJ: M 6 6 8 3 17 2 13 1 0 0 72:= let a:=I 2 0 0 pXB (N 1 1 1 72 pb); let b:=J 0 0 0 pXA a; let c:=I 2 0 0 pXD (N 1 1 1 74 pb); let d:=J 0 0 0 pXC c; let e:=K 2 0 0 b d; let f:=J 0 0 0 e (N 1 0 3 72 phd); let g:=I 7 0 3 f (N 1 2 0 72 (V ppo)); let h:=I 2 0 0 pXF (N 1 1 1 76 pb); let i:=J 0 0 0 pXE h; let j:=J 0 0 0 pXG pXI; let k:=K 2 0 0 i j; let l:=J 0 0 0 k (N 1 0 3 76 phd); let m:=I 10 0 0 l (N 1 2 0 76 (V pKV)); K 13 3 0 g m
lemma pXK: Aug 3 4 6 0 16 6 0:= Z 0 0 0 (W pqp) (W pqp)
lemma pXL: Aug 3 4 6 1 15 4 0:= Z 0 1 0 (W phR) (V pwm)
lemma pXM: Aug 4 6 6 1 10 3 12:= Z 12 0 1 (W pQN) (V pLa)
lemma pXN: M 3 3 1 1 0 0 2 1 0 0 80:= R (by decide)
lemma pXO: M 1 3 3 0 3 0 0 1 0 0 81:= P (by decide)
lemma pXP: M 3 3 1 1 0 0 2 1 0 0 84:= R (by decide)
lemma pXQ: M 1 3 3 0 3 0 0 1 0 0 85:= P (by decide)
lemma pXR: M 6 12 16 13 80 0 14 1 0 0 72:= let a:=Z 15 0 1 (W pXK) (W pXL); let b:=Z 9 1 1 (W a) (W pXM); let c:=J 0 3 2 pXJ (N 1 0 6 72 (U b)); let d:=I 3 0 0 pXO (N 1 1 0 81 pcE); let e:=K 2 1 0 pXN d; let f:=J 1 1 0 e (N 1 0 3 80 (U pgz)); let g:=I 8 1 1 f (N 1 3 0 80 (V pir)); let h:=I 3 0 0 pXQ (N 1 1 0 85 pcE); let i:=K 2 1 0 pXP h; let j:=J 1 1 0 i (N 1 0 3 84 (U pgz)); let k:=I 8 1 1 j (N 1 3 0 84 (V pir)); let l:=K 10 2 2 g k; let m:=Z 9 2 2 (W pyW) (W pyW); let n:=J 0 4 4 l (N 1 0 6 80 (U m)); K 14 5 8 c n
lemma pXS: Aug 10 12 16 3 90 0 57:= Z 57 1 2 (W pQd) (W pQl)
lemma pXT: Aug 2 4 7 0 14 7 0:= Z 0 0 0 (V phd) (V pIt)
lemma pXU: Aug 3 7 7 0 21 1 11:= let a:=Z 1 0 0 (V pcE) pbO; let b:=Z 7 0 0 (V a) (V pXT); X 21 0 0 pvC b
lemma pXV: Aug 6 7 7 0 21 2 22:= X 21 0 0 pXU pXU
lemma pXW: Aug 6 7 12 2 39 32 0:= let a:=Z 9 0 0 (V pqM) (V pqM); let b:=Z 9 1 1 (W por) (W por); let c:=Z 10 0 2 (W a) (W b); Z 0 2 0 (W c) (V pXV)
lemma pXX: Aug 3 5 10 0 25 15 0:= Z 0 0 0 (V psW) (V pBQ)
lemma pXY: Aug 3 10 10 0 50 0 15:= Z 15 0 0 (V pXX) (V pXX)
lemma pXZ: Aug 7 10 12 1 59 40 0:= let a:=Z 5 0 0 (V pyO) (V pnO); let b:=Z 6 0 1 (V a) (V pvb); let c:=X 50 0 0 pXY pQc; Z 0 1 0 (W b) (V c)
lemma pYa: Aug 6 6 9 0 3 27 16:= Z 16 0 0 (W pAF) (V ptx)
lemma pYb: Aug 6 9 12 3 49 31 0:= Z 0 0 3 (W pYa) (W pSX)
lemma pYc: Aug 9 12 16 5 89 0 47:= Z 47 3 2 (W pYb) (V pQg)
lemma pYd: Aug 12 16 16 8 0 85 86:= let a:=Z 38 2 1 (W pXW) (V pXZ); Z 86 3 5 (W a) (W pYc)
lemma pYe: M 2 1 2 0 0 0 1 1 0 0 88:= Q (by decide)
lemma pYf: M 1 2 2 0 2 0 0 1 0 1 88:= P (by decide)
lemma pYg: M 2 1 2 0 0 0 1 1 0 0 90:= Q (by decide)
lemma pYh: M 1 2 2 0 2 0 0 1 0 1 90:= P (by decide)
lemma pYi: M 2 2 2 0 2 0 1 1 0 1 90:= I 2 0 0 pYh (N 1 1 1 90 pb)
lemma pYj: M 2 1 2 0 0 0 1 1 0 0 92:= Q (by decide)
lemma pYk: M 1 2 2 0 2 0 0 1 0 1 92:= P (by decide)
lemma pYl: M 2 1 2 0 0 0 1 1 0 0 94:= Q (by decide)
lemma pYm: M 1 2 2 0 2 0 0 1 0 1 94:= P (by decide)
lemma pYn: M 4 6 8 0 20 0 12 1 0 0 88:= let a:=I 2 0 0 pYf (N 1 1 1 88 pb); let b:=J 0 0 0 pYe a; let c:=J 0 0 0 pYg pYi; let d:=K 2 0 0 b c; let e:=I 4 0 0 d (N 1 2 0 88 pqn); let f:=J 0 0 0 e (N 1 0 3 88 (U pnA)); let g:=I 2 0 0 pYk (N 1 1 1 92 pb); let h:=J 0 0 0 pYj g; let i:=I 2 0 0 pYm (N 1 1 1 94 pb); let j:=J 0 0 0 pYl i; let k:=K 2 0 0 h j; let l:=I 4 0 0 k (N 1 2 0 92 pqn); let m:=J 0 0 0 l (N 1 0 3 92 (U pnA)); K 12 0 0 f m
lemma pYo: Aug 4 6 8 0 20 4 11:= Z 11 0 0 (V pKV) (V pKV)
lemma pYp: Aug 4 6 8 0 25 2 10:= Z 10 0 0 (W pKV) (W ppX)
lemma pYq: Aug 6 8 8 0 4 20 25:= Z 25 0 0 (W pYp) (W pYp)
lemma pYr: Aug 8 8 12 4 40 43 0:= Z 0 0 4 (W pYq) (U (W pQI))
lemma pYs: M 2 1 2 0 0 0 1 1 0 0 96:= Q (by decide)
lemma pYt: M 1 2 2 0 2 0 0 1 0 1 96:= P (by decide)
lemma pYu: M 2 1 3 0 0 0 1 1 0 0 98:= Q (by decide)
lemma pYv: M 2 2 1 0 1 0 1 1 0 1 98:= R (by decide)
lemma pYw: M 1 2 2 0 2 0 0 1 0 1 99:= P (by decide)
lemma pYx: M 2 1 2 0 0 0 1 1 0 0 101:= Q (by decide)
lemma pYy: M 1 2 2 0 2 0 0 1 0 1 101:= P (by decide)
lemma pYz: M 2 1 3 0 0 0 1 1 0 0 103:= Q (by decide)
lemma pYA: M 2 2 1 0 1 0 1 1 0 1 103:= R (by decide)
lemma pYB: M 1 2 2 0 2 0 0 1 0 1 104:= P (by decide)
lemma pYC: M 8 6 10 0 30 0 22 1 0 0 96:= let a:=I 2 0 0 pYt (N 1 1 1 96 pb); let b:=J 0 0 0 pYs a; let c:=I 2 0 0 b (N 1 2 0 96 (V pO)); let d:=I 2 0 0 pYw (N 1 1 1 99 pb); let e:=K 1 0 0 pYv d; let f:=J 0 0 0 pYu e; let g:=I 3 0 0 f (N 1 2 0 98 pgT); let h:=K 6 0 0 c g; let i:=J 0 0 0 h (N 1 0 3 96 (U pPc)); let j:=I 15 0 0 i (N 1 4 0 96 (V pPd)); let k:=I 2 0 0 pYy (N 1 1 1 101 pb); let l:=J 0 0 0 pYx k; let m:=I 2 0 0 l (N 1 2 0 101 (V pO)); let n:=I 2 0 0 pYB (N 1 1 1 104 pb); let o:=K 1 0 0 pYA n; let p:=J 0 0 0 pYz o; let q:=I 3 0 0 p (N 1 2 0 103 pgT); let r:=K 6 0 0 m q; let s:=J 0 0 0 r (N 1 0 3 101 (U pPc)); let t:=I 15 0 0 s (N 1 4 0 101 (V pPd)); K 22 0 0 j t
lemma pYD: M 32 12 34 53 144 0 128 1 0 0 72:= let a:=I 77 13 3 pXR (N 1 6 0 72 pXS); let b:=I 69 16 8 a (N 1 16 0 72 (U pYd)); let c:=I 20 0 0 pYn (N 1 4 0 88 pYo); let d:=J 0 0 4 c (N 1 0 6 88 (U (V pQI))); let e:=I 36 4 4 d (N 1 8 0 88 (V pYr)); let f:=J 0 0 0 pYC (N 1 0 6 96 (U pSW)); let g:=I 58 0 2 f (N 1 8 0 96 (V pQl)); let h:=K 82 8 2 e g; let i:=Z 32 4 8 (W pYr) (V pLn); let j:=Z 53 3 4 (W pRg) (W pTu); let k:=Z 70 12 7 (W i) (W j); let l:=I 75 10 19 h (N 1 16 0 88 (U k)); K 128 24 29 b l
lemma pYE: Aug 6 6 8 1 2 23 15:= Z 15 0 1 (W pAF) (W pLR)
lemma pYF: Aug 6 6 8 2 1 21 15:= Z 15 1 1 (W pRp) (W poU)
lemma pYG: Aug 6 8 12 3 44 30 0:= Z 0 1 2 (W pYE) (W pYF)
lemma pYH: Aug 8 12 16 4 89 0 43:= Z 43 3 1 (W pYG) (V pQd)
lemma pYI: Aug 12 16 18 10 0 94 84:= Z 84 5 5 (W pYc) (W pYc)
lemma pYJ: Aug 12 34 34 34 0 163 167:= let a:=Z 86 4 3 (W pYH) (W pXS); let b:=Z 78 8 7 (V pYd) a; let c:=Z 85 10 9 (V pYI) (V pUD); Z 167 15 19 (V b) (V c)
lemma pYK: M 2 1 2 0 0 0 1 1 0 0 106:= Q (by decide)
lemma pYL: M 1 2 2 0 2 0 0 1 0 1 106:= P (by decide)
lemma pYM: M 2 1 2 0 0 0 1 1 0 0 108:= Q (by decide)
lemma pYN: M 1 2 2 0 2 0 0 1 0 1 108:= P (by decide)
lemma pYO: M 2 1 2 0 0 0 1 1 0 0 110:= Q (by decide)
lemma pYP: M 1 2 2 0 2 0 0 1 0 1 110:= P (by decide)
lemma pYQ: M 2 1 2 0 0 0 1 1 0 0 112:= Q (by decide)
lemma pYR: M 1 2 2 0 2 0 0 1 0 1 112:= P (by decide)
lemma pYS: M 4 6 8 0 20 0 12 1 0 0 106:= let a:=I 2 0 0 pYL (N 1 1 1 106 pb); let b:=J 0 0 0 pYK a; let c:=I 2 0 0 pYN (N 1 1 1 108 pb); let d:=J 0 0 0 pYM c; let e:=K 2 0 0 b d; let f:=I 4 0 0 e (N 1 2 0 106 pqn); let g:=J 0 0 0 f (N 1 0 3 106 (U pnA)); let h:=I 2 0 0 pYP (N 1 1 1 110 pb); let i:=J 0 0 0 pYO h; let j:=I 2 0 0 pYR (N 1 1 1 112 pb); let k:=J 0 0 0 pYQ j; let l:=K 2 0 0 i k; let m:=I 4 0 0 l (N 1 2 0 110 pqn); let n:=J 0 0 0 m (N 1 0 3 110 (U pnA)); K 12 0 0 g n
lemma pYT: M 2 1 2 0 0 0 1 1 0 0 114:= Q (by decide)
lemma pYU: M 1 2 2 0 2 0 0 1 0 1 114:= P (by decide)
lemma pYV: M 2 1 2 0 0 0 1 1 0 0 116:= Q (by decide)
lemma pYW: M 1 2 2 0 2 0 0 1 0 1 116:= P (by decide)
lemma pYX: M 1 3 2 0 2 0 0 1 0 0 118:= P (by decide)
lemma pYY: M 1 3 3 0 3 0 0 1 0 0 120:= P (by decide)
lemma pYZ: M 6 6 9 3 22 0 13 1 0 0 114:= let a:=I 2 0 0 pYU (N 1 1 1 114 pb); let b:=J 0 0 0 pYT a; let c:=I 2 0 0 pYW (N 1 1 1 116 pb); let d:=J 0 0 0 pYV c; let e:=K 2 0 0 b d; let f:=J 0 0 0 e (N 1 0 3 114 phd); let g:=I 7 0 3 f (N 1 2 0 114 (V ppo)); let h:=I 2 0 0 pYX (N 1 1 0 118 (V pO)); let i:=I 3 0 0 pYY (N 1 1 0 120 pgT); let j:=K 4 0 0 h i; let k:=J 0 0 0 j (N 1 0 3 118 (U prv)); let l:=I 15 0 0 k (N 1 3 0 118 (V pLQ)); K 13 3 0 g l
lemma pZa: Aug 4 6 7 0 28 0 8:= Z 8 0 0 (W pCw) (W pPQ)
lemma pZb: Aug 2 3 4 0 12 0 0:= Z 0 0 0 (W pfv) (W pfv)
lemma pZc: Aug 3 4 4 0 0 0 12:= Z 12 0 0 (W pZb) (W pZb)
lemma pZd: Aug 7 9 12 5 47 33 0:= let a:=Z 5 0 1 (W ppF) (W pWA); let b:=Z 27 0 1 (W pZa) (W a); let c:=X 20 1 0 pvZ pwa; let d:=Z 1 2 1 (W pCB) c; let e:=Y 0 0 3 (U pvB) d; let f:=Z 5 0 1 (W ppQ) (V pIs); let g:=Y 34 3 1 (U e) (U f); Z 0 1 4 (W b) (W g)
lemma pZe: Aug 9 12 17 7 91 0 45:= Z 45 5 2 (W pZd) (V pQg)
lemma pZf: Aug 12 17 17 17 0 79 81:= let a:=Z 34 4 6 (W pYr) (V pRG); Z 81 10 7 (W a) (W pZe)
lemma pZg: M 2 1 2 0 0 0 1 1 0 0 123:= Q (by decide)
lemma pZh: M 1 2 2 0 2 0 0 1 0 1 123:= P (by decide)
lemma pZi: M 2 1 2 0 0 0 1 1 0 0 125:= Q (by decide)
lemma pZj: M 1 2 2 0 2 0 0 1 0 1 125:= P (by decide)
lemma pZk: M 2 1 2 0 0 0 1 1 0 0 127:= Q (by decide)
lemma pZl: M 1 2 2 0 2 0 0 1 0 1 127:= P (by decide)
lemma pZm: M 2 1 2 0 0 0 1 1 0 0 129:= Q (by decide)
lemma pZn: M 1 2 2 0 2 0 0 1 0 1 129:= P (by decide)
lemma pZo: M 4 6 8 0 20 0 12 1 0 0 123:= let a:=I 2 0 0 pZh (N 1 1 1 123 pb); let b:=J 0 0 0 pZg a; let c:=I 2 0 0 pZj (N 1 1 1 125 pb); let d:=J 0 0 0 pZi c; let e:=K 2 0 0 b d; let f:=I 4 0 0 e (N 1 2 0 123 pqn); let g:=J 0 0 0 f (N 1 0 3 123 (U pnA)); let h:=I 2 0 0 pZl (N 1 1 1 127 pb); let i:=J 0 0 0 pZk h; let j:=I 2 0 0 pZn (N 1 1 1 129 pb); let k:=J 0 0 0 pZm j; let l:=K 2 0 0 i k; let m:=I 4 0 0 l (N 1 2 0 127 pqn); let n:=J 0 0 0 m (N 1 0 3 127 (U pnA)); K 12 0 0 g n
lemma pZp: M 2 1 2 0 0 0 1 1 0 0 131:= Q (by decide)
lemma pZq: M 1 2 2 0 2 0 0 1 0 1 131:= P (by decide)
lemma pZr: M 2 1 3 0 0 0 1 1 0 0 133:= Q (by decide)
lemma pZs: M 2 2 1 0 1 0 1 1 0 1 133:= R (by decide)
lemma pZt: M 1 2 2 0 2 0 0 1 0 1 134:= P (by decide)
lemma pZu: M 2 1 2 0 0 0 1 1 0 0 136:= Q (by decide)
lemma pZv: M 1 2 2 0 2 0 0 1 0 1 136:= P (by decide)
lemma pZw: M 2 1 3 0 0 0 1 1 0 0 138:= Q (by decide)
lemma pZx: M 2 2 1 0 1 0 1 1 0 1 138:= R (by decide)
lemma pZy: M 1 2 2 0 2 0 0 1 0 1 139:= P (by decide)
lemma pZz: M 8 6 10 0 30 0 22 1 0 0 131:= let a:=I 2 0 0 pZq (N 1 1 1 131 pb); let b:=J 0 0 0 pZp a; let c:=I 2 0 0 b (N 1 2 0 131 (V pO)); let d:=I 2 0 0 pZt (N 1 1 1 134 pb); let e:=K 1 0 0 pZs d; let f:=J 0 0 0 pZr e; let g:=I 3 0 0 f (N 1 2 0 133 pgT); let h:=K 6 0 0 c g; let i:=J 0 0 0 h (N 1 0 3 131 (U pPc)); let j:=I 15 0 0 i (N 1 4 0 131 (V pPd)); let k:=I 2 0 0 pZv (N 1 1 1 136 pb); let l:=J 0 0 0 pZu k; let m:=I 2 0 0 l (N 1 2 0 136 (V pO)); let n:=I 2 0 0 pZy (N 1 1 1 139 pb); let o:=K 1 0 0 pZx n; let p:=J 0 0 0 pZw o; let q:=I 3 0 0 p (N 1 2 0 138 pgT); let r:=K 6 0 0 m q; let s:=J 0 0 0 r (N 1 0 3 136 (U pPc)); let t:=I 15 0 0 s (N 1 4 0 136 (V pPd)); K 22 0 0 j t
lemma pZA: Aug 12 17 18 14 0 90 84:= Z 84 7 7 (W pZe) (W pZe)
lemma pZB: M 33 12 35 54 146 0 136 1 0 0 106:= let a:=I 20 0 0 pYS (N 1 4 0 106 pYo); let b:=J 0 0 4 a (N 1 0 6 106 (U (V pQI))); let c:=I 36 4 4 b (N 1 8 0 106 (V pYr)); let d:=J 0 3 0 pYZ (N 1 0 6 114 (U pYa)); let e:=I 47 3 2 d (N 1 6 0 114 (W pQg)); let f:=K 79 8 5 c e; let g:=I 66 13 17 f (N 1 16 0 106 (U pZf)); let h:=I 20 0 0 pZo (N 1 4 0 123 pYo); let i:=J 0 0 4 h (N 1 0 6 123 (U (V pQI))); let j:=I 36 4 4 i (N 1 8 0 123 (V pYr)); let k:=J 0 0 0 pZz (N 1 0 6 131 (U pSW)); let l:=I 58 0 2 k (N 1 8 0 131 (V pQl)); let m:=K 82 8 2 j l; let n:=I 80 10 14 m (N 1 16 0 123 (U pZA)); K 136 30 24 g n
lemma pZC: Aug 8 12 16 0 96 0 48:= Z 48 0 0 (V pVB) (V pVB)
lemma pZD: Aug 1 4 6 0 15 1 1:= matrix_leaf (by decide)
lemma pZE: Aug 12 33 34 47 0 150 144:= let a:=Z 96 0 0 (W pZC) (W pVD); let b:=Z 48 0 0 (V pVB) (V pUQ); let c:=Z 9 0 1 (W ppX) (W pzA); let d:=X 15 0 0 pZD pud; let e:=Y 15 0 0 (U pud) (U d); let f:=Y 0 1 0 (U pva) (U e); let g:=Z 11 0 1 (W pMc) f; let h:=Z 25 1 1 (W c) (W g); let i:=Z 0 1 2 (W pPh) (W h); let j:=Z 35 3 9 (W i) (W pTf); let k:=Z 90 0 12 (W b) (W j); let l:=Z 90 0 12 (V a) k; let m:=Z 60 18 17 (V pQM) (V pQz); Z 144 12 35 (V l) (V m)
lemma pZF: Aug 4 5 7 1 19 10 0:= Z 0 1 0 (W ppZ) (V pxC)
lemma pZG: Aug 5 8 12 1 45 29 0:= let a:=Z 19 0 1 (W pUu) (W pZF); Z 0 0 1 (W prY) (V a)
lemma pZH: Aug 8 12 15 3 87 0 43:= Z 43 1 2 (W pZG) (V pQl)
lemma pZI: Aug 12 33 35 47 0 153 147:= let a:=Z 84 3 3 (W pZH) (W pUx); let b:=Z 78 6 14 (V a) pZA; let c:=Z 9 1 2 (W pyV) (W pMS); let d:=Z 12 0 3 (W pMf) (W c); let e:=Z 22 0 3 (W pYp) (V d); let f:=Z 12 0 0 (V pPj) (V pOO); let g:=Z 7 1 2 (W pgH) (W pKH); let h:=Z 15 0 3 (W pBh) (W g); let i:=Z 18 0 3 (W f) (V h); let j:=Z 0 3 3 (W e) (W i); let k:=Z 44 5 6 (W pQR) (W j); let l:=Z 78 4 11 (W pYH) (W k); let m:=Z 75 15 12 (V l) (V pRF); Z 147 20 27 (V b) (V m)
lemma pZJ: M 133 12 69 378 19 0 396 1 0 0 72:= let a:=I 110 53 34 pYD (N 1 32 0 72 (U pYJ)); let b:=Z 36 4 4 (W pYr) (W pYr); let c:=Z 81 8 5 (W b) (W pYc); let d:=Z 66 13 17 (V c) (V pZf); let e:=Z 80 10 14 (V pYI) (V pZA); let f:=Z 138 30 24 (V d) (V e); let g:=I 92 54 54 pZB (N 1 33 0 106 (U f)); let h:=K 187 87 108 a g; let i:=Z 116 47 34 (V pZE) (V pYJ); let j:=Z 143 34 21 (V pQA) (V pRi); let k:=Z 98 47 55 (V pZI) (V j); let l:=Z 209 81 102 (V i) (V k); I 19 195 183 h (N 1 66 0 72 (U l))
lemma pZK: M 133 12 141 774 35 0 0 1 0 0 0:= let a:=K 130 30 27 pSY pTx; let b:=Z 84 3 3 (W pUx) (W pUx); let c:=Z 89 6 9 (V b) (V pUD); let d:=K 167 15 15 pUt (N 1 33 0 18 (U (V c))); let e:=I 119 57 30 a d; let f:=K 195 87 102 e pVF; let g:=K 115 54 21 pWG (N 1 66 0 18 (U (V pWH))); let h:=I 63 75 62 g pXz; let i:=Z 148 21 21 (V pWH) (V pWH); let j:=Z 142 42 28 (V i) (V pRm); let k:=K 183 137 70 h (N 1 66 0 36 (U (V j))); let l:=I 16 189 207 f k; K 0 396 378 l pZJ
lemma pZL: M 1 5 4 0 8 0 2 0 0 0 0:= P (by decide)
lemma pZM: M 1 3 2 0 2 0 1 0 3 0 0:= P (by decide)
lemma pZN: M 2 1 2 0 1 0 0 0 4 0 0:= Q (by decide)
lemma pZO: M 1 2 2 0 1 0 1 0 4 1 0:= P (by decide)
lemma pZP: M 1 2 2 0 1 0 1 0 5 1 0:= P (by decide)
lemma pZQ: M 2 3 2 0 2 0 2 0 4 0 0:= let a:=I 1 0 0 pZO pZP; J 0 0 0 pZN a
lemma pZR: Aug 4 6 6 2 17 0 8:= Z 8 1 1 (W pgH) (W pzA)
lemma pZS: Aug 6 12 18 3 103 0 32:= let a:=Z 5 0 0 (V pyO) (V pyO); let b:=Z 5 0 1 (V a) (V pva); let c:=X 50 0 0 pXY pPZ; let d:=Z 0 1 0 (W b) (V c); Z 32 2 1 (V pRr) (V d)
lemma pZT: Aug 6 6 10 2 2 28 14:= Z 14 1 1 (W pLR) (W pLR)
lemma pZU: Aug 6 12 18 6 95 0 29:= let a:=Z 17 2 0 (W pZR) pQT; let b:=Z 0 2 2 (W a) (W pZT); Z 29 2 4 (V pRr) (V b)
lemma pZV: Aug 6 12 36 9 198 0 26:= Z 26 3 6 pZS pZU
lemma pZW: M 6 12 70 17 384 0 18 0 0 0 0:= let a:=K 2 0 0 pxw (N 0 1 0 2 (U pN)); let b:=J 0 0 0 a (N 0 1 2 0 phd); let c:=I 8 0 0 pZL b; let d:=J 0 0 0 c (N 0 0 5 0 (U psU)); let e:=I 2 0 0 pZM pZQ; let f:=K 3 0 0 e (N 0 3 0 2 (U (W pcE))); let g:=J 1 0 0 f (N 0 3 3 0 (U pcJ)); let h:=I 8 0 0 d g; let i:=K 17 0 2 h (N 0 0 0 4 (U (W pZR))); let j:=J 0 2 1 i (N 0 0 6 0 (U pYE)); let k:=K 30 3 2 j (N 0 0 0 8 (V pRr)); let l:=K 27 5 3 k (N 0 0 0 16 pZS); K 18 8 9 l (N 0 0 0 34 pZV)
lemma pZX: Aug 3 4 5 0 10 0 6:= Z 6 0 0 (W piZ) (V pff)
lemma pZY: Aug 1 9 9 0 45 0 4:= matrix_leaf (by decide)
lemma pZZ: Aug 6 9 12 1 53 34 0:= let a:=Z 5 0 1 (W pal) (W pao); let b:=Z 5 0 1 (W pfd) a; let c:=Z 4 0 1 (V pLP) (V b); let d:=Z 11 0 1 (V pIk) (V c); let e:=Z 0 0 0 (V pfg) pqq; let f:=Z 0 0 0 (V pZX) (V pBQ); let g:=Z 12 0 0 (V e) (V f); let h:=Z 0 0 0 (V peN) pqo; let i:=Z 1 0 0 (V pDR) (V pnW); let j:=Z 7 0 0 (V h) (V i); let k:=X 45 0 0 pZY j; let l:=X 45 0 0 g k; Z 0 1 0 (W d) (V l)
lemma paaa: Aug 12 139 141 811 0 0 0:= let a:=Z 32 2 1 (V pRr) (V pZZ); let b:=Z 26 3 6 a pZU; let c:=Z 17 9 9 b pZV; let d:=K 0 17 18 pZW (N 0 0 0 70 c); (U (combine (by decide) pZK d))
lemma paab: Aug 1 2 12 1 7 4 0:= matrix_leaf (by decide)
lemma paac: Aug 1 2 11 1 6 4 0:= matrix_leaf (by decide)
lemma paad: Aug 1 2 11 0 7 8 0:= matrix_leaf (by decide)
lemma paae: Aug 1 2 5 0 3 2 1:= matrix_leaf (by decide)
lemma paaf: Aug 1 2 5 0 3 4 0:= matrix_leaf (by decide)
lemma paag: Aug 2 5 7 3 10 0 2:= let a:=Z 3 1 1 (W pec) pef; Z 2 1 2 (W pec) a
lemma paah: Aug 2 5 8 4 10 0 1:= Z 1 1 3 (W pec) paag
lemma paai: Aug 5 6 6 4 12 3 7:= Z 7 3 1 (W pbN) (W puF)
lemma paaj: Aug 1 2 9 0 5 7 0:= matrix_leaf (by decide)
lemma paak: Aug 2 7 8 2 14 2 5:= Z 5 0 2 (W psC) pmg
lemma paal: Aug 2 8 9 3 18 6 1:= Z 1 1 2 (W pmd) (V paak)
lemma paam: Aug 2 9 10 5 24 3 1:= let a:=Z 1 0 5 (W pbT) (V pFk); let b:=Z 3 0 5 (W pkm) (V a); Z 1 0 5 (W pkl) (V b)
lemma paan: Aug 5 5 6 4 6 8 4:= Z 4 3 1 (U (W pic)) (W pol)
lemma paao: Aug 5 6 6 4 12 4 6:= Z 6 0 4 (W pit) (W paan)
lemma paap: Aug 12 12 14 53 0 0 8:= let a:=Z 1 1 1 (V paA) pel; let b:=Z 0 1 2 (V paA) a; let c:=Z 0 0 3 (W paaf) b; let d:=Z 0 0 3 (W paae) c; let e:=Z 1 0 1 (W pbI) pGp; let f:=Z 0 0 2 (W pbI) pbK; let g:=Z 2 1 4 (W pel) (V paai); let h:=Z 5 4 5 (W paah) (V g); let i:=Z 1 4 9 (W paah) h; let j:=Z 2 2 13 (W f) (V i); let k:=Z 0 1 15 (W e) (V j); let l:=Z 0 3 16 (W d) (V k); let m:=Z 5 1 3 (W pwy) (V paal); let n:=Z 0 1 4 (V pnj) (V m); let o:=Z 0 0 5 (W paaj) n; let p:=Z 2 0 4 (W pbT) (V pby); let q:=Z 11 1 4 (W poI) (W paao); let r:=Z 4 2 5 (W pih) (W q); let s:=Z 8 3 7 (W pFw) (W r); let t:=Z 14 4 10 (U (W p)) (W s); let u:=Z 3 5 14 (W pkI) (V t); let v:=Z 5 5 19 (W paam) (W u); let w:=Z 0 5 24 (W paam) v; let x:=Z 0 5 29 (W o) (V w); Z 8 19 34 (W l) (W x)
lemma paaq: Aug 12 12 16 61 0 0 0:= let a:=Z 1 1 5 (W pkx) (V pGF); let b:=Z 1 0 6 (W pAv) a; let c:=Z 1 0 6 (W paad) (V b); let d:=Z 0 1 6 (W paac) c; let e:=Z 0 1 7 (W paab) (V d); Z 0 8 53 (W e) paap
lemma paar: Aug 1 12 13 5 62 0 0:= matrix_leaf (by decide)
lemma paas: Aug 8 9 10 18 20 9 3:= let a:=Z 3 1 3 (V pJG) (V pGk); let b:=Z 2 0 4 (W pbT) (V a); let c:=Z 2 0 1 (W pGW) (V pkK); let d:=Z 7 0 1 (W pdm) (V c); let e:=Z 1 1 3 (W pec) pFI; let f:=Z 1 0 4 (W pcl) (V e); let g:=Z 1 0 4 (W pia) f; let h:=Z 2 1 3 (W paJ) paP; let i:=Z 9 1 3 (W pep) (W pzb); let j:=Z 5 1 4 (W pkJ) (W i); let k:=Z 4 4 5 (W h) (W j); let l:=Z 10 4 9 (W g) (W k); let m:=Z 7 1 13 (W d) (W l); Z 3 4 14 (W b) (W m)
lemma paat: Aug 8 12 13 31 36 0 0:= let a:=Z 0 1 4 (V pmd) pKo; let b:=Z 0 1 3 (W pmd) paal; let c:=Z 5 4 18 (W pKo) (V paas); let d:=Z 0 4 22 (W b) (V c); Z 0 5 26 (W a) (V d)
lemma paau: Aug 12 13 17 67 0 0 0:= let a:=Z 5 31 31 (W paat) (W paat); Z 0 5 62 (W paar) a
lemma paav: Aug 2 12 14 8 64 0 0:= Z 0 0 8 (W pEJ) pFo
lemma paaw: Aug 1 12 12 0 48 0 8:= matrix_leaf (by decide)
lemma paax: Aug 12 14 18 72 0 0 0:= let a:=Z 0 0 48 (W paaw) (V pER); let b:=Z 0 0 48 (W paaw) a; let c:=Z 16 8 48 (W paav) (V b); let d:=Z 8 8 56 (W paav) c; Z 0 8 64 (W paav) d
lemma paay: Aug 1 7 12 1 28 7 0:= matrix_leaf (by decide)
lemma paaz: Aug 2 7 12 4 25 6 0:= let a:=Z 0 1 3 (V pjL) pAY; let b:=Z 0 0 4 (W pbx) a; Z 0 0 4 (W pbx) b
lemma paaA: Aug 1 7 10 0 20 0 5:= matrix_leaf (by decide)
lemma paaB: Aug 2 7 8 4 14 0 3:= let a:=Z 4 1 2 (W phs) (V peh); Z 3 1 3 (W phs) a
lemma paaC: Aug 2 6 6 1 21 0 3:= let a:=Z 1 0 1 pN pm; let b:=Z 0 1 0 (W a) (V pDR); Z 3 0 1 (W py) (V b)
lemma paaD: Aug 5 5 6 0 4 20 5:= let a:=Z 12 0 0 (W phz) (V pEo); let b:=Y 5 0 0 (U pjE) (U a); Z 5 0 0 (W pjE) (V b)
lemma paaE: Aug 7 10 12 20 30 9 0:= let a:=Z 2 1 4 (W phs) paaB; let b:=Z 1 1 5 (W phs) a; let c:=Z 4 1 2 (W phs) paak; let d:=Z 2 1 4 (W phs) (V pFJ); let e:=Z 1 1 5 (W phs) d; let f:=Z 3 0 1 (W py) paaC; let g:=Z 3 1 0 (W phb) (W paaD); let h:=Z 24 1 1 (W f) (W g); let i:=Z 5 3 2 (W pJD) (W h); let j:=Z 2 6 5 (W e) (W i); let k:=Z 3 3 11 (W c) (V j); let l:=Z 0 6 14 (W b) (V k); Z 0 0 20 (W paaA) l
lemma paaF: Aug 1 12 12 0 49 0 8:= matrix_leaf (by decide)
lemma paaG: Aug 12 15 19 78 0 0 0:= let a:=Z 5 4 20 (W paaz) (V paaE); let b:=Z 1 4 24 (W paaz) a; let c:=Z 0 1 28 (W paay) b; let d:=Z 0 0 49 (W paaF) pGH; Z 0 29 49 (W c) (V d)
lemma paaH: Aug 1 2 12 0 11 7 0:= matrix_leaf (by decide)
lemma paaI: Aug 1 2 10 0 4 8 0:= matrix_leaf (by decide)
lemma paaJ: Aug 2 8 9 1 27 8 1:= let a:=Z 6 0 1 (W psC) phw; Z 1 0 1 (W poZ) (V a)
lemma paaK: Aug 2 10 11 4 33 7 0:= let a:=Z 7 1 1 (W pwy) (V paaJ); let b:=Z 6 1 2 (W pwy) a; Z 0 1 3 (W pFq) (V b)
lemma paaL: Aug 2 3 10 1 3 7 2:= let a:=Z 2 0 1 (W pbE) pJY; Z 2 0 1 (W pbE) a
lemma paaM: Aug 2 3 11 1 3 8 2:= Z 2 0 1 (W pbE) paaL
lemma paaN: Aug 2 9 12 5 33 5 0:= Z 0 1 4 (V pnj) pFy
lemma paaO: Aug 1 5 5 0 20 0 1:= matrix_leaf (by decide)
lemma paaP: Aug 8 8 9 5 12 31 13:= let a:=Z 5 0 0 (V pAr) (V poT); let b:=Z 2 0 0 (W pea) (V a); let c:=Z 5 0 0 (W pcl) (V b); let d:=X 20 0 0 (V paaO) paaO; let e:=X 20 0 0 paaO d; let f:=X 20 0 0 paaO e; let g:=Z 20 0 0 (W paaO) (W f); let h:=Z 20 0 0 (W paaO) g; let i:=Z 0 1 0 (W pva) (W h); let j:=Z 8 2 1 (W pih) (W i); let k:=Z 4 0 3 (W pwf) (V j); let l:=Z 26 0 3 (W c) (W k); Z 13 2 3 (W pKp) (W l)
lemma paaQ: Aug 9 12 17 38 52 0 0:= let a:=Z 4 1 3 (W pdn) (V ptb); let b:=Z 4 0 4 (W poB) a; let c:=Z 4 0 4 (W pkm) (V b); let d:=Z 4 0 4 (W pkm) c; let e:=Z 4 0 4 (W pkm) d; let f:=Z 31 0 5 (W pgD) (V paaP); let g:=Z 4 8 5 (W pmw) (W f); let h:=Z 11 6 13 (W pko) (W g); let i:=Z 0 4 19 (W e) (V h); let j:=Z 10 5 23 (W paaN) (V i); let k:=Z 5 5 28 (W paaN) j; Z 0 5 33 (W paaN) k
lemma paaR: Aug 12 19 21 92 0 0 9:= let a:=Z 0 0 4 (W paaI) paaK; let b:=Z 6 1 4 (V pGT) (V a); let c:=Z 5 1 5 (V pGT) b; let d:=Z 4 1 6 (V pGT) c; let e:=Z 3 1 7 (V pGT) d; let f:=Z 2 1 8 (V pGT) e; let g:=Z 2 0 9 (W paaH) f; let h:=Z 1 0 0 (V pqk) (V pxB); let i:=Y 12 1 0 pmS h; let j:=Z 10 2 1 (W pmQ) (V i); let k:=Z 0 1 3 (W paaM) (V j); let l:=Z 11 1 4 (W pJX) (V k); let m:=Z 10 1 5 (W pJX) l; let n:=Z 9 1 6 (W pJX) m; let o:=Z 14 38 38 (W paaQ) (W paaQ); let p:=Z 7 7 76 (W n) o; Y 0 9 83 (U g) p
lemma paaS: Aug 12 19 23 101 0 0 0:= let a:=Z 1 0 8 (W pFW) pGv; let b:=Z 0 1 8 (W pFQ) a; let c:=Z 0 0 9 (W pFW) b; Z 0 9 92 (W c) paaR
lemma paaT: Aug 2 12 16 9 66 0 0:= Z 0 1 8 (W pFj) pKl
lemma paaU: Aug 2 12 20 9 98 0 0:= let a:=Z 0 0 9 (W pFW) paaT; let b:=Z 0 0 9 (W pFW) a; let c:=Z 0 0 9 (W pFW) b; Z 0 0 9 (W pFW) c
lemma paaV: Aug 1 2 12 1 10 2 0:= matrix_leaf (by decide)
lemma paaW: Aug 2 12 15 6 69 0 4:= Z 4 0 6 (W pGx) pKn
lemma paaX: Aug 2 3 12 2 15 4 0:= let a:=Z 0 0 2 (W pT) pmQ; Z 0 0 2 (W pT) a
lemma paaY: Aug 1 10 11 0 33 0 7:= matrix_leaf (by decide)
lemma paaZ: Aug 9 10 11 27 6 18 0:= let a:=Z 4 1 3 (W pdn) (V pJn); let b:=Z 2 0 4 (W pbT) (V a); let c:=Z 4 0 4 (W pkm) (V b); let d:=Z 4 0 4 (W pkm) c; let e:=Z 4 0 1 (W pcl) (V pJh); let f:=Z 4 0 1 (W pcl) e; let g:=Z 4 0 1 (W pFD) (V f); let h:=Z 7 0 14 (W pvC) (W pAe); let i:=Z 7 0 14 (W pvC) (U h); let j:=Z 0 4 14 (W paaB) (V i); let k:=Z 0 4 18 (W pmh) (W j); let l:=Z 14 1 22 (W g) (W k); Z 0 4 23 (W d) (V l)
lemma paba: Aug 12 14 15 47 0 33 15:= let a:=Z 1 0 0 (W pl) pJb; let b:=Z 11 0 0 (V pTe) (V pTe); let c:=Z 0 2 0 (W pdA) (V b); let d:=Z 12 0 2 (W a) (V c); let e:=Z 1 0 2 (W ppA) (V d); let f:=Z 1 0 2 (W ppA) e; let g:=Z 11 1 2 (W pna) (V f); let h:=Z 0 1 3 (W paaL) (V g); let i:=Z 11 2 4 (W paaX) (V h); let j:=Z 9 2 6 (W paaX) i; let k:=Z 0 6 27 (W pHl) (W paaZ); let l:=Z 0 0 33 (W paaY) k; let m:=Z 7 0 33 (W pEN) (V l); let n:=Z 27 3 33 (W pNs) (W m); let o:=Z 24 3 36 (W pNs) n; Z 15 8 39 (W j) (V o)
lemma pabb: Aug 12 16 18 66 0 30 4:= let a:=Z 2 0 0 (W pT) pAM; let b:=Z 2 0 0 (W pT) a; let c:=Z 1 1 1 (W ps) pHc; let d:=Z 5 2 4 (W c) (V pGQ); let e:=Z 0 1 6 (W pGf) (V d); let f:=Z 6 1 7 (W pna) (V e); let g:=Z 0 0 8 (W b) (V f); let h:=Z 7 1 8 (W pJX) (V g); let i:=Z 6 1 9 (W pJX) h; let j:=Z 5 1 10 (W pJX) i; let k:=Z 0 0 8 (W pEJ) paav; let l:=Z 25 8 47 (W k) (V paba); Z 4 11 55 (W j) (V l)
lemma pabc: Aug 12 18 20 80 0 27 0:= let a:=Z 1 0 3 (W pmc) paal; let b:=Z 5 1 3 (V pkx) (V a); let c:=Z 0 1 4 (W pFu) (V b); let d:=Z 5 1 5 (V pGT) (V c); let e:=Z 4 1 6 (V pGT) d; let f:=Z 4 0 7 (W paaH) e; let g:=Z 3 1 7 (W paaV) f; let h:=Z 3 0 8 (W paaH) g; let i:=Z 3 0 8 (W paaH) h; let j:=Z 4 0 6 (W pGx) paaW; let k:=Z 4 0 6 (W pGx) j; let l:=Z 4 0 6 (W pGx) k; let m:=Z 24 6 66 (W l) (V pabb); Z 0 8 72 (W i) (V m)
lemma pabd: Aug 12 20 24 107 0 0 0:= let a:=Z 18 9 80 (W paaU) (V pabc); let b:=Z 9 9 89 (W paaU) a; Z 0 9 98 (W paaU) b
lemma pabe: Aug 1 2 11 0 5 9 0:= matrix_leaf (by decide)
lemma pabf: Aug 1 2 11 1 10 0 0:= matrix_leaf (by decide)
lemma pabg: Aug 1 3 10 0 9 7 0:= matrix_leaf (by decide)
lemma pabh: Aug 3 12 13 10 65 0 1:= let a:=Z 0 0 2 (V pl) pka; let b:=Z 0 0 2 (W pT) a; let c:=Z 0 0 2 (W pT) b; let d:=Z 1 0 1 (V pl) pjZ; let e:=Z 1 0 1 (V pl) d; let f:=Z 1 0 1 (W pT) e; let g:=Z 1 2 5 (W pkb) (V pHe); let h:=Z 2 0 7 (W pabg) (V g); let i:=Z 2 0 7 (W pabg) h; let j:=Z 0 1 7 (W f) (V i); Z 1 2 8 (W c) (V j)
lemma pabi: Aug 2 2 9 0 3 6 2:= Z 2 0 0 (W pb) pGX
lemma pabj: Aug 10 11 12 16 45 34 0:= let a:=Z 3 0 1 (V pGW) (V pFr); let b:=Z 7 0 1 (W poB) (V a); let c:=Z 7 0 1 (W poB) b; let d:=Z 5 0 1 (V pabi) (V c); let e:=Z 9 0 1 (W pOl) (V d); let f:=Z 9 0 1 (W pOl) e; let g:=Z 0 1 3 (W poR) (W pMU); let h:=Z 15 1 4 (W pDX) (W g); let i:=Z 23 3 5 (W pBf) (W h); let j:=Z 0 2 8 (W pOF) (W i); let k:=Z 18 3 10 (W pJF) (W j); let l:=Z 32 2 13 (W ppc) (W k); let m:=Z 25 0 15 (W pmL) (V l); Z 0 1 15 (W f) (W m)
lemma pabk: Aug 12 13 25 61 0 75 0:= let a:=Z 6 1 4 (W pabf) (V paaK); let b:=Z 0 0 5 (W pabe) (V a); let c:=Z 6 0 5 (W paaH) (V b); let d:=Z 6 0 5 (W paaH) c; let e:=Z 34 0 16 (W pOE) (V pabj); let f:=Z 34 0 16 (W pOE) e; let g:=Z 49 10 16 (W pabh) (W f); let h:=Z 29 6 26 (W pKm) (V g); let i:=Z 23 6 32 (W pKm) h; let j:=Z 17 6 38 (W pKm) i; let k:=Z 11 6 44 (W pKm) j; let l:=Z 5 6 50 (W pKm) k; Z 0 5 56 (W d) l
lemma pabl: Aug 1 12 15 0 91 0 6:= matrix_leaf (by decide)
lemma pabm: Aug 2 5 8 2 13 4 1:= Z 1 1 1 (V paA) poH
lemma pabn: Aug 5 12 15 10 81 0 13:= let a:=Z 2 1 0 (W pNP) (W prA); let b:=Z 0 2 1 (W pNO) a; let c:=Z 0 1 2 (V paA) pabm; let d:=Z 2 0 1 (W pde) pel; let e:=Z 3 0 0 (W pdf) (V pKh); let f:=X 24 0 0 ppL e; let g:=X 24 0 0 ppL f; let h:=X 24 0 0 ppL g; let i:=Z 0 1 0 (W pva) (V h); let j:=Z 12 1 1 (W d) (V i); let k:=Z 2 0 2 (W pOi) (V j); let l:=Z 13 3 2 (W c) (V k); let m:=Z 0 2 5 (W pOz) (V l); Z 13 3 7 (W b) (V m)
lemma pabo: Aug 1 5 10 0 25 5 0:= matrix_leaf (by decide)
lemma pabp: Aug 1 4 5 1 12 0 0:= matrix_leaf (by decide)
lemma pabq: Aug 2 2 10 1 1 8 1:= let a:=Z 1 0 1 (W pb) pJG; Z 1 0 1 (W pb) a
lemma pabr: Aug 2 10 10 2 50 1 5:= let a:=Z 1 0 2 (W pFF) (V pDY); Z 5 0 2 (W pNA) (V a)
lemma pabs: Aug 4 5 6 2 16 6 0:= Z 0 2 0 (W pqb) (W pRK)
lemma pabt: Aug 10 10 12 13 33 48 0:= let a:=Z 5 0 2 (V pOo) (V pvE); let b:=Z 6 1 2 (V pabq) (V a); let c:=Z 2 0 2 (W pmc) (V pFs); let d:=Z 2 0 2 (W pmc) c; let e:=Z 1 0 1 (W pme) (V pdT); let f:=Z 6 0 2 (W pD) (V pabs); let g:=Z 19 1 2 (W paaC) (W f); let h:=Z 0 0 3 (W pAD) (W g); let i:=Z 13 1 3 (W e) (W h); let j:=Z 32 0 4 (W pDU) (W i); let k:=Z 0 2 4 (W pvE) (W j); let l:=Z 22 2 6 (W d) (W k); let m:=Z 42 2 8 (W pabr) (W l); Z 0 3 10 (W b) (W m)
lemma pabu: Aug 12 16 17 39 0 61 36:= let a:=Z 4 0 0 (W pz) pOi; let b:=Z 13 0 0 (W pDR) (V pRK); let c:=Z 12 1 0 (W pabp) b; let d:=Z 7 0 1 (W pjf) (V pNP); let e:=Z 2 1 1 (W c) (W d); let f:=Z 16 3 2 (W pNS) (V e); let g:=Z 2 0 5 (W a) (V f); let h:=Z 20 0 5 (W pabo) (V g); let i:=Z 0 2 5 (W pOz) (V h); let j:=Z 26 7 13 (W i) (W pabt); let k:=Z 61 10 20 (W pabn) (W j); let l:=Z 61 0 30 (W pabl) k; Z 36 9 30 (W paaT) (V l)
lemma pabv: Aug 12 25 29 136 0 0 0:= let a:=Z 27 9 39 (W paaT) pabu; let b:=Z 18 9 48 (W paaT) a; let c:=Z 9 9 57 (W paaT) b; let d:=Z 0 9 66 (W paaT) c; Z 0 61 75 (V pabk) (V d)
lemma pabw: Aug 1 4 12 0 19 8 0:= matrix_leaf (by decide)
lemma pabx: Aug 1 4 11 0 12 8 0:= matrix_leaf (by decide)
lemma paby: Aug 2 4 8 2 8 6 0:= Z 0 1 1 (W paz) pEW
lemma pabz: Aug 1 4 9 0 10 0 3:= matrix_leaf (by decide)
lemma pabA: Aug 4 11 11 12 30 0 7:= let a:=Z 0 0 2 (W pbA) paby; let b:=Z 0 0 2 (W pbA) a; let c:=Z 0 0 2 (W pbA) b; let d:=Z 1 0 1 (V pbD) pbG; let e:=Z 1 0 1 (V pbD) d; let f:=Z 5 0 5 (W pfl) (V pfG); let g:=Z 1 2 5 (W pp) (V f); let h:=Z 7 0 7 (W pXT) (V g); let i:=Z 1 0 7 (W pbz) (V h); let j:=Z 5 2 7 (W pmk) (V i); let k:=Z 0 1 9 (W e) (V j); let l:=Z 0 0 10 (W pabz) k; Z 7 2 10 (W c) (V l)
lemma pabB: Aug 4 12 26 19 123 0 0:= let a:=Z 0 0 12 (W pabx) (V pabA); let b:=Z 6 1 12 (W pJr) (V a); let c:=Z 5 1 13 (W pJr) b; let d:=Z 4 1 14 (W pJr) c; let e:=Z 3 1 15 (W pJr) d; let f:=Z 2 1 16 (W pJr) e; let g:=Z 1 1 17 (W pJr) f; let h:=Z 0 1 18 (W pJr) g; Z 0 0 19 (W pabw) h
lemma pabC: Aug 2 12 22 8 96 0 3:= let a:=Z 3 1 7 (V pGT) pGZ; let b:=Z 3 0 8 (W paaH) a; Z 3 0 8 (W paaH) b
lemma pabD: Aug 5 10 12 9 39 18 0:= let a:=Z 2 1 2 (W pec) pGc; let b:=Z 2 0 3 (W peb) a; let c:=Z 1 1 3 (W pec) b; let d:=Z 1 0 4 (W peb) c; let e:=Z 1 0 2 (W pde) pabm; let f:=Z 16 0 1 (W pDS) (W pEC); let g:=Z 4 0 1 (W pEm) (V f); let h:=Z 4 0 1 (W pEm) g; let i:=Z 15 1 1 (W pOA) (V h); let j:=Z 3 1 2 (W pJi) (V i); let k:=Z 17 2 3 (W e) (V j); Z 0 4 5 (W d) (V k)
lemma pabE: Aug 2 10 10 1 45 1 8:= let a:=Z 1 0 1 (W poY) paaJ; Z 8 0 1 (W poX) (V a)
lemma pabF: Aug 2 8 8 3 8 4 4:= Z 4 1 2 (V pJG) (V pAt)
lemma pabG: Aug 8 10 10 14 32 2 16:= let a:=Z 2 0 1 (W pzH) (V poI); let b:=Z 3 1 1 (V pmd) (V a); let c:=Z 2 1 2 (V pmd) b; let d:=Z 3 0 0 (W pzH) (V pKh); let e:=Z 2 0 0 (W pea) (V d); let f:=Z 1 1 3 (W pec) pOu; let g:=Z 0 4 0 (W f) (W paaD); let h:=Z 22 0 4 (W e) (W g); let i:=Z 2 0 4 (W pwD) (V h); let j:=Z 11 4 4 (W pkB) (W i); let k:=Z 24 0 8 (W psG) (W j); let l:=Z 0 3 8 (W pabF) (W k); Z 16 3 11 (W c) (W l)
lemma pabH: Aug 4 4 4 0 1 3 12:= Z 12 0 0 (W pwk) (W pwm)
lemma pabI: Aug 4 6 6 3 18 1 4:= let a:=Z 0 1 0 (W phS) (W pabH); Z 4 2 1 (W pil) (W a)
lemma pabJ: Aug 8 10 10 14 32 3 15:= let a:=Z 3 0 3 (W pbf) (V ppK); let b:=Z 3 0 3 (W pbf) a; let c:=Z 3 0 3 (W pbT) (V b); let d:=Z 3 0 3 (W pbT) c; let e:=Z 3 0 3 (W pbT) d; let f:=Z 1 0 1 (W pea) (V pdT); let g:=Z 5 0 1 (W pbf) (V f); let h:=Z 1 0 1 (W pEs) (V g); let i:=Z 5 0 1 (W pbT) (V h); let j:=Z 2 0 2 (W py) (V pig); let k:=Z 2 0 2 (W py) j; let l:=Z 18 0 3 (W pDT) (W pabI); let m:=Z 0 2 3 (W poJ) (W l); let n:=Z 9 2 5 (W k) (W m); let o:=Z 25 1 7 (W i) (W n); let p:=Z 0 3 8 (W pabF) (W o); Z 15 3 11 (W e) (W p)
lemma pabK: Aug 12 20 20 72 0 23 37:= let a:=Z 6 0 2 (W pdm) pOF; let b:=Z 4 0 2 (V pabi) (V a); let c:=Z 8 0 2 (W pOl) (V b); let d:=Z 30 5 10 (W pAw) (W pOG); let e:=Z 0 2 15 (W c) (W d); let f:=Z 22 9 17 (W pabD) (W e); let g:=Z 13 9 26 (W pabD) f; let h:=Z 4 0 2 (V poZ) (V pEl); let i:=Z 4 0 2 (W pbT) h; let j:=Z 6 1 2 (V pabq) (V i); let k:=Z 31 1 14 (W pabE) (W pabG); let l:=Z 0 3 15 (W j) (W k); let m:=Z 3 1 2 (V psp) (V pEl); let n:=Z 3 0 3 (W pbT) m; let o:=Z 5 1 3 (V pabq) (V n); let p:=Z 31 1 14 (W pabE) (W pabJ); let q:=Z 0 4 15 (U (W o)) (W p); let r:=Z 10 18 19 (W l) (W q); Z 37 35 37 (W g) (W r)
lemma pabL: Aug 12 22 24 96 0 35 8:= let a:=Z 0 1 2 (W pGU) (V pabr); let b:=Z 5 1 3 (W pFj) (V a); let c:=Z 4 1 4 (W pFj) b; let d:=Z 3 1 5 (W pFj) c; let e:=Z 2 1 6 (W pFj) d; let f:=Z 1 1 7 (W pFj) e; let g:=Z 0 1 8 (W pFj) f; let h:=Z 6 1 4 (V pGT) pOD; let i:=Z 5 1 5 (V pGT) h; let j:=Z 4 1 6 (V pGT) i; let k:=Z 16 7 72 (W j) (V pabK); let l:=Z 32 9 79 (W g) (V k); Z 8 8 88 (W pabC) (V l)
lemma pabM: Aug 12 26 30 142 0 0 0:= let a:=Z 0 8 96 (W pabC) pabL; let b:=Z 19 19 104 (W pabB) (V a); Z 0 19 123 (W pabB) b
lemma pabN: Aug 2 12 31 10 157 0 0:= Z 0 0 10 (W pGx) pJT
lemma pabO: Aug 2 12 33 10 171 0 0:= let a:=Z 0 0 10 (W pGx) pabN; Z 0 0 10 (W pGx) a
lemma pabP: Aug 2 12 35 10 185 0 0:= let a:=Z 0 0 10 (W pGx) pabO; Z 0 0 10 (W pGx) a
lemma pabQ: Aug 1 12 33 0 165 0 7:= matrix_leaf (by decide)
lemma pabR: Aug 1 12 31 0 155 0 7:= matrix_leaf (by decide)
lemma pabS: Aug 1 12 29 0 145 0 7:= matrix_leaf (by decide)
lemma pabT: Aug 1 12 27 0 135 0 7:= matrix_leaf (by decide)
lemma pabU: Aug 1 12 25 0 125 0 7:= matrix_leaf (by decide)
lemma pabV: Aug 1 12 23 0 115 0 7:= matrix_leaf (by decide)
lemma pabW: Aug 1 5 12 0 25 7 0:= matrix_leaf (by decide)
lemma pabX: Aug 2 5 7 2 7 5 1:= Z 1 1 1 (V paA) (V pjr)
lemma pabY: Aug 3 3 6 3 0 6 1:= Z 1 1 2 (W pu) pjS
lemma pabZ: Aug 5 11 12 23 8 2 0:= let a:=Z 1 0 2 (W pde) pabX; let b:=Z 1 0 2 (W pde) a; let c:=Z 2 0 2 (W pz) pno; let d:=Z 2 0 2 (W pz) c; let e:=Z 2 0 2 (W pz) d; let f:=Y 0 0 3 (U pwh) (U pabY); let g:=Z 2 2 3 (V pqt) f; let h:=Z 1 1 3 (W pyb) (W paS); let i:=Z 6 1 4 (W pef) (W h); let j:=Z 5 1 5 (W pef) i; let k:=Z 5 4 6 (W piJ) (V j); let l:=Z 1 4 10 (W piJ) k; let m:=Z 0 5 14 (W g) (V l); let n:=Z 1 2 19 (W e) (V m); Z 0 2 21 (W b) (V n)
lemma paca: Aug 1 12 19 0 95 0 7:= matrix_leaf (by decide)
lemma pacb: Aug 1 12 17 0 85 0 7:= matrix_leaf (by decide)
lemma pacc: Aug 12 23 24 115 0 3 0:= let a:=Z 2 0 23 (W pabW) (V pabZ); let b:=Z 2 0 23 (W pabW) a; let c:=Z 2 0 23 (W pabW) b; let d:=Z 2 0 23 (W pabW) c; let e:=Z 2 0 23 (W pabW) d; let f:=Z 2 0 23 (W pabW) e; let g:=Z 2 0 23 (W pabW) f; let h:=Z 2 0 23 (W pabW) g; let i:=Z 2 0 23 (W pabW) h; let j:=Z 2 0 23 (W pabW) i; let k:=Z 2 0 23 (W pabW) j; let l:=Z 2 0 23 (W pabW) k; let m:=Z 15 6 54 (W paaW) (V pHn); let n:=Z 15 0 60 (W pHa) m; let o:=Z 4 8 60 (W pGA) (V n); let p:=Z 17 0 68 (W pacb) (V o); let q:=Z 17 0 68 (W pacb) p; let r:=Z 10 8 68 (W pKd) (V q); let s:=Z 19 0 76 (W paca) (V r); let t:=Z 9 8 76 (W pKe) (V s); let u:=Z 1 8 84 (W pKe) t; Z 0 23 92 (W l) (V u)
lemma pacd: Aug 12 31 33 155 0 26 0:= let a:=Z 0 0 115 (W pabV) pacc; let b:=Z 0 10 115 (W pJO) (V a); let c:=Z 0 0 125 (W pabU) b; let d:=Z 0 0 125 (W pabU) c; let e:=Z 4 10 125 (W pJQ) (V d); let f:=Z 0 0 135 (W pabT) (V e); let g:=Z 0 0 135 (W pabT) f; let h:=Z 8 10 135 (W pJS) (V g); let i:=Z 0 0 145 (W pabS) (V h); let j:=Z 0 0 145 (W pabS) i; let k:=Z 12 10 145 (W pabN) (V j); let l:=Z 0 0 155 (W pabR) (V k); Z 0 0 155 (W pabR) l
lemma pace: Aug 12 35 35 175 0 0 20:= let a:=Z 16 10 155 (W pabO) (V pacd); let b:=Z 0 0 165 (W pabQ) (V a); let c:=Z 0 0 165 (W pabQ) b; Z 20 10 165 (W pabP) (V c)
lemma pacf: Aug 12 35 39 195 0 0 0:= let a:=Z 10 10 175 (W pabP) pace; Z 0 10 185 (W pabP) a
lemma pacg: Aug 1 5 12 0 28 7 0:= matrix_leaf (by decide)
lemma pach: Aug 1 2 5 0 1 5 0:= matrix_leaf (by decide)
lemma paci: Aug 2 5 12 1 27 10 0:= let a:=Z 0 0 1 (W pcT) (V pef); let b:=Z 0 0 1 (W pcT) a; let c:=Z 0 0 1 (W pcT) b; Z 0 0 1 (W pach) c
lemma pacj: Aug 5 5 12 4 20 24 0:= let a:=Z 1 1 2 (W pJj) pLD; Z 0 1 3 (W pJj) a
lemma pack: Aug 2 5 8 2 18 2 1:= let a:=Z 2 0 1 (W pde) (V pnx); Z 1 1 1 (V paA) a
lemma pacl: Aug 5 6 8 1 23 18 0:= Z 0 1 0 (W pva) (V pBi)
lemma pacm: Aug 5 12 40 28 173 0 0:= let a:=Z 0 1 2 (V paA) pack; let b:=Z 17 1 1 (W pny) (V pacl); let c:=Z 2 0 2 (W pOi) (V b); let d:=Z 18 3 2 (W a) (V c); let e:=Z 0 2 5 (W pOz) (V d); let f:=Z 18 3 7 (V pNQ) (V e); let g:=Z 14 4 10 (V pacj) f; let h:=Z 10 4 14 (V pacj) g; let i:=Z 6 4 18 (V pacj) h; let j:=Z 2 4 22 (V pacj) i; let k:=Z 1 1 26 (W paci) j; let l:=Z 0 1 27 (W paci) k; Z 0 0 28 (W pacg) l
lemma pacn: Aug 3 7 12 1 40 16 0:= let a:=Z 1 0 0 (W puM) (V pXU); Z 0 1 0 (W pxO) a
lemma paco: Aug 2 3 10 1 0 9 2:= let a:=Z 2 0 1 (W pbE) pxP; Z 2 0 1 (W pbE) a
lemma pacp: Aug 2 8 10 0 39 9 1:= Z 1 0 0 (W ppx) (V pvf)
lemma pacq: Aug 3 10 12 1 59 16 0:= Z 0 1 0 (W paco) (V pPZ)
lemma pacr: Aug 3 12 31 7 166 0 10:= let a:=Z 15 1 1 (V pacq) (V pacq); let b:=Z 14 1 2 (V pacn) a; let c:=Z 12 2 3 (W paaX) b; Z 10 2 5 (W paaX) c
lemma pacs: Aug 1 5 11 0 22 0 3:= matrix_leaf (by decide)
lemma pact: Aug 1 5 9 0 18 0 3:= matrix_leaf (by decide)
lemma pacu: Aug 2 5 7 3 11 1 1:= Z 1 0 3 (W pz) pbN
lemma pacv: Aug 5 11 12 22 11 3 0:= let a:=Z 0 0 4 (W pz) pvY; let b:=Z 0 0 4 (W pz) a; let c:=Z 0 0 4 (W pz) b; let d:=Z 0 0 4 (W pz) c; let e:=Z 1 0 3 (W pz) pacu; let f:=Z 0 0 10 (W plK) pFN; let g:=Z 1 3 10 (W pacu) (V f); let h:=Z 1 0 13 (W prn) g; let i:=Z 1 3 13 (W e) (V h); let j:=Z 0 2 16 (W pOg) (V i); let k:=Z 0 0 18 (W pact) j; let l:=Z 0 4 18 (W d) (V k); Z 0 0 22 (W pacs) l
lemma pacw: Aug 5 12 24 22 102 0 3:= let a:=Z 3 0 22 (W pabW) (V pacv); let b:=Z 3 0 22 (W pabW) a; let c:=Z 3 0 22 (W pabW) b; let d:=Z 3 0 22 (W pabW) c; let e:=Z 3 0 22 (W pabW) d; let f:=Z 3 0 22 (W pabW) e; let g:=Z 3 0 22 (W pabW) f; let h:=Z 3 0 22 (W pabW) g; let i:=Z 3 0 22 (W pabW) h; let j:=Z 3 0 22 (W pabW) i; let k:=Z 3 0 22 (W pabW) j; let l:=Z 3 0 22 (W pabW) k; Z 3 0 22 (W pabW) l
lemma pacx: Aug 1 3 11 0 1 0 3:= matrix_leaf (by decide)
lemma pacy: Aug 1 3 11 0 18 5 0:= matrix_leaf (by decide)
lemma pacz: Aug 1 3 9 0 15 4 0:= matrix_leaf (by decide)
lemma pacA: Aug 3 3 6 0 1 5 6:= Z 6 0 0 (W pal) ptt
lemma pacB: Aug 3 12 16 1 76 0 20:= let a:=Z 6 0 0 (W pal) pacA; let b:=Z 6 0 0 (W pal) a; let c:=Z 1 0 0 (W b) (V pPB); let d:=Z 15 0 0 (W pacz) (V c); let e:=Z 15 0 0 (W pacz) d; let f:=Z 0 1 0 (W paco) (V e); let g:=Z 17 0 1 (W pacy) (V f); let h:=Z 0 0 1 (W pacx) (V g); let i:=Z 20 0 1 (W pHf) (V h); let j:=Z 20 0 1 (W pHf) i; let k:=Z 20 0 1 (W pHf) j; let l:=Z 20 0 1 (W pHf) k; Z 20 0 1 (W pHf) l
lemma pacC: Aug 3 12 29 1 141 0 20:= let a:=Z 20 0 1 (W pHf) pacB; let b:=Z 20 0 1 (W pHf) a; let c:=Z 20 0 1 (W pHf) b; let d:=Z 20 0 1 (W pHf) c; let e:=Z 20 0 1 (W pHf) d; let f:=Z 20 0 1 (W pHf) e; let g:=Z 20 0 1 (W pHf) f; let h:=Z 20 0 1 (W pHf) g; let i:=Z 20 0 1 (W pHf) h; let j:=Z 20 0 1 (W pHf) i; let k:=Z 20 0 1 (W pHf) j; let l:=Z 20 0 1 (W pHf) k; Z 20 0 1 (W pHf) l
lemma pacD: Aug 2 12 25 8 127 0 2:= let a:=Z 2 0 8 (W pGx) pKf; let b:=Z 2 0 8 (W pGx) a; let c:=Z 2 0 8 (W pGx) b; let d:=Z 2 0 8 (W pGx) c; Z 2 0 8 (W pGx) d
lemma pacE: Aug 5 12 13 18 37 0 7:= let a:=Z 1 0 2 (V pbI) pabX; let b:=Z 1 0 2 (W pde) a; let c:=Z 2 0 0 (W pbI) ptr; let d:=Z 2 0 0 (W pjH) c; let e:=Z 2 4 3 (W pA) (W pos); let f:=Z 6 2 7 (W prx) (V e); let g:=Z 1 3 9 (W paag) (V f); let h:=Z 6 2 12 (W pack) (V g); let i:=Z 2 0 14 (W d) (V h); let j:=Z 6 2 14 (W pOh) (V i); let k:=Z 0 2 16 (W b) (V j); let l:=Z 7 0 18 (W pabW) (V k); Z 7 0 18 (W pabW) l
lemma pacF: Aug 2 4 12 2 16 8 0:= let a:=Z 0 0 2 (V pbD) paby; let b:=Z 0 0 2 (W pbA) a; Z 0 0 2 (W pbA) b
lemma pacG: Aug 2 4 10 0 14 13 0:= let a:=Z 0 0 0 (W pdg) pBC; let b:=Z 0 0 0 (W pdg) a; Z 0 0 0 (W ped) b
lemma pacH: Aug 1 4 9 0 9 0 3:= matrix_leaf (by decide)
lemma pacI: Aug 4 12 15 11 74 0 7:= let a:=Z 0 0 0 (W pdg) pacG; let b:=Z 0 0 0 (W ped) a; let c:=Z 3 0 1 (W pj) pBu; let d:=Z 3 0 1 (W pcz) c; let e:=Z 3 0 1 (W pcz) d; let f:=Z 1 0 3 (W pwi) (V pabI); let g:=Z 1 3 3 (W pFc) (V f); let h:=Z 1 0 6 (W pBw) g; let i:=Z 3 2 6 (W pcs) (V h); let j:=Z 1 0 8 (W pacH) (V i); let k:=Z 6 0 8 (W pacG) (V j); let l:=Z 0 1 8 (W e) (V k); let m:=Z 7 2 9 (W pacF) (V l); Z 7 0 11 (W b) m
lemma pacJ: Aug 1 2 11 0 4 9 0:= matrix_leaf (by decide)
lemma pacK: Aug 1 11 11 0 11 0 10:= matrix_leaf (by decide)
lemma pacL: Aug 1 9 11 0 45 6 0:= matrix_leaf (by decide)
lemma pacM: Aug 1 9 10 0 9 9 0:= matrix_leaf (by decide)
lemma pacN: Aug 12 14 17 37 0 58 31:= let a:=Z 0 0 4 (W paaI) (V pBp); let b:=Z 6 0 4 (W pGy) (V a); let c:=Z 0 0 4 (W pacJ) (V b); let d:=Z 0 0 2 (W pNq) (V pwr); let e:=Z 8 0 2 (W pGy) (V d); let f:=Z 0 0 9 (W pacM) (V pwG); let g:=Z 36 0 9 (W pacL) (V f); let h:=Z 46 2 9 (W e) (W g); let i:=Z 0 0 11 (W pacK) (U (W h)); let j:=Z 42 4 11 (W c) (W i); let k:=Z 50 10 15 (W pabh) (W j); let l:=Z 37 6 25 (W pKn) (V k); Z 31 6 31 (W pKn) l
lemma pacO: Aug 12 23 23 92 0 19 33:= let a:=Z 7 0 18 (W pabW) pacE; let b:=Z 7 0 18 (W pabW) a; let c:=Z 7 0 18 (W pabW) b; let d:=Z 7 0 18 (W pabW) c; let e:=Z 7 0 18 (W pabW) d; let f:=Z 7 0 18 (W pabW) e; let g:=Z 7 0 18 (W pabW) f; let h:=Z 7 0 18 (W pabW) g; let i:=Z 7 0 18 (W pabW) h; let j:=Z 7 0 18 (W pabW) i; let k:=Z 5 2 11 (W pacF) pacI; let l:=Z 45 13 37 (W k) (V pacN); let m:=Z 28 8 50 (W pKd) (V l); let n:=Z 20 8 58 (W pKd) m; let o:=Z 12 8 66 (W pKd) n; Z 33 18 74 (W j) (V o)
lemma pacP: Aug 12 29 31 137 0 36 5:= let a:=Z 5 0 6 (W pNp) pNv; let b:=Z 15 1 1 (V pacn) (V pacq); let c:=Z 13 2 2 (W paaX) b; let d:=Z 11 2 4 (W paaX) c; let e:=Z 9 2 6 (W paaX) d; let f:=Z 7 2 8 (W paaX) e; let g:=Z 5 2 10 (W paaX) f; let h:=Z 9 10 92 (W pJN) (V pacO); let i:=Z 25 8 102 (W pacD) (V h); let j:=Z 17 8 110 (W pacD) i; let k:=Z 1 12 118 (W g) (V j); let l:=Z 16 6 130 (W a) (V k); Z 5 1 136 (W pacC) (V l)
lemma pacQ: Aug 12 36 40 201 0 0 0:= let a:=Z 3 0 22 (W pabW) pacw; let b:=Z 3 0 22 (W pabW) a; let c:=Z 3 0 22 (W pabW) b; let d:=Z 3 0 22 (W pabW) c; let e:=Z 3 0 22 (W pabW) d; let f:=Z 3 0 22 (W pabW) e; let g:=Z 3 0 22 (W pabW) f; let h:=Z 14 22 137 (W g) (V pacP); let i:=Z 7 7 159 (W pacr) h; let j:=Z 0 7 166 (W pacr) i; Y 0 28 173 (U pacm) j
lemma pacR: Aug 4 6 7 2 14 2 10:= Z 10 1 1 (W pyV) (V pKF)
lemma pacS: Aug 3 5 7 0 20 9 0:= Z 0 0 0 (W prv) (V pZX)
lemma pacT: Aug 7 10 12 3 57 36 0:= let a:=Z 6 0 3 (V pacS) (V pyH); let b:=Y 32 3 0 (U a) (U pRB); Z 0 0 3 (W puT) (W b)
lemma pacU: Aug 7 12 14 7 73 0 32:= let a:=Z 0 2 2 (V pacR) (V pKD); Z 32 4 3 (W a) (V pacT)
lemma pacV: Aug 12 14 15 20 0 60 60:= let a:=Z 0 4 4 (W pRI) (W pLm); let b:=Z 28 5 8 (W pKA) (W a); Z 60 7 13 (W pacU) (W b)
lemma pacW: Aug 12 15 28 40 0 120 40:= Z 40 20 20 (V pacV) (V pacV)
lemma pacX: Aug 12 28 30 80 0 80 80:= Z 80 40 40 (V pacW) (V pacW)
lemma pacY: Aug 12 30 56 160 0 160 0:= Z 0 80 80 (V pacX) (V pacX)
lemma pacZ: Aug 12 56 60 320 0 0 0:= Z 0 160 160 (V pacY) (V pacY)
lemma pada: Aug 4 6 6 2 14 0 10:= Z 10 1 1 (W pyV) (W pyV)
lemma padb: Aug 6 6 7 2 1 19 14:= Z 14 0 2 (W pAF) (W pada)
lemma padc: Aug 6 7 12 3 34 33 0:= Z 0 1 2 (W pOs) (W padb)
lemma padd: Aug 4 6 7 1 21 1 9:= Z 9 0 1 (W pvI) (W pzA)
lemma pade: Aug 7 8 12 4 44 33 0:= let a:=Z 20 1 1 (W padd) (W padd); Z 0 2 2 (W a) (W pSn)
lemma padf: Aug 7 12 14 7 77 0 30:= Z 30 3 4 (W padc) (V pade)
lemma padg: Aug 6 6 6 3 0 14 14:= Z 14 2 1 (W poS) (W pRp)
lemma padh: Aug 4 6 6 3 12 2 7:= Z 7 1 2 (W pir) (W pyX)
lemma padi: Aug 6 6 8 4 3 17 12:= Z 12 2 2 (W phU) (W pIY)
lemma padj: Aug 6 8 12 3 40 33 0:= let a:=Z 18 1 0 (W pcX) pQT; Z 0 1 2 (W a) (W pYF)
lemma padk: Aug 8 8 12 8 35 35 0:= Z 0 4 4 (U (W pLm)) (W pLm)
lemma padl: Aug 8 12 14 11 68 0 32:= Z 32 3 8 (W padj) (V padk)
lemma padm: Aug 6 7 7 1 4 16 20:= let a:=Z 7 0 1 (W pNd) (W pKF); Z 20 0 1 (W pNg) (W a)
lemma padn: Aug 4 6 7 3 17 1 7:= Z 7 1 2 (W pir) (W pKH)
lemma pado: Aug 6 7 7 4 1 15 16:= let a:=Z 8 0 1 (V pMG) (V pKG); Z 16 1 3 (W a) (W padn)
lemma padp: Aug 6 6 8 2 2 20 15:= Z 15 1 1 (W poU) (W poU)
lemma padq: Aug 6 8 12 4 40 30 0:= Z 0 2 2 (W padp) (W padp)
lemma padr: Aug 2 5 6 0 20 4 0:= Z 0 0 0 (V pzE) (V pzE)
lemma pads: Aug 2 3 5 0 12 2 0:= Z 0 0 0 (W pfv) (V pfd)
lemma padt: Aug 5 10 12 4 54 23 0:= Z 0 2 2 (V pLX) (V pMO)
lemma padu: Aug 5 6 10 2 24 2 13:= Z 13 1 1 (V pLJ) (V pLJ)
lemma padv: Aug 5 10 12 4 50 25 0:= Z 0 2 2 (V padu) (V pLX)
lemma padw: Aug 6 10 10 4 4 23 25:= Z 25 2 2 (W pMP) (V pLV)
lemma padx: Aug 10 10 12 8 46 50 0:= Z 0 4 4 (W padw) (W padw)
lemma pady: Aug 12 28 29 68 0 87 95:= let a:=Z 70 7 7 (W padf) (W padf); let b:=Z 0 0 3 (W pQC) (W padg); let c:=Z 12 0 3 (W pNk) (W padh); let d:=Z 0 3 4 (W c) (W padi); let e:=Z 21 3 7 (W b) (V d); let f:=Z 58 10 11 (W e) (W padl); let g:=Z 39 14 21 (V a) (V f); let h:=Z 0 1 4 (W padm) (U (W pado)); let i:=Z 29 3 5 (W padc) (W h); let j:=Z 9 0 1 (W pvI) (W pPu); let k:=Z 20 0 1 (W pPM) (W j); let l:=Z 0 1 2 (W k) (W pPN); let m:=Z 37 4 3 (W padq) (W l); let n:=Z 61 8 7 (W i) (W m); let o:=Z 21 2 4 (W pOy) (V padt); let p:=Z 42 4 8 (W padv) (W padx); let q:=Z 69 6 12 (W o) (W p); let r:=Z 48 15 18 (V n) (V q); Z 95 35 33 (V g) (V r)
lemma padz: Aug 7 12 14 14 64 0 21:= Z 21 7 7 (W pNj) (W pNj)
lemma padA: Aug 12 14 15 28 0 57 42:= let a:=Z 25 7 7 (V pNj) (V pNj); let b:=Z 32 7 7 (W pQv) (W pQv); Z 42 14 14 (W a) (W b)
lemma padB: Aug 6 6 7 2 2 18 14:= Z 14 0 2 (W pAF) (W phU)
lemma padC: Aug 7 12 14 7 71 0 33:= let a:=Z 0 2 2 (W padB) (W padB); Z 33 4 3 (W a) (V pPO)
lemma padD: Aug 8 12 14 9 69 0 36:= let a:=Z 12 0 3 (W pMf) (W pMR); let b:=Z 0 2 3 (W pKu) (W a); Z 36 5 4 (W b) (W pQJ)
lemma padE: Aug 5 6 7 2 18 3 10:= Z 10 2 0 (W pxl) (W pLp)
lemma padF: Aug 8 12 15 7 78 0 39:= Z 39 3 4 (W pPO) (V pQJ)
lemma padG: Aug 12 15 15 15 0 70 70:= let a:=Z 10 0 3 (W ptv) (W pPG); let b:=Z 0 2 3 (V padE) (V a); let c:=Z 31 5 3 (W b) (V pacT); Z 70 8 7 (W c) (W padF)
lemma padH: Aug 4 6 7 0 23 1 10:= Z 10 0 0 (W pvI) (W ppX)
lemma padI: Aug 6 7 8 2 0 22 18:= Z 18 1 1 (W pQr) (W pQr)
lemma padJ: Aug 7 8 12 2 42 41 0:= let a:=Z 23 0 0 (W padH) (W padH); Z 0 0 2 (W a) (W padI)
lemma padK: Aug 8 12 14 8 73 0 36:= Z 36 2 6 (W padJ) (W pNm)
lemma padL: Aug 12 14 16 16 0 72 65:= Z 65 8 8 (W padK) (W padK)
lemma padM: Aug 4 6 6 0 18 2 10:= Z 10 0 0 (W pvI) (W pvI)
lemma padN: Aug 8 12 14 15 66 0 24:= let a:=Z 15 0 3 (W padM) (W pAB); let b:=Z 0 3 4 (W a) (W padi); let c:=Z 20 2 2 (W pOW) (W pLo); let d:=Z 0 4 4 (W c) (W pRI); Z 24 7 8 (W b) (W d)
lemma padO: Aug 12 14 16 23 0 60 58:= Z 58 8 15 (W padK) (W padN)
lemma padP: Aug 8 12 15 10 75 0 34:= Z 34 6 4 (W pNm) (W pYr)
lemma padQ: Aug 7 8 12 5 37 36 0:= let a:=Z 21 0 2 (W padH) (W pKD); let b:=Z 12 0 0 (W pIl) (V pPj); let c:=Z 15 0 3 (W b) (W pKI); Z 0 2 3 (W a) (W c)
lemma padR: Aug 12 16 29 45 0 119 41:= let a:=Z 57 11 11 (W padl) (W padl); let b:=Z 29 5 8 (W padQ) (W pLn); let c:=Z 62 10 13 (W padP) (W b); Z 41 22 23 (V a) (V c)
lemma padS: Aug 7 8 12 8 32 31 0:= let a:=Z 12 2 2 (W pacR) (W pacR); Z 0 4 4 (W pKE) (W a)
lemma padT: Aug 6 6 7 3 3 13 15:= Z 15 0 3 (W pBg) (W pAB)
lemma padU: Aug 3 3 3 1 0 3 4:= Z 4 1 0 (W pS) (W pyN)
lemma padV: Aug 6 6 8 2 2 24 12:= Z 12 1 1 (W pQO) (W pQO)
lemma padW: Aug 6 6 10 5 1 24 11:= let a:=Z 10 3 1 (W pij) (W pLT); Z 11 1 4 (W pLR) (W a)
lemma padX: Aug 6 10 10 7 2 20 22:= Z 22 2 5 (W pMP) (V padW)
lemma padY: Aug 12 16 29 48 0 116 37:= let a:=Z 24 8 8 (W padS) (W padS); let b:=Z 53 9 16 (W padD) (W a); let c:=Z 0 0 1 (W pdv) (W padU); let d:=Z 9 0 1 (V pyA) (V c); let e:=Z 10 1 2 (W d) (W pyW); let f:=Z 0 3 3 (W padT) (W e); let g:=Z 0 2 2 (W padp) (W padV); let h:=Z 21 6 4 (V f) (V g); let i:=Z 28 1 1 (W pQV) (W pMN); let j:=Z 0 2 7 (W i) (U (W padX)); let k:=Z 41 4 9 (W padv) (W j); let l:=Z 63 10 13 (W h) (W k); Z 37 25 23 (V b) (V l)
lemma padZ: Aug 12 57 61 326 0 0 0:= let a:=Z 50 14 14 (W padz) (W padz); let b:=Z 14 28 28 (V a) padA; let c:=Z 62 7 9 (W padC) (W padD); let d:=Z 54 16 15 (V c) padG; let e:=Z 76 56 31 (V b) (V d); let f:=Z 0 68 87 (V pady) (V e); let g:=Z 56 16 16 (V padL) (V padL); let h:=Z 37 23 23 (V padO) (V padO); let i:=Z 84 32 46 (V g) (V h); let j:=Z 71 45 48 (V padR) (V padY); let k:=Z 0 78 93 (V i) (V j); Z 0 155 171 (V f) (V k)
lemma paea: Aug 5 7 12 1 39 29 0:= let a:=Z 19 0 1 (W pacS) (W pZF); Z 0 0 1 (W prX) (V a)
lemma paeb: Aug 6 7 7 0 0 21 21:= Z 21 0 0 (W pNg) (W pPM)
lemma paec: Aug 7 7 12 0 42 42 0:= Z 0 0 0 (W paeb) (W paeb)
lemma paed: Aug 6 7 8 0 0 24 21:= Z 21 0 0 (W pPM) (W pPM)
lemma paee: Aug 7 8 12 0 48 42 0:= Z 0 0 0 (W paed) (W paed)
lemma paef: Aug 2 4 4 0 0 0 8:= Z 8 0 0 (V pfw) (V pfw)
lemma paeg: Aug 1 7 7 0 28 0 3:= matrix_leaf (by decide)
lemma paeh: Aug 6 7 12 1 37 37 0:= let a:=Z 0 0 0 (W pfe) pff; let b:=Z 0 0 0 (W pqp) (V pfg); let c:=Z 9 0 0 (W a) (V b); let d:=Z 1 0 0 pcH pbO; let e:=Z 0 0 0 (V pob) (V peN); let f:=Z 5 0 0 (V d) (V e); let g:=X 28 0 0 paeg f; let h:=X 28 0 0 c g; Z 0 1 0 (W pwb) (V h)
lemma paei: Aug 8 12 14 10 72 0 32:= Z 32 5 5 (W padQ) (W padQ)
lemma paej: Aug 4 6 10 1 28 0 11:= Z 11 0 1 (V pPd) (V pLT)
lemma paek: Aug 12 15 29 35 0 135 45:= let a:=Z 31 1 6 (W paeh) (V pNm); let b:=Z 65 7 10 (W a) (W paei); let c:=Z 0 1 1 pLJ pLJ; let d:=Z 11 0 0 (W pgB) (W pgB); let e:=Z 11 0 0 (W poM) d; let f:=Z 10 0 5 (V pUA) (V pjG); let g:=Z 0 0 5 (V e) (V f); let h:=Z 19 2 5 (W c) (V g); let i:=Z 23 1 5 (W paej) (V padW); let j:=Z 0 1 6 (W pQU) (U (W i)); let k:=Z 43 4 7 (W padv) (W j); let l:=Z 70 7 11 (W h) (W k); Z 45 17 18 (V b) (V l)
lemma pael: Aug 5 5 12 1 28 28 0:= let a:=Z 0 1 0 (W puZ) (W prV); Z 0 0 1 (W prV) (U a)
lemma paem: Aug 5 12 15 2 87 0 27:= let a:=Z 4 0 1 pPS puZ; let b:=Z 0 1 0 (W a) (V pQa); Z 27 1 1 (V pael) (V b)
lemma paen: Aug 5 6 10 1 27 1 14:= Z 14 0 1 (V pUA) (V pLJ)
lemma paeo: Aug 5 10 12 2 54 28 0:= Z 0 1 1 (V paen) (V paen)
lemma paep: Aug 5 6 10 0 30 0 15:= Z 15 0 0 (V pUA) (V pUA)
lemma paeq: Aug 5 6 6 0 18 3 12:= Z 12 0 0 (W pMc) (W pLp)
lemma paer: Aug 5 6 10 0 30 5 12:= Z 12 0 0 (W pLp) paeq
lemma paes: Aug 6 10 10 0 5 27 30:= Z 30 0 0 (W paep) (W paer)
lemma paet: Aug 10 12 15 7 82 0 49:= let a:=Z 13 1 3 (W pRp) padg; let b:=Z 24 1 4 (W paej) (V a); let c:=Z 0 0 5 (W paes) (W b); Z 49 2 5 (W paeo) (W c)
lemma paeu: Aug 5 10 12 2 56 27 0:= Z 0 1 1 (V paen) (V pQV)
lemma paev: Aug 4 5 10 1 2 19 8:= let a:=Z 8 1 0 (W peo) (V pgf); Z 8 0 1 (V pgf) a
lemma paew: Aug 5 10 12 3 53 26 0:= let a:=Z 15 0 0 (W pxA) (W pxB); let b:=Z 15 0 0 pxD a; let c:=Z 3 0 2 (V pUz) (V pNO); let d:=Y 0 2 1 (U c) (U paev); Z 0 0 3 (W b) (V d)
lemma paex: Aug 6 10 10 3 3 25 26:= Z 26 1 2 (W paej) (V pLV)
lemma paey: Aug 10 10 12 6 50 52 0:= Z 0 3 3 (W paex) (W paex)
lemma paez: Aug 12 15 15 12 0 73 75:= let a:=Z 26 1 2 (V pael) (V paeu); let b:=Z 47 3 6 (W paew) (W paey); Z 75 3 9 (W a) (W b)
lemma paeA: Aug 12 15 30 21 0 155 64:= let a:=Z 80 2 7 (W paem) (W paet); Z 64 9 12 (V a) (V paez)
lemma paeB: Aug 12 30 30 42 0 128 134:= Z 134 21 21 (V paeA) (V paeA)
lemma paeC: Aug 12 30 59 83 0 263 87:= let a:=Z 0 0 0 (V pTJ) (V pTJ); let b:=Z 29 0 1 (V a) (V paea); let c:=Z 58 1 1 (W pXZ) (W pXZ); let d:=Z 79 1 2 (W b) (W c); let e:=Z 42 0 0 (V paec) (V paee); let f:=Z 87 0 3 (W e) (W pZH); let g:=Z 84 3 3 (V d) f; let h:=Z 129 6 35 (V g) (V paek); Z 87 41 42 (V h) (V paeB)
lemma paeD: Aug 7 12 14 0 84 0 42:= Z 42 0 0 (V paec) (V paec)
lemma paeE: Aug 12 14 16 15 0 76 64:= let a:=Z 44 0 4 (W paee) (W pade); Z 64 4 11 (W a) (W padl)
lemma paeF: Aug 8 8 12 4 39 44 0:= Z 0 0 4 (W pYq) (W pUh)
lemma paeG: Aug 8 12 14 7 77 0 36:= Z 36 3 4 (W padj) (W paeF)
lemma paeH: Aug 12 14 16 7 0 84 77:= let a:=Z 48 0 0 (W paee) (W paee); Z 77 0 7 (W a) (W paeG)
lemma paeI: Aug 12 16 16 16 0 75 75:= let a:=Z 44 0 4 (V pVB) (V paeF); let b:=Z 31 4 8 (W paeF) (V padk); Z 75 4 12 (W a) (W b)
lemma paeJ: Aug 12 16 30 23 0 152 68:= Z 68 7 16 (V paeH) paeI
lemma paeK: Aug 12 30 60 87 0 264 83:= let a:=Z 77 0 7 (W paeD) (W padf); let b:=Z 57 7 15 (V a) paeE; let c:=Z 130 22 23 (V b) (V paeJ); Z 83 42 45 (V paeB) (V c)
lemma paeL: Aug 8 12 14 3 79 0 44:= let a:=Z 0 0 2 (V pYp) (V pLl); Z 44 2 1 (W a) (V pQd)
lemma paeM: Aug 12 14 16 6 0 88 76:= Z 76 3 3 (W paeL) (W paeL)
lemma paeN: Aug 8 12 15 4 81 0 44:= Z 44 0 4 (W paee) (V paeF)
lemma paeO: Aug 10 12 15 3 84 0 57:= Z 57 1 2 (W pXZ) (W pQl)
lemma paeP: Aug 12 15 16 6 0 86 84:= Z 84 3 3 (W pZH) (W pZH)
lemma paeQ: Aug 8 8 12 4 38 45 0:= let a:=Z 4 0 0 (V pQN) (V pQN); let b:=Z 26 0 0 (W a) (V pRs); Z 0 0 4 (W b) (W pUh)
lemma paeR: Aug 8 12 15 9 81 0 33:= Z 33 5 4 (W padQ) (W paeQ)
lemma paeS: Aug 12 16 30 29 0 146 60:= let a:=Z 69 3 10 (W paeL) (W paei); let b:=Z 30 4 8 (W paeQ) (W pLn); let c:=Z 77 4 12 (W pYH) (W b); Z 60 13 16 (V a) (V c)
lemma paeT: Aug 12 59 63 168 0 189 179:= let a:=Z 67 7 6 (W pacU) (W pPP); let b:=Z 60 13 12 (V a) (V paez); let c:=Z 74 4 7 (W paeN) (W padF); let d:=Z 77 6 11 (V paeM) (V c); let e:=Z 125 25 17 (V b) (V d); let f:=Z 81 3 3 (W paeO) (W paeO); let g:=Z 78 3 6 (W paeO) f; let h:=Z 80 6 6 (V paeP) (V paeP); let i:=Z 159 9 12 (V g) (V h); let j:=Z 116 42 21 (V e) (V i); let k:=Z 48 0 0 (W paee) (V pVB); let l:=Z 87 0 3 (W k) (W pZH); let m:=Z 85 6 3 (V paeM) (V l); let n:=Z 62 10 10 (W paei) (W paei); let o:=Z 72 9 9 (W paeR) (W paeR); let p:=Z 46 20 18 (V n) (V o); let q:=Z 125 9 38 (V m) (V p); let r:=Z 117 29 29 (V paeS) (V paeS); let s:=Z 73 47 58 (V q) (V r); Z 179 63 105 (V j) (V s)
lemma paeU: Aug 12 14 15 7 0 78 77:= Z 77 0 7 (W paeD) (W paeG)
lemma paeV: Aug 12 15 16 8 0 88 77:= Z 77 4 4 (W paeN) (W paeN)
lemma paeW: Aug 12 15 30 15 0 165 70:= Z 70 7 8 (V paeU) paeV
lemma paeX: Aug 12 16 30 31 0 139 60:= Z 60 15 16 (V paeE) paeI
lemma paeY: Aug 12 30 31 61 0 115 109:= let a:=Z 55 15 15 padG padG; Z 109 30 31 (V a) (V paeX)
lemma paeZ: Aug 8 12 15 6 84 0 38:= Z 38 2 4 (W padJ) (W pYr)
lemma pafa: Aug 12 30 32 49 0 132 126:= let a:=Z 81 3 6 (W pZH) (W paeZ); let b:=Z 68 7 10 (W padF) (W padP); let c:=Z 64 9 17 (V a) (V b); Z 126 23 26 (V paeJ) (V c)
lemma pafb: Aug 12 119 123 697 0 0 0:= let a:=Z 180 83 83 (V paeC) (V paeC); let b:=Z 177 87 87 (V paeK) (V paeK); let c:=Z 0 166 174 (V a) (V b); let d:=Z 35 4 4 (W paeF) (W paeF); let e:=Z 88 0 8 (W pZC) (W d); let f:=Z 76 7 8 (V paeH) (V e); let g:=Z 150 15 15 (V paeW) (V f); let h:=Z 85 30 61 (V g) (V paeY); let i:=Z 83 49 49 (V pafa) (V pafa); let j:=Z 161 91 98 (V h) (V i); let k:=Z 0 168 189 (V paeT) (V j); Z 0 340 357 (V c) (V k)
lemma pafc: M 1 3 4 0 6 0 0 1 0 3 0:= P (by decide)
lemma pafd: M 5 6 4 0 8 0 14 1 0 0 0:= let a:=J 0 0 0 piV (N 1 2 2 0 (U (V piY))); let b:=K 6 0 0 a (N 1 2 0 2 (U (W pfd))); let c:=I 2 0 0 pzn b; let d:=I 6 0 0 pafc (N 1 1 3 0 (U pnA)); J 0 0 0 c d
lemma pafe: M 1 2 4 0 4 0 0 1 0 8 0:= P (by decide)
lemma paff: M 1 2 4 0 4 0 0 1 0 10 0:= P (by decide)
lemma pafg: M 9 12 4 0 20 0 52 1 0 0 0:= let a:=J 0 0 0 pqX (N 1 5 2 0 (U pM)); let b:=K 4 0 0 a (N 1 5 0 2 (V pO)); let c:=J 0 0 0 pra (N 1 7 2 0 (U pM)); let d:=K 4 0 0 c (N 1 7 0 2 (V pO)); let e:=I 2 0 0 b d; let f:=J 0 0 0 e (N 1 5 3 0 (U pnA)); let g:=I 8 0 0 pafd f; let h:=I 4 0 0 peL (N 1 2 6 0 (U pli)); let i:=I 4 0 0 pafe (N 1 1 8 0 pcz); let j:=I 4 0 0 paff (N 1 1 10 0 pcz); let k:=J 0 0 0 i j; let l:=I 8 0 0 k (N 1 2 8 0 pIt); let m:=J 0 0 0 h l; let n:=I 12 0 0 m (N 1 4 6 0 (W pPd)); J 0 0 0 g n
lemma pafh: M 2 1 2 0 0 0 1 1 0 0 4:= Q (by decide)
lemma pafi: M 2 3 2 0 2 0 2 1 0 0 4:= J 0 0 0 pafh pHw
lemma pafj: M 2 1 3 0 0 0 1 1 0 0 6:= Q (by decide)
lemma pafk: M 2 2 1 0 1 0 1 1 0 1 6:= R (by decide)
lemma pafl: M 2 1 2 0 0 0 1 1 0 0 9:= Q (by decide)
lemma pafm: M 1 2 2 0 2 0 0 1 0 1 9:= P (by decide)
lemma pafn: M 2 2 2 0 2 0 1 1 0 1 9:= I 2 0 0 pafm (N 1 1 1 9 pb)
lemma pafo: M 2 1 2 0 0 0 1 1 0 0 11:= Q (by decide)
lemma pafp: M 1 2 2 0 2 0 0 1 0 1 11:= P (by decide)
lemma pafq: M 2 3 2 0 2 0 2 1 0 0 11:= let a:=I 2 0 0 pafp (N 1 1 1 11 pb); J 0 0 0 pafo a
lemma pafr: M 2 1 2 0 0 0 1 1 0 0 13:= Q (by decide)
lemma pafs: M 2 1 2 0 0 0 1 1 0 0 15:= Q (by decide)
lemma paft: M 1 2 2 0 2 0 0 1 0 1 15:= P (by decide)
lemma pafu: Aug 4 5 6 0 20 8 0:= Z 0 0 0 (W pPc) (W pPc)
lemma pafv: M 9 6 8 0 16 0 34 1 0 0 9:= let a:=J 0 0 0 pafl pafn; let b:=K 2 0 0 a pafq; let c:=I 4 0 0 b (N 1 2 0 9 pqn); let d:=J 0 0 0 c (N 1 0 3 9 (U poc)); let e:=J 0 0 0 pafr pIf; let f:=I 2 0 0 paft (N 1 1 1 15 pb); let g:=J 0 0 0 pafs f; let h:=K 2 0 0 e g; let i:=I 4 0 0 h (N 1 2 0 13 pqn); let j:=J 0 0 0 i (N 1 0 3 13 (U poc)); let k:=K 14 0 0 d j; let l:=Z 20 0 0 (W pafu) (W pafu); I 16 0 0 k (N 1 4 0 9 l)
lemma pafw: M 9 12 13 0 78 0 52 1 0 0 4:= let a:=I 2 0 0 pafi (N 1 2 0 4 (V pO)); let b:=K 1 0 0 pafk pab; let c:=J 0 0 0 pafj b; let d:=I 3 0 0 c (N 1 2 0 6 pgT); let e:=K 6 0 0 a d; let f:=J 0 0 0 e (N 1 0 3 4 (U pPc)); let g:=I 15 0 0 f (N 1 4 0 4 (V pUA)); let h:=J 0 0 0 g (N 1 0 6 4 (U (W pUB))); let i:=Z 8 0 0 (W pPQ) (W pPQ); let j:=Z 10 0 0 (W pUZ) (W pUZ); let k:=Z 32 0 0 (W i) (W j); let l:=J 0 0 0 pafv (N 1 0 6 9 (U (V k))); K 52 0 0 h l
lemma pafx: M 2 1 2 0 1 0 0 1 9 0 0:= Q (by decide)
lemma pafy: M 1 2 2 0 1 0 1 1 9 1 0:= P (by decide)
lemma pafz: M 1 2 2 0 1 0 1 1 10 1 0:= P (by decide)
lemma pafA: M 1 3 2 0 2 0 1 1 11 0 0:= P (by decide)
lemma pafB: M 2 1 2 0 1 0 0 1 12 0 0:= Q (by decide)
lemma pafC: M 1 2 2 0 1 0 1 1 12 1 0:= P (by decide)
lemma pafD: M 1 2 2 0 1 0 1 1 13 1 0:= P (by decide)
lemma pafE: M 2 3 2 0 2 0 2 1 12 0 0:= let a:=I 1 0 0 pafC pafD; J 0 0 0 pafB a
lemma pafF: M 1 3 2 0 2 0 0 1 0 0 17:= P (by decide)
lemma pafG: M 1 3 3 0 3 0 0 1 0 0 19:= P (by decide)
lemma pafH: M 1 3 3 0 3 0 0 1 0 0 25:= P (by decide)
lemma pafI: Aug 3 3 6 0 0 12 3:= Z 3 0 0 (V pfe) (V pfe)
lemma pafJ: Aug 6 6 7 0 0 21 18:= Z 18 0 0 (W pRv) (W pIm)
lemma pafK: Aug 6 7 11 0 0 33 21:= Z 21 0 0 (W pTJ) (V pafJ)
lemma pafL: M 14 12 11 0 66 0 82 1 0 0 17:= let a:=I 2 0 0 pafF (N 1 1 0 17 (V pO)); let b:=I 3 0 0 pafG (N 1 1 0 19 pgT); let c:=K 4 0 0 a b; let d:=J 0 0 0 c (N 1 0 3 17 (U prv)); let e:=I 15 0 0 d (N 1 3 0 17 (V pPd)); let f:=I 3 0 0 pIq (N 1 1 0 22 pgT); let g:=I 3 0 0 pafH (N 1 1 0 25 pgT); let h:=K 4 0 0 f g; let i:=J 0 0 0 h (N 1 0 3 22 (U pafI)); let j:=I 18 0 0 i (N 1 3 0 22 pIm); let k:=K 19 0 0 e j; let l:=J 0 0 0 k (N 1 0 6 17 (U pafK)); let m:=Z 0 0 0 (W pafK) (W pafK); I 66 0 0 l (N 1 7 0 17 (V m))
lemma pafM: M 14 12 28 1 163 0 81 1 0 0 0:= let a:=K 52 0 0 pafg pafw; let b:=I 1 0 0 pafy pafz; let c:=J 0 0 0 pafx b; let d:=K 2 0 0 c (N 1 9 0 2 (W pO)); let e:=I 2 0 0 pafA pafE; let f:=K 3 0 0 e (N 1 11 0 2 (U (W pgT))); let g:=I 6 0 0 d f; let h:=J 0 0 0 g (N 1 9 3 0 (U (V pPc))); let i:=K 15 0 0 h (N 1 9 0 4 (W pPd)); let j:=J 0 0 0 i (N 1 9 6 0 pPr); let k:=K 29 0 1 j (N 1 9 0 8 (V pUw)); let l:=I 97 0 1 a k; K 81 1 0 l pafL
lemma pafN: M 3 2 1 0 0 0 3 1 17 0 0:= R (by decide)
lemma pafO: M 3 2 1 0 0 0 3 1 17 0 1:= R (by decide)
lemma pafP: Aug 5 6 7 1 16 19 0:= Z 0 1 0 (W pva) (W pxE)
lemma pafQ: Aug 5 6 12 1 33 29 0:= Z 0 0 1 (W prW) pafP
lemma pafR: M 2 1 3 0 2 0 0 1 20 0 0:= Q (by decide)
lemma pafS: M 1 2 2 0 1 0 1 1 20 1 1:= P (by decide)
lemma pafT: M 1 2 2 0 1 0 1 1 21 1 1:= P (by decide)
lemma pafU: M 2 1 3 0 2 0 0 1 22 0 0:= Q (by decide)
lemma pafV: M 1 2 2 0 1 0 1 1 22 1 1:= P (by decide)
lemma pafW: M 1 2 2 0 1 0 1 1 23 1 1:= P (by decide)
lemma pafX: M 2 1 3 0 2 0 0 1 24 0 0:= Q (by decide)
lemma pafY: M 1 2 2 0 1 0 1 1 24 1 1:= P (by decide)
lemma pafZ: M 1 2 2 0 1 0 1 1 25 1 1:= P (by decide)
lemma paga: M 1 3 3 0 4 1 0 1 26 0 0:= P (by decide)
lemma pagb: M 2 1 3 0 2 0 0 1 27 0 0:= Q (by decide)
lemma pagc: M 1 2 2 0 1 0 1 1 27 1 1:= P (by decide)
lemma pagd: M 1 2 2 0 1 0 1 1 28 1 1:= P (by decide)
lemma page: M 9 6 7 2 17 1 23 1 20 0 0:= let a:=I 1 0 0 pafS pafT; let b:=K 2 0 0 (N 1 20 1 0 (U (W pb))) a; let c:=J 0 0 0 pafR b; let d:=I 1 0 0 pafV pafW; let e:=K 2 0 0 (N 1 22 1 0 (U (W pb))) d; let f:=J 0 0 0 pafU e; let g:=I 4 0 0 c f; let h:=J 0 0 0 g (N 1 20 3 0 (U (V pqp))); let i:=K 12 0 0 h (N 1 20 0 3 (V pOO)); let j:=I 1 0 0 pafY pafZ; let k:=K 2 0 0 (N 1 24 1 0 (U (W pb))) j; let l:=J 0 0 0 pafX k; let m:=I 1 0 0 pagc pagd; let n:=K 2 0 0 (N 1 27 1 0 (U (W pb))) m; let o:=J 0 0 0 pagb n; let p:=I 4 0 0 paga o; let q:=I 4 0 0 l p; let r:=J 1 0 0 q (N 1 24 3 0 (U (V ptu))); let s:=K 11 0 2 r (N 1 24 0 3 (W pLi)); I 17 0 2 i s
lemma pagf: M 15 12 14 10 70 0 75 1 14 0 0:= let a:=J 0 0 0 prR (N 1 14 2 0 (U (V piY))); let b:=K 6 0 0 a (N 1 14 0 2 (U (W pfd))); let c:=J 0 0 0 b (N 1 14 3 0 (U pqp)); let d:=K 3 0 0 pafN pafO; let e:=J 0 0 0 d (N 1 17 2 0 (U (V piY))); let f:=K 6 0 0 e (N 1 17 0 2 (U (W pfd))); let g:=J 0 0 0 f (N 1 17 3 0 (U pqp)); let h:=I 10 0 0 c g; let i:=K 15 0 3 h (N 1 14 0 4 (U (W pQW))); let j:=J 0 3 0 i (N 1 14 6 0 (U pYa)); let k:=K 30 3 1 j (N 1 14 0 9 (W pafQ)); let l:=J 0 2 1 page (N 1 20 6 0 (U (V pRx))); let m:=K 45 3 3 l (N 1 20 0 7 (W pRz)); I 70 4 6 k m
lemma pagg: M 1 3 3 0 3 0 0 1 0 0 28:= P (by decide)
lemma pagh: Aug 3 3 6 0 6 12 0:= Z 0 0 0 (W pfe) (W pfe)
lemma pagi: M 1 3 2 0 2 0 0 1 0 0 31:= P (by decide)
lemma pagj: M 1 3 2 0 2 0 0 1 0 0 33:= P (by decide)
lemma pagk: Aug 6 6 7 1 2 22 13:= let a:=Z 13 0 1 (W poK) (V pDJ); Z 13 0 1 (W pgC) (W a)
lemma pagl: M 1 3 2 0 2 0 0 1 0 0 35:= P (by decide)
lemma pagm: M 1 3 2 0 2 0 0 1 0 0 37:= P (by decide)
lemma pagn: M 1 3 2 0 2 0 0 1 0 0 39:= P (by decide)
lemma pago: M 1 3 2 0 2 0 0 1 0 0 41:= P (by decide)
lemma pagp: M 14 12 8 0 48 0 82 1 0 0 35:= let a:=I 2 0 0 pagl (N 1 1 0 35 (V pO)); let b:=I 2 0 0 pagm (N 1 1 0 37 (V pO)); let c:=K 4 0 0 a b; let d:=J 0 0 0 c (N 1 0 3 35 (U pqp)); let e:=I 12 0 0 d (N 1 3 0 35 (V pOO)); let f:=I 2 0 0 pagn (N 1 1 0 39 (V pO)); let g:=I 2 0 0 pago (N 1 1 0 41 (V pO)); let h:=K 4 0 0 f g; let i:=J 0 0 0 h (N 1 0 3 39 (U pqp)); let j:=I 12 0 0 i (N 1 3 0 39 (V pOO)); let k:=K 19 0 0 e j; let l:=J 0 0 0 k (N 1 0 6 35 (U paed)); I 48 0 0 l (N 1 7 0 35 (V paee))
lemma pagq: M 14 12 15 7 78 0 75 1 0 0 28:= let a:=I 3 0 0 pagg (N 1 1 0 28 pcE); let b:=J 1 0 0 a (N 1 0 3 28 (U pdv)); let c:=I 6 0 0 b (N 1 3 0 28 (V pagh)); let d:=I 2 0 0 pagi (N 1 1 0 31 (V pO)); let e:=I 2 0 0 pagj (N 1 1 0 33 (V pO)); let f:=K 4 0 0 d e; let g:=J 0 0 0 f (N 1 0 3 31 (U pCa)); let h:=Z 0 1 1 (W pnh) (W pnh); let i:=I 6 0 2 g (N 1 3 0 31 (V h)); let j:=K 18 0 2 c i; let k:=J 0 2 1 j (N 1 0 6 28 (U pagk)); let l:=I 30 3 4 k (N 1 6 0 28 (W pade)); K 75 7 0 l pagp
lemma pagr: M 1 3 2 0 2 0 0 1 0 0 43:= P (by decide)
lemma pags: M 1 3 2 0 2 0 0 1 0 0 51:= P (by decide)
lemma pagt: M 1 3 2 0 2 0 0 1 0 0 53:= P (by decide)
lemma pagu: M 1 3 2 0 2 0 0 1 0 0 55:= P (by decide)
lemma pagv: M 1 3 2 0 2 0 0 1 0 0 57:= P (by decide)
lemma pagw: M 14 12 8 0 48 0 82 1 0 0 51:= let a:=I 2 0 0 pags (N 1 1 0 51 (V pO)); let b:=I 2 0 0 pagt (N 1 1 0 53 (V pO)); let c:=K 4 0 0 a b; let d:=J 0 0 0 c (N 1 0 3 51 (U pqp)); let e:=I 12 0 0 d (N 1 3 0 51 (V pOO)); let f:=I 2 0 0 pagu (N 1 1 0 55 (V pO)); let g:=I 2 0 0 pagv (N 1 1 0 57 (V pO)); let h:=K 4 0 0 f g; let i:=J 0 0 0 h (N 1 0 3 55 (U pqp)); let j:=I 12 0 0 i (N 1 3 0 55 (V pOO)); let k:=K 19 0 0 e j; let l:=J 0 0 0 k (N 1 0 6 51 (U paed)); I 48 0 0 l (N 1 7 0 51 (V paee))
lemma pagx: M 29 12 16 8 88 0 159 1 0 0 43:= let a:=I 2 0 0 pagr (N 1 1 0 43 (V pO)); let b:=K 4 0 0 a pUS; let c:=J 0 0 0 b (N 1 0 3 43 (U pqp)); let d:=I 12 0 0 c (N 1 3 0 43 (V pOO)); let e:=I 2 0 0 pUV (N 1 1 0 49 (V pO)); let f:=K 4 0 0 pUU e; let g:=J 0 0 0 f (N 1 0 3 47 (U pqp)); let h:=I 12 0 0 g (N 1 3 0 47 (V pOO)); let i:=K 19 0 0 d h; let j:=J 0 0 0 i (N 1 0 6 43 (U paed)); let k:=I 48 0 0 j (N 1 7 0 43 (V paee)); let l:=K 82 0 0 k pagw; I 88 0 8 l (N 1 14 0 43 (U paeV))
lemma pagy: M 2 1 3 0 2 0 0 1 29 0 0:= Q (by decide)
lemma pagz: M 1 2 2 0 1 0 1 1 29 1 1:= P (by decide)
lemma pagA: M 1 2 2 0 1 0 1 1 30 1 1:= P (by decide)
lemma pagB: M 2 1 3 0 2 0 0 1 31 0 0:= Q (by decide)
lemma pagC: M 1 2 2 0 1 0 1 1 31 1 1:= P (by decide)
lemma pagD: M 1 2 2 0 1 0 1 1 32 1 1:= P (by decide)
lemma pagE: Aug 4 7 12 3 35 19 0:= Z 0 1 2 (V puH) (V pgO)
lemma pagF: M 2 2 1 0 0 0 2 1 33 0 0:= R (by decide)
lemma pagG: M 2 1 2 0 1 0 0 1 33 1 1:= Q (by decide)
lemma pagH: M 3 2 1 0 0 0 3 1 35 0 0:= R (by decide)
lemma pagI: M 3 1 2 0 1 0 0 1 35 1 1:= Q (by decide)
lemma pagJ: Aug 3 5 6 0 0 12 5:= Z 5 0 0 (V pLP) (V pLP)
lemma pagK: M 2 2 1 0 0 0 2 1 38 0 0:= R (by decide)
lemma pagL: M 2 1 2 0 1 0 0 1 38 1 1:= Q (by decide)
lemma pagM: M 3 1 2 0 1 0 0 1 40 1 1:= Q (by decide)
lemma pagN: M 10 6 6 0 16 0 30 1 33 0 0:= let a:=J 0 0 0 (N 1 33 0 1 (U pM)) pagG; let b:=K 2 0 0 pagF a; let c:=J 0 0 0 b (N 1 33 2 0 (U pSh)); let d:=J 0 0 0 (N 1 35 0 1 (U (V piY))) pagI; let e:=K 3 0 0 pagH d; let f:=J 0 0 0 e (N 1 35 2 0 (U pfc)); let g:=I 1 0 0 c f; let h:=K 10 0 0 g (N 1 33 0 3 (U (V prv))); let i:=J 0 0 0 h (N 1 33 3 0 (U pagJ)); let j:=J 0 0 0 (N 1 38 0 1 (U pM)) pagL; let k:=K 2 0 0 pagK j; let l:=J 0 0 0 k (N 1 38 2 0 (U pSh)); let m:=J 0 0 0 (N 1 40 0 1 (U (V piY))) pagM; let n:=K 3 0 0 pTK m; let o:=J 0 0 0 n (N 1 40 2 0 (U pfc)); let p:=I 1 0 0 l o; let q:=K 10 0 0 p (N 1 38 0 3 (U (V prv))); let r:=J 0 0 0 q (N 1 38 3 0 (U pagJ)); I 16 0 0 i r
lemma pagO: Aug 5 6 6 0 18 0 15:= Z 15 0 0 (W pLQ) (W pLQ)
lemma pagP: Aug 6 6 10 0 0 30 18:= Z 18 0 0 (W pagO) (W pagO)
lemma pagQ: M 14 12 13 4 71 0 78 1 29 0 0:= let a:=I 1 0 0 pagz pagA; let b:=K 2 0 0 (N 1 29 1 0 (U (W pb))) a; let c:=J 0 0 0 pagy b; let d:=I 1 0 0 pagC pagD; let e:=K 2 0 0 (N 1 31 1 0 (U (W pb))) d; let f:=J 0 0 0 pagB e; let g:=I 4 0 0 c f; let h:=K 4 0 0 g (N 1 29 0 3 (U (V pCa))); let i:=J 0 0 0 h (N 1 29 3 0 (U pQE)); let j:=J 0 0 0 i (N 1 29 6 0 pIm); let k:=K 19 0 3 j (N 1 29 0 6 (V pagE)); let l:=J 0 0 0 pagN (N 1 33 6 0 (U (V pagP))); let m:=K 59 0 1 l (N 1 33 0 6 (W pXZ)); I 71 3 1 k m
lemma pagR: M 2 1 3 0 2 0 0 1 43 0 0:= Q (by decide)
lemma pagS: M 1 2 2 0 1 0 1 1 43 1 1:= P (by decide)
lemma pagT: M 1 2 2 0 1 0 1 1 44 1 1:= P (by decide)
lemma pagU: M 2 1 3 0 2 0 0 1 45 0 0:= Q (by decide)
lemma pagV: M 1 2 2 0 1 0 1 1 45 1 1:= P (by decide)
lemma pagW: M 1 2 2 0 1 0 1 1 46 1 1:= P (by decide)
lemma pagX: M 2 1 3 0 2 0 0 1 47 0 0:= Q (by decide)
lemma pagY: M 1 2 2 0 1 0 1 1 47 1 1:= P (by decide)
lemma pagZ: M 1 2 2 0 1 0 1 1 48 1 1:= P (by decide)
lemma paha: M 2 1 3 0 2 0 0 1 49 0 0:= Q (by decide)
lemma pahb: M 1 2 2 0 1 0 1 1 49 1 1:= P (by decide)
lemma pahc: M 1 2 2 0 1 0 1 1 50 1 1:= P (by decide)
lemma pahd: M 8 6 6 0 19 0 20 1 43 0 0:= let a:=I 1 0 0 pagS pagT; let b:=K 2 0 0 (N 1 43 1 0 (U (W pb))) a; let c:=J 0 0 0 pagR b; let d:=I 1 0 0 pagV pagW; let e:=K 2 0 0 (N 1 45 1 0 (U (W pb))) d; let f:=J 0 0 0 pagU e; let g:=I 4 0 0 c f; let h:=K 4 0 0 g (N 1 43 0 3 (U (V pCa))); let i:=J 0 0 0 h (N 1 43 3 0 (U pQE)); let j:=I 1 0 0 pagY pagZ; let k:=K 2 0 0 (N 1 47 1 0 (U (W pb))) j; let l:=J 0 0 0 pagX k; let m:=I 1 0 0 pahb pahc; let n:=K 2 0 0 (N 1 49 1 0 (U (W pb))) m; let o:=J 0 0 0 paha n; let p:=I 4 0 0 l o; let q:=K 4 0 0 p (N 1 47 0 3 (U (V pCa))); let r:=J 0 0 0 q (N 1 47 3 0 (U pQE)); I 19 0 0 i r
lemma pahe: Aug 6 6 8 0 0 24 18:= Z 18 0 0 (W pIm) (W pIm)
lemma pahf: M 2 1 3 0 2 0 0 1 51 0 0:= Q (by decide)
lemma pahg: M 1 2 2 0 1 0 1 1 51 1 1:= P (by decide)
lemma pahh: M 1 2 2 0 1 0 1 1 52 1 1:= P (by decide)
lemma pahi: M 2 1 3 0 2 0 0 1 53 0 0:= Q (by decide)
lemma pahj: M 1 2 2 0 1 0 1 1 53 1 1:= P (by decide)
lemma pahk: M 1 2 2 0 1 0 1 1 54 1 1:= P (by decide)
lemma pahl: M 2 1 3 0 2 0 0 1 55 0 0:= Q (by decide)
lemma pahm: M 1 2 2 0 1 0 1 1 55 1 1:= P (by decide)
lemma pahn: M 2 1 3 0 2 0 0 1 57 0 0:= Q (by decide)
lemma paho: M 8 6 6 0 19 0 20 1 51 0 0:= let a:=I 1 0 0 pahg pahh; let b:=K 2 0 0 (N 1 51 1 0 (U (W pb))) a; let c:=J 0 0 0 pahf b; let d:=I 1 0 0 pahj pahk; let e:=K 2 0 0 (N 1 53 1 0 (U (W pb))) d; let f:=J 0 0 0 pahi e; let g:=I 4 0 0 c f; let h:=K 4 0 0 g (N 1 51 0 3 (U (V pCa))); let i:=J 0 0 0 h (N 1 51 3 0 (U pQE)); let j:=I 1 0 0 pahm pUj; let k:=K 2 0 0 (N 1 55 1 0 (U (W pb))) j; let l:=J 0 0 0 pahl k; let m:=I 1 0 0 pUk pUm; let n:=K 2 0 0 (N 1 57 1 0 (U (W pb))) m; let o:=J 0 0 0 pahn n; let p:=I 4 0 0 l o; let q:=K 4 0 0 p (N 1 55 0 3 (U (V pCa))); let r:=J 0 0 0 q (N 1 55 3 0 (U pQE)); I 19 0 0 i r
lemma pahp: Aug 12 15 16 20 0 68 65:= Z 65 10 10 (W padP) (W padP)
lemma pahq: M 59 12 59 128 217 0 209 1 0 0 0:= let a:=K 68 10 7 pagf (N 1 14 0 14 (U (V paeU))); let b:=I 146 1 17 pafM a; let c:=I 63 7 15 pagq (N 1 14 0 28 (U padG)); let d:=K 137 22 8 c pagx; let e:=K 119 18 30 b d; let f:=K 72 4 6 pagQ (N 1 29 0 13 (U paeM)); let g:=J 0 0 0 pahd (N 1 43 6 0 (U (V pahe))); let h:=K 40 0 4 g (N 1 43 0 6 (W pYr)); let i:=J 0 0 0 paho (N 1 51 6 0 (U (V pahe))); let j:=K 40 0 4 i (N 1 51 0 6 (W pYr)); let k:=I 76 4 4 h j; let l:=K 60 8 20 k (N 1 43 0 14 (U (V pahp))); let m:=I 131 10 28 f l; let n:=K 90 38 42 m (N 1 29 0 29 (U (V paeB))); I 217 48 80 e n
lemma pahr: M 1 3 3 0 4 0 1 1 59 0 0:= P (by decide)
lemma pahs: M 2 1 3 0 2 0 0 1 60 0 0:= Q (by decide)
lemma paht: M 1 2 2 0 1 0 1 1 60 1 1:= P (by decide)
lemma pahu: M 1 2 2 0 1 0 1 1 61 1 1:= P (by decide)
lemma pahv: M 1 3 3 0 4 0 1 1 62 0 0:= P (by decide)
lemma pahw: M 2 1 3 0 2 0 0 1 63 0 0:= Q (by decide)
lemma pahx: M 1 2 2 0 1 0 1 1 63 1 1:= P (by decide)
lemma pahy: M 1 2 2 0 1 0 1 1 64 1 1:= P (by decide)
lemma pahz: Aug 4 6 6 3 9 3 8:= Z 8 1 2 (W phQ) (V pIA)
lemma pahA: M 6 12 7 6 31 0 24 1 59 0 0:= let a:=I 1 0 0 paht pahu; let b:=K 2 0 0 (N 1 60 1 0 (U (W pb))) a; let c:=J 0 0 0 pahs b; let d:=I 4 0 0 pahr c; let e:=J 0 0 0 d (N 1 59 3 0 (U (V pfe))); let f:=I 1 0 0 pahx pahy; let g:=K 2 0 0 (N 1 63 1 0 (U (W pb))) f; let h:=J 0 0 0 pahw g; let i:=I 4 0 0 pahv h; let j:=J 0 0 0 i (N 1 62 3 0 (U (V pfe))); let k:=I 10 0 0 e j; let l:=K 9 0 3 k (N 1 59 0 3 (U (W pahz))); J 0 3 3 l (N 1 59 6 0 (U padT))
lemma pahB: M 2 1 3 0 2 0 0 1 65 0 0:= Q (by decide)
lemma pahC: M 1 2 2 0 1 0 1 1 65 1 1:= P (by decide)
lemma pahD: M 1 2 2 0 1 0 1 1 66 1 1:= P (by decide)
lemma pahE: M 2 1 3 0 2 0 0 1 67 0 0:= Q (by decide)
lemma pahF: M 1 2 2 0 1 0 1 1 67 1 1:= P (by decide)
lemma pahG: M 1 2 2 0 1 0 1 1 68 1 1:= P (by decide)
lemma pahH: M 2 1 3 0 2 0 0 1 69 0 0:= Q (by decide)
lemma pahI: M 1 2 2 0 1 0 1 1 69 1 1:= P (by decide)
lemma pahJ: M 1 2 2 0 1 0 1 1 70 1 1:= P (by decide)
lemma pahK: M 2 1 3 0 2 0 0 1 71 0 0:= Q (by decide)
lemma pahL: M 1 2 2 0 1 0 1 1 71 1 1:= P (by decide)
lemma pahM: M 1 2 2 0 1 0 1 1 72 1 1:= P (by decide)
lemma pahN: M 8 6 7 0 26 0 16 1 65 0 0:= let a:=I 1 0 0 pahC pahD; let b:=K 2 0 0 (N 1 65 1 0 (U (W pb))) a; let c:=J 0 0 0 pahB b; let d:=I 1 0 0 pahF pahG; let e:=K 2 0 0 (N 1 67 1 0 (U (W pb))) d; let f:=J 0 0 0 pahE e; let g:=I 4 0 0 c f; let h:=J 0 0 0 g (N 1 65 3 0 (U (V pCa))); let i:=K 8 0 0 h (N 1 65 0 3 (W pPQ)); let j:=I 1 0 0 pahI pahJ; let k:=K 2 0 0 (N 1 69 1 0 (U (W pb))) j; let l:=J 0 0 0 pahH k; let m:=I 1 0 0 pahL pahM; let n:=K 2 0 0 (N 1 71 1 0 (U (W pb))) m; let o:=J 0 0 0 pahK n; let p:=I 4 0 0 l o; let q:=J 0 0 0 p (N 1 69 3 0 (U (V pCa))); let r:=K 8 0 0 q (N 1 69 0 3 (W pPQ)); I 26 0 0 i r
lemma pahO: M 2 1 3 0 2 0 0 1 73 0 0:= Q (by decide)
lemma pahP: M 1 2 2 0 1 0 1 1 73 1 1:= P (by decide)
lemma pahQ: M 1 2 2 0 1 0 1 1 74 1 1:= P (by decide)
lemma pahR: M 1 3 3 0 4 0 1 1 75 0 0:= P (by decide)
lemma pahS: M 2 1 3 0 2 0 0 1 76 0 0:= Q (by decide)
lemma pahT: M 1 2 2 0 1 0 1 1 76 1 1:= P (by decide)
lemma pahU: M 1 2 2 0 1 0 1 1 77 1 1:= P (by decide)
lemma pahV: M 2 1 3 0 2 0 0 1 78 0 0:= Q (by decide)
lemma pahW: M 1 2 2 0 1 0 1 1 78 1 1:= P (by decide)
lemma pahX: M 1 2 2 0 1 0 1 1 79 1 1:= P (by decide)
lemma pahY: M 1 3 3 0 4 0 1 1 80 0 0:= P (by decide)
lemma pahZ: M 2 1 3 0 2 0 0 1 81 0 0:= Q (by decide)
lemma paia: M 1 2 2 0 1 0 1 1 81 1 1:= P (by decide)
lemma paib: M 1 2 2 0 1 0 1 1 82 1 1:= P (by decide)
lemma paic: M 2 1 3 0 2 0 0 1 83 0 0:= Q (by decide)
lemma paid: M 1 2 2 0 1 0 1 1 83 1 1:= P (by decide)
lemma paie: M 1 2 2 0 1 0 1 1 84 1 1:= P (by decide)
lemma paif: M 1 3 3 0 4 0 1 1 85 0 0:= P (by decide)
lemma paig: M 2 1 3 0 2 0 0 1 86 0 0:= Q (by decide)
lemma paih: M 1 2 2 0 1 0 1 1 86 1 1:= P (by decide)
lemma paii: M 1 2 2 0 1 0 1 1 87 1 1:= P (by decide)
lemma paij: M 10 6 7 0 19 0 30 1 78 0 0:= let a:=I 1 0 0 pahW pahX; let b:=K 2 0 0 (N 1 78 1 0 (U (W pb))) a; let c:=J 0 0 0 pahV b; let d:=I 1 0 0 paia paib; let e:=K 2 0 0 (N 1 81 1 0 (U (W pb))) d; let f:=J 0 0 0 pahZ e; let g:=I 4 0 0 pahY f; let h:=I 4 0 0 c g; let i:=J 0 0 0 h (N 1 78 3 0 (U (V prv))); let j:=K 15 0 0 i (N 1 78 0 3 (W pPd)); let k:=I 1 0 0 paid paie; let l:=K 2 0 0 (N 1 83 1 0 (U (W pb))) k; let m:=J 0 0 0 paic l; let n:=I 1 0 0 paih paii; let o:=K 2 0 0 (N 1 86 1 0 (U (W pb))) n; let p:=J 0 0 0 paig o; let q:=I 4 0 0 paif p; let r:=I 4 0 0 m q; let s:=J 0 0 0 r (N 1 83 3 0 (U (V prv))); let t:=K 15 0 0 s (N 1 83 0 3 (W pPd)); I 19 0 0 j t
lemma paik: Aug 6 7 10 0 0 30 21:= Z 21 0 0 (W pTJ) (W pTJ)
lemma pail: Aug 6 7 10 1 1 29 19:= Z 19 1 0 (W pQr) (V pRw)
lemma paim: Aug 7 10 12 2 58 38 0:= Z 0 1 1 (W pail) (W pail)
lemma pain: M 15 12 14 3 77 0 87 1 73 0 0:= let a:=I 1 0 0 pahP pahQ; let b:=K 2 0 0 (N 1 73 1 0 (U (W pb))) a; let c:=J 0 0 0 pahO b; let d:=I 1 0 0 pahT pahU; let e:=K 2 0 0 (N 1 76 1 0 (U (W pb))) d; let f:=J 0 0 0 pahS e; let g:=I 4 0 0 pahR f; let h:=I 4 0 0 c g; let i:=J 0 0 0 h (N 1 73 3 0 (U (V prv))); let j:=K 15 0 0 i (N 1 73 0 3 (W pPd)); let k:=J 0 0 0 j (N 1 73 6 0 pTJ); let l:=K 29 0 1 k (N 1 73 0 7 (V paea)); let m:=J 0 0 0 paij (N 1 78 6 0 (U (V paik))); let n:=K 58 0 2 m (N 1 78 0 7 (W paim)); I 77 1 2 l n
lemma paio: Aug 7 12 15 3 87 0 37:= Z 37 1 2 (W paea) (V paim)
lemma paip: Aug 12 14 15 9 0 81 69:= let a:=Z 0 1 1 (V pPL) (V pPL); let b:=Z 27 1 2 (V paea) (V a); let c:=Z 54 3 3 (W pacT) (W pacT); Z 69 3 6 (W b) (W c)
lemma paiq: Aug 12 15 15 12 0 70 78:= let a:=Z 32 1 5 (W paeh) (V pZd); Z 78 6 6 (W a) (W paeZ)
lemma pair: Aug 6 7 7 1 4 15 21:= Z 21 0 1 (W pNc) (W padd)
lemma pais: M 29 12 59 103 242 0 57 1 59 0 0:= let a:=Z 0 1 2 (W pagk) (W padb); let b:=K 21 6 3 pahA (N 1 59 0 7 (V a)); let c:=J 0 0 0 pahN (N 1 65 6 0 (U (V paed))); let d:=Z 0 6 6 (W pKM) (W pKM); let e:=K 28 0 12 c (N 1 65 0 7 (W d)); let f:=I 60 9 12 b e; let g:=K 21 21 28 f (N 1 59 0 14 (U padA)); let h:=Z 84 3 3 (W paio) (W pZH); let i:=K 81 3 6 pain (N 1 73 0 14 (U h)); let j:=I 108 49 9 g i; let k:=Z 69 9 12 (V paip) paiq; let l:=Z 0 1 4 (W pair) (W pado); let m:=Z 37 0 5 (V paec) (V l); let n:=Z 40 3 4 (W pYG) (V pYr); let o:=Z 65 5 7 (W m) (W n); let p:=Z 0 0 3 (W puS) (V pRC); let q:=Z 22 2 3 (W pOy) (V p); let r:=Z 77 5 7 (W q) (W paet); let s:=Z 65 12 12 (V o) r; let t:=Z 115 21 24 (V k) (V s); K 57 58 45 j (N 1 59 0 29 (U t))
lemma pait: M 2 1 3 0 2 0 0 1 88 0 0:= Q (by decide)
lemma paiu: M 1 2 2 0 1 0 1 1 88 1 1:= P (by decide)
lemma paiv: M 1 2 2 0 1 0 1 1 89 1 1:= P (by decide)
lemma paiw: M 2 1 3 0 2 0 0 1 90 0 0:= Q (by decide)
lemma paix: M 1 2 2 0 1 0 1 1 90 1 1:= P (by decide)
lemma paiy: M 1 2 2 0 1 0 1 1 91 1 1:= P (by decide)
lemma paiz: M 2 2 1 0 0 0 2 1 92 0 0:= R (by decide)
lemma paiA: M 2 1 2 0 1 0 0 1 92 1 1:= Q (by decide)
lemma paiB: M 3 2 1 0 0 0 3 1 94 0 0:= R (by decide)
lemma paiC: M 3 1 2 0 1 0 0 1 94 1 1:= Q (by decide)
lemma paiD: M 2 2 1 0 0 0 2 1 97 0 0:= R (by decide)
lemma paiE: M 2 1 2 0 1 0 0 1 97 1 1:= Q (by decide)
lemma paiF: M 3 2 1 0 0 0 3 1 99 0 0:= R (by decide)
lemma paiG: M 3 1 2 0 1 0 0 1 99 1 1:= Q (by decide)
lemma paiH: M 10 6 6 0 16 0 30 1 92 0 0:= let a:=J 0 0 0 (N 1 92 0 1 (U pM)) paiA; let b:=K 2 0 0 paiz a; let c:=J 0 0 0 b (N 1 92 2 0 (U pSh)); let d:=J 0 0 0 (N 1 94 0 1 (U (V piY))) paiC; let e:=K 3 0 0 paiB d; let f:=J 0 0 0 e (N 1 94 2 0 (U pfc)); let g:=I 1 0 0 c f; let h:=K 10 0 0 g (N 1 92 0 3 (U (V prv))); let i:=J 0 0 0 h (N 1 92 3 0 (U pagJ)); let j:=J 0 0 0 (N 1 97 0 1 (U pM)) paiE; let k:=K 2 0 0 paiD j; let l:=J 0 0 0 k (N 1 97 2 0 (U pSh)); let m:=J 0 0 0 (N 1 99 0 1 (U (V piY))) paiG; let n:=K 3 0 0 paiF m; let o:=J 0 0 0 n (N 1 99 2 0 (U pfc)); let p:=I 1 0 0 l o; let q:=K 10 0 0 p (N 1 97 0 3 (U (V prv))); let r:=J 0 0 0 q (N 1 97 3 0 (U pagJ)); I 16 0 0 i r
lemma paiI: M 14 12 13 4 71 0 78 1 88 0 0:= let a:=I 1 0 0 paiu paiv; let b:=K 2 0 0 (N 1 88 1 0 (U (W pb))) a; let c:=J 0 0 0 pait b; let d:=I 1 0 0 paix paiy; let e:=K 2 0 0 (N 1 90 1 0 (U (W pb))) d; let f:=J 0 0 0 paiw e; let g:=I 4 0 0 c f; let h:=K 4 0 0 g (N 1 88 0 3 (U (V pCa))); let i:=J 0 0 0 h (N 1 88 3 0 (U pQE)); let j:=J 0 0 0 i (N 1 88 6 0 pIm); let k:=K 19 0 3 j (N 1 88 0 6 (V pagE)); let l:=J 0 0 0 paiH (N 1 92 6 0 (U (V pagP))); let m:=K 59 0 1 l (N 1 92 0 6 (W pXZ)); I 71 3 1 k m
lemma paiJ: M 2 1 3 0 2 0 0 1 102 0 0:= Q (by decide)
lemma paiK: M 1 2 2 0 1 0 1 1 102 1 1:= P (by decide)
lemma paiL: M 1 2 2 0 1 0 1 1 103 1 1:= P (by decide)
lemma paiM: M 2 1 3 0 2 0 0 1 104 0 0:= Q (by decide)
lemma paiN: M 1 2 2 0 1 0 1 1 104 1 1:= P (by decide)
lemma paiO: M 1 2 2 0 1 0 1 1 105 1 1:= P (by decide)
lemma paiP: M 2 1 3 0 2 0 0 1 106 0 0:= Q (by decide)
lemma paiQ: M 1 2 2 0 1 0 1 1 106 1 1:= P (by decide)
lemma paiR: M 1 2 2 0 1 0 1 1 107 1 1:= P (by decide)
lemma paiS: M 2 1 3 0 2 0 0 1 108 0 0:= Q (by decide)
lemma paiT: M 1 2 2 0 1 0 1 1 108 1 1:= P (by decide)
lemma paiU: M 1 2 2 0 1 0 1 1 109 1 1:= P (by decide)
lemma paiV: M 8 6 6 0 19 0 20 1 102 0 0:= let a:=I 1 0 0 paiK paiL; let b:=K 2 0 0 (N 1 102 1 0 (U (W pb))) a; let c:=J 0 0 0 paiJ b; let d:=I 1 0 0 paiN paiO; let e:=K 2 0 0 (N 1 104 1 0 (U (W pb))) d; let f:=J 0 0 0 paiM e; let g:=I 4 0 0 c f; let h:=K 4 0 0 g (N 1 102 0 3 (U (V pCa))); let i:=J 0 0 0 h (N 1 102 3 0 (U pQE)); let j:=I 1 0 0 paiQ paiR; let k:=K 2 0 0 (N 1 106 1 0 (U (W pb))) j; let l:=J 0 0 0 paiP k; let m:=I 1 0 0 paiT paiU; let n:=K 2 0 0 (N 1 108 1 0 (U (W pb))) m; let o:=J 0 0 0 paiS n; let p:=I 4 0 0 l o; let q:=K 4 0 0 p (N 1 106 0 3 (U (V pCa))); let r:=J 0 0 0 q (N 1 106 3 0 (U pQE)); I 19 0 0 i r
lemma paiW: M 2 1 3 0 2 0 0 1 110 0 0:= Q (by decide)
lemma paiX: M 1 2 2 0 1 0 1 1 110 1 1:= P (by decide)
lemma paiY: M 1 2 2 0 1 0 1 1 111 1 1:= P (by decide)
lemma paiZ: M 2 1 3 0 2 0 0 1 112 0 0:= Q (by decide)
lemma paja: M 1 2 2 0 1 0 1 1 112 1 1:= P (by decide)
lemma pajb: M 1 2 2 0 1 0 1 1 113 1 1:= P (by decide)
lemma pajc: M 2 1 3 0 2 0 0 1 114 0 0:= Q (by decide)
lemma pajd: M 1 2 2 0 1 0 1 1 114 1 1:= P (by decide)
lemma paje: M 1 2 2 0 1 0 1 1 115 1 1:= P (by decide)
lemma pajf: M 2 1 3 0 2 0 0 1 116 0 0:= Q (by decide)
lemma pajg: M 1 2 2 0 1 0 1 1 116 1 1:= P (by decide)
lemma pajh: M 1 2 2 0 1 0 1 1 117 1 1:= P (by decide)
lemma paji: M 8 6 6 0 19 0 20 1 110 0 0:= let a:=I 1 0 0 paiX paiY; let b:=K 2 0 0 (N 1 110 1 0 (U (W pb))) a; let c:=J 0 0 0 paiW b; let d:=I 1 0 0 paja pajb; let e:=K 2 0 0 (N 1 112 1 0 (U (W pb))) d; let f:=J 0 0 0 paiZ e; let g:=I 4 0 0 c f; let h:=K 4 0 0 g (N 1 110 0 3 (U (V pCa))); let i:=J 0 0 0 h (N 1 110 3 0 (U pQE)); let j:=I 1 0 0 pajd paje; let k:=K 2 0 0 (N 1 114 1 0 (U (W pb))) j; let l:=J 0 0 0 pajc k; let m:=I 1 0 0 pajg pajh; let n:=K 2 0 0 (N 1 116 1 0 (U (W pb))) m; let o:=J 0 0 0 pajf n; let p:=I 4 0 0 l o; let q:=K 4 0 0 p (N 1 114 0 3 (U (V pCa))); let r:=J 0 0 0 q (N 1 114 3 0 (U pQE)); I 19 0 0 i r
lemma pajj: M 1 3 3 0 3 0 0 1 0 0 59:= P (by decide)
lemma pajk: M 1 3 2 0 2 0 0 1 0 0 62:= P (by decide)
lemma pajl: M 1 3 2 0 2 0 0 1 0 0 64:= P (by decide)
lemma pajm: Aug 7 7 12 7 30 30 0:= let a:=Z 3 0 0 (V pcJ) (W pfI); let b:=Z 4 0 0 (W pjn) (W pjn); let c:=Z 6 0 0 (W a) (W b); let d:=Z 21 0 0 (W pNg) (W c); let e:=Z 3 0 0 (V pdE) pfI; let f:=Z 6 0 0 (V pgz) pnA; let g:=Z 9 0 0 (V e) (V f); let h:=Z 0 0 3 (V pfe) pNh; let i:=Z 3 2 2 (W pLq) (W pLq); let j:=Z 0 0 4 (V pCa) (V i); let k:=Z 6 3 4 (V h) (V j); let l:=X 0 0 7 g k; Z 0 0 7 (W d) (U (W l))
lemma pajn: M 1 3 2 0 2 0 0 1 0 0 66:= P (by decide)
lemma pajo: M 1 3 2 0 2 0 0 1 0 0 68:= P (by decide)
lemma pajp: M 1 3 2 0 2 0 0 1 0 0 70:= P (by decide)
lemma pajq: M 1 3 2 0 2 0 0 1 0 0 72:= P (by decide)
lemma pajr: M 14 12 8 0 52 0 75 1 0 0 66:= let a:=I 2 0 0 pajn (N 1 1 0 66 (V pO)); let b:=I 2 0 0 pajo (N 1 1 0 68 (V pO)); let c:=K 4 0 0 a b; let d:=J 0 0 0 c (N 1 0 3 66 (U pqp)); let e:=I 12 0 0 d (N 1 3 0 66 (V pIl)); let f:=I 2 0 0 pajp (N 1 1 0 70 (V pO)); let g:=I 2 0 0 pajq (N 1 1 0 72 (V pO)); let h:=K 4 0 0 f g; let i:=J 0 0 0 h (N 1 0 3 70 (U pqp)); let j:=I 12 0 0 i (N 1 3 0 70 (V pIl)); let k:=K 16 0 0 e j; let l:=J 0 0 0 k (N 1 0 6 66 (U pIn)); let m:=Z 28 0 0 (W ppY) (W ppY); let n:=Z 0 0 0 (W m) (W pPg); I 52 0 0 l (N 1 6 0 66 (W n))
lemma pajs: Aug 2 4 5 0 10 0 4:= Z 4 0 0 (V pxX) (V piZ)
lemma pajt: Aug 5 5 7 0 15 20 0:= Z 0 0 0 (W pUz) (W pfm)
lemma paju: Aug 5 10 12 1 57 29 0:= let a:=Z 10 0 0 (V prk) (V prV); let b:=Z 19 0 1 (V pajt) (V pUv); Z 0 0 1 (W a) (V b)
lemma pajv: Aug 4 10 10 1 2 18 19:= let a:=Z 10 0 0 pfm pfm; Z 19 0 1 (V a) (V paev)
lemma pajw: Aug 10 12 15 4 85 0 54:= let a:=Z 1 0 0 (U (W pge)) (W pge); let b:=Z 14 0 1 (V a) (V pRf); let c:=Z 0 0 0 (W pfn) (W pfn); let d:=Z 23 0 1 (W c) (W pacl); let e:=Z 37 1 1 (W b) (W d); let f:=Z 0 1 2 (W pajv) (W e); Z 54 1 3 (W paju) (W f)
lemma pajx: M 29 12 15 18 71 0 144 1 0 0 59:= let a:=I 3 0 0 pajj (N 1 1 0 59 pgT); let b:=J 0 0 0 a (N 1 0 3 59 (U (V pfe))); let c:=I 1 0 1 pajk (N 1 1 0 62 (V pan)); let d:=I 2 0 0 pajl (N 1 1 0 64 (V pO)); let e:=K 3 1 0 c d; let f:=J 0 1 0 e (N 1 0 3 62 (U poh)); let g:=K 6 0 1 b f; let h:=I 16 1 3 g (N 1 3 0 59 padn); let i:=J 0 4 1 h (N 1 0 6 59 (U padm)); let j:=I 25 5 7 i (N 1 7 0 59 (V pajm)); let k:=K 63 12 0 j pajr; let l:=Z 83 2 4 (W paem) (W pajw); I 71 12 6 k (N 1 14 0 59 (U (V l)))
lemma pajy: M 1 3 2 0 2 0 0 1 0 0 74:= P (by decide)
lemma pajz: M 1 3 3 0 3 0 0 1 0 0 76:= P (by decide)
lemma pajA: M 1 3 2 0 2 0 0 1 0 0 79:= P (by decide)
lemma pajB: M 1 3 2 0 2 0 0 1 0 0 84:= P (by decide)
lemma pajC: M 1 3 3 0 3 0 0 1 0 0 86:= P (by decide)
lemma pajD: M 14 12 10 2 58 0 78 1 0 0 79:= let a:=I 2 0 0 pajA (N 1 1 0 79 (V pO)); let b:=I 3 0 0 pXO (N 1 1 0 81 pgT); let c:=K 4 0 0 a b; let d:=J 0 0 0 c (N 1 0 3 79 (U prv)); let e:=I 15 0 0 d (N 1 3 0 79 (V pPd)); let f:=I 2 0 0 pajB (N 1 1 0 84 (V pO)); let g:=I 3 0 0 pajC (N 1 1 0 86 pgT); let h:=K 4 0 0 f g; let i:=J 0 0 0 h (N 1 0 3 84 (U prv)); let j:=I 15 0 0 i (N 1 3 0 84 (V pPd)); let k:=K 19 0 0 e j; let l:=J 0 0 0 k (N 1 0 6 79 (U paik)); I 58 0 2 l (N 1 7 0 79 (V paim))
lemma pajE: Aug 5 5 8 0 20 20 0:= Z 0 0 0 (W pfm) (W pfm)
lemma pajF: Aug 10 10 12 3 54 57 0:= let a:=Z 20 0 0 (V pajE) (V pajE); let b:=Z 1 0 0 (W pgf) (W pgf); let c:=Z 16 0 2 (W b) (V pOj); let d:=Z 38 0 2 (W a) (W c); Z 0 1 2 (W pajv) (W d)
lemma pajG: Aug 6 10 10 2 2 26 28:= Z 28 1 1 (W pQV) (W pQV)
lemma pajH: Aug 6 10 10 2 2 27 27:= let a:=Z 16 1 0 (W poU) (V pBj); Z 27 1 1 (W paej) (V a)
lemma pajI: Aug 6 10 10 1 1 28 29:= Z 29 0 1 (W paep) (W pQV)
lemma pajJ: M 59 12 30 63 116 0 270 1 0 0 59:= let a:=I 2 0 0 pajy (N 1 1 0 74 (V pO)); let b:=I 3 0 0 pajz (N 1 1 0 76 pgT); let c:=K 4 0 0 a b; let d:=J 0 0 0 c (N 1 0 3 74 (U prv)); let e:=I 15 0 0 d (N 1 3 0 74 (V pPd)); let f:=J 0 0 0 e (N 1 0 6 74 (U (W pTJ))); let g:=I 29 0 1 f (N 1 7 0 74 (W paea)); let h:=K 77 1 2 g pajD; let i:=I 75 3 12 h (N 1 14 0 74 (U (V paiq))); let j:=K 129 18 15 pajx i; let k:=Z 0 2 2 (W pajG) (W pajH); let l:=Z 50 3 4 (W pajF) (W k); let m:=Z 47 3 7 (W pajF) l; let n:=Z 0 1 1 (W pajI) (W pajI); let o:=Z 55 1 2 (W paju) (W n); let p:=Z 0 2 2 (W pajG) (W pajG); let q:=Z 50 2 4 (W paeo) (W p); let r:=Z 81 3 6 (W o) (W q); let s:=Z 78 4 7 (W pajw) (W paet); let t:=Z 94 9 11 (V r) (V s); let u:=Z 149 10 20 (W m) (V t); I 116 33 30 j (N 1 29 0 59 (U (V u)))
lemma pajK: M 1 3 3 0 3 0 0 1 0 0 89:= P (by decide)
lemma pajL: M 1 3 2 0 2 0 0 1 0 0 92:= P (by decide)
lemma pajM: M 1 3 2 0 2 0 0 1 0 0 94:= P (by decide)
lemma pajN: M 1 3 3 0 3 0 0 1 0 0 96:= P (by decide)
lemma pajO: M 1 3 2 0 2 0 0 1 0 0 99:= P (by decide)
lemma pajP: M 1 3 2 0 2 0 0 1 0 0 101:= P (by decide)
lemma pajQ: Aug 4 4 6 2 6 6 4:= Z 4 1 1 (W pof) (W pof)
lemma pajR: Aug 6 7 7 7 7 7 11:= let a:=Z 2 0 3 (V pfI) (V pau); let b:=Z 3 0 3 (W pyA) (V a); Z 11 3 4 (W b) (W pIB)
lemma pajS: M 7 12 14 14 64 0 19 1 0 0 89:= let a:=I 3 0 0 pajK (N 1 1 0 89 pgT); let b:=J 0 0 0 a (N 1 0 3 89 (U (V pfe))); let c:=I 2 0 0 pajL (N 1 1 0 92 (V pO)); let d:=I 2 0 0 pajM (N 1 1 0 94 (V pO)); let e:=K 4 0 0 c d; let f:=J 0 0 0 e (N 1 0 3 92 (U pqp)); let g:=K 7 0 0 b f; let h:=I 21 0 0 g (N 1 3 0 89 pPM); let i:=Z 6 0 0 (W pagh) (V pXK); let j:=Z 28 0 0 (W i) (W pZa); let k:=J 0 0 0 h (N 1 0 6 89 (U (V j))); let l:=I 3 0 0 pajN (N 1 1 0 96 pgT); let m:=J 0 0 0 l (N 1 0 3 96 (U (V pfe))); let n:=I 1 0 1 pajO (N 1 1 0 99 (V pe)); let o:=I 1 0 1 pajP (N 1 1 0 101 (V pe)); let p:=K 0 1 1 n o; let q:=J 1 2 1 p (N 1 0 3 99 pnh); let r:=K 4 0 3 m q; let s:=I 8 3 4 r (N 1 3 0 96 pEZ); let t:=J 0 7 7 s (N 1 0 6 96 (U pajR)); K 19 0 14 k t
lemma pajT: M 1 3 3 0 3 0 0 1 0 0 103:= P (by decide)
lemma pajU: M 3 3 1 1 0 0 2 1 0 0 106:= R (by decide)
lemma pajV: M 1 3 3 0 3 0 0 1 0 0 107:= P (by decide)
lemma pajW: M 1 3 2 0 2 0 0 1 0 0 110:= P (by decide)
lemma pajX: M 1 3 3 0 3 0 0 1 0 0 112:= P (by decide)
lemma pajY: M 1 3 2 0 2 0 0 1 0 0 115:= P (by decide)
lemma pajZ: M 1 3 3 0 3 0 0 1 0 0 117:= P (by decide)
lemma paka: M 13 12 10 3 57 0 70 1 0 0 110:= let a:=I 2 0 0 pajW (N 1 1 0 110 (V pO)); let b:=I 3 0 0 pajX (N 1 1 0 112 pgT); let c:=K 4 0 0 a b; let d:=J 0 0 0 c (N 1 0 3 110 (U prv)); let e:=I 15 0 0 d (N 1 3 0 110 (V pLQ)); let f:=I 2 0 0 pajY (N 1 1 0 115 (V pO)); let g:=I 3 0 0 pajZ (N 1 1 0 117 pgT); let h:=K 4 0 0 f g; let i:=J 0 0 0 h (N 1 0 3 115 (U prv)); let j:=I 15 0 0 i (N 1 3 0 115 (V pLQ)); let k:=K 16 0 0 e j; let l:=J 0 0 0 k (N 1 0 6 110 (U pagP)); I 57 0 3 l (N 1 6 0 110 (V pacT))
lemma pakb: M 29 12 17 24 75 0 139 1 0 0 103:= let a:=I 3 0 0 pajT (N 1 1 0 103 pcE); let b:=J 1 0 0 a (N 1 0 3 103 (U pdv)); let c:=I 3 0 0 pajV (N 1 1 0 107 pcE); let d:=K 2 1 0 pajU c; let e:=J 0 1 1 d (N 1 0 3 106 (U pnh)); let f:=K 6 0 2 b e; let g:=Z 4 0 1 (W pTe) (V pki); let h:=J 0 2 1 f (N 1 0 6 103 g); let i:=I 33 3 3 h (N 1 3 0 103 (W pacT)); let j:=K 64 6 3 i paka; let k:=Z 38 4 4 (V pQJ) (V pQJ); let l:=Z 75 8 7 (W k) (W pQQ); I 75 9 15 j (N 1 13 0 103 (U l))
lemma pakc: Aug 5 10 12 3 55 25 0:= let a:=Z 1 0 1 (W plp) (W pgM); let b:=Z 17 1 1 (W a) (V pacl); Z 0 1 2 (W paev) (V b)
lemma pakd: Aug 5 12 15 5 81 0 23:= Z 23 2 3 (V pNL) (V pakc)
lemma pake: Aug 6 10 10 5 0 23 25:= Z 25 0 5 (W paep) (W pQX)
lemma pakf: M 59 12 31 112 65 0 221 1 0 0 89:= let a:=I 57 14 7 pajS (N 1 7 0 89 padC); let b:=I 48 21 9 a (N 1 14 0 89 (U (V paip))); let c:=K 109 30 24 b pakb; let d:=Z 0 0 5 (W paes) (U (W pake)); let e:=Z 51 2 5 (W paeu) (V d); let f:=Z 74 5 7 (W pakd) (W e); let g:=Z 29 0 1 (W paer) (W pQV); let h:=Z 0 1 6 (W g) (U (W pQY)); let i:=Z 46 3 7 (W paew) (W h); let j:=Z 71 5 10 (W pakd) (W i); let k:=Z 59 12 15 f j; let l:=Z 112 27 31 (V k) (V paeX); I 65 54 58 c (N 1 29 0 89 (U l))
lemma pakg: Aug 12 15 29 15 0 149 75:= let a:=Z 28 1 1 (V paea) (V paea); let b:=Z 56 2 2 (W paim) (W paim); let c:=Z 74 2 4 (W a) (W b); let d:=Z 81 3 6 (W paio) (W paeZ); Z 75 6 9 (V c) d
lemma pakh: M 118 12 120 667 34 0 0 1 0 0 0:= let a:=K 72 4 6 paiI (N 1 88 0 13 (U paeM)); let b:=J 0 0 0 paiV (N 1 102 6 0 (U (V pahe))); let c:=K 40 0 4 b (N 1 102 0 6 (W pYr)); let d:=J 0 0 0 paji (N 1 110 6 0 (U (V pahe))); let e:=K 40 0 4 d (N 1 110 0 6 (W pYr)); let f:=I 76 4 4 c e; let g:=K 60 8 20 f (N 1 102 0 14 (U (V pahp))); let h:=I 131 10 28 a g; let i:=K 90 38 42 h (N 1 88 0 29 (U (V paeB))); let j:=I 162 103 80 pais i; let k:=I 34 128 183 pahq j; let l:=K 158 63 112 pajJ pakf; let m:=Z 134 15 15 (V pakg) (V pakg); let n:=Z 150 15 15 (V paeW) (V paeW); let o:=Z 120 30 30 (V m) n; let p:=Z 104 15 45 (V pakg) (V padR); let q:=Z 55 60 61 (V p) (V paeY); let r:=Z 153 60 121 (V o) (V q); let s:=I 0 175 181 l (N 1 59 0 59 (U r)); K 0 311 356 k s
lemma paki: M 2 1 3 0 2 0 0 0 2 0 0:= Q (by decide)
lemma pakj: M 1 2 2 0 1 0 1 0 3 1 1:= P (by decide)
lemma pakk: Aug 6 6 10 1 1 29 16:= Z 16 1 0 (W pRp) (V pBj)
lemma pakl: Aug 6 10 12 2 58 32 0:= Z 0 1 1 (W pakk) (W pakk)
lemma pakm: Aug 6 12 15 3 87 0 31:= Z 31 1 2 (W pafQ) (V pakl)
lemma pakn: Aug 6 12 30 9 166 0 25:= let a:=Z 28 2 4 (V pXW) (V padq); Z 25 3 6 pakm a
lemma pako: M 6 12 60 16 335 0 18 0 0 0 0:= let a:=K 0 0 0 phI (N 0 0 0 3 (U pfv)); let b:=J 0 0 1 a (N 0 0 2 0 pmV); let c:=I 1 0 0 pAL pakj; let d:=K 2 0 0 (N 0 2 1 0 (U (W pb))) c; let e:=J 0 0 0 paki d; let f:=I 4 0 0 e pIN; let g:=K 4 0 0 f (N 0 2 0 3 (U (V pCa))); let h:=J 0 0 0 g (N 0 2 3 0 (U pQE)); let i:=I 18 1 0 b h; let j:=J 0 1 0 i (N 0 0 6 0 (U pMq)); let k:=K 30 1 3 j (N 0 0 0 6 (V pYb)); let l:=K 27 4 3 k (N 0 0 0 15 pakm); K 18 7 9 l (N 0 0 0 30 pakn)
lemma pakp: Aug 12 120 124 703 0 0 0:= let a:=Z 16 9 9 pakn pakn; let b:=K 0 16 18 pako (N 0 0 0 60 a); (V (U (combine (by decide) pakh b)))
lemma pakq: Aug 4 6 6 4 13 3 3:= Z 3 1 3 (W pEW) (W pmm)
lemma pakr: Aug 6 6 8 7 7 8 9:= let a:=Z 6 1 1 (W pQs) (W pQs); Z 9 2 5 (W a) (U (W pfU))
lemma paks: Aug 4 6 6 4 12 3 4:= let a:=Z 1 1 1 (V paq) (W pKJ); Z 4 2 2 (W pIx) (W a)
lemma pakt: Aug 3 5 5 1 8 3 5:= Z 5 0 1 (W pnU) (V pyh)
lemma paku: Aug 4 5 5 2 4 5 7:= Z 7 1 1 (W peo) (W pnq)
lemma pakv: Aug 3 5 5 3 4 1 5:= Z 5 0 3 (W prJ) (V pAi)
lemma pakw: Aug 5 6 7 3 16 9 4:= let a:=Z 5 0 1 (V pza) (V pyh); let b:=Z 4 0 2 (W pjo) (W pjU); Z 4 1 2 (W a) (W b)
lemma pakx: Aug 3 3 5 2 2 4 2:= Z 2 1 1 (W pfy) pyL
lemma paky: Aug 5 6 7 7 12 2 4:= let a:=Z 1 1 2 (W pCA) (W pakx); let b:=Z 4 1 1 (W pfz) (V pKJ); let c:=Z 1 2 2 (W b) (W pCo); Z 4 3 4 (W a) (W c)
lemma pakz: Aug 12 12 18 65 0 0 0:= let a:=Z 2 1 1 (V pnh) (W pym); let b:=Z 4 1 2 (W pKK) (W a); let c:=Z 10 3 4 (W b) (W pakq); let d:=Z 0 7 7 (V c) (W pakr); let e:=Z 8 4 4 (U (W paks)) (W paks); let f:=Z 0 7 8 (V pakr) (V e); let g:=Z 0 14 15 (W d) (W f); let h:=Z 7 1 1 (W pakt) (W pnr); let i:=Z 3 1 2 (W pkR) (W paku); let j:=Z 6 2 3 (V h) (W i); let k:=Z 1 3 3 (W pakv) (W pakv); let l:=Z 6 4 6 (V pCq) (V k); let m:=Z 0 5 10 (V j) (V l); let n:=Z 9 3 7 (W pakw) (W paky); let o:=Z 0 1 2 (W pyh) (W pni); let p:=Z 3 3 5 (W o) (W pbR); let q:=Z 8 3 8 (W pakw) (W p); let r:=Z 0 10 11 (W n) (W q); let s:=Z 0 15 21 (W m) (W r); Z 0 29 36 (W g) (W s)
lemma pakA: Aug 3 3 5 1 3 3 4:= Z 4 0 1 (W pyd) (U pye)
lemma pakB: Aug 3 4 6 2 6 6 2:= Z 2 1 1 (V pyf) (V pyf)
lemma pakC: Aug 3 4 6 1 5 7 3:= Z 3 0 1 (V pCp) (V pnh)
lemma pakD: Aug 6 7 9 9 9 8 10:= let a:=Z 4 1 0 (W pik) (V puE); let b:=Z 4 1 1 (W pakC) (W a); Z 10 2 7 (W b) (W paky)
lemma pakE: Aug 3 5 6 2 6 6 3:= Z 3 1 1 (V pCA) (V pCA)
lemma pakF: Aug 3 5 6 3 6 5 2:= Z 2 1 2 (V pCA) (V pCD)
lemma pakG: Aug 6 6 6 3 6 6 16:= let a:=Z 4 1 1 (W pakC) (W pIr); Z 16 1 2 (W pzJ) (W a)
lemma pakH: Aug 3 5 5 0 5 4 8:= Z 8 0 0 (W prJ) (V pgA)
lemma pakI: Aug 10 10 12 28 9 27 0:= let a:=Z 4 1 0 (W paM) (V puE); let b:=Z 5 1 1 (W pEW) (W pLa); let c:=Z 2 1 2 (W a) (V b); let d:=Z 3 3 3 (W pCu) (V pakG); let e:=Z 22 3 6 (W c) (V d); let f:=Z 2 4 4 (W paan) (W paan); let g:=Z 0 0 5 (W pakH) (U (W pLZ)); let h:=Z 4 1 2 (W phe) (V pqt); let i:=Z 3 0 3 (W pMb) (V pke); let j:=Z 1 3 3 (W h) (W i); let k:=Z 2 5 6 (V g) (V j); let l:=Z 5 8 11 (W f) (W k); Z 0 9 19 (W e) (W l)
lemma pakJ: Aug 12 13 19 71 0 0 0:= let a:=Z 3 0 1 (W pNl) pxU; let b:=Z 2 1 1 (V pakA) (W a); let c:=Z 6 2 2 (W pIy) (W b); let d:=Z 9 4 4 (U (W pCx)) (W c); let e:=Z 4 2 2 (W pakB) (W pakB); let f:=Z 8 4 4 (W e) (W paao); let g:=Z 0 8 8 (V d) (W f); let h:=Z 0 9 9 (W pakD) (W pakD); let i:=Z 0 16 18 (W g) (W h); let j:=Z 4 2 2 (V pakE) (V pIy); let k:=Z 3 2 3 (V pIy) (V pakF); let l:=Z 0 4 5 (V j) (V k); let m:=Z 0 9 28 (W l) (W pakI); Z 0 34 37 (W i) (W m)
lemma pakK: Aug 6 6 8 6 6 16 6:= Z 6 3 3 (W pahz) (W pahz)
lemma pakL: Aug 6 8 11 11 11 11 11:= let a:=Z 5 2 3 (W pKP) (W pIC); Z 11 5 6 (W a) (V pakK)
lemma pakM: Aug 8 11 12 22 22 22 0:= Z 0 11 11 (W pakL) (W pakL)
lemma pakN: Aug 11 12 16 44 44 0 0:= Z 0 22 22 (W pakM) (W pakM)
lemma pakO: Aug 12 16 22 88 0 0 0:= Z 0 44 44 (W pakN) (W pakN)
lemma pakP: Aug 5 6 8 4 20 4 6:= Z 6 2 2 (W pKP) (W pKP)
lemma pakQ: Aug 5 6 6 5 9 2 8:= let a:=Z 1 2 3 (W pqt) (V pke); Z 8 0 5 (W ptv) (W a)
lemma pakR: Aug 4 6 6 3 9 4 7:= let a:=Z 3 1 1 (W pn) pnp; Z 7 1 2 (W pir) (W a)
lemma pakS: Aug 3 5 6 2 12 4 2:= Z 2 1 1 (W pHX) (W pHX)
lemma pakT: Aug 9 11 12 26 19 22 0:= let a:=Z 4 0 1 (W pLf) (W pDf); let b:=Z 7 1 1 (W pakt) (W pakt); let c:=Z 5 1 2 (W a) (W b); let d:=Z 5 4 5 (W ppp) (W pakQ); let e:=Z 12 3 9 (W c) (V d); let f:=Z 4 1 1 (W pqs) (V pyh); let g:=Z 2 2 2 (W pba) (V pakx); let h:=Z 2 2 4 (W f) (W g); let i:=Z 4 1 6 (W puF) (W h); let j:=Z 10 2 2 (W pakS) (W pakS); let k:=Z 5 3 4 (W pakR) (W j); let l:=Z 10 7 7 (W i) (V k); Z 0 12 14 (W e) (W l)
lemma pakU: Aug 4 6 6 2 11 3 9:= Z 9 1 1 (W phQ) (V pIO)
lemma pakV: Aug 4 6 6 4 10 2 6:= Z 6 2 2 (W pyX) (W pyX)
lemma pakW: Aug 4 6 6 2 8 4 10:= Z 10 1 1 (W pyU) (W pyU)
lemma pakX: Aug 9 12 12 27 22 0 22:= let a:=Z 6 3 3 (W pahz) (W pMD); let b:=Z 2 2 1 (W pV) pye; let c:=Z 1 1 3 (W pxn) (V b); let d:=Z 8 1 4 (W pyi) (W c); let e:=Z 6 2 5 (W pakU) (W d); let f:=Z 0 6 7 (W a) (W e); let g:=Z 2 0 0 (W plT) (W pdE); let h:=Z 3 0 1 (W g) (W pHX); let i:=Z 12 1 2 (W h) (W pME); let j:=Z 5 2 3 (W pakW) (W i); let k:=Z 7 2 3 (W pxl) (W pfO); let l:=Z 5 4 5 (W pakV) (W k); let m:=Z 0 5 9 (W j) (W l); Z 22 13 14 (W f) (W m)
lemma pakY: Aug 12 17 23 94 0 0 0:= let a:=Z 6 1 4 (W pXM) (W pmn); let b:=Z 15 4 5 (W pakP) (V a); let c:=Z 12 4 6 (W pPE) (V pakK); let d:=Z 0 9 10 (W b) (W c); let e:=Z 0 19 26 (W d) (W pakT); let f:=Z 9 2 2 (W pyW) (W pakU); let g:=Z 9 1 4 (W puG) (W pakV); let h:=Z 0 4 5 (W f) (W g); let i:=Z 6 3 3 (W pahz) (W pakR); let j:=Z 11 1 1 (W pzI) (V pLa); let k:=Z 6 2 3 (W pju) (V pmm); let l:=Z 3 2 5 (W j) (W k); let m:=Z 0 6 7 (W i) (W l); let n:=Z 23 9 13 (W h) (W m); let o:=Z 0 22 27 (W n) (W pakX); Z 0 45 49 (W e) (V o)
lemma pakZ: Aug 3 3 6 3 2 4 1:= Z 1 1 2 (W pfy) plH
lemma pala: Aug 6 6 7 3 2 14 15:= Z 15 0 3 (W pBg) (W pKy)
lemma palb: Aug 4 6 6 3 15 3 4:= Z 4 1 2 (W pEW) (W pLu)
lemma palc: Aug 3 3 6 0 7 7 2:= Z 2 0 0 (U (W pdE)) (W pdE)
lemma pald: Aug 12 12 14 28 0 35 42:= let a:=Z 6 0 0 (W pqM) (W pqM); let b:=Z 5 1 1 (W plI) (W plI); let c:=Z 16 0 2 (W a) (W b); let d:=Z 0 2 0 (W c) (V pXV); let e:=Z 4 0 3 (W pyy) (V pakZ); let f:=Z 10 0 1 (W poT) (V pIO); let g:=Z 10 3 1 (W e) (W f); let h:=Z 0 4 5 (W g) (W pIZ); let i:=Z 23 2 9 (W d) (W h); let j:=Z 6 0 0 (W pyA) (W pagh); let k:=Z 4 1 1 (W pIr) (W pIr); let l:=Z 20 0 2 (W j) (W k); let m:=Z 0 2 3 (W l) (W pala); let n:=Z 12 3 3 (W pkj) (W palb); let o:=Z 4 0 3 (V palc) (V pakZ); let p:=Z 6 3 3 (W o) (W pahz); let q:=Z 0 6 6 (V n) (W p); let r:=Z 12 5 12 (W m) (W q); Z 42 11 17 (W i) (W r)
lemma pale: Aug 4 6 6 2 17 2 6:= Z 6 0 2 (W pCw) (W pIx)
lemma palf: Aug 6 8 12 8 28 27 0:= let a:=Z 15 2 2 (W pale) (W pale); let b:=Z 12 2 2 (W pIY) (W pIY); Z 0 4 4 (W a) (W b)
lemma palg: Aug 6 6 8 6 6 12 9:= Z 9 3 3 (W pIX) (W pIX)
lemma palh: Aug 8 12 12 20 45 0 16:= let a:=Z 0 6 6 (W palg) (W palg); Z 16 8 12 (W palf) (W a)
lemma pali: Aug 8 12 12 16 54 0 20:= Z 20 8 8 (W palf) (W palf)
lemma palj: Aug 12 24 30 135 0 0 0:= let a:=Z 0 3 3 (W pMz) (W pMj); let b:=Z 7 0 0 (V palc) (W pyy); let c:=Z 13 0 3 (W b) (U (W pfP)); let d:=Z 9 3 3 (W pkq) (W padh); let e:=Z 0 3 6 (W c) (U (W d)); let f:=Z 12 6 9 (W a) (W e); let g:=Z 30 15 20 (W f) (W palh); let h:=Z 0 28 35 (V pald) (V g); let i:=Z 38 16 16 (W pali) (W pali); let j:=Z 25 20 20 (W palh) (W palh); let k:=Z 0 32 40 (V i) (V j); Z 0 63 72 (V h) (V k)
lemma palk: Aug 3 3 5 2 0 6 2:= Z 2 1 1 (W pu) (V padU)
lemma pall: Aug 6 6 11 7 7 18 9:= Z 9 4 3 (W paai) pJJ
lemma palm: Aug 6 11 12 14 36 18 0:= Z 0 7 7 (W pall) (W pall)
lemma paln: Aug 4 6 6 3 9 2 9:= Z 9 1 2 (W pyV) (W pCt)
lemma palo: Aug 6 6 7 3 2 21 9:= let a:=Z 12 0 0 (V pagh) (V pagh); Z 9 0 3 (W a) (W paln)
lemma palp: Aug 5 5 6 2 8 14 2:= Z 2 1 1 (W pEE) (W pEE)
lemma palq: Aug 3 5 6 1 8 6 4:= Z 4 0 1 (V pzX) (V pCA)
lemma palr: Aug 2 3 4 0 7 1 2:= Z 2 0 0 (W pon) (W pO)
lemma pals: Aug 6 7 10 6 6 17 14:= let a:=Z 8 0 1 (V ptu) (V pLv); let b:=Z 3 0 2 (V pLP) (V pLr); let c:=Y 0 1 2 (U a) (U b); let d:=Z 6 0 1 (W palr) (V pkh); let e:=Z 2 1 1 (W d) (W pEB); let f:=Z 6 1 2 (W palq) (W e); Z 14 3 3 (W c) (W f)
lemma palt: Aug 6 10 12 11 34 23 0:= let a:=Z 11 1 4 (W pMw) (W paai); let b:=Z 12 0 6 (W paeq) (W pjW); Z 0 5 6 (W a) (W b)
lemma palu: Aug 5 6 6 2 12 3 12:= Z 12 1 1 (W puA) (W pLT)
lemma palv: Aug 10 12 13 22 51 0 25:= let a:=Z 5 0 0 (W pyd) pdv; let b:=Z 2 0 0 (W a) (W pgA); let c:=Z 6 0 2 (V b) (V pxl); let d:=Z 6 0 3 (V ptv) (V pjV); let e:=Z 0 2 3 (V c) (V d); let f:=Z 9 0 3 (W pLp) pMd; let g:=Y 12 0 1 (U psm) (U pyi); let h:=Z 6 1 2 (W g) (W pEF); let i:=Z 24 3 3 (W f) (W h); let j:=Z 11 1 2 (W pLT) palu; let k:=Z 4 2 6 (W pLD) (V pJz); let l:=Z 15 3 8 (W j) (W k); let m:=Z 0 6 11 (W i) (W l); Z 25 5 17 (W e) (W m)
lemma palw: Aug 5 5 6 3 7 11 3:= Z 3 1 2 (W pjr) (W paku)
lemma palx: Aug 5 6 10 5 17 5 9:= Z 9 2 3 (V pLD) (V palw)
lemma paly: Aug 5 6 8 4 17 4 8:= let a:=Z 7 0 0 (W palr) (V poh); let b:=Z 0 0 2 (W a) (W pnP); Z 8 2 2 (W pLC) (W b)
lemma palz: Aug 12 20 25 91 0 50 0:= let a:=Z 5 0 0 (W pMX) (W pMX); let b:=Z 10 0 2 (V a) (W pLD); let c:=Z 0 0 5 (W pov) (W pLZ); let d:=Z 9 2 5 (V palp) (V c); let e:=Z 0 2 7 (V b) (V d); let f:=Z 0 6 6 (W pals) (W pals); let g:=Z 25 9 12 (W e) (W f); let h:=Z 23 11 11 (W palt) (W palt); let i:=Z 25 21 22 (W g) (W h); let j:=Z 0 5 5 (V palx) (V palx); let k:=Z 16 4 4 (W pakP) (W pakP); let l:=Z 13 4 4 (W paly) (W paly); let m:=Z 0 8 8 (W k) (W l); let n:=Z 18 10 16 (W j) (W m); let o:=Z 25 22 26 (W palv) (W n); Z 0 43 48 (V i) (V o)
lemma palA: Aug 12 25 31 141 0 0 0:= let a:=Z 0 0 2 (W pgy) (W palk); let b:=Z 8 1 2 (W pHY) (W a); let c:=Z 14 2 1 (W psO) (W pIP); let d:=Z 11 3 3 (W b) c; let e:=Z 9 4 3 (W paai) pIV; let f:=Z 0 6 7 (W d) (W e); let g:=Z 23 13 14 (W f) (W palm); let h:=Z 16 2 2 (W padE) (V padB); let i:=Z 19 2 3 (W pUY) (V palo); let j:=Z 0 4 5 (W h) (W i); let k:=Z 27 14 9 (W palm) (W j); let l:=Z 0 27 23 g k; Z 0 50 91 (W l) (V palz)
lemma palB: Aug 3 5 6 0 18 6 1:= Z 1 0 0 (W ptu) (W ptu)
lemma palC: Aug 10 11 12 11 44 49 0:= let a:=Z 9 0 2 (W poM) pMp; let b:=Z 18 0 0 (W palB) (W palB); let c:=Z 9 0 3 (W b) (W pEq); let d:=Z 29 2 3 (W a) (V c); let e:=Z 13 1 3 (W poU) psP; let f:=Z 20 2 4 (W padu) (V e); Z 0 5 6 (W d) (W f)
lemma palD: Aug 6 10 12 6 54 24 0:= Z 0 3 3 (W pMg) (W pMg)
lemma palE: Aug 10 12 12 12 48 0 48:= Z 48 6 6 (W palD) (W palD)
lemma palF: Aug 5 6 6 3 15 3 7:= Z 7 1 2 (W pUX) (W pIy)
lemma palG: Aug 6 6 10 4 5 25 10:= Z 10 2 2 (W pJl) (W palu)
lemma palH: Aug 6 10 12 9 46 21 0:= Z 0 4 5 (W palG) (W pMk)
lemma palI: Aug 10 12 12 18 42 0 37:= Z 37 9 9 (W palH) (W palH)
lemma palJ: Aug 12 23 40 115 0 115 0:= let a:=Z 33 11 11 (W palC) (W palC); let b:=Z 36 12 12 (W palE) (W palE); let c:=Z 74 22 24 (W a) (V b); let d:=Z 5 2 3 (W palp) (W palw); let e:=Z 6 3 3 (W pMF) (W pMF); let f:=Z 19 5 6 (W d) (V e); let g:=Z 8 1 1 (W pnx) (W pyD); let h:=Z 3 1 2 (W pjr) (W g); let i:=Z 10 2 3 (V pJk) (V h); let j:=Z 12 3 3 (W palF) (W palF); let k:=Z 9 5 6 (W i) (V j); let l:=Z 0 11 11 (W f) (W k); let m:=Z 22 11 22 (W palC) (W l); let n:=Z 24 18 18 (W palI) (W palI); let o:=Z 41 33 36 (W m) (V n); Z 0 46 69 (V c) (V o)
lemma palK: Aug 12 40 46 230 0 0 0:= Z 0 115 115 (V palJ) (V palJ)
lemma palL: Aug 6 6 10 3 4 26 12:= Z 12 0 3 (W pNk) (V psP)
lemma palM: Aug 6 10 12 7 9 22 22:= Z 22 3 4 (V palL) (V palG)
lemma palN: Aug 5 6 6 1 14 2 14:= let a:=Z 5 0 0 (W pyN) pdv; let b:=Z 1 0 0 (W a) (W ptu); Z 14 0 1 (W b) (W pLI)
lemma palO: Aug 6 6 10 5 2 23 11:= let a:=Z 0 1 3 (W pCA) (W pAi); let b:=Z 9 0 4 (W ptv) (W a); Z 11 1 4 (W pLR) (W b)
lemma palP: Aug 6 6 11 4 2 28 12:= Z 12 1 3 (W pLR) (V poV)
lemma palQ: Aug 6 21 23 32 29 26 28:= let a:=Z 2 0 0 (V pl) (V pyc); let b:=Z 5 0 0 (V pPR) (V a); let c:=Z 2 0 1 (W b) (W pNP); let d:=Z 9 1 2 (W c) (W pLD); let e:=Z 22 3 4 (W d) (V palG); let f:=Z 8 1 2 (V pOU) pMp; let g:=Z 11 1 3 (W palN) (V pIV); let h:=Z 24 3 4 (W f) (V g); let i:=Z 12 7 7 (V e) (V h); let j:=Z 18 5 5 (V palO) (V palO); let k:=Z 24 4 4 (V palP) (V palP); let l:=Z 14 10 8 (V j) (V k); Z 28 14 18 (V i) (V l)
lemma palR: Aug 6 12 20 15 14 43 15:= let a:=Z 24 3 3 (V pMg) (V pMg); let b:=Z 14 1 1 (W pLU) (W pLU); let c:=Z 7 2 5 (W pJl) (W pakQ); let d:=Z 19 2 7 (V b) (V c); Z 15 6 9 (V a) (V d)
lemma palS: Aug 6 12 21 15 17 45 15:= let a:=Z 23 3 3 (V palL) (V palL); let b:=Z 9 2 3 (W palu) (V pMj); let c:=Z 22 4 5 (V pMH) (V b); Z 15 6 9 (V a) (V c)
lemma palT: Aug 6 41 47 118 118 0 0:= let a:=Z 26 2 2 (W pMO) (V pZT); let b:=Z 9 3 3 (W pMR) (V psP); let c:=Z 20 2 6 (W pLX) (V b); let d:=Z 17 4 8 (V a) (V c); let e:=Z 15 7 7 (V palM) (V palM); let f:=Z 32 12 14 (V d) (V e); let g:=Z 0 26 32 (V f) (V palQ); let h:=Z 28 15 15 (V palR) (V palR); let i:=Z 30 15 15 (V palS) (V palS); let j:=Z 0 30 30 (V h) (V i); Z 0 58 60 (V g) (V j)
lemma palU: Aug 12 41 47 236 0 0 0:= X 0 118 118 palT palT
lemma palV: Aug 4 6 10 0 32 2 10:= Z 10 0 0 (V pvJ) (V pvJ)
lemma palW: Aug 6 6 10 0 3 32 15:= Z 15 0 0 (W pMf) (V pQT)
lemma palX: Aug 6 10 10 0 5 25 32:= Z 32 0 0 (W palV) (V palW)
lemma palY: Aug 6 6 10 3 0 25 15:= Z 15 0 3 (W pagO) (W pQW)
lemma palZ: Aug 4 6 6 0 21 0 10:= Z 10 0 0 (W pht) (W ppX)
lemma pama: Aug 5 11 12 1 63 29 0:= let a:=Z 10 0 0 (V prk) prW; let b:=Z 19 0 1 (V pajt) (V pafP); Z 0 0 1 (W a) (V b)
lemma pamb: Aug 6 7 11 4 4 28 14:= let a:=Z 15 0 3 (W pRv) (W pKy); Z 14 1 3 (W pQx) (V a)
lemma pamc: Aug 7 11 12 8 56 28 0:= Z 0 4 4 (W pamb) (W pamb)
lemma pamd: Aug 11 12 12 9 57 0 55:= Z 55 1 8 (W pama) (W pamc)
lemma pame: Aug 12 12 22 12 0 121 54:= let a:=Z 10 0 0 (V pvJ) palZ; let b:=Z 11 0 1 (V pPd) pRp; let c:=Z 0 0 1 (V a) (V b); let d:=Z 21 0 0 (W palZ) (W palZ); let e:=Z 20 0 0 (W pUy) (V d); let f:=Z 22 0 2 (W pPr) (V pRq); let g:=Z 0 0 2 (W e) (W f); let h:=Z 66 1 2 (W c) (W g); Z 54 3 9 (W h) (W pamd)
lemma pamf: Aug 3 4 6 0 12 0 6:= Z 6 0 0 (V pff) (V pff)
lemma pamg: Aug 11 12 22 11 117 0 52:= let a:=Z 25 0 0 (V puS) (V pta); let b:=Z 9 0 0 (W pnD) (V pQE); let c:=Z 0 0 0 (W b) (W pfo); let d:=Z 21 0 0 (W pRA) (V c); let e:=Z 32 3 0 (W pRC) (W d); let f:=Z 0 0 3 (W a) (W e); Z 52 3 8 (W f) pMv
lemma pamh: Aug 5 6 8 3 17 0 13:= Y 0 3 0 (U pqc) (U ppW)
lemma pami: Aug 11 11 12 11 47 53 0:= let a:=Z 11 0 0 (W poM) pOB; let b:=Z 17 0 0 (W pDS) (W pRL); let c:=Z 20 0 0 (W pOr) (W pOr); let d:=Z 12 0 0 (W b) (V c); let e:=Z 37 0 0 (W a) (V d); let f:=Z 2 1 1 (W pgK) pHd; let g:=Z 1 1 2 pHd f; let h:=Y 0 1 3 (U paaM) g; let i:=Z 15 2 2 (W pZR) (W pZR); let j:=Z 13 3 4 (W pamh) (V i); let k:=Z 24 4 7 (W h) (V j); Z 0 0 11 (W e) (U (W k))
lemma pamj: Aug 11 12 22 22 106 0 36:= Z 36 11 11 (W pami) (W pami)
lemma pamk: Aug 12 12 22 18 0 110 48:= Z 48 9 9 (W pamd) (W pamd)
lemma paml: Aug 12 22 24 36 0 96 92:= Z 92 18 18 (V pamk) (V pamk)
lemma pamm: Aug 12 24 44 60 0 201 72:= let a:=Z 109 12 12 (V pame) (V pame); Z 72 24 36 (V a) (V paml)
lemma pamn: Aug 12 22 23 29 0 100 99:= Z 99 11 18 (W pamg) (V pamk)
lemma pamo: Aug 12 22 23 40 0 84 88:= Z 88 22 18 (W pamj) (V pamk)
lemma pamp: Aug 12 46 88 253 0 264 0:= let a:=Z 0 0 5 (W palX) (U (W pake)); let b:=Z 19 1 0 (W pzB) pMq; let c:=Z 0 1 1 (W b) (W pakk); let d:=Z 18 0 0 (W pBi) (W ptw); let e:=Z 0 0 3 (W d) (W palY); let f:=Z 50 2 3 (W c) (W e); let g:=Z 45 5 5 (W a) f; let h:=Z 111 10 12 (W g) (V pame); let i:=Z 95 11 22 (W pamg) (W pamj); let j:=Z 66 22 33 (V h) (V i); let k:=Z 146 55 60 (V j) (V pamm); let l:=Z 71 29 29 (V pamn) (V pamn); let m:=Z 44 40 40 (V pamo) (V pamo); let n:=Z 118 58 80 (V l) (V m); Z 0 115 138 (V k) (V n)
lemma pamq: Aug 12 24 44 72 0 184 60:= Z 60 36 36 (V paml) (V paml)
lemma pamr: Aug 12 88 94 517 0 0 0:= let a:=Z 141 60 60 (V pamm) (V pamm); let b:=Z 112 72 72 (V pamq) (V pamq); let c:=Z 0 120 144 (V a) (V b); Z 0 253 264 (V pamp) (V c)
lemma pams: M 2 1 2 0 1 0 0 1 5 0 0:= Q (by decide)
lemma pamt: M 1 2 2 0 1 0 1 1 5 1 0:= P (by decide)
lemma pamu: M 1 2 2 0 1 0 1 1 6 1 0:= P (by decide)
lemma pamv: M 1 3 2 0 2 0 1 1 7 0 0:= P (by decide)
lemma pamw: M 2 1 2 0 1 0 0 1 8 0 0:= Q (by decide)
lemma pamx: M 1 2 2 0 1 0 1 1 8 1 0:= P (by decide)
lemma pamy: M 2 1 2 0 0 0 1 1 0 0 6:= Q (by decide)
lemma pamz: M 1 2 2 0 2 0 0 1 0 1 6:= P (by decide)
lemma pamA: M 2 1 3 0 0 0 1 1 0 0 8:= Q (by decide)
lemma pamB: M 2 2 1 0 1 0 1 1 0 1 8:= R (by decide)
lemma pamC: M 10 6 11 3 26 4 23 1 0 0 0:= let a:=I 1 0 0 pamt pamu; let b:=J 0 0 0 pams a; let c:=K 1 0 1 b (N 1 5 0 2 (V pe)); let d:=I 1 0 0 pamx pafy; let e:=J 0 0 0 pamw d; let f:=I 2 0 0 pamv e; let g:=K 3 0 0 f (N 1 7 0 2 (W pac)); let h:=I 3 1 0 c g; let i:=J 3 1 0 h (N 1 5 3 0 (U (V pLw))); let j:=I 7 0 1 pafd i; let k:=I 2 0 0 pafi (N 1 2 0 4 (U (W pfd))); let l:=J 0 0 0 k (N 1 0 3 4 (U (W pLH))); let m:=I 2 0 0 pamz (N 1 1 1 6 pb); let n:=J 0 0 0 pamy m; let o:=K 1 0 0 pamB pafn; let p:=J 0 0 0 pamA o; let q:=K 2 0 0 n p; let r:=I 5 0 0 q (N 1 2 0 6 (U pLP)); let s:=J 0 0 0 r (N 1 0 3 6 (U (V pUz))); let t:=K 13 0 0 l s; let u:=I 19 0 2 t (N 1 5 0 4 pRy); K 23 1 2 j u
lemma pamD: M 1 3 4 0 6 0 0 1 0 6 0:= P (by decide)
lemma pamE: M 3 3 3 0 3 0 4 1 0 9 0:= I 3 0 0 pSf (N 1 1 9 0 pgT)
lemma pamF: M 2 1 2 0 1 0 0 1 10 0 0:= Q (by decide)
lemma pamG: M 1 2 2 0 1 0 1 1 11 1 0:= P (by decide)
lemma pamH: M 2 3 2 0 2 0 2 1 10 0 0:= let a:=I 1 0 0 pafz pamG; J 0 0 0 pamF a
lemma pamI: M 1 3 2 0 2 0 1 1 12 0 0:= P (by decide)
lemma pamJ: M 2 1 2 0 1 0 0 1 13 0 0:= Q (by decide)
lemma pamK: M 1 2 2 0 1 0 1 1 14 1 0:= P (by decide)
lemma pamL: M 2 1 2 0 1 0 0 1 15 0 0:= Q (by decide)
lemma pamM: M 1 2 2 0 1 0 1 1 15 1 0:= P (by decide)
lemma pamN: M 1 2 2 0 1 0 1 1 16 1 0:= P (by decide)
lemma pamO: M 1 3 2 0 2 0 1 1 17 0 0:= P (by decide)
lemma pamP: M 10 6 5 0 13 0 30 1 10 0 0:= let a:=K 2 0 0 pamH (N 1 10 0 2 pfd); let b:=I 1 0 0 pafD pamK; let c:=J 0 0 0 pamJ b; let d:=I 2 0 0 pamI c; let e:=K 3 0 0 d (N 1 12 0 2 (U (V pfe))); let f:=I 8 0 0 a e; let g:=J 0 0 0 f (N 1 10 3 0 (U pUz)); let h:=I 1 0 0 pamM pamN; let i:=J 0 0 0 pamL h; let j:=K 2 0 0 i (N 1 15 0 2 pfd); let k:=I 2 0 0 pamO pSz; let l:=K 3 0 0 k (N 1 17 0 2 (U (V pfe))); let m:=I 8 0 0 j l; let n:=J 0 0 0 m (N 1 15 3 0 (U pUz)); I 13 0 0 g n
lemma pamQ: M 20 12 11 7 57 0 103 1 0 0 0:= let a:=I 6 0 0 pamD (N 1 1 6 0 phd); let b:=K 3 0 0 a (N 1 0 6 4 (U (W pat))); let c:=I 7 0 1 b (N 1 3 6 0 pxj); let d:=K 3 0 1 pamE (N 1 0 9 3 (U (W pu))); let e:=I 5 1 0 d (N 1 3 9 0 pMb); let f:=J 0 1 1 c e; let g:=I 10 2 2 f (N 1 5 6 0 (W pLD)); let h:=Z 21 0 0 (W palZ) pMt; let i:=K 20 4 0 g (N 1 0 6 5 (U (V h))); let j:=J 0 3 4 pamC i; let k:=K 30 0 0 pamP (N 1 10 0 5 (U (V pagP))); let l:=Z 30 0 0 (W paep) (V pagP); let m:=J 0 0 0 k (N 1 10 6 0 (U l)); I 57 7 0 j m
lemma pamR: M 2 1 3 0 0 0 1 1 0 0 13:= Q (by decide)
lemma pamS: M 2 2 1 0 1 0 1 1 0 1 13:= R (by decide)
lemma pamT: M 1 2 2 0 2 0 0 1 0 1 14:= P (by decide)
lemma pamU: M 2 1 2 0 0 0 1 1 0 0 16:= Q (by decide)
lemma pamV: M 2 1 3 0 0 0 1 1 0 0 18:= Q (by decide)
lemma pamW: M 2 2 1 0 1 0 1 1 0 1 18:= R (by decide)
lemma pamX: M 1 2 2 0 2 0 0 1 0 1 19:= P (by decide)
lemma pamY: M 2 1 2 0 0 0 1 1 0 0 21:= Q (by decide)
lemma pamZ: M 1 2 2 0 2 0 0 1 0 1 21:= P (by decide)
lemma pana: M 2 1 3 0 0 0 1 1 0 0 23:= Q (by decide)
lemma panb: M 2 2 1 0 1 0 1 1 0 1 23:= R (by decide)
lemma panc: M 1 2 2 0 2 0 0 1 0 1 24:= P (by decide)
lemma pand: M 5 6 10 2 24 2 11 1 0 0 16:= let a:=J 0 0 0 pamU pIj; let b:=I 2 0 0 pamX (N 1 1 1 19 pb); let c:=K 1 0 0 pamW b; let d:=J 0 0 0 pamV c; let e:=K 2 0 0 a d; let f:=I 4 0 1 e (N 1 2 0 16 (U pCA)); let g:=J 2 1 1 f (N 1 0 3 16 (U pJj)); let h:=I 2 0 0 pamZ (N 1 1 1 21 pb); let i:=J 0 0 0 pamY h; let j:=I 2 0 0 panc (N 1 1 1 24 pb); let k:=K 1 0 0 panb j; let l:=J 0 0 0 pana k; let m:=K 2 0 0 i l; let n:=I 5 0 0 m (N 1 2 0 21 (U pLP)); let o:=J 0 0 0 n (N 1 0 3 21 (U (V pUz))); K 11 2 0 g o
lemma pane: M 20 12 15 36 42 0 74 1 0 0 11:= let a:=I 2 0 0 pamT (N 1 1 1 14 pb); let b:=K 1 0 0 pamS a; let c:=J 0 0 0 pamR b; let d:=K 2 0 0 pafq c; let e:=I 4 0 1 d (N 1 2 0 11 (U pCA)); let f:=J 2 1 1 e (N 1 0 3 11 (U (V pEE))); let g:=I 10 2 1 f (N 1 5 0 11 (V pLJ)); let h:=J 0 3 3 g (N 1 0 6 11 (U (W pLL))); let i:=Z 9 2 2 (V pLK) (V pLK); let j:=I 20 2 4 pand (N 1 5 0 16 i); let k:=J 0 6 6 j (N 1 0 6 16 (U pLM)); let l:=K 36 6 12 h k; let m:=Z 0 6 6 (W pLM) (W pLM); let n:=Z 38 6 12 (W pMM) (V m); I 42 18 18 l (N 1 10 0 11 n)
lemma panf: M 3 2 1 0 0 0 3 1 20 0 0:= R (by decide)
lemma pang: M 3 1 2 0 1 0 0 1 20 1 1:= Q (by decide)
lemma panh: M 2 1 2 0 1 0 0 1 23 1 1:= Q (by decide)
lemma pani: M 3 2 1 0 0 0 3 1 25 0 0:= R (by decide)
lemma panj: M 3 1 2 0 1 0 0 1 25 1 1:= Q (by decide)
lemma pank: M 8 6 6 0 16 0 24 1 20 0 0:= let a:=J 0 0 0 (N 1 20 0 1 (U (V piY))) pang; let b:=K 3 0 0 panf a; let c:=J 0 0 0 b (N 1 20 2 0 (U pfc)); let d:=K 6 0 0 c (N 1 20 0 3 (U pfe)); let e:=J 0 0 0 d (N 1 20 3 0 (U pafI)); let f:=J 0 0 0 (N 1 23 0 1 (U pM)) panh; let g:=K 2 0 0 pgr f; let h:=J 0 0 0 g (N 1 23 2 0 (U pSh)); let i:=J 0 0 0 (N 1 25 0 1 (U (V piY))) panj; let j:=K 3 0 0 pani i; let k:=J 0 0 0 j (N 1 25 2 0 (U pfc)); let l:=I 1 0 0 h k; let m:=K 10 0 0 l (N 1 23 0 3 (U (V prv))); let n:=J 0 0 0 m (N 1 23 3 0 (U pagJ)); I 16 0 0 e n
lemma panl: M 3 2 1 0 0 0 3 1 28 0 0:= R (by decide)
lemma panm: M 3 1 2 0 1 0 0 1 28 1 1:= Q (by decide)
lemma pann: M 3 2 1 0 0 0 3 1 31 0 0:= R (by decide)
lemma pano: M 3 1 2 0 1 0 0 1 31 1 1:= Q (by decide)
lemma panp: Aug 6 6 6 0 0 18 18:= Z 18 0 0 (W pRv) (W pRv)
lemma panq: M 3 2 1 0 0 0 3 1 34 0 0:= R (by decide)
lemma panr: M 3 1 2 0 1 0 0 1 34 1 1:= Q (by decide)
lemma pans: M 3 2 1 0 0 0 3 1 37 0 0:= R (by decide)
lemma pant: M 3 1 2 0 1 0 0 1 37 1 1:= Q (by decide)
lemma panu: M 12 12 6 0 34 0 72 1 28 0 0:= let a:=J 0 0 0 (N 1 28 0 1 (U (V piY))) panm; let b:=K 3 0 0 panl a; let c:=J 0 0 0 b (N 1 28 2 0 (U pfc)); let d:=K 6 0 0 c (N 1 28 0 3 (U pfe)); let e:=J 0 0 0 d (N 1 28 3 0 (U pafI)); let f:=J 0 0 0 (N 1 31 0 1 (U (V piY))) pano; let g:=K 3 0 0 pann f; let h:=J 0 0 0 g (N 1 31 2 0 (U pfc)); let i:=K 6 0 0 h (N 1 31 0 3 (U pfe)); let j:=J 0 0 0 i (N 1 31 3 0 (U pafI)); let k:=I 16 0 0 e j; let l:=J 0 0 0 k (N 1 28 6 0 (U panp)); let m:=J 0 0 0 (N 1 34 0 1 (U (V piY))) panr; let n:=K 3 0 0 panq m; let o:=J 0 0 0 n (N 1 34 2 0 (U pfc)); let p:=K 6 0 0 o (N 1 34 0 3 (U pfe)); let q:=J 0 0 0 p (N 1 34 3 0 (U pafI)); let r:=J 0 0 0 (N 1 37 0 1 (U (V piY))) pant; let s:=K 3 0 0 pans r; let t:=J 0 0 0 s (N 1 37 2 0 (U pfc)); let u:=K 6 0 0 t (N 1 37 0 3 (U pfe)); let v:=J 0 0 0 u (N 1 37 3 0 (U pafI)); let w:=I 16 0 0 q v; let x:=J 0 0 0 w (N 1 34 6 0 (U panp)); I 34 0 0 l x
lemma panv: Aug 7 10 12 4 56 34 0:= Z 0 2 2 (W pSs) (W pSs)
lemma panw: Aug 10 12 13 7 64 0 53:= let a:=Z 0 0 3 (W palW) (W palY); Z 53 3 4 (W a) (W panv)
lemma panx: M 2 1 3 0 0 0 1 1 0 0 38:= Q (by decide)
lemma pany: M 2 2 1 0 1 0 1 1 0 1 38:= R (by decide)
lemma panz: M 1 2 2 0 2 0 0 1 0 1 39:= P (by decide)
lemma panA: M 2 1 2 0 0 0 1 1 0 0 41:= Q (by decide)
lemma panB: M 1 2 2 0 2 0 0 1 0 1 41:= P (by decide)
lemma panC: M 2 1 2 0 0 0 1 1 0 0 43:= Q (by decide)
lemma panD: M 2 1 3 0 0 0 1 1 0 0 45:= Q (by decide)
lemma panE: M 2 2 1 0 1 0 1 1 0 1 45:= R (by decide)
lemma panF: M 1 2 2 0 2 0 0 1 0 1 46:= P (by decide)
lemma panG: M 2 1 3 0 0 0 1 1 0 0 48:= Q (by decide)
lemma panH: M 2 2 1 0 1 0 1 1 0 1 48:= R (by decide)
lemma panI: M 1 2 2 0 2 0 0 1 0 1 49:= P (by decide)
lemma panJ: M 4 6 10 0 25 0 12 1 0 0 41:= let a:=I 2 0 0 panB (N 1 1 1 41 pb); let b:=J 0 0 0 panA a; let c:=J 0 0 0 panC pUO; let d:=K 2 0 0 b c; let e:=I 4 0 0 d (N 1 2 0 41 pqn); let f:=J 0 0 0 e (N 1 0 3 41 (U pnA)); let g:=I 2 0 0 panF (N 1 1 1 46 pb); let h:=K 1 0 0 panE g; let i:=J 0 0 0 panD h; let j:=I 3 0 0 i (N 1 2 0 45 pgT); let k:=I 2 0 0 panI (N 1 1 1 49 pb); let l:=K 1 0 0 panH k; let m:=J 0 0 0 panG l; let n:=I 3 0 0 m (N 1 2 0 48 pgT); let o:=K 6 0 0 j n; let p:=J 0 0 0 o (N 1 0 3 45 (U pQE)); K 12 0 0 f p
lemma panK: Aug 6 6 10 5 0 20 14:= let a:=Z 16 1 2 (W pcX) (W pZR); Z 14 2 3 (W pZR) a
lemma panL: Aug 10 12 15 13 67 0 45:= let a:=Z 13 1 0 (W puG) (V pQC); let b:=Z 29 1 1 (W pQS) (V a); let c:=Z 0 2 7 (W b) (U (W padX)); Z 45 4 9 (W padt) (V c)
lemma panM: M 20 12 15 26 54 0 88 1 0 0 36:= let a:=I 2 0 0 panz (N 1 1 1 39 pb); let b:=K 1 0 0 pany a; let c:=J 0 0 0 panx b; let d:=K 2 0 0 pUG c; let e:=I 4 0 1 d (N 1 2 0 36 (U pCA)); let f:=J 2 1 1 e (N 1 0 3 36 (U (V pJj))); let g:=I 8 2 2 f (N 1 5 0 36 (V pLD)); let h:=Z 7 2 2 (W pJk) (W pJk); let i:=J 0 4 4 g (N 1 0 6 36 (U (W h))); let j:=I 20 0 5 panJ (N 1 4 0 41 (U panK)); let k:=J 0 5 0 j (N 1 0 6 41 (U (V palX))); let l:=K 43 8 5 i k; I 54 13 13 l (N 1 10 0 36 panL)
lemma panN: M 40 12 25 84 50 0 146 1 0 0 26:= let a:=K 2 0 0 pTi pTm; let b:=I 4 0 1 a (N 1 2 0 26 (U pCA)); let c:=J 2 1 1 b (N 1 0 3 26 (U pJj)); let d:=K 2 0 0 pTp pTt; let e:=I 5 0 0 d (N 1 2 0 31 (U pLP)); let f:=J 0 0 0 e (N 1 0 3 31 (U (V pUz))); let g:=K 11 2 0 c f; let h:=I 22 2 2 g (N 1 5 0 26 padu); let i:=Z 24 2 2 (W pLX) (W pLX); let j:=J 0 4 4 h (N 1 0 6 26 (U i)); let k:=I 38 8 8 j (N 1 10 0 26 (V padx)); let l:=K 72 16 26 k panM; let m:=Z 38 8 8 (W padx) (W padx); let n:=Z 54 13 13 (W panL) (W panL); let o:=Z 74 16 26 (W m) (V n); I 50 42 42 l (N 1 20 0 26 (U o))
lemma panO: M 2 1 2 0 1 0 0 1 40 0 0:= Q (by decide)
lemma panP: M 1 2 2 0 1 0 1 1 40 1 0:= P (by decide)
lemma panQ: M 1 2 2 0 1 0 1 1 41 1 0:= P (by decide)
lemma panR: M 1 3 2 0 2 0 1 1 42 0 0:= P (by decide)
lemma panS: M 2 1 2 0 1 0 0 1 45 0 0:= Q (by decide)
lemma panT: M 1 2 2 0 1 0 1 1 45 1 0:= P (by decide)
lemma panU: M 1 3 2 0 2 0 1 1 47 0 0:= P (by decide)
lemma panV: M 2 1 2 0 1 0 0 1 48 0 0:= Q (by decide)
lemma panW: M 1 2 2 0 1 0 1 1 48 1 0:= P (by decide)
lemma panX: M 1 2 2 0 1 0 1 1 49 1 0:= P (by decide)
lemma panY: M 10 6 10 2 24 2 28 1 40 0 0:= let a:=I 1 0 0 panP panQ; let b:=J 0 0 0 panO a; let c:=K 2 0 0 b (N 1 40 0 2 pfd); let d:=I 2 0 0 panR pTP; let e:=K 3 0 0 d (N 1 42 0 2 (U (V pfe))); let f:=I 8 0 0 c e; let g:=J 0 0 0 f (N 1 40 3 0 (U pUz)); let h:=K 14 0 1 g (N 1 40 0 5 (V pLJ)); let i:=I 1 0 0 panT pTS; let j:=J 0 0 0 panS i; let k:=K 2 0 0 j (N 1 45 0 2 pfd); let l:=I 1 0 0 panW panX; let m:=J 0 0 0 panV l; let n:=I 2 0 0 panU m; let o:=K 3 0 0 n (N 1 47 0 2 (U (V pfe))); let p:=I 8 0 0 k o; let q:=J 0 0 0 p (N 1 45 3 0 (U pUz)); let r:=K 14 0 1 q (N 1 45 0 5 (V pLJ)); I 24 1 1 h r
lemma panZ: M 2 1 2 0 1 0 0 1 50 0 0:= Q (by decide)
lemma paoa: M 1 2 2 0 1 0 1 1 50 1 0:= P (by decide)
lemma paob: M 1 2 2 0 1 0 1 1 51 1 0:= P (by decide)
lemma paoc: M 1 3 2 0 2 0 1 1 52 0 0:= P (by decide)
lemma paod: M 2 1 2 0 1 0 0 1 53 0 0:= Q (by decide)
lemma paoe: M 2 1 2 0 1 0 0 1 55 0 0:= Q (by decide)
lemma paof: M 1 2 2 0 1 0 1 1 56 1 0:= P (by decide)
lemma paog: M 1 3 2 0 2 0 1 1 57 0 0:= P (by decide)
lemma paoh: M 2 1 2 0 1 0 0 1 58 0 0:= Q (by decide)
lemma paoi: M 1 2 2 0 1 0 1 1 58 1 0:= P (by decide)
lemma paoj: M 1 2 2 0 1 0 1 1 59 1 0:= P (by decide)
lemma paok: M 10 6 10 2 24 2 28 1 50 0 0:= let a:=I 1 0 0 paoa paob; let b:=J 0 0 0 panZ a; let c:=K 2 0 0 b (N 1 50 0 2 pfd); let d:=I 1 0 0 pUc pUe; let e:=J 0 0 0 paod d; let f:=I 2 0 0 paoc e; let g:=K 3 0 0 f (N 1 52 0 2 (U (V pfe))); let h:=I 8 0 0 c g; let i:=J 0 0 0 h (N 1 50 3 0 (U pUz)); let j:=K 14 0 1 i (N 1 50 0 5 (V pLJ)); let k:=I 1 0 0 pUf paof; let l:=J 0 0 0 paoe k; let m:=K 2 0 0 l (N 1 55 0 2 pfd); let n:=I 1 0 0 paoi paoj; let o:=J 0 0 0 paoh n; let p:=I 2 0 0 paog o; let q:=K 3 0 0 p (N 1 57 0 2 (U (V pfe))); let r:=I 8 0 0 m q; let s:=J 0 0 0 r (N 1 55 3 0 (U pUz)); let t:=K 14 0 1 s (N 1 55 0 5 (V pLJ)); I 24 1 1 j t
lemma paol: M 2 2 1 0 0 0 2 1 60 0 0:= R (by decide)
lemma paom: M 2 1 2 0 1 0 0 1 60 1 1:= Q (by decide)
lemma paon: M 3 2 1 0 0 0 3 1 62 0 0:= R (by decide)
lemma paoo: M 3 1 2 0 1 0 0 1 62 1 1:= Q (by decide)
lemma paop: M 2 2 1 0 0 0 2 1 65 0 0:= R (by decide)
lemma paoq: M 2 1 2 0 1 0 0 1 65 1 1:= Q (by decide)
lemma paor: M 3 2 1 0 0 0 3 1 67 0 0:= R (by decide)
lemma paos: M 3 1 2 0 1 0 0 1 67 1 1:= Q (by decide)
lemma paot: M 10 6 6 0 16 0 30 1 60 0 0:= let a:=J 0 0 0 (N 1 60 0 1 (U pM)) paom; let b:=K 2 0 0 paol a; let c:=J 0 0 0 b (N 1 60 2 0 (U pSh)); let d:=J 0 0 0 (N 1 62 0 1 (U (V piY))) paoo; let e:=K 3 0 0 paon d; let f:=J 0 0 0 e (N 1 62 2 0 (U pfc)); let g:=I 1 0 0 c f; let h:=K 10 0 0 g (N 1 60 0 3 (U (V prv))); let i:=J 0 0 0 h (N 1 60 3 0 (U pagJ)); let j:=J 0 0 0 (N 1 65 0 1 (U pM)) paoq; let k:=K 2 0 0 paop j; let l:=J 0 0 0 k (N 1 65 2 0 (U pSh)); let m:=J 0 0 0 (N 1 67 0 1 (U (V piY))) paos; let n:=K 3 0 0 paor m; let o:=J 0 0 0 n (N 1 67 2 0 (U pfc)); let p:=I 1 0 0 l o; let q:=K 10 0 0 p (N 1 65 0 3 (U (V prv))); let r:=J 0 0 0 q (N 1 65 3 0 (U pagJ)); I 16 0 0 i r
lemma paou: M 2 2 1 0 0 0 2 1 70 0 0:= R (by decide)
lemma paov: M 2 1 2 0 1 0 0 1 70 1 1:= Q (by decide)
lemma paow: M 3 2 1 0 0 0 3 1 72 0 0:= R (by decide)
lemma paox: M 3 1 2 0 1 0 0 1 72 1 1:= Q (by decide)
lemma paoy: M 3 2 1 0 0 0 3 1 75 0 0:= R (by decide)
lemma paoz: M 3 1 2 0 1 0 0 1 75 1 1:= Q (by decide)
lemma paoA: M 3 2 1 0 0 0 3 1 78 0 0:= R (by decide)
lemma paoB: M 3 1 2 0 1 0 0 1 78 1 1:= Q (by decide)
lemma paoC: M 11 6 6 0 16 0 33 1 70 0 0:= let a:=J 0 0 0 (N 1 70 0 1 (U pM)) paov; let b:=K 2 0 0 paou a; let c:=J 0 0 0 b (N 1 70 2 0 (U pSh)); let d:=J 0 0 0 (N 1 72 0 1 (U (V piY))) paox; let e:=K 3 0 0 paow d; let f:=J 0 0 0 e (N 1 72 2 0 (U pfc)); let g:=I 1 0 0 c f; let h:=K 10 0 0 g (N 1 70 0 3 (U (V prv))); let i:=J 0 0 0 h (N 1 70 3 0 (U pagJ)); let j:=J 0 0 0 (N 1 75 0 1 (U (V piY))) paoz; let k:=K 3 0 0 paoy j; let l:=J 0 0 0 k (N 1 75 2 0 (U pfc)); let m:=K 6 0 0 l (N 1 75 0 3 (U pfe)); let n:=J 0 0 0 m (N 1 75 3 0 (U pafI)); let o:=J 0 0 0 (N 1 78 0 1 (U (V piY))) paoB; let p:=K 3 0 0 paoA o; let q:=J 0 0 0 p (N 1 78 2 0 (U pfc)); let r:=K 6 0 0 q (N 1 78 0 3 (U pfe)); let s:=J 0 0 0 r (N 1 78 3 0 (U pafI)); let t:=I 16 0 0 n s; I 16 0 0 i t
lemma paoD: Aug 6 6 11 0 0 33 18:= Z 18 0 0 (W pagO) panp
lemma paoE: Aug 7 10 12 5 55 32 0:= let a:=Z 3 0 0 pyO pwg; let b:=Z 2 1 1 pHd pSg; let c:=Y 1 0 2 (U a) b; let d:=Y 30 2 0 (U c) (U palV); let e:=Z 17 3 0 (W padn) (V pRw); Z 0 2 3 (W d) (W e)
lemma paoF: Aug 12 13 21 21 0 105 47:= let a:=Z 12 0 3 (W pMf) (V pMU); let b:=Z 0 2 3 (W pLV) (W a); let c:=Z 50 5 5 (W b) (W paoE); let d:=Z 0 0 0 (W paoD) (W paoD); let e:=Z 16 0 2 (W palB) (W pabs); let f:=Z 15 0 3 (W pMx) (W palb); let g:=Z 9 2 3 (W e) (V f); let h:=Z 6 2 4 (W pxl) (W pBz); let i:=Z 18 0 0 (W pBg) (W padM); let j:=Z 12 6 0 (W h) (V i); let k:=Z 0 5 6 (W g) (W j); let l:=Z 55 0 11 (W d) (W k); Z 47 10 11 (W c) (W l)
lemma paoG: M 41 12 25 46 92 0 198 1 40 0 0:= let a:=J 0 2 2 panY (N 1 40 6 0 (U pajH)); let b:=J 0 2 2 paok (N 1 50 6 0 (U pajH)); let c:=I 47 4 4 a b; let d:=Z 53 3 4 (W pacT) (W pTu); let e:=Z 48 3 7 (W pakc) (V pQZ); let f:=Z 66 7 10 (W d) (W e); let g:=K 93 8 17 c (N 1 40 0 10 (U (V f))); let h:=K 30 0 0 paot (N 1 60 0 6 (U (V pagP))); let i:=Z 30 0 0 (V pagP) (V pagP); let j:=J 0 0 0 h (N 1 60 6 0 (U i)); let k:=K 33 0 0 paoC (N 1 70 0 6 (U (V paoD))); let l:=Z 33 0 0 (V paoD) (V paoD); let m:=J 0 0 0 k (N 1 70 6 0 (U l)); let n:=I 70 0 0 j m; let o:=K 105 0 21 n (N 1 60 0 12 (U (V paoF))); I 92 25 21 g o
lemma paoH: Aug 10 12 13 9 60 0 51:= let a:=Z 0 2 2 (W pZT) (W pZT); Z 51 4 5 (W a) (W paoE)
lemma paoI: Aug 12 13 20 18 0 102 51:= Z 51 9 9 (W paoH) (W paoH)
lemma paoJ: Aug 6 8 11 3 3 29 19:= Z 19 1 2 (W pPe) (V padp)
lemma paoK: Aug 6 7 10 4 4 26 13:= Z 13 2 2 (W pQw) (W pQw)
lemma paoL: Aug 6 6 11 5 5 27 9:= Z 9 2 3 (W pJl) (V pMj)
lemma paoM: M 41 12 51 125 151 0 119 1 40 0 0:= let a:=Z 84 18 18 (V paoI) (V paoI); let b:=Z 56 2 2 (W pakl) (W paim); let c:=Z 0 3 3 (W paoJ) (W paoJ); let d:=Z 57 1 6 (W pama) (W c); let e:=Z 63 4 7 (W b) (W d); let f:=Z 0 4 4 (W paoK) (W paoK); let g:=Z 46 6 8 (W palD) (W f); let h:=Z 0 5 5 (W paoL) (W paoL); let i:=Z 46 10 8 (W h) (W pamc); let j:=Z 32 14 18 (W g) (W i); let k:=Z 81 11 32 (V e) (V j); let l:=Z 59 36 43 (V a) (V k); K 119 46 79 paoG (N 1 40 0 25 (U (V l)))
lemma paoN: M 2 1 2 0 0 0 1 1 0 0 51:= Q (by decide)
lemma paoO: M 1 2 2 0 2 0 0 1 0 1 51:= P (by decide)
lemma paoP: M 2 1 2 0 0 0 1 1 0 0 53:= Q (by decide)
lemma paoQ: M 1 2 2 0 2 0 0 1 0 1 53:= P (by decide)
lemma paoR: M 2 1 3 0 0 0 1 1 0 0 55:= Q (by decide)
lemma paoS: M 2 2 1 0 1 0 1 1 0 1 55:= R (by decide)
lemma paoT: M 2 1 3 0 0 0 1 1 0 0 58:= Q (by decide)
lemma paoU: M 2 2 1 0 1 0 1 1 0 1 58:= R (by decide)
lemma paoV: M 1 2 2 0 2 0 0 1 0 1 59:= P (by decide)
lemma paoW: M 4 6 10 0 25 0 12 1 0 0 51:= let a:=I 2 0 0 paoO (N 1 1 1 51 pb); let b:=J 0 0 0 paoN a; let c:=I 2 0 0 paoQ (N 1 1 1 53 pb); let d:=J 0 0 0 paoP c; let e:=K 2 0 0 b d; let f:=I 4 0 0 e (N 1 2 0 51 pqn); let g:=J 0 0 0 f (N 1 0 3 51 (U pnA)); let h:=K 1 0 0 paoS pVj; let i:=J 0 0 0 paoR h; let j:=I 3 0 0 i (N 1 2 0 55 pgT); let k:=I 2 0 0 paoV (N 1 1 1 59 pb); let l:=K 1 0 0 paoU k; let m:=J 0 0 0 paoT l; let n:=I 3 0 0 m (N 1 2 0 58 pgT); let o:=K 6 0 0 j n; let p:=J 0 0 0 o (N 1 0 3 55 (U pQE)); K 12 0 0 g p
lemma paoX: M 2 1 3 0 0 0 1 1 0 0 61:= Q (by decide)
lemma paoY: M 2 2 1 0 1 0 1 1 0 1 61:= R (by decide)
lemma paoZ: M 1 2 2 0 2 0 0 1 0 1 62:= P (by decide)
lemma papa: M 2 1 3 0 0 0 1 1 0 0 64:= Q (by decide)
lemma papb: M 2 2 1 0 1 0 1 1 0 1 64:= R (by decide)
lemma papc: M 1 2 2 0 2 0 0 1 0 1 65:= P (by decide)
lemma papd: M 2 1 3 0 0 0 1 1 0 0 67:= Q (by decide)
lemma pape: M 2 2 1 0 1 0 1 1 0 1 67:= R (by decide)
lemma papf: M 2 1 3 0 0 0 1 1 0 0 70:= Q (by decide)
lemma papg: M 2 2 1 0 1 0 1 1 0 1 70:= R (by decide)
lemma paph: M 1 2 2 0 2 0 0 1 0 1 71:= P (by decide)
lemma papi: M 10 6 12 3 30 3 25 1 0 0 61:= let a:=I 2 0 0 paoZ (N 1 1 1 62 pb); let b:=K 1 0 0 paoY a; let c:=J 0 0 0 paoX b; let d:=I 3 0 0 c (N 1 2 0 61 pgT); let e:=I 2 0 0 papc (N 1 1 1 65 pb); let f:=K 1 0 0 papb e; let g:=J 0 0 0 papa f; let h:=I 3 0 0 g (N 1 2 0 64 pgT); let i:=K 6 0 0 d h; let j:=J 0 0 0 i (N 1 0 3 61 (U pQE)); let k:=I 12 0 3 j (N 1 4 0 61 (U pIV)); let l:=K 1 0 0 pape pVx; let m:=J 0 0 0 papd l; let n:=I 3 0 0 m (N 1 2 0 67 (U pfe)); let o:=I 2 0 0 paph (N 1 1 1 71 pb); let p:=K 1 0 0 papg o; let q:=J 0 0 0 papf p; let r:=I 3 0 0 q (N 1 2 0 70 (U pfe)); let s:=K 8 0 0 n r; let t:=J 0 0 0 s (N 1 0 3 67 (U pagJ)); let u:=I 18 0 0 t (N 1 5 0 67 pagO); K 25 3 0 k u
lemma papj: Aug 6 10 12 3 3 30 27:= Z 27 1 2 (V pakk) (V pZT)
lemma papk: Aug 6 10 11 2 2 29 28:= Z 28 1 1 (W pQV) (V pakk)
lemma papl: Aug 10 11 12 4 58 56 0:= Z 0 2 2 (W papk) (W papk)
lemma papm: Aug 6 6 6 0 3 15 18:= Z 18 0 0 (W pBg) (W pMx)
lemma papn: Aug 6 6 6 3 0 13 15:= Z 15 0 3 (W pRv) (W pMT)
lemma papo: Aug 10 11 12 5 56 55 0:= let a:=Z 15 0 0 (W pNk) (V papm); let b:=Z 30 0 0 (W paep) (V a); let c:=Z 11 2 3 (W pada) (V papn); let d:=Z 25 0 5 (W paep) (V c); Z 0 0 5 (W b) (W d)
lemma papp: Aug 11 12 20 10 110 0 51:= Z 51 5 5 (W papo) (W papo)
lemma papq: Aug 12 20 22 18 0 105 102:= let a:=Z 54 4 4 (W papl) (W papl); Z 102 8 10 (W a) (W papp)
lemma papr: M 2 1 2 0 0 0 1 1 0 0 73:= Q (by decide)
lemma paps: M 1 2 2 0 2 0 0 1 0 1 73:= P (by decide)
lemma papt: M 2 1 2 0 0 0 1 1 0 0 75:= Q (by decide)
lemma papu: M 1 2 2 0 2 0 0 1 0 1 75:= P (by decide)
lemma papv: M 2 1 3 0 0 0 1 1 0 0 77:= Q (by decide)
lemma papw: M 2 2 1 0 1 0 1 1 0 1 77:= R (by decide)
lemma papx: M 2 1 3 0 0 0 1 1 0 0 80:= Q (by decide)
lemma papy: M 2 2 1 0 1 0 1 1 0 1 80:= R (by decide)
lemma papz: M 1 2 2 0 2 0 0 1 0 1 81:= P (by decide)
lemma papA: M 4 6 10 0 25 0 12 1 0 0 73:= let a:=I 2 0 0 paps (N 1 1 1 73 pb); let b:=J 0 0 0 papr a; let c:=I 2 0 0 papu (N 1 1 1 75 pb); let d:=J 0 0 0 papt c; let e:=K 2 0 0 b d; let f:=I 4 0 0 e (N 1 2 0 73 pqn); let g:=J 0 0 0 f (N 1 0 3 73 (U pnA)); let h:=K 1 0 0 papw pXI; let i:=J 0 0 0 papv h; let j:=I 3 0 0 i (N 1 2 0 77 pgT); let k:=I 2 0 0 papz (N 1 1 1 81 pb); let l:=K 1 0 0 papy k; let m:=J 0 0 0 papx l; let n:=I 3 0 0 m (N 1 2 0 80 pgT); let o:=K 6 0 0 j n; let p:=J 0 0 0 o (N 1 0 3 77 (U pQE)); K 12 0 0 g p
lemma papB: M 2 1 3 0 0 0 1 1 0 0 83:= Q (by decide)
lemma papC: M 2 2 1 0 1 0 1 1 0 1 83:= R (by decide)
lemma papD: M 1 2 2 0 2 0 0 1 0 1 84:= P (by decide)
lemma papE: M 2 1 3 0 0 0 1 1 0 0 86:= Q (by decide)
lemma papF: M 2 2 1 0 1 0 1 1 0 1 86:= R (by decide)
lemma papG: M 1 2 2 0 2 0 0 1 0 1 87:= P (by decide)
lemma papH: M 2 1 3 0 0 0 1 1 0 0 89:= Q (by decide)
lemma papI: M 2 2 1 0 1 0 1 1 0 1 89:= R (by decide)
lemma papJ: M 2 1 3 0 0 0 1 1 0 0 92:= Q (by decide)
lemma papK: M 2 2 1 0 1 0 1 1 0 1 92:= R (by decide)
lemma papL: M 1 2 2 0 2 0 0 1 0 1 93:= P (by decide)
lemma papM: M 10 6 12 3 30 3 25 1 0 0 83:= let a:=I 2 0 0 papD (N 1 1 1 84 pb); let b:=K 1 0 0 papC a; let c:=J 0 0 0 papB b; let d:=I 3 0 0 c (N 1 2 0 83 pgT); let e:=I 2 0 0 papG (N 1 1 1 87 pb); let f:=K 1 0 0 papF e; let g:=J 0 0 0 papE f; let h:=I 3 0 0 g (N 1 2 0 86 pgT); let i:=K 6 0 0 d h; let j:=J 0 0 0 i (N 1 0 3 83 (U pQE)); let k:=I 12 0 3 j (N 1 4 0 83 (U pIV)); let l:=K 1 0 0 papI pYi; let m:=J 0 0 0 papH l; let n:=I 3 0 0 m (N 1 2 0 89 (U pfe)); let o:=I 2 0 0 papL (N 1 1 1 93 pb); let p:=K 1 0 0 papK o; let q:=J 0 0 0 papJ p; let r:=I 3 0 0 q (N 1 2 0 92 (U pfe)); let s:=K 8 0 0 n r; let t:=J 0 0 0 s (N 1 0 3 89 (U pagJ)); let u:=I 18 0 0 t (N 1 5 0 89 pagO); K 25 3 0 k u
lemma papN: Aug 12 20 22 20 0 102 100:= Z 100 10 10 (W papp) (W papp)
lemma papO: M 40 12 44 98 147 0 135 1 0 0 51:= let a:=I 20 0 5 paoW (N 1 4 0 51 (U panK)); let b:=J 0 5 0 a (N 1 0 6 51 (U (V palX))); let c:=Z 0 3 3 (U (W paex)) (W paex); let d:=I 46 5 6 b (N 1 10 0 51 (V c)); let e:=J 0 3 3 papi (N 1 0 6 61 (U papj)); let f:=I 48 6 12 e (N 1 10 0 61 pMi); let g:=K 84 11 18 d f; let h:=I 76 29 18 g (N 1 20 0 51 (U papq)); let i:=Z 12 0 6 (W pBi) (W phB); let j:=I 19 0 6 papA (N 1 4 0 73 (U i)); let k:=J 0 6 1 j (N 1 0 6 73 (U (V pQU))); let l:=I 43 7 6 k (N 1 10 0 73 (V paey)); let m:=J 0 3 3 papM (N 1 0 6 83 (U papj)); let n:=I 48 6 12 m (N 1 10 0 83 pMi); let o:=K 82 13 18 l n; let p:=I 71 31 20 o (N 1 20 0 73 (U papN)); K 135 47 51 h p
lemma papP: Aug 11 11 12 11 50 50 0:= let a:=Z 4 0 0 (V pIR) (V pIR); let b:=Z 4 0 0 (V pDS) a; let c:=Z 5 0 0 (W pakH) (W pov); let d:=Z 15 0 0 (W pPd) (V c); let e:=Z 20 0 0 (W pOr) pMq; let f:=Z 21 0 0 (W d) (V e); let g:=Z 35 0 0 (W b) (V f); let h:=Z 0 0 3 (W pou) (W pLY); let i:=Z 3 0 3 (W pagh) (W pkf); let j:=Z 0 3 3 (V h) i; let k:=Z 18 1 1 (W pzB) (W pzB); let l:=Z 15 3 2 (W pamh) (V k); let m:=Z 25 6 5 (W j) (V l); Z 0 0 11 (W g) (U (W m))
lemma papQ: Aug 11 12 21 16 105 0 45:= Z 45 5 11 (W papo) (V papP)
lemma papR: Aug 12 41 44 100 0 145 141:= let a:=Z 12 1 0 (W pLJ) ptw; let b:=Z 14 1 0 (W palN) (V papm); let c:=Z 31 1 1 (W a) (V b); let d:=Z 9 1 3 (W pLJ) pQW; let e:=Z 12 1 3 (W pLR) (V papn); let f:=Z 25 4 4 (W d) (V e); let g:=Z 0 2 8 (W c) (U (W f)); let h:=Z 48 4 10 (W papl) (V g); let i:=Z 91 14 16 (W h) (W papQ); let j:=Z 75 18 30 (V papq) (V i); let k:=Z 89 16 16 (W papQ) (W papQ); let l:=Z 70 20 32 (V papN) (V k); Z 141 48 52 (V j) (V l)
lemma papS: M 81 12 95 474 47 0 0 1 0 0 0:= let a:=K 67 7 36 pamQ pane; let b:=J 0 0 0 pank (N 1 20 6 0 (U (V pahe))); let c:=K 44 0 4 b (N 1 20 0 6 (W pade)); let d:=Z 31 3 3 (W padc) (W padc); let e:=K 66 0 6 panu (N 1 28 0 6 (U (W d))); let f:=I 61 4 6 c e; let g:=Z 57 7 7 (W panw) (W panw); let h:=K 96 10 14 f (N 1 20 0 13 (U (V g))); let i:=I 75 43 24 a h; let j:=K 79 67 84 i panN; let k:=I 0 151 125 j paoM; let l:=I 47 98 100 papO (N 1 40 0 51 (U papR)); K 0 276 198 k l
lemma papT: M 2 2 1 0 0 0 2 0 2 0 1:= R (by decide)
lemma papU: M 2 2 1 0 0 0 2 0 4 0 0:= R (by decide)
lemma papV: M 2 2 1 0 0 0 2 0 4 0 1:= R (by decide)
lemma papW: M 8 6 11 5 19 4 20 0 0 0 0:= let a:=K 2 0 0 phJ papT; let b:=I 0 0 0 phH a; let c:=J 1 0 0 b (N 0 0 2 0 (U (W peP))); let d:=K 12 0 0 c (N 0 0 0 2 (W pIl)); let e:=K 2 0 0 papU papV; let f:=I 0 0 0 e pxI; let g:=K 3 0 1 f (N 0 4 0 2 (U (V phR))); let h:=Z 9 0 0 (W phL) phM; let i:=J 0 1 0 g (N 0 4 2 0 (U h)); let j:=I 10 0 1 d i; let k:=Z 11 1 1 (W pzI) (V pzA); let l:=Z 9 2 2 (W k) (W pyW); K 20 1 4 j (N 0 0 0 5 (U (V l)))
lemma papX: Aug 8 12 12 6 60 0 41:= Z 41 3 3 (W pYG) (W pYG)
lemma papY: Aug 8 12 24 12 120 0 35:= Z 35 6 6 papX papX
lemma papZ: Aug 12 89 95 523 0 0 0:= let a:=Z 18 2 2 (W pPn) (V padp); let b:=J 0 5 4 papW (N 0 0 6 0 (U a)); let c:=Z 5 0 0 (V poT) (V poK); let d:=Z 0 0 0 (V phd) (V phd); let e:=Z 5 0 1 (V d) (V pgH); let f:=Z 0 0 1 (V c) (V e); let g:=Z 45 1 1 (W f) (V pQd); let h:=K 36 9 2 b (N 0 0 0 11 g); let i:=K 24 11 12 h (N 0 0 0 23 papY); let j:=Z 23 12 12 papY papY; let k:=K 0 23 24 i (N 0 0 0 47 j); (U (combine (by decide) papS k))
lemma paqa: Aug 6 6 9 7 8 9 10:= let a:=Z 7 1 2 (W pKO) (W pIy); Z 10 4 3 (U (W pCx)) (W a)
lemma paqb: Aug 3 5 6 2 7 7 2:= Z 2 1 1 (V pakA) (W pCA)
lemma paqc: Aug 5 6 6 5 12 4 4:= Z 4 2 3 (W paqb) (W pakF)
lemma paqd: Aug 5 6 6 3 15 4 6:= let a:=Z 3 0 0 (V pgy) (W pou); Z 6 0 3 (W a) (W pjV)
lemma paqe: Aug 5 6 6 3 14 5 6:= let a:=Z 1 1 1 (V pKN) (W pyh); Z 6 1 2 (W palq) (W a)
lemma paqf: Aug 6 6 11 9 10 10 8:= let a:=Z 11 2 4 (W psO) (W pakq); Z 8 3 6 (W paqe) (U a)
lemma paqg: Aug 1 2 2 0 2 1 1:= matrix_leaf (by decide)
lemma paqh: Aug 2 3 3 1 4 1 1:= let a:=Z 1 0 1 (W paqg) (W pc); let b:=Z 1 0 1 (W pb) a; Z 1 0 1 (W pT) (W b)
lemma paqi: Aug 1 3 3 0 5 1 1:= matrix_leaf (by decide)
lemma paqj: Aug 5 6 6 5 13 4 4:= let a:=Z 4 0 1 (W paqi) (W paqh); let b:=Z 3 1 1 (W paqh) a; let c:=Z 2 1 2 (V pCA) (V b); Z 4 2 3 (W paqb) (W c)
lemma paqk: Aug 12 12 20 69 0 0 0:= let a:=Z 4 2 3 (W paqb) (W pjV); let b:=Z 10 3 5 (W palb) (U (W a)); let c:=Z 0 7 8 (W paqa) (V b); let d:=Z 8 4 5 (W pakq) (W paqc); let e:=Z 0 7 9 (V paqa) (V d); let f:=Z 0 15 16 (W c) (W e); let g:=Z 9 3 6 (W paqd) piz; let h:=Z 10 3 3 (U (W pfP)) (W pfP); let i:=Z 6 4 6 (W paao) h; let j:=Z 0 9 10 (V g) (W i); let k:=Z 2 0 1 (V pdE) (V pxU); let l:=Z 1 0 1 (V pcI) (W pyL); let m:=Z 3 1 1 (W k) (W l); let n:=Z 13 2 3 (W m) (W pkj); let o:=Z 8 5 5 (W paqj) n; let p:=Z 0 9 10 (V paqf) (V o); let q:=Z 0 19 19 (W j) (W p); Z 0 31 38 (W f) (W q)
lemma paql: Aug 3 5 6 1 7 9 2:= Z 2 0 1 (V pgy) (W pyh)
lemma paqm: Aug 3 4 5 3 4 2 2:= Z 2 1 2 (W pn) (V plH)
lemma paqn: Aug 5 6 7 7 13 2 3:= let a:=Z 1 3 3 (W paqm) (W paqm); Z 3 1 6 (W pUX) (W a)
lemma paqo: Aug 10 12 13 36 39 0 0:= let a:=Z 9 3 5 (W paqe) (W paqc); let b:=Z 5 2 2 (W paqb) (W paqb); let c:=Z 9 4 5 (W b) (W paqj); let d:=Z 0 8 9 (W a) (W c); let e:=Z 6 2 2 (W pIy) (W pKP); let f:=Z 5 0 1 (W pKX) (V pKJ); let g:=Z 3 1 2 (W f) (W pjU); let h:=Z 3 2 3 (W pakE) (W g); let i:=Z 11 4 5 (W e) (W h); let j:=Z 5 1 1 (W pOS) (W pOS); let k:=Z 5 1 2 (W paql) (W j); let l:=Z 10 3 7 (W k) (W paqn); let m:=Z 0 9 10 (W i) (W l); Z 0 17 19 (W d) (W m)
lemma paqp: Aug 3 3 6 1 5 8 1:= Z 1 0 1 (W pdE) (W pye)
lemma paqq: Aug 11 12 13 39 36 0 0:= let a:=Z 5 0 1 (W pdF) (W paqp); let b:=Z 2 1 3 (W paqp) (W pkf); let c:=Z 12 1 4 (W a) (U (W b)); let d:=Z 7 5 5 (W paqc) c; let e:=Z 0 9 10 (V paqf) (W d); let f:=Z 7 1 2 (W pUX) (W pKP); let g:=Z 2 0 0 (V pcI) (W pdE); let h:=Z 10 0 0 (V prI) (V g); let i:=Z 4 1 0 (W pn) pgd; let j:=Z 9 1 2 (W i) (W pCt); let k:=Z 3 0 3 (W h) (W j); let l:=Z 16 3 3 (W f) (V k); let m:=Z 6 0 3 (V pyy) (V paT); let n:=Z 4 3 3 (W pyY) (W pyY); let o:=Z 3 3 6 (W m) (W n); let p:=Z 5 5 9 (W pKR) (V o); let q:=Z 0 6 14 (W l) (W p); Z 0 19 20 (W e) (W q)
lemma paqr: Aug 12 13 21 75 0 0 0:= Z 0 36 39 (W paqo) (W paqq)
lemma paqs: Aug 6 6 9 6 6 20 6:= Z 6 3 3 (W pahz) (W pMF)
lemma paqt: Aug 4 6 7 3 11 5 7:= let a:=Z 4 1 1 (W pnp) (W pnp); Z 7 1 2 (W pir) (V a)
lemma paqu: Aug 5 6 7 4 10 2 12:= Z 12 4 0 (W pGq) (W pvJ)
lemma paqv: Aug 6 7 9 7 7 19 7:= Z 7 3 4 (W paqt) (W paqu)
lemma paqw: Aug 9 12 13 26 26 0 26:= let a:=Z 0 6 6 (W paqs) (W paqs); let b:=Z 0 7 7 (W paqv) (W paqv); Z 26 12 14 (W a) (W b)
lemma paqx: Aug 12 13 18 52 0 52 0:= Z 0 26 26 (W paqw) (W paqw)
lemma paqy: Aug 12 18 26 104 0 0 0:= Z 0 52 52 (V paqx) (V paqx)
lemma paqz: Aug 4 6 7 4 12 3 6:= Z 6 2 2 (W pyX) (V pIW)
lemma paqA: Aug 3 5 6 2 15 3 1:= let a:=Z 0 0 0 (W pWz) (W pfe); Z 1 0 2 (W a) (W pni)
lemma paqB: Aug 9 12 13 24 29 0 29:= let a:=Z 11 3 1 (W padh) (W palN); let b:=Z 0 0 2 (W pgA) (W palk); let c:=Z 14 0 2 (W pvH) (W b); let d:=Z 9 2 2 (W pyW) (W c); let e:=Z 0 4 4 (W a) (W d); let f:=Z 8 2 2 (W pxl) (W pLC); let g:=Z 8 4 4 (W paqz) (W f); let h:=Z 1 1 1 (W pkh) (W pkh); let i:=Z 2 0 2 (W pDe) (W plL); let j:=Z 10 2 2 (W h) (V i); let k:=Z 13 2 2 (W paqA) (W pDB); let l:=Z 1 4 4 (W j) (W k); let m:=Z 0 8 8 (W g) (W l); Z 29 8 16 (W e) (W m)
lemma paqC: Aug 5 6 10 3 29 8 5:= let a:=Y 13 0 1 (U pLS) (U pCz); let b:=Z 2 1 1 (W pED) (W pED); Z 5 1 2 (W a) (W b)
lemma paqD: Aug 12 13 19 53 0 57 0:= let a:=Z 3 0 3 (V pvH) (V pfO); let b:=Z 2 0 1 (W pcE) (V pye); let c:=Z 2 0 1 (W pou) (W b); let d:=Z 2 1 3 (V c) (V pCC); let e:=Z 0 3 4 (V a) (V d); let f:=Z 26 3 3 (W paqC) (W paqC); let g:=Z 3 3 4 (V pPG) (V pBz); let h:=Z 9 3 3 (W pkq) (W pMR); let i:=Z 6 3 6 (W padh) h; let j:=Z 9 7 9 (W g) (V i); let k:=Z 0 6 16 (W f) (W j); let l:=Z 28 7 22 (W e) (V k); Z 0 24 29 (W paqB) (W l)
lemma paqE: Aug 4 6 7 2 12 1 12:= Z 12 1 1 (W pki) (V pDJ)
lemma paqF: Aug 5 6 7 3 11 5 11:= Z 11 1 2 (W pCz) (W pLB)
lemma paqG: Aug 7 9 12 19 31 5 0:= let a:=Z 4 2 2 (W pyt) (V pzQ); let b:=Z 4 1 2 (W paN) (W plM); let c:=Z 5 1 3 (W pakt) (W b); let d:=Z 5 4 4 (W a) (V c); let e:=Z 3 0 3 (V pff) pfF; let f:=Z 1 1 4 (W pgL) pGo; let g:=Z 4 3 5 (W e) (V f); let h:=Z 2 0 1 (W pqe) (W pkh); let i:=Z 1 0 1 (W pgA) (V h); let j:=Z 3 0 2 (W pcG) pEj; let k:=Z 18 1 2 (W i) (W j); let l:=Z 0 8 3 (W g) (W k); Z 0 8 11 (W d) (W l)
lemma paqH: Aug 6 7 10 7 7 23 7:= Z 7 3 4 (W paqF) (W paqu)
lemma paqI: Aug 7 10 12 14 46 14 0:= Z 0 7 7 (W paqH) (W paqH)
lemma paqJ: Aug 12 19 27 110 0 0 0:= let a:=Z 9 2 3 (W paqE) (W paqF); let b:=Z 0 5 6 (W a) (W pKS); let c:=Z 20 11 19 (W b) (W paqG); let d:=Z 15 2 0 (W paqA) (W pRL); let e:=Z 11 2 2 (W pME) (W pLy); let f:=Z 7 2 4 (W d) (W e); let g:=Z 5 2 5 (W pxl) (W pfT); let h:=Z 9 0 7 (W pvK) (W g); let i:=Z 0 6 7 (W f) (W h); let j:=Z 33 13 14 (W i) (W paqI); let k:=Z 0 30 27 (W c) (W j); Z 0 53 57 (V paqD) (V k)
lemma paqK: Aug 2 12 37 10 199 0 0:= let a:=Z 0 0 10 (W pGx) pabP; Z 0 0 10 (W pGx) a
lemma paqL: Aug 2 12 39 10 213 0 0:= let a:=Z 0 0 10 (W pGx) paqK; Z 0 0 10 (W pGx) a
lemma paqM: Aug 2 12 41 10 227 0 0:= let a:=Z 0 0 10 (W pGx) paqL; Z 0 0 10 (W pGx) a
lemma paqN: Aug 2 12 43 10 241 0 0:= let a:=Z 0 0 10 (W pGx) paqM; Z 0 0 10 (W pGx) a
lemma paqO: Aug 2 12 45 10 255 0 0:= let a:=Z 0 0 10 (W pGx) paqN; Z 0 0 10 (W pGx) a
lemma paqP: Aug 1 12 43 0 215 0 7:= matrix_leaf (by decide)
lemma paqQ: Aug 1 12 41 0 205 0 7:= matrix_leaf (by decide)
lemma paqR: Aug 1 12 39 0 195 0 7:= matrix_leaf (by decide)
lemma paqS: Aug 1 12 37 0 185 0 7:= matrix_leaf (by decide)
lemma paqT: Aug 1 12 35 0 175 0 7:= matrix_leaf (by decide)
lemma paqU: Aug 12 43 44 215 0 43 0:= let a:=Z 0 0 175 (W paqT) (V pace); let b:=Z 0 0 175 (W paqT) a; let c:=Z 24 10 175 (W paqK) (V b); let d:=Z 0 0 185 (W paqS) (V c); let e:=Z 0 0 185 (W paqS) d; let f:=Z 28 10 185 (W paqL) (V e); let g:=Z 0 0 195 (W paqR) (V f); let h:=Z 0 0 195 (W paqR) g; let i:=Z 32 10 195 (W paqM) (V h); let j:=Z 0 0 205 (W paqQ) (V i); let k:=Z 0 0 205 (W paqQ) j; let l:=Z 36 10 205 (W paqN) (V k); Z 0 0 215 (W paqP) (V l)
lemma paqV: Aug 12 45 53 265 0 0 0:= let a:=Z 0 0 215 (W paqP) paqU; let b:=Z 40 10 215 (W paqO) (V a); let c:=Z 30 10 225 (W paqO) b; let d:=Z 20 10 235 (W paqO) c; let e:=Z 10 10 245 (W paqO) d; Z 0 10 255 (W paqO) e
lemma paqW: M 1 3 3 0 3 0 0 1 0 0 3:= P (by decide)
lemma paqX: M 7 12 6 7 17 0 30 1 0 0 0:= let a:=I 3 0 0 paqW (N 1 1 0 3 pac); let b:=K 2 0 0 pCS a; let c:=K 0 0 3 pRX (N 1 0 3 3 (U (V pW))); let d:=J 1 0 3 b c; let e:=K 3 0 0 pDd (N 1 3 0 4 (U (V pcS))); let f:=J 2 0 1 e (N 1 3 2 0 (U phN)); let g:=I 8 3 1 d f; let h:=I 3 0 0 pSe (N 1 1 6 0 pgT); let i:=K 4 0 0 h (N 1 0 6 3 (U pdE)); let j:=K 4 0 0 pamE (N 1 0 9 3 (U pdE)); let k:=J 2 0 0 i j; let l:=I 9 0 3 k (N 1 3 6 0 paln); J 0 4 3 g l
lemma paqY: M 1 3 3 0 3 0 0 1 0 0 6:= P (by decide)
lemma paqZ: M 1 3 2 0 2 0 0 1 0 0 9:= P (by decide)
lemma para: M 1 3 2 0 2 0 0 1 0 0 11:= P (by decide)
lemma parb: M 3 2 1 0 0 0 3 1 7 0 0:= R (by decide)
lemma parc: M 3 2 1 0 0 0 3 1 7 0 1:= R (by decide)
lemma pard: M 7 12 13 8 51 0 37 1 7 0 0:= let a:=K 3 0 0 parb parc; let b:=J 0 0 0 a (N 1 7 2 0 (U (V piY))); let c:=K 6 0 0 b (N 1 7 0 2 (U pfe)); let d:=J 0 0 0 c (N 1 7 3 0 (U prv)); let e:=I 2 0 0 pamH pafE; let f:=K 3 0 1 e (N 1 10 0 2 (U (V pnh))); let g:=J 1 1 0 f (N 1 10 3 0 (U pLh)); let h:=I 12 0 1 d g; let i:=Z 0 0 0 (W pLP) (W pLP); let j:=Z 9 0 1 (W i) (W pOT); let k:=J 0 1 1 h (N 1 7 6 0 (U (W j))); let l:=Z 5 0 1 (W pOw) (W pRJ); let m:=Z 6 0 2 (W pCw) (W pWs); let n:=Z 23 1 2 (W l) (W m); let o:=Z 0 3 3 (W n) (W pIv); K 37 2 6 k (N 1 7 0 5 (V o))
lemma pare: M 1 3 3 0 3 0 0 1 0 0 13:= P (by decide)
lemma parf: M 1 3 3 0 3 0 0 1 0 0 16:= P (by decide)
lemma parg: M 1 3 2 0 2 0 0 1 0 0 19:= P (by decide)
lemma parh: M 3 3 1 1 0 0 2 1 0 0 23:= R (by decide)
lemma pari: M 1 3 3 0 3 0 0 1 0 0 24:= P (by decide)
lemma parj: M 7 12 14 7 67 0 33 1 0 0 13:= let a:=I 3 0 0 pare (N 1 1 0 13 pgT); let b:=I 3 0 0 parf (N 1 1 0 16 pgT); let c:=K 4 0 0 a b; let d:=J 0 0 0 c (N 1 0 3 13 (U pafI)); let e:=I 18 0 0 d (N 1 3 0 13 pIm); let f:=J 0 0 0 e (N 1 0 6 13 (U (V pafJ))); let g:=I 2 0 0 parg (N 1 1 0 19 (V pO)); let h:=K 4 0 0 g pTb; let i:=J 0 0 0 h (N 1 0 3 19 (U pCa)); let j:=I 5 0 3 i (N 1 3 0 19 (V pLb)); let k:=I 3 0 0 pari (N 1 1 0 24 pcE); let l:=K 2 1 0 parh k; let m:=J 1 1 0 l (N 1 0 3 23 (U pgz)); let n:=I 9 1 0 m (N 1 3 0 23 (V ppX)); let o:=K 16 3 1 j n; let p:=J 0 4 3 o (N 1 0 6 19 (U pQt)); K 33 0 7 f p
lemma park: M 14 12 27 36 97 0 46 1 0 0 0:= let a:=I 3 0 0 paqY (N 1 1 0 6 pgT); let b:=J 0 0 0 a (N 1 0 3 6 (U (V pfe))); let c:=I 2 0 0 paqZ (N 1 1 0 9 (V pO)); let d:=I 2 0 0 para (N 1 1 0 11 (V pO)); let e:=K 4 0 0 c d; let f:=J 0 0 0 e (N 1 0 3 9 (U pqp)); let g:=K 7 0 0 b f; let h:=I 14 0 7 g (N 1 3 0 6 pNi); let i:=J 0 7 0 h (N 1 0 6 6 (U pNf)); let j:=K 23 7 7 paqX i; let k:=I 37 14 8 j pard; let l:=Z 3 0 0 (V pdv) (V pdE); let m:=Z 0 0 0 (W pWz) (W peX); let n:=Z 3 0 0 (W pfI) (W m); let o:=Z 3 0 0 (W l) (V n); let p:=Z 23 0 0 (W o) (W padH); let q:=Z 2 3 2 (V pip) (V pMS); let r:=Z 12 5 2 (W q) (W pIu); let s:=Z 0 0 7 (W p) (W r); let t:=Z 35 0 7 (V paec) (V s); let u:=I 60 7 7 parj (N 1 7 0 13 t); K 46 22 14 k u
lemma parl: M 1 3 3 0 4 0 1 1 14 0 0:= P (by decide)
lemma parm: M 2 1 3 0 2 0 0 1 15 0 0:= Q (by decide)
lemma parn: M 1 2 2 0 1 0 1 1 15 1 1:= P (by decide)
lemma paro: M 2 1 3 0 2 0 0 1 17 0 0:= Q (by decide)
lemma parp: M 1 2 2 0 1 0 1 1 17 1 1:= P (by decide)
lemma parq: M 1 2 2 0 1 0 1 1 18 1 1:= P (by decide)
lemma parr: M 2 1 3 0 2 0 0 1 19 0 0:= Q (by decide)
lemma pars: M 1 2 2 0 1 0 1 1 19 1 1:= P (by decide)
lemma part: M 7 6 6 2 18 1 12 1 14 0 0:= let a:=I 1 0 0 parn pHV; let b:=K 2 0 0 (N 1 15 1 0 (U (W pb))) a; let c:=J 0 0 0 parm b; let d:=I 4 0 0 parl c; let e:=K 3 0 0 d (N 1 14 0 3 (U (V pdv))); let f:=J 1 0 0 e (N 1 14 3 0 (U puL)); let g:=I 1 0 0 parp parq; let h:=K 2 0 0 (N 1 17 1 0 (U (W pb))) g; let i:=J 0 0 0 paro h; let j:=I 1 0 0 pars pafS; let k:=K 2 0 0 (N 1 19 1 0 (U (W pb))) j; let l:=J 0 0 0 parr k; let m:=I 4 0 0 i l; let n:=K 3 0 1 m (N 1 17 0 3 (U (V pnh))); let o:=J 0 1 1 n (N 1 17 3 0 (U pWC)); I 18 0 2 f o
lemma paru: Aug 6 7 7 4 1 14 17:= let a:=Z 0 0 1 (W pdv) (U (W padU)); let b:=Z 6 1 1 (W a) (V pyV); Z 17 2 2 (W b) (W pgO)
lemma parv: M 1 3 3 1 2 0 0 1 21 0 0:= P (by decide)
lemma parw: M 2 1 3 0 1 2 0 1 22 0 0:= Q (by decide)
lemma parx: M 1 2 2 1 0 0 0 1 22 1 1:= P (by decide)
lemma pary: M 2 1 2 0 1 0 0 1 26 1 1:= Q (by decide)
lemma parz: M 7 6 6 5 3 5 17 1 21 0 0:= let a:=I 0 1 0 parx pafW; let b:=K 0 1 1 (N 1 22 1 0 (W pc)) a; let c:=J 0 0 2 parw b; let d:=I 0 1 2 parv c; let e:=K 0 3 0 d (N 1 21 0 3 (U (V pdE))); let f:=J 2 3 0 e (N 1 21 3 0 pacA); let g:=K 1 0 1 psd (N 1 24 0 2 (W pc)); let h:=K 1 0 1 psc g; let i:=J 0 0 0 (N 1 26 0 1 (U pM)) pary; let j:=K 2 0 0 pse i; let k:=I 0 1 0 h j; let l:=K 3 1 0 k (N 1 24 0 3 (U (V pbO))); let m:=Z 8 1 0 (W pfA) pEn; let n:=J 3 1 1 l (N 1 24 2 0 (U m)); I 3 3 2 f n
lemma parA: M 14 12 13 25 36 0 56 1 14 0 0:= let a:=Z 0 0 0 (W peW) (W pfv); let b:=Z 1 0 1 (V a) (V pfz); let c:=Z 1 0 1 (V pWD) (V b); let d:=Z 6 0 0 (W pOw) (W ppQ); let e:=Y 29 1 0 (U c) (U d); let f:=J 0 2 1 part (N 1 14 6 0 (U (V e))); let g:=Z 4 0 1 (W pTe) (V pyU); let h:=Z 22 1 0 (W g) (W padH); let i:=Z 0 1 4 (W h) (W paru); let j:=K 36 3 5 f (N 1 14 0 6 (V i)); let k:=Z 11 3 2 (W pfP) (W pJI); let l:=J 0 5 5 parz (N 1 21 6 0 (U (V k))); let m:=K 20 10 7 l (N 1 21 0 6 (V pajm)); I 36 8 17 j m
lemma parB: M 1 3 3 0 3 0 0 1 0 0 27:= P (by decide)
lemma parC: M 1 3 3 0 3 0 0 1 0 0 30:= P (by decide)
lemma parD: Aug 6 6 7 2 3 17 14:= Z 14 0 2 (W pAF) (W pIY)
lemma parE: M 1 3 3 0 3 0 0 1 0 0 33:= P (by decide)
lemma parF: M 3 3 1 1 0 0 2 1 0 0 36:= R (by decide)
lemma parG: M 1 3 3 0 3 0 0 1 0 0 37:= P (by decide)
lemma parH: M 7 12 13 19 43 0 15 1 0 0 27:= let a:=I 3 0 0 parB (N 1 1 0 27 pgT); let b:=I 3 0 0 parC (N 1 1 0 30 pgT); let c:=K 4 0 0 a b; let d:=J 0 0 0 c (N 1 0 3 27 (U pafI)); let e:=I 15 0 3 d (N 1 3 0 27 pAB); let f:=J 0 3 2 e (N 1 0 6 27 (U (V parD))); let g:=I 3 0 0 parE (N 1 1 0 33 pcE); let h:=J 1 0 0 g (N 1 0 3 33 (U pdv)); let i:=I 3 0 0 parG (N 1 1 0 37 pcE); let j:=K 2 1 0 parF i; let k:=J 0 1 1 j (N 1 0 3 36 (U pnh)); let l:=K 6 0 2 h k; let m:=Z 4 1 2 (W pbp) pml; let n:=Z 3 2 3 (W pIx) (V m); let o:=I 7 2 5 l (N 1 3 0 33 n); let p:=J 0 7 7 o (N 1 0 6 33 (U pajR)); K 15 5 14 f p
lemma parI: M 1 3 3 0 3 0 0 1 0 0 40:= P (by decide)
lemma parJ: M 1 3 3 0 3 0 0 1 0 0 43:= P (by decide)
lemma parK: M 1 3 2 0 2 0 0 1 0 0 46:= P (by decide)
lemma parL: M 1 3 2 0 2 0 0 1 0 0 48:= P (by decide)
lemma parM: M 3 3 1 1 0 0 2 1 0 0 50:= R (by decide)
lemma parN: M 7 12 14 7 67 0 33 1 0 0 40:= let a:=I 3 0 0 parI (N 1 1 0 40 pgT); let b:=I 3 0 0 parJ (N 1 1 0 43 pgT); let c:=K 4 0 0 a b; let d:=J 0 0 0 c (N 1 0 3 40 (U pafI)); let e:=I 18 0 0 d (N 1 3 0 40 pIm); let f:=J 0 0 0 e (N 1 0 6 40 (U (V pafJ))); let g:=I 2 0 0 parK (N 1 1 0 46 (V pO)); let h:=I 2 0 0 parL (N 1 1 0 48 (V pO)); let i:=K 4 0 0 g h; let j:=J 0 0 0 i (N 1 0 3 46 (U pCa)); let k:=I 5 0 3 j (N 1 3 0 46 (V pLb)); let l:=I 3 0 0 pUW (N 1 1 0 51 pcE); let m:=K 2 1 0 parM l; let n:=J 1 1 0 m (N 1 0 3 50 (U pgz)); let o:=I 9 1 0 n (N 1 3 0 50 (V ppX)); let p:=K 16 3 1 k o; let q:=J 0 4 3 p (N 1 0 6 46 (U pQt)); K 33 0 7 f q
lemma parO: Aug 6 7 12 5 31 29 0:= Z 0 2 3 (W parD) (W pala)
lemma parP: Aug 4 6 7 0 16 1 14:= Z 14 0 0 (W poL) (V ppX)
lemma parQ: Aug 7 8 12 2 50 34 0:= let a:=Z 16 0 0 (W parP) (W parP); Z 0 0 2 (W a) (W padI)
lemma parR: Aug 7 12 14 7 79 0 29:= Z 29 5 2 (W parO) (V parQ)
lemma parS: M 28 12 27 81 55 0 82 1 0 0 27:= let a:=Z 0 2 3 (W parD) (W palo); let b:=Z 0 1 4 (W pair) (W paru); let c:=Z 33 5 5 (W a) (V b); let d:=I 33 19 10 parH (N 1 7 0 27 c); let e:=Z 23 7 7 (V pajm) (V pajm); let f:=I 53 7 14 parN (N 1 7 0 40 e); let g:=K 27 29 21 d f; let h:=Z 0 3 3 (W pMj) (W pMj); let i:=Z 23 6 5 (V h) (V parO); let j:=Z 0 2 2 (W padV) (W padV); let k:=Z 46 4 2 (W j) (W parQ); let l:=Z 47 11 6 (W i) (W k); let m:=Z 72 7 7 (W parR) (W parR); let n:=Z 55 17 14 (V l) m; I 55 50 31 g (N 1 14 0 27 (U n))
lemma parT: M 2 1 2 0 1 0 0 0 2 0 0:= Q (by decide)
lemma parU: M 1 2 2 0 1 0 1 0 3 1 0:= P (by decide)
lemma parV: M 2 1 2 0 1 0 0 0 6 0 0:= Q (by decide)
lemma parW: M 1 2 2 0 1 0 1 0 6 1 0:= P (by decide)
lemma parX: M 1 2 2 0 1 0 1 0 7 1 0:= P (by decide)
lemma parY: M 8 6 8 2 20 1 20 0 0 0 0:= let a:=J 0 0 0 pjA (N 0 0 2 0 (U pM)); let b:=K 3 0 0 a (N 0 0 0 2 (V pt)); let c:=I 1 0 0 paj parU; let d:=J 0 0 0 parT c; let e:=K 2 0 0 d (N 0 2 0 2 (V pl)); let f:=I 3 0 0 b e; let g:=J 1 0 1 f (N 0 0 3 0 (U (V pkS))); let h:=K 8 1 1 g (N 0 0 0 4 (W pzA)); let i:=K 2 0 0 pZQ (N 0 4 0 2 (W pO)); let j:=I 1 0 0 parW parX; let k:=J 0 0 0 parV j; let l:=K 2 0 0 k (N 0 6 0 2 (W pO)); let m:=I 6 0 0 i l; let n:=J 0 0 0 m (N 0 4 3 0 (U poc)); let o:=K 12 0 0 n (N 0 4 0 4 (V pOO)); I 20 2 0 h o
lemma parZ: M 2 1 2 0 1 0 0 0 8 1 1:= Q (by decide)
lemma pasa: M 3 2 1 0 0 0 3 0 10 0 0:= R (by decide)
lemma pasb: M 3 1 2 0 1 0 0 0 10 1 1:= Q (by decide)
lemma pasc: M 2 2 1 0 0 0 2 0 13 0 0:= R (by decide)
lemma pasd: M 2 1 2 0 1 0 0 0 13 1 1:= Q (by decide)
lemma pase: M 3 2 1 0 0 0 3 0 15 0 0:= R (by decide)
lemma pasf: M 3 1 2 0 1 0 0 0 15 1 1:= Q (by decide)
lemma pasg: M 10 6 6 0 16 0 30 0 8 0 0:= let a:=J 0 0 0 (N 0 8 0 1 (U pM)) parZ; let b:=K 2 0 0 pxJ a; let c:=J 0 0 0 b (N 0 8 2 0 (U pSh)); let d:=J 0 0 0 (N 0 10 0 1 (U (V piY))) pasb; let e:=K 3 0 0 pasa d; let f:=J 0 0 0 e (N 0 10 2 0 (U pfc)); let g:=I 1 0 0 c f; let h:=K 10 0 0 g (N 0 8 0 3 (U (V prv))); let i:=J 0 0 0 h (N 0 8 3 0 (U pagJ)); let j:=J 0 0 0 (N 0 13 0 1 (U pM)) pasd; let k:=K 2 0 0 pasc j; let l:=J 0 0 0 k (N 0 13 2 0 (U pSh)); let m:=J 0 0 0 (N 0 15 0 1 (U (V piY))) pasf; let n:=K 3 0 0 pase m; let o:=J 0 0 0 n (N 0 15 2 0 (U pfc)); let p:=I 1 0 0 l o; let q:=K 10 0 0 p (N 0 13 0 3 (U (V prv))); let r:=J 0 0 0 q (N 0 13 3 0 (U pagJ)); I 16 0 0 i r
lemma pash: Aug 8 12 14 26 29 0 20:= let a:=Z 9 2 3 (W paqE) (W paqt); let b:=Z 10 2 4 (W pacR) (W paqz); let c:=Z 0 5 6 (W a) (W b); let d:=Z 2 1 0 (W pcA) (V pabH); let e:=Z 14 1 1 (W pXL) (V d); let f:=Z 3 0 1 (V pCp) (W pgK); let g:=Z 6 1 0 (W pbp) pKU; let h:=Z 8 1 1 (W f) (V g); let i:=Z 5 2 2 (W e) (W h); let j:=Z 0 2 2 (W pae) (W pae); let k:=Z 3 3 4 (W pyY) (V j); let l:=Z 5 4 7 (W paqz) (W k); let m:=Z 0 4 11 (W i) (W l); Z 20 11 15 (W c) (W m)
lemma pasi: M 18 12 27 61 68 0 45 0 0 0 0:= let a:=J 0 2 1 parY (N 0 0 6 0 (U pPA)); let b:=K 42 3 1 a (N 0 0 0 8 (W pZG)); let c:=J 0 0 0 pasg (N 0 8 6 0 (U (V pagP))); let d:=K 58 0 2 c (N 0 8 0 6 (W paim)); let e:=I 68 4 2 b d; let f:=X 19 0 1 pOx ptI; let g:=Z 18 1 1 (W f) (W pIs); let h:=Z 5 0 1 (W pqj) (W pyp); let i:=Z 12 1 1 (W pCz) (W h); let j:=Z 6 2 2 (W g) (W i); let k:=Z 2 4 5 (W pKQ) (W pbR); let l:=Z 6 2 9 (W pQw) (W k); let m:=Z 0 4 11 (W j) (W l); let n:=Z 31 14 15 (W paqI) (W m); let o:=Z 0 26 29 (W pash) (W n); K 45 6 55 e (N 0 0 0 13 (U (V o)))
lemma pasj: Aug 9 12 13 13 52 0 40:= Z 40 6 7 (W pQP) (W pQy)
lemma pask: Aug 12 46 54 271 0 0 0:= let a:=Z 0 0 3 (W papm) (U (W papn)); let b:=Z 27 3 3 (W a) (V pYG); let c:=Z 60 6 15 (W b) (W padN); let d:=K 35 25 21 parA (N 1 14 0 13 (U c)); let e:=I 51 36 46 park d; let f:=K 0 82 81 e parS; let g:=Z 39 13 13 (W pasj) (W pasj); let h:=Z 36 3 7 (W pPO) (W pQv); let i:=Z 51 4 5 (W panv) (W paoE); let j:=Z 56 10 9 (W h) (W i); let k:=Z 61 26 19 (V g) (V j); let l:=K 0 61 45 pasi (N 0 0 0 27 (U k)); (U (combine (by decide) f l))
lemma pasl: Aug 6 6 11 9 9 9 9:= let a:=Z 12 3 3 (W pMy) (W pkj); Z 9 3 6 (W paqd) (U a)
lemma pasm: Aug 6 11 12 18 18 18 0:= Z 0 9 9 (V pasl) (V pasl)
lemma pasn: Aug 11 12 12 36 36 0 0:= Z 0 18 18 (W pasm) (W pasm)
lemma paso: Aug 12 12 22 72 0 0 0:= Z 0 36 36 (W pasn) (W pasn)
lemma pasp: Aug 6 6 12 9 12 27 0:= Z 0 3 6 (V pakG) (W pCy)
lemma pasq: Aug 3 6 6 3 5 3 6:= Z 6 0 3 (V pTd) (V pabY)
lemma pasr: Aug 6 6 7 7 7 14 1:= let a:=Z 8 2 2 (W pCt) (W pCt); Z 1 3 4 (W pasq) (W a)
lemma pass: Aug 7 12 23 42 36 0 0:= let a:=Z 2 2 2 (W pjU) (W pjU); let b:=Z 3 1 4 (W paql) (W a); let c:=Z 4 1 0 (W pik) (V peQ); let d:=Z 12 0 1 (W pQN) (V c); let e:=Z 4 3 1 (W pasq) (W d); let f:=Z 13 5 4 (W b) (V e); let g:=Z 1 1 2 (W pu) plH; let h:=Z 5 0 3 (V pdF) (V g); let i:=Z 5 3 2 (W h) (W pakW); let j:=Z 8 7 5 (W paqn) (V i); let k:=Z 0 9 12 (W f) (W j); let l:=Z 10 0 0 (V pyA) (V pyA); let m:=Z 9 0 3 (W l) (W paln); let n:=Z 0 3 4 (W m) (W pNa); let o:=Z 0 7 7 (W pasr) (W pasr); let p:=Z 21 7 14 (W n) (W o); Z 0 21 21 (V k) p
lemma past: Aug 12 13 23 78 0 0 0:= let a:=Z 18 9 9 (V pasp) (V pasp); let b:=Z 0 18 18 (V pasm) a; Y 0 36 42 (U b) (U pass)
end FriedlandRectangles.Trees
namespace FriedlandRectangles
theorem seed_4_2_4 : CriticalTensor.Spans 4 4 6 8 := CriticalAugmented.zero_iff_spans.mp Trees.ph
theorem seed_4_2_5 : CriticalTensor.Spans 4 5 7 10 := CriticalAugmented.zero_iff_spans.mp Trees.px
theorem seed_6_2_6 : CriticalTensor.Spans 6 6 8 16 := CriticalAugmented.zero_iff_spans.mp Trees.pF
theorem seed_6_2_7 : CriticalTensor.Spans 6 7 9 19 := CriticalAugmented.zero_iff_spans.mp Trees.pay
theorem seed_6_4_6 : CriticalTensor.Spans 6 6 10 18 := CriticalAugmented.zero_iff_spans.mp Trees.paI
theorem seed_6_4_7 : CriticalTensor.Spans 6 7 11 21 := CriticalAugmented.zero_iff_spans.mp Trees.paW
theorem seed_8_2_8 : CriticalTensor.Spans 8 8 10 27 := CriticalAugmented.zero_iff_spans.mp Trees.pbv
theorem seed_8_2_9 : CriticalTensor.Spans 8 9 11 31 := CriticalAugmented.zero_iff_spans.mp Trees.pbS
theorem seed_8_2_12 : CriticalTensor.Spans 8 12 14 42 := CriticalAugmented.zero_iff_spans.mp Trees.pcq
theorem seed_8_2_13 : CriticalTensor.Spans 8 13 15 46 := CriticalAugmented.zero_iff_spans.mp Trees.pcQ
theorem seed_8_2_28 : CriticalTensor.Spans 8 28 30 105 := CriticalAugmented.zero_iff_spans.mp Trees.peA
theorem seed_8_2_29 : CriticalTensor.Spans 8 29 31 109 := CriticalAugmented.zero_iff_spans.mp Trees.phX
theorem seed_8_4_8 : CriticalTensor.Spans 8 8 12 30 := CriticalAugmented.zero_iff_spans.mp Trees.pin
theorem seed_8_4_9 : CriticalTensor.Spans 8 9 13 34 := CriticalAugmented.zero_iff_spans.mp Trees.piB
theorem seed_8_4_15 : CriticalTensor.Spans 8 15 19 57 := CriticalAugmented.zero_iff_spans.mp Trees.piM
theorem seed_8_4_16 : CriticalTensor.Spans 8 16 20 61 := CriticalAugmented.zero_iff_spans.mp Trees.pjK
theorem seed_8_6_8 : CriticalTensor.Spans 8 8 14 32 := CriticalAugmented.zero_iff_spans.mp Trees.pjQ
theorem seed_8_6_9 : CriticalTensor.Spans 8 9 15 36 := CriticalAugmented.zero_iff_spans.mp Trees.pjY
theorem seed_10_2_10 : CriticalTensor.Spans 10 10 12 40 := CriticalAugmented.zero_iff_spans.mp Trees.pkv
theorem seed_10_2_11 : CriticalTensor.Spans 10 11 13 45 := CriticalAugmented.zero_iff_spans.mp Trees.pkV
theorem seed_10_2_14 : CriticalTensor.Spans 10 14 16 59 := CriticalAugmented.zero_iff_spans.mp Trees.plR
theorem seed_10_2_15 : CriticalTensor.Spans 10 15 17 64 := CriticalAugmented.zero_iff_spans.mp Trees.pmt
theorem seed_10_2_20 : CriticalTensor.Spans 10 20 22 88 := CriticalAugmented.zero_iff_spans.mp Trees.pmN
theorem seed_10_2_21 : CriticalTensor.Spans 10 21 23 93 := CriticalAugmented.zero_iff_spans.mp Trees.pnv
theorem seed_10_2_33 : CriticalTensor.Spans 10 33 35 152 := CriticalAugmented.zero_iff_spans.mp Trees.poz
theorem seed_10_2_34 : CriticalTensor.Spans 10 34 36 157 := CriticalAugmented.zero_iff_spans.mp Trees.ppU
theorem seed_10_2_70 : CriticalTensor.Spans 10 70 72 336 := CriticalAugmented.zero_iff_spans.mp Trees.pqD
theorem seed_10_2_71 : CriticalTensor.Spans 10 71 73 341 := CriticalAugmented.zero_iff_spans.mp Trees.pxS
theorem seed_10_4_10 : CriticalTensor.Spans 10 10 14 44 := CriticalAugmented.zero_iff_spans.mp Trees.pya
theorem seed_10_4_11 : CriticalTensor.Spans 10 11 15 49 := CriticalAugmented.zero_iff_spans.mp Trees.pyr
theorem seed_10_4_14 : CriticalTensor.Spans 10 14 18 63 := CriticalAugmented.zero_iff_spans.mp Trees.pyG
theorem seed_10_4_15 : CriticalTensor.Spans 10 15 19 68 := CriticalAugmented.zero_iff_spans.mp Trees.pyZ
theorem seed_10_4_24 : CriticalTensor.Spans 10 24 28 112 := CriticalAugmented.zero_iff_spans.mp Trees.pzh
theorem seed_10_4_25 : CriticalTensor.Spans 10 25 29 117 := CriticalAugmented.zero_iff_spans.mp Trees.pAO
theorem seed_10_4_54 : CriticalTensor.Spans 10 54 58 261 := CriticalAugmented.zero_iff_spans.mp Trees.pBK
theorem seed_10_4_55 : CriticalTensor.Spans 10 55 59 266 := CriticalAugmented.zero_iff_spans.mp Trees.pCj
theorem seed_10_6_10 : CriticalTensor.Spans 10 10 16 48 := CriticalAugmented.zero_iff_spans.mp Trees.pCn
theorem seed_10_6_11 : CriticalTensor.Spans 10 11 17 52 := CriticalAugmented.zero_iff_spans.mp Trees.pCs
theorem seed_10_6_12 : CriticalTensor.Spans 10 12 18 57 := CriticalAugmented.zero_iff_spans.mp Trees.pCG
theorem seed_10_6_28 : CriticalTensor.Spans 10 28 34 136 := CriticalAugmented.zero_iff_spans.mp Trees.pCO
theorem seed_10_6_29 : CriticalTensor.Spans 10 29 35 141 := CriticalAugmented.zero_iff_spans.mp Trees.pEv
theorem seed_10_8_10 : CriticalTensor.Spans 10 10 18 50 := CriticalAugmented.zero_iff_spans.mp Trees.pEz
theorem seed_10_8_11 : CriticalTensor.Spans 10 11 19 55 := CriticalAugmented.zero_iff_spans.mp Trees.pEI
theorem seed_12_2_12 : CriticalTensor.Spans 12 12 14 56 := CriticalAugmented.zero_iff_spans.mp Trees.pES
theorem seed_12_2_13 : CriticalTensor.Spans 12 13 15 62 := CriticalAugmented.zero_iff_spans.mp Trees.pFe
theorem seed_12_2_15 : CriticalTensor.Spans 12 15 17 73 := CriticalAugmented.zero_iff_spans.mp Trees.pFP
theorem seed_12_2_16 : CriticalTensor.Spans 12 16 18 79 := CriticalAugmented.zero_iff_spans.mp Trees.pGu
theorem seed_12_2_18 : CriticalTensor.Spans 12 18 20 90 := CriticalAugmented.zero_iff_spans.mp Trees.pGI
theorem seed_12_2_19 : CriticalTensor.Spans 12 19 21 96 := CriticalAugmented.zero_iff_spans.mp Trees.pHp
theorem seed_12_2_23 : CriticalTensor.Spans 12 23 25 119 := CriticalAugmented.zero_iff_spans.mp Trees.pJa
theorem seed_12_2_24 : CriticalTensor.Spans 12 24 26 125 := CriticalAugmented.zero_iff_spans.mp Trees.pJL
theorem seed_12_2_30 : CriticalTensor.Spans 12 30 32 160 := CriticalAugmented.zero_iff_spans.mp Trees.pKt
theorem seed_12_2_31 : CriticalTensor.Spans 12 31 33 166 := CriticalAugmented.zero_iff_spans.mp Trees.pLG
theorem seed_12_2_42 : CriticalTensor.Spans 12 42 44 231 := CriticalAugmented.zero_iff_spans.mp Trees.pML
theorem seed_12_2_43 : CriticalTensor.Spans 12 43 45 237 := CriticalAugmented.zero_iff_spans.mp Trees.pNo
theorem seed_12_2_66 : CriticalTensor.Spans 12 66 68 374 := CriticalAugmented.zero_iff_spans.mp Trees.pON
theorem seed_12_2_67 : CriticalTensor.Spans 12 67 69 380 := CriticalAugmented.zero_iff_spans.mp Trees.pPK
theorem seed_12_2_138 : CriticalTensor.Spans 12 138 140 805 := CriticalAugmented.zero_iff_spans.mp Trees.pRU
theorem seed_12_2_139 : CriticalTensor.Spans 12 139 141 811 := CriticalAugmented.zero_iff_spans.mp Trees.paaa
theorem seed_12_4_12 : CriticalTensor.Spans 12 12 16 61 := CriticalAugmented.zero_iff_spans.mp Trees.paaq
theorem seed_12_4_13 : CriticalTensor.Spans 12 13 17 67 := CriticalAugmented.zero_iff_spans.mp Trees.paau
theorem seed_12_4_14 : CriticalTensor.Spans 12 14 18 72 := CriticalAugmented.zero_iff_spans.mp Trees.paax
theorem seed_12_4_15 : CriticalTensor.Spans 12 15 19 78 := CriticalAugmented.zero_iff_spans.mp Trees.paaG
theorem seed_12_4_19 : CriticalTensor.Spans 12 19 23 101 := CriticalAugmented.zero_iff_spans.mp Trees.paaS
theorem seed_12_4_20 : CriticalTensor.Spans 12 20 24 107 := CriticalAugmented.zero_iff_spans.mp Trees.pabd
theorem seed_12_4_25 : CriticalTensor.Spans 12 25 29 136 := CriticalAugmented.zero_iff_spans.mp Trees.pabv
theorem seed_12_4_26 : CriticalTensor.Spans 12 26 30 142 := CriticalAugmented.zero_iff_spans.mp Trees.pabM
theorem seed_12_4_35 : CriticalTensor.Spans 12 35 39 195 := CriticalAugmented.zero_iff_spans.mp Trees.pacf
theorem seed_12_4_36 : CriticalTensor.Spans 12 36 40 201 := CriticalAugmented.zero_iff_spans.mp Trees.pacQ
theorem seed_12_4_56 : CriticalTensor.Spans 12 56 60 320 := CriticalAugmented.zero_iff_spans.mp Trees.pacZ
theorem seed_12_4_57 : CriticalTensor.Spans 12 57 61 326 := CriticalAugmented.zero_iff_spans.mp Trees.padZ
theorem seed_12_4_119 : CriticalTensor.Spans 12 119 123 697 := CriticalAugmented.zero_iff_spans.mp Trees.pafb
theorem seed_12_4_120 : CriticalTensor.Spans 12 120 124 703 := CriticalAugmented.zero_iff_spans.mp Trees.pakp
theorem seed_12_6_12 : CriticalTensor.Spans 12 12 18 65 := CriticalAugmented.zero_iff_spans.mp Trees.pakz
theorem seed_12_6_13 : CriticalTensor.Spans 12 13 19 71 := CriticalAugmented.zero_iff_spans.mp Trees.pakJ
theorem seed_12_6_16 : CriticalTensor.Spans 12 16 22 88 := CriticalAugmented.zero_iff_spans.mp Trees.pakO
theorem seed_12_6_17 : CriticalTensor.Spans 12 17 23 94 := CriticalAugmented.zero_iff_spans.mp Trees.pakY
theorem seed_12_6_24 : CriticalTensor.Spans 12 24 30 135 := CriticalAugmented.zero_iff_spans.mp Trees.palj
theorem seed_12_6_25 : CriticalTensor.Spans 12 25 31 141 := CriticalAugmented.zero_iff_spans.mp Trees.palA
theorem seed_12_6_40 : CriticalTensor.Spans 12 40 46 230 := CriticalAugmented.zero_iff_spans.mp Trees.palK
theorem seed_12_6_41 : CriticalTensor.Spans 12 41 47 236 := CriticalAugmented.zero_iff_spans.mp Trees.palU
theorem seed_12_6_88 : CriticalTensor.Spans 12 88 94 517 := CriticalAugmented.zero_iff_spans.mp Trees.pamr
theorem seed_12_6_89 : CriticalTensor.Spans 12 89 95 523 := CriticalAugmented.zero_iff_spans.mp Trees.papZ
theorem seed_12_8_12 : CriticalTensor.Spans 12 12 20 69 := CriticalAugmented.zero_iff_spans.mp Trees.paqk
theorem seed_12_8_13 : CriticalTensor.Spans 12 13 21 75 := CriticalAugmented.zero_iff_spans.mp Trees.paqr
theorem seed_12_8_18 : CriticalTensor.Spans 12 18 26 104 := CriticalAugmented.zero_iff_spans.mp Trees.paqy
theorem seed_12_8_19 : CriticalTensor.Spans 12 19 27 110 := CriticalAugmented.zero_iff_spans.mp Trees.paqJ
theorem seed_12_8_45 : CriticalTensor.Spans 12 45 53 265 := CriticalAugmented.zero_iff_spans.mp Trees.paqV
theorem seed_12_8_46 : CriticalTensor.Spans 12 46 54 271 := CriticalAugmented.zero_iff_spans.mp Trees.pask
theorem seed_12_10_12 : CriticalTensor.Spans 12 12 22 72 := CriticalAugmented.zero_iff_spans.mp Trees.paso
theorem seed_12_10_13 : CriticalTensor.Spans 12 13 23 78 := CriticalAugmented.zero_iff_spans.mp Trees.past
end FriedlandRectangles
/- All 91 positive even-gap starting configurations. -/

namespace FriedlandRectangles

private structure Entry where
  a : ℕ
  gap : ℕ
  b : ℕ
  r : ℕ
  span : CriticalTensor.Spans a b (b+gap) r

private def entries : List Entry := [
  ⟨4,2,4,8,seed_4_2_4⟩,
  ⟨4,2,5,10,seed_4_2_5⟩,
  ⟨6,2,6,16,seed_6_2_6⟩,
  ⟨6,2,7,19,seed_6_2_7⟩,
  ⟨6,4,6,18,seed_6_4_6⟩,
  ⟨6,4,7,21,seed_6_4_7⟩,
  ⟨8,2,8,27,seed_8_2_8⟩,
  ⟨8,2,9,31,seed_8_2_9⟩,
  ⟨8,2,12,42,seed_8_2_12⟩,
  ⟨8,2,13,46,seed_8_2_13⟩,
  ⟨8,2,28,105,seed_8_2_28⟩,
  ⟨8,2,29,109,seed_8_2_29⟩,
  ⟨8,4,8,30,seed_8_4_8⟩,
  ⟨8,4,9,34,seed_8_4_9⟩,
  ⟨8,4,15,57,seed_8_4_15⟩,
  ⟨8,4,16,61,seed_8_4_16⟩,
  ⟨8,6,8,32,seed_8_6_8⟩,
  ⟨8,6,9,36,seed_8_6_9⟩,
  ⟨10,2,10,40,seed_10_2_10⟩,
  ⟨10,2,11,45,seed_10_2_11⟩,
  ⟨10,2,14,59,seed_10_2_14⟩,
  ⟨10,2,15,64,seed_10_2_15⟩,
  ⟨10,2,20,88,seed_10_2_20⟩,
  ⟨10,2,21,93,seed_10_2_21⟩,
  ⟨10,2,33,152,seed_10_2_33⟩,
  ⟨10,2,34,157,seed_10_2_34⟩,
  ⟨10,2,70,336,seed_10_2_70⟩,
  ⟨10,2,71,341,seed_10_2_71⟩,
  ⟨10,4,10,44,seed_10_4_10⟩,
  ⟨10,4,11,49,seed_10_4_11⟩,
  ⟨10,4,14,63,seed_10_4_14⟩,
  ⟨10,4,15,68,seed_10_4_15⟩,
  ⟨10,4,24,112,seed_10_4_24⟩,
  ⟨10,4,25,117,seed_10_4_25⟩,
  ⟨10,4,54,261,seed_10_4_54⟩,
  ⟨10,4,55,266,seed_10_4_55⟩,
  ⟨10,6,10,48,seed_10_6_10⟩,
  ⟨10,6,11,52,seed_10_6_11⟩,
  ⟨10,6,12,57,seed_10_6_12⟩,
  ⟨10,6,28,136,seed_10_6_28⟩,
  ⟨10,6,29,141,seed_10_6_29⟩,
  ⟨10,8,10,50,seed_10_8_10⟩,
  ⟨10,8,11,55,seed_10_8_11⟩,
  ⟨12,2,12,56,seed_12_2_12⟩,
  ⟨12,2,13,62,seed_12_2_13⟩,
  ⟨12,2,15,73,seed_12_2_15⟩,
  ⟨12,2,16,79,seed_12_2_16⟩,
  ⟨12,2,18,90,seed_12_2_18⟩,
  ⟨12,2,19,96,seed_12_2_19⟩,
  ⟨12,2,23,119,seed_12_2_23⟩,
  ⟨12,2,24,125,seed_12_2_24⟩,
  ⟨12,2,30,160,seed_12_2_30⟩,
  ⟨12,2,31,166,seed_12_2_31⟩,
  ⟨12,2,42,231,seed_12_2_42⟩,
  ⟨12,2,43,237,seed_12_2_43⟩,
  ⟨12,2,66,374,seed_12_2_66⟩,
  ⟨12,2,67,380,seed_12_2_67⟩,
  ⟨12,2,138,805,seed_12_2_138⟩,
  ⟨12,2,139,811,seed_12_2_139⟩,
  ⟨12,4,12,61,seed_12_4_12⟩,
  ⟨12,4,13,67,seed_12_4_13⟩,
  ⟨12,4,14,72,seed_12_4_14⟩,
  ⟨12,4,15,78,seed_12_4_15⟩,
  ⟨12,4,19,101,seed_12_4_19⟩,
  ⟨12,4,20,107,seed_12_4_20⟩,
  ⟨12,4,25,136,seed_12_4_25⟩,
  ⟨12,4,26,142,seed_12_4_26⟩,
  ⟨12,4,35,195,seed_12_4_35⟩,
  ⟨12,4,36,201,seed_12_4_36⟩,
  ⟨12,4,56,320,seed_12_4_56⟩,
  ⟨12,4,57,326,seed_12_4_57⟩,
  ⟨12,4,119,697,seed_12_4_119⟩,
  ⟨12,4,120,703,seed_12_4_120⟩,
  ⟨12,6,12,65,seed_12_6_12⟩,
  ⟨12,6,13,71,seed_12_6_13⟩,
  ⟨12,6,16,88,seed_12_6_16⟩,
  ⟨12,6,17,94,seed_12_6_17⟩,
  ⟨12,6,24,135,seed_12_6_24⟩,
  ⟨12,6,25,141,seed_12_6_25⟩,
  ⟨12,6,40,230,seed_12_6_40⟩,
  ⟨12,6,41,236,seed_12_6_41⟩,
  ⟨12,6,88,517,seed_12_6_88⟩,
  ⟨12,6,89,523,seed_12_6_89⟩,
  ⟨12,8,12,69,seed_12_8_12⟩,
  ⟨12,8,13,75,seed_12_8_13⟩,
  ⟨12,8,18,104,seed_12_8_18⟩,
  ⟨12,8,19,110,seed_12_8_19⟩,
  ⟨12,8,45,265,seed_12_8_45⟩,
  ⟨12,8,46,271,seed_12_8_46⟩,
  ⟨12,10,12,72,seed_12_10_12⟩,
  ⟨12,10,13,78,seed_12_10_13⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem listed : (entries.map fun e => (e.a,e.gap,e.b,e.r)) =
    CriticalTensor.RectTail.cases := by rfl

theorem spans_all (a gap b r : ℕ)
    (h : (a,gap,b,r) ∈ CriticalTensor.RectTail.cases) : CriticalTensor.Spans a b (b+gap) r := by
  rw [← listed] at h
  obtain ⟨⟨a',g',b',r',s⟩,_,eq⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  exact s

end FriedlandRectangles

open CriticalTensor.RectTail

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1_H2_R1.H2 := by
  intro a g d ha hi ea pos eg le ad R initial
  have small : d ≤ max a (threshold a g)+1 := by
    by_contra! outside
    rcases initial with low|gap
    · omega
    · apply gap
      have step : R (d-2+2)=R (d-2)+a :=
        rank_add_two ha ea eg le (by omega : a ≤ d-2) (by omega)
      rwa [Nat.sub_add_cancel (show 2 ≤ d by omega)] at step
  exact FriedlandRectangles.spans_all a g d _
    ((mem_iff _ _ _ _).mpr ⟨ha,hi,ea,pos,eg,le,ad,small,initial,rfl⟩)
