import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H4_R1_H2_R1

/- Tangent spanning for the selected deficit-18 formats.

Each split is a direct application of augmented tangent induction.
The matrix leaves and the final list are checked in the kernel. -/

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

namespace Deficit18B.Trees
open CriticalAugmented

/-- The child proof fixes the arguments before the parent is matched. -/
private abbrev Via {P : Prop} (_ : P) (Q : Prop) := Q

/-- Split the first, second, or third dimension. The explicit argument
k counts extra partials in the split direction. The other two explicit
arguments count ordinary samples in the two children. -/
private theorem X {a d b c m n u v : ℕ} (k r s : ℕ)
    (f : Aug a b c r (k+s) m n) (g : Aug d b c s (k+r) u v) :
    Via g (Aug (a+d) b c (r+s) k (m+u) (n+v)) := split_first f g

private theorem Y {a d b c m n u v : ℕ} (k r s : ℕ)
    (f : Aug a b c r m (k+s) n) (g : Aug a d c s u (k+r) v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := split_second f g

private theorem Z {a d b c m n u v : ℕ} (k r s : ℕ)
    (f : Aug a b c r m n (k+s)) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := split_third f g

/-- Adjacent transpositions. -/
private theorem U {a b c r x y z : ℕ} (p : Aug a b c r x y z) : Via p (Aug b a c r y x z) :=
  swap_first_second p

private theorem V {a b c r x y z : ℕ} (p : Aug a b c r x y z) : Via p (Aug a c b r x z y) :=
  swap_last_two p


/-- A rectangular restriction of one of the two prescribed masks.
The final four indices are side, then the three initial offsets. -/
private def region (e x y z : ℕ) : Masked.Mask := fun i j k =>
  (if e = 1 then Masked.firstMask else Masked.secondMask) (x+i) (y+j) (z+k)

private def M (a b c r l m n e x y z : ℕ) : Prop := Masked.Aug (region e x y z) a b c r l m n

private theorem N {a b c r l m n : ℕ} {e x y z : ℕ} (h : Aug a b c r l m n) :
    M a b c r l m n e x y z := Masked.ordinary h

private theorem I (s : ℕ) {a d b c m n u v e x y z : ℕ} {k r : ℕ}
    (f : M a b c r (k+s) m n e x y z) (g : M d b c s (k+r) u v e (x+a) y z) :
    Via g (M (a+d) b c (r+s) k (m+u) (n+v) e x y z) := by
  refine Masked.split_first (s := region e x y z) f ?_
  delta M region at g
  simpa only [region,Nat.add_assoc] using g

private theorem J (s : ℕ) {a d b c m n u v e x y z : ℕ} {k r : ℕ}
    (f : M a b c r m (k+s) n e x y z) (g : M a d c s u (k+r) v e x (y+b) z) :
    Via g (M a (b+d) c (r+s) (m+u) k (n+v) e x y z) := by
  refine Masked.split_second (s := region e x y z) f ?_
  delta M region at g
  simpa only [region,Nat.add_assoc] using g

private theorem K (s : ℕ) {a d b c m n u v e x y z : ℕ} {k r : ℕ}
    (f : M a b c r m n (k+s) e x y z) (g : M a b d s u v (k+r) e x y (z+c)) :
    Via g (M a b (c+d) (r+s) (m+u) (n+v) k e x y z) := by
  refine Masked.split_third (s := region e x y z) f ?_
  delta M region at g
  simpa only [region,Nat.add_assoc] using g

private theorem P {b c r l m n e x y z : ℕ}
    (h : decide (Fintype.card {p : Fin (b-r-n) × Fin (c-r-m) // region e x y z 0 p.1.val p.2.val = false} ≤ l) = true) :
    M 1 b c r l m n e x y z := Masked.matrix_leaf (of_decide_eq_true h)

private theorem Q {a c r l m n e x y z : ℕ}
    (h : decide (Fintype.card {p : Fin (a-r-n) × Fin (c-r-l) // region e x y z p.1.val 0 p.2.val = false} ≤ m) = true) :
    M a 1 c r l m n e x y z :=
  Masked.swap_first_second (Masked.matrix_leaf (s := fun i j k => region e x y z j i k) (of_decide_eq_true h))

private theorem R {a b r l m n e x y z : ℕ}
    (h : decide (Fintype.card {p : Fin (a-r-m) × Fin (b-r-l) // region e x y z p.1.val p.2.val 0 = false} ≤ n) = true) :
    M a b 1 r l m n e x y z :=
  Masked.swap_last_two (Masked.swap_first_second (Masked.matrix_leaf (s := fun i j k => region e x y z j k i) (of_decide_eq_true h)))

private theorem combine {a d b c r s : ℕ} (h : 0 < a ∧ 0 < d ∧ 2 ≤ b ∧ 2 ≤ c)
    (f : M a b c r s 0 0 1 0 0 0) (g : M d b c s r 0 0 0 0 0 0) :
    Aug (a+d) b c (r+s+2) 0 0 0 := by
  delta M region at f g
  apply Masked.coupled h
  · simpa using f
  · simpa using g

private theorem A (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r m n (k+s)) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s f g

private theorem B (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r (k+s) m n) (g : Aug d b c s (k+r) u v) :
    Via g (Aug (a+d) b c (r+s) k (m+u) (n+v)) := X k r s f g

private theorem C (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r m (k+s) n) (g : Aug a d c s u (k+r) v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s f g

private theorem D (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug b a c r (k+s) m n) (g : Aug d a c s (k+r) u v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s (U f) (U g)

private theorem E (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a c b r m (k+s) n) (g : Aug a d b s u (k+r) v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V f) (V g)

private theorem F (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug b a c r (k+s) m n) (g : Aug a d c s u (k+r) v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s (U f) g

private theorem G (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug d a b s (k+r) u v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) (V (U g))

private theorem H (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a c b r m (k+s) n) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V f) g

private theorem L (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) g

private theorem O (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug c a b r (k+s) m n) (g : Aug a d b s u (k+r) v) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (V (U f)) (V g)

private theorem S (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug b a c r n m (k+s)) (g : Aug a b d s u v (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s (U f) g

private theorem T (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r m n (k+s)) (g : Aug b a d s v u (k+r)) :
    Via g (Aug a b (c+d) (r+s) (m+u) (n+v) k) := Z k r s f (U g)

private theorem W (s : ℕ) {a d b c m n u v : ℕ} {k r : ℕ}
    (f : Aug a b c r m (k+s) n) (g : Aug d a c s (k+r) u v) :
    Via g (Aug a (b+d) c (r+s) (m+u) k (n+v)) := Y k r s f (U g)
abbrev a:=@A 0
abbrev b:=@B 0
abbrev c:=@C 0
abbrev d:=@D 0
abbrev e:=@A 1
abbrev f:=@E 0
abbrev g:=@F 0
abbrev h:=@A 3
abbrev i:=@A 2
abbrev j:=@C 3
abbrev k:=@B 3
abbrev l:=@C 2
abbrev m:=@F 3
abbrev n:=@H 0
abbrev o:=@C 1
abbrev p:=@D 1
abbrev q:=@D 3
abbrev r:=@B 5
abbrev s:=@E 3
abbrev t:=@G 0
abbrev u:=@L 0
abbrev v:=@F 2
abbrev w:=@O 0
abbrev x:=@C 4
abbrev y:=@C 6
abbrev z:=@C 5

lemma m2:Aug 1 2 2 0 0 0 2:=matrix_leaf (by decide)
abbrev bX:=X 0 0 0 m2 (V m2)
abbrev aI:=a bX bX
lemma aC:Aug 2 2 3 0 3 3 0:=two_two_three
abbrev aE:=f aC aC
abbrev bB:=w aI aE
abbrev eW:=c aI aI
abbrev d1:=d aE aE
abbrev qR:=t eW d1
abbrev qS:=w bB qR
lemma j9:Aug 1 2 2 0 2 0 1:=matrix_leaf (by decide)
abbrev bY:=Z 2 0 0 (U (V (U j9))) (V (U j9))
abbrev aK:=u j9 bY
abbrev m3:=a bX aK
lemma hW:Aug 1 2 3 1 2 0 0:=matrix_leaf (by decide)
abbrev cF:=w hW aC
abbrev f8:=H 1 aC cF
abbrev cS:=f aK aK
abbrev vR:=f aI cS
abbrev vS:=G 1 cF cF
lemma pp6:Aug 1 5 5 0 10 0 3:=matrix_leaf (by decide)
abbrev dB:=a bY aK
abbrev d2:=t m2 bX
lemma vT:Aug 1 2 3 0 2 2 0:=matrix_leaf (by decide)
abbrev hX:=g vT aK
abbrev qT:=u d2 hX
abbrev Mg:=g dB qT
lemma dC:Aug 1 2 3 0 3 0 1:=matrix_leaf (by decide)
abbrev aG:=w dC aC
abbrev aZ:=n aC aG
abbrev cG:=g m3 aZ
abbrev pp7:=b pp6 cG
abbrev pp8:=t (b pp6 Mg) pp7
abbrev aL:=u j9 bX
abbrev bN:=a bX aL
lemma pp9:Aug 1 2 3 0 0 0 2:=matrix_leaf (by decide)
abbrev f9:=d pp9 aL
abbrev vU:=n d2 f9
abbrev eX:=b m2 m2
abbrev CN:=n eX aC
lemma Mh:Aug 1 3 3 0 6 0 1:=matrix_leaf (by decide)
abbrev eY:=X 6 0 0 (V Mh) Mh
abbrev Mi:=u aK eY
abbrev CO:=w CN Mi
lemma pqA:Aug 1 2 3 0 0 3 0:=matrix_leaf (by decide)
abbrev cH:=d pqA aL
abbrev m4:=u d2 cH
abbrev vV:=g bN m4
abbrev Mj:=b CO vV
lemma pqB:Aug 1 5 5 0 15 0 2:=matrix_leaf (by decide)
abbrev gA:=b pqB CO
abbrev aQ:=n aL aG
lemma CP:Aug 1 3 3 0 3 0 2:=matrix_leaf (by decide)
abbrev d3:=d CP hX
abbrev vW:=u cF d3
lemma pqC:Aug 1 2 2 1 1 0 0:=matrix_leaf (by decide)
abbrev kA:=d pqC j9
abbrev dD:=L 1 j9 kA
abbrev gB:=F 1 dC dD
abbrev aU:=d CP aG
abbrev CQ:=t gB aU
abbrev bC:=f aL aL
abbrev bZ:=t cH cH
abbrev vX:=t bC bZ
abbrev bO:=t aK aK
abbrev kB:=t hX hX
abbrev CR:=w bO kB
abbrev CS:=w aL cH
abbrev CT:=n aK hX
abbrev dE:=a bY bX
abbrev d4:=c dE dE
abbrev gC:=Z 1 0 1 (V (U j9)) (U kA)
abbrev cT:=Z 1 1 0 (V gC) (V (U d2))
abbrev kC:=t cT aE
abbrev d5:=u bX aC
abbrev bD:=f d5 bB
abbrev CU:=n bB bD
abbrev CV:=w aG d3
abbrev Mk:=d aQ CV
abbrev d6:=g dC aL
abbrev b0:=n aL d6
lemma Ml:Aug 1 3 3 0 0 0 3:=matrix_leaf (by decide)
abbrev b1:=b Ml d6
abbrev m5:=w f9 b1
abbrev vY:=d b0 m5
abbrev a0:=f aC aL
abbrev m6:=t hX aG
abbrev qU:=t a0 m6
abbrev d7:=t aG aG
abbrev dF:=w aE d7
abbrev kD:=f d2 d2
abbrev kE:=d kD kD
abbrev m7:=t eW kE
abbrev pqD:=t m7 m7
abbrev vZ:=H 1 aL gB
abbrev b2:=t Mh eY
abbrev m8:=u cH b2
abbrev hY:=w m2 eX
abbrev v0:=f hY hY
abbrev Mm:=d v0 bC
abbrev v1:=a eX eX
abbrev m9:=W 0 v1 aI
abbrev hZ:=a bY bY
abbrev aV:=c hZ hZ
abbrev h0:=d m9 aV
lemma ruR:Aug 1 2 2 0 4 0 0:=matrix_leaf (by decide)
abbrev qV:=u ruR eX
abbrev qW:=g pp9 qV
abbrev kF:=t d6 qW
abbrev Mn:=f kF kF
abbrev a1:=f bY bY
abbrev kG:=Z 0 0 0 (V eX) (V (U bX))
abbrev bP:=t a1 kG
abbrev v2:=u bP h0
abbrev dG:=u eY b2
lemma pqE:Aug 1 2 4 0 2 3 0:=matrix_leaf (by decide)
abbrev cI:=d pqE a1
abbrev cU:=t aG f9
abbrev v3:=w cI cU
abbrev b3:=u cH b1
abbrev nA:=t b3 m5
abbrev qX:=w kD bZ
abbrev nB:=t d2 d2
abbrev gD:=t f9 f9
abbrev qY:=w nB gD
abbrev pqF:=t qX qY
abbrev kH:=f a1 cS
lemma v4:Aug 1 3 4 0 6 2 0:=matrix_leaf (by decide)
abbrev nC:=p v4 cT
abbrev v5:=Z 1 0 0 (U (V bY)) (V bY)
abbrev Mo:=c dE v5
abbrev gE:=d kD bO
abbrev eZ:=d a0 a0
abbrev v6:=t aV eZ
abbrev b4:=f hZ a0
abbrev h1:=w d2 aK
abbrev nD:=w h1 m6
lemma CW:Aug 1 3 3 1 4 0 0:=matrix_leaf (by decide)
abbrev cV:=u CW aU
abbrev pqG:=w a1 h1
abbrev v7:=f bC cS
abbrev aJ:=n aC aE
abbrev pqH:=a cH hX
abbrev pqI:=d aJ pqH
abbrev d8:=f dD aL
abbrev b5:=t eY cH
abbrev h2:=F 1 vT gC
abbrev qZ:=u h2 d3
abbrev q0:=u hX (X 3 0 0 CP (V aG))
abbrev v8:=g vU q0
abbrev pqJ:=c v1 v1
abbrev Mp:=t pqJ d1
abbrev v9:=w aL qV
abbrev pqK:=f kG v9
lemma ruS:Aug 1 4 5 0 4 4 0:=matrix_leaf (by decide)
abbrev wA:=f eX eX
abbrev cJ:=d wA aI
lemma CX:Aug 1 4 4 0 12 0 1:=matrix_leaf (by decide)
abbrev CY:=X 12 0 0 (V CX) CX
abbrev gF:=b CX CY
abbrev e0:=t cJ gF
abbrev pqL:=g ruS e0
abbrev pqM:=f v1 aE
abbrev pqN:=t eY eY
abbrev e1:=c dB aQ
abbrev pqO:=c (a eX qV) vU
abbrev wB:=u m2 aC
abbrev nE:=Z 3 0 0 (V v5) (V (U wB))
abbrev dH:=d aI aI
abbrev pqP:=t nE dH
abbrev a7:=S 0 kA bX
abbrev wC:=d a7 a1
lemma ruT:Aug 1 4 4 0 8 0 2:=matrix_leaf (by decide)
abbrev d9:=b ruT nE
abbrev pqQ:=f aE nB
abbrev q1:=t cU cU
abbrev pqR:=t qY qY
abbrev bE:=f dD aC
abbrev CZ:=E 1 hZ bE
abbrev e2:=w aI nB
abbrev h3:=f bB bB
abbrev kI:=a kA bX
abbrev nF:=c kI aI
abbrev pqS:=a nF eW
abbrev gG:=a eW eW
abbrev dI:=d dE dE
lemma ruU:Aug 1 2 4 0 0 4 0:=matrix_leaf (by decide)
abbrev dJ:=g ruU aE
abbrev gH:=a dH dH
abbrev q2:=b eW eW
abbrev pqT:=f qR qR
abbrev q3:=t bX bX
abbrev gI:=f q3 bO
abbrev b6:=t aL aL
abbrev kJ:=t d6 d6
abbrev gJ:=w b6 kJ
abbrev pqU:=t gJ gJ
lemma Mq:Aug 1 6 6 0 18 0 3:=matrix_leaf (by decide)
abbrev C0:=a aK aL
abbrev pqV:=u wB nE
abbrev pqW:=g C0 pqV
abbrev Mr:=b Mq pqW
abbrev b7:=a b1 b1
abbrev kK:=f b1 b1
abbrev q4:=d b7 kK
abbrev C1:=c bN b0
abbrev pqX:=g vU b3
abbrev pqY:=b C1 pqX
abbrev pqZ:=f pqY pqY
abbrev nG:=d b0 b3
abbrev e3:=f aI bC
abbrev pq0:=d e3 qX
abbrev C2:=d a1 a1
abbrev pq1:=f h1 h1
abbrev nH:=w wA aE
abbrev kL:=f aE aE
abbrev b8:=f gC aK
abbrev wD:=E 1 aI b8
abbrev nI:=O 1 a1 bE
abbrev Ms:=f nI e2
abbrev nJ:=d e3 qY
abbrev eA:=w a0 b5
lemma ruV:Aug 1 2 4 0 0 0 2:=matrix_leaf (by decide)
abbrev nK:=g ruV aE
abbrev e4:=d bC bC
abbrev C3:=t cT b6
abbrev C4:=G 1 nK C3
abbrev q5:=t v9 m6
abbrev dK:=w f9 aU
abbrev q6:=t bZ gD
abbrev nL:=t d1 d1
abbrev nM:=H 1 aK h2
lemma pq2:Aug 1 3 9 0 3 8 0:=matrix_leaf (by decide)
abbrev nN:=a aU aU
abbrev dL:=a aU nN
abbrev pq3:=d pq2 dL
abbrev gK:=t bC gD
abbrev wE:=a b2 b1
abbrev eB:=a aG aG
abbrev gL:=f dE d4
abbrev wF:=d cS cS
abbrev pq4:=t wF d9
abbrev pq5:=d gL pq4
abbrev pq6:=t dF dF
abbrev q7:=c aJ aJ
abbrev h4:=u aE d1
abbrev pq7:=n m7 nJ
abbrev Mt:=t dH d9
abbrev q8:=a eW e3
abbrev wG:=t dH e4
abbrev kM:=f q3 b6
abbrev kN:=a dH kM
lemma ruW:Aug 1 9 9 0 36 0 5:=matrix_leaf (by decide)
abbrev pq8:=a dH gI
abbrev gM:=n bB cG
abbrev q9:=c pq8 gM
abbrev Mu:=t kE d1
abbrev Mv:=f bZ kB
abbrev pq9:=a b2 b2
abbrev prA:=c b7 nN
abbrev gN:=t dD aK
abbrev Mw:=E 1 q3 gN
abbrev nO:=f m3 vR
abbrev prB:=Z 1 0 0 (U (V (U aU))) (V (U b2))
abbrev rA:=w b6 d7
abbrev rB:=d dI nK
abbrev prC:=f qT qT
abbrev wH:=W 0 hZ a1
abbrev kO:=f m4 vU
lemma Mx:Aug 1 3 4 1 6 0 0:=matrix_leaf (by decide)
abbrev h5:=d Mx cI
abbrev C5:=t m9 eZ
lemma My:Aug 1 4 5 0 12 2 0:=matrix_leaf (by decide)
abbrev nP:=O 1 kG cT
abbrev C6:=B 1 My nP
abbrev wI:=t pqM Mp
abbrev wJ:=g aQ dG
abbrev wK:=a eY eY
lemma rC:Aug 1 3 6 0 3 5 0:=matrix_leaf (by decide)
abbrev h6:=n aK cS
abbrev Mz:=b rC h6
abbrev wL:=t aU b2
abbrev MA:=d pqA hY
abbrev prD:=a MA MA
abbrev C7:=c aJ prD
abbrev MB:=n wB nK
abbrev nQ:=d bE kD
abbrev kP:=b pqJ eW
lemma ruX:Aug 1 4 4 0 0 0 4:=matrix_leaf (by decide)
abbrev gO:=b ruX d1
abbrev rD:=u dJ gO
abbrev gP:=w kA bY
abbrev rE:=t gP wB
abbrev prE:=u rE rB
abbrev MC:=f m5 m5
abbrev C8:=f dK dK
abbrev e5:=d bC (f qV qV)
abbrev C9:=t cJ e5
abbrev gQ:=t cI cI
abbrev prF:=t m9 gQ
abbrev nR:=L 1 pqC kA
abbrev prG:=G 2 d2 nR
abbrev nS:=a aC hY
abbrev b9:=u dE CY
abbrev Da:=w nS b9
abbrev kQ:=a cH cH
abbrev prH:=c kQ kQ
abbrev wM:=w hX d3
abbrev prI:=f nH nH
abbrev MD:=w kG cI
abbrev wN:=t hY aL
abbrev nT:=w kG wN
abbrev e6:=w CN nH
abbrev ME:=n nH e6
abbrev MF:=n eX hY
abbrev wO:=g MF m4
abbrev MG:=g (n eX d2) qT
abbrev prJ:=a wO MG
lemma Db:Aug 1 4 4 1 9 0 0:=matrix_leaf (by decide)
abbrev h7:=b Db dJ
abbrev Dc:=G 1 dJ h7
abbrev e7:=c a7 dE
abbrev prK:=t Mj pq0
abbrev rF:=n d7 d1
abbrev bF:=a aG aE
lemma ruY:Aug 1 7 7 0 28 0 3:=matrix_leaf (by decide)
abbrev prL:=t qW b1
abbrev nU:=w dE dI
abbrev wP:=f cI wN
abbrev prM:=c aJ kQ
abbrev Dd:=b (g C0 wP) prM
abbrev h8:=H 1 aC gB
abbrev De:=b d4 d4
abbrev MH:=t e5 e5
abbrev rG:=f aU b1
abbrev prN:=d wE rG
abbrev prO:=n v5 nE
abbrev Df:=d b8 a0
abbrev MI:=f a1 bO
abbrev prP:=d MI rA
abbrev eC:=f aZ aZ
abbrev eD:=t d6 b1
abbrev Dg:=t d4 De
abbrev nV:=E 1 a1 b8
lemma prQ:Aug 1 5 6 1 20 0 0:=matrix_leaf (by decide)
abbrev prR:=b prQ e6
abbrev prS:=p e6 prR
abbrev wQ:=w dI De
abbrev Dh:=t e4 e4
abbrev prT:=f CS e2
abbrev nW:=t b8 v9
lemma prU:Aug 1 6 6 0 24 0 2:=matrix_leaf (by decide)
abbrev prV:=f d7 d7
abbrev Di:=O 1 aK cF
abbrev prW:=a gO gO
abbrev h9:=t bP dJ
abbrev prX:=u dJ h9
abbrev wR:=f cU cU
abbrev prY:=O 1 bE cV
abbrev prZ:=L 1 d2 h2
abbrev pr0:=F 1 dB prZ
abbrev pr1:=n gD kE
abbrev Dj:=a b1 b5
abbrev pr2:=f b5 b5
abbrev Dk:=d Mo m9
lemma MJ:Aug 1 5 5 0 20 0 1:=matrix_leaf (by decide)
abbrev pr3:=X 20 0 0 (V MJ) MJ
abbrev aR:=n bY a1
abbrev MK:=f b8 bO
abbrev iA:=f d3 aU
abbrev Dl:=f CN pqM
abbrev ML:=d CT wM
abbrev pr4:=F 1 hW dD
abbrev iB:=u cI gQ
abbrev nX:=S 0 b2 b2
abbrev pr5:=g Mz nX
abbrev pr6:=t gK gK
abbrev pr7:=u h1 d9
abbrev nY:=e bX gC
abbrev pr8:=d bD qS
abbrev pr9:=f Mu Mu
abbrev nZ:=w aZ dF
abbrev wS:=d nZ nZ
abbrev Dm:=f b3 b3
abbrev psA:=d MC Dm
abbrev MM:=D 2 vT nR
abbrev wT:=t dK dK
abbrev psB:=w nH Mp
abbrev MN:=b pqB MG
abbrev n0:=t cS d7
abbrev psC:=d a7 kG
abbrev MO:=n rG prA
abbrev a4:=w aK aG
abbrev Dn:=t gB b2
abbrev psD:=b MG CO
abbrev wU:=a d3 d3
lemma MP:Aug 1 3 5 0 3 4 0:=matrix_leaf (by decide)
abbrev rH:=E 1 dD dD
abbrev psE:=O 1 h1 kC
abbrev MQ:=e bY gC
abbrev wV:=t hY hY
abbrev rI:=f aE wV
abbrev MR:=f q0 b3
abbrev rJ:=f bZ bZ
abbrev MS:=f gN b6
abbrev psF:=f qU gK
abbrev Do:=d (f qV qW) m5
abbrev rK:=g a7 hZ
abbrev psG:=f cT wN
abbrev cW:=u wB dJ
abbrev wW:=w nK gO
abbrev Dp:=f eD eD
abbrev Dq:=f pqQ pqQ
abbrev MT:=f eC kO
abbrev psH:=a dJ dJ
abbrev rL:=d a0 v9
abbrev wX:=E 1 q3 b8
abbrev psI:=w qZ m8
abbrev MU:=w e2 C5
abbrev rM:=n b6 dI
abbrev gR:=c bF rM
abbrev wY:=a cH nB
abbrev n1:=u a4 gA
abbrev rN:=f a4 a4
abbrev rO:=n dK C8
abbrev wZ:=f kJ kJ
abbrev MV:=f CV CV
abbrev MW:=t wM wM
abbrev psJ:=f cH f9
abbrev w0:=f psJ nU
abbrev rP:=g aJ h4
abbrev iC:=t (d v0 v0) d1
abbrev MX:=u d9 pqP
abbrev Dr:=w m8 pp7
abbrev MY:=f (f gD gD) wR
abbrev psK:=w pqG Mt
abbrev rQ:=f cS cS
abbrev Ds:=t gF gF
abbrev psL:=n e2 Mg
abbrev w1:=f d7 kJ
lemma psM:Aug 1 7 7 0 35 0 2:=matrix_leaf (by decide)
abbrev MZ:=n b1 gD
abbrev rR:=u kF e5
abbrev psN:=w Dh qS
abbrev eE:=f bC bC
abbrev M0:=a e4 gJ
abbrev psO:=n gK vY
abbrev psP:=w q1 Mu
abbrev M1:=f nB nB
abbrev w2:=n bC eW
abbrev n2:=a e4 e4
abbrev psQ:=a e5 e5
abbrev w3:=f eE eE
abbrev M2:=f v7 v7
abbrev iD:=a b1 bZ
abbrev Dt:=d rF MX
abbrev psR:=f d8 cS
abbrev M3:=f gO gO
abbrev psS:=a cH h1
abbrev psT:=n cI bP
abbrev psU:=f h9 h9
abbrev w4:=n m6 d9
abbrev psV:=n aU d7
abbrev M4:=n kJ eZ
abbrev w5:=Z 1 0 0 (V (U aU)) (U (V (U aU)))
abbrev M5:=E 1 kI d8
abbrev e8:=f a4 b4
abbrev M6:=n e2 vV
abbrev psW:=c kN M6
abbrev iE:=t b5 b5
abbrev kR:=n e3 C1
abbrev psX:=d wA wA
abbrev M7:=a cG bD
abbrev kS:=n b6 dH
abbrev M8:=c wY kS
abbrev n3:=a cU gD
abbrev M9:=n kO q7
abbrev psY:=d rG rG
abbrev gS:=f b6 b6
abbrev e9:=f gS bD
abbrev Du:=n vX nG
abbrev Dv:=t prL prL
abbrev psZ:=a h9 h9
abbrev ps0:=t qW qW
lemma Dw:Aug 1 10 10 0 60 0 4:=matrix_leaf (by decide)
abbrev ps1:=a vY vY
abbrev Na:=a cG cG
abbrev rS:=t h4 Dh
abbrev Nb:=t d1 q2
abbrev cX:=f aJ gS
abbrev kT:=f aE dH
abbrev rT:=f kT kT
abbrev Dx:=n cX rT
abbrev ps2:=t (u qS pr8) (t psA psA)
abbrev Dy:=L 1 bO h7
abbrev Nc:=w rH pqN
abbrev ps3:=u hY MA
abbrev cY:=a d6 d6
abbrev ps4:=u kF rL
abbrev eF:=u bO wF
abbrev Nd:=n kJ e4
abbrev ps5:=g MZ Nd
abbrev Nf:=d (f v1 v0) qX
abbrev ps6:=t Do Nf
abbrev w6:=f v0 aE
abbrev Ng:=t b2 b2
abbrev w7:=d w6 iE
abbrev Nh:=d prQ w7
abbrev ps7:=f b8 b6
abbrev Ni:=f nU eC
abbrev ps8:=f (t b5 cU) (t dG (w aG aU))
abbrev rU:=w gQ Dk
abbrev fA:=f aZ gI
abbrev ps9:=f h9 (t C2 nE)
abbrev Nj:=f gI gI
abbrev ptA:=t qY wG
abbrev ptB:=f wV wV
abbrev Nk:=f ps3 m4
abbrev rV:=w (t aU aU) q1
abbrev w8:=t C2 rL
abbrev Dz:=w iA w1
abbrev rW:=n aU cU
abbrev ptC:=t rL rL
abbrev w9:=c nX nX
abbrev xA:=H 1 b6 rK
lemma ruZ:Aug 1 2 4 0 4 0 1:=matrix_leaf (by decide)
lemma ptD:Aug 1 3 4 0 3 3 0:=matrix_leaf (by decide)
abbrev DA:=t nZ (w gI (t nE d9))
abbrev Nl:=n Dk (t aV gQ)
abbrev ptE:=a eZ dF
abbrev ptF:=n h0 prF
abbrev ptG:=f b3 qY
abbrev DB:=t Dm pqU
abbrev ptH:=d wZ wZ
abbrev ptI:=u gN d9
abbrev rX:=w m5 gJ
lemma ru0:Aug 1 4 8 0 12 5 0:=matrix_leaf (by decide)
abbrev DC:=f dI dI
abbrev ptJ:=f w8 C9
abbrev ptK:=a rK dH
abbrev Nm:=a dI dI
abbrev n4:=n cU wR
abbrev ptL:=w wE (d wE wE)
abbrev xB:=O 1 a1 cT
abbrev ptM:=f cW (f CS CS)
abbrev ptN:=a b5 m8
abbrev ptO:=w Mt Mj
abbrev ptP:=H 1 e2 pr0
abbrev gT:=a bP (w a1 cI)
abbrev Nn:=a cJ cJ
lemma DD:Aug 1 4 6 0 12 3 0:=matrix_leaf (by decide)
abbrev ptQ:=d (f (a q2 q2) (f wG wG)) (w pqD (t nJ nJ))
abbrev bG:=a d6 bC
abbrev n5:=f a4 bB
abbrev rY:=f rM n5
abbrev xC:=f vX vX
abbrev xD:=f gK gK
abbrev No:=f Du psO
abbrev xE:=f e3 e3
abbrev Np:=f dJ dJ
abbrev Nq:=f gH h3
abbrev kU:=f bB b4
abbrev fB:=f Nm kU
abbrev ptR:=f Nq fB
abbrev xF:=a b5 b5
abbrev gU:=f gI cG
abbrev rZ:=f gM gM
abbrev xG:=f cX cX
abbrev ptS:=f rJ Dm
abbrev Nr:=n dH bB
abbrev xH:=f Nr e9
abbrev Ns:=f M6 (n (w aI kD) (g bN vU))
abbrev ptT:=n Ns (c (a gI kM) MT)
abbrev Nt:=f kM vV
abbrev ptU:=E 1 xA (E 1 CS nI)
abbrev Nu:=f kL kL
abbrev Nv:=c (a bP MD) psL
abbrev xI:=f kO kO
abbrev ptV:=f CU xI
abbrev n6:=f bD q7
abbrev ptW:=f n6 n6
abbrev ptX:=f m5 qX
abbrev Nw:=o gT (H 1 bB (o dB h8))
abbrev DE:=f h4 nZ
abbrev Nx:=E 1 (w pr4 b2) Dn
abbrev ptY:=w n3 (f q1 (t gD gD))
abbrev DF:=c (a e5 q5) (n gK Mk)
abbrev DG:=a bP bP
abbrev ptZ:=t prK prK
abbrev pt0:=f ptP psL
abbrev Ny:=e dI nV
abbrev pt1:=f q5 Mk
abbrev kV:=f q6 q6
abbrev pt2:=f h3 h3
abbrev r0:=a C1 C1
abbrev DH:=f e9 e9
lemma ru1:Aug 1 8 8 0 40 0 3:=matrix_leaf (by decide)
abbrev DI:=f b0 b0
abbrev pt3:=f eE DI
abbrev pt4:=f (f bO b6) pqV
abbrev Nz:=f cH cH
abbrev n7:=n cX gR
abbrev xJ:=a m8 b3
abbrev pt5:=u wI (d Dl psB)
abbrev NA:=f kQ cW
abbrev pt6:=f Nz M1
abbrev pt7:=G 1 (t pr4 d3) CQ
abbrev xK:=f h4 h4
lemma kW:Aug 1 2 5 0 5 0 1:=matrix_leaf (by decide)
lemma DJ:Aug 1 2 10 0 10 0 1:=matrix_leaf (by decide)
abbrev bH:=d DJ DJ
lemma xL:Aug 1 2 5 1 4 0 0:=matrix_leaf (by decide)
abbrev pt8:=d xL kW
abbrev cK:=S 0 pt8 bN
lemma gV:Aug 1 2 10 0 10 5 0:=matrix_leaf (by decide)
abbrev DK:=d gV gV
lemma pt9:Aug 1 2 20 0 30 5 0:=matrix_leaf (by decide)
abbrev puA:=d pt9 pt9
abbrev DL:=a MQ bN
abbrev r1:=S 0 DL bH
lemma iF:Aug 1 2 6 1 5 0 0:=matrix_leaf (by decide)
lemma fC:Aug 1 2 6 0 6 3 0:=matrix_leaf (by decide)
lemma xM:Aug 1 2 6 0 6 0 1:=matrix_leaf (by decide)
abbrev aM:=d xM xM
abbrev DM:=g iF h6
lemma ru2:Aug 1 2 6 0 2 5 0:=matrix_leaf (by decide)
abbrev r2:=a aK aK
lemma r3:Aug 1 2 20 0 20 10 0:=matrix_leaf (by decide)
abbrev NB:=f cG cG
abbrev dM:=S 0 dD aL
abbrev NC:=d dM aR
abbrev fD:=S 0 aL aL
abbrev cZ:=W 0 fD aR
abbrev DN:=g aR cZ
lemma puB:Aug 1 3 8 0 16 0 1:=matrix_leaf (by decide)
abbrev puC:=b puB puB
abbrev ND:=n d5 Na
lemma NE:Aug 1 2 5 0 4 3 0:=matrix_leaf (by decide)
lemma puD:Aug 1 5 8 0 32 0 1:=matrix_leaf (by decide)
abbrev NF:=b puD puD
lemma NG:Aug 1 6 9 0 36 3 0:=matrix_leaf (by decide)
lemma r4:Aug 1 3 9 0 18 0 1:=matrix_leaf (by decide)
abbrev fE:=b r4 r4
abbrev gW:=d r4 fE
abbrev aN:=a aJ aJ
abbrev aD:=n aC aN
lemma NH:Aug 1 2 4 1 3 0 0:=matrix_leaf (by decide)
lemma ru3:Aug 1 2 4 0 4 2 0:=matrix_leaf (by decide)
lemma ru4:Aug 1 3 5 0 6 3 0:=matrix_leaf (by decide)
lemma ru5:Aug 1 5 6 0 12 0 3:=matrix_leaf (by decide)
abbrev eG:=a d5 MF
lemma r5:Aug 1 4 10 0 10 0 3:=matrix_leaf (by decide)
abbrev puE:=d eG eG
lemma ru6:Aug 1 3 48 0 96 0 1:=matrix_leaf (by decide)
lemma iG:Aug 1 3 5 0 9 2 0:=matrix_leaf (by decide)
abbrev NI:=L 2 cF vS
abbrev kX:=m aJ NI
lemma NJ:Aug 1 5 6 0 5 5 0:=matrix_leaf (by decide)
abbrev r6:=u kW e1
lemma ru7:Aug 1 6 10 0 18 7 0:=matrix_leaf (by decide)
abbrev xN:=p iF iF
abbrev eH:=v iF xN
abbrev kY:=m xM eH
abbrev xO:=m fC kY
lemma r7:Aug 1 3 6 0 9 3 0:=matrix_leaf (by decide)
lemma r8:Aug 1 2 6 0 4 4 0:=matrix_leaf (by decide)
abbrev NK:=Z 1 0 0 (U (V bY)) a1
abbrev puF:=d r8 NK
abbrev n8:=v hW nR
abbrev fF:=L 3 dC n8
abbrev kZ:=H 3 aC fF
abbrev DO:=a kZ eB
abbrev puG:=a b7 b7
abbrev xP:=d iF fC
lemma puH:Aug 1 4 10 0 24 4 0:=matrix_leaf (by decide)
abbrev aW:=d DJ gV
abbrev eI:=d aW eG
abbrev xQ:=w aR b9
abbrev NL:=a (g dM b9) xQ
lemma puI:Aug 1 4 10 0 20 5 0:=matrix_leaf (by decide)
lemma NM:Aug 1 4 10 0 20 0 2:=matrix_leaf (by decide)
abbrev NN:=b puI NM
abbrev bQ:=S 0 bN bN
abbrev cA:=W 0 bQ aW
abbrev xR:=g aW cA
abbrev puJ:=g aW xR
abbrev DP:=w gP d4
abbrev DQ:=f m6 m6
abbrev DR:=d fC fC
abbrev fG:=m fC eH
abbrev k0:=s DR fG
lemma puK:Aug 1 6 10 0 30 0 3:=matrix_leaf (by decide)
abbrev k1:=H 3 aC n8
abbrev NO:=a k1 b0
lemma NP:Aug 1 3 10 0 0 0 3:=matrix_leaf (by decide)
lemma ru8:Aug 1 3 10 0 0 10 0:=matrix_leaf (by decide)
abbrev bR:=b NP ru8
abbrev r9:=n aC cY
lemma ru9:Aug 1 3 12 0 0 0 3:=matrix_leaf (by decide)
lemma rvA:Aug 1 3 12 0 0 12 0:=matrix_leaf (by decide)
abbrev bS:=b ru9 rvA
abbrev puL:=s eC (m fC fG)
lemma puM:Aug 1 5 6 0 0 0 5:=matrix_leaf (by decide)
abbrev puN:=b puM puM
abbrev NQ:=a kH kH
lemma puO:Aug 1 6 10 0 42 3 0:=matrix_leaf (by decide)
lemma rvB:Aug 1 2 10 0 8 6 0:=matrix_leaf (by decide)
abbrev puP:=n e7 cZ
lemma puQ:Aug 1 5 6 0 15 3 0:=matrix_leaf (by decide)
lemma DS:Aug 1 2 10 1 9 0 0:=matrix_leaf (by decide)
abbrev puR:=d DS gV
abbrev puS:=S 0 puR aW
lemma DT:Aug 1 2 20 0 20 0 1:=matrix_leaf (by decide)
abbrev DU:=d DT r3
lemma rvC:Aug 1 6 10 0 30 5 0:=matrix_leaf (by decide)
abbrev n9:=n dD a0
lemma iH:Aug 1 2 8 0 8 4 0:=matrix_leaf (by decide)
abbrev oA:=a bO bO
lemma NR:Aug 1 6 8 0 30 3 0:=matrix_leaf (by decide)
abbrev puT:=b NR NR
abbrev DV:=Z 1 0 0 (U (V bY)) aR
abbrev puU:=f kQ bD
abbrev k2:=a b4 b4
abbrev NS:=c aW k2
abbrev oB:=f fF b6
lemma rvD:Aug 1 10 12 0 60 0 5:=matrix_leaf (by decide)
abbrev NT:=p xL xL
abbrev DW:=F 4 xL (l NT NT)
abbrev NU:=L 5 kW DW
abbrev puV:=f NU kO
lemma rvE:Aug 1 6 10 0 0 10 0:=matrix_leaf (by decide)
lemma rvF:Aug 1 6 10 0 0 0 6:=matrix_leaf (by decide)
abbrev aB:=a aE aE
abbrev aA:=n aC aB
abbrev xS:=d aA aA
abbrev DX:=g aA xS
lemma rvG:Aug 1 2 10 0 0 10 0:=matrix_leaf (by decide)
lemma rvH:Aug 1 2 10 0 0 0 2:=matrix_leaf (by decide)
abbrev puW:=g rvH aA
abbrev sA:=a a4 a4
abbrev puX:=g gV sA
abbrev c0:=S 0 nY bN
abbrev DY:=o c0 c0
abbrev NV:=l c0 DY
abbrev puY:=g iF gL
abbrev sB:=c a7 v5
lemma gX:Aug 1 6 6 0 6 0 5:=matrix_leaf (by decide)
abbrev xT:=O 3 r7 kX
abbrev fH:=u dC aQ
abbrev NW:=m nS oB
lemma puZ:Aug 1 7 10 0 35 5 0:=matrix_leaf (by decide)
lemma DZ:Aug 1 4 6 0 16 2 0:=matrix_leaf (by decide)
abbrev k3:=u dC aA
lemma rvI:Aug 1 3 24 0 0 0 3:=matrix_leaf (by decide)
lemma rvJ:Aug 1 3 24 0 0 24 0:=matrix_leaf (by decide)
abbrev pu0:=b rvI rvJ
abbrev NX:=a aQ aQ
lemma rvK:Aug 1 3 13 0 0 0 3:=matrix_leaf (by decide)
lemma rvL:Aug 1 3 13 0 0 13 0:=matrix_leaf (by decide)
abbrev c1:=b rvK rvL
abbrev NY:=a kZ cY
lemma rvM:Aug 1 3 8 0 0 0 3:=matrix_leaf (by decide)
lemma rvN:Aug 1 3 8 0 0 8 0:=matrix_leaf (by decide)
abbrev aX:=b rvM rvN
abbrev pu1:=a a0 aX
abbrev pu2:=a nX b7
lemma NZ:Aug 1 4 11 0 11 0 3:=matrix_leaf (by decide)
lemma N0:Aug 1 4 5 0 10 0 2:=matrix_leaf (by decide)
lemma N1:Aug 1 4 6 0 6 0 3:=matrix_leaf (by decide)
abbrev N2:=c fD fD
abbrev xU:=a cZ cW
abbrev D0:=f n0 n0
abbrev k4:=e n9 n9
lemma pu3:Aug 1 3 24 0 48 8 0:=matrix_leaf (by decide)
lemma N3:Aug 1 3 24 0 48 0 1:=matrix_leaf (by decide)
lemma rvO:Aug 1 5 10 0 20 0 3:=matrix_leaf (by decide)
lemma N4:Aug 1 5 13 0 39 0 2:=matrix_leaf (by decide)
abbrev pu4:=b N4 N4
abbrev N5:=b N4 pu4
lemma cL:Aug 1 2 7 0 7 0 1:=matrix_leaf (by decide)
abbrev eJ:=a aC q3
abbrev bT:=g cL eJ
lemma pu5:Aug 1 5 5 0 0 0 5:=matrix_leaf (by decide)
abbrev N6:=L 3 dC fF
abbrev oC:=u kW kU
abbrev pu6:=f oC oC
abbrev k5:=u hW aZ
abbrev pu7:=F 1 ru2 k5
lemma k6:Aug 1 3 9 0 18 3 0:=matrix_leaf (by decide)
abbrev iI:=d k6 (b k6 k6)
lemma cB:Aug 1 2 9 0 9 0 1:=matrix_leaf (by decide)
abbrev gY:=a q3 d5
abbrev bU:=g cB gY
abbrev pu8:=d iI iI
lemma fI:Aug 1 2 11 0 11 0 1:=matrix_leaf (by decide)
abbrev iJ:=a d5 DR
lemma xV:Aug 1 3 10 0 15 5 0:=matrix_leaf (by decide)
abbrev pu9:=g xV (b r5 (c eG eG))
lemma pvA:Aug 1 3 5 0 5 0 2:=matrix_leaf (by decide)
lemma D1:Aug 1 3 5 1 8 0 0:=matrix_leaf (by decide)
lemma pvB:Aug 1 2 18 0 0 18 0:=matrix_leaf (by decide)
lemma rvP:Aug 1 2 18 0 0 0 2:=matrix_leaf (by decide)
abbrev a2:=a aB aB
abbrev aH:=n aC a2
abbrev k7:=g pvB (g rvP aH)
lemma rvQ:Aug 1 2 23 0 22 12 0:=matrix_leaf (by decide)
abbrev N7:=T 2 bX nR
abbrev pvC:=a N7 aM
lemma N8:Aug 1 2 12 0 12 0 1:=matrix_leaf (by decide)
abbrev fJ:=d N8 N8
lemma rvR:Aug 1 3 23 0 33 12 0:=matrix_leaf (by decide)
abbrev D2:=H 3 aC k1
abbrev N9:=H 3 aC D2
abbrev pvD:=d iF xM
abbrev gZ:=S 0 pvD aM
abbrev Oa:=o gZ gZ
abbrev Ob:=l gZ Oa
lemma pvE:Aug 1 3 12 0 15 7 0:=matrix_leaf (by decide)
abbrev pvF:=a a0 aB
lemma xW:Aug 1 3 11 0 9 8 0:=matrix_leaf (by decide)
abbrev D3:=a b0 aJ
lemma D4:Aug 1 4 6 0 12 0 2:=matrix_leaf (by decide)
abbrev oD:=b DD D4
lemma pvG:Aug 1 4 6 0 0 0 4:=matrix_leaf (by decide)
abbrev k8:=n aC b0
abbrev pvH:=L 2 h2 (G 1 h2 h2)
lemma Oc:Aug 1 3 6 0 6 4 0:=matrix_leaf (by decide)
lemma pvI:Aug 1 3 6 0 6 0 2:=matrix_leaf (by decide)
lemma pvJ:Aug 1 3 12 0 12 8 0:=matrix_leaf (by decide)
lemma D5:Aug 1 3 12 0 12 0 2:=matrix_leaf (by decide)
abbrev pvK:=d pvJ (b D5 D5)
lemma rvS:Aug 1 3 12 0 9 9 0:=matrix_leaf (by decide)
lemma pvL:Aug 1 4 12 0 12 9 0:=matrix_leaf (by decide)
lemma rvT:Aug 1 4 12 0 12 0 3:=matrix_leaf (by decide)
lemma D6:Aug 1 2 8 0 8 0 1:=matrix_leaf (by decide)
abbrev aO:=d D6 D6
abbrev pvM:=a dM aM
lemma pvN:Aug 1 2 23 0 23 0 1:=matrix_leaf (by decide)
abbrev fK:=a gC aL
abbrev xX:=S 0 fK aM
abbrev bV:=u dC bF
abbrev cC:=u dC bV
abbrev pvO:=a bE aB
abbrev sC:=a f8 cY
abbrev pvP:=a sC aN
abbrev xY:=a aN aN
abbrev D7:=a aJ cY
lemma pvQ:Aug 1 2 5 0 2 4 0:=matrix_leaf (by decide)
abbrev D8:=G 1 gP gP
abbrev Od:=L 2 gP D8
abbrev Oe:=k DD Od
abbrev D9:=m pvI Oe
abbrev pvR:=t eZ Mm
lemma oE:Aug 1 4 6 0 18 0 1:=matrix_leaf (by decide)
abbrev dN:=b oE oE
abbrev pvS:=d dN dN
abbrev iK:=a DR nS
lemma rvU:Aug 1 2 23 0 10 18 0:=matrix_leaf (by decide)
abbrev eK:=T 1 bN fK
abbrev Ea:=f bO bO
lemma rvV:Aug 1 3 23 0 0 0 3:=matrix_leaf (by decide)
lemma rvW:Aug 1 3 23 0 0 23 0:=matrix_leaf (by decide)
lemma rvX:Aug 1 2 22 0 0 22 0:=matrix_leaf (by decide)
abbrev dO:=a aA aA
abbrev k9:=n aC dO
abbrev Of:=g rvG aA
abbrev oF:=a cZ cZ
lemma rvY:Aug 1 2 12 0 2 11 0:=matrix_leaf (by decide)
abbrev lA:=a cW cW
lemma pvT:Aug 1 4 7 0 21 0 1:=matrix_leaf (by decide)
abbrev xZ:=b pvT pvT
abbrev x0:=m r7 NI
lemma Eb:Aug 1 4 6 1 15 0 0:=matrix_leaf (by decide)
abbrev Og:=a bD bD
lemma pvU:Aug 1 2 12 0 10 7 0:=matrix_leaf (by decide)
lemma Oh:Aug 1 3 12 0 24 0 1:=matrix_leaf (by decide)
abbrev pvV:=b Oh Oh
abbrev pvW:=f cI cI
abbrev pvX:=g xP fH
lemma rvZ:Aug 1 5 25 0 75 0 2:=matrix_leaf (by decide)
lemma pvY:Aug 1 5 7 0 21 0 2:=matrix_leaf (by decide)
abbrev iL:=a fD aM
abbrev Ec:=f n5 n5
lemma Oi:Aug 1 4 12 0 24 0 2:=matrix_leaf (by decide)
abbrev Ed:=b Oi Oi
lemma Oj:Aug 1 4 24 0 48 0 2:=matrix_leaf (by decide)
abbrev oG:=a bC aJ
lemma x1:Aug 1 3 10 0 9 7 0:=matrix_leaf (by decide)
abbrev Ok:=b x1 oG
abbrev pvZ:=d Ok Ok
lemma Ol:Aug 1 2 3 0 3 2 0:=matrix_leaf (by decide)
abbrev Ee:=T 0 aU aU
abbrev sD:=a cV Ee
abbrev Ef:=a f8 b0
abbrev pv0:=e Ef Ef
abbrev Eg:=a (g DS bH) aA
abbrev oH:=e h8 h8
abbrev sE:=a aA bR
abbrev Om:=h aE kZ
lemma pv1:Aug 1 10 20 0 110 9 0:=matrix_leaf (by decide)
abbrev sF:=f gA gA
lemma x2:Aug 1 5 7 0 15 4 0:=matrix_leaf (by decide)
lemma oI:Aug 1 2 7 1 6 0 0:=matrix_leaf (by decide)
lemma pv2:Aug 1 8 10 0 40 5 0:=matrix_leaf (by decide)
lemma oJ:Aug 1 9 10 0 45 5 0:=matrix_leaf (by decide)
abbrev pv3:=a No No
abbrev fL:=d D6 iH
lemma g0:Aug 1 3 9 0 12 5 0:=matrix_leaf (by decide)
abbrev eL:=f aG aG
lemma x3:Aug 1 3 9 0 15 4 0:=matrix_leaf (by decide)
abbrev On:=b x3 x3
abbrev pv4:=d x3 On
lemma x4:Aug 1 2 11 1 10 0 0:=matrix_leaf (by decide)
lemma rv0:Aug 1 3 20 0 27 11 0:=matrix_leaf (by decide)
lemma Oo:Aug 1 2 10 0 6 7 0:=matrix_leaf (by decide)
abbrev pv5:=b pu5 (b pu5 pqX)
abbrev oK:=d iA iA
abbrev pv6:=a sA sA
abbrev sG:=g gV bR
abbrev sH:=a N6 aZ
abbrev x5:=a aZ aZ
lemma Eh:Aug 1 4 20 0 40 10 0:=matrix_leaf (by decide)
abbrev pv7:=f cT a0
abbrev cD:=T 0 aM aM
abbrev Op:=c cD cD
abbrev g1:=a h8 eB
abbrev Oq:=a aG aX
abbrev pv8:=a Oq aN
lemma rv1:Aug 1 5 11 0 0 0 5:=matrix_leaf (by decide)
lemma rv2:Aug 1 5 11 0 0 11 0:=matrix_leaf (by decide)
abbrev x6:=b rv1 rv2
lemma pv9:Aug 1 2 14 0 0 14 0:=matrix_leaf (by decide)
lemma pwA:Aug 1 2 14 0 0 0 2:=matrix_leaf (by decide)
abbrev Os:=g pwA aD
abbrev oL:=g pv9 Os
abbrev sI:=b NM NM
lemma rv3:Aug 1 6 12 0 36 0 3:=matrix_leaf (by decide)
lemma pwB:Aug 1 2 22 0 0 0 2:=matrix_leaf (by decide)
abbrev pwC:=g pwB k9
abbrev pwD:=g rvX pwC
abbrev Ot:=g fI (c iJ iJ)
lemma Ou:Aug 1 4 5 0 5 0 3:=matrix_leaf (by decide)
abbrev sJ:=n aC xY
lemma rv4:Aug 1 6 6 0 12 0 4:=matrix_leaf (by decide)
abbrev Ei:=Z 0 0 1 (V bY) (U gP)
lemma pwE:Aug 1 3 10 0 20 0 1:=matrix_leaf (by decide)
abbrev sK:=b pwE pwE
abbrev Ov:=O 3 aJ kX
lemma rv5:Aug 1 2 20 1 19 0 0:=matrix_leaf (by decide)
abbrev pwF:=d rv5 r3
lemma pwG:Aug 1 5 10 0 25 5 0:=matrix_leaf (by decide)
abbrev iM:=c fH fH
abbrev lB:=d sA sA
abbrev pwH:=b sG sG
abbrev pwI:=a w8 wG
abbrev Ow:=a h8 b0
lemma Ej:Aug 1 3 10 0 10 0 2:=matrix_leaf (by decide)
abbrev Ox:=b Ej Ej
abbrev Ek:=w aR DN
abbrev x7:=b puK rvC
lemma Oy:Aug 1 2 22 0 22 0 1:=matrix_leaf (by decide)
lemma x8:Aug 1 2 22 0 22 11 0:=matrix_leaf (by decide)
abbrev g2:=d Oy x8
abbrev Oz:=S 0 aR aR
lemma fM:Aug 1 2 12 0 12 6 0:=matrix_leaf (by decide)
abbrev dP:=d N8 fM
abbrev El:=S 0 xP aR
lemma rv6:Aug 1 2 24 0 24 0 1:=matrix_leaf (by decide)
lemma x9:Aug 1 2 24 0 24 12 0:=matrix_leaf (by decide)
abbrev yA:=d rv6 x9
abbrev OA:=a h8 cY
abbrev a5:=u dC eB
abbrev OB:=a f8 a5
abbrev dQ:=n aC bG
lemma OC:Aug 1 3 14 0 0 0 3:=matrix_leaf (by decide)
lemma rv7:Aug 1 3 14 0 0 14 0:=matrix_leaf (by decide)
abbrev c2:=b OC rv7
abbrev pwJ:=a eH cY
lemma Em:Aug 1 2 21 0 18 12 0:=matrix_leaf (by decide)
abbrev a8:=d cB cB
lemma En:Aug 1 2 18 0 18 0 1:=matrix_leaf (by decide)
lemma lC:Aug 1 2 18 0 18 9 0:=matrix_leaf (by decide)
abbrev g3:=d En lC
lemma rv8:Aug 1 7 18 0 0 0 7:=matrix_leaf (by decide)
lemma rv9:Aug 1 7 18 0 0 18 0:=matrix_leaf (by decide)
abbrev pwK:=b rv8 rv9
lemma rwA:Aug 1 3 9 0 0 0 3:=matrix_leaf (by decide)
lemma rwB:Aug 1 3 9 0 0 9 0:=matrix_leaf (by decide)
abbrev aP:=b rwA rwB
abbrev cM:=g cB bU
abbrev iN:=g cB cM
abbrev g4:=g cB iN
abbrev OD:=g cB g4
abbrev yB:=g cB OD
abbrev yC:=w cB yB
lemma OE:Aug 1 2 26 0 26 0 1:=matrix_leaf (by decide)
lemma OF:Aug 1 2 26 0 26 13 0:=matrix_leaf (by decide)
abbrev yD:=d OE OF
abbrev pwL:=a fK aM
abbrev yE:=f d8 bO
abbrev pwM:=d fM fM
abbrev yF:=a iJ pwM
lemma rwC:Aug 1 6 12 0 0 12 0:=matrix_leaf (by decide)
lemma rwD:Aug 1 6 12 0 0 0 6:=matrix_leaf (by decide)
lemma pwN:Aug 1 6 8 0 0 8 0:=matrix_leaf (by decide)
abbrev iO:=d fI fI
abbrev oM:=g fI iJ
abbrev oN:=g fI oM
abbrev pwO:=g fI oN
lemma pwP:Aug 1 2 12 1 11 0 0:=matrix_leaf (by decide)
lemma rwE:Aug 1 4 12 0 0 12 0:=matrix_leaf (by decide)
lemma rwF:Aug 1 4 12 0 0 0 4:=matrix_leaf (by decide)
lemma rwG:Aug 1 3 25 0 0 0 3:=matrix_leaf (by decide)
lemma rwH:Aug 1 3 25 0 0 25 0:=matrix_leaf (by decide)
abbrev pwQ:=b rwG rwH
lemma rwI:Aug 1 5 25 0 0 0 5:=matrix_leaf (by decide)
lemma rwJ:Aug 1 5 25 0 0 25 0:=matrix_leaf (by decide)
abbrev iP:=a eB eB
lemma rwK:Aug 1 5 5 0 5 0 4:=matrix_leaf (by decide)
lemma yG:Aug 1 5 9 0 9 0 4:=matrix_leaf (by decide)
lemma rwL:Aug 1 5 25 0 25 0 4:=matrix_leaf (by decide)
abbrev OG:=f b4 b4
abbrev pwR:=n a4 OG
abbrev Eo:=F 4 DS (i M5 M5)
abbrev pwS:=F 5 DJ Eo
abbrev pwT:=f e8 e8
abbrev OH:=n d5 oC
lemma oO:Aug 1 5 15 0 30 0 3:=matrix_leaf (by decide)
abbrev yH:=f bP bP
lemma rwM:Aug 1 4 6 0 4 5 0:=matrix_leaf (by decide)
lemma rwN:Aug 1 3 12 0 3 11 0:=matrix_leaf (by decide)
abbrev OI:=a Od cW
lemma pwU:Aug 1 4 11 0 22 0 2:=matrix_leaf (by decide)
abbrev pwV:=b pwU pwU
abbrev pwW:=c (b NP NP) aA
abbrev OJ:=g oE iC
abbrev eM:=b oE rI
abbrev Ep:=d oE eM
lemma OK:Aug 1 4 10 0 30 0 1:=matrix_leaf (by decide)
abbrev OL:=a r2 r2
abbrev pwX:=a OL OL
abbrev oP:=S 0 bN aM
abbrev sL:=f eL eL
lemma Er:Aug 1 6 11 0 33 0 3:=matrix_leaf (by decide)
lemma rwO:Aug 1 3 22 0 22 0 2:=matrix_leaf (by decide)
abbrev sM:=f iA iA
abbrev OM:=a e1 e1
lemma rwP:Aug 1 5 13 0 0 0 5:=matrix_leaf (by decide)
lemma rwQ:Aug 1 5 13 0 0 13 0:=matrix_leaf (by decide)
abbrev pwY:=b rwP rwQ
abbrev yI:=b puQ (w a4 n0)
lemma iQ:Aug 1 6 13 0 39 0 3:=matrix_leaf (by decide)
abbrev Es:=b iQ iQ
abbrev lD:=G 3 aG n8
abbrev Et:=O 3 v4 lD
abbrev pwZ:=G 3 (p a7 a7) Et
abbrev pw0:=O 5 bB pwZ
lemma ON:Aug 1 6 10 0 20 0 4:=matrix_leaf (by decide)
lemma rwR:Aug 1 5 12 0 0 0 5:=matrix_leaf (by decide)
lemma rwS:Aug 1 5 12 0 0 12 0:=matrix_leaf (by decide)
lemma rwT:Aug 1 5 7 0 0 0 5:=matrix_leaf (by decide)
lemma rwU:Aug 1 5 7 0 0 7 0:=matrix_leaf (by decide)
abbrev yJ:=b rwT rwU
abbrev pw1:=n bB yJ
abbrev pw2:=k D4 Od
abbrev pw3:=h (D 2 cS rH) pw2
lemma sN:Aug 1 2 12 0 6 9 0:=matrix_leaf (by decide)
abbrev OO:=E 1 b8 b8
abbrev pw4:=e nM nM
lemma pw5:Aug 1 3 10 0 12 6 0:=matrix_leaf (by decide)
abbrev OP:=q pw5 Om
lemma pw6:Aug 1 2 6 0 12 0 0:=matrix_leaf (by decide)
abbrev Eu:=d pw6 pw6
abbrev pw7:=a nS Eu
lemma pw8:Aug 1 2 13 0 24 1 0:=matrix_leaf (by decide)
abbrev pw9:=d pw8 pw8
abbrev oQ:=a pw7 pw9
abbrev pxA:=a D3 aD
abbrev pxB:=e cK cK
abbrev lE:=a bE eB
lemma dR:Aug 1 2 13 0 13 0 1:=matrix_leaf (by decide)
abbrev g5:=d dR dR
lemma OQ:Aug 1 6 12 0 12 0 5:=matrix_leaf (by decide)
abbrev g6:=O 3 aE lD
abbrev yK:=L 3 aE g6
abbrev OR:=h dF yK
abbrev sO:=b D1 iG
abbrev eN:=f aQ aQ
lemma rwV:Aug 1 4 20 0 48 8 0:=matrix_leaf (by decide)
abbrev aY:=a aL fD
abbrev bI:=a aY aY
abbrev pxC:=a aY bH
abbrev pxD:=T 1 a8 cK
abbrev iR:=S 0 aI bN
abbrev Ev:=a iR bH
abbrev fN:=a bE aQ
abbrev lF:=a fN oG
abbrev pxE:=a fN aA
abbrev dS:=a aE b0
abbrev g7:=a dS aA
abbrev iS:=a aP aA
abbrev Ew:=a rE wH
lemma rwW:Aug 1 2 38 0 0 38 0:=matrix_leaf (by decide)
abbrev sP:=u dC aN
abbrev g8:=h aG kZ
abbrev pxF:=a aG a2
abbrev eO:=a k8 aA
abbrev OS:=L 3 v4 Et
abbrev lG:=h d1 OS
abbrev pxG:=a lG xS
abbrev yL:=a a5 aN
abbrev yM:=e cJ CZ
lemma rwX:Aug 1 4 9 0 18 0 2:=matrix_leaf (by decide)
abbrev oR:=d En En
abbrev iT:=a a8 bQ
abbrev yN:=T 1 a8 c0
lemma oS:Aug 1 2 19 0 19 0 1:=matrix_leaf (by decide)
abbrev pxH:=d oS oS
abbrev pxI:=c bI bI
lemma rwY:Aug 1 4 19 0 0 19 0:=matrix_leaf (by decide)
lemma rwZ:Aug 1 4 19 0 0 0 4:=matrix_leaf (by decide)
abbrev Ex:=a (E 1 aI d8) kM
lemma rw0:Aug 1 2 37 0 37 0 1:=matrix_leaf (by decide)
abbrev Ey:=a dE dE
abbrev pxJ:=i aI N7
abbrev iU:=a bE b0
abbrev eP:=a iU aA
abbrev Ez:=S 0 aK aM
abbrev yO:=a cF eB
abbrev pxK:=a x5 x5
abbrev pxL:=a aH pxK
abbrev iV:=S 0 aY bH
abbrev pxM:=a iV iV
abbrev EA:=a cF bF
abbrev iW:=e aP EA
abbrev iX:=a aC Eu
abbrev c3:=b r4 k6
abbrev pxN:=g iX c3
lemma pxO:Aug 1 5 15 0 60 3 0:=matrix_leaf (by decide)
lemma pxP:Aug 1 2 9 0 18 0 0:=matrix_leaf (by decide)
abbrev OT:=d pxP pxP
abbrev OU:=a kR CU
abbrev EB:=a oC oC
abbrev yP:=a aY a8
abbrev lH:=a a5 aA
lemma pxQ:Aug 1 2 9 0 14 2 0:=matrix_leaf (by decide)
lemma rw1:Aug 1 2 38 0 0 0 2:=matrix_leaf (by decide)
lemma rw2:Aug 1 3 18 0 0 0 3:=matrix_leaf (by decide)
lemma rw3:Aug 1 3 18 0 0 18 0:=matrix_leaf (by decide)
abbrev c4:=b rw2 rw3
abbrev lI:=e aP lE
abbrev pxR:=e c4 lI
abbrev OV:=a fN bR
abbrev OW:=e OV OV
abbrev eQ:=S 0 b5 b3
abbrev sQ:=S 0 eQ eQ
abbrev iY:=a b3 b3
abbrev OX:=S 0 eQ iY
abbrev pxS:=a dS dS
lemma rw4:Aug 1 3 19 0 0 0 3:=matrix_leaf (by decide)
lemma rw5:Aug 1 3 19 0 0 19 0:=matrix_leaf (by decide)
abbrev bJ:=b rw4 rw5
abbrev oT:=a a0 a0
lemma rw6:Aug 1 3 11 0 0 0 3:=matrix_leaf (by decide)
lemma rw7:Aug 1 3 11 0 0 11 0:=matrix_leaf (by decide)
abbrev bW:=b rw6 rw7
abbrev EC:=a oT bW
abbrev pxT:=a EC EC
lemma rw8:Aug 1 2 19 0 14 12 0:=matrix_leaf (by decide)
lemma sR:Aug 1 5 7 0 25 2 0:=matrix_leaf (by decide)
lemma ED:Aug 1 5 9 0 5 8 0:=matrix_leaf (by decide)
abbrev OY:=n d5 yJ
lemma rw9:Aug 1 4 9 0 4 8 0:=matrix_leaf (by decide)
lemma rxA:Aug 1 4 4 0 4 0 3:=matrix_leaf (by decide)
abbrev sS:=S 0 kP C9
abbrev OZ:=b r5 r5
abbrev oU:=a g6 rA
lemma pxU:Aug 1 2 9 0 8 5 0:=matrix_leaf (by decide)
abbrev EE:=a a7 bN
abbrev O0:=o EE EE
abbrev pxV:=Z 12 0 0 (U (V (U cJ))) (V (U e5))
abbrev O1:=a pxV pxV
abbrev sT:=f eH h6
lemma rxB:Aug 1 3 5 0 15 0 0:=matrix_leaf (by decide)
abbrev yQ:=Z 0 0 0 (U (V (U Ml))) (d rxB ps3)
abbrev O2:=f yQ yQ
abbrev pxW:=b sT O2
abbrev a3:=f a0 a0
abbrev pxX:=m xM kY
abbrev pxY:=s a3 pxX
lemma lJ:Aug 1 6 9 0 9 0 5:=matrix_leaf (by decide)
abbrev pxZ:=b lJ (b lJ lJ)
lemma rxC:Aug 1 10 18 0 90 0 5:=matrix_leaf (by decide)
lemma px0:Aug 1 5 18 0 54 0 2:=matrix_leaf (by decide)
abbrev sU:=a cK bH
abbrev px1:=p sU sU
abbrev iZ:=f DI kO
abbrev yR:=a bQ bH
abbrev px2:=a cA Of
lemma c5:Aug 1 2 9 0 6 6 0:=matrix_leaf (by decide)
lemma fO:Aug 1 3 9 0 9 6 0:=matrix_leaf (by decide)
lemma lK:Aug 1 3 9 0 9 0 2:=matrix_leaf (by decide)
abbrev oV:=b fO lK
abbrev fP:=g c5 oV
abbrev sV:=s a3 xO
lemma px3:Aug 1 5 9 0 20 5 0:=matrix_leaf (by decide)
abbrev px4:=b px3 gM
abbrev sW:=a dQ aA
abbrev px5:=a g7 g7
abbrev aF:=S 0 aY aY
abbrev px6:=a iR bQ
abbrev lL:=u dC aB
abbrev EF:=a lL bR
abbrev yS:=e a8 c0
abbrev EG:=a Mw e3
abbrev O3:=b lK lK
abbrev dT:=d lK O3
abbrev px7:=f OJ OJ
abbrev px8:=d NV px7
lemma rxD:Aug 1 6 18 0 0 18 0:=matrix_leaf (by decide)
lemma rxE:Aug 1 6 18 0 0 0 6:=matrix_leaf (by decide)
abbrev px9:=t eM eM
abbrev pyA:=u oE px9
lemma sX:Aug 1 4 19 0 19 0 3:=matrix_leaf (by decide)
abbrev O4:=b sX sX
abbrev i0:=a Ez bQ
abbrev i1:=a a5 bR
lemma rxF:Aug 1 3 20 0 0 0 3:=matrix_leaf (by decide)
lemma rxG:Aug 1 3 20 0 0 20 0:=matrix_leaf (by decide)
abbrev EH:=b rxF rxG
lemma rxH:Aug 1 3 37 0 0 0 3:=matrix_leaf (by decide)
lemma rxI:Aug 1 3 37 0 0 37 0:=matrix_leaf (by decide)
abbrev pyB:=b rxH rxI
abbrev pyC:=a oT oG
lemma rxJ:Aug 1 3 38 0 0 0 3:=matrix_leaf (by decide)
lemma rxK:Aug 1 3 38 0 0 38 0:=matrix_leaf (by decide)
abbrev oW:=k N1 fG
abbrev O5:=h d1 oW
abbrev O6:=g kZ b7
lemma rxL:Aug 1 2 10 0 4 8 0:=matrix_leaf (by decide)
abbrev EI:=n a4 e8
abbrev pyD:=f b9 b9
lemma O7:Aug 1 5 9 0 27 0 2:=matrix_leaf (by decide)
abbrev pyE:=S 0 (S 0 gP aR) aW
abbrev pyF:=a aI fD
lemma g9:Aug 1 3 7 0 9 4 0:=matrix_leaf (by decide)
abbrev O8:=m g9 yK
abbrev pyG:=a EA bR
abbrev yT:=a wX e3
abbrev lM:=T 1 aL kI
lemma pyH:Aug 1 5 7 0 28 0 1:=matrix_leaf (by decide)
abbrev pyI:=a cG oC
lemma pyJ:Aug 1 10 14 0 84 0 4:=matrix_leaf (by decide)
abbrev EJ:=g pv9 aD
abbrev i2:=S 0 gP a1
abbrev O9:=o i2 i2
abbrev a6:=d cL cL
abbrev i3:=S 0 aM a6
abbrev yU:=S 0 i3 i3
abbrev pyK:=d oP oP
abbrev sY:=T 1 bN pvD
abbrev yV:=a sY oP
abbrev yW:=e oP gZ
abbrev pyL:=a lE bR
lemma lN:Aug 1 2 8 0 6 5 0:=matrix_leaf (by decide)
abbrev pyM:=e e7 e7
lemma Pa:Aug 1 5 10 0 35 3 0:=matrix_leaf (by decide)
abbrev aS:=S 0 a6 a6
lemma Pb:Aug 1 2 14 0 14 0 1:=matrix_leaf (by decide)
lemma oX:Aug 1 2 14 0 14 7 0:=matrix_leaf (by decide)
abbrev aT:=d Pb oX
abbrev hA:=W 0 aS aT
abbrev yX:=a hA EJ
abbrev Pc:=e lE lE
lemma rxM:Aug 1 7 11 0 0 0 7:=matrix_leaf (by decide)
lemma rxN:Aug 1 7 11 0 0 11 0:=matrix_leaf (by decide)
lemma sZ:Aug 1 3 15 0 21 8 0:=matrix_leaf (by decide)
abbrev Pd:=u dC aD
abbrev s0:=d sZ Pd
abbrev EK:=a h3 h3
lemma Pe:Aug 1 8 10 0 30 0 5:=matrix_leaf (by decide)
abbrev pyN:=n nY (c m3 CT)
lemma pyO:Aug 1 5 9 0 18 0 3:=matrix_leaf (by decide)
lemma pyP:Aug 1 9 14 0 27 11 0:=matrix_leaf (by decide)
abbrev EL:=c bU bU
abbrev Pf:=f EL yB
abbrev pyQ:=b pyP Pf
abbrev Pg:=a g8 lL
abbrev s1:=b fO oV
abbrev pyR:=b yG iN
abbrev pyS:=b yG pyR
abbrev pyT:=v fC xN
abbrev pyU:=l aM pyT
lemma rxO:Aug 1 7 9 0 0 0 7:=matrix_leaf (by decide)
lemma rxP:Aug 1 7 9 0 0 9 0:=matrix_leaf (by decide)
abbrev Ph:=b rxO rxP
abbrev cE:=T 1 aI nY
abbrev oY:=S 0 cE a8
lemma Pj:Aug 1 3 18 0 36 0 1:=matrix_leaf (by decide)
lemma EM:Aug 1 3 18 0 36 6 0:=matrix_leaf (by decide)
abbrev Pk:=b Pj EM
abbrev oZ:=u kW r6
abbrev EN:=n aQ e6
lemma rxQ:Aug 1 9 9 0 9 0 8:=matrix_leaf (by decide)
lemma pyV:Aug 1 7 20 0 70 10 0:=matrix_leaf (by decide)
lemma Pl:Aug 1 4 10 0 28 3 0:=matrix_leaf (by decide)
lemma Pm:Aug 1 2 20 0 10 15 0:=matrix_leaf (by decide)
abbrev s2:=n eJ rT
lemma pyW:Aug 1 7 8 0 28 4 0:=matrix_leaf (by decide)
abbrev pyX:=b pyW pyW
abbrev pyY:=d iK iK
abbrev pyZ:=u Di Mk
lemma i4:Aug 1 2 8 1 7 0 0:=matrix_leaf (by decide)
abbrev EO:=d i4 iH
abbrev Pn:=T 1 aR EO
abbrev py0:=o Pn Pn
abbrev EP:=a fF bC
lemma Po:Aug 1 3 8 0 12 4 0:=matrix_leaf (by decide)
abbrev py1:=b Po Po
abbrev py2:=c EP py1
abbrev py3:=h (X 18 0 0 (V Mq) Mq) py2
lemma rxR:Aug 1 3 34 0 0 0 3:=matrix_leaf (by decide)
lemma rxS:Aug 1 3 34 0 0 34 0:=matrix_leaf (by decide)
lemma rxT:Aug 1 3 17 0 0 0 3:=matrix_leaf (by decide)
lemma rxU:Aug 1 3 17 0 0 17 0:=matrix_leaf (by decide)
abbrev cN:=b rxT rxU
abbrev py4:=u hW aB
abbrev fQ:=a py4 aP
abbrev py5:=e cN fQ
abbrev i5:=a yO aP
abbrev o0:=S 0 bX bN
abbrev py6:=a o0 bH
lemma lO:Aug 1 2 17 0 17 0 1:=matrix_leaf (by decide)
abbrev i6:=d lO lO
abbrev hB:=S 0 a7 bN
abbrev yY:=S 0 hB a8
abbrev Pp:=e i6 yY
abbrev yZ:=Z 2 0 0 (U (V (U j9))) aM
abbrev Pq:=a yZ bH
abbrev s3:=a Pq bI
abbrev py7:=c bT bT
abbrev o1:=w cL py7
abbrev lP:=n bT o1
abbrev py8:=a o1 lP
lemma rxV:Aug 1 7 17 0 0 0 7:=matrix_leaf (by decide)
lemma rxW:Aug 1 7 17 0 0 17 0:=matrix_leaf (by decide)
abbrev py9:=b rxV rxW
lemma rxX:Aug 1 7 35 0 0 0 7:=matrix_leaf (by decide)
lemma rxY:Aug 1 7 35 0 0 35 0:=matrix_leaf (by decide)
abbrev pzA:=a py8 pwK
abbrev pzB:=a (a Pq Pq) s3
abbrev Pr:=e i6 oY
lemma y0:Aug 1 2 33 0 33 0 1:=matrix_leaf (by decide)
lemma s4:Aug 1 2 35 0 35 0 1:=matrix_leaf (by decide)
abbrev o2:=T 0 aI aI
abbrev o3:=a o2 a8
abbrev Ps:=a o3 o3
abbrev lQ:=T 0 aO aY
abbrev y1:=a lQ aF
abbrev hC:=T 0 aO iR
abbrev s5:=a hC aF
abbrev lR:=d aB aB
abbrev Pt:=d aH aH
lemma rxZ:Aug 1 2 69 0 20 59 0:=matrix_leaf (by decide)
abbrev pzC:=a hC hC
abbrev pzD:=a o3 bI
lemma Pu:Aug 1 2 35 0 14 28 0:=matrix_leaf (by decide)
abbrev pzE:=a aD aD
abbrev Pv:=n aC pzE
abbrev y2:=a aE Pv
abbrev s6:=a aG aD
abbrev y3:=e cF cF
abbrev EQ:=O 3 aZ g6
abbrev ER:=O 3 aJ EQ
lemma ES:Aug 1 2 18 0 12 12 0:=matrix_leaf (by decide)
abbrev i7:=a rK kH
abbrev ET:=e (o hB hB) i7
abbrev lS:=h bC k1
abbrev Pw:=a aQ bR
abbrev EU:=S 0 b5 bZ
abbrev pzF:=a EU dT
abbrev y4:=a xF dT
abbrev pzG:=a dT dT
abbrev y5:=e (a py6 py6) Pr
abbrev y6:=e aB fN
abbrev a9:=a cC cC
abbrev pzH:=a y6 a9
lemma rx0:Aug 1 2 34 0 0 34 0:=matrix_leaf (by decide)
lemma rx1:Aug 1 2 34 0 0 0 2:=matrix_leaf (by decide)
abbrev pzI:=g rx0 (g rx1 y2)
abbrev eR:=a aB dQ
abbrev pzJ:=a eR aH
abbrev i8:=S 0 EE a8
abbrev s7:=e lQ i8
abbrev EV:=e o3 oY
abbrev Px:=d aN aN
lemma pzK:Aug 1 5 10 0 10 8 0:=matrix_leaf (by decide)
lemma rx2:Aug 1 5 17 0 0 0 5:=matrix_leaf (by decide)
lemma rx3:Aug 1 5 17 0 0 17 0:=matrix_leaf (by decide)
lemma Py:Aug 1 2 34 0 34 0 1:=matrix_leaf (by decide)
lemma Pz:Aug 1 4 7 0 7 0 3:=matrix_leaf (by decide)
abbrev y7:=a e0 e0
abbrev o4:=T 0 kP kP
lemma lT:Aug 1 4 9 0 9 0 3:=matrix_leaf (by decide)
abbrev EW:=b lT lT
abbrev pzL:=d EW EW
abbrev PA:=a o4 pzL
lemma EX:Aug 1 4 18 0 18 0 3:=matrix_leaf (by decide)
abbrev PB:=b EX EX
lemma EY:Aug 1 3 17 0 17 0 2:=matrix_leaf (by decide)
abbrev pzM:=Z 12 0 0 (U (V (U e5))) (V (U e5))
abbrev y8:=u e5 pzM
abbrev PC:=a y8 y8
abbrev EZ:=a rH aZ
abbrev E0:=e EZ iU
abbrev pzN:=j bI E0
lemma pzO:Aug 1 5 18 0 18 0 4:=matrix_leaf (by decide)
abbrev PD:=b pzO pzO
abbrev c6:=e aX py4
abbrev pzP:=a c6 eR
abbrev pzQ:=e eR fQ
abbrev pzR:=e pzP pzQ
abbrev pzS:=a g8 cC
abbrev y9:=e hC yY
abbrev pzT:=p y9 y9
lemma PE:Aug 1 3 35 0 35 0 2:=matrix_leaf (by decide)
abbrev pzU:=b PE PE
abbrev pzV:=a r9 r9
abbrev pzW:=a pzV bJ
abbrev o5:=a fH bW
abbrev pzX:=e d8 d8
abbrev lU:=a cF aQ
abbrev zA:=a lU aP
lemma rx4:Aug 1 3 35 0 0 0 3:=matrix_leaf (by decide)
lemma rx5:Aug 1 3 35 0 0 35 0:=matrix_leaf (by decide)
abbrev pzY:=b rx4 rx5
abbrev o6:=a aQ aP
lemma rx6:Aug 1 4 17 0 0 17 0:=matrix_leaf (by decide)
lemma rx7:Aug 1 4 17 0 0 0 4:=matrix_leaf (by decide)
abbrev PF:=p lN i2
abbrev i9:=a d7 d7
abbrev zB:=a i9 gW
abbrev PG:=a hC oR
abbrev zC:=a e7 kH
abbrev pzZ:=a eO aH
abbrev pz0:=h lR lG
abbrev pz1:=a k3 xY
lemma pz2:Aug 1 6 34 0 102 0 3:=matrix_leaf (by decide)
lemma PH:Aug 1 6 17 0 51 0 3:=matrix_leaf (by decide)
abbrev PI:=b PH PH
abbrev pz3:=c cC cC
lemma jA:Aug 1 6 9 0 27 0 3:=matrix_leaf (by decide)
abbrev lV:=b jA jA
abbrev pz4:=g lC c4
lemma o7:Aug 1 6 35 0 105 0 3:=matrix_leaf (by decide)
abbrev zD:=b o7 o7
abbrev lW:=a bV aP
abbrev lX:=a aB aP
abbrev zE:=a yO cC
abbrev pz5:=a e8 EI
abbrev pz6:=a cG ND
lemma rx8:Aug 1 5 18 0 0 0 5:=matrix_leaf (by decide)
lemma rx9:Aug 1 5 18 0 0 18 0:=matrix_leaf (by decide)
abbrev E1:=a pz6 (b rx8 rx9)
abbrev pz7:=h cN E0
abbrev lY:=b pq2 dQ
abbrev s8:=b lT cM
abbrev pz8:=g fO s8
lemma pz9:Aug 1 2 39 0 39 0 1:=matrix_leaf (by decide)
abbrev s9:=a gY DK
abbrev pAA:=g pz9 (a s9 (d r3 r3))
abbrev PJ:=i eP Pc
lemma zF:Aug 1 3 39 0 39 0 2:=matrix_leaf (by decide)
abbrev PK:=a Ow aA
abbrev pAB:=a aA NX
abbrev fR:=a cC bR
abbrev zG:=a fR dO
abbrev hD:=T 1 bN dM
lemma E2:Aug 1 3 11 0 21 4 0:=matrix_leaf (by decide)
abbrev pAC:=E 5 NB Eo
abbrev PL:=o r1 r1
abbrev tA:=S 0 c0 bH
abbrev pAD:=f eN kO
abbrev pAE:=a pAD pAD
lemma ryA:Aug 1 4 11 0 16 7 0:=matrix_leaf (by decide)
abbrev pAF:=d E2 (b E2 E2)
lemma E3:Aug 1 2 21 0 21 0 1:=matrix_leaf (by decide)
abbrev E4:=a DK iJ
abbrev dU:=a gY OT
lemma PM:Aug 1 2 8 0 4 6 0:=matrix_leaf (by decide)
abbrev pAG:=d PM fL
abbrev jB:=g r4 iI
abbrev E5:=a jB jB
abbrev tB:=d bU iI
abbrev PN:=b O7 tB
abbrev PO:=o a7 a7
abbrev tC:=h aV (L 2 NH PO)
abbrev E6:=k lT tC
abbrev zH:=g fC a3
abbrev PP:=a a3 a3
abbrev pAH:=c bQ bQ
lemma pAI:Aug 1 3 21 0 42 7 0:=matrix_leaf (by decide)
lemma pAJ:Aug 1 6 21 0 63 0 3:=matrix_leaf (by decide)
abbrev pAK:=H 3 Nz NW
abbrev pAL:=f psD psD
abbrev PQ:=q DD Oe
lemma pAM:Aug 1 2 10 0 16 2 0:=matrix_leaf (by decide)
abbrev pAN:=a (d pAM pAM) iJ
abbrev pAO:=o hD hD
abbrev pAP:=i yT pAO
abbrev pAQ:=h aZ kZ
abbrev pAR:=n k1 e6
lemma PR:Aug 1 3 8 0 3 7 0:=matrix_leaf (by decide)
lemma ryB:Aug 1 2 21 0 16 13 0:=matrix_leaf (by decide)
abbrev pAS:=h aZ eH
abbrev pAT:=t q5 q5
lemma pAU:Aug 1 6 11 0 18 8 0:=matrix_leaf (by decide)
abbrev pAV:=H 3 eC sT
abbrev PS:=k pAU pAV
abbrev pAW:=m ES E0
abbrev lZ:=g c5 fP
abbrev PT:=a lZ lZ
abbrev jC:=d xV aA
abbrev pAX:=g xV (c jC jC)
abbrev PU:=a wM kK
lemma ryC:Aug 1 3 11 0 6 9 0:=matrix_leaf (by decide)
abbrev PV:=h b0 kZ
lemma pAY:Aug 1 10 17 0 85 0 5:=matrix_leaf (by decide)
lemma jD:Aug 1 3 9 0 6 7 0:=matrix_leaf (by decide)
abbrev tD:=g jD (u iG (f eA eA))
abbrev PW:=g g8 dT
abbrev dV:=b lJ g4
lemma PX:Aug 1 4 12 0 24 6 0:=matrix_leaf (by decide)
abbrev PY:=a nU b9
lemma pAZ:Aug 1 3 12 0 24 4 0:=matrix_leaf (by decide)
abbrev tE:=b Oh pAZ
lemma pA0:Aug 1 2 21 0 6 18 0:=matrix_leaf (by decide)
abbrev zI:=S 0 (a dB dB) iO
abbrev pA1:=a (a eB aA) a9
abbrev jE:=n dD aZ
abbrev tF:=T 1 aI pt8
abbrev E7:=e aO tF
abbrev zJ:=a aB r9
abbrev pA2:=a zJ a9
abbrev fS:=e aB iU
abbrev o8:=e lX fQ
lemma pA3:Aug 1 2 17 0 28 3 0:=matrix_leaf (by decide)
abbrev pA4:=a (d pA3 pA3) dU
abbrev c7:=S 0 kI aI
abbrev pA5:=o c7 c7
abbrev PZ:=f fG a3
abbrev o9:=T 1 aO cE
abbrev zK:=e bE bE
lemma P0:Aug 1 6 8 0 24 0 3:=matrix_leaf (by decide)
abbrev E8:=u kW oZ
abbrev zL:=f nU nU
abbrev pA6:=b yG (b yG yG)
lemma P1:Aug 1 6 14 0 42 0 3:=matrix_leaf (by decide)
abbrev E9:=b P1 P1
abbrev pA7:=c aD E9
abbrev hE:=S 0 m3 aM
abbrev pA8:=a bQ hE
abbrev Fa:=h aA PV
abbrev Fb:=d sN dP
abbrev pA9:=a c3 Fb
lemma pBA:Aug 1 5 9 0 15 6 0:=matrix_leaf (by decide)
abbrev pBB:=m c5 tC
abbrev Fc:=k pBA pBB
lemma pBC:Aug 1 5 9 0 10 7 0:=matrix_leaf (by decide)
abbrev Fd:=n d5 oZ
abbrev Fe:=b pBC Fd
lemma pBD:Aug 1 5 6 0 6 0 4:=matrix_leaf (by decide)
abbrev pBE:=k pBD xO
abbrev Ff:=u cB xH
abbrev zM:=a oT aA
abbrev hF:=a cN zM
lemma ryD:Aug 1 6 14 0 0 14 0:=matrix_leaf (by decide)
lemma ryE:Aug 1 6 14 0 0 0 6:=matrix_leaf (by decide)
abbrev pBF:=d aD aD
abbrev jF:=b jA lV
abbrev pBG:=s Mv EQ
lemma P2:Aug 1 3 11 0 11 0 2:=matrix_leaf (by decide)
abbrev P3:=u nS Da
lemma Fg:Aug 1 6 18 0 54 0 3:=matrix_leaf (by decide)
abbrev pBH:=b Fg Fg
abbrev fT:=a fN cC
abbrev pBI:=e cN fT
lemma ryF:Aug 1 4 8 0 16 0 2:=matrix_leaf (by decide)
lemma pBJ:Aug 1 4 17 0 34 0 2:=matrix_leaf (by decide)
abbrev P4:=b pBJ pBJ
abbrev P5:=p Pp Pp
abbrev pBK:=c lH lH
lemma zN:Aug 1 6 69 0 207 0 3:=matrix_leaf (by decide)
abbrev tG:=f fG eC
abbrev pA:=d aY aY
abbrev pBL:=B 1 D1 D1
abbrev pBM:=D 2 pBL pBL
abbrev Fh:=L 8 D1 (E 4 pBM pBM)
abbrev P6:=g r4 jB
abbrev pBN:=F 9 jA (F 9 jA (D 9 jA (d Fh P6)))
abbrev pBO:=i aQ y3
abbrev P7:=e bR g1
abbrev Fi:=d iH iH
abbrev hG:=a Fi gY
abbrev pBP:=g lO hG
abbrev pB:=g lO pBP
abbrev Fj:=H 3 d7 g6
lemma l0:Aug 1 3 8 0 9 5 0:=matrix_leaf (by decide)
abbrev P8:=d l0 bV
abbrev tH:=d lK bU
abbrev Fk:=c tH tH
abbrev hH:=T 1 aO EE
abbrev pBQ:=d P8 P8
lemma Fl:Aug 1 2 34 0 34 17 0:=matrix_leaf (by decide)
abbrev P9:=d Py Fl
lemma tI:Aug 1 2 9 1 8 0 0:=matrix_leaf (by decide)
abbrev Fm:=p tI tI
abbrev Qa:=i aB (v cB Fm)
abbrev pBR:=e Qa c6
abbrev jG:=a fF b0
abbrev Fn:=h aB jG
abbrev Qb:=e b4 psG
abbrev zO:=i b0 y3
lemma Fo:Aug 1 5 8 0 15 5 0:=matrix_leaf (by decide)
abbrev pBS:=b Fo (b Fo Fo)
abbrev pBT:=q g0 N9
abbrev Fp:=S 0 oP oP
lemma ryG:Aug 1 3 8 0 6 6 0:=matrix_leaf (by decide)
abbrev l1:=a fF a0
abbrev tJ:=k ryG l1
abbrev pBU:=e gB gB
abbrev pC:=d bU (b fO fO)
abbrev Qc:=a eC eC
abbrev pBV:=a nI dN
abbrev jH:=a eL eL
lemma ryH:Aug 1 2 42 0 42 21 0:=matrix_leaf (by decide)
abbrev Qd:=a oG bW
abbrev Fq:=g iF eL
abbrev hI:=g gV bH
abbrev Qe:=f r6 r6
abbrev Qf:=c hI Qe
abbrev Fr:=c aY aY
abbrev pBW:=m c5 sV
lemma ryI:Aug 1 3 21 0 0 0 3:=matrix_leaf (by decide)
lemma ryJ:Aug 1 3 21 0 0 21 0:=matrix_leaf (by decide)
abbrev Qg:=f bE wN
abbrev Qh:=b jA e9
lemma Fs:Aug 1 5 9 0 30 3 0:=matrix_leaf (by decide)
abbrev Ft:=b Fs Fs
abbrev pBX:=H 5 d5 DW
abbrev pBY:=H 5 d5 pBX
lemma bK:Aug 1 2 15 0 15 0 1:=matrix_leaf (by decide)
abbrev dW:=a eJ Fi
abbrev cO:=g bK dW
abbrev tK:=g bK cO
abbrev Qi:=g bK tK
abbrev pBZ:=g bK Qi
abbrev Fu:=a jE aB
lemma Qj:Aug 1 10 16 0 80 0 5:=matrix_leaf (by decide)
abbrev c8:=g cL bT
abbrev jI:=b Pz c8
abbrev tL:=T 0 aL dB
abbrev fU:=a aQ aA
lemma ryK:Aug 1 3 16 0 0 0 3:=matrix_leaf (by decide)
lemma ryL:Aug 1 3 16 0 0 16 0:=matrix_leaf (by decide)
abbrev dX:=b ryK ryL
lemma ryM:Aug 1 3 32 0 0 0 3:=matrix_leaf (by decide)
lemma ryN:Aug 1 3 32 0 0 32 0:=matrix_leaf (by decide)
abbrev tM:=a aM aY
abbrev zP:=a Ey Ey
abbrev tN:=S 0 a7 aI
abbrev pD:=S 0 tN aO
abbrev pB0:=a pD zP
abbrev dY:=a k8 aB
abbrev pB1:=a lU aB
abbrev Qk:=a bG aB
abbrev hJ:=a (e d6 d8) aB
abbrev tO:=n dD aJ
abbrev Fv:=a tO aX
abbrev tP:=a oT oT
abbrev Ql:=f gL gL
abbrev pB2:=d hI hI
lemma ryO:Aug 1 4 10 0 0 10 0:=matrix_leaf (by decide)
lemma ryP:Aug 1 4 10 0 0 0 4:=matrix_leaf (by decide)
abbrev bL:=S 0 o0 aO
lemma Qm:Aug 1 2 16 0 16 0 1:=matrix_leaf (by decide)
abbrev jJ:=d Qm Qm
abbrev pE:=a bF aX
abbrev zQ:=d bK bK
abbrev tQ:=a a7 aI
abbrev pF:=S 0 tQ aO
abbrev fV:=S 0 yZ aO
lemma Qn:Aug 1 8 15 0 45 0 5:=matrix_leaf (by decide)
abbrev l2:=a gB aQ
abbrev tR:=e l2 l2
abbrev Fw:=T 0 bZ bZ
lemma pB3:Aug 1 3 7 0 7 0 2:=matrix_leaf (by decide)
abbrev pB4:=T 0 iD EU
abbrev pB5:=a xF xF
abbrev pB6:=a jE aX
lemma pG:Aug 1 3 15 0 15 0 2:=matrix_leaf (by decide)
abbrev Fx:=b pG pG
abbrev tS:=d pG Fx
abbrev pB7:=a l2 aX
abbrev pB8:=e tR pB7
lemma ryQ:Aug 1 3 15 0 0 0 3:=matrix_leaf (by decide)
lemma ryR:Aug 1 3 15 0 0 15 0:=matrix_leaf (by decide)
abbrev eS:=b ryQ ryR
abbrev Qo:=a pD jJ
abbrev tT:=a a0 aP
abbrev l3:=a n5 xE
lemma ryS:Aug 1 5 16 0 0 0 5:=matrix_leaf (by decide)
lemma ryT:Aug 1 5 16 0 0 16 0:=matrix_leaf (by decide)
abbrev pB9:=b ryS ryT
abbrev pCA:=a e1 r0
lemma ryU:Aug 1 3 10 0 3 9 0:=matrix_leaf (by decide)
lemma Qp:Aug 1 4 8 0 8 0 3:=matrix_leaf (by decide)
abbrev Fy:=b Qp Qp
abbrev zR:=d pG dY
lemma ryV:Aug 1 7 15 0 0 0 7:=matrix_leaf (by decide)
lemma ryW:Aug 1 7 15 0 0 15 0:=matrix_leaf (by decide)
abbrev pCB:=e nQ nQ
abbrev zS:=a l2 aB
abbrev pCC:=d i4 D6
abbrev pH:=S 0 pCC aO
abbrev Fz:=u kW oL
abbrev Qq:=e a7 a7
abbrev Qr:=j Qq l1
abbrev Qs:=a yJ h3
lemma fW:Aug 1 3 7 0 6 5 0:=matrix_leaf (by decide)
abbrev Qt:=u iG C8
abbrev Qu:=g fW Qt
abbrev pCD:=L 3 aG lD
abbrev pCE:=m r7 pCD
abbrev pCF:=e zO OA
abbrev pCG:=g fI n6
abbrev Qv:=n nC lR
lemma l4:Aug 1 2 15 0 10 10 0:=matrix_leaf (by decide)
abbrev FA:=c bL bL
abbrev pCH:=c a5 a5
abbrev Qw:=f fG eE
lemma hK:Aug 1 3 15 0 15 10 0:=matrix_leaf (by decide)
abbrev FB:=b hK pG
lemma Qx:Aug 1 6 15 0 30 10 0:=matrix_leaf (by decide)
lemma ryX:Aug 1 6 15 0 30 0 4:=matrix_leaf (by decide)
lemma pCI:Aug 1 4 22 0 52 9 0:=matrix_leaf (by decide)
abbrev pCJ:=b pCI pCI
abbrev tU:=d eL eL
abbrev pCK:=n nW tU
abbrev pCL:=d oM oM
abbrev Qy:=a xB dN
lemma Qz:Aug 1 9 11 0 33 0 6:=matrix_leaf (by decide)
abbrev tV:=d bU bU
lemma QA:Aug 1 3 22 0 39 9 0:=matrix_leaf (by decide)
abbrev pCM:=b QA QA
lemma l5:Aug 1 2 16 0 16 8 0:=matrix_leaf (by decide)
abbrev pCN:=d l5 l5
abbrev zT:=a dW pCN
lemma ryY:Aug 1 2 32 0 32 16 0:=matrix_leaf (by decide)
abbrev pCO:=a m3 aO
abbrev zU:=k MP N6
abbrev pCP:=a (E 2 Dn Nc) xC
abbrev pCQ:=m iG zU
abbrev dZ:=a o2 o2
abbrev QB:=h bF l1
lemma FC:Aug 1 3 6 1 10 0 0:=matrix_leaf (by decide)
abbrev FD:=f wL wL
abbrev tW:=d eQ dL
abbrev pCR:=z DK Eo
abbrev pCS:=a (f pCR pt2) (b Qj Qj)
abbrev FE:=a gQ gQ
lemma QC:Aug 1 2 30 0 30 0 1:=matrix_leaf (by decide)
abbrev FF:=u CW nN
abbrev pI:=a eB aP
abbrev tX:=e zK l2
abbrev FG:=a c7 aO
abbrev pCT:=a FG dZ
abbrev QD:=f e1 e1
lemma pCU:Aug 1 5 7 0 5 6 0:=matrix_leaf (by decide)
abbrev pCV:=B 1 pCU (f vW dF)
lemma QE:Aug 1 3 11 0 15 6 0:=matrix_leaf (by decide)
abbrev cP:=a d6 aB
abbrev pCW:=a cP cP
abbrev FH:=b Er n6
lemma pCX:Aug 1 6 21 0 42 14 0:=matrix_leaf (by decide)
lemma ryZ:Aug 1 6 11 0 24 7 0:=matrix_leaf (by decide)
abbrev FI:=a n8 aZ
abbrev zV:=S 0 c7 aO
abbrev pJ:=d x3 (n aK wY)
abbrev zW:=Z 2 0 0 (V b2) (V (U d3))
lemma ry0:Aug 1 3 21 0 42 0 1:=matrix_leaf (by decide)
lemma ry1:Aug 1 3 22 0 24 14 0:=matrix_leaf (by decide)
abbrev QF:=b g9 g9
abbrev pCY:=b QE QE
abbrev pCZ:=w b8 b5
abbrev tY:=n dD aQ
abbrev zX:=a tY aX
lemma bA:Aug 1 6 7 0 21 0 3:=matrix_leaf (by decide)
abbrev zY:=b bA bA
abbrev zZ:=b bA zY
abbrev FJ:=d puF puF
abbrev pC0:=f FJ FJ
abbrev QG:=S 0 b1 bZ
abbrev pC1:=d pCY pCY
abbrev pC2:=c pC1 pC1
lemma tZ:Aug 1 5 15 0 30 9 0:=matrix_leaf (by decide)
lemma z0:Aug 1 4 15 0 15 0 3:=matrix_leaf (by decide)
abbrev pK:=n b8 aV
abbrev QH:=i pK pA5
lemma FK:Aug 1 3 7 0 12 3 0:=matrix_leaf (by decide)
abbrev pC3:=b FK FK
abbrev FL:=d FK pC3
abbrev pC4:=f rF rF
lemma QI:Aug 1 3 11 0 12 7 0:=matrix_leaf (by decide)
abbrev pC5:=b QI QI
lemma z1:Aug 1 2 15 0 6 12 0:=matrix_leaf (by decide)
abbrev QJ:=d fV fV
lemma z2:Aug 1 3 30 0 30 0 2:=matrix_leaf (by decide)
abbrev z3:=i a5 zK
abbrev t0:=a tY aB
abbrev pC6:=e z3 t0
lemma pC7:Aug 1 3 15 0 6 13 0:=matrix_leaf (by decide)
abbrev t1:=b pC7 pI
abbrev pC8:=i bG zK
abbrev pC9:=a bZ bZ
abbrev pDA:=S 0 Dj pC9
abbrev t2:=a (g i4 aO) aB
abbrev z4:=u CW Ee
lemma pDB:Aug 1 5 31 0 75 16 0:=matrix_leaf (by decide)
abbrev QK:=d g9 bF
lemma pDC:Aug 1 4 16 0 16 12 0:=matrix_leaf (by decide)
lemma pDD:Aug 1 4 16 0 16 0 3:=matrix_leaf (by decide)
abbrev FM:=b pDD pDD
lemma ry2:Aug 1 5 8 0 16 0 3:=matrix_leaf (by decide)
lemma z5:Aug 1 6 9 0 18 6 0:=matrix_leaf (by decide)
lemma ry3:Aug 1 6 9 0 18 0 4:=matrix_leaf (by decide)
abbrev pDE:=a D0 D0
lemma z6:Aug 1 3 22 0 33 11 0:=matrix_leaf (by decide)
lemma pDF:Aug 1 2 11 0 16 3 0:=matrix_leaf (by decide)
abbrev pDG:=d pDF pDF
abbrev hL:=a pDG (a d5 Eu)
lemma FN:Aug 1 6 8 0 24 4 0:=matrix_leaf (by decide)
abbrev pL:=b P0 FN
lemma pDH:Aug 1 6 12 0 36 6 0:=matrix_leaf (by decide)
abbrev pDI:=b rv3 pDH
lemma ry4:Aug 1 2 22 0 14 15 0:=matrix_leaf (by decide)
abbrev t3:=a eK hE
lemma pDJ:Aug 1 3 22 0 45 7 0:=matrix_leaf (by decide)
abbrev pDK:=b pDJ pDJ
lemma pDL:Aug 1 3 22 0 51 5 0:=matrix_leaf (by decide)
abbrev pDM:=b pDL pDL
lemma ry5:Aug 1 3 22 0 36 10 0:=matrix_leaf (by decide)
lemma ry6:Aug 1 4 22 0 22 0 3:=matrix_leaf (by decide)
abbrev FO:=c hL hL
abbrev jK:=f aR eN
abbrev pDN:=a jK w3
abbrev QL:=L 3 b6 g6
lemma FP:Aug 1 6 15 0 15 0 5:=matrix_leaf (by decide)
lemma QM:Aug 1 2 7 0 6 4 0:=matrix_leaf (by decide)
abbrev QN:=S 0 nR aI
abbrev FQ:=v QM QN
abbrev QO:=D 2 pB3 FQ
lemma QP:Aug 1 3 8 0 8 0 2:=matrix_leaf (by decide)
abbrev QQ:=F 1 lN tN
abbrev pDO:=p QP QQ
abbrev FR:=e QO pDO
abbrev pDP:=c FR tS
lemma t4:Aug 1 3 7 0 3 6 0:=matrix_leaf (by decide)
abbrev pDQ:=a (g t4 (f eD eA)) kV
abbrev l6:=T 1 a6 tN
abbrev pDR:=a tM tM
lemma ry7:Aug 1 6 15 0 12 13 0:=matrix_leaf (by decide)
lemma QR:Aug 1 6 7 0 0 7 0:=matrix_leaf (by decide)
lemma ry8:Aug 1 6 7 0 0 0 6:=matrix_leaf (by decide)
abbrev pDS:=b QR ry8
abbrev pM:=h pDS PZ
abbrev pDT:=a n8 aB
abbrev pDU:=a (q QE pDT) PU
abbrev pDV:=d bL bL
abbrev pDW:=a nF aV
abbrev pDX:=a pDW gH
abbrev FS:=a zV dZ
abbrev pDY:=p FS FS
abbrev pDZ:=a tL tL
abbrev pD0:=n bE cJ
abbrev QS:=a e6 EN
abbrev QT:=g fI pCG
abbrev QU:=e bL zV
abbrev pD1:=n iJ ptW
lemma ry9:Aug 1 4 22 0 44 11 0:=matrix_leaf (by decide)
lemma rzA:Aug 1 8 22 0 88 11 0:=matrix_leaf (by decide)
abbrev pD2:=d Oy Oy
abbrev z7:=u hW aJ
abbrev l7:=e cY z7
abbrev jL:=a b0 aB
lemma rzB:Aug 1 3 26 0 0 0 3:=matrix_leaf (by decide)
lemma rzC:Aug 1 3 26 0 0 26 0:=matrix_leaf (by decide)
abbrev QV:=b rzB rzC
abbrev jM:=a aZ aX
abbrev QW:=a jM jM
abbrev pD3:=a jE a5
lemma FT:Aug 1 3 26 0 39 13 0:=matrix_leaf (by decide)
abbrev QX:=a kK QK
abbrev QY:=e tY tY
abbrev QZ:=d cP cP
abbrev jN:=a aQ aB
abbrev pN:=a k5 a5
abbrev Q0:=S 0 b7 iD
abbrev pD4:=n gN aV
lemma rzD:Aug 1 4 13 0 0 13 0:=matrix_leaf (by decide)
lemma rzE:Aug 1 4 13 0 0 0 4:=matrix_leaf (by decide)
abbrev Q1:=b rzD rzE
abbrev l8:=S 0 dD aI
abbrev z8:=S 0 l8 a6
abbrev Q2:=h aZ FI
abbrev Q3:=a Q2 sP
abbrev t5:=a aJ bG
lemma Q4:Aug 1 6 26 0 78 0 3:=matrix_leaf (by decide)
abbrev l9:=d Pb Pb
abbrev jO:=a gC aI
abbrev pD5:=S 0 jO a6
abbrev FU:=a hZ a6
lemma rzF:Aug 1 2 27 0 27 0 1:=matrix_leaf (by decide)
abbrev cQ:=T 1 aM jO
abbrev t6:=S 0 cQ g5
abbrev pD6:=a fD a6
abbrev Q5:=a pD6 pD6
abbrev pD7:=d oI cL
abbrev mA:=S 0 pD7 a6
abbrev pD8:=T 1 g5 mA
abbrev FV:=a (a dB aO) aS
abbrev Q6:=u Db (u bP h9)
abbrev jP:=d wP wP
abbrev FW:=g c5 Fr
abbrev fX:=b bA cX
abbrev Q7:=w NI eF
lemma pD9:Aug 1 6 6 0 30 0 1:=matrix_leaf (by decide)
abbrev Q8:=b pD9 pD9
abbrev pEA:=b Q8 Q8
lemma pEB:Aug 1 2 8 0 14 1 0:=matrix_leaf (by decide)
lemma rzG:Aug 1 4 8 0 24 2 0:=matrix_leaf (by decide)
abbrev Q9:=a k1 bF
lemma rzH:Aug 1 4 22 0 44 0 2:=matrix_leaf (by decide)
abbrev pEC:=g x8 (a Ot Ot)
abbrev Ra:=p r8 xP
abbrev pED:=d eI eI
abbrev pEE:=g eI pED
abbrev z9:=f oK oK
abbrev bM:=T 0 bH hE
abbrev pEF:=a nV rQ
abbrev pEG:=d bM bM
lemma rzI:Aug 1 3 22 0 0 0 3:=matrix_leaf (by decide)
lemma rzJ:Aug 1 3 22 0 0 22 0:=matrix_leaf (by decide)
abbrev FX:=d bR bR
abbrev mB:=a aE bG
abbrev FY:=a aA mB
abbrev pEH:=n eM (t yQ yQ)
lemma pEI:Aug 1 3 11 0 22 0 1:=matrix_leaf (by decide)
abbrev Rb:=b pEI pEI
abbrev pEJ:=h dF oW
abbrev pEK:=c Qd Qd
lemma rzK:Aug 1 2 42 0 42 0 1:=matrix_leaf (by decide)
abbrev Rc:=b P2 P2
abbrev Rd:=d P2 Rc
abbrev mC:=S 0 b3 b3
abbrev mD:=a dG b7
lemma t7:Aug 1 3 21 0 21 0 2:=matrix_leaf (by decide)
abbrev FZ:=u cL s2
abbrev Re:=p nY nY
abbrev pEL:=O 7 kT (O 4 OS (D 2 Re Re))
abbrev Aa:=T 1 bH hD
lemma rzL:Aug 1 2 11 0 8 7 0:=matrix_leaf (by decide)
lemma rzM:Aug 1 2 21 0 12 15 0:=matrix_leaf (by decide)
abbrev Ab:=g pA0 (d pA0 zI)
abbrev t8:=a bN fD
abbrev Rf:=d t8 t8
abbrev F0:=u iG rO
abbrev t9:=m r7 x0
abbrev pEM:=O 3 r7 t9
abbrev F1:=a pEM sM
lemma Rg:Aug 1 10 12 0 60 6 0:=matrix_leaf (by decide)
abbrev F2:=d pwP fM
abbrev pEN:=v F2 (p F2 F2)
abbrev Rh:=e hE gZ
abbrev pEO:=p yW yW
lemma rzN:Aug 1 6 11 0 0 11 0:=matrix_leaf (by decide)
abbrev F3:=g iF aR
abbrev pEP:=f F3 cY
lemma Ac:Aug 1 3 12 0 21 5 0:=matrix_leaf (by decide)
abbrev pO:=b PX Oi
abbrev F4:=a (a FU FU) (a oP fJ)
lemma rzO:Aug 1 2 24 0 12 18 0:=matrix_leaf (by decide)
abbrev Ad:=a b9 b9
abbrev Ri:=a (u hW aA) bW
abbrev pEQ:=i D3 k4
abbrev F5:=a k3 bW
abbrev F6:=b N1 w6
abbrev pP:=g r7 F6
abbrev Rj:=a eH eB
lemma Ae:Aug 1 5 22 0 45 13 0:=matrix_leaf (by decide)
abbrev mE:=c fD cZ
lemma pER:Aug 1 6 11 0 30 6 0:=matrix_leaf (by decide)
lemma pES:Aug 1 9 12 0 9 11 0:=matrix_leaf (by decide)
lemma rzP:Aug 1 2 9 0 4 7 0:=matrix_leaf (by decide)
abbrev pET:=d rzP iR
abbrev pEU:=d lL lL
abbrev pEV:=k rC eH
abbrev pEW:=u Mx v3
abbrev F7:=a Ei aR
abbrev uA:=u cL rT
abbrev Rk:=f fA fA
abbrev Rl:=n bT Rk
abbrev pEX:=a eK iO
abbrev uB:=a n8 bC
abbrev F8:=F 6 oI (j uB uB)
lemma rzQ:Aug 1 2 22 0 10 17 0:=matrix_leaf (by decide)
abbrev uC:=g iH aO
abbrev Rm:=a h2 uC
abbrev F9:=a (f hZ h1) dN
lemma rzR:Aug 1 2 12 0 4 10 0:=matrix_leaf (by decide)
abbrev Rn:=F 1 rzR OB
abbrev Ro:=e cA Rn
abbrev pEY:=g (a sO eL) (d k3 k3)
abbrev pEZ:=e pEY pEY
lemma pE0:Aug 1 6 22 0 78 9 0:=matrix_leaf (by decide)
abbrev pE1:=e k4 OB
abbrev pE2:=T 1 aW El
lemma pE3:Aug 1 2 12 0 18 3 0:=matrix_leaf (by decide)
lemma rzS:Aug 1 3 22 0 21 15 0:=matrix_leaf (by decide)
lemma jQ:Aug 1 2 21 0 14 14 0:=matrix_leaf (by decide)
lemma pE4:Aug 1 3 21 0 21 14 0:=matrix_leaf (by decide)
lemma pE5:Aug 1 8 21 0 112 7 0:=matrix_leaf (by decide)
abbrev pE6:=b pE5 pE5
lemma pE7:Aug 1 10 12 0 80 4 0:=matrix_leaf (by decide)
abbrev pE8:=p x4 x4
abbrev pE9:=l pE8 pE8
lemma rzT:Aug 1 46 100 0 1801 0 28:=matrix_leaf (by decide)
abbrev uD:=e g2 (S 0 El dP)
abbrev Ga:=o uD uD
abbrev pFA:=l uD Ga
abbrev Rp:=c yF yF
abbrev uE:=c yF Rp
lemma Rq:Aug 1 6 23 0 78 10 0:=matrix_leaf (by decide)
abbrev pFB:=b Rq Rq
abbrev Rr:=c pFA (a uE pFB)
abbrev pFC:=e pEC (a (g El pyY) (g fM Qc))
abbrev Gb:=x pFA (l Ga Ga)
abbrev Rs:=E 9 (j Rr Rr) (C 7 (o pFC pFC) Gb)
abbrev pFD:=B 15 Rs Rs
lemma pFE:Aug 1 2 23 0 26 10 0:=matrix_leaf (by decide)
abbrev pFF:=v (a yF (d pFE pFE)) Ga
abbrev pFG:=l pFF pFF
abbrev pFH:=x pFG pFG
lemma Rt:Aug 1 26 46 0 494 27 0:=matrix_leaf (by decide)
lemma pFI:Aug 1 6 46 0 180 16 0:=matrix_leaf (by decide)
abbrev pFJ:=i mB k4
abbrev Ru:=a n9 eB
abbrev pFK:=e pFJ (e bW Ru)
abbrev Af:=T 1 iO xX
abbrev Rv:=o Af Af
abbrev pFL:=l Af Rv
lemma pFM:Aug 1 7 46 0 210 16 0:=matrix_leaf (by decide)
abbrev pFN:=B 13 Rt (B 13 Rt (y (C 7 (b pFI pFI) (x pFK (i Rv Rv))) (c (h pFL pFL) (b pFM pFM))))
abbrev pFO:=B 30 Rs pFD
lemma pFP:Aug 1 3 46 0 48 30 0:=matrix_leaf (by decide)
abbrev pFQ:=i k3 k4
abbrev Rw:=e pFQ pvP
lemma pFR:Aug 1 3 46 0 81 19 0:=matrix_leaf (by decide)
abbrev pFS:=b pFR pFR
abbrev pFT:=q (v uD (p uD uD)) (d (m pFP (q pFP Rw)) (d pFS pFS))
abbrev pFU:=D 6 pFT pFT
abbrev pFV:=D 12 pFU pFU
lemma Gc:Aug 1 13 46 0 247 27 0:=matrix_leaf (by decide)
lemma pFW:Aug 1 6 46 0 114 27 0:=matrix_leaf (by decide)
abbrev pFX:=h M9 (a k0 sL)
lemma Rx:Aug 1 7 46 0 133 27 0:=matrix_leaf (by decide)
abbrev Ry:=x Rj (i OO OO)
lemma Gd:Aug 1 4 18 0 36 0 2:=matrix_leaf (by decide)
abbrev pFY:=c aH (b Gd Gd)
abbrev pFZ:=B 7 Rx (a (A 7 FZ Ry) (n fA pFY))
abbrev pF0:=B 13 Gc (B 13 Gc (B 13 Gc (B 13 Gc (C 7 (B 6 pFW (h pFX pFX)) pFZ))))
lemma pF1:Aug 1 20 23 0 240 11 0:=matrix_leaf (by decide)
lemma pF2:Aug 1 6 20 0 90 5 0:=matrix_leaf (by decide)
abbrev pF3:=g cK cA
abbrev pF4:=o (e pF3 pF3) (a (g cK NN) xR)
abbrev pF5:=f sO nH
abbrev pF6:=a v6 (d nT nT)
abbrev pF7:=d sG pF6
abbrev Ge:=a nV e3
abbrev pF8:=d Ge pwH
abbrev pF9:=E 1 pF8 pF8
abbrev Ag:=A 5 (r pF1 (r pF1 (s (c (v puA (D 2 Pm pxB)) (b pF2 pF2)) pF4))) (E 4 (c (a (L 1 b4 (b pF5 (u dB wO))) (u Ou (b ME prJ))) (a pF7 pF7)) (E 2 pF9 pF9))
lemma pGA:Aug 1 5 46 0 80 30 0:=matrix_leaf (by decide)
abbrev pGB:=m (e Af Af) Rw
lemma Rz:Aug 1 5 46 0 135 19 0:=matrix_leaf (by decide)
abbrev RA:=b Rz Rz
abbrev pGC:=c (r pGA (r pGA pGB)) (b RA RA)
lemma RB:Aug 1 10 46 0 270 19 0:=matrix_leaf (by decide)
abbrev pGD:=b RB RB
abbrev RC:=b pGD pGD
lemma RD:Aug 1 3 46 0 57 27 0:=matrix_leaf (by decide)
abbrev RE:=e k5 k5
abbrev pGE:=m RD (m RD (q RD (e (i k3 RE) (a g1 aN))))
abbrev pGF:=q pGE pGE
lemma RF:Aug 1 12 46 0 228 27 0:=matrix_leaf (by decide)
abbrev pGG:=b Rz RA
abbrev pGH:=d pGG pGG
abbrev pGI:=c pGH pGH
abbrev pGJ:=d (k (y pGF pGF) (b Rr (b RF (b RF RF)))) (b pGI pGI)
lemma RG:Aug 1 10 23 0 100 13 0:=matrix_leaf (by decide)
abbrev pGK:=b RG RG
abbrev Gf:=a pGK (c yF (c Rp Rp))
abbrev pGL:=B 7 Gb Gb
abbrev pGM:=B 28 Gb (B 14 pGL pGL)
abbrev pGN:=b RG pGK
abbrev RH:=b uE uE
abbrev pGO:=a (b pGN pGN) (g uE (d RH RH))
lemma pGP:Aug 1 5 46 0 190 8 0:=matrix_leaf (by decide)
lemma RI:Aug 1 15 46 0 285 27 0:=matrix_leaf (by decide)
abbrev pGQ:=b RI RI
abbrev pGR:=b RI (b pGQ pGQ)
abbrev pGS:=c (d (r RB (c pGB (b pGP pGP))) (b RC RC)) (b pGR pGR)
lemma RJ:Aug 1 10 23 0 110 12 0:=matrix_leaf (by decide)
abbrev pGT:=b RJ RJ
abbrev pGU:=a (p b4 pCZ) yI
abbrev pGV:=h (o pGU pGU) (b (j xU (a k0 q7)) (f MT MT))
abbrev pGW:=r pGT pGV
abbrev pGX:=g cK eI
lemma pGY:Aug 1 20 23 0 220 12 0:=matrix_leaf (by decide)
abbrev pGZ:=b pGY pGY
abbrev RK:=b pGZ pGZ
abbrev pG0:=r (z pGW pGW) (b (s (l (g Pm (a eI eI)) (e pGX pGX)) pF4) RK)
abbrev pG1:=G 15 pG0 pG0
abbrev pG2:=a ps1 ps1
abbrev RL:=f puY eN
abbrev pG3:=a jC jC
abbrev pG4:=a xR xR
lemma pG5:Aug 1 6 10 0 40 0 2:=matrix_leaf (by decide)
abbrev pG6:=a pG4 (a xR (b pG5 pG5))
lemma pG7:Aug 1 6 20 0 60 0 3:=matrix_leaf (by decide)
abbrev pG8:=b pG7 pG7
abbrev pG9:=B 1 (g gV r0) (u ps7 (f pq4 rD))
abbrev pHA:=G 1 pG9 pG9
abbrev pHB:=E 2 pHA pHA
abbrev RM:=C 8 (D 5 (i (d pG2 pG2) (b (e RL RL) (c pG3 pG3))) (D 5 pG6 (a (a (D 5 sG (h (G 1 rE rE) (d oB MB))) (f pqF pqF)) (b pG8 pG8)))) (A 4 pHB pHB)
lemma Ah:Aug 1 3 20 0 15 15 0:=matrix_leaf (by decide)
abbrev pHC:=g Ah (b Eh px2)
lemma rzU:Aug 1 3 20 0 6 18 0:=matrix_leaf (by decide)
abbrev pHD:=a eD eD
abbrev pHE:=b Ah sE
abbrev pHF:=q (d pHC pHC) (b (c (k rzU (a NO bR)) (a pHD pHD)) (c pHE pHE))
lemma rzV:Aug 1 2 40 0 10 35 0:=matrix_leaf (by decide)
abbrev Ai:=a Ef aA
abbrev pHG:=n psR mE
abbrev pHH:=b pHG pEE
abbrev pHI:=e pHH pHH
abbrev RN:=G 60 (G 30 pG1 pG1) (D 30 (B 15 RM RM) (B 15 RM (C 9 (h pHF pHF) (D 4 (D 5 (a (g r3 (a NB NB)) (g (a DK eG) (a puX eI))) (b (F 5 rzV (m (e sU sU) (e (e EA EA) Ai))) pG6)) (i pHI pHI)))))
abbrev pHJ:=B 7 Rx (B 7 Rx pFZ)
abbrev pHK:=C 7 pHJ pHJ
lemma pHL:Aug 1 10 14 0 70 7 0:=matrix_leaf (by decide)
lemma pHM:Aug 1 7 10 0 70 0 0:=matrix_leaf (by decide)
abbrev Gg:=d oX oX
lemma pHN:Aug 1 2 7 0 14 0 0:=matrix_leaf (by decide)
abbrev cR:=a eJ (d pHN pHN)
abbrev RO:=a Gg cR
abbrev Gh:=a lM a6
abbrev pHO:=e z8 Gh
lemma RP:Aug 1 2 14 0 10 9 0:=matrix_leaf (by decide)
abbrev pQ:=a jE bG
abbrev RQ:=F 1 RP pQ
abbrev RR:=j (F 4 RO (l pHO pHO)) (m RO (e (i cZ (E 1 e7 e7)) RQ))
lemma RS:Aug 1 28 46 0 532 27 0:=matrix_leaf (by decide)
lemma pHP:Aug 1 12 14 0 56 0 8:=matrix_leaf (by decide)
abbrev pHQ:=b pHP pHP
lemma rzW:Aug 1 7 23 0 42 17 0:=matrix_leaf (by decide)
abbrev Aj:=u cL gR
abbrev uF:=u cL Aj
abbrev Ak:=n eJ uF
abbrev Gi:=o fK fK
abbrev pHR:=i Gi Gi
abbrev pHS:=x NY pHR
lemma RT:Aug 1 7 23 0 91 10 0:=matrix_leaf (by decide)
abbrev RU:=b RT (b RT RT)
lemma rzX:Aug 1 4 14 0 0 14 0:=matrix_leaf (by decide)
lemma rzY:Aug 1 4 14 0 0 0 4:=matrix_leaf (by decide)
abbrev Al:=g oX (b rzX rzY)
lemma Gj:Aug 1 5 7 0 7 0 4:=matrix_leaf (by decide)
abbrev pHT:=b Gj Gj
abbrev pHU:=g Al (g Al (S 0 ps6 ps6))
lemma fY:Aug 1 3 14 0 21 7 0:=matrix_leaf (by decide)
abbrev RV:=g fY pBF
abbrev RW:=d RV RV
abbrev RX:=b (B 7 (f pD1 pHQ) (c (B 7 rzW (A 7 Ak pHS)) RU)) (f (g Al pHU) (c RW RW))
abbrev pHV:=E 7 RX RX
abbrev pHW:=a ptX ptX
abbrev pHX:=d pHW pHW
abbrev pHY:=d pHX pHX
abbrev pHZ:=d RX (f (u ptV (t ps2 ps2)) (d pHY pHY))
abbrev pH0:=G 7 pHZ pHZ
abbrev RY:=A 225 (G 120 RN RN) (G 105 RN (D 28 (B 28 (B 21 (C 14 pHK pHK) (b (E 14 (C 7 (a (b pHL pHL) (f s2 (b pHM pHM))) RR) (C 7 RR RR)) (b RS (b RS RS)))) (E 14 pHV pHV)) (E 14 pH0 pH0)))
abbrev pH1:=E 930 (D 465 (B 170 (B 177 (B 59 rzT (A 29 pFD (E 13 (B 8 pFH pFH) pFN))) (A 87 (B 45 pFO pFO) (E 39 (C 24 pFV pFV) (B 26 (B 13 Rt pFN) (C 13 pF0 pF0))))) (A 85 (E 30 (D 25 (B 20 Ag (B 10 Ag Ag)) (B 15 Ag (r Ag (c pGC RC)))) (D 15 pGJ pGJ)) (B 10 (E 35 (C 35 (D 5 Gf (r Gf (r Gf (r Gf pGC)))) pGM) (C 35 (d pGO pGO) pGM)) (E 5 pGS pGS)))) RY) (D 465 RY RY)
lemma rR4:Aug 46 157 200 3602 0 0 0:=E 1801 pH1 pH1
abbrev Gk:=b oN oN
abbrev pH2:=i Gk (i pvS (B 1 Fq Fq))
lemma RZ:Aug 1 7 23 0 70 13 0:=matrix_leaf (by decide)
abbrev R0:=b RZ RZ
lemma pH3:Aug 1 14 23 0 140 13 0:=matrix_leaf (by decide)
abbrev pH4:=b pH3 pH3
abbrev pH5:=f (c pH2 (b R0 R0)) (b pH4 pH4)
abbrev pH6:=B 2 pH5 pH5
lemma pH7:Aug 1 3 46 0 27 37 0:=matrix_leaf (by decide)
lemma pH8:Aug 1 3 23 0 30 13 0:=matrix_leaf (by decide)
abbrev pH9:=b pH8 pH8
abbrev pIA:=d pH9 pH9
abbrev R1:=d (q pH7 (k pH7 (e pFJ (e bW OB)))) (a pIA pIA)
lemma Am:Aug 1 6 23 0 60 13 0:=matrix_leaf (by decide)
abbrev pIB:=b Am Am
abbrev pIC:=b pIB pIB
abbrev pID:=b Qc Qc
abbrev pIE:=a (d Qy (d pC5 pC5)) pID
lemma pIF:Aug 1 8 23 0 80 13 0:=matrix_leaf (by decide)
abbrev pIG:=b pIF pIF
abbrev pIH:=b pIG pIG
abbrev pII:=l (c R1 (a pIC pIC)) (c (e pIE pIE) (a pIH pIH))
abbrev pIJ:=E 10 (E 4 pH6 pH6) (r pII pII)
abbrev pIK:=k Am (k Am (h M9 (a (s eL eH) q7)))
abbrev pIL:=k Am pIK
abbrev pIM:=j pIL pIL
abbrev pIN:=S 0 F2 dP
abbrev uG:=e g2 pIN
abbrev R2:=o uG uG
abbrev pIO:=l uG R2
lemma pIP:Aug 1 6 23 0 84 9 0:=matrix_leaf (by decide)
abbrev pIQ:=b pIP pIP
abbrev pIR:=c pIO (a uE pIQ)
lemma R3:Aug 1 12 23 0 120 13 0:=matrix_leaf (by decide)
abbrev pIS:=b R3 (b R3 R3)
abbrev pIT:=k (A 6 pIM pIM) (b pIR (a pIS pIS))
abbrev pIU:=p uG uG
abbrev Gl:=j pIU (v uG pIU)
lemma pIV:Aug 1 5 46 0 75 31 0:=matrix_leaf (by decide)
abbrev Gm:=e hE xX
abbrev pIW:=e pFQ (a g1 iP)
lemma Gn:Aug 1 5 23 0 65 10 0:=matrix_leaf (by decide)
abbrev R4:=b Gn Gn
abbrev pIX:=b R4 R4
abbrev pIY:=r Gl (c (r pIV (r pIV (m (e Gm Gm) pIW))) (a pIX pIX))
abbrev R5:=x pIO (l R2 R2)
abbrev pIZ:=B 7 R5 R5
abbrev pI0:=E 55 (C 15 pIT pIT) (C 35 (D 10 pIY pIY) (B 28 R5 (B 14 pIZ pIZ)))
abbrev pI1:=C 15 (q R1 R1) (B 10 Gl (r Gl Gl))
lemma rzZ:Aug 1 8 46 0 193 22 0:=matrix_leaf (by decide)
lemma pI2:Aug 1 3 46 0 78 20 0:=matrix_leaf (by decide)
lemma pI3:Aug 1 6 46 0 156 20 0:=matrix_leaf (by decide)
abbrev R6:=d Ac (b Ac Ac)
abbrev R7:=d R6 R6
abbrev pI4:=b Rq pFB
abbrev pI5:=a (a (t pr8 (b rP rP)) (d R7 R7)) (d pI4 pI4)
abbrev R8:=b RJ pGT
abbrev R9:=r R8 pGV
abbrev pI6:=D 5 (b R8 R8) R9
abbrev pI7:=b Gn R4
abbrev pI8:=d pIK (d pI7 pI7)
abbrev pI9:=q pI8 pI8
abbrev pJA:=b RU RU
abbrev pJB:=d pJA pJA
lemma rz0:Aug 1 3 46 0 58 27 0:=matrix_leaf (by decide)
lemma rz1:Aug 1 3 46 0 36 34 0:=matrix_leaf (by decide)
abbrev pJC:=a sC iP
abbrev pJD:=m rz0 (k rz1 (e pEQ pJC))
lemma rz2:Aug 1 7 46 0 113 30 0:=matrix_leaf (by decide)
lemma rz3:Aug 1 3 46 0 33 35 0:=matrix_leaf (by decide)
lemma pJE:Aug 1 4 46 0 40 36 0:=matrix_leaf (by decide)
abbrev pJF:=b NZ oN
abbrev pJG:=D 5 pJE (r pJE (i (h pJF (d Q9 (g sN cD))) (i pJF (e psE psE))))
lemma Sa:Aug 1 9 46 0 189 25 0:=matrix_leaf (by decide)
abbrev pJH:=b Sa Sa
lemma Sb:Aug 1 9 46 0 225 21 0:=matrix_leaf (by decide)
abbrev pJI:=b Sb Sb
abbrev pJJ:=b zL zL
abbrev An:=o tQ tQ
abbrev pJK:=i (b QT QT) (E 2 pJJ (g An o4))
lemma Go:Aug 1 5 46 0 125 21 0:=matrix_leaf (by decide)
abbrev Ao:=d iB iB
abbrev pJL:=b DE DE
abbrev Sc:=c lY lY
abbrev pJM:=s Sc (s Dj (O 3 psJ EQ))
lemma Sd:Aug 1 9 13 0 18 11 0:=matrix_leaf (by decide)
abbrev Gp:=b Sd (n cM yC)
abbrev pJN:=q (h (b pES (u gT (w gT (f prW (d (a nK nK) (a eZ e4)))))) (s (b lJ (w iB Ao)) (O 3 (w eD qU) (t pt7 qS)))) (h (f pJL pJL) (b pJM Gp))
abbrev pJO:=f Sc Sc
abbrev uH:=s cY fG
abbrev Se:=h q7 uH
abbrev pJP:=n dK F0
abbrev pJQ:=h (b pJO pJO) (d (b Se (c jL jL)) (d pJP pJP))
lemma pJR:Aug 1 3 13 0 13 0 2:=matrix_leaf (by decide)
abbrev pJS:=b pJR pJR
abbrev pJT:=d pJS pJS
abbrev pJU:=a OL g5
lemma rz4:Aug 1 2 4 0 5 2 0:=matrix_leaf (by decide)
abbrev pR:=S 0 r2 a6
abbrev pS:=a cD pR
abbrev pJV:=p cQ cQ
abbrev pJW:=m pS (i (a yE gS) pJV)
abbrev pJX:=a xJ tS
abbrev pJY:=b pJW (d pJX pJX)
abbrev pJZ:=u cT rA
abbrev pJ0:=p pJZ pJZ
lemma Sf:Aug 1 9 23 0 90 13 0:=matrix_leaf (by decide)
abbrev pJ1:=b Sf Sf
abbrev pJ2:=b (C 7 RH (A 4 (g (a (G 3 bO lD) eF) Gk) (E 2 pJ0 pJ0))) (g (b Gn (a (a gA gA) (a gA D0))) (b Sf (b pJ1 pJ1)))
lemma pT:Aug 1 9 11 0 36 7 0:=matrix_leaf (by decide)
abbrev uI:=w cB fB
abbrev Ap:=n gY uI
abbrev pJ3:=b pT pT
lemma pJ4:Aug 1 5 9 0 25 4 0:=matrix_leaf (by decide)
lemma rz5:Aug 1 2 9 1 7 1 0:=matrix_leaf (by decide)
abbrev pJ5:=g rz5 (a aK aM)
abbrev Sg:=e Ee z4
abbrev Sh:=T 0 b7 QG
abbrev pJ6:=d Sh Sh
abbrev pJ7:=g (o Sg Sg) (d pJ6 pJ6)
abbrev pJ8:=E 4 (G 3 (b pT (b pT (b pT (b pT Ap)))) (k (b pT pJ3) (b (s Nt (o (v pxU pxJ) pJ5)) pJ3))) (D 2 pJ7 pJ7)
abbrev Si:=a (a cD g5) Q5
lemma rz6:Aug 1 2 51 0 12 45 0:=matrix_leaf (by decide)
abbrev Gq:=n d8 aV
abbrev Gr:=e gS Gq
abbrev hM:=T 1 aM pD7
abbrev Aq:=a hM g5
abbrev pJ9:=m Si (i (e Ed Gr) (p Aq Aq))
abbrev pU:=f aR a3
abbrev pKA:=a pU pU
abbrev Gs:=c jN jN
abbrev Sj:=j (j (d Si Si) (m rz6 pJ9)) (c pJ9 (a (a pKA Es) (a Gs Gs)))
lemma rz7:Aug 1 6 51 0 153 0 3:=matrix_leaf (by decide)
lemma pKB:Aug 1 2 51 0 18 42 0:=matrix_leaf (by decide)
abbrev pKC:=e eE xA
abbrev pKD:=e Gr Gr
abbrev pKE:=i (e Ed pKC) pKD
lemma rz8:Aug 1 12 51 0 204 0 8:=matrix_leaf (by decide)
abbrev pKF:=m (a pS (a pR pR)) pKE
abbrev pKG:=B 15 (B 6 Sj Sj) (B 9 Sj (y (j (a (a (a nZ nZ) N5) (a N5 N5)) (k rz7 (m pKB (m pKB pKE)))) (B 6 rz8 (j pKF pKF))))
abbrev Gt:=d jH jH
abbrev pKH:=a (a (G 1 cS cV) tU) Gt
abbrev Gu:=p pKH pKH
abbrev pKI:=D 2 Gu Gu
lemma Gv:Aug 1 5 23 0 55 12 0:=matrix_leaf (by decide)
abbrev pKJ:=b Gv (b Gv Gv)
abbrev pKK:=D 9 (D 4 pKI pKI) (r (l Gu Gu) (c (d (q (v rvQ (a pvC fJ)) (q rvR (a N9 aD))) (b Gv (a cG k7))) (d pKJ pKJ)))
lemma rz9:Aug 1 9 46 0 198 24 0:=matrix_leaf (by decide)
lemma rAA:Aug 1 4 46 0 88 24 0:=matrix_leaf (by decide)
lemma pKL:Aug 1 4 13 0 26 0 2:=matrix_leaf (by decide)
abbrev pKM:=b pKL pKL
abbrev pKN:=a (e Mw Mw) pKM
lemma rAB:Aug 1 2 46 0 44 24 0:=matrix_leaf (by decide)
abbrev Gw:=e fK fK
lemma rAC:Aug 1 3 46 0 66 24 0:=matrix_leaf (by decide)
abbrev pKO:=a Q9 aN
lemma Sk:Aug 1 3 46 0 99 13 0:=matrix_leaf (by decide)
abbrev Sl:=b Sk Sk
abbrev Sm:=e pEQ (e bW pvO)
abbrev pKP:=c Sm Sl
abbrev pKQ:=j Sl pKP
lemma pKR:Aug 1 6 12 0 48 4 0:=matrix_leaf (by decide)
abbrev pKS:=b pKR pKR
abbrev pKT:=a (a n6 pKS) pIQ
abbrev Sn:=a NK NK
abbrev So:=T 0 aW Sn
abbrev Sp:=e So pIN
abbrev pKU:=o Sp Sp
abbrev pKV:=l Sp pKU
abbrev pKW:=j pKT (c pKV pKT)
abbrev pKX:=k pKW pKW
lemma pKY:Aug 1 7 46 0 231 13 0:=matrix_leaf (by decide)
lemma uJ:Aug 1 5 8 0 25 3 0:=matrix_leaf (by decide)
abbrev Ar:=b uJ uJ
abbrev pKZ:=a d4 d4
abbrev As:=F 1 r8 n9
abbrev Gx:=a As cZ
abbrev pK0:=i (E 1 Ar (c tN pKZ)) (o Gx Gx)
lemma Sq:Aug 1 11 46 0 231 25 0:=matrix_leaf (by decide)
abbrev Sr:=b Sq (b Sq Sq)
lemma rAD:Aug 1 6 23 0 69 0 3:=matrix_leaf (by decide)
lemma pK1:Aug 1 6 46 0 138 23 0:=matrix_leaf (by decide)
abbrev pK2:=b pK1 pK1
abbrev pK3:=b pK2 pK2
lemma pK4:Aug 1 10 23 0 140 9 0:=matrix_leaf (by decide)
abbrev pK5:=z R9 R9
abbrev pK6:=B 34 (C 27 (A 17 pKK pKK) (B 12 (y (B 9 rz9 (z (B 4 rAA (i pKN pKN)) (q (v rAB (i (d pvN pvN) (i iO Gw))) (q rAC (h k9 pKO))))) (k pKQ pKQ)) (B 6 pKX pKX))) (C 25 (k (y (b pKY pKY) (h pK0 pK0)) (q (b Sr Sr) (k Sr (g (a (h FH (k pDH pEN)) (b rAD uE)) (d pK3 pK3))))) (B 20 (b (c (j pKU pKV) (a (a ptV (b pE7 pE7)) (b pK4 pK4))) (a RK RK)) (A 10 pK5 pK5)))
abbrev pK7:=G 95 pK6 pK6
lemma rAE:Aug 1 8 46 0 224 18 0:=matrix_leaf (by decide)
abbrev At:=d g2 hL
lemma pK8:Aug 1 2 12 0 16 4 0:=matrix_leaf (by decide)
abbrev pK9:=e At (a (d F7 (d pK8 pK8)) Ad)
lemma pLA:Aug 1 8 23 0 112 9 0:=matrix_leaf (by decide)
abbrev pLB:=b pLA pLA
abbrev pLC:=b pLB pLB
abbrev pLD:=d pLC pLC
lemma Ss:Aug 1 11 46 0 187 29 0:=matrix_leaf (by decide)
lemma rAF:Aug 1 6 46 0 162 19 0:=matrix_leaf (by decide)
lemma pLE:Aug 1 3 46 0 114 8 0:=matrix_leaf (by decide)
abbrev pLF:=b pLE pLE
lemma St:Aug 1 8 46 0 152 27 0:=matrix_leaf (by decide)
abbrev pLG:=b St (b St St)
lemma Au:Aug 1 7 46 0 91 33 0:=matrix_leaf (by decide)
abbrev pLH:=e (i cP k4) pJC
abbrev pLI:=x pLH (i pEO pEO)
abbrev pLJ:=B 7 Au (B 7 Au (B 7 Au (B 7 Au (B 7 Au pLI))))
lemma pLK:Aug 1 7 14 0 28 0 5:=matrix_leaf (by decide)
abbrev pLL:=b pLK pLK
lemma Su:Aug 1 12 14 0 42 0 9:=matrix_leaf (by decide)
abbrev pLM:=b Su Su
abbrev pLN:=f (c Os pLL) pLM
lemma rAG:Aug 1 7 23 0 21 20 0:=matrix_leaf (by decide)
abbrev pLO:=i FU Gw
abbrev Gy:=g oX l9
abbrev pLP:=S 0 iD iD
lemma pLQ:Aug 1 4 14 0 14 0 3:=matrix_leaf (by decide)
abbrev Sv:=c aS aS
abbrev pLR:=b pLQ Sv
lemma rAH:Aug 1 14 14 0 56 0 10:=matrix_leaf (by decide)
abbrev pLS:=c aS hA
abbrev pLT:=b (B 7 pLN (c (B 7 rAG (x (h bW Rj) (l pLO pLO))) (b RZ R0))) (b pLN (f (g Gy (c pLP pLR)) (b rAH (c aS (c aS (c aS (c aS pLS)))))))
abbrev pLU:=F 9 (d Sk Sl) (h (h (H 3 pP xT) F1) (h (g xW (u iG F0)) F1))
abbrev pLV:=B 9 pLU pLU
lemma Sw:Aug 1 6 12 0 24 8 0:=matrix_leaf (by decide)
lemma Sx:Aug 1 3 23 0 24 15 0:=matrix_leaf (by decide)
lemma Sy:Aug 1 6 12 0 30 7 0:=matrix_leaf (by decide)
abbrev pLW:=j Sm pKP
abbrev pLX:=B 6 pLW pLW
abbrev pLY:=C 30 (D 18 pLV pLV) (D 24 (h (m (a (a Do Dv) (g Ac (g Ac (b rwN pu1)))) (k (a n6 (b Sw Sw)) (h FH (k Sw (f k0 mE))))) (m (g Sx (g Sx (d Sx (a mB aN)))) (k (a n6 (b Sy Sy)) (h FH (k Sy (m iK (e (E 2 v5 PO) As))))))) (B 12 pLX pLX))
abbrev pLZ:=D 132 (D 28 (q (g (B 2 rAE (o pK9 pK9)) (a pLD pLD)) (k (b Ss (b Ss Ss)) (g (k rAF (c Rw pLF)) (b pLG pLG)))) (D 14 (C 7 pLJ pLJ) (A 7 pLT pLT))) (B 66 pLY pLY)
lemma pL0:Aug 1 3 46 0 39 33 0:=matrix_leaf (by decide)
lemma pL1:Aug 1 3 23 0 36 11 0:=matrix_leaf (by decide)
abbrev pL2:=b pL1 pL1
abbrev pL3:=d pL2 pL2
lemma pL4:Aug 1 6 23 0 72 11 0:=matrix_leaf (by decide)
abbrev pL5:=b pL4 pL4
abbrev pL6:=b pL5 pL5
abbrev pL7:=a (n (p vR (O 1 kD cV)) pq6) pID
lemma pL8:Aug 1 8 23 0 96 11 0:=matrix_leaf (by decide)
abbrev pL9:=b pL8 pL8
abbrev pMA:=b pL9 pL9
abbrev pMB:=l (c (d (q pL0 (k pL0 pLH)) (a pL3 pL3)) (a pL6 pL6)) (c (e pL7 pL7) (a pMA pMA))
lemma pMC:Aug 1 4 11 0 20 6 0:=matrix_leaf (by decide)
abbrev Gz:=g fM jH
abbrev GA:=b Gz Gz
abbrev pMD:=a (d Qb (b pMC pMC)) GA
lemma pME:Aug 1 9 23 0 108 11 0:=matrix_leaf (by decide)
abbrev pMF:=b pME pME
abbrev pMG:=b pMF pMF
lemma pMH:Aug 1 7 23 0 84 11 0:=matrix_leaf (by decide)
abbrev pMI:=c (a (o Rm Rm) (f iM iM)) (b pMH pMH)
abbrev pMJ:=B 2 pMI pMI
abbrev pMK:=E 8 (g (p pMD pMD) (b pMG pMG)) (B 4 pMJ pMJ)
abbrev Sz:=E 20 (r pMB pMB) (E 10 pMK pMK)
lemma SA:Aug 1 11 46 0 275 21 0:=matrix_leaf (by decide)
abbrev SB:=b SA (b SA SA)
abbrev SC:=b SB SB
abbrev SD:=d SC SC
lemma pML:Aug 1 3 46 0 90 16 0:=matrix_leaf (by decide)
lemma SE:Aug 1 8 46 0 216 19 0:=matrix_leaf (by decide)
abbrev pMM:=b SE (b SE SE)
abbrev pMN:=A 423 (A 190 pK7 pK7) (A 93 (G 165 pLZ pLZ) (B 33 (B 30 Sz Sz) (k Sz (s (c SD SD) (j SD (q SC (k SB (g (k pFW (c pFK (b pML pML))) (b pMM pMM)))))))))
abbrev pMO:=D 803 pMN pMN
lemma rR5:Aug 46 158 201 3625 0 0 0:=F 3212 (A 207 (B 170 (A 18 pIJ pIJ) (A 85 pI0 pI0)) (A 108 (E 44 (D 13 (B 21 pI1 pI1) (D 10 (m rzZ (b (c (c (e (i bW k4) (a OA bS)) (b pI2 pI2)) (b pI3 pI3)) (c pI5 pI5))) (A 5 pI6 pI6))) (D 29 (q (A 6 pI9 pI9) (b pIR (a pJB pJB))) (D 9 (r (C 9 (q pJD pJD) (B 9 rz2 (F 9 rz3 (h (h (H 3 nA xT) F1) (h (n nA sM) F1))))) (g pJG (b Sa (b pJH pJH)))) (F 9 (b Sb pJI) (D 9 pJI (D 5 (i pJK pJK) (F 5 Go (F 5 Go (F 5 Go (D 5 Go pJG)))))))))) (C 54 (A 28 (D 14 (D 6 pJN pJN) (D 8 (q pJQ pJQ) (B 6 (l (a (b (b OQ OQ) (a iM iM)) (d pJT pJT)) (D 2 (c pJU pJU) (i (d (d iL iL) (a MB MB)) (i (d gI (u rz4 nK)) (L 1 psC prE))))) (j pJY pJY)))) (B 14 (E 7 pJ2 pJ2) (E 7 pJ8 pJ8))) (B 27 pKG pKG)))) (C 1606 pMO pMO)
lemma rAI:Aug 1 11 146 0 650 87 0:=matrix_leaf (by decide)
abbrev uK:=a tF a8
abbrev SF:=e aF pxD
abbrev Av:=a fN aP
lemma rAJ:Aug 1 4 73 0 56 59 0:=matrix_leaf (by decide)
abbrev pMP:=a bI bI
abbrev SG:=e aF yN
abbrev pMQ:=e pMP SG
abbrev pMR:=B 2 rAJ (o pMQ pMQ)
abbrev pMS:=x (b (m (e (a uK aF) SF) (i (a Av aH) (e zE lF))) (a (a EB EB) (a k7 (a OG x6)))) (D 2 pMR pMR)
lemma rAK:Aug 1 3 73 0 42 59 0:=matrix_leaf (by decide)
abbrev pMT:=e i5 iW
abbrev SH:=a cC aP
abbrev Aw:=a a9 SH
abbrev pMU:=a Aw (a pyC bJ)
abbrev pMV:=m rAK (d (i (a zE c4) pMT) pMU)
abbrev pMW:=q pMV pMV
abbrev GB:=s q6 kX
abbrev GC:=a ps8 ps8
abbrev GD:=f kX nA
abbrev pMX:=h GC (h jF GD)
abbrev Ax:=a jF jF
abbrev GF:=g OP iY
lemma rAL:Aug 1 6 146 0 348 88 0:=matrix_leaf (by decide)
abbrev mF:=a bI yP
abbrev SI:=e mF (e oR yN)
abbrev SJ:=v SI (p SI SI)
lemma rAM:Aug 1 3 146 0 207 77 0:=matrix_leaf (by decide)
lemma rAN:Aug 1 4 146 0 116 117 0:=matrix_leaf (by decide)
abbrev fZ:=T 1 a8 DL
abbrev pMY:=e aF fZ
abbrev pMZ:=e pMP pMY
abbrev pM0:=o pMZ pMZ
lemma rAO:Aug 1 6 146 0 174 117 0:=matrix_leaf (by decide)
abbrev pM1:=a (a tO x5) c4
abbrev pM2:=c (i pM1 pMT) pMU
abbrev pM3:=y (F 4 rAM (B 4 rAN (i pM0 pM0))) (B 6 rAO (h pM2 pM2))
abbrev pM4:=B 10 pM3 pM3
lemma rAP:Aug 1 3 73 0 24 65 0:=matrix_leaf (by decide)
abbrev GG:=a dQ dQ
abbrev pM5:=i aP oH
abbrev GH:=i GG pM5
abbrev pM6:=a SH SH
abbrev pM7:=a pM6 (a i1 EH)
abbrev pM8:=m rAP (d (i (a i5 c4) GH) pM7)
abbrev pM9:=q pM8 pM8
lemma SK:Aug 1 6 37 0 111 0 3:=matrix_leaf (by decide)
lemma rAQ:Aug 1 6 146 0 420 76 0:=matrix_leaf (by decide)
lemma pNA:Aug 1 6 36 0 108 0 3:=matrix_leaf (by decide)
abbrev pNB:=h (b pNA pNA) (h pBH (h lV puL))
abbrev GI:=i cC oH
abbrev pNC:=a aH EC
abbrev pND:=d (i (a fT aH) (i aH GI)) (a (a aH aH) pNC)
abbrev pNE:=D 6 SJ (q pND pND)
abbrev pNF:=D 9 pNE pNE
abbrev pNG:=C 36 (D 15 (A 6 pM9 pM9) (D 6 (h (A 6 (a Ax Ax) (A 6 Ax (A 6 jF (s t9 t9)))) (a (a (a (f x0 nA) jF) Ax) (b SK (b SK SK)))) (B 6 rAQ (h pNB pNB)))) (A 18 pNF pNF)
abbrev SM:=B 63 pNG pNG
abbrev SN:=D 126 SM SM
lemma pNH:Aug 1 3 146 0 243 65 0:=matrix_leaf (by decide)
lemma rAR:Aug 1 3 146 0 51 129 0:=matrix_leaf (by decide)
abbrev pNI:=a fQ c4
abbrev SO:=e c4 iW
abbrev SP:=k rAR (e (e pNI SO) (e pM6 (a Av bJ)))
abbrev pNJ:=m pNH (m pNH SP)
abbrev pNK:=q SP SP
lemma rAS:Aug 1 12 146 0 204 129 0:=matrix_leaf (by decide)
abbrev pNL:=c (i pNI GH) pM7
abbrev GJ:=j pNL pNL
abbrev pNM:=B 12 rAS (A 6 GJ GJ)
lemma rAT:Aug 1 24 146 0 408 129 0:=matrix_leaf (by decide)
abbrev pNN:=y GJ GJ
abbrev GK:=B 24 rAT (A 12 pNN pNN)
abbrev pNO:=C 24 GK GK
abbrev pNP:=C 96 (C 48 (C 24 (F 12 (q pNJ pNJ) (D 6 pNK pNK)) (B 12 pNM pNM)) (B 24 GK GK)) (B 48 pNO pNO)
abbrev pNQ:=B 186 pNP pNP
abbrev pNR:=B 744 (C 504 (C 252 (D 126 (F 40 (D 27 (B 18 rAI (A 9 pMS pMS)) (D 15 (A 6 pMW pMW) (D 6 (h (h (a (a GB jF) GC) pMX) (h (a GC GC) (h Ax (h jF GF)))) (B 6 rAL (h SJ SJ))))) (D 20 pM4 pM4)) SM) SN) (C 252 SN SN)) (B 372 pNQ pNQ)
lemma rR6:Aug 47 146 190 3422 0 0 0:=E 1711 pNR pNR
lemma mG:Aug 1 15 48 0 345 25 0:=matrix_leaf (by decide)
abbrev SQ:=b mG mG
abbrev pNS:=b SQ SQ
lemma rAU:Aug 1 3 48 0 69 25 0:=matrix_leaf (by decide)
lemma rAV:Aug 1 4 48 0 92 25 0:=matrix_leaf (by decide)
abbrev pNT:=e MS MS
abbrev SR:=B 4 rAV (A 4 (b Oj Oj) (i pNT pNT))
lemma Ay:Aug 1 19 48 0 475 23 0:=matrix_leaf (by decide)
abbrev pNU:=b Ay (b Ay Ay)
abbrev pNV:=b Ay (b pNU pNU)
abbrev pNW:=c (D 15 pNS (B 15 SQ (B 15 mG (B 15 mG (B 15 mG (B 15 mG (B 15 mG (B 15 mG (C 8 (F 4 (q rAU (a pKO xY)) SR) (x SR SR)))))))))) (b Ay (b pNV pNV))
abbrev pNX:=f oB b9
abbrev SS:=k P0 pNX
abbrev GM:=a i9 lY
abbrev pNY:=a (a SS (d lY lY)) (d GM GM)
abbrev pNZ:=O 1 dE rE
abbrev pN0:=e (a Dq Dq) (e Dq (n pNZ mE))
abbrev pN1:=a E7 o3
abbrev GN:=a pN1 pzC
abbrev GO:=d DV DV
lemma SU:Aug 1 4 9 0 27 0 1:=matrix_leaf (by decide)
abbrev uL:=b SU SU
abbrev SV:=a GO uL
lemma pN2:Aug 1 4 8 0 16 4 0:=matrix_leaf (by decide)
abbrev pN3:=b pN2 ryF
abbrev pN4:=a lH lH
lemma rAW:Aug 1 3 68 0 93 37 0:=matrix_leaf (by decide)
abbrev SW:=d s6 s6
abbrev SX:=a pz0 SW
abbrev pN5:=m (a y2 pN4) (m rAW (a SX (a SW SW)))
lemma pN6:Aug 1 3 34 0 75 9 0:=matrix_leaf (by decide)
abbrev pN7:=b pN6 pN6
lemma SY:Aug 1 3 34 0 63 13 0:=matrix_leaf (by decide)
lemma rAX:Aug 1 3 17 0 6 15 0:=matrix_leaf (by decide)
abbrev pN8:=h aX lS
abbrev SZ:=k rAX pN8
abbrev pN9:=d eO eO
abbrev pOA:=e c6 c6
abbrev pOB:=a c6 lX
lemma pOC:Aug 1 3 68 0 150 18 0:=matrix_leaf (by decide)
abbrev GP:=c (e pOA pOB) (b pOC pOC)
abbrev pOD:=a k3 k9
abbrev pOE:=q (h (b (c pBR pN7) (b pz2 pz2)) (d (m SY (a SZ (a n3 gW))) (a pN9 pN9))) (b GP (a (c pOD pOD) zD))
abbrev pOF:=D 18 (D 6 (q (h pNY pNY) (B 1 (e pN0 pN0) (g GN (a (a SV SV) (a SV (a pN3 uL)))))) (k pN5 pN5)) (D 9 pOE pOE)
abbrev pOG:=D 33 pOF pOF
lemma rAY:Aug 1 6 24 0 66 13 0:=matrix_leaf (by decide)
abbrev pOH:=a z9 z9
abbrev pOI:=f (L 3 aJ ER) (c s1 s1)
abbrev pOJ:=h pOI pOI
abbrev pOK:=d pK (n v9 m9)
abbrev S0:=d PO m9
abbrev GQ:=T 2 h0 S0
abbrev pOL:=c bL FA
abbrev pOM:=e (d jI jI) (t (t nF rB) (t d4 (X 2 0 0 (V d4) d4)))
abbrev GR:=E 2 (c (q FA (i pOK GQ)) (b FP (b FP pOL))) (o pOM pOM)
abbrev pON:=a gZ cD
lemma pOO:Aug 1 2 24 0 36 6 0:=matrix_leaf (by decide)
abbrev pOP:=a pv7 dN
abbrev S1:=e (d pON (d pOO pOO)) (a pOP pO)
abbrev pOQ:=F 1 dP (a Fq dN)
abbrev pOR:=j S1 (e (e pOQ pOQ) (a NL pDI))
lemma pOS:Aug 1 5 48 0 125 23 0:=matrix_leaf (by decide)
lemma rAZ:Aug 1 2 24 0 22 13 0:=matrix_leaf (by decide)
lemma rA0:Aug 1 3 24 0 15 19 0:=matrix_leaf (by decide)
abbrev pOT:=i (q (g rAZ (a FU g5)) (k rA0 (e k4 (a k5 cY)))) (d (i bS k4) (d pu3 (b N3 N3)))
abbrev pOU:=D 5 pOS (r pOS pOT)
lemma pOV:Aug 1 5 24 0 90 6 0:=matrix_leaf (by decide)
abbrev Az:=g aW (g aW eI)
abbrev pOW:=a (b Rg Rg) (f xI (c aA sK))
abbrev S2:=b pOW pOW
abbrev S3:=b (b (c (m (e gZ gZ) pE1) (b pOV pOV)) (a (b rvD Rg) (f NN Az))) S2
abbrev pOX:=D 25 (B 10 (C 12 (a (k rAY (m (a iK (d pE3 pE3)) (e (e As As) Gx))) pOH) (A 6 pOJ pOJ)) (A 5 GR GR)) (D 10 (B 10 pOR (D 5 pOU pOU)) (A 5 S3 S3))
abbrev pOY:=C 50 pOX pOX
abbrev pOZ:=E 100 pOY pOY
abbrev S4:=l S1 S1
abbrev pO0:=z S4 pOR
abbrev pO1:=g i4 uC
abbrev uM:=a wH wH
abbrev hN:=a aR Oz
abbrev pO2:=i aY Fm
lemma pO3:Aug 1 2 8 0 16 0 0:=matrix_leaf (by decide)
abbrev pO4:=d pO3 pO3
lemma pO5:Aug 1 2 17 0 26 4 0:=matrix_leaf (by decide)
abbrev S5:=a (a pO4 gY) (d pO5 pO5)
abbrev pO6:=d S5 S5
lemma AA:Aug 1 3 17 0 27 8 0:=matrix_leaf (by decide)
lemma pO7:Aug 1 3 17 0 9 14 0:=matrix_leaf (by decide)
abbrev pO8:=h aX g8
lemma uN:Aug 1 4 17 0 17 0 3:=matrix_leaf (by decide)
abbrev pO9:=b uN pB
abbrev pPA:=d (m AA (k pO7 pO8)) pO9
abbrev GS:=f eZ eZ
abbrev pPB:=u h5 pr2
abbrev pPC:=e GS pPB
abbrev pPD:=p pPC pPC
abbrev pPE:=l pPD pPD
abbrev pPF:=C 8 (y (d (i (a pO1 uM) (l hN pO2)) (d pO6 pO6)) (h pPA pPA)) (A 4 pPE pPE)
abbrev pPG:=E 17 pPF pPF
lemma mH:Aug 1 17 48 0 425 23 0:=matrix_leaf (by decide)
lemma S6:Aug 1 2 24 1 23 0 0:=matrix_leaf (by decide)
abbrev pPH:=d S6 x9
abbrev pPI:=a Dy eF
abbrev S7:=i (B 2 Oj (p pPH pPH)) (e pPI pPI)
abbrev S8:=B 17 mH (B 17 mH (C 9 (x S7 S7) (z S7 pOT)))
abbrev S9:=b mH mH
abbrev pPJ:=B 17 (b S9 S9) (B 17 S9 (B 17 mH (B 17 mH (B 17 mH (B 17 mH S8)))))
abbrev Ta:=C 17 pPJ pPJ
abbrev Tb:=f w0 w0
abbrev pPK:=b Tb Tb
abbrev pPL:=f zL zL
abbrev pPM:=b pPL pPL
abbrev c9:=a h0 h0
abbrev pPN:=d An c9
abbrev pPO:=l (a (f (O 1 gK (d nP e2)) Dt) pPK) (i pPM (E 2 pJJ pPN))
abbrev Tc:=E 5 GR GR
abbrev pPP:=E 20 (y pNS (h pPO pPO)) (E 10 Tc Tc)
lemma Td:Aug 1 7 24 0 63 15 0:=matrix_leaf (by decide)
abbrev pPQ:=b Td Td
lemma pPR:Aug 1 4 24 0 60 9 0:=matrix_leaf (by decide)
lemma rA1:Aug 1 2 24 0 18 15 0:=matrix_leaf (by decide)
abbrev pPS:=a MK eE
abbrev pPT:=l (b pPR pPR) (v rA1 (e pPS pPS))
abbrev pPU:=B 2 pPT pPT
abbrev GU:=f kY a3
abbrev AB:=h zY GU
abbrev jR:=d z1 fV
lemma rA2:Aug 1 6 15 0 48 0 3:=matrix_leaf (by decide)
lemma AC:Aug 1 6 15 0 48 7 0:=matrix_leaf (by decide)
lemma pPV:Aug 1 8 12 0 48 6 0:=matrix_leaf (by decide)
abbrev mI:=g cL c8
abbrev AD:=n mI o1
abbrev pPW:=u aR xQ
abbrev pPX:=f AD (f pPW pPW)
abbrev Te:=m yA pE1
lemma AE:Aug 1 5 24 0 45 15 0:=matrix_leaf (by decide)
lemma rA3:Aug 1 4 24 0 36 15 0:=matrix_leaf (by decide)
abbrev pPY:=c Oz Oz
abbrev pPZ:=d oF pPY
lemma GV:Aug 1 9 48 0 171 29 0:=matrix_leaf (by decide)
abbrev pP0:=b GV (b GV GV)
abbrev pP1:=A 9 (n Nq ptR) (a (z pHR (j Gw NY)) DH)
abbrev pP2:=B 9 pP1 pP1
abbrev Tf:=g g0 s1
abbrev pP3:=c Tf Tf
abbrev pP4:=b (f (F 9 bU Fh) ptY) (f (f Nd (w eD gK)) pP3)
abbrev Tg:=D 9 pP4 pP4
abbrev pP5:=a v7 v7
abbrev pP6:=f (c (v pvU Gw) pP5) (f M2 M2)
lemma rA4:Aug 1 5 12 0 25 7 0:=matrix_leaf (by decide)
lemma Th:Aug 1 15 48 0 435 19 0:=matrix_leaf (by decide)
abbrev pP7:=b Th Th
abbrev pP8:=b pP7 pP7
abbrev AF:=c fU fU
abbrev pP9:=c AF AF
abbrev pQA:=d pr1 pr1
lemma pQB:Aug 1 4 12 0 32 4 0:=matrix_leaf (by decide)
abbrev pQC:=E 2 (b pP9 pP9) (E 2 (f pQA pQA) (l (a jP jP) (D 2 pQB (B 2 pQB (a (O 2 kG D8) dN)))))
abbrev GW:=g l4 FB
abbrev Ti:=g l4 GW
abbrev pQD:=g l4 Ti
abbrev GX:=h (f pBU nU) GU
abbrev pQE:=F 1 l4 l6
lemma rA5:Aug 1 12 15 0 60 0 8:=matrix_leaf (by decide)
abbrev pQF:=c dY dY
abbrev pQG:=b (E 5 (z pQD GX) (l (h pCH Qw) (o pQE pQE))) (f (g zR (g zR (d pB4 zR))) (b rA5 (c pQF pQF)))
abbrev pQH:=c (e OO ps7) pO
abbrev pQI:=s AD pQH
abbrev pQJ:=d tS tS
abbrev pQK:=c pQJ pQJ
lemma rA6:Aug 1 5 12 0 30 6 0:=matrix_leaf (by decide)
abbrev pQL:=d NJ (Z 15 0 0 (U (V (U gA))) (V (U vY)))
abbrev pQM:=g rA6 (f pQL pQL)
lemma rA7:Aug 1 5 24 0 60 12 0:=matrix_leaf (by decide)
abbrev pQN:=S 0 (k Oc kZ) kK
abbrev pQO:=a iA iA
abbrev pQP:=a yI yI
abbrev pQQ:=B 21 (B 20 (E 2 pQC pQC) (E 10 pQG pQG)) (B 11 Tc (E 5 (b (s pQI pQI) (f pQK pQK)) (z (a pQM pQM) (d (r rA7 (q (v x9 (p S6 S6)) (a pQN pQO))) (a pQP pQP)))))
lemma Tj:Aug 1 18 48 0 450 23 0:=matrix_leaf (by decide)
lemma Tk:Aug 1 9 48 0 225 23 0:=matrix_leaf (by decide)
abbrev pQR:=b Tk Tk
abbrev pQS:=b pQR pQR
abbrev pQT:=d Tk (b pQS pQS)
abbrev pQU:=g fM Tb
abbrev pQV:=f pQU pQU
abbrev pQW:=u fC w0
abbrev pQX:=a pQW pQW
abbrev pQY:=E 2 (b pQV pQV) (l (b pQX pQX) (i pr9 pPN))
abbrev pQZ:=D 5 (B 2 pQY pQY) (d S3 (b S2 S2))
abbrev rA8:=G 298 (G 68 (B 34 (B 68 (B 34 (C 9 (x S4 S4) pO0) pPG) (B 34 pPG (C 17 S8 S8))) Ta) (B 34 Ta Ta)) (B 117 (B 129 (B 26 pPP pPP) (E 63 (C 36 (A 15 (D 8 (D 7 (b pPQ pPQ) (B 7 Td (b (a Ry xG) (a Ak Rl)))) (B 4 pPU pPU)) (B 9 (s (b (c AB (c jR jR)) (c (c Qk Qk) (b rA2 AC))) (b (f (c pwJ (b PX PX)) (b pPV pPV)) pPX)) (c (F 6 Te (D 6 AE (k Te Te))) (g AE (g AE (d AE (b AE (g rA3 (a pPZ pPZ))))))))) (D 36 (b GV (b pP0 pP0)) (B 18 pP2 pP2))) (c (A 27 (E 18 Tg Tg) (E 9 Tg (r (B 2 pP6 pP6) (E 5 (g rA4 (u bD (f pp8 pp8))) (F 5 ND (D 5 ND (H 5 qR (L 5 bB pw0)))))))) (b Th (b pP8 pP8))))) (E 27 (E 45 pQQ pQQ) (D 18 (b (B 9 Tj (B 9 Tj (B 9 Tj pO0))) (d pQT pQT)) (A 9 pQZ pQZ))))
abbrev pQ0:=a dL dL
abbrev Tl:=a (a z4 dL) pQ0
abbrev Tm:=T 1 cV cV
abbrev pQ1:=h (e Tl Tl) (i Tl (a (a Tm dL) pQ0))
abbrev Tn:=e fS fS
abbrev pQ2:=e Tn (a fS eR)
abbrev uO:=d fO O3
abbrev AG:=a (Z 3 1 0 (U (V (U cF))) wU) uO
abbrev pQ3:=e AG AG
lemma pQ4:Aug 1 3 18 0 18 12 0:=matrix_leaf (by decide)
lemma GY:Aug 1 3 18 0 18 0 2:=matrix_leaf (by decide)
abbrev To:=b GY GY
abbrev Tp:=d pQ4 To
abbrev Tq:=a (L 1 FC (u FC (f rG Mz))) MO
abbrev pQ5:=C 15 (z pQ1 pQ1) (A 9 (j (d pQ2 (a pA2 (a eR eR))) (g pQ2 (a (a y4 y4) (a (a Dj dT) pzG)))) (y (e pQ3 (a AG Tp)) (i (i Tq Tq) (a Tq (g a9 (d To To))))))
abbrev Tr:=a y6 lH
abbrev pQ6:=e yO yO
abbrev pQ7:=i eO pQ6
abbrev pQ8:=i Tr pQ7
abbrev pQ9:=a pA2 pzJ
abbrev GZ:=h (v GN (p GN GN)) (c pQ8 pQ9)
abbrev pV:=a (f F6 F6) jF
abbrev Ts:=h pV (a pBG jF)
abbrev pRA:=B 6 GZ GZ
abbrev Tt:=C 24 (D 15 GZ (B 9 GZ (A 6 (a (a (h kV pBG) pV) (a pV pV)) (h (a (h kV GB) pV) Ts)))) (D 12 pRA pRA)
abbrev Tu:=D 90 (B 45 (B 25 pQ5 pQ5) Tt) (B 45 Tt Tt)
abbrev pRB:=h aB g8
abbrev pRC:=a (c eR eR) PI
abbrev pRD:=b (c (a pRB lH) pA1) pRC
abbrev AH:=T 1 aO hB
abbrev G0:=a AH i6
abbrev pRE:=c (v G0 (p G0 G0)) pRC
abbrev pRF:=i Tr (i lH pQ6)
abbrev uP:=a lX a9
abbrev pRG:=d pRF (a y2 uP)
abbrev pRH:=q pRG pRG
abbrev G1:=a nQ gQ
abbrev Tv:=a G1 n4
abbrev Tw:=e Tv Tv
abbrev pRI:=a fS eO
lemma pRJ:Aug 1 3 34 0 34 0 2:=matrix_leaf (by decide)
abbrev pRK:=i eO (i cC EZ)
abbrev pRL:=A 4 (e Tw (d pRI (b pRJ pRJ))) (i Tw (D 2 pzU pRK))
abbrev pRM:=D 7 pRL pRL
abbrev pRN:=C 28 (A 12 (A 6 (j pRD pRD) (k pRE pRE)) (y pRH pRH)) (C 14 pRM pRM)
abbrev pRO:=B 52 pRN pRN
lemma rA9:Aug 1 3 137 0 12 133 0:=matrix_leaf (by decide)
lemma rBA:Aug 1 3 68 0 0 0 3:=matrix_leaf (by decide)
lemma rBB:Aug 1 3 68 0 0 68 0:=matrix_leaf (by decide)
abbrev Tx:=h (b rBA rBB) (h (b rxR rxS) pz7)
abbrev G2:=k rA9 Tx
lemma Ty:Aug 1 3 137 0 264 49 0:=matrix_leaf (by decide)
abbrev uQ:=m Ty G2
abbrev Tz:=b Ty Ty
abbrev pRP:=c uQ (d Tz Tz)
abbrev pRQ:=y (D 6 (q G2 G2) (q uQ uQ)) (k pRP pRP)
abbrev pRR:=B 18 pRQ pRQ
abbrev pRS:=D 36 pRR pRR
lemma rBC:Aug 1 6 137 0 24 133 0:=matrix_leaf (by decide)
abbrev pRT:=j uQ uQ
abbrev pRU:=C 12 (y (B 6 rBC (j Tx Tx)) (j G2 (m Tz uQ))) (y pRT pRT)
abbrev pRV:=B 24 pRU pRU
abbrev pRW:=B 48 pRV pRV
abbrev pRX:=B 336 (C 393 (D 185 Tu Tu) (D 208 Tu (B 104 pRO pRO))) (C 192 (D 72 pRS pRS) (B 96 pRW pRW))
lemma rR7:Aug 48 137 182 3279 0 0 0:=E 2198 (A 519 (D 400 (B 132 (E 15 pNW pNW) (C 66 pOG pOG)) (B 200 pOZ pOZ)) rA8) (C 1099 pRX pRX)
abbrev TA:=j (a FJ FJ) (m aN pQN)
abbrev pRY:=a y6 eO
abbrev pRZ:=d (i pRY pQ7) pQ9
abbrev pR0:=q pRZ pRZ
abbrev TB:=y pR0 pR0
abbrev pR1:=D 24 (B 12 (A 6 (a (s (f kV kV) TA) (c pV pV)) (j Ts Ts)) TB) (B 12 TB TB)
lemma rBD:Aug 1 7 69 0 70 59 0:=matrix_leaf (by decide)
abbrev pR2:=a c6 cN
abbrev pR3:=i i1 (i dS (a rH aQ))
abbrev pR4:=e (a o9 o3) EV
abbrev G3:=e Ps y9
abbrev pR5:=v rxZ (p G3 G3)
abbrev pR6:=B 2 pR5 pR5
abbrev pR7:=C 8 (B 7 rBD (b (x (i pR2 pR3) (l pR4 pR4)) (a (a py8 py9) pzA))) (D 4 pR6 pR6)
lemma AI:Aug 1 15 138 0 300 118 0:=matrix_leaf (by decide)
abbrev G4:=o G3 G3
abbrev pR8:=l G4 G4
abbrev pR9:=D 45 (A 45 pR1 pR1) (B 15 (A 15 pR7 pR7) (B 15 AI (B 15 AI (B 15 AI (B 15 AI (B 15 AI (C 8 (x (e (e (a fS cN) pBI) (e (a i1 i1) pBI)) (i G4 G4)) (A 4 pR8 pR8))))))))
abbrev TC:=p bE bE
abbrev pSA:=f xN kO
abbrev pSB:=B 2 pSA pSA
abbrev pSC:=H 8 (O 7 bA (D 7 bA (B 7 bA (G 4 pCE (G 2 TC TC))))) (G 4 pSB pSB)
lemma f0:Aug 1 6 15 0 45 0 3:=matrix_leaf (by decide)
abbrev pSD:=F 15 f0 pSC
abbrev G5:=b f0 f0
abbrev pSE:=b f0 G5
abbrev pSF:=b o7 zD
abbrev pSG:=g o7 (d pSF pSF)
abbrev pSH:=b zN (b zN zN)
abbrev pSI:=g zN (d pSH pSH)
abbrev TD:=a (f PQ nL) (b lV lV)
abbrev TE:=f fG kL
lemma pSJ:Aug 1 6 34 0 96 18 0:=matrix_leaf (by decide)
abbrev pSK:=d lC lC
abbrev pW:=a hG pSK
abbrev TF:=c pW pW
abbrev TG:=c pW TF
abbrev TH:=b (a (a (a TE lV) PI) zD) (a (b pSJ pSJ) TG)
abbrev pSL:=y (q (a (h TD TD) (b zD zD)) TH) (q TH TH)
abbrev pSM:=C 30 (a (a (A 15 (E 15 pSC pSD) (E 15 (d pSE pSE) (F 15 f0 (F 15 f0 (F 15 f0 (F 15 f0 (F 15 f0 pSD))))))) (g o7 (c pSG pSG))) (g zN (c pSI pSI))) (A 15 pSL pSL)
abbrev pSN:=B 75 pSM pSM
abbrev pSO:=a lS dQ
abbrev pSP:=e (a E7 i6) (e i6 uK)
lemma TI:Aug 1 7 10 0 0 0 7:=matrix_leaf (by decide)
lemma rBE:Aug 1 7 10 0 0 10 0:=matrix_leaf (by decide)
abbrev TJ:=b TI rBE
abbrev pSQ:=a o1 TJ
abbrev pSR:=o y5 y5
abbrev TK:=A 7 (c (x (h (a o5 o5) (h cN pSO)) (l pSP pSP)) (a (a pSQ pSQ) (b rxX rxY))) (x (j pzB (i (a (e gG i7) (b rx6 rx7)) (o Pr Pr))) (l pSR pSR))
abbrev pSS:=v y5 (p y5 y5)
abbrev pST:=p uK uK
abbrev TL:=h pSS (m pzB (i (a (e gH Ny) P4) (i P4 pST)))
lemma rBF:Aug 1 6 69 0 180 39 0:=matrix_leaf (by decide)
abbrev pSU:=k rBF pSS
abbrev TM:=t tU tU
abbrev pSV:=k z5 tG
lemma pSW:Aug 1 3 17 0 24 9 0:=matrix_leaf (by decide)
abbrev TN:=d pSW s6
abbrev pSX:=d TN TN
lemma pSY:Aug 1 6 35 0 48 27 0:=matrix_leaf (by decide)
abbrev TO:=a aV aV
abbrev pSZ:=e TO i7
abbrev G6:=o i8 i8
abbrev pS0:=j y1 (i pSZ G6)
abbrev TP:=a i1 a9
abbrev pS1:=c TP TP
abbrev pS2:=F 12 TL (A 6 (q pSU pSU) (h (a (T 3 (t TM TM) (b pSV Fk)) (d pSX pSX)) (b (k pSY pS0) (b pSY pS1))))
lemma rBG:Aug 1 7 138 0 316 93 0:=matrix_leaf (by decide)
lemma TQ:Aug 1 5 69 0 135 42 0:=matrix_leaf (by decide)
abbrev pS3:=e o3 uK
abbrev pS4:=a (a h3 kR) EB
abbrev pS5:=D 5 (b TQ (b TQ TQ)) (b (m (e (a hH i6) pS3) pRF) (a pzI pS4))
abbrev pS6:=B 6 TL TL
abbrev TR:=D 12 pS6 pS6
abbrev pS7:=C 82 (C 36 (B 28 TK (B 14 TK TK)) (C 18 pS2 pS2)) (C 48 (C 24 (B 10 rBG (A 5 pS5 pS5)) TR) (C 24 TR TR))
lemma rBH:Aug 1 12 69 0 481 29 0:=matrix_leaf (by decide)
abbrev pS8:=c s6 s6
abbrev pS9:=c oA oA
lemma rBI:Aug 1 5 6 0 25 1 0:=matrix_leaf (by decide)
abbrev pTA:=a pS9 (f Ea Nk)
lemma AJ:Aug 1 2 35 0 28 21 0:=matrix_leaf (by decide)
abbrev pTB:=g AJ (g AJ (g AJ s3))
lemma AK:Aug 1 6 9 0 45 0 1:=matrix_leaf (by decide)
lemma pTC:Aug 1 6 6 0 36 0 0:=matrix_leaf (by decide)
abbrev pTD:=b pTC pTC
abbrev pTE:=b AK (b AK (f ptB e6))
abbrev pTF:=d jB jB
abbrev pTG:=a (t jP jP) pTF
abbrev pTH:=t iE iE
lemma AL:Aug 1 5 69 0 85 52 0:=matrix_leaf (by decide)
abbrev AM:=e o2 tF
abbrev mJ:=a o2 iR
abbrev AN:=a AM mJ
abbrev eT:=S 0 cE aY
abbrev pTI:=b AL (b AL AL)
lemma pTJ:Aug 1 2 34 0 56 6 0:=matrix_leaf (by decide)
abbrev pTK:=a (d pTJ pTJ) pA4
lemma rBJ:Aug 1 4 69 0 120 39 0:=matrix_leaf (by decide)
abbrev pTL:=d o5 o5
lemma rBK:Aug 1 6 69 0 228 31 0:=matrix_leaf (by decide)
abbrev pTM:=a GM zB
abbrev G7:=e EZ fN
lemma pTN:Aug 1 3 18 0 39 5 0:=matrix_leaf (by decide)
abbrev pTO:=c G7 (b pTN pTN)
abbrev pTP:=h (q (c pTK pTK) (q rBJ (h (a pTL pTL) (h (d cN cN) (a lG M0))))) (k rBK (h (d pTM pTM) (h (d zB zB) (k Fg pTO))))
lemma pTQ:Aug 1 3 138 0 357 19 0:=matrix_leaf (by decide)
abbrev pTR:=a (f eM eM) Qh
abbrev pTS:=d pTR pTR
abbrev pTT:=w fH w9
abbrev TS:=g fE jB
abbrev pTU:=a pTT TS
abbrev pTV:=h (a pTS pTS) (h (b pTU pTU) (a (d (s eF pt7) Qh) (b TS TS)))
abbrev TT:=h (d y2 y2) (d (h s6 Pg) pzZ)
lemma TU:Aug 1 4 69 0 12 66 0:=matrix_leaf (by decide)
lemma pTW:Aug 1 2 69 0 12 63 0:=matrix_leaf (by decide)
abbrev TV:=d Pm DU
abbrev pTX:=a (n aG tE) TV
abbrev pTY:=b (m pTW (m pTW (i (a (e gH i7) P4) P5))) (a (g P9 (d P9 S5)) (c pTX pTX))
abbrev pTZ:=B 6 (j (q TT TT) (m TU (q TU (k TU TT)))) (j pTY pTY)
lemma rBL:Aug 1 3 17 0 30 7 0:=matrix_leaf (by decide)
abbrev pT0:=g rBL zB
abbrev pT1:=d pT0 pT0
abbrev pT2:=b (c TD (a pTH (u iE (t iC iC)))) (c pT1 pT1)
lemma pT3:Aug 1 6 9 0 54 0 0:=matrix_leaf (by decide)
abbrev pT4:=b AK (b AK AK)
abbrev pT5:=b pBK pBK
abbrev pT6:=s nL (m DD PQ)
abbrev TW:=g x3 lY
abbrev pT7:=d TW TW
abbrev pT8:=b (f pT6 (b NG (d gW gW))) (f pT7 pT7)
abbrev pT9:=A 9 (h pT2 pT2) (A 6 (d (m (a puU (b pT3 pT3)) (a (w sT (d O2 O2)) (d pT4 pT4))) (d pT5 pT5)) (s pT8 pT8))
abbrev TX:=A 30 (D 15 pTZ pTZ) (D 15 pT9 pT9)
abbrev TY:=B 531 (C 300 (D 135 pR9 pR9) (B 150 pSN pSN)) (B 211 (B 160 pS7 pS7) (C 120 (C 60 (D 21 (A 5 (r rBH (l (b (h (a pS8 pS8) (h PI (a tG (f kL eC)))) (a (a pTA pTA) (g AJ pTB))) (e (a (a (t (d psG cW) jP) pTE) pTG) (e pTG (a (w (w bE kE) pTH) pTE))))) (c (d (r AL (j (e AN (e mJ eT)) (i pOB (e c6 fQ)))) (b AL (a (a pz5 pz5) E1))) (d pTI pTI))) (D 9 (D 6 pTP pTP) (F 6 (c (e (e Tr pzH) (e pA1 pzH)) (b pTQ pTQ)) (h pTV pTV)))) TX) (C 60 TX TX)))
lemma rR8:Aug 48 138 183 3303 0 0 0:=E 2202 TY (C 1101 TY TY)
abbrev pUA:=a Gz PY
lemma rBM:Aug 1 3 24 0 18 18 0:=matrix_leaf (by decide)
abbrev pUB:=w bE gE
abbrev pUC:=d pUB DQ
abbrev pUD:=n (w nV w8) TM
abbrev pUE:=z (c (q pUA (q rBM (a (a pvH wU) pvK))) (g pUA (T 0 GA GA))) (i (l (a (t (d f8 qT) v3) (t eA eA)) (E 1 pUC pUC)) (E 1 pUD pUD))
abbrev pUF:=B 8 pUE pUE
lemma pUG:Aug 1 11 25 0 99 16 0:=matrix_leaf (by decide)
abbrev pUH:=b pUG pUG
lemma pUI:Aug 1 5 25 0 60 13 0:=matrix_leaf (by decide)
abbrev AO:=h cY D2
abbrev TZ:=a aN c1
abbrev pUJ:=c (h iP AO) TZ
abbrev pUK:=h sL (f eH a3)
abbrev pUL:=B 9 (b pUH pUH) (C 9 (b pUI (b pUI (a n5 k7))) (B 6 pUJ (h Ob pUK)))
abbrev pUM:=C 9 pUL pUL
abbrev pUN:=E 36 (E 16 pUF pUF) (E 18 pUM pUM)
abbrev pUO:=B 68 pUN pUN
abbrev pUP:=a q1 q1
abbrev pUQ:=O 1 b5 h7
abbrev pUR:=e (a pUP pUP) (e (a eM eM) (e iE pUQ))
abbrev T0:=p pUR pUR
abbrev pUS:=f psP psP
abbrev pUT:=w rI OJ
abbrev G8:=b psM psM
abbrev T1:=b (f (a eY cI) (f wV dJ)) G8
abbrev pUU:=e (a pUS pUS) (e (f pUT pUT) (f (O 1 q6 (t nF pqP)) T1))
abbrev pUV:=l T0 T0
abbrev pUW:=C 8 (l T0 (o pUU pUU)) (x pUV pUV)
abbrev pUX:=B 12 pUW pUW
lemma rBN:Aug 1 11 17 0 33 14 0:=matrix_leaf (by decide)
abbrev pUY:=v rzL (H 2 zH (c xN eE))
abbrev pUZ:=f oZ oZ
abbrev pU0:=B 2 rBN (f pUY (f sG pUZ))
abbrev pU1:=B 2 pU0 pU0
abbrev pU2:=D 4 pU1 pU1
abbrev pU3:=E 8 pU2 pU2
abbrev pU4:=f (o Qv Qv) (f pz8 dV)
abbrev pU5:=B 2 pU4 pU4
lemma rBO:Aug 1 13 17 0 120 0 6:=matrix_leaf (by decide)
lemma pU6:Aug 1 6 17 0 90 2 0:=matrix_leaf (by decide)
abbrev T2:=b pU6 pU6
abbrev G9:=a o4 sS
lemma Ha:Aug 1 3 13 0 9 10 0:=matrix_leaf (by decide)
abbrev pU7:=b Ha Ha
abbrev pU8:=d pU7 pU7
abbrev pU9:=s (c pU8 pU8) (s (f wZ (t eD eD)) (s QK ER))
lemma rBP:Aug 1 2 25 0 24 13 0:=matrix_leaf (by decide)
abbrev T3:=a (o pwL pwL) Q1
lemma pVA:Aug 1 6 25 0 78 12 0:=matrix_leaf (by decide)
abbrev pVB:=c (v rBP T3) (b pVA pVA)
abbrev T4:=B 2 pVB pVB
lemma pVC:Aug 1 4 25 0 60 10 0:=matrix_leaf (by decide)
lemma Hb:Aug 1 2 25 0 20 15 0:=matrix_leaf (by decide)
abbrev pVD:=h iM uH
abbrev pVE:=h (e pEP pEP) pVD
abbrev Hc:=a tE (a cI bU)
lemma pX:Aug 1 5 25 0 50 15 0:=matrix_leaf (by decide)
lemma T5:Aug 1 2 25 0 25 0 1:=matrix_leaf (by decide)
abbrev f1:=a DR eJ
abbrev hO:=a pwM f1
abbrev pY:=c hO hO
abbrev Hd:=g T5 pY
abbrev pVF:=b pX Hd
lemma pVG:Aug 1 22 24 0 198 15 0:=matrix_leaf (by decide)
abbrev T6:=c pY pY
abbrev T7:=c hO T6
abbrev pZ:=a (b pVG pVG) (c hO (c T7 T7))
abbrev He:=a jH jH
abbrev pVH:=a gN c3
abbrev T8:=e jH pVH
abbrev pVI:=e He T8
abbrev T9:=O 3 h6 Nx
abbrev pVJ:=h z9 (H 3 w9 T9)
abbrev Ua:=h pOH pVJ
abbrev pVK:=G 125 (B 136 pUO pUO) (B 77 (B 24 pUX pUX) (C 11 (A 34 (D 16 pU3 pU3) (D 17 (E 9 (D 4 pU5 pU5) (B 6 (k rBO (j (b T2 T2) (d pz0 G9))) (k pU9 pU9))) (D 9 (B 4 T4 T4) (r T4 (b (z (b pVC pVC) (F 5 Hb pVE)) (g Hc (g Hc (g Hc pVF)))))))) (B 11 pZ (B 11 pZ (B 11 pZ (B 11 pZ (B 11 pZ (B 11 pZ (B 11 pZ (y (j (p pVI pVI) Ua) (j Ua Ua)))))))))))
abbrev pVL:=G 397 pVK pVK
abbrev pVM:=E 794 pVL pVL
lemma rR9:Aug 49 130 176 3176 0 0 0:=E 1588 pVM pVM
lemma Ub:Aug 1 7 50 0 105 35 0:=matrix_leaf (by decide)
abbrev AP:=a (H 2 aC rH) a5
abbrev pVN:=i iP AP
abbrev AQ:=a n9 bG
abbrev jS:=T 1 aM l8
abbrev AR:=e cD jS
abbrev pVO:=p AR AR
abbrev pVP:=B 7 Ub (B 7 Ub (B 7 Ub (x (e pVN (e aN AQ)) (i pVO pVO))))
abbrev AS:=n eJ Rk
abbrev uR:=T 2 aL (p NH NH)
abbrev pVQ:=i r2 uR
abbrev pVR:=x AO (l pVQ pVQ)
lemma rBQ:Aug 1 7 8 0 0 0 7:=matrix_leaf (by decide)
lemma rBR:Aug 1 7 8 0 0 8 0:=matrix_leaf (by decide)
lemma pVS:Aug 1 13 14 0 56 0 9:=matrix_leaf (by decide)
abbrev Uc:=f (c (g pwA Os) pLL) (b pVS pVS)
abbrev pVT:=b (b (E 7 (f AS AS) (f pVR (n fA (b rBQ rBR)))) Uc) (b Uc Uc)
lemma rBS:Aug 1 14 50 0 295 29 0:=matrix_leaf (by decide)
abbrev Ud:=e cD hM
abbrev Hf:=e cD cQ
abbrev Hg:=e Ud Hf
abbrev pVU:=i (d pON yA) (D 2 yD (e hM cQ))
abbrev pVV:=m Hg pVU
lemma pVW:Aug 1 2 13 0 20 3 0:=matrix_leaf (by decide)
abbrev Ue:=d pVW pVW
abbrev hP:=a iK Ue
lemma pVX:Aug 1 2 25 0 40 5 0:=matrix_leaf (by decide)
abbrev pVY:=d pVX pVX
abbrev hQ:=a hP pVY
abbrev Hh:=c hO pY
lemma pVZ:Aug 1 6 25 0 90 10 0:=matrix_leaf (by decide)
abbrev pV0:=b pVZ pVZ
abbrev pV1:=a Hh pV0
abbrev pV2:=c pV1 pV1
abbrev Uf:=b pV2 pV2
abbrev Hi:=a pq5 pq5
lemma pV3:Aug 1 12 25 0 120 15 0:=matrix_leaf (by decide)
abbrev uS:=T 1 fJ cQ
abbrev Ug:=o uS uS
lemma pV4:Aug 1 6 25 0 96 9 0:=matrix_leaf (by decide)
abbrev pV5:=b pV4 pV4
abbrev pV6:=h (H 3 (c Hi Hi) (s Hi (d OR (a v2 v2)))) (k pV3 (k pV3 (c (l uS Ug) pV5)))
abbrev pV7:=a NU n5
abbrev pV8:=D 5 (e (f pBQ pBQ) (n (u vW (g MP q5)) (b ru1 (f yH yH)))) (F 5 pX (F 5 pX (D 5 pX (r pX (r pX (r pX (A 5 Og pV7)))))))
abbrev pV9:=y pV8 pV8
abbrev pWA:=C 24 (B 6 pV6 pV6) (A 12 pV9 pV9)
abbrev Hj:=f c8 c8
abbrev pWB:=n bT Hj
lemma pWC:Aug 1 7 25 0 49 18 0:=matrix_leaf (by decide)
abbrev pWD:=b pWC pWC
abbrev AT:=u a7 nT
abbrev pWE:=e a3 AT
abbrev pWF:=e pO pWE
abbrev pWG:=o pWF pWF
lemma pWH:Aug 1 5 25 0 65 12 0:=matrix_leaf (by decide)
abbrev pWI:=b pWH pWH
abbrev pWJ:=b pWI pWI
abbrev pWK:=D 2 (d (b (a pHS Rl) (a pWB (a o1 o1))) (b pWD pWD)) (b pWG (d pWJ pWJ))
abbrev pWL:=D 9 pWK pWK
abbrev pWM:=G 18 pWL pWL
abbrev pWN:=g pK (d Pz jI)
abbrev pWO:=E 2 pPK (E 1 pWN pWN)
lemma Hk:Aug 1 2 14 0 6 11 0:=matrix_leaf (by decide)
abbrev jT:=S 0 aL aI
abbrev pWP:=d Hk (a jT jT)
abbrev pWQ:=d pWP pWP
lemma p0:Aug 1 2 7 0 4 5 0:=matrix_leaf (by decide)
abbrev pWR:=D 2 p0 uR
lemma AU:Aug 1 7 7 0 7 0 6:=matrix_leaf (by decide)
abbrev Hl:=g cL mI
abbrev AV:=w cL Hl
lemma Hm:Aug 1 5 7 1 24 0 0:=matrix_leaf (by decide)
abbrev pWS:=b sR sR
abbrev pWT:=b sR pWS
abbrev pWU:=E 1 pyA (O 1 c8 (b Hm pWT))
abbrev pWV:=z (i pWO pWO) (i (j (d pWQ pWQ) (a (g (D 2 z7 pWR) (u CX Ds)) (b AU (X 7 0 0 AU (V AV))))) (E 1 pWU pWU))
abbrev pWW:=B 9 pWV pWV
abbrev pWX:=B 18 pWW pWW
abbrev pWY:=G 72 (G 36 pWM pWM) (G 36 pWX pWX)
abbrev AW:=c f1 f1
abbrev eU:=c f1 AW
abbrev pWZ:=c eU eU
abbrev Hn:=f f1 pWZ
abbrev AX:=f pLM Hn
abbrev pW0:=p T8 T8
lemma Ho:Aug 1 12 14 0 84 7 0:=matrix_leaf (by decide)
abbrev Hp:=b Ho Ho
lemma Hq:Aug 1 6 14 0 42 7 0:=matrix_leaf (by decide)
abbrev Uh:=b Hq Hq
lemma AY:Aug 1 2 14 1 13 0 0:=matrix_leaf (by decide)
abbrev Ui:=c uB bG
abbrev pW1:=E 7 Hp (C 7 Uh (F 6 AY (h Ui Ui)))
abbrev pW2:=b pW1 AX
abbrev pW3:=b pW2 (b AX AX)
abbrev pW4:=c aS Sv
lemma rBT:Aug 1 13 14 0 91 7 0:=matrix_leaf (by decide)
abbrev pW5:=E 14 (D 7 (B 7 AX (B 7 AX (x pVJ (l pW0 pW0)))) pW3) (D 7 (B 7 (f (b Su (c pW4 pW4)) (b rBT Hn)) pW2) pW3)
abbrev pW6:=b bA fX
abbrev Hr:=b bA pW6
abbrev Uj:=w bA (d bA Hr)
abbrev Uk:=X 7 0 0 (V AU) (b AU AU)
abbrev pW7:=b Uk Uk
abbrev pW8:=b pvE pvE
abbrev pW9:=d pW8 pW8
abbrev Ul:=b DP w6
abbrev pXA:=G 1 Ul Ul
abbrev pXB:=O 4 (t Uj pW7) (B 4 (c pW9 pW9) (E 2 pXA pXA))
abbrev Um:=d Qt Qt
abbrev Hs:=F 1 r8 Ra
abbrev Ht:=u fC sL
abbrev pXC:=b Ht Ht
abbrev pXD:=f (w Hs (t v3 v3)) pXC
abbrev pXE:=p pXD pXD
abbrev pXF:=f kY kL
abbrev Un:=h zY pXF
abbrev pXG:=b AF AF
abbrev f2:=h aG fF
abbrev Uo:=a f2 aB
abbrev Up:=a Uo Pd
abbrev Hu:=c Up (a fU fU)
abbrev pXH:=c (b z2 z2) Pv
lemma Uq:Aug 1 2 30 0 30 15 0:=matrix_leaf (by decide)
abbrev p1:=d QC Uq
abbrev Ur:=S 0 bL bL
abbrev pXI:=W 0 Ur p1
abbrev pXJ:=g p1 pXI
lemma p2:Aug 1 3 15 0 30 0 1:=matrix_leaf (by decide)
abbrev AZ:=b p2 p2
abbrev Hv:=d p2 AZ
abbrev Us:=a Hv Hv
lemma pXK:Aug 1 6 30 0 120 10 0:=matrix_leaf (by decide)
lemma Ut:Aug 1 2 30 0 6 27 0:=matrix_leaf (by decide)
abbrev pXL:=m Ut Up
abbrev pXM:=q (d Us Us) (k pXK (k pXK (m Ut (m Ut pXL))))
abbrev Uu:=f jT pWS
abbrev Hw:=b ruY Uu
abbrev pXN:=T 2 r2 uR
lemma pXO:Aug 1 5 13 0 45 4 0:=matrix_leaf (by decide)
abbrev pXP:=c pXN (b pXO pXO)
lemma Uv:Aug 1 8 13 0 56 6 0:=matrix_leaf (by decide)
abbrev pXQ:=b a3 a3
abbrev Uw:=t pXQ pXQ
abbrev pXR:=w (D 4 (f rV Hw) (B 2 pXP pXP)) (b Uv (b Uv (b Uv (f Uw (t rU rU)))))
abbrev mK:=a fX fX
abbrev jU:=a bT bT
abbrev Ux:=e jE jE
abbrev Uy:=G 2 MM MM
lemma pXS:Aug 1 13 14 0 70 0 8:=matrix_leaf (by decide)
abbrev pXT:=b pXS pXS
abbrev Uz:=b pXT pXT
abbrev UA:=b Uz Uz
lemma rBU:Aug 1 6 8 0 12 6 0:=matrix_leaf (by decide)
lemma uT:Aug 1 3 15 0 12 11 0:=matrix_leaf (by decide)
abbrev UB:=a QG pC9
abbrev pXU:=g uT (c UB UB)
lemma rBV:Aug 1 7 15 0 22 12 0:=matrix_leaf (by decide)
abbrev d0:=T 1 a6 tQ
lemma pXV:Aug 1 9 14 0 14 0 8:=matrix_leaf (by decide)
abbrev pXW:=f (c (b OC OC) aD) (b pXV pXV)
abbrev pXX:=B 4 (c (h pW7 (d (k rBU PZ) (f iC iC))) (b pXU pXU)) (b (j (B 1 rBV (c d0 l3)) (a (m bF O8) pC4)) (b pXW pXW))
lemma rBW:Aug 1 14 50 0 196 36 0:=matrix_leaf (by decide)
abbrev UC:=h cY f2
lemma pXY:Aug 1 7 50 0 182 24 0:=matrix_leaf (by decide)
lemma UD:Aug 1 14 25 0 154 14 0:=matrix_leaf (by decide)
abbrev pXZ:=b UD (b UD UD)
abbrev mL:=o cQ cQ
lemma pX0:Aug 1 14 25 0 126 16 0:=matrix_leaf (by decide)
abbrev UE:=b pX0 pX0
abbrev UF:=b (E 7 Hp (E 4 (h sL uH) (l mL mL))) UE
abbrev pX1:=E 7 UF UF
abbrev pX2:=b UF (b UE UE)
abbrev pX3:=E 7 pX2 pX2
lemma Hx:Aug 1 7 25 0 112 9 0:=matrix_leaf (by decide)
abbrev pX4:=b Hx (b Hx Hx)
abbrev pX5:=a Ry n7
abbrev pX6:=a Ak (n fA uF)
lemma pX7:Aug 1 7 25 0 63 16 0:=matrix_leaf (by decide)
abbrev pX8:=b pX7 pX7
abbrev pX9:=F 7 (d Hx (b pX4 pX4)) (d (b pX5 pX6) (b pX8 pX8))
abbrev pYA:=B 7 pX9 pX9
abbrev pYB:=G 14 pYA pYA
abbrev pYC:=D 56 (B 28 (B 28 (c (B 7 rBW (c (x (a (h bS UC) pwQ) (i T3 T3)) (b pXY pXY))) (a pXZ pXZ)) (E 14 pX1 pX1)) (E 14 pX3 pX3)) (E 28 pYB pYB)
lemma Hy:Aug 1 14 50 0 280 30 0:=matrix_leaf (by decide)
abbrev pYD:=a fH fH
abbrev p3:=i cY (n nR aZ)
abbrev UG:=e bS l7
lemma pYE:Aug 1 7 50 0 224 18 0:=matrix_leaf (by decide)
lemma UH:Aug 1 14 25 0 140 15 0:=matrix_leaf (by decide)
lemma pYF:Aug 1 12 14 0 72 8 0:=matrix_leaf (by decide)
abbrev Hz:=g iK PY
abbrev UI:=e Gi yE
lemma HA:Aug 1 3 13 0 12 9 0:=matrix_leaf (by decide)
abbrev UJ:=b HA jL
lemma rBX:Aug 1 4 13 0 20 8 0:=matrix_leaf (by decide)
abbrev jV:=e aM lM
abbrev pYG:=p jV jV
abbrev pYH:=v UJ (B 2 rBX pYG)
lemma UK:Aug 1 7 25 0 70 15 0:=matrix_leaf (by decide)
abbrev pYI:=b UK UK
abbrev pYJ:=b UK (b pYI pYI)
abbrev pYK:=b (B 7 UH (E 4 (k pYF (s Hz (c UI PY))) (E 2 pYH pYH))) (c pYJ pYJ)
lemma A0:Aug 1 7 25 0 91 12 0:=matrix_leaf (by decide)
abbrev pYL:=b A0 A0
abbrev UM:=b A0 pYL
abbrev UN:=d bV bV
abbrev UO:=g bV UN
abbrev UP:=m l0 Fj
abbrev pYM:=m bV UP
abbrev pYN:=a DP gL
abbrev jW:=g dR f1
abbrev f3:=g dR jW
abbrev UQ:=g dR f3
abbrev UR:=g dR UQ
abbrev pYO:=g dR UR
abbrev pYP:=g dR pYO
abbrev pYQ:=l pYL (a (o pYN pYN) pYP)
abbrev US:=a pKS eU
abbrev pYR:=X 24 0 0 prU (V Da)
abbrev pYS:=a pYR pYR
abbrev pYT:=H 3 oK Q7
abbrev pYU:=h pYS pYT
abbrev UT:=c hP hP
abbrev UU:=F 1 r8 dM
abbrev A1:=F 1 r8 UU
abbrev UV:=e gZ cQ
abbrev pYV:=F 5 UT (D 5 UT (B 4 (a (a A1 a3) f3) (D 2 UV UV)))
abbrev pYW:=B 13 (B 4 (j UM (h (f UO UO) (s UO pYM))) (B 2 pYQ pYQ)) (F 10 (q (a (f jK jK) (n jK G8)) (q US (k US pYU))) (D 5 pYV pYV))
abbrev pYX:=F 40 (D 14 (B 7 Hy (B 7 Hy (B 7 Hy (B 7 Hy (c (x (e (i pYD p3) UG) (i Ug Ug)) (b pYE pYE)))))) (A 7 pYK pYK)) (A 20 pYW pYW)
abbrev pYY:=D 61 pYX pYX
lemma UW:Aug 1 3 50 0 60 30 0:=matrix_leaf (by decide)
abbrev HB:=e aN pN
abbrev pYZ:=b UW UW
abbrev UX:=d pYZ pYZ
lemma rBY:Aug 1 16 50 0 352 28 0:=matrix_leaf (by decide)
abbrev mM:=F 1 p0 lM
abbrev A2:=F 1 p0 mM
abbrev pY0:=e a3 A2
abbrev pY1:=e pO pY0
abbrev pY2:=o pY1 pY1
abbrev pY3:=l pY2 pY2
abbrev pY4:=h prV QL
lemma pY5:Aug 1 3 25 0 30 15 0:=matrix_leaf (by decide)
abbrev pY6:=b pY5 pY5
abbrev UY:=d pY6 pY6
lemma rBZ:Aug 1 16 25 0 208 12 0:=matrix_leaf (by decide)
abbrev pY7:=c uS pV5
abbrev pY8:=E 2 (c (c (h Px pY4) UY) (c UY UY)) (B 2 rBZ (o pY7 pY7))
abbrev pY9:=E 10 (C 8 (c (c (q UW (e (a RE jN) HB)) UX) (c UX UX)) (B 8 rBY (A 4 pY3 pY3))) (E 5 pY8 pY8)
abbrev pZA:=T 2 aM uR
abbrev HC:=T 0 aM o0
abbrev A3:=a fJ HC
abbrev pZB:=g Hb (g Hb A3)
lemma pZC:Aug 1 8 25 0 120 10 0:=matrix_leaf (by decide)
abbrev pZD:=b pZC pZC
lemma pZE:Aug 1 16 25 0 240 10 0:=matrix_leaf (by decide)
abbrev HD:=e fJ cQ
abbrev pZF:=c HD pV0
abbrev pZG:=A 5 (f (c (c (v Hb (i (a C0 C0) pZA)) pZB) pZD) (b pZE pZE)) (E 2 (c (c (h pP5 (h eE (n fF dI))) pZB) pZD) (o pZF pZF))
abbrev pZH:=B 7 pZG pZG
abbrev pZI:=B 28 pY9 (C 14 pZH pZH)
abbrev pZJ:=B 49 pZI pZI
lemma UZ:Aug 1 3 63 0 147 14 0:=matrix_leaf (by decide)
abbrev pZK:=d UZ (b UZ UZ)
abbrev pZL:=d pZK pZK
lemma rB0:Aug 1 3 63 0 42 49 0:=matrix_leaf (by decide)
abbrev pZM:=e kS pqS
abbrev pZN:=e G1 G1
abbrev pZO:=O 3 iG pCQ
lemma rB1:Aug 1 3 8 1 14 0 0:=matrix_leaf (by decide)
lemma jX:Aug 1 3 8 0 15 3 0:=matrix_leaf (by decide)
abbrev A4:=b rB1 jX
abbrev pZP:=p A4 A4
abbrev U0:=e cV cV
abbrev pZQ:=f qX qX
abbrev U1:=c (i U0 U0) (a pZQ pZQ)
abbrev HF:=C 21 (c pZL pZL) (C 15 (F 6 rB0 (h (i (B 1 z0 pZM) pZN) (e pZN (a G1 FE)))) (A 8 (A 7 (b Qn (b Qn Qn)) (A 4 (j xF (H 3 dK pZO)) (E 2 pZP pZP))) (A 4 U1 U1)))
abbrev pZR:=C 21 HF HF
abbrev pZS:=B 42 pY9 pZR
abbrev U2:=e dY t2
abbrev A5:=e lU lU
abbrev pZT:=i hJ A5
abbrev A6:=a bV aX
abbrev U3:=a pF dZ
abbrev pZU:=a rK aV
abbrev pZV:=a pZU gG
abbrev pZW:=e w2 ptK
abbrev mN:=f aV aV
abbrev HG:=a mN mN
abbrev pZX:=b HG HG
abbrev pZY:=f A1 rQ
lemma pZZ:Aug 1 6 8 0 32 0 2:=matrix_leaf (by decide)
abbrev pZ0:=a pZY (b pZZ pZZ)
abbrev pZ1:=B 1 pZ0 pZ0
abbrev pZ2:=A 4 (d (i pZW (o pD pD)) (a (a rU (f h0 h0)) pZX)) (i pZ1 pZ1)
abbrev jY:=a eJ (d pEB pEB)
lemma pZ3:Aug 1 2 16 0 22 5 0:=matrix_leaf (by decide)
abbrev pZ4:=d pZ3 pZ3
lemma pZ5:Aug 1 2 32 0 48 8 0:=matrix_leaf (by decide)
abbrev U4:=a (a jY pZ4) (d pZ5 pZ5)
lemma HH:Aug 1 2 63 0 14 56 0:=matrix_leaf (by decide)
lemma rB2:Aug 1 7 63 0 217 32 0:=matrix_leaf (by decide)
lemma uU:Aug 1 7 15 0 60 0 3:=matrix_leaf (by decide)
abbrev pZ6:=b uU uU
abbrev pZ7:=d QF QF
abbrev U5:=f pZ7 pZ7
abbrev pZ8:=a pYM U5
abbrev U6:=d FL FL
abbrev pZ9:=w mM U6
abbrev p0A:=e pZ9 pZ9
abbrev p0B:=C 7 (b (g U4 (d U4 U4)) (g HH (g HH (g HH (d HH (a (a fV jJ) (a zP zP))))))) (B 7 rB2 (A 4 (h (b uU pZ6) pZ8) (i p0A p0A)))
abbrev p0C:=C 14 (D 14 (D 12 (B 6 (c (i U2 (e t2 t2)) (a (a Pw a2) (a tP tP))) (h (c pZT (a dY A6)) (v U3 (p U3 U3)))) (D 9 (i (e FA pZV) (o pB0 pB0)) (A 6 (i (d pZM (b z0 z0)) (i c9 GQ)) (A 4 (D 2 FM (o pH pH)) (i GQ GQ))))) (D 7 pZ2 pZ2)) (B 7 p0B p0B)
abbrev p0D:=B 21 HF HF
abbrev p0E:=F 1028 (A 256 (E 144 (D 72 (z (B 14 (C 7 pVP pVP) (A 7 pVT pVT)) (r rBS (d (b (c pVV (g hQ (d hQ hQ))) Uf) (b Uf Uf)))) (B 36 pWA pWA)) pWY) (E 144 (G 56 (D 28 pW5 pW5) (B 29 (C 12 (A 7 (D 4 pXB pXB) (G 4 (f (b (f Ui cX) (f Um Um)) (t Uj Uj)) (G 2 pXE pXE))) (B 6 (j (a (d Un pXG) (d pDQ pDQ)) (d (b Hu pXH) (b pXJ pXJ))) (j pXM pXM))) (E 14 (E 7 (D 4 pXR pXR) (t (b (C 7 mK (F 7 jU (F 5 Ux (A 4 FF (A 4 aU Uy))))) Uz) UA)) (E 7 pXX pXX)))) pWY)) (A 546 (D 244 (E 119 pYC pYC) (E 122 pYY pYY)) (D 350 (B 98 pZJ pZJ) (B 189 (B 98 pZS (C 49 p0C p0C)) (B 105 (C 42 p0D p0D) (B 63 pZR pZS)))))
lemma rSA:Aug 50 123 170 3066 0 0 0:=E 1533 p0E p0E
lemma U7:Aug 1 3 25 0 27 16 0:=matrix_leaf (by decide)
abbrev p0F:=h Px (h wZ yK)
lemma rB3:Aug 1 8 25 0 96 13 0:=matrix_leaf (by decide)
lemma rB4:Aug 1 15 25 0 165 14 0:=matrix_leaf (by decide)
lemma p0G:Aug 1 5 25 0 95 6 0:=matrix_leaf (by decide)
abbrev U8:=p Hf Hf
abbrev p0H:=A 5 (l (m (b U7 U7) (m U7 p0F)) (B 2 rB3 pWG)) (r rB4 (x (g Hf (b p0G p0G)) (l U8 U8)))
lemma U9:Aug 1 3 50 0 69 27 0:=matrix_leaf (by decide)
abbrev Va:=e tE (e a4 A4)
abbrev Vb:=g T5 hO
abbrev p0I:=p U9 (a Va Vb)
abbrev p0J:=h aN Q2
lemma Vc:Aug 1 5 50 0 135 23 0:=matrix_leaf (by decide)
abbrev Vd:=B 15 p0H (r p0H (j (o p0I p0I) (c (m U9 (q U9 (a p0J (a bF aH)))) (b Vc (b Vc Vc)))))
lemma rB5:Aug 1 6 50 0 90 35 0:=matrix_leaf (by decide)
lemma p0K:Aug 1 2 50 0 30 35 0:=matrix_leaf (by decide)
abbrev A7:=a h8 aB
abbrev HI:=e (i D7 p3) (e bS A7)
abbrev p0L:=F 5 p0K (j (e AR AR) HI)
abbrev p0M:=G 1 nW nW
abbrev HJ:=k ptD fF
abbrev Ve:=q ptD HJ
abbrev p0N:=Z 10 0 0 (U (V (U bP))) (V (U bP))
abbrev p0O:=F 5 UT (h (i rD p0M) (h rD (u Ve p0N)))
abbrev Vf:=a eM pC
abbrev p0P:=u gN gE
abbrev Vg:=z (a (n gF q1) Vf) (h (e p0P p0P) (h DQ (L 2 gN (D 2 MP (u MM aU)))))
abbrev p0Q:=d Vb Vb
abbrev p0R:=b Vg (c p0Q p0Q)
abbrev p0S:=C 10 (D 10 (r rB5 p0L) (A 5 p0O p0O)) (A 5 p0R p0R)
lemma p0T:Aug 1 9 50 0 135 35 0:=matrix_leaf (by decide)
abbrev Vh:=e (i bS AP) UG
lemma p0U:Aug 1 3 50 0 93 19 0:=matrix_leaf (by decide)
lemma p0V:Aug 1 10 50 0 230 27 0:=matrix_leaf (by decide)
abbrev p0W:=b p0V p0V
abbrev p0X:=a prC prC
abbrev p0Y:=a (g F7 (b pvJ D5)) UQ
lemma p0Z:Aug 1 10 13 0 40 9 0:=matrix_leaf (by decide)
abbrev p00:=a (f (b ON ON) (c Ox aA)) (b p0Z p0Z)
abbrev p01:=b (l (h (c p0X p0X) (f puL lP)) (o p0Y p0Y)) (c p00 p00)
abbrev p02:=C 10 (c (B 6 p0T (B 6 p0T (j Vh (c Vh (b p0U p0U))))) (b p0W p0W)) (A 5 p01 p01)
abbrev p03:=B 16 p02 p02
abbrev p04:=q zF PJ
lemma rB6:Aug 1 4 39 0 39 0 3:=matrix_leaf (by decide)
lemma rB7:Aug 1 3 19 0 33 8 0:=matrix_leaf (by decide)
abbrev Vi:=a gW jC
abbrev p05:=a sO a4
abbrev p06:=g p05 (f v8 v8)
abbrev p07:=a (a (a kC gJ) xS) (d dO dO)
abbrev p08:=p p07 p07
abbrev p09:=x (B 2 (c p04 (b rB6 (g pz9 pAA))) (i (g rB7 (c Vi Vi)) (e p06 p06))) (D 2 p08 p08)
lemma HK:Aug 1 6 7 0 30 2 0:=matrix_leaf (by decide)
abbrev HL:=t iE iC
abbrev p1A:=b HK HL
abbrev Vj:=b HK HK
abbrev p1B:=g Eb (d DZ (b DZ wP))
abbrev Vk:=E 1 p1B p1B
abbrev p1C:=i (f jP pqR) Vk
abbrev p1D:=g bK (g bK (g bK pBZ))
lemma mO:Aug 1 3 15 0 30 5 0:=matrix_leaf (by decide)
abbrev p1E:=b mO mO
abbrev f4:=d mO p1E
abbrev p4:=g p2 f4
lemma rB8:Aug 1 13 15 0 117 6 0:=matrix_leaf (by decide)
lemma p1F:Aug 1 7 9 0 54 0 1:=matrix_leaf (by decide)
abbrev p1G:=b p1F p1F
abbrev p1H:=k rB8 (j pXG (n (t x0 iC) (b p1G p1G)))
abbrev p1I:=k p1H p1H
lemma rB9:Aug 1 7 25 0 92 12 0:=matrix_leaf (by decide)
abbrev p1J:=f rV rV
lemma rCA:Aug 1 7 13 0 44 7 0:=matrix_leaf (by decide)
lemma p1K:Aug 1 5 13 0 40 5 0:=matrix_leaf (by decide)
abbrev p1L:=d A2 kT
abbrev p1M:=e GA (T 1 Dg p1L)
lemma Vl:Aug 1 12 15 0 90 0 6:=matrix_leaf (by decide)
lemma rCB:Aug 1 2 15 1 11 3 0:=matrix_leaf (by decide)
abbrev p1N:=i yZ Qq
lemma p5:Aug 1 3 15 0 27 6 0:=matrix_leaf (by decide)
abbrev p1O:=b p5 p5
lemma p1P:Aug 1 6 15 0 54 6 0:=matrix_leaf (by decide)
abbrev Vm:=b p1P p1P
lemma Vn:Aug 1 3 13 0 15 8 0:=matrix_leaf (by decide)
abbrev Vo:=b Vn Vn
abbrev Vp:=h h4 QL
abbrev p1Q:=d Vo Vo
abbrev HN:=f wS wS
abbrev p1R:=w dM rI
lemma Vq:Aug 1 2 25 0 22 14 0:=matrix_leaf (by decide)
abbrev p1S:=i fJ pZA
abbrev p1T:=v Vq (v Vq (v Vq p1S))
abbrev p1U:=b rvO (f nJ nJ)
abbrev p1V:=x (e HN (n (b p1R psY) DA)) (d (B 2 p1T p1T) (a p1U (u (t CO MN) p1U)))
abbrev Vr:=r p1V p1V
lemma rCC:Aug 1 8 25 0 100 0 4:=matrix_leaf (by decide)
abbrev p1W:=r rCC Vg
abbrev HO:=a k5 bG
abbrev HQ:=e aN HO
abbrev A8:=e cD jV
lemma p1X:Aug 1 3 50 0 120 10 0:=matrix_leaf (by decide)
lemma Vs:Aug 1 3 50 0 75 25 0:=matrix_leaf (by decide)
abbrev p1Y:=b Vs Vs
abbrev p1Z:=d p1Y p1Y
abbrev Vt:=b Hd Hd
abbrev HR:=d (r T6 Vg) (d Vt Vt)
abbrev p10:=z HR HR
abbrev Vu:=C 20 (C 10 (D 5 (A 5 p1W p1W) (b (l (e pVN HQ) (g (e A8 A8) (b p1X p1X))) (c p1Z p1Z))) (A 5 HR HR)) (A 10 p10 p10)
abbrev Vv:=B 45 Vu Vu
lemma A9:Aug 1 15 50 0 405 23 0:=matrix_leaf (by decide)
lemma p11:Aug 1 8 50 0 280 15 0:=matrix_leaf (by decide)
lemma rCD:Aug 1 7 50 0 189 23 0:=matrix_leaf (by decide)
lemma rCE:Aug 1 3 50 0 81 23 0:=matrix_leaf (by decide)
lemma rCF:Aug 1 3 50 0 21 43 0:=matrix_leaf (by decide)
abbrev p12:=b PP PP
abbrev HS:=H 1 a0 psC
abbrev Vw:=e dN HS
abbrev p13:=i p12 (p Vw Vw)
abbrev p14:=i p13 p13
lemma rCG:Aug 1 4 50 0 108 23 0:=matrix_leaf (by decide)
abbrev p15:=F 4 rCG p14
abbrev p16:=C 8 (B 7 rCD (D 4 (m rCE (k rCF Vh)) p14)) (D 4 p15 p15)
lemma HT:Aug 1 10 50 0 150 35 0:=matrix_leaf (by decide)
abbrev Vx:=h eB f2
abbrev p17:=h iP Vx
abbrev Vy:=n b4 kR
abbrev p18:=c (m (e xX cQ) p17) (a Og Vy)
abbrev p19:=h q4 Ov
abbrev p2A:=b rv4 mE
abbrev p2B:=b HT HT
abbrev p2C:=b p2B p2B
abbrev Vz:=b A9 A9
abbrev VA:=b Vz Vz
lemma rCH:Aug 1 39 50 0 705 32 0:=matrix_leaf (by decide)
lemma p2D:Aug 1 2 9 0 12 3 0:=matrix_leaf (by decide)
abbrev p2E:=d p2D p2D
abbrev p2F:=e pA yT
abbrev HU:=a cK bQ
abbrev p2G:=i p2F (o HU HU)
abbrev p2H:=m (a (a p2E eG) puA) p2G
abbrev HV:=a aY bQ
abbrev uV:=a bQ bQ
abbrev HW:=a HV uV
abbrev VB:=i lF pv0
abbrev p2I:=c VB (c HW HW)
abbrev p2J:=d ES hN
abbrev VC:=a p2J pA9
abbrev p2K:=c VC VC
abbrev VD:=E 9 (y (j p2H (j HW p2G)) (j p2H p2I)) (C 9 (c p2K p2K) (j (j VB VB) p2I))
lemma p2L:Aug 1 6 25 0 72 13 0:=matrix_leaf (by decide)
abbrev HX:=a (b p2L p2L) Hh
abbrev HY:=a F7 aT
abbrev VE:=e yA HY
abbrev VF:=a Ei fL
abbrev VG:=T 1 yA (T 1 dP VF)
abbrev p2M:=v VG (p VG VG)
abbrev p2N:=k p2M p2M
abbrev VH:=D 6 p2N p2N
lemma p2O:Aug 1 2 25 0 30 10 0:=matrix_leaf (by decide)
abbrev VI:=a dM a6
abbrev VJ:=e (T 0 dP dP) (e dP Pn)
abbrev p2P:=p VJ VJ
lemma p2Q:Aug 1 16 50 0 256 34 0:=matrix_leaf (by decide)
abbrev HZ:=o Ud Ud
abbrev p2R:=c QQ r9
abbrev H0:=a wP c8
abbrev p2S:=j (l HZ HZ) (i (f p2R puT) (l H0 mL))
abbrev p2T:=C 14 (b (x (m (a (d p2O p2O) hP) (W 1 (e (e cD VI) uS) VJ)) (l p2P p2P)) (a (b UH UH) (f pHQ Hn))) (B 14 (b p2Q p2Q) (A 7 p2S p2S))
abbrev p2U:=c hQ hQ
abbrev p2V:=l Hg Hg
abbrev p2W:=e Dg (t nQ De)
abbrev p2X:=i pPM (o p2W p2W)
abbrev p2Y:=l p2X p2X
abbrev p2Z:=C 8 (C 8 (b HX HX) (B 8 (c p2U p2U) (x p2V p2V))) (A 4 p2Y p2Y)
abbrev p20:=B 16 p2Z p2Z
lemma p21:Aug 1 2 13 1 12 0 0:=matrix_leaf (by decide)
abbrev p22:=g p21 f1
abbrev VK:=i Gt (p p22 p22)
abbrev VL:=l VK VK
abbrev p23:=E 8 (x (h z9 pYT) VL) (x VL VL)
abbrev Ba:=c hO (c Hh Hh)
abbrev VM:=n hO (f Ba Ba)
abbrev p24:=b VM VM
lemma rCI:Aug 1 25 30 0 375 15 0:=matrix_leaf (by decide)
lemma p25:Aug 1 6 13 0 48 5 0:=matrix_leaf (by decide)
abbrev p26:=a (n e6 Vj) (b p25 p25)
lemma p27:Aug 1 7 12 0 63 3 0:=matrix_leaf (by decide)
abbrev p28:=b p27 p27
abbrev H1:=f fD mE
abbrev p6:=n eJ AV
abbrev Bb:=E 2 (j p26 (c (h pYD AO) p26)) (E 2 (f p28 (f H1 H1)) (c (v (a eJ pO4) (p d0 d0)) (n py7 p6)))
abbrev p29:=r rCI Bb
abbrev p3A:=r Bb Bb
lemma rCJ:Aug 1 7 14 0 49 7 0:=matrix_leaf (by decide)
lemma rCK:Aug 1 4 14 0 28 0 2:=matrix_leaf (by decide)
lemma rCL:Aug 1 3 25 0 39 12 0:=matrix_leaf (by decide)
abbrev p3B:=q g9 D2
lemma rCM:Aug 1 4 25 0 52 12 0:=matrix_leaf (by decide)
lemma rCN:Aug 1 4 13 0 24 7 0:=matrix_leaf (by decide)
abbrev H2:=a Re gH
abbrev p3C:=g fM (c jH jH)
lemma VN:Aug 1 4 13 0 28 6 0:=matrix_leaf (by decide)
abbrev Bc:=d bT bT
abbrev p3D:=a (O 1 cS nW) Bc
abbrev p3E:=i (b p3C p3C) (v VN (p p3D p3D))
abbrev p3F:=D 2 p3E p3E
abbrev p3G:=D 8 (c (D 7 (a (u bT (u bT Hw)) (b rCJ Dx)) (D 4 (m rCL (h pQO (h kK p3B))) (D 4 rCM (i (e Dy Dy) (B 2 rCN H2))))) (d A0 (b UM UM))) (D 4 p3F p3F)
abbrev p3H:=D 2 hQ Hg
abbrev VO:=l p3H p3H
lemma p3I:Aug 1 25 30 0 390 0 12:=matrix_leaf (by decide)
abbrev p3J:=b (C 8 (x (m hQ pVU) VO) (x VO VO)) (f VM (b p3I p3I))
abbrev p3K:=B 15 p3J p3J
abbrev VP:=e (a iE iE) (e eM pUQ)
abbrev p3L:=p VP VP
lemma rCO:Aug 1 12 15 0 120 5 0:=matrix_leaf (by decide)
lemma rCP:Aug 1 12 15 0 120 0 4:=matrix_leaf (by decide)
abbrev H3:=g dR AW
lemma rCQ:Aug 1 5 25 0 75 10 0:=matrix_leaf (by decide)
abbrev p3M:=B 1 rwM DM
abbrev p3N:=t kF kF
abbrev p3O:=u b8 eA
abbrev p3P:=e (a p3M p3N) (e p3N p3O)
abbrev p3Q:=r (j p3L (v VP p3L)) (r (f (b rCO rCP) (f H3 (c jW (g dR (c jW jW))))) (x (B 1 A0 (g A8 (b rCQ rvZ))) (l p3P p3P)))
abbrev p3R:=E 10 p3Q p3Q
abbrev p3S:=E 40 (B 20 p3R p3R) (B 20 (B 20 p24 (B 15 Bb p23)) (B 10 p3A (r Bb p29)))
abbrev p3T:=E 80 p3S p3S
abbrev p3U:=d pY pY
abbrev H4:=e dN (g oI bT)
abbrev p3V:=i p12 (p H4 H4)
abbrev jZ:=n h6 iM
abbrev p3W:=f jZ jZ
lemma p3X:Aug 1 6 7 0 12 5 0:=matrix_leaf (by decide)
abbrev p3Y:=s eL fG
abbrev p3Z:=k p3X p3Y
abbrev p30:=O 3 Nd (k p3X p3Z)
abbrev p31:=E 5 (x (c p3U p3U) (l p3V p3V)) (j (g VK Vt) (h (b p3W p3W) (s (b jZ jZ) p30)))
abbrev p32:=u cL AV
abbrev p33:=f (c (A 5 (f Ql Ql) (f (s pyT xO) p32)) T6) (c hO (g T5 Ba))
abbrev p34:=r p33 p33
abbrev p35:=A 20 (B 9 p31 p31) (B 10 p34 p34)
abbrev p36:=B 38 p35 p35
abbrev p37:=D 76 p36 p36
abbrev Bd:=a pCN hG
abbrev p38:=g y0 Bd
abbrev p39:=g y0 p38
abbrev p4A:=g l5 dX
lemma VQ:Aug 1 2 17 1 16 0 0:=matrix_leaf (by decide)
lemma rCR:Aug 1 2 3 1 1 1 0:=matrix_leaf (by decide)
abbrev p4B:=a o4 y8
abbrev p4C:=a (d FM FM) p4B
abbrev VR:=e zP E7
abbrev p4D:=g (o VR VR) (a (a o4 o4) p4B)
abbrev VS:=D 2 p4D p4D
abbrev VT:=x VS VS
lemma H5:Aug 1 6 16 0 48 0 3:=matrix_leaf (by decide)
abbrev p4E:=b H5 H5
abbrev VU:=h (b p4E p4E) (h (f nL nL) (b tG pz3))
lemma p4F:Aug 1 3 33 0 45 18 0:=matrix_leaf (by decide)
abbrev p4G:=g p4F (d p4F (a fU aH))
abbrev VV:=d VU (d p4G p4G)
abbrev p4H:=y (j (q VU VU) VV) (j VV VV)
abbrev p7:=e aX yO
abbrev p4I:=e a2 p7
abbrev p4J:=p p4I p4I
abbrev p4K:=d a2 a2
abbrev H6:=h e4 g6
lemma rCS:Aug 1 4 33 0 32 25 0:=matrix_leaf (by decide)
abbrev p4L:=a dZ mJ
abbrev p4M:=e lR (e e4 (O 1 b6 nC))
abbrev p4N:=e p4K p4M
abbrev p4O:=p p4N p4N
lemma rCT:Aug 1 3 33 0 60 13 0:=matrix_leaf (by decide)
abbrev VW:=b PR r9
lemma VX:Aug 1 3 17 0 34 0 1:=matrix_leaf (by decide)
abbrev uW:=q lT E6
abbrev p4P:=q (g rCT (a (a VW VW) (d VX (b VX VX)))) (h (a c9 c9) (T 3 psZ uW))
abbrev p4Q:=q p4P p4P
abbrev p4R:=B 12 (x (k (l p4J p4J) (c (h p4K (h lR H6)) (b rCS (c p4L p4L)))) (D 2 p4O p4O)) (y p4Q p4Q)
abbrev p4S:=C 23 p4R p4R
abbrev p4T:=B 92 (B 30 (E 16 (C 8 (x (b (l p39 (i p4A (F 1 VQ (a (u rCR h6) hI)))) (d p4C p4C)) VS) VT) (C 8 VT VT)) (E 15 p4H p4H)) (E 46 p4S p4S)
abbrev p4U:=E 608 (G 320 (G 120 (B 64 (B 42 (C 24 (F 12 (q HX (b (v VE (p VE VE)) HX)) VH) (C 12 VH VH)) (B 21 p2T p2T)) (B 32 p20 p20)) (D 60 (E 30 (B 15 (b p23 p24) (B 10 p29 p3A)) (E 15 p3G p3G)) (B 30 p3K p3K))) (B 160 p3T p3T)) (B 304 (C 152 p37 p37) (E 152 p4T p4T))
lemma rSB:Aug 50 124 171 3091 0 0 0:=L 2386 (A 348 (G 168 (B 64 (C 75 (D 25 Vd Vd) (D 50 Vd (B 25 p0S p0S))) (B 32 p03 p03)) (B 90 (E 39 (D 21 (B 9 p09 p09) (A 12 (r (x (u p1A (u Vj (u HL (t HL HL)))) (D 2 p1C p1C)) (E 5 (b (f (c dL dL) (X 9 0 0 rxQ (V yC))) (b p1D p1D)) (r (c (d AZ AZ) (g AZ p4)) (E 5 (f MX (w wZ wQ)) (c (D 5 puI pw3) (d sI sI)))))) (G 6 p1I p1I))) (E 20 (D 10 (B 6 (l (B 1 rB9 (e p1J (B 1 rCA (c jV (b p1K p1K))))) (p p1M p1M)) (s (k (b Vl Vl) (k Vl (c (c (v rCB p1N) p1O) Vm))) (k (c (b pxO pxO) (c QJ QJ)) (f (m Vo (m Vn Vp)) (c p1Q p1Q))))) Vr) (D 10 Vr Vr))) Vv)) (G 198 (B 90 (C 15 (D 25 (B 15 (r A9 (r A9 (c (F 5 p0K p0L) (b p11 p11)))) p16) (d (B 25 HT (B 25 HT (B 15 (A 5 p18 p18) (C 9 (q HI HI) (h (h (a xT q4) p19) (h (a p2A p2A) p19)))))) (b p2C p2C))) (D 15 (b A9 (b VA VA)) (B 15 VA (B 15 Vz p16)))) Vv) (B 90 (B 45 (B 42 (B 21 rCH VD) (B 21 VD VD)) Vu) Vv))) (E 1193 p4U p4U)
lemma p4V:Aug 1 14 26 0 224 10 0:=matrix_leaf (by decide)
abbrev H7:=b iQ eU
lemma p4W:Aug 1 6 26 0 84 12 0:=matrix_leaf (by decide)
abbrev p4X:=e AP pN
lemma p4Y:Aug 1 3 26 0 60 6 0:=matrix_leaf (by decide)
lemma p4Z:Aug 1 4 8 0 20 3 0:=matrix_leaf (by decide)
abbrev Be:=d jW jW
lemma Bf:Aug 1 4 13 0 32 5 0:=matrix_leaf (by decide)
abbrev VY:=a A1 xZ
abbrev VZ:=B 1 Bf VY
abbrev p40:=e (a (n nW (b p4Z DG)) Be) (a VZ Be)
abbrev V0:=x (h (a pYS H7) (k p4W (c p4X (b p4Y p4Y)))) (l p40 p40)
abbrev V1:=B 7 (a Ba (b p4V p4V)) V0
abbrev V2:=B 7 V1 V1
lemma Bg:Aug 1 21 51 0 399 32 0:=matrix_leaf (by decide)
abbrev V3:=b Bg (b Bg Bg)
lemma rCU:Aug 1 10 51 0 190 32 0:=matrix_leaf (by decide)
abbrev p41:=m (e (e fJ hM) t6) (i HB (e pN pN))
lemma rCV:Aug 1 11 51 0 209 32 0:=matrix_leaf (by decide)
abbrev V4:=u fI ptW
abbrev p42:=b (B 21 V3 (B 21 Bg (C 11 (B 10 rCU (z p41 p41)) (B 11 rCV (a (a (F 10 pwP (E 5 pwS pwS)) V4) (a V4 V4)))))) (b Bg (b V3 V3))
abbrev p43:=i aM uR
abbrev p44:=a UC c1
lemma rCW:Aug 1 2 51 0 49 27 0:=matrix_leaf (by decide)
lemma p45:Aug 1 4 26 0 56 12 0:=matrix_leaf (by decide)
lemma p46:Aug 1 10 26 0 140 12 0:=matrix_leaf (by decide)
lemma rCX:Aug 1 2 26 0 16 18 0:=matrix_leaf (by decide)
lemma Bh:Aug 1 3 13 0 21 6 0:=matrix_leaf (by decide)
abbrev uX:=d Bh (b Bh Bh)
abbrev p47:=e pVF (g (p rCX (a El aT)) (a uX uX))
abbrev p48:=o p47 p47
lemma V5:Aug 1 21 51 0 315 36 0:=matrix_leaf (by decide)
abbrev uY:=a hM HC
abbrev V6:=e l7 l7
abbrev V7:=i HQ V6
abbrev V8:=m (e AR uY) V7
abbrev p49:=B 21 V5 (B 21 V5 (B 21 V5 (C 11 (z V8 V8) (y V8 (j V7 V7)))))
lemma p5A:Aug 1 9 51 0 261 22 0:=matrix_leaf (by decide)
lemma p5B:Aug 1 6 51 0 174 22 0:=matrix_leaf (by decide)
abbrev V9:=a UC tT
lemma Wa:Aug 1 21 51 0 462 29 0:=matrix_leaf (by decide)
lemma rCY:Aug 1 3 25 0 21 18 0:=matrix_leaf (by decide)
lemma rCZ:Aug 1 4 25 0 40 15 0:=matrix_leaf (by decide)
lemma rC0:Aug 1 5 26 0 60 14 0:=matrix_leaf (by decide)
lemma Bi:Aug 1 2 13 0 8 9 0:=matrix_leaf (by decide)
abbrev p5C:=D 4 (e Hd (a (n (O 1 CN sO) (g PM yH)) H3)) (i (v rCY (B 2 rCZ (p HD HD))) (B 2 rC0 (i pu4 (v Bi mL))))
abbrev p5D:=z p5C p5C
lemma p5E:Aug 1 6 26 0 90 11 0:=matrix_leaf (by decide)
abbrev p5F:=b p5E p5E
abbrev Wb:=a US p5F
lemma Wc:Aug 1 21 51 0 546 25 0:=matrix_leaf (by decide)
lemma Wd:Aug 1 3 25 0 45 10 0:=matrix_leaf (by decide)
abbrev p5G:=c HD (b Wd Wd)
lemma rC1:Aug 1 5 25 0 25 20 0:=matrix_leaf (by decide)
abbrev p5H:=z (o p5G p5G) (z (b rC1 rwL) pVE)
lemma rC2:Aug 1 21 25 0 147 18 0:=matrix_leaf (by decide)
abbrev We:=a puY prT
lemma Wf:Aug 1 5 13 0 25 8 0:=matrix_leaf (by decide)
abbrev p5I:=b Wf Wf
abbrev p5J:=b Wf p5I
lemma Wg:Aug 1 5 13 0 30 7 0:=matrix_leaf (by decide)
abbrev p5K:=E 5 (b (o We We) (c p5J p5J)) (z (d Wg (b Wg (b Wg (u kW Og)))) (n (r NJ (L 5 N0 (O 5 N0 pwZ))) (t qS qS)))
abbrev p5L:=A 14 (B 7 p5H (B 7 rC2 p5H)) (E 7 p5K p5K)
abbrev p5M:=E 56 (j (C 10 p5D p5D) (b (c (c (h (a mB c2) V9) Wb) (c Wb Wb)) (b Wc (b Wc Wc)))) (C 28 p5L p5L)
abbrev Wh:=B 158 (E 27 (C 21 (B 4 (c (c (A 5 (b rwI rwJ) (j (i g5 p43) p44)) (g rCW (a pY (b p45 p45)))) (a T7 (b p46 p46))) (l p48 p48)) p49) (y p49 (b (y (b p5A p5A) (y (b p5B p5B) (h (h (b rwC rwD) pVD) (c V9 (a tT tT))))) (b Wa (b Wa Wa))))) (B 79 p5M p5M)
abbrev p5N:=D 430 (B 215 (E 56 (C 21 (D 14 V2 V2) p42) (C 35 p42 (D 21 V2 (B 14 V1 (B 7 V0 V0))))) Wh) (B 215 Wh Wh)
abbrev p5O:=E 750 p5N p5N
lemma rSC:Aug 51 118 166 3000 0 0 0:=E 1500 p5O p5O
abbrev p5P:=h h4 Fj
abbrev H8:=g g9 QK
lemma p5Q:Aug 1 3 14 0 33 3 0:=matrix_leaf (by decide)
abbrev p5R:=b p5Q p5Q
abbrev p5S:=d p5R p5R
lemma rC3:Aug 1 7 8 0 24 0 4:=matrix_leaf (by decide)
abbrev p5T:=u pqE a3
abbrev p5U:=b p5T p5T
abbrev p5V:=d (B 2 rC3 (E 1 HS HS)) (t p5U p5U)
lemma p5W:Aug 1 2 13 0 10 8 0:=matrix_leaf (by decide)
abbrev Wi:=c jV (g p5W (a oD c8))
lemma p5X:Aug 1 7 13 0 56 5 0:=matrix_leaf (by decide)
abbrev p5Y:=f Wi (b p5X p5X)
abbrev p5Z:=B 1 p5Y p5Y
abbrev p50:=G 4 (D 4 (b (c p5P (a H8 H8)) (c p5S p5S)) (E 2 p5V p5V)) (B 2 p5Z p5Z)
abbrev p51:=g iH aX
abbrev p52:=a DP p51
abbrev p53:=d p52 (a rU rU)
lemma rC4:Aug 1 2 28 0 10 23 0:=matrix_leaf (by decide)
abbrev p54:=c o0 o0
abbrev p55:=a p54 kS
abbrev Wj:=c (D 2 rC4 (e z8 z8)) (a p55 p55)
abbrev p56:=x (e p53 p53) (B 2 Wj Wj)
abbrev p57:=B 6 p56 p56
lemma Wk:Aug 1 3 26 0 42 12 0:=matrix_leaf (by decide)
abbrev Wl:=a fK a6
lemma p58:Aug 1 7 26 0 98 12 0:=matrix_leaf (by decide)
lemma p59:Aug 1 14 26 0 196 12 0:=matrix_leaf (by decide)
abbrev Wm:=a aS l9
abbrev p6A:=g Wm yX
abbrev Bj:=g iH mN
abbrev Bk:=c cQ (a wO Bj)
lemma p6B:Aug 1 4 26 0 72 8 0:=matrix_leaf (by decide)
lemma Wn:Aug 1 7 13 0 63 4 0:=matrix_leaf (by decide)
abbrev p6C:=b Wn Wn
abbrev p6D:=v Bi (i pU (o tY tY))
abbrev Wo:=E 2 p6C p6D
abbrev p6E:=E 4 (l (e Bk Bk) (c (i t5 p3) (b p6B p6B))) (E 2 Wo Wo)
abbrev p6F:=B 16 (b (f (c (j (b Wk Wk) (e (o Wl Wl) (a psR w2))) (b p58 p58)) (b p59 p59)) (c (c p6A p6A) (c yX (a (c aS (c hA hA)) (b pyJ pyJ))))) (B 8 p6E p6E)
abbrev p6G:=G 38 (D 24 (E 11 p50 p50) (D 12 p57 p57)) (B 19 p6F p6F)
abbrev hR:=d aT cR
abbrev H9:=g cR hR
abbrev p6H:=g cR H9
abbrev p6I:=d cR cR
abbrev Bl:=g cR p6I
abbrev p6J:=F 6 i4 (s kY kY)
abbrev p6K:=C 7 Bl (f p6J pyX)
abbrev Wp:=g aT hR
lemma p6L:Aug 1 13 14 0 126 0 4:=matrix_leaf (by decide)
abbrev p6M:=f Hn (b p6L p6L)
abbrev Wq:=b p6M p6M
lemma Wr:Aug 1 13 14 0 98 0 6:=matrix_leaf (by decide)
abbrev p6N:=b Wr Wr
abbrev Ia:=b p6N p6N
abbrev p6O:=k bA Q7
abbrev p6P:=n p6O (b Uu Uu)
abbrev p6Q:=B 6 Ia (s p6P p6P)
abbrev p6R:=E 6 p6Q p6Q
lemma p6S:Aug 1 6 13 0 54 4 0:=matrix_leaf (by decide)
abbrev p6T:=a Sn aT
lemma p6U:Aug 1 2 14 0 8 10 0:=matrix_leaf (by decide)
abbrev Bm:=a z7 bG
abbrev p6V:=F 1 p6U Bm
abbrev uZ:=a f2 k8
abbrev p6W:=o l8 l8
abbrev p6X:=i p6W p6W
lemma p6Y:Aug 1 7 14 0 63 5 0:=matrix_leaf (by decide)
abbrev p6Z:=E 7 (c H9 H9) (f (x uZ p6X) (b p6Y p6Y))
lemma p60:Aug 1 3 26 0 57 7 0:=matrix_leaf (by decide)
abbrev p61:=b p60 p60
lemma p62:Aug 1 7 26 0 133 7 0:=matrix_leaf (by decide)
abbrev p63:=c (j p61 (e mL (e gS (n b8 eW)))) (b p62 p62)
abbrev p64:=k p63 p63
lemma Ib:Aug 1 7 7 0 42 0 1:=matrix_leaf (by decide)
abbrev Ws:=b Ib Ib
abbrev p65:=n Ht Ws
abbrev p66:=i jL AP
lemma p67:Aug 1 4 26 0 80 6 0:=matrix_leaf (by decide)
abbrev p68:=b eU eU
abbrev p69:=d eU p68
abbrev Wt:=b Wn p6C
abbrev p7A:=f Wt Wt
lemma Ic:Aug 1 6 26 0 78 13 0:=matrix_leaf (by decide)
abbrev p7B:=b Gz (c iK iK)
lemma Wu:Aug 1 4 14 0 32 6 0:=matrix_leaf (by decide)
abbrev p7C:=e p7B (d (a pNZ yH) (b Wu Wu))
lemma rC5:Aug 1 3 26 0 12 22 0:=matrix_leaf (by decide)
abbrev p7D:=e p3 AQ
abbrev Wv:=f cT aV
abbrev p7E:=e dN Wv
abbrev p7F:=p p7E p7E
abbrev p7G:=D 4 (m Wk (k rC5 p7D)) (i p7F p7F)
abbrev p7H:=B 1 Bk Bk
lemma Ww:Aug 1 3 13 0 24 5 0:=matrix_leaf (by decide)
abbrev Wx:=b Ww Ww
abbrev p7I:=d Ww Wx
abbrev p7J:=d H0 H0
abbrev p7K:=v p0 (v p0 pWR)
abbrev p7L:=D 2 (n (g g9 rF) U5) (E 2 Um (G 2 (u pvQ zH) (d p7K rX)))
abbrev p7M:=E 4 (G 1 (D 2 p7H p7H) (b (g (a cT fE) (c p7I p7I)) (c p7J p7J))) (G 2 p7L p7L)
abbrev p7N:=a Eu eJ
abbrev Ie:=a p7N Ue
abbrev Wy:=i jT uR
abbrev Bn:=a hM i3
abbrev Wz:=p Bn Bn
lemma rC6:Aug 1 4 14 0 28 7 0:=matrix_leaf (by decide)
abbrev mP:=b rC6 rCK
abbrev WA:=g aT hA
abbrev WB:=g aT WA
abbrev p7O:=c mP WB
abbrev p7P:=c hA (g aT WB)
abbrev p7Q:=b (z (g yD (d yD Ie)) (l (i (d gZ dP) (D 2 aT Wy)) Wz)) (f p7O p7P)
lemma p7R:Aug 1 3 14 0 28 0 1:=matrix_leaf (by decide)
abbrev WC:=b p7R p7R
abbrev p7S:=a WC (g RP (a o0 o0))
abbrev p7T:=l (c p7S p7S) Wj
lemma rC7:Aug 1 2 12 0 8 8 0:=matrix_leaf (by decide)
lemma p7U:Aug 1 7 12 0 56 4 0:=matrix_leaf (by decide)
abbrev p7V:=c WA WA
abbrev Bo:=b P1 Hq
abbrev p7W:=a (a pK kS) Sv
abbrev p7X:=B 17 (E 9 p7M p7M) (B 7 (E 5 p7Q p7Q) (k (l p7T p7T) (l (a (f (c (F 1 rC7 xX) (a pq1 pq1)) (b p7U p7U)) p7V) (l (a Bo (a C7 pL)) (o p7W p7W)))))
abbrev WD:=S 0 xP fL
abbrev p7Y:=T 1 dP WD
abbrev p7Z:=a p7Y (S 0 Sn aT)
lemma p70:Aug 1 10 26 0 170 9 0:=matrix_leaf (by decide)
lemma p71:Aug 1 6 10 0 50 0 1:=matrix_leaf (by decide)
lemma p72:Aug 1 10 13 0 90 4 0:=matrix_leaf (by decide)
abbrev p73:=c (p p7Z p7Z) (a (b p70 p70) (a (f (b p71 p71) s2) (b p72 p72)))
abbrev WE:=e p3 HO
abbrev p74:=o jS jS
lemma WF:Aug 1 7 26 0 119 9 0:=matrix_leaf (by decide)
abbrev WG:=b WF WF
abbrev p75:=b (c (x WE (i p74 p74)) WG) (f p7V p7P)
abbrev p76:=C 14 (B 2 p73 p73) (A 7 p75 p75)
abbrev p77:=B 18 p76 p76
abbrev p78:=B 36 p77 p77
abbrev p79:=e HO HO
abbrev p8A:=e p79 (a A7 c1)
lemma p8B:Aug 1 3 52 0 105 17 0:=matrix_leaf (by decide)
abbrev Bp:=c p8A (b p8B p8B)
abbrev p8C:=k Bp Bp
lemma p8D:Aug 1 6 13 0 18 10 0:=matrix_leaf (by decide)
abbrev p8E:=b p8D p8D
abbrev p8F:=b Ic Ic
abbrev mQ:=d b9 b9
abbrev p8G:=e (c (a Dg mQ) p7B) (f (w (w d8 d9) pq6) (w (f dH dJ) (w gL (g gL pzM))))
lemma p8H:Aug 1 8 13 0 40 8 0:=matrix_leaf (by decide)
abbrev If:=c AW AW
abbrev p8I:=a (b p8H p8H) If
abbrev p8J:=e mQ p1L
abbrev WH:=b f3 f3
abbrev p8K:=A 4 (o p8G p8G) (x (b p8I p8I) (l (e p8J p8J) (i WH (p VY VY))))
abbrev p8L:=B 12 (C 9 (D 6 p8C p8C) (F 6 Bp (q Bp (b Bp (a (a p8E eU) p8F))))) (B 6 p8K p8K)
lemma p8M:Aug 1 6 7 0 36 1 0:=matrix_leaf (by decide)
abbrev p8N:=b p8M p8M
abbrev p8O:=u cT dF
abbrev WI:=Z 12 0 0 (U (V (U cJ))) e0
abbrev p8P:=E 1 (b p8N p8N) (g p8O WI)
abbrev p8Q:=p p8P p8P
abbrev p8R:=G 2 p8Q p8Q
abbrev p8S:=E 4 p8R p8R
abbrev p8T:=E 8 p8S p8S
lemma rC8:Aug 1 2 52 0 29 38 0:=matrix_leaf (by decide)
lemma WJ:Aug 1 5 52 0 155 21 0:=matrix_leaf (by decide)
abbrev p8U:=g (v rC8 (e Bn uY)) (b WJ (b WJ WJ))
lemma Bq:Aug 1 3 52 0 63 31 0:=matrix_leaf (by decide)
abbrev p8V:=m Bq (m Bq (q Bq (e (e A7 A7) (a A7 jN))))
lemma WK:Aug 1 9 52 0 279 21 0:=matrix_leaf (by decide)
lemma WL:Aug 1 5 26 0 45 17 0:=matrix_leaf (by decide)
abbrev p8W:=e jS jS
abbrev p8X:=a y3 a5
abbrev p8Y:=a rN rN
abbrev p8Z:=b WF (b WG WG)
abbrev p80:=c (D 5 (b WL (b WL WL)) (b (m p8W (e p8X pN)) (a p8Y pyI))) p8Z
abbrev p81:=E 5 p80 p80
abbrev p82:=A 269 (D 140 (E 84 p6G p6G) (E 70 (G 42 (G 21 (d (b (b (E 7 (g cR (g cR p6H)) p6K) (n (c Wp Wp) (f hR (g aT (c hR hR))))) Wq) (b Wq Wq)) (D 9 p6R (b (B 7 (l (a (b p6S p6S) (a pTD cX)) (l (d p6T p6T) (e Gx p6V))) p6Z) (f Ia Ia)))) (G 28 (D 2 (B 6 p64 p64) (b (l (a p65 p65) (c p66 (b p67 p67))) (f (w eU (c p69 p69)) (b p7A p7A)))) (D 16 p6R (B 14 (l (b Ic (a H7 H7)) (p p7C p7C)) (C 7 p7G p7G))))) (G 35 p7X p7X))) (B 125 (E 72 p78 p78) (E 59 (D 33 p8L p8L) (B 27 (E 16 p8T p8T) (B 20 (j (l p8U p8U) (c p8V (b WK (b WK WK)))) (E 10 p81 p81)))))
abbrev p83:=b Ha t5
lemma p84:Aug 1 7 12 0 21 9 0:=matrix_leaf (by decide)
abbrev p85:=b p84 AD
abbrev WM:=c psV psV
abbrev p86:=G 3 (k (c (H 3 oK T9) (c p83 p83)) (s Hi (g OR (T 0 MH MH)))) (O 3 (b p85 p85) (d (f T9 WM) (b AD AD)))
abbrev p87:=G 9 p86 p86
abbrev Ig:=G 18 p87 p87
abbrev p88:=E 36 Ig Ig
abbrev p89:=D 72 p88 p88
abbrev p9A:=G 144 p89 p89
abbrev p9B:=G 36 Ig Ig
abbrev p9C:=m Bq (m Bq p8V)
abbrev p9D:=k p9C p9C
lemma Ih:Aug 1 13 52 0 273 31 0:=matrix_leaf (by decide)
lemma rC9:Aug 1 6 52 0 126 31 0:=matrix_leaf (by decide)
abbrev p9E:=c Q3 (a jN jN)
lemma rDA:Aug 1 7 52 0 147 31 0:=matrix_leaf (by decide)
lemma rDB:Aug 1 25 52 0 525 31 0:=matrix_leaf (by decide)
lemma Ii:Aug 1 2 25 0 10 20 0:=matrix_leaf (by decide)
abbrev p9F:=d Ii pS
abbrev p9G:=g Ii (c p9F p9F)
abbrev p9H:=d pS pS
abbrev p9I:=f pU pU
abbrev p9J:=c (v p7N (o hM hM)) (n mI Hj)
abbrev p9K:=a eH bG
abbrev p9L:=a p9K c1
lemma p9M:Aug 1 3 52 0 78 26 0:=matrix_leaf (by decide)
abbrev p9N:=b p9M p9M
lemma p9O:Aug 1 6 52 0 156 26 0:=matrix_leaf (by decide)
lemma p9P:Aug 1 2 52 1 51 0 0:=matrix_leaf (by decide)
lemma p9Q:Aug 1 8 52 0 208 26 0:=matrix_leaf (by decide)
abbrev p9R:=l (c (c (a p9L QV) p9N) (b p9O p9O)) (c (c (p p9P p9P) p9N) (b p9Q p9Q))
lemma p9S:Aug 1 14 52 0 336 28 0:=matrix_leaf (by decide)
abbrev Ij:=a eY bO
abbrev p9T:=c Ij Ij
lemma WN:Aug 1 3 14 0 27 5 0:=matrix_leaf (by decide)
abbrev WO:=b WN WN
abbrev WP:=l (a p9T p9T) (l WO (e Gq Gq))
abbrev p9U:=L 1 aK sO
abbrev p9V:=H 1 NA (c p9U p54)
abbrev p9W:=b FN FN
abbrev p9X:=f py2 p9W
abbrev p9Y:=s (n b9 pyD) p9X
abbrev WQ:=p HY HY
lemma p9Z:Aug 1 14 15 0 105 0 7:=matrix_leaf (by decide)
abbrev WR:=d jU jU
lemma WS:Aug 1 6 14 0 30 9 0:=matrix_leaf (by decide)
abbrev p90:=c (k WS (a p3Y w0)) (f Hw Hw)
abbrev p91:=s (x mK (c (i QO QO) WR)) p90
lemma Ik:Aug 1 7 13 0 42 7 0:=matrix_leaf (by decide)
abbrev u0:=b Ik (b Ik Ik)
abbrev Il:=f u0 u0
abbrev p92:=f Il Il
abbrev WT:=b p91 p92
abbrev p93:=b Il Il
abbrev p94:=f p93 p93
abbrev p95:=e p3 l7
lemma p96:Aug 1 7 26 0 126 8 0:=matrix_leaf (by decide)
abbrev p97:=B 7 p94 (B 7 p92 (b (c (x p95 (i mL mL)) (b p96 p96)) (f p7O (c Bo WB))))
abbrev p98:=D 94 (E 72 p9B p9B) (D 49 (B 20 (C 13 (D 6 p9D p9D) (B 13 Ih (B 13 Ih (B 13 Ih (B 13 Ih (C 7 (B 6 rC9 (h p9E p9E)) (B 7 rDA (a (a pVR n7) (a n7 n7))))))))) (B 10 (B 10 rDB (A 5 (E 2 (c pJW p9G) (c (g (e xX jS) p9H) p9G)) (x (c (e p9I (n (F 1 aR MK) Ek)) p5F) (E 2 p9J p9J)))) (r p9R p9R))) (D 14 (B 14 (B 21 p9S (B 21 p9S (A 7 (B 10 (E 2 WP (E 1 p9V p9V)) (H 7 p9Y (E 4 py3 (l py0 py0)))) (b (x (v HY WQ) (l WQ WQ)) (n (f FZ FZ) (b p9Z p9Z)))))) (A 7 WT WT)) (A 7 p97 p97)))
lemma WU:Aug 1 14 52 0 392 24 0:=matrix_leaf (by decide)
lemma p99:Aug 1 2 26 0 42 5 0:=matrix_leaf (by decide)
lemma qaA:Aug 1 2 26 0 12 20 0:=matrix_leaf (by decide)
lemma rDC:Aug 1 2 8 0 2 7 0:=matrix_leaf (by decide)
abbrev WV:=F 1 rDC tO
lemma qaB:Aug 1 3 13 0 26 0 1:=matrix_leaf (by decide)
abbrev qaC:=b qaB qaB
abbrev qaD:=e (F 1 qaA (a (a nM uC) qaC)) (a Vw (a a3 xZ))
lemma WW:Aug 1 7 13 0 49 6 0:=matrix_leaf (by decide)
abbrev p8:=b WW (b WW WW)
abbrev Im:=f p8 p8
abbrev qaE:=g aT Wp
abbrev qaF:=B 7 (f Im Im) (b p6Z (n (c mP qaE) (f Bo qaE)))
abbrev WX:=B 14 (B 7 WU (B 7 WU (B 7 WU (x (m (a Ie (d p99 p99)) (e (v qaA p66) (e oF (e cZ WV)))) (l qaD qaD))))) (A 7 qaF qaF)
abbrev qaG:=a jN c1
abbrev WY:=c p95 qaG
abbrev WZ:=a p7Y yD
lemma qaH:Aug 1 6 13 0 36 7 0:=matrix_leaf (by decide)
abbrev qaI:=b qaH qaH
abbrev qaJ:=b qaI qaI
abbrev qaK:=a qaJ qaJ
lemma qaL:Aug 1 4 52 0 112 24 0:=matrix_leaf (by decide)
abbrev W0:=e wQ (w C3 gO)
abbrev W1:=y (a qaK qaK) (F 6 qaL (F 6 qaL (A 4 (e W0 W0) (h W0 (h wW (w Et (d wH dI)))))))
abbrev qaM:=E 48 (C 21 WX WX) (C 27 WX (D 12 (B 6 (j (h WY (l uY (o uY uY))) (v WZ (p WZ WZ))) W1) (B 6 W1 W1)))
abbrev qaN:=B 90 qaM qaM
lemma W2:Aug 1 3 26 0 36 14 0:=matrix_leaf (by decide)
abbrev qaO:=h aJ FI
lemma rDD:Aug 1 4 26 0 48 14 0:=matrix_leaf (by decide)
abbrev W3:=b Ik n7
abbrev qaP:=b u0 u0
abbrev qaQ:=d (b (F 4 (q W2 (h aN qaO)) (B 4 rDD (i H2 H2))) (a W3 W3)) (a qaP qaP)
abbrev qaR:=D 7 qaQ qaQ
abbrev qaS:=D 14 qaR qaR
abbrev qaT:=b WT p94
lemma qaU:Aug 1 14 26 0 168 14 0:=matrix_leaf (by decide)
abbrev qaV:=B 7 (b qaU qaU) p91
lemma rDE:Aug 1 6 52 0 144 28 0:=matrix_leaf (by decide)
abbrev qaW:=q oW oW
abbrev qaX:=b iQ Es
abbrev W4:=g iQ (d qaX qaX)
lemma rDF:Aug 1 2 52 0 48 28 0:=matrix_leaf (by decide)
abbrev qaY:=i Q1 (o VI VI)
abbrev qaZ:=F 7 rDF (x (a p44 (a Oq eS)) (i qaY qaY))
abbrev qa0:=B 7 qaZ qaZ
abbrev qa1:=C 77 (A 28 qaS qaS) (D 63 (A 7 qaT qaT) (B 49 (A 7 qaV qaV) (D 28 (F 21 rDE (a (a (L 21 bA (D 12 (F 9 rvS (h (s zU zU) Nx)) (A 6 qaW qaW))) W4) (a W4 W4))) (B 14 qa0 qa0))))
abbrev W5:=e t6 Aq
lemma qa2:Aug 1 2 26 0 32 10 0:=matrix_leaf (by decide)
abbrev p9:=a (d qa2 qa2) (a f1 Ue)
lemma rDG:Aug 1 2 26 0 20 16 0:=matrix_leaf (by decide)
abbrev W6:=e oF p52
abbrev qa3:=m p9 (e (v rDG (i jM (a pBU k8))) W6)
lemma qa4:Aug 1 10 52 0 320 20 0:=matrix_leaf (by decide)
lemma qa5:Aug 1 4 13 0 39 0 1:=matrix_leaf (by decide)
abbrev W7:=b qa5 qa5
abbrev qa6:=e (a pWE W7) (a H4 W7)
lemma qa7:Aug 1 2 26 0 44 4 0:=matrix_leaf (by decide)
lemma qa8:Aug 1 2 14 0 24 2 0:=matrix_leaf (by decide)
lemma rDH:Aug 1 2 26 0 8 22 0:=matrix_leaf (by decide)
abbrev W8:=d mA aT
abbrev Io:=e lA W8
lemma qa9:Aug 1 10 13 0 80 5 0:=matrix_leaf (by decide)
abbrev qbA:=b qa9 qa9
abbrev qbB:=b qbA qbA
abbrev qbC:=a qbB qbB
lemma qbD:Aug 1 6 13 0 30 8 0:=matrix_leaf (by decide)
abbrev W9:=b qbD qbD
abbrev qbE:=b W9 W9
abbrev qbF:=a qbE qbE
abbrev qbG:=g qa6 (a qbF qbF)
abbrev qbH:=B 2 qbG qbG
lemma rDI:Aug 1 2 52 0 40 32 0:=matrix_leaf (by decide)
lemma rDJ:Aug 1 2 26 0 14 19 0:=matrix_leaf (by decide)
lemma rDK:Aug 1 2 26 1 25 0 0:=matrix_leaf (by decide)
abbrev qbI:=p rDJ (d rDK OF)
abbrev Xa:=a jW jW
abbrev qbJ:=F 1 rDI (a qbI Xa)
lemma qbK:Aug 1 8 13 0 64 5 0:=matrix_leaf (by decide)
abbrev qbL:=b qbK qbK
abbrev qbM:=b qbL qbL
abbrev qbN:=a qbM qbM
abbrev qbO:=g (p qbJ qbJ) (a qbN qbN)
lemma qbP:Aug 1 13 16 0 128 0 5:=matrix_leaf (by decide)
abbrev qbQ:=b qbP qbP
abbrev qbR:=b qbQ qbQ
abbrev qbS:=b qbR qbR
abbrev qbT:=f qbS qbS
abbrev qbU:=c (B 2 qbO qbO) (a qbT qbT)
lemma Xb:Aug 1 14 52 0 490 17 0:=matrix_leaf (by decide)
lemma qbV:Aug 1 3 18 0 54 0 0:=matrix_leaf (by decide)
abbrev qbW:=c aH (b qbV qbV)
lemma qbX:Aug 1 8 18 0 108 0 2:=matrix_leaf (by decide)
abbrev qbY:=b Xb Xb
abbrev qbZ:=b qbY qbY
lemma Ip:Aug 1 5 14 0 35 7 0:=matrix_leaf (by decide)
abbrev qb0:=l RW (d (c (e jO jO) o6) (d Ip (b oL oL)))
lemma rDL:Aug 1 2 7 0 7 4 0:=matrix_leaf (by decide)
abbrev qb1:=b sM sM
abbrev qb2:=X 9 3 0 (V k0) sL
abbrev qb3:=H 3 qb1 (Z 9 0 3 (V (U (d b7 b7))) (U (V (U qb2))))
lemma rDM:Aug 1 4 52 0 116 23 0:=matrix_leaf (by decide)
lemma rDN:Aug 1 5 26 0 20 22 0:=matrix_leaf (by decide)
abbrev qb4:=k rDN (m W2 (h Px p5P))
abbrev qb5:=F 6 rDM (h qb4 qb4)
lemma qb6:Aug 1 14 52 0 280 32 0:=matrix_leaf (by decide)
abbrev qb7:=d AY oX
abbrev qb8:=T 1 dP qb7
abbrev Xc:=S 0 dP aT
abbrev qb9:=a qb8 Xc
abbrev qcA:=p qb9 qb9
abbrev qcB:=x qa3 (l qcA qcA)
abbrev qcC:=f UA UA
lemma qcD:Aug 1 7 13 0 35 8 0:=matrix_leaf (by decide)
abbrev qcE:=b qcD qcD
abbrev qcF:=b qcE qcE
abbrev qcG:=d qcF qcF
abbrev qcH:=f qcG qcG
abbrev qcI:=d qcH qcH
abbrev qcJ:=t qcI qcI
abbrev rDO:=G 337 (B 180 qaN qaN) (G 71 (B 133 qa1 qa1) (D 45 (B 8 (C 8 (F 5 (j W5 qa3) (b (r qa4 (r qa4 (j qa6 (m (a (d qa7 qa7) (a pw7 (d qa8 qa8))) (e (v rDH (i jN p8X)) Io))))) (a qbC qbC))) (D 4 qbH qbH)) (B 4 qbU qbU)) (B 7 (C 31 (b (B 7 Xb (a (E 7 (c Bl Bl) p6K) (n p6H (c qbW (b qbX qbX))))) (b qbZ qbZ)) (B 24 (h (E 2 qb0 qb0) (c (b (h xG (H 3 cX (f (m rDL uB) kT))) (a u0 u0)) p8Z)) (F 12 (A 6 (k WY (b WY (a p8E (n (c (a f9 f9) aJ) (b QR QR))))) (h qb3 qb3)) (D 6 qb5 qb5)))) (g (b (B 7 qb6 (B 7 qb6 qcB)) (a qcC qcC)) (a qcJ qcJ)))))
lemma rSD:Aug 52 112 161 2903 0 0 0:=E 1749 (D 577 p82 p82) (E 697 (G 476 (G 288 p9A p9A) (G 238 p98 p98)) rDO)
lemma qcK:Aug 1 3 10 0 30 0 0:=matrix_leaf (by decide)
abbrev qcL:=a Bo (n oD (c aA (b qcK qcK)))
abbrev Iq:=a k5 bV
lemma qcM:Aug 1 3 28 0 69 5 0:=matrix_leaf (by decide)
abbrev Ir:=g FK rW
abbrev Xd:=g (n gC m4) Ir
lemma qcN:Aug 1 6 7 0 7 0 5:=matrix_leaf (by decide)
abbrev qcO:=b qcN Hl
abbrev qcP:=b qcN qcO
abbrev qcQ:=d Xd qcP
abbrev qcR:=e qcQ qcQ
abbrev Is:=F 4 (q qcL (b (c (e Ux Iq) (b qcM qcM)) qcL)) (i qcR qcR)
abbrev qcS:=A 7 Is Is
abbrev qcT:=n H8 pC4
abbrev Xe:=h (f qcT qcT) (c (a ER xK) (c s0 s0))
lemma rDP:Aug 1 12 29 0 49 25 0:=matrix_leaf (by decide)
abbrev Xf:=u n8 dK
abbrev Br:=a zW pJ
lemma rDQ:Aug 1 6 29 0 18 26 0:=matrix_leaf (by decide)
abbrev Bs:=a aJ aX
abbrev qcU:=a Bs eS
abbrev qcV:=A 28 (B 14 qcS qcS) (A 14 (B 7 Is Is) (D 8 (k Xe Xe) (r Xe (r rDP (c (h (e Xd Xd) (c (a Xf VW) Br)) (b rDQ (c qcU qcU)))))))
abbrev Xg:=q D5 DO
abbrev qcW:=g g9 H8
abbrev Xh:=d Be Be
abbrev qcX:=b (f (g Xg (T 0 b7 b7)) (f Dz Dz)) (c Xh Xh)
abbrev qcY:=G 3 qcX qcX
abbrev qcZ:=b rBI Nk
lemma mR:Aug 1 6 14 0 60 4 0:=matrix_leaf (by decide)
abbrev Xi:=a C7 C7
abbrev qc0:=g pQ (g Gy pLP)
abbrev qc1:=B 1 qc0 qc0
abbrev qc2:=D 4 (c (a (Z 3 3 0 (U (V (U sT))) (V (U (t qcZ qcZ)))) (d HK p1A)) (d mR (b mR (b mR (b mR (u aR Xi)))))) (D 2 qc1 qc1)
abbrev qc3:=C 14 (A 6 qcY qcY) (A 7 qc2 qc2)
abbrev qc4:=u wA bB
abbrev qc5:=f qc4 qc4
abbrev qc6:=n (f sO kH) qc5
abbrev qc7:=E 1 qc6 qc6
abbrev qc8:=B 2 Wr qc7
lemma rDR:Aug 1 3 6 1 5 0 1:=matrix_leaf (by decide)
lemma rDS:Aug 1 3 15 1 14 0 1:=matrix_leaf (by decide)
abbrev qc9:=F 1 t1 (p pC7 (d rDS dY))
lemma Bt:Aug 1 3 27 0 54 9 0:=matrix_leaf (by decide)
lemma Xj:Aug 1 3 27 0 54 0 1:=matrix_leaf (by decide)
lemma rDT:Aug 1 3 30 1 58 0 0:=matrix_leaf (by decide)
lemma qdA:Aug 1 2 6 0 3 5 0:=matrix_leaf (by decide)
abbrev f5:=b p2 mO
lemma rDU:Aug 1 3 57 0 21 50 0:=matrix_leaf (by decide)
lemma rDV:Aug 1 3 28 0 0 0 3:=matrix_leaf (by decide)
lemma rDW:Aug 1 3 28 0 0 28 0:=matrix_leaf (by decide)
lemma rDX:Aug 1 3 57 0 57 0 2:=matrix_leaf (by decide)
abbrev qdB:=a pQ aD
abbrev mS:=a fH aB
abbrev Bu:=i qdB (i mS z3)
lemma rDY:Aug 1 4 28 0 56 0 2:=matrix_leaf (by decide)
abbrev qdC:=a w4 (a d9 d9)
abbrev qdD:=j (d (e (d Bt (b Xj Xj)) (d rDT (a (a (d qdA aR) c3) f5))) (b rDU (a (b rDV rDW) (a aD eS)))) (g (q rDX Bu) (a (b rDY yX) (a (a w4 w4) qdC)))
abbrev qdE:=a pw9 cR
lemma Xk:Aug 1 2 30 0 12 24 0:=matrix_leaf (by decide)
abbrev qdF:=a (g qdE (b Xj Bt)) (g Xk (g Xk (a Fb Pk)))
lemma qdG:Aug 1 2 14 0 28 0 0:=matrix_leaf (by decide)
abbrev qdH:=d qdG qdG
abbrev qdI:=a cR qdH
lemma qdJ:Aug 1 2 29 0 44 7 0:=matrix_leaf (by decide)
abbrev qdK:=a aS (a jT o2)
abbrev Xl:=C 9 (j qdF (c Bu qdF)) (j (j Bu Bu) (m (a qdI (d qdJ qdJ)) (m (a Wm qdK) Bu)))
abbrev qdL:=a aS aS
abbrev It:=e aS (a l8 aO)
abbrev Xm:=e (a (a (a l8 a6) aS) qdL) (e qdL It)
abbrev qdM:=a Iq c2
abbrev qdN:=a aD c2
abbrev qdO:=e c2 Fu
abbrev qdP:=z (l Xm Xm) (j Xm (i (a qdM qdN) (e qdM qdO)))
lemma qdQ:Aug 1 3 113 0 183 52 0:=matrix_leaf (by decide)
abbrev Xn:=a f2 bG
abbrev Xo:=a pu1 dX
abbrev qdR:=n nO pt3
abbrev qdS:=y (b qdQ qdQ) (h (c (a (a Xn c2) Xo) (a Xo Xo)) (h (a qdR qdR) (h (b ryD ryE) pM)))
lemma Bv:Aug 1 9 113 0 216 89 0:=matrix_leaf (by decide)
abbrev Xp:=B 9 Bv qdP
abbrev qdT:=B 9 Bv (B 9 Bv (B 9 Bv (B 9 Bv Xp)))
abbrev qdU:=a mA l9
lemma qdV:Aug 1 4 14 0 42 0 1:=matrix_leaf (by decide)
abbrev qdW:=g qdU (a mP (b qdV qdV))
abbrev qdX:=g qdI yX
abbrev qdY:=a W8 EJ
abbrev qdZ:=l (o qdW qdW) (l qdX (o qdY qdY))
abbrev qd0:=B 4 qdZ qdZ
abbrev Xq:=B 8 qd0 qd0
lemma qd1:Aug 1 6 29 0 132 7 0:=matrix_leaf (by decide)
lemma rDZ:Aug 1 2 29 0 14 22 0:=matrix_leaf (by decide)
abbrev qd2:=e aS d0
abbrev qd3:=l (b qd1 qd1) (v rDZ (v qdK (p qd2 qd2)))
lemma qd4:Aug 1 7 14 0 56 0 3:=matrix_leaf (by decide)
abbrev qd5:=c (c aD WC) (b qd4 qd4)
abbrev qd6:=j AF (m (a nS OT) (h bD (n N6 bD)))
abbrev qd7:=B 6 (B 2 qd3 qd3) (A 6 (b qd5 qd5) (k qd6 qd6))
abbrev qd8:=A 36 (A 16 Xq Xq) (A 20 Xq (C 10 qd7 qd7))
abbrev qd9:=L 3 (b Qu Qu) (q (f aJ (b pvG pvG)) (O 3 Dl (q Dl t9)))
abbrev qeA:=q qd9 qd9
lemma rD0:Aug 1 6 26 0 42 19 0:=matrix_leaf (by decide)
lemma Xr:Aug 1 6 26 0 66 15 0:=matrix_leaf (by decide)
lemma qeB:Aug 1 6 26 0 54 17 0:=matrix_leaf (by decide)
abbrev Iu:=a jS pR
abbrev qeC:=k qeB (k qeB (v Iu (p Iu Iu)))
lemma rD1:Aug 1 2 26 0 10 21 0:=matrix_leaf (by decide)
lemma Xs:Aug 1 5 26 0 75 11 0:=matrix_leaf (by decide)
abbrev qeD:=b Xs Xs
abbrev qeE:=f rM rM
abbrev qeF:=b qeE qeE
abbrev Xt:=g dR eU
abbrev qeG:=a (n (t (w cS pqN) Mp) qeF) (b Xt Xt)
abbrev qeH:=g (d (v rD1 pKD) (d Xs (b qeD qeD))) (d qeG qeG)
abbrev qeI:=D 4 (D 9 (A 6 qeA qeA) (B 6 (c (k rD0 (c p9L (b FT FT))) (b Xr (b Xr Xr))) (j qeC qeC))) (D 2 qeH qeH)
abbrev qeJ:=G 25 qeI qeI
abbrev Xu:=f pvH tU
abbrev qeK:=h oK Xu
lemma Bw:Aug 1 3 13 0 18 7 0:=matrix_leaf (by decide)
abbrev Xv:=d Bw sP
abbrev qeL:=g Bw Xv
abbrev Xw:=b p8 p8
abbrev qeM:=f (d qeK (d qeL qeL)) Xw
abbrev qeN:=k qeM qeM
abbrev qeO:=c uX uX
lemma qeP:Aug 1 6 26 0 72 14 0:=matrix_leaf (by decide)
abbrev qeQ:=q (a qeO qeO) (b (a (a k0 zY) Es) (b qeP qeP))
lemma rD2:Aug 1 3 26 0 15 21 0:=matrix_leaf (by decide)
lemma qeR:Aug 1 2 26 0 38 7 0:=matrix_leaf (by decide)
abbrev Iv:=e AP l7
abbrev qeS:=F 5 (d qeR qeR) (j (e hM hM) Iv)
abbrev qeT:=F 16 qeQ (D 10 (m (k rD2 WE) (d WE qaG)) (r qeS qeS))
abbrev qeU:=D 38 (E 6 qeN qeN) (D 19 qeT qeT)
lemma Xx:Aug 1 4 26 0 26 0 3:=matrix_leaf (by decide)
abbrev qeV:=H 1 iM (f n9 M1)
abbrev qeW:=p Bw (a F3 wY)
abbrev qeX:=d (o qeW qeW) Xh
abbrev qeY:=b iQ p68
abbrev Xy:=d hW Ol
abbrev qeZ:=b Bw Bw
abbrev qe0:=d qeZ qeZ
lemma qe1:Aug 1 4 6 0 20 1 0:=matrix_leaf (by decide)
abbrev qe2:=b qe1 qe1
abbrev qe3:=f (f k5 qe2) o1
abbrev qe4:=E 2 (E 1 qe3 qe3) Wo
abbrev qe5:=e (a w5 w5) (e w5 (u gB w5))
abbrev qe6:=a k1 aB
abbrev Bx:=f w1 w1
lemma rD3:Aug 1 13 15 0 90 0 7:=matrix_leaf (by decide)
lemma f6:Aug 1 2 15 0 12 9 0:=matrix_leaf (by decide)
abbrev qe7:=h w2 (a (O 3 ru3 fF) aV)
abbrev qe8:=m f6 qe7
lemma qe9:Aug 1 7 15 0 63 6 0:=matrix_leaf (by decide)
abbrev qfA:=B 6 (j (o qe5 qe5) (a (g qe6 p8) (f (d lY dL) (u bF ps5)))) (s (s Wt (s Bx (c tJ lR))) (k rD3 (c (m f6 qe8) (b qe9 qe9))))
lemma Iw:Aug 1 7 26 0 105 11 0:=matrix_leaf (by decide)
abbrev Xz:=b Iw (b Iw Iw)
lemma Ix:Aug 1 3 26 0 33 15 0:=matrix_leaf (by decide)
abbrev qfB:=b Ix Ix
abbrev qfC:=d qfB qfB
abbrev qfD:=j Xz (c (a Vp (d sP sP)) qfC)
lemma qfE:Aug 1 7 26 0 77 15 0:=matrix_leaf (by decide)
abbrev qfF:=b qfE qfE
abbrev XA:=C 259 (B 136 (C 27 (D 9 (B 12 qdP (B 6 qdS qdS)) qdT) (D 9 (B 9 Xp Xp) qdT)) (B 68 qd8 qd8)) (A 159 (A 50 qeJ qeJ) (A 59 (G 50 qeU qeU) (G 35 (D 12 (B 6 (x (D 2 (g FT (g FT (b Xx (c Ie Ie)))) (B 2 (c Xa Xa) (e qeV qeV))) (i qeX qeX)) (F 6 (d Ic (a qeY qeY)) (D 6 (g OF (a H3 H3)) (h (Z 3 0 3 (V (U qb1)) (U (q bA (k cX Q7)))) (L 3 (d pr5 pr5) (d Xu (c FL FL))))))) (B 9 (c qeQ (a Xw Xw)) (B 8 (c (c (p W2 (a (a (n Xy aE) bF) sP)) (a qe0 qe0)) (a p8 p8)) (B 4 qe4 qe4)))) (D 13 (B 11 qfA qfA) (B 7 (k qfD qfD) (F 7 (d Iw (b Xz Xz)) (d (A 7 (n rS Dt) (H 7 rS pEL)) (b qfF qfF))))))))
abbrev qfG:=D 904 XA (B 452 XA XA)
lemma rSE:Aug 52 113 162 2929 0 0 0:=L 2712 (C 105 (C 56 qcV qcV) (A 53 (A 26 qc3 qc3) (B 36 (C 8 (A 5 (B 4 (a Im Im) (i qc8 qc8)) (h (b qc7 Ia) (v (b (B 1 ry7 (a (f (b rDR Oc) v7) M2)) (c t1 t1)) (B 1 qc9 qc9)))) (B 4 qdD qdD)) (B 24 Xl (B 12 Xl Xl))))) (E 1356 qfG qfG)
lemma Iy:Aug 1 6 19 0 19 0 5:=matrix_leaf (by decide)
abbrev Iz:=g oS s9
abbrev By:=g oS Iz
abbrev qfH:=g oS By
abbrev u1:=b Iy (g oS qfH)
abbrev XB:=t dG dG
abbrev qfI:=t XB XB
abbrev IA:=S 0 dG b3
abbrev XC:=c IA IA
abbrev qfJ:=S 0 px8 (b XC XC)
lemma rD4:Aug 1 2 40 0 26 27 0:=matrix_leaf (by decide)
lemma qfK:Aug 1 3 19 0 38 0 1:=matrix_leaf (by decide)
abbrev qfL:=b qfK qfK
abbrev XD:=d bE bO
abbrev qfM:=a XD eF
lemma rD5:Aug 1 4 40 0 24 34 0:=matrix_leaf (by decide)
abbrev IB:=a tA yR
abbrev XE:=o IB IB
abbrev qfN:=m (e VC (p rD4 (S 0 puS DU))) (i (e (d qfL qfL) (a qfM (d sK sK))) (B 2 rD5 XE))
abbrev qfO:=W 8 (A 6 (h (d Iy (b Iy (b Iy u1))) (a px8 (t qfI qfI))) (h qfJ qfJ)) (B 4 qfN qfN)
abbrev XF:=a i0 yR
abbrev qfP:=m XF (i (e kN Ex) (p tA tA))
abbrev qfQ:=a EF dO
abbrev XG:=c qfQ qfQ
abbrev IC:=a iY iY
abbrev qfR:=d (a (k ru7 (f xO eC)) pvZ) (d IC IC)
abbrev qfS:=h qfR qfR
abbrev qfT:=A 6 (d qfP (b XG XG)) qfS
abbrev ID:=D 9 qfT qfT
abbrev qfU:=D 18 ID ID
abbrev qfV:=D 72 (B 36 (C 17 qfO qfO) (C 18 ID ID)) (D 36 qfU qfU)
abbrev qfW:=d tD tD
abbrev Bz:=t pP pP
abbrev XH:=d (b pEN (a q4 q4)) (a Bz Bz)
abbrev qfX:=A 6 (s (f qfW qfW) XH) (s XH XH)
abbrev XI:=d (b (m iL OI) z9) HN
abbrev qfY:=h (s XI XI) (f XI (d HN HN))
abbrev qfZ:=b u1 u1
abbrev qf0:=X 15 3 0 (V NW) oK
abbrev qf1:=A 6 (h qfZ (a (Z 15 3 0 (U (V (U qf0))) (V (U wS))) (t wS wS))) qfS
abbrev qf2:=D 9 qf1 qf1
lemma rD6:Aug 1 4 79 0 112 51 0:=matrix_leaf (by decide)
abbrev XJ:=e pyL pyL
abbrev qf3:=i (e bJ Eg) XJ
abbrev XK:=a NX NX
abbrev XL:=a XK XK
abbrev XM:=d cA cA
abbrev IE:=a cA cA
abbrev qf4:=d IE IE
abbrev qf5:=a puP cA
abbrev qf6:=h (q rD6 (d qf3 (a (a bJ XK) XL))) (i (a (S 0 (d (n wC b4) pA) XM) qf4) (i qf4 (p qf5 qf5)))
abbrev u2:=a pxC uV
abbrev qf7:=a HU uV
abbrev XN:=T 1 u2 qf7
abbrev XO:=e u2 qf7
abbrev qf8:=e XN XO
lemma rD7:Aug 1 2 158 0 106 105 0:=matrix_leaf (by decide)
abbrev qf9:=a Ai EH
lemma rD8:Aug 1 2 79 0 44 57 0:=matrix_leaf (by decide)
abbrev qgA:=e HW (a r1 uV)
abbrev qgB:=v rD8 (o qgA qgA)
lemma rD9:Aug 1 4 79 0 85 58 0:=matrix_leaf (by decide)
abbrev XP:=b sX By
abbrev IF:=a w8 w8
abbrev BA:=a wD kM
abbrev qgC:=i IF (p BA BA)
abbrev qA:=b r5 pAH
abbrev IG:=d r5 qA
abbrev qgD:=u dJ c9
abbrev qgE:=e nV nV
abbrev qgF:=i qgD (D 2 OZ qgE)
abbrev qgG:=A 4 (a (a (e gO Dc) IG) (a IG IG)) (i qgF qgF)
abbrev XQ:=e (e Ev sU) (a sU yR)
abbrev qgH:=e Ai Ai
abbrev XR:=n e9 (f rY rY)
abbrev qgI:=C 9 (D 5 qgG qgG) (b (z (D 2 XQ XQ) (m XQ (i (a eP dO) qgH))) (a (g u2 (g u2 (g u2 zG))) (a XR XR)))
abbrev qgJ:=B 19 qgI qgI
abbrev qgK:=F 103 (A 36 (A 18 (B 9 qfX qfX) (D 9 qfY qfY)) (D 18 qf2 qf2)) (B 76 (C 15 (D 6 qf6 qf6) (F 8 (q (D 2 qf8 qf8) (m rD7 (e (e (e bJ PK) qf9) (e (a sW EH) qf9)))) (A 4 (B 2 qgB qgB) (F 4 rD9 (i (i (d sX XP) qgC) (i (a IF IF) qgC)))))) (A 38 qgJ qgJ))
abbrev XS:=F 350 (A 142 qfV qfV) (B 175 qgK qgK)
abbrev qgL:=c qfP (a (c sW sW) (a iZ xI))
abbrev XT:=a r1 yR
abbrev qgM:=b (v XT (p XT XT)) (a pAE pAE)
abbrev qgN:=d (i (a eP pAB) qgH) (a zG (a dO sE))
abbrev qgO:=q qgN qgN
abbrev XU:=A 12 (A 6 (k qgL qgL) (j qgM qgM)) (y qgO qgO)
abbrev XV:=B 24 XU XU
lemma rEA:Aug 1 8 158 0 272 124 0:=matrix_leaf (by decide)
abbrev qgP:=o XN XN
abbrev qgQ:=l qgP qgP
lemma rEB:Aug 1 2 158 0 94 111 0:=matrix_leaf (by decide)
abbrev qgR:=D 2 (e (e (a pxE pxK) (a pyG dO)) (e zG (a PK dO))) (v rEB (e XO XO))
abbrev qgS:=e sW PK
abbrev qgT:=e Eg Eg
abbrev qgU:=a sE sE
abbrev qgV:=d (i qgS qgT) (a zG qgU)
abbrev qgW:=q qgV qgV
abbrev qgX:=D 6 qgW qgW
abbrev qgY:=e iV tA
lemma rEC:Aug 1 5 20 0 0 0 5:=matrix_leaf (by decide)
lemma rED:Aug 1 5 20 0 0 20 0:=matrix_leaf (by decide)
abbrev qgZ:=b rEC rED
abbrev IH:=a (a kU pwR) qgZ
abbrev qg0:=c (o qgY qgY) IH
abbrev XW:=a vR vR
abbrev XX:=a XW pAH
abbrev qg1:=f (c cK (f eN eN)) (f QD QD)
abbrev XY:=A 5 (l qg0 qg0) (i (j (c XX XX) (j XX (l r1 PL))) (E 1 qg1 qg1))
abbrev qg2:=c dU dU
abbrev XZ:=b EX qg2
lemma rEE:Aug 1 5 18 0 15 15 0:=matrix_leaf (by decide)
abbrev qg3:=a pBT lY
lemma j0:Aug 1 3 18 0 27 9 0:=matrix_leaf (by decide)
abbrev X0:=c (m aH qg3) (g j0 Pt)
abbrev II:=g j0 XZ
abbrev qg4:=h (s (c XZ (b rEE (a kU r0))) X0) (f X0 (c II II))
abbrev X1:=d jC jC
abbrev qg5:=f ptG ptG
abbrev qg6:=f Fe Fe
abbrev qg7:=D 2 Ox pw4
abbrev qg8:=E 2 qg6 (c qg7 (a v8 v8))
lemma qg9:Aug 1 2 18 0 6 15 0:=matrix_leaf (by decide)
abbrev qhA:=d qg9 bI
abbrev qhB:=d qhA qhA
abbrev qhC:=g j0 qhB
abbrev qhD:=f X0 (c qhC qhC)
abbrev qhE:=S 0 hN hN
abbrev X2:=f Xy aC
lemma qhF:Aug 1 2 5 0 5 3 0:=matrix_leaf (by decide)
abbrev qhG:=d xL qhF
abbrev qhH:=a (a (n (c qhG d5) e1) kR) (a OY OY)
abbrev qhI:=a (a cE a8) bI
abbrev IJ:=a rK e3
abbrev qhJ:=e IJ IJ
abbrev X3:=a Ny q8
abbrev qhK:=e qhJ X3
abbrev X4:=c mF mF
abbrev X5:=c qhK (c mF X4)
lemma rEF:Aug 1 8 36 0 72 27 0:=matrix_leaf (by decide)
lemma rEG:Aug 1 8 36 0 72 0 6:=matrix_leaf (by decide)
abbrev qhL:=e dL sD
abbrev qhM:=e sD sD
abbrev qhN:=a OX IC
abbrev X6:=a mC iY
abbrev qhO:=a X6 X6
abbrev X7:=A 4 (c (i qhL qhM) (c qhN qhN)) (c (i qhM (T 1 sD sD)) (c qhO qhO))
abbrev qhP:=d (i (e iS Eg) qgT) (a zG XL)
lemma rEH:Aug 1 3 79 0 63 58 0:=matrix_leaf (by decide)
abbrev IK:=e (d iT iT) (a yT sI)
abbrev qhQ:=e u2 (a (S 0 cK bH) yR)
abbrev qhR:=p qhQ qhQ
lemma rEI:Aug 1 4 158 0 136 124 0:=matrix_leaf (by decide)
abbrev u3:=n h5 wR
abbrev X8:=a u3 qA
abbrev X9:=a (a nQ iB) qA
abbrev qhS:=e X9 X9
abbrev Ya:=a (n cU iB) qA
abbrev qhT:=C 7 (A 4 (i (p IK IK) (i (a pwI pwI) (i IF (B 1 Ge Ge)))) (D 2 qhR qhR)) (B 7 rEI (h (i (e X8 X9) qhS) (i (e Ya (a (d lE Ox) qA)) qhS)))
abbrev qhU:=a OM OM
abbrev qhV:=b (j (e (e iT tA) IB) qf3) (a (a (a gM r0) qgZ) (a qhU qhU))
abbrev qhW:=z qhV qhV
abbrev qhX:=c (c (j (e yN tA) (i OV pv0)) IH) (c IH IH)
abbrev qhY:=f sG Qe
abbrev qhZ:=a qhY qhY
abbrev qh0:=b (j XE (l IB XE)) (a qhZ qhZ)
abbrev qh1:=C 40 (C 15 qhT qhT) (A 20 (C 10 qhW qhW) (A 10 (r qhX qhX) (z qh0 qh0)))
abbrev qh2:=c (i (e bJ pyG) XJ) (a (a GG (b ryI ryJ)) XL)
abbrev qh3:=h qh2 qh2
abbrev Yb:=a (L 3 wI pxW) (u e6 (t w7 w7))
abbrev qh4:=E 1 Nh Nh
abbrev qh5:=u prR (t (d (f f9 qW) Mz) wI)
lemma rEJ:Aug 1 6 158 0 126 137 0:=matrix_leaf (by decide)
abbrev qh6:=e fZ (a c0 bQ)
abbrev qh7:=g PL (a y7 y7)
abbrev qh8:=A 4 (g (l qh6 qh6) (a (d O4 O4) (a (S 0 C9 C9) (d OZ OZ)))) (i qh7 qh7)
lemma Yc:Aug 1 9 14 0 63 7 0:=matrix_leaf (by decide)
abbrev qh9:=b Yc (b Yc Yc)
lemma qiA:Aug 1 3 14 0 9 11 0:=matrix_leaf (by decide)
abbrev qiB:=k qiA uZ
abbrev Yd:=m aD qiB
lemma rEK:Aug 1 4 14 0 20 9 0:=matrix_leaf (by decide)
abbrev qB:=b fY fY
abbrev Ye:=d fY qB
abbrev qiC:=c (B 2 rEK (e Wv Wv)) (c Ye Ye)
abbrev qiD:=E 2 qiC qiC
abbrev qiE:=a wJ wJ
abbrev qiF:=f qcW qcW
abbrev qiG:=c cR cR
abbrev Yf:=b pLQ qiG
lemma IL:Aug 1 11 14 0 77 7 0:=matrix_leaf (by decide)
abbrev Yg:=b Ip (b Ip Ip)
abbrev qiH:=g fY Yf
abbrev Yh:=g fY qiH
abbrev qiI:=p RP WD
abbrev BB:=d fY aD
abbrev qiJ:=g qiI BB
abbrev qiK:=E 2 (c Yg Yg) (o qiJ qiJ)
abbrev qiL:=B 7 (A 7 (A 4 (s qh9 (c Yd RV)) qiD) (h qiD (c (g (e oH Ow) (a qiE qiE)) (a qiF qiF)))) (A 4 (h (f (c Yf Yf) (b IL (b IL IL))) (f (c Yd Yg) (g qB (g fY (g fY Yh))))) (i qiK qiK))
abbrev qiM:=a MI MI
abbrev qiN:=f Bj Bj
abbrev qiO:=f (g c0 qiM) qiN
abbrev qiP:=E 1 qiO qiO
abbrev BC:=a iT uV
abbrev Yi:=a Aj pWB
abbrev u4:=a fA fA
abbrev qiQ:=p AY AY
abbrev qiR:=E 2 (c u4 u4) (l u4 (c qiQ jU))
abbrev Yj:=A 7 (A 4 (l (e (c g7 g7) (a RL xI)) (o IK IK)) (i qiP qiP)) (A 4 (c (c PJ (d BC BC)) (a Yi (a lP lP))) (i qiR qiR))
abbrev qiS:=B 28 Yj (B 14 Yj Yj)
abbrev qiT:=C 42 qiS qiS
abbrev qiU:=i (e bJ Ai) XJ
abbrev qiV:=a (a fR EH) qgU
abbrev qiW:=c qiU qiV
abbrev Yk:=A 9 (j (j qiU qiW) (j qiV qiW)) XY
abbrev Yl:=B 18 Yk Yk
abbrev qiX:=B 72 (B 36 Yk Yl) (B 36 Yl Yl)
abbrev rEL:=D 951 XS (D 511 (B 230 (C 114 (D 48 XV XV) (F 66 XV (D 42 XU (D 24 (B 10 (B 8 rEA (A 4 qgQ qgQ)) (z qgR qgR)) (A 12 qgX qgX))))) (B 140 (A 45 (B 27 (C 9 XY XY) (A 15 (y qg4 qg4) (E 6 (E 4 (l (a (c (a (q ru4 k1) dK) DX) (c mC X1)) (g Pc (a qg5 qg5))) (E 2 qg8 qg8)) (s qhD qhD)))) (B 27 (A 9 (E 5 (l (l (c qhE qhE) (l mF (e Av (a (a X2 aQ) aP)))) (o qhH qhH)) (c (j (o qhI qhI) (j mF qhK)) (c mF (c X4 X4)))) (s (j X5 X5) (c X5 (c mF (b rEF rEG))))) (C 13 (C 7 X7 X7) (y X7 (j qhP (m rEH qhP)))))) (B 70 qh1 qh1))) (D 252 (B 168 (C 42 (C 22 (D 21 qh3 (A 10 (A 6 (h (i (b jZ pxZ) (E 1 prS prS)) Yb) (h Yb Yb)) (A 5 (A 4 (a (O 1 w7 Nh) pt5) (i qh4 qh4)) (i (a (L 3 w7 pxW) pt5) (e qh5 qh5))))) (D 16 (B 6 rEJ qh3) (A 8 qh8 qh8))) (A 21 qiL qiL)) (B 84 qiT qiT)) (D 126 qiX qiX)))
lemma rSF:Aug 53 108 158 2853 0 0 0:=F 1585 (B 634 XS XS) rEL
lemma qiY:Aug 1 5 19 0 0 0 5:=matrix_leaf (by decide)
lemma rEM:Aug 1 5 19 0 0 19 0:=matrix_leaf (by decide)
abbrev Ym:=b qiY rEM
abbrev qiZ:=b qiY Ym
abbrev qi0:=v (h (d Fk Fk) (Z 9 3 0 (U (V (U (t D9 MW)))) (V (U (t MW MW))))) (d (o eP eP) (d qiZ qiZ))
lemma rEN:Aug 1 8 9 0 9 0 7:=matrix_leaf (by decide)
abbrev IM:=b rEN yB
abbrev Yn:=c mC qA
abbrev qi1:=s (f rO IM) (f (s nA (m pqH pCD)) Yn)
abbrev Yo:=a tH jC
abbrev qi2:=c Yo Yo
lemma rEO:Aug 1 3 38 0 48 22 0:=matrix_leaf (by decide)
abbrev qi3:=C 9 (A 5 qi0 qi0) (k (h qi1 qi1) (j (a qi2 qi2) (m (a yL yL) (m rEO (a pxG (d yL yL))))))
lemma rEP:Aug 1 3 26 1 50 0 0:=matrix_leaf (by decide)
lemma rEQ:Aug 1 3 26 0 51 9 0:=matrix_leaf (by decide)
abbrev qi4:=c (b rEP rEQ) (a jL jL)
abbrev Yp:=B 1 qi4 qi4
lemma rER:Aug 1 5 52 0 50 42 0:=matrix_leaf (by decide)
abbrev qi5:=a cQ pR
lemma rES:Aug 1 5 26 0 25 21 0:=matrix_leaf (by decide)
abbrev qi6:=b rES (a (n a4 Na) pwY)
abbrev IN:=m Yp (a (d qeK (d Xv Xv)) (d iQ (b iQ (b iQ H7))))
abbrev qi7:=z IN IN
abbrev qi8:=E 39 (E 19 qi3 qi3) (C 20 (C 10 (D 5 (i Yp Yp) (d (r rER (j (e qi5 qi5) p8A)) (a qi6 qi6))) (A 5 IN IN)) (A 10 qi7 qi7))
lemma rET:Aug 1 3 39 0 39 26 0:=matrix_leaf (by decide)
abbrev qi9:=k rET PJ
lemma qjA:Aug 1 3 77 0 77 0 2:=matrix_leaf (by decide)
abbrev IP:=b qjA qjA
abbrev Yq:=e (a eP g7) qgS
lemma rEU:Aug 1 3 38 0 38 0 2:=matrix_leaf (by decide)
abbrev qjB:=h (D 2 rEU (e eP eP)) p04
abbrev IQ:=F 7 IP (F 5 Yq qjB)
abbrev qjC:=C 7 (h (a u1 u1) (g qi9 (d zF (b zF zF)))) IQ
lemma IR:Aug 1 3 19 0 19 0 2:=matrix_leaf (by decide)
abbrev Yr:=d IR Iz
abbrev qjD:=a Yr Yr
abbrev qjE:=c qjD qjD
lemma rEV:Aug 1 6 39 0 78 26 0:=matrix_leaf (by decide)
abbrev Ys:=e iV r1
lemma rEW:Aug 1 6 77 0 154 0 4:=matrix_leaf (by decide)
abbrev qjF:=S 0 hN DU
lemma rEX:Aug 1 2 9 0 8 1 1:=matrix_leaf (by decide)
abbrev qjG:=a fP k2
abbrev qjH:=a nI nT
abbrev qjI:=C 8 (C 7 (F 4 IP (D 2 Yq Yq)) IQ) (z (h qjE (g qi9 (d zF pAA))) (c qjB (d IP IP)))
abbrev qjJ:=C 38 (C 19 (B 10 qjC qjC) (C 14 (D 2 (h qjE (k rEV (v Ys (p Ys Ys)))) (B 2 rEW (o (e qjF (e (S 0 (d rEX pxU) aW) pyE)) (e (a qjG qjG) (e By (a qjH k2)))))) (B 7 IQ IQ))) (B 19 qjI qjI)
abbrev qjK:=E 154 (B 77 qi8 qi8) (B 77 qjJ qjJ)
abbrev qjL:=a k0 w0
abbrev Yt:=a (a qjL Es) (b Q4 Q4)
abbrev qjM:=b Yt (a (a W9 eU) p8F)
abbrev qjN:=a sL zY
lemma rEY:Aug 1 2 13 0 4 11 0:=matrix_leaf (by decide)
abbrev qjO:=l (a qjN qjN) (l (a iP aD) (i qaC (D 2 rEY p43)))
abbrev qjP:=s R7 (m R6 OR)
lemma rEZ:Aug 1 12 26 0 156 0 6:=matrix_leaf (by decide)
abbrev qjQ:=c UI pyY
abbrev qjR:=f oB oD
abbrev qjS:=h xQ qjR
abbrev qjT:=k p4W (h (a Dd Dd) (b qjS E9))
abbrev qjU:=a t5 t5
abbrev qjV:=c qbI qjU
lemma qjW:Aug 1 3 13 0 3 12 0:=matrix_leaf (by decide)
abbrev qjX:=g qjW (n eA Du)
abbrev IT:=D 5 (q qjT qjT) (m (B 1 qjV qjV) (a (d qjL (b Gs Gs)) (d qjX qjX)))
abbrev qjY:=D 11 IT IT
abbrev qjZ:=C 44 (D 22 (B 13 (j qjM qjM) (B 9 (i qjO qjO) (h (h qjP qjP) (k rEZ (h (f Hz Hz) (s Hz qjQ)))))) (A 11 IT IT)) (A 22 qjY qjY)
abbrev qj0:=E 85 qjZ qjZ
abbrev Yu:=a (a eQ iY) IC
abbrev qj1:=e qZ qZ
abbrev qj2:=S 0 qZ wU
abbrev qj3:=i lF Pc
abbrev qj4:=a g7 sE
lemma rE0:Aug 1 6 39 0 84 25 0:=matrix_leaf (by decide)
abbrev Yv:=m qj4 (g qj3 Yu)
abbrev qj5:=j (y (c Yu Yu) (j (e (T 2 uO qj1) (e uO qj2)) (d qj3 qj4))) (j (b rE0 XG) Yv)
abbrev qj6:=y (h qfZ (a (Z 15 3 0 (U (V (U qf0))) (V (U Bz))) (t Bz Bz))) (k Yv Yv)
abbrev qj7:=E 18 (B 9 qj5 qj5) (C 9 qj6 qj6)
abbrev qj8:=E 36 qj7 qj7
abbrev qj9:=E 72 qj8 qj8
lemma qkA:Aug 1 9 15 0 90 5 0:=matrix_leaf (by decide)
lemma qkB:Aug 1 7 15 0 70 5 0:=matrix_leaf (by decide)
abbrev qkC:=c GX (b qkB qkB)
abbrev qkD:=E 5 (c GW (b qkA qkA)) qkC
lemma IU:Aug 1 5 15 0 40 7 0:=matrix_leaf (by decide)
abbrev Yw:=b IU IU
abbrev Yx:=d IU (b Yw Yw)
abbrev IV:=c dW dW
abbrev j1:=c dW IV
abbrev IW:=g Yx (b j1 (n Mr (w rG prN)))
lemma Yy:Aug 1 15 15 0 120 0 7:=matrix_leaf (by decide)
abbrev qkE:=b Yy Yy
abbrev Yz:=g bK (c j1 j1)
abbrev qkF:=b qkC Yz
abbrev j2:=d cO f4
abbrev qkG:=d f4 f4
abbrev qkH:=g cO qkG
lemma rE1:Aug 1 7 13 0 28 9 0:=matrix_leaf (by decide)
abbrev YA:=H 7 cX F8
abbrev qkI:=v Bi pXN
abbrev qkJ:=D 2 qkI qkI
abbrev YB:=c cO cO
abbrev YC:=g bK YB
abbrev YD:=c cO YC
abbrev qkK:=b YD YD
abbrev qkL:=a (r rwK DW) nG
abbrev qkM:=D 5 (b YD qkK) (b (E 5 (g hI (g hI mC)) (z mC qkL)) qkK)
lemma rE2:Aug 1 6 13 0 6 12 0:=matrix_leaf (by decide)
lemma qkN:Aug 1 6 6 0 0 0 6:=matrix_leaf (by decide)
abbrev qkO:=X 0 0 0 qkN (V qkN)
abbrev qkP:=g Bh (g Bh QX)
abbrev qkQ:=c (b We p5I) (b Vy Vy)
abbrev qkR:=d pCO pCO
abbrev qkS:=c qkR qkR
abbrev qkT:=a NC psH
abbrev qkU:=e oF qkT
abbrev qkV:=u vT (g fM fJ)
abbrev qkW:=d qkV qkV
abbrev qkX:=c qkW qkW
abbrev qkY:=A 10 (E 5 qkM qkM) (D 5 (B 2 (a (j (d Wx Wx) (k rE2 (h qkO uH))) (c qkP qkP)) (e qkQ qkQ)) (D 2 (k (a qkS qkS) (c (m Ix (q Ix Q3)) qfC)) (b (o qkU qkU) (a qkX qkX))))
abbrev qkZ:=D 20 (A 25 (b (r qkD qkD) (n IW (b Yy (b qkE qkE)))) (B 15 (E 5 qkF qkF) (B 15 (f Yz Yz) (E 15 (c j2 qkH) (E 8 (B 7 rE1 YA) (x qkJ qkJ)))))) qkY
abbrev IX:=g p0 jT
lemma u5:Aug 1 5 7 0 10 5 0:=matrix_leaf (by decide)
abbrev YE:=b u5 e8
abbrev qk0:=a (E 1 (d IX IX) (w vZ gA)) (f YE YE)
lemma rE3:Aug 1 3 19 0 30 9 0:=matrix_leaf (by decide)
abbrev YF:=c iS iS
abbrev qk1:=j (B 1 qk0 qk0) (d (d (m rE3 (h gW OP)) (b sX O4)) (b YF YF))
abbrev qk2:=g rw8 iT
lemma rE4:Aug 1 4 19 0 44 8 0:=matrix_leaf (by decide)
lemma qC:Aug 1 4 9 0 24 3 0:=matrix_leaf (by decide)
abbrev qk3:=g qC (g qC (n kP C5))
abbrev qk4:=d lB lB
lemma BD:Aug 1 7 9 0 27 0 4:=matrix_leaf (by decide)
abbrev YG:=b BD BD
abbrev YH:=b YG YG
abbrev qk5:=i YH (E 1 pCV pCV)
abbrev qk6:=g bK j1
abbrev qk7:=g bK qk6
lemma IY:Aug 1 5 15 0 45 6 0:=matrix_leaf (by decide)
abbrev u6:=b IY IY
abbrev YI:=d IY (b u6 u6)
abbrev YJ:=g uU (b qk7 (g j2 YI))
abbrev YK:=F 1 QM jO
abbrev BE:=b fW a5
abbrev YL:=d fW BE
abbrev qk8:=u vS gF
abbrev dA:=g bK IV
abbrev BF:=d dA YI
abbrev YM:=r qk1 (E 5 YJ (d (r uU (r uU (H 4 (w YK (g fW YL)) (E 2 qk8 qk8)))) BF))
abbrev qk9:=b f0 (b j1 j1)
abbrev qlA:=c qk9 BF
lemma qlB:Aug 1 6 7 0 14 0 4:=matrix_leaf (by decide)
abbrev qlC:=B 7 qlB (F 7 bT (L 6 Mx (s HJ HJ)))
abbrev qlD:=G 2 prY prY
abbrev IZ:=A 5 bD pBY
abbrev qlE:=c (D 5 dA (r dA IZ)) BF
abbrev qlF:=r qlE qlE
abbrev qlG:=E 110 (C 40 qkZ (A 20 (G 10 (r qk1 (F 4 (b (c qhL (d qk2 qk2)) (g rE4 (a qk3 qk4))) (D 2 qk5 qk5))) YM) (G 10 YM YM))) (C 55 qkZ (D 20 (A 20 (E 15 (b qlA qlA) (d (D 15 (d j2 j2) (A 8 (B 7 qlB qlC) (G 4 qlD qlD))) (d BF BF))) (E 10 qlF qlF)) qkY))
abbrev qlH:=n Xy aG
abbrev qlI:=a dF dF
abbrev qlJ:=e dV (g (a qlH aZ) qlI)
lemma rE5:Aug 1 3 38 0 42 24 0:=matrix_leaf (by decide)
lemma rE6:Aug 1 7 9 0 21 6 0:=matrix_leaf (by decide)
abbrev I0:=b rE6 uF
abbrev qlK:=n (w f8 CV) (f dF dF)
abbrev qlL:=E 2 (f ptS I0) (o qlK qlK)
abbrev qlM:=h aP Om
abbrev qlN:=a Aj (b rxM rxN)
abbrev YN:=c f3 f3
abbrev qlO:=f (c (c qlM fR) qlN) (f YN (c g5 (g dR pYP)))
abbrev I1:=k qlO qlO
abbrev qlP:=B 6 I1 I1
abbrev qlQ:=B 24 (B 12 (x (j (e qlJ qlJ) (m px5 (m rE5 (d (e (i lL oH) pxE) px5)))) (i qlL qlL)) (E 6 I1 I1)) (E 12 qlP qlP)
lemma I2:Aug 1 15 19 0 114 0 9:=matrix_leaf (by decide)
lemma qlR:Aug 1 9 15 0 81 6 0:=matrix_leaf (by decide)
abbrev u7:=g f6 tM
abbrev I3:=g f6 u7
abbrev qlS:=m aB tJ
abbrev YO:=f rA rA
abbrev qlT:=f qlS YO
abbrev qlU:=s (m Ok oU) qlT
abbrev qlV:=A 12 (k I2 (s (b qlR qlR) (j I3 pM))) (E 6 qlU qlU)
lemma qD:Aug 1 3 15 0 18 9 0:=matrix_leaf (by decide)
abbrev YP:=u cF wU
abbrev YQ:=m qD (e (i d3 vS) YP)
abbrev qlW:=b tZ tZ
abbrev qlX:=b oO qlW
abbrev qlY:=b IY u6
abbrev qlZ:=c pA pA
abbrev j3:=h a5 l1
abbrev ql0:=m jY j3
abbrev ql1:=s (f (g iX pxN) qlZ) (c ql0 l3)
abbrev ql2:=m s0 (k z0 QH)
abbrev ql3:=k (g jY l3) ql2
abbrev ql4:=q ql3 ql3
abbrev ql5:=B 24 (B 15 qlV qlV) (A 12 (B 6 (f (j YQ (m qD YQ)) (c qlX qlY)) (k ql1 ql1)) (E 6 ql4 ql4))
lemma I4:Aug 1 9 15 0 27 12 0:=matrix_leaf (by decide)
abbrev I5:=f gY OD
abbrev ql6:=n g4 I5
abbrev ql7:=b Ou pqK
abbrev ql8:=a ql7 ql7
abbrev ql9:=d ql8 ql8
abbrev YR:=f (u cX (t rS rS)) (d ql9 ql9)
lemma BG:Aug 1 7 19 0 38 0 5:=matrix_leaf (by decide)
abbrev I6:=g oS (c Iz Iz)
lemma rE7:Aug 1 7 10 0 7 9 0:=matrix_leaf (by decide)
abbrev I7:=t pr2 jP
abbrev qmA:=b rE7 (u pt6 (w pt6 (t w9 (g rQ Ds))))
abbrev qmB:=n pCQ nG
abbrev YS:=f Dr Dr
abbrev qmC:=a (m dL qmB) YS
abbrev qmD:=c XF XF
abbrev qmE:=b qmD qmD
abbrev qmF:=k (a (f (b I4 (b I4 (b I4 (b I4 ql6)))) YR) (f YR YR)) (m (a (d BG (b BG (b BG (b BG (b BG I6))))) (a qmA qmA)) (b (a qmC (a YS YS)) (d qmE qmE)))
abbrev qmG:=c qe7 u6
lemma u8:Aug 1 9 15 0 54 9 0:=matrix_leaf (by decide)
abbrev I8:=b u8 u8
abbrev qmH:=d (b qmG (b I8 I8)) (b I8 (b u8 (b u8 (b u8 (n Nr Ap)))))
abbrev u9:=a eL c3
abbrev qmI:=a u9 u9
lemma YT:Aug 1 3 15 0 36 3 0:=matrix_leaf (by decide)
abbrev qmJ:=d YT (b YT YT)
lemma rE8:Aug 1 5 30 0 60 18 0:=matrix_leaf (by decide)
abbrev qmK:=a dA dA
abbrev qmL:=b rE8 qmK
abbrev qmM:=g f6 (g f6 I3)
abbrev qmN:=O 3 QF O8
abbrev qmO:=d (k (g f6 qmM) (a qmN U5)) (d qlX (b dA dA))
abbrev qmP:=D 9 (h qmH qmH) (D 6 (d (k (c qmI qmI) (q (a qmJ qmJ) (S 0 (i FF Tm) zR))) (d qmL qmL)) (h qmO qmO))
lemma qmQ:Aug 1 6 15 0 42 8 0:=matrix_leaf (by decide)
abbrev YU:=b qmQ qmQ
abbrev qmR:=b YU YU
abbrev qmS:=n mE pL
lemma rE9:Aug 1 6 16 0 48 8 0:=matrix_leaf (by decide)
abbrev qmT:=b H5 rE9
lemma rFA:Aug 1 6 8 0 18 5 0:=matrix_leaf (by decide)
abbrev qmU:=h rV (k rFA TE)
abbrev I9:=b x2 (b x2 x2)
abbrev qmV:=k gX (X 3 0 3 gX (V sT))
lemma qmW:Aug 1 6 10 0 12 8 0:=matrix_leaf (by decide)
abbrev qmX:=a (w vW rA) YO
abbrev qmY:=p qmX qmX
abbrev qmZ:=C 9 (D 6 (a qmR qmR) (B 6 (a qmS qmT) (h qmU qmU))) (A 4 (s (B 2 (f I9 I9) (E 1 pyZ pyZ)) (d (H 3 mQ qmV) (b qmW (g x1 F0)))) (D 2 qmY qmY))
lemma YV:Aug 1 5 30 0 45 21 0:=matrix_leaf (by decide)
abbrev qm0:=g Uq (a tK tK)
lemma YW:Aug 1 3 30 0 57 11 0:=matrix_leaf (by decide)
abbrev YX:=a iE pC
abbrev qm1:=g (d YW (b YW YW)) (a YX Vf)
abbrev qm2:=b qm1 qm1
lemma qm3:Aug 1 2 12 0 20 2 0:=matrix_leaf (by decide)
abbrev YY:=a iX (d qm3 qm3)
abbrev qm4:=d YY bM
abbrev BH:=g bM FY
abbrev qm5:=c pEG pEG
lemma YZ:Aug 1 21 30 0 231 19 0:=matrix_leaf (by decide)
abbrev qm6:=b YZ YZ
abbrev Ja:=b tZ qlW
abbrev qm7:=f (s (c iY iY) (j iY GF)) (c Ja Ja)
abbrev Y0:=h (b I2 (b I2 I2)) qm7
abbrev qm8:=a c8 DG
abbrev qm9:=b oO Ja
abbrev qnA:=H 3 b6 oB
abbrev qnB:=h gS qnA
lemma qnC:Aug 1 7 10 0 40 0 3:=matrix_leaf (by decide)
abbrev qnD:=b qnC qnC
abbrev qnE:=c bQ (c bQ cA)
abbrev qnF:=g c0 (f zH zH)
abbrev qnG:=B 9 (k Y0 Y0) (B 6 Y0 (h (s (g qm8 (g qm8 qm9)) (c (d qnB qdC) qm9)) (l (a (u (H 1 kJ C3) (X 7 0 0 AV (V AV))) (b qnD qnD)) (B 2 (a qnE qnE) (e qnF qnF)))))
abbrev qnH:=a dV (f pP pP)
abbrev qnI:=i g4 (E 1 pvX pvX)
abbrev Jb:=c dS dS
abbrev vA:=d g0 lL
abbrev Jc:=d jD vA
abbrev Y1:=d Jc Jc
abbrev Y2:=f (n vZ e1) Ar
abbrev qnJ:=b k2 k2
lemma qnK:Aug 1 2 6 0 10 1 0:=matrix_leaf (by decide)
abbrev qnL:=d qnK qnK
abbrev qE:=a qnL iX
lemma rFB:Aug 1 4 15 0 13 12 0:=matrix_leaf (by decide)
abbrev qnM:=a g6 xS
lemma rFC:Aug 1 10 15 0 50 10 0:=matrix_leaf (by decide)
abbrev Y3:=f Qr E8
abbrev qnN:=r rFC (E 5 (b puZ puZ) Y3)
lemma BI:Aug 1 9 15 0 45 10 0:=matrix_leaf (by decide)
abbrev mT:=b BI (b BI BI)
abbrev Y4:=g mO mT
abbrev qnO:=b qnN Y4
lemma qnP:Aug 1 2 15 0 18 6 0:=matrix_leaf (by decide)
abbrev qnQ:=d qnP qnP
abbrev vB:=a qnQ jY
lemma rFD:Aug 1 2 30 0 18 21 0:=matrix_leaf (by decide)
abbrev qF:=i bF pzX
abbrev Jd:=e bG tO
abbrev Je:=e qF Jd
abbrev qnR:=m rFD Je
abbrev qnS:=m (c vB vB) (d qnR (a I3 I3))
abbrev Jf:=S 0 EO fL
abbrev Jg:=e aT Jf
abbrev qnT:=a (f xN kL) lV
abbrev Y5:=F 1 lN l2
abbrev qnU:=g Uq qmK
lemma Y6:Aug 1 3 39 0 75 14 0:=matrix_leaf (by decide)
abbrev qnV:=a oU qlI
abbrev Jh:=d oV oV
abbrev Y7:=c s8 Jh
abbrev Y8:=g l0 UN
lemma qnW:Aug 1 3 20 0 21 13 0:=matrix_leaf (by decide)
lemma BJ:Aug 1 4 15 0 36 6 0:=matrix_leaf (by decide)
lemma qnX:Aug 1 10 15 0 60 9 0:=matrix_leaf (by decide)
abbrev qnY:=b qnX qnX
lemma qnZ:Aug 1 5 15 0 15 0 4:=matrix_leaf (by decide)
lemma Ji:Aug 1 5 15 0 15 12 0:=matrix_leaf (by decide)
lemma qn0:Aug 1 12 15 0 72 9 0:=matrix_leaf (by decide)
abbrev qn1:=b qn0 qn0
abbrev qn2:=B 9 (y (m (d Y6 (b Y6 Y6)) (h (d g7 g7) qnV)) (h (h Y7 (f UP Y8)) (c qnV (g qnW (d qnW pAB))))) (a (f (F 9 BJ (F 9 BJ (L 3 (q f2 f2) (m lA (H 2 Dc (E 1 Dc Dc)))))) (b qnY qnY)) (f (g BJ (g BJ (g BJ (b qnZ (b Ji (b Ji Ji)))))) (b qn1 qn1)))
lemma rFE:Aug 1 7 18 0 42 12 0:=matrix_leaf (by decide)
abbrev qn3:=c cE fP
abbrev qn4:=B 1 qn3 qn3
abbrev qn5:=D 2 qn4 qn4
abbrev qn6:=C 8 (b (B 7 rFE (A 7 uA (H 7 eJ F8))) (a I0 I0)) (A 4 qn5 qn5)
lemma Jj:Aug 1 3 30 0 30 20 0:=matrix_leaf (by decide)
abbrev qn7:=g cO j2
abbrev Y9:=a qn7 qn7
abbrev qG:=g bK qk7
abbrev qn8:=a qG qG
lemma qn9:Aug 1 2 15 0 20 5 0:=matrix_leaf (by decide)
abbrev qoA:=d qn9 qn9
abbrev j4:=a qoA qE
abbrev qoB:=h Ht GU
abbrev qoC:=i qoB (o hJ hJ)
abbrev qoD:=o jO jO
abbrev Za:=f kU kU
lemma BK:Aug 1 9 15 0 45 0 6:=matrix_leaf (by decide)
abbrev qoE:=d (b mT mT) (b mT (b BI (b BK qG)))
abbrev qoF:=t qoE qoE
abbrev qoG:=d (B 30 (E 15 qn6 qn6) (B 15 (c (F 15 z2 (A 9 (c (i (H 4 cU (G 2 prG prG)) pCB) (d Fx Fx)) (H 9 MY (F 9 lK (F 9 lK (F 9 lK Fh)))))) (g (b Jj Jj) Y9)) (B 15 (c qn8 qn8) (C 10 (F 5 j4 qoC) (A 5 (f (s qoD uH) Za) (E 5 Ec Y3)))))) (f qoF qoF)
lemma rFF:Aug 1 18 30 0 180 0 12:=matrix_leaf (by decide)
abbrev qoH:=S 0 aR fL
abbrev hS:=d Qm l5
abbrev qoI:=a qoH hS
abbrev BL:=a dW qnQ
abbrev Jk:=W 0 qoI BL
abbrev qoJ:=a jO aO
abbrev qoK:=o qoJ qoJ
abbrev qoL:=e qoK (a Gq gG)
abbrev Zb:=a mT mT
abbrev qoM:=H 3 bZ x0
abbrev qoN:=h rJ qoM
abbrev qH:=b u8 I8
abbrev qoO:=f (c qoN Ja) qH
abbrev qoP:=b qG qG
abbrev qoQ:=b qoO (f qoP qoP)
abbrev qoR:=b (b qoO (f mT mT)) (f YJ YJ)
lemma BM:Aug 1 3 30 0 60 10 0:=matrix_leaf (by decide)
abbrev Jl:=a f4 f4
lemma rFG:Aug 1 4 30 0 40 20 0:=matrix_leaf (by decide)
abbrev Jm:=a l6 bL
abbrev Zc:=p Jm Jm
abbrev qoS:=D 2 (g BM Jl) (B 2 rFG Zc)
lemma rFH:Aug 1 10 30 0 100 20 0:=matrix_leaf (by decide)
abbrev Jn:=a E6 n4
abbrev qoT:=j (S 0 uO uO) Jn
abbrev mU:=c aF aF
abbrev Zd:=b pQ4 GY
abbrev qoU:=d Zd Zd
abbrev qoV:=m qoU (h (a rB rB) (h rB (q N1 oW)))
abbrev qoW:=a wY uC
abbrev qoX:=d fU fU
lemma Ze:Aug 1 6 15 0 36 9 0:=matrix_leaf (by decide)
abbrev Zf:=m jY QH
abbrev qoY:=b BD rY
abbrev Zg:=d lT s8
abbrev qoZ:=a jZ jZ
lemma rFI:Aug 1 7 18 0 18 0 6:=matrix_leaf (by decide)
abbrev qo0:=b (k Sd pJM) (b Sd Gp)
abbrev qo1:=D 6 (k (f Gp Gp) (j (b qoZ qoZ) (k rFI (j (a vA vA) (h lR O5))))) (s qo0 qo0)
lemma qo2:Aug 1 3 30 0 45 15 0:=matrix_leaf (by decide)
lemma rFJ:Aug 1 4 30 0 30 0 3:=matrix_leaf (by decide)
abbrev Zh:=c j4 j4
abbrev Zi:=c Jl Jl
abbrev qo3:=b (g (b qo2 qo2) (b rFJ Zh)) Zi
abbrev qo4:=m f6 pM
abbrev Zj:=i qo4 (i M8 (c (e b8 b8) gG))
abbrev qo5:=F 15 qo3 (B 10 Zj (r Zj Zj))
abbrev eV:=b f0 j1
abbrev qo6:=c eV (g hK qkG)
abbrev qo7:=a qo6 qo6
abbrev Zk:=c qo5 (b qo7 qo7)
abbrev qo8:=A 30 (E 15 (C 15 (g qo3 (b Y9 Y9)) qo5) Zk) (E 15 Zk Zk)
lemma rFK:Aug 1 7 104 0 343 55 0:=matrix_leaf (by decide)
lemma qo9:Aug 1 4 26 0 52 0 2:=matrix_leaf (by decide)
abbrev Zl:=c sJ (b qo9 qo9)
lemma rFL:Aug 1 8 104 0 392 55 0:=matrix_leaf (by decide)
lemma qpA:Aug 1 8 26 0 104 0 4:=matrix_leaf (by decide)
abbrev qpB:=n (E 1 wX wX) (c gH gH)
abbrev qpC:=A 4 (b qpA qpA) (i qpB qpB)
abbrev qpD:=C 8 (B 7 rFK (a (a (A 7 n7 YA) Zl) (a Zl Zl))) (B 8 rFL (A 4 qpC qpC))
lemma qpE:Aug 1 3 26 0 9 23 0:=matrix_leaf (by decide)
abbrev qpF:=a t5 c1
abbrev qpG:=b qpE qpF
abbrev qpH:=a (k Q4 (c Iv p61)) (d qpG qpG)
abbrev Zm:=m iI lG
abbrev qpI:=a (s pu8 Zm) (f Qh (g bU tB))
abbrev Jo:=a qU psQ
abbrev qpJ:=a Jo Jo
lemma rFM:Aug 1 3 52 0 24 44 0:=matrix_leaf (by decide)
abbrev qpK:=u hW aN
abbrev Zn:=a qpK c1
abbrev Zo:=a a5 a5
abbrev Zp:=a D7 Zo
abbrev qpL:=a (a wT wT) (u dK (n (b MJ pr3) (g rC eM)))
lemma rFN:Aug 1 8 26 0 104 13 0:=matrix_leaf (by decide)
abbrev qpM:=B 2 rFN (o Io Io)
abbrev qpN:=x (g (a Zn Zp) (a qpL qpL)) (i qpM qpM)
lemma rFO:Aug 1 6 21 0 21 0 5:=matrix_leaf (by decide)
abbrev vC:=g E3 E4
abbrev qpO:=g E3 (g E3 (g E3 vC))
abbrev Zq:=b t7 t7
abbrev qpP:=j (b rFO qpO) (j (d t7 Zq) (d Fa FY))
abbrev qpQ:=k qpP qpP
lemma qpR:Aug 1 6 42 0 84 0 4:=matrix_leaf (by decide)
lemma qpS:Aug 1 3 42 0 72 18 0:=matrix_leaf (by decide)
abbrev qpT:=d t7 vC
abbrev qpU:=a qpT qpT
abbrev Zr:=c qpU qpU
lemma Jp:Aug 1 6 21 0 42 0 4:=matrix_leaf (by decide)
abbrev qpV:=d Zq Zq
abbrev qpW:=d (k Jp (m pAN pAP)) (d qpV qpV)
abbrev qpX:=h qpW qpW
abbrev qpY:=y (d (k qpR (c (e (i bR zO) (a Ow bW)) (b qpS qpS))) Zr) qpX
abbrev qpZ:=C 9 (A 6 qpQ qpQ) qpY
lemma qp0:Aug 1 5 21 0 0 0 5:=matrix_leaf (by decide)
lemma rFP:Aug 1 5 21 0 0 21 0:=matrix_leaf (by decide)
abbrev Zs:=b qp0 rFP
abbrev qp1:=g Fa (b qp0 Zs)
abbrev qp2:=y Zr (h qp1 qp1)
abbrev qp3:=B 6 qp2 qp2
abbrev Zt:=e sI pEF
abbrev Zu:=A 42 (E 21 qpZ qpZ) (E 21 (C 9 qp3 (y (d (k qpR (m (a (a bQ t8) bM) (e (p Aa Aa) Zt))) Zr) qpX)) (C 9 qp3 qpY))
lemma rFQ:Aug 1 3 104 0 147 55 0:=matrix_leaf (by decide)
abbrev qp4:=s iA kX
abbrev qp5:=h (a rP rP) (h rP qp4)
abbrev qp6:=a QX (a kK rW)
abbrev qp7:=b qjW tT
abbrev Zv:=a (a (k qpE V9) qp6) (a qp6 (a qp7 qp7))
abbrev qp8:=c jM jM
lemma rFR:Aug 1 2 26 0 18 17 0:=matrix_leaf (by decide)
abbrev Zw:=a pvS (w eZ (b aV aV))
abbrev qp9:=k (l (a qp8 qp8) (l QW (v rFR p8W))) (o (i (g Bf (g Bf Zw)) (p VZ VZ)) (g (e Ad (a Hs yH)) (a Zw Zw)))
abbrev qqA:=A 5 qp9 qp9
abbrev qqB:=a IA Rd
lemma rFS:Aug 1 3 21 0 24 13 0:=matrix_leaf (by decide)
abbrev qqC:=j (c qqB qqB) (m (d rFS (a dS aN)) (d (h oG pAS) (g ryB (a bQ iO))))
abbrev qqD:=f xJ (f jC pAX)
abbrev qqE:=g xW (c mD mD)
abbrev qqF:=s (k qqC qqC) (s (b qqD qqD) (f (d PS (d mD mD)) (b qqE qqE)))
abbrev qqG:=A 9 qqF qqF
abbrev Zx:=a (a cQ g5) Q5
abbrev qqH:=o Zx Zx
abbrev qqI:=e AQ AQ
abbrev Zy:=a (a bD yJ) pwY
abbrev Zz:=F 1 Hk pD3
abbrev qqJ:=e lA Zz
abbrev ZA:=e (e qqJ qqJ) (a Io (a oF EJ))
abbrev qqK:=q ZA ZA
lemma rFT:Aug 1 2 52 0 52 0 1:=matrix_leaf (by decide)
lemma rFU:Aug 1 2 52 0 52 26 0:=matrix_leaf (by decide)
abbrev ZB:=a (a qb8 yD) (d rFT rFU)
lemma rFV:Aug 1 6 104 0 294 55 0:=matrix_leaf (by decide)
abbrev ZC:=B 6 rFV (h Yt Yt)
lemma rFW:Aug 1 2 104 0 98 55 0:=matrix_leaf (by decide)
abbrev ZD:=a f3 f3
abbrev qqL:=a (a pY0 f3) ZD
abbrev qqM:=v rFW (e qqL qqL)
abbrev qqN:=a jV g5
abbrev ZE:=a qqN (d OE OE)
lemma rFX:Aug 1 4 26 0 0 26 0:=matrix_leaf (by decide)
lemma rFY:Aug 1 4 26 0 0 0 4:=matrix_leaf (by decide)
abbrev qqO:=l ZE (i (b rFX rFY) (i Q1 (o jV jV)))
lemma rFZ:Aug 1 7 12 0 0 0 7:=matrix_leaf (by decide)
lemma rF0:Aug 1 7 12 0 0 12 0:=matrix_leaf (by decide)
abbrev ZF:=a uF (b rFZ rF0)
abbrev qqP:=j zI pAP
abbrev qqQ:=s (c (e Qe (E 1 (f m4 m4) (c UU fH))) ZF) (c qqP ZF)
abbrev qqR:=c (o P7 P7) ZF
abbrev ZG:=c zI zI
abbrev qqS:=A 7 (B 4 qqQ qqQ) (s (B 2 qqR qqR) (j (b pEK pEK) (g (q vC Fa) (b ZG ZG))))
abbrev rF1:=E 775 (E 370 (B 205 qlG qlG) (D 166 (A 114 (D 45 qlQ qlQ) (B 6 (C 54 ql5 ql5) (j qmF qmF))) (A 106 (B 30 (E 15 qmP qmP) (b (E 15 qmZ qmZ) (f (g (d (b YV (b YV YV)) (b qm0 qm0)) (d qm2 qm2)) (b (f (c qm4 (c BH BH)) (c qm5 qm5)) (b YZ (b qm6 qm6)))))) (B 76 (C 15 qnG qnG) (B 36 (E 21 (E 9 (y (D 4 qnH (B 2 qnI qnI)) (h (d (b sV Jb) Y1) (B 2 Y2 (D 2 qnJ (p Ex Ex))))) (E 5 (B 4 (c Br (b FP (c qE (c qE qE)))) (j (B 1 rFB pZW) (m sZ qnM))) qnO)) (y (F 12 qnS (D 9 (v Jg (p Jg Jg)) (A 4 (h (w (E 1 cT cT) nL) pT6) (B 2 qnT qnT)))) (m qnS (b (m vB (i (e cZ Y5) (e Y5 Y5))) (b qnU qnU))))) (C 18 qn2 qn2)))))) (C 420 (D 175 (A 105 (E 15 qoG (D 6 (B 6 (b (k rFF (j (c Jk Jk) (j Jk (j qoI qoL)))) (c Zb Zb)) (s qoQ qoQ)) (s qoR qoR))) (E 45 qoG (D 18 (B 18 (z (D 2 qoS qoS) (b (r rFH (j Zc (v Jm Zc))) (g BM Zb))) (E 9 (F 6 (b qoT (g mU (a pyS pyS))) (q qoV qoV)) (B 6 (f (j (d qoW qoW) (m qD (m qD (q qD Uo)))) (c qoX qlY)) (s (m YX (k Ze (k Ze Zf))) (s (b BD qoY) (c uW Zg)))))) (E 9 qo1 qo1)))) (B 115 qo8 (B 55 qo8 (C 25 (B 15 qpD qpD) (B 10 (C 9 (h qpH qpH) (h (h qpI qpI) (j (a qpJ qpJ) (m rFM (d (e p79 (a l7 c1)) (a QW QW)))))) (A 5 qpN qpN)))))) (B 259 (B 77 Zu (C 36 (C 20 (B 9 (C 9 (q rFQ (a (a Q3 sJ) (a (a x5 aD) pzE))) (h (h qp5 qp5) (a (a (h sM Ov) (n nZ xK)) (g sJ (d sJ sJ))))) (y Zv (j Zv Zv))) (A 10 qqA qqA)) (A 18 qqG qqG))) (B 175 Zu (B 84 (C 45 (C 21 (B 15 (A 5 (j qqH (l Zx qqH)) (c (j (e Aq Aq) (e qqI (a pN c1))) (a Zy Zy))) (C 9 qqK (F 6 ZA qqK))) (F 12 (B 6 (v ZB (p ZB ZB)) ZC) (D 6 ZC ZC))) (B 30 (C 11 (l qqM qqM) (y (j (e ZE ZE) (e (i QV qqI) (a (a AQ c1) QV))) (h qqO qqO))) (A 15 qqS qqS))) Zu))))
lemma rSG:Aug 54 104 155 2799 0 0 0:=B 1555 (E 628 (B 308 qjK qjK) (B 288 (E 170 qj0 qj0) (B 144 qj9 qj9))) rF1
lemma rF2:Aug 1 12 13 0 60 8 0:=matrix_leaf (by decide)
abbrev qqT:=c Wl (b VN VN)
abbrev qqU:=a nX iD
abbrev ZH:=c BE BE
abbrev qqV:=H 3 (B 2 rF2 (o qqT qqT)) (j (c qqU qqU) (H 3 ZH (g Xf w4)))
abbrev qqW:=j iL UI
abbrev Jq:=e nN z4
abbrev qqX:=e bS pN
lemma rF3:Aug 1 14 100 0 924 34 0:=matrix_leaf (by decide)
lemma qqY:Aug 1 2 50 0 90 5 0:=matrix_leaf (by decide)
abbrev qqZ:=d qqY qqY
lemma qq0:Aug 1 2 25 0 46 2 0:=matrix_leaf (by decide)
lemma rF4:Aug 1 2 50 0 10 45 0:=matrix_leaf (by decide)
abbrev qq1:=a NC cW
abbrev qq2:=e (d (a (e fJ jS) A3) qqZ) (a (a (a A1 dN) W7) (d oQ A3))
abbrev BN:=C 7 (A 10 (A 5 qqV qqV) (z (e (e (k OQ qqW) (n (g FC wL) tW)) (e (a FD FD) (g Jq Q0))) (F 5 (d Vs (a xY sJ)) (i (h (d bS bS) pY4) (p qqX qqX))))) (B 7 rF3 (x (m (a qqZ (a oQ (d qq0 qq0))) (e (v rF4 (e HB HB)) (e (a xU xU) (a qq1 EJ)))) (l qq2 qq2)))
abbrev ZI:=B 27 BN BN
lemma rF5:Aug 1 6 100 0 375 38 0:=matrix_leaf (by decide)
abbrev BO:=e aN l7
lemma qq3:Aug 1 3 100 0 261 13 0:=matrix_leaf (by decide)
lemma rF6:Aug 1 7 100 0 322 54 0:=matrix_leaf (by decide)
abbrev ZJ:=a gR pFY
lemma rF7:Aug 1 3 25 0 18 19 0:=matrix_leaf (by decide)
lemma rF8:Aug 1 4 25 0 44 14 0:=matrix_leaf (by decide)
abbrev qq4:=v (b rF7 TZ) (B 2 rF8 (i Ed pYG))
abbrev qq5:=c mK mK
abbrev qq6:=h (l qq4 qq4) (s qq5 p90)
lemma qq7:Aug 1 14 50 0 350 25 0:=matrix_leaf (by decide)
abbrev ZK:=a A8 A3
abbrev ZL:=a pVY oQ
abbrev qq8:=p ZK ZK
abbrev ZM:=g hP (g hP Hc)
lemma qq9:Aug 1 14 25 0 175 0 7:=matrix_leaf (by decide)
abbrev qrA:=b (z ZM (F 5 hP (j UV (h D7 AO)))) (b qq9 qq9)
abbrev Jr:=A 5 qrA qrA
abbrev qrB:=B 10 (r qq7 (x (g ZK (d ZL ZL)) (l qq8 qq8))) Jr
abbrev qrC:=g Wd (a (a kK kK) QX)
abbrev qrD:=a pS A3
lemma qrE:Aug 1 3 25 0 50 0 1:=matrix_leaf (by decide)
lemma rF9:Aug 1 2 100 0 100 50 0:=matrix_leaf (by decide)
lemma rGA:Aug 1 3 50 0 0 0 3:=matrix_leaf (by decide)
lemma rGB:Aug 1 3 50 0 0 50 0:=matrix_leaf (by decide)
abbrev qrF:=m rF9 (a (a (a pwJ c1) pwQ) (b rGA rGB))
abbrev qrG:=k qrF qrF
lemma qrH:Aug 1 7 50 0 259 13 0:=matrix_leaf (by decide)
lemma rGC:Aug 1 14 50 0 350 0 7:=matrix_leaf (by decide)
abbrev qrI:=b (c (x (e (i iP p3) (e bS qpK)) (i HZ HZ)) (b qrH qrH)) (b rGC qq7)
abbrev qrJ:=D 35 (A 15 qrB qrB) (B 14 (C 12 (A 4 (d (i p0F (p BO BO)) (a qrC qrC)) (B 4 (g ZL (d qrD qrD)) (j (a (e pvV (F 1 Bi cQ)) (b qrE qrE)) (a p0J (a cP aD))))) (D 6 qrG qrG)) (A 7 qrI qrI))
lemma ZN:Aug 1 3 50 0 33 39 0:=matrix_leaf (by decide)
abbrev qrK:=a pvF c1
abbrev qrL:=m (b ZN ZN) (m ZN (d HI (a TZ qrK)))
abbrev qrM:=D 20 (B 10 (j qrL qrL) Jr) (B 10 Jr Jr)
abbrev qrN:=D 36 qrM qrM
lemma Js:Aug 1 13 25 0 150 0 7:=matrix_leaf (by decide)
abbrev qrO:=u Ml (t b1 b1)
abbrev Jt:=d qrO qrO
abbrev qrP:=f Jt Jt
lemma rGD:Aug 1 7 13 0 39 0 4:=matrix_leaf (by decide)
abbrev qrQ:=B 2 (g oQ (a pwR oL)) (a (n FQ M8) pZ6)
abbrev ZO:=B 4 (E 1 (f qrP qrP) (f (c (a cV dL) Be) (b rGD Xt))) (l qrQ qrQ)
abbrev qrR:=E 5 (r (b Js (b Js Js)) (r Js (l pYU (l (a (a pq9 pq9) (a b5 dT)) (i Gt (i gF (L 2 d7 (B 2 DZ (B 1 Eb Eb))))))))) ZO
abbrev qrS:=A 5 ZO ZO
lemma qrT:Aug 1 6 12 0 60 0 1:=matrix_leaf (by decide)
abbrev qrU:=b qrT qrT
abbrev qrV:=e (b qrU qrU) (e pEA (w DM MU))
lemma rGE:Aug 1 7 50 0 150 0 4:=matrix_leaf (by decide)
lemma qrW:Aug 1 3 25 0 15 20 0:=matrix_leaf (by decide)
abbrev qrX:=d qrW (b qrW qrK)
abbrev qrY:=c IX IX
lemma qrZ:Aug 1 7 13 0 65 0 2:=matrix_leaf (by decide)
lemma qr0:Aug 1 7 12 0 48 0 3:=matrix_leaf (by decide)
abbrev BP:=c i3 i3
abbrev qr1:=e (f NA NA) (c pVH BP)
abbrev qr2:=i (l (a (f qrY qrY) (b qrZ qrZ)) (i (b qr0 qr0) p6D)) (o qr1 qr1)
lemma rGF:Aug 1 2 50 0 50 0 1:=matrix_leaf (by decide)
lemma rGG:Aug 1 2 50 0 50 25 0:=matrix_leaf (by decide)
abbrev qr3:=g hQ (g hQ (d (d rGF rGG) hQ))
lemma qr4:Aug 1 3 28 0 48 12 0:=matrix_leaf (by decide)
lemma qr5:Aug 1 6 28 0 96 12 0:=matrix_leaf (by decide)
abbrev qr6:=a (c dM Nz) Bj
lemma qr7:Aug 1 8 28 0 128 12 0:=matrix_leaf (by decide)
lemma qr8:Aug 1 25 28 0 400 12 0:=matrix_leaf (by decide)
abbrev ZP:=E 15 (C 8 (z (e qrV qrV) (r rGE (g (e (T 1 Xg Jq) (e (a nN nN) Sg)) (a qrX qrX)))) (B 4 qr2 qr2)) (r (z (c (i pUJ (v (a cD i3) U8)) qr3) (c pVV qr3)) (f (l (c (c (a Xn o6) (b qr4 qr4)) (b qr5 qr5)) (c (e qr6 qr6) (b qr7 qr7))) (b qr8 qr8)))
abbrev Ju:=B 30 ZP ZP
abbrev ZQ:=B 60 (E 20 (E 10 qrR qrR) (C 10 qrS qrS)) Ju
abbrev ZR:=B 60 Ju Ju
abbrev ZS:=w Oe nL
lemma qr9:Aug 1 6 27 0 72 15 0:=matrix_leaf (by decide)
abbrev qsA:=b qr9 qr9
abbrev qsB:=d (A 6 (a (O 3 kL PQ) (w q6 nL)) (h ZS ZS)) (b qsA qsA)
lemma qsC:Aug 1 2 27 0 18 18 0:=matrix_leaf (by decide)
lemma BQ:Aug 1 3 27 0 27 18 0:=matrix_leaf (by decide)
lemma ZT:Aug 1 3 27 0 27 0 2:=matrix_leaf (by decide)
abbrev qsD:=b BQ ZT
abbrev Jv:=g qsC qsD
lemma qsE:Aug 1 9 27 0 135 12 0:=matrix_leaf (by decide)
abbrev Jw:=c IV IV
abbrev qsF:=g bK Jw
lemma vD:Aug 1 2 27 0 12 21 0:=matrix_leaf (by decide)
abbrev qsG:=m vD (m vD (i Gr (p mA mA)))
abbrev qsH:=j qsG (m vD qsG)
abbrev BR:=a c8 c8
lemma qsI:Aug 1 8 27 0 128 11 0:=matrix_leaf (by decide)
abbrev qsJ:=c (a H0 BR) (b qsI qsI)
lemma qsK:Aug 1 6 27 0 120 7 0:=matrix_leaf (by decide)
abbrev qsL:=o lM lM
abbrev qsM:=j aS (e qsL pD4)
lemma ZU:Aug 1 3 13 0 30 3 0:=matrix_leaf (by decide)
abbrev qsN:=d ZU (b ZU ZU)
abbrev ZV:=d qsN qsN
abbrev qsO:=a (g sN Ad) dA
abbrev ZW:=a f2 a5
abbrev Jx:=h c1 ZW
abbrev qsP:=j qsO (c Jx qsO)
abbrev ZX:=a pDT a2
abbrev ZY:=b hK cO
abbrev qsQ:=g ZX (S 0 (a prB prB) ZY)
lemma rGH:Aug 1 6 27 0 54 18 0:=matrix_leaf (by decide)
lemma rGI:Aug 1 6 27 0 54 0 4:=matrix_leaf (by decide)
lemma Jy:Aug 1 3 27 0 18 21 0:=matrix_leaf (by decide)
abbrev Jz:=L 3 iG O6
abbrev qsR:=B 30 (C 12 (D 9 qsB qsB) (B 12 (g Jv (g Jv (b qsE (b qsE (a (g sN (f P3 P3)) qsF))))) (B 6 qsH qsH))) (C 21 (B 9 (b qsJ qsJ) (k (y (b qsK qsK) (h pUK qsM)) (h (c (g Ha (n vX rO)) ZV) (k Ho (s (f prM prH) qjQ))))) (B 15 (k qsP qsP) (C 9 (q qsQ qsQ) (B 9 (g qsC (b rGH rGI)) (F 9 Jy (F 9 Jy (A 6 (h Dp Jz) (h Jz Jz))))))))
abbrev qsS:=e Q8 (g oI fA)
abbrev qsT:=t mQ mQ
abbrev qsU:=e mQ (w kC (Z 12 0 0 (V (U cJ)) (U (V (U cJ)))))
lemma qsV:Aug 1 3 14 0 30 4 0:=matrix_leaf (by decide)
abbrev qsW:=b mR mR
abbrev ZZ:=f F3 a3
abbrev qsX:=n ZZ G8
lemma qsY:Aug 1 5 25 0 85 8 0:=matrix_leaf (by decide)
abbrev qsZ:=c A8 (b qsY qsY)
abbrev qs0:=E 5 (l (i (n (d pEW Mv) pEA) (B 1 qsS qsS)) (i (f qsT qsT) (p qsU qsU))) (B 2 (E 2 (c (c Bm (b qsV qsV)) qsW) (E 1 qsX qsX)) (o qsZ qsZ))
lemma rGJ:Aug 1 4 13 0 16 9 0:=matrix_leaf (by decide)
abbrev qs1:=d hP hP
lemma qs2:Aug 1 14 25 0 196 11 0:=matrix_leaf (by decide)
lemma qs3:Aug 1 7 12 0 60 0 2:=matrix_leaf (by decide)
abbrev qs4:=e (b qs3 qs3) Bk
lemma rGK:Aug 1 5 25 0 100 0 1:=matrix_leaf (by decide)
lemma rGL:Aug 1 5 25 0 100 5 0:=matrix_leaf (by decide)
abbrev qs5:=a Rk (n kT Ak)
abbrev Z0:=H 1 psY (w (a gB d6) Mr)
abbrev qs6:=k fW f2
lemma qs7:Aug 1 4 12 0 36 3 0:=matrix_leaf (by decide)
lemma Z1:Aug 1 4 12 0 36 0 1:=matrix_leaf (by decide)
abbrev qs8:=b qs7 (b Z1 Z1)
abbrev qs9:=b fW fW
abbrev qtA:=g YK (d qs9 qs9)
abbrev qtB:=B 20 (r qs0 (E 2 (c (d (i (a Dy rJ) (B 2 rGJ pJV)) (d qs1 qs1)) (b ZM ZM)) (B 2 (b qs2 qs2) (o qs4 qs4)))) (B 10 qs0 (B 10 (f (c (b rGK rGL) (g oQ (g oQ (g oQ pxA)))) (c qs5 qs5)) (E 5 (s (o Z0 Z0) (f (H 3 (f nX eF) (f qs6 (d Ij Ij))) W3)) (z (a (u rW (X 42 0 0 (V Ib) Ws)) (u rW (g (a kF (a ps0 ps0)) qs8))) (h (E 1 qtA qtA) (n Xu (g MZ rR)))))))
lemma JA:Aug 1 3 27 0 36 15 0:=matrix_leaf (by decide)
abbrev qtC:=a Fb cO
abbrev qtD:=d JA qtC
lemma rGM:Aug 1 6 28 0 60 18 0:=matrix_leaf (by decide)
abbrev Z2:=S 0 VF aT
lemma rGN:Aug 1 3 14 1 26 0 0:=matrix_leaf (by decide)
abbrev qtE:=b rGN WN
abbrev qtF:=e qtC (a qtE jU)
abbrev qtG:=p qtF qtF
abbrev Z3:=l qtG qtG
abbrev JB:=C 8 (x (h (c (b BQ qsD) qtD) (k rGM (l Z2 (o Z2 Z2)))) Z3) (x Z3 Z3)
lemma qtH:Aug 1 7 30 0 90 0 4:=matrix_leaf (by decide)
lemma qtI:Aug 1 14 30 0 150 0 9:=matrix_leaf (by decide)
lemma qtJ:Aug 1 28 30 0 300 0 18:=matrix_leaf (by decide)
abbrev qtK:=f (c (c pXH (b qtH qtH)) (b qtI qtI)) (b qtJ qtJ)
abbrev qtL:=B 15 JB JB
abbrev qtM:=B 30 qtK qtL
abbrev qtN:=B 30 qtL qtM
lemma qtO:Aug 1 7 27 0 70 17 0:=matrix_leaf (by decide)
lemma rGO:Aug 1 4 27 0 40 17 0:=matrix_leaf (by decide)
abbrev qtP:=B 2 rGO (p pD8 pD8)
abbrev qtQ:=D 2 qtP qtP
abbrev qtR:=C 8 (b (B 7 qtO (A 7 n7 (A 7 gR F8))) (b qtO (a AS (n fA lP)))) (D 4 qtQ qtQ)
abbrev BS:=a j2 j2
abbrev qtS:=g (b Jj z2) BS
abbrev qtT:=a fV fV
abbrev qtU:=k uT j3
abbrev qtV:=p xB xB
abbrev qtW:=B 12 (c Je (c qtT qtT)) (F 9 qnR (A 4 (r qnZ (m (a y3 lL) qtU)) (A 4 (w gJ wG) (E 2 qtV qtV))))
lemma Z4:Aug 1 6 30 0 60 20 0:=matrix_leaf (by decide)
abbrev qtX:=b (c Ur pXI) Zi
lemma rGP:Aug 1 6 13 0 13 0 5:=matrix_leaf (by decide)
abbrev qtY:=s (c (B 1 rGP (c jS (c pR pR))) ZV) (j ZV (m t5 (g AO Sh)))
lemma rGQ:Aug 1 14 25 0 150 0 8:=matrix_leaf (by decide)
lemma qtZ:Aug 1 5 25 0 70 11 0:=matrix_leaf (by decide)
abbrev qt0:=c p1S (b qtZ qtZ)
lemma rGR:Aug 1 14 25 0 141 15 0:=matrix_leaf (by decide)
abbrev qt1:=a MK gS
abbrev qt2:=n (f F3 eE) M8
lemma rGS:Aug 1 3 25 0 48 9 0:=matrix_leaf (by decide)
lemma rGT:Aug 1 3 10 0 18 4 0:=matrix_leaf (by decide)
abbrev qt3:=F 1 rGS (a (p rGT (a h2 wY)) (d mO AZ))
abbrev qt4:=p qt3 qt3
lemma rGU:Aug 1 2 50 0 20 40 0:=matrix_leaf (by decide)
abbrev qt5:=F 5 rGU (i (c p17 (a aN tT)) (o HQ HQ))
abbrev qt6:=g fK Ea
abbrev qt7:=c (F 5 Ii (h (e qt6 qt6) Se)) (g Ii (g pS p9H))
abbrev qt8:=A 5 qt7 qt7
abbrev Z5:=C 20 (C 10 (i qt4 qt4) (r qt5 qt5)) (B 10 qt8 qt8)
lemma rGV:Aug 1 2 50 0 38 31 0:=matrix_leaf (by decide)
abbrev qt9:=e PP H4
lemma quA:Aug 1 8 50 0 248 19 0:=matrix_leaf (by decide)
abbrev quB:=n DN pL
abbrev quC:=E 2 (l quB (e ZZ ZZ)) (E 1 Wi Wi)
lemma quD:Aug 1 2 14 0 20 4 0:=matrix_leaf (by decide)
abbrev Z6:=a f1 (d quD quD)
abbrev quE:=a (g sN (f Da Da)) qk6
abbrev quF:=c (j Jx Jx) quE
lemma quG:Aug 1 12 14 0 120 4 0:=matrix_leaf (by decide)
abbrev quH:=B 15 (C 8 (c (v rGV (e qt9 qt9)) (b quA quA)) (A 4 quC quC)) (E 6 (y (c (m Z6 Jx) quE) quF) (y (a pWZ (b quG quG)) quF))
abbrev quI:=B 25 quH quH
lemma quJ:Aug 1 12 14 0 84 0 6:=matrix_leaf (by decide)
abbrev Z7:=g AY jU
abbrev quK:=B 2 (f (g c7 TO) (f mN mN)) (l (b BR BR) (B 1 Z7 Z7))
abbrev quL:=c pE pE
lemma rGW:Aug 1 7 15 0 30 0 5:=matrix_leaf (by decide)
abbrev BT:=d qD fU
abbrev quM:=k (j (c pDA pDA) ql2) (j (b quL quL) (k rGW (j BT YQ)))
lemma quN:Aug 1 3 14 0 18 8 0:=matrix_leaf (by decide)
lemma quO:Aug 1 6 14 0 54 5 0:=matrix_leaf (by decide)
abbrev quP:=b quO quO
abbrev quQ:=c (d (m quN (q quN qaO)) (d WO WO)) (b quP quP)
lemma quR:Aug 1 5 25 0 80 9 0:=matrix_leaf (by decide)
abbrev quS:=c uS (b quR quR)
abbrev quT:=B 1 quS quS
abbrev quU:=B 4 (E 4 quQ (B 2 WP WP)) (l quT quT)
abbrev quV:=E 22 (G 12 (G 6 (k qq5 (b p9Y (b quJ quJ))) (q quK quK)) (D 6 quM quM)) (D 11 quU quU)
abbrev quW:=D 43 quV quV
abbrev quX:=G 390 (D 135 (B 60 (B 30 JB qtM) qtN) (B 60 (B 60 (B 15 qtK JB) (E 30 (E 15 qtR qtR) (C 15 (C 15 (b qtS qtS) qtW) (c qtW (d (b Z4 Z4) qtX))))) qtN)) (G 172 (D 100 (B 68 (B 34 (C 8 (A 4 qtY qtY) (A 4 (B 4 rGQ (l qt0 qt0)) (B 4 rGR (E 2 (E 2 (a DN prH) (o qt1 qt1)) (E 1 qt2 qt2))))) Z5) (B 34 Z5 Z5)) (B 50 quI quI)) (G 86 quW quW))
lemma rSH:Aug 55 100 152 2741 0 0 0:=L 2200 (D 274 (D 132 (B 108 BN (B 54 ZI ZI)) (B 81 (B 24 BN (C 14 (C 7 (k rF5 (c (e (e BO BO) (a BO pxA)) (b qq3 qq3))) (B 7 rF6 (A 7 (a ZJ ZJ) (A 7 ZJ (A 7 xG YA))))) (A 7 qq6 qq6))) (B 54 BN ZI))) (D 144 (D 65 qrJ qrJ) (A 72 qrN qrN))) (D 1260 (A 520 (G 220 (B 100 ZQ ZQ) (B 120 ZQ ZR)) (G 240 (B 190 (B 60 ZP Ju) (E 70 (E 60 qsR qsR) (E 35 qtB qtB))) (B 120 ZR ZR))) (A 630 quX quX))
lemma rGX:Aug 1 4 7 0 16 3 0:=matrix_leaf (by decide)
abbrev quY:=a (a (d HS (t kE q2)) I7) (a I7 I7)
abbrev quZ:=p quY quY
abbrev qu0:=a f2 bF
abbrev qu1:=a qu0 (a bF bF)
lemma qu2:Aug 1 3 28 0 72 4 0:=matrix_leaf (by decide)
abbrev BU:=a Uh Bl
abbrev JC:=b BU BU
abbrev qu3:=s (l quZ quZ) (c (d (b (c qu1 (b qu2 qu2)) qdX) JC) (d JC JC))
lemma qu4:Aug 1 3 28 0 56 0 1:=matrix_leaf (by decide)
abbrev qu5:=e l8 l8
abbrev BV:=D 2 Hk qu5
abbrev qu6:=i (b qu4 qu4) (i WC BV)
abbrev qu7:=a p1R pyD
lemma rGY:Aug 1 4 28 0 84 0 1:=matrix_leaf (by decide)
lemma rGZ:Aug 1 4 28 0 84 7 0:=matrix_leaf (by decide)
lemma qu8:Aug 1 6 56 0 210 21 0:=matrix_leaf (by decide)
abbrev qu9:=b qu8 qu8
abbrev Z8:=b qu9 qu9
lemma Z9:Aug 1 16 56 0 336 35 0:=matrix_leaf (by decide)
abbrev qvA:=b Z9 (b Z9 Z9)
abbrev paA:=a Bm c2
lemma qvB:Aug 1 3 56 0 105 21 0:=matrix_leaf (by decide)
abbrev paB:=c (e (e pQ pQ) paA) (b qvB qvB)
abbrev paC:=k paB paB
abbrev paD:=D 6 (k (h (c qu1 (a mS mS)) (m Wm (e (e xA xA) (a pD4 kS)))) paB) paC
abbrev paE:=C 15 paD paD
abbrev paF:=B 117 (E 7 (E 7 qu3 qu3) (c (c (d (k (l qu6 qu6) (e (e qu7 qu7) (g qdU (b rGY rGZ)))) Z8) (d Z8 Z8)) (b qvA qvA))) (E 57 (C 30 paE paE) (C 27 paE (C 12 paD (D 6 paC paC))))
abbrev paG:=B 138 paF paF
abbrev paH:=f mQ mQ
abbrev qvC:=u (n gC nB) (g fH iB)
abbrev qvD:=f a3 a3
abbrev qvE:=a qvD qvD
abbrev qvF:=b pCU oZ
abbrev qvG:=t (O 1 (f aU aU) ptI) (d qvF qvF)
abbrev qvH:=E 1 qvG qvG
lemma rG0:Aug 1 3 4 0 4 3 0:=matrix_leaf (by decide)
abbrev qvI:=d psS psS
lemma qvJ:Aug 1 7 14 0 42 0 4:=matrix_leaf (by decide)
abbrev qvK:=b qvJ qvJ
lemma rG1:Aug 1 7 28 0 84 0 4:=matrix_leaf (by decide)
abbrev qvL:=p g9 mM
abbrev qvM:=O 2 g9 (o qvL qvL)
abbrev qvN:=f gR gR
abbrev qvO:=a qvN qvN
lemma paI:Aug 1 2 16 0 10 11 0:=matrix_leaf (by decide)
abbrev qvP:=g paI pDZ
abbrev qvQ:=c tL tL
abbrev qvR:=l (c qvP qvP) (c (v paI (e c7 c7)) (a qvQ qvQ))
abbrev qvS:=B 4 (j (a (u FC FD) (b lJ jZ)) pZ8) (B 2 qvR qvR)
abbrev qvT:=D 8 qvS qvS
lemma qvU:Aug 1 6 28 0 102 11 0:=matrix_leaf (by decide)
lemma qvV:Aug 1 3 28 0 51 11 0:=matrix_leaf (by decide)
abbrev qvW:=a pK w2
abbrev qvX:=l (b qvU qvU) (l (b qvV qvV) (e qvW qvW))
abbrev paJ:=B 2 qvX qvX
abbrev qvY:=B 4 paJ paJ
abbrev qvZ:=D 8 qvY qvY
lemma qv0:Aug 1 6 28 0 108 10 0:=matrix_leaf (by decide)
abbrev qv1:=u kG b4
abbrev qv2:=a qv1 qv1
abbrev qv3:=j (b qv0 qv0) (c (e QY pQ) (a qv2 qv2))
abbrev qv4:=k qv3 qv3
lemma rG2:Aug 1 6 28 0 72 16 0:=matrix_leaf (by decide)
abbrev qv5:=a (g p3B iD) zZ
abbrev qv6:=a zZ zZ
lemma rG3:Aug 1 4 14 0 13 11 0:=matrix_leaf (by decide)
abbrev qv7:=a RQ (g oX c2)
abbrev qv8:=D 11 (B 6 qv4 qv4) (B 4 (x (k rG2 (a qv5 qv6)) (D 2 (i (a Ir Ir) (B 2 rG3 (i gL (e sB sB)))) (B 1 qv7 qv7))) paJ)
abbrev qv9:=E 23 qv8 qv8
abbrev rG4:=B 327 paG (B 189 paF (E 92 (C 32 (A 32 (B 24 (E 4 (l (d (a (m bV Fj) pC0) (a paH paH)) (d (e qvC qvC) (b qvE qvE))) (E 2 qvH qvH)) (C 7 (A 7 (D 10 (a Dt Dt) (a (O 6 (D 2 FQ FQ) (Z 1 4 2 (U (V (U (F 4 rG0 Uy)))) (V (B 2 d4 (o kI kI))))) (d (f bZ kE) (u e4 q2)))) (d (D 4 (a (w lD gE) qvI) (b (l Wy Wy) BR)) (b qvK qvK))) (d (B 7 rG1 (h (i qvM qvM) (a qmN ps5))) (b qvO qvO)))) (E 16 qvT qvT)) (A 16 qvZ qvZ)) (E 46 qv9 qv9)))
lemma rG5:Aug 1 3 48 0 0 0 3:=matrix_leaf (by decide)
lemma rG6:Aug 1 3 48 0 0 48 0:=matrix_leaf (by decide)
abbrev paK:=h (b rG5 rG6) (h pu0 (h bS Vx))
lemma qwA:Aug 1 6 48 0 162 21 0:=matrix_leaf (by decide)
abbrev paL:=a (d x9 x9) hO
abbrev qwB:=j paK paK
lemma qwC:Aug 1 5 97 0 370 23 0:=matrix_leaf (by decide)
abbrev paM:=a Dv Dv
abbrev paN:=a paM paM
abbrev qwD:=q (b qwC qwC) (h (a paN paN) (h paN (h paM (m HA (q HA (k HA Vx))))))
lemma paO:Aug 1 11 97 0 253 74 0:=matrix_leaf (by decide)
abbrev qwE:=b paO paO
abbrev qwF:=B 6 (C 12 (c paK (a (b qwA qwA) (c paL (c paL paL)))) (y qwB qwB)) (c (j qwD qwD) (b paO (b qwE qwE)))
abbrev qwG:=e (a (a (S 0 dM aM) fJ) pwX) (e pwX (e fJ jV))
abbrev paP:=i (a (a pvO bS) pu0) (e (a Ru bS) UG)
abbrev qwH:=j paP paP
lemma rG7:Aug 1 2 97 0 75 60 0:=matrix_leaf (by decide)
lemma qwI:Aug 1 2 48 0 56 20 0:=matrix_leaf (by decide)
lemma qwJ:Aug 1 2 24 0 28 10 0:=matrix_leaf (by decide)
lemma qwK:Aug 1 12 22 0 44 0 10:=matrix_leaf (by decide)
lemma qwL:Aug 1 7 22 0 22 0 6:=matrix_leaf (by decide)
lemma qwM:Aug 1 22 24 0 110 19 0:=matrix_leaf (by decide)
lemma qwN:Aug 1 22 49 0 198 40 0:=matrix_leaf (by decide)
abbrev paQ:=a (a (f (b qwK qwK) (c (g pwB pwC) (b qwL qwL))) (b qwM qwM)) (b qwN qwN)
lemma rG8:Aug 1 3 48 0 96 16 0:=matrix_leaf (by decide)
abbrev paR:=e (b ru6 rG8) (e (b N3 pu3) Va)
abbrev qwO:=p paR paR
abbrev paS:=v paR qwO
abbrev qwP:=y (j qwO paS) (j paS paS)
lemma qwQ:Aug 1 14 24 0 168 0 7:=matrix_leaf (by decide)
abbrev qwR:=b qwQ qwQ
abbrev qwS:=a (f (E 4 Ob (l Oa Oa)) Hp) qwR
abbrev qwT:=A 7 qwR pW1
abbrev BW:=A 7 qwS qwT
abbrev qwU:=d a5 a5
abbrev qwV:=g YK qwU
abbrev qwW:=B 2 (f ZH ZH) (E 1 qwV qwV)
abbrev qwX:=d Bc Bc
abbrev qwY:=b (f Ra rQ) qwX
abbrev qwZ:=G 1 qwY qwY
lemma rG9:Aug 1 7 12 0 36 0 4:=matrix_leaf (by decide)
abbrev qw0:=f Qu Jt
lemma qw1:Aug 1 7 49 0 147 28 0:=matrix_leaf (by decide)
abbrev qw2:=a xG xG
abbrev qw3:=b (B 7 qw1 (A 7 qw2 pX5)) (b qw1 (a qw2 pX6))
abbrev paT:=A 14 (A 7 (s (E 2 qwW qwW) (k (c quB qsW) quQ)) (s (E 2 qwZ qwZ) (b (f (k rG9 (c DO pO)) (f fX fX)) (f qw0 qw0)))) (C 7 qw3 qw3)
abbrev qw4:=B 28 BW paT
abbrev BX:=B 42 BW qw4
lemma qw5:Aug 1 14 48 0 294 27 0:=matrix_leaf (by decide)
lemma qw6:Aug 1 14 24 0 126 15 0:=matrix_leaf (by decide)
abbrev paU:=e (a He He) (e He Va)
abbrev paV:=p paU paU
abbrev qw7:=d qB qB
abbrev qw8:=g BV qw7
abbrev qw9:=s (l qw8 qw8) (k pYF (s (g iL xU) p9X))
abbrev paW:=b Ho Hp
abbrev qxA:=D 77 qw4 (B 56 (A 14 (a qw9 (f paW paW)) (A 7 qw9 (E 7 paW (j (F 4 qB (D 2 BV BV)) (c qiB qw7))))) BX)
abbrev qxB:=D 56 BX (B 28 paT paT)
abbrev qxC:=D 462 (B 231 (C 41 (B 21 qwF qwF) (B 22 (b (C 8 (y (j qwG paP) qwH) (y (v rG7 (v (a (d qwI qwI) (a (d qwJ qwJ) hP)) qwG)) qwH)) (b paQ paQ)) (B 22 paQ (B 11 qwP qwP)))) (C 119 (D 56 BX BX) (D 63 BX (B 49 (A 7 (b qwS (b qw5 qw5)) (b qwT (a (b qw6 qw6) Ba))) (B 35 BW (B 21 BW (B 7 BW (x (v paU paV) (l paV paV))))))))) (D 224 (D 119 qxA qxA) (D 112 qxB qxB))
lemma rSI:Aug 56 97 150 2707 0 0 0:=E 1552 (G 603 (B 276 paG paG) rG4) (D 776 qxC qxC)
lemma qxD:Aug 1 7 18 0 36 0 5:=matrix_leaf (by decide)
abbrev qxE:=c aH PB
lemma paX:Aug 1 14 18 0 90 0 9:=matrix_leaf (by decide)
lemma qxF:Aug 1 18 28 0 180 18 0:=matrix_leaf (by decide)
abbrev qxG:=a (f (c (b qxD qxD) qxE) (b paX paX)) (b qxF qxF)
lemma rHA:Aug 1 9 28 0 54 22 0:=matrix_leaf (by decide)
abbrev qxH:=b z5 ry3
abbrev qxI:=j aY sV
abbrev qxJ:=a Hl Hl
abbrev BY:=b BD YG
abbrev qxK:=f BY BY
abbrev paY:=a qxK qxK
abbrev qxL:=c (k rHA (a (s qxH qxI) (c Gy qxJ))) paY
lemma rHB:Aug 1 3 56 0 96 24 0:=matrix_leaf (by decide)
lemma rHC:Aug 1 3 56 0 18 50 0:=matrix_leaf (by decide)
abbrev qxM:=i c2 QY
abbrev qxN:=a I9 I9
abbrev qxO:=a qxN qxN
lemma qxP:Aug 1 18 56 0 378 35 0:=matrix_leaf (by decide)
abbrev qxQ:=p p6U qb7
lemma rHD:Aug 1 2 28 0 14 21 0:=matrix_leaf (by decide)
lemma paZ:Aug 1 2 28 0 28 0 1:=matrix_leaf (by decide)
lemma qxR:Aug 1 2 28 0 28 14 0:=matrix_leaf (by decide)
abbrev pa0:=d paZ qxR
lemma pa1:Aug 1 7 56 0 161 33 0:=matrix_leaf (by decide)
abbrev qxS:=g (a (a qxQ (u aK tE)) (d rHD pa0)) (b pa1 (b pa1 pa1))
abbrev qxT:=c bM bM
abbrev qxU:=g jQ qxT
abbrev qxV:=c (e c0 eK) qxU
abbrev qxW:=c (F 1 Oo cK) NQ
abbrev JD:=E 1 qxW qxW
abbrev qxX:=f mI mI
abbrev pa2:=u fC qkO
abbrev qxY:=f (c jO pC3) pa2
abbrev qxZ:=E 1 qxY qxY
lemma pa3:Aug 1 21 56 0 315 41 0:=matrix_leaf (by decide)
lemma rHE:Aug 1 2 75 0 40 55 0:=matrix_leaf (by decide)
abbrev JE:=e a9 lI
abbrev vE:=T 1 aY c0
abbrev JF:=a vE HV
abbrev pa4:=F 5 rHE (h (o JE JE) (l JF (o JF JF)))
lemma qx0:Aug 1 7 75 0 385 20 0:=matrix_leaf (by decide)
abbrev qx1:=c jU jU
abbrev qx2:=c qB qx1
abbrev qx3:=a qx2 qx2
abbrev qx4:=l l9 qiQ
abbrev qx5:=p oI oI
lemma rHF:Aug 1 5 14 0 0 0 5:=matrix_leaf (by decide)
lemma rHG:Aug 1 5 14 0 0 14 0:=matrix_leaf (by decide)
lemma qx6:Aug 1 2 28 1 27 0 0:=matrix_leaf (by decide)
abbrev qx7:=g qxR (d paZ paZ)
abbrev pa5:=C 7 qx3 (l (a (a (F 4 oI (l qx5 qx5)) yJ) (b rHF rHG)) (c (p qx6 qx6) qx7))
abbrev pa6:=C 25 (z (z pa4 pa4) (c pa4 (b qx0 qx0))) (A 14 (E 7 (x qx3 (c (i qx4 qx4) (a u4 u4))) pa5) (E 7 pa5 pa5))
abbrev qx8:=E 2 (E 2 p6 (l dS (i bP (v NE (v NE N7))))) JD
lemma qx9:Aug 1 4 28 0 64 12 0:=matrix_leaf (by decide)
lemma rHH:Aug 1 2 14 0 12 2 1:=matrix_leaf (by decide)
lemma rHI:Aug 1 2 14 0 12 8 0:=matrix_leaf (by decide)
lemma pa7:Aug 1 9 28 0 117 15 0:=matrix_leaf (by decide)
abbrev pa8:=m oG (H 3 eA O6)
abbrev qyA:=c xJ xJ
abbrev qyB:=j (b pa7 (b pa7 pa7)) (a (f pa8 (g x1 qyA)) (c BB (g fY (c BB BB))))
abbrev qyC:=w r2 Nk
abbrev pa9:=a (b qyC qyC) qwX
abbrev qyD:=i (a XB (w dG MN)) (g BV Ye)
abbrev qyE:=c ZW Bs
abbrev qyF:=m pa9 (b qyE (g hR (d hR hR)))
abbrev qyG:=y (D 4 (a pa9 pa9) (D 2 qyD qyD)) (h qyF qyF)
lemma pbA:Aug 1 3 38 0 51 21 0:=matrix_leaf (by decide)
abbrev vF:=T 1 aY cK
abbrev qyH:=e vF fZ
lemma rHJ:Aug 1 2 38 0 32 22 0:=matrix_leaf (by decide)
abbrev pbB:=e pM5 (a iU bR)
abbrev qyI:=a pzL y7
abbrev qyJ:=B 7 (j (g pbA (g pbA (d pbA pxL))) (m pxL (a pxG (d pxF pxF)))) (j (d (l qyH qyH) (a Ya Ya)) (g (m rHJ pbB) (a qyI qyI)))
abbrev qyK:=D 10 qyJ qyJ
abbrev qyL:=E 40 (B 20 (B 6 (E 7 (E 4 qx8 qx8) (x (j (b qx9 qx9) (l (a WD (d rHH rHI)) qxM)) (i JD JD))) (s qyB qyB)) (E 10 qyG qyG)) (C 20 qyK qyK)
abbrev qyM:=A 162 (B 120 (E 16 (B 9 (c qxG qxG) (j (h qxL qxL) (c (c (m rHB (k rHC (e qxM paA))) (a qxO qxO)) (a paY paY)))) (C 14 (B 2 (b qxP qxP) (o qxS qxS)) (b (A 7 (s (l qxV qxV) (c (m jQ (j bM (i EG pAO))) (g jQ (b pCX Jp)))) (x (e JD (f (c (p Oo puR) NQ) qxX)) (i qxZ qxZ))) (b pa3 (b pa3 pa3))))) (B 80 pa6 (B 40 pa6 pa6))) (E 81 qyL qyL)
abbrev qyN:=B 307 qyM qyM
abbrev BZ:=a dG dG
abbrev qyO:=a dT BZ
abbrev qyP:=a sQ qyO
lemma rHK:Aug 1 12 19 0 57 0 9:=matrix_leaf (by decide)
abbrev qyQ:=o vE vE
lemma pbC:Aug 1 9 12 0 45 7 0:=matrix_leaf (by decide)
abbrev pbD:=s (b pbC (b pbC pbC)) (f GD XC)
abbrev qyR:=h pbD pbD
abbrev JG:=b EX mU
abbrev qyS:=O 1 dG (O 1 Mi CQ)
abbrev JH:=i (g dQ tW) (E 1 qyS qyS)
abbrev qyT:=A 4 (h (c JG JG) qmC) (i JH JH)
lemma rHL:Aug 1 2 16 0 8 12 0:=matrix_leaf (by decide)
abbrev qyU:=d rHL hS
lemma rHM:Aug 1 3 16 0 6 14 0:=matrix_leaf (by decide)
abbrev qyV:=a l1 aX
abbrev qyW:=a Dr Dr
abbrev qyX:=h (l JH JH) (f (j (b pDC HG) (m qyU (k rHM qyV))) (c qyW qyW))
abbrev qI:=C 28 (A 12 (A 6 (c pMX (d qyP qyP)) (h (k rHK (c (l vE qyQ) (a Jb iZ))) pbD)) (A 6 qyR qyR)) (A 14 (C 7 qyT qyT) (A 7 qyX qyX))
abbrev qyY:=f uA uA
abbrev mV:=c iR iR
abbrev qyZ:=d px6 px6
abbrev qy0:=c (o lF lF) (c qyZ qyZ)
abbrev qy1:=E 4 (E 1 (E 2 qyY (f (o fN fN) (c mV mV))) (f (c Z7 u4) (f uF uF))) (E 2 qy0 qy0)
abbrev qy2:=g (e cE cK) OU
abbrev pbE:=f (c qB qxJ) (f lP lP)
abbrev qy3:=b (h (l qy2 qy2) (s qyY (f (c sH NQ) qxX))) (a pbE (c Yi Yi))
abbrev pbF:=a vF HV
abbrev pbG:=p pbF pbF
abbrev qy4:=b (x (v pbF pbG) (l pbG pbG)) (a pbE pbE)
abbrev qy5:=C 7 qy4 qy4
abbrev pbH:=A 28 (A 14 (B 7 qy1 qy1) (C 7 qy3 qy3)) (A 14 qy5 qy5)
abbrev pbI:=B 56 qI pbH
abbrev pbJ:=a eP sW
abbrev B0:=a fZ iV
abbrev qy6:=e (e (a aF Ev) B0) (a B0 (a i0 i0))
abbrev qy7:=x (i (e (a aH fR) pbJ) (e pbJ pbJ)) (D 2 qy6 qy6)
abbrev qy8:=C 7 qy7 qy7
lemma rHN:Aug 1 14 151 0 686 102 0:=matrix_leaf (by decide)
abbrev B1:=a yN iV
abbrev JI:=e (a bI iT) B1
abbrev qy9:=e lI lI
abbrev pbK:=a eP bJ
abbrev pbL:=e qy9 pbK
abbrev pbM:=a fR fR
lemma pbN:Aug 1 2 151 0 104 99 0:=matrix_leaf (by decide)
lemma rHO:Aug 1 6 18 0 36 0 4:=matrix_leaf (by decide)
abbrev qzA:=c aF (W 0 aF g3)
abbrev qzB:=b rHO qzA
abbrev JJ:=h dV GD
abbrev qzC:=a dV (g ryU (a wJ nG))
abbrev pbO:=a JJ qzC
abbrev pbP:=a a9 fR
abbrev pbQ:=a iW iS
abbrev qzD:=i (e pbP (a iW EF)) (e pbQ pbQ)
abbrev qzE:=q qzD qzD
lemma qzF:Aug 1 14 151 0 1148 69 0:=matrix_leaf (by decide)
abbrev qzG:=a yS pxH
abbrev qzH:=e (e oR yS) qzG
lemma rHP:Aug 1 7 19 0 0 0 7:=matrix_leaf (by decide)
lemma rHQ:Aug 1 7 19 0 0 19 0:=matrix_leaf (by decide)
lemma rHR:Aug 1 7 38 0 0 0 7:=matrix_leaf (by decide)
lemma rHS:Aug 1 7 38 0 0 38 0:=matrix_leaf (by decide)
abbrev JK:=a fZ pxH
lemma qzI:Aug 1 2 38 0 38 0 1:=matrix_leaf (by decide)
abbrev pbR:=a JK (d qzI qzI)
abbrev pbS:=o pbR pbR
lemma rHT:Aug 1 3 75 0 45 60 0:=matrix_leaf (by decide)
abbrev pbT:=e c4 eP
abbrev qzJ:=e iW iW
abbrev qzK:=a sQ OX
abbrev qzL:=h tD GD
lemma JL:Aug 1 3 19 0 9 16 0:=matrix_leaf (by decide)
abbrev pbU:=A 6 (g (k rHT (i pbT qzJ)) (a qzK (a (T 0 eQ BZ) OX))) (h (a qzL qzC) (a qzL (g JL (a rO (a nG nG)))))
abbrev JM:=D 9 pbU pbU
abbrev qzM:=C 27 JM (F 18 pbU JM)
abbrev pbV:=e q8 BA
abbrev qzN:=e pbV pbV
abbrev qzO:=i (e mU (e q8 yT)) qzN
abbrev pbW:=j (a (a aF pxC) pxM) qzO
lemma JN:Aug 1 2 75 0 75 0 1:=matrix_leaf (by decide)
abbrev qzP:=a pSK s9
lemma qzQ:Aug 1 2 38 0 38 19 0:=matrix_leaf (by decide)
abbrev B2:=a gY p2E
lemma qzR:Aug 1 2 19 0 26 6 0:=matrix_leaf (by decide)
abbrev qzS:=d qzR qzR
lemma qzT:Aug 1 2 38 0 46 15 0:=matrix_leaf (by decide)
abbrev qzU:=a (a B2 qzS) (d qzT qzT)
abbrev JO:=a (a bI (a Ey iO)) (a iT iT)
abbrev qzV:=i (e c4 lF) OW
abbrev pbX:=m qzU (j JO qzV)
abbrev qzW:=k pbX pbX
abbrev qzX:=j pbX (c qzV (c JO JO))
abbrev qzY:=B 6 qzX qzX
abbrev pbY:=a (c dQ dQ) iZ
lemma rHU:Aug 1 6 38 0 42 31 0:=matrix_leaf (by decide)
abbrev pbZ:=i dQ oH
abbrev qzZ:=c fR fR
lemma rHV:Aug 1 3 38 0 33 27 0:=matrix_leaf (by decide)
abbrev JP:=a iS EF
lemma qz0:Aug 1 3 38 0 27 29 0:=matrix_leaf (by decide)
abbrev qz1:=d qz0 (b qz0 JP)
abbrev pb0:=a CZ nT
abbrev qz2:=e fP pb0
abbrev qz3:=p qz2 qz2
abbrev pb1:=e pA EG
abbrev pb2:=b rvT pvL
abbrev qz4:=a gL pb2
abbrev qz5:=p (i (b By By) qz3) (d (a pb1 (d i0 i0)) (a qz4 IE))
abbrev qz6:=f p6 p6
abbrev qz7:=a mI mI
abbrev qz8:=s (b qz6 qz6) (c (d (h cW (e D8 sB)) (d c2 c2)) (b qz7 qz7))
lemma qz9:Aug 1 6 19 0 36 13 0:=matrix_leaf (by decide)
abbrev qAA:=b qz9 qz9
abbrev qAB:=a k8 bS
abbrev qAC:=c qAB qAB
abbrev qAD:=B 6 (h qz8 qz8) (j (b (c (e GI eP) (a sW iS)) (a (a (b z5 z5) (f bD puN)) qAA)) (m (a (a cW xU) IE) (b (l qzG (i (b rwY rwZ) (o yS yS))) (a qAC qAC))))
abbrev qAE:=h dV (H 3 h4 xT)
abbrev qAF:=c (i pxR OW) (a pyB (a g7 bJ))
abbrev qAG:=D 6 (h (h (a DE DE) qAE) (a qAE (a dV DX))) (k qAF qAF)
abbrev qAH:=b pES (n aP yC)
abbrev pb3:=a wQ wW
abbrev pb4:=k qmW NV
abbrev JQ:=h (t (t rJ Dh) DB) (d pb4 px7)
abbrev pb5:=q JQ JQ
abbrev qAI:=h (u bA (u bA (w bA (t rP ptH)))) (t (k bA p6O) DA)
abbrev pb6:=j qAI qAI
abbrev qAJ:=s qh9 (c Yd qiH)
abbrev qAK:=f mM jK
lemma JR:Aug 1 7 9 0 18 0 5:=matrix_leaf (by decide)
abbrev qAL:=b JR JR
abbrev qAM:=b qAL qAL
lemma pb7:Aug 1 6 14 0 48 6 0:=matrix_leaf (by decide)
lemma qAN:Aug 1 4 7 0 20 2 0:=matrix_leaf (by decide)
abbrev qAO:=c lM (b qAN qAN)
abbrev qAP:=d U6 U6
abbrev qAQ:=b u5 (b u5 u5)
abbrev qAR:=f qAQ qAQ
abbrev qAS:=s (g (B 2 pb7 (e qAO qAO)) (a qAP qAP)) (b (f pa8 (g x1 pvZ)) (f qAR qAR))
lemma rHW:Aug 1 2 75 0 60 45 0:=matrix_leaf (by decide)
abbrev pb8:=a (a oR i0) (a Ev Ev)
abbrev qAT:=d bI bI
abbrev qAU:=a pxD iT
abbrev qAV:=d (i (e qAT (e kN BA)) (p qAU qAU)) (g qzU JO)
lemma rHX:Aug 1 4 38 0 44 27 0:=matrix_leaf (by decide)
abbrev qAW:=a nD nD
abbrev qAX:=B 1 rHX (a (a (H 1 m6 ptI) qAW) XP)
lemma rHY:Aug 1 4 9 0 8 7 0:=matrix_leaf (by decide)
abbrev JS:=n nC prV
abbrev qAY:=F 1 c5 (F 1 c5 cE)
lemma qAZ:Aug 1 4 19 0 38 0 2:=matrix_leaf (by decide)
abbrev qA0:=b qAZ qAZ
abbrev qA1:=a (e kN Ge) qA0
abbrev qA2:=l (e (a (B 1 rHY JS) XM) (a (d qAY pq8) XM)) (p qA1 qA1)
abbrev qA3:=A 13 (y (B 6 (g rHW (c pb8 (c pb8 pb8))) (j (i pbT qy9) qzO)) (j qAV qAV)) (C 8 (v (d (e OW (a lI bJ)) (a pxT pxT)) (e qAX qAX)) (A 4 qA2 qA2))
abbrev rHZ:=F 95 (A 45 (D 21 (D 12 qAG qAG) (A 12 (A 6 (k (f qAH qAH) (s (c pb3 pb3) (j pb3 (g OI (n (X 4 0 0 rxA (V gE)) psU))))) pb5) (A 6 pb5 pb5))) (B 21 (A 12 (A 6 pb6 pb6) (A 6 pb6 (k qAJ qAJ))) (A 10 (A 5 (j JQ JQ) (s (b (E 1 qAK qAK) (f qAM qAM)) (d (k pb7 (k pb7 (a (m t4 (m t4 (L 3 v4 (L 3 v4 OS)))) rV))) (a DB DB)))) (A 5 qAS qAS)))) (B 50 qzM (B 25 qA3 qA3))
abbrev qA4:=C 185 (B 90 (C 45 (C 18 JM JM) qzM) (A 45 (C 24 (D 12 (q (k pbW pbW) (b pbW (g JN (g JN (g JN (g JN (a qzP (d qzQ qzQ)))))))) (D 6 qzW qzW)) (B 12 qzY qzY)) (C 24 (D 9 (A 6 (q (b (l B0 (o B0 B0)) (a pbY pbY)) (k rHU (a (h dV (f t9 MR)) u1))) (q (b (c (e pbZ lI) pbM) (a qzZ pbY)) (d (a (a H6 FX) (d bJ bJ)) (d rHV (a Yr Yo))))) (B 6 (c (d (e qzJ pbQ) (a JP JP)) (a qz1 qz1)) (h qz5 qz5))) (A 12 qAD qAD)))) rHZ
lemma rSJ:Aug 56 98 151 2735 0 0 0:=D 1507 (B 614 qyN qyN) (D 712 (D 382 (B 266 (B 98 qI (B 49 qI qI)) (B 161 pbI (B 112 qI (B 56 pbH pbH)))) (B 217 (B 105 (C 32 (B 14 qy8 (B 14 rHN qy8)) (B 21 (z (h (l JI (o JI JI)) (c pbL (a pbM pbM))) (l (i (e (a a9 bJ) (a (e aP (a qlH aQ)) fR)) (e pbK pbK)) (v pbN (v pbN (v pbN (e JI (a B1 pxM))))))) (C 12 (A 6 (h (a qzB qnH) pbO) (h pbO pbO)) (y qzE qzE)))) pbI) (B 168 qI (B 119 qI (B 105 (C 14 (b qzF qzF) (A 7 (c (x (h pyB pbB) (l qzH qzH)) (a (a (a Aj TJ) (b rHP rHQ)) (b rHR rHS))) (x (l pbR pbS) (l pbS pbS)))) pbI))))) (B 356 qA4 qA4))
abbrev qA5:=e qAT (e kN EG)
lemma rH0:Aug 1 3 37 0 37 0 2:=matrix_leaf (by decide)
lemma rH1:Aug 1 4 37 0 52 24 0:=matrix_leaf (by decide)
abbrev qA6:=e oY yN
abbrev qA7:=x (d rH0 (g rw0 qzP)) (B 4 rH1 (D 2 qA6 qA6))
abbrev qA8:=B 8 (l (e (a Ni Ni) (e lV (c DL XW))) (o qA5 qA5)) (x qA7 qA7)
abbrev qA9:=C 11 qA8 qA8
abbrev pb9:=a aF HV
abbrev JT:=e aF vF
lemma rH2:Aug 1 2 37 0 20 27 0:=matrix_leaf (by decide)
abbrev qBA:=v rH2 (l pb9 (o JT JT))
abbrev qBB:=L 2 bO (L 1 nC h7)
abbrev qBC:=i (g cC pyR) (v (S 0 bZ b3) qBB)
lemma rH3:Aug 1 4 14 0 16 10 0:=matrix_leaf (by decide)
abbrev qBD:=f CR CR
abbrev qBE:=v x1 (n (E 1 cV cV) (X 6 0 0 (V gX) (b gX gX)))
abbrev qBF:=A 5 (l qBC qBC) (E 4 (c (B 1 rH3 RQ) (a (f m8 m8) qBD)) (E 2 qBE qBE))
lemma rH4:Aug 1 3 74 0 156 23 0:=matrix_leaf (by decide)
lemma rH5:Aug 1 3 74 0 156 22 0:=matrix_leaf (by decide)
abbrev pcA:=e (o SF SF) (e mU pbV)
abbrev JU:=a k1 aA
abbrev qBG:=m sZ (m sZ (q sZ JU))
abbrev pcB:=b Ji l3
lemma rH6:Aug 1 3 19 0 15 14 0:=matrix_leaf (by decide)
abbrev pcC:=d dS dS
abbrev qBH:=c pcC pcC
abbrev qBI:=j (m (b rH6 iS) (h pcC oU)) (h qBH qlT)
abbrev qBJ:=A 6 (f (j (d jR jR) qBG) (c YX pcB)) qBI
abbrev qBK:=d JU jR
lemma pcD:Aug 1 9 15 0 72 7 0:=matrix_leaf (by decide)
abbrev JV:=b lT EW
abbrev pcE:=a JV JV
abbrev pcF:=a BY BY
abbrev pcG:=b pcF pcF
lemma pcH:Aug 1 18 29 0 198 18 0:=matrix_leaf (by decide)
abbrev qBL:=b pcH pcH
abbrev qBM:=b pcH qBL
lemma pcI:Aug 1 6 29 0 102 12 0:=matrix_leaf (by decide)
abbrev qBN:=b pcI pcI
abbrev qBO:=a BU qBN
lemma JW:Aug 1 5 57 0 30 51 0:=matrix_leaf (by decide)
abbrev pcJ:=g Ux (a iD iD)
abbrev qBP:=g j3 UB
abbrev pcK:=A 5 (i pcJ pcJ) (h pcJ qBP)
abbrev qBQ:=D 9 qBO (D 9 JW (B 9 JW (B 9 JW pcK)))
abbrev qBR:=F 9 qBO qBQ
abbrev qBS:=b pcI qBN
abbrev qBT:=a (d BU JC) (d qBS qBS)
abbrev qBU:=c qBQ (c qBT qBT)
abbrev pcL:=E 18 (C 18 (a (f (c (d (g aH Pt) (d pcE pcE)) pcG) (c pcG pcG)) (b qBM qBM)) (C 9 qBR qBR)) (C 9 qBU qBU)
abbrev qBV:=a dV dV
abbrev qBW:=T 0 dT IA
abbrev pcM:=h M0 O5
lemma rH7:Aug 1 3 37 0 21 30 0:=matrix_leaf (by decide)
abbrev qBX:=a c4 g7
lemma rH8:Aug 1 3 18 0 9 15 0:=matrix_leaf (by decide)
abbrev qBY:=m (b rH7 qBX) (h (g rH8 sQ) pcM)
lemma rH9:Aug 1 3 37 0 42 23 0:=matrix_leaf (by decide)
lemma pcN:Aug 1 2 18 0 14 11 0:=matrix_leaf (by decide)
abbrev qBZ:=g (q rH9 (h a9 (a g8 aA))) (a (d pyC (g pcN (a Ez Ez))) XP)
abbrev qB0:=k qBZ qBZ
abbrev qB1:=B 12 (y (A 6 (q qBV (h paH (H 3 wW qmV))) (D 6 (d qBW qBW) (q pcM pcM))) (k qBY qBY)) (y qB0 qB0)
abbrev qB2:=C 27 qB1 qB1
abbrev qB3:=c cE lZ
abbrev pcO:=a fP fP
abbrev qB4:=i (f rF rX) (c qj1 qAW)
lemma rIA:Aug 1 3 37 0 27 28 0:=matrix_leaf (by decide)
abbrev qB5:=b rIA pbP
abbrev pcP:=i dS oH
abbrev pcQ:=i fQ pcP
abbrev pcR:=m qB5 (d pcQ pbP)
abbrev qB6:=C 15 (A 6 (A 4 (k paX (o (e qB3 qB3) (c i5 pcO))) (l qB4 qB4)) (j pcR pcR)) (A 6 qBJ (j pcR (m qB5 (g pcQ (a (a eQ eQ) qyO)))))
abbrev qB7:=B 28 qB6 qB6
abbrev qB8:=c vA vA
abbrev JX:=f qB8 qB8
abbrev pcS:=b lJ dV
abbrev qB9:=k JX (f (d E6 s8) pcS)
abbrev qCA:=t (g jE Bc) (b Dz Dz)
lemma rIB:Aug 1 10 14 0 60 8 0:=matrix_leaf (by decide)
abbrev qCB:=s pyQ (k rIB (j (a b9 DC) py3))
abbrev qCC:=k qCB qCB
lemma rIC:Aug 1 9 12 0 27 9 0:=matrix_leaf (by decide)
abbrev hT:=g cB EL
abbrev pcT:=b rIC (f iN hT)
abbrev qCD:=f Ul (b NJ MR)
abbrev qCE:=E 1 qCD qCD
abbrev qCF:=a pz3 iZ
abbrev qCG:=o cE cE
abbrev pcU:=a kP e0
abbrev qCH:=B 8 (h (f pcT pcT) (s pcT (f pb4 DX))) (A 4 (E 2 qCE qCE) (x (b qCF qCF) (i (g qCG pcU) (g DY y7))))
abbrev qCI:=c (i fQ pbZ) qBX
abbrev vG:=c aF mU
abbrev qCJ:=q (h qBV JJ) (b qCI (a vG qzZ))
abbrev qCK:=s JX (c (g DO puG) (a MV MV))
abbrev qCL:=S 0 Ez a8
abbrev JY:=T 1 h0 (u Db h0)
abbrev pcV:=e JY JY
abbrev qCM:=v (c qCL qCL) pcV
abbrev qCN:=B 1 sX p2F
abbrev qCO:=i qCM (p qCN qCN)
abbrev pcW:=B 8 (h (f JX JX) qCK) (x qCO qCO)
abbrev qCP:=A 45 (C 22 (A 12 (G 5 (G 3 qB9 qB9) (D 2 (d (b qjS Uh) (a DA DA)) (E 1 qCA qCA))) (B 6 qCC qCC)) (D 11 qCH qCH)) (C 22 (D 11 (D 6 qCJ qCJ) pcW) (D 11 pcW pcW))
abbrev qCQ:=f Jb Jb
abbrev qCR:=b qCQ qCQ
abbrev qCS:=d eQ eQ
abbrev qCT:=u Ve rD
abbrev pcX:=b Hq mK
abbrev qCU:=a eN eN
abbrev qCV:=d (e psI psI) (b qCU qCU)
abbrev qCW:=d (h (f (f kB kB) MC) pb4) (g (c iV iV) (T 0 pcU O1))
abbrev qCX:=q qCW qCW
lemma qCY:Aug 1 3 18 0 21 11 0:=matrix_leaf (by decide)
abbrev qCZ:=d qCY zM
abbrev qC0:=c qCZ qCZ
abbrev qC1:=i qCM (p X8 X8)
abbrev qC2:=B 8 (h (c qC0 qC0) qCK) (x qC1 qC1)
abbrev qC3:=h pcF (h BY pa8)
lemma hU:Aug 1 8 9 0 27 0 5:=matrix_leaf (by decide)
abbrev pcY:=b hU hU
abbrev B3:=b hU pcY
abbrev qC4:=h (a B3 B3) (h B3 (g sH qyA))
abbrev qC5:=y (k qC3 qC3) (k qC4 qC4)
abbrev pcZ:=d fO iI
abbrev qC6:=c dT pcZ
abbrev qC7:=t (G 3 pXC (d (m fW (q fW qs6)) rX)) (b qC6 qC6)
lemma qC8:Aug 1 4 8 0 8 6 0:=matrix_leaf (by decide)
abbrev JZ:=h (b Qp qC8) (h Mo fG)
abbrev qC9:=n DN p9I
abbrev qDA:=d (q qz4 (d JZ PB)) (b qC9 qC9)
abbrev qDB:=f dG dG
abbrev qDC:=s qH (s (f qDB qDB) (j BZ (f EQ nA)))
abbrev pc0:=a e9 (b puO puO)
abbrev qDD:=d PW (b ED (b ED ED))
abbrev qDE:=b pc0 pc0
abbrev qDF:=D 48 (D 22 (A 12 (G 5 (G 3 (b TA qCR) (k (f qCS qCS) (f (m pA qCT) (d Jh Jh)))) (B 4 (c (a (g A2 Nb) I7) pcX) (E 2 qCV qCV))) (D 6 qCX qCX)) (D 11 qC2 qC2)) (D 24 (B 12 qC5 qC5) (A 12 (D 6 (s qC7 qC7) (q qDA qDA)) (B 6 (k qDC qDC) (c (D 6 pc0 (h qDD (b (s rI NW) (f wT wT)))) (d qDE qDE)))))
lemma rID:Aug 1 4 14 0 36 5 0:=matrix_leaf (by decide)
abbrev qDG:=b WS WS
abbrev qDH:=g (B 2 rID (e AT AT)) (b qDG qDG)
abbrev B4:=c Fr Fr
abbrev qDI:=f (g c5 lZ) B4
lemma rIE:Aug 1 7 9 0 14 7 0:=matrix_leaf (by decide)
abbrev qDJ:=k qDI (f (m (b g0 g0) Fc) (b rIE p6))
abbrev qDK:=B 6 (E 2 qDH qDH) (s qDJ qDJ)
abbrev pc1:=e h7 h7
lemma rIF:Aug 1 4 10 0 8 8 0:=matrix_leaf (by decide)
abbrev pc2:=g (B 2 rIF DY) y7
abbrev qDL:=c p05 XW
abbrev qDM:=b JR hT
abbrev qDN:=m pw5 O5
abbrev pc3:=g fW qwU
abbrev qDO:=f (m x5 qDN) (f pc3 pc3)
abbrev qDP:=o nY nY
abbrev qDQ:=w qDP pqL
abbrev pc4:=c aW QD
lemma pc5:Aug 1 2 19 0 12 13 0:=matrix_leaf (by decide)
lemma pc6:Aug 1 5 14 0 45 5 0:=matrix_leaf (by decide)
abbrev qDR:=A 21 (A 11 qDK (r (E 4 (c (D 2 Wu (i eF pc1)) (a ptA ptA)) (E 2 pc2 pc2)) (k (E 2 qDI (E 1 qDL qDL)) (s (f qDM I0) qDO)))) (A 11 qDK (r (E 6 (f YH YH) (E 4 pc2 (E 2 qDQ qDQ))) (k (l (a (n jT G8) pc4) (v pc5 (l i0 (o fZ fZ)))) (s (c (d mS mS) (b pc6 (b pc6 pc6))) qDO))))
lemma rIG:Aug 1 3 37 0 60 17 0:=matrix_leaf (by decide)
abbrev pc7:=Z 9 1 0 (U (V (U nW))) v2
abbrev qDS:=e pc7 pc7
abbrev qDT:=u Db p0N
abbrev qDU:=F 5 (g rIG (a (d j0 aH) Vi)) (h qDS (i JY (e qDT qDT)))
abbrev pc8:=i fT GI
abbrev qDV:=a Zg Zg
abbrev qDW:=e kN yT
lemma rIH:Aug 1 2 37 0 16 29 0:=matrix_leaf (by decide)
abbrev qDX:=p SG SG
abbrev qDY:=v rIH (v (a aF i0) qDX)
abbrev qDZ:=h aP sH
lemma qD0:Aug 1 3 37 0 30 27 0:=matrix_leaf (by decide)
abbrev qD1:=a a9 EF
abbrev qD2:=D 2 (d (h GG qDZ) qzK) (d (v (a dU qzS) (e eT vF)) (d qD0 (b qD0 qD1)))
abbrev qD3:=z qD2 qD2
lemma rII:Aug 1 4 37 0 44 26 0:=matrix_leaf (by decide)
abbrev pc9:=a pMY (a aF iV)
lemma rIJ:Aug 1 2 36 0 36 0 1:=matrix_leaf (by decide)
lemma qD4:Aug 1 2 36 0 36 18 0:=matrix_leaf (by decide)
abbrev qD5:=d rIJ qD4
abbrev pdA:=W 1 pc9 (e qD5 (T 1 g3 puS))
abbrev qD6:=l (o pc9 pc9) pdA
abbrev pdB:=e bI (a hB bH)
abbrev qD7:=o pdB pdB
lemma qD8:Aug 1 6 9 0 42 2 0:=matrix_leaf (by decide)
lemma qD9:Aug 1 6 19 0 66 8 0:=matrix_leaf (by decide)
abbrev qEA:=c pdB (a (a e9 (b qD8 qD8)) (b qD9 qD9))
abbrev qEB:=f qH qH
abbrev qEC:=m p5 qoN
lemma rIK:Aug 1 15 19 0 57 0 12:=matrix_leaf (by decide)
lemma J0:Aug 1 2 15 1 14 0 0:=matrix_leaf (by decide)
abbrev qED:=p J0 J0
abbrev qEE:=l qED qED
abbrev J1:=a uB aX
abbrev pdC:=j dW J1
lemma qEF:Aug 1 7 18 0 54 0 4:=matrix_leaf (by decide)
lemma qEG:Aug 1 14 18 0 108 0 8:=matrix_leaf (by decide)
abbrev qJ:=T 1 a6 c7
abbrev qK:=e aS qJ
abbrev qEH:=i mS qF
abbrev qEI:=m (e (a Gh aS) qK) (i qdB qEH)
lemma qEJ:Aug 1 5 57 0 140 29 0:=matrix_leaf (by decide)
lemma rIL:Aug 1 2 29 0 28 15 0:=matrix_leaf (by decide)
abbrev qEK:=i l9 (a QN aO)
lemma rIM:Aug 1 3 57 0 84 29 0:=matrix_leaf (by decide)
lemma qEL:Aug 1 6 29 0 96 13 0:=matrix_leaf (by decide)
lemma rIN:Aug 1 4 28 0 56 14 0:=matrix_leaf (by decide)
lemma rIO:Aug 1 3 28 0 21 21 0:=matrix_leaf (by decide)
abbrev qEM:=b pyO gU
abbrev qEN:=b uT uT
abbrev pdD:=B 27 (a (f (c qxE (b qEF qEF)) (b qEG qEG)) qBL) (C 12 (D 5 (r qEI qEI) (D 5 qEJ (r qEJ (q (i qx7 (v rIL qEK)) (q rIM (a ZX Pv)))))) (B 9 (c (h (a o6 o6) (h c2 j3)) (a BU (b qEL qEL))) (A 6 (j (b rIN yX) (m rIO (d (e QY pD3) qdN))) (h (f Zm (f w4 (u CT MN))) (j (d qEN qEN) qBP)))))
abbrev qEO:=b (k JR pBW) (b hT hT)
abbrev qEP:=s qEO qEO
lemma pdE:Aug 1 5 29 0 40 21 0:=matrix_leaf (by decide)
abbrev vH:=T 1 a6 pCC
abbrev qEQ:=A 12 (A 6 qEP qEP) (D 5 (A 7 (n rS (f Nb Nb)) (H 7 rS (L 7 kT pEL))) (D 5 (b pdE (b pdE pdE)) (b (m (e mA vH) (h Zo j3)) (a oL pCA))))
abbrev qER:=c cK OM
abbrev qES:=B 2 pAX (B 1 qER qER)
abbrev pdF:=E 2 qES qES
lemma rIP:Aug 1 5 14 0 15 11 0:=matrix_leaf (by decide)
abbrev qET:=a bD xE
abbrev qEU:=b rIP qET
lemma rIQ:Aug 1 5 29 0 35 22 0:=matrix_leaf (by decide)
abbrev pdG:=e mA d0
abbrev J2:=i Bm qF
lemma pdH:Aug 1 5 29 0 80 13 0:=matrix_leaf (by decide)
lemma pdI:Aug 1 10 14 0 40 10 0:=matrix_leaf (by decide)
abbrev mW:=c dW Jw
abbrev qEV:=b (a (E 5 Ec pCR) (c Fz Fz)) (a (b pdI pdI) mW)
lemma rIR:Aug 1 10 15 0 75 0 5:=matrix_leaf (by decide)
lemma qEW:Aug 1 2 29 0 34 12 0:=matrix_leaf (by decide)
abbrev qEX:=d qEW qEW
abbrev qEY:=a RO qEX
abbrev qEZ:=i c2 qF
abbrev qE0:=m qEY (m qEY (i paA qEZ))
abbrev pdJ:=F 18 JW (D 9 pcK pcK)
abbrev qE1:=C 60 pdD (C 39 (D 18 qE0 pdJ) (F 36 qE0 (D 18 pdJ pdJ)))
abbrev qE2:=B 36 pcL pcL
abbrev qE3:=G 615 (B 366 (B 220 (B 36 (C 54 (A 22 qA9 qA9) (C 27 (B 18 (x (z (a pb9 pb9) (j (e JT JT) (e (e fQ iW) JE))) (i qBA qBA)) (A 9 qBF qBF)) (B 18 (y (j (b rH4 rH5) pcA) (j pcA pcA)) (A 9 qBJ (A 6 (f (c qBK pcB) (b pcD (b pcD pcD))) qBI))))) pcL) (C 112 (A 54 qB2 qB2) (B 56 qB7 qB7))) (C 186 (B 90 qCP qCP) (A 93 qDF qDF))) (B 144 (B 306 (C 84 (C 39 qDR (B 20 (A 9 (z qDU qDU) (x (D 2 (d pc8 pNC) (i qDV (p qDW qDW))) (B 2 qDY qDY))) (A 10 qD3 qD3))) (C 42 qDR (B 27 (C 8 (D 4 (e (B 2 rII qDX) (e qoU (e (d fE fE) qfM))) (D 2 pdA pdA)) (B 4 qD6 qD6)) (B 18 (l (x (e GH SO) (i qD7 qD7)) (e qEA qEA)) (A 12 (A 6 qEB (E 6 qH (j qEC qEC))) (A 12 qEB (B 12 rIK (s (F 8 J0 (x qEE qEE)) (j dA pdC))))))))) (E 174 (C 78 (B 27 pdD pdD) (D 30 (D 24 qEQ qEQ) (A 15 (E 7 (D 4 pdF pdF) (q pdF (k (c qEU qEU) (b (c (m qoH uZ) (a oZ oZ)) (f pc4 pc4))))) (D 5 (r (c (r rIQ (j pdG J2)) (b pdH (b pdH pdH))) qEV) (r (a (b pdI (u aW (f iZ iZ))) (b rIR mW)) qEV))))) (B 87 qE1 qE1))) (B 72 qE2 qE2))
lemma rSK:Aug 57 94 148 2670 0 0 0:=E 1335 qE3 qE3
lemma B5:Aug 1 14 18 0 72 0 10:=matrix_leaf (by decide)
lemma rIS:Aug 1 15 18 0 135 9 0:=matrix_leaf (by decide)
abbrev pdK:=n dW (f Jw Jw)
lemma rIT:Aug 1 9 29 0 90 19 0:=matrix_leaf (by decide)
abbrev B6:=a Gg dW
abbrev pdL:=c B6 B6
abbrev B7:=c B6 pdL
lemma pdM:Aug 1 9 29 0 117 16 0:=matrix_leaf (by decide)
abbrev pdN:=c (k rIT (c (a (a uB bG) eS) B7)) (b pdM (b pdM pdM))
abbrev qE4:=f (b B5 B5) pdK
abbrev qE5:=b qE4 qE4
abbrev qE6:=q (B 6 (f (b B5 (b B5 (b B5 (c aF (c aF (c aF (c aF qzA))))))) (b rIS (b pdK pdK))) (k pdN pdN)) (b pdN (b qE5 qE5))
lemma j5:Aug 1 9 58 0 207 35 0:=matrix_leaf (by decide)
abbrev qE7:=a q9 q9
abbrev qE8:=D 9 (b j5 j5) (B 9 j5 (B 9 j5 (B 9 j5 (B 9 j5 (B 9 j5 (B 9 j5 (B 9 j5 (A 9 (a Ff qE7) (a (z p6X (j qu5 uZ)) (u cB pA7))))))))))
lemma pdO:Aug 1 3 58 0 111 21 0:=matrix_leaf (by decide)
lemma rIU:Aug 1 3 29 0 6 27 0:=matrix_leaf (by decide)
abbrev qE9:=h bG l1
abbrev pdP:=b uH pyA
abbrev qFA:=A 6 (S 3 pdP pdP) (h pdP (Z 21 3 0 (U (V (U (k prU (g eH eM))))) (V (U (d rJ rJ)))))
lemma qFB:Aug 1 3 29 0 15 24 0:=matrix_leaf (by decide)
abbrev qFC:=b qFB qFB
abbrev pdQ:=a k8 k8
abbrev B8:=S 0 QG Dj
abbrev qFD:=h (h (f Zm qoY) (s (g fO pu8) (s (b ru0 uM) UP))) (j (d qFC qFC) (g (h pdQ (h bG FI)) (S 0 B8 pB4)))
lemma pdR:Aug 1 18 58 0 414 35 0:=matrix_leaf (by decide)
abbrev qFE:=b pdR (b pdR pdR)
abbrev qFF:=C 63 (A 9 qE6 qE6) (D 45 (D 9 qE8 qE8) (b (C 18 (F 24 (m pdO (m pdO (m pdO (a (k rIU (h c2 qE9)) (a (a dK gW) Hv))))) (A 12 qFA qFA)) (B 9 qFD qFD)) (b qFE qFE)))
lemma rIV:Aug 1 29 45 0 783 18 0:=matrix_leaf (by decide)
lemma qFG:Aug 1 4 45 0 144 9 0:=matrix_leaf (by decide)
lemma rIW:Aug 1 5 45 0 135 18 0:=matrix_leaf (by decide)
lemma rIX:Aug 1 5 45 0 135 0 2:=matrix_leaf (by decide)
lemma qFH:Aug 1 10 45 0 360 9 0:=matrix_leaf (by decide)
lemma qFI:Aug 1 3 45 0 36 33 0:=matrix_leaf (by decide)
abbrev qFJ:=a mD mD
abbrev pdS:=A 6 (g (e zO g1) qFJ) (h (g pAS mD) (g Rj pu2))
lemma rIY:Aug 1 3 24 0 42 10 0:=matrix_leaf (by decide)
abbrev qFK:=a (d pAI (b ry0 pAI)) (d rIY (d rzO yA))
lemma pdT:Aug 1 3 45 0 99 12 0:=matrix_leaf (by decide)
abbrev qFL:=d pdT (b pdT pdT)
abbrev pdU:=E 27 (B 9 rIV (c (j (h (v t3 (p t3 t3)) (c (h cP DO) pv8)) (c (i (a (a wD rQ) pwV) (p Rh Rh)) (b qFG qFG))) (c (b rIW rIX) (b qFH qFH)))) (C 9 (C 9 (F 9 qFI pdS) (F 9 qFK pdS)) (C 9 (g qFL (d qFI qFK)) (F 9 qFL pdS)))
abbrev J3:=c (x J2 (l pdG pdG)) (a (a gR gR) (b ryV ryW))
abbrev qFM:=A 7 J3 J3
abbrev pdV:=a (a qxQ f5) (a (a a4 c3) f5)
abbrev pdW:=p pdV pdV
abbrev qFN:=x (v pdV pdW) (l pdW pdW)
abbrev pdX:=B 7 qFM qFN
lemma qFO:Aug 1 28 58 0 364 45 0:=matrix_leaf (by decide)
abbrev qFP:=C 7 J3 J3
abbrev qFQ:=e l9 l6
abbrev J4:=o qFQ qFQ
abbrev qFR:=x (h (a pa2 pa2) pM) (l J4 J4)
lemma qFS:Aug 1 7 58 0 238 24 0:=matrix_leaf (by decide)
lemma rIZ:Aug 1 14 58 0 182 45 0:=matrix_leaf (by decide)
abbrev qFT:=B 21 pdX (B 7 (B 14 rIZ qFM) qFN)
lemma pdY:Aug 1 7 58 0 91 45 0:=matrix_leaf (by decide)
abbrev qFU:=e (e Bm Jd) qdO
abbrev J5:=e aS l6
abbrev qFV:=o J5 J5
lemma J6:Aug 1 3 58 0 63 37 0:=matrix_leaf (by decide)
abbrev qFW:=d p8O qvI
abbrev qFX:=h (e qFW qFW) (b (m z1 (m z1 (h kS (a (m ruZ fF) aV)))) G5)
lemma qFY:Aug 1 3 29 0 42 15 0:=matrix_leaf (by decide)
abbrev qFZ:=a (q qFY (a qe6 a2)) (a BB t1)
abbrev qF0:=q qFZ qFZ
lemma rI0:Aug 1 6 29 0 87 0 3:=matrix_leaf (by decide)
abbrev qF1:=h fX (k FN pNX)
abbrev J7:=k rI0 (h mK qF1)
abbrev qF2:=j J7 J7
abbrev qF3:=C 24 (D 13 (B 7 pdY (B 7 pdY (B 7 pdY (x qFU (i qFV qFV))))) (D 10 (m J6 (m J6 (m J6 (q J6 (e (i aD qF) (e aD Jd)))))) (A 5 qFX qFX))) (B 12 (y qF0 qF0) (A 6 qF2 qF2))
abbrev qF4:=B 44 qF3 qF3
abbrev pdZ:=e pa0 Jg
abbrev qF5:=p pdZ pdZ
abbrev mX:=v pdZ qF5
abbrev pd0:=j mX mX
abbrev pd1:=y (j qF5 mX) pd0
abbrev pd2:=B 11 pd1 pd1
abbrev qF6:=c Fb pO
lemma qF7:Aug 1 6 15 0 60 5 0:=matrix_leaf (by decide)
abbrev qF8:=B 6 (a (f qF6 qF6) pPX) (y (a Bl (b qF7 qF7)) (j J2 J2))
abbrev qF9:=a p3O GS
abbrev qGA:=i (a (t pUB iC) pW6) (p qF9 qF9)
abbrev qGB:=c pcX pcX
abbrev J8:=a cX puT
abbrev qGC:=C 9 (B 6 qF8 qF8) (k (j qGA qGA) (h qGB (b (s p28 pQH) (c J8 J8))))
abbrev qGD:=C 42 (B 22 pd2 pd2) (A 21 qGC qGC)
lemma qGE:Aug 1 10 29 0 170 12 0:=matrix_leaf (by decide)
lemma qGF:Aug 1 10 14 0 100 4 0:=matrix_leaf (by decide)
abbrev pd3:=a (b qGE qGE) (a (b qGF qGF) mW)
lemma J9:Aug 1 5 58 0 155 27 0:=matrix_leaf (by decide)
lemma qGG:Aug 1 4 58 0 52 45 0:=matrix_leaf (by decide)
abbrev qGH:=v lN Qq
lemma rI1:Aug 1 2 29 0 18 20 0:=matrix_leaf (by decide)
abbrev qGI:=e pD5 d0
lemma qGJ:Aug 1 5 29 0 95 10 0:=matrix_leaf (by decide)
abbrev qGK:=b qGJ qGJ
abbrev qGL:=b qGK qGK
abbrev qGM:=d qGL qGL
abbrev qGN:=e mE (c (n gC kQ) bV)
abbrev pd4:=a fV tM
abbrev Ka:=m pd4 (i qkT (e Ew Ew))
abbrev pd5:=h (e qGN qGN) Ka
abbrev B9:=e (S 0 aT aT) (T 1 aT Jf)
abbrev qGO:=v (a qEX (a Gg jY)) (o B9 B9)
abbrev qGP:=B 2 qGO qGO
abbrev qGQ:=F 8 pd5 (D 4 qGP qGP)
lemma Kb:Aug 1 6 29 0 72 17 0:=matrix_leaf (by decide)
abbrev pd6:=h E9 AB
abbrev qGR:=k Kb (k Kb pd6)
lemma qGS:Aug 1 6 58 0 186 27 0:=matrix_leaf (by decide)
abbrev qGT:=e aD zX
lemma qGU:Aug 1 3 58 0 135 13 0:=matrix_leaf (by decide)
abbrev qGV:=j (h qGR qGR) (k qGS (k qGS (c (e qEH qGT) (b qGU qGU))))
lemma pd7:Aug 1 6 29 0 78 16 0:=matrix_leaf (by decide)
abbrev qGW:=q mX (b mX (a (b pd7 pd7) B7))
abbrev qGX:=B 12 qGV (D 6 qGW qGW)
abbrev rI2:=C 42 (F 26 (D 5 pd3 (d (F 5 J9 (F 5 J9 (F 5 J9 (D 5 J9 (D 5 qGG (r qGG (i (i (a (d mM bF) jI) (i jI (D 2 bV qGH))) (D 2 (a aD Qk) (v rI1 qGI))))))))) (a qGM qGM))) (D 13 qGQ qGQ)) (C 21 qGX qGX)
abbrev qGY:=B 73 qGD rI2
lemma qGZ:Aug 1 22 29 0 286 16 0:=matrix_leaf (by decide)
abbrev qG0:=c B6 (c pdL pdL)
abbrev qG1:=c B6 (c qG0 qG0)
abbrev qG2:=h qGB (c (k Qx (k Qx AB)) (b J8 J8))
lemma Kc:Aug 1 12 58 0 372 27 0:=matrix_leaf (by decide)
lemma qG3:Aug 1 3 58 0 114 20 0:=matrix_leaf (by decide)
lemma qG4:Aug 1 6 58 0 228 20 0:=matrix_leaf (by decide)
lemma rI3:Aug 1 3 46 0 51 29 0:=matrix_leaf (by decide)
lemma qG5:Aug 1 5 46 0 55 35 0:=matrix_leaf (by decide)
abbrev qG6:=D 5 (m rI3 (d (e (i cP RE) pvP) (a pCW (a aN D7)))) (r qG5 (r qG5 (j (e yW yW) Sm)))
lemma qG7:Aug 1 6 8 0 48 0 0:=matrix_leaf (by decide)
abbrev qG8:=c Zf (c u9 u9)
lemma rI4:Aug 1 7 46 0 175 21 0:=matrix_leaf (by decide)
abbrev pd8:=a aK aO
abbrev qG9:=a pd8 cD
lemma pd9:Aug 1 4 11 0 33 0 1:=matrix_leaf (by decide)
abbrev peA:=b pd9 (b pd9 pd9)
abbrev qHA:=e (e peA (a pCZ Ir)) (e peA (a (w b8 eZ) F6))
abbrev peB:=n wV bB
abbrev qHB:=f (c c7 peB) Ek
lemma rI5:Aug 1 2 46 0 19 37 0:=matrix_leaf (by decide)
abbrev qHC:=F 1 rvU (e Rb (F 1 pvU pvM))
abbrev qHD:=e Ro (a Rn oF)
lemma rI6:Aug 1 5 29 0 60 17 0:=matrix_leaf (by decide)
lemma qHE:Aug 1 6 14 0 28 0 4:=matrix_leaf (by decide)
abbrev Kd:=d k6 c3
abbrev qHF:=d mO f5
abbrev qHG:=a (a CQ Kd) qHF
abbrev qHH:=p qHG qHG
abbrev qHI:=x (j (b rI6 (a (n b4 oC) EK)) (h (b qHE pLS) (g (k hK QB) tS))) (l qHH qHH)
abbrev qHJ:=b OK OK
lemma qHK:Aug 1 2 29 0 48 5 0:=matrix_leaf (by decide)
lemma rI7:Aug 1 2 30 0 10 25 0:=matrix_leaf (by decide)
abbrev qHL:=e t0 t0
abbrev qHM:=m (a (d qHK qHK) (a qdH jY)) (i (a (a pu7 psH) hA) (v rI7 qHL))
abbrev qHN:=j (e (e mP (a pD0 Nn)) (e mP (a nP qHJ))) qHM
abbrev peC:=b qHN pd3
abbrev qHO:=v B9 (p B9 B9)
lemma qHP:Aug 1 6 14 0 24 10 0:=matrix_leaf (by decide)
abbrev qHQ:=F 6 (r pd5 pd5) (k qHO (b qHO (a (a (b qHP qHP) j1) (b Kb Kb))))
abbrev qHR:=D 6 mX (k mX mX)
abbrev qHS:=B 18 qGV (D 9 qHR qHR)
abbrev qHT:=B 6 pd0 pd0
lemma qHU:Aug 1 3 58 0 156 6 0:=matrix_leaf (by decide)
abbrev qHV:=c aT BR
lemma rI8:Aug 1 6 15 0 24 11 0:=matrix_leaf (by decide)
abbrev qHW:=k rI8 qoB
abbrev peD:=c BT BT
abbrev qHX:=h (b qyE (b qHV qHV)) (b qHW peD)
abbrev qHY:=k pd7 (h E9 Un)
abbrev qHZ:=q qHY qHY
abbrev qH0:=B 12 (j (h (v It (p It It)) (c (h aD j3) (a aD pE))) qHM) qHT
abbrev rI9:=G 376 (B 159 qGY qGY) (B 215 (B 75 qGD (B 55 (C 9 (b pd1 (a (b qGZ qGZ) qG1)) (j (h qG2 qG2) (k Kc (k Kc (c (c (e (i pdQ qF) (e c2 hJ)) (b qG3 qG3)) (b qG4 qG4)))))) (E 27 (C 12 (C 8 qG6 qG6) (r (h (s (E 1 Ak (g (a MQ aM) (n aJ (b qG7 qG7)))) qG8) (s (f (c cP cP) (f cC (f (a psX psX) prI))) qG8)) (x (B 1 rI4 (o pLF (a (e Rf (a (f d8 bC) gS)) (d qG9 qG9)))) (l qHA qHA)))) (B 14 (C 7 (j (i (e x7 (c (a UU kQ) tE)) (e NL NL)) (i (e puJ (c Rn (a pvW pvW))) (e qHB qHB))) (x (l (p rI5 (a Rh (a t8 cD))) (e qHC (e F9 pOP))) (l qHD qHD))) (E 7 qHI qHI))))) (B 119 (C 54 (F 32 (D 10 pd3 (r peC peC)) (D 16 qHQ qHQ)) (C 27 qHS qHS)) (B 76 (C 21 pd2 (C 9 qHT (B 9 Kc (B 9 Kc (j (h pd6 pd6) (c (e (i aD z3) (e aD t0)) (b qHU qHU))))))) (C 42 (C 24 (r qHN peC) (A 12 (D 6 qHX qHX) (D 6 qHZ qHZ))) (C 21 qH0 qH0)))))
abbrev qH1:=G 694 (G 459 (B 81 qFF qFF) (B 351 (B 72 pdU (B 36 pdU pdU)) (D 176 (B 84 (B 49 (C 21 pdX pdX) (B 21 (B 28 qFO (A 14 qFP qFP)) (B 21 qFO (C 7 (A 7 qFR qFR) (c (x (e qEZ (a pQ eS)) (i J4 J4)) (b qFS qFS)))))) (C 42 qFT qFT)) (D 88 qF4 qF4)))) rI9
lemma rSL:Aug 58 91 146 2630 0 0 0:=E 1315 qH1 qH1
lemma rJA:Aug 1 5 29 0 50 19 0:=matrix_leaf (by decide)
abbrev qH2:=a oL l3
abbrev peE:=t nO (t e1 (b pqO pqO))
abbrev qH3:=g Eb jP
abbrev peF:=h Yh (m sZ qBG)
lemma Ke:Aug 1 5 29 0 100 9 0:=matrix_leaf (by decide)
abbrev peG:=b Ke Ke
lemma qH4:Aug 1 5 29 0 45 20 0:=matrix_leaf (by decide)
abbrev qH5:=a rN kR
abbrev Ca:=d pB3 bT
abbrev qH6:=a Ca Ca
abbrev qH7:=c qH6 qH6
abbrev qH8:=j (b Ke peG) (h qH7 (k Ze Un))
lemma rJB:Aug 1 5 58 0 65 45 0:=matrix_leaf (by decide)
abbrev qH9:=r rJB (j (e J5 J5) qFU)
abbrev qIA:=D 5 qH9 qH9
abbrev qIB:=T 3 (d mK mK) (T 3 (d fX fX) (Z 3 3 0 (U (V (U (X 3 0 3 gX (V xT))))) (V (U Ao))))
abbrev qIC:=q qIB qIB
abbrev qID:=F 32 (A 11 (D 9 (v (d rJA (b qH2 qH2)) (i (a peE peE) (i peE (G 1 qH3 qH3)))) (D 6 (k (a (c cR qiG) YU) peF) (k peF peF))) (D 6 (F 5 (d Ke (b peG peG)) (d (r qH4 (m qGI (h mS j3))) (b qH4 (a oL qH5)))) (k qH8 qH8))) (B 12 (C 10 qIA qIA) (A 6 qIC qIC))
lemma rJC:Aug 1 7 11 0 49 4 0:=matrix_leaf (by decide)
lemma rJD:Aug 1 6 7 0 18 4 0:=matrix_leaf (by decide)
abbrev qIE:=h (b rJC (u c8 (u c8 T1))) (f (k rJD ZS) Hr)
lemma rJE:Aug 1 2 14 0 7 11 0:=matrix_leaf (by decide)
lemma Kf:Aug 1 3 14 0 6 12 0:=matrix_leaf (by decide)
abbrev qIF:=m Kf (q Kf (k Kf Xn))
abbrev qIG:=n bD pTD
lemma qIH:Aug 1 6 12 0 54 3 0:=matrix_leaf (by decide)
abbrev qII:=g yW (a qIG (b qIH qIH))
lemma peH:Aug 1 7 11 0 56 3 0:=matrix_leaf (by decide)
abbrev qIJ:=c tJ i9
lemma rJF:Aug 1 15 23 0 165 12 0:=matrix_leaf (by decide)
lemma qIK:Aug 1 11 15 0 99 6 0:=matrix_leaf (by decide)
abbrev qIL:=B 9 (l pLI (e qII qII)) (h (s (s (b peH (b peH peH)) (s YO qIJ)) (c (g j3 Vf) (d BT BT))) (k rJF (s (b qIK qIK) (c pM Vm))))
abbrev qIM:=u aK c3
lemma rJG:Aug 1 2 12 0 7 9 0:=matrix_leaf (by decide)
abbrev qIN:=l (a (a qIM qIM) (a (d rJG (Z 1 0 0 (U (V bY)) aW)) tE)) (e (e F9 (a A1 oD)) qHC)
lemma rJH:Aug 1 14 46 0 364 20 0:=matrix_leaf (by decide)
abbrev qIO:=p Gm Gm
lemma qIP:Aug 1 7 46 0 259 9 0:=matrix_leaf (by decide)
lemma peI:Aug 1 11 29 0 198 11 0:=matrix_leaf (by decide)
lemma peJ:Aug 1 6 29 0 108 11 0:=matrix_leaf (by decide)
abbrev qIQ:=b peJ peJ
abbrev qIR:=b peJ qIQ
abbrev qIS:=c (h qH7 qHW) qIR
lemma qIT:Aug 1 3 29 0 33 18 0:=matrix_leaf (by decide)
lemma rJI:Aug 1 3 4 0 6 1 1:=matrix_leaf (by decide)
lemma rJJ:Aug 1 6 14 0 36 8 0:=matrix_leaf (by decide)
abbrev qIU:=a Z0 (g hK j2)
abbrev qIV:=l (c (p (e Gy (a mM puC)) (a (p fY qiI) ZY)) (a (b rJJ qmS) eV)) (o qIU qIU)
abbrev qIW:=E 8 (E 5 (j (b peI (b peI peI)) qIS) (j (c (v qIT (v qIT (e (e wU YP) (e (a d3 (d rJI aE)) YP)))) qIR) qIS)) (E 4 qIV qIV)
abbrev qIX:=n wC C2
abbrev peK:=e mP (a A2 Nn)
lemma qIY:Aug 1 2 29 0 46 6 0:=matrix_leaf (by decide)
lemma qIZ:Aug 1 2 15 0 26 2 0:=matrix_leaf (by decide)
lemma rJK:Aug 1 2 14 0 4 12 0:=matrix_leaf (by decide)
abbrev qI0:=i (a (F 1 rJK Iq) hA) (v Xk (i dY z3))
abbrev Kg:=m (a (d qIY qIY) (a cR (d qIZ qIZ))) qI0
abbrev qI1:=y (j (e (e mP (e xZ qIX)) peK) Kg) (j Kg Kg)
lemma qI2:Aug 1 22 29 0 396 11 0:=matrix_leaf (by decide)
abbrev qI3:=b qI1 (a qG1 (b qI2 qI2))
abbrev Kh:=B 11 qI3 qI3
lemma rJL:Aug 1 6 58 0 132 36 0:=matrix_leaf (by decide)
lemma rJM:Aug 1 2 16 1 15 0 0:=matrix_leaf (by decide)
abbrev Ki:=d rJM l5
abbrev qI4:=T 1 aT Ki
abbrev vI:=e pa0 qI4
abbrev qI5:=v vI (p vI vI)
abbrev qI6:=j qI5 qI5
abbrev peL:=B 6 qI6 qI6
abbrev Kj:=o vI vI
abbrev Kk:=l vI Kj
abbrev peM:=z (l Kj Kj) (j Kj Kk)
abbrev qI7:=B 18 peM (B 9 peM peM)
abbrev qI8:=C 54 (D 24 (B 12 (y (B 9 rJL (h (h qv5 (h zZ (f pCE Mv))) (h qv6 (h zZ qp4)))) (h J7 J7)) peL) (B 12 peL peL)) (B 27 qI7 qI7)
lemma Cb:Aug 1 5 58 0 165 25 0:=matrix_leaf (by decide)
abbrev qI9:=b Cb Cb
abbrev qJA:=b qI9 qI9
lemma rJN:Aug 1 9 58 0 46 53 0:=matrix_leaf (by decide)
lemma peN:Aug 1 4 16 0 32 0 2:=matrix_leaf (by decide)
abbrev qJB:=b peN peN
abbrev qJC:=a H2 qJB
lemma rJO:Aug 1 2 15 0 14 8 0:=matrix_leaf (by decide)
abbrev qJD:=i Al (v rJO qoK)
abbrev qJE:=x (D 2 qJC qJC) (B 2 qJD qJD)
abbrev qJF:=u nM gA
lemma peO:Aug 1 5 15 0 45 0 2:=matrix_leaf (by decide)
lemma peP:Aug 1 11 58 0 275 33 0:=matrix_leaf (by decide)
abbrev qJG:=b peP peP
abbrev qJH:=k (h (v qK (p qK qK)) (c (h mS QB) (a aD pI))) Kk
abbrev qJI:=D 9 qJH qJH
abbrev qJJ:=k Kk Kk
lemma rJP:Aug 1 5 15 0 0 0 5:=matrix_leaf (by decide)
lemma rJQ:Aug 1 5 15 0 0 15 0:=matrix_leaf (by decide)
abbrev qJK:=o qK qK
abbrev peQ:=A 5 (c (j (e pD5 l6) (h pdQ j3)) (a pyI (b rJP rJQ))) (j qJK (l qK qJK))
abbrev qJL:=b Kg (a B7 qIQ)
abbrev qJM:=q qJL qJL
lemma peR:Aug 1 8 29 0 88 18 0:=matrix_leaf (by decide)
abbrev qJN:=b peR (b peR peR)
abbrev qJO:=b B7 B7
lemma qJP:Aug 1 10 15 0 20 13 0:=matrix_leaf (by decide)
lemma qJQ:Aug 1 10 29 0 60 23 0:=matrix_leaf (by decide)
lemma rJR:Aug 1 4 14 0 24 8 0:=matrix_leaf (by decide)
lemma rJS:Aug 1 4 15 0 12 12 0:=matrix_leaf (by decide)
abbrev qJR:=h (d rJR (d o6 o6)) (k rJS (m pG FR))
abbrev qJS:=h qJR qJR
abbrev qJT:=C 15 (y qJM qJM) (C 15 (a (b qJN qJN) (d qJO qJO)) (B 15 (a (a (f (b TI TI) s2) (b qJP qJP)) (b qJQ qJQ)) (C 9 qJS (F 6 qI0 qJS))))
abbrev qJU:=B 54 (B 78 (z (C 16 (d qJA qJA) (B 16 rJN (A 8 qJE qJE))) (c (F 5 Cb (D 5 Cb (r Cb (i (h (a n1 n1) (h n1 (u (Z 0 0 3 (U (V (U CP))) HJ) gA))) (a (e qJF qJF) (b peO QS)))))) (b peP (b qJG qJG)))) (C 42 (C 18 qJI qJI) (C 30 (D 6 qJJ qJJ) (B 20 peQ (B 10 peQ peQ))))) (B 27 qJT qJT)
abbrev qJV:=E 306 (D 210 (D 55 (B 22 Kh Kh) (B 33 Kh (B 22 qI1 Kh))) (B 105 qI8 qI8)) (D 153 qJU qJU)
abbrev qJW:=D 615 qJV qJV
lemma rSM:Aug 58 92 147 2659 0 0 0:=L 2460 (E 91 (C 54 qID qID) (B 32 (E 29 (C 18 (A 6 (j qIE qIE) (s (b (j (g rJE p6I) qsM) (b IL pD1)) (c (k mR (k mR (m Kf qIF))) (a Hr Hr)))) qIL) (C 18 (B 7 (l qIN qIN) (B 7 rJH (c (x pIW (i qIO qIO)) (b qIP qIP)))) qIL)) (B 16 qIW qIW))) (E 1230 qJW qJW)
lemma rJT:Aug 1 21 59 0 609 30 0:=matrix_leaf (by decide)
lemma qJX:Aug 1 16 21 0 224 7 0:=matrix_leaf (by decide)
abbrev qJY:=b qJX qJX
lemma qJZ:Aug 1 7 21 0 98 7 0:=matrix_leaf (by decide)
abbrev qJ0:=y Aa (h NV (H 3 eC (c eH cY)))
abbrev qJ1:=c l6 p1E
abbrev qJ2:=E 5 (o qJ1 qJ1) (z (g l4 FA) GX)
lemma rJU:Aug 1 24 59 0 696 30 0:=matrix_leaf (by decide)
lemma rJV:Aug 1 2 59 0 22 48 0:=matrix_leaf (by decide)
abbrev Cc:=e a6 c7
abbrev qJ3:=D 2 rJV (e (e aS Cc) Jm)
abbrev qJ4:=l qJ3 qJ3
abbrev qJ5:=x qJ4 qJ4
lemma rJW:Aug 1 45 59 0 1305 30 0:=matrix_leaf (by decide)
lemma rJX:Aug 1 11 59 0 319 30 0:=matrix_leaf (by decide)
lemma rJY:Aug 1 2 59 0 58 30 0:=matrix_leaf (by decide)
lemma rJZ:Aug 1 3 59 0 87 30 0:=matrix_leaf (by decide)
abbrev peS:=q rJZ (a ZX (a a2 a2))
abbrev peT:=q peS peS
abbrev qJ6:=y (q (v rJY (a qEK (d QC QC))) peS) peT
abbrev qJ7:=B 11 rJX qJ6
lemma rJ0:Aug 1 23 59 0 667 30 0:=matrix_leaf (by decide)
abbrev peU:=B 45 (C 16 (B 14 rJT (A 14 (f (c qxU pE6) qJY) (E 7 (C 7 (b qJZ qJZ) qJ0) qJ2))) (B 16 rJU (C 8 qJ5 qJ5))) (B 45 rJW (C 23 (C 11 qJ7 qJ7) (B 23 rJ0 (C 12 qJ6 (y peT peT)))))
lemma rJ1:Aug 1 3 45 0 75 20 0:=matrix_leaf (by decide)
lemma rJ2:Aug 1 3 45 0 15 40 0:=matrix_leaf (by decide)
abbrev peV:=D 4 (g rJ1 (b rJ2 (a F5 (b rvV rvW)))) (i (i Gk (p Qy Qy)) pH2)
lemma rJ3:Aug 1 8 45 0 135 0 5:=matrix_leaf (by decide)
abbrev Cd:=b jX jX
abbrev Kl:=d jX Cd
abbrev qJ8:=f (u f8 MV) (d Kl Kl)
lemma qJ9:Aug 1 3 23 0 21 16 0:=matrix_leaf (by decide)
abbrev qKA:=C 9 (x peV peV) (z peV (r rJ3 (h (e qJ8 qJ8) (c (h QZ (a oW w1)) (d qJ9 (b qJ9 pv8))))))
lemma qKB:Aug 1 2 22 0 44 0 0:=matrix_leaf (by decide)
lemma qKC:Aug 1 2 11 0 22 0 0:=matrix_leaf (by decide)
abbrev qKD:=d qKC qKC
abbrev peW:=a (d qKB qKB) (a qKD iK)
abbrev peX:=d F4 F4
abbrev qKE:=c peX peX
abbrev qKF:=d vB vB
abbrev peY:=o qJ qJ
abbrev qKG:=a (d kI dE) aV
abbrev qKH:=e peY (e w2 qKG)
abbrev qKI:=m vB qKH
abbrev qKJ:=a H9 (a pt4 pt4)
abbrev peZ:=f wN aV
lemma rJ4:Aug 1 4 5 1 9 1 0:=matrix_leaf (by decide)
lemma rJ5:Aug 1 2 5 0 2 0 2:=matrix_leaf (by decide)
abbrev qKK:=S 0 i2 fL
abbrev qKL:=f dI nE
abbrev qKM:=g (T 1 aT qKK) (a hR (a qKL qKL))
abbrev qKN:=a p4 p4
abbrev qKO:=c (D 5 Zh (i (h M4 Fj) (p hJ hJ))) (d qKN qKN)
lemma qKP:Aug 1 4 15 0 40 5 0:=matrix_leaf (by decide)
abbrev pe0:=F 5 l4 GX
abbrev qKQ:=z (b qKP qKP) pe0
abbrev qKR:=b qKQ (c f5 (c pDV pDV))
abbrev Km:=d p1 j4
abbrev qKS:=z (g p1 Km) qoC
abbrev pe1:=E 36 (B 17 qKA qKA) (B 30 (B 6 (c (c (g peW (d peW F4)) (g F4 (g peW peX))) (c qKE qKE)) (s (j (c pd4 (c qKF qKF)) (c qKI qKJ)) (l (c (a (e (g p0 peZ) (f (b rJ4 N0) (g pvQ (d rJ5 dB)))) Ti) qKJ) (o qKM qKM)))) (E 15 (C 10 qKO (A 5 qKR qKR)) (C 10 qKO (r qKS qKS))))
lemma rJ6:Aug 1 3 22 0 15 17 0:=matrix_leaf (by decide)
abbrev qKT:=e zO sC
lemma pe2:Aug 1 7 22 0 119 5 0:=matrix_leaf (by decide)
lemma pe3:Aug 1 7 14 0 77 3 0:=matrix_leaf (by decide)
lemma rJ7:Aug 1 3 21 0 39 8 0:=matrix_leaf (by decide)
abbrev qKU:=a Ng Ng
lemma rJ8:Aug 1 3 45 0 33 34 0:=matrix_leaf (by decide)
lemma rJ9:Aug 1 2 22 0 16 14 0:=matrix_leaf (by decide)
abbrev Kn:=q rJ8 (e (D 2 rwO (v rJ9 (e hD hD))) (a qj2 pvK))
abbrev qKV:=j Kn Kn
abbrev qKW:=y (m (a (d rJ7 pA9) (a qKU qKU)) Kn) qKV
lemma pe4:Aug 1 3 45 0 102 11 0:=matrix_leaf (by decide)
abbrev Ko:=E 18 (C 9 (h (c (m (b rJ6 F5) (d qKT F5)) (b pe2 (b pe2 pe2))) (s (c (d Bs Bs) (b pe3 (b pe3 pe3))) (f (c Xg Gt) p1J))) qKW) (C 9 qKW (y (m (d pe4 (b pe4 pe4)) Kn) qKV))
abbrev qKX:=B 33 Ko Ko
abbrev qKY:=B 66 qKX qKX
abbrev pe5:=g x8 pD2
abbrev qKZ:=g (a (a h5 zW) (d pAZ pvV)) (d pe5 pe5)
lemma pe6:Aug 1 7 11 0 63 2 0:=matrix_leaf (by decide)
abbrev qK0:=s (b pe6 (b pe6 pe6)) (s (f gJ gJ) qIJ)
abbrev qK1:=b tZ (n bB OH)
lemma pe7:Aug 1 3 15 0 33 4 0:=matrix_leaf (by decide)
abbrev qK2:=d pe7 (b pe7 pe7)
abbrev qK3:=c Ca Ca
lemma pe8:Aug 1 6 8 0 6 7 0:=matrix_leaf (by decide)
lemma vJ:Aug 1 3 15 0 24 7 0:=matrix_leaf (by decide)
abbrev qK4:=d vJ (b vJ vJ)
abbrev qK5:=f (j (b IU Yw) (h qK3 (k pe8 Qw))) (c pcB (d qK4 qK4))
abbrev qK6:=A 6 (s (o qKZ qKZ) (f qK0 (c qK1 (d qK2 qK2)))) (s qK5 qK5)
abbrev qK7:=B 11 qK6 qK6
lemma pe9:Aug 1 3 59 0 66 37 0:=matrix_leaf (by decide)
lemma pfA:Aug 1 6 59 0 222 22 0:=matrix_leaf (by decide)
abbrev qK8:=c (m pe9 (m pe9 (q pe9 (i (e aD hJ) qHL)))) (b pfA (b pfA pfA))
abbrev pfB:=b Jj (a cO cO)
abbrev qK9:=a (p qFY (e jU (a Ra c3))) pfB
abbrev qLA:=p qK9 qK9
abbrev qLB:=l qLA qLA
abbrev qLC:=C 8 (k qK8 qK8) (B 4 qLB qLB)
abbrev qLD:=f wC aV
abbrev qLE:=e mP (e xZ qLD)
lemma pfC:Aug 1 8 29 0 120 14 0:=matrix_leaf (by decide)
abbrev qLF:=v (a (e wT (O 1 dK (d vZ m8))) (g mO p4)) (b (o qLE qLE) (b pfC (b pfC pfC)))
lemma rKA:Aug 1 5 23 0 20 19 0:=matrix_leaf (by decide)
abbrev qLG:=a pr0 nO
abbrev qLH:=a qLG (g fM (b rwE rwF))
abbrev qLI:=D 2 (b rKA (a OH (b rwR rwS))) (B 1 qLH qLH)
abbrev pfD:=b oO dA
lemma pfE:Aug 1 22 30 0 330 15 0:=matrix_leaf (by decide)
lemma qLJ:Aug 1 12 15 0 108 6 0:=matrix_leaf (by decide)
abbrev qLK:=c j2 eV
abbrev qLL:=b (f (c qe8 Vm) (b qLJ qLJ)) (f qLK (c eV eV))
lemma qLM:Aug 1 5 59 0 185 22 0:=matrix_leaf (by decide)
abbrev pfF:=e l9 vH
abbrev qLN:=y (b qLM qLM) (h (l pfF (o pfF pfF)) (c (e pC8 pB6) (a pI pI)))
lemma qLO:Aug 1 23 59 0 851 22 0:=matrix_leaf (by decide)
abbrev qLP:=D 180 (B 132 qKY qKY) (B 108 (C 28 (B 22 qK7 qK7) (B 14 qLC qLC)) (B 78 (E 15 (E 9 (j qLF qLF) (E 5 (l qLI qLI) (E 5 (c (d dA pfD) (d tZ YI)) (c (d (r oO IZ) pfD) qk9)))) (E 6 (B 9 (b pfE pfE) (B 9 pfE (y (j (a (b Z1 qs7) (g qg9 Pk)) Ka) (j Ka Ka)))) (s qLL qLL))) (B 45 Ko (B 33 (c (y qLN qLN) (b qLO qLO)) Ko))))
abbrev qLQ:=D 888 (B 290 (E 70 peU pe1) (E 150 (B 70 pe1 pe1) (B 75 peU peU))) (G 444 qLP qLP)
lemma rSN:Aug 59 90 146 2646 0 0 0:=E 1323 qLQ qLQ
lemma qLR:Aug 1 12 30 0 96 22 0:=matrix_leaf (by decide)
abbrev qLS:=b (c (j cO J1) YB) (c peD peD)
abbrev qLT:=d pG cO
abbrev vK:=g (b hK hK) qLT
abbrev qLU:=b (E 5 (f n1 n1) (z lB (h TC oW))) (c vK vK)
abbrev qLV:=c (m uT (q uT qtU)) qK1
abbrev qLW:=a (O 1 wM C6) qBD
abbrev qLX:=a vK vK
lemma pfG:Aug 1 5 30 0 75 15 0:=matrix_leaf (by decide)
abbrev qLY:=b pfG pfG
abbrev qLZ:=c (c J1 eS) YB
lemma rKB:Aug 1 12 30 0 111 21 0:=matrix_leaf (by decide)
abbrev qL0:=c Op Op
abbrev qL1:=e (f (c (D 2 sN (e dM dM)) Op) qL0) (f (c Ru pO) qL0)
lemma qL2:Aug 1 6 30 0 36 24 0:=matrix_leaf (by decide)
abbrev qL3:=k qL2 (c (e pC8 zX) (a u7 u7))
abbrev Kp:=a (w rC w9) Bx
lemma rKC:Aug 1 7 12 0 35 7 0:=matrix_leaf (by decide)
abbrev qL4:=s (b rKC AS) (j pu2 (a pBE (g h6 nX)))
abbrev pfH:=t eA C5
abbrev qL5:=X 9 0 0 (V pU) pU
abbrev qL6:=d (W 0 FR f4) (d s0 s0)
abbrev pfI:=h qL6 qL6
lemma rKD:Aug 1 10 24 0 60 18 0:=matrix_leaf (by decide)
abbrev qL7:=b pHG iZ
abbrev qL8:=E 1 qL7 qL7
abbrev qL9:=w prE px9
abbrev qMA:=E 1 qL9 qL9
abbrev qMB:=i qMA qMA
abbrev qMC:=D 8 (B 4 (k rKD (j (a pb2 oF) (j (a cD iL) (e (e yE yE) (a MS eE))))) (i qL8 qL8)) (B 4 qMB qMB)
lemma pfJ:Aug 1 6 30 0 48 22 0:=matrix_leaf (by decide)
abbrev pfK:=D 6 (k pfJ (k pfJ (k pfJ (j Ur (e (o vH vH) (e kS (a nF d4))))))) pfI
lemma rKE:Aug 1 11 30 0 165 15 0:=matrix_leaf (by decide)
abbrev qMD:=k rKE (j (a QS QS) Hu)
lemma rKF:Aug 1 4 16 0 48 0 1:=matrix_leaf (by decide)
lemma qME:Aug 1 4 16 0 48 4 0:=matrix_leaf (by decide)
abbrev pfL:=a (a (F 1 Hk qtE) (b rKF qME)) Km
abbrev pfM:=S 0 (S 0 a1 aW) hS
lemma rKG:Aug 1 2 30 0 16 22 0:=matrix_leaf (by decide)
abbrev qMF:=D 5 (c (a bL zQ) pfM) (D 2 (e (p qJ qJ) (e kS pZU)) (v rKG (e hJ Jd)))
lemma Ce:Aug 1 6 60 0 198 27 0:=matrix_leaf (by decide)
abbrev qMG:=D 9 Ce (B 9 Ce (A 4 (d (i qnM (p Fu Fu)) (g BM Us)) (h (u (t nF h9) (u Dg Dd)) (a (k P0 SS) (u nU Dd)))))
abbrev qMH:=C 18 (D 15 (v pfL (p pfL pfL)) (D 10 (i (c pC6 (a jR jR)) (F 1 (a vH bL) (e hA (a WV uM)))) (A 5 qMF qMF))) (D 9 qMG qMG)
abbrev pfN:=a d0 bL
abbrev pfO:=a (T 1 aT (a i2 fL)) p1
lemma pfP:Aug 1 4 60 0 132 27 0:=matrix_leaf (by decide)
abbrev qMI:=b pfP pfP
lemma rKH:Aug 1 3 15 0 9 12 0:=matrix_leaf (by decide)
abbrev qMJ:=d rKH s0
abbrev qMK:=m (a qMJ qMJ) (d pXL (d BL BL))
abbrev qML:=y (g pfP (d qMI qMI)) (h qMK qMK)
lemma qMM:Aug 1 2 30 0 50 5 0:=matrix_leaf (by decide)
lemma rKI:Aug 1 3 60 0 99 27 0:=matrix_leaf (by decide)
lemma rKJ:Aug 1 6 30 0 54 21 0:=matrix_leaf (by decide)
lemma qMN:Aug 1 3 30 0 48 14 0:=matrix_leaf (by decide)
abbrev qMO:=c Br ZY
abbrev qMP:=m rKI (a (k rKJ (c (a qE9 eS) (b qMN qMN))) (a qMO qMO))
abbrev qMQ:=F 6 (k Ce (k Ce (k Ce (m (a j4 (d qMM qMM)) (e (e Zz (a Ew uM)) (e hA (a (u gP cW) uM))))))) (k qMP qMP)
abbrev qMR:=d BS BS
abbrev qMS:=c f4 f4
abbrev Kq:=d (b AB qMS) (d eV eV)
abbrev qMT:=s Kq Kq
abbrev qMU:=E 12 (y (d (b qKI Zi) qMR) (h Kq Kq)) (E 6 qMT qMT)
abbrev qMV:=B 21 qMU qMU
abbrev qMW:=B 42 qMV qMV
lemma pfQ:Aug 1 10 15 0 90 6 0:=matrix_leaf (by decide)
abbrev qMX:=b pfQ pfQ
abbrev qMY:=a mW qMX
lemma qMZ:Aug 1 5 30 0 100 10 0:=matrix_leaf (by decide)
lemma qM0:Aug 1 8 15 0 80 5 0:=matrix_leaf (by decide)
abbrev pfR:=c FB (b qM0 qM0)
abbrev qM1:=a pfR pfR
abbrev qM2:=c (e c8 (n wC cJ)) (g l4 pQD)
lemma qM3:Aug 1 7 11 0 33 0 4:=matrix_leaf (by decide)
abbrev qM4:=s (b qM3 (b qM3 pCG)) (W 0 (d (h gI kY) (b NZ NZ)) Gk)
lemma rKK:Aug 1 15 22 0 195 9 0:=matrix_leaf (by decide)
abbrev pfS:=n eZ rR
abbrev qM5:=i pfS (i q5 (G 1 h5 h5))
abbrev qM6:=r rKK (x (g (p QA (a (a nM kQ) Rb)) (a lB qs8)) (l qM5 qM5))
abbrev qM7:=E 5 (s qM4 qM4) qM6
abbrev qM8:=a At At
abbrev qM9:=e (o sY sY) (a nV Ea)
abbrev qNA:=c qM9 (c Fp Fp)
lemma rKL:Aug 1 2 44 0 22 33 0:=matrix_leaf (by decide)
abbrev qNB:=g hL At
lemma qNC:Aug 1 2 44 0 66 11 0:=matrix_leaf (by decide)
abbrev qND:=l (y (c (e (e g1 g1) Ri) qM8) (h qNA qNA)) (l (g rKL (a qNB qNB)) (l qM8 (D 2 (d qNC qNC) (e yV yV))))
abbrev qNE:=B 44 (E 5 (s (j qMY qL1) (j qMY (c (m BL qoL) (g BL Jk)))) (E 2 (c (j (b qMZ qMZ) (c (e qF pB6) (b BM BM))) qM1) (l qM1 (e qM2 qM2)))) (E 22 (E 11 qM7 qM7) (B 11 qND qND))
abbrev qNF:=B 55 qNE qNE
abbrev Cf:=b xW D3
abbrev qNG:=g xW (d Cf Cf)
abbrev qNH:=d xW Cf
abbrev qNI:=s (b qNG qNG) (d (k pAU PS) (d qNH qNH))
lemma qNJ:Aug 1 4 22 0 72 4 0:=matrix_leaf (by decide)
abbrev qNK:=b qNJ qNJ
abbrev qNL:=a wX Ea
abbrev qNM:=o qNL qNL
abbrev qNN:=i qNM qNM
lemma qNO:Aug 1 15 22 0 154 0 8:=matrix_leaf (by decide)
abbrev qNP:=b qNO qNO
abbrev Kr:=r (s qNI qNI) (b (x (c (a g1 cP) qNK) qNN) (b qNP qNP))
abbrev qNQ:=E 11 Kr Kr
lemma rKM:Aug 1 4 22 0 66 0 1:=matrix_leaf (by decide)
abbrev qNR:=b rKM (d hL hL)
abbrev qNS:=d qNR qNR
abbrev qNT:=f (d DP Mn) Ao
abbrev qNU:=e qNT qNT
lemma rKN:Aug 1 6 44 0 44 0 5:=matrix_leaf (by decide)
lemma rKO:Aug 1 6 22 0 24 18 0:=matrix_leaf (by decide)
abbrev Cg:=S 0 hD iO
abbrev qNV:=f (f q0 q0) (c b7 b7)
abbrev qNW:=C 7 (d (i pEZ pEZ) (a qNS qNS)) (q (i qNU qNU) (k rKN (a (k rKO (l Cg (o Cg Cg))) (a qNV qNV))))
lemma qNX:Aug 1 2 22 0 34 5 0:=matrix_leaf (by decide)
abbrev qNY:=d yV hL
abbrev qNZ:=e qNY (F 1 rzQ (a Rm Rb))
abbrev qN0:=l qNZ qNZ
abbrev qN1:=E 1 Ar p2R
abbrev qN2:=a (f cF aG) c3
abbrev qN3:=l l3 (o qN2 qN2)
abbrev qN4:=E 2 qN3 qN3
lemma qN5:Aug 1 6 44 0 180 14 0:=matrix_leaf (by decide)
lemma qN6:Aug 1 3 44 0 90 14 0:=matrix_leaf (by decide)
abbrev qN7:=b qN6 qN6
abbrev pfT:=e sC sC
abbrev Ch:=a (a bE bF) bW
abbrev qN8:=e pfT Ch
abbrev qN9:=j (A 4 qN4 qN4) (j (b qN5 qN5) (j qN7 (c qN8 qN7)))
abbrev qOA:=B 22 (C 9 (x (m (a hL (d qNX qNX)) (e (D 2 g2 (e sY eK)) (e cA (a pu7 cZ)))) qN0) (x (i (c qM9 (b ry9 rzH)) (e qN1 qN1)) qN0)) (B 11 qN9 qN9)
abbrev qOB:=H 3 kJ g6
abbrev qOC:=q (k (a cX (b pwN pwN)) (h qcO (m oT qOB))) (h (b WM WM) (Z 9 3 0 (U (V (U qb2))) (V (U (d DQ DQ)))))
abbrev qOD:=D 6 qOC qOC
lemma pfU:Aug 1 3 30 0 75 5 0:=matrix_leaf (by decide)
abbrev qOE:=d pfU (b pfU pfU)
abbrev qOF:=b (m jR qBK) (b FP pBZ)
abbrev qOG:=c FR qLT
abbrev qOH:=d (k (a cX (b pe8 pe8)) qOG) (b Kp Kp)
abbrev qOI:=D 15 (A 12 qOD qOD) (D 6 (D 6 (b (j pd4 qKH) (c qOE qOE)) (h qOF qOF)) (h qOH qOH))
abbrev pfV:=G 462 (D 168 (D 111 (A 63 (B 33 (C 15 (B 6 (B 9 (b qLR qLR) (y (m Jl (q z2 pC6)) (h pDP pDP))) (h qLS qLS)) (D 5 (A 5 qLU qLU) (b (i qLV (o qLW qLW)) (c qLX qLX)))) (B 21 (B 6 (y (c qLY (a YC YC)) (h qLZ qLZ)) (j (k rKB qL1) (c qL3 (a Kp Kp)))) (C 12 (h (k qL4 qL4) (s (b p84 (u pfH (t pfH pfH))) (d (b Ob pKA) (a qL5 qL5)))) (y pfI pfI)))) (B 33 (E 15 qMC qMC) (C 15 (D 9 pfK pfK) (D 6 pfK (k qMD qMD))))) (D 39 (B 36 qMH qMH) (D 18 (B 12 (j (h (l pfN (o pfN pfN)) (c Je (a pE pE))) (v pfO (p pfO pfO))) (B 6 qML qML)) (B 9 qMQ qMQ)))) (E 84 qMW qMW)) (D 242 (B 110 qNF qNF) (B 154 (E 44 (E 22 qNQ qNQ) (C 22 (A 11 Kr Kr) (B 11 qNW qNW))) (E 78 (B 38 qOA qOA) (E 39 qOI qOI))))
lemma rSO:Aug 60 87 144 2601 0 0 0:=L 1734 pfV (G 867 pfV pfV)
lemma qOJ:Aug 1 2 22 0 28 8 0:=matrix_leaf (by decide)
abbrev Ci:=a (a iJ pDG) (d qOJ qOJ)
abbrev qOK:=S 0 aW dP
abbrev qOL:=a (a (c (T 1 aW F7) pCJ) pEC) (g Ci (W 0 (S 0 qOK qOK) Ci))
lemma qOM:Aug 1 6 44 0 144 20 0:=matrix_leaf (by decide)
abbrev qON:=a (b qOM qOM) (g Ci (d Ci Ci))
abbrev pfW:=a (S 0 pE2 g2) (a So So)
abbrev pfX:=f h8 nH
abbrev pfY:=g fI (c oM oM)
lemma qOO:Aug 1 4 22 0 88 0 0:=matrix_leaf (by decide)
abbrev Ks:=S 0 eK iO
abbrev qOP:=l (a cA (g rvY pvF)) (p Ks Ks)
lemma rKP:Aug 1 3 44 1 86 0 0:=matrix_leaf (by decide)
lemma rKQ:Aug 1 3 44 0 87 15 0:=matrix_leaf (by decide)
abbrev qOQ:=a F9 F9
abbrev qOR:=d hE hE
lemma rKR:Aug 1 2 22 0 8 18 0:=matrix_leaf (by decide)
abbrev qOS:=i cP pBO
abbrev qOT:=l (a qOR qOR) (v rKR qOS)
lemma Cj:Aug 1 3 88 0 45 73 0:=matrix_leaf (by decide)
abbrev qOU:=a g1 bW
abbrev pfZ:=e (e qOU qOU) (a Ch (a mB mB))
abbrev qOV:=q pfZ pfZ
abbrev pf0:=C 12 (m Cj (m Cj (m Cj (q Cj (k Cj pfZ))))) (y qOV qOV)
abbrev qOW:=B 15 (A 5 (x (a (a (f pfX (f prD cW)) pfY) (c k9 (b qOO qOO))) (i qOP qOP)) (x (c (b rKP rKQ) (a qOQ qOQ)) (i qOT qOT))) pf0
abbrev qOX:=C 15 pf0 pf0
abbrev qOY:=B 30 qOX qOX
abbrev pf1:=a eC pxN
lemma rKS:Aug 1 7 11 0 22 0 5:=matrix_leaf (by decide)
lemma Kt:Aug 1 5 30 0 35 23 0:=matrix_leaf (by decide)
abbrev Ku:=r (r (l (a pf1 dA) (c (e Cc Cc) (c pDR pDR))) (i (j pfD qOG) (E 2 (b rKS pfY) (l (d Rc Rc) (B 2 ryA (p hD hD)))))) (g (D 5 Kt (r Kt (r Kt (r Kt (j (e d0 d0) Je))))) (b Z4 qMR))
abbrev qOZ:=D 12 Ku Ku
abbrev Kv:=c t8 t8
lemma pf2:Aug 1 7 11 0 55 0 2:=matrix_leaf (by decide)
abbrev qO0:=b pf2 (b pf2 pf2)
abbrev qO1:=k (E 2 (c u6 pDN) (f (f p7K jK) (c Kv Kv))) (j (a (g E2 (f MC prA)) qO0) (m (b rzS (a oG iP)) (g (e pBO g1) (a xJ puG))))
abbrev pf3:=g p2 p4
abbrev pf4:=g p2 qMS
abbrev qO2:=f Y4 (c pf3 pf4)
lemma rKT:Aug 1 15 22 0 88 0 11:=matrix_leaf (by decide)
abbrev qO3:=e lM c7
lemma Kw:Aug 1 11 15 0 66 9 0:=matrix_leaf (by decide)
abbrev qO4:=G 47 (D 24 qOZ qOZ) (B 23 (C 12 Ku Ku) (B 13 (E 5 qO1 qO1) (B 13 (f qO2 qO2) (E 6 (B 7 rKT (s (x l3 (x fV (l qO3 qO3))) (j l3 Zf))) (s (k Kw (j pf1 (j fV QH))) (j (g qD qoX) (m (a cI oM) (a QL lR))))))))
lemma hV:Aug 1 5 15 0 35 8 0:=matrix_leaf (by decide)
abbrev Kx:=d hV (b hV (b hV Fz))
abbrev qO5:=D 5 (c Kx Kx) qnO
abbrev pf5:=L 4 CW Uy
lemma Ky:Aug 1 7 11 0 44 0 3:=matrix_leaf (by decide)
abbrev pf6:=b Ky Ky
lemma Ck:Aug 1 5 22 0 35 15 0:=matrix_leaf (by decide)
lemma rKU:Aug 1 2 22 0 4 20 0:=matrix_leaf (by decide)
abbrev pf7:=g gV (b ryO ryP)
abbrev qO6:=u NE pf7
abbrev qO7:=b qO6 qO6
abbrev qO8:=w (d (f wD e2) (b Fo kU)) (b NR (t pvR pvR))
abbrev qO9:=g qE dY
lemma rKV:Aug 1 3 30 0 27 21 0:=matrix_leaf (by decide)
lemma rKW:Aug 1 8 30 0 128 14 0:=matrix_leaf (by decide)
abbrev qPA:=F 1 lN PF
abbrev qPB:=e hR (a qPA DC)
abbrev qPC:=r (j (a (a pfX prI) qO9) (c (a Uo fU) (a fU dY))) (l (k rKV (e z3 hJ)) (B 2 rKW (o qPB qPB)))
lemma rKX:Aug 1 11 15 0 75 0 6:=matrix_leaf (by decide)
abbrev qPD:=b (x (c qOS qNK) qNN) (f (b rKX (g bK mW)) (c vK eV))
abbrev qPE:=E 30 (E 10 (E 5 qO5 qO5) (D 5 (d (a (f (D 5 x2 (r x2 (f pf5 n0))) DB) (b Ky (b pf6 pf6))) (g Ck (d Ck (b Ck (b Ck (b Ck (a EI p8Y))))))) (D 2 (d (d (m rKU (h aA Q9)) (a pfS pfS)) (a qO7 qO7)) (e qO8 qO8)))) (B 12 (C 9 qPC qPC) (E 6 qPD qPD))
abbrev pf8:=a mC BZ
lemma rKY:Aug 1 4 20 0 12 17 0:=matrix_leaf (by decide)
abbrev pf9:=x (g rKY (a O1 O1)) (i Vk Vk)
abbrev qPF:=u sB psU
lemma rKZ:Aug 1 9 10 0 0 0 9:=matrix_leaf (by decide)
lemma rK0:Aug 1 9 10 0 0 10 0:=matrix_leaf (by decide)
abbrev qPG:=b rKZ rK0
abbrev qPH:=c pG4 (a xH qPG)
abbrev qPI:=p Ej lE
abbrev qPJ:=g r3 (d DT DT)
abbrev qPK:=b Pe (c cA cA)
lemma rK1:Aug 1 4 20 0 20 15 0:=matrix_leaf (by decide)
lemma qPL:Aug 1 4 20 0 20 0 3:=matrix_leaf (by decide)
abbrev qPM:=b (j (l X6 (B 2 rwV (i (a cJ oD) (e nP nP)))) (c (d (e oH Ef) sE) (b rK1 (b qPL qPL)))) (f (c f4 pf4) Y4)
abbrev qPN:=D 15 (E 15 (D 8 (B 4 (c (d (a NO (a aG bG)) pf8) (d pf8 pf8)) pf9) (B 4 pf9 pf9)) (B 10 (f (r mW (E 2 (f Jz pWT) (o pCK pCK))) (d Kx Kx)) (z (r (b pyV pyV) (D 2 (a oU xS) (e qPF qPF))) (b (a (s O9 (f oB cZ)) (c aA (a vV vV))) (d (a (S 0 v6 v6) qnJ) (d px2 (b Eh Eh))))))) (B 10 (r (f qPH qPH) (E 2 qm7 (c (g (e qPI sD) (d qPJ qPJ)) (a qPK qPK)))) (E 5 qPM qPM))
abbrev qPO:=a BZ (S 0 b3 b7)
abbrev pgA:=g Em (a a8 iL)
abbrev qPP:=g Em (g Em pgA)
lemma qPQ:Aug 1 4 21 0 21 0 3:=matrix_leaf (by decide)
abbrev qPR:=a (a eA eA) peA
lemma rK2:Aug 1 10 15 0 30 12 0:=matrix_leaf (by decide)
lemma rK3:Aug 1 7 21 0 42 0 5:=matrix_leaf (by decide)
abbrev pgB:=c mB mB
abbrev qPS:=j (b rK3 (g rzM (a iZ pgB))) (h (c FX FX) (f qlS (c i9 i9)))
abbrev qPT:=G 12 (D 6 (k (c (q Qd (q t7 Fa)) (d qPO qPO)) (j (b qPP qPP) (b qqP qpO))) (q (b (c (i BA (p eK eK)) (d pA8 pA8)) (c (a n4 (a iB iB)) (d pgA pgA))) (d (q ZG (d (i Ex (o eK eK)) (b qPQ qPQ))) (d qPR qPR)))) (B 6 (b (f (j pdC pdC) (c dW qG)) (f (b rK2 (c Qi Qi)) (b Kw (b Kw Kw)))) (k qPS qPS))
abbrev qPU:=A 24 qPT qPT
lemma rK4:Aug 1 5 6 0 6 5 0:=matrix_leaf (by decide)
lemma rK5:Aug 1 2 5 1 2 0 1:=matrix_leaf (by decide)
lemma rK6:Aug 1 4 11 1 20 0 1:=matrix_leaf (by decide)
abbrev qPV:=a nT a3
abbrev qPW:=g rK6 (d qPV qPV)
lemma rK7:Aug 1 6 7 1 20 2 0:=matrix_leaf (by decide)
abbrev qPX:=O 1 (b u5 (b u5 YE)) (b (b rK7 bA) fX)
lemma rK8:Aug 1 10 11 0 23 9 0:=matrix_leaf (by decide)
lemma rK9:Aug 1 3 5 1 9 0 0:=matrix_leaf (by decide)
lemma rLA:Aug 1 3 5 0 10 2 0:=matrix_leaf (by decide)
abbrev pgC:=b pwO pwO
abbrev qPY:=g x4 oN
abbrev qPZ:=g (a Di wK) PU
lemma pgD:Aug 1 5 44 0 45 35 0:=matrix_leaf (by decide)
abbrev qP0:=a (a M7 x6) (a pw1 pw1)
abbrev qP1:=D 5 (b pgD (b pgD pgD)) (b (j (e t3 t3) qN8) qP0)
abbrev pgE:=a Ks Fp
abbrev qP2:=o pgE pgE
abbrev pgF:=a sY hE
lemma qP3:Aug 1 10 22 0 20 20 0:=matrix_leaf (by decide)
abbrev qP4:=c hL (c FO FO)
lemma qP5:Aug 1 10 44 0 110 33 0:=matrix_leaf (by decide)
abbrev pgG:=e (e Ro Ro) (a (e cA qq1) (W 0 Fp g2))
abbrev qP6:=q pgG pgG
lemma qP7:Aug 1 3 44 0 123 3 0:=matrix_leaf (by decide)
lemma qP8:Aug 1 3 22 0 66 0 0:=matrix_leaf (by decide)
abbrev qP9:=b (c (a (a pAQ k3) k9) (b qP7 qP7)) (a (a x7 Xi) (c k9 (b qP8 qP8)))
lemma pgH:Aug 1 7 88 0 189 61 0:=matrix_leaf (by decide)
abbrev qQA:=b pgH (b pgH pgH)
abbrev qQB:=e (e Ch Ch) (a Ch F5)
lemma qQC:Aug 1 3 88 0 183 27 0:=matrix_leaf (by decide)
abbrev pgI:=j qQB (c qQB (b qQC qQC))
abbrev qQD:=b (s lZ sV) (b Qz (b Qz Qz))
abbrev qQE:=h qQD qQD
abbrev qQF:=c pv4 pv4
lemma pgJ:Aug 1 9 13 0 52 0 5:=matrix_leaf (by decide)
abbrev rLB:=D 379 (D 190 (B 120 (B 50 (j (o qOL qOL) (j qON (c (l pfW (o pfW pfW)) qON))) (C 25 qOW qOW)) (B 60 qOY qOY)) (A 95 qO4 qO4)) (D 189 (A 90 (B 50 qPE qPE) (E 45 qPN qPN)) (D 93 (A 48 qPU qPU) (D 48 (D 25 (A 10 (A 5 (i (B 2 (E 1 (a ML ML) (f (B 1 rK4 (f (g rK5 dB) aQ)) Dm)) (o qPW qPW)) (p qPX qPX)) (i (B 2 (B 1 rK8 (c (H 1 e1 (f (b rK9 rLA) aQ)) (n a4 xE))) (l pgC (B 1 qPY qPY))) (b (o qPZ qPZ) (c pgC pgC)))) (D 5 qP1 qP1)) (B 15 (A 5 (j qP2 (l pgE qP2)) (c (j (e pgF pgF) (e pfT Ri)) qP0)) (B 15 (a (a (b qP3 qP3) qP4) (b qP5 qP5)) (C 9 qP6 (F 6 pgG qP6))))) (D 42 (g (h qP9 qP9) (b qQA qQA)) (F 36 pgI (D 30 pgI (B 24 pgI (A 12 (A 6 qQE qQE) (B 6 (A 6 (a Ff Ff) (A 6 Ff (E 6 gU (j jG jG)))) (h (m qFJ (a (n t9 q4) (n nA q4))) (a (f (a lD dK) qQF) (b pgJ (b pgJ pgJ)))))))))))))
lemma rLC:Aug 1 4 52 0 104 26 0:=matrix_leaf (by decide)
lemma rLD:Aug 1 4 52 0 104 0 2:=matrix_leaf (by decide)
abbrev pgK:=a yU yU
abbrev qQG:=d i3 i3
abbrev qQH:=f w3 pyX
abbrev qQI:=c BP BP
abbrev qQJ:=y (x (c (e V6 (a l7 jL)) (b rLC rLD)) (x (c pgK pgK) (i Wz Wz))) (h (c (c p4X (a qQG qQG)) (a qQH qQH)) (c (c Iv (a BP BP)) (a qQI qQI)))
abbrev Kz:=e gS (H 1 bC nF)
abbrev qQK:=D 2 WH (B 1 Kz Kz)
abbrev qQL:=b (j qmM qo4) (c tK qG)
abbrev qQM:=E 6 (x (g (d Iv Zp) (d Xx (b Xx (c yU yU)))) (i qQK qQK)) (s qQL qQL)
abbrev qQN:=g lN Ey
abbrev qQO:=l W5 W5
abbrev KA:=C 8 (i (e (E 2 (c qQN qQN) (c qGH pKZ)) (E 1 Ql (o Cd pDW))) (o W6 W6)) (x qQO qQO)
abbrev pgL:=h (c p7D qpF) (l t6 (o t6 t6))
abbrev pgM:=d p9 p9
lemma qQP:Aug 1 12 60 0 300 35 0:=matrix_leaf (by decide)
abbrev qQQ:=b qQP qQP
lemma pgN:Aug 1 6 60 0 150 35 0:=matrix_leaf (by decide)
abbrev qQR:=b pgN pgN
abbrev qQS:=a dW qoA
abbrev qQT:=d qQS qQS
abbrev qQU:=d qQT qQT
abbrev qQV:=a (w Df gO) M3
abbrev qQW:=u Et wW
lemma rLE:Aug 1 4 26 0 20 21 0:=matrix_leaf (by decide)
abbrev qQX:=a MH WI
abbrev qQY:=T 1 v2 pOK
abbrev qQZ:=o qQY qQY
abbrev qQ0:=x (g (e (g fM bS) (e cZ pO1)) (g rLE (a qQX qQX))) (i qQZ qQZ)
abbrev qQ1:=E 5 qQ0 qQ0
abbrev pgO:=B 26 (E 19 (C 13 qcB KA) (C 13 (c pgL (c pgM pgM)) KA)) (C 20 (y (b qQQ qQQ) (y (b qQR qQR) (y (a qQU qQU) (A 4 (e qQV qQV) (h (a (w C3 De) M3) (h wW qQW)))))) (A 10 qQ1 qQ1))
abbrev qQ2:=B 130 (B 65 (E 26 (B 13 qQJ qQJ) (E 13 qQM qQM)) pgO) (B 65 pgO pgO)
abbrev pgP:=g x4 iJ
abbrev qQ3:=g pgP QZ
abbrev qQ4:=c (a (E 1 vW vW) pc3) (c UJ UJ)
abbrev qQ5:=j (a NS pDI) (c pCF (a Kv Kv))
abbrev KB:=k qQ5 qQ5
abbrev qQ6:=B 6 KB KB
lemma rLF:Aug 1 8 22 0 104 9 0:=matrix_leaf (by decide)
abbrev qQ7:=o pBV pBV
abbrev pgQ:=x (a (f (u gN nD) Uk) qO0) (B 4 rLF (i qQ7 qQ7))
lemma rLG:Aug 1 11 15 0 105 0 4:=matrix_leaf (by decide)
abbrev qQ8:=g f4 qkH
abbrev qQ9:=p mM mM
abbrev qRA:=D 2 qQ9 qQ9
abbrev pgR:=d cO cO
abbrev qRB:=f (c (g hK pgR) eV) qLK
abbrev qRC:=b pgQ qRB
abbrev qRD:=H 1 rN (g fK qe2)
abbrev qRE:=j (e qRD qRD) (j pDK (c qKT pDK))
abbrev pgS:=b Ae Ae
abbrev qRF:=H 5 bB pBX
abbrev qRG:=b pgS pgS
lemma qRH:Aug 1 11 15 0 110 5 0:=matrix_leaf (by decide)
abbrev qRI:=b qRH qRH
abbrev qRJ:=r qRC (r qRB (b qRE (f qRI (c FB (c GW GW)))))
abbrev qRK:=t e0 e0
lemma rLH:Aug 1 4 30 0 20 25 0:=matrix_leaf (by decide)
abbrev qRL:=a (g vJ (b tZ dA)) (n Mr ptL)
abbrev qRM:=k AC (h rV SS)
abbrev qRN:=a p3M TW
abbrev qRO:=r (z qtX (D 5 (b pfG qLY) (D 5 rLH (B 1 (i peY peY) (a (a As p51) p4A))))) (z (b qRL qRL) (D 5 (d pfB pfB) (i qRM (p qRN qRN))))
abbrev pgT:=c Q0 Q0
lemma qRP:Aug 1 2 4 1 2 1 0:=matrix_leaf (by decide)
abbrev qRQ:=c (i Dp (g (i aG (F 1 qRP a7)) iD)) pgT
abbrev qRR:=a (F 1 m3 f8) DI
abbrev KC:=c hE hE
abbrev qRS:=c KC KC
abbrev pgU:=v ry4 (e eK eK)
abbrev qRT:=E 2 (c (e qRR qRR) (a qRS qRS)) (l (a pgB pgB) (c pgU (a KC KC)))
abbrev qRU:=w xB v6
abbrev qRV:=a qRU (b e8 e8)
abbrev qRW:=a (w Hs (t gQ gQ)) qcP
abbrev qRX:=a (a bD DI) (a e8 e8)
abbrev pgV:=d Fy Fy
abbrev qRY:=g mL (a e0 pgV)
abbrev qRZ:=x (l (e qRV qRV) (e qRW qRW)) (x (b qRX qRX) (i qRY qRY))
abbrev qR0:=B 16 (B 8 (x (c (D 2 (a jM (a (u Ol aZ) bG)) (e Jq Jq)) (a pgT pgT)) (i qRQ qRQ)) (B 4 qRT qRT)) (B 8 qRZ qRZ)
abbrev qR1:=n M4 (b Ib Ws)
abbrev qR2:=b qR1 qR1
abbrev qR3:=f (B 2 sR (B 1 Hm Hm)) (w yQ eF)
lemma rLI:Aug 1 4 22 0 20 17 0:=matrix_leaf (by decide)
abbrev qR4:=g p21 f3
abbrev qR5:=c (B 1 qR4 qR4) (b UR UR)
abbrev qR6:=B 2 qR5 qR5
abbrev qR7:=b pER pER
abbrev qR8:=f (d (n D9 oK) (b qR7 qR7)) (b pC2 pC2)
lemma qR9:Aug 1 8 11 0 55 0 3:=matrix_leaf (by decide)
abbrev qSA:=m (d (b hV hV) vK) (k j1 qF1)
abbrev qSB:=a oN oN
abbrev qSC:=l (c g2 qSB) (c (a (e vZ vZ) bS) qSB)
abbrev pgW:=B 2 qSC qSC
lemma pgX:Aug 1 15 22 0 165 11 0:=matrix_leaf (by decide)
abbrev qSD:=n dW (f mW mW)
lemma qSE:Aug 1 7 22 0 105 7 0:=matrix_leaf (by decide)
abbrev qSF:=s (f MD gI) GU
lemma mY:Aug 1 13 60 0 325 35 0:=matrix_leaf (by decide)
lemma rLJ:Aug 1 7 60 0 175 35 0:=matrix_leaf (by decide)
abbrev KD:=u cL Dx
abbrev qSG:=B 13 (b mY mY) (B 13 mY (B 13 mY (B 13 mY (B 13 mY (B 13 mY (B 13 mY (C 7 (B 6 pgN (h Hu Hu)) (B 7 rLJ (a (a (A 7 gR p6J) KD) (a KD KD))))))))))
abbrev qSH:=D 13 qSG qSG
abbrev qSI:=c jY jY
abbrev qSJ:=c qSI qSI
abbrev KE:=c pf3 (c p4 p4)
abbrev qSK:=b (c (a (w g6 e0) (f e0 e0)) (b qSJ qSJ)) (b KE KE)
abbrev qSL:=h qSK qSK
abbrev qSM:=z pOL pe0
lemma rLK:Aug 1 4 30 0 90 0 1:=matrix_leaf (by decide)
abbrev qSN:=c j4 Zh
abbrev qSO:=b qSN qSN
lemma rLL:Aug 1 6 30 0 42 23 0:=matrix_leaf (by decide)
abbrev pgY:=S 0 d0 bL
abbrev qSP:=n (g jE (b Gj mI)) (f jI jI)
abbrev qSQ:=r (b (A 5 qSM qSM) (g rLK (c qSO qSO))) (b (l (k rLL (l pgY (o pgY pgY))) (e qSP qSP)) (a KE KE))
lemma qSR:Aug 1 6 11 0 42 4 0:=matrix_leaf (by decide)
abbrev qSS:=E 2 (b qSR qSR) pUY
abbrev pgZ:=B 2 qSS qSS
abbrev qST:=G 8 (B 4 (s (d pAF pAF) (m cP (m QI pEJ))) pgZ) (B 4 pgZ pgZ)
abbrev qSU:=A 15 qST qST
abbrev qSV:=A 30 qSU qSU
abbrev rLM:=E 463 (B 247 qQ2 qQ2) (D 214 (E 119 (G 40 (G 45 (B 24 (B 12 (E 4 (j (e qQ3 qQ3) (m pCW (m ry1 (a pEJ QZ)))) (E 2 qQ4 qQ4)) (E 6 KB KB)) (E 12 qQ6 qQ6)) (G 15 (B 20 (r pgQ pgQ) (E 20 (b rLG (b qQ8 qQ8)) (D 15 (b pe0 pf4) (A 8 (D 7 qK3 qlC) (G 4 qRA qRA))))) (B 10 qRC (r qRE (c (D 5 (b Ae pgS) (r Ae (r Ae (A 5 M7 qRF)))) (d qRG qRG)))))) (D 20 (E 10 qRJ qRJ) (D 10 qRO qRO))) (G 59 (G 30 qR0 qR0) (G 29 (G 15 (D 8 (F 7 (a qR2 qR2) (q (i qR3 qR3) (m rLI (d (m ry5 (a (k ryC PV) PU)) (d pDM pDM))))) (E 4 qR6 qR6)) (B 9 (s qR8 qR8) (B 6 (j (a uA Rl) (a (s Ar (j (g lN (T 0 a1 a1)) l1)) (b qR9 qR9))) (s qSA qSA)))) (G 14 (D 8 (B 4 (j (g z6 (g z6 (b ry6 FO))) (c pDU (d k9 k9))) pgW) (B 4 pgW pgW)) (B 9 (b (r pgX (E 5 pfR qKQ)) (b pgX qSD)) (B 6 (k pgX (j (b pE0 pE0) (j pCM (c (a PV Oq) pCM)))) (B 6 qSD (y (b qSE qSE) (h qSF qSF))))))))) (B 162 (C 26 qSH qSH) (C 120 (D 30 (A 6 qSL qSL) (A 15 qSQ qSQ)) (D 60 qSV qSV))))
abbrev qSW:=a d0 zQ
lemma qSX:Aug 1 5 60 0 180 24 0:=matrix_leaf (by decide)
abbrev qSY:=c (j (e qSW qSW) (e (e zX zX) (a hJ eS))) (b qSX qSX)
lemma qSZ:Aug 1 10 60 0 360 24 0:=matrix_leaf (by decide)
abbrev qS0:=g DS aW
lemma rLN:Aug 1 4 20 0 40 0 2:=matrix_leaf (by decide)
abbrev KF:=b Eh rLN
abbrev pg0:=a (b pyH pyH) Bj
abbrev qS1:=E 2 (l (c (a qS0 sK) KF) (l KF (D 2 DU pxB))) (E 2 (c pg0 pg0) (l pg0 (i prT (E 1 wD wD))))
abbrev pg1:=a VF hS
abbrev qS2:=p pg1 pg1
lemma rLO:Aug 1 10 16 0 80 8 0:=matrix_leaf (by decide)
abbrev qS3:=b Qj rLO
abbrev qS4:=b (j qS2 (v pg1 qS2)) (a (f x7 puJ) qS3)
abbrev qS5:=B 20 (c qSY (b qSZ qSZ)) (A 10 (r qS1 qS1) (z qS4 qS4))
abbrev qS6:=g hK (b z0 tK)
abbrev pg2:=H 3 (O 2 aE vS) kX
abbrev qS7:=b oJ xH
abbrev pg3:=b (f (F 5 xV (F 5 xV pg2)) (f xC xD)) (f (c mC mC) qS7)
abbrev qS8:=A 10 (A 5 (b qnN (c qS6 qS6)) pg3) (A 5 pg3 pg3)
lemma qS9:Aug 1 5 30 0 125 5 0:=matrix_leaf (by decide)
lemma pg4:Aug 1 7 15 0 42 9 0:=matrix_leaf (by decide)
abbrev qTA:=b pg4 pg4
abbrev qTB:=b qTA qTA
abbrev qTC:=b pg4 qTB
abbrev qTD:=d qTC qTC
abbrev qTE:=d (r (c BS BS) (r (g p1 (c Km Km)) (c (m (e qJ qJ) (e (i bF zK) t0)) (b qS9 qS9)))) (a qTD qTD)
abbrev qTF:=D 55 (B 25 qS5 qS5) (D 10 (D 25 qS8 (B 20 qSY qS8)) (A 5 qTE qTE))
lemma rLP:Aug 1 20 26 0 130 0 15:=matrix_leaf (by decide)
abbrev qTG:=e eE pK
abbrev qTH:=F 1 p5W qTG
abbrev qTI:=E 1 (f nO nO) (f A2 jK)
abbrev qTJ:=c (F 5 DT (a Eo r0)) (a Ec Ec)
abbrev pg5:=b qTJ (f (c f1 pYO) (c jW YN))
abbrev qTK:=E 5 pg5 pg5
abbrev qTL:=F 1 Bi pKC
abbrev qTM:=E 2 (f NS pUZ) (o qTL qTL)
abbrev qTN:=B 2 qTM qTM
lemma Cl:Aug 1 13 20 0 65 15 0:=matrix_leaf (by decide)
abbrev qTO:=v (S 0 a1 aR) DY
lemma rLQ:Aug 1 2 20 0 14 13 0:=matrix_leaf (by decide)
abbrev qTP:=c pyF pyF
abbrev qTQ:=b Cl Cl
abbrev qTR:=D 10 (b (B 6 Cl (l (i qTO qTO) (c (v rLQ (e c0 c0)) (a qTP qTP)))) (b qTQ qTQ)) (r pg5 (r Cl (r Cl qTJ)))
abbrev qTS:=G 32 (B 18 (B 10 (r rLP (l (o (e qTH qTH) (a (e eN pF5) UQ)) (e qTI qTI))) qTK) (B 10 (E 4 qTN qTN) qTK)) (G 16 qTR qTR)
lemma KG:Aug 1 4 13 0 13 0 3:=matrix_leaf (by decide)
abbrev pg6:=e (i (w MD prF) (B 2 pHT (E 2 a4 M5))) (d Kz (b KG (b KG KG)))
abbrev qTT:=y (q (a (a C8 C8) (a nG rO)) pg6) (q pg6 pg6)
abbrev KH:=E 2 aC nR
lemma qTU:Aug 1 7 13 0 0 0 7:=matrix_leaf (by decide)
lemma rLR:Aug 1 7 13 0 0 13 0:=matrix_leaf (by decide)
abbrev qTV:=b qTU rLR
abbrev pg7:=b qTU (b qTV qTV)
abbrev qTW:=b (E 2 (f prO prO) (l Cd pyM)) (g sP (d uX uX))
abbrev qTX:=i qTW qTW
lemma pg8:Aug 1 5 52 0 65 39 0:=matrix_leaf (by decide)
abbrev qTY:=b (j (e Bn Bn) (e V6 Zn)) (c pgK (a Zp qjU))
abbrev qTZ:=a Iu yU
abbrev qT0:=e (e iB (H 1 cU nQ)) (B 1 KG Kz)
abbrev qT1:=C 11 (D 5 (b pg8 (b pg8 pg8)) qTY) (D 5 (D 4 (o qTZ qTZ) (i qT0 qT0)) qTY)
abbrev qT2:=C 32 (B 15 (A 9 qTT qTT) (C 8 (a (a (H 7 (t (u iG wJ) MU) (O 7 pvY (F 7 pvY (G 4 pZO (O 4 My (G 4 m9 (D 2 KH KH))))))) pg7) (a pg7 pg7)) (A 4 qTX qTX))) (B 16 qT1 qT1)
lemma qT3:Aug 1 13 15 0 78 9 0:=matrix_leaf (by decide)
abbrev qT4:=b qT3 qT3
abbrev qT5:=E 2 (b qT4 qT4) (c (a (O 2 w1 (G 1 h7 h7)) (f prX prX)) qTB)
abbrev qT6:=E 2 qT5 qT5
lemma qT7:Aug 1 4 60 0 144 24 0:=matrix_leaf (by decide)
abbrev qT8:=a C4 (d Of Of)
abbrev qT9:=u gP lA
lemma qUA:Aug 1 7 60 0 168 36 0:=matrix_leaf (by decide)
abbrev qUB:=b qUA qUA
lemma rLS:Aug 1 4 30 0 72 12 0:=matrix_leaf (by decide)
abbrev qUC:=a (g z1 jR) (a dN gT)
abbrev qUD:=j (k qL2 qL3) (g (k rLS (h lA (h cW OI))) (d qUC qUC))
lemma rLT:Aug 1 3 30 0 39 17 0:=matrix_leaf (by decide)
abbrev qUE:=a rW (a kB kB)
abbrev qUF:=a (q rLT Up) (a qUE qUE)
abbrev qUG:=h rW tJ
lemma rLU:Aug 1 3 15 0 3 14 0:=matrix_leaf (by decide)
abbrev Cm:=b rLU Pw
abbrev qUH:=d p5 p1O
abbrev qUI:=a qUH qUH
abbrev qUJ:=k (j qUF qUF) (c (a (a qUG Hv) (a Cm Cm)) (a qUI qUI))
lemma KI:Aug 1 14 60 0 336 36 0:=matrix_leaf (by decide)
abbrev pg9:=a qI4 pfM
abbrev phA:=p pg9 pg9
abbrev qUK:=C 7 (C 9 qUJ qUJ) (B 7 KI (B 7 KI (B 7 KI (B 7 KI (x (v pg9 phA) (l phA phA))))))
abbrev qUL:=E 50 (B 26 (E 19 (C 13 (C 7 (g p9 pgM) (y (a t6 Q5) pgL)) KA) (C 13 (c pgL (g p9 (g p9 (W 0 (S 0 Xc Xc) p9)))) KA)) (C 18 (A 4 qT6 qT6) (C 12 (c (F 6 qT7 (F 6 qT7 (A 4 (e qT8 qT8) (i (p qT9 qT9) (a (f (B 1 e7 e7) gO) M3))))) (b qUB qUB)) (A 6 qUD qUD)))) (C 25 qUK qUK)
abbrev qUM:=B 115 qUL qUL
lemma rSP:Aug 60 88 145 2631 0 0 0:=L 1887 rLB (D 930 rLM (B 460 (E 260 (C 105 qTF qTF) (E 130 (E 65 qTS qTS) (B 65 qT2 qT2))) (B 230 qUM qUM)))
abbrev qUN:=d c7 fL
abbrev qUO:=i W8 (e qUN qUN)
abbrev qUP:=z (d j4 j4) (m (e vH d0) qUO)
lemma qUQ:Aug 1 10 31 0 160 15 0:=matrix_leaf (by decide)
abbrev phB:=c lB lB
lemma rLV:Aug 1 10 16 0 96 0 4:=matrix_leaf (by decide)
abbrev qUR:=n MQ e6
abbrev qUS:=E 1 qUR qUR
abbrev qUT:=B 4 rLV (E 2 qUS qUS)
abbrev qUU:=r qUQ (A 4 (f (c qPI lB) phB) qUT)
abbrev qUV:=A 5 (b qUP (a (f x7 Az) qS3)) qUU
lemma qUW:Aug 1 10 30 0 160 14 0:=matrix_leaf (by decide)
abbrev phC:=c zT zT
abbrev phD:=c zT (c phC phC)
abbrev qUX:=B 1 rGX pD0
abbrev qUY:=d oA oA
abbrev qUZ:=f nW wF
abbrev qU0:=a qUZ qUY
lemma rLW:Aug 1 6 16 0 54 7 0:=matrix_leaf (by decide)
abbrev qU1:=f Qg b9
abbrev KJ:=h (a eV eV) (h eV (k rLW (e (E 1 Qg Qg) qU1)))
abbrev qU2:=j (e (a (a qUX qUY) pgR) (e pgR qU0)) KJ
lemma Cn:Aug 1 5 61 0 110 39 0:=matrix_leaf (by decide)
abbrev qU3:=b oO (b oO oO)
lemma qU4:Aug 1 2 8 1 6 1 0:=matrix_leaf (by decide)
abbrev qU5:=h (h pCP pCP) (h qU3 (h xC (g (v qU4 (a (S 1 kA kA) aI)) EU)))
abbrev phE:=m j4 qUO
lemma rLX:Aug 1 6 31 0 96 15 0:=matrix_leaf (by decide)
abbrev qU6:=p Ki Ki
abbrev qU7:=v Ki qU6
abbrev qU8:=k H5 qU7
abbrev qU9:=h (b phE (a (a xQ pL) qmT)) (k rLX (h (d t1 t1) qU8))
lemma qVA:Aug 1 6 30 0 96 14 0:=matrix_leaf (by decide)
abbrev KK:=c zT phC
abbrev qVB:=D 38 (D 15 qUV (B 15 (a (b qUW qUW) phD) (B 10 qU2 qUV))) (B 15 (C 18 (D 5 Cn (r Cn (r Cn (r Cn (m (e (a Cc bL) QU) (i (a Fu dY) (i fU A5))))))) (F 18 Cn (D 9 qU5 qU5))) (F 9 qU9 (F 9 (a (b qVA qVA) KK) (D 6 KJ qU9))))
lemma qVC:Aug 1 22 30 0 352 14 0:=matrix_leaf (by decide)
lemma rLY:Aug 1 14 22 0 154 0 7:=matrix_leaf (by decide)
lemma rLZ:Aug 1 14 22 0 154 11 0:=matrix_leaf (by decide)
lemma rL0:Aug 1 8 22 0 88 0 4:=matrix_leaf (by decide)
abbrev qVD:=a GO GO
abbrev qVE:=f Hs rQ
abbrev qVF:=E 1 (l (g paI qVD) (e qVE qVE)) (f (g eK qIG) (c pyK pyK))
abbrev qVG:=A 11 (b (y qUP (j phE phE)) (f (b rLY rLZ) (c (b rzA rL0) (g g2 (g g2 At))))) (E 6 qM6 (k qVF qVF))
abbrev qVH:=B 44 (B 11 (a (b qVC qVC) (c zT (c phD phD))) (y qU2 (j KJ KJ))) (B 22 qVG qVG)
abbrev qVI:=D 110 (D 63 qVB qVB) (D 55 qVH qVH)
abbrev phF:=e (d rzK ryH) (a pE2 g2)
abbrev phG:=p phF phF
abbrev qVJ:=x (v phF phG) (l phG phG)
abbrev qVK:=a p3Z (d BE BE)
abbrev qVL:=b qHE (n (b pqW q7) (g rzG qRK))
abbrev qVM:=L 1 d3 nC
abbrev qVN:=f (p bT qVM) fX
abbrev qVO:=B 1 qVN qVN
abbrev qVP:=E 2 qVO qVO
lemma rL1:Aug 1 3 43 0 63 22 0:=matrix_leaf (by decide)
lemma rL2:Aug 1 2 43 0 42 22 0:=matrix_leaf (by decide)
abbrev qVQ:=v rL2 (a (i bH pvC) pD2)
lemma rL3:Aug 1 7 43 0 147 22 0:=matrix_leaf (by decide)
abbrev qVR:=a KD (a Dx Dx)
abbrev qVS:=b (F 4 (q rL1 (a (a D2 aN) xY)) (D 2 qVQ qVQ)) (b rL3 qVR)
abbrev phH:=A 14 (A 7 (E 4 (d (k qx1 qVK) qVL) qVP) (s qVP (q qVL (b qVK Yh)))) (C 7 qVS qVS)
abbrev qVT:=b PS (c Cf Cf)
lemma rL4:Aug 1 6 43 0 120 23 0:=matrix_leaf (by decide)
abbrev qVU:=H 3 eC k0
abbrev qVV:=k rL4 (h (b pAJ pAJ) (a qVU M9))
abbrev qVW:=A 6 (h (h (d X1 X1) qVT) (a qVT (d Er (b Er (b Er FH))))) (q qVV qVV)
lemma qVX:Aug 1 6 43 0 66 32 0:=matrix_leaf (by decide)
abbrev phI:=T 1 bM Cg
abbrev qVY:=k qVX (k qVX (l phI (o phI phI)))
lemma qVZ:Aug 1 4 43 0 86 0 2:=matrix_leaf (by decide)
lemma qV0:Aug 1 2 43 1 42 0 0:=matrix_leaf (by decide)
abbrev qV1:=l (a E4 (d x8 x8)) (p qV0 qV0)
abbrev qV2:=F 4 (b qVZ qVZ) (B 2 qV1 qV1)
abbrev qV3:=D 8 (q qVY qVY) (D 4 qV2 qV2)
abbrev qV4:=D 28 (C 12 qVW qVW) (A 14 qV3 qV3)
abbrev qV5:=A 5 (b Zs Zs) (a (A 5 (d kM gJ) pw0) (b x6 x6))
lemma qV6:Aug 1 5 86 0 125 61 0:=matrix_leaf (by decide)
abbrev qV7:=T 1 bM yV
abbrev phJ:=z (A 5 qV5 qV5) (r qV6 (r qV6 (m (e qV7 qV7) (e (e (e aA OA) (a g1 D3)) (e FY Ri)))))
abbrev phK:=e bM Ks
abbrev qV8:=o phK phK
abbrev qV9:=j qV8 (l phK qV8)
lemma rL5:Aug 1 5 22 0 0 0 5:=matrix_leaf (by decide)
lemma rL6:Aug 1 5 22 0 0 22 0:=matrix_leaf (by decide)
abbrev qWA:=c (j (e Aa Cg) (i P7 pfT)) (a BH (b rL5 rL6))
lemma KL:Aug 1 10 43 0 70 36 0:=matrix_leaf (by decide)
lemma qWB:Aug 1 10 21 0 20 19 0:=matrix_leaf (by decide)
abbrev qWC:=a (b qWB qWB) qP4
abbrev qWD:=B 15 (A 5 qV9 qWA) (B 15 (a (b KL KL) qWC) phJ)
lemma rL7:Aug 1 6 11 0 0 0 6:=matrix_leaf (by decide)
abbrev qWE:=a (n gL iM) (b rzN rL7)
abbrev qWF:=d pd8 pd8
abbrev qWG:=c qWF qWF
abbrev qWH:=b (o Qb Qb) (b qWG qWG)
lemma phL:Aug 1 6 43 0 156 17 0:=matrix_leaf (by decide)
abbrev qWI:=g (h (a cC aN) (a pAQ cP)) (b phL (b phL phL))
abbrev phM:=a pAT pAT
abbrev qWJ:=f qRU Ao
abbrev qWK:=E 2 (d pCL pCL) (D 2 (d bW bW) (p pgP pgP))
abbrev qWL:=A 4 (E 2 (c phM (g pvL (a ptC ptC))) (E 1 qWJ qWJ)) (E 2 qWK qWK)
abbrev qWM:=D 12 (D 6 (A 4 (d (m Ab (a qQW (d lA lA))) (b qWE qWE)) (i qWH qWH)) (k qWI qWI)) (B 6 qWL qWL)
lemma qWN:Aug 1 6 43 0 54 34 0:=matrix_leaf (by decide)
abbrev vL:=e bM yV
abbrev KM:=k qWN (k qWN (l vL (o vL vL)))
abbrev phN:=j KM KM
abbrev qWO:=y phN phN
abbrev qWP:=a (F 1 Em (e bH hD)) pe5
abbrev qWQ:=o qWP qWP
abbrev qWR:=l qWQ qWQ
abbrev qWS:=x qWR qWR
abbrev qWT:=B 16 qWO (B 8 qWS qWS)
lemma rL8:Aug 1 12 21 0 60 16 0:=matrix_leaf (by decide)
abbrev qWU:=a pP pP
abbrev qWV:=f (k ryZ qVU) (c Rd Rd)
lemma rL9:Aug 1 11 12 0 24 0 9:=matrix_leaf (by decide)
abbrev qWW:=k rL9 qWV
abbrev qWX:=B 6 (A 6 (k rL8 (s (c qWU qWU) qWV)) (s qWW qWW)) phN
abbrev qWY:=C 15 qWX qWX
lemma rMA:Aug 1 15 86 0 585 47 0:=matrix_leaf (by decide)
lemma rMB:Aug 1 7 86 0 273 47 0:=matrix_leaf (by decide)
abbrev phO:=a rT rT
lemma rMC:Aug 1 8 86 0 312 47 0:=matrix_leaf (by decide)
lemma qWZ:Aug 1 8 21 0 84 0 4:=matrix_leaf (by decide)
abbrev qW0:=p pEX pEX
abbrev qW1:=A 4 (b qWZ qWZ) (l qW0 qW0)
abbrev KN:=C 8 (B 7 rMB (a (A 7 (n fA phO) (A 7 FZ (H 7 kT F8))) qVR)) (B 8 rMC (A 4 qW1 qW1))
lemma qW2:Aug 1 5 43 0 170 9 0:=matrix_leaf (by decide)
abbrev qW3:=p vL vL
abbrev phP:=T 1 bM pgF
lemma qW4:Aug 1 5 43 0 165 10 0:=matrix_leaf (by decide)
abbrev qW5:=p phP phP
abbrev qW6:=e bT A4
abbrev phQ:=m jX (k PR EP)
abbrev qW7:=T 3 MZ (a lD kB)
abbrev qW8:=j qW7 qW7
lemma phR:Aug 1 13 15 0 104 7 0:=matrix_leaf (by decide)
abbrev qW9:=b phR phR
abbrev phS:=B 15 KN KN
abbrev qXA:=B 30 phS phS
abbrev rMD:=D 60 (B 45 (B 15 rMA KN) (B 35 (A 5 (x (g vL (b qW2 qW2)) (l qW3 qW3)) (x (g phP (b qW4 qW4)) (l qW5 qW5))) (A 5 (A 30 (f (d Yx Yx) IW) (B 17 (C 9 (l pgU pgU) (A 9 Ap (F 8 x4 (x pE9 pE9)))) (E 12 (j (p qW6 qW6) (h fX (m Cd phQ))) (y qW8 qW8)))) (a (f (F 5 hV (F 5 hV (F 5 hV (D 5 hV (r hV (A 5 n1 (f (F 5 pvA pf5) n0))))))) (b phR (b qW9 qW9))) (f IW IW))))) qXA
abbrev qXB:=j u6 pM
abbrev qXC:=s qMX qXB
lemma qXD:Aug 1 8 15 0 72 6 0:=matrix_leaf (by decide)
lemma rME:Aug 1 3 22 0 57 4 0:=matrix_leaf (by decide)
lemma rMF:Aug 1 3 22 0 57 3 0:=matrix_leaf (by decide)
abbrev phT:=a pEF pwV
abbrev qXE:=A 5 (b qWA qWC) (r KL (r KL qV9))
lemma qXF:Aug 1 6 21 0 48 13 0:=matrix_leaf (by decide)
abbrev qXG:=h (c (a pJ (a zW zW)) (b pE4 vC)) (c pDU (d z6 (b z6 z6)))
lemma qXH:Aug 1 6 43 0 48 35 0:=matrix_leaf (by decide)
abbrev phU:=e bM t3
lemma qXI:Aug 1 3 43 0 24 35 0:=matrix_leaf (by decide)
abbrev qXJ:=d qXI (b qXI (a FY (a dQ c1)))
abbrev qXK:=q (D 6 (a (b qXF qXF) (c hL FO)) (k qXG qXG)) (d (k qXH (k qXH (l phU (o phU phU)))) (d qXJ qXJ))
abbrev qXL:=e qm4 qNY
abbrev qXM:=v (a (c E4 E4) pCJ) (p qXL qXL)
abbrev phV:=q KM KM
abbrev qXN:=D 6 (D 2 qXM qXM) phV
lemma qXO:Aug 1 2 22 0 26 9 0:=matrix_leaf (by decide)
abbrev qXP:=e bM (a hD iO)
lemma qXQ:Aug 1 12 43 0 108 34 0:=matrix_leaf (by decide)
abbrev qXR:=b (l (c (h (a dS bS) pCF) (a (a aA bW) (b rzI rzJ))) (v (a pAN (d qXO qXO)) (o qXP qXP))) (b qXQ qXQ)
abbrev qXS:=D 6 phV phV
abbrev qXT:=B 24 (B 12 (z qXR qXR) qWO) (C 12 qXS qXS)
abbrev qXU:=D 835 (E 236 qVI qVI) (D 412 (B 221 (C 104 (D 56 (B 28 (B 7 qVJ qVJ) phH) (B 28 phH phH)) (D 52 qV4 qV4)) (C 116 (D 50 (D 25 (B 15 phJ phJ) qWD) (A 25 qWM qWM)) (B 60 (A 28 qWT qWT) (A 30 qWY qWY)))) (B 175 (C 117 rMD (D 60 (B 30 (B 15 (A 6 (h qXC (f qXB (c u7 (b qXD qXD)))) (h qXC (l (o (b rME rMF) phT) (o phT phT)))) KN) phS) qXA)) (C 92 (D 38 (D 20 qWD (B 10 qXE qXE)) (D 20 (A 9 qXK qXK) (A 10 qXN qXN))) (A 46 qXT qXT))))
lemma rSQ:Aug 61 86 144 2614 0 0 0:=E 1307 qXU qXU
lemma rMG:Aug 1 7 41 0 141 21 0:=matrix_leaf (by decide)
lemma rMH:Aug 1 3 10 1 18 0 0:=matrix_leaf (by decide)
abbrev qXV:=e uV (e bH sY)
abbrev qXW:=l (a KF Ab) (p qXV qXV)
abbrev qXX:=e KF (e qHJ (e nT Fq))
abbrev qXY:=p qXX qXX
abbrev qXZ:=D 2 qXY qXY
abbrev qX0:=C 8 (x (B 4 rMG (h (a (g (d rMH (a cI wK)) qA) (f rX rX)) (a (f O8 rX) (b Ky pf6)))) (B 2 qXW qXW)) (x qXZ qXZ)
abbrev qX1:=B 16 qX0 qX0
lemma qX2:Aug 1 20 31 0 340 14 0:=matrix_leaf (by decide)
abbrev qX3:=d qE bL
abbrev qX4:=e qX3 (a (g i4 oA) Nn)
abbrev qX5:=e f5 (a p9U c3)
abbrev qX6:=e qO9 (g pH qyU)
lemma qX7:Aug 1 10 31 0 170 14 0:=matrix_leaf (by decide)
abbrev KO:=r qX7 (r qX7 (A 4 (f (g lE sF) phB) qUT))
abbrev qX8:=B 10 (r qX2 (r qX2 (l (l qX4 (o qX5 qX5)) (o qX6 qX6)))) (z KO KO)
lemma qX9:Aug 1 10 62 0 340 28 0:=matrix_leaf (by decide)
abbrev phW:=e bL pH
lemma qYA:Aug 1 5 62 0 245 13 0:=matrix_leaf (by decide)
lemma rMI:Aug 1 9 31 0 81 22 0:=matrix_leaf (by decide)
abbrev qYB:=c tC fP
abbrev qYC:=h (b BI BK) (f qYB B4)
abbrev phX:=B 6 rMI (k qYC qYC)
lemma rMJ:Aug 1 4 31 0 36 22 0:=matrix_leaf (by decide)
abbrev phY:=T 1 bL pH
abbrev qYD:=B 2 rMJ (p phY phY)
lemma qYE:Aug 1 5 31 0 45 22 0:=matrix_leaf (by decide)
abbrev qYF:=a pCA EK
abbrev qYG:=D 9 phX (D 5 (D 2 qYD qYD) (d (r qYE (m (e d0 pH) pZT)) (b qYE qYF)))
abbrev qYH:=e Ti (a (g i4 DC) NF)
abbrev qYI:=B 1 qYH qYH
abbrev qYJ:=r (l qYI qYI) (r qUQ qUU)
abbrev phZ:=D 9 qYJ qYJ
lemma KP:Aug 1 18 31 0 162 22 0:=matrix_leaf (by decide)
abbrev qYK:=a rY rY
abbrev ph0:=m En (a jG aP)
lemma ph1:Aug 1 4 18 0 36 9 0:=matrix_leaf (by decide)
abbrev ph2:=c ph0 (b ph1 ph1)
abbrev KQ:=m cB jG
abbrev qYL:=c KQ q8
abbrev KR:=E 39 (D 18 phZ phZ) (D 21 phZ (B 9 (y phX phX) (b (B 9 KP (E 6 (j qYK ph2) (c (h qYL qYL) (g lC qYK)))) (b KP (b KP KP)))))
abbrev qYM:=D 75 KR KR
abbrev qYN:=g YY BH
lemma rMK:Aug 1 2 42 0 14 35 0:=matrix_leaf (by decide)
abbrev qYO:=a bM bM
lemma rML:Aug 1 6 21 0 84 7 0:=matrix_leaf (by decide)
lemma rMM:Aug 1 6 21 0 84 0 2:=matrix_leaf (by decide)
abbrev qYP:=l (g YY (b rML rMM)) (o Zt Zt)
abbrev qYQ:=x (j (a qYN qYN) (c (m rMK (e (i aA zO) (e aA sC))) (d qYO qYO))) (i qYP qYP)
lemma rMN:Aug 1 10 15 0 90 0 4:=matrix_leaf (by decide)
lemma qYR:Aug 1 2 21 0 28 7 0:=matrix_leaf (by decide)
abbrev qYS:=W 0 Aa (d qYR qYR)
abbrev qYT:=o qYS qYS
abbrev qYU:=E 4 (s (b pfQ rMN) (j QJ (m z1 AB))) (l qYT qYT)
lemma rMO:Aug 1 3 31 0 21 24 0:=matrix_leaf (by decide)
lemma KS:Aug 1 5 31 0 80 15 0:=matrix_leaf (by decide)
abbrev qYV:=l (m rMO (h (d pE pE) (d tX tP))) (B 2 KS (i (b peO peO) (i (f e2 e2) (v lN pyM))))
lemma rMP:Aug 1 5 62 0 140 34 0:=matrix_leaf (by decide)
lemma rMQ:Aug 1 6 62 0 168 34 0:=matrix_leaf (by decide)
abbrev qYW:=h G5 (a pXF Nu)
lemma qYX:Aug 1 15 21 0 210 7 0:=matrix_leaf (by decide)
abbrev qYY:=g jQ (g jQ (b pE4 t7))
abbrev ph3:=C 7 (g jQ (g jQ (g jQ qYY))) qJ0
abbrev qYZ:=E 7 (b qYX qYX) ph3
lemma qY0:Aug 1 21 31 0 336 15 0:=matrix_leaf (by decide)
abbrev qY1:=B 7 qY0 qYZ
abbrev qY2:=B 7 qYZ qY1
lemma qY3:Aug 1 10 21 0 140 7 0:=matrix_leaf (by decide)
abbrev qY4:=E 7 (c qYY (b qY3 qY3)) ph3
lemma ph4:Aug 1 21 31 0 315 16 0:=matrix_leaf (by decide)
abbrev qY5:=B 7 qY4 (B 7 ph4 qY4)
abbrev qY6:=E 14 qY5 qY5
abbrev qY7:=B 28 qY6 qY6
abbrev qY8:=b pDB pDB
lemma rMR:Aug 1 5 31 0 20 27 0:=matrix_leaf (by decide)
abbrev ph5:=F 5 (b qY8 qY8) (r rMR (b (j (e Cc FG) (h eS tX)) (a Qs pB9)))
abbrev qY9:=c (a (a g6 lR) Pt) (b KS (b KS KS))
abbrev qZA:=C 11 (D 5 ph5 ph5) (D 6 ph5 (k qY9 qY9))
abbrev qZB:=E 21 qZA qZA
abbrev KT:=B 42 qZB qZB
abbrev qZC:=D 84 KT KT
abbrev qZD:=G 693 (G 300 (B 150 (B 75 (E 32 qX1 qX1) (C 45 (A 15 qX8 qX8) (C 30 (B 10 (r qX9 (r qX9 (c (m (e phW phW) (e (i dY A5) U2)) (b qYA qYA)))) (A 5 KO KO)) (A 15 qYG qYG)))) (E 75 KR KR)) (G 150 qYM qYM)) (G 336 (B 168 (B 112 (B 63 (E 7 qYQ qYQ) (C 28 (B 21 (A 7 qYU qYU) (C 11 (A 5 qYV qYV) (y (r rMP (a (A 5 Fz (a Qr h3)) (a gM pwD))) (B 6 rMQ (h qYW qYW))))) (A 14 qY2 qY2))) (E 56 qY7 qY7)) (E 84 KT KT)) (G 168 qZC qZC))
lemma rSR:Aug 62 83 142 2564 0 0 0:=E 1282 qZD qZD
lemma qZE:Aug 1 5 62 0 155 31 0:=matrix_leaf (by decide)
lemma rMS:Aug 1 2 62 0 62 31 0:=matrix_leaf (by decide)
lemma qZF:Aug 1 2 62 1 61 0 0:=matrix_leaf (by decide)
lemma rMT:Aug 1 3 62 0 33 51 0:=matrix_leaf (by decide)
abbrev ph6:=k rMT (e (i pI (i bV pzX)) (e eS zS))
abbrev KU:=q (v rMS (p qZF qZF)) ph6
abbrev qZG:=D 5 (b qZE qZE) KU
abbrev qZH:=z qZG qZG
abbrev qZI:=C 10 qZH qZH
lemma ph7:Aug 1 20 62 0 380 43 0:=matrix_leaf (by decide)
abbrev ph8:=e bL pF
abbrev qZJ:=o ph8 ph8
abbrev ph9:=e pfM (S 0 Jf hS)
abbrev qZK:=p ph9 ph9
lemma qZL:Aug 1 8 10 0 10 0 7:=matrix_leaf (by decide)
lemma qZM:Aug 1 10 16 0 50 11 0:=matrix_leaf (by decide)
abbrev qZN:=b qZM qZM
abbrev qZO:=a (f s2 (b qZL qZL)) qZN
abbrev qZP:=r qZO (b (c (m (e l6 pF) (h dY (a l1 bV))) qYF) qZO)
abbrev qZQ:=z qZP qZP
abbrev qZR:=D 40 (B 15 qZI (B 15 (b ph7 ph7) (B 15 ph7 (z (A 5 (c (j (e l6 pD) (h pI tX)) (a (a cG EI) pB9)) (j qZJ (l ph8 qZJ))) (j qZK (v ph9 qZK)))))) (B 20 qZI (A 10 qZQ qZQ))
abbrev qZS:=e FX Qv
abbrev qZT:=o qZS qZS
abbrev KV:=E 4 (j (b pCX (b Jp Jp)) (h (g hI Yn) (j mD (H 3 MR pEM)))) (l qZT qZT)
abbrev qZU:=A 7 KV KV
lemma rMU:Aug 1 5 62 0 20 58 0:=matrix_leaf (by decide)
abbrev qZV:=e zQ FG
lemma piA:Aug 1 5 31 0 60 19 0:=matrix_leaf (by decide)
abbrev qZW:=b piA (b piA piA)
lemma qZX:Aug 1 3 16 0 27 7 0:=matrix_leaf (by decide)
abbrev qZY:=p PM c7
abbrev qZZ:=e (d f5 f5) (F 1 qZX (p qZX (a qZY puC)))
lemma piB:Aug 1 7 31 0 84 19 0:=matrix_leaf (by decide)
abbrev qZ0:=b piB (b piB piB)
abbrev qZ1:=B 7 KV KV
abbrev qZ2:=B 14 qZ1 qZ1
abbrev qZ3:=B 56 (B 21 qZU (B 7 qZU (l (c (r rMU (j (e qZV qZV) (e (i eS tR) (a zX dX)))) (a qZW qZW)) (c (e qZZ qZZ) (a qZ0 qZ0))))) (A 28 qZ2 qZ2)
lemma rMV:Aug 1 21 62 0 567 35 0:=matrix_leaf (by decide)
lemma rMW:Aug 1 10 62 0 270 35 0:=matrix_leaf (by decide)
lemma rMX:Aug 1 5 62 0 135 35 0:=matrix_leaf (by decide)
abbrev qZ4:=e zQ zV
lemma rMY:Aug 1 6 62 0 162 35 0:=matrix_leaf (by decide)
abbrev qZ5:=a TE zL
abbrev qZ6:=h G5 qZ5
abbrev qZ7:=B 7 qY0 qY1
abbrev piC:=e p1 (a Jf hS)
abbrev qZ8:=p piC piC
abbrev piD:=v piC qZ8
abbrev piE:=j qZ8 piD
abbrev KW:=C 11 (z piE piE) (y piE (j piD piD))
abbrev qZ9:=B 21 KW KW
abbrev piF:=B 42 KW qZ9
abbrev q0A:=B 63 (C 14 (B 21 rMV (C 11 (B 10 rMW (A 5 pCS pCS)) (y (r rMX (m (e qZ4 qZ4) (e (i Pd (e tO tO)) (a t0 a2)))) (B 6 rMY (h qZ6 qZ6))))) (A 7 qZ7 qZ7)) piF
lemma rMZ:Aug 1 21 62 0 609 33 0:=matrix_leaf (by decide)
lemma rM0:Aug 1 21 62 0 630 32 0:=matrix_leaf (by decide)
abbrev q0B:=a qU1 pL
abbrev q0C:=i (e Bo (a (u dM C7) pL)) (e q0B q0B)
lemma rM1:Aug 1 3 4 1 4 1 0:=matrix_leaf (by decide)
lemma q0D:Aug 1 3 4 0 5 0 2:=matrix_leaf (by decide)
lemma rM2:Aug 1 2 8 0 7 1 1:=matrix_leaf (by decide)
abbrev rM3:=B 216 (B 98 q0A q0A) (B 111 (B 63 qZ9 piF) (B 63 (B 27 KW (C 13 (B 14 rMZ (A 14 (f (c (g jQ (c bM qxT)) pE6) qJY) (E 7 qJ2 ph3))) (B 13 rM0 (C 8 (j (e (e qX3 (a qIX pN3)) qX4) q0C) (j (m (e phY phW) (e (e (e a5 (a (b rM1 q0D) a0)) (a (F 1 rM2 tQ) aB)) U2)) q0C))))) piF))
abbrev piG:=E 412 (B 182 (C 75 qZR qZR) (D 91 qZ3 qZ3)) rM3
abbrev q0E:=g qE f5
abbrev q0F:=B 6 (f (c q0E q0E) (f Ot (c oM pfY))) (s qLV qK0)
lemma q0G:Aug 1 5 21 0 35 14 0:=matrix_leaf (by decide)
abbrev q0H:=b q0G q0G
abbrev q0I:=e pf7 qLG
abbrev q0J:=B 1 q0I q0I
abbrev q0K:=d vC vC
abbrev q0L:=b (c (h sI (h kM kY)) Ab) (c q0K q0K)
abbrev q0M:=E 15 (B 6 q0F q0F) (D 6 (D 4 (d (b (A 5 Na (A 5 cG NU)) BH) (b q0H q0H)) (D 2 q0J q0J)) (q q0L q0L))
lemma rM4:Aug 1 5 31 0 40 23 0:=matrix_leaf (by decide)
lemma rM5:Aug 1 2 31 0 22 20 0:=matrix_leaf (by decide)
abbrev q0N:=v rM5 (o QU QU)
abbrev q0O:=B 4 rM4 (B 2 q0N q0N)
abbrev q0P:=D 4 q0O q0O
lemma q0Q:Aug 1 11 62 0 374 28 0:=matrix_leaf (by decide)
abbrev q0R:=d k6 fE
abbrev q0S:=a (a h5 q0R) (d EM (b Pj Pj))
abbrev q0T:=h (d Cm Cm) qU8
lemma rM6:Aug 1 3 31 0 48 16 0:=matrix_leaf (by decide)
lemma rM7:Aug 1 3 31 0 48 15 0:=matrix_leaf (by decide)
lemma rM8:Aug 1 3 31 0 30 21 0:=matrix_leaf (by decide)
abbrev q0U:=a qOB UN
abbrev q0V:=m rM8 (h (g hK tS) q0U)
lemma piH:Aug 1 5 31 0 105 10 0:=matrix_leaf (by decide)
lemma piI:Aug 1 6 31 0 126 10 0:=matrix_leaf (by decide)
abbrev q0W:=j (c q0V (b piH (b piH piH))) (c q0V (b piI (b piI piI)))
lemma q0X:Aug 1 21 62 0 651 31 0:=matrix_leaf (by decide)
abbrev q0Y:=C 11 (z KU KU) (y KU (q ph6 ph6))
abbrev piJ:=B 21 q0X (B 21 q0X q0Y)
lemma q0Z:Aug 1 8 10 0 60 0 2:=matrix_leaf (by decide)
lemma rM9:Aug 1 2 15 0 11 10 0:=matrix_leaf (by decide)
abbrev piK:=T 0 fL fL
lemma rNA:Aug 1 3 16 1 15 0 1:=matrix_leaf (by decide)
lemma rNB:Aug 1 3 16 0 16 11 0:=matrix_leaf (by decide)
lemma q00:Aug 1 5 16 0 50 6 0:=matrix_leaf (by decide)
lemma q01:Aug 1 6 8 0 36 2 0:=matrix_leaf (by decide)
abbrev piL:=B 48 (B 21 piJ piJ) (B 27 piJ (B 21 (h (E 2 (E 1 (f s2 (b q0Z q0Z)) (o qH5 (F 1 rM9 (a (b Hm sR) Nj)))) (E 1 (c (o piK (b rNA rNB)) (b q00 q00)) (f (f (F 1 fL qZY) (b q01 q01)) (c Rf Rf)))) (s (f (c FB (g l4 (b Qx ryX))) qRI) (c (m zI (h xI pAV)) (c Ab Ab)))) q0Y))
lemma rSS:Aug 62 84 143 2595 0 0 0:=L 1851 piG (O 1488 (E 180 (C 90 (B 39 (A 27 q0M q0M) (B 12 (C 11 (A 8 q0P q0P) (B 11 q0Q (B 11 q0Q (y (D 2 (e (i pI tR) (e eS Fv)) (e q0S q0S)) (h q0T q0T))))) (B 12 (a (b ph4 ph4) (c (c (b rM6 rM7) KK) (c KK KK))) (A 6 q0W q0W)))) piL) (C 90 piL piL)) (D 744 piG piG))
abbrev piM:=a (n fA AS) pwK
abbrev piN:=e TO zC
abbrev q02:=i piN G6
abbrev q03:=f (c (m bK J1) dA) qsF
abbrev q04:=g p5 Cm
abbrev q05:=a qT sK
abbrev piO:=f (j (d q05 q05) (m p5 (m p5 (a Xf n3)))) qH
abbrev q06:=A 6 (h (f (c q04 q04) qH) piO) (h piO piO)
abbrev q07:=e iU iU
abbrev q08:=e q07 (a iU aP)
abbrev piP:=h pzW q08
lemma q09:Aug 1 6 35 0 126 14 0:=matrix_leaf (by decide)
lemma KX:Aug 1 6 18 0 54 9 0:=matrix_leaf (by decide)
abbrev piQ:=b KX KX
abbrev Cp:=B 9 (j (j piP piP) (c piP (a (b q09 q09) (a piQ (a e9 (b NG NG)))))) q06
abbrev q1A:=B 18 (B 9 (A 6 (y piM (j q02 q02)) (h q03 q03)) q06) Cp
abbrev q1B:=D 39 q1A q1A
abbrev q1C:=B 18 Cp Cp
abbrev qL:=e fN fN
abbrev q1D:=i zA qL
lemma qM:Aug 1 5 35 0 35 0 4:=matrix_leaf (by decide)
abbrev q1E:=d q1D hF
abbrev piR:=j (g q1D (b qM E1)) (c q1E (d hF hF))
lemma rNC:Aug 1 2 7 0 2 6 0:=matrix_leaf (by decide)
lemma rND:Aug 1 5 15 0 17 12 0:=matrix_leaf (by decide)
lemma q1F:Aug 1 2 4 0 3 1 1:=matrix_leaf (by decide)
abbrev q1G:=B 1 rND (c (e a6 (a (d qRP q1F) hZ)) u7)
abbrev q1H:=d u9 u9
abbrev piS:=q (d q1H q1H) (k AC qRM)
abbrev q1I:=a (b Oc pvI) fE
abbrev q1J:=j (d q1I q1I) (m vJ (m vJ qUG))
lemma piT:Aug 1 9 15 0 63 8 0:=matrix_leaf (by decide)
abbrev q1K:=A 6 piR (h (f q1J (b piT (b piT piT))) (f q1J (f (g jD (c eQ eQ)) qBH)))
abbrev qN:=a o2 aY
abbrev KY:=e qN i8
abbrev q1L:=a oY aF
abbrev piU:=a aF aF
abbrev q1M:=c piU Aw
abbrev q1N:=b (j (e KY q1L) (i o8 (e i5 i5))) (a (a (b rx2 rx3) EB) q1M)
abbrev q1O:=z q1N q1N
abbrev piV:=c y1 y1
abbrev KZ:=h (o c6 c6) (l i8 G6)
abbrev q1P:=a kU kR
abbrev q1Q:=c (z piV KZ) (a (c q1P q1P) (c aF (c mU mU)))
abbrev piW:=a yY aF
abbrev q1R:=f Fd Fd
abbrev piX:=f q1R q1R
abbrev q1S:=b (j (o piW piW) (j (a aF bI) (e G6 (a i7 mV)))) (a piX piX)
abbrev q1T:=A 20 (C 10 q1O q1O) (A 10 (r q1Q q1Q) (z q1S q1S))
abbrev q1U:=B 40 q1T q1T
abbrev piY:=B 80 q1U q1U
abbrev Cq:=e qN eT
abbrev piZ:=e Cq piW
abbrev q1V:=e fQ fQ
abbrev pi0:=i (e lX i5) q1V
abbrev pi1:=b (j piZ pi0) (a E1 q1M)
abbrev q1W:=d pi0 (a hF Aw)
abbrev q1X:=q q1W q1W
abbrev K0:=C 11 (z pi1 pi1) (y pi1 q1X)
abbrev q1Y:=B 21 K0 K0
abbrev K1:=a eT aF
abbrev Cr:=e s5 K1
abbrev q1Z:=o Cr Cr
abbrev pi2:=l Cr q1Z
abbrev q10:=j q1Z pi2
abbrev K2:=e s3 q1L
abbrev pi3:=o K2 K2
lemma q11:Aug 1 2 71 0 50 46 0:=matrix_leaf (by decide)
abbrev q12:=F 1 q11 K2
abbrev q13:=x (j pi3 (l K2 pi3)) (l (v q11 pi3) (o q12 q12))
abbrev pi4:=B 81 (A 42 q1Y q1Y) (B 39 (A 21 K0 K0) (B 18 (C 11 (A 5 q10 q10) (y (j (e Cr Cr) (e (e o8 pM1) (e hF (a i5 a9)))) (h pi2 pi2))) (A 9 q13 q13)))
abbrev q14:=D 650 (B 325 (C 156 (A 78 q1B q1B) (D 84 (A 36 q1C q1C) (B 48 (A 18 Cp Cp) (A 24 (A 12 (B 6 piR piR) (A 6 (s (D 2 (b (a (F 1 rNC (n qhG cG)) Dq) (b AC AC)) (p q1G q1G)) piS) (s piS piS))) (B 12 q1K q1K))))) (C 165 piY pi4)) (D 330 (D 160 piY piY) (D 165 pi4 pi4))
lemma rST:Aug 63 82 142 2574 0 0 0:=D 1287 q14 q14
abbrev q15:=b uN (b uN uN)
abbrev pi5:=c pz7 (a lW c4)
lemma rNE:Aug 1 4 35 0 29 28 0:=matrix_leaf (by decide)
abbrev q16:=a bU bU
abbrev q17:=a (a pAG c3) q16
abbrev q18:=a (T 0 pgV sS) (S 0 sS sS)
abbrev pi6:=B 4 (c (k rNE (i piN (e zC zC))) (d q17 q17)) (D 4 q18 (D 2 P5 P5))
abbrev q19:=b pS0 pS1
lemma rNF:Aug 1 3 35 0 24 27 0:=matrix_leaf (by decide)
abbrev K3:=i p7 qL
abbrev q2A:=d uN pO9
abbrev pi7:=a zC mV
abbrev q2B:=i q2A (B 1 pi7 pi7)
abbrev pi8:=B 4 (m (b rNF TP) (g K3 (a y4 sQ))) (D 2 q2B q2B)
abbrev K4:=C 14 (D 7 (q q19 q19) pi8) (D 7 pi8 pi8)
abbrev pi9:=b (x pi0 (l piZ piZ)) (a piM (c Aw (c piU piU)))
abbrev q2C:=C 14 (C 7 q1X pi9) (C 7 pi9 pi9)
abbrev q2D:=A 54 (A 27 (C 14 (D 7 (D 6 (a (d q15 q15) (a (f Ep Ep) (b pwW pwW))) (k pi5 pi5)) pi6) (D 7 pi6 pi6)) K4) (B 27 q2C q2C)
abbrev q2E:=B 108 q2D q2D
abbrev K5:=T 1 mJ eT
abbrev q2F:=c (l K5 (o K5 K5)) (a (c lX lX) vG)
lemma rNG:Aug 1 3 35 0 54 17 0:=matrix_leaf (by decide)
lemma rNH:Aug 1 3 35 0 18 29 0:=matrix_leaf (by decide)
abbrev q2G:=m rNG (k rNH (h i1 E0))
lemma K6:Aug 1 4 35 0 35 0 3:=matrix_leaf (by decide)
abbrev pjA:=b K6 K6
abbrev q2H:=d q2G (b K6 pjA)
abbrev q2I:=d (i pzQ q1V) (a (a cN a9) (a a9 a9))
abbrev q2J:=q q2I q2I
abbrev pjB:=d pjA pjA
abbrev pjC:=g q2G pjB
lemma rNI:Aug 1 4 17 0 16 13 0:=matrix_leaf (by decide)
abbrev q2K:=v pcN q07
abbrev q2L:=A 4 (B 1 rNI p4M) (B 2 q2K q2K)
abbrev K7:=g q2L pjB
abbrev q2M:=e qL fQ
abbrev pjD:=d iR iR
abbrev q2N:=a mU (a pjD pjD)
abbrev q2O:=c (T 3 (a rB Dk) (q r5 oU)) (a c9 qgD)
abbrev pjE:=C 33 (A 12 (A 6 (k q2F q2F) (j q2H q2H)) (y q2J q2J)) (A 17 (C 10 (h pjC pjC) (A 5 K7 K7)) (A 9 (z pjC K7) (y (g (d q2M Aw) (d q2N q2N)) (h q2O q2O))))
abbrev q2P:=B 57 pjE pjE
abbrev q2Q:=a cP a2
abbrev pjF:=d JA q2Q
abbrev pjG:=g JA pjF
abbrev q2R:=c pjG pjG
abbrev q2S:=j pjF (m q2Q (a Vp pBF))
abbrev q2T:=g (a Q2 aD) pjF
abbrev pjH:=j pjG q2T
abbrev q2U:=j pjH pjH
abbrev q2V:=d vD (a HC aS)
abbrev q2W:=j (d q2V q2V) q2T
abbrev q2X:=E 6 (j q2R pjH) (j q2W q2W)
lemma q2Y:Aug 1 9 27 0 81 18 0:=matrix_leaf (by decide)
lemma rNJ:Aug 1 9 27 0 81 0 6:=matrix_leaf (by decide)
lemma rNK:Aug 1 4 27 0 24 21 0:=matrix_leaf (by decide)
abbrev pjI:=a yK M4
abbrev q2Z:=k rNK (h (d jL jL) pjI)
abbrev q20:=d Jv Jv
abbrev K8:=a f1 Gg
abbrev K9:=g rzF K8
lemma rNL:Aug 1 5 15 0 10 13 0:=matrix_leaf (by decide)
abbrev q21:=c q2Z (a (a psK psK) (b rNL (a wJ F0)))
lemma Cs:Aug 1 3 35 0 30 25 0:=matrix_leaf (by decide)
abbrev q22:=d uP uP
abbrev pjJ:=g Cs q22
lemma q23:Aug 1 5 35 0 55 24 0:=matrix_leaf (by decide)
abbrev pjK:=a (a e8 r0) k7
abbrev q24:=e AH i8
abbrev q25:=i y6 qL
abbrev q26:=m q24 q25
abbrev q27:=D 5 (a (a xC rO) (a Du Du)) (D 5 K6 q2L)
lemma rNM:Aug 1 9 35 0 105 0 6:=matrix_leaf (by decide)
abbrev pjL:=j oV sV
lemma vM:Aug 1 9 9 0 27 0 6:=matrix_leaf (by decide)
abbrev q28:=k rNM (h (n B4 Nv) (n pjL (X 27 0 0 vM (V vM))))
lemma q29:Aug 1 2 17 0 22 6 0:=matrix_leaf (by decide)
abbrev pjM:=a (d q29 q29) dU
lemma pjN:Aug 1 5 35 0 35 28 0:=matrix_leaf (by decide)
abbrev La:=g s4 pW
abbrev pjO:=g s4 La
abbrev q3A:=b qM (g s4 pjO)
abbrev pjP:=e hH i8
abbrev q3B:=x K3 (l pjP pjP)
lemma rNN:Aug 1 3 35 0 21 28 0:=matrix_leaf (by decide)
abbrev q3C:=S 0 EU dT
abbrev Lb:=a q3C sQ
abbrev pjQ:=c Lb Lb
abbrev pjR:=D 7 (g (g pjM s5) (b pjN q3A)) (b q3B (g rNN pjQ))
abbrev q3D:=C 14 (D 7 (k q28 q28) pjR) (D 7 pjR pjR)
lemma rNO:Aug 1 6 9 0 24 5 0:=matrix_leaf (by decide)
abbrev q3E:=s tU D9
abbrev pjS:=g g0 (g g0 vA)
abbrev pjT:=b vM vM
abbrev q3F:=X 27 0 0 (V vM) pjT
abbrev q3G:=a (t (k rNO q3E) (d pjS pjS)) (b q3F q3F)
abbrev q3H:=c E6 px4
lemma rNP:Aug 1 9 9 0 18 0 7:=matrix_leaf (by decide)
abbrev q3I:=X 18 0 0 rNP (V I5)
abbrev Lc:=g lC oR
abbrev q3J:=a (c (a h2 h6) (n aR pDS)) psW
abbrev q3K:=B 1 q3J q3J
lemma q3L:Aug 1 7 9 0 28 5 0:=matrix_leaf (by decide)
abbrev pjU:=b q3L uA
abbrev q3M:=b q3L pjU
abbrev pjV:=g qC qk3
abbrev q3N:=w nO (Z 20 0 0 (U (V (U Do))) (V (U Do)))
abbrev q3O:=s (D 4 (f q3M q3M) (b (E 2 ptU ptU) (f pjU pjU))) (k (f pjV pjV) (g qIF (a q3N q3N)))
abbrev q3P:=o o8 o8
abbrev q3Q:=l q3P q3P
abbrev q3R:=T 0 psZ IG
abbrev q3S:=S 0 G9 PC
lemma q3T:Aug 1 2 35 0 30 20 0:=matrix_leaf (by decide)
abbrev mZ:=g q3T PG
abbrev q3U:=c (i (B 1 uN pSZ) (e u3 u3)) (d mZ mZ)
abbrev q3V:=k q3U q3U
abbrev q3W:=D 12 (r (B 4 q3Q q3Q) (c (h (i pr9 (p u3 u3)) (g ET q3R)) (g (c pzD pzD) q3S))) (D 6 q3V q3V)
abbrev q3X:=C 25 q3W q3W
abbrev q3Y:=E 50 q3X q3X
lemma rNQ:Aug 1 16 35 0 192 23 0:=matrix_leaf (by decide)
abbrev q3Z:=l pzT pzT
abbrev q30:=a GS GS
abbrev q31:=a JS ptE
abbrev q32:=o q31 q31
abbrev q33:=a (b mN mN) Nl
abbrev q34:=a mV mV
lemma Ld:Aug 1 2 18 0 10 13 0:=matrix_leaf (by decide)
abbrev q35:=l q34 (v Ld qL)
abbrev q36:=z (A 4 (W 0 (e c9 JY) q33) (B 2 q35 q35)) K7
abbrev q37:=B 20 (C 7 (B 8 rNQ (x q3Z q3Z)) (A 4 (s (c q30 q30) (c (a tJ i9) (a xK xK))) (l q32 q32))) (C 10 q36 q36)
lemma rNR:Aug 1 8 16 0 16 14 0:=matrix_leaf (by decide)
lemma q38:Aug 1 8 8 0 8 0 7:=matrix_leaf (by decide)
lemma rNS:Aug 1 9 16 0 9 15 0:=matrix_leaf (by decide)
abbrev q39:=a (a Df gE) s8
abbrev q4A:=o q39 q39
abbrev q4B:=E 4 (f (B 4 rNR (Z 3 0 4 (X 8 0 0 (V q38) q38) (V (l An An)))) (b rNS (n g4 qPG))) (l q4A q4A)
lemma q4C:Aug 1 18 64 0 378 43 0:=matrix_leaf (by decide)
abbrev q4D:=a DV DV
abbrev q4E:=a q4D q4D
abbrev pjW:=a (S 0 qKK hS) q4E
abbrev Le:=o pjW pjW
lemma q4F:Aug 1 4 8 1 21 0 0:=matrix_leaf (by decide)
abbrev q4G:=n bP CY
abbrev q4H:=t Ds Ds
lemma q4I:Aug 1 5 10 0 10 0 4:=matrix_leaf (by decide)
abbrev q4J:=a qZN (f (c aA (b q4I q4I)) (b Pe Pe))
abbrev q4K:=g i4 Fi
abbrev q4L:=g (a (p l0 (B 1 l0 q4K)) (f gF gF)) (n (b gX w9) pEE)
lemma Ct:Aug 1 9 16 0 45 11 0:=matrix_leaf (by decide)
abbrev q4M:=b Ct Ct
abbrev q4N:=b q4M q4M
abbrev q4O:=w (b q4F q4G) (w N2 (d Mn Mn))
abbrev q4P:=E 4 (c (a (a (g q4F (g peB (d q4G peB))) qeF) (g qME (a q4H q4H))) (b q4J q4J)) (E 2 (E 1 q4L q4L) (E 2 q4N (E 1 q4O q4O)))
lemma q4Q:Aug 1 3 35 0 45 20 0:=matrix_leaf (by decide)
lemma rNT:Aug 1 4 17 0 20 12 0:=matrix_leaf (by decide)
abbrev q4R:=e (a sB wH) (a sB cZ)
lemma pjX:Aug 1 8 35 0 70 0 6:=matrix_leaf (by decide)
abbrev q4S:=e (f kE kE) (a XD CR)
abbrev pjY:=z (F 5 (g q4Q (d q4Q pzZ)) (T 4 (B 1 rNT (e n2 (u cT rF))) (D 2 q4R q4R))) (r pjX (h (o q4S q4S) (c (a lG pEU) (g qCY (S 0 s1 s1)))))
abbrev q4T:=L 3 gK (k pBD pBE)
abbrev q4U:=u h7 v2
abbrev q4V:=D 20 (B 10 pjY (z (F 5 (c PG PG) (h (a (L 2 My (G 1 C6 C6)) (a nJ nJ)) (a q4T pq7))) (d (A 4 (a Q6 (d puW puW)) (h q4U qCT)) (a PA PC)))) (B 10 pjY pjY)
abbrev q4W:=C 40 q4V q4V
abbrev q4X:=D 260 (B 105 q3Y (B 35 (E 35 q37 q37) (B 10 (C 9 (A 8 q4B q4B) (B 9 q4C (z (l Le Le) (j Le (l pjW Le))))) (E 5 q4P q4P)))) (B 160 q3Y (E 80 q4W q4W))
lemma pjZ:Aug 1 13 17 0 68 0 9:=matrix_leaf (by decide)
abbrev q4Y:=d AA (b AA AA)
abbrev Lf:=k pjZ (j (d q4Y q4Y) (m pSW (a ER DX)))
abbrev q4Z:=k Lf Lf
abbrev q40:=a pv7 c8
lemma rNU:Aug 1 2 13 0 12 1 1:=matrix_leaf (by decide)
lemma q41:Aug 1 17 26 0 136 18 0:=matrix_leaf (by decide)
abbrev q42:=b pjZ pjZ
abbrev q43:=s YN (c p9K eU)
abbrev q44:=B 6 (b q42 q42) (k q43 q43)
abbrev q45:=D 6 q44 q44
abbrev q46:=a q4K c3
abbrev q47:=l (g AA GM) (p q46 q46)
lemma pj0:Aug 1 7 8 0 35 3 0:=matrix_leaf (by decide)
abbrev pj1:=b pj0 pj0
abbrev q48:=b pj1 pj1
abbrev q49:=D 7 (B 2 q47 q47) (A 7 (t q48 q48) (G 7 (u Pz T1) (D 4 (m jX phQ) (F 4 p4Z (E 2 S0 S0)))))
abbrev q5A:=D 11 q49 q49
abbrev q5B:=E 22 q5A q5A
abbrev q5C:=d Z6 Z6
lemma q5D:Aug 1 14 16 0 160 0 4:=matrix_leaf (by decide)
abbrev q5E:=a qVM pJ
abbrev q5F:=p q5E q5E
abbrev q5G:=l q5F q5F
lemma rNV:Aug 1 4 15 0 28 8 0:=matrix_leaf (by decide)
abbrev q5H:=B 2 rNV (a (E 1 gN gN) kN)
abbrev q5I:=E 1 (l q5H q5H) (g (a nM hI) (d Br qHF))
abbrev q5J:=d (h Ed qnB) (g JA qtD)
abbrev q5K:=q q5J q5J
lemma pj2:Aug 1 8 27 0 168 6 0:=matrix_leaf (by decide)
abbrev q5L:=b pj2 pj2
abbrev Lg:=d Bt (b Bt Bt)
abbrev q5M:=d Lg Lg
lemma rNW:Aug 1 6 27 0 81 0 3:=matrix_leaf (by decide)
abbrev q5N:=g Lg (b rNW (c K8 (c K8 K8)))
abbrev q5O:=h (d jM jM) pjI
lemma rNX:Aug 1 3 27 0 45 12 0:=matrix_leaf (by decide)
lemma rNY:Aug 1 2 27 0 6 24 0:=matrix_leaf (by decide)
abbrev q5P:=c q5O (d Jy (d rNX (d rNY (a i3 l9))))
abbrev q5Q:=j q5P q5P
lemma pj3:Aug 1 3 27 0 63 6 0:=matrix_leaf (by decide)
abbrev q5R:=c q5O (d Jy (d pj3 (b pj3 pj3)))
abbrev q5S:=j q5R q5R
abbrev q5T:=c Jo Jo
lemma rNZ:Aug 1 3 16 0 12 12 0:=matrix_leaf (by decide)
abbrev q5U:=f ps4 ps4
abbrev q5V:=s (f q5T q5T) (c (g (k rNZ tX) (b pDC FM)) (a q5U q5U))
abbrev q5W:=A 9 (s q5Q (c (h (n Y8 (c n2 psQ)) (c pjI (a YL YL))) (b pj2 q5L))) (s q5S q5V)
abbrev q5X:=B 18 q5W q5W
abbrev q5Y:=f (c KQ cM) fB
abbrev q5Z:=s q5Y q5Y
lemma pj4:Aug 1 8 18 0 72 9 0:=matrix_leaf (by decide)
abbrev q50:=s q5Z (c ph2 (b pj4 pj4))
lemma pj5:Aug 1 7 18 0 63 9 0:=matrix_leaf (by decide)
abbrev Cu:=b j0 j0
abbrev Lh:=d j0 Cu
abbrev q51:=g Cu XZ
abbrev q52:=c (b pj5 (b pj5 pj5)) (c Lh q51)
abbrev q53:=p z7 z7
abbrev pj6:=F 9 j0 (A 5 (E 2 q53 q53) (F 5 aA pg2))
abbrev q54:=d Cu Cu
lemma j6:Aug 1 9 64 0 189 43 0:=matrix_leaf (by decide)
abbrev q55:=e pDX pDX
abbrev pj7:=B 9 j6 (B 9 j6 (B 9 j6 (B 9 j6 (B 9 j6 (z (i q55 q55) (m (e pCT pCT) (e (e zS zS) (a (a lU aX) a2))))))))
abbrev q56:=C 9 pj7 pj7
abbrev q57:=b j6 j6
abbrev q58:=F 9 (b j6 q57) (D 9 q57 (B 9 j6 pj7))
abbrev q59:=b jA psN
abbrev q6A:=d (c Lh Lh) (a q59 q59)
abbrev q6B:=G 1 kC kC
abbrev q6C:=E 9 (C 18 q6A (A 9 pBN pBN)) (c (d (A 5 (G 2 q6B q6B) (r puK (F 5 hI pw3))) (b piQ piQ)) q6A)
lemma m0:Aug 1 9 32 0 81 23 0:=matrix_leaf (by decide)
abbrev pj8:=n hT uI
abbrev pj9:=c cM cM
lemma q6D:Aug 1 3 32 0 57 13 0:=matrix_leaf (by decide)
abbrev q6E:=b m0 m0
lemma pkA:Aug 1 3 32 0 51 15 0:=matrix_leaf (by decide)
abbrev q6F:=b pkA pkA
abbrev q6G:=f B3 B3
abbrev q6H:=b pcY pcY
abbrev q6I:=g hU (d q6H q6H)
abbrev q6J:=t q6I q6I
abbrev q6K:=q (D 6 (b m0 (b m0 (b m0 (b m0 (b m0 (a pj8 (f pj9 pj9))))))) (b (j pB8 (c pB8 (b q6D q6D))) (b m0 (b q6E q6E)))) (d (b (j q6F (c (a qyV dX) q6F)) (a q6G q6G)) (a q6J q6J))
abbrev q6L:=b Y7 Y7
abbrev Li:=g c5 jZ
abbrev Lj:=g c5 Li
abbrev q6M:=b pj0 pj1
abbrev q6N:=G 3 q6L (G 3 q6M (b (w f2 Jt) q6M))
abbrev pkB:=A 6 (h (G 3 q6L (b (f phQ pBS) (b Lj Lj))) q6N) (h q6N (b (f p30 (b Li Li)) (b pyP pyQ)))
abbrev q6O:=i (b ZD ZD) (i WH (i rU (p AT AT)))
lemma q6P:Aug 1 5 53 0 60 41 0:=matrix_leaf (by decide)
abbrev q6Q:=b q6P q6P
abbrev q6R:=b hU fB
abbrev pkC:=b hU q6R
abbrev q6S:=c qnA pA
abbrev q6T:=G 3 (b hU (b hU pkC)) (b (k hU q6S) pkC)
abbrev pkD:=c fP fP
abbrev q6U:=f qxI pkD
abbrev q6V:=A 6 (G 3 q6T q6T) (q (b q6U q4N) (b (k Ct q6U) (b Ct (b Ct pj8))))
lemma q6W:Aug 1 6 32 0 126 11 0:=matrix_leaf (by decide)
lemma pkE:Aug 1 3 32 0 63 11 0:=matrix_leaf (by decide)
abbrev q6X:=b pkE pkE
abbrev q6Y:=a qKG gG
abbrev q6Z:=l (b q6W q6W) (l q6X (e q6Y q6Y))
lemma pkF:Aug 1 5 32 0 55 21 0:=matrix_leaf (by decide)
abbrev pkG:=b pkF (b pkF pkF)
abbrev q60:=e A5 pB1
abbrev q61:=d psT psT
abbrev q62:=d (d Zz (a rM rM)) (a q61 q61)
abbrev q63:=E 1 q62 q62
lemma q64:Aug 1 5 14 0 60 2 0:=matrix_leaf (by decide)
abbrev q65:=g iH pS9
abbrev q66:=f (c Iq (b q64 q64)) (f q65 q65)
lemma pkH:Aug 1 7 32 0 147 11 0:=matrix_leaf (by decide)
abbrev pkI:=E 21 (C 9 q6V (r (B 2 q6Z q6Z) (z (d pkG pkG) (D 5 pkG (b (m (e pD pD) q60) (a EK (a n5 kR))))))) (C 9 q6V (r (i q63 q63) (k (e q66 q66) (c (m (d pkE q6X) (d q60 (a a2 A6))) (b pkH (b pkH pkH))))))
abbrev q67:=D 84 (B 42 (C 21 (D 12 pkB pkB) (D 9 pkB (D 5 (D 2 q6O q6O) (d (b (j (e uY (e HC mA)) (i Zn (i jM (i a5 (i aG rH))))) (a Zy (g FV (a iP dY)))) (b q6Q q6Q))))) pkI) (B 42 pkI pkI)
abbrev rN0:=G 342 (B 171 (C 111 (A 88 (G 24 (B 12 (E 6 q4Z q4Z) (B 6 (s Lf Lf) (b (j (e (o q40 q40) (f (f yE M1) Hj)) (j (a AW (b Bf Bf)) (l qqN (i tT (v rNU (i aM QN)))))) (b q41 q41)))) (G 12 q45 q45)) (D 44 q5B q5B)) (B 72 (A 18 (B 18 (f (c (c (i qTG (o Gh Gh)) (a f3 (a peZ peZ))) (c q5C q5C)) (f (f If If) (b q5D q5D))) (C 10 (A 4 q5G q5G) (A 5 q5I q5I))) (E 6 (y q5K q5K) (b (y q5L (F 6 vD (F 6 vD (h Se (c qu0 Zo))))) (c (g BQ q5M) q5N)))) (B 36 q5X q5X))) (C 90 (D 18 (B 18 (B 45 q4C (B 27 (A 9 q50 q50) (A 9 (E 18 q52 (C 9 pj6 pj6)) (f (c pj6 (c q54 q54)) q52)))) q56) (D 9 q58 q58)) (D 18 (B 18 (A 27 q6C q6C) q56) (A 9 q6K q6K)))) (G 171 q67 q67)
lemma rSU:Aug 64 80 141 2551 0 0 0:=D 1690 (C 429 (D 216 q2E q2E) (D 201 (B 114 q2P q2P) (B 108 (B 57 (A 18 (A 9 (E 6 (j q2R q2S) q2U) q2X) (A 9 q2X (s q2U (c q2S (b q2Y (b q2Y rNJ)))))) pjE) (A 54 (A 27 (B 15 (E 6 (j (c q2Z q20) (j q20 (d (h pKM (e qsL xA)) (g BQ (d ZT K9))))) (j q21 q21)) (C 10 (z (d pjJ pjJ) (D 5 (b q23 pjK) (b q26 pjK))) (z q27 q27))) q3D) (A 27 q3D (C 14 (D 7 (h q3G q3G) (B 4 (a (a q3H q3I) (c (d Lc Lc) (g Lc sQ))) (i q3K q3K))) (A 7 q3O q3O))))))) (A 760 (G 465 q4X q4X) rN0)
abbrev pkJ:=B 27 K4 K4
abbrev pkK:=c lW lW
abbrev q68:=a pkK vG
abbrev q69:=b (c K3 hF) q68
lemma Lk:Aug 1 4 9 0 12 6 0:=matrix_leaf (by decide)
lemma rN1:Aug 1 2 9 0 2 0 2:=matrix_leaf (by decide)
lemma q7A:Aug 1 2 17 0 12 11 0:=matrix_leaf (by decide)
abbrev q7B:=g q7A hC
abbrev q7C:=f (Z 3 1 0 XD (V gE)) Y8
abbrev q7D:=a (a e7 kM) q8
abbrev q7E:=i q2A (B 1 q7D q7D)
abbrev q7F:=a Aj Ph
abbrev q7G:=b (c q3B piM) (a (c q7F q7F) (c aF (c vG vG)))
abbrev q7H:=E 108 (D 54 pkJ pkJ) (D 54 pkJ (B 27 K4 (C 14 (D 7 (q q69 q69) (B 4 (i (c (e (a gE gE) (B 1 Lk (F 1 rN1 (a X2 aZ)))) (d q7B q7B)) (e q7C q7C)) (D 2 q7E q7E))) (B 7 q7G q7G))))
lemma q7I:Aug 1 6 16 0 66 5 0:=matrix_leaf (by decide)
abbrev q7J:=c jT jT
abbrev q7K:=H 1 Ek (c WV DG)
abbrev q7L:=d qdE FV
abbrev pkL:=s (E 2 (o (b q7I q7I) (a (f lM Vj) (f q7J q7J))) (E 1 q7K q7K)) (c (c (i (e gS pK) (p z8 z8)) (d FV FV)) (c q7L q7L))
abbrev pkM:=h jN ZW
abbrev Cv:=f eF eF
abbrev Ll:=a Cv Cv
abbrev q7M:=q (a Uw Uw) (b qU7 Ll)
lemma q7N:Aug 1 7 32 0 112 16 0:=matrix_leaf (by decide)
abbrev q7O:=b q7N q7N
lemma rN2:Aug 1 3 32 0 18 26 0:=matrix_leaf (by decide)
abbrev q7P:=B 2 peN qU6
abbrev q7Q:=f rE dI
lemma q7R:Aug 1 14 16 0 112 8 0:=matrix_leaf (by decide)
abbrev q7S:=c QQ Np
abbrev q7T:=b (E 1 q7S q7S) (c WR WR)
abbrev q7U:=B 4 (b (j (a pL P3) (e (E 1 q7Q q7Q) (c Ew (d tL tL)))) (b q7R q7R)) (E 2 q7T q7T)
abbrev pkN:=A 27 (B 15 (B 6 pkL pkL) (B 9 pkL (f (c (F 6 (k BQ pkM) (F 6 ZT (q pkM pkM))) (g K9 q5M)) (c (g K9 (d K9 Lg)) q5N)))) (C 14 (D 7 (h q7M q7M) (D 7 (b q7O q7O) (B 7 (a phO phO) (F 4 (k rN2 (e tR Fv)) (i q7P q7P))))) (A 7 q7U q7U))
abbrev pkO:=B 54 pkN pkN
lemma Lm:Aug 1 3 16 0 15 11 0:=matrix_leaf (by decide)
abbrev q7V:=b Lm Lm
abbrev q7W:=d q7V q7V
abbrev q7X:=g jX pTT
abbrev q7Y:=b t4 t4
abbrev q7Z:=d q7Y q7Y
abbrev q70:=t (X 6 0 0 gX (V sM)) Ao
lemma pkP:Aug 1 6 16 0 30 11 0:=matrix_leaf (by decide)
abbrev q71:=b pkP pkP
abbrev q72:=m (a q70 q70) (d (k pkP (v pF (p pF pF))) (b q71 q71))
lemma pkQ:Aug 1 6 16 0 24 12 0:=matrix_leaf (by decide)
abbrev Ln:=a (b pkQ pkQ) (a (f aJ puN) p9W)
abbrev q73:=b (c (e A5 zS) (a a2 (a fH bR))) Ln
lemma rN3:Aug 1 6 32 0 57 23 0:=matrix_leaf (by decide)
lemma q74:Aug 1 14 64 0 406 35 0:=matrix_leaf (by decide)
lemma rN4:Aug 1 6 64 0 174 35 0:=matrix_leaf (by decide)
abbrev pkR:=a (f x0 q6) kV
lemma rN5:Aug 1 2 64 0 58 35 0:=matrix_leaf (by decide)
abbrev q75:=m rN5 (e (i dX tR) (a pB7 dX))
abbrev q76:=k q75 q75
abbrev pkS:=A 429 (E 216 q7H (D 108 pkO pkO)) (E 213 q7H (D 105 pkO (B 51 pkN (B 33 (A 9 (s q5Q q5V) (s q5S (s (c (g Lm (d zJ zJ)) (c q7W q7W)) (c (m (b Lm zJ) q0U) (a q7X (f q7Z q7Z)))))) (C 21 (A 6 (h q72 q72) (m (k Ln q73) (q (b rN3 Ln) q73))) (B 21 q74 (B 21 q74 (C 12 (B 9 rN4 (h (h pkR pkR) (a pkR (a kV kV)))) (D 6 q76 q76)))))))))
lemma rSV:Aug 64 81 142 2583 0 0 0:=D 1722 pkS (B 861 pkS pkS)
lemma pkT:Aug 1 35 65 0 560 49 0:=matrix_leaf (by decide)
lemma q77:Aug 1 2 32 0 38 13 0:=matrix_leaf (by decide)
abbrev Lo:=a pZ4 hG
abbrev Lp:=e (a pF jJ) (e jJ AH)
abbrev q78:=v (a (d q77 q77) Lo) Lp
abbrev pkU:=i aX (i aG y3)
abbrev q79:=i (a Fv dX) (i dX pkU)
lemma q8A:Aug 1 6 32 0 120 12 0:=matrix_leaf (by decide)
lemma q8B:Aug 1 6 16 0 60 6 0:=matrix_leaf (by decide)
abbrev Lq:=c hG hG
abbrev Lr:=c hG Lq
abbrev q8C:=z (l Lp Lp) (j Lp q79)
abbrev q8D:=B 25 pkT (C 18 (j (l q78 q78) (c q79 (a (b q8A q8A) (a (b q8B q8B) Lr)))) (C 9 q8C q8C))
abbrev Ls:=e dZ hH
abbrev pkV:=e (a pH dZ) Ls
abbrev pkW:=l pkV pkV
abbrev pkX:=z pkW (j pkV (i (a t2 tP) (e t2 p7)))
abbrev q8E:=B 35 pkT (C 18 (C 9 (x pkW pkW) pkX) (C 9 pkX pkX))
abbrev q8F:=B 70 (B 25 q8D q8D) (B 35 q8E (B 35 pkT q8E))
abbrev Cw:=e dZ E7
lemma q8G:Aug 1 2 16 0 24 4 0:=matrix_leaf (by decide)
abbrev Lt:=d q8G q8G
abbrev q8H:=a (a Fi (a aC MF)) Lt
lemma q8I:Aug 1 4 33 0 88 11 0:=matrix_leaf (by decide)
abbrev q8J:=a (d q8H q8H) (b q8I q8I)
abbrev q8K:=c (j (e FS Cw) (i (a pB1 dX) (e Fv p7))) (c q8J q8J)
abbrev q8L:=r q8K q8K
abbrev q8M:=B 10 q8L q8L
lemma rN6:Aug 1 2 32 0 10 27 0:=matrix_leaf (by decide)
abbrev q8N:=a (D 2 pkA (D 2 rN6 (e zV zV))) (a Br (a pJ pJ))
abbrev q8O:=D 2 q8N q8N
abbrev q8P:=a qUX Bc
lemma rN7:Aug 1 7 8 0 8 0 6:=matrix_leaf (by decide)
abbrev q8Q:=E 1 (o q8P q8P) (f (B 1 rN7 (c tN E8)) (f rR rR))
lemma rN8:Aug 1 3 16 0 30 1 1:=matrix_leaf (by decide)
lemma q8R:Aug 1 3 16 0 30 6 0:=matrix_leaf (by decide)
abbrev q8S:=i t2 Qa
abbrev q8T:=d q8S (a a2 o5)
lemma pkY:Aug 1 3 33 0 72 9 0:=matrix_leaf (by decide)
abbrev q8U:=a Bx Bx
lemma pkZ:Aug 1 3 33 0 54 15 0:=matrix_leaf (by decide)
abbrev pk0:=h (a q8U q8U) (m pkZ (m pkZ (m pkZ (h (a i9 i9) SZ))))
lemma q8V:Aug 1 6 33 0 66 22 0:=matrix_leaf (by decide)
abbrev q8W:=b q8V q8V
abbrev q8X:=v FS pDY
abbrev pk1:=a bV bV
abbrev q8Y:=F 9 (k pk0 pk0) (D 9 (a Ln q8W) (k (h q8X (c (h pk1 Fn) (a a2 i1))) pk0))
lemma rN9:Aug 1 9 65 0 153 48 0:=matrix_leaf (by decide)
lemma q8Z:Aug 1 3 65 0 114 27 0:=matrix_leaf (by decide)
abbrev q80:=a pDZ i6
abbrev qO:=e aO cE
abbrev q81:=i (a (a e7 aV) gG) (o qO qO)
lemma rOA:Aug 1 9 65 0 216 41 0:=matrix_leaf (by decide)
lemma q82:Aug 1 6 32 0 108 14 0:=matrix_leaf (by decide)
abbrev qP:=c Bd Bd
abbrev q83:=c Bd qP
abbrev pk2:=j (B 6 rN9 (y (b q8Z q8Z) (h (l Qo (o Qo Qo)) (j q80 q81)))) (k rOA (c (h (b ryM ryN) (h dX pO8)) (a (b q82 q82) q83)))
abbrev q84:=a (n rK cJ) mN
abbrev q85:=i pZX (p q84 q84)
lemma q86:Aug 1 10 32 0 100 22 0:=matrix_leaf (by decide)
abbrev q87:=c aH PD
lemma q88:Aug 1 8 18 0 54 0 5:=matrix_leaf (by decide)
lemma q89:Aug 1 17 18 0 90 0 12:=matrix_leaf (by decide)
abbrev q9A:=b q89 q89
abbrev q9B:=B 27 (B 9 pk2 pk2) (B 18 pk2 (A 9 (z (l q85 q85) (r q86 (r q86 (j pDY q8X)))) (b (s q5Z (c ph2 (f q9 q9))) (f (c q87 (b q88 q88)) q9A))))
abbrev Lu:=E 181 (B 120 q8F q8F) (D 90 (B 51 (C 20 q8M q8M) (B 30 (C 13 (x q8O q8O) (A 7 (h q8Q q8Q) (j (m (e (d rN8 (b q8R q8R)) (a (u gB wL) Kd)) q8T) (m (d pkY (b pkY pkY)) q8T)))) (C 15 q8Y q8Y))) (D 45 q9B q9B))
abbrev q9C:=B 421 Lu Lu
lemma rSW:Aug 65 78 140 2526 0 0 0:=D 1684 (A 421 Lu Lu) (A 842 q9C q9C)
lemma Cx:Aug 1 17 66 0 357 45 0:=matrix_leaf (by decide)
abbrev pk3:=a tN a8
abbrev Cy:=e dZ pk3
abbrev pk4:=a i2 aW
abbrev q9D:=T 1 hS pk4
abbrev pk5:=W 1 (e (e dZ qO) Cy) (e q4E q9D)
lemma q9E:Aug 1 2 33 0 42 12 0:=matrix_leaf (by decide)
abbrev q9F:=d q9E q9E
lemma q9G:Aug 1 2 8 0 12 2 0:=matrix_leaf (by decide)
abbrev q9H:=d q9G q9G
lemma rOB:Aug 1 3 5 1 4 2 0:=matrix_leaf (by decide)
abbrev Lv:=p Cw Cw
abbrev q9I:=l Lv Lv
lemma pk6:Aug 1 9 17 0 68 0 5:=matrix_leaf (by decide)
abbrev q9J:=C 9 (g fO tH) Fh
abbrev q9K:=A 18 (t ptQ ptQ) (D 18 (b pk6 (b pk6 pk6)) (H 18 (t (f rD rD) (t pr6 pr6)) (X 6 9 9 (V q9J) q9J)))
lemma qQ:Aug 1 9 66 0 234 40 0:=matrix_leaf (by decide)
abbrev Lw:=e c7 cE
abbrev Lx:=h oT lS
abbrev q9L:=u cB DH
abbrev q9M:=C 45 (B 17 (B 12 (b Cx Cx) (y (j pk5 pk5) (j pk5 (m (a q9F (a Lt (a q9H gY))) (e (e (a (a X2 a0) aX) p7) (e A6 (e aX (e a0 (b rOB pvA))))))))) (B 17 Cx (B 17 Cx (B 17 Cx (C 9 (A 4 q9I q9I) (z (i Lv Lv) (m (e Cw Cw) (e (i pk1 Qa) (e a2 zA))))))))) (C 9 (A 18 q9K q9K) (B 9 qQ (B 9 qQ (B 9 qQ (B 9 qQ (B 9 qQ (B 9 qQ (B 9 qQ (a (A 9 ptR (z (l Lw Lw) (j Lw Lx))) (a q9L XR))))))))))
abbrev q9N:=E 74 q9M q9M
lemma vN:Aug 1 17 66 0 323 47 0:=matrix_leaf (by decide)
abbrev Ly:=e dZ AH
abbrev Lz:=p Ly Ly
abbrev q9O:=l Lz Lz
abbrev pk7:=a l2 aP
abbrev q9P:=e (e zS c6) (e a2 pk7)
lemma pk8:Aug 1 4 66 0 156 27 0:=matrix_leaf (by decide)
abbrev q9Q:=b pk8 pk8
lemma q9R:Aug 1 4 66 0 44 55 0:=matrix_leaf (by decide)
abbrev pk9:=o Cy Cy
abbrev q9S:=i pk9 pk9
abbrev plA:=x (d q9Q q9Q) (F 4 pk8 (B 4 (b q9R q9R) q9S))
abbrev q9T:=B 4 plA plA
abbrev q9U:=C 16 (B 17 vN (B 17 vN (B 17 vN (B 17 vN (B 17 vN (B 17 vN (C 9 (A 4 q9O q9O) (z (i Lz Lz) (m (e Ly Ly) q9P))))))))) (C 8 q9T q9T)
abbrev q9V:=c Nm Nm
abbrev q9W:=e (f q9V q9V) (n (c ptK DG) fB)
abbrev q9X:=a (h dX pN8) (a o6 bJ)
lemma q9Y:Aug 1 3 66 0 105 31 0:=matrix_leaf (by decide)
abbrev q9Z:=b q9Y q9Y
abbrev q90:=c q9X q9Z
abbrev q91:=j q9X q90
abbrev q92:=y (e q9W q9W) q91
abbrev q93:=H 3 fB (f KQ iN)
lemma q94:Aug 1 8 18 0 36 0 6:=matrix_leaf (by decide)
abbrev q95:=b (E 6 (f (f (c jG gU) fB) pj8) (s q93 q93)) (f (c (b q94 q94) q87) q9A)
abbrev plB:=a (a C2 bP) cM
abbrev q96:=o o9 o9
abbrev plC:=i fS qL
abbrev q97:=c (D 2 plC (v AJ (e qO uK))) q22
lemma plD:Aug 1 2 35 1 34 0 0:=matrix_leaf (by decide)
abbrev q98:=p plD plD
abbrev q99:=c TF TF
abbrev raA:=h (p c6 c6) (a lG (d dQ dQ))
abbrev raB:=a v3 (a wR wR)
lemma rOC:Aug 1 3 18 0 15 13 0:=matrix_leaf (by decide)
lemma raC:Aug 1 2 33 0 24 21 0:=matrix_leaf (by decide)
abbrev raD:=s B4 pjL
abbrev plE:=h (f pkD pkD) raD
lemma plF:Aug 1 3 33 0 36 21 0:=matrix_leaf (by decide)
abbrev raE:=m plF (q plF (h pk1 (h aB lS)))
lemma rOD:Aug 1 4 33 0 40 23 0:=matrix_leaf (by decide)
abbrev raF:=a dZ hC
abbrev raG:=b rOD (d raF raF)
abbrev raH:=n kC nD
abbrev raI:=o raH raH
lemma raJ:Aug 1 5 17 0 30 11 0:=matrix_leaf (by decide)
abbrev raK:=i (E 2 raI raI) (c (p fS fS) (b raJ (a rN OH)))
abbrev raL:=B 60 (C 18 (B 8 q92 q92) (A 9 q95 q95)) (E 30 (C 15 (B 10 (h (l (c plB plB) (l plB q96)) (f (j A6 (c tX A6)) (n hT yC))) (z q97 q97)) (B 10 (c (x (g plD La) (l q98 q98)) (g s4 q99)) (z (c raA (a raB JG)) (j (p o8 o8) (q mZ (h TN (k rOC G7))))))) (B 18 (E 6 (j (c (i pZV q96) (g raC (g raC (a zP hC)))) plE) (j plE plE)) (E 9 (y (c raE raG) raK) (j raK (j raG (m plF raE))))))
abbrev raM:=B 188 (E 33 q9U q9U) (E 94 raL raL)
abbrev raN:=d mJ mJ
lemma rOE:Aug 1 2 17 0 8 13 0:=matrix_leaf (by decide)
abbrev raO:=c ET pxI
abbrev raP:=a Lj Lj
abbrev raQ:=c piV piV
lemma f7:Aug 1 2 35 0 20 25 0:=matrix_leaf (by decide)
abbrev raR:=g f7 y1
abbrev raS:=z raR KZ
abbrev plG:=z raQ raS
abbrev raT:=E 10 (z (h (l (c raN raN) (l (g rOE (a uC fE)) (p hH hH))) (c raO raP)) plG) (z (c (z y1 KZ) raQ) plG)
abbrev raU:=E 20 raT raT
abbrev raV:=a Lt (a q9H iX)
abbrev plH:=c raV raV
abbrev raW:=b (c q81 (a qVD pB)) (c plH plH)
lemma raX:Aug 1 9 66 0 99 55 0:=matrix_leaf (by decide)
abbrev raY:=j (e Cy Cy) (e (i pzV pkU) (e dX fS))
lemma raZ:Aug 1 18 66 0 342 47 0:=matrix_leaf (by decide)
abbrev ra0:=B 9 raZ (B 9 raZ (j q91 (j q9Z q90)))
abbrev ra1:=a Lt (a nS qKD)
abbrev ra2:=B 2 (c ra1 ra1) pk9
abbrev ra3:=l ra2 ra2
abbrev plI:=d plC uP
abbrev plJ:=S 0 (p EY (F 1 q7A o9)) Tp
abbrev ra4:=F 1 Cs plJ
abbrev ra5:=o ra4 ra4
abbrev ra6:=z (l (c plI (d Cs (b Cs uP))) ra5) (j ra5 (c plI pjJ))
lemma rOF:Aug 1 6 8 0 8 0 5:=matrix_leaf (by decide)
abbrev ra7:=F 5 uP (h (a (B 2 rOF (E 1 DM DM)) MO) (a (H 3 wL (k gX sT)) MO))
lemma rOG:Aug 1 17 35 0 105 0 14:=matrix_leaf (by decide)
lemma ra8:Aug 1 2 35 0 40 15 0:=matrix_leaf (by decide)
abbrev ra9:=e O0 IJ
abbrev rbA:=j yP ra9
abbrev rbB:=h (o pk7 pk7) rbA
abbrev rbC:=C 10 (z ra7 ra7) (B 10 rOG (z (F 5 (d ra8 ra8) rbB) (z mZ rbB)))
abbrev plK:=C 40 (A 10 ra6 ra6) (A 20 rbC rbC)
abbrev rbD:=B 180 (B 45 (B 40 raU raU) (E 21 (C 9 (C 9 (h raW raW) (B 9 raX (B 9 raX (z q9S raY)))) ra0) (C 9 (x (A 4 ra3 ra3) plA) ra0))) (B 120 plK (B 60 plK plK))
abbrev rbE:=A 610 (B 254 raM raM) (B 305 rbD rbD)
lemma rSX:Aug 66 77 140 2532 0 0 0:=F 2236 (A 148 q9N q9N) (D 1118 rbE rbE)
abbrev rbF:=a (n prZ zH) (g gV k2)
abbrev rbG:=B 1 rbF rbF
abbrev rbH:=b fB fB
lemma rOH:Aug 1 4 10 1 27 0 0:=matrix_leaf (by decide)
lemma rOI:Aug 1 8 9 0 36 0 4:=matrix_leaf (by decide)
abbrev rbI:=c tV tV
abbrev rbJ:=u vT uC
abbrev LA:=d rbJ rbJ
abbrev rbK:=c LA LA
lemma rbL:Aug 1 8 10 0 40 0 4:=matrix_leaf (by decide)
abbrev rbM:=b pv2 rbL
abbrev plL:=f Y2 rbM
abbrev plM:=s (f (b (k rOI (s Cd qjR)) rbI) (b rbK rbK)) (B 2 plL (B 1 plL plL))
abbrev rbN:=f rbM Az
abbrev rbO:=b Ah Ah
abbrev rbP:=a (d lE sA) pB2
lemma Cz:Aug 1 6 16 0 36 10 0:=matrix_leaf (by decide)
abbrev rbQ:=b uJ Ar
abbrev rbR:=d rbQ rbQ
abbrev rbS:=d (k Cz (k Cz (k Cz qZ5))) (a rbR rbR)
abbrev rbT:=b (w dM mE) Bx
abbrev rbU:=G 1 rbT rbT
lemma rbV:Aug 1 10 12 0 24 0 8:=matrix_leaf (by decide)
abbrev rbW:=G 3 (G 2 rbU rbU) (b (b (j pb2 qqW) (b rbV rbV)) (c phM phM))
lemma rOJ:Aug 1 2 39 0 24 27 0:=matrix_leaf (by decide)
abbrev rbX:=j BC (i (e mV EG) PL)
abbrev rbY:=j (j (c BC BC) (m rOJ rbX)) (c rbX (a YF (a iZ (b rvE rvF))))
abbrev rbZ:=B 6 rbY rbY
lemma plN:Aug 1 11 39 0 154 25 0:=matrix_leaf (by decide)
abbrev rb0:=b plN plN
abbrev rb1:=b rb0 rb0
lemma rOK:Aug 1 12 19 0 36 16 0:=matrix_leaf (by decide)
abbrev rb2:=m JL (q JL (k JL qDZ))
abbrev rb3:=q rb2 rb2
abbrev rb4:=d (n h4 (w aJ pqI)) (d pEH pEH)
abbrev rb5:=a rb4 rb4
abbrev rb6:=D 51 (E 25 (G 12 (B 6 (o (D 2 rbG rbG) (e (b hU rbH) (b (c (b rOH Pl) qiM) phB))) plM) (B 6 plM plM)) (G 14 (B 6 (r (f rbN rbN) (l (c (q Ah (q rv0 (a Om aA))) (d rbO rbO)) (o rbP rbP))) (s rbS rbS)) (G 7 rbW rbW))) (B 27 (B 12 rbZ rbZ) (C 27 (b plN (b rb1 rb1)) (a (B 12 (B 15 rOK (E 6 (y (a (O 1 KH kC) pqI) (h kX kX)) (s GF GF))) (y rb3 rb3)) (d rb5 rb5))))
lemma rOL:Aug 1 6 66 0 153 41 0:=matrix_leaf (by decide)
abbrev vO:=e (a piK piK) q9D
abbrev plO:=v vO (p vO vO)
abbrev rb7:=a q8W (a (b Cz Cz) Lr)
abbrev plP:=b plO rb7
lemma rb8:Aug 1 10 16 0 100 6 0:=matrix_leaf (by decide)
abbrev rb9:=c hG (c Lq Lq)
lemma rcA:Aug 1 10 33 0 220 11 0:=matrix_leaf (by decide)
lemma rOM:Aug 1 2 32 0 32 0 1:=matrix_leaf (by decide)
abbrev rcB:=e hS pk4
abbrev plQ:=e (d rOM ryY) rcB
abbrev rcC:=p plQ plQ
lemma rcD:Aug 1 10 33 0 160 17 0:=matrix_leaf (by decide)
abbrev rcE:=b (j rcC (v plQ rcC)) (a (b rcD rcD) (c Bd (c qP qP)))
abbrev plR:=e nQ pEW
abbrev rcF:=A 4 (i n4 plR) (i plR plR)
lemma rcG:Aug 1 3 39 0 36 27 0:=matrix_leaf (by decide)
abbrev rcH:=b rcG rcG
abbrev rcI:=c rcF (d rcH rcH)
lemma plS:Aug 1 8 39 0 216 12 0:=matrix_leaf (by decide)
lemma plT:Aug 1 5 39 0 135 12 0:=matrix_leaf (by decide)
abbrev LB:=C 12 (c rcI (b plS (b plS plS))) (y rcI (c rcF (b plT (b plT plT))))
abbrev rcJ:=E 18 LB LB
abbrev rcK:=B 18 LB LB
abbrev rcL:=B 36 rcK rcK
lemma plU:Aug 1 5 66 0 165 33 0:=matrix_leaf (by decide)
abbrev rcM:=b plU plU
lemma rON:Aug 1 6 33 0 0 33 0:=matrix_leaf (by decide)
lemma rOO:Aug 1 6 33 0 0 0 6:=matrix_leaf (by decide)
abbrev plV:=a (a EP aX) cN
abbrev rcN:=y rcM (A 6 (b rON rOO) (j plV plV))
abbrev rcO:=B 6 rcN rcN
lemma rOP:Aug 1 11 66 0 171 51 0:=matrix_leaf (by decide)
lemma rcP:Aug 1 8 66 0 72 57 0:=matrix_leaf (by decide)
abbrev rcQ:=g g8 ptS
abbrev rcR:=F 15 (b plU rcM) (B 15 rcP (B 15 rcP (A 7 (A 4 U1 (h (w A4 (c Kl Kl)) rcQ)) (A 4 (g tX (c pB5 pB5)) (h (g l2 (c Fw Fw)) rcQ)))))
abbrev plW:=B 15 rcR rcR
lemma rOQ:Aug 1 6 66 0 114 47 0:=matrix_leaf (by decide)
lemma rOR:Aug 1 3 66 0 45 51 0:=matrix_leaf (by decide)
abbrev rcS:=g Fn y4
lemma rOS:Aug 1 5 16 0 16 0 4:=matrix_leaf (by decide)
lemma plX:Aug 1 3 66 0 57 47 0:=matrix_leaf (by decide)
abbrev rcT:=m plX (q plX (k plX q9P))
abbrev plY:=q rcT rcT
abbrev rcU:=C 12 (D 6 (B 9 rOQ (F 9 rOR (A 4 (h (g tR (a Fw Fw)) rcS) (h (B 1 rOS (a (f CZ bB) xE)) (g Lx q3C))))) plY) (D 6 plY plY)
abbrev rcV:=i (h pDE (h D0 (k O7 pAR))) (i pDE (a (L 2 a4 (G 1 Dn Dn)) (u a4 n1)))
abbrev rcW:=z rcV rcV
lemma rOT:Aug 1 20 66 0 700 31 0:=matrix_leaf (by decide)
lemma rcX:Aug 1 5 66 0 215 23 0:=matrix_leaf (by decide)
lemma rcY:Aug 1 10 66 0 430 23 0:=matrix_leaf (by decide)
lemma rOU:Aug 1 10 16 0 90 7 0:=matrix_leaf (by decide)
abbrev rcZ:=b pAY rb9
abbrev rc0:=b (j (e qU0 (a qUZ tV)) (h Ll (h Cv (s eF (m rC (q rC pEV)))))) (a (b rOU (f Az Az)) rcZ)
abbrev rc1:=z rc0 rc0
abbrev plZ:=C 45 (B 27 rcU rcU) (B 20 (r (C 10 rcW rcW) (r rOT (c (c raY (b rcX rcX)) (b rcY rcY)))) (A 10 rc1 rc1))
abbrev pl0:=G 411 (D 246 (E 99 rb6 rb6) (B 144 (B 72 (C 15 (C 9 (q (k rOL plO) (k rb7 plP)) (F 6 plO (q plP plP))) (B 10 (c (j (o vO vO) (m (a Lo q9F) (o (e VR (e jJ hH)) vO))) (a (a (b rb8 rb8) rb9) (b rcA rcA))) (z rcE rcE))) (B 36 rcJ rcJ)) (E 72 rcL rcL))) (D 198 (B 99 (C 60 (D 30 (B 12 rcO (B 12 rOP rcO)) plW) (D 30 plW plW)) plZ) (B 99 plZ plZ))
lemma rSY:Aug 66 78 141 2565 0 0 0:=L 1710 pl0 (G 855 pl0 pl0)
lemma pl1:Aug 1 4 33 0 56 19 0:=matrix_leaf (by decide)
abbrev rc2:=e jJ o9
abbrev rc3:=B 2 pl1 (p rc2 rc2)
lemma rOV:Aug 1 2 33 0 15 26 0:=matrix_leaf (by decide)
abbrev rc4:=a jJ hC
lemma pl2:Aug 1 6 33 0 54 24 0:=matrix_leaf (by decide)
abbrev rc5:=k pl2 (k pl2 (k pl2 (v Ls (p Ls Ls))))
abbrev pl3:=j rc5 rc5
abbrev rc6:=B 6 (j (D 2 rc3 rc3) (d (k pl1 (m rOV (h zJ Fn))) (b pl1 (d rc4 rc4)))) pl3
abbrev rc7:=a pvM cD
lemma rOW:Aug 1 3 24 0 24 16 0:=matrix_leaf (by decide)
lemma rOX:Aug 1 3 24 0 24 0 2:=matrix_leaf (by decide)
abbrev rc8:=b rOW rOX
abbrev rc9:=d (p rc7 rc7) (d rc8 rc8)
abbrev rdA:=D 2 rc9 rc9
abbrev rdB:=c iL iL
lemma rdC:Aug 1 2 6 0 5 1 1:=matrix_leaf (by decide)
abbrev rdD:=a pZY g4
abbrev rdE:=a (w n9 (b gX iM)) (c pJ pJ)
abbrev rdF:=o rdE rdE
abbrev rdG:=c Jc Jc
lemma CA:Aug 1 3 17 0 15 12 0:=matrix_leaf (by decide)
abbrev rdH:=b CA CA
abbrev rdI:=h (f rdG rdG) (j (d rdH rdH) (m CA (h (b qC8 Fy) lG)))
abbrev rdJ:=k rdI rdI
lemma rOY:Aug 1 2 33 0 32 17 0:=matrix_leaf (by decide)
abbrev rdK:=i aO pxJ
lemma rOZ:Aug 1 3 33 0 48 17 0:=matrix_leaf (by decide)
lemma rO0:Aug 1 5 33 0 80 17 0:=matrix_leaf (by decide)
abbrev rdL:=d (q (v rOY (i jJ rdK)) (q rOZ (a JU aH))) (b rO0 (a M7 pwD))
abbrev pl4:=a oA oA
abbrev rdM:=e (d pl4 pl4) (a (u cV n0) tV)
abbrev rdN:=D 15 (D 6 rdJ rdJ) (D 5 (D 5 rdL rdL) (q (p rdM rdM) (h (d Ll Ll) (h (d Cv Cv) (d q3E qQF)))))
abbrev pl5:=D 27 rdN rdN
abbrev rdO:=h (l JK (o JK JK)) (c pbB (a fR bJ))
abbrev LC:=a (T 1 g3 (a (T 1 a1 xP) aW)) qjF
lemma pl6:Aug 1 6 76 0 300 26 0:=matrix_leaf (by decide)
lemma rdP:Aug 1 2 38 0 68 4 0:=matrix_leaf (by decide)
lemma rdQ:Aug 1 2 20 0 36 2 0:=matrix_leaf (by decide)
lemma rO1:Aug 1 2 38 0 8 34 0:=matrix_leaf (by decide)
abbrev rdR:=e f8 f8
lemma pl7:Aug 1 6 38 0 150 13 0:=matrix_leaf (by decide)
lemma rdS:Aug 1 3 20 0 51 3 0:=matrix_leaf (by decide)
abbrev rdT:=q (b pl7 (b pl7 pl7)) (b (h (a xQ Xi) (c (a sH aA) (b rdS rdS))) (a qbW (a x7 (n fD (f rI rI)))))
abbrev rdU:=B 9 (j rdO (l LC (o LC LC))) (F 6 (k pl6 (k pl6 (k pl6 (m (a (d rdP rdP) (a (a iX OT) (d rdQ rdQ))) (e (v rO1 (i yL (i cC rdR))) (e (g pvB aH) (a (a wC cW) cA))))))) (h rdT rdT))
lemma pl8:Aug 1 2 38 0 26 25 0:=matrix_leaf (by decide)
abbrev rdV:=l (F 1 pl8 (F 1 pl8 B1)) (v pl8 qzN)
lemma rdW:Aug 1 3 76 0 150 26 0:=matrix_leaf (by decide)
abbrev rdX:=b rdW rdW
abbrev rdY:=j (h rdV rdV) (j rdX (c pbL rdX))
abbrev rdZ:=y LC rdO
abbrev rd0:=B 7 rdZ rdZ
abbrev pl9:=A 5 (a (H 5 rZ pAC) ptT) (a (H 5 Ns pAC) ptT)
lemma rd1:Aug 1 5 76 0 250 26 0:=matrix_leaf (by decide)
lemma rd2:Aug 1 3 76 0 114 38 0:=matrix_leaf (by decide)
abbrev rd3:=c (a (a (a jG bR) bJ) (b rxJ rxK)) (b rd2 rd2)
abbrev rd4:=k rd3 rd3
abbrev rd5:=D 6 rd4 rd4
lemma rd6:Aug 1 2 38 0 16 30 0:=matrix_leaf (by decide)
abbrev rd7:=e M6 (n nI nO)
lemma rO2:Aug 1 2 19 0 8 15 0:=matrix_leaf (by decide)
lemma pmA:Aug 1 2 5 0 4 1 1:=matrix_leaf (by decide)
lemma rd8:Aug 1 9 9 0 54 0 3:=matrix_leaf (by decide)
lemma rO3:Aug 1 2 9 0 9 5 0:=matrix_leaf (by decide)
abbrev pmB:=g (d tI rO3) oV
lemma rO4:Aug 1 9 76 0 324 40 0:=matrix_leaf (by decide)
lemma rO5:Aug 1 4 76 0 144 40 0:=matrix_leaf (by decide)
abbrev rd9:=a (a (p hB hB) sI) qA0
lemma rO6:Aug 1 5 76 0 180 40 0:=matrix_leaf (by decide)
abbrev CB:=X 36 0 0 (V ruW) q9
abbrev reA:=b CB CB
abbrev reB:=n dG Dv
abbrev reC:=H 3 reA (t (d pAR PN) (d reB reB))
abbrev reD:=c (e pcP lF) JP
lemma reE:Aug 1 2 19 0 28 5 0:=matrix_leaf (by decide)
abbrev pmC:=a (d reE reE) (a (d pxQ pxQ) eG)
abbrev reF:=c pmC (c pmC pmC)
lemma rO7:Aug 1 6 38 0 57 29 0:=matrix_leaf (by decide)
abbrev reG:=C 24 (C 15 rd5 (B 9 (h (l (F 1 rd6 (p rd6 (a vF i0))) (e rd7 rd7)) (e (l (a gT NN) (v rO2 (D 2 (a aY (S 0 dB (d pmA pmA))) (e cE c0)))) (e (b rd8 rd8) (f pmB FW)))) (B 9 rO4 (z (B 4 rO5 (i rd9 rd9)) (r rO6 (a (A 5 (n a4 EK) (A 5 h3 qRF)) (g rwW (g rw1 (a aH dO))))))))) (C 12 rd5 (A 6 (h reC reC) (q (b reD reF) (k reF (k rO7 reD)))))
lemma vP:Aug 1 7 67 0 119 50 0:=matrix_leaf (by decide)
abbrev reH:=j (S 0 mJ mJ) (e (o AM AM) (e gH (a e7 e3)))
abbrev pmD:=h (c q8S (a tP lX)) reH
abbrev reI:=f w6 w6
abbrev pmE:=h pC0 (g (k fO g8) dT)
abbrev reJ:=D 21 (b vP (b vP vP)) (D 15 pmD (B 9 pmD (A 6 (h (b pkQ (a reI reI)) pmE) (h pmE pmE))))
lemma reK:Aug 1 3 67 0 150 17 0:=matrix_leaf (by decide)
abbrev pmF:=y (b reK reK) pmD
lemma reL:Aug 1 3 33 0 33 22 0:=matrix_leaf (by decide)
lemma rO8:Aug 1 4 34 0 56 20 0:=matrix_leaf (by decide)
abbrev pmG:=e (d p38 (b reL reL)) (B 1 rO8 (e (g l5 pl4) (a qPA puX)))
abbrev reM:=B 6 pmF pmF
abbrev pmH:=e (e dZ AM) AN
abbrev pmI:=l pmH pmH
abbrev reN:=x (i (e tP c6) pOA) pmI
abbrev pmJ:=B 7 vP (B 7 vP (B 7 vP reN))
lemma pmK:Aug 1 2 67 0 34 50 0:=matrix_leaf (by decide)
lemma pmL:Aug 1 5 67 0 185 30 0:=matrix_leaf (by decide)
abbrev reO:=b pmL pmL
abbrev reP:=C 9 (C 7 pmJ pmJ) (l pmJ (g (v pmK (v pmK (D 2 pmK pmH))) (d pmL (b reO reO))))
abbrev reQ:=B 46 (C 33 (D 21 reJ reJ) (D 24 (k pmF (v pmG (p pmG pmG))) (B 12 reM reM))) (B 23 reP reP)
lemma pmM:Aug 1 15 67 0 255 50 0:=matrix_leaf (by decide)
abbrev reR:=C 8 reN (x pmI pmI)
abbrev reS:=B 15 pmM reR
abbrev reT:=B 15 pmM reS
abbrev reU:=B 15 pmM reT
abbrev reV:=D 45 (B 15 reT reU) (B 15 (B 15 reR reS) reU)
abbrev reW:=D 75 reV reV
abbrev LD:=h dX Lx
abbrev pmN:=j (c (m Lo (j q80 LD)) (a (n pCH (g iX EN)) (a hT hT))) (j (a (a gR Ph) py9) (c LD (a pf1 (a gU gU))))
lemma rO9:Aug 1 3 33 0 39 20 0:=matrix_leaf (by decide)
lemma pmO:Aug 1 2 33 0 18 24 0:=matrix_leaf (by decide)
abbrev pmP:=a dZ qN
abbrev reX:=g pmO pmP
abbrev pmQ:=j (d rO9 (a a2 eR)) (d (h a2 Fn) reX)
lemma rPA:Aug 1 8 33 0 96 21 0:=matrix_leaf (by decide)
abbrev reY:=i (a pqS gH) (o hH hH)
abbrev reZ:=h (a (d lU P8) xD) (m pO7 (h n2 lG))
lemma re0:Aug 1 10 33 0 150 18 0:=matrix_leaf (by decide)
abbrev re1:=b re0 re0
abbrev re2:=f psF psF
lemma re3:Aug 1 5 16 0 48 0 2:=matrix_leaf (by decide)
abbrev re4:=g iH gG
abbrev re5:=e (b re3 re3) (e re4 ptP)
abbrev re6:=B 1 re5 re5
abbrev LF:=g y0 q83
lemma rPB:Aug 1 4 15 0 0 15 0:=matrix_leaf (by decide)
lemma rPC:Aug 1 4 15 0 0 0 4:=matrix_leaf (by decide)
lemma rPD:Aug 1 15 33 0 135 24 0:=matrix_leaf (by decide)
abbrev re7:=j pmP reY
abbrev re8:=B 6 (j LF (c (h (b rPB rPC) ph0) p39)) (B 6 rPD (j (m pmO re7) (j pmP re7)))
abbrev re9:=B 33 (B 18 (B 6 pmN pmN) (B 12 pmN (y (j pmQ pmQ) (j pmQ (k rPA (c reY (g pmO reX))))))) (C 18 (D 7 (b (x reZ reZ) (b re1 re1)) (B 4 (h (f re2 re2) (s (f xD xD) (j (a qU qU) qDN))) (l re6 re6))) (B 9 re8 re8))
lemma rPE:Aug 1 9 33 0 198 0 3:=matrix_leaf (by decide)
lemma pmR:Aug 1 3 33 0 66 11 0:=matrix_leaf (by decide)
abbrev pmS:=d pmR (b pmR pmR)
abbrev rfA:=g pmS (d pmS pmS)
abbrev pmT:=b rPE (b rfA rfA)
lemma rfB:Aug 1 7 33 0 147 12 0:=matrix_leaf (by decide)
lemma pmU:Aug 1 2 33 0 6 30 0:=matrix_leaf (by decide)
abbrev rfC:=m plH (k rfB (k rfB (m pmU (m pmU (m pmU (h qJB (h gH tC)))))))
abbrev rfD:=y (d pmT pmT) (D 6 pmT (k rfC rfC))
abbrev pmV:=e FG qO
abbrev rfE:=c B8 B8
lemma rPF:Aug 1 2 33 0 30 18 0:=matrix_leaf (by decide)
abbrev rfF:=a Qw w3
lemma rfG:Aug 1 8 33 0 144 15 0:=matrix_leaf (by decide)
lemma pmW:Aug 1 8 33 0 112 19 0:=matrix_leaf (by decide)
lemma rPG:Aug 1 7 33 0 84 21 0:=matrix_leaf (by decide)
abbrev rfH:=g l5 jJ
abbrev rfI:=q jD (e vS qZ)
abbrev rfJ:=k rPG (g (h (d rfH rfH) (h (a wF wF) rfI)) (d qP qP))
lemma pmX:Aug 1 2 17 0 14 10 0:=matrix_leaf (by decide)
abbrev rfK:=a tQ aO
abbrev rfL:=h (a i9 n3) SZ
lemma rPH:Aug 1 3 33 0 57 14 0:=matrix_leaf (by decide)
lemma rPI:Aug 1 8 33 0 48 27 0:=matrix_leaf (by decide)
lemma rPJ:Aug 1 4 16 0 0 16 0:=matrix_leaf (by decide)
lemma rPK:Aug 1 4 16 0 0 0 4:=matrix_leaf (by decide)
lemma rPL:Aug 1 7 16 0 0 0 7:=matrix_leaf (by decide)
lemma rPM:Aug 1 7 16 0 0 16 0:=matrix_leaf (by decide)
abbrev rfM:=a EP aP
lemma rfN:Aug 1 2 33 1 32 0 0:=matrix_leaf (by decide)
abbrev rfO:=l (A 7 (b rPL rPM) (F 6 VQ (j rfM rfM))) (l qP (l (d y0 y0) (p rfN rfN)))
abbrev rfP:=n cU gQ
abbrev rfQ:=d QB Fx
abbrev pmY:=h (h (a rfP rfP) rfQ) (h pLR rfQ)
lemma rPN:Aug 1 4 58 0 132 25 0:=matrix_leaf (by decide)
lemma rPO:Aug 1 2 29 0 24 17 0:=matrix_leaf (by decide)
abbrev rfR:=i (i (a (p t4 FF) jI) (i jI (e Df Df))) (D 2 (a aD Pw) (v rPO (i (a yZ yZ) p1N)))
abbrev pmZ:=e qGT (e aD (g J0 zQ))
abbrev rfS:=q jD (k jD lS)
abbrev rfT:=g Ms (t prP prP)
abbrev pm0:=G 1 rfT rfT
abbrev rfU:=c p6V qET
abbrev rfV:=p e8 (g jE Ca)
abbrev rfW:=E 1 rfV rfV
abbrev rfX:=D 7 (E 4 (b (f (m gT (q gT rfS)) (g gT (u eA (g oE Ep)))) (b Pf Pf)) (G 2 pm0 pm0)) (E 5 (d (B 1 rfU rfU) pHU) (B 4 (b (f (c (F 1 rvB DL) (b puH puH)) (n a6 p32)) (f pwT pwT)) (E 2 rfW rfW)))
lemma LG:Aug 1 9 17 0 81 8 0:=matrix_leaf (by decide)
lemma rfY:Aug 1 6 8 0 42 1 0:=matrix_leaf (by decide)
abbrev rfZ:=b rfY rfY
abbrev rf0:=c Lx (a rfZ e9)
abbrev rf1:=f (q Lk H6) (b lZ lZ)
abbrev rf2:=b LG LG
abbrev rf3:=q (b (k LG rf0) (b LG (n rbI DF))) (b (H 3 (w (f kP kP) pqD) rf1) (b rf2 rf2))
abbrev rf4:=g DZ jP
abbrev rf5:=e (b NF NF) (u (O 1 aE nC) rf4)
abbrev rf6:=p rf5 rf5
abbrev rf7:=D 4 (s pm0 (t (b pBW qDM) (g O7 (d tB tB)))) (D 2 rf6 rf6)
abbrev rf8:=D 30 (E 14 rfX rfX) (D 18 (A 6 rf3 rf3) (A 9 rf7 rf7))
abbrev rf9:=g VQ hG
abbrev pm1:=b pB pB
abbrev rgA:=g (p rf9 rf9) pm1
lemma pm2:Aug 1 14 17 0 70 12 0:=matrix_leaf (by decide)
lemma rgB:Aug 1 8 14 0 56 7 0:=matrix_leaf (by decide)
abbrev pm3:=B 7 (l rgA rgA) (B 7 pm2 (B 7 pm2 (B 7 pm2 (E 7 (b rgB rgB) (E 4 (s eE xO) (l O0 O0))))))
abbrev rgC:=a Qr gM
lemma pm4:Aug 1 5 17 0 55 6 0:=matrix_leaf (by decide)
abbrev rgD:=r pAY (c (r raJ rgC) (b pm4 (b pm4 pm4)))
abbrev rgE:=r rcZ rgD
abbrev rgF:=G 10 pm3 (D 5 rgE rgE)
abbrev rgG:=E 21 rgF rgF
abbrev rgH:=e cM pb0
abbrev rgI:=e yB Y2
abbrev rgJ:=l (l (a iS bJ) (e rgH rgH)) (e rgI rgI)
lemma rPP:Aug 1 4 19 0 48 7 0:=matrix_leaf (by decide)
abbrev rgK:=a (d yM Nr) pED
abbrev rgL:=o rgK rgK
abbrev rgM:=x (a (g (e uL pb0) (g rPP (a ptF pF6))) (b I6 I6)) (i rgL rgL)
abbrev rgN:=o pb1 pb1
abbrev pm5:=e (a Kd Kd) (e (b fO bU) (a CQ Ng))
abbrev rgO:=o pm5 pm5
abbrev rgP:=n EL I5
abbrev rgQ:=b rgP rgP
abbrev rgR:=b Qs Qs
abbrev rgS:=s rgQ (c (h (t vX m7) (q GO (n lD gJ))) rgR)
abbrev rgT:=e cM qjH
abbrev rgU:=l qlN (o rgT rgT)
abbrev pm6:=f bU hT
abbrev rgV:=d (d IZ qU3) (S 0 (Z 20 0 0 (U (V (U wO))) pv5) (t Nf Nf))
abbrev rgW:=s rgQ (c (i (u nP pqL) (D 2 Fy (p lU lU))) rgR)
abbrev rgX:=f kH kH
abbrev rgY:=a pfX rgX
abbrev rgZ:=E 2 (n iN (f a8 yB)) (o rgY rgY)
lemma rg0:Aug 1 9 15 0 30 0 7:=matrix_leaf (by decide)
abbrev rPQ:=G 258 (D 125 (E 63 re9 re9) (B 113 (E 6 rfD rfD) (B 62 (E 27 (y (B 6 (C 9 (m Lo LD) (z (l pmV pmV) (j pmV LD))) (h (f (g uZ rfE) (n pBS (f n3 MY))) (s (g qiA rfE) (j B8 (m Bs (g uZ B8)))))) (b (c (F 6 rPF (h rfF (h w3 pxY))) (b rfG rfG)) (c (a (g f5 pf3) (g Cu II)) (b pmW (b pmW pmW))))) (C 21 (j rfJ rfJ) (B 9 (C 10 (i (g l5 HG) (v pmX (v pmX (v pmX (i aO (T 2 aI NT)))))) (A 5 (j (o rfK rfK) rfF) (c (A 5 xE (H 5 b4 DW)) (a r6 x6)))) (j (j rfL (m rPH rfL)) (k rPI (c (h (b rPJ rPK) (h gG tC)) (a tK (c hN hN)))))))) (B 41 (E 12 (C 9 (c LF LF) rfO) (C 9 (j LF (c plV qP)) rfO)) (C 21 (C 8 (y pmY pmY) (l pmY (B 2 rPN (e peK peK)))) (C 11 (z rfR rfR) (C 7 (D 2 pmZ pmZ) (F 5 pmZ (i (h (a nN (u (w Ol aC) Ee)) (i z4 Tm)) (S 0 (e FF z4) zR)))))))))) (G 142 (G 58 rf8 rf8) (B 58 (E 42 rgG rgG) (C 30 (D 15 (r (B 4 rgJ rgJ) rgM) (B 10 rgM (r (x (g JF (a OU OU)) (i rgN rgN)) (x pm5 (l rgO rgO))))) (A 15 (D 9 (k rgS rgS) (r (B 2 rgU rgU) (E 5 (b (n gU pm6) (b BK (b BK BK))) rgV))) (D 9 (k rgW rgW) (r (B 2 rgZ rgZ) (E 5 (b rg0 (b rg0 (f (g k6 (c iI iI)) (c gW P6)))) rgV)))))))
abbrev rg1:=G 509 (D 300 (D 121 reQ reQ) (D 150 reW reW)) rPQ
lemma rSZ:Aug 67 76 140 2537 0 0 0:=L 2102 (C 219 (A 108 (G 54 (B 28 (C 13 rc6 rc6) (B 16 (y pl3 pl3) (E 8 (x rdA rdA) (B 4 (E 2 (E 2 (c rdB rdB) (l pPY (i r6 (v rdC Gi)))) (o rdD rdD)) (E 2 rdF rdF))))) pl5) (G 54 pl5 pl5)) (B 102 (C 81 (D 18 rdU rdU) (B 72 rdY (B 63 rdY (F 35 (B 14 rd0 rd0) (B 25 pl9 (B 15 pl9 (r pl9 (c (j (e B1 B1) pbL) (b rd1 rd1))))))))) (B 51 reG reG))) (G 1051 rg1 rg1)
lemma rPR:Aug 1 27 74 0 487 56 0:=matrix_leaf (by decide)
lemma rg2:Aug 1 3 74 0 132 30 0:=matrix_leaf (by decide)
lemma rPS:Aug 1 2 74 0 60 44 0:=matrix_leaf (by decide)
lemma rg3:Aug 1 2 5 1 3 1 0:=matrix_leaf (by decide)
abbrev pm7:=e oR fZ
abbrev rg4:=o pm7 pm7
abbrev rg5:=y (c (e GH pxR) (b rg2 rg2)) (x (v rPS (e (e yP (e a8 (S 0 (d rg3 pmA) dB))) pm7)) (i rg4 rg4))
lemma rPT:Aug 1 14 74 0 238 57 0:=matrix_leaf (by decide)
lemma pm8:Aug 1 3 19 0 21 12 0:=matrix_leaf (by decide)
abbrev rg6:=g (q pm8 (h lL sH)) (d IR (b IR IR))
abbrev rg7:=e (e fT lF) (e a9 iW)
abbrev rg8:=q rg7 rg7
lemma pm9:Aug 1 2 74 0 74 37 0:=matrix_leaf (by decide)
lemma rg9:Aug 1 2 74 1 73 0 0:=matrix_leaf (by decide)
abbrev pnA:=v pm9 (p rg9 rg9)
abbrev pnB:=D 2 pnA pnA
lemma rPU:Aug 1 3 74 0 39 61 0:=matrix_leaf (by decide)
abbrev rhA:=q pnA (k rPU (e (e i5 lI) pbT))
abbrev CC:=z pnB rhA
lemma rPV:Aug 1 9 74 0 333 37 0:=matrix_leaf (by decide)
abbrev rhB:=e (i zM GI) (e aH lI)
lemma rhC:Aug 1 3 74 0 183 13 0:=matrix_leaf (by decide)
abbrev rhD:=B 6 rPV (j rhB (c rhB (b rhC rhC)))
abbrev LH:=a cM cM
abbrev LI:=b LH LH
lemma rhE:Aug 1 2 19 0 10 14 0:=matrix_leaf (by decide)
abbrev LJ:=F 1 rhE (e fE qS0)
abbrev rhF:=i LI (p LJ LJ)
lemma rPW:Aug 1 5 74 0 185 37 0:=matrix_leaf (by decide)
abbrev pnC:=F 1 pc5 (F 1 pc5 fZ)
abbrev LK:=i LI (p pnC pnC)
lemma rPX:Aug 1 2 74 0 42 53 0:=matrix_leaf (by decide)
abbrev rhG:=b ph1 Gd
abbrev rhH:=e rhG pnC
abbrev rhI:=v rPX (e rhH rhH)
abbrev rhJ:=B 8 CC (F 4 (i LK LK) (B 2 rhI rhI))
abbrev pnD:=C 34 (D 15 (B 6 CC rhD) (B 9 rhD (F 5 (i rhF rhF) (r rPW rhA)))) (D 17 rhJ rhJ)
abbrev pnE:=B 64 pnD pnD
lemma rPY:Aug 1 4 7 0 4 6 0:=matrix_leaf (by decide)
abbrev rhK:=a (w (u Ve h9) (g rPY WI)) pjV
abbrev rhL:=a (f KQ gU) q9
abbrev rhM:=y (q rhK rhK) (B 6 (a (X 27 0 0 vM (V uI)) (f Jh qEM)) (k rhL rhL))
abbrev rhN:=B 12 rhM rhM
lemma rhO:Aug 1 4 8 0 4 7 0:=matrix_leaf (by decide)
abbrev rhP:=d rhO ps9
abbrev rhQ:=b jK jK
abbrev rhR:=f pBB Ft
abbrev rhS:=b oJ (f (u q2 qR) psN)
abbrev rhT:=k oJ rhR
abbrev rhU:=b Gj pHT
abbrev rhV:=d rhU rhU
lemma rPZ:Aug 1 9 10 0 30 0 6:=matrix_leaf (by decide)
abbrev rhW:=b pBA pz8
abbrev rhX:=s (d (E 1 pyN pyN) (t rhV rhV)) (b (k rPZ (s gU (j gY jG))) (f rhW rhW))
lemma rP0:Aug 1 34 37 0 629 0 17:=matrix_leaf (by decide)
abbrev pnF:=b SY SY
lemma rhY:Aug 1 2 34 0 26 21 0:=matrix_leaf (by decide)
lemma rhZ:Aug 1 6 34 0 126 13 0:=matrix_leaf (by decide)
lemma rh0:Aug 1 9 34 0 189 13 0:=matrix_leaf (by decide)
lemma rh1:Aug 1 4 10 0 32 2 0:=matrix_leaf (by decide)
abbrev rh2:=E 1 qiN (o (b rh1 rh1) (n CZ rN))
abbrev rh3:=f bV rfZ
abbrev rh4:=f rh3 uI
lemma rP1:Aug 1 7 9 1 48 0 0:=matrix_leaf (by decide)
lemma rP2:Aug 1 7 9 0 49 2 0:=matrix_leaf (by decide)
abbrev rh5:=H 1 qlZ (O 1 iX (b rP1 rP2))
abbrev rh6:=l (o LJ LJ) (i (f Fr Ft) (E 2 lZ (v c5 qCG)))
abbrev rh7:=E 8 (E 2 (f rf0 rh4) (E 1 rh5 rh5)) (E 4 rh6 rh6)
abbrev rh8:=B 26 (r rP0 (E 2 (c (j pnF (c (e (i aX EZ) zA) pnF)) (c (g rhY Ps) (b rhZ rhZ))) (l (b rh0 rh0) (e rh2 rh2)))) (B 13 rh7 rh7)
abbrev rh9:=B 62 (E 43 (E 24 rhN rhN) (D 21 (A 11 pm3 pm3) (A 10 (G 6 (G 2 (t (d (m l0 (m l0 (q l0 FI))) (w m7 (t Mo gE))) (g uJ (g uJ (d uJ rhP)))) (t (G 1 Q6 Q6) (t rhQ rhQ))) (G 3 (b rhR rhS) (b rhT (b oJ qS7)))) (D 5 rhX rhX)))) (B 31 rh8 rh8)
abbrev riA:=i fT pcP
abbrev riB:=e eT vE
lemma riC:Aug 1 9 14 0 0 0 9:=matrix_leaf (by decide)
lemma riD:Aug 1 14 19 0 70 14 0:=matrix_leaf (by decide)
abbrev LL:=b (c (x riA (D 2 riB riB)) (a (a Hj lP) (a uA TJ))) (a (f (b riC riC) pA7) (b riD riD))
abbrev riE:=C 7 LL LL
abbrev riF:=A 14 riE riE
lemma riG:Aug 1 28 74 0 532 55 0:=matrix_leaf (by decide)
abbrev pnG:=e bI yS
abbrev CD:=o pnG pnG
abbrev riH:=x (l pnG CD) (l CD CD)
lemma riI:Aug 1 7 74 0 322 28 0:=matrix_leaf (by decide)
lemma rP3:Aug 1 14 74 0 266 55 0:=matrix_leaf (by decide)
abbrev CE:=e (e fT iW) JE
abbrev riJ:=q CE CE
lemma pnH:Aug 1 7 74 0 133 55 0:=matrix_leaf (by decide)
abbrev pnI:=e aF vE
abbrev riK:=o pnI pnI
abbrev riL:=B 7 pnH (B 7 pnH (x CE (i riK riK)))
abbrev riM:=B 7 pnH riL
abbrev riN:=B 14 (B 21 rP3 (C 12 (h (h (a GB tD) JJ) (h qzB rg6)) (y riJ riJ))) (C 7 riM riM)
abbrev riO:=B 70 (B 21 riF (B 21 riG (B 21 riG (C 7 (A 7 riH riH) (c (x (e (i GG pbZ) SO) (i CD CD)) (b riI riI)))))) (C 35 riN riN)
abbrev riP:=D 119 riO riO
abbrev riQ:=i (c (g eT aF) rhG) (l (g rhE (a fE hI)) qyQ)
lemma riR:Aug 1 3 74 0 165 19 0:=matrix_leaf (by decide)
abbrev riS:=b riR riR
abbrev riT:=c CE riS
abbrev riU:=g dU (d dU dU)
lemma riV:Aug 1 6 19 0 84 5 0:=matrix_leaf (by decide)
abbrev riW:=a riU (b riV riV)
abbrev riX:=c pnI riW
abbrev pnJ:=C 9 (x pnB pnB) CC
abbrev LM:=C 17 pnJ pnJ
lemma LN:Aug 1 17 74 0 629 37 0:=matrix_leaf (by decide)
abbrev riY:=B 17 LN (B 17 LN (B 17 LN (B 17 LN pnJ)))
abbrev riZ:=C 17 riY riY
abbrev pnK:=l Fm Fm
lemma rP4:Aug 1 5 37 0 0 0 5:=matrix_leaf (by decide)
lemma rP5:Aug 1 5 37 0 0 37 0:=matrix_leaf (by decide)
abbrev ri0:=z (d pm9 pm9) (a (a (a (F 4 tI pnK) kR) Ym) (b rP4 rP5))
abbrev ri1:=g (e bP xB) Nl
lemma ri2:Aug 1 4 9 0 20 4 0:=matrix_leaf (by decide)
abbrev ri3:=g ri2 (g ri2 Nl)
abbrev ri4:=a qBB pB2
abbrev pnL:=c dU qg2
lemma ri5:Aug 1 6 19 0 24 15 0:=matrix_leaf (by decide)
abbrev ri6:=b (c pcQ (a a9 EC)) (a pnL (b ri5 ri5))
lemma ri7:Aug 1 16 74 0 304 55 0:=matrix_leaf (by decide)
abbrev pnM:=e aF (e a8 cK)
abbrev ri8:=F 6 (e (a hN hN) (e g3 pyE)) (h (l pnM (o pnM pnM)) qCI)
abbrev ri9:=C 14 (A 6 (A 4 (E 2 (f Y1 Y1) (E 1 ri1 ri1)) (x (a ri3 qk4) (D 2 ri4 ri4))) (j ri6 ri6)) (B 14 (b ri7 ri7) (C 7 ri8 ri8))
abbrev rjA:=B 52 (C 28 (C 14 (C 7 (r ri0 ri0) riL) (A 7 LL LL)) riF) (C 26 ri9 ri9)
abbrev pnN:=b (c pc8 qD1) (a pnL qAA)
abbrev rjB:=a Ek NS
lemma rjC:Aug 1 6 18 0 60 8 0:=matrix_leaf (by decide)
abbrev rjD:=h c4 (h aP NO)
lemma rP6:Aug 1 4 37 0 24 31 0:=matrix_leaf (by decide)
lemma rjE:Aug 1 2 37 0 22 26 0:=matrix_leaf (by decide)
abbrev rjF:=v rjE (v rjE (e i8 vF))
abbrev rjG:=A 5 (l (k rP6 (h (d zM zM) (h ptE oU))) LK) (o (D 2 rjF rjF) (e (b pz4 pz4) (a (b (g tI bU) pjD) pwH)))
abbrev rjH:=C 20 (A 6 (j pnN pnN) (B 6 (a (c rjB rjB) (c qfH I6)) (y (a (b rjC rjC) (c s9 (c s9 s9))) (j rjD rjD)))) (C 10 rjG rjG)
abbrev rjI:=h (b rxD rxE) (h pt3 (f pxX eN))
lemma rjJ:Aug 1 3 37 0 33 26 0:=matrix_leaf (by decide)
abbrev rjK:=q rjJ (k rjJ pc8)
abbrev rjL:=d c4 c4
abbrev vQ:=b cM cM
abbrev rjM:=i (i (a (d fP fP) vQ) qz3) LK
abbrev rjN:=x rjM rjM
abbrev rjO:=C 16 (A 9 (j (k rjI rjI) pnN) (j (q rjK rjK) (h (d rjL rjL) (h (f Dh pqU) (f (m D4 (q D4 pw2)) (b eN eN)))))) (C 8 rjN rjN)
abbrev rjP:=E 68 (C 32 rjH rjH) (C 34 rjO rjO)
abbrev rjQ:=c riA riW
abbrev pnO:=j (k rjQ rjQ) (b (h qE7 (a (f jG e9) (f gU gU))) (a rh4 (a pu6 pu6)))
abbrev rjR:=A 9 pnO pnO
lemma rP7:Aug 1 9 74 0 297 41 0:=matrix_leaf (by decide)
lemma rP8:Aug 1 9 74 0 369 33 0:=matrix_leaf (by decide)
lemma rjS:Aug 1 3 74 0 195 9 0:=matrix_leaf (by decide)
abbrev rjT:=c (h aH (h cC sH)) (a aH iS)
lemma rjU:Aug 1 4 18 1 51 0 0:=matrix_leaf (by decide)
lemma rjV:Aug 1 5 18 0 25 13 0:=matrix_leaf (by decide)
abbrev rjW:=b rjV rjV
abbrev rjX:=k (c g3 (a iN iN)) qoT
lemma rP9:Aug 1 4 18 0 44 7 0:=matrix_leaf (by decide)
abbrev rjY:=n kP v6
lemma rQA:Aug 1 18 19 0 171 0 9:=matrix_leaf (by decide)
lemma rjZ:Aug 1 6 10 0 48 2 0:=matrix_leaf (by decide)
abbrev pnP:=c (c qlM (a e9 (b rjZ rjZ))) (n rh3 (g fI QT))
lemma rQB:Aug 1 18 37 0 333 0 9:=matrix_leaf (by decide)
abbrev pnQ:=c (a qAY uL) (a EN EN)
abbrev rj0:=f Nv Nv
abbrev rj1:=B 15 (H 9 (x (q (g (B 1 rjU rjU) (b rjW rjW)) rjX) (q (g (B 1 rP9 (a (u kI b9) eI)) (a rjY rjY)) rjX)) (B 6 (k rQA pnP) (k pnP pnP))) (B 9 (B 6 rQB (h (o (e Nw Nw) pnQ) (s rj0 (c (m ES pAW) PT)))) pnO)
abbrev pnR:=A 33 rj1 rj1
abbrev pnS:=D 66 pnR pnR
abbrev rQC:=B 1017 (E 459 (D 238 (A 153 rh9 rh9) riP) (D 221 riP (B 68 (B 102 (B 34 (C 8 (j (h riQ riQ) (j riS riT)) (y (e riX riX) (j CE riT))) LM) (B 68 LM (B 34 LM LM))) (B 34 riZ riZ)))) (B 531 (B 264 (E 111 rjA rjA) (B 132 rjP rjP)) (E 264 (C 132 (D 66 (B 33 (B 18 (C 9 CC CC) rjR) (B 18 (y (B 9 rP7 (A 9 (a q9L (a DH DH)) (A 9 (n Nq xH) (a (F 8 tI (x pnK pnK)) xH)))) (B 6 rP8 (y (b rjS rjS) (h rjT rjT)))) rjR)) pnR) pnS) (C 132 pnS pnS)))
lemma rS0:Aug 68 74 139 2507 0 0 0:=L 2020 (C 256 (D 128 (B 64 (B 39 rPR (C 21 (B 9 rg5 rg5) (B 21 rPT (C 12 (h (h (a GB dV) JJ) (h (a tD tD) rg6)) (y rg8 rg8))))) pnD) pnE) (D 128 pnE pnE)) rQC
lemma pnT:Aug 1 3 68 0 105 33 0:=matrix_leaf (by decide)
lemma rQD:Aug 1 3 68 0 33 57 0:=matrix_leaf (by decide)
abbrev rj2:=e zA zA
abbrev rj3:=e rj2 (a y6 cN)
abbrev rj4:=b pnT pnT
lemma rQE:Aug 1 9 68 0 99 57 0:=matrix_leaf (by decide)
abbrev rj5:=e gG Ny
abbrev rj6:=e rj5 rj5
abbrev LO:=a o9 hC
abbrev rj7:=C 9 (c (m pnT (k rQD rj3)) (d rj4 rj4)) (B 9 rQE (z (i rj6 rj6) (j (e LO LO) rj3)))
abbrev rj8:=d pcS pcS
abbrev rj9:=b ptM ptM
abbrev rkA:=j (a (d (w (t h5 kF) rf4) (f wQ wQ)) rj8) (H 3 (d rj9 rj9) (G 3 (w iC yI) qDD))
abbrev LP:=a AM qN
lemma rkB:Aug 1 4 34 0 104 8 0:=matrix_leaf (by decide)
abbrev rkC:=g LP (b rkB rkB)
abbrev rkD:=B 1 rkC rkC
lemma rQF:Aug 1 4 34 0 13 31 0:=matrix_leaf (by decide)
abbrev rkE:=e gG zC
lemma LQ:Aug 1 5 17 0 35 10 0:=matrix_leaf (by decide)
abbrev rkF:=b LQ (b LQ LQ)
lemma rQG:Aug 1 3 18 0 3 17 0:=matrix_leaf (by decide)
lemma pnU:Aug 1 6 34 0 78 21 0:=matrix_leaf (by decide)
lemma rkG:Aug 1 3 68 0 111 31 0:=matrix_leaf (by decide)
lemma rQH:Aug 1 3 68 0 27 59 0:=matrix_leaf (by decide)
abbrev rkH:=m rkG (k rQH (e rj2 pR2))
abbrev rkI:=j rkH (m rkG rkH)
lemma LR:Aug 1 9 68 0 180 48 0:=matrix_leaf (by decide)
abbrev CF:=a hH qN
abbrev rkJ:=p CF CF
lemma rQI:Aug 1 2 34 0 18 25 0:=matrix_leaf (by decide)
abbrev rkK:=c (F 1 rQI AN) pN7
abbrev rkL:=B 1 rkK rkK
lemma LS:Aug 1 10 34 0 90 25 0:=matrix_leaf (by decide)
abbrev pnV:=p AN AN
abbrev rkM:=j pnV reH
abbrev rkN:=b raD (f (c y8 y8) (b uI uI))
lemma rkO:Aug 1 2 34 0 24 22 0:=matrix_leaf (by decide)
abbrev rkP:=e re4 (H 1 e2 (o m3 nM))
lemma rkQ:Aug 1 9 34 0 99 23 0:=matrix_leaf (by decide)
abbrev rkR:=b rkQ rkQ
abbrev rkS:=C 39 (B 15 (B 12 rj7 rj7) (A 7 (E 4 rkA rkA) (j (D 2 rkD rkD) (b (c (k rQF (e (o pk3 pk3) rkE)) (a rkF rkF)) (c (a (a n3 n3) (b rQG (a k8 bW))) (b pnU (b pnU pnU))))))) (B 18 (C 9 (B 6 rkI rkI) (B 9 (b LR LR) (B 9 LR (B 9 LR (z (i rkJ rkJ) (m (e CF CF) (e Tn pzP))))))) (A 9 (z (D 2 rkL rkL) (b (r LS rkM) (b LS (b LS LS)))) (j (h rkN rkN) (b (l (F 1 rkO (F 1 rkO LO)) (e rkP rkP)) (b rkR rkR)))))
abbrev rkT:=j (c eO eO) (h qc5 (c g8 (a cJ b4)))
abbrev rkU:=k rkT rkT
abbrev rkV:=g dR If
abbrev pnW:=b rkV rkV
abbrev rkW:=v QM qoD
lemma pnX:Aug 1 5 13 0 20 9 0:=matrix_leaf (by decide)
abbrev rkX:=G 12 (B 6 rkU rkU) (O 12 (b pnW pnW) (D 12 pnW (D 5 (A 4 (k ru5 D9) (B 2 rkW rkW)) (r pnX (r pnX (r pnX pV7))))))
abbrev rkY:=E 24 rkX rkX
abbrev rkZ:=c (F 1 rhY pN1) pnF
abbrev rk0:=B 1 rkZ rkZ
lemma LU:Aug 1 10 34 0 130 21 0:=matrix_leaf (by decide)
abbrev rk1:=f Y3 rZ
abbrev CG:=d pET pET
lemma rk2:Aug 1 9 34 0 117 21 0:=matrix_leaf (by decide)
abbrev rk3:=b rk2 rk2
abbrev rk4:=b (h (H 3 pP3 q3H) (H 3 (f n2 xD) (s CG (g N9 s1)))) (b rk3 rk3)
abbrev rk5:=B 12 (z (D 2 rk0 rk0) (b (r LU (a rk1 (f Za Ns))) (b LU (b LU LU)))) (y rk4 rk4)
abbrev rk6:=C 42 (A 48 rkY rkY) (A 21 rk5 rk5)
lemma rQJ:Aug 1 12 17 0 36 14 0:=matrix_leaf (by decide)
lemma rQK:Aug 1 6 17 0 36 11 0:=matrix_leaf (by decide)
abbrev rk7:=d EY (b EY EY)
abbrev rk8:=c pkK pkK
lemma rQL:Aug 1 9 12 0 24 0 7:=matrix_leaf (by decide)
abbrev rk9:=b (k rQL TA) qCR
lemma rQM:Aug 1 3 35 0 51 18 0:=matrix_leaf (by decide)
abbrev rlA:=a JU dO
abbrev rlB:=q rQM rlA
abbrev rlC:=g rlB pjQ
abbrev rlD:=k rlC rlC
abbrev rlE:=D 6 rlD rlD
abbrev pnY:=d Ad Ad
lemma rlF:Aug 1 3 12 0 6 10 0:=matrix_leaf (by decide)
abbrev rlG:=a w3 Ni
abbrev rlH:=c rlG rlG
abbrev rlI:=t (b (c (L 3 aE yK) Tf) (c JV JV)) rj8
abbrev rlJ:=C 21 (D 12 (A 6 (b (k rQJ (c (k rQK (h Nu sV)) (c rk7 rk7))) (b rk8 rk8)) (s rk9 rk9)) rlE) (D 12 (A 6 (b (s (c pnY pnY) (j pnY (q lA (q rlF (k rlF NY))))) (b rlH rlH)) (s rlI rlI)) rlE)
abbrev rlK:=a hF hF
abbrev pnZ:=e c6 i5
lemma LV:Aug 1 6 35 0 35 0 5:=matrix_leaf (by decide)
abbrev rlL:=h (i (f h6 eN) (o iU iU)) (l oY (o oY oY))
abbrev rlM:=b QP QP
lemma rQN:Aug 1 2 35 0 34 18 0:=matrix_leaf (by decide)
abbrev rlN:=v rQN (a rdK oR)
lemma rlO:Aug 1 5 35 0 70 21 0:=matrix_leaf (by decide)
lemma pn0:Aug 1 5 35 0 70 0 3:=matrix_leaf (by decide)
abbrev rlP:=j (g rlN pjQ) (c q1E (b rlO (b pn0 pn0)))
abbrev rlQ:=C 10 (C 7 (x (d rlK rlK) (p (e pnZ (e cN zE)) (a (e lW (a (a (F 1 q1F a7) aQ) dS)) hF))) (C 7 (a Lb Lb) (i (r LV rlL) (a (a (g zK (d rlM rlM)) tW) (a tW tW))))) (A 5 rlP rlP)
abbrev rlR:=B 21 rlQ rlQ
abbrev pn1:=k GP GP
lemma rlS:Aug 1 6 17 0 48 9 0:=matrix_leaf (by decide)
abbrev pn2:=b rlS rlS
lemma rlT:Aug 1 6 34 0 102 17 0:=matrix_leaf (by decide)
lemma rlU:Aug 1 18 68 0 324 50 0:=matrix_leaf (by decide)
abbrev rlV:=z (l pnV pnV) rkM
abbrev pn3:=a rcB P9
abbrev LW:=o pn3 pn3
abbrev pn4:=B 9 (B 18 rlU (A 9 rlV rlV)) (B 9 rlU (z (l LW LW) (j LW (l pn3 LW))))
abbrev rlW:=e (S 0 pDO uO) AG
abbrev rlX:=l rlW rlW
abbrev rlY:=b CA eR
abbrev LX:=h (H 3 (c CG CG) (s CG Fc)) (j (d CA rlY) rcS)
abbrev rlZ:=y LX LX
abbrev rl0:=g Pu (d Pu s5)
abbrev rl1:=p s7 s7
abbrev rl2:=D 2 rl1 rl1
abbrev LY:=b qM qM
abbrev rl3:=g rl2 (b pjN (b qM LY))
abbrev rl4:=x (W 0 (i (T 1 c9 pc7) pcV) (d rl0 rl0)) rl3
abbrev rl5:=n EL Ap
abbrev rl6:=h (b rl5 rl5) (j qDV (d JZ JG))
abbrev LZ:=j (W 4 (a (a pgV pcU) PC) rl2) rl6
lemma rl7:Aug 1 3 34 0 45 19 0:=matrix_leaf (by decide)
abbrev rl8:=b rl7 rl7
lemma pn5:Aug 1 5 34 0 95 15 0:=matrix_leaf (by decide)
lemma rQO:Aug 1 18 34 0 144 26 0:=matrix_leaf (by decide)
abbrev L0:=o LP LP
abbrev rl9:=z (z (g f7 (g f7 q68)) raS) plG
abbrev rmA:=B 20 (E 9 (j (c SX (d rl8 rl8)) (c SX (b pn5 (b pn5 pn5)))) (B 9 rQO (z (l L0 L0) (j L0 (l LP L0))))) (B 10 rl9 rl9)
abbrev pn6:=A 415 (B 276 (E 78 rkS rkS) (E 138 rk6 rk6)) (B 247 (C 84 (A 42 rlJ rlJ) (B 42 rlR rlR)) (B 145 (E 54 (C 27 (C 9 (D 6 pn1 pn1) (q pn1 (b GP (a (a pn2 Lr) (b rlT rlT))))) pn4) (C 27 pn4 pn4)) (E 70 (B 28 (C 24 (C 12 (F 8 (e Tn (a (e aB pJ5) eR)) (A 4 rlX rlX)) (A 6 LX LX)) (A 12 rlZ rlZ)) (E 14 (C 7 rl4 LZ) (C 7 LZ LZ))) (E 35 rmA rmA))))
lemma rS1:Aug 68 75 140 2541 0 0 0:=D 1694 pn6 (B 847 pn6 pn6)
lemma rmB:Aug 1 9 69 0 423 22 0:=matrix_leaf (by decide)
lemma rmC:Aug 1 3 69 0 141 22 0:=matrix_leaf (by decide)
abbrev rmD:=y (b rmB rmB) (y (b rmC rmC) (h (c (e pkU p7) (a lW lW)) (l s7 (o s7 s7))))
abbrev rmE:=B 6 rmD rmD
abbrev rmF:=e hB hB
abbrev rmG:=v pcN rmF
lemma rQP:Aug 1 5 18 0 35 11 0:=matrix_leaf (by decide)
abbrev pn7:=z (D 2 rmG rmG) (r rQP (A 5 gM pBY))
lemma rmH:Aug 1 9 18 0 63 11 0:=matrix_leaf (by decide)
abbrev rmI:=B 9 pn7 (B 9 rmH pn7)
lemma pn8:Aug 1 17 18 0 187 7 0:=matrix_leaf (by decide)
abbrev rmJ:=b pn8 pn8
abbrev rmK:=b rmJ rmJ
lemma pn9:Aug 1 3 9 0 27 0 0:=matrix_leaf (by decide)
abbrev rmL:=a iI (d pn9 (b pn9 pn9))
lemma rQQ:Aug 1 9 18 0 81 9 0:=matrix_leaf (by decide)
abbrev rmM:=G 1 cV cV
lemma poA:Aug 1 17 18 0 153 9 0:=matrix_leaf (by decide)
abbrev rmN:=b poA poA
lemma poB:Aug 1 9 18 0 99 7 0:=matrix_leaf (by decide)
abbrev rmO:=b poB poB
abbrev rmP:=b rmO rmO
abbrev rmQ:=d poB (b rmP rmP)
lemma m1:Aug 1 9 69 0 198 47 0:=matrix_leaf (by decide)
abbrev poC:=e (a AH lQ) s7
abbrev poD:=B 9 m1 (B 9 m1 (z (D 2 poC poC) (m poC (i pRI (e fS fT)))))
abbrev rmR:=C 9 poD poD
abbrev rmS:=D 9 (b m1 m1) (B 9 m1 (B 9 m1 (B 9 m1 (B 9 m1 poD))))
lemma rQR:Aug 1 9 69 0 352 30 0:=matrix_leaf (by decide)
abbrev L1:=i (a p7 lX) pnZ
lemma CH:Aug 1 3 69 0 45 54 0:=matrix_leaf (by decide)
abbrev rmT:=m CH (m CH (m CH (q CH (k CH L1))))
abbrev poE:=j (e CF KY) L1
lemma CI:Aug 1 5 69 0 75 54 0:=matrix_leaf (by decide)
abbrev rmU:=F 5 CI (D 5 CI (r CI (r CI (r CI poE))))
abbrev rmV:=b pwG CU
abbrev rmW:=s (l lB qg7) (c (q Ej OP) sF)
abbrev rmX:=b LQ pz6
abbrev rmY:=b pn0 pTB
abbrev rmZ:=d (r rlO (a rgC (a gM gM))) rmY
abbrev L2:=A 5 (a rk1 (f pt2 rZ)) (a (f (s pA5 PZ) rZ) (f rZ rZ))
abbrev rm0:=a pAG bU
abbrev poF:=S 0 i2 aW
abbrev rm1:=e (a rm0 rm0) (e pBP (p ES poF))
lemma rQS:Aug 1 6 34 0 84 20 0:=matrix_leaf (by decide)
lemma L3:Aug 1 3 35 0 48 19 0:=matrix_leaf (by decide)
abbrev rm2:=b pm8 pm8
lemma poG:Aug 1 9 19 0 108 7 0:=matrix_leaf (by decide)
abbrev rm3:=c (c (h pEU oU) (d rm2 rm2)) (b poG (b poG poG))
lemma rQT:Aug 1 4 17 0 28 10 0:=matrix_leaf (by decide)
lemma rQU:Aug 1 4 19 0 24 13 0:=matrix_leaf (by decide)
lemma poH:Aug 1 5 19 0 60 7 0:=matrix_leaf (by decide)
abbrev rm4:=c (B 2 rQU (p fZ fZ)) (b poH (b poH poH))
lemma poI:Aug 1 19 69 0 627 36 0:=matrix_leaf (by decide)
lemma rQV:Aug 1 4 69 0 132 36 0:=matrix_leaf (by decide)
lemma poJ:Aug 1 4 34 0 68 0 2:=matrix_leaf (by decide)
abbrev rm5:=i i6 pO2
lemma rQW:Aug 1 5 69 0 165 36 0:=matrix_leaf (by decide)
abbrev poK:=r rQW (a (a IZ k7) (a k7 k7))
abbrev rm6:=B 19 (A 7 (E 11 rm3 (E 5 (x (B 2 rQT (p qO qO)) (i (B 2 ry2 (E 1 nI nI)) (n (L 2 q0D (D 2 h1 KH)) v8))) rmW)) (E 4 rm3 (l rm4 rm4))) (B 19 poI (B 19 poI (B 19 poI (C 10 (z (B 4 rQV (A 4 (b poJ poJ) (D 2 rm5 rm5))) poK) (z poK poK)))))
abbrev rm7:=D 177 (F 54 (B 63 (B 12 rmE rmE) (A 18 (f (F 27 rmI (D 18 pn7 rmI)) (b pn8 (b rmK rmK))) (n (b (C 9 (B 9 pj4 (F 9 rmL (h (H 3 zU Nx) qmB))) (B 9 rQQ (F 9 rmL (A 5 (E 2 rmM rmM) (r ON puV))))) (b poA (b rmN rmN))) (t rmQ rmQ)))) (B 18 (B 18 rmR rmR) (D 9 rmS rmS))) (D 80 (D 65 (F 20 (B 12 rQR (F 6 (j L1 L1) (k rmT rmT))) (B 10 (z poE poE) (D 5 rmU rmU))) (F 45 (A 10 (A 5 (b (f (z (S 0 eD eD) pg2) No) (f Yn (c rmV rmV))) (b rmW (c rmX rmX))) (D 5 rmZ rmZ)) (D 35 L2 (B 25 L2 (B 15 L2 (r L2 (j (p rm1 rm1) (h (b rQS (a (a H1 H1) (b Fg KX))) (m (b L3 L3) (m L3 (q L3 (a pRB aH)))))))))))) (B 40 rm6 rm6))
abbrev rm8:=G 318 rm7 rm7
abbrev rm9:=A 636 rm8 rm8
lemma rS2:Aug 69 74 140 2544 0 0 0:=D 1272 rm9 rm9
lemma poL:Aug 1 2 69 0 46 46 0:=matrix_leaf (by decide)
lemma rQX:Aug 1 3 69 0 69 46 0:=matrix_leaf (by decide)
lemma rQY:Aug 1 3 69 0 69 0 2:=matrix_leaf (by decide)
abbrev rnA:=g poL (b rQX rQY)
abbrev poM:=a (d Fl Fl) pW
abbrev rnB:=g rnA (b (c poM (c poM poM)) (g poL (g poL rnA)))
lemma rnC:Aug 1 3 34 0 27 25 0:=matrix_leaf (by decide)
abbrev rnD:=a piN (c lQ lQ)
abbrev rnE:=n CT Al
abbrev rnF:=d (e (E 1 C4 C4) (n C4 (d pqK nD))) (b rnE rnE)
abbrev rnG:=j mZ (h (c o5 o5) rbA)
abbrev rnH:=k rnG rnG
abbrev poN:=A 12 (D 6 (D 2 (q poJ (q rnC (k rnC pBR))) (B 1 rnD rnD)) (h rnF rnF)) (B 6 rnH rnH)
abbrev rnI:=e tF cE
abbrev rnJ:=d i7 EW
abbrev rnK:=h (a (T 0 c9 c9) q3R) (i (T 1 c9 rnJ) pcV)
abbrev rnL:=a (a PA PA) q3S
abbrev rnM:=i pRY pRK
abbrev rnN:=m (e pzC (e lQ yY)) rnM
abbrev poO:=C 8 rnL (B 4 rnN rnN)
abbrev rnO:=m (e LO y9) rnM
abbrev rnP:=C 10 poO (C 10 rnL (r rnO rnO))
abbrev rnQ:=B 69 (C 46 (F 23 (d rnB rnB) poN) (C 23 poN poN)) (C 36 (F 16 (D 6 (A 7 (W 4 (S 0 G9 G9) (h (e c9 q4U) (T 3 prW uW))) (g (A 4 (h c9 uW) (D 4 PB (l rnI rnI))) q18)) (j rnK rnK)) (B 8 poO poO)) (B 18 rnP rnP))
abbrev rnR:=a (a Mi jH) Pk
abbrev poP:=d s5 s5
abbrev poQ:=g Pu poP
lemma rnS:Aug 1 4 17 0 36 8 0:=matrix_leaf (by decide)
lemma rnT:Aug 1 11 17 0 88 9 0:=matrix_leaf (by decide)
abbrev rnU:=b rnT rnT
abbrev rnV:=a pc1 LA
abbrev rnW:=g rnV (b pn2 pn2)
abbrev rnX:=q pC rfS
abbrev rnY:=n hT pm6
abbrev rnZ:=q rwX rfI
abbrev rn0:=h (b (H 3 (g gT (d pC pC)) (O 3 pC rnX)) (b rnY rnY)) (a (t (d rnZ (n Dk C5)) (t ptJ (t (b Mg cG) (d vR dF)))) (d IM (b IM IM)))
abbrev rn1:=C 12 (B 4 (b (C 7 (g pjM (c rnR rnR)) (z (o KY KY) (j pjP K3))) (c poQ (g s5 (c poQ poQ)))) (A 4 (f (g rnS (g rnS q33)) (b rnU rnU)) (E 2 rnW rnW))) (y rn0 rn0)
abbrev rn2:=B 23 rn1 rn1
lemma rn3:Aug 1 8 8 0 24 0 5:=matrix_leaf (by decide)
abbrev rn4:=b rn3 rn3
abbrev rn5:=A 4 (b rn4 rn4) (E 4 (d Np Np) (D 2 (n D8 cJ) pc1))
lemma j7:Aug 1 8 9 0 45 0 3:=matrix_leaf (by decide)
abbrev rn6:=b j7 (b j7 j7)
lemma poR:Aug 1 9 17 0 27 14 0:=matrix_leaf (by decide)
abbrev poS:=a (e h5 h5) q0R
abbrev rn7:=B 6 (b poR (b poR (n OD (f iN iN)))) (B 6 poR (x poS (l poS poS)))
abbrev rn8:=q pkC (b q6S q6R)
abbrev rn9:=A 6 (L 3 (k fB (g pAK (t ptH (d Dp Dp)))) (G 3 rbH (k fB (j (d g0 (a eY eL)) Fc)))) (h rn8 rn8)
abbrev roA:=C 24 (A 12 (j (D 4 rn5 rn5) (n (d (m iX pAK) (b rn6 rn6)) (w j7 (d j7 (b j7 (b j7 (b j7 (b j7 ptY)))))))) (E 6 rn7 rn7)) (C 12 rn9 rn9)
abbrev roB:=B 47 roA roA
lemma roC:Aug 1 2 18 1 17 0 0:=matrix_leaf (by decide)
abbrev roD:=g roC q16
abbrev roE:=B 1 roD roD
abbrev poT:=i pm1 roE
abbrev poU:=D 2 poT poT
lemma roF:Aug 1 2 35 0 60 5 0:=matrix_leaf (by decide)
abbrev roG:=F 5 (d roF roF) (h (i Nu (E 2 kL pyU)) (c Pg a9))
abbrev roH:=d La La
abbrev poV:=D 5 poU (b roG (c roH roH))
abbrev roI:=C 9 (D 4 poU poU) poV
abbrev roJ:=C 17 roI roI
abbrev roK:=g s4 (g s4 TG)
abbrev roL:=b roK roK
lemma rQZ:Aug 1 8 35 0 140 0 4:=matrix_leaf (by decide)
lemma roM:Aug 1 4 35 0 112 7 0:=matrix_leaf (by decide)
abbrev roN:=b roM roM
abbrev roO:=E 18 (C 18 (b roL roL) (D 7 (B 6 roG (a (i (E 2 O9 O9) (f (F 1 qU4 i2) puU)) (c aH (b px0 px0)))) (B 7 rQZ (W 0 (T 4 (T 3 c9 uW) (T 3 rnJ uW)) (d roN roN))))) (C 9 poV poV)
abbrev roP:=H 72 (B 34 roJ roJ) (B 36 roO roO)
lemma rQ0:Aug 1 4 35 0 72 17 0:=matrix_leaf (by decide)
abbrev roQ:=W 4 pjB (D 4 rQ0 (i rnV (B 2 Gd (e yM yM))))
abbrev roR:=e (d qN qN) pi7
abbrev roS:=o JS JS
abbrev poW:=D 7 (B 2 (c pjO pjO) (o roR roR)) (B 7 (b pjX pjX) (A 4 (h (c n2 n2) (f tJ xK)) (i roS roS)))
abbrev roT:=C 18 (F 9 (D 4 roQ roQ) poW) (C 9 poW poW)
abbrev roU:=A 35 roT roT
abbrev roV:=B 70 roU roU
abbrev roW:=e (a pB pB) (a (a qLD cM) LH)
abbrev CJ:=g lO (g lO pB)
abbrev roX:=a CJ CJ
lemma roY:Aug 1 3 34 0 51 17 0:=matrix_leaf (by decide)
lemma rQ1:Aug 1 4 18 0 0 18 0:=matrix_leaf (by decide)
lemma rQ2:Aug 1 4 18 0 0 0 4:=matrix_leaf (by decide)
lemma roZ:Aug 1 5 35 0 90 17 0:=matrix_leaf (by decide)
abbrev ro0:=i (c (b roY roY) roX) (c (a (a An q8) (b rQ1 rQ2)) (b roZ roZ))
abbrev ro1:=D 2 pzR pzR
lemma poX:Aug 1 5 69 0 140 41 0:=matrix_leaf (by decide)
abbrev ro2:=e i6 i8
abbrev ro3:=m (e G0 ro2) (h pN4 (h lH Pg))
abbrev ro4:=r poX ro3
abbrev ro5:=f (f qoM (b ED OY)) q3I
abbrev poY:=q O3 g8
abbrev ro6:=F 1 pjM (a (a PF c3) p2J)
abbrev poZ:=B 1 ro6 ro6
abbrev ro7:=g lO Lq
lemma po0:Aug 1 4 18 0 48 6 0:=matrix_leaf (by decide)
abbrev ro8:=l (D 2 poZ poZ) (g poZ (b q23 (a (b ro7 ro7) (g po0 (d po0 (b po0 (a gT uL)))))))
abbrev ro9:=g f7 raR
lemma rQ3:Aug 1 3 35 0 15 30 0:=matrix_leaf (by decide)
abbrev rpA:=D 5 ro9 (D 5 rQ3 (h (a U0 dL) (q GY pzS)))
abbrev rpB:=b LY LY
lemma rpC:Aug 1 5 17 0 17 0 4:=matrix_leaf (by decide)
abbrev po1:=b rpC rpC
abbrev rpD:=F 10 (b qM q3A) (h (D 7 po1 (h (E 2 Nc Nc) PW)) (d pzN (a pA6 pA6)))
abbrev rpE:=B 42 (B 35 (x (l (o roW roW) (i (c (g Fl (d Py Py)) roX) (a (n (v c5 (E 2 a3 pyU)) Qf) (c Lc (a g4 g4))))) (l ro0 ro0)) (C 18 (C 9 (x ro1 ro1) (z (i Tw (e (e FE u3) (a (B 1 lT i7) n4))) ro4)) (A 9 (s (j (c (m j0 qg3) qhB) ro5) (j (c Lh II) ro5)) (j (c (h (h FE poY) Jn) (b pjN LY)) (c (h (a FE n4) Jn) rmY))))) (H 30 (y ro8 ro8) (C 15 (C 10 (d rpA rpB) rpD) (z rpD (D 5 rpB (r qM rpA)))))
abbrev rpF:=B 85 rpE rpE
lemma CK:Aug 1 10 35 0 175 0 5:=matrix_leaf (by decide)
lemma rQ4:Aug 1 5 35 0 60 23 0:=matrix_leaf (by decide)
lemma po2:Aug 1 5 35 0 115 12 0:=matrix_leaf (by decide)
abbrev po3:=r CK (c (r rQ4 (m (e o9 yY) (h eO pzS))) (b po2 (b po2 po2)))
abbrev rpG:=z po3 po3
abbrev rpH:=E 10 rpG rpG
abbrev rpI:=a k2 k2
abbrev rpJ:=l (b rpI rpI) (d (p pwF pwF) (d pv6 pv6))
abbrev rpK:=B 2 rpJ rpJ
abbrev rpL:=b px3 px4
abbrev rpM:=n h8 e6
abbrev rpN:=i (f rpL rpL) (B 2 (f Nt Nt) (E 1 rpM rpM))
lemma po4:Aug 1 18 20 0 180 0 9:=matrix_leaf (by decide)
abbrev rpO:=E 1 pt0 pt0
abbrev rpP:=E 2 rpO rpO
lemma po5:Aug 1 18 20 0 180 10 0:=matrix_leaf (by decide)
lemma rpQ:Aug 1 5 18 0 55 7 0:=matrix_leaf (by decide)
lemma rpR:Aug 1 10 18 0 110 7 0:=matrix_leaf (by decide)
abbrev rpS:=f (c (j rmF pSO) (b rpQ rpQ)) (b rpR rpR)
abbrev rpT:=r (B 4 (b po4 po4) rpP) (r (b po5 po5) (r po5 rpS))
abbrev rpU:=f (j q34 (c G7 pxS)) piX
abbrev po6:=k rpU rpU
lemma rpV:Aug 1 9 20 0 45 15 0:=matrix_leaf (by decide)
abbrev rpW:=f (c cE oV) Ft
abbrev rpX:=B 2 (E 1 (E 1 rpW rpW) (c (g poF (b EM EM)) PT)) (c (i Za (E 1 Ms Ms)) (b pv1 pv1))
abbrev rpY:=l (b Pl Pl) (v Oo qgE)
abbrev rpZ:=E 2 rpY rpY
lemma po7:Aug 1 5 18 0 45 9 0:=matrix_leaf (by decide)
abbrev rp0:=b po7 (b po7 po7)
abbrev rp1:=c rp0 rp0
abbrev rp2:=F 7 (a (a qRK (w Mt (b pr3 wO))) (a ptO ptO)) (D 5 (a (a (L 2 qhF (E 1 Di Di)) CU) k7) (q rlN rlB))
abbrev rp3:=b Nj Nj
abbrev rp4:=r oJ (z (b OK puE) qkL)
abbrev rp5:=d (k oJ rhT) rhS
abbrev rp6:=C 12 (D 7 rp2 rp2) (A 6 (r (E 1 (f rp3 rp3) (w (Z 1 1 0 (U (V (U kC))) Ep) pTF)) (E 5 (w ptJ (t (t nD nD) pqR)) (r oJ rp4))) (G 3 rp5 rp5))
abbrev po8:=b rp4 (f (u m7 pq0) pq7)
lemma rQ5:Aug 1 10 18 0 90 9 0:=matrix_leaf (by decide)
lemma rp7:Aug 1 5 18 0 65 5 0:=matrix_leaf (by decide)
abbrev rp8:=b rp7 rp7
abbrev rp9:=D 15 (A 10 (O 5 (D 5 (f pqT pqT) (r pv2 (r rbL (F 5 eG (H 3 (o Ei Ei) (m aR oB)))))) po8) (E 5 po8 po8)) (B 10 po3 (B 10 CK (A 5 rgD (r rQ5 (r rxC (c (j (e tF tF) G7) rp8))))))
abbrev rqA:=z (g pA4 (a f5 TV)) q26
abbrev L4:=c pW q99
abbrev rqB:=b CK L4
abbrev rqC:=D 5 (b (b rqA L4) (b CK (b L4 L4))) (r (b CK rqB) (b rqA rqB))
abbrev rqD:=G 20 (D 35 rp9 rp9) (D 10 rqC rqC)
abbrev rqE:=h (t wI wI) (b pxY pxZ)
abbrev rqF:=b rlL (b LV (b LV LV))
abbrev rqG:=A 11 (A 5 (i rqE (d (c Lw lW) (b po1 po1))) rqF) (A 5 (h rqE (d pzN (b PD PD))) rqF)
lemma CL:Aug 1 3 139 0 261 52 0:=matrix_leaf (by decide)
lemma rQ6:Aug 1 3 69 0 9 66 0:=matrix_leaf (by decide)
lemma rQ7:Aug 1 3 35 0 6 33 0:=matrix_leaf (by decide)
abbrev po9:=C 24 rqG (F 21 (m CL (m CL (h (b rQ6 (a (a lW cN) pzY)) (a (k rQ7 (h cN (a lS aP))) (a zB (a gW gW)))))) rqG)
abbrev rqH:=B 45 po9 po9
abbrev rqI:=a (a eO eO) pzJ
lemma rQ8:Aug 1 6 17 0 17 0 5:=matrix_leaf (by decide)
abbrev rqJ:=h (b rQ8 CJ) (a (L 3 aJ Ov) dV)
abbrev ppA:=A 6 (m rqI (d pQ8 rqI)) (h rqJ rqJ)
lemma ppB:Aug 1 2 139 0 104 87 0:=matrix_leaf (by decide)
abbrev L5:=e Ps EV
abbrev rqK:=o L5 L5
abbrev rqL:=l L5 rqK
abbrev rqM:=e pR3 py5
abbrev CM:=c fV fV
abbrev rqN:=j CM ql0
abbrev rqO:=c CJ (c hG (g lO CJ))
lemma rQ9:Aug 1 3 69 0 63 48 0:=matrix_leaf (by decide)
lemma rRA:Aug 1 4 69 0 100 44 0:=matrix_leaf (by decide)
abbrev rqP:=a (a lQ lQ) s3
lemma rRB:Aug 1 7 70 0 112 54 0:=matrix_leaf (by decide)
abbrev rqQ:=e pnZ o8
abbrev L6:=o Cq Cq
abbrev rqR:=i L6 L6
abbrev rqS:=a (a rT Ph) (a p6 p6)
lemma rqT:Aug 1 5 17 0 51 0 2:=matrix_leaf (by decide)
abbrev rqU:=e (b rqT rqT) (a (g i2 r9) pf7)
abbrev rqV:=B 1 rqU rqU
abbrev rqW:=D 2 rqV rqV
abbrev rqX:=A 15 (B 9 (h (a (s (c CM CM) rqN) rqO) (h rqO (f rqN ql6))) (y (j (a (a pzF pzF) (d PE pzU)) (m rQ9 (e pQ3 (S 0 AG Tp)))) (y (b rRA (d rqP rqP)) (h (e (a pCB n4) Tv) (h raB Jn))))) (C 8 (B 7 rRB (b (x rqQ rqR) (a rqS rqS))) (A 4 rqW rqW))
lemma ppC:Aug 1 5 139 0 260 87 0:=matrix_leaf (by decide)
abbrev rqY:=F 15 (b ppC (b ppC ppC)) (B 9 (h rqL (c rqM (a hF pzW))) ppA)
abbrev rqZ:=a pzI pjK
abbrev rq0:=D 5 poX (b ro3 rqZ)
abbrev rq1:=d ro4 (b poX rqZ)
abbrev rq2:=g q3T mZ
abbrev rq3:=r (c mZ (c rq2 rq2)) (l (m Cs plI) (o plJ plJ))
abbrev rq4:=r rq3 rq3
abbrev rq5:=F 40 (D 15 rqY rqY) (A 20 (D 10 (D 5 rq0 rq0) (D 5 rq1 rq1)) (A 10 rq4 rq4))
abbrev rq6:=a ptZ ptZ
abbrev rq7:=a (F 5 a4 pf5) vY
abbrev rq8:=r Dw (z (b Pa prJ) rq7)
abbrev rq9:=z puE puV
lemma rrA:Aug 1 10 10 0 70 0 3:=matrix_leaf (by decide)
abbrev rrB:=a sF sF
abbrev L7:=D 15 (d rq6 rq6) (r (A 5 rq8 rq8) (b (a rq9 (b rrA rrA)) (c rrB rrB)))
abbrev rrC:=E 15 L7 L7
lemma rrD:Aug 1 5 20 0 60 0 2:=matrix_leaf (by decide)
abbrev rrE:=b rrD rrD
abbrev rrF:=b rrE rrE
lemma rrG:Aug 1 10 20 0 120 0 4:=matrix_leaf (by decide)
lemma rRC:Aug 1 10 20 0 120 8 0:=matrix_leaf (by decide)
abbrev rrH:=b (b Dw (X 60 0 0 Dw (V (w aW (c eI eI))))) (d pqZ pqZ)
abbrev rrI:=d (r (c rrF rrF) (r (b rrG rrG) (r rRC (n rq9 (w eG (g eG (g eG eI))))))) (a rrH rrH)
abbrev rrJ:=D 5 rrI rrI
abbrev rrK:=b (f (r pwG rq7) (b (g rxL (a CY b9)) (b Pa Pa))) (f pAL pAL)
abbrev rrL:=r (b pzK pzK) (m rdR (a zU q0))
abbrev rrM:=X 50 0 10 (b Dw (f sF sF)) (V (D 5 rrL rrL))
abbrev rrN:=D 20 (E 5 rrK rrK) (A 10 rrM rrM)
abbrev rrO:=Z 170 60 10 (U (V (U (D 30 rrN rrN)))) (V (U rrJ))
abbrev rRD:=D 695 (A 360 (D 170 rpF rpF) (E 180 (D 105 (B 35 (B 20 rpH rpH) (C 18 (D 9 (A 4 rpK rpK) (D 5 (i rpN rpN) (b (o (i px1 px1) (a (g HU TV) (a ME ME))) (a pv3 pv3)))) (A 9 rpT rpT))) (E 52 (G 27 (B 14 (B 6 po6 po6) (B 8 po6 (z (k rpV (k rpV (a (f Fc Fe) qg6))) (B 2 (a (f (H 3 b4 (v rg3 qDP)) FW) Qf) (c (D 2 dO (i sK pw4)) (a pu9 pu9)))))) (D 13 (B 9 rpX (r rpP (r po4 rpS))) (B 8 rpX (b (E 4 rpZ rpZ) (f rp1 rp1))))) (B 26 rp6 rp6))) (G 90 rqD rqD))) (B 380 (C 135 (D 90 rqH rqH) (D 60 (B 57 (C 9 ppA (F 9 (d CL (b CL CL)) ppA)) (B 45 (C 10 (v ppB (v ppB (v ppB (e L5 (a y9 s3))))) (A 5 (j rqK rqL) (c (j (e EV EV) rqM) (a E1 (a (a E8 E8) Ym))))) po9)) (B 30 rqX rqX))) (F 240 (B 70 rq5 rq5) (A 140 (A 40 (D 30 rrC rrC) (G 10 (G 15 L7 L7) rrJ)) (A 70 rrO rrO))))
lemma rS3:Aug 70 72 139 2511 0 0 0:=D 1395 (C 560 (A 280 (B 138 rnQ rnQ) (A 188 (B 46 rn2 rn2) (B 94 roB roB))) (A 280 (B 140 roP roP) (B 140 roV roV))) rRD
abbrev rrP:=e hH eT
abbrev rrQ:=g f7 ro9
abbrev rrR:=c (v f7 (v f7 rrP)) rrQ
abbrev rrS:=B 2 rrR rrR
abbrev rrT:=B 4 rrS rrS
abbrev ppD:=F 1 Ld (F 1 Ld eT)
lemma rRE:Aug 1 5 70 0 175 35 0:=matrix_leaf (by decide)
lemma rRF:Aug 1 2 70 0 70 35 0:=matrix_leaf (by decide)
lemma rRG:Aug 1 2 70 1 69 1 0:=matrix_leaf (by decide)
lemma rRH:Aug 1 2 70 1 69 0 0:=matrix_leaf (by decide)
lemma rRI:Aug 1 3 70 0 105 35 0:=matrix_leaf (by decide)
lemma rRJ:Aug 1 2 3 0 3 3 0:=matrix_leaf (by decide)
lemma ppE:Aug 1 5 35 0 50 25 0:=matrix_leaf (by decide)
abbrev rrU:=b ppE ppE
abbrev ppF:=D 5 (b rrU rrU) (r ppE (b (m rrP plC) pS4))
lemma rRK:Aug 1 2 4 0 1 0 2:=matrix_leaf (by decide)
abbrev rrV:=D 5 (h (H 3 (w ps9 (u qU Mj)) (O 3 (b (u rRK DC) (b Lk Lk)) (k pyO (m g0 (m g0 pBT))))) (a rf1 (g ptF (u m7 (d kH (w kD kB)))))) ppF
abbrev rrW:=C 11 rrV rrV
lemma rRL:Aug 1 2 35 0 22 24 0:=matrix_leaf (by decide)
abbrev rrX:=c (v rRL q24) (a (c i1 i1) vG)
abbrev rrY:=B 2 rrX rrX
lemma rrZ:Aug 1 2 17 0 24 5 0:=matrix_leaf (by decide)
lemma rRM:Aug 1 4 9 0 24 1 1:=matrix_leaf (by decide)
abbrev ppG:=b qC qC
abbrev rr0:=n (c aY Ft) Qf
lemma rRN:Aug 1 3 35 0 33 24 0:=matrix_leaf (by decide)
abbrev ppH:=a tH tH
abbrev rr1:=D 6 (h (n (c (p rRM (B 1 qC (u a7 xZ))) (d ppG ppG)) (b pjT pjT)) (a (O 3 ppG (m qC (u fG (d rR rR)))) (g rw9 (d sS sS)))) (k (h rr0 (j LH (m lC ph0))) (j (d rRN (a rlY ppH)) (g q25 (a y4 pzG))))
abbrev rr2:=C 20 (D 11 (B 4 rrY rrY) (D 5 (F 6 (d poP poP) (h (h (g rhO o4) q4T) (d JZ pcE))) (r (g (a (d rrZ rrZ) B2) pzA) (c raA (g mZ (a (S 0 xF dT) (a ptN ptN))))))) (C 10 rr1 rr1)
abbrev rr3:=E 78 (C 44 (F 19 (A 8 rrT rrT) (D 10 (F 5 (i (i pm1 (p ppD ppD)) poT) (r rRE (q (v rRF (p rRG rRH)) (q rRI (a rlA (a (a (u rRJ aE) aA) dO)))))) (A 5 ppF ppF))) (A 22 rrW rrW)) (E 39 rr2 rr2)
lemma rr4:Aug 1 17 70 0 272 54 0:=matrix_leaf (by decide)
abbrev rr5:=l L6 L6
abbrev rr6:=f (g i4 py1) rgX
abbrev rr7:=c (e rr6 rr6) (n pj9 pm6)
abbrev rr8:=a OG EI
abbrev rr9:=c qDS (b rr8 rr8)
abbrev rsA:=E 4 (B 2 rr7 rr7) (l rr9 rr9)
abbrev rsB:=j rl3 rl6
abbrev ppI:=E 28 (C 16 (B 17 rr4 (B 17 rr4 (C 9 (A 4 rr5 rr5) (z rqR (j (e Cq Cq) rqQ))))) (A 8 rsA rsA)) (E 14 (C 7 rl4 rsB) (C 7 LZ rsB))
abbrev L8:=e (T 0 hS hN) (S 0 pk4 g3)
abbrev rsC:=o (e ro2 Pp) L8
abbrev rsD:=j rsC rsC
abbrev L9:=o L8 L8
abbrev rsE:=l L8 L9
abbrev rsF:=h (j s3 (i rkE qhJ)) pi5
abbrev ppJ:=c cE Li
abbrev rsG:=h rr0 (f pjL (g c5 B4))
abbrev rsH:=E 27 (C 9 (y rsD rsD) (z (l L9 L9) (j L9 rsE))) (C 12 (C 9 rsF (j rsF rsE)) (A 6 (s (j raP (c ET (a FW FW))) (o (e ppJ ppJ) (Z 6 1 0 Nw (V yC)))) (j rsG rsG)))
abbrev rsI:=B 122 (B 96 ppI (B 48 rsH rsH)) (B 61 ppI ppI)
abbrev rsJ:=B 279 rsI rsI
abbrev rsK:=B 558 rsJ rsJ
lemma rS4:Aug 70 73 140 2546 0 0 0:=D 2232 (A 157 rr3 rr3) (A 1116 rsK rsK)
abbrev rsL:=a (f pcZ qEM) DF
abbrev rsM:=n aG wK
abbrev rsN:=o mV (n f8 (g qnL wK))
abbrev ppK:=e rsN rsN
abbrev rsO:=H 4 (j (c (a rsM rsM) rp8) (l ppD (v Ld (e i7 i7)))) (l ppK ppK)
abbrev rsP:=s (d vQ vQ) (m vQ (d tC s8))
lemma rsQ:Aug 1 4 18 0 24 12 0:=matrix_leaf (by decide)
abbrev rsR:=c (a (e bP nP) cM) PT
abbrev rsS:=g (L 1 b5 (w d8 gF)) (b pBC Fe)
abbrev rsT:=d (E 2 (d pN2 (a rL rL)) (d (p EO EO) n2)) (g Fs (g Fs (u r6 (g sR (w e1 pv5)))))
abbrev rsU:=d On On
abbrev rsV:=B 6 (l (g (a pPB (b SU uL)) LI) (l LI roE)) (b (j (j Zd ET) (c pAW pxI)) (f (f (g fE P6) (c jB jB)) (f (u fW (g jX MY)) (c rsU rsU))))
abbrev rsW:=G 9 rsV rsV
abbrev ppL:=A 36 (B 18 (B 14 (f (c (a (w (p Po PF) (f pr7 pr7)) (c pq3 pq3)) (a (f CG pjS) (c M0 psO))) (c rsL rsL)) (B 7 rsO rsO)) (H 9 (k (s rsP rsP) (l (d (b (e uM puP) (b rsQ rsQ)) (d pcO pcO)) (B 1 rsR rsR))) (E 4 (q (e rsS rsS) (a (b qYB (f (a Mm Mm) xC)) (d PN PN))) (E 2 rsT rsT)))) (A 18 rsW rsW)
abbrev rsX:=b CM CM
abbrev ppM:=g c5 qxH
lemma rsY:Aug 1 15 18 0 75 13 0:=matrix_leaf (by decide)
lemma rsZ:Aug 1 15 18 0 60 14 0:=matrix_leaf (by decide)
abbrev rs0:=b (f (j u7 pM) (g f6 (g f6 (g f6 pDN)))) (b rsZ rsZ)
abbrev rs1:=c tM tM
lemma rRO:Aug 1 3 9 0 18 4 0:=matrix_leaf (by decide)
abbrev ppN:=l (a (o (b rRO k6) IJ) ppM) (o X3 X3)
lemma rRP:Aug 1 7 71 0 63 62 0:=matrix_leaf (by decide)
abbrev rs2:=e pS3 (a (a hB a8) bI)
abbrev rs3:=e (a (a (f d9 d9) pC) E5) (a (a (H 1 gF (t d8 cU)) jB) E5)
abbrev rs4:=B 21 (A 6 (h (s (d rsX rsX) (s (w MX (w n0 qR)) (c rnZ vQ))) (b (j (a ppM ppM) raO) (b rsY rsY))) (h rs0 rs0)) (B 9 (A 6 (h (s (c rs1 rs1) qmG) ppN) (h ppN ppN)) (l (B 7 rRP (x (i py5 (e Av Av)) (l rs2 rs2))) (o rs3 rs3)))
lemma rRQ:Aug 1 18 35 0 315 0 9:=matrix_leaf (by decide)
lemma rs5:Aug 1 3 35 0 75 10 0:=matrix_leaf (by decide)
abbrev ppO:=z (g f7 (g f7 (g f7 (g f7 rrQ)))) (z (b rs5 rs5) KZ)
lemma rRR:Aug 1 2 35 0 18 26 0:=matrix_leaf (by decide)
abbrev ppP:=F 1 rRR K5
abbrev rs6:=l ppP (o ppP ppP)
lemma rs7:Aug 1 3 35 0 78 9 0:=matrix_leaf (by decide)
abbrev rs8:=b rs7 rs7
abbrev rs9:=j (k rs6 rs6) (m (d rs8 rs8) (k o7 (h (b PH Lr) (k KX pTO))))
abbrev ppQ:=B 9 rs9 rs9
abbrev rtA:=D 36 (B 18 (B 10 (r rRQ ppO) (r ppO ppO)) ppQ) (B 18 ppQ ppQ)
abbrev rtB:=G 69 rtA rtA
lemma rRS:Aug 1 4 18 0 33 10 0:=matrix_leaf (by decide)
lemma rRT:Aug 1 5 18 0 36 0 3:=matrix_leaf (by decide)
abbrev rtC:=O 1 (u b2 w5) (E 1 eF (d (F 1 rdC fK) iA))
abbrev rtD:=F 1 (n b2 zW) (B 1 jA (E 1 oD (F 1 qdA NC)))
abbrev rtE:=e rtD rtD
abbrev rtF:=f DF DF
abbrev rtG:=b jD jD
abbrev rtH:=d rtG rtG
abbrev rtI:=f (j rtH (H 3 eD O6)) CB
lemma rRU:Aug 1 36 36 0 648 0 18:=matrix_leaf (by decide)
lemma rRV:Aug 1 2 36 1 35 0 0:=matrix_leaf (by decide)
abbrev ppR:=d rRV qD4
abbrev Ma:=p ppR ppR
abbrev ppS:=z (l Ma Ma) (j Ma (v ppR Ma))
abbrev rtJ:=c yM Fd
abbrev rtK:=o pnQ pnQ
abbrev rtL:=d eT g3
abbrev j8:=d g3 dU
abbrev rtM:=c rtL j8
abbrev rtN:=o rtM (c rtL (g g3 j8))
abbrev rtO:=x (H 2 (o (e rtJ rtJ) (Z 4 1 0 (f (n cF wK) (f ptB bD)) (V I5))) rtK) (i rtN rtN)
lemma rRW:Aug 1 18 36 0 324 0 9:=matrix_leaf (by decide)
lemma rRX:Aug 1 18 36 0 324 18 0:=matrix_leaf (by decide)
abbrev rtP:=b ppS (b rRW rRX)
abbrev ppT:=E 18 (B 9 rtO rtO) (E 9 rtP rtP)
abbrev ppU:=B 36 ppT ppT
lemma rtQ:Aug 1 2 36 0 42 15 0:=matrix_leaf (by decide)
abbrev rtR:=m (a pW (d rtQ rtQ)) (h pzY q08)
abbrev ppV:=k rtR rtR
lemma rRY:Aug 1 6 36 0 90 21 0:=matrix_leaf (by decide)
abbrev ppW:=S 0 poF g3
abbrev ppX:=i (a fS aH) (e zE zE)
lemma ppY:Aug 1 5 71 0 220 27 0:=matrix_leaf (by decide)
abbrev rtS:=b ppY (b ppY ppY)
lemma rtT:Aug 1 3 71 0 81 44 0:=matrix_leaf (by decide)
abbrev Mb:=c (m rtT (q rtT ppX)) rtS
abbrev rtU:=j (c (q ppX ppX) rtS) Mb
lemma ppZ:Aug 1 8 9 0 63 0 1:=matrix_leaf (by decide)
lemma rRZ:Aug 1 18 36 0 288 20 0:=matrix_leaf (by decide)
abbrev pp0:=d B2 B2
abbrev rtV:=c pp0 pp0
abbrev rtW:=m B2 ra9
abbrev rtX:=A 9 (H 3 (j (a (w PR (w jX q7X)) (b ppZ (b ppZ ppZ))) (a (j pcZ PW) CB)) (c (Z 3 3 0 (j rtH (m jD H6)) (V CB)) (b rmH (n rY Ap)))) (B 9 rRZ (h (E 6 rtV (j JZ rtW)) (s rtV (j pp0 rtW))))
abbrev rtY:=B 15 rtX rtX
lemma Mc:Aug 1 6 18 0 36 12 0:=matrix_leaf (by decide)
abbrev pp1:=t (k z5 pSV) (d pt1 pt1)
abbrev rtZ:=G 3 (d tV tV) (b tG Fk)
abbrev rt0:=b g4 g4
abbrev rt1:=s (s rtZ rtZ) (f (t rnX (g pJ4 (d pJ4 (u Ou rhP)))) (d rt0 (b lJ rt0)))
abbrev rt2:=A 18 (H 9 (y (d (k Mc (k Mc (h (f N2 N2) (s oD k0)))) (b Mc (c ppH ppH))) (s pp1 pp1)) (s (D 6 (b Mc (a ptL (w wE prN))) (b (h tG tG) q51)) (f pp1 reA))) (A 9 rt1 rt1)
abbrev rt3:=B 36 rt2 rt2
abbrev rt4:=C 144 (D 60 (B 18 (C 15 (D 6 ppV ppV) (F 9 ppV (k (A 6 (c pz1 pz1) (a (a (j lS lS) lV) pBH)) (h (b o7 TG) (k rRY (v ppW (p ppW ppW))))))) (B 9 rtU rtU)) (B 30 rtY rtY)) (D 72 rt3 rt3)
abbrev rt5:=g dU j8
abbrev rt6:=g dU rt5
abbrev rt7:=l rtM (l j8 (v dU (p eT eT)))
lemma rt8:Aug 1 4 18 0 52 5 0:=matrix_leaf (by decide)
abbrev rt9:=E 1 ppK (o (b rt8 rt8) (g (d roC lC) pxS))
lemma ruA:Aug 1 9 18 0 135 3 0:=matrix_leaf (by decide)
abbrev Md:=H 9 (y (j (a rt6 rt6) (j (a j8 j8) (m qD5 (e qL fT)))) (h rt7 rt7)) (s (h rt9 rt9) (E 1 rtK (c (a ppJ psW) (b ruA ruA))))
lemma Me:Aug 1 9 71 0 396 27 0:=matrix_leaf (by decide)
abbrev ruB:=d pnL (d rt5 (d E5 E5))
lemma Mf:Aug 1 6 36 0 54 27 0:=matrix_leaf (by decide)
abbrev pp2:=n pEV FD
abbrev ruC:=g j8 (d j8 j8)
lemma rR0:Aug 1 4 36 0 60 21 0:=matrix_leaf (by decide)
abbrev ruD:=a yP yP
lemma pp3:Aug 1 3 36 0 81 9 0:=matrix_leaf (by decide)
abbrev pp4:=d pp3 (b pp3 pp3)
abbrev ruE:=j (b rR0 (d ruD ruD)) (d q2M pp4)
abbrev ruF:=b Mf Mf
abbrev ruG:=f C6 ML
abbrev ruH:=D 2 (g yM vQ) (p ruG ruG)
abbrev ruI:=s (h ruH ruH) (Z 10 3 0 (p (w p0M MU) (O 1 (w pqG (t aV gE)) (p Dl (f qZ q0)))) (V (t ri3 (t psB (d puQ yI)))))
abbrev ruJ:=A 9 ruI ruI
abbrev ruK:=E 36 (C 9 (C 9 (a ruB ruB) (d (B 9 Mf (h (h pp2 pp2) (a pp2 tW))) (b Mf (a ruC ruC)))) (j (k ruE ruE) (q (b ruF ruF) (b (l K1 (o K1 K1)) (c pp4 pp4))))) (C 18 ruJ ruJ)
lemma rR1:Aug 1 4 18 0 28 11 0:=matrix_leaf (by decide)
lemma ruL:Aug 1 5 35 0 105 14 0:=matrix_leaf (by decide)
lemma rR2:Aug 1 5 35 0 105 0 2:=matrix_leaf (by decide)
lemma rR3:Aug 1 9 18 0 90 0 4:=matrix_leaf (by decide)
abbrev pp5:=h (c (i (a (u nC CR) LA) (B 2 rR1 pST)) (b ruL (b ruL rR2))) (a rtI (b rR3 rj0))
lemma ruM:Aug 1 6 36 0 162 9 0:=matrix_leaf (by decide)
abbrev ruN:=C 9 (y pp5 pp5) (j pp5 (k Me (c (i (e eR fT) (e fT fT)) (a (a T2 riU) (b ruM ruM)))))
abbrev ruO:=B 21 ruN ruN
abbrev ruP:=B 42 ruO ruO
abbrev ruQ:=G 357 (B 249 rt4 rt4) (D 168 (B 108 (B 45 (B 18 Md Md) (B 27 Md (B 9 Md (j (j Mb Mb) (c Mb (b Me (b Me Me))))))) (B 54 ruK ruK)) (B 84 ruP ruP))
lemma rS5:Aug 71 72 140 2547 0 0 0:=L 1710 (B 564 (E 135 (C 69 ppL ppL) (C 66 ppL (D 33 rs4 rs4))) (C 288 (A 138 rtB rtB) (B 144 (B 72 (B 36 (A 18 (C 9 (x (i (l (B 1 rRS (a (e dH wX) kN)) (B 2 rRT (e pmB pmB))) (e rtC rtC)) (i rtE rtE)) (h (E 6 rtF (c (h poY poY) (a tB tB))) (f rtI rtF))) (X 630 0 18 rRU (V (E 9 ppS ppS)))) ppT) ppU) (B 72 ppU ppU)))) (G 855 ruQ ruQ)

end Deficit18B.Trees

namespace Deficit18B

theorem span_46_157 : CriticalTensor.Spans 46 157 200 3602 := CriticalAugmented.zero_iff_spans.mp Trees.rR4
theorem span_46_158 : CriticalTensor.Spans 46 158 201 3625 := CriticalAugmented.zero_iff_spans.mp Trees.rR5
theorem span_47_146 : CriticalTensor.Spans 47 146 190 3422 := CriticalAugmented.zero_iff_spans.mp Trees.rR6
theorem span_48_137 : CriticalTensor.Spans 48 137 182 3279 := CriticalAugmented.zero_iff_spans.mp Trees.rR7
theorem span_48_138 : CriticalTensor.Spans 48 138 183 3303 := CriticalAugmented.zero_iff_spans.mp Trees.rR8
theorem span_49_130 : CriticalTensor.Spans 49 130 176 3176 := CriticalAugmented.zero_iff_spans.mp Trees.rR9
theorem span_50_123 : CriticalTensor.Spans 50 123 170 3066 := CriticalAugmented.zero_iff_spans.mp Trees.rSA
theorem span_50_124 : CriticalTensor.Spans 50 124 171 3091 := CriticalAugmented.zero_iff_spans.mp Trees.rSB
theorem span_51_118 : CriticalTensor.Spans 51 118 166 3000 := CriticalAugmented.zero_iff_spans.mp Trees.rSC
theorem span_52_112 : CriticalTensor.Spans 52 112 161 2903 := CriticalAugmented.zero_iff_spans.mp Trees.rSD
theorem span_52_113 : CriticalTensor.Spans 52 113 162 2929 := CriticalAugmented.zero_iff_spans.mp Trees.rSE
theorem span_53_108 : CriticalTensor.Spans 53 108 158 2853 := CriticalAugmented.zero_iff_spans.mp Trees.rSF
theorem span_54_104 : CriticalTensor.Spans 54 104 155 2799 := CriticalAugmented.zero_iff_spans.mp Trees.rSG
theorem span_55_100 : CriticalTensor.Spans 55 100 152 2741 := CriticalAugmented.zero_iff_spans.mp Trees.rSH
theorem span_56_97 : CriticalTensor.Spans 56 97 150 2707 := CriticalAugmented.zero_iff_spans.mp Trees.rSI
theorem span_56_98 : CriticalTensor.Spans 56 98 151 2735 := CriticalAugmented.zero_iff_spans.mp Trees.rSJ
theorem span_57_94 : CriticalTensor.Spans 57 94 148 2670 := CriticalAugmented.zero_iff_spans.mp Trees.rSK
theorem span_58_91 : CriticalTensor.Spans 58 91 146 2630 := CriticalAugmented.zero_iff_spans.mp Trees.rSL
theorem span_58_92 : CriticalTensor.Spans 58 92 147 2659 := CriticalAugmented.zero_iff_spans.mp Trees.rSM
theorem span_59_90 : CriticalTensor.Spans 59 90 146 2646 := CriticalAugmented.zero_iff_spans.mp Trees.rSN
theorem span_60_87 : CriticalTensor.Spans 60 87 144 2601 := CriticalAugmented.zero_iff_spans.mp Trees.rSO
theorem span_60_88 : CriticalTensor.Spans 60 88 145 2631 := CriticalAugmented.zero_iff_spans.mp Trees.rSP
theorem span_61_86 : CriticalTensor.Spans 61 86 144 2614 := CriticalAugmented.zero_iff_spans.mp Trees.rSQ
theorem span_62_83 : CriticalTensor.Spans 62 83 142 2564 := CriticalAugmented.zero_iff_spans.mp Trees.rSR
theorem span_62_84 : CriticalTensor.Spans 62 84 143 2595 := CriticalAugmented.zero_iff_spans.mp Trees.rSS
theorem span_63_82 : CriticalTensor.Spans 63 82 142 2574 := CriticalAugmented.zero_iff_spans.mp Trees.rST
theorem span_64_80 : CriticalTensor.Spans 64 80 141 2551 := CriticalAugmented.zero_iff_spans.mp Trees.rSU
theorem span_64_81 : CriticalTensor.Spans 64 81 142 2583 := CriticalAugmented.zero_iff_spans.mp Trees.rSV
theorem span_65_78 : CriticalTensor.Spans 65 78 140 2526 := CriticalAugmented.zero_iff_spans.mp Trees.rSW
theorem span_66_77 : CriticalTensor.Spans 66 77 140 2532 := CriticalAugmented.zero_iff_spans.mp Trees.rSX
theorem span_66_78 : CriticalTensor.Spans 66 78 141 2565 := CriticalAugmented.zero_iff_spans.mp Trees.rSY
theorem span_67_76 : CriticalTensor.Spans 67 76 140 2537 := CriticalAugmented.zero_iff_spans.mp Trees.rSZ
theorem span_68_74 : CriticalTensor.Spans 68 74 139 2507 := CriticalAugmented.zero_iff_spans.mp Trees.rS0
theorem span_68_75 : CriticalTensor.Spans 68 75 140 2541 := CriticalAugmented.zero_iff_spans.mp Trees.rS1
theorem span_69_74 : CriticalTensor.Spans 69 74 140 2544 := CriticalAugmented.zero_iff_spans.mp Trees.rS2
theorem span_70_72 : CriticalTensor.Spans 70 72 139 2511 := CriticalAugmented.zero_iff_spans.mp Trees.rS3
theorem span_70_73 : CriticalTensor.Spans 70 73 140 2546 := CriticalAugmented.zero_iff_spans.mp Trees.rS4
theorem span_71_72 : CriticalTensor.Spans 71 72 140 2547 := CriticalAugmented.zero_iff_spans.mp Trees.rS5

def cases : List (ℕ × ℕ × ℕ × ℕ) := [
  (46,157,200,3602),
  (46,158,201,3625),
  (47,146,190,3422),
  (48,137,182,3279),
  (48,138,183,3303),
  (49,130,176,3176),
  (50,123,170,3066),
  (50,124,171,3091),
  (51,118,166,3000),
  (52,112,161,2903),
  (52,113,162,2929),
  (53,108,158,2853),
  (54,104,155,2799),
  (55,100,152,2741),
  (56,97,150,2707),
  (56,98,151,2735),
  (57,94,148,2670),
  (58,91,146,2630),
  (58,92,147,2659),
  (59,90,146,2646),
  (60,87,144,2601),
  (60,88,145,2631),
  (61,86,144,2614),
  (62,83,142,2564),
  (62,84,143,2595),
  (63,82,142,2574),
  (64,80,141,2551),
  (64,81,142,2583),
  (65,78,140,2526),
  (66,77,140,2532),
  (66,78,141,2565),
  (67,76,140,2537),
  (68,74,139,2507),
  (68,75,140,2541),
  (69,74,140,2544),
  (70,72,139,2511),
  (70,73,140,2546),
  (71,72,140,2547)]

theorem count : cases.length = 38 ∧ cases.Nodup := by decide +kernel

theorem spans (a b c r : ℕ) (mem : (a,b,c,r) ∈ cases) : CriticalTensor.Spans a b c r := by
  have all : ∀ p ∈ cases, CriticalTensor.Spans p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    simp only [cases,List.forall_mem_cons]
    exact ⟨span_46_157,
      span_46_158,
      span_47_146,
      span_48_137,
      span_48_138,
      span_49_130,
      span_50_123,
      span_50_124,
      span_51_118,
      span_52_112,
      span_52_113,
      span_53_108,
      span_54_104,
      span_55_100,
      span_56_97,
      span_56_98,
      span_57_94,
      span_58_91,
      span_58_92,
      span_59_90,
      span_60_87,
      span_60_88,
      span_61_86,
      span_62_83,
      span_62_84,
      span_63_82,
      span_64_80,
      span_64_81,
      span_65_78,
      span_66_77,
      span_66_78,
      span_67_76,
      span_68_74,
      span_68_75,
      span_69_74,
      span_70_72,
      span_70_73,
      span_71_72,by simp⟩
  exact all _ mem

end Deficit18B

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H4_R1_H2_R1.H3 := by
  exact Deficit18B.spans
