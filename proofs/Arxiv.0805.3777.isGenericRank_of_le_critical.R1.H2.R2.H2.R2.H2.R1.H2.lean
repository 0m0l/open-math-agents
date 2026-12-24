import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R2_H2_R1

/- At each starting width the exact arithmetic count is checked
together with an ordinary or a coupled augmented tangent tree.
The split construction follows Abo, Ottaviani and Peterson,
arXiv math/0607191, and the coupled extension in the earlier
Friedland record-minimum proofs. -/

/- Uniform tangent spanning from finite base, border and cross configurations. -/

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

/- Seven square seed configurations.
Proofs use the three-factor augmented induction of Abo, Ottaviani and
Peterson, Theorem 3.5, https://arxiv.org/abs/math/0607191, as well as the
explicit 2 × 2 × 3 partial configuration. Each split is checked directly. -/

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

end CriticalTensor.RectTail

/- # The rank increments at gap a−3

Set H=2a−5 and D=2b+H. Four times the volume equals
D·a(2b−1)+aH. The integer part of (aH−1)/D therefore controls all
deviations from linear growth. It decreases by at most one when
the middle width increases by two.
-/

namespace CriticalTensor.RectTail

def gapQ (a b : ℕ) : ℕ := (a*(2*a-5)-1)/(2*b+(2*a-5))

private theorem gapQ_spec {a b : ℕ} (ha : 4 ≤ a) (hb : a ≤ b) :
    gapQ a b * (2*b+(2*a-5)) < a*(2*a-5) ∧
      a*(2*a-5) ≤ (gapQ a b+1)*(2*b+(2*a-5)) := by
  have pos := Nat.mul_pos (show 0<a by omega) (show 0<2*a-5 by omega)
  have den : 0 < 2*b+(2*a-5) := by omega
  have id := Nat.div_add_mod' (a*(2*a-5)-1) (2*b+(2*a-5))
  have rem := Nat.mod_lt (a*(2*a-5)-1) den
  unfold gapQ
  rw [Nat.add_mul,one_mul]
  omega

/-- Exact integer formula, including every width below the stable range. -/
theorem gap_rank {a b : ℕ} (ha : 4 ≤ a) (hb : a ≤ b) :
    rank a b (a-3) = (a*(2*b-1)+gapQ a b)/4+1 := by
  let D := 2*b+(2*a-5)
  let K := a*(2*b-1)
  let N := a*b*(b+(a-3))
  let u := K+gapQ a b
  have dp : 0<D := by dsimp [D];omega
  have id : 4*N=D*K+a*(2*a-5) := by
    have h₁ := congrArg (fun z : ℕ => 4*a*b*z) (Nat.sub_add_cancel (by omega : 3≤a))
    have h₂ := congrArg (fun z : ℕ => 2*a*b*z) (Nat.sub_add_cancel (by omega : 5≤2*a))
    have h₃ := congrArg (fun z : ℕ => D*a*z) (Nat.sub_add_cancel (by omega : 1≤2*b))
    dsimp only [N,D,K] at h₃ ⊢
    nlinarith only [h₁,h₂,h₃]
  obtain ⟨lo,hi⟩ := gapQ_spec ha hb
  change gapQ a b*D < a*(2*a-5) at lo
  change a*(2*a-5) ≤ (gapQ a b+1)*D at hi
  have left : D*u<4*N := by dsimp only [u];nlinarith only [id,lo]
  have right : 4*N≤D*(u+1) := by dsimp only [u];nlinarith only [id,hi]
  unfold rank
  rw [show a+b+(b+(a-3))-2=D by dsimp [D];omega]
  change N ⌈/⌉ D = u/4+1
  apply Nat.le_antisymm
  · apply (ceilDiv_le_iff_le_mul dp).mpr
    nlinarith only [right,Nat.mul_le_mul_left D (show u+1≤4*(u/4+1) by omega)]
  · by_contra! bad
    have no := (ceilDiv_le_iff_le_mul dp).mp (show N ⌈/⌉ D ≤ u/4 by omega)
    nlinarith only [no,left,Nat.mul_le_mul_left D (show 4*(u/4)≤u by omega)]

theorem gapQ_initial {a : ℕ} (ha : 4 ≤ a) : gapQ a a = (a-2)/2 := by
  let t := (a-2)/2
  let h := 2*a-5
  have hEq : h+5=2*a := by dsimp [h];omega
  have den : 0<2*a+h := by omega
  have lo := Nat.mul_le_mul_right (2*a+h) (show 2*t+2≤a by dsimp [t];omega)
  have hi := Nat.mul_le_mul_right (2*a+h) (show a≤2*t+3 by dsimp [t];omega)
  have eq := congrArg (a*·) hEq
  have l : t*(2*a+h)<a*h := by nlinarith only [lo,eq,hEq,ha]
  have u : a*h≤(t+1)*(2*a+h) := by nlinarith only [hi,eq,hEq,ha]
  change (a*h-1)/(2*a+h)=t
  apply Nat.le_antisymm
  · have := (Nat.div_lt_iff_lt_mul den).mpr (show a*h-1<(t+1)*(2*a+h) by omega)
    omega
  · exact (Nat.le_div_iff_mul_le den).mpr (by omega)

theorem gapQ_bound {a b : ℕ} (ha : 4 ≤ a) (hb : a ≤ b) :
    gapQ a b ≤ (a-2)/2 := by
  rw [← gapQ_initial ha]
  exact Nat.div_le_div_left (by omega : 2*a+(2*a-5) ≤ 2*b+(2*a-5)) (by omega)

theorem gapQ_step {a b : ℕ} (ha : 4 ≤ a) (hb : a ≤ b) :
    gapQ a (b+2) ≤ gapQ a b ∧ gapQ a b ≤ gapQ a (b+2)+1 := by
  refine ⟨Nat.div_le_div_left (by omega : 2*b+(2*a-5) ≤ 2*(b+2)+(2*a-5)) (by omega),?_⟩
  by_contra! bad
  let D := 2*b+(2*a-5)
  have lo := (gapQ_spec ha hb).1
  have hi := (gapQ_spec ha (show a≤b+2 by omega)).2
  have bound := gapQ_bound ha (show a≤b+2 by omega)
  have big := Nat.mul_le_mul_right D bad
  change gapQ a b*D < a*(2*a-5) at lo
  rw [show 2*(b+2)+(2*a-5)=D+4 by dsimp [D];omega,Nat.mul_add] at hi
  change (gapQ a (b+2)+1+1)*D ≤ gapQ a b*D at big
  rw [Nat.succ_mul] at big
  have lower : 2*a≤D := by dsimp [D];omega
  omega

/-- The increment is a−1 precisely when the quotient decreases at
a multiple of four. In every other step it equals a. -/
theorem gap_increment {a b : ℕ} (ha : 4 ≤ a) (hb : a ≤ b) :
    rank a (b+2) (a-3) = rank a b (a-3)+a -
      (if gapQ a (b+2)<gapQ a b ∧ (a*(2*b-1)+gapQ a b)%4=0 then 1 else 0) := by
  rw [gap_rank ha (by omega : a≤b+2),gap_rank ha hb,
    show 2*(b+2)-1=2*b-1+4 by omega,Nat.mul_add]
  obtain ⟨lo,hi⟩ := gapQ_step ha hb
  split <;> omega

/-- The least width where the quotient falls below t. -/
def gapCut (a t : ℕ) : ℕ := ((a-t)*(2*a-5)) ⌈/⌉ (2*t)

theorem gapCut_le_iff {a b t : ℕ} (ha : 4 ≤ a) (ht : 0<t) :
    gapCut a t ≤ b ↔ gapQ a b < t := by
  have pos := Nat.mul_pos (show 0<a by omega) (show 0<2*a-5 by omega)
  rw [gapCut,ceilDiv_le_iff_le_mul (by omega : 0<2*t),gapQ,
    Nat.div_lt_iff_lt_mul (by omega : 0<2*b+(2*a-5)),Nat.sub_mul,Nat.mul_add t,
    show t*(2*b)=2*t*b by ring]
  omega

private theorem gap_crossing {a b t : ℕ} (ha : 4 ≤ a) (hb : a ≤ b) (ht : 0<t) :
    (b+2=gapCut a t ∨ b+2=gapCut a t+1) ↔
    t=gapQ a b ∧ gapQ a (b+2)<gapQ a b := by
  have prev := gapCut_le_iff (b:=b) ha ht
  have curr := gapCut_le_iff (b:=b+2) ha ht
  have step := gapQ_step ha hb
  omega

/-- All starts arise from two initial widths and the level crossings.
At each positive level test just the first crossing width and its successor. -/
theorem gap_starts_iff {a d : ℕ} (ha : 4 ≤ a) (hd : a ≤ d) :
    Starts a (a-3) d ↔ d<a+2 ∨
      ∃ t : ℕ, 1 ≤ t ∧ t ≤ (a-2)/2 ∧
        (d=gapCut a t ∨ d=gapCut a t+1) ∧ (a*(2*d-1)+t)%4=0 := by
  by_cases low : d<a+2
  · exact iff_of_true (Or.inl low) (Or.inl low)
  obtain ⟨b,rfl⟩ : ∃ b : ℕ, d=b+2 := ⟨d-2,by omega⟩
  have hb : a≤b := by omega
  have step := gap_increment ha hb
  have div : ∀ t, (a*(2*(b+2)-1)+t)%4=(a*(2*b-1)+t)%4 := by
    intro t
    rw [show 2*(b+2)-1=2*b-1+4 by omega,Nat.mul_add]
    omega
  rw [Starts,or_iff_right low,or_iff_right low,Nat.add_sub_cancel]
  constructor
  · intro bad
    split at step
    · rename_i hit
      exact ⟨gapQ a b,by omega,gapQ_bound ha hb,
        (gap_crossing ha hb (by omega)).mpr ⟨rfl,hit.1⟩,by rw [div];exact hit.2⟩
    · exact (bad step).elim
  · rintro ⟨t,pos,_,cross,mod⟩
    obtain ⟨rfl,drop⟩ := (gap_crossing ha hb pos).mp cross
    rw [div] at mod
    rw [if_pos ⟨drop,mod⟩] at step
    omega

/-- The smallest positive residue level that can trigger a start. -/
def gapLevel (a : ℕ) : ℕ := if a%2=1 then 1 else if a%4=2 then 2 else 4

def gapThreshold (a : ℕ) : ℕ := gapCut a (gapLevel a)

theorem gapLevel_pos (a : ℕ) : 0<gapLevel a := by
  unfold gapLevel
  split_ifs <;> omega

private theorem even_residue {a d t : ℕ} (ea : a%2=0) (hd : 1 ≤ d) :
    (a*(2*d-1)+t)%4=0 ↔ t%4=a%4 := by
  have step := congrArg (a*·) (Nat.sub_add_cancel (by omega : 1 ≤ 2*d))
  have even := congrArg (·*d) (show a=2*(a/2) by omega)
  have eq : a*(2*d-1)+a=4*(a/2*d) := by nlinarith only [step,even]
  omega

theorem gapLevel_le {a d t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t)
    (hit : (a*(2*d-1)+t)%4=0) : gapLevel a ≤ t := by
  unfold gapLevel
  split
  · exact ht
  · have := (even_residue (by omega : a%2=0) hd).mp hit
    split <;> omega

/-- The threshold uses level 1 for odd a, level 2 when a is twice
an odd number, and level 4 when a is divisible by four. -/
theorem gap_start_bound {a d : ℕ} (ha : 4 ≤ a) (hd : a ≤ d) (first : Starts a (a-3) d) :
    d ≤ max a (gapThreshold a)+1 := by
  rcases (gap_starts_iff ha hd).mp first with early|⟨t,ht,_,cross,hit⟩
  · omega
  have least := gapLevel_le (by omega : 1 ≤ d) ht hit
  have lim : gapQ a (gapThreshold a) < gapLevel a :=
    (gapCut_le_iff ha (gapLevel_pos a)).mp le_rfl
  have cut : gapCut a t ≤ gapThreshold a := (gapCut_le_iff ha ht).mpr (lim.trans_le least)
  omega

theorem gap_rank_add_two {a b : ℕ} (ha : 4 ≤ a) (hb : a ≤ b) (high : gapThreshold a ≤ b) :
    rank a (b+2) (a-3)=rank a b (a-3)+a := by
  by_contra bad
  have start : Starts a (a-3) (b+2) := Or.inr (by simpa using bad)
  have := gap_start_bound ha (by omega : a≤b+2) start
  omega

/-- Only the starts are needed to propagate any given width. -/
theorem gap_origin {a : ℕ} (ha : 4 ≤ a) (b : ℕ) (hb : a ≤ b) :
    ∃ d t : ℕ, a ≤ d ∧ d ≤ max a (gapThreshold a)+1 ∧ Starts a (a-3) d ∧
      b=d+2*t ∧ rank a b (a-3)=rank a d (a-3)+a*t := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases start : Starts a (a-3) b
    · exact ⟨b,0,hb,gap_start_bound ha hb start,start,by simp,by simp⟩
    unfold Starts at start
    push Not at start
    obtain ⟨d,t,hd,bound,first,eq,rk⟩ := ih (b-2) (by omega) (by omega)
    refine ⟨d,t+1,hd,bound,first,by omega,?_⟩
    rw [Nat.mul_succ,← Nat.add_assoc,← rk]
    exact start.2

end CriticalTensor.RectTail

/- # Exact starts at gap a−3

As the middle width increases by two, the predicted rank increases
by a or by a−1. The smaller increment picks out the start of a new
run. A separate quotient formula locates all such changes directly.
-/

namespace CriticalTensor.RectTail

/-- The first dimension, middle width and predicted rank at each start. -/
def gapCases : List (ℕ × ℕ × ℕ) := [
  (4,4,8), (4,5,10), (5,5,12), (5,6,15), (5,10,24),
  (6,6,18), (6,7,20), (6,8,23), (7,7,24), (7,8,27),
  (7,27,93), (8,8,31), (8,9,35), (9,9,40), (9,10,44),
  (9,13,57), (9,52,232), (10,10,49), (10,11,54), (10,30,148),
  (10,31,153), (11,11,59), (11,12,65), (11,24,130), (11,85,465),
  (12,12,71), (12,13,77), (12,19,112), (12,20,118), (13,13,83),
  (13,14,90), (13,18,115), (13,35,225), (13,126,816), (14,14,97),
  (14,15,104), (14,16,110), (14,17,117), (14,69,480), (14,70,487),
  (15,15,111), (15,16,118), (15,25,185), (15,50,372), (15,175,1309),
  (16,16,126), (16,17,134), (16,41,325), (16,42,333)
]

theorem gap_distinct_count : gapCases.Nodup ∧ gapCases.length = 49 := by decide +kernel

def gapCases12 : List (ℕ × ℕ × ℕ) := [
  (4,4,8), (4,5,10), (5,5,12), (5,6,15), (5,10,24),
  (6,6,18), (6,7,20), (6,8,23), (7,7,24), (7,8,27),
  (7,27,93), (8,8,31), (8,9,35), (9,9,40), (9,10,44),
  (9,13,57), (9,52,232), (10,10,49), (10,11,54), (10,30,148),
  (10,31,153), (11,11,59), (11,12,65), (11,24,130), (11,85,465),
  (12,12,71), (12,13,77), (12,19,112), (12,20,118)
]

def gapCasesHigh : List (ℕ × ℕ × ℕ) := [
  (13,13,83), (13,14,90), (13,18,115), (13,35,225), (13,126,816),
  (14,14,97), (14,15,104), (14,16,110), (14,17,117), (14,69,480),
  (14,70,487), (15,15,111), (15,16,118), (15,25,185), (15,50,372),
  (15,175,1309), (16,16,126), (16,17,134), (16,41,325), (16,42,333)
]

theorem gap_partition : gapCases=gapCases12 ++ gapCasesHigh := by rfl

def gapRow (a : ℕ) : List (ℕ × ℕ × ℕ) :=
  ((List.range (max a (gapThreshold a)+2)).filter fun b =>
    decide (a ≤ b ∧ Starts a (a-3) b)).map fun b => (a,b,rank a b (a-3))

def gapCensus (lo hi : ℕ) : List (ℕ × ℕ × ℕ) :=
  ((List.range (hi+1)).filter fun a => decide (lo ≤ a)).flatMap gapRow

theorem gapCensus_mem {lo hi : ℕ} (base : 4 ≤ lo) (a b r : ℕ) :
    (a,b,r) ∈ gapCensus lo hi ↔
      lo ≤ a ∧ a ≤ hi ∧ a ≤ b ∧ Starts a (a-3) b ∧ r=rank a b (a-3) := by
  simp only [gapCensus,gapRow,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,
    decide_eq_true_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨u,⟨high,low⟩,d,⟨_,hd,first⟩,rfl,rfl,rfl⟩
    exact ⟨low,by omega,hd,first,rfl⟩
  rintro ⟨low,high,hb,first,rfl⟩
  have bound := gap_start_bound (base.trans low) hb first
  exact ⟨a,⟨by omega,low⟩,b,⟨by omega,hb,first⟩,rfl,rfl,rfl⟩

theorem gap_enumeration : gapCensus 4 16 = gapCases := by decide +kernel
theorem gap_enumeration12 : gapCensus 4 12 = gapCases12 := by decide +kernel
theorem gap_enumerationHigh : gapCensus 13 16 = gapCasesHigh := by decide +kernel

/-- Exactly 49 starts in the full range, with 29 in the initial range. -/
theorem gap_mem_iff (a b r : ℕ) :
    (a,b,r) ∈ gapCases ↔
      4 ≤ a ∧ a ≤ 16 ∧ a ≤ b ∧ Starts a (a-3) b ∧ r=rank a b (a-3) := by
  rw [← gap_enumeration,gapCensus_mem le_rfl]

theorem gap_mem12_iff (a b r : ℕ) :
    (a,b,r) ∈ gapCases12 ↔
      4 ≤ a ∧ a ≤ 12 ∧ a ≤ b ∧ Starts a (a-3) b ∧ r=rank a b (a-3) := by
  rw [← gap_enumeration12,gapCensus_mem le_rfl]

theorem gap_memHigh_iff (a b r : ℕ) :
    (a,b,r) ∈ gapCasesHigh ↔
      13 ≤ a ∧ a ≤ 16 ∧ a ≤ b ∧ Starts a (a-3) b ∧ r=rank a b (a-3) := by
  rw [← gap_enumerationHigh,gapCensus_mem (by decide : 4 ≤ 13)]

end CriticalTensor.RectTail

/- Tangent spans at the initial widths for third dimension b+a−3.
The split trees share equal subproblems. The last theorem covers the
complete arithmetic list of starts. -/

namespace GapSeeds.Trees
open CriticalAugmented

/-- Split the first, second, or third dimension. The explicit argument
k counts extra partials in the split direction. The other two explicit
arguments count ordinary samples in the two children. -/
private theorem X {a d b c m n u v : ℕ} (k r s : ℕ)
    (f : Aug a b c r (k+s) m n) (g : Aug d b c s (k+r) u v) :
    Aug (a+d) b c (r+s) k (m+u) (n+v) := split_first f g

private theorem Y {a d b c m n u v : ℕ} (k r s : ℕ)
    (f : Aug a b c r m (k+s) n) (g : Aug a d c s u (k+r) v) :
    Aug a (b+d) c (r+s) (m+u) k (n+v) := split_second f g

private theorem Z {a d b c m n u v : ℕ} (k r s : ℕ)
    (f : Aug a b c r m n (k+s)) (g : Aug a b d s u v (k+r)) :
    Aug a b (c+d) (r+s) (m+u) (n+v) k := split_third f g

/-- Adjacent transpositions. -/
private theorem U {a b c r x y z : ℕ} (p : Aug a b c r x y z) : Aug b a c r y x z :=
  swap_first_second p

private theorem V {a b c r x y z : ℕ} (p : Aug a b c r x y z) : Aug a c b r x z y :=
  swap_last_two p


/-- A rectangular restriction of one of the two prescribed masks.
The final four indices are side, then the three initial offsets. -/
private def region (e x y z : ℕ) : Masked.Mask := fun i j k =>
  (if e = 1 then Masked.firstMask else Masked.secondMask) (x+i) (y+j) (z+k)

private def M (a b c r l m n e x y z : ℕ) : Prop := Masked.Aug (region e x y z) a b c r l m n

private theorem N {a b c r l m n : ℕ} (e x y z : ℕ) (h : Aug a b c r l m n) :
    M a b c r l m n e x y z := Masked.ordinary h

private theorem I {a d b c m n u v e x y z : ℕ} (k r s : ℕ)
    (f : M a b c r (k+s) m n e x y z) (g : M d b c s (k+r) u v e (x+a) y z) :
    M (a+d) b c (r+s) k (m+u) (n+v) e x y z := by
  refine Masked.split_first (s := region e x y z) f ?_
  delta M region at g
  simpa only [region,Nat.add_assoc] using g

private theorem J {a d b c m n u v e x y z : ℕ} (k r s : ℕ)
    (f : M a b c r m (k+s) n e x y z) (g : M a d c s u (k+r) v e x (y+b) z) :
    M a (b+d) c (r+s) (m+u) k (n+v) e x y z := by
  refine Masked.split_second (s := region e x y z) f ?_
  delta M region at g
  simpa only [region,Nat.add_assoc] using g

private theorem K {a d b c m n u v e x y z : ℕ} (k r s : ℕ)
    (f : M a b c r m n (k+s) e x y z) (g : M a b d s u v (k+r) e x y (z+c)) :
    M a b (c+d) (r+s) (m+u) (n+v) k e x y z := by
  refine Masked.split_third (s := region e x y z) f ?_
  delta M region at g
  simpa only [region,Nat.add_assoc] using g

private theorem P {b c r l m n e x y z : ℕ}
    (h : Fintype.card {p : Fin (b-r-n) × Fin (c-r-m) // region e x y z 0 p.1.val p.2.val = false} ≤ l) :
    M 1 b c r l m n e x y z := Masked.matrix_leaf h

private theorem Q {a c r l m n e x y z : ℕ}
    (h : Fintype.card {p : Fin (a-r-n) × Fin (c-r-l) // region e x y z p.1.val 0 p.2.val = false} ≤ m) :
    M a 1 c r l m n e x y z :=
  Masked.swap_first_second (Masked.matrix_leaf (s := fun i j k => region e x y z j i k) h)

private theorem R {a b r l m n e x y z : ℕ}
    (h : Fintype.card {p : Fin (a-r-m) × Fin (b-r-l) // region e x y z p.1.val p.2.val 0 = false} ≤ n) :
    M a b 1 r l m n e x y z :=
  Masked.swap_last_two (Masked.swap_first_second (Masked.matrix_leaf (s := fun i j k => region e x y z j k i) h))

private theorem combine {a d b c r s : ℕ} (h : 0 < a ∧ 0 < d ∧ 2 ≤ b ∧ 2 ≤ c)
    (f : M a b c r s 0 0 1 0 0 0) (g : M d b c s r 0 0 0 0 0 0) :
    Aug (a+d) b c (r+s+2) 0 0 0 := by
  delta M region at f g
  apply Masked.coupled h
  · simpa using f
  · simpa using g

/-- Each line checks one split or one matrix leaf. A plain Aug node has
dimensions, point count and three partial counts. M adds a rectangular
mask restriction. I, J and K split the three axes of a restricted block. -/

lemma p1 : Aug 1 2 2 1 1 0 1 := matrix_leaf (by decide)
lemma p2 : Aug 1 2 2 0 2 0 1 := matrix_leaf (by decide)
lemma p3 : Aug 2 2 2 1 1 1 1 := X 1 1 0 (V p1) p2
lemma p4 : Aug 1 2 2 1 1 0 0 := matrix_leaf (by decide)
lemma p5 : Aug 2 2 2 1 0 1 1 := Y 1 1 0 (U p4) (U p2)
lemma p6 : Aug 2 2 4 2 1 2 0 := Z 0 1 1 p3 p5
lemma p7 : Aug 2 2 2 0 1 1 2 := Z 2 0 0 (U (V (U p2))) (V (U p2))
lemma p8 : Aug 2 2 4 1 2 3 0 := Z 0 1 0 (V (U p5)) (V p7)
lemma p9 : Aug 2 4 4 3 5 0 0 := Y 0 2 1 (U p6) (U p8)
lemma p10 : Aug 2 2 3 1 1 2 1 := Z 1 0 1 (V (U p2)) p3
lemma p11 : Aug 2 2 3 1 1 1 1 := Z 1 0 1 (V (U p2)) (U p5)
lemma p12 : Aug 2 3 4 2 3 2 0 := Z 0 1 1 (V (U p10)) (V p11)
lemma p13 : Aug 2 2 3 2 1 1 0 := Z 0 1 1 (V (U p4)) p3
lemma p14 : Aug 2 3 4 3 2 1 0 := Z 0 1 2 (V p10) (V p13)
lemma p15 : Aug 3 4 4 5 3 0 0 := Y 0 2 3 (U p12) (U p14)
lemma p16 : Aug 4 4 5 8 0 0 0 := Z 0 3 5 (V (U p9)) (V (U p15))
lemma p17 : Aug 1 2 3 1 2 0 0 := matrix_leaf (by decide)
lemma p18 : Aug 2 3 3 2 1 1 1 := Y 1 1 1 (U p17) p10
lemma p19 : Aug 1 2 3 0 2 1 1 := matrix_leaf (by decide)
lemma p20 : Aug 2 3 3 1 2 1 2 := Y 1 0 1 (U p19) p11
lemma p21 : Aug 3 3 4 3 2 3 0 := Z 0 2 1 (V (U p18)) (V (U p20))
lemma p22 : Aug 3 4 5 5 5 0 0 := Z 0 2 3 (V (U p12)) (V (U p21))
lemma p23 : Aug 4 5 6 10 0 0 0 := Z 0 5 5 (V (U p22)) (V (U p22))
lemma p24 : Aug 2 3 5 2 3 3 0 := Z 0 1 1 (V p11) (V p20)
lemma p25 : Aug 1 2 3 0 0 0 2 := matrix_leaf (by decide)
lemma p26 : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
lemma p27 : Aug 2 2 2 0 0 2 2 := X 0 0 0 p26 (V p26)
lemma p28 : Aug 2 2 3 0 0 3 2 := Z 2 0 0 (V (U p2)) p27
lemma p29 : Aug 2 3 3 0 3 0 4 := Y 0 0 0 (U p25) (U p28)
lemma p30 : Aug 1 3 3 0 3 0 2 := matrix_leaf (by decide)
lemma p31 : Aug 2 2 3 2 0 1 0 := Z 0 1 1 (V (U p4)) p5
lemma p32 : Aug 2 3 3 3 0 0 0 := Y 0 1 2 (U p17) p31
lemma p33 : Aug 3 3 3 3 0 0 2 := X 0 0 3 p30 p32
lemma p34 : Aug 3 3 5 3 2 4 0 := Z 0 0 3 (V (U p29)) (U (V p33))
lemma p35 : Aug 3 5 5 5 7 0 0 := Y 0 2 3 (U p24) (U p34)
lemma p36 : Aug 2 2 4 1 2 2 1 := Z 1 1 0 p3 p7
lemma p37 : Aug 2 2 3 1 0 2 1 := Z 1 0 1 (V (U p2)) p5
lemma p38 : Aug 1 2 2 0 1 1 1 := matrix_leaf (by decide)
lemma p39 : Aug 2 2 3 1 2 2 0 := Z 0 0 1 (V (U p38)) (V (U p5))
lemma p40 : Aug 2 3 4 2 2 1 1 := Z 1 1 1 (V p37) (V p39)
lemma p41 : Aug 2 4 5 3 4 2 0 := Z 0 1 2 (V p36) (V p40)
lemma p42 : Aug 1 2 3 0 2 2 0 := matrix_leaf (by decide)
lemma p43 : Aug 2 3 3 1 3 1 1 := Y 1 0 1 (U p42) p11
lemma p44 : Aug 3 3 4 2 2 2 2 := Z 2 1 1 (V (U p43)) (V (U p43))
lemma p45 : Aug 3 4 5 4 3 3 0 := Z 0 2 2 (V (U p40)) (V p44)
lemma p46 : Aug 4 5 5 7 5 0 0 := Y 0 3 4 (U p41) (U p45)
lemma p47 : Aug 5 5 7 12 0 0 0 := Z 0 5 7 (V (U p35)) (V (U p46))
lemma p48 : Aug 1 2 2 1 1 1 1 := matrix_leaf (by decide)
lemma p49 : Aug 2 2 2 1 1 1 2 := X 1 1 0 p48 p2
lemma p50 : Aug 2 2 3 1 1 3 1 := Z 1 0 1 (V (U p2)) (V p49)
lemma p51 : Aug 2 3 4 2 2 2 2 := Z 2 1 1 (V p50) (V p50)
lemma p52 : Aug 3 4 5 4 4 4 0 := Z 0 2 2 (V (U p51)) (V p44)
lemma p53 : Aug 2 3 4 2 2 2 1 := Z 1 1 1 (V p10) (V p10)
lemma p54 : Aug 3 4 5 4 4 3 0 := Z 0 2 2 (V (U p53)) (V p44)
lemma p55 : Aug 4 5 6 8 7 0 0 := Z 0 4 4 (V (U p52)) (V (U p54))
lemma p56 : Aug 2 2 3 0 2 3 1 := Z 1 0 0 (V (U p38)) (V p7)
lemma p57 : Aug 2 3 4 1 2 2 2 := Z 2 1 0 (V p37) (V p56)
lemma p58 : Aug 1 2 3 0 1 3 0 := matrix_leaf (by decide)
lemma p59 : Aug 2 2 3 0 1 2 2 := Z 2 0 0 (V (U p2)) p7
lemma p60 : Aug 2 3 3 0 5 1 2 := Y 1 0 0 (U p58) (U p59)
lemma p61 : Aug 2 3 3 2 3 0 0 := Y 0 0 2 (U p42) (U p31)
lemma p62 : Aug 3 3 4 2 1 2 3 := Z 3 0 2 (V (U p60)) (V (U p61))
lemma p63 : Aug 3 4 5 3 4 5 0 := Z 0 1 2 (V (U p57)) (V (U p62))
lemma p64 : Aug 4 5 6 7 8 0 0 := Z 0 4 3 (V (U p45)) (V (U p63))
lemma p65 : Aug 5 6 8 15 0 0 0 := Z 0 8 7 (V (U p55)) (V (U p64))
lemma p66 : Aug 1 2 3 0 3 0 1 := matrix_leaf (by decide)
lemma p67 : Aug 2 2 3 0 3 3 0 := two_two_three
lemma p68 : Aug 2 3 3 0 3 1 3 := Z 3 0 0 (V (U p66)) (V p67)
lemma p69 : Aug 2 3 5 0 3 3 3 := Z 3 0 0 (V p28) p68
lemma p70 : Aug 3 3 5 3 0 6 0 := Z 0 0 3 (V (U p29)) (V p33)
lemma p71 : Aug 3 5 5 3 9 0 3 := Y 0 0 3 (U p69) (U p70)
lemma p72 : Aug 5 5 6 6 0 6 6 := Z 6 3 3 (V (U p71)) (V (U p71))
lemma p73 : Aug 5 6 10 12 0 12 0 := Z 0 6 6 (V p72) (V p72)
lemma p74 : Aug 5 10 12 24 0 0 0 := Z 0 12 12 (V p73) (V p73)
lemma p75 : Aug 2 3 3 1 4 1 1 := Y 1 0 1 (U p42) (U p10)
lemma p76 : Aug 3 3 4 2 2 2 3 := Z 3 1 1 (V (U p75)) (V (U p75))
lemma p77 : Aug 3 4 6 4 4 5 0 := Z 0 2 2 (V p76) (V p44)
lemma p78 : Aug 4 6 6 8 10 0 0 := Y 0 4 4 (U p77) (U p77)
lemma p79 : Aug 1 3 3 1 2 0 1 := matrix_leaf (by decide)
lemma p80 : Aug 3 3 3 2 1 1 3 := X 1 1 1 p79 p20
lemma p81 : Aug 3 3 5 3 2 2 2 := Z 2 1 2 (V (U p75)) p80
lemma p82 : Aug 3 3 3 1 2 2 3 := X 2 0 1 p30 (V p20)
lemma p83 : Aug 3 3 5 2 3 3 2 := Z 2 1 1 (V (U p43)) p82
lemma p84 : Aug 3 5 6 5 5 4 0 := Z 0 3 2 (V p81) (V p83)
lemma p85 : Aug 5 6 6 10 8 0 0 := Y 0 5 5 (U p84) (U p84)
lemma p86 : Aug 6 6 9 18 0 0 0 := Z 0 8 10 (V (U p78)) (V (U p85))
lemma p87 : Aug 3 3 3 0 1 3 5 := Y 3 0 0 (U p30) (U p68)
lemma p88 : Aug 3 3 5 2 1 3 3 := Z 3 2 0 (V (U p61)) p87
lemma p89 : Aug 3 5 6 5 5 3 0 := Z 0 2 3 (V p88) (V (U p34))
lemma p90 : Aug 2 2 3 0 2 4 0 := Z 0 0 0 (V (U p26)) (V (U p27))
lemma p91 : Aug 2 3 4 2 5 0 0 := Z 0 0 2 (V (U p90)) (V (U p31))
lemma p92 : Aug 1 3 4 0 3 3 0 := matrix_leaf (by decide)
lemma p93 : Aug 2 3 4 1 2 3 1 := Z 1 1 0 (V p11) (V p59)
lemma p94 : Aug 3 3 4 1 2 6 1 := X 2 0 1 p92 p93
lemma p95 : Aug 3 4 5 3 2 1 4 := Z 4 2 1 (V (U p91)) (V p94)
lemma p96 : Aug 2 3 4 0 5 2 2 := Z 2 0 0 (V (U p90)) (V p59)
lemma p97 : Aug 2 3 3 1 3 0 2 := Z 2 1 0 (V (U p17)) (V p67)
lemma p98 : Aug 3 3 4 2 1 3 2 := Z 2 1 1 (V (U p43)) (V (U p97))
lemma p99 : Aug 3 4 5 2 3 4 3 := Z 3 0 2 (V (U p96)) (V p98)
lemma p100 : Aug 4 5 6 5 5 7 0 := Z 0 3 2 (V (U p95)) (V (U p99))
lemma p101 : Aug 5 6 7 10 10 0 0 := Z 0 5 5 (V (U p89)) (V (U p100))
lemma p102 : Aug 6 7 10 20 0 0 0 := Z 0 10 10 (V (U p101)) (V (U p101))
lemma p103 : M 2 1 2 0 0 1 0 1 0 0 0 := Q (by decide)
lemma p104 : M 2 1 2 0 0 1 0 1 0 1 0 := Q (by decide)
lemma p105 : M 2 2 2 0 0 1 0 1 0 0 0 := J 1 0 0 p103 p104
lemma p106 : M 3 2 1 0 0 0 3 1 2 0 0 := R (by decide)
lemma p107 : M 3 2 1 0 0 0 3 1 2 0 1 := R (by decide)
lemma p108 : M 3 2 2 0 0 0 3 1 2 0 0 := K 3 0 0 p106 p107
lemma p109 : M 5 2 2 0 0 1 3 1 0 0 0 := I 0 0 0 p105 p108
lemma p110 : M 1 2 2 0 1 0 0 1 0 0 2 := P (by decide)
lemma p111 : M 5 2 2 1 0 3 2 1 0 0 2 := I 0 0 1 p110 (N 1 1 0 2 (U (V (U p8))))
lemma p112 : M 5 2 4 1 0 4 2 1 0 0 0 := K 2 0 1 p109 p111
lemma p113 : M 1 4 4 0 8 0 0 1 0 2 0 := P (by decide)
lemma p114 : Aug 2 2 4 1 1 2 1 := Z 1 1 0 (U p5) p27
lemma p115 : Aug 2 2 4 0 2 2 2 := Z 2 0 0 p7 p7
lemma p116 : Aug 2 4 4 1 4 1 3 := Y 1 1 0 (U p114) p115
lemma p117 : Aug 2 2 2 2 0 0 0 := X 0 1 1 p4 p4
lemma p118 : Aug 2 2 4 2 1 1 0 := Z 0 0 2 p7 p117
lemma p119 : Aug 2 4 4 3 2 0 1 := Y 0 1 2 p114 p118
lemma p120 : Aug 4 4 4 4 1 1 4 := X 1 1 3 p116 p119
lemma p121 : M 5 4 4 4 4 1 1 1 0 2 0 := I 4 0 4 p113 (N 1 1 2 0 (U (V p120)))
lemma p122 : M 5 6 4 5 4 0 3 1 0 0 0 := J 0 1 4 p112 p121
lemma p123 : M 2 1 4 0 2 2 0 1 5 0 0 := Q (by decide)
lemma p124 : M 1 2 4 0 3 0 1 1 5 1 0 := P (by decide)
lemma p125 : M 1 2 4 0 3 2 0 1 6 1 0 := P (by decide)
lemma p126 : M 2 2 4 0 3 2 1 1 5 1 0 := I 3 0 0 p124 p125
lemma p127 : M 2 3 4 0 5 2 1 1 5 0 0 := J 2 0 0 p123 p126
lemma p128 : M 2 1 2 0 1 0 0 1 7 0 0 := Q (by decide)
lemma p129 : M 1 2 2 0 1 0 1 1 7 1 0 := P (by decide)
lemma p130 : M 1 2 2 0 1 0 1 1 8 1 0 := P (by decide)
lemma p131 : M 2 2 2 0 1 0 2 1 7 1 0 := I 1 0 0 p129 p130
lemma p132 : M 2 3 2 0 2 0 2 1 7 0 0 := J 0 0 0 p128 p131
lemma p133 : M 2 3 4 2 3 0 0 1 7 0 0 := K 0 0 2 p132 (N 1 7 0 2 (V (U p31)))
lemma p134 : M 4 3 4 2 3 2 1 1 5 0 0 := I 3 0 2 p127 p133
lemma p135 : Aug 2 3 4 1 3 1 2 := Z 2 1 0 (V p37) (V p67)
lemma p136 : Aug 3 4 4 2 2 2 4 := Y 2 1 1 (U p135) (U p135)
lemma p137 : M 4 6 4 4 5 0 5 1 5 0 0 := J 0 2 2 p134 (N 1 5 3 0 (U p136))
lemma p138 : M 9 6 4 9 0 0 8 1 0 0 0 := I 0 5 4 p122 p137
lemma p139 : M 1 4 2 0 4 0 0 1 0 0 4 := P (by decide)
lemma p140 : Aug 1 2 4 0 4 0 1 := matrix_leaf (by decide)
lemma p141 : M 2 4 2 0 4 1 0 1 0 0 4 := I 4 0 0 p139 (N 1 1 0 4 (V p140))
lemma p142 : M 1 4 2 0 4 0 0 1 0 0 6 := P (by decide)
lemma p143 : M 2 4 2 0 4 1 0 1 0 0 6 := I 4 0 0 p142 (N 1 1 0 6 (V p140))
lemma p144 : M 2 4 4 0 8 2 0 1 0 0 4 := K 0 0 0 p141 p143
lemma p145 : Aug 2 2 4 0 2 4 1 := Z 1 0 0 (V p7) (V p7)
lemma p146 : Aug 2 2 4 2 0 2 0 := Z 0 1 1 p5 p5
lemma p147 : Aug 2 4 4 2 6 0 1 := Y 0 0 2 (U p145) (U p146)
lemma p148 : M 4 4 4 2 6 2 1 1 0 0 4 := I 6 0 2 p144 (N 1 2 0 4 p147)
lemma p149 : Aug 2 4 4 2 2 1 2 := Y 1 1 1 p114 p114
lemma p150 : M 4 6 4 4 8 0 2 1 0 0 4 := J 0 2 2 p148 (N 1 0 4 4 (U (V p149)))
lemma p151 : Aug 2 3 4 0 6 0 3 := Z 3 0 0 (V p67) (V p67)
lemma p152 : Aug 1 3 4 0 6 2 0 := matrix_leaf (by decide)
lemma p153 : Aug 2 3 4 1 5 1 1 := Z 1 1 0 (V p11) (V (U p90))
lemma p154 : Aug 3 3 4 1 3 5 1 := Y 5 0 1 (U p152) (U p153)
lemma p155 : Aug 3 4 5 1 3 4 5 := Z 5 0 1 (V (U p151)) (V p154)
lemma p156 : Aug 3 3 4 3 1 3 0 := Z 0 0 3 (V (U p68)) (V (U p32))
lemma p157 : Aug 3 4 5 3 1 3 3 := Z 3 0 3 (V (U p151)) (V p156)
lemma p158 : Aug 4 5 6 4 7 8 0 := Z 0 1 3 (V (U p155)) (V (U p157))
lemma p159 : M 9 6 4 8 4 0 9 1 0 0 4 := I 4 4 4 p150 (N 1 4 0 4 (V (U p158)))
lemma p160 : M 9 6 8 17 4 0 0 1 0 0 0 := K 0 9 8 p138 p159
lemma p161 : M 2 2 1 0 0 0 1 0 0 0 0 := R (by decide)
lemma p162 : M 2 2 1 0 0 0 1 0 0 0 1 := R (by decide)
lemma p163 : M 2 2 2 0 0 0 1 0 0 0 0 := K 1 0 0 p161 p162
lemma p164 : M 2 3 2 0 2 0 1 0 0 0 0 := J 0 0 0 p163 (N 0 0 2 0 (U (V p26)))
lemma p165 : M 2 3 4 1 4 1 0 0 0 0 0 := K 0 0 1 p164 (N 0 0 0 2 (V (U p37)))
lemma p166 : M 2 6 4 2 7 0 2 0 0 0 0 := J 0 1 1 p165 (N 0 0 3 0 p135)
lemma p167 : Aug 2 4 6 2 10 2 0 := Z 0 1 1 (V p153) (V p153)
lemma p168 : M 2 6 8 4 17 0 0 0 0 0 0 := K 0 2 2 p166 (N 0 0 0 4 (V p167))
lemma p169 : Aug 6 8 11 23 0 0 0 := (V (U (combine (by decide) p160 p168)))
lemma p170 : Aug 3 3 4 2 2 4 1 := Z 1 1 1 (V (U p20)) (V (U p20))
lemma p171 : Aug 3 4 5 3 3 2 3 := Z 3 1 2 (V (U p153)) (V p170)
lemma p172 : Aug 3 5 7 5 6 5 0 := Z 0 2 3 (V p83) (V p171)
lemma p173 : Aug 2 2 4 1 1 3 1 := Z 1 1 0 p3 p27
lemma p174 : Aug 2 4 4 1 7 1 2 := Y 1 1 0 (U p173) (U p145)
lemma p175 : Aug 3 4 4 2 6 1 2 := Y 1 1 1 (U p93) (U p93)
lemma p176 : Aug 4 4 5 3 3 3 5 := Z 5 1 2 (V (U p174)) (U (V (U p175)))
lemma p177 : Aug 4 5 7 6 5 8 0 := Z 0 3 3 (V (U p171)) (V p176)
lemma p178 : Aug 5 7 7 11 13 0 0 := Y 0 5 6 (U p172) (U p177)
lemma p179 : Aug 3 3 3 1 1 2 4 := Y 2 0 1 (U p30) (U p20)
lemma p180 : Aug 3 3 6 3 2 3 2 := Z 2 2 1 p80 p179
lemma p181 : Aug 2 3 3 0 3 2 2 := Y 2 0 0 (U p42) p59
lemma p182 : Aug 3 3 4 3 2 2 0 := Z 0 3 0 (V (U p32)) (V (U p181))
lemma p183 : Aug 3 3 4 0 3 5 3 := Z 3 0 0 (V (U p181)) (V (U p68))
lemma p184 : Aug 3 4 6 3 5 3 2 := Z 2 3 0 (V p182) (V p183)
lemma p185 : Aug 3 6 7 6 7 4 0 := Z 0 3 3 (V p180) (V p184)
lemma p186 : Aug 2 3 3 1 3 1 2 := Y 1 0 1 (U p19) (U p10)
lemma p187 : Aug 3 3 4 2 1 4 2 := Z 2 1 1 (V (U p186)) (V (U p97))
lemma p188 : Aug 3 4 6 3 4 3 3 := Z 3 2 1 (V p187) (V p154)
lemma p189 : Aug 4 4 6 4 3 3 4 := Z 4 2 2 (U (V (U p175))) (V (U p175))
lemma p190 : Aug 4 6 7 7 6 7 0 := Z 0 3 4 (V (U p188)) (V p189)
lemma p191 : Aug 6 7 7 13 11 0 0 := Y 0 6 7 (U p185) (U p190)
lemma p192 : Aug 7 7 11 24 0 0 0 := Z 0 11 13 (V (U p178)) (V (U p191))
lemma p193 : Aug 2 3 4 0 3 2 3 := Z 3 0 0 (V p67) (V p28)
lemma p194 : Aug 3 4 4 1 4 2 5 := Y 2 1 0 (U p57) (U p193)
lemma p195 : Aug 4 4 4 4 1 2 3 := X 1 1 3 p116 (V p119)
lemma p196 : Aug 4 4 7 5 4 8 0 := Z 0 1 4 (V (U p194)) (V (U p195))
lemma p197 : Aug 2 4 4 0 4 2 4 := Y 2 0 0 p115 p115
lemma p198 : Aug 4 4 4 2 2 3 6 := X 2 0 2 p197 p149
lemma p199 : Aug 4 4 7 4 5 10 0 := Z 0 2 2 (V (U p136)) (V (U p198))
lemma p200 : Aug 4 7 8 9 18 0 0 := Z 0 5 4 (V (U p196)) (V (U p199))
lemma p201 : Aug 4 7 8 8 10 0 6 := Z 6 4 4 (V p199) (V p199)
lemma p202 : Aug 4 7 8 10 8 0 3 := Z 3 5 5 (V p196) (V p196)
lemma p203 : Aug 7 8 8 18 0 0 9 := Y 0 8 10 (U p201) (U p202)
lemma p204 : Aug 7 8 12 27 0 0 0 := Z 0 9 18 (V (U p200)) p203
lemma p205 : Aug 3 3 6 0 2 6 5 := Z 5 0 0 p87 p87
lemma p206 : Aug 3 3 4 2 0 4 2 := Z 2 1 1 (V (U p97)) (V (U p97))
lemma p207 : Aug 3 4 6 3 3 3 3 := Z 3 2 1 (V p206) (V p154)
lemma p208 : Aug 3 6 7 3 5 8 3 := Z 3 0 3 (V p205) (V p207)
lemma p209 : Aug 2 3 4 0 4 4 1 := Z 1 0 0 (V (U p59)) (V (U p59))
lemma p210 : Aug 1 4 4 1 9 0 0 := matrix_leaf (by decide)
lemma p211 : Aug 1 2 4 0 0 4 0 := matrix_leaf (by decide)
lemma p212 : Aug 2 4 4 0 10 0 3 := Y 0 0 0 (U p211) p151
lemma p213 : Aug 3 4 4 1 9 0 3 := X 9 1 0 p210 p212
lemma p214 : Aug 3 4 6 1 13 1 3 := Z 3 0 1 (V (U p209)) p213
lemma p215 : Aug 1 2 4 0 2 3 0 := matrix_leaf (by decide)
lemma p216 : Aug 2 3 4 0 7 2 1 := Y 2 0 0 (U p215) (U p145)
lemma p217 : Aug 3 4 4 2 2 1 5 := Z 5 0 2 (V (U p216)) (V (U p91))
lemma p218 : Aug 4 4 6 4 2 10 0 := Z 0 2 2 (V (U p217)) (V (U p217))
lemma p219 : Aug 4 6 7 5 3 3 9 := Z 9 1 4 (V (U p214)) (V p218)
lemma p220 : Aug 6 7 7 8 11 0 12 := Y 0 3 5 (U p208) (U p219)
lemma p221 : Aug 1 3 3 0 6 0 1 := matrix_leaf (by decide)
lemma p222 : Aug 2 3 3 0 6 1 1 := X 6 0 0 (V p221) p221
lemma p223 : Aug 3 3 3 0 1 2 6 := Z 6 0 0 (V (U p221)) (V (U p222))
lemma p224 : Aug 1 2 3 0 0 3 0 := matrix_leaf (by decide)
lemma p225 : Aug 2 3 3 0 6 0 2 := Y 0 0 0 (U p224) (U p28)
lemma p226 : Aug 3 3 4 0 1 3 6 := Z 6 0 0 (V (U p222)) (V (U p225))
lemma p227 : Aug 3 3 7 0 2 5 6 := Z 6 0 0 p223 p226
lemma p228 : Aug 3 3 4 0 1 7 3 := Z 3 0 0 (V (U p68)) (V (U p29))
lemma p229 : Aug 3 4 4 0 4 2 7 := Z 7 0 0 (V (U p216)) (V (U p216))
lemma p230 : Aug 3 4 7 0 5 5 7 := Z 7 0 0 (V p228) p229
lemma p231 : Aug 3 7 7 0 7 5 13 := Y 5 0 0 p227 p230
lemma p232 : Aug 2 3 3 0 0 3 3 := Y 3 0 0 (U p66) p28
lemma p233 : Aug 3 3 4 0 6 6 0 := Z 0 0 0 (V (U p232)) (V (U p232))
lemma p234 : Aug 2 3 4 3 0 1 0 := Z 0 1 2 (V p37) (V p31)
lemma p235 : Aug 3 4 4 3 3 0 3 := Y 0 3 0 (U p234) (U p193)
lemma p236 : Aug 3 4 7 3 9 0 3 := Z 3 0 3 (V p233) p235
lemma p237 : Aug 2 3 4 0 2 4 2 := Z 2 0 0 (V p59) (V p59)
lemma p238 : Aug 2 3 4 2 0 2 1 := Z 1 1 1 (V p37) (V p37)
lemma p239 : Aug 3 4 4 2 6 0 3 := Y 0 0 2 (U p237) (U p238)
lemma p240 : Aug 2 2 4 0 1 3 2 := Z 2 0 0 p7 p27
lemma p241 : Aug 2 4 4 0 2 3 4 := Y 3 0 0 p240 p240
lemma p242 : Aug 2 2 4 1 0 3 1 := Z 1 1 0 p5 p27
lemma p243 : Aug 2 4 4 2 0 2 2 := Y 2 1 1 p242 p242
lemma p244 : Aug 4 4 4 2 0 5 6 := X 0 0 2 p241 p243
lemma p245 : Aug 4 4 7 4 0 8 4 := Z 4 2 2 (V (U p239)) p244
lemma p246 : Aug 4 7 7 7 0 5 7 := Y 5 3 4 (U p236) p245
lemma p247 : Aug 7 7 7 7 0 12 18 := X 0 0 7 p231 (V p246)
lemma p248 : Aug 7 7 13 15 0 30 4 := Z 4 8 7 (V (U p220)) (V p247)
lemma p249 : Aug 3 4 7 1 12 9 0 := Z 0 0 1 (V (U p226)) (V p213)
lemma p250 : Aug 3 7 8 2 24 0 8 := Z 8 1 1 (V p249) (V p249)
lemma p251 : Aug 2 2 4 0 0 4 2 := Z 2 0 0 p27 p27
lemma p252 : Aug 2 3 4 1 0 3 2 := Z 2 1 0 (V p37) (V p28)
lemma p253 : Aug 2 4 5 1 0 4 3 := Z 3 0 1 (V p251) (V p252)
lemma p254 : Aug 2 4 10 2 0 8 2 := Z 2 1 1 p253 p253
lemma p255 : Aug 2 4 5 0 10 5 0 := Z 0 0 0 (V (U p251)) (V p151)
lemma p256 : Aug 2 2 5 0 5 5 0 := Z 0 0 0 (V (U p27)) p67
lemma p257 : Aug 2 5 6 0 15 0 5 := Z 5 0 0 (V p256) (V p255)
lemma p258 : Aug 2 5 10 0 25 0 5 := Z 5 0 0 (V p255) p257
lemma p259 : Aug 2 2 5 0 0 5 2 := Z 2 0 0 p27 p28
lemma p260 : Aug 2 3 5 0 10 0 2 := Z 2 0 0 (V (U p90)) p225
lemma p261 : Aug 2 5 5 0 15 0 4 := Y 0 0 0 (U p259) p260
lemma p262 : Aug 2 2 5 0 2 3 2 := Z 2 0 0 p7 p59
lemma p263 : Aug 2 3 5 0 7 2 2 := Z 2 0 0 (V (U p90)) p181
lemma p264 : Aug 2 5 5 0 10 2 4 := Y 2 0 0 (U p262) p263
lemma p265 : Aug 2 5 10 0 25 2 4 := Z 4 0 0 p261 p264
lemma p266 : Aug 4 5 10 0 25 2 9 := X 25 0 0 p258 p265
lemma p267 : Aug 4 7 10 2 33 0 11 := Y 0 2 0 (U p254) p266
lemma p268 : Aug 7 8 10 4 0 31 22 := Y 31 2 2 (U p267) (U p267)
lemma p269 : Aug 7 8 13 6 0 39 20 := Z 20 2 4 (V (U p250)) p268
lemma p270 : Aug 7 13 15 21 0 24 24 := Z 24 15 6 (V p248) (V p269)
lemma p271 : Aug 1 3 3 0 0 0 3 := matrix_leaf (by decide)
lemma p272 : Aug 3 3 3 0 0 3 6 := X 0 0 0 p271 p232
lemma p273 : Aug 3 3 7 0 1 6 6 := Z 6 0 0 p272 p226
lemma p274 : Aug 3 3 4 0 2 6 3 := Z 3 0 0 (V (U p68)) (V (U p68))
lemma p275 : Aug 3 4 4 0 4 3 6 := Y 3 0 0 (U p193) (U p193)
lemma p276 : Aug 3 4 7 0 6 6 6 := Z 6 0 0 (V p274) p275
lemma p277 : Aug 3 7 7 0 7 6 12 := Y 6 0 0 p273 p276
lemma p278 : Aug 7 7 7 7 0 13 17 := X 0 0 7 p277 (V p246)
lemma p279 : Aug 7 7 14 14 0 34 6 := Z 6 7 7 (V p278) (V p278)
lemma p280 : Aug 2 3 5 1 6 0 2 := Z 2 0 1 (V p67) p97
lemma p281 : Aug 3 4 5 1 2 6 4 := Y 6 1 0 (U p280) (U p263)
lemma p282 : Aug 2 4 4 0 8 0 4 := Y 0 0 0 (U p251) (U p251)
lemma p283 : Aug 4 4 5 2 1 6 6 := Z 6 0 2 (V (U p282)) (V (U p175))
lemma p284 : Aug 4 5 7 3 12 10 0 := Z 0 1 2 (V (U p281)) (V (U p283))
lemma p285 : Aug 4 7 8 4 21 0 9 := Z 9 1 3 (V (U p249)) (V p284)
lemma p286 : Aug 2 3 4 0 4 0 4 := Z 4 0 0 (V p90) (V p90)
lemma p287 : Aug 3 3 4 0 0 4 6 := Z 6 0 0 (V (U p225)) (V (U p225))
lemma p288 : Aug 3 4 5 0 0 10 4 := Z 4 0 0 (V (U p286)) (V p287)
lemma p289 : Aug 2 3 4 0 0 4 3 := Z 3 0 0 (V p28) (V p28)
lemma p290 : Aug 3 4 4 0 8 0 6 := Y 0 0 0 (U p289) (U p289)
lemma p291 : Aug 4 4 5 0 0 10 8 := Z 8 0 0 (V (U p282)) (V (U p290))
lemma p292 : Aug 4 5 7 0 20 12 0 := Z 0 0 0 (V (U p288)) (V (U p291))
lemma p293 : Aug 1 3 3 1 4 0 0 := matrix_leaf (by decide)
lemma p294 : Aug 3 3 4 1 1 3 4 := Z 4 1 0 (V (U p293)) p87
lemma p295 : Aug 3 4 5 2 2 6 2 := Z 2 1 1 (V (U p135)) (V p294)
lemma p296 : Aug 2 2 4 0 3 3 1 := Z 1 0 0 (U (V p7)) (V p7)
lemma p297 : Aug 2 2 4 0 3 5 0 := Z 0 0 0 (V (U p26)) p67
lemma p298 : Aug 2 4 4 0 8 1 3 := Z 3 0 0 (V p296) (V (U p297))
lemma p299 : Aug 4 4 5 2 2 5 6 := Z 6 0 2 (V (U p298)) (V (U p175))
lemma p300 : Aug 4 5 7 4 11 8 0 := Z 0 2 2 (V (U p295)) (V (U p299))
lemma p301 : Aug 4 7 10 4 31 0 8 := Z 8 0 4 (V p292) (V p300)
lemma p302 : Aug 7 8 10 6 0 29 19 := Y 29 2 4 (U p267) (U p301)
lemma p303 : Aug 7 8 14 10 0 38 15 := Z 15 4 6 (V (U p285)) p302
lemma p304 : Aug 7 14 15 24 0 21 24 := Z 24 14 10 (V p279) (V p303)
lemma p305 : Aug 7 15 27 45 0 48 0 := Z 0 21 24 (V p270) (V p304)
lemma p306 : Aug 3 4 6 0 0 12 4 := Z 4 0 0 (V p287) (V p287)
lemma p307 : Aug 4 4 6 0 0 12 8 := Z 8 0 0 (V (U p290)) (V (U p290))
lemma p308 : Aug 4 6 7 0 24 12 0 := Z 0 0 0 (V (U p306)) (V (U p307))
lemma p309 : Aug 6 7 8 0 24 0 24 := Z 24 0 0 (V (U p308)) (V (U p308))
lemma p310 : Aug 3 4 4 1 1 3 6 := Y 3 1 0 (U p135) (U p286)
lemma p311 : Aug 3 4 7 2 2 10 2 := Z 2 1 1 (V p294) (V p310)
lemma p312 : Aug 1 4 4 0 8 0 2 := matrix_leaf (by decide)
lemma p313 : Aug 3 4 4 0 8 1 5 := X 8 0 0 p312 p298
lemma p314 : Aug 2 4 4 1 2 2 3 := Y 2 1 0 p114 p240
lemma p315 : Aug 4 4 4 2 1 4 6 := X 1 1 1 p314 p314
lemma p316 : Aug 4 4 7 2 2 9 6 := Z 6 0 2 (V (U p313)) p315
lemma p317 : Aug 4 7 7 4 19 0 8 := Y 0 2 2 (U p311) (U p316)
lemma p318 : Aug 7 7 8 8 0 16 15 := Z 15 4 4 (V (U p317)) (V (U p317))
lemma p319 : Aug 7 8 13 8 0 39 16 := Z 16 0 8 (V (U p309)) (V p318)
lemma p320 : Aug 7 13 16 16 0 32 31 := Z 31 8 8 (V p319) (V p319)
lemma p321 : Aug 7 8 14 16 0 30 8 := Z 8 8 8 (V p318) (V p318)
lemma p322 : Aug 7 14 16 32 0 16 14 := Z 14 16 16 (V p321) (V p321)
lemma p323 : Aug 7 16 27 48 0 45 0 := Z 0 16 32 (V p320) (V p322)
lemma p324 : Aug 7 27 31 93 0 0 0 := Z 0 45 48 (V p305) (V p323)
lemma p325 : Aug 4 4 5 3 2 4 5 := Z 5 1 2 (V (U p174)) (V (U p175))
lemma p326 : Aug 2 2 2 0 0 0 4 := X 0 0 0 p26 p26
lemma p327 : Aug 2 2 4 0 2 6 0 := Z 0 0 0 (V p326) (V (U p27))
lemma p328 : Aug 2 4 4 1 8 1 1 := Y 1 1 0 (U p114) (U p327)
lemma p329 : Aug 1 2 3 0 1 0 2 := matrix_leaf (by decide)
lemma p330 : Aug 2 3 4 0 3 5 1 := Z 1 0 0 (V (U p329)) (V p68)
lemma p331 : Aug 3 4 4 1 8 2 2 := Y 2 1 0 (U p93) (U p330)
lemma p332 : Aug 4 4 5 2 3 3 7 := Z 7 1 1 (V (U p328)) (V (U p331))
lemma p333 : Aug 4 5 8 5 7 12 0 := Z 0 3 2 (V (U p325)) (V p332)
lemma p334 : Aug 2 4 4 2 4 1 1 := Y 1 1 1 p114 (U p8)
lemma p335 : Aug 2 3 4 2 2 2 0 := Z 0 1 1 (V p11) (V p11)
lemma p336 : Aug 3 4 4 3 3 1 2 := Y 1 2 1 (U p335) (U p135)
lemma p337 : Aug 4 4 5 5 2 3 1 := Z 1 2 3 (V (U p334)) (V (U p336))
lemma p338 : Aug 4 5 8 7 5 7 0 := Z 0 5 2 (V (U p337)) (V p299)
lemma p339 : Aug 5 8 8 12 19 0 0 := Y 0 5 7 (U p333) (U p338)
lemma p340 : Aug 2 4 4 1 4 2 2 := Y 2 1 0 p114 p296
lemma p341 : Aug 4 4 4 2 3 3 5 := X 3 1 1 p340 p116
lemma p342 : Aug 4 4 8 4 6 6 3 := Z 3 2 2 p341 p341
lemma p343 : Aug 4 4 8 6 3 4 2 := Z 2 2 4 p198 p120
lemma p344 : Aug 4 8 8 10 9 0 5 := Y 0 4 6 p342 p343
lemma p345 : Aug 2 2 4 0 0 0 4 := Z 4 0 0 p326 p326
lemma p346 : Aug 2 4 4 0 4 0 6 := Y 0 0 0 p345 (U p251)
lemma p347 : Aug 4 4 4 2 2 2 7 := X 2 0 2 p346 (V p149)
lemma p348 : Aug 1 2 4 0 2 0 2 := matrix_leaf (by decide)
lemma p349 : Aug 2 4 4 1 3 1 4 := Y 1 0 1 (U p348) p135
lemma p350 : Aug 4 4 4 3 1 2 6 := X 1 2 1 p149 p349
lemma p351 : Aug 4 4 8 5 3 4 4 := Z 4 2 3 p347 p350
lemma p352 : Aug 4 4 4 2 2 4 5 := X 2 0 2 p197 (V p149)
lemma p353 : Aug 4 4 8 4 5 7 3 := Z 3 2 2 p341 p352
lemma p354 : Aug 4 8 8 9 10 0 7 := Y 0 5 4 p351 (U p353)
lemma p355 : Aug 8 8 8 19 0 0 12 := X 0 10 9 p344 p354
lemma p356 : Aug 8 8 13 31 0 0 0 := Z 0 12 19 (V (U p339)) p355
lemma p357 : Aug 2 4 4 1 6 1 2 := Y 1 1 0 (U p114) (U p145)
lemma p358 : Aug 4 4 6 3 4 5 4 := Z 4 1 2 (V (U p357)) p341
lemma p359 : Aug 4 6 8 7 8 8 0 := Z 0 4 3 (V p189) (V (U p358))
lemma p360 : Aug 3 3 4 1 2 5 2 := Z 2 1 0 (V (U p20)) (V (U p68))
lemma p361 : Aug 3 4 5 2 8 3 1 := Z 1 1 1 (V (U p93)) (V (U p360))
lemma p362 : Aug 3 4 5 1 9 2 3 := Z 3 0 1 (V (U p209)) (V (U p154))
lemma p363 : Aug 4 5 6 3 5 4 7 := Z 7 2 1 (V (U p361)) (V (U p362))
lemma p364 : Aug 2 3 4 1 3 3 1 := Z 1 1 0 (V (U p10)) (V p59)
lemma p365 : Aug 3 4 5 2 8 2 2 := Z 2 1 1 (V (U p364)) (V (U p154))
lemma p366 : Aug 3 4 5 3 7 1 1 := Z 1 2 1 (V (U p335)) (V (U p154))
lemma p367 : Aug 4 5 6 5 3 3 5 := Z 5 2 3 (V (U p365)) (V (U p366))
lemma p368 : Aug 5 6 8 8 7 12 0 := Z 0 3 5 (V (U p363)) (V (U p367))
lemma p369 : Aug 6 8 9 15 20 0 0 := Z 0 7 8 (V (U p359)) (V (U p368))
lemma p370 : Aug 4 4 8 4 4 6 4 := Z 4 2 2 p198 p198
lemma p371 : Aug 4 8 8 8 12 0 8 := Y 0 4 4 (U p370) (U p370)
lemma p372 : Aug 4 4 5 2 4 8 2 := Z 2 0 2 (V (U p197)) (V (U p136))
lemma p373 : Aug 3 4 4 3 2 1 3 := Y 1 2 1 (U p40) (U p135)
lemma p374 : Aug 4 4 5 4 2 6 1 := Z 1 1 3 (V (U p116)) (V (U p373))
lemma p375 : Aug 4 5 8 6 6 3 4 := Z 4 2 4 (V p372) (V p374)
lemma p376 : Aug 2 4 4 0 6 1 4 := Y 1 0 0 (U p240) (U p240)
lemma p377 : Aug 4 4 5 3 2 6 3 := Z 3 0 3 (V (U p376)) (V (U p336))
lemma p378 : Aug 2 3 4 1 3 2 2 := Z 2 1 0 (V p10) (V p56)
lemma p379 : Aug 3 4 4 2 3 2 4 := Y 2 1 1 (U p378) (U p135)
lemma p380 : Aug 4 4 5 3 4 6 2 := Z 2 1 2 (V (U p340)) (V (U p379))
lemma p381 : Aug 4 5 8 6 6 5 3 := Z 3 3 3 (V p377) (V p380)
lemma p382 : Aug 5 8 8 12 8 0 7 := Y 0 6 6 (U p375) (U p381)
lemma p383 : Aug 8 8 9 20 0 15 0 := Z 0 8 12 (V (U p371)) (V (U p382))
lemma p384 : Aug 8 9 14 35 0 0 0 := Z 0 15 20 (V (U p369)) (V p383)
lemma p385 : Aug 3 4 4 2 6 2 2 := Y 2 1 1 (U p364) (U p364)
lemma p386 : Aug 4 4 7 4 4 5 4 := Z 4 2 2 (V (U p385)) p198
lemma p387 : Aug 4 5 7 4 6 4 6 := Z 6 2 2 (V (U p365)) (V p372)
lemma p388 : Aug 4 7 9 8 11 10 0 := Z 0 4 4 (V (U p386)) (V p387)
lemma p389 : Aug 1 2 3 0 3 1 1 := matrix_leaf (by decide)
lemma p390 : Aug 2 3 3 1 2 2 2 := Y 2 0 1 (U p389) p10
lemma p391 : Aug 3 3 4 1 3 5 2 := Z 2 1 0 (V (U p390)) (V (U p68))
lemma p392 : Aug 3 4 5 2 8 3 2 := Z 2 1 1 (V (U p364)) (V (U p391))
lemma p393 : Aug 4 4 5 3 3 7 2 := Z 2 1 2 (V (U p116)) (V (U p379))
lemma p394 : Aug 4 5 7 5 6 4 5 := Z 5 2 3 (V (U p392)) (V p393)
lemma p395 : Aug 2 3 3 1 0 2 2 := Y 2 0 1 (U p66) p37
lemma p396 : Aug 2 3 5 1 3 2 2 := Z 2 0 1 (V p67) p395
lemma p397 : Aug 2 3 3 2 0 1 1 := Y 1 1 1 (U p17) p37
lemma p398 : Aug 3 3 5 2 2 7 0 := Z 0 2 0 (V (U p397)) (V p223)
lemma p399 : Aug 3 5 5 3 9 1 2 := Y 1 1 2 (U p396) (U p398)
lemma p400 : Aug 1 2 2 1 0 0 1 := matrix_leaf (by decide)
lemma p401 : Aug 1 2 2 0 1 0 2 := matrix_leaf (by decide)
lemma p402 : Aug 2 2 2 1 0 1 2 := X 0 1 0 (V p400) p401
lemma p403 : Aug 2 2 3 1 0 3 1 := Z 1 0 1 (V (U p2)) (V p402)
lemma p404 : Aug 2 3 4 1 2 1 3 := Z 3 1 0 (V p403) (V p90)
lemma p405 : Aug 2 4 5 1 4 5 1 := Z 1 0 1 (V p115) (V p404)
lemma p406 : Aug 4 5 5 3 9 2 4 := Y 2 1 2 (U p405) (U p99)
lemma p407 : Aug 5 5 7 6 4 5 6 := Z 6 3 3 (U (V (U p399))) (V (U p406))
lemma p408 : Aug 5 7 9 11 8 11 0 := Z 0 5 6 (V (U p394)) (V p407)
lemma p409 : Aug 7 9 9 19 21 0 0 := Y 0 8 11 (U p388) (U p408)
lemma p410 : Aug 2 4 4 2 4 0 2 := Y 0 1 1 (U p114) (U p114)
lemma p411 : Aug 3 4 4 2 4 1 4 := Y 1 1 1 (U p57) (U p57)
lemma p412 : Aug 4 4 5 4 1 6 2 := Z 2 2 2 (V (U p410)) (V (U p411))
lemma p413 : Aug 4 5 8 6 5 4 4 := Z 4 2 4 (V p372) (V p412)
lemma p414 : Aug 4 8 9 10 11 7 0 := Z 0 4 6 (V p342) (V p413)
lemma p415 : Aug 2 4 4 1 3 2 3 := Y 2 1 0 p36 p240
lemma p416 : Aug 2 2 3 0 1 4 1 := Z 1 0 0 (V (U p401)) (V p7)
lemma p417 : Aug 2 3 4 0 3 1 4 := Z 4 0 0 (V p416) (V p90)
lemma p418 : Aug 3 4 4 1 3 2 6 := Y 2 1 0 (U p57) (U p417)
lemma p419 : Aug 4 4 5 2 4 9 2 := Z 2 1 1 (V (U p415)) (V (U p418))
lemma p420 : Aug 2 3 4 2 3 0 1 := Z 1 0 2 (V p67) (V p31)
lemma p421 : Aug 3 4 4 2 2 3 3 := Y 3 0 2 (U p96) (U p420)
lemma p422 : Aug 4 4 5 2 3 9 2 := Z 2 0 2 (V (U p346)) (V (U p421))
lemma p423 : Aug 4 5 8 4 7 4 7 := Z 7 2 2 (V p419) (V p422)
lemma p424 : Aug 2 4 5 1 5 4 1 := Z 1 0 1 (V p115) (V p135)
lemma p425 : Aug 3 4 5 3 3 4 1 := Z 1 1 2 (V (U p135)) (V p44)
lemma p426 : Aug 4 5 5 4 8 2 2 := Y 2 1 3 (U p424) (U p425)
lemma p427 : Aug 5 5 8 7 4 6 5 := Z 5 4 3 (V (U p426)) (V (U p406))
lemma p428 : Aug 5 8 9 11 10 12 0 := Z 0 4 7 (V (U p423)) (V (U p427))
lemma p429 : Aug 8 9 9 21 19 0 0 := Y 0 10 11 (U p414) (U p428)
lemma p430 : Aug 9 9 15 40 0 0 0 := Z 0 19 21 (V (U p409)) (V (U p429))
lemma p431 : Aug 4 4 5 2 4 7 3 := Z 3 1 1 (V (U p340)) (V (U p194))
lemma p432 : Aug 4 5 8 5 6 6 4 := Z 4 3 2 (V p377) (V p431)
lemma p433 : Aug 2 4 5 0 5 5 2 := Z 2 0 0 (V p115) (V p193)
lemma p434 : Aug 3 4 5 3 2 5 1 := Z 1 1 2 (V (U p135)) (V p62)
lemma p435 : Aug 4 5 5 3 10 2 3 := Y 2 0 3 (U p433) (U p434)
lemma p436 : Aug 5 5 8 6 5 5 7 := Z 7 3 3 (U (V (U p435))) (V (U p435))
lemma p437 : Aug 5 8 9 11 11 11 0 := Z 0 5 6 (V (U p432)) (V p436)
lemma p438 : Aug 8 9 10 22 22 0 0 := Z 0 11 11 (V (U p437)) (V (U p437))
lemma p439 : Aug 9 10 16 44 0 0 0 := Z 0 22 22 (V (U p438)) (V (U p438))
lemma p440 : Aug 2 4 4 0 10 1 2 := Z 2 0 0 (V (U p145)) (V (U p327))
lemma p441 : Aug 4 4 4 0 1 5 10 := Z 10 0 0 (V (U p440)) (V (U p212))
lemma p442 : Aug 4 4 6 1 2 13 4 := Z 4 1 0 (V (U p116)) (V p441)
lemma p443 : Aug 3 4 5 1 4 2 6 := Z 6 0 1 (V (U p216)) (V p94)
lemma p444 : Aug 4 5 6 2 4 12 3 := Z 3 1 1 (V (U p443)) (V (U p443))
lemma p445 : Aug 4 6 9 3 6 7 11 := Z 11 1 2 (V p442) (V p444)
lemma p446 : Aug 2 4 6 2 0 4 2 := Z 2 1 1 (V p252) (V p252)
lemma p447 : Aug 2 3 6 0 9 0 3 := Z 3 0 0 (V p67) p151
lemma p448 : Aug 2 3 6 0 9 2 2 := Z 2 0 0 p225 p181
lemma p449 : Aug 3 4 6 0 2 9 5 := Y 9 0 0 (U p447) (U p448)
lemma p450 : Aug 4 5 6 2 13 0 7 := Y 0 2 0 (U p446) (U p449)
lemma p451 : Aug 3 3 3 0 2 3 4 := Y 3 0 0 (U p30) (U p181)
lemma p452 : Aug 3 3 5 1 3 4 3 := Z 3 1 0 (V (U p43)) p451
lemma p453 : Aug 3 5 5 2 6 2 5 := Y 2 1 1 (U p396) (U p452)
lemma p454 : Aug 3 5 5 2 6 1 6 := Y 1 0 2 (U p69) (U p88)
lemma p455 : Aug 5 5 6 4 3 11 4 := Z 4 2 2 (V (U p453)) (V (U p454))
lemma p456 : Aug 5 6 9 6 3 11 9 := Z 9 2 4 (V (U p450)) (V p455)
lemma p457 : Aug 6 9 9 9 18 0 20 := Y 0 3 6 (U p445) (U p456)
lemma p458 : Aug 4 4 7 2 7 11 2 := Z 2 0 2 (V (U p275)) (V (U p352))
lemma p459 : Aug 2 3 4 1 4 3 0 := Z 0 1 0 (V (U p37)) (V (U p59))
lemma p460 : Aug 3 4 5 3 4 2 2 := Z 2 1 2 (V (U p459)) (V p98)
lemma p461 : Aug 4 5 7 5 4 8 2 := Z 2 3 2 (V (U p460)) (V p299)
lemma p462 : Aug 4 7 9 7 11 4 6 := Z 6 2 5 (V p458) (V p461)
lemma p463 : Aug 3 4 5 2 5 5 1 := Z 1 0 2 (V (U p193)) (V (U p98))
lemma p464 : Aug 4 5 7 7 8 2 0 := Z 0 2 5 (V (U p463)) (V (U p337))
lemma p465 : Aug 3 3 5 1 2 5 3 := Z 3 1 0 (V (U p97)) p451
lemma p466 : Aug 3 5 5 1 8 2 6 := Y 2 0 1 (U p69) (U p465)
lemma p467 : Aug 3 4 5 2 4 2 4 := Z 4 1 1 (V (U p153)) (V p154)
lemma p468 : Aug 4 5 5 3 6 3 5 := Y 3 1 2 (U p424) (U p467)
lemma p469 : Aug 5 5 7 4 5 11 5 := Z 5 1 3 (V (U p466)) (V (U p468))
lemma p470 : Aug 5 7 9 11 7 5 4 := Z 4 7 4 (V (U p464)) (V p469)
lemma p471 : Aug 7 9 9 18 9 0 10 := Y 0 7 11 (U p462) (U p470)
lemma p472 : Aug 9 9 13 27 0 30 0 := Z 0 9 18 (V (U p457)) (V (U p471))
lemma p473 : Aug 2 4 5 2 2 2 2 := Z 2 1 1 (V p242) (V p93)
lemma p474 : Aug 2 2 4 0 0 8 0 := Z 0 0 0 (V p326) (V p326)
lemma p475 : Aug 2 4 4 0 12 0 2 := Y 0 0 0 (U p474) (U p251)
lemma p476 : Aug 1 4 4 0 12 0 1 := matrix_leaf (by decide)
lemma p477 : Aug 2 4 4 0 12 1 1 := X 12 0 0 (V p476) p476
lemma p478 : Aug 3 4 4 0 12 1 2 := X 12 0 0 p476 p477
lemma p479 : Aug 4 4 5 0 1 4 12 := Z 12 0 0 (V (U p475)) (V (U p478))
lemma p480 : Aug 4 5 6 2 3 14 2 := Z 2 2 0 (V (U p473)) (V p479)
lemma p481 : Aug 2 3 5 1 7 1 1 := Z 1 0 1 (V (U p90)) p43
lemma p482 : Aug 2 5 5 1 10 1 3 := Y 1 0 1 (U p262) p481
lemma p483 : Aug 2 4 5 1 2 3 3 := Z 3 0 1 (V p251) (V p93)
lemma p484 : Aug 4 5 5 2 9 1 7 := Y 1 1 1 (U p483) (U p281)
lemma p485 : Aug 5 5 6 3 2 10 8 := Z 8 1 2 (V (U p482)) (V (U p484))
lemma p486 : Aug 5 6 9 5 24 10 0 := Z 0 2 3 (V (U p480)) (V (U p485))
lemma p487 : Aug 6 9 10 10 20 0 19 := Z 19 5 5 (V (U p486)) (V (U p486))
lemma p488 : Aug 2 4 4 2 8 0 0 := Y 0 0 2 (U p327) (U p146)
lemma p489 : Aug 1 2 2 0 4 0 0 := matrix_leaf (by decide)
lemma p490 : Aug 2 2 3 0 0 0 4 := Z 4 0 0 (V (U p489)) p326
lemma p491 : Aug 2 3 4 0 3 6 0 := Z 0 0 0 (V (U p28)) (V p490)
lemma p492 : Aug 3 4 4 1 9 1 2 := Z 2 1 0 (V (U p93)) (V (U p491))
lemma p493 : Aug 4 4 5 3 1 2 7 := Z 7 2 1 (V (U p488)) (V (U p492))
lemma p494 : Aug 4 5 7 4 6 12 0 := Z 0 1 3 (V (U p155)) (V (U p493))
lemma p495 : Aug 3 3 5 3 1 5 0 := Z 0 3 0 (V (U p32)) (V p87)
lemma p496 : Aug 3 5 5 4 7 0 2 := Y 0 1 3 (U p396) (U p495)
lemma p497 : Aug 2 4 5 0 4 3 4 := Z 4 0 0 (V p145) (V p237)
lemma p498 : Aug 4 5 5 2 9 2 6 := Y 2 0 2 (U p497) (U p295)
lemma p499 : Aug 5 5 7 6 4 6 5 := Z 5 4 2 (U (V (U p496))) (V (U p498))
lemma p500 : Aug 5 7 9 10 18 5 0 := Z 0 4 6 (V (U p494)) (V (U p499))
lemma p501 : Aug 7 9 10 20 10 0 8 := Z 8 10 10 (V (U p500)) (V (U p500))
lemma p502 : Aug 9 10 13 30 0 27 0 := Z 0 10 20 (V (U p487)) (V (U p501))
lemma p503 : Aug 9 13 19 57 0 0 0 := Z 0 27 30 (V p472) (V p502)
lemma p504 : Aug 3 4 6 0 12 0 6 := Z 6 0 0 (V p233) (V p233)
lemma p505 : Aug 4 4 4 0 2 6 8 := X 2 0 0 p241 p241
lemma p506 : Aug 4 4 6 0 3 12 6 := Z 6 0 0 (V (U p376)) (V p505)
lemma p507 : Aug 4 6 7 0 3 12 12 := Z 12 0 0 (V (U p504)) (V p506)
lemma p508 : Aug 3 3 5 2 4 5 0 := Z 0 2 0 (V (U p397)) (V (U p451))
lemma p509 : Aug 3 3 5 1 5 7 0 := Z 0 1 0 (V (U p395)) (V (U p87))
lemma p510 : Aug 3 5 6 3 12 0 3 := Z 3 2 1 (V (U p508)) (V (U p509))
lemma p511 : Aug 2 4 4 0 0 4 4 := Y 4 0 0 p251 p251
lemma p512 : Aug 3 4 4 0 0 6 6 := Y 6 0 0 (U p151) (U p151)
lemma p513 : Aug 4 4 5 0 10 10 0 := Z 0 0 0 (V (U p511)) (V (U p512))
lemma p514 : Aug 4 5 6 0 15 0 10 := Z 10 0 0 (V (U p255)) (V p513)
lemma p515 : Aug 5 6 7 3 0 13 12 := Z 12 3 0 (V (U p510)) (V (U p514))
lemma p516 : Aug 6 7 9 3 25 24 0 := Z 0 0 3 (V (U p507)) (V (U p515))
lemma p517 : Aug 2 3 4 0 6 4 0 := Z 0 0 0 (V (U p28)) (V (U p28))
lemma p518 : Aug 3 4 4 1 5 1 5 := Z 5 1 0 (V (U p153)) (V (U p517))
lemma p519 : Aug 3 4 7 1 11 1 5 := Z 5 0 1 (V p233) p518
lemma p520 : Aug 4 4 4 0 1 7 8 := Z 8 0 0 (V (U p298)) (V (U p282))
lemma p521 : Aug 4 4 7 0 2 12 8 := Z 8 0 0 (V (U p313)) p520
lemma p522 : Aug 4 7 7 1 3 11 13 := Y 11 1 0 (U p519) p521
lemma p523 : Aug 3 3 5 0 6 9 0 := Z 0 0 0 (V (U p232)) (V (U p272))
lemma p524 : Aug 3 4 5 0 8 9 0 := Z 0 0 0 (V (U p289)) (V (U p287))
lemma p525 : Aug 3 5 7 0 14 0 9 := Z 9 0 0 (V p523) (V p524)
lemma p526 : Aug 3 4 5 2 8 4 0 := Z 0 0 2 (V (U p237)) (V (U p206))
lemma p527 : Aug 3 4 4 1 1 4 5 := Z 5 1 0 (V (U p153)) (V (U p151))
lemma p528 : Aug 4 4 5 1 7 9 1 := Z 1 0 1 (V (U p241)) (V (U p527))
lemma p529 : Aug 4 5 7 3 11 1 7 := Z 7 2 1 (V (U p526)) (V p528)
lemma p530 : Aug 5 7 7 3 1 11 16 := Y 11 0 3 (U p525) (U p529)
lemma p531 : Aug 7 7 9 4 24 27 0 := Z 0 1 3 (U (V (U p522))) (V (U p530))
lemma p532 : Aug 7 9 13 7 51 0 21 := Z 21 3 4 (V (U p516)) (V (U p531))
lemma p533 : Aug 9 13 14 14 0 42 44 := Z 44 7 7 (V (U p532)) (V (U p532))
lemma p534 : Aug 9 14 26 28 0 88 28 := Z 28 14 14 (V p533) (V p533)
lemma p535 : Aug 4 6 8 0 0 16 12 := Z 12 0 0 (V p307) (V p307)
lemma p536 : Aug 4 5 6 0 18 0 8 := Z 8 0 0 (V (U p524)) (V (U p524))
lemma p537 : Aug 5 6 8 0 0 16 18 := Z 18 0 0 (V (U p536)) (V (U p536))
lemma p538 : Aug 6 8 9 0 32 30 0 := Z 0 0 0 (V (U p535)) (V (U p537))
lemma p539 : Aug 4 7 8 4 4 12 7 := Z 7 2 2 (V p316) (V p316)
lemma p540 : Aug 3 4 5 1 7 6 1 := Z 1 0 1 (V (U p237)) (V (U p294))
lemma p541 : Aug 4 5 7 2 15 2 6 := Z 6 1 1 (V (U p540)) (V (U p528))
lemma p542 : Aug 5 7 8 4 4 12 13 := Z 13 2 2 (V (U p541)) (V (U p541))
lemma p543 : Aug 7 8 9 8 24 20 0 := Z 0 4 4 (V (U p539)) (V (U p542))
lemma p544 : Aug 8 9 13 8 50 0 24 := Z 24 0 8 (V (U p538)) (V (U p543))
lemma p545 : Aug 9 13 15 15 0 45 43 := Z 43 7 8 (V (U p532)) (V (U p544))
lemma p546 : Aug 9 15 26 30 0 86 30 := Z 30 15 15 (V p545) (V p545)
lemma p547 : Aug 9 26 29 58 0 58 58 := Z 58 28 30 (V p534) (V p546)
lemma p548 : Aug 9 29 52 116 0 116 0 := Z 0 58 58 (V p547) (V p547)
lemma p549 : Aug 9 52 58 232 0 0 0 := Z 0 116 116 (V p548) (V p548)
lemma p550 : Aug 2 4 5 3 2 1 1 := Z 1 2 1 (V p146) (V p93)
lemma p551 : Aug 3 4 5 1 4 7 2 := Z 2 1 0 (V (U p93)) (V p226)
lemma p552 : Aug 4 5 5 4 8 1 3 := Y 1 3 1 (U p550) (U p551)
lemma p553 : Aug 2 4 5 0 4 8 0 := Z 0 0 0 (V p345) (V p286)
lemma p554 : Aug 2 3 4 0 7 1 2 := Z 2 0 0 (V (U p56)) (V (U p90))
lemma p555 : Aug 3 4 5 1 3 3 6 := Z 6 0 1 (V (U p554)) (V p94)
lemma p556 : Aug 4 5 5 1 11 3 6 := Y 3 0 1 (U p553) (U p555)
lemma p557 : Aug 5 5 8 5 6 7 7 := Z 7 4 1 (U (V (U p552))) (V (U p556))
lemma p558 : Aug 1 2 3 0 1 2 1 := matrix_leaf (by decide)
lemma p559 : Aug 2 3 3 0 4 1 3 := Y 1 0 0 (U p558) (U p59)
lemma p560 : Aug 3 3 4 1 3 3 3 := Z 3 1 0 (U (V (U p97))) (V (U p559))
lemma p561 : Aug 3 4 5 2 4 5 2 := Z 2 1 1 (V (U p135)) (V p560)
lemma p562 : Aug 4 5 5 3 9 3 3 := Y 3 1 2 (U p424) (U p561)
lemma p563 : Aug 5 5 8 7 5 5 5 := Z 5 3 4 (V (U p562)) (V (U p426))
lemma p564 : Aug 5 8 10 12 11 12 0 := Z 0 5 7 (V p557) (V p563)
lemma p565 : Aug 5 8 10 11 12 14 0 := Z 0 6 5 (V p436) (V (U p557))
lemma p566 : Aug 8 10 10 23 26 0 0 := Y 0 12 11 (U p564) (U p565)
lemma p567 : Aug 3 3 4 1 2 3 4 := Z 4 1 0 (V (U p75)) (V (U p60))
lemma p568 : Aug 3 4 5 2 4 6 2 := Z 2 1 1 (V (U p378)) (V p567)
lemma p569 : Aug 4 5 5 3 10 3 3 := Y 3 1 2 (U p424) (U p568)
lemma p570 : Aug 2 2 5 1 2 2 1 := Z 1 0 1 p7 p11
lemma p571 : Aug 2 5 5 2 5 1 3 := Y 1 1 1 p570 p396
lemma p572 : Aug 3 3 5 1 3 3 4 := Z 4 0 1 (V (U p60)) (U p179)
lemma p573 : Aug 3 5 5 2 5 2 6 := Y 2 1 1 (U p396) p572
lemma p574 : Aug 5 5 5 4 3 3 9 := X 3 2 2 p571 p573
lemma p575 : Aug 5 5 9 7 6 6 6 := Z 6 3 4 (V (U p569)) p574
lemma p576 : Aug 2 5 5 1 5 2 4 := Y 2 0 1 p262 p396
lemma p577 : Aug 2 3 5 0 5 2 3 := Z 3 0 0 (V p56) p68
lemma p578 : Aug 3 5 5 1 5 4 6 := Y 4 0 1 (U p577) p452
lemma p579 : Aug 5 5 5 2 4 6 10 := X 4 1 1 p576 p578
lemma p580 : Aug 5 5 9 6 7 7 6 := Z 6 4 2 (U (V (U p552))) p579
lemma p581 : Aug 5 9 10 13 13 12 0 := Z 0 7 6 (V p575) (V p580)
lemma p582 : Aug 4 5 5 3 11 1 3 := Y 1 0 3 (U p553) (U p157)
lemma p583 : Aug 2 3 5 2 7 0 0 := Z 0 0 2 (V (U p90)) p61
lemma p584 : Aug 3 5 5 4 2 0 5 := Z 5 2 2 (V (U p583)) (V p398)
lemma p585 : Aug 5 5 5 5 1 2 9 := X 1 1 4 p576 p584
lemma p586 : Aug 5 5 9 8 2 5 6 := Z 6 3 5 (V (U p582)) p585
lemma p587 : Aug 3 3 4 0 4 4 3 := Z 3 0 0 (V (U p181)) (V (U p181))
lemma p588 : Aug 3 4 5 0 4 7 4 := Z 4 0 0 (V (U p286)) (V p587)
lemma p589 : Aug 4 5 5 0 10 4 8 := Y 4 0 0 (U p497) (U p588)
lemma p590 : Aug 2 3 5 2 3 1 1 := Z 1 0 2 (V p67) p397
lemma p591 : Aug 2 5 5 3 5 0 2 := Y 0 1 2 p570 p590
lemma p592 : Aug 5 5 5 5 3 4 5 := X 3 3 2 (V p591) p453
lemma p593 : Aug 5 5 9 5 8 11 5 := Z 5 0 5 (V (U p589)) (U p592)
lemma p594 : Aug 5 9 10 13 13 11 0 := Z 0 8 5 (V p586) (V (U p593))
lemma p595 : Aug 9 10 10 26 23 0 0 := Y 0 13 13 (U p581) (U p594)
lemma p596 : Aug 10 10 17 49 0 0 0 := Z 0 23 26 (V (U p566)) (V (U p595))
lemma p597 : Aug 2 3 5 1 4 2 2 := Z 2 0 1 (V p56) p20
lemma p598 : Aug 3 3 5 1 2 4 4 := Z 4 0 1 (V (U p60)) p179
lemma p599 : Aug 3 5 5 2 4 3 6 := Y 3 1 1 (U p597) p598
lemma p600 : Aug 5 5 5 3 3 5 10 := X 3 1 2 p576 p599
lemma p601 : Aug 5 5 9 6 6 7 7 := Z 7 3 3 (U (V (U p435))) p600
lemma p602 : Aug 2 5 5 0 5 3 5 := Y 3 0 0 p262 p69
lemma p603 : Aug 2 3 5 1 5 1 2 := Z 2 0 1 (V p67) p20
lemma p604 : Aug 3 5 5 2 3 4 5 := Y 4 1 1 (U p603) p465
lemma p605 : Aug 5 5 5 2 3 7 10 := X 3 0 2 p602 p604
lemma p606 : Aug 5 5 9 6 6 8 6 := Z 6 4 2 (U (V (U p552))) p605
lemma p607 : Aug 5 9 10 12 15 13 0 := Z 0 6 6 (V (U p601)) (V (U p606))
lemma p608 : Aug 3 3 4 1 3 4 2 := Z 2 1 0 (U (V (U p20))) (V (U p68))
lemma p609 : Aug 3 4 5 2 5 4 2 := Z 2 1 1 (V (U p135)) (V (U p608))
lemma p610 : Aug 2 3 4 0 2 3 3 := Z 3 0 0 (V p28) (V p56)
lemma p611 : Aug 3 4 5 1 6 7 1 := Z 1 0 1 (V (U p610)) (V (U p294))
lemma p612 : Aug 4 5 6 3 11 3 4 := Z 4 2 1 (V (U p609)) (V (U p611))
lemma p613 : Aug 3 5 5 4 4 1 3 := Y 1 2 2 (U p590) p83
lemma p614 : Aug 5 5 6 6 3 8 2 := Z 2 2 4 (V (U p453)) (V (U p613))
lemma p615 : Aug 5 6 9 9 6 6 5 := Z 5 3 6 (V (U p612)) (V p614)
lemma p616 : Aug 3 3 4 0 2 2 6 := Z 6 0 0 (V (U p222)) (V (U p222))
lemma p617 : Aug 3 4 5 2 4 7 0 := Z 0 2 0 (V (U p238)) (V p616)
lemma p618 : Aug 3 4 5 1 5 5 3 := Z 3 0 1 (V (U p286)) (V (U p154))
lemma p619 : Aug 4 5 6 3 12 3 3 := Z 3 2 1 (V (U p617)) (V (U p618))
lemma p620 : Aug 2 4 5 0 6 2 4 := Z 4 0 0 (V p145) (V p209)
lemma p621 : Aug 4 5 5 2 4 4 8 := Y 4 0 2 (U p620) (U p467)
lemma p622 : Aug 5 5 6 3 6 12 3 := Z 3 1 2 (V (U p576)) (V (U p621))
lemma p623 : Aug 5 6 9 6 9 6 9 := Z 9 3 3 (V (U p619)) (V p622)
lemma p624 : Aug 6 9 10 15 12 14 0 := Z 0 9 6 (V (U p615)) (V (U p623))
lemma p625 : Aug 9 10 11 27 27 0 0 := Z 0 12 15 (V (U p607)) (V (U p624))
lemma p626 : Aug 10 11 18 54 0 0 0 := Z 0 27 27 (V (U p625)) (V (U p625))
lemma p627 : Aug 2 4 5 0 6 7 0 := Z 0 0 0 (V p345) (V p151)
lemma p628 : Aug 4 4 5 1 5 11 1 := X 5 1 0 p424 p627
lemma p629 : Aug 4 5 7 3 18 1 3 := Z 3 2 1 (V (U p617)) (V (U p628))
lemma p630 : Aug 2 2 3 0 0 6 0 := Z 0 0 0 (V (U p26)) (V p326)
lemma p631 : Aug 2 3 3 0 0 0 6 := Y 0 0 0 (U p25) p490
lemma p632 : Aug 2 3 5 0 0 0 6 := Z 6 0 0 (V p630) p631
lemma p633 : Aug 2 4 5 0 5 0 6 := Z 6 0 0 (V p327) (V p491)
lemma p634 : Aug 2 5 7 0 5 12 0 := Z 0 0 0 (V p632) (V p633)
lemma p635 : Aug 3 3 5 0 3 7 3 := Z 3 0 0 (V (U p68)) (V p451)
lemma p636 : Aug 3 4 5 2 0 5 4 := Z 4 0 2 (V (U p151)) (V p206)
lemma p637 : Aug 3 5 7 2 3 7 5 := Z 5 0 2 (V p635) (V p636)
lemma p638 : Aug 5 5 7 2 3 19 5 := X 3 0 2 p634 p637
lemma p639 : Aug 5 7 9 5 4 8 16 := Z 16 3 2 (V (U p629)) (V p638)
lemma p640 : Aug 3 4 5 1 10 5 0 := Z 0 1 0 (V (U p252)) (V (U p228))
lemma p641 : Aug 4 4 5 1 6 10 1 := Z 1 0 1 (V (U p241)) (V (U p310))
lemma p642 : Aug 4 5 7 2 11 1 9 := Z 9 1 1 (V (U p640)) (V p641)
lemma p643 : Aug 2 2 5 0 3 7 0 := Z 0 0 0 (V p326) p67
lemma p644 : Aug 2 5 5 2 10 1 1 := Y 1 0 2 (U p643) p590
lemma p645 : Aug 2 2 5 0 1 4 2 := Z 2 0 0 p27 p59
lemma p646 : Aug 2 3 5 0 6 1 3 := Z 3 0 0 (V p67) p68
lemma p647 : Aug 2 5 5 0 10 1 5 := Y 1 0 0 (U p645) p646
lemma p648 : Aug 1 5 5 0 10 0 3 := matrix_leaf (by decide)
lemma p649 : Aug 3 5 5 0 10 2 7 := X 10 0 0 p648 p264
lemma p650 : Aug 5 5 5 0 3 10 12 := Y 10 0 0 (U p647) (U p649)
lemma p651 : Aug 5 5 7 2 4 11 10 := Z 10 2 0 (V (U p644)) p650
lemma p652 : Aug 5 7 9 4 5 19 9 := Z 9 2 2 (V (U p642)) (V p651)
lemma p653 : Aug 7 9 10 9 27 25 0 := Z 0 5 4 (V (U p639)) (V (U p652))
lemma p654 : Aug 4 4 5 4 3 6 0 := Z 0 2 2 (V (U p149)) (V (U p136))
lemma p655 : Aug 4 5 8 5 16 1 2 := Z 2 1 4 (V (U p641)) (V (U p654))
lemma p656 : Aug 2 4 5 0 2 4 4 := Z 4 0 0 (V p251) (V p237)
lemma p657 : Aug 3 4 5 0 2 6 6 := Z 6 0 0 (V (U p151)) (V p274)
lemma p658 : Aug 4 5 5 0 10 2 10 := Y 2 0 0 (U p656) (U p657)
lemma p659 : Aug 2 3 5 0 5 0 4 := Z 4 0 0 (V p90) p29
lemma p660 : Aug 2 5 5 0 10 0 6 := Y 0 0 0 (U p259) p659
lemma p661 : Aug 4 5 5 0 10 1 11 := X 10 0 0 p647 p660
lemma p662 : Aug 5 5 8 0 3 21 10 := Z 10 0 0 (V (U p658)) (V (U p661))
lemma p663 : Aug 5 8 9 5 4 12 16 := Z 16 5 0 (V (U p655)) (V p662)
lemma p664 : Aug 3 4 4 0 0 4 8 := Y 4 0 0 (U p286) (U p286)
lemma p665 : Aug 4 4 5 0 8 12 0 := Z 0 0 0 (V (U p511)) (V (U p664))
lemma p666 : Aug 2 4 4 0 4 3 3 := Y 3 0 0 p240 p296
lemma p667 : Aug 3 4 4 0 4 4 5 := Y 4 0 0 (U p286) (U p209)
lemma p668 : Aug 4 4 5 0 7 8 4 := Z 4 0 0 (V (U p666)) (V (U p667))
lemma p669 : Aug 4 5 8 0 19 4 8 := Z 8 0 0 (V (U p665)) (V p668)
lemma p670 : Aug 4 5 5 2 9 0 8 := Y 0 0 2 (U p656) (U p636)
lemma p671 : Aug 5 5 8 4 1 15 7 := Z 7 2 2 (V (U p484)) (V (U p670))
lemma p672 : Aug 5 8 9 4 5 15 15 := Z 15 0 4 (V (U p669)) (V p671)
lemma p673 : Aug 8 9 10 9 27 31 0 := Z 0 5 4 (V (U p663)) (V (U p672))
lemma p674 : Aug 9 10 15 18 56 0 18 := Z 18 9 9 (V (U p653)) (V (U p673))
lemma p675 : Aug 10 15 18 36 0 36 38 := Z 38 18 18 (V (U p674)) (V (U p674))
lemma p676 : Aug 10 18 30 72 0 76 0 := Z 0 36 36 (V p675) (V p675)
lemma p677 : Aug 2 3 5 0 0 5 3 := Z 3 0 0 (V p28) p232
lemma p678 : Aug 3 3 5 0 0 5 6 := Z 6 0 0 (V (U p225)) p272
lemma p679 : Aug 3 5 5 0 10 0 9 := Y 0 0 0 (U p677) (U p678)
lemma p680 : Aug 3 4 5 4 2 1 2 := Z 2 1 3 (V (U p153)) (V p156)
lemma p681 : Aug 4 5 5 5 5 1 3 := Y 1 1 4 (U p424) (U p680)
lemma p682 : Aug 5 5 7 5 1 12 5 := Z 5 0 5 (V (U p679)) (V (U p681))
lemma p683 : Aug 5 5 7 0 4 17 10 := Z 10 0 0 (V (U p649)) (V (U p658))
lemma p684 : Aug 5 7 10 5 5 15 12 := Z 12 5 0 (V p682) (V p683)
lemma p685 : Aug 7 10 10 10 30 0 24 := Y 0 5 5 (U p684) (U p684)
lemma p686 : Aug 5 5 8 4 0 16 7 := Z 7 2 2 (V (U p670)) (V (U p670))
lemma p687 : Aug 2 3 5 1 0 4 2 := Z 2 0 1 (V p28) p395
lemma p688 : Aug 3 3 5 0 1 4 6 := Z 6 0 0 (V (U p225)) p223
lemma p689 : Aug 3 5 5 1 8 0 8 := Y 0 1 0 (U p687) (U p688)
lemma p690 : Aug 2 3 5 0 4 4 2 := Z 2 0 0 (V p59) p181
lemma p691 : Aug 2 5 5 0 5 4 4 := Y 4 0 0 p645 p690
lemma p692 : Aug 3 3 3 0 3 3 3 := X 3 0 0 p30 (V p68)
lemma p693 : Aug 3 3 5 0 5 5 3 := Z 3 0 0 (V (U p181)) p692
lemma p694 : Aug 3 5 5 0 5 5 7 := Y 5 0 0 (U p659) p693
lemma p695 : Aug 5 5 5 0 5 9 11 := X 5 0 0 p691 p694
lemma p696 : Aug 5 5 8 1 5 19 8 := Z 8 1 0 (V (U p689)) (V p695)
lemma p697 : Aug 5 8 10 5 5 15 15 := Z 15 4 1 (V p686) (V p696)
lemma p698 : Aug 8 10 10 10 30 0 30 := Y 0 5 5 (U p697) (U p697)
lemma p699 : Aug 10 10 15 20 0 54 20 := Z 20 10 10 (V (U p685)) (V (U p698))
lemma p700 : Aug 10 15 19 38 0 38 36 := Z 36 18 20 (V (U p674)) (V p699)
lemma p701 : Aug 10 19 30 76 0 72 0 := Z 0 38 38 (V p700) (V p700)
lemma p702 : Aug 10 30 37 148 0 0 0 := Z 0 72 76 (V p676) (V p701)
lemma p703 : M 1 4 3 0 2 0 0 1 0 0 0 := P (by decide)
lemma p704 : M 1 4 2 0 2 0 2 1 1 0 0 := P (by decide)
lemma p705 : M 2 1 2 0 0 2 0 1 2 0 0 := Q (by decide)
lemma p706 : M 2 1 2 0 0 2 0 1 2 1 0 := Q (by decide)
lemma p707 : M 2 2 2 0 0 2 0 1 2 0 0 := J 2 0 0 p705 p706
lemma p708 : M 2 4 2 2 0 0 0 1 2 0 0 := J 0 0 2 p707 (N 1 2 2 0 p117)
lemma p709 : M 3 4 2 2 0 0 2 1 1 0 0 := I 0 0 2 p704 p708
lemma p710 : Aug 1 3 4 0 4 0 2 := matrix_leaf (by decide)
lemma p711 : M 3 4 3 2 0 2 2 1 1 0 0 := K 2 2 0 p709 (N 1 1 0 2 (V (U p710)))
lemma p712 : M 4 4 3 2 0 2 2 1 0 0 0 := I 0 0 2 p703 p711
lemma p713 : M 4 1 3 0 0 4 2 1 0 4 0 := Q (by decide)
lemma p714 : M 4 5 3 2 0 2 4 1 0 0 0 := J 2 2 0 p712 p713
lemma p715 : M 2 2 1 0 0 0 2 1 0 0 3 := R (by decide)
lemma p716 : M 1 2 2 0 0 0 0 1 0 0 4 := P (by decide)
lemma p717 : M 2 2 2 0 0 0 2 1 0 0 4 := I 0 0 0 p716 (N 1 1 0 4 p26)
lemma p718 : M 2 2 3 0 0 0 2 1 0 0 3 := K 2 0 0 p715 p717
lemma p719 : M 4 2 3 0 0 0 6 1 0 0 3 := I 0 0 0 p718 (N 1 2 0 3 p490)
lemma p720 : Aug 2 3 3 0 9 0 0 := Y 0 0 0 (U p224) (U p630)
lemma p721 : Aug 3 3 4 0 0 0 9 := Z 9 0 0 (V (U p720)) (V (U p720))
lemma p722 : M 4 5 3 0 9 0 6 1 0 0 3 := J 0 0 0 p719 (N 1 0 2 3 (U (V p721)))
lemma p723 : M 4 5 6 2 9 2 4 1 0 0 0 := K 4 2 0 p714 p722
lemma p724 : M 2 2 1 0 0 0 2 1 4 0 0 := R (by decide)
lemma p725 : M 2 2 1 0 0 0 2 1 4 0 1 := R (by decide)
lemma p726 : M 2 2 2 0 0 0 2 1 4 0 0 := K 2 0 0 p724 p725
lemma p727 : M 2 2 1 0 0 0 2 1 6 0 0 := R (by decide)
lemma p728 : M 2 2 1 0 0 0 2 1 6 0 1 := R (by decide)
lemma p729 : M 2 2 2 0 0 0 2 1 6 0 0 := K 2 0 0 p727 p728
lemma p730 : M 4 2 2 0 0 0 4 1 4 0 0 := I 0 0 0 p726 p729
lemma p731 : M 4 5 2 0 3 0 10 1 4 0 0 := J 0 0 0 p730 (N 1 4 2 0 (U (V (U p151))))
lemma p732 : M 4 5 6 1 10 1 9 1 4 0 0 := K 9 0 1 p731 (N 1 4 0 2 (V p528))
lemma p733 : M 8 5 6 3 8 3 13 1 0 0 0 := I 8 2 1 p723 p732
lemma p734 : M 1 5 3 0 5 0 0 1 0 5 0 := P (by decide)
lemma p735 : Aug 3 3 5 1 4 8 0 := Z 0 1 0 (V (U p395)) (V (U p223))
lemma p736 : M 4 5 3 1 4 0 8 1 0 5 0 := I 4 0 1 p734 (N 1 1 5 0 (V p735))
lemma p737 : Aug 3 4 5 1 8 4 2 := Z 2 0 1 (V (U p193)) (V (U p94))
lemma p738 : M 4 5 6 2 8 2 7 1 0 5 0 := K 7 1 1 p736 (N 1 0 5 3 (V (U p737)))
lemma p739 : Aug 1 4 5 0 12 2 0 := matrix_leaf (by decide)
lemma p740 : Aug 2 4 5 1 11 1 1 := Z 1 0 1 (V (U p327)) (V p153)
lemma p741 : Aug 3 4 5 1 11 3 1 := X 11 0 1 p739 p740
lemma p742 : Aug 3 3 4 0 0 8 3 := Z 3 0 0 (V (U p29)) (V (U p29))
lemma p743 : Aug 3 4 5 0 12 6 0 := Z 0 0 0 (V (U p289)) (V (U p742))
lemma p744 : Aug 4 5 6 1 9 1 11 := Z 11 1 0 (V (U p741)) (V (U p743))
lemma p745 : M 8 5 6 3 7 3 18 1 0 5 0 := I 7 2 1 p738 (N 1 4 5 0 p744)
lemma p746 : M 8 10 6 6 15 0 31 1 0 0 0 := J 0 3 3 p733 p745
lemma p747 : M 1 2 2 0 0 0 0 1 0 0 6 := P (by decide)
lemma p748 : M 4 2 2 0 0 3 3 1 0 0 6 := I 0 0 0 p747 (N 1 1 0 6 (U (V p67)))
lemma p749 : M 4 4 2 0 1 3 6 1 0 0 6 := J 3 0 0 p748 (N 1 0 2 6 (U (V p296)))
lemma p750 : M 1 2 2 0 0 0 0 1 0 0 8 := P (by decide)
lemma p751 : M 2 2 2 0 0 0 2 1 0 0 8 := I 0 0 0 p750 (N 1 1 0 8 p26)
lemma p752 : M 2 4 2 0 4 0 2 1 0 0 8 := J 0 0 0 p751 (N 1 0 2 8 (U (V p326)))
lemma p753 : Aug 2 2 4 0 4 4 0 := Z 0 0 0 (V (U p27)) (V (U p27))
lemma p754 : M 4 4 2 0 4 0 6 1 0 0 8 := I 4 0 0 p752 (N 1 2 0 8 (V p753))
lemma p755 : M 4 4 4 0 5 3 6 1 0 0 6 := K 6 0 0 p749 p754
lemma p756 : M 1 2 2 0 0 0 0 1 0 0 10 := P (by decide)
lemma p757 : M 2 2 2 0 0 0 2 1 0 0 10 := I 0 0 0 p756 (N 1 1 0 10 p26)
lemma p758 : M 1 2 2 0 0 0 0 1 0 0 12 := P (by decide)
lemma p759 : M 2 2 2 0 0 0 2 1 0 0 12 := I 0 0 0 p758 (N 1 1 0 12 p26)
lemma p760 : M 2 2 4 0 0 0 2 1 0 0 10 := K 2 0 0 p757 p759
lemma p761 : M 2 4 4 0 8 0 2 1 0 0 10 := J 0 0 0 p760 (N 1 0 2 10 (U p474))
lemma p762 : M 4 4 4 0 8 0 6 1 0 0 10 := I 8 0 0 p761 (N 1 2 0 10 p282)
lemma p763 : M 4 4 8 0 13 3 6 1 0 0 6 := K 6 0 0 p755 p762
lemma p764 : Aug 4 4 8 2 2 11 6 := Z 6 0 2 p520 p315
lemma p765 : M 8 4 8 2 11 5 12 1 0 0 6 := I 11 0 2 p763 (N 1 4 0 6 (U p764))
lemma p766 : Aug 4 4 6 2 8 10 0 := Z 0 1 1 (V (U p527)) (V (U p527))
lemma p767 : Aug 2 4 4 1 0 3 3 := Y 3 1 0 p242 p251
lemma p768 : Aug 4 4 6 1 10 11 0 := Z 0 1 0 (V (U p767)) (V (U p520))
lemma p769 : Aug 4 6 8 3 18 0 9 := Z 9 2 1 (V p766) (V p768)
lemma p770 : Aug 2 4 4 0 8 2 2 := Y 2 0 0 (U p145) (U p145)
lemma p771 : Aug 4 4 4 0 3 5 8 := Z 8 0 0 (V (U p770)) (V (U p298))
lemma p772 : Aug 4 4 6 1 8 10 2 := Z 2 1 0 (U (V (U p314))) (V (U p771))
lemma p773 : Aug 4 6 8 2 19 2 9 := Z 9 1 1 (V (U p768)) (V p772)
lemma p774 : Aug 6 8 8 5 2 16 18 := Y 16 3 2 (U p769) (U p773)
lemma p775 : M 8 10 8 7 27 0 30 1 0 0 6 := J 0 2 5 p765 (N 1 0 4 6 (U p774))
lemma p776 : M 8 10 14 13 42 0 24 1 0 0 0 := K 24 6 7 p746 p775
lemma p777 : M 2 2 1 0 0 0 2 1 8 0 0 := R (by decide)
lemma p778 : M 2 2 1 0 0 0 2 1 8 0 1 := R (by decide)
lemma p779 : M 2 2 2 0 0 1 2 1 8 0 1 := K 2 0 0 p778 (N 1 8 0 2 (V (U p2)))
lemma p780 : M 2 2 3 0 0 1 2 1 8 0 0 := K 2 0 0 p777 p779
lemma p781 : M 2 2 1 0 0 0 2 1 10 0 0 := R (by decide)
lemma p782 : M 2 2 1 0 0 0 2 1 10 0 1 := R (by decide)
lemma p783 : M 2 2 2 0 0 1 2 1 10 0 1 := K 2 0 0 p782 (N 1 10 0 2 (V (U p2)))
lemma p784 : M 2 2 3 0 0 1 2 1 10 0 0 := K 2 0 0 p781 p783
lemma p785 : M 4 2 3 0 0 2 4 1 8 0 0 := I 0 0 0 p780 p784
lemma p786 : M 4 5 3 0 3 2 10 1 8 0 0 := J 2 0 0 p785 (N 1 8 2 0 (U (V p274)))
lemma p787 : M 4 5 7 0 13 2 10 1 8 0 0 := K 10 0 0 p786 (N 1 8 0 3 (V p513))
lemma p788 : M 2 1 3 0 1 2 0 1 12 0 0 := Q (by decide)
lemma p789 : M 1 2 2 1 0 0 0 1 12 1 1 := P (by decide)
lemma p790 : M 1 2 2 0 1 0 1 1 13 1 1 := P (by decide)
lemma p791 : M 2 2 2 1 0 0 1 1 12 1 1 := I 0 1 0 p789 p790
lemma p792 : M 2 2 3 1 0 1 1 1 12 1 0 := K 1 0 1 (N 1 12 1 0 (V (U p2))) p791
lemma p793 : M 2 4 3 2 1 0 2 1 12 1 0 := J 0 1 1 p792 (N 1 12 3 0 p11)
lemma p794 : M 2 5 3 2 2 0 2 1 12 0 0 := J 0 0 2 p788 p793
lemma p795 : M 2 2 1 0 0 0 2 1 14 0 0 := R (by decide)
lemma p796 : M 2 2 1 0 0 0 2 1 14 0 1 := R (by decide)
lemma p797 : M 2 2 2 0 0 1 2 1 14 0 1 := K 2 0 0 p796 (N 1 14 0 2 (V (U p2)))
lemma p798 : M 2 2 3 0 0 1 2 1 14 0 0 := K 2 0 0 p795 p797
lemma p799 : M 2 5 3 1 3 0 4 1 14 0 0 := J 0 0 1 p798 (N 1 14 2 0 p97)
lemma p800 : M 4 5 3 3 1 0 6 1 12 0 0 := I 1 2 1 p794 p799
lemma p801 : Aug 4 4 5 1 8 8 1 := Z 1 0 1 (V (U p241)) (U (V (U p527)))
lemma p802 : M 4 5 7 4 9 1 5 1 12 0 0 := K 5 3 1 p800 (N 1 12 0 3 (V p801))
lemma p803 : M 8 5 7 4 9 3 15 1 8 0 0 := I 9 0 4 p787 p802
lemma p804 : Aug 3 4 5 0 10 5 2 := Z 2 0 0 (V (U p237)) (V (U p274))
lemma p805 : Aug 4 5 7 1 12 3 9 := Z 9 0 1 (V (U p804)) (V p528)
lemma p806 : Aug 5 7 8 3 4 18 10 := Z 10 2 1 (V (U p642)) (V (U p805))
lemma p807 : M 8 10 7 7 19 0 33 1 8 0 0 := J 0 4 3 p803 (N 1 8 5 0 (U (V p806)))
lemma p808 : Aug 3 5 7 3 15 0 3 := Z 3 1 2 (V (U p509)) (V p526)
lemma p809 : Aug 3 5 5 0 10 1 8 := X 10 0 0 p648 p647
lemma p810 : Aug 5 5 7 0 3 18 10 := Z 10 0 0 (V (U p809)) (V (U p658))
lemma p811 : Aug 5 7 8 3 3 13 15 := Z 15 3 0 (V (U p808)) (V p810)
lemma p812 : Aug 3 5 7 3 8 0 6 := Z 6 1 2 (V p735) (V p617)
lemma p813 : Aug 1 5 5 0 15 0 2 := matrix_leaf (by decide)
lemma p814 : Aug 2 3 5 0 8 3 1 := Z 1 0 0 (V (U p59)) p222
lemma p815 : Aug 2 5 5 0 15 1 3 := Z 3 0 0 (V (U p643)) (V p814)
lemma p816 : Aug 3 5 5 0 15 1 5 := X 15 0 0 p813 p815
lemma p817 : Aug 3 4 5 0 6 8 2 := Z 2 0 0 (V (U p237)) (V p616)
lemma p818 : Aug 4 5 5 0 15 2 6 := Z 6 0 0 (V (U p627)) (V (U p817))
lemma p819 : Aug 5 5 7 0 3 11 15 := Z 15 0 0 (V (U p816)) (V (U p818))
lemma p820 : Aug 5 7 8 3 3 21 8 := Z 8 3 0 (V (U p812)) (V p819)
lemma p821 : Aug 7 8 10 6 34 23 0 := Z 0 3 3 (V (U p811)) (V (U p820))
lemma p822 : M 8 10 14 13 42 0 27 1 8 0 0 := K 27 7 6 p807 (N 1 8 0 7 (V (U p821)))
lemma p823 : M 16 10 14 26 29 0 51 1 0 0 0 := I 29 13 13 p776 p822
lemma p824 : M 1 2 2 0 0 0 0 1 0 0 14 := P (by decide)
lemma p825 : M 4 2 2 0 0 3 3 1 0 0 14 := I 0 0 0 p824 (N 1 1 0 14 (U (V p67)))
lemma p826 : M 4 4 2 0 1 3 6 1 0 0 14 := J 3 0 0 p825 (N 1 0 2 14 (U (V p296)))
lemma p827 : M 1 2 2 0 0 0 0 1 0 0 16 := P (by decide)
lemma p828 : M 2 2 2 0 0 0 2 1 0 0 16 := I 0 0 0 p827 (N 1 1 0 16 p26)
lemma p829 : M 2 4 2 0 4 0 2 1 0 0 16 := J 0 0 0 p828 (N 1 0 2 16 (U (V p326)))
lemma p830 : M 4 4 2 0 4 0 6 1 0 0 16 := I 4 0 0 p829 (N 1 2 0 16 (V p753))
lemma p831 : M 4 4 4 0 5 3 6 1 0 0 14 := K 6 0 0 p826 p830
lemma p832 : M 2 4 1 0 0 1 2 1 0 0 18 := R (by decide)
lemma p833 : M 2 4 1 0 2 0 2 1 0 0 19 := R (by decide)
lemma p834 : M 2 4 2 0 2 1 2 1 0 0 18 := K 2 0 0 p832 p833
lemma p835 : M 1 2 2 0 0 0 0 1 0 0 20 := P (by decide)
lemma p836 : M 2 2 2 0 0 0 2 1 0 0 20 := I 0 0 0 p835 (N 1 1 0 20 p26)
lemma p837 : M 2 4 2 0 4 0 2 1 0 0 20 := J 0 0 0 p836 (N 1 0 2 20 (U (V p326)))
lemma p838 : M 2 4 4 0 6 1 2 1 0 0 18 := K 2 0 0 p834 p837
lemma p839 : M 4 4 4 0 6 2 6 1 0 0 18 := I 6 0 0 p838 (N 1 2 0 18 p376)
lemma p840 : M 4 4 8 0 11 5 6 1 0 0 14 := K 6 0 0 p831 p839
lemma p841 : Aug 1 2 4 0 0 0 2 := matrix_leaf (by decide)
lemma p842 : Aug 2 4 4 0 6 0 5 := Y 0 0 0 (U p841) p151
lemma p843 : Aug 4 4 4 0 1 6 9 := Y 6 0 0 (U p376) (U p842)
lemma p844 : Aug 2 4 4 1 8 0 2 := Z 2 1 0 (V (U p8)) (V (U p297))
lemma p845 : Aug 4 4 4 2 1 3 7 := Z 7 1 1 (V (U p328)) (V (U p844))
lemma p846 : Aug 4 4 8 2 2 9 7 := Z 7 0 2 p843 p845
lemma p847 : M 8 4 8 2 9 7 13 1 0 0 14 := I 9 0 2 p840 (N 1 4 0 14 (U p846))
lemma p848 : Aug 4 4 6 2 7 8 2 := Z 2 0 2 (V (U p667)) (V (U p421))
lemma p849 : Aug 4 6 8 4 17 2 6 := Z 6 2 2 (V (U p766)) (V p848)
lemma p850 : Aug 6 8 8 7 2 14 15 := Y 14 3 4 (U p769) (U p849)
lemma p851 : M 8 10 8 9 23 0 28 1 0 0 14 := J 0 2 7 p847 (N 1 0 4 14 (U p850))
lemma p852 : Aug 4 5 8 2 14 2 8 := Z 8 1 1 (V p528) (V p528)
lemma p853 : Aug 5 8 8 4 4 12 16 := Y 12 2 2 (U p852) (U p852)
lemma p854 : Aug 8 8 10 8 24 32 0 := Z 0 4 4 (V (U p853)) (V (U p853))
lemma p855 : M 16 10 8 17 15 0 60 1 0 0 14 := I 15 9 8 p851 (N 1 8 0 14 (V p854))
lemma p856 : M 16 10 22 43 44 0 34 1 0 0 0 := K 34 26 17 p823 p855
lemma p857 : M 2 1 2 0 0 0 1 1 0 0 22 := Q (by decide)
lemma p858 : M 1 2 2 0 2 0 0 1 0 1 22 := P (by decide)
lemma p859 : M 2 2 2 0 2 0 1 1 0 1 22 := I 2 0 0 p858 (N 1 1 1 22 p2)
lemma p860 : M 2 3 2 0 2 0 2 1 0 0 22 := J 0 0 0 p857 p859
lemma p861 : M 2 1 2 0 0 0 1 1 0 0 24 := Q (by decide)
lemma p862 : M 1 2 2 0 2 0 0 1 0 1 24 := P (by decide)
lemma p863 : M 2 2 2 0 2 0 1 1 0 1 24 := I 2 0 0 p862 (N 1 1 1 24 p2)
lemma p864 : M 2 3 2 0 2 0 2 1 0 0 24 := J 0 0 0 p861 p863
lemma p865 : M 2 3 4 0 4 0 2 1 0 0 22 := K 2 0 0 p860 p864
lemma p866 : M 4 3 4 1 3 1 4 1 0 0 22 := I 3 0 1 p865 (N 1 2 0 22 p135)
lemma p867 : M 4 5 4 1 7 1 7 1 0 0 22 := J 1 1 0 p866 (N 1 0 3 22 (U (V p241)))
lemma p868 : M 2 1 2 0 0 0 1 1 0 0 26 := Q (by decide)
lemma p869 : M 1 2 2 0 2 0 0 1 0 1 26 := P (by decide)
lemma p870 : M 2 2 2 0 2 0 1 1 0 1 26 := I 2 0 0 p869 (N 1 1 1 26 p2)
lemma p871 : M 2 3 2 0 2 0 2 1 0 0 26 := J 0 0 0 p868 p870
lemma p872 : M 2 1 2 0 0 0 1 1 0 0 28 := Q (by decide)
lemma p873 : M 1 2 2 0 2 0 0 1 0 1 28 := P (by decide)
lemma p874 : M 2 2 2 0 2 0 1 1 0 1 28 := I 2 0 0 p873 (N 1 1 1 28 p2)
lemma p875 : M 2 3 2 0 2 0 2 1 0 0 28 := J 0 0 0 p872 p874
lemma p876 : M 2 3 4 0 4 0 2 1 0 0 26 := K 2 0 0 p871 p875
lemma p877 : M 4 3 4 1 3 1 4 1 0 0 26 := I 3 0 1 p876 (N 1 2 0 26 p135)
lemma p878 : M 4 5 4 1 7 1 7 1 0 0 26 := J 1 1 0 p877 (N 1 0 3 26 (U (V p241)))
lemma p879 : M 4 5 8 2 14 2 6 1 0 0 22 := K 6 1 1 p867 p878
lemma p880 : M 8 5 8 4 12 4 14 1 0 0 22 := I 12 2 2 p879 (N 1 4 0 22 p852)
lemma p881 : M 8 10 8 8 24 0 30 1 0 0 22 := J 0 4 4 p880 (N 1 0 5 22 (U p853))
lemma p882 : M 2 1 2 0 0 0 1 1 0 0 30 := Q (by decide)
lemma p883 : M 1 2 2 0 2 0 0 1 0 1 30 := P (by decide)
lemma p884 : M 2 2 2 0 2 0 1 1 0 1 30 := I 2 0 0 p883 (N 1 1 1 30 p2)
lemma p885 : M 2 3 2 0 2 0 2 1 0 0 30 := J 0 0 0 p882 p884
lemma p886 : M 2 1 2 0 0 0 1 1 0 0 32 := Q (by decide)
lemma p887 : M 1 2 2 0 2 0 0 1 0 1 32 := P (by decide)
lemma p888 : M 2 2 2 0 2 0 1 1 0 1 32 := I 2 0 0 p887 (N 1 1 1 32 p2)
lemma p889 : M 2 3 2 0 2 0 2 1 0 0 32 := J 0 0 0 p886 p888
lemma p890 : M 2 3 4 0 4 0 2 1 0 0 30 := K 2 0 0 p885 p889
lemma p891 : M 4 3 4 1 3 1 4 1 0 0 30 := I 3 0 1 p890 (N 1 2 0 30 p135)
lemma p892 : M 4 5 4 1 7 1 7 1 0 0 30 := J 1 1 0 p891 (N 1 0 3 30 (U (V p241)))
lemma p893 : M 2 1 2 0 0 0 1 1 0 0 34 := Q (by decide)
lemma p894 : M 1 2 2 0 2 0 0 1 0 1 34 := P (by decide)
lemma p895 : M 2 2 2 0 2 0 1 1 0 1 34 := I 2 0 0 p894 (N 1 1 1 34 p2)
lemma p896 : M 2 3 2 0 2 0 2 1 0 0 34 := J 0 0 0 p893 p895
lemma p897 : M 2 1 2 0 0 0 1 1 0 0 36 := Q (by decide)
lemma p898 : M 1 2 2 0 2 0 0 1 0 1 36 := P (by decide)
lemma p899 : M 2 2 2 0 2 0 1 1 0 1 36 := I 2 0 0 p898 (N 1 1 1 36 p2)
lemma p900 : M 2 3 2 0 2 0 2 1 0 0 36 := J 0 0 0 p897 p899
lemma p901 : M 2 3 4 0 4 0 2 1 0 0 34 := K 2 0 0 p896 p900
lemma p902 : M 4 3 4 1 3 1 4 1 0 0 34 := I 3 0 1 p901 (N 1 2 0 34 p135)
lemma p903 : M 4 5 4 1 7 1 7 1 0 0 34 := J 1 1 0 p902 (N 1 0 3 34 (U (V p241)))
lemma p904 : M 4 5 8 2 14 2 6 1 0 0 30 := K 6 1 1 p892 p903
lemma p905 : M 8 5 8 4 12 4 14 1 0 0 30 := I 12 2 2 p904 (N 1 4 0 30 p852)
lemma p906 : M 8 10 8 8 24 0 30 1 0 0 30 := J 0 4 4 p905 (N 1 0 5 30 (U p853))
lemma p907 : M 8 10 16 16 48 0 22 1 0 0 22 := K 22 8 8 p881 p906
lemma p908 : Aug 4 4 8 0 5 11 8 := Z 8 0 0 p771 p505
lemma p909 : Aug 4 8 8 2 7 9 15 := Y 9 0 2 p908 p846
lemma p910 : Aug 8 8 10 9 23 30 0 := Z 0 2 7 (V (U p909)) (V (U p850))
lemma p911 : Aug 8 10 16 18 46 0 21 := Z 21 9 9 (V p910) (V p910)
lemma p912 : M 16 10 16 34 30 0 43 1 0 0 22 := I 30 16 18 p907 (N 1 8 0 22 p911)
lemma p913 : M 16 10 38 77 74 0 0 1 0 0 0 := K 0 43 34 p856 p912
lemma p914 : M 1 2 2 0 0 0 0 0 0 0 0 := P (by decide)
lemma p915 : M 2 1 2 0 0 2 0 0 1 0 0 := Q (by decide)
lemma p916 : M 2 1 2 0 0 2 0 0 1 1 0 := Q (by decide)
lemma p917 : M 2 2 2 0 0 2 0 0 1 0 0 := J 2 0 0 p915 p916
lemma p918 : M 3 2 2 0 0 2 0 0 0 0 0 := I 0 0 0 p914 p917
lemma p919 : M 3 2 4 0 4 2 0 0 0 0 0 := K 0 0 0 p918 (N 0 0 0 2 (U (V p490)))
lemma p920 : M 3 5 4 0 6 2 6 0 0 0 0 := J 2 0 0 p919 (N 0 0 2 0 p616)
lemma p921 : M 2 2 1 0 0 0 2 0 3 0 0 := R (by decide)
lemma p922 : M 2 2 1 0 0 0 2 0 3 0 1 := R (by decide)
lemma p923 : M 2 2 2 0 0 0 2 0 3 0 0 := K 2 0 0 p921 p922
lemma p924 : M 2 2 4 0 2 0 2 0 3 0 0 := K 2 0 0 p923 (N 0 3 0 2 (U p27))
lemma p925 : M 2 2 1 0 0 0 2 0 5 0 0 := R (by decide)
lemma p926 : M 2 2 1 0 0 0 2 0 5 0 1 := R (by decide)
lemma p927 : M 2 2 2 0 0 0 2 0 5 0 0 := K 2 0 0 p925 p926
lemma p928 : M 2 2 4 0 2 0 2 0 5 0 0 := K 2 0 0 p927 (N 0 5 0 2 (U p27))
lemma p929 : M 4 2 4 0 2 0 4 0 3 0 0 := I 2 0 0 p924 p928
lemma p930 : M 4 5 4 0 6 0 12 0 3 0 0 := J 0 0 0 p929 (N 0 3 2 0 (U p664))
lemma p931 : M 7 5 4 0 6 2 18 0 0 0 0 := I 6 0 0 p920 p930
lemma p932 : Aug 3 5 5 1 8 1 7 := Z 7 0 1 (V (U p814)) (V p509)
lemma p933 : Aug 4 5 5 3 6 1 7 := Y 1 0 3 (U p497) (U p157)
lemma p934 : Aug 5 5 7 4 2 14 5 := Z 5 1 3 (V (U p932)) (V (U p933))
lemma p935 : M 7 5 9 4 11 4 14 0 0 0 0 := K 14 0 4 p931 (N 0 0 0 4 (U (V p934)))
lemma p936 : Aug 4 5 7 2 14 0 8 := Z 8 2 0 (V (U p526)) (V p513)
lemma p937 : Aug 2 4 5 1 3 4 2 := Z 2 0 1 (V p240) (V p57)
lemma p938 : Aug 4 5 5 2 8 2 7 := Y 2 1 1 (U p937) (U p155)
lemma p939 : Aug 5 5 7 2 4 14 8 := Z 8 0 2 (V (U p649)) (V (U p938))
lemma p940 : Aug 5 7 9 4 4 16 12 := Z 12 2 2 (V (U p936)) (V p939)
lemma p941 : M 7 10 9 8 27 0 26 0 0 0 0 := J 0 4 4 p935 (N 0 0 5 0 (U p940))
lemma p942 : M 1 2 4 0 2 2 0 0 7 0 0 := P (by decide)
lemma p943 : M 3 2 1 0 0 0 3 0 8 0 0 := R (by decide)
lemma p944 : M 3 2 1 0 0 0 3 0 8 0 1 := R (by decide)
lemma p945 : M 3 2 2 0 0 0 3 0 8 0 0 := K 3 0 0 p943 p944
lemma p946 : M 3 2 4 0 2 0 3 0 8 0 0 := K 3 0 0 p945 (N 0 8 0 2 (U (V p28)))
lemma p947 : M 4 2 4 0 2 2 3 0 7 0 0 := I 2 0 0 p942 p946
lemma p948 : M 4 5 4 1 7 1 7 0 7 0 0 := J 1 0 1 p947 (N 0 7 2 0 (U (V p527)))
lemma p949 : M 1 2 4 0 2 2 0 0 11 0 0 := P (by decide)
lemma p950 : M 3 2 1 0 0 0 3 0 12 0 0 := R (by decide)
lemma p951 : M 3 2 1 0 0 0 3 0 12 0 1 := R (by decide)
lemma p952 : M 3 2 2 0 0 0 3 0 12 0 0 := K 3 0 0 p950 p951
lemma p953 : M 3 2 4 0 2 0 3 0 12 0 0 := K 3 0 0 p952 (N 0 12 0 2 (U (V p28)))
lemma p954 : M 4 2 4 0 2 2 3 0 11 0 0 := I 2 0 0 p949 p953
lemma p955 : M 4 5 4 1 7 1 7 0 11 0 0 := J 1 0 1 p954 (N 0 11 2 0 (U (V p527)))
lemma p956 : M 8 5 4 2 6 2 14 0 7 0 0 := I 6 1 1 p948 p955
lemma p957 : Aug 3 4 5 1 1 8 3 := Z 3 0 1 (V (U p286)) (V p294)
lemma p958 : Aug 4 5 5 1 12 1 7 := Y 1 0 1 (U p656) (U p957)
lemma p959 : Aug 5 5 8 2 2 14 11 := Z 11 1 1 (V (U p958)) (V (U p958))
lemma p960 : M 8 5 9 4 17 4 12 0 7 0 0 := K 12 2 2 p956 (N 0 7 0 4 (U (V p959)))
lemma p961 : Aug 4 5 8 2 22 2 4 := Z 4 1 1 (V (U p628)) (V (U p628))
lemma p962 : Aug 2 3 4 0 8 0 2 := Z 2 0 0 (V (U p90)) (V (U p90))
lemma p963 : Aug 2 4 5 0 12 4 0 := Z 0 0 0 (V (U p251)) (V p962)
lemma p964 : Aug 4 5 5 1 7 1 11 := Z 11 0 1 (V (U p963)) (V (U p741))
lemma p965 : Aug 5 5 8 2 2 22 6 := Z 6 1 1 (V (U p964)) (V (U p964))
lemma p966 : Aug 5 8 9 4 4 10 20 := Z 20 2 2 (V (U p961)) (V p965)
lemma p967 : M 8 10 9 8 27 0 32 0 7 0 0 := J 0 4 4 p960 (N 0 7 5 0 (U p966))
lemma p968 : M 15 10 9 16 19 0 58 0 0 0 0 := I 19 8 8 p941 p967
lemma p969 : M 15 10 19 36 39 0 38 0 0 0 0 := K 38 16 20 p968 (N 0 0 0 9 (U (V p699)))
lemma p970 : M 15 10 38 74 77 0 0 0 0 0 0 := K 0 36 38 p969 (N 0 0 0 19 (U p700))
lemma p971 : Aug 10 31 38 153 0 0 0 := (U (combine (by decide) p913 p970))
lemma p972 : Aug 2 5 9 2 10 3 3 := Z 3 1 1 (V p424) p576
lemma p973 : Aug 2 4 6 1 6 5 1 := Z 1 1 0 (V p135) (V p193)
lemma p974 : Aug 2 5 6 2 7 4 1 := Z 1 1 1 (V p597) (V p396)
lemma p975 : Aug 2 6 9 3 13 2 3 := Z 3 1 2 (V p973) (V p974)
lemma p976 : Aug 2 9 11 5 23 6 0 := Z 0 2 3 (V p972) (V p975)
lemma p977 : Aug 4 4 5 2 2 10 2 := Z 2 0 2 (V (U p346)) (V (U p136))
lemma p978 : Aug 4 5 5 2 4 2 10 := Z 10 1 1 (V (U p740)) (V (U p741))
lemma p979 : Aug 4 5 9 4 6 4 8 := Z 8 2 2 (V p977) p978
lemma p980 : Aug 5 5 9 4 6 11 8 := Z 8 4 0 (U (V (U p552))) p650
lemma p981 : Aug 5 9 9 8 15 2 16 := Y 2 4 4 (U p979) (U p980)
lemma p982 : Aug 4 4 6 1 7 11 2 := Z 2 1 0 (V (U p314)) (V (U p771))
lemma p983 : Aug 4 5 6 2 8 10 2 := Z 2 1 1 (V (U p155)) (V (U p155))
lemma p984 : Aug 4 6 9 3 15 4 9 := Z 9 1 2 (V p982) (V p983)
lemma p985 : Aug 4 5 6 5 7 3 2 := Z 2 3 2 (V (U p460)) (V (U p463))
lemma p986 : Aug 3 5 5 1 8 3 5 := Y 3 0 1 (U p690) (U p452)
lemma p987 : Aug 2 3 5 3 3 0 0 := Z 0 0 3 (V p67) p32
lemma p988 : Aug 3 3 5 3 3 3 0 := Z 0 0 3 (V (U p68)) (U (V p33))
lemma p989 : Aug 3 5 5 6 3 0 0 := Y 0 3 3 (U p987) p988
lemma p990 : Aug 5 5 6 7 3 5 2 := Z 2 1 6 (V (U p986)) (V (U p989))
lemma p991 : Aug 5 6 9 12 6 4 0 := Z 0 5 7 (V (U p985)) (V p990)
lemma p992 : Aug 6 9 9 15 8 3 9 := Y 3 3 12 (U p984) (U p991)
lemma p993 : Aug 9 9 11 23 5 25 0 := Z 0 8 15 (V (U p981)) (V (U p992))
lemma p994 : Aug 9 11 11 28 31 0 0 := Y 0 5 23 (U p976) (U p993)
lemma p995 : Aug 2 2 5 1 1 3 1 := Z 1 0 1 p27 p11
lemma p996 : Aug 2 3 5 1 4 3 1 := Z 1 0 1 (V p59) p43
lemma p997 : Aug 2 5 5 2 5 2 2 := Y 2 1 1 p995 p996
lemma p998 : Aug 3 5 5 3 4 3 3 := Y 3 0 3 (U p646) p988
lemma p999 : Aug 5 5 5 5 2 5 5 := X 2 2 3 p997 p998
lemma p1000 : Aug 3 3 5 0 4 6 3 := Z 3 0 0 (V (U p181)) (V p451)
lemma p1001 : Aug 3 5 5 0 5 6 6 := Y 6 0 0 (U p646) p1000
lemma p1002 : Aug 5 5 5 0 5 10 10 := X 5 0 0 p691 p1001
lemma p1003 : Aug 5 5 10 5 10 12 5 := Z 5 5 0 (U p999) p1002
lemma p1004 : Aug 5 5 6 4 2 12 4 := Z 4 2 2 (V (U p454)) (V (U p454))
lemma p1005 : Aug 3 5 5 3 4 1 5 := Z 5 0 3 (V (U p814)) (V p495)
lemma p1006 : Aug 5 5 6 6 2 10 1 := Z 1 3 3 (V (U p1005)) (V (U p1005))
lemma p1007 : Aug 5 6 10 10 4 5 6 := Z 6 4 6 (V p1004) (V p1006)
lemma p1008 : Aug 5 10 11 15 16 11 0 := Z 0 5 10 (V (U p1003)) (V p1007)
lemma p1009 : Aug 5 6 10 7 9 7 8 := Z 8 4 3 (V p455) (V p622)
lemma p1010 : Aug 3 3 5 0 2 3 6 := Z 6 0 0 (V (U p222)) p223
lemma p1011 : Aug 3 5 6 2 5 9 1 := Z 1 0 2 (V p1010) (V (U p88))
lemma p1012 : Aug 3 5 6 1 6 6 5 := Z 5 1 0 (V p465) (V p1000)
lemma p1013 : Aug 5 6 6 3 15 4 6 := Y 4 2 1 (U p1011) (U p1012)
lemma p1014 : Aug 3 5 6 1 7 9 2 := Z 2 1 0 (V (U p465)) (V p1010)
lemma p1015 : Aug 3 4 5 5 2 1 0 := Z 0 2 3 (V (U p420)) (V p182)
lemma p1016 : Aug 3 5 6 5 3 3 1 := Z 1 0 5 (V (U p646)) (V p1015)
lemma p1017 : Aug 5 6 6 6 12 2 3 := Y 2 1 5 (U p1014) (U p1016)
lemma p1018 : Aug 6 6 10 9 7 8 9 := Z 9 3 6 (V (U p1013)) (U (V (U p1017)))
lemma p1019 : Aug 6 10 11 16 15 17 0 := Z 0 7 9 (V (U p1009)) (V (U p1018))
lemma p1020 : Aug 10 11 11 31 28 0 0 := Y 0 15 16 (U p1008) (U p1019)
lemma p1021 : Aug 11 11 19 59 0 0 0 := Z 0 28 31 (V (U p994)) (V (U p1020))
lemma p1022 : Aug 1 3 3 0 3 1 2 := matrix_leaf (by decide)
lemma p1023 : Aug 3 3 3 1 2 2 4 := X 2 0 1 p1022 p20
lemma p1024 : Aug 3 3 5 1 3 4 4 := Z 4 0 1 (V (U p60)) p1023
lemma p1025 : Aug 3 5 5 2 6 2 6 := Y 2 1 1 (U p396) (U p1024)
lemma p1026 : Aug 5 5 6 4 4 11 4 := Z 4 2 2 (V (U p1025)) (V (U p453))
lemma p1027 : Aug 3 5 5 2 5 3 5 := Y 3 1 1 (U p597) p452
lemma p1028 : Aug 5 5 6 4 5 11 3 := Z 3 2 2 (V (U p1027)) (V (U p573))
lemma p1029 : Aug 5 6 10 8 9 7 7 := Z 7 4 4 (V p1026) (V p1028)
lemma p1030 : Aug 3 3 5 2 3 3 3 := Z 3 1 1 (V (U p75)) p1023
lemma p1031 : Aug 3 5 6 3 6 6 2 := Z 2 2 1 (V p1030) (V p452)
lemma p1032 : Aug 3 5 6 2 7 7 2 := Z 2 1 1 (V (U p452)) (V p572)
lemma p1033 : Aug 5 6 6 5 13 4 4 := Y 4 3 2 (U p1031) (U p1032)
lemma p1034 : Aug 3 5 6 2 6 6 3 := Z 3 1 1 (V p452) (V p452)
lemma p1035 : Aug 3 5 6 2 6 8 2 := Z 2 1 1 (V p572) (V p572)
lemma p1036 : Aug 5 6 6 4 14 4 5 := Y 4 2 2 (U p1034) (U p1035)
lemma p1037 : Aug 6 6 10 9 8 9 9 := Z 9 5 4 (V (U p1033)) (V (U p1036))
lemma p1038 : Aug 6 10 11 17 16 16 0 := Z 0 8 9 (V (U p1029)) (V (U p1037))
lemma p1039 : Aug 5 5 6 4 4 10 4 := Z 4 2 2 (V (U p453)) (V (U p453))
lemma p1040 : Aug 3 5 5 2 6 3 4 := Y 3 1 1 (U p996) p452
lemma p1041 : Aug 3 5 5 1 7 2 7 := Y 2 0 1 (U p69) (U p598)
lemma p1042 : Aug 5 5 6 3 5 11 5 := Z 5 2 1 (V (U p1040)) (V (U p1041))
lemma p1043 : Aug 5 6 10 7 9 9 7 := Z 7 4 3 (V p1039) (V p1042)
lemma p1044 : Aug 6 10 11 16 17 16 0 := Z 0 7 9 (V (U p1043)) (V (U p1018))
lemma p1045 : Aug 10 11 12 33 32 0 0 := Z 0 17 16 (V (U p1038)) (V (U p1044))
lemma p1046 : Aug 2 4 5 1 4 2 3 := Z 3 0 1 (V p145) (V p93)
lemma p1047 : Aug 4 5 5 2 4 3 9 := Y 3 1 1 (U p1046) (U p443)
lemma p1048 : Aug 5 5 6 3 5 13 3 := Z 3 1 2 (V (U p576)) (V (U p1047))
lemma p1049 : Aug 5 5 6 2 2 14 7 := Z 7 1 1 (V (U p932)) (V (U p932))
lemma p1050 : Aug 5 6 10 5 7 10 11 := Z 11 3 2 (V p1048) (V p1049)
lemma p1051 : Aug 3 5 6 3 4 6 2 := Z 2 2 1 (V p88) (V p452)
lemma p1052 : Aug 5 6 6 5 15 2 3 := Y 2 3 2 (U p1051) (U p1011)
lemma p1053 : Aug 3 5 6 1 3 9 4 := Z 4 1 0 (V p452) (V p678)
lemma p1054 : Aug 5 6 6 2 18 2 8 := Y 2 1 1 (U p1053) (U p1053)
lemma p1055 : Aug 6 6 10 7 5 10 13 := Z 13 5 2 (U (V (U p1052))) (V (U p1054))
lemma p1056 : Aug 6 10 11 12 20 24 0 := Z 0 5 7 (V (U p1050)) (V (U p1055))
lemma p1057 : Aug 3 5 5 3 6 2 3 := Y 2 1 2 (U p996) p83
lemma p1058 : Aug 1 3 3 0 4 0 2 := matrix_leaf (by decide)
lemma p1059 : Aug 3 3 3 1 1 3 3 := Y 3 0 1 (U p1058) (U p43)
lemma p1060 : Aug 3 3 5 2 2 4 2 := Z 2 1 1 (V (U p43)) p1059
lemma p1061 : Aug 3 5 5 3 6 1 4 := Y 1 1 2 (U p396) (U p1060)
lemma p1062 : Aug 5 5 6 6 3 7 3 := Z 3 3 3 (V (U p1057)) (V (U p1061))
lemma p1063 : Aug 2 5 5 1 5 3 3 := Y 3 0 1 p645 p996
lemma p1064 : Aug 2 4 5 1 6 1 3 := Z 3 0 1 (V p753) (V p93)
lemma p1065 : Aug 3 4 5 1 6 3 4 := Z 4 1 0 (V (U p459)) (V p183)
lemma p1066 : Aug 4 5 5 2 4 5 7 := Y 5 1 1 (U p1064) (U p1065)
lemma p1067 : Aug 5 5 6 3 8 10 3 := Z 3 1 2 (V (U p1063)) (V (U p1066))
lemma p1068 : Aug 5 6 10 9 11 6 4 := Z 4 6 3 (V p1062) (V p1067)
lemma p1069 : Aug 3 5 6 2 5 3 6 := Z 6 1 1 (V (U p481)) (V p551)
lemma p1070 : Aug 5 6 6 4 12 3 7 := Y 3 2 2 (U p1069) (U p1011)
lemma p1071 : Aug 3 5 6 4 5 3 2 := Z 2 1 3 (V p465) (V p988)
lemma p1072 : Aug 3 5 6 3 6 6 1 := Z 1 3 0 (V (U p495)) (V p688)
lemma p1073 : Aug 5 6 6 7 9 2 3 := Y 2 4 3 (U p1071) (U p1072)
lemma p1074 : Aug 6 6 10 11 6 9 5 := Z 5 4 7 (V (U p1070)) (U (V (U p1073)))
lemma p1075 : Aug 6 10 11 20 12 9 0 := Z 0 9 11 (V (U p1068)) (V p1074)
lemma p1076 : Aug 10 11 12 32 33 0 0 := Z 0 12 20 (V (U p1056)) (V (U p1075))
lemma p1077 : Aug 11 12 20 65 0 0 0 := Z 0 33 32 (V (U p1045)) (V (U p1076))
lemma p1078 : Aug 4 5 6 1 15 1 7 := Z 7 1 0 (V (U p540)) (V (U p524))
lemma p1079 : Aug 5 6 8 2 2 14 14 := Z 14 1 1 (V (U p1078)) (V (U p1078))
lemma p1080 : Aug 3 4 6 1 1 10 3 := Z 3 1 0 (V p294) (V p287)
lemma p1081 : Aug 4 6 6 1 19 1 8 := Y 1 1 0 (U p1080) (U p449)
lemma p1082 : Aug 6 6 8 2 2 16 18 := Z 18 1 1 (V (U p1081)) (V (U p1081))
lemma p1083 : Aug 6 8 11 4 30 32 0 := Z 0 2 2 (V (U p1079)) (V (U p1082))
lemma p1084 : Aug 4 5 6 3 8 5 4 := Z 4 2 1 (V (U p463)) (V (U p1065))
lemma p1085 : Aug 4 5 6 2 9 2 8 := Z 8 0 2 (V (U p804)) (V (U p526))
lemma p1086 : Aug 5 6 8 5 7 12 6 := Z 6 3 2 (V (U p1084)) (V (U p1085))
lemma p1087 : Aug 2 4 6 2 5 3 1 := Z 1 1 1 (V p114) p340
lemma p1088 : Aug 4 4 6 3 4 8 2 := Z 2 1 2 (V (U p116)) (V p341)
lemma p1089 : Aug 4 6 6 5 11 2 3 := Y 2 2 3 (U p1087) (U p1088)
lemma p1090 : Aug 3 4 6 1 3 7 4 := Z 4 0 1 (V (U p96)) (V p527)
lemma p1091 : Aug 4 6 6 2 14 2 8 := Y 2 1 1 (U p1090) (U p1090)
lemma p1092 : Aug 6 6 8 7 5 10 9 := Z 9 5 2 (U (V (U p1089))) (V (U p1091))
lemma p1093 : Aug 6 8 11 12 22 15 0 := Z 0 5 7 (V (U p1086)) (V (U p1092))
lemma p1094 : Aug 8 11 12 16 47 0 18 := Z 18 4 12 (V (U p1083)) (V (U p1093))
lemma p1095 : Aug 3 4 5 1 6 8 0 := Z 0 1 0 (V (U p252)) (V (U p226))
lemma p1096 : Aug 4 5 6 2 16 0 5 := Z 5 1 1 (V (U p1095)) (V (U p1095))
lemma p1097 : Aug 2 3 4 0 0 0 6 := Z 6 0 0 (V p630) (V p630)
lemma p1098 : Aug 2 4 6 0 4 10 0 := Z 0 0 0 (V p1097) (V p286)
lemma p1099 : Aug 4 5 6 1 17 3 4 := Y 3 0 1 (U p1098) (U p1090)
lemma p1100 : Aug 5 6 8 3 3 9 15 := Z 15 2 1 (V (U p1096)) (V (U p1099))
lemma p1101 : Aug 2 4 6 1 4 3 3 := Z 3 1 0 (V p252) (V p209)
lemma p1102 : Aug 4 4 6 2 3 12 2 := Z 2 0 2 (V (U p229)) (V (U p217))
lemma p1103 : Aug 4 6 6 3 15 2 5 := Y 2 1 2 (U p1101) (U p1102)
lemma p1104 : Aug 2 2 6 0 1 5 2 := Z 2 0 0 p59 p28
lemma p1105 : Aug 2 4 6 0 13 1 3 := Z 3 0 0 (V (U p297)) p298
lemma p1106 : Aug 2 6 6 0 18 1 5 := Y 1 0 0 (U p1104) p1105
lemma p1107 : Aug 2 6 6 0 18 0 6 := Y 0 0 0 p447 p447
lemma p1108 : Aug 4 6 6 0 18 1 11 := X 18 0 0 p1106 p1107
lemma p1109 : Aug 6 6 8 3 3 16 15 := Z 15 3 0 (V (U p1103)) (V (U p1108))
lemma p1110 : Aug 6 8 11 6 25 30 0 := Z 0 3 3 (V (U p1100)) (V (U p1109))
lemma p1111 : Aug 2 4 5 2 7 2 0 := Z 0 1 1 (V (U p114)) (V p153)
lemma p1112 : Aug 4 5 6 3 10 1 6 := Z 6 2 1 (V (U p1111)) (V p801)
lemma p1113 : Aug 4 5 6 3 10 7 1 := Z 1 2 1 (V (U p295)) (V (U p155))
lemma p1114 : Aug 5 6 8 6 8 7 7 := Z 7 3 3 (V (U p1112)) (V (U p1113))
lemma p1115 : Aug 4 6 6 4 10 3 5 := Y 3 1 3 (U p973) (U p358)
lemma p1116 : Aug 6 6 8 8 6 10 6 := Z 6 4 4 (V (U p1115)) (V (U p1115))
lemma p1117 : Aug 6 8 11 14 17 13 0 := Z 0 6 8 (V (U p1114)) (V (U p1116))
lemma p1118 : Aug 8 11 12 20 43 0 11 := Z 11 6 14 (V (U p1110)) (V (U p1117))
lemma p1119 : Aug 11 12 16 36 0 29 27 := Z 27 16 20 (V (U p1094)) (V (U p1118))
lemma p1120 : Aug 2 3 5 1 5 4 0 := Z 0 0 1 (V (U p59)) (V p97)
lemma p1121 : Aug 2 5 7 1 15 0 4 := Z 4 1 0 (V p1120) (V p255)
lemma p1122 : Aug 2 3 5 0 9 4 0 := Z 0 0 0 (V (U p28)) (V p225)
lemma p1123 : Aug 2 4 5 0 7 4 2 := Z 2 0 0 (V p115) (V p96)
lemma p1124 : Aug 2 5 7 0 16 2 4 := Z 4 0 0 (V p1122) (V p1123)
lemma p1125 : Aug 4 5 7 1 15 2 8 := X 15 1 0 p1121 p1124
lemma p1126 : Aug 5 6 7 2 2 14 12 := Y 14 1 1 (U p1121) (U p1125)
lemma p1127 : Aug 3 3 6 0 1 11 3 := Z 3 0 0 (V p87) (V p272)
lemma p1128 : Aug 3 6 6 0 22 1 6 := Y 1 0 0 (U p1127) (U p1127)
lemma p1129 : Aug 2 4 6 0 3 6 3 := Z 3 0 0 (V p240) (V p241)
lemma p1130 : Aug 3 4 4 0 4 0 9 := Y 0 0 0 (U p1097) (U p289)
lemma p1131 : Aug 4 4 6 2 1 14 2 := Z 2 2 0 (V (U p217)) (V (U p1130))
lemma p1132 : Aug 4 6 6 2 20 1 5 := Y 1 0 2 (U p1129) (U p1131)
lemma p1133 : Aug 6 6 7 2 2 11 20 := Z 20 0 2 (V (U p1128)) (V (U p1132))
lemma p1134 : Aug 6 7 11 4 25 32 0 := Z 0 2 2 (V (U p1126)) (V (U p1133))
lemma p1135 : Aug 3 5 6 2 14 0 4 := Z 4 1 1 (V (U p509)) (V (U p509))
lemma p1136 : Aug 4 5 6 2 14 4 3 := Z 3 1 1 (V (U p551)) (V (U p551))
lemma p1137 : Aug 5 6 7 4 4 7 12 := Z 12 2 2 (V (U p1135)) (V (U p1136))
lemma p1138 : Aug 3 3 6 1 2 5 4 := Z 4 1 0 p179 p87
lemma p1139 : Aug 3 3 6 0 3 9 3 := Z 3 0 0 (V p451) (V p87)
lemma p1140 : Aug 3 6 6 1 14 2 7 := Y 2 1 0 (U p1138) (U p1139)
lemma p1141 : Aug 3 4 4 1 5 2 4 := Y 2 1 0 (U p93) (U p193)
lemma p1142 : Aug 4 4 6 2 3 9 4 := Z 4 1 1 (V (U p1141)) (V (U p518))
lemma p1143 : Aug 4 6 6 3 12 2 7 := Y 2 1 2 (U p1101) (U p1142)
lemma p1144 : Aug 6 6 7 4 4 14 11 := Z 11 1 3 (V (U p1140)) (V (U p1143))
lemma p1145 : Aug 6 7 11 8 21 23 0 := Z 0 4 4 (V (U p1137)) (V (U p1144))
lemma p1146 : Aug 7 11 12 12 55 0 17 := Z 17 4 8 (V (U p1134)) (V (U p1145))
lemma p1147 : Aug 4 5 6 1 12 1 9 := Z 9 0 1 (V (U p255)) (V p528)
lemma p1148 : Aug 5 5 6 2 5 11 7 := Z 7 1 1 (V (U p986)) (V (U p466))
lemma p1149 : Aug 5 6 9 3 6 16 10 := Z 10 1 2 (V (U p1147)) (V p1148)
lemma p1150 : Aug 2 4 6 2 3 4 1 := Z 1 1 1 (V p114) (V p314)
lemma p1151 : Aug 4 6 6 4 16 1 3 := Y 1 2 2 (U p1150) (U p1102)
lemma p1152 : Aug 6 6 9 6 3 11 14 := Z 14 4 2 (V (U p1151)) (V (U p1054))
lemma p1153 : Aug 6 9 11 9 27 24 0 := Z 0 3 6 (V (U p1149)) (V (U p1152))
lemma p1154 : Aug 5 6 9 5 3 11 11 := Z 11 1 4 (V (U p1078)) (V p1004)
lemma p1155 : Aug 4 6 6 0 18 2 10 := Y 2 0 0 (U p449) (U p449)
lemma p1156 : Aug 3 5 6 2 4 6 4 := Z 4 1 1 (V p465) (V p465)
lemma p1157 : Aug 3 5 6 1 5 9 3 := Z 3 1 0 (V (U p452)) (V p688)
lemma p1158 : Aug 5 6 6 3 15 3 7 := Y 3 2 1 (U p1156) (U p1157)
lemma p1159 : Aug 6 6 9 3 5 17 15 := Z 15 0 3 (V (U p1155)) (V (U p1158))
lemma p1160 : Aug 6 9 11 8 28 26 0 := Z 0 5 3 (V (U p1154)) (V (U p1159))
lemma p1161 : Aug 9 11 12 17 50 0 19 := Z 19 9 8 (V (U p1153)) (V (U p1160))
lemma p1162 : Aug 11 12 16 29 0 36 38 := Z 38 12 17 (V (U p1146)) (V (U p1161))
lemma p1163 : Aug 11 16 24 65 0 65 0 := Z 0 36 29 (V p1119) (V p1162)
lemma p1164 : Aug 11 24 32 130 0 0 0 := Z 0 65 65 (V p1163) (V p1163)
lemma p1165 : Aug 2 5 5 0 0 5 5 := Y 5 0 0 p259 p677
lemma p1166 : Aug 3 5 5 0 0 5 10 := Y 5 0 0 (U p659) p678
lemma p1167 : Aug 5 5 5 0 0 10 15 := X 0 0 0 p1165 p1166
lemma p1168 : Aug 5 5 10 0 0 30 10 := Z 10 0 0 (V p1167) (V p1167)
lemma p1169 : Aug 3 3 5 0 0 10 3 := Z 3 0 0 (V (U p29)) (V p272)
lemma p1170 : Aug 3 5 5 0 15 0 6 := Y 0 0 0 (U p677) (U p1169)
lemma p1171 : Aug 5 5 6 0 0 12 15 := Z 15 0 0 (V (U p1170)) (V (U p1170))
lemma p1172 : Aug 5 6 10 0 0 30 12 := Z 12 0 0 (V p1171) (V p1171)
lemma p1173 : Aug 5 10 11 0 0 22 30 := Z 30 0 0 (V p1168) (V p1172)
lemma p1174 : Aug 5 5 6 0 15 15 0 := Z 0 0 0 (U (V (U p1166))) (V (U p1166))
lemma p1175 : Aug 5 6 10 0 30 0 15 := Z 15 0 0 (V p1174) (V p1174)
lemma p1176 : Aug 3 5 6 0 0 6 10 := Z 10 0 0 (V p1169) (V p1169)
lemma p1177 : Aug 3 5 6 0 0 12 5 := Z 5 0 0 (V p678) (V p678)
lemma p1178 : Aug 5 6 6 0 18 0 15 := Y 0 0 0 (U p1176) (U p1177)
lemma p1179 : Aug 6 6 10 0 0 30 18 := Z 18 0 0 (V (U p1178)) (V (U p1178))
lemma p1180 : Aug 6 10 11 0 0 33 30 := Z 30 0 0 (V (U p1175)) (V p1179)
lemma p1181 : Aug 10 11 11 0 55 0 60 := Y 0 0 0 (U p1173) (U p1180)
lemma p1182 : Aug 5 5 5 0 1 9 15 := Z 15 0 0 (V (U p261)) (V (U p816))
lemma p1183 : Aug 5 5 6 0 1 11 15 := Z 15 0 0 (V (U p816)) (V (U p1170))
lemma p1184 : Aug 5 5 11 0 2 20 15 := Z 15 0 0 p1182 p1183
lemma p1185 : Aug 5 5 6 0 3 15 10 := Z 10 0 0 (V (U p649)) (V (U p809))
lemma p1186 : Aug 2 3 5 0 5 5 1 := Z 1 0 0 (V (U p59)) (V p68)
lemma p1187 : Aug 2 5 6 0 10 2 5 := Z 5 0 0 (V p1186) (V p1186)
lemma p1188 : Aug 4 5 6 0 10 4 10 := Z 10 0 0 (V (U p804)) (V (U p804))
lemma p1189 : Aug 5 6 6 0 6 10 15 := Y 10 0 0 (U p1187) (U p1188)
lemma p1190 : Aug 5 6 11 0 9 20 15 := Z 15 0 0 (V p1185) p1189
lemma p1191 : Aug 5 11 11 0 11 20 30 := Y 20 0 0 p1184 p1190
lemma p1192 : Aug 2 3 6 1 3 3 2 := Z 2 1 0 p97 p232
lemma p1193 : Aug 2 3 11 1 3 8 2 := Z 2 0 1 p677 p1192
lemma p1194 : Aug 3 4 7 2 14 1 2 := Z 2 1 1 (V (U p154)) p213
lemma p1195 : Aug 3 4 11 3 23 1 1 := Z 1 1 2 p213 p1194
lemma p1196 : Aug 3 6 11 4 31 0 3 := Y 0 1 3 (U p1193) p1195
lemma p1197 : Aug 2 4 5 2 0 3 2 := Z 2 1 1 (V p242) (V p252)
lemma p1198 : Aug 2 5 8 3 0 5 2 := Z 2 2 1 (V p1197) (V p253)
lemma p1199 : Aug 2 4 8 0 12 0 5 := Z 5 0 0 p842 p842
lemma p1200 : Aug 3 4 8 0 12 3 6 := Z 6 0 0 p275 p290
lemma p1201 : Aug 4 5 8 0 3 12 11 := Y 12 0 0 (U p1199) (U p1200)
lemma p1202 : Aug 5 6 8 3 17 0 13 := Y 0 3 0 (U p1198) (U p1201)
lemma p1203 : Aug 3 4 6 1 1 7 5 := Z 5 0 1 (V (U p151)) p527
lemma p1204 : Aug 4 6 6 2 17 0 8 := Y 0 1 1 (U p1080) (U p1203)
lemma p1205 : Aug 6 6 8 4 0 16 15 := Z 15 2 2 (V (U p1204)) (V (U p1204))
lemma p1206 : Aug 6 8 11 7 0 28 13 := Z 13 3 4 (V (U p1202)) (V p1205)
lemma p1207 : Aug 6 11 11 11 0 16 24 := Z 24 4 7 (V (U p1196)) (V p1206)
lemma p1208 : Aug 11 11 11 11 0 44 46 := X 0 0 11 p1191 (V p1207)
lemma p1209 : Aug 11 11 21 11 0 106 44 := Z 44 0 11 (V (U p1181)) (V p1208)
lemma p1210 : Aug 5 6 6 2 0 12 13 := Z 13 0 2 (V (U p257)) (V (U p450))
lemma p1211 : Aug 5 6 10 2 0 22 13 := Z 13 0 2 (V (U p514)) p1210
lemma p1212 : Aug 2 4 6 0 10 1 4 := Z 4 0 0 (V p209) (V p517)
lemma p1213 : Aug 2 6 6 0 15 1 6 := Y 1 0 0 (U p1104) p1212
lemma p1214 : Aug 2 3 6 0 6 0 4 := Z 4 0 0 p29 p29
lemma p1215 : Aug 2 6 6 0 15 0 7 := Y 0 0 0 p1214 p447
lemma p1216 : Aug 4 6 6 0 15 1 13 := X 15 0 0 p1213 p1215
lemma p1217 : Aug 6 6 6 0 1 15 20 := Y 15 0 0 (U p1215) (U p1216)
lemma p1218 : Aug 6 6 10 0 2 33 15 := Z 15 0 0 (V (U p1216)) (V p1217)
lemma p1219 : Aug 6 10 11 2 55 28 0 := Z 0 2 0 (V (U p1211)) (V (U p1218))
lemma p1220 : Aug 10 11 12 4 56 0 53 := Z 53 2 2 (V (U p1219)) (V (U p1219))
lemma p1221 : Aug 3 5 6 1 11 3 5 := Z 5 1 0 (V p465) (V (U p523))
lemma p1222 : Aug 3 5 6 0 12 0 9 := Z 9 0 0 (V p523) (V p523)
lemma p1223 : Aug 5 6 6 1 3 11 14 := Y 11 1 0 (U p1221) (U p1222)
lemma p1224 : Aug 5 6 11 1 3 29 11 := Z 11 0 1 (V p1171) (V p1223)
lemma p1225 : Aug 2 3 6 2 6 0 1 := Z 1 1 1 p97 p97
lemma p1226 : Aug 3 6 6 3 1 5 6 := Y 5 2 1 (U p1225) p1203
lemma p1227 : Aug 3 6 6 0 4 6 10 := Y 6 0 0 p205 p205
lemma p1228 : Aug 6 6 6 3 1 12 15 := X 1 3 0 (V p1226) p1227
lemma p1229 : Aug 6 6 11 3 1 27 15 := Z 15 0 3 (V (U p1178)) p1228
lemma p1230 : Aug 6 11 11 4 56 0 26 := Y 0 1 3 (U p1224) (U p1229)
lemma p1231 : Aug 11 11 12 8 0 52 52 := Z 52 4 4 (V (U p1230)) (V (U p1230))
lemma p1232 : Aug 11 12 21 12 0 105 48 := Z 48 4 8 (V (U p1220)) (V p1231)
lemma p1233 : Aug 11 21 23 23 0 92 94 := Z 94 11 12 (V p1209) (V p1232)
lemma p1234 : Aug 11 23 42 46 0 188 69 := Z 69 23 23 (V p1233) (V p1233)
lemma p1235 : Aug 11 42 46 92 0 138 142 := Z 142 46 46 (V p1234) (V p1234)
lemma p1236 : Aug 11 11 22 22 0 92 33 := Z 33 11 11 (V p1208) (V p1208)
lemma p1237 : Aug 2 5 6 1 3 5 3 := Z 3 0 1 (V p645) (V p483)
lemma p1238 : Aug 3 3 5 0 2 8 3 := Z 3 0 0 (V (U p68)) (V p87)
lemma p1239 : Aug 3 5 6 0 4 6 8 := Z 8 0 0 (V p1238) (V p1238)
lemma p1240 : Aug 5 5 6 1 3 11 11 := X 3 1 0 p1237 p1239
lemma p1241 : Aug 3 5 6 2 10 0 6 := Z 6 1 1 (V p509) (V p509)
lemma p1242 : Aug 5 6 6 2 0 10 15 := Y 10 0 2 (U p1222) (U p1241)
lemma p1243 : Aug 5 6 11 3 3 26 9 := Z 9 1 2 (V p1240) (V p1242)
lemma p1244 : Aug 1 6 6 0 18 0 3 := matrix_leaf (by decide)
lemma p1245 : Aug 3 6 6 0 18 1 8 := X 18 0 0 p1244 p1106
lemma p1246 : Aug 5 6 6 0 18 1 14 := X 18 0 0 p1107 p1245
lemma p1247 : Aug 2 2 6 1 1 4 1 := Z 1 1 0 p11 p28
lemma p1248 : Aug 2 4 6 1 2 4 3 := Z 3 1 0 (V p252) (V p237)
lemma p1249 : Aug 2 6 6 2 3 3 4 := Y 3 1 1 p1247 p1248
lemma p1250 : Aug 2 4 6 0 8 2 4 := Z 4 0 0 (V p209) (V p209)
lemma p1251 : Aug 4 4 6 1 2 7 8 := Z 8 1 0 (V (U p328)) p843
lemma p1252 : Aug 4 6 6 1 4 7 12 := Y 7 0 1 (U p1250) p1251
lemma p1253 : Aug 6 6 6 3 2 11 15 := X 2 2 1 (V p1249) p1252
lemma p1254 : Aug 6 6 11 3 3 25 15 := Z 15 0 3 (V (U p1246)) p1253
lemma p1255 : Aug 6 11 11 6 51 0 24 := Y 0 3 3 (U p1243) (U p1254)
lemma p1256 : Aug 11 11 12 12 0 48 45 := Z 45 6 6 (V (U p1255)) (V (U p1255))
lemma p1257 : Aug 11 12 22 24 0 90 36 := Z 36 12 12 (V p1256) (V p1256)
lemma p1258 : Aug 11 22 23 46 0 69 68 := Z 68 22 24 (V p1236) (V p1257)
lemma p1259 : Aug 11 23 43 69 0 162 46 := Z 46 23 46 (V p1233) (V p1258)
lemma p1260 : Aug 11 43 46 138 0 92 93 := Z 93 69 69 (V p1259) (V p1259)
lemma p1261 : Aug 11 46 85 230 0 235 0 := Z 0 92 138 (V p1235) (V p1260)
lemma p1262 : Aug 11 21 24 24 0 96 93 := Z 93 12 12 (V p1232) (V p1232)
lemma p1263 : Aug 11 24 42 48 0 186 72 := Z 72 24 24 (V p1262) (V p1262)
lemma p1264 : Aug 11 42 47 94 0 141 140 := Z 140 46 48 (V p1234) (V p1263)
lemma p1265 : Aug 2 4 6 0 2 5 4 := Z 4 0 0 (V p289) (V p237)
lemma p1266 : Aug 4 5 6 0 14 2 9 := Y 2 0 0 (U p1265) (U p449)
lemma p1267 : Aug 5 6 10 2 2 22 12 := Z 12 0 2 (V (U p1266)) (V p1210)
lemma p1268 : Aug 2 3 6 1 6 5 0 := Z 0 1 0 (V p97) (V p68)
lemma p1269 : Aug 3 3 6 0 7 9 1 := Z 1 0 0 (U (V (U p87))) (V (U p223))
lemma p1270 : Aug 3 5 6 1 14 6 1 := Y 6 1 0 (U p1268) (U p1269)
lemma p1271 : Aug 3 5 6 0 15 9 0 := Z 0 0 0 (V (U p678)) (V (U p1169))
lemma p1272 : Aug 5 6 6 1 15 1 14 := Z 14 1 0 (V (U p1270)) (V (U p1271))
lemma p1273 : Aug 6 6 10 2 2 28 14 := Z 14 1 1 (V (U p1272)) (V (U p1272))
lemma p1274 : Aug 6 10 11 4 50 26 0 := Z 0 2 2 (V (U p1267)) (V (U p1273))
lemma p1275 : Aug 10 11 12 8 52 0 46 := Z 46 4 4 (V (U p1274)) (V (U p1274))
lemma p1276 : Aug 11 12 21 16 0 98 44 := Z 44 8 8 (V (U p1275)) (V p1231)
lemma p1277 : Aug 11 21 24 32 0 88 82 := Z 82 16 16 (V p1276) (V p1276)
lemma p1278 : Aug 11 12 22 20 0 97 40 := Z 40 8 12 (V p1231) (V p1256)
lemma p1279 : Aug 11 22 24 40 0 80 77 := Z 77 20 20 (V p1278) (V p1278)
lemma p1280 : Aug 11 24 43 72 0 159 48 := Z 48 32 40 (V p1277) (V p1279)
lemma p1281 : Aug 11 43 47 141 0 94 90 := Z 90 69 72 (V p1259) (V p1280)
lemma p1282 : Aug 11 47 85 235 0 230 0 := Z 0 94 141 (V p1264) (V p1281)
lemma p1283 : Aug 11 85 93 465 0 0 0 := Z 0 230 235 (V p1261) (V p1282)
lemma p1284 : Aug 3 5 6 4 4 4 2 := Z 2 2 2 (V p1060) (V p1060)
lemma p1285 : Aug 5 6 6 5 13 3 4 := Y 3 4 1 (U p1284) (U p1014)
lemma p1286 : Aug 6 6 10 8 8 9 10 := Z 10 3 5 (V (U p1013)) (U (V (U p1285)))
lemma p1287 : Aug 6 10 12 17 17 19 0 := Z 0 9 8 (V (U p1037)) (V p1286)
lemma p1288 : Aug 3 3 5 2 1 5 2 := Z 2 1 1 (V (U p97)) p1059
lemma p1289 : Aug 3 5 6 5 3 2 2 := Z 2 3 2 (V p34) (V p1288)
lemma p1290 : Aug 5 6 6 6 11 2 4 := Y 2 1 5 (U p1014) (U p1289)
lemma p1291 : Aug 2 3 3 1 5 0 1 := Y 0 0 1 (U p58) (U p37)
lemma p1292 : Aug 3 3 3 1 1 1 5 := Z 5 0 1 (V (U p221)) (U (V (U p1291)))
lemma p1293 : Aug 3 3 5 1 1 3 5 := Z 5 0 1 (V (U p225)) p1292
lemma p1294 : Aug 3 5 6 2 5 8 2 := Z 2 1 1 (V (U p452)) (V p1293)
lemma p1295 : Aug 5 6 6 3 14 4 7 := Y 4 2 1 (U p1294) (U p1012)
lemma p1296 : Aug 6 6 10 9 8 9 8 := Z 8 6 3 (U (V (U p1290))) (V (U p1295))
lemma p1297 : Aug 6 10 12 17 17 18 0 := Z 0 9 8 (V (U p1296)) (V p1286)
lemma p1298 : Aug 10 12 12 34 37 0 0 := Y 0 17 17 (U p1287) (U p1297)
lemma p1299 : Aug 3 3 6 1 3 6 3 := Z 3 1 0 p1059 p451
lemma p1300 : Aug 3 3 6 3 2 4 1 := Z 1 1 2 (V (U p43)) p98
lemma p1301 : Aug 3 6 6 4 5 3 4 := Y 3 1 3 p1299 p1300
lemma p1302 : Aug 3 3 6 1 3 4 4 := Z 4 1 0 (U p179) p87
lemma p1303 : Aug 3 3 6 0 4 4 5 := Z 5 0 0 p87 (U p87)
lemma p1304 : Aug 3 6 6 1 8 3 9 := Y 3 1 0 (U p1302) p1303
lemma p1305 : Aug 6 6 6 5 4 6 13 := X 4 4 1 p1301 p1304
lemma p1306 : Aug 6 6 11 10 8 9 8 := Z 8 5 5 (U (V (U p1285))) p1305
lemma p1307 : Aug 1 2 3 0 3 2 0 := matrix_leaf (by decide)
lemma p1308 : Aug 2 3 3 0 5 0 3 := Z 3 0 0 (V (U p1307)) (V p67)
lemma p1309 : Aug 3 3 5 0 3 4 5 := Z 5 0 0 (V (U p1308)) (U p87)
lemma p1310 : Aug 3 5 6 1 7 8 3 := Z 3 1 0 (V (U p452)) (V p1309)
lemma p1311 : Aug 5 6 6 3 14 5 6 := Y 5 2 1 (U p1034) (U p1310)
lemma p1312 : Aug 3 3 6 3 1 3 2 := Z 2 0 3 p87 p33
lemma p1313 : Aug 3 3 6 0 6 6 3 := Z 3 0 0 p692 p692
lemma p1314 : Aug 3 6 6 3 7 3 5 := Y 3 3 0 p1312 p1313
lemma p1315 : Aug 3 3 6 3 2 6 0 := Z 0 3 0 (V p33) (V p451)
lemma p1316 : Aug 3 3 6 0 1 5 6 := Z 6 0 0 p223 p272
lemma p1317 : Aug 3 6 6 3 7 2 6 := Y 2 3 0 (U p1315) p1316
lemma p1318 : Aug 6 6 6 6 4 5 11 := X 4 3 3 p1314 p1317
lemma p1319 : Aug 6 6 11 9 10 10 8 := Z 8 3 6 (V (U p1311)) (U p1318)
lemma p1320 : Aug 6 11 12 19 18 16 0 := Z 0 10 9 (V p1306) (V p1319)
lemma p1321 : Aug 3 6 6 2 8 2 8 := Y 2 1 1 (U p1302) (U p1302)
lemma p1322 : Aug 6 6 6 5 5 5 13 := X 5 3 2 p1314 p1321
lemma p1323 : Aug 6 6 11 9 9 10 9 := Z 9 4 5 (V (U p1036)) p1322
lemma p1324 : Aug 2 6 6 3 6 2 2 := Y 2 1 2 p1247 p1087
lemma p1325 : Aug 3 4 6 2 4 2 5 := Z 5 1 1 (V p94) (V p94)
lemma p1326 : Aug 3 4 6 1 5 4 5 := Z 5 1 0 (V p154) (V p274)
lemma p1327 : Aug 4 6 6 3 6 3 10 := Y 3 2 1 (U p1325) (U p1326)
lemma p1328 : Aug 6 6 6 6 3 5 12 := X 3 3 3 p1324 p1327
lemma p1329 : Aug 6 6 11 9 9 9 9 := Z 9 3 6 (V (U p1013)) (U p1328)
lemma p1330 : Aug 6 11 12 18 19 18 0 := Z 0 9 9 (V (U p1323)) (V p1329)
lemma p1331 : Aug 11 12 12 37 34 0 0 := Y 0 19 18 (U p1320) (U p1330)
lemma p1332 : Aug 12 12 21 71 0 0 0 := Z 0 34 37 (V (U p1298)) (V (U p1331))
lemma p1333 : Aug 3 3 6 2 3 4 3 := Z 3 1 1 p1023 p179
lemma p1334 : Aug 3 3 6 1 4 5 3 := Z 3 1 0 p82 p451
lemma p1335 : Aug 3 6 6 3 7 3 6 := Y 3 2 1 p1333 p1334
lemma p1336 : Aug 3 6 6 2 8 3 7 := Y 3 1 1 p1302 (U p1334)
lemma p1337 : Aug 6 6 6 5 5 6 13 := X 5 3 2 p1335 p1336
lemma p1338 : Aug 6 6 11 9 9 11 9 := Z 9 4 5 (V (U p1036)) p1337
lemma p1339 : Aug 6 11 12 18 21 18 0 := Z 0 9 9 (V (U p1338)) (V (U p1323))
lemma p1340 : Aug 3 5 6 4 6 4 1 := Z 1 2 2 (V p83) (V p83)
lemma p1341 : Aug 5 6 7 6 14 3 4 := Z 4 4 2 (V (U p1340)) (V (U p983))
lemma p1342 : Aug 4 6 6 2 8 4 10 := Y 4 1 1 (U p1326) (U p1326)
lemma p1343 : Aug 6 6 7 5 7 15 5 := Z 5 3 2 (V (U p1314)) (V (U p1342))
lemma p1344 : Aug 6 7 11 11 10 9 9 := Z 9 6 5 (V (U p1341)) (V p1343)
lemma p1345 : Aug 2 3 4 1 5 2 1 := Z 1 1 0 (V (U p10)) (V (U p56))
lemma p1346 : Aug 3 4 5 2 4 3 4 := Z 4 1 1 (V (U p1345)) (V p360)
lemma p1347 : Aug 2 3 4 0 6 3 1 := Z 1 0 0 (V (U p59)) (V (U p416))
lemma p1348 : Aug 3 4 5 1 5 3 5 := Z 5 0 1 (V (U p1347)) (V p360)
lemma p1349 : Aug 4 5 6 3 6 9 3 := Z 3 2 1 (V (U p1346)) (V (U p1348))
lemma p1350 : Aug 5 6 7 5 16 5 4 := Z 4 2 3 (V (U p1032)) (V (U p1349))
lemma p1351 : Aug 4 4 4 0 3 4 9 := Y 4 0 0 (U p666) (U p346)
lemma p1352 : Aug 4 4 6 1 4 5 8 := Z 8 1 0 (V (U p328)) p1351
lemma p1353 : Aug 4 6 6 2 8 3 11 := Y 3 1 1 (U p1101) (U p1352)
lemma p1354 : Aug 6 6 7 5 6 16 5 := Z 5 3 2 (V (U p1314)) (V (U p1353))
lemma p1355 : Aug 6 7 11 10 11 9 11 := Z 11 5 5 (V (U p1350)) (V p1354)
lemma p1356 : Aug 7 11 12 21 18 20 0 := Z 0 11 10 (V (U p1344)) (V (U p1355))
lemma p1357 : Aug 11 12 13 39 38 0 0 := Z 0 18 21 (V (U p1339)) (V (U p1356))
lemma p1358 : Aug 6 6 11 9 9 11 8 := Z 8 3 6 (V (U p1295)) (U p1318)
lemma p1359 : Aug 6 11 12 18 20 17 0 := Z 0 9 9 (V p1329) (V (U p1358))
lemma p1360 : Aug 4 5 6 3 6 9 2 := Z 2 2 1 (V (U p99)) (V (U p443))
lemma p1361 : Aug 5 6 7 5 16 4 4 := Z 4 2 3 (V (U p1032)) (V (U p1360))
lemma p1362 : Aug 6 7 11 10 10 9 11 := Z 11 5 5 (V (U p1361)) (V p1354)
lemma p1363 : Aug 7 11 12 20 18 22 0 := Z 0 10 10 (V (U p1362)) (V (U p1362))
lemma p1364 : Aug 11 12 13 38 39 0 0 := Z 0 18 20 (V (U p1359)) (V (U p1363))
lemma p1365 : Aug 12 13 22 77 0 0 0 := Z 0 39 38 (V (U p1357)) (V (U p1364))
lemma p1366 : Aug 3 4 6 1 9 7 1 := Z 1 1 0 (V (U p294)) (V (U p274))
lemma p1367 : Aug 4 4 6 2 4 8 4 := Z 4 1 1 (V (U p1141)) (V (U p1141))
lemma p1368 : Aug 4 6 7 3 11 5 7 := Z 7 1 2 (V (U p1366)) (V p1367)
lemma p1369 : Aug 3 5 6 4 12 0 1 := Z 1 1 3 (V (U p735)) (V (U p34))
lemma p1370 : Aug 2 4 6 0 10 7 0 := Z 0 0 0 (V p286) (V p151)
lemma p1371 : Aug 3 4 6 0 10 9 1 := Z 1 0 0 (V (U p226)) (V (U p228))
lemma p1372 : Aug 4 5 6 0 16 10 1 := Y 10 0 0 (U p1370) (U p1371)
lemma p1373 : Aug 5 6 7 4 10 2 12 := Z 12 4 0 (V (U p1369)) (V (U p1372))
lemma p1374 : Aug 6 7 9 7 7 19 7 := Z 7 3 4 (V (U p1368)) (V (U p1373))
lemma p1375 : Aug 7 9 12 14 38 14 0 := Z 0 7 7 (V (U p1374)) (V (U p1374))
lemma p1376 : Aug 9 12 14 28 28 0 24 := Z 24 14 14 (V (U p1375)) (V (U p1375))
lemma p1377 : Aug 3 5 6 1 13 3 4 := Z 4 1 0 (V (U p735)) (V p693)
lemma p1378 : Aug 4 5 6 2 12 8 1 := Z 1 1 1 (V (U p281)) (V (U p281))
lemma p1379 : Aug 5 6 7 3 11 5 11 := Z 11 1 2 (V (U p1377)) (V (U p1378))
lemma p1380 : Aug 6 7 10 7 7 23 7 := Z 7 4 3 (V (U p1373)) (V (U p1379))
lemma p1381 : Aug 7 10 12 14 46 14 0 := Z 0 7 7 (V (U p1380)) (V (U p1380))
lemma p1382 : Aug 10 12 14 28 28 0 32 := Z 32 14 14 (V (U p1381)) (V (U p1381))
lemma p1383 : Aug 12 14 19 56 0 56 0 := Z 0 28 28 (V (U p1376)) (V (U p1382))
lemma p1384 : Aug 12 19 28 112 0 0 0 := Z 0 56 56 (V p1383) (V p1383)
lemma p1385 : Aug 3 5 5 1 3 5 6 := Y 5 0 1 (U p646) p465
lemma p1386 : Aug 5 5 6 2 11 11 2 := Z 2 1 1 (U (V (U p1385))) (V (U p1385))
lemma p1387 : Aug 3 5 5 3 4 2 4 := Y 2 1 2 (U p996) p88
lemma p1388 : Aug 5 5 6 6 5 7 1 := Z 1 3 3 (V (U p998)) (V (U p1387))
lemma p1389 : Aug 5 6 10 8 16 3 5 := Z 5 2 6 (V p1386) (V p1388)
lemma p1390 : Aug 1 5 6 1 20 0 0 := matrix_leaf (by decide)
lemma p1391 : Aug 2 4 6 0 6 9 0 := Z 0 0 0 (V p1097) (V p151)
lemma p1392 : Aug 3 4 6 0 6 12 1 := Z 1 0 0 (V (U p226)) (V (U p226))
lemma p1393 : Aug 4 5 6 0 21 6 1 := Y 6 0 0 (U p1391) (U p1392)
lemma p1394 : Aug 5 5 6 1 6 20 1 := Y 20 1 0 (U p1390) (U p1393)
lemma p1395 : Aug 5 6 10 3 31 8 4 := Z 4 2 1 (V (U p1148)) (V (U p1394))
lemma p1396 : Aug 5 10 12 11 47 9 0 := Z 0 8 3 (V p1389) (V p1395)
lemma p1397 : Aug 4 5 6 4 8 6 1 := Z 1 2 2 (V (U p99)) (V (U p99))
lemma p1398 : Aug 5 5 6 5 7 7 2 := Z 2 3 2 (U (V (U p1387))) (V (U p1027))
lemma p1399 : Aug 5 6 9 9 13 3 3 := Z 3 4 5 (V (U p1397)) (V p1398)
lemma p1400 : Aug 5 5 6 2 10 12 2 := Z 2 1 1 (V (U p1385)) (V (U p1385))
lemma p1401 : Aug 5 6 9 4 18 3 10 := Z 10 2 2 (V (U p1378)) (V p1400)
lemma p1402 : Aug 6 9 10 13 6 13 9 := Z 9 9 4 (V (U p1399)) (V (U p1401))
lemma p1403 : Aug 3 4 5 0 7 6 3 := Z 3 0 0 (V (U p193)) (V (U p183))
lemma p1404 : Aug 4 5 6 1 14 3 6 := Z 6 1 0 (V (U p1095)) (V (U p1403))
lemma p1405 : Aug 3 5 5 1 3 4 7 := Y 4 0 1 (U p659) p452
lemma p1406 : Aug 5 5 6 2 9 13 2 := Z 2 1 1 (V (U p1385)) (V (U p1405))
lemma p1407 : Aug 5 6 9 3 12 8 12 := Z 12 1 2 (V (U p1404)) (V p1406)
lemma p1408 : Aug 3 4 5 0 4 12 0 := Z 0 0 0 (V (U p1097)) (V (U p287))
lemma p1409 : Aug 4 5 6 1 16 5 3 := Z 3 1 0 (V (U p155)) (V (U p1408))
lemma p1410 : Aug 3 5 5 1 3 3 8 := Y 3 1 0 (U p396) p688
lemma p1411 : Aug 5 5 6 2 7 15 2 := Z 2 1 1 (V (U p1405)) (V (U p1410))
lemma p1412 : Aug 5 6 9 3 12 5 14 := Z 14 1 2 (V (U p1409)) (V p1411)
lemma p1413 : Aug 6 9 10 6 13 26 9 := Z 9 3 3 (V (U p1407)) (V (U p1412))
lemma p1414 : Aug 9 10 12 19 39 18 0 := Z 0 13 6 (V (U p1402)) (V (U p1413))
lemma p1415 : Aug 10 12 14 30 27 0 28 := Z 28 11 19 (V (U p1396)) (V (U p1414))
lemma p1416 : Aug 3 5 6 2 10 6 1 := Z 1 1 1 (V (U p465)) (V (U p465))
lemma p1417 : Aug 5 6 7 7 9 3 5 := Z 5 2 5 (V (U p1416)) (V (U p985))
lemma p1418 : Aug 3 5 6 0 16 6 2 := Z 2 0 0 (V (U p1238)) (V (U p1238))
lemma p1419 : Aug 5 6 7 0 16 3 16 := Z 16 0 0 (V (U p1418)) (V (U p1372))
lemma p1420 : Aug 6 7 10 7 6 21 9 := Z 9 7 0 (V (U p1417)) (V (U p1419))
lemma p1421 : Aug 3 3 5 0 3 12 0 := Z 0 0 0 (V (U p631)) (V (U p272))
lemma p1422 : Aug 3 5 6 2 15 3 1 := Z 1 0 2 (V (U p1421)) (V (U p88))
lemma p1423 : Aug 4 4 5 0 2 13 4 := Z 4 0 0 (V (U p346)) (V (U p229))
lemma p1424 : Aug 4 5 6 0 17 8 2 := Z 2 0 0 (V (U p656)) (V (U p1423))
lemma p1425 : Aug 5 6 7 2 11 3 15 := Z 15 2 0 (V (U p1422)) (V (U p1424))
lemma p1426 : Aug 3 5 6 2 13 3 2 := Z 2 0 2 (V (U p1000)) (V (U p398))
lemma p1427 : Aug 4 5 6 2 13 6 2 := Z 2 0 2 (V (U p588)) (V (U p295))
lemma p1428 : Aug 5 6 7 4 9 4 11 := Z 11 2 2 (V (U p1426)) (V (U p1427))
lemma p1429 : Aug 6 7 10 6 7 26 7 := Z 7 2 4 (V (U p1425)) (V (U p1428))
lemma p1430 : Aug 7 10 12 13 47 16 0 := Z 0 7 6 (V (U p1420)) (V (U p1429))
lemma p1431 : Aug 10 12 14 27 30 0 33 := Z 33 14 13 (V (U p1381)) (V (U p1430))
lemma p1432 : Aug 12 14 20 57 0 61 0 := Z 0 30 27 (V (U p1415)) (V (U p1431))
lemma p1433 : Aug 4 4 6 1 8 13 0 := Z 0 1 0 (V (U p767)) (V (U p441))
lemma p1434 : Aug 4 4 4 0 3 3 10 := Z 10 0 0 (U (V (U p440))) (V (U p440))
lemma p1435 : Aug 4 4 6 1 5 13 2 := Z 2 1 0 (V (U p314)) (V p1434)
lemma p1436 : Aug 4 6 8 2 13 2 12 := Z 12 1 1 (V p1433) (V p1435)
lemma p1437 : Aug 3 4 6 2 4 8 1 := Z 1 0 2 (V p226) (V (U p98))
lemma p1438 : Aug 3 4 6 1 5 7 3 := Z 3 1 0 (V p294) (V p587)
lemma p1439 : Aug 4 6 6 3 15 3 4 := Y 3 2 1 (U p1437) (U p1438)
lemma p1440 : Aug 6 6 8 6 5 9 12 := Z 12 3 3 (V (U p1439)) (V (U p1103))
lemma p1441 : Aug 6 8 10 8 7 24 7 := Z 7 2 6 (V (U p1436)) (V p1440)
lemma p1442 : Aug 4 5 6 2 11 4 5 := Z 5 1 1 (V (U p1095)) (V (U p1065))
lemma p1443 : Aug 4 5 6 2 11 10 0 := Z 0 0 2 (V (U p657)) (V (U p636))
lemma p1444 : Aug 5 6 8 4 14 5 9 := Z 9 2 2 (V (U p1442)) (V (U p1443))
lemma p1445 : Aug 4 5 6 1 14 9 1 := Z 1 1 0 (V (U p957)) (V (U p657))
lemma p1446 : Aug 5 6 8 3 15 3 12 := Z 12 2 1 (V (U p1427)) (V (U p1445))
lemma p1447 : Aug 6 8 10 7 8 21 11 := Z 11 4 3 (V (U p1444)) (V (U p1446))
lemma p1448 : Aug 8 10 12 15 45 18 0 := Z 0 8 7 (V (U p1441)) (V (U p1447))
lemma p1449 : Aug 10 12 15 29 32 0 31 := Z 31 14 15 (V (U p1381)) (V (U p1448))
lemma p1450 : Aug 4 4 6 2 9 9 0 := Z 0 1 1 (U (V (U p527))) (V (U p527))
lemma p1451 : Aug 3 4 6 2 4 5 3 := Z 3 0 2 (V p183) (V p98)
lemma p1452 : Aug 4 6 6 3 9 3 8 := Y 3 2 1 (U p1451) (U p1326)
lemma p1453 : Aug 4 6 10 5 18 3 6 := Z 6 2 3 (V p1450) p1452
lemma p1454 : Aug 5 6 6 4 12 2 8 := Y 2 2 2 (U p1156) (U p1156)
lemma p1455 : Aug 6 6 10 8 5 15 8 := Z 8 4 4 (V (U p1070)) (V (U p1454))
lemma p1456 : Aug 6 10 10 13 8 10 14 := Y 10 5 8 (U p1453) p1455
lemma p1457 : Aug 5 5 6 2 4 12 7 := Z 7 1 1 (V (U p466)) (V (U p466))
lemma p1458 : Aug 5 6 10 4 14 9 10 := Z 10 2 2 (V p1457) (V p1400)
lemma p1459 : Aug 5 6 10 4 14 4 13 := Z 13 2 2 (V p1411) (V p1411)
lemma p1460 : Aug 6 10 10 8 13 10 23 := Y 10 4 4 (U p1458) (U p1459)
lemma p1461 : Aug 10 10 12 21 20 37 0 := Z 0 13 8 (V (U p1456)) (V (U p1460))
lemma p1462 : Aug 10 12 15 32 29 0 26 := Z 26 11 21 (V (U p1396)) (V p1461)
lemma p1463 : Aug 12 15 20 61 0 57 0 := Z 0 29 32 (V (U p1449)) (V (U p1462))
lemma p1464 : Aug 12 20 29 118 0 0 0 := Z 0 57 61 (V p1432) (V p1463)
lemma p1465 : Aug 5 6 6 3 15 5 5 := Y 5 2 1 (U p1034) (U p1014)
lemma p1466 : Aug 6 6 11 8 10 10 10 := Z 10 3 5 (V (U p1465)) p1322
lemma p1467 : Aug 1 3 3 0 2 1 2 := matrix_leaf (by decide)
lemma p1468 : Aug 2 3 3 0 2 2 3 := Y 2 0 0 (U p19) p59
lemma p1469 : Aug 3 3 3 0 2 3 5 := X 2 0 0 p1467 p1468
lemma p1470 : Aug 3 3 6 1 4 4 4 := Z 4 1 0 (U p179) p1469
lemma p1471 : Aug 3 6 6 2 7 3 8 := Y 3 1 1 p1470 p1302
lemma p1472 : Aug 3 4 6 2 6 2 4 := Z 4 1 1 (V p154) (V p154)
lemma p1473 : Aug 3 4 6 1 7 4 4 := Z 4 0 1 (V (U p96)) p1141
lemma p1474 : Aug 4 6 6 3 6 5 8 := Y 5 2 1 (U p1472) (U p1473)
lemma p1475 : Aug 6 6 7 5 8 16 4 := Z 4 2 3 (V (U p1471)) (V (U p1474))
lemma p1476 : Aug 6 7 11 10 12 8 11 := Z 11 5 5 (V (U p1361)) (V p1475)
lemma p1477 : Aug 6 11 13 18 22 21 0 := Z 0 8 10 (V p1466) (V p1476)
lemma p1478 : Aug 2 3 6 1 6 1 2 := Z 2 1 0 p97 p68
lemma p1479 : Aug 3 6 6 3 5 4 5 := Y 4 1 2 (U p1478) p1451
lemma p1480 : Aug 3 4 6 0 6 3 7 := Z 7 0 0 (V (U p216)) p229
lemma p1481 : Aug 4 6 6 1 7 5 12 := Y 5 1 0 (U p1326) (U p1480)
lemma p1482 : Aug 6 6 7 4 9 17 4 := Z 4 3 1 (V (U p1479)) (V (U p1481))
lemma p1483 : Aug 6 7 11 9 13 8 12 := Z 12 5 4 (V (U p1361)) (V p1482)
lemma p1484 : Aug 3 5 7 2 7 6 4 := Z 4 1 1 (V p465) (V p618)
lemma p1485 : Aug 4 4 5 2 3 4 6 := Z 6 0 2 (V (U p298)) (U (V (U p175)))
lemma p1486 : Aug 4 5 7 3 6 12 2 := Z 2 1 2 (V (U p443)) (V (U p1485))
lemma p1487 : Aug 5 7 7 5 18 4 6 := Y 4 2 3 (U p1484) (U p1486)
lemma p1488 : Aug 3 3 6 0 4 6 4 := Z 4 0 0 p451 p451
lemma p1489 : Aug 3 6 7 2 10 9 2 := Z 2 0 2 (V (U p1488)) (V p1325)
lemma p1490 : Aug 2 3 3 1 1 2 2 := Y 2 0 1 (U p66) p10
lemma p1491 : Aug 3 3 4 1 4 5 1 := Z 1 1 0 (V (U p1490)) (V (U p1468))
lemma p1492 : Aug 3 4 6 3 6 3 2 := Z 2 2 1 (V p98) (V (U p1491))
lemma p1493 : Aug 4 4 6 3 3 6 4 := Z 4 1 2 (V (U p357)) p352
lemma p1494 : Aug 4 6 7 6 6 6 3 := Z 3 3 3 (V (U p1492)) (V p1493)
lemma p1495 : Aug 6 7 7 8 15 4 5 := Y 4 2 6 (U p1489) (U p1494)
lemma p1496 : Aug 7 7 11 13 9 10 10 := Z 10 5 8 (V (U p1487)) (U (V (U p1495)))
lemma p1497 : Aug 7 11 13 22 18 22 0 := Z 0 9 13 (V (U p1483)) (V (U p1496))
lemma p1498 : Aug 11 13 13 40 43 0 0 := Y 0 18 22 (U p1477) (U p1497)
lemma p1499 : Aug 3 3 6 3 3 3 1 := Z 1 1 2 (V (U p43)) p44
lemma p1500 : Aug 3 6 6 3 5 3 6 := Y 3 3 0 p1499 p205
lemma p1501 : Aug 3 6 6 3 5 2 7 := Y 2 3 0 (U p1300) p1316
lemma p1502 : Aug 6 6 6 6 2 5 13 := X 2 3 3 p1500 p1501
lemma p1503 : Aug 2 3 6 0 3 4 3 := Z 3 0 0 p68 p232
lemma p1504 : Aug 2 6 6 1 6 3 5 := Y 3 1 0 p1192 p1503
lemma p1505 : Aug 2 4 6 1 6 2 3 := Z 3 1 0 (V p93) (V p209)
lemma p1506 : Aug 4 4 6 1 3 6 8 := Z 8 1 0 (V (U p844)) p1351
lemma p1507 : Aug 4 6 6 2 5 5 11 := Y 5 1 1 (U p1505) p1506
lemma p1508 : Aug 6 6 6 3 4 8 16 := X 4 1 2 p1504 p1507
lemma p1509 : Aug 6 6 12 9 9 10 10 := Z 10 6 3 (U p1502) p1508
lemma p1510 : Aug 6 7 12 9 15 9 12 := Z 12 5 4 (V p1354) (V p1482)
lemma p1511 : Aug 6 12 13 18 25 22 0 := Z 0 9 9 (V (U p1509)) (V p1510)
lemma p1512 : Aug 2 4 6 0 7 4 3 := Z 3 0 0 (V p296) p666
lemma p1513 : Aug 4 6 6 1 7 6 11 := Y 6 0 1 (U p1512) p1506
lemma p1514 : Aug 6 6 7 4 11 15 4 := Z 4 3 1 (U (V (U p1479))) (V (U p1513))
lemma p1515 : Aug 3 3 6 3 0 8 0 := Z 0 3 0 (V p33) (V p272)
lemma p1516 : Aug 3 3 6 0 3 3 6 := Z 6 0 0 (U p223) p223
lemma p1517 : Aug 3 6 6 3 11 0 6 := Y 0 3 0 (U p1515) p1516
lemma p1518 : Aug 4 4 6 5 2 4 2 := Z 2 1 4 (V (U p357)) p195
lemma p1519 : Aug 4 6 6 7 7 0 3 := Y 0 2 5 (U p1087) (U p1518)
lemma p1520 : Aug 6 6 7 10 0 9 4 := Z 4 3 7 (V (U p1517)) (V (U p1519))
lemma p1521 : Aug 6 7 12 14 11 8 5 := Z 5 4 10 (V p1514) (V p1520)
lemma p1522 : Aug 3 3 6 0 2 4 6 := Z 6 0 0 p223 p223
lemma p1523 : Aug 3 6 7 2 8 10 2 := Z 2 0 2 (V p1522) (V p1472)
lemma p1524 : Aug 3 4 6 4 6 1 1 := Z 1 1 3 (V (U p459)) p336
lemma p1525 : Aug 4 4 4 2 1 5 5 := X 1 1 1 (V p314) p314
lemma p1526 : Aug 4 4 6 3 2 7 4 := Z 4 1 2 (V (U p357)) p1525
lemma p1527 : Aug 4 6 7 7 3 5 3 := Z 3 4 3 (V (U p1524)) (V p1526)
lemma p1528 : Aug 6 7 7 9 15 1 5 := Y 1 2 7 (U p1523) (U p1527)
lemma p1529 : Aug 3 6 7 1 6 11 4 := Z 4 0 1 (V p1316) (V p1326)
lemma p1530 : Aug 3 4 6 0 10 3 5 := Z 5 0 0 (V (U p96)) p313
lemma p1531 : Aug 4 4 4 0 2 7 7 := X 2 0 0 (V p241) p241
lemma p1532 : Aug 4 4 6 1 3 9 6 := Z 6 1 0 (V (U p357)) p1531
lemma p1533 : Aug 4 6 7 1 6 11 9 := Z 9 0 1 (V (U p1530)) (V p1532)
lemma p1534 : Aug 6 7 7 2 22 5 13 := Y 5 1 1 (U p1529) (U p1533)
lemma p1535 : Aug 7 7 12 11 10 14 13 := Z 13 9 2 (U (V (U p1528))) (V (U p1534))
lemma p1536 : Aug 7 12 13 25 18 18 0 := Z 0 14 11 (V (U p1521)) (V p1535)
lemma p1537 : Aug 12 13 13 43 40 0 0 := Y 0 18 25 (U p1511) (U p1536)
lemma p1538 : Aug 13 13 23 83 0 0 0 := Z 0 40 43 (V (U p1498)) (V (U p1537))
lemma p1539 : Aug 3 3 6 2 4 4 3 := Z 3 1 1 p1023 p1023
lemma p1540 : Aug 3 6 6 3 8 3 6 := Y 3 2 1 p1539 p1334
lemma p1541 : Aug 3 4 6 2 4 4 4 := Z 4 1 1 (V p360) (V p360)
lemma p1542 : Aug 4 6 6 3 8 3 9 := Y 3 2 1 (U p1541) (U p1326)
lemma p1543 : Aug 6 6 7 6 6 15 5 := Z 5 3 3 (V (U p1540)) (V (U p1542))
lemma p1544 : Aug 6 7 12 11 12 10 10 := Z 10 6 5 (V p1543) (V p1354)
lemma p1545 : Aug 3 3 6 0 5 7 3 := Z 3 0 0 p692 (V p451)
lemma p1546 : Aug 3 6 7 2 9 6 5 := Z 5 0 2 (V p1545) (V p1451)
lemma p1547 : Aug 3 4 6 1 4 5 5 := Z 5 1 0 (V p360) (V p274)
lemma p1548 : Aug 4 4 6 2 3 3 8 := Z 8 1 1 (U (V (U p492))) (V (U p492))
lemma p1549 : Aug 4 6 7 3 8 13 2 := Z 2 1 2 (V (U p1547)) (V p1548)
lemma p1550 : Aug 6 7 7 5 19 6 7 := Y 6 2 3 (U p1546) (U p1549)
lemma p1551 : Aug 3 4 6 2 6 3 4 := Z 4 1 1 (V p391) (V p154)
lemma p1552 : Aug 4 6 7 5 7 8 3 := Z 3 2 3 (V (U p1551)) (V p358)
lemma p1553 : Aug 6 7 7 7 17 5 5 := Y 5 2 5 (U p1489) (U p1552)
lemma p1554 : Aug 7 7 12 12 11 12 12 := Z 12 5 7 (V (U p1550)) (V (U p1553))
lemma p1555 : Aug 7 12 13 23 22 22 0 := Z 0 11 12 (V (U p1544)) (V (U p1554))
lemma p1556 : Aug 6 7 12 10 12 10 11 := Z 11 5 5 (V p1354) (V p1354)
lemma p1557 : Aug 3 6 7 2 8 9 3 := Z 3 1 1 (V p1302) (V p1326)
lemma p1558 : Aug 3 4 4 0 8 2 4 := Y 2 0 0 (U p237) (U p237)
lemma p1559 : Aug 4 4 6 2 3 6 6 := Z 6 0 2 (V (U p1558)) (V (U p175))
lemma p1560 : Aug 4 6 7 3 7 10 5 := Z 5 1 2 (V (U p1473)) (V p1559)
lemma p1561 : Aug 6 7 7 5 19 5 8 := Y 5 2 3 (U p1557) (U p1560)
lemma p1562 : Aug 7 7 12 12 10 13 12 := Z 12 5 7 (V (U p1561)) (V (U p1553))
lemma p1563 : Aug 7 12 13 22 23 23 0 := Z 0 10 12 (V (U p1556)) (V (U p1562))
lemma p1564 : Aug 12 13 14 45 45 0 0 := Z 0 23 22 (V (U p1555)) (V (U p1563))
lemma p1565 : Aug 13 14 24 90 0 0 0 := Z 0 45 45 (V (U p1564)) (V (U p1564))
lemma p1566 : Aug 3 4 5 0 6 3 6 := Z 6 0 0 (V (U p517)) (V p274)
lemma p1567 : Aug 4 5 6 2 5 10 4 := Z 4 0 2 (V (U p1566)) (V (U p467))
lemma p1568 : Aug 4 6 9 3 12 6 9 := Z 9 1 2 (V p982) (V p1567)
lemma p1569 : Aug 3 5 5 0 5 4 8 := Y 4 0 0 (U p690) p688
lemma p1570 : Aug 2 3 3 1 2 0 3 := Y 0 0 1 (U p329) (U p37)
lemma p1571 : Aug 2 3 5 1 4 0 3 := Z 3 0 1 (V p90) p1570
lemma p1572 : Aug 3 5 5 2 3 3 6 := Y 3 1 1 (U p1571) p452
lemma p1573 : Aug 5 5 6 2 7 14 3 := Z 3 0 2 (V (U p1569)) (V (U p1572))
lemma p1574 : Aug 5 6 9 4 11 6 12 := Z 12 2 2 (V (U p1136)) (V p1573)
lemma p1575 : Aug 6 9 9 7 12 8 21 := Y 8 3 4 (U p1568) (U p1574)
lemma p1576 : Aug 4 4 7 1 11 12 1 := Z 1 1 0 (U (V (U p527))) (V (U p505))
lemma p1577 : Aug 3 4 5 1 7 1 5 := Z 5 0 1 (V (U p517)) (V p154)
lemma p1578 : Aug 4 5 7 6 3 6 2 := Z 2 1 5 (V (U p1577)) (V p337)
lemma p1579 : Aug 4 7 9 7 15 3 5 := Z 5 1 6 (V (U p1576)) (V p1578)
lemma p1580 : Aug 4 4 5 1 2 9 5 := Z 5 0 1 (V (U p376)) (V (U p518))
lemma p1581 : Aug 4 5 7 2 15 9 1 := Z 1 1 1 (V (U p281)) (V (U p1580))
lemma p1582 : Aug 2 3 3 0 2 1 4 := Y 1 0 0 (U p329) (U p59)
lemma p1583 : Aug 2 3 5 0 4 1 4 := Z 4 0 0 (V p90) p1582
lemma p1584 : Aug 3 5 5 1 5 3 7 := Y 3 0 1 (U p1583) (U p452)
lemma p1585 : Aug 5 5 7 3 8 14 3 := Z 3 1 2 (V (U p1584)) (V (U p1066))
lemma p1586 : Aug 5 7 9 5 17 4 12 := Z 12 2 3 (V (U p1581)) (V p1585)
lemma p1587 : Aug 7 9 9 12 7 10 17 := Y 10 7 5 (U p1579) (U p1586)
lemma p1588 : Aug 9 9 13 19 18 38 0 := Z 0 7 12 (V (U p1575)) (V (U p1587))
lemma p1589 : Aug 4 5 6 3 11 5 2 := Z 2 2 1 (V (U p99)) (V (U p551))
lemma p1590 : Aug 5 5 6 3 7 11 3 := Z 3 1 2 (V (U p576)) (V (U p1066))
lemma p1591 : Aug 5 6 9 6 12 5 8 := Z 8 3 3 (V (U p1589)) (V p1590)
lemma p1592 : Aug 6 9 9 9 9 9 17 := Y 9 3 6 (U p984) (U p1591)
lemma p1593 : Aug 4 4 7 1 9 14 1 := Z 1 1 0 (V (U p310)) (V (U p505))
lemma p1594 : Aug 4 7 9 4 15 3 11 := Z 11 1 3 (V p1593) (V p1486)
lemma p1595 : Aug 4 5 5 1 7 3 9 := Y 3 0 1 (U p497) (U p155)
lemma p1596 : Aug 5 5 7 3 5 14 5 := Z 5 2 1 (V (U p453)) (V (U p1595))
lemma p1597 : Aug 5 7 9 5 14 6 12 := Z 12 2 3 (V (U p1581)) (V p1596)
lemma p1598 : Aug 7 9 9 9 9 10 23 := Y 10 4 5 (U p1594) (U p1597)
lemma p1599 : Aug 9 9 13 18 19 40 0 := Z 0 9 9 (V (U p1592)) (V (U p1598))
lemma p1600 : Aug 9 13 18 37 78 0 0 := Z 0 19 18 (V (U p1588)) (V (U p1599))
lemma p1601 : Aug 3 4 5 0 3 9 3 := Z 3 0 0 (V (U p193)) (V p226)
lemma p1602 : Aug 4 5 6 1 15 7 2 := Z 2 1 0 (V (U p281)) (V (U p1601))
lemma p1603 : Aug 5 5 6 2 8 14 2 := Z 2 1 1 (V (U p1405)) (V (U p1405))
lemma p1604 : Aug 5 6 9 3 15 4 13 := Z 13 1 2 (V (U p1602)) (V p1603)
lemma p1605 : Aug 6 9 9 6 8 12 22 := Y 12 3 3 (U p984) (U p1604)
lemma p1606 : Aug 4 7 9 6 15 3 7 := Z 7 1 5 (V p1576) (V p461)
lemma p1607 : Aug 4 5 5 0 15 1 7 := X 15 0 0 p815 p261
lemma p1608 : Aug 4 5 7 1 19 10 0 := Z 0 1 0 (V (U p253)) (V p1607)
lemma p1609 : Aug 3 4 5 0 5 4 6 := Z 6 0 0 (V (U p1347)) (V p274)
lemma p1610 : Aug 4 5 5 0 4 5 12 := Y 5 0 0 (U p633) (U p1609)
lemma p1611 : Aug 5 5 7 1 9 19 3 := Z 3 1 0 (V (U p1405)) (V (U p1610))
lemma p1612 : Aug 5 7 9 2 19 3 18 := Z 18 1 1 (V (U p1608)) (V p1611)
lemma p1613 : Aug 7 9 9 8 6 13 25 := Y 13 6 2 (U p1606) (U p1612)
lemma p1614 : Aug 9 9 13 14 25 47 0 := Z 0 6 8 (V (U p1605)) (V (U p1613))
lemma p1615 : Aug 2 5 6 0 10 8 0 := Z 0 0 0 (V p659) (V p659)
lemma p1616 : Aug 2 3 6 1 9 3 0 := Z 0 1 0 (V p97) p222
lemma p1617 : Aug 3 3 6 0 6 10 1 := Z 1 0 0 (V (U p87)) (V (U p87))
lemma p1618 : Aug 3 5 6 1 9 9 1 := Y 9 1 0 (U p1616) p1617
lemma p1619 : Aug 5 5 6 1 9 17 1 := X 9 0 1 p1615 p1618
lemma p1620 : Aug 5 6 9 6 24 1 4 := Z 4 5 1 (V (U p100)) (V (U p1619))
lemma p1621 : Aug 4 4 5 0 2 3 12 := Z 12 0 0 (V (U p477)) (V (U p478))
lemma p1622 : Aug 4 5 6 1 5 15 2 := Z 2 1 0 (V (U p483)) (V p1621)
lemma p1623 : Aug 5 6 9 3 27 9 3 := Z 3 1 2 (V (U p1622)) (V (U p1457))
lemma p1624 : Aug 6 9 10 9 10 7 21 := Z 21 6 3 (V (U p1620)) (V (U p1623))
lemma p1625 : Aug 3 4 5 0 3 4 7 := Z 7 0 0 (V (U p216)) (V p228)
lemma p1626 : Aug 3 4 4 3 7 0 0 := Y 0 3 0 (U p234) (U p491)
lemma p1627 : Aug 4 4 5 3 0 3 7 := Z 7 0 3 (V (U p212)) (V (U p1626))
lemma p1628 : Aug 4 5 7 3 7 14 0 := Z 0 0 3 (V (U p1625)) (V (U p1627))
lemma p1629 : Aug 5 5 7 4 6 10 5 := Z 5 1 3 (V (U p986)) (V (U p468))
lemma p1630 : Aug 5 7 9 7 24 5 3 := Z 3 3 4 (V (U p1628)) (V (U p1629))
lemma p1631 : Aug 3 4 5 0 5 5 5 := Z 5 0 0 (V (U p96)) (V p183)
lemma p1632 : Aug 2 4 4 0 6 2 3 := Y 2 0 0 p115 (U p145)
lemma p1633 : Aug 4 4 5 1 4 7 5 := Z 5 0 1 (V (U p1632)) (V (U p1141))
lemma p1634 : Aug 4 5 7 1 12 10 4 := Z 4 0 1 (V (U p1631)) (V (U p1633))
lemma p1635 : Aug 2 2 5 1 0 4 1 := Z 1 0 1 p27 p37
lemma p1636 : Aug 2 5 5 2 0 3 3 := Y 3 1 1 p1635 p687
lemma p1637 : Aug 5 5 5 0 2 8 15 := Z 15 0 0 (V (U p815)) (V (U p816))
lemma p1638 : Aug 5 5 7 2 11 18 0 := Z 0 2 0 (V (U p1636)) (V (U p1637))
lemma p1639 : Aug 5 7 9 3 28 4 10 := Z 10 1 2 (V (U p1634)) (V (U p1638))
lemma p1640 : Aug 7 9 10 10 9 13 21 := Z 21 7 3 (V (U p1630)) (V (U p1639))
lemma p1641 : Aug 9 10 13 19 20 42 0 := Z 0 9 10 (V (U p1624)) (V (U p1640))
lemma p1642 : Aug 9 13 19 33 45 0 28 := Z 28 14 19 (V p1614) (V p1641)
lemma p1643 : Aug 4 5 6 2 9 8 3 := Z 3 1 1 (V (U p551)) (V (U p443))
lemma p1644 : Aug 4 6 9 4 16 5 6 := Z 6 2 2 (V p848) (V p1643)
lemma p1645 : Aug 5 6 9 5 15 4 9 := Z 9 3 2 (V (U p1589)) (V p1400)
lemma p1646 : Aug 6 9 9 9 9 11 15 := Y 11 4 5 (U p1644) (U p1645)
lemma p1647 : Aug 4 4 7 2 9 9 2 := Z 2 0 2 (V (U p667)) (U (V (U p352)))
lemma p1648 : Aug 3 4 4 1 5 3 3 := Y 3 1 0 (U p135) (U p209)
lemma p1649 : Aug 4 4 5 1 5 6 5 := Z 5 0 1 (V (U p1632)) (V (U p1648))
lemma p1650 : Aug 4 5 7 2 8 9 5 := Z 5 1 1 (V (U p1065)) (V p1649)
lemma p1651 : Aug 4 7 9 4 17 7 7 := Z 7 2 2 (V p1647) (V p1650)
lemma p1652 : Aug 4 5 7 2 17 6 2 := Z 2 0 2 (V (U p588)) (V (U p977))
lemma p1653 : Aug 3 5 5 2 1 3 7 := Y 3 0 2 (U p659) p88
lemma p1654 : Aug 2 4 5 0 8 1 4 := Z 4 0 0 (V p753) (V p209)
lemma p1655 : Aug 4 5 5 1 2 7 9 := Y 7 0 1 (U p1654) (U p1577)
lemma p1656 : Aug 5 5 7 3 10 16 0 := Z 0 2 1 (V (U p1653)) (V (U p1655))
lemma p1657 : Aug 5 7 9 5 16 2 14 := Z 14 2 3 (V (U p1652)) (V p1656)
lemma p1658 : Aug 7 9 9 9 9 12 21 := Y 12 4 5 (U p1651) (U p1657)
lemma p1659 : Aug 9 9 13 18 23 36 0 := Z 0 9 9 (V (U p1646)) (V (U p1658))
lemma p1660 : Aug 5 6 9 6 21 5 3 := Z 3 3 3 (V (U p1360)) (V (U p622))
lemma p1661 : Aug 4 4 5 1 0 6 9 := Z 9 0 1 (V (U p212)) (V (U p213))
lemma p1662 : Aug 4 5 6 1 4 11 6 := Z 6 0 1 (V (U p1123)) (V p1661)
lemma p1663 : Aug 5 5 6 2 3 13 7 := Z 7 1 1 (V (U p466)) (V (U p932))
lemma p1664 : Aug 5 6 9 3 24 13 2 := Z 2 1 2 (V (U p1662)) (V (U p1663))
lemma p1665 : Aug 6 9 10 9 18 5 18 := Z 18 6 3 (V (U p1660)) (V (U p1664))
lemma p1666 : Aug 4 4 5 2 5 7 2 := Z 2 0 2 (V (U p197)) (V (U p421))
lemma p1667 : Aug 4 5 7 5 9 4 2 := Z 2 3 2 (V (U p460)) (V (U p1666))
lemma p1668 : Aug 4 7 9 7 20 4 2 := Z 2 2 5 (V (U p458)) (V p1667)
lemma p1669 : Aug 4 4 6 2 4 5 6 := Z 6 0 2 (V (U p1558)) (U (V (U p175)))
lemma p1670 : Aug 4 6 7 4 10 9 2 := Z 2 2 2 (V (U p1451)) (V (U p1669))
lemma p1671 : Aug 3 5 6 3 7 3 3 := Z 3 2 1 (V (U p508)) (V p465)
lemma p1672 : Aug 3 4 5 2 6 3 2 := Z 2 1 1 (V (U p135)) (V (U p154))
lemma p1673 : Aug 4 5 6 4 6 4 4 := Z 4 2 2 (V (U p1672)) (V (U p1672))
lemma p1674 : Aug 5 6 7 7 7 7 3 := Z 3 3 4 (V (U p1671)) (V (U p1673))
lemma p1675 : Aug 6 7 9 11 16 5 3 := Z 3 4 7 (V (U p1670)) (V (U p1674))
lemma p1676 : Aug 7 9 10 18 9 5 9 := Z 9 7 11 (V (U p1668)) (V (U p1675))
lemma p1677 : Aug 9 10 13 27 10 27 0 := Z 0 9 18 (V (U p1665)) (V (U p1676))
lemma p1678 : Aug 9 13 19 45 33 0 9 := Z 9 18 27 (V p1659) (V p1677)
lemma p1679 : Aug 13 18 19 78 0 0 37 := Y 0 33 45 (U p1642) (U p1678)
lemma p1680 : Aug 13 18 28 115 0 0 0 := Z 0 37 78 (V (U p1600)) p1679
lemma p1681 : Aug 4 5 6 1 12 7 4 := Z 4 1 0 (V (U p551)) (V (U p1631))
lemma p1682 : Aug 5 6 8 3 17 4 10 := Z 10 2 1 (V (U p1443)) (V (U p1681))
lemma p1683 : Aug 3 4 6 2 2 8 2 := Z 2 1 1 (V p294) (V p294)
lemma p1684 : Aug 4 6 6 3 15 1 6 := Y 1 2 1 (U p1683) (U p1090)
lemma p1685 : Aug 6 6 8 3 2 17 15 := Z 15 3 0 (V (U p1684)) (V (U p1108))
lemma p1686 : Aug 6 8 11 6 6 25 14 := Z 14 3 3 (V (U p1682)) (V p1685)
lemma p1687 : Aug 4 4 5 1 1 5 9 := Z 9 0 1 (V (U p212)) (V (U p492))
lemma p1688 : Aug 4 5 7 1 11 15 1 := Z 1 0 1 (V (U p657)) (V (U p1687))
lemma p1689 : Aug 5 7 8 2 30 2 10 := Z 10 1 1 (V (U p1688)) (V (U p1688))
lemma p1690 : Aug 3 4 6 1 3 4 6 := Z 6 1 0 (V p94) (V p228)
lemma p1691 : Aug 4 6 7 2 10 14 2 := Z 2 1 1 (V (U p1690)) (V (U p1506))
lemma p1692 : Aug 6 7 8 4 28 4 8 := Z 8 2 2 (V (U p1691)) (V (U p1691))
lemma p1693 : Aug 7 8 11 6 6 18 26 := Z 26 2 4 (V (U p1689)) (V (U p1692))
lemma p1694 : Aug 8 11 13 12 43 40 0 := Z 0 6 6 (V (U p1686)) (V (U p1693))
lemma p1695 : Aug 4 5 6 1 10 11 2 := Z 2 1 0 (V (U p281)) (V (U p1625))
lemma p1696 : Aug 5 6 9 3 24 4 8 := Z 8 1 2 (V (U p1695)) (V (U p1406))
lemma p1697 : Aug 4 6 6 1 13 2 11 := Y 2 0 1 (U p1129) (U p1251)
lemma p1698 : Aug 3 5 6 2 2 6 5 := Z 5 1 1 (V (U p280)) (V p281)
lemma p1699 : Aug 5 6 6 2 12 2 13 := Y 2 0 2 (U p1239) (U p1698)
lemma p1700 : Aug 6 6 9 3 4 24 11 := Z 11 1 2 (V (U p1697)) (V (U p1699))
lemma p1701 : Aug 6 9 11 6 8 19 21 := Z 21 3 3 (V (U p1696)) (V p1700)
lemma p1702 : Aug 4 4 5 1 2 4 9 := Z 9 0 1 (V (U p440)) (V (U p492))
lemma p1703 : Aug 4 5 7 1 13 12 2 := Z 2 0 1 (V (U p1601)) (V (U p1702))
lemma p1704 : Aug 4 5 5 1 2 4 12 := Y 4 0 1 (U p633) (U p443)
lemma p1705 : Aug 5 5 7 3 11 15 0 := Z 0 2 1 (U (V (U p1653))) (V (U p1704))
lemma p1706 : Aug 5 7 9 4 27 2 10 := Z 10 1 3 (V (U p1703)) (V (U p1705))
lemma p1707 : Aug 4 4 4 0 3 6 7 := Y 6 0 0 (U p1632) (U p376)
lemma p1708 : Aug 4 4 6 1 5 7 6 := Z 6 1 0 (U (V (U p357))) p1707
lemma p1709 : Aug 4 6 7 2 14 9 4 := Z 4 1 1 (V (U p1438)) (V (U p1708))
lemma p1710 : Aug 2 5 6 2 0 4 3 := Z 3 1 1 (V p687) (V p687)
lemma p1711 : Aug 5 5 6 0 2 10 15 := Z 15 0 0 (V (U p816)) (V (U p816))
lemma p1712 : Aug 5 6 7 2 14 18 0 := Z 0 2 0 (V (U p1710)) (V (U p1711))
lemma p1713 : Aug 6 7 9 4 27 4 12 := Z 12 2 2 (V (U p1709)) (V (U p1712))
lemma p1714 : Aug 7 9 11 8 6 22 23 := Z 23 4 4 (V (U p1706)) (V (U p1713))
lemma p1715 : Aug 9 11 13 14 41 44 0 := Z 0 6 8 (V (U p1701)) (V (U p1714))
lemma p1716 : Aug 11 13 17 26 84 0 29 := Z 29 12 14 (V (U p1694)) (V (U p1715))
lemma p1717 : Aug 13 17 22 52 0 58 58 := Z 58 26 26 (V (U p1716)) (V (U p1716))
lemma p1718 : Aug 5 6 9 4 21 5 7 := Z 7 2 2 (V (U p1643)) (V (U p1406))
lemma p1719 : Aug 4 4 6 1 2 10 6 := Z 6 1 0 (V (U p357)) (V p520)
lemma p1720 : Aug 4 6 6 2 14 1 9 := Y 1 1 1 (U p1248) (U p1719)
lemma p1721 : Aug 2 5 6 0 3 6 4 := Z 4 0 0 (V p645) (V p656)
lemma p1722 : Aug 3 4 5 0 10 0 6 := Z 6 0 0 (V (U p517)) (V p233)
lemma p1723 : Aug 4 5 6 1 2 9 9 := Z 9 1 0 (V (U p362)) (V (U p1722))
lemma p1724 : Aug 5 6 6 1 15 2 13 := Y 2 0 1 (U p1721) (U p1723)
lemma p1725 : Aug 6 6 9 3 3 22 13 := Z 13 2 1 (V (U p1720)) (V (U p1724))
lemma p1726 : Aug 6 9 11 7 8 20 18 := Z 18 4 3 (V (U p1718)) (V p1725)
lemma p1727 : Aug 4 5 7 3 8 9 3 := Z 3 1 2 (V (U p618)) (V p1485)
lemma p1728 : Aug 4 5 5 3 1 2 10 := Y 2 0 3 (U p633) (U p95)
lemma p1729 : Aug 5 5 7 4 7 16 0 := Z 0 1 3 (V (U p1385)) (V (U p1728))
lemma p1730 : Aug 5 7 9 7 25 3 4 := Z 4 3 4 (V (U p1727)) (V (U p1729))
lemma p1731 : Aug 3 4 6 0 4 9 4 := Z 4 0 0 (V p287) (V p587)
lemma p1732 : Aug 4 4 6 0 4 8 8 := Z 8 0 0 (V (U p1558)) (V (U p1558))
lemma p1733 : Aug 4 6 7 0 17 12 4 := Z 4 0 0 (V (U p1731)) (V (U p1732))
lemma p1734 : Aug 2 5 6 1 0 5 4 := Z 4 1 0 (V p687) (V p677)
lemma p1735 : Aug 5 6 7 1 16 19 0 := Z 0 1 0 (V (U p1734)) (V (U p1183))
lemma p1736 : Aug 6 7 9 1 31 4 16 := Z 16 0 1 (V (U p1733)) (V (U p1735))
lemma p1737 : Aug 7 9 11 8 7 20 24 := Z 24 7 1 (V (U p1730)) (V (U p1736))
lemma p1738 : Aug 9 11 13 15 40 42 0 := Z 0 7 8 (V (U p1726)) (V (U p1737))
lemma p1739 : Aug 11 13 18 29 86 0 26 := Z 26 15 14 (V (U p1738)) (V (U p1715))
lemma p1740 : Aug 13 18 22 58 0 52 57 := Z 57 29 29 (V (U p1739)) (V (U p1739))
lemma p1741 : Aug 13 22 35 110 0 115 0 := Z 0 52 58 (V p1717) (V p1740)
lemma p1742 : Aug 4 5 6 1 8 9 5 := Z 5 1 0 (V (U p618)) (V (U p1566))
lemma p1743 : Aug 4 5 6 1 8 15 0 := Z 0 1 0 (V (U p253)) (V (U p479))
lemma p1744 : Aug 5 6 8 2 24 5 7 := Z 7 1 1 (V (U p1742)) (V (U p1743))
lemma p1745 : Aug 4 4 6 2 1 8 6 := Z 6 0 2 (V (U p313)) (V (U p239))
lemma p1746 : Aug 4 6 6 3 12 0 9 := Y 0 1 2 (U p1248) (U p1745)
lemma p1747 : Aug 3 4 6 0 0 9 6 := Z 6 0 0 (V (U p151)) p512
lemma p1748 : Aug 3 4 6 0 0 6 8 := Z 8 0 0 (V p742) (V p742)
lemma p1749 : Aug 4 6 6 0 15 0 14 := Y 0 0 0 (U p1747) (U p1748)
lemma p1750 : Aug 6 6 8 3 0 23 12 := Z 12 3 0 (V (U p1746)) (V (U p1749))
lemma p1751 : Aug 6 8 11 5 5 19 21 := Z 21 2 3 (V (U p1744)) (V p1750)
lemma p1752 : Aug 2 4 7 0 14 7 0 := Z 0 0 0 (V p151) (V p282)
lemma p1753 : Aug 2 7 8 0 28 0 7 := Z 7 0 0 (V p1752) (V p1752)
lemma p1754 : Aug 3 4 7 1 11 8 1 := Z 1 0 1 (V (U p274)) (V p518)
lemma p1755 : Aug 3 4 7 0 16 9 0 := Z 0 0 0 (V (U p742)) (V p290)
lemma p1756 : Aug 3 7 8 1 27 1 8 := Z 8 1 0 (V p1754) (V p1755)
lemma p1757 : Aug 5 7 8 1 27 1 15 := X 27 0 1 p1753 p1756
lemma p1758 : Aug 4 6 7 2 13 12 2 := Z 2 1 1 (V (U p1090)) (V (U p1506))
lemma p1759 : Aug 6 7 8 4 24 4 11 := Z 11 2 2 (V (U p1758)) (V (U p1758))
lemma p1760 : Aug 7 8 11 5 5 26 23 := Z 23 1 4 (V (U p1757)) (V (U p1759))
lemma p1761 : Aug 8 11 13 10 45 44 0 := Z 0 5 5 (V (U p1751)) (V (U p1760))
lemma p1762 : Aug 4 4 5 0 1 9 8 := Z 8 0 0 (V (U p282)) (V (U p313))
lemma p1763 : Aug 4 5 6 1 13 11 0 := Z 0 1 0 (V (U p253)) (V (U p1762))
lemma p1764 : Aug 5 6 9 3 21 2 11 := Z 11 1 2 (V (U p1763)) (V p1400)
lemma p1765 : Aug 6 6 9 3 4 21 13 := Z 13 2 1 (V (U p1091)) (V (U p1724))
lemma p1766 : Aug 6 9 11 6 6 24 18 := Z 18 3 3 (V (U p1764)) (V p1765)
lemma p1767 : Aug 3 5 7 1 10 11 1 := Z 1 0 1 (V (U p1010)) (V p1577)
lemma p1768 : Aug 4 5 6 1 3 13 5 := Z 5 0 1 (V (U p620)) (V p1687)
lemma p1769 : Aug 5 6 7 2 22 9 2 := Z 2 1 1 (V (U p1053)) (V (U p1768))
lemma p1770 : Aug 5 7 9 3 33 3 8 := Z 8 1 2 (V (U p1767)) (V p1769)
lemma p1771 : Aug 3 4 6 0 2 6 7 := Z 7 0 0 (V p228) (V p228)
lemma p1772 : Aug 4 4 6 2 0 6 8 := Z 8 1 1 (V (U p213)) (V (U p213))
lemma p1773 : Aug 4 6 7 2 12 15 0 := Z 0 0 2 (V (U p1771)) (V (U p1772))
lemma p1774 : Aug 2 4 5 0 11 2 2 := Z 2 0 0 (V (U p145)) (V p216)
lemma p1775 : Aug 4 4 5 1 1 10 5 := Z 5 0 1 (V (U p842)) (V (U p518))
lemma p1776 : Aug 4 5 6 1 3 7 10 := Z 10 0 1 (V (U p1774)) (V p1775)
lemma p1777 : Aug 5 6 7 1 13 18 3 := Z 3 0 1 (V (U p1239)) (V (U p1776))
lemma p1778 : Aug 6 7 9 3 33 3 11 := Z 11 2 1 (V (U p1773)) (V (U p1777))
lemma p1779 : Aug 7 9 11 6 6 19 30 := Z 30 3 3 (V (U p1770)) (V (U p1778))
lemma p1780 : Aug 9 11 13 12 43 48 0 := Z 0 6 6 (V (U p1766)) (V (U p1779))
lemma p1781 : Aug 11 13 17 22 92 0 33 := Z 33 10 12 (V (U p1761)) (V (U p1780))
lemma p1782 : Aug 3 4 6 2 2 5 4 := Z 4 0 2 (V p274) (V p206)
lemma p1783 : Aug 4 6 6 3 12 1 8 := Y 1 2 1 (U p1782) (U p1090)
lemma p1784 : Aug 6 6 8 3 1 22 12 := Z 12 3 0 (V (U p1783)) (V (U p1749))
lemma p1785 : Aug 4 6 6 0 12 2 14 := Y 2 0 0 (U p1771) (U p1771)
lemma p1786 : Aug 6 6 8 3 5 22 9 := Z 9 3 0 (V (U p1452)) (V (U p1785))
lemma p1787 : Aug 6 8 12 6 6 21 19 := Z 19 3 3 (V p1784) (V p1786)
lemma p1788 : Aug 4 4 6 1 1 8 8 := Z 8 1 0 (V (U p844)) p843
lemma p1789 : Aug 4 6 7 1 17 13 1 := Z 1 0 1 (V (U p449)) (V (U p1788))
lemma p1790 : Aug 6 7 8 2 26 2 16 := Z 16 1 1 (V (U p1789)) (V (U p1789))
lemma p1791 : Aug 7 8 12 6 6 27 22 := Z 22 2 4 (V (U p1790)) (V (U p1759))
lemma p1792 : Aug 8 12 13 12 48 41 0 := Z 0 6 6 (V (U p1787)) (V (U p1791))
lemma p1793 : Aug 4 6 6 1 13 1 12 := Y 1 1 0 (U p1203) (U p1771)
lemma p1794 : Aug 6 6 9 3 3 25 11 := Z 11 1 2 (V (U p1793)) (V (U p1699))
lemma p1795 : Aug 6 9 12 6 6 22 22 := Z 22 3 3 (V p1794) (V p1794)
lemma p1796 : Aug 4 6 7 1 15 12 3 := Z 3 0 1 (V (U p1731)) (V (U p1506))
lemma p1797 : Aug 6 7 9 3 30 3 13 := Z 13 1 2 (V (U p1796)) (V (U p1712))
lemma p1798 : Aug 7 9 12 6 6 26 27 := Z 27 3 3 (V (U p1797)) (V (U p1797))
lemma p1799 : Aug 9 12 13 12 48 49 0 := Z 0 6 6 (V (U p1795)) (V (U p1798))
lemma p1800 : Aug 12 13 17 24 90 0 36 := Z 36 12 12 (V (U p1792)) (V (U p1799))
lemma p1801 : Aug 13 17 23 46 0 69 68 := Z 68 22 24 (V (U p1781)) (V (U p1800))
lemma p1802 : Aug 5 6 9 5 24 4 4 := Z 4 3 2 (V (U p1360)) (V (U p1411))
lemma p1803 : Aug 3 3 5 0 1 9 3 := Z 3 0 0 (V (U p29)) (V p87)
lemma p1804 : Aug 3 5 6 1 5 3 8 := Z 8 1 0 (V p735) (V p1803)
lemma p1805 : Aug 5 6 6 3 9 3 12 := Y 3 2 1 (U p1156) (U p1804)
lemma p1806 : Aug 6 6 9 3 5 26 9 := Z 9 0 3 (V (U p1785)) (V (U p1805))
lemma p1807 : Aug 6 9 11 8 9 13 21 := Z 21 5 3 (V (U p1802)) (V p1806)
lemma p1808 : Aug 4 4 5 2 6 6 2 := Z 2 0 2 (V (U p197)) (U (V (U p136)))
lemma p1809 : Aug 4 5 7 4 9 4 4 := Z 4 2 2 (V (U p1672)) (V p1808)
lemma p1810 : Aug 2 4 5 2 6 0 2 := Z 2 1 1 (V p8) (V p459)
lemma p1811 : Aug 4 5 5 3 1 5 7 := Y 5 2 1 (U p1810) (U p1577)
lemma p1812 : Aug 5 5 7 4 9 14 0 := Z 0 1 3 (V (U p1405)) (V (U p1811))
lemma p1813 : Aug 5 7 9 8 18 4 5 := Z 5 4 4 (V (U p1809)) (V (U p1812))
lemma p1814 : Aug 4 6 7 0 21 14 0 := Z 0 0 0 (V (U p1747)) (V (U p307))
lemma p1815 : Aug 3 5 6 0 5 9 5 := Z 5 0 0 (V p693) (V p678)
lemma p1816 : Aug 5 6 7 1 20 11 4 := Z 4 0 1 (V (U p1815)) (V (U p1662))
lemma p1817 : Aug 6 7 9 1 25 4 20 := Z 20 0 1 (V (U p1814)) (V (U p1816))
lemma p1818 : Aug 7 9 11 9 8 25 17 := Z 17 8 1 (V (U p1813)) (V (U p1817))
lemma p1819 : Aug 9 11 13 17 38 38 0 := Z 0 8 9 (V (U p1807)) (V (U p1818))
lemma p1820 : Aug 4 4 6 1 4 11 4 := Z 4 1 0 (V (U p116)) (V p771)
lemma p1821 : Aug 4 6 6 2 14 3 7 := Y 3 1 1 (U p1101) (U p1820)
lemma p1822 : Aug 5 6 6 1 15 3 12 := Y 3 1 0 (U p1053) (U p1239)
lemma p1823 : Aug 6 6 9 3 6 19 13 := Z 13 2 1 (V (U p1821)) (V (U p1822))
lemma p1824 : Aug 6 9 11 7 9 23 15 := Z 15 4 3 (V (U p1401)) (V p1823)
lemma p1825 : Aug 4 4 5 1 3 3 9 := Z 9 0 1 (V (U p440)) (U (V (U p492)))
lemma p1826 : Aug 4 5 7 1 10 13 3 := Z 3 0 1 (V (U p588)) (V p1825)
lemma p1827 : Aug 5 7 9 5 29 3 6 := Z 6 1 4 (V (U p1826)) (V (U p1729))
lemma p1828 : Aug 3 4 5 0 8 4 4 := Z 4 0 0 (V (U p209)) (V p587)
lemma p1829 : Aug 4 5 6 1 5 9 7 := Z 7 1 0 (V (U p1577)) (V (U p1828))
lemma p1830 : Aug 5 6 7 2 12 15 4 := Z 4 1 1 (V (U p1804)) (V (U p1829))
lemma p1831 : Aug 6 7 9 4 30 4 10 := Z 10 2 2 (V (U p1773)) (V (U p1830))
lemma p1832 : Aug 7 9 11 9 7 16 25 := Z 25 5 4 (V (U p1827)) (V (U p1831))
lemma p1833 : Aug 9 11 13 16 39 40 0 := Z 0 7 9 (V (U p1824)) (V (U p1832))
lemma p1834 : Aug 11 13 18 33 78 0 22 := Z 22 17 16 (V (U p1819)) (V (U p1833))
lemma p1835 : Aug 3 5 6 1 4 6 6 := Z 6 0 1 (V (U p263)) (V p281)
lemma p1836 : Aug 5 6 6 2 12 3 12 := Y 3 1 1 (U p1835) (U p1835)
lemma p1837 : Aug 6 6 9 6 6 17 8 := Z 8 4 2 (V (U p1115)) (V (U p1836))
lemma p1838 : Aug 6 9 12 12 12 16 11 := Z 11 6 6 (V p1837) (V p1837)
lemma p1839 : Aug 3 4 6 1 7 7 2 := Z 2 1 0 (V (U p94)) (V p226)
lemma p1840 : Aug 4 4 6 2 6 6 4 := Z 4 1 1 (V (U p1648)) (V (U p1648))
lemma p1841 : Aug 4 6 7 3 13 6 5 := Z 5 1 2 (V (U p1839)) (V p1840)
lemma p1842 : Aug 3 4 5 1 12 1 2 := Z 2 0 1 (V (U p491)) (V (U p94))
lemma p1843 : Aug 4 5 6 2 2 4 11 := Z 11 1 1 (V (U p1842)) (V (U p1842))
lemma p1844 : Aug 5 6 7 3 13 15 1 := Z 1 1 2 (V (U p1053)) (V (U p1843))
lemma p1845 : Aug 6 7 9 6 21 6 10 := Z 10 3 3 (V (U p1841)) (V (U p1844))
lemma p1846 : Aug 7 9 12 12 12 20 15 := Z 15 6 6 (V (U p1845)) (V (U p1845))
lemma p1847 : Aug 9 12 13 24 36 26 0 := Z 0 12 12 (V (U p1838)) (V (U p1846))
lemma p1848 : Aug 12 13 18 36 75 0 24 := Z 24 12 24 (V (U p1799)) (V (U p1847))
lemma p1849 : Aug 13 18 23 69 0 46 42 := Z 42 33 36 (V (U p1834)) (V (U p1848))
lemma p1850 : Aug 13 23 35 115 0 110 0 := Z 0 46 69 (V p1801) (V p1849)
lemma p1851 : Aug 13 35 45 225 0 0 0 := Z 0 110 115 (V p1741) (V p1850)
lemma p1852 : Aug 3 4 6 0 12 9 0 := Z 0 0 0 (V (U p287)) (V (U p742))
lemma p1853 : Aug 4 4 6 0 12 12 0 := Z 0 0 0 (V (U p512)) (V (U p512))
lemma p1854 : Aug 4 6 7 0 21 0 12 := Z 12 0 0 (V (U p1852)) (V p1853)
lemma p1855 : Aug 6 7 8 0 0 24 21 := Z 21 0 0 (V (U p1854)) (V (U p1854))
lemma p1856 : Aug 3 4 7 0 0 14 4 := Z 4 0 0 (V p287) (V p664)
lemma p1857 : Aug 4 4 4 0 0 8 8 := X 0 0 0 p511 p511
lemma p1858 : Aug 4 4 7 0 0 14 8 := Z 8 0 0 (V (U p290)) p1857
lemma p1859 : Aug 4 7 7 0 28 0 12 := Y 0 0 0 (U p1856) (U p1858)
lemma p1860 : Aug 7 7 8 0 0 24 28 := Z 28 0 0 (V (U p1859)) (V (U p1859))
lemma p1861 : Aug 7 8 13 0 48 49 0 := Z 0 0 0 (V (U p1855)) (V (U p1860))
lemma p1862 : Aug 4 4 6 0 10 14 0 := Z 0 0 0 (V (U p664)) (V (U p512))
lemma p1863 : Aug 4 6 8 0 20 0 14 := Z 14 0 0 (V p1862) (V p1862)
lemma p1864 : Aug 6 8 8 0 0 20 28 := Y 20 0 0 (U p1863) (U p1863)
lemma p1865 : Aug 4 4 7 0 14 14 0 := Z 0 0 0 (V (U p512)) (V (U p1857))
lemma p1866 : Aug 4 7 8 0 28 0 14 := Z 14 0 0 (V p1865) (V p1865)
lemma p1867 : Aug 7 8 8 0 0 28 28 := Y 28 0 0 (U p1866) (U p1866)
lemma p1868 : Aug 8 8 13 0 48 56 0 := Z 0 0 0 (V (U p1864)) (V (U p1867))
lemma p1869 : Aug 8 13 15 0 105 0 48 := Z 48 0 0 (V (U p1861)) (V (U p1868))
lemma p1870 : Aug 3 4 5 0 0 5 8 := Z 8 0 0 (V (U p962)) (V p742)
lemma p1871 : Aug 4 5 6 0 15 12 0 := Z 0 0 0 (V (U p288)) (V (U p1870))
lemma p1872 : Aug 5 6 7 0 21 0 15 := Z 15 0 0 (V (U p1271)) (V (U p1871))
lemma p1873 : Aug 6 7 9 0 0 27 21 := Z 21 0 0 (V (U p1854)) (V (U p1872))
lemma p1874 : Aug 3 5 7 0 0 14 5 := Z 5 0 0 (V p678) (V p1870)
lemma p1875 : Aug 4 5 7 0 0 14 10 := Z 10 0 0 (V (U p1722)) (V p291)
lemma p1876 : Aug 5 7 7 0 28 0 15 := Y 0 0 0 (U p1874) (U p1875)
lemma p1877 : Aug 7 7 9 0 0 27 28 := Z 28 0 0 (V (U p1859)) (V (U p1876))
lemma p1878 : Aug 7 9 13 0 54 49 0 := Z 0 0 0 (V (U p1873)) (V (U p1877))
lemma p1879 : Aug 4 6 8 0 24 0 12 := Z 12 0 0 (V p1853) (V p1853)
lemma p1880 : Aug 5 6 8 0 24 0 15 := Z 15 0 0 (V (U p1871)) (V (U p1871))
lemma p1881 : Aug 6 8 9 0 0 27 24 := Z 24 0 0 (V (U p1879)) (V (U p1880))
lemma p1882 : Aug 4 4 7 0 12 16 0 := Z 0 0 0 (V (U p664)) (V (U p1857))
lemma p1883 : Aug 4 7 8 0 32 0 12 := Z 12 0 0 (V (U p1882)) (V (U p1882))
lemma p1884 : Aug 4 5 7 0 15 16 0 := Z 0 0 0 (V (U p1870)) (V (U p291))
lemma p1885 : Aug 5 7 8 0 32 0 15 := Z 15 0 0 (V (U p1884)) (V (U p1884))
lemma p1886 : Aug 7 8 9 0 0 27 32 := Z 32 0 0 (V (U p1883)) (V (U p1885))
lemma p1887 : Aug 8 9 13 0 54 56 0 := Z 0 0 0 (V (U p1881)) (V (U p1886))
lemma p1888 : Aug 9 13 15 0 105 0 54 := Z 54 0 0 (V (U p1878)) (V (U p1887))
lemma p1889 : Aug 13 15 17 0 0 102 105 := Z 105 0 0 (V (U p1869)) (V (U p1888))
lemma p1890 : Aug 6 8 8 4 4 17 18 := Y 17 2 2 (U p773) (U p773)
lemma p1891 : Aug 4 7 8 2 22 2 11 := Z 11 1 1 (V p1576) (V p1576)
lemma p1892 : Aug 7 8 8 4 4 20 22 := Y 20 2 2 (U p1891) (U p1891)
lemma p1893 : Aug 8 8 13 8 37 40 0 := Z 0 4 4 (V (U p1890)) (V (U p1892))
lemma p1894 : Aug 8 13 16 8 93 0 40 := Z 40 0 8 (V (U p1868)) (V p1893)
lemma p1895 : Aug 4 6 8 2 16 0 12 := Z 12 1 1 (V p1433) (V p1433)
lemma p1896 : Aug 4 5 6 1 13 5 5 := Z 5 1 0 (V (U p618)) (V (U p817))
lemma p1897 : Aug 5 6 8 2 16 5 12 := Z 12 1 1 (V (U p1896)) (V (U p1763))
lemma p1898 : Aug 6 8 9 4 5 24 14 := Z 14 2 2 (V (U p1895)) (V (U p1897))
lemma p1899 : Aug 3 4 8 1 1 10 5 := Z 5 1 0 p527 p512
lemma p1900 : Aug 4 4 8 0 2 16 7 := Z 7 0 0 (V p520) (V p520)
lemma p1901 : Aug 4 7 8 1 26 1 12 := Y 1 1 0 (U p1899) (U p1900)
lemma p1902 : Aug 3 5 7 2 11 5 3 := Z 3 1 1 (V p452) (V p737)
lemma p1903 : Aug 5 7 8 4 23 3 9 := Z 9 2 2 (V (U p1902)) (V (U p1638))
lemma p1904 : Aug 7 8 9 5 4 21 22 := Z 22 1 4 (V (U p1901)) (V (U p1903))
lemma p1905 : Aug 8 9 13 9 45 36 0 := Z 0 4 5 (V (U p1898)) (V (U p1904))
lemma p1906 : Aug 9 13 16 9 92 0 45 := Z 45 9 0 (V (U p1905)) (V (U p1887))
lemma p1907 : Aug 13 16 17 17 0 85 84 := Z 84 8 9 (V (U p1894)) (V (U p1906))
lemma p1908 : Aug 13 17 31 17 0 189 85 := Z 85 0 17 (V p1889) (V p1907)
lemma p1909 : Aug 13 31 34 34 0 170 172 := Z 172 17 17 (V p1908) (V p1908)
lemma p1910 : Aug 13 17 32 34 0 168 68 := Z 68 17 17 (V p1907) (V p1907)
lemma p1911 : Aug 13 32 34 68 0 136 134 := Z 134 34 34 (V p1910) (V p1910)
lemma p1912 : Aug 13 34 63 102 0 306 102 := Z 102 34 68 (V p1909) (V p1911)
lemma p1913 : Aug 13 63 68 204 0 204 204 := Z 204 102 102 (V p1912) (V p1912)
lemma p1914 : Aug 13 68 126 408 0 408 0 := Z 0 204 204 (V p1913) (V p1913)
lemma p1915 : Aug 13 126 136 816 0 0 0 := Z 0 408 408 (V p1914) (V p1914)
lemma p1916 : Aug 1 2 2 0 3 0 1 := matrix_leaf (by decide)
lemma p1917 : Aug 2 2 3 1 1 2 2 := Z 2 0 1 (V (U p1916)) p49
lemma p1918 : Aug 2 3 3 1 2 2 3 := Y 2 0 1 (U p389) p1917
lemma p1919 : Aug 3 3 4 1 3 6 2 := Z 2 1 0 (V (U p1918)) (V (U p68))
lemma p1920 : Aug 2 2 3 1 1 1 2 := Z 2 0 1 (V (U p1916)) (U p402)
lemma p1921 : Aug 2 3 3 1 2 1 3 := Y 1 0 1 (U p19) p1920
lemma p1922 : Aug 3 3 4 1 2 6 2 := Z 2 1 0 (V (U p1921)) (V (U p68))
lemma p1923 : Aug 3 4 6 2 5 4 5 := Z 5 1 1 (V p1919) (V p1922)
lemma p1924 : Aug 3 6 7 3 9 8 3 := Z 3 1 2 (V p1334) (V p1923)
lemma p1925 : Aug 4 6 7 3 9 11 3 := Z 3 1 2 (V (U p1326)) (V (U p1669))
lemma p1926 : Aug 6 7 7 6 19 6 6 := Y 6 3 3 (U p1924) (U p1925)
lemma p1927 : Aug 7 7 12 12 12 12 13 := Z 13 6 6 (V (U p1926)) (V (U p1926))
lemma p1928 : Aug 7 12 14 24 23 25 0 := Z 0 12 12 (V p1927) (V p1554)
lemma p1929 : Aug 3 3 6 3 0 6 1 := Z 1 1 2 (V (U p97)) p206
lemma p1930 : Aug 3 4 6 3 3 6 1 := Z 1 2 1 (V p44) (V p294)
lemma p1931 : Aug 3 6 7 6 3 2 3 := Z 3 3 3 (V p1929) (V p1930)
lemma p1932 : Aug 4 4 6 2 2 4 8 := Z 8 1 1 (V (U p492)) (V (U p492))
lemma p1933 : Aug 4 6 7 3 6 13 3 := Z 3 1 2 (V (U p1326)) (V p1932)
lemma p1934 : Aug 6 7 7 9 15 0 6 := Y 0 6 3 (U p1931) (U p1933)
lemma p1935 : Aug 3 3 6 0 4 8 3 := Z 3 0 0 (V p451) (V p451)
lemma p1936 : Aug 3 6 7 1 7 7 7 := Z 7 0 1 (V p1935) (V p1090)
lemma p1937 : Aug 4 6 7 1 7 15 5 := Z 5 0 1 (V (U p1480)) (V p1352)
lemma p1938 : Aug 6 7 7 2 22 6 12 := Y 6 1 1 (U p1936) (U p1937)
lemma p1939 : Aug 7 7 12 11 12 12 13 := Z 13 9 2 (U (V (U p1934))) (V (U p1938))
lemma p1940 : Aug 7 12 14 23 24 25 0 := Z 0 12 11 (V (U p1554)) (V p1939)
lemma p1941 : Aug 12 14 14 47 50 0 0 := Y 0 24 23 (U p1928) (U p1940)
lemma p1942 : Aug 3 3 7 1 4 4 4 := Z 4 0 1 p87 (U p294)
lemma p1943 : Aug 3 4 7 1 7 4 5 := Z 5 0 1 (V p274) p518
lemma p1944 : Aug 3 7 7 2 11 3 9 := Y 3 1 1 p1942 p1943
lemma p1945 : Aug 3 4 7 2 6 7 2 := Z 2 1 1 (V p294) p1648
lemma p1946 : Aug 4 4 4 2 1 2 8 := Y 2 2 0 (U p149) (U p346)
lemma p1947 : Aug 4 4 7 3 1 5 7 := Z 7 1 2 (V (U p213)) p1946
lemma p1948 : Aug 4 7 7 5 8 3 9 := Y 3 2 3 (U p1945) p1947
lemma p1949 : Aug 7 7 7 7 6 6 18 := X 6 2 5 p1944 p1948
lemma p1950 : Aug 7 7 13 13 12 12 12 := Z 12 6 7 (V (U p1926)) p1949
lemma p1951 : Aug 3 4 7 2 7 8 1 := Z 1 0 2 (V p226) (V p175)
lemma p1952 : Aug 4 4 4 2 0 3 8 := Z 8 0 2 (V (U p212)) (V (U p488))
lemma p1953 : Aug 4 4 7 3 0 6 7 := Z 7 1 2 (V (U p213)) p1952
lemma p1954 : Aug 4 7 7 5 8 4 8 := Y 4 2 3 (U p1951) p1953
lemma p1955 : Aug 7 7 7 7 6 7 17 := X 6 2 5 p1944 p1954
lemma p1956 : Aug 7 7 13 12 13 13 12 := Z 12 5 7 (V (U p1550)) (U p1955)
lemma p1957 : Aug 7 13 14 25 25 24 0 := Z 0 13 12 (V p1950) (V p1956)
lemma p1958 : Aug 3 6 7 1 9 6 7 := Z 7 0 1 (V p1935) (V p1438)
lemma p1959 : Aug 4 6 7 2 8 13 4 := Z 4 1 1 (V (U p1326)) (V p1352)
lemma p1960 : Aug 6 7 7 3 19 7 11 := Y 7 1 2 (U p1958) (U p1959)
lemma p1961 : Aug 3 3 7 0 3 4 6 := Z 6 0 0 p223 p616
lemma p1962 : Aug 3 4 7 0 10 3 6 := Z 6 0 0 (V p233) p275
lemma p1963 : Aug 3 7 7 0 14 3 12 := Y 3 0 0 (U p1961) p1962
lemma p1964 : Aug 3 4 7 4 6 1 2 := Z 2 3 1 (V p156) p518
lemma p1965 : Aug 4 4 4 2 3 4 4 := X 3 1 1 p340 p340
lemma p1966 : Aug 4 4 7 3 6 7 3 := Z 3 1 2 (V (U p1648)) p1965
lemma p1967 : Aug 4 7 7 7 7 3 5 := Y 3 4 3 (U p1964) p1966
lemma p1968 : Aug 7 7 7 7 7 8 15 := X 7 0 7 p1963 (V p1967)
lemma p1969 : Aug 7 7 13 10 15 18 12 := Z 12 3 7 (V (U p1960)) (U p1968)
lemma p1970 : Aug 3 6 7 4 7 7 1 := Z 1 3 1 (V (U p1300)) (V p1690)
lemma p1971 : Aug 4 6 7 4 7 11 2 := Z 2 2 2 (V (U p1325)) (V (U p1669))
lemma p1972 : Aug 6 7 7 8 18 3 3 := Y 3 4 4 (U p1970) (U p1971)
lemma p1973 : Aug 3 3 7 3 4 6 0 := Z 0 0 3 (V p451) p182
lemma p1974 : Aug 3 4 7 3 1 6 3 := Z 3 2 1 (V p206) p527
lemma p1975 : Aug 3 7 7 6 5 3 3 := Y 3 3 3 p1973 p1974
lemma p1976 : Aug 4 4 4 0 2 4 10 := Y 4 0 0 (U p346) (U p197)
lemma p1977 : Aug 4 4 7 1 4 5 9 := Z 9 1 0 (U (V (U p492))) p1976
lemma p1978 : Aug 4 7 7 1 10 4 16 := Y 4 0 1 (U p230) (U p1977)
lemma p1979 : Aug 7 7 7 7 4 7 19 := X 4 6 1 p1975 p1978
lemma p1980 : Aug 7 7 13 15 7 10 11 := Z 11 8 7 (V (U p1972)) p1979
lemma p1981 : Aug 7 13 14 25 25 23 0 := Z 0 10 15 (V (U p1969)) (V p1980)
lemma p1982 : Aug 13 14 14 50 47 0 0 := Y 0 25 25 (U p1957) (U p1981)
lemma p1983 : Aug 14 14 25 97 0 0 0 := Z 0 47 50 (V (U p1941)) (V (U p1982))
lemma p1984 : Aug 7 7 13 12 12 14 12 := Z 12 5 7 (V (U p1550)) p1955
lemma p1985 : Aug 7 13 14 24 28 24 0 := Z 0 12 12 (V (U p1984)) (V (U p1984))
lemma p1986 : Aug 6 7 8 6 22 6 6 := Z 6 3 3 (V (U p1925)) (V (U p1925))
lemma p1987 : Aug 3 4 7 2 6 4 4 := Z 4 1 1 (V p360) p194
lemma p1988 : Aug 3 4 4 1 7 2 3 := Y 2 1 0 (U p57) (U p330)
lemma p1989 : Aug 4 4 4 1 3 4 7 := X 3 1 0 p415 p197
lemma p1990 : Aug 4 4 7 2 6 6 6 := Z 6 1 1 (U (V (U p1988))) p1989
lemma p1991 : Aug 4 7 7 4 10 4 10 := Y 4 2 2 (U p1987) p1990
lemma p1992 : Aug 7 7 8 8 8 20 6 := Z 6 4 4 (V (U p1991)) (V (U p1991))
lemma p1993 : Aug 7 8 13 14 14 12 14 := Z 14 6 8 (V (U p1986)) (V p1992)
lemma p1994 : Aug 8 13 14 28 24 28 0 := Z 0 14 14 (V (U p1993)) (V (U p1993))
lemma p1995 : Aug 13 14 15 52 52 0 0 := Z 0 24 28 (V (U p1985)) (V (U p1994))
lemma p1996 : Aug 14 15 26 104 0 0 0 := Z 0 52 52 (V (U p1995)) (V (U p1995))
lemma p1997 : Aug 3 4 6 2 5 6 2 := Z 2 1 1 (V (U p608)) (V p294)
lemma p1998 : Aug 4 6 7 4 10 8 3 := Z 3 2 2 (V (U p1997)) (V p1669)
lemma p1999 : Aug 6 7 8 8 16 6 6 := Z 6 4 4 (V (U p1998)) (V (U p1998))
lemma p2000 : Aug 3 4 7 3 6 4 2 := Z 2 0 3 (V p183) p336
lemma p2001 : Aug 4 4 7 4 3 5 4 := Z 4 2 2 (V (U p175)) p198
lemma p2002 : Aug 4 7 7 7 7 2 6 := Y 2 3 4 (U p2000) p2001
lemma p2003 : Aug 4 4 7 0 5 9 8 := Z 8 0 0 (V (U p1558)) p771
lemma p2004 : Aug 4 7 7 0 14 5 15 := Y 5 0 0 (U p230) (U p2003)
lemma p2005 : Aug 7 7 8 7 11 17 7 := Z 7 7 0 (U (V (U p2002))) (V (U p2004))
lemma p2006 : Aug 7 8 13 15 17 13 9 := Z 9 8 7 (V (U p1999)) (V p2005)
lemma p2007 : Aug 6 7 8 6 20 10 4 := Z 4 3 3 (V (U p1560)) (V (U p1560))
lemma p2008 : Aug 3 4 7 3 7 5 1 := Z 1 1 2 (V (U p154)) (V p136)
lemma p2009 : Aug 4 4 7 6 1 4 2 := Z 2 2 4 (V (U p239)) p120
lemma p2010 : Aug 4 7 7 9 6 1 3 := Y 1 3 6 (U p2008) p2009
lemma p2011 : Aug 3 4 7 1 3 7 5 := Z 5 0 1 (V p274) p527
lemma p2012 : Aug 4 4 7 1 3 6 9 := Z 9 1 0 (V (U p492)) p1976
lemma p2013 : Aug 4 7 7 2 13 2 14 := Y 2 1 1 (U p2011) (U p2012)
lemma p2014 : Aug 7 7 8 11 5 15 4 := Z 4 9 2 (U (V (U p2010))) (V (U p2013))
lemma p2015 : Aug 7 8 13 17 15 8 9 := Z 9 6 11 (V (U p2007)) (V p2014)
lemma p2016 : Aug 8 13 14 32 21 18 0 := Z 0 15 17 (V (U p2006)) (V (U p2015))
lemma p2017 : Aug 4 4 6 0 4 5 10 := Z 10 0 0 (V (U p440)) p1434
lemma p2018 : Aug 4 6 7 1 9 16 3 := Z 3 1 0 (V (U p1690)) (V (U p2017))
lemma p2019 : Aug 4 4 6 4 2 4 4 := Z 4 2 2 (V (U p175)) (V (U p175))
lemma p2020 : Aug 4 6 7 6 4 8 2 := Z 2 2 4 (V (U p1472)) (V p2019)
lemma p2021 : Aug 6 7 8 7 24 5 3 := Z 3 1 6 (V (U p2018)) (V (U p2020))
lemma p2022 : Aug 3 4 7 1 4 8 4 := Z 4 0 1 (V p183) (V p527)
lemma p2023 : Aug 4 7 7 2 13 3 13 := Y 3 1 1 (U p2022) (U p1977)
lemma p2024 : Aug 7 7 8 4 5 27 11 := Z 11 2 2 (V (U p2023)) (V (U p2013))
lemma p2025 : Aug 7 8 13 11 10 14 20 := Z 20 7 4 (V (U p2021)) (V p2024)
lemma p2026 : Aug 4 6 7 3 8 14 1 := Z 1 1 2 (V (U p1690)) (V (U p1932))
lemma p2027 : Aug 4 6 7 2 9 10 6 := Z 6 1 1 (V (U p1473)) (V p1708)
lemma p2028 : Aug 6 7 8 5 24 7 6 := Z 6 3 2 (V (U p2026)) (V (U p2027))
lemma p2029 : Aug 1 3 7 0 3 6 0 := matrix_leaf (by decide)
lemma p2030 : Aug 3 3 7 1 2 6 4 := Z 4 0 1 p87 p294
lemma p2031 : Aug 3 4 7 1 12 2 4 := Y 2 0 1 (U p2029) (U p2030)
lemma p2032 : Aug 3 7 7 1 16 2 10 := Y 2 0 1 (U p1961) p2031
lemma p2033 : Aug 3 5 7 2 4 5 6 := Z 6 0 2 (V p1238) (V p295)
lemma p2034 : Aug 4 5 7 2 4 8 8 := Z 8 1 1 (V (U p362)) (V p1580)
lemma p2035 : Aug 5 7 7 4 13 2 14 := Y 2 2 2 (U p2033) (U p2034)
lemma p2036 : Aug 7 7 8 5 4 24 12 := Z 12 1 4 (V (U p2032)) (V (U p2035))
lemma p2037 : Aug 7 8 13 10 11 18 19 := Z 19 5 5 (V (U p2028)) (V p2036)
lemma p2038 : Aug 8 13 14 21 32 39 0 := Z 0 11 10 (V (U p2025)) (V (U p2037))
lemma p2039 : Aug 13 14 16 53 57 0 0 := Z 0 32 21 (V (U p2016)) (V (U p2038))
lemma p2040 : Aug 3 4 6 1 11 4 2 := Z 2 1 0 (V (U p94)) (V (U p183))
lemma p2041 : Aug 4 4 6 2 5 10 2 := Z 2 0 2 (V (U p275)) (V (U p136))
lemma p2042 : Aug 4 6 7 3 9 4 9 := Z 9 1 2 (V (U p2040)) (V p2041)
lemma p2043 : Aug 6 7 8 6 8 18 6 := Z 6 3 3 (V (U p2042)) (V (U p2042))
lemma p2044 : Aug 3 4 6 1 13 4 1 := Z 1 0 1 (V (U p237)) (V p492)
lemma p2045 : Aug 4 6 7 2 12 1 12 := Z 12 1 1 (V (U p2044)) (V p1433)
lemma p2046 : Aug 6 7 8 5 6 19 9 := Z 9 3 2 (V (U p1368)) (V (U p2045))
lemma p2047 : Aug 6 8 14 11 14 15 13 := Z 13 6 5 (V p2043) (V p2046)
lemma p2048 : Aug 4 4 7 3 2 4 7 := Z 7 1 2 (V (U p492)) p1946
lemma p2049 : Aug 4 7 8 4 9 16 1 := Z 1 1 3 (V (U p1977)) (V (U p2048))
lemma p2050 : Aug 4 4 7 2 3 8 6 := Z 6 0 2 (V (U p313)) p198
lemma p2051 : Aug 4 4 4 0 4 6 6 := X 4 0 0 p666 p666
lemma p2052 : Aug 4 4 7 1 7 9 5 := Z 5 1 0 (V (U p1648)) p2051
lemma p2053 : Aug 4 7 8 3 10 11 7 := Z 7 2 1 (V p2050) (V p2052)
lemma p2054 : Aug 7 8 8 7 27 6 8 := Y 6 4 3 (U p2049) (U p2053)
lemma p2055 : Aug 4 4 7 2 4 7 6 := Z 6 0 2 (V (U p1558)) p198
lemma p2056 : Aug 4 7 8 4 8 12 5 := Z 5 2 2 (V p2055) (V p2055)
lemma p2057 : Aug 4 4 7 2 5 6 6 := Z 6 0 2 (V (U p1558)) (U p198)
lemma p2058 : Aug 4 7 8 3 9 15 4 := Z 4 2 1 (V (U p2057)) (V p2012)
lemma p2059 : Aug 7 8 8 7 27 5 9 := Y 5 4 3 (U p2056) (U p2058)
lemma p2060 : Aug 8 8 14 14 11 17 20 := Z 20 7 7 (V (U p2054)) (V (U p2059))
lemma p2061 : Aug 8 14 14 25 32 0 33 := Y 0 11 14 (U p2047) (U p2060)
lemma p2062 : Aug 4 7 7 4 12 4 8 := Y 4 2 2 (U p1945) p2057
lemma p2063 : Aug 3 4 7 2 5 6 3 := Z 3 0 2 (V p183) p421
lemma p2064 : Aug 4 7 7 4 12 3 9 := Y 3 2 2 (U p2063) (U p2057)
lemma p2065 : Aug 7 7 8 8 7 17 8 := Z 8 4 4 (V (U p2062)) (V (U p2064))
lemma p2066 : Aug 7 7 8 7 10 18 7 := Z 7 7 0 (U (V (U p1967))) (V (U p2004))
lemma p2067 : Aug 7 8 14 15 17 15 10 := Z 10 8 7 (V p2065) (V p2066)
lemma p2068 : Aug 3 4 7 1 8 5 4 := Z 4 0 1 (V p183) p1141
lemma p2069 : Aug 3 7 7 1 9 5 10 := Y 5 0 1 p273 p2068
lemma p2070 : Aug 5 7 7 4 6 9 12 := Y 9 2 2 (U p1902) (U p642)
lemma p2071 : Aug 7 7 8 5 14 22 5 := Z 5 1 4 (V (U p2069)) (V (U p2070))
lemma p2072 : Aug 3 4 7 3 4 2 4 := Z 4 1 2 (V p94) p217
lemma p2073 : Aug 4 4 7 3 4 9 3 := Z 3 1 2 (V (U p1141)) (V p352)
lemma p2074 : Aug 4 7 7 6 11 1 7 := Y 1 3 3 (U p2072) (U p2073)
lemma p2075 : Aug 3 4 7 3 3 8 1 := Z 1 1 2 (V p294) (V p136)
lemma p2076 : Aug 4 4 7 3 3 3 7 := Z 7 1 2 (V (U p492)) (U p1946)
lemma p2077 : Aug 4 7 7 6 11 0 8 := Y 0 3 3 (U p2075) p2076
lemma p2078 : Aug 7 7 8 12 1 15 5 := Z 5 6 6 (V (U p2074)) (V (U p2077))
lemma p2079 : Aug 7 8 14 17 15 10 10 := Z 10 5 12 (V p2071) (V p2078)
lemma p2080 : Aug 8 14 14 32 25 0 20 := Y 0 15 17 (U p2067) (U p2079)
lemma p2081 : Aug 14 14 16 57 0 53 0 := Z 0 25 32 (V (U p2061)) (V (U p2080))
lemma p2082 : Aug 14 16 27 110 0 0 0 := Z 0 53 57 (V (U p2039)) (V p2081)
lemma p2083 : Aug 4 5 7 3 6 11 3 := Z 3 1 2 (V (U p1348)) (V p1485)
lemma p2084 : Aug 4 5 7 2 7 14 2 := Z 2 1 1 (V (U p155)) (V p1825)
lemma p2085 : Aug 5 7 8 5 25 5 4 := Z 4 3 2 (V (U p2083)) (V (U p2084))
lemma p2086 : Aug 6 7 8 5 25 5 7 := Z 7 3 2 (V (U p1925)) (V (U p1691))
lemma p2087 : Aug 7 8 11 10 10 11 20 := Z 20 5 5 (V (U p2085)) (V (U p2086))
lemma p2088 : Aug 2 3 4 0 4 3 2 := Z 2 0 0 (V p59) (V (U p56))
lemma p2089 : Aug 3 4 4 1 4 3 4 := Y 3 1 0 (U p135) (U p2088)
lemma p2090 : Aug 4 4 5 2 5 6 3 := Z 3 1 1 (V (U p340)) (V (U p2089))
lemma p2091 : Aug 4 5 7 3 6 8 5 := Z 5 1 2 (V (U p1577)) (V p2090)
lemma p2092 : Aug 5 7 8 5 22 7 4 := Z 4 3 2 (V (U p2091)) (V (U p2084))
lemma p2093 : Aug 4 4 6 0 2 7 10 := Z 10 0 0 (V (U p440)) p441
lemma p2094 : Aug 4 6 7 0 16 15 2 := Z 2 0 0 (V (U p449)) (V (U p2093))
lemma p2095 : Aug 4 6 7 5 11 7 1 := Z 1 2 3 (V (U p1451)) (V (U p1493))
lemma p2096 : Aug 6 7 8 5 22 3 11 := Z 11 0 5 (V (U p2094)) (V (U p2095))
lemma p2097 : Aug 7 8 11 10 10 15 17 := Z 17 5 5 (V (U p2092)) (V (U p2096))
lemma p2098 : Aug 8 11 14 20 26 37 0 := Z 0 10 10 (V (U p2087)) (V (U p2097))
lemma p2099 : Aug 4 5 7 3 5 10 4 := Z 4 1 2 (V (U p1065)) (V p299)
lemma p2100 : Aug 5 7 9 6 24 9 2 := Z 2 3 3 (V (U p2099)) (V (U p1596))
lemma p2101 : Aug 4 5 6 3 4 7 5 := Z 5 2 1 (V (U p1672)) (V (U p1577))
lemma p2102 : Aug 5 6 7 5 10 11 2 := Z 2 2 3 (V (U p1069)) (V (U p2101))
lemma p2103 : Aug 6 7 9 7 23 4 8 := Z 8 2 5 (V (U p1758)) (V (U p2102))
lemma p2104 : Aug 7 9 11 13 13 10 17 := Z 17 6 7 (V (U p2100)) (V (U p2103))
lemma p2105 : Aug 9 11 14 26 20 34 0 := Z 0 13 13 (V (U p2104)) (V (U p2104))
lemma p2106 : Aug 11 14 17 46 71 0 0 := Z 0 20 26 (V (U p2098)) (V (U p2105))
lemma p2107 : Aug 4 4 7 2 8 10 2 := Z 2 0 2 (V (U p275)) (U (V (U p352)))
lemma p2108 : Aug 4 4 7 1 5 11 5 := Z 5 1 0 (V (U p1141)) (V p1707)
lemma p2109 : Aug 4 7 8 3 13 7 9 := Z 9 2 1 (V p2107) (V p2108)
lemma p2110 : Aug 4 4 7 1 7 16 1 := Z 1 1 0 (V (U p310)) (V (U p1976))
lemma p2111 : Aug 4 7 8 2 14 2 15 := Z 15 1 1 (V p2110) (V p2110)
lemma p2112 : Aug 7 8 8 5 9 11 24 := Y 11 3 2 (U p2109) (U p2111)
lemma p2113 : Aug 4 4 7 2 6 12 2 := Z 2 0 2 (V (U p275)) (V (U p198))
lemma p2114 : Aug 4 4 7 1 10 13 1 := Z 1 1 0 (V (U p527)) (V (U p505))
lemma p2115 : Aug 4 7 8 3 16 3 11 := Z 11 2 1 (V p2113) (V p2114)
lemma p2116 : Aug 4 4 7 5 2 8 1 := Z 1 1 4 (V (U p518)) (V p195)
lemma p2117 : Aug 4 7 8 6 13 2 7 := Z 7 1 5 (V p1576) (V p2116)
lemma p2118 : Aug 7 8 8 9 5 10 18 := Y 10 3 6 (U p2115) (U p2117)
lemma p2119 : Aug 8 8 14 14 21 42 0 := Z 0 5 9 (V (U p2112)) (V (U p2118))
lemma p2120 : Aug 4 7 8 4 24 4 4 := Z 4 2 2 (V (U p2113)) (V (U p2113))
lemma p2121 : Aug 4 5 7 3 7 7 5 := Z 5 1 2 (V (U p1577)) (V p1808)
lemma p2122 : Aug 4 5 7 2 8 16 0 := Z 0 2 0 (V (U p636)) (V (U p1621))
lemma p2123 : Aug 5 7 8 5 23 5 5 := Z 5 3 2 (V (U p2121)) (V (U p2122))
lemma p2124 : Aug 7 8 9 9 9 9 19 := Z 19 4 5 (V (U p2120)) (V (U p2123))
lemma p2125 : Aug 8 9 14 18 18 38 0 := Z 0 9 9 (V (U p2124)) (V (U p2124))
lemma p2126 : Aug 8 14 17 32 39 0 24 := Z 24 14 18 (V p2119) (V p2125)
lemma p2127 : Aug 4 4 7 1 4 12 5 := Z 5 1 0 (V (U p1141)) (V p505)
lemma p2128 : Aug 4 7 8 3 11 7 10 := Z 10 2 1 (V p458) (V p2127)
lemma p2129 : Aug 4 5 7 2 18 1 5 := Z 5 1 1 (V (U p1095)) (V (U p641))
lemma p2130 : Aug 5 7 8 3 11 5 17 := Z 17 2 1 (V (U p2129)) (V (U p1608))
lemma p2131 : Aug 7 8 9 6 12 27 8 := Z 8 3 3 (V (U p2128)) (V (U p2130))
lemma p2132 : Aug 3 4 4 0 3 4 6 := Y 4 0 0 (U p2088) (U p286)
lemma p2133 : Aug 4 4 7 2 9 11 1 := Z 1 0 2 (V (U p2132)) (V (U p1525))
lemma p2134 : Aug 4 7 8 4 16 3 9 := Z 9 2 2 (V p458) (V p2133)
lemma p2135 : Aug 4 5 7 4 11 4 3 := Z 3 2 2 (V (U p609)) (V (U p1666))
lemma p2136 : Aug 5 7 8 8 12 3 7 := Z 7 4 4 (V (U p2135)) (V (U p300))
lemma p2137 : Aug 7 8 9 12 6 16 8 := Z 8 4 8 (V (U p2134)) (V (U p2136))
lemma p2138 : Aug 8 9 14 18 43 16 0 := Z 0 6 12 (V (U p2131)) (V (U p2137))
lemma p2139 : Aug 4 4 4 4 2 2 2 := X 2 2 2 p334 p334
lemma p2140 : Aug 4 4 7 5 4 6 1 := Z 1 1 4 (V (U p1141)) p2139
lemma p2141 : Aug 4 5 7 3 11 8 2 := Z 2 1 2 (V (U p551)) (V (U p1485))
lemma p2142 : Aug 4 7 9 8 15 3 3 := Z 3 5 3 (V p2140) (V p2141)
lemma p2143 : Aug 4 5 7 3 13 5 3 := Z 3 1 2 (V (U p618)) (V (U p372))
lemma p2144 : Aug 2 4 5 1 8 0 3 := Z 3 0 1 (V p753) (V p459)
lemma p2145 : Aug 1 3 5 0 3 4 0 := matrix_leaf (by decide)
lemma p2146 : Aug 3 4 5 2 7 1 3 := Y 1 0 2 (U p2145) (U p88)
lemma p2147 : Aug 4 5 5 3 1 6 6 := Y 6 1 2 (U p2144) (U p2146)
lemma p2148 : Aug 5 5 7 4 11 12 0 := Z 0 1 3 (V (U p1385)) (V (U p2147))
lemma p2149 : Aug 5 7 9 7 16 3 9 := Z 9 3 4 (V (U p2143)) (V p2148)
lemma p2150 : Aug 7 9 9 15 6 8 12 := Y 8 8 7 (U p2142) (U p2149)
lemma p2151 : Aug 4 5 7 2 4 15 3 := Z 3 1 1 (V (U p443)) (V p1702)
lemma p2152 : Aug 4 7 9 3 11 4 14 := Z 14 1 2 (V p2110) (V p2151)
lemma p2153 : Aug 4 5 7 1 16 4 6 := Z 6 0 1 (V (U p1403)) (V (U p641))
lemma p2154 : Aug 5 5 5 0 5 7 13 := X 5 0 0 p602 p1569
lemma p2155 : Aug 5 5 7 2 7 15 5 := Z 5 2 0 (V (U p997)) (V p2154)
lemma p2156 : Aug 5 7 9 3 11 11 14 := Z 14 1 2 (V (U p2153)) (V p2155)
lemma p2157 : Aug 7 9 9 6 15 8 28 := Y 8 3 3 (U p2152) (U p2156)
lemma p2158 : Aug 9 9 14 21 16 40 0 := Z 0 15 6 (V (U p2150)) (V (U p2157))
lemma p2159 : Aug 9 14 17 39 32 0 22 := Z 22 18 21 (V (U p2138)) (V p2158)
lemma p2160 : Aug 14 17 17 71 0 0 46 := Y 0 32 39 (U p2126) (U p2159)
lemma p2161 : Aug 14 17 28 117 0 0 0 := Z 0 46 71 (V (U p2106)) p2160
lemma p2162 : Aug 1 2 14 0 12 8 0 := matrix_leaf (by decide)
lemma p2163 : Aug 1 2 13 0 12 7 0 := matrix_leaf (by decide)
lemma p2164 : Aug 1 2 12 1 11 0 0 := matrix_leaf (by decide)
lemma p2165 : Aug 2 2 5 2 1 2 0 := Z 0 0 2 (V (U p2)) p118
lemma p2166 : Aug 2 2 6 2 1 3 0 := Z 0 0 2 (V (U p2)) p2165
lemma p2167 : Aug 2 2 7 2 1 4 0 := Z 0 0 2 (V (U p2)) p2166
lemma p2168 : Aug 2 2 8 2 1 5 0 := Z 0 0 2 (V (U p2)) p2167
lemma p2169 : Aug 2 2 9 2 1 6 0 := Z 0 0 2 (V (U p2)) p2168
lemma p2170 : Aug 2 2 10 2 1 7 0 := Z 0 0 2 (V (U p2)) p2169
lemma p2171 : Aug 2 2 11 2 1 8 0 := Z 0 0 2 (V (U p2)) p2170
lemma p2172 : Aug 2 2 12 2 1 9 0 := Z 0 0 2 (V (U p2)) p2171
lemma p2173 : Aug 1 2 10 1 9 0 0 := matrix_leaf (by decide)
lemma p2174 : Aug 2 2 7 1 1 5 1 := Z 1 0 1 (V (U p2)) p1247
lemma p2175 : Aug 2 2 8 1 1 6 1 := Z 1 0 1 (V (U p2)) p2174
lemma p2176 : Aug 2 2 9 1 1 7 1 := Z 1 0 1 (V (U p2)) p2175
lemma p2177 : Aug 2 2 10 1 1 8 1 := Z 1 0 1 (V (U p2)) p2176
lemma p2178 : Aug 1 2 8 1 7 0 0 := matrix_leaf (by decide)
lemma p2179 : Aug 1 2 6 0 6 0 1 := matrix_leaf (by decide)
lemma p2180 : Aug 2 4 6 2 2 3 2 := Z 2 0 2 (V (U p140)) p473
lemma p2181 : Aug 2 6 6 3 3 2 3 := Y 2 1 2 p1247 p2180
lemma p2182 : Aug 2 6 7 3 3 3 3 := Z 3 0 3 (V (U p2179)) p2181
lemma p2183 : Aug 2 6 8 3 3 4 3 := Z 3 0 3 (V (U p2179)) p2182
lemma p2184 : Aug 2 8 8 4 4 3 4 := Y 3 1 3 p2175 p2183
lemma p2185 : Aug 2 8 9 5 4 3 3 := Z 3 1 4 (V (U p2178)) p2184
lemma p2186 : Aug 2 8 10 6 4 3 2 := Z 2 1 5 (V (U p2178)) p2185
lemma p2187 : Aug 2 10 10 7 5 2 3 := Y 2 1 6 p2177 p2186
lemma p2188 : Aug 2 10 11 8 5 2 2 := Z 2 1 7 (V (U p2173)) p2187
lemma p2189 : Aug 2 10 12 9 5 2 1 := Z 1 1 8 (V (U p2173)) p2188
lemma p2190 : Aug 2 12 12 11 6 0 1 := Y 0 2 9 p2172 p2189
lemma p2191 : Aug 2 12 13 12 6 0 0 := Z 0 1 11 (V (U p2164)) p2190
lemma p2192 : Aug 2 13 13 12 13 0 0 := Y 0 0 12 (U p2163) p2191
lemma p2193 : Aug 2 13 14 12 20 0 0 := Z 0 0 12 (V (U p2163)) p2192
lemma p2194 : Aug 2 14 14 12 28 0 0 := Y 0 0 12 (U p2162) p2193
lemma p2195 : Aug 2 14 15 12 36 0 0 := Z 0 0 12 (V (U p2162)) p2194
lemma p2196 : Aug 2 14 16 12 44 0 0 := Z 0 0 12 (V (U p2162)) p2195
lemma p2197 : Aug 2 14 17 12 52 0 0 := Z 0 0 12 (V (U p2162)) p2196
lemma p2198 : Aug 2 14 18 12 60 0 0 := Z 0 0 12 (V (U p2162)) p2197
lemma p2199 : Aug 2 14 19 12 68 0 0 := Z 0 0 12 (V (U p2162)) p2198
lemma p2200 : Aug 2 14 20 12 76 0 0 := Z 0 0 12 (V (U p2162)) p2199
lemma p2201 : Aug 2 14 21 12 84 0 0 := Z 0 0 12 (V (U p2162)) p2200
lemma p2202 : Aug 2 14 22 12 92 0 0 := Z 0 0 12 (V (U p2162)) p2201
lemma p2203 : Aug 2 14 23 12 100 0 0 := Z 0 0 12 (V (U p2162)) p2202
lemma p2204 : Aug 2 14 24 12 108 0 0 := Z 0 0 12 (V (U p2162)) p2203
lemma p2205 : Aug 2 14 25 12 116 0 0 := Z 0 0 12 (V (U p2162)) p2204
lemma p2206 : Aug 2 14 26 12 124 0 0 := Z 0 0 12 (V (U p2162)) p2205
lemma p2207 : Aug 2 14 27 12 132 0 0 := Z 0 0 12 (V (U p2162)) p2206
lemma p2208 : Aug 2 14 28 12 140 0 0 := Z 0 0 12 (V (U p2162)) p2207
lemma p2209 : Aug 2 14 29 12 148 0 0 := Z 0 0 12 (V (U p2162)) p2208
lemma p2210 : Aug 2 14 30 12 156 0 0 := Z 0 0 12 (V (U p2162)) p2209
lemma p2211 : Aug 2 14 31 12 164 0 0 := Z 0 0 12 (V (U p2162)) p2210
lemma p2212 : Aug 2 14 32 12 172 0 0 := Z 0 0 12 (V (U p2162)) p2211
lemma p2213 : Aug 2 14 33 12 180 0 0 := Z 0 0 12 (V (U p2162)) p2212
lemma p2214 : Aug 2 14 34 12 188 0 0 := Z 0 0 12 (V (U p2162)) p2213
lemma p2215 : Aug 2 14 35 12 196 0 0 := Z 0 0 12 (V (U p2162)) p2214
lemma p2216 : Aug 2 14 36 12 204 0 0 := Z 0 0 12 (V (U p2162)) p2215
lemma p2217 : Aug 2 14 37 12 212 0 0 := Z 0 0 12 (V (U p2162)) p2216
lemma p2218 : Aug 2 14 38 12 220 0 0 := Z 0 0 12 (V (U p2162)) p2217
lemma p2219 : Aug 2 14 39 12 228 0 0 := Z 0 0 12 (V (U p2162)) p2218
lemma p2220 : Aug 2 14 40 12 236 0 0 := Z 0 0 12 (V (U p2162)) p2219
lemma p2221 : Aug 2 14 41 12 244 0 0 := Z 0 0 12 (V (U p2162)) p2220
lemma p2222 : Aug 2 14 42 12 252 0 0 := Z 0 0 12 (V (U p2162)) p2221
lemma p2223 : Aug 2 14 43 12 260 0 0 := Z 0 0 12 (V (U p2162)) p2222
lemma p2224 : Aug 2 14 44 12 268 0 0 := Z 0 0 12 (V (U p2162)) p2223
lemma p2225 : Aug 2 14 45 12 276 0 0 := Z 0 0 12 (V (U p2162)) p2224
lemma p2226 : Aug 2 14 46 12 284 0 0 := Z 0 0 12 (V (U p2162)) p2225
lemma p2227 : Aug 2 14 47 12 292 0 0 := Z 0 0 12 (V (U p2162)) p2226
lemma p2228 : Aug 2 14 48 12 300 0 0 := Z 0 0 12 (V (U p2162)) p2227
lemma p2229 : Aug 2 14 49 12 308 0 0 := Z 0 0 12 (V (U p2162)) p2228
lemma p2230 : Aug 2 14 50 12 316 0 0 := Z 0 0 12 (V (U p2162)) p2229
lemma p2231 : Aug 2 14 51 12 324 0 0 := Z 0 0 12 (V (U p2162)) p2230
lemma p2232 : Aug 2 14 52 12 332 0 0 := Z 0 0 12 (V (U p2162)) p2231
lemma p2233 : Aug 2 14 53 12 340 0 0 := Z 0 0 12 (V (U p2162)) p2232
lemma p2234 : Aug 2 14 54 12 348 0 0 := Z 0 0 12 (V (U p2162)) p2233
lemma p2235 : Aug 2 14 55 12 356 0 0 := Z 0 0 12 (V (U p2162)) p2234
lemma p2236 : Aug 2 14 56 12 364 0 0 := Z 0 0 12 (V (U p2162)) p2235
lemma p2237 : Aug 2 14 57 12 372 0 0 := Z 0 0 12 (V (U p2162)) p2236
lemma p2238 : Aug 2 14 58 12 380 0 0 := Z 0 0 12 (V (U p2162)) p2237
lemma p2239 : Aug 2 14 59 12 388 0 0 := Z 0 0 12 (V (U p2162)) p2238
lemma p2240 : Aug 2 14 60 12 396 0 0 := Z 0 0 12 (V (U p2162)) p2239
lemma p2241 : Aug 2 14 61 12 404 0 0 := Z 0 0 12 (V (U p2162)) p2240
lemma p2242 : Aug 2 14 62 12 412 0 0 := Z 0 0 12 (V (U p2162)) p2241
lemma p2243 : Aug 2 14 63 12 420 0 0 := Z 0 0 12 (V (U p2162)) p2242
lemma p2244 : Aug 2 14 64 12 428 0 0 := Z 0 0 12 (V (U p2162)) p2243
lemma p2245 : Aug 2 14 65 12 436 0 0 := Z 0 0 12 (V (U p2162)) p2244
lemma p2246 : Aug 2 14 66 12 444 0 0 := Z 0 0 12 (V (U p2162)) p2245
lemma p2247 : Aug 2 14 67 12 452 0 0 := Z 0 0 12 (V (U p2162)) p2246
lemma p2248 : Aug 2 14 68 12 460 0 0 := Z 0 0 12 (V (U p2162)) p2247
lemma p2249 : Aug 2 14 69 12 468 0 0 := Z 0 0 12 (V (U p2162)) p2248
lemma p2250 : Aug 1 14 68 0 408 0 8 := matrix_leaf (by decide)
lemma p2251 : Aug 1 14 66 0 396 0 8 := matrix_leaf (by decide)
lemma p2252 : Aug 1 14 64 0 384 0 8 := matrix_leaf (by decide)
lemma p2253 : Aug 1 14 62 0 372 0 8 := matrix_leaf (by decide)
lemma p2254 : Aug 1 14 60 0 360 0 8 := matrix_leaf (by decide)
lemma p2255 : Aug 1 14 58 0 348 0 8 := matrix_leaf (by decide)
lemma p2256 : Aug 1 14 56 0 336 0 8 := matrix_leaf (by decide)
lemma p2257 : Aug 1 14 54 0 324 0 8 := matrix_leaf (by decide)
lemma p2258 : Aug 1 14 52 0 312 0 8 := matrix_leaf (by decide)
lemma p2259 : Aug 1 14 50 0 300 0 8 := matrix_leaf (by decide)
lemma p2260 : Aug 1 14 48 0 288 0 8 := matrix_leaf (by decide)
lemma p2261 : Aug 1 14 46 0 276 0 8 := matrix_leaf (by decide)
lemma p2262 : Aug 1 14 44 0 264 0 8 := matrix_leaf (by decide)
lemma p2263 : Aug 1 14 42 0 252 0 8 := matrix_leaf (by decide)
lemma p2264 : Aug 1 14 40 0 240 0 8 := matrix_leaf (by decide)
lemma p2265 : Aug 1 14 38 0 228 0 8 := matrix_leaf (by decide)
lemma p2266 : Aug 1 2 13 0 4 11 0 := matrix_leaf (by decide)
lemma p2267 : Aug 1 2 12 0 12 6 0 := matrix_leaf (by decide)
lemma p2268 : Aug 2 2 6 1 2 3 1 := Z 1 0 1 (V (U p2)) p570
lemma p2269 : Aug 2 2 7 1 3 3 1 := Z 1 0 1 (V (U p2)) (U p2268)
lemma p2270 : Aug 2 2 8 1 3 4 1 := Z 1 0 1 (V (U p2)) p2269
lemma p2271 : Aug 2 2 9 1 3 5 1 := Z 1 0 1 (V (U p2)) p2270
lemma p2272 : Aug 2 2 10 1 3 6 1 := Z 1 0 1 (V (U p2)) p2271
lemma p2273 : Aug 2 2 11 1 3 7 1 := Z 1 0 1 (V (U p2)) p2272
lemma p2274 : Aug 2 2 12 1 3 8 1 := Z 1 0 1 (V (U p2)) p2273
lemma p2275 : Aug 1 2 10 0 10 5 0 := matrix_leaf (by decide)
lemma p2276 : Aug 1 2 8 0 8 4 0 := matrix_leaf (by decide)
lemma p2277 : Aug 1 2 6 0 6 3 0 := matrix_leaf (by decide)
lemma p2278 : Aug 2 2 6 0 2 4 2 := Z 2 0 0 (V (U p2)) p262
lemma p2279 : Aug 1 2 4 0 4 2 0 := matrix_leaf (by decide)
lemma p2280 : Aug 2 6 7 1 9 3 5 := Z 5 0 1 (V (U p2277)) p1504
lemma p2281 : Aug 2 6 8 1 12 3 5 := Z 5 0 1 (V (U p2277)) p2280
lemma p2282 : Aug 2 8 8 2 16 2 6 := Y 2 1 1 (U p2270) p2281
lemma p2283 : Aug 2 8 9 2 20 2 6 := Z 6 0 2 (V (U p2276)) p2282
lemma p2284 : Aug 2 8 10 2 24 2 6 := Z 6 0 2 (V (U p2276)) p2283
lemma p2285 : Aug 2 10 10 3 30 1 7 := Y 1 1 2 (U p2272) p2284
lemma p2286 : Aug 2 10 11 3 35 1 7 := Z 7 0 3 (V (U p2275)) p2285
lemma p2287 : Aug 2 10 12 3 40 1 7 := Z 7 0 3 (V (U p2275)) p2286
lemma p2288 : Aug 2 12 12 4 48 0 8 := Y 0 1 3 (U p2274) p2287
lemma p2289 : Aug 2 12 13 4 54 0 8 := Z 8 0 4 (V (U p2267)) p2288
lemma p2290 : Aug 2 13 13 4 65 0 8 := Y 0 0 4 (U p2266) p2289
lemma p2291 : Aug 2 13 14 4 76 8 0 := Z 0 0 4 (V (U p2266)) (V p2290)
lemma p2292 : Aug 1 13 14 0 28 0 11 := matrix_leaf (by decide)
lemma p2293 : Aug 1 12 13 0 24 11 0 := matrix_leaf (by decide)
lemma p2294 : Aug 1 12 12 0 72 0 6 := matrix_leaf (by decide)
lemma p2295 : Aug 1 12 12 0 24 0 10 := matrix_leaf (by decide)
lemma p2296 : Aug 3 3 9 0 10 14 1 := Z 1 0 0 (V (U p87)) p1269
lemma p2297 : Aug 3 3 11 1 12 16 0 := Z 0 1 0 (V (U p395)) p2296
lemma p2298 : Aug 1 3 9 0 3 8 0 := matrix_leaf (by decide)
lemma p2299 : Aug 2 3 7 0 3 5 3 := Z 3 0 0 (V (U p66)) p1503
lemma p2300 : Aug 2 3 8 0 3 6 3 := Z 3 0 0 (V (U p66)) p2299
lemma p2301 : Aug 2 3 9 0 3 7 3 := Z 3 0 0 (V (U p66)) p2300
lemma p2302 : Aug 3 3 6 0 5 11 1 := Z 1 0 0 (V (U p87)) (V (U p223))
lemma p2303 : Aug 3 3 8 1 7 13 0 := Z 0 1 0 (V (U p395)) p2302
lemma p2304 : Aug 2 3 5 2 0 3 1 := Z 1 0 2 (V (U p66)) p238
lemma p2305 : Aug 2 3 6 2 0 4 1 := Z 1 0 2 (V (U p66)) p2304
lemma p2306 : Aug 3 6 6 0 10 2 11 := Y 2 0 0 (U p1522) (U p205)
lemma p2307 : Aug 3 6 8 2 14 12 0 := Z 0 2 0 (V (U p2305)) (V p2306)
lemma p2308 : Aug 3 8 9 3 21 0 11 := Z 11 1 2 (V p2303) (V p2307)
lemma p2309 : Aug 3 9 10 3 28 14 0 := Z 0 0 3 (V (U p2301)) (V p2308)
lemma p2310 : Aug 3 9 11 3 36 14 0 := Z 0 0 3 (V (U p2298)) p2309
lemma p2311 : Aug 3 11 12 4 48 0 13 := Z 13 1 3 (V p2297) (V p2310)
lemma p2312 : Aug 1 9 11 0 45 6 0 := matrix_leaf (by decide)
lemma p2313 : Aug 1 2 9 0 9 0 1 := matrix_leaf (by decide)
lemma p2314 : Aug 2 2 6 0 3 3 2 := Z 2 0 0 (U (V (U p2))) p262
lemma p2315 : Aug 2 2 7 0 3 4 2 := Z 2 0 0 (V (U p2)) p2314
lemma p2316 : Aug 2 2 8 0 4 4 2 := Z 2 0 0 (U (V (U p2))) p2315
lemma p2317 : Aug 2 2 9 0 4 5 2 := Z 2 0 0 (V (U p2)) p2316
lemma p2318 : Aug 1 2 7 0 7 0 1 := matrix_leaf (by decide)
lemma p2319 : Aug 2 2 7 1 2 4 1 := Z 1 0 1 (V (U p2)) p2268
lemma p2320 : Aug 1 2 5 0 5 0 1 := matrix_leaf (by decide)
lemma p2321 : Aug 2 5 5 1 10 0 4 := Y 0 0 1 (U p645) p280
lemma p2322 : Aug 2 5 6 1 10 1 4 := Z 4 0 1 (V (U p2320)) p2321
lemma p2323 : Aug 2 5 7 1 10 2 4 := Z 4 0 1 (V (U p2320)) p2322
lemma p2324 : Aug 2 7 7 2 14 1 5 := Y 1 1 1 (U p2319) p2323
lemma p2325 : Aug 2 7 8 2 14 2 5 := Z 5 0 2 (V (U p2318)) p2324
lemma p2326 : Aug 2 7 9 2 14 3 5 := Z 5 0 2 (V (U p2318)) p2325
lemma p2327 : Aug 2 9 9 2 18 3 7 := Y 3 0 2 p2317 p2326
lemma p2328 : Aug 2 9 10 2 18 4 7 := Z 7 0 2 (V (U p2313)) p2327
lemma p2329 : Aug 2 9 11 2 18 5 7 := Z 7 0 2 (V (U p2313)) p2328
lemma p2330 : Aug 1 9 9 0 36 0 5 := matrix_leaf (by decide)
lemma p2331 : Aug 1 2 7 1 6 0 0 := matrix_leaf (by decide)
lemma p2332 : Aug 2 2 7 0 1 6 2 := Z 2 0 0 (V (U p2)) p1104
lemma p2333 : Aug 1 2 5 1 4 0 0 := matrix_leaf (by decide)
lemma p2334 : Aug 2 7 7 1 21 0 6 := Y 0 0 1 (U p2332) p1121
lemma p2335 : Aug 2 7 8 2 21 0 5 := Z 5 1 1 (V (U p2331)) p2334
lemma p2336 : Aug 2 7 9 3 21 0 4 := Z 4 1 2 (V (U p2331)) p2335
lemma p2337 : Aug 3 6 7 2 12 1 8 := Z 8 1 1 (V (U p1616)) (V p1618)
lemma p2338 : Aug 3 7 7 2 18 1 8 := Y 1 0 2 (U p2029) p2337
lemma p2339 : Aug 1 2 6 0 4 4 0 := matrix_leaf (by decide)
lemma p2340 : Aug 1 2 4 1 3 0 0 := matrix_leaf (by decide)
lemma p2341 : Aug 2 4 5 2 4 1 2 := Z 2 0 2 (V (U p2279)) p149
lemma p2342 : Aug 2 4 6 3 4 1 1 := Z 1 1 2 (V (U p2340)) p2341
lemma p2343 : Aug 2 6 6 4 6 0 2 := Y 0 1 3 p2268 p2342
lemma p2344 : Aug 2 6 7 4 10 2 0 := Z 0 0 4 (V (U p2339)) (V p2343)
lemma p2345 : Aug 1 5 6 0 10 4 0 := matrix_leaf (by decide)
lemma p2346 : Aug 1 2 5 0 4 3 0 := matrix_leaf (by decide)
lemma p2351 : Aug 6 7 7 11 9 3 3 := Y 3 4 7 (U p2344) (U p1674)
lemma p2352 : Aug 7 7 9 13 4 11 7 := Z 7 2 11 (V (U p2338)) (V (U p2351))
lemma p2353 : Aug 7 9 9 16 4 8 11 := Y 8 3 13 (U p2336) p2352
lemma p2354 : Aug 9 9 9 18 2 11 18 := X 2 2 16 p2327 p2353
lemma p2355 : Aug 9 9 10 18 2 16 18 := Z 18 0 18 (V (U p2330)) p2354
lemma p2356 : Aug 9 9 11 18 2 21 18 := Z 18 0 18 (V (U p2330)) p2355
lemma p2357 : Aug 9 11 11 20 26 0 25 := Y 0 2 18 (U p2329) (U p2356)
lemma p2358 : Aug 9 11 12 20 32 0 25 := Z 25 0 20 (V (U p2312)) p2357
lemma p2359 : Aug 11 12 12 24 0 28 38 := Y 28 4 20 (U p2311) (U p2358)
lemma p2360 : Aug 12 12 12 24 0 28 48 := X 0 0 24 p2295 p2359
lemma p2361 : Aug 12 12 13 24 0 34 48 := Z 48 0 24 (V (U p2294)) p2360
lemma p2362 : Aug 12 13 13 24 45 0 48 := Y 0 0 24 (U p2293) (U p2361)
lemma p2363 : Aug 13 13 14 28 0 56 41 := Z 41 4 24 (V (U p2290)) (V (U p2362))
lemma p2364 : Aug 13 14 14 28 56 0 52 := Y 0 0 28 (U p2292) (U p2363)
lemma p2365 : Aug 13 14 16 32 64 0 48 := Z 48 4 28 (V (U p2291)) p2364
lemma p2366 : Aug 13 14 18 36 72 0 44 := Z 44 4 32 (V (U p2291)) p2365
lemma p2367 : Aug 13 14 20 40 80 0 40 := Z 40 4 36 (V (U p2291)) p2366
lemma p2368 : Aug 13 14 22 44 88 0 36 := Z 36 4 40 (V (U p2291)) p2367
lemma p2369 : Aug 13 14 24 48 96 0 32 := Z 32 4 44 (V (U p2291)) p2368
lemma p2370 : Aug 13 14 26 52 104 0 28 := Z 28 4 48 (V (U p2291)) p2369
lemma p2371 : Aug 13 14 28 56 112 0 24 := Z 24 4 52 (V (U p2291)) p2370
lemma p2372 : Aug 13 14 30 60 120 0 20 := Z 20 4 56 (V (U p2291)) p2371
lemma p2373 : Aug 13 14 32 64 128 0 16 := Z 16 4 60 (V (U p2291)) p2372
lemma p2374 : Aug 13 14 34 68 136 0 12 := Z 12 4 64 (V (U p2291)) p2373
lemma p2375 : Aug 13 14 36 72 144 0 8 := Z 8 4 68 (V (U p2291)) p2374
lemma p2376 : Aug 13 14 38 76 152 0 4 := Z 4 4 72 (V (U p2291)) p2375
lemma p2377 : Aug 1 2 14 0 8 10 0 := matrix_leaf (by decide)
lemma p2378 : Aug 1 2 13 0 8 9 0 := matrix_leaf (by decide)
lemma p2379 : Aug 2 2 9 1 4 4 1 := Z 1 0 1 (V (U p2)) (U p2270)
lemma p2380 : Aug 2 2 10 1 4 5 1 := Z 1 0 1 (V (U p2)) p2379
lemma p2381 : Aug 2 2 11 1 5 5 1 := Z 1 0 1 (V (U p2)) (U p2380)
lemma p2382 : Aug 2 2 12 1 5 6 1 := Z 1 0 1 (V (U p2)) p2381
lemma p2383 : Aug 2 2 8 1 2 5 1 := Z 1 0 1 (V (U p2)) p2319
lemma p2384 : Aug 2 6 8 3 6 3 3 := Z 3 0 3 (V (U p2277)) p2182
lemma p2385 : Aug 2 8 8 4 8 2 4 := Y 2 1 3 p2383 p2384
lemma p2386 : Aug 2 8 9 4 12 2 4 := Z 4 0 4 (V (U p2276)) p2385
lemma p2387 : Aug 2 8 10 4 16 2 4 := Z 4 0 4 (V (U p2276)) p2386
lemma p2388 : Aug 2 10 10 5 20 1 5 := Y 1 1 4 p2380 p2387
lemma p2389 : Aug 2 10 11 5 25 1 5 := Z 5 0 5 (V (U p2275)) p2388
lemma p2390 : Aug 2 10 12 6 25 1 4 := Z 4 1 5 (V (U p2173)) p2389
lemma p2391 : Aug 2 12 12 7 30 0 5 := Y 0 1 6 p2382 p2390
lemma p2392 : Aug 2 12 13 8 30 0 4 := Z 4 1 7 (V (U p2164)) p2391
lemma p2393 : Aug 2 13 13 8 39 0 4 := Y 0 0 8 (U p2378) p2392
lemma p2394 : Aug 2 13 14 8 46 0 4 := Z 4 0 8 (V (U p2163)) p2393
lemma p2395 : Aug 2 14 14 8 56 0 4 := Y 0 0 8 (U p2377) p2394
lemma p2396 : Aug 2 14 15 8 64 0 4 := Z 4 0 8 (V (U p2162)) p2395
lemma p2397 : Aug 2 14 16 8 72 0 4 := Z 4 0 8 (V (U p2162)) p2396
lemma p2398 : Aug 2 14 17 8 80 0 4 := Z 4 0 8 (V (U p2162)) p2397
lemma p2399 : Aug 2 14 18 8 88 0 4 := Z 4 0 8 (V (U p2162)) p2398
lemma p2400 : Aug 2 14 19 8 96 0 4 := Z 4 0 8 (V (U p2162)) p2399
lemma p2401 : Aug 2 14 20 8 104 0 4 := Z 4 0 8 (V (U p2162)) p2400
lemma p2402 : Aug 2 14 21 8 112 0 4 := Z 4 0 8 (V (U p2162)) p2401
lemma p2403 : Aug 2 14 22 8 120 0 4 := Z 4 0 8 (V (U p2162)) p2402
lemma p2404 : Aug 2 14 23 8 128 0 4 := Z 4 0 8 (V (U p2162)) p2403
lemma p2405 : Aug 2 14 24 8 136 0 4 := Z 4 0 8 (V (U p2162)) p2404
lemma p2406 : Aug 2 14 25 8 144 0 4 := Z 4 0 8 (V (U p2162)) p2405
lemma p2407 : Aug 1 14 24 0 144 0 8 := matrix_leaf (by decide)
lemma p2408 : Aug 1 14 22 0 132 0 8 := matrix_leaf (by decide)
lemma p2409 : Aug 1 14 20 0 120 0 8 := matrix_leaf (by decide)
lemma p2410 : Aug 1 14 18 0 108 0 8 := matrix_leaf (by decide)
lemma p2411 : Aug 1 14 16 0 96 0 8 := matrix_leaf (by decide)
lemma p2412 : Aug 1 14 16 0 80 0 9 := matrix_leaf (by decide)
lemma p2413 : Aug 1 2 14 0 10 9 0 := matrix_leaf (by decide)
lemma p2414 : Aug 1 2 13 0 10 8 0 := matrix_leaf (by decide)
lemma p2415 : Aug 1 2 12 0 10 7 0 := matrix_leaf (by decide)
lemma p2416 : Aug 1 2 12 0 8 8 0 := matrix_leaf (by decide)
lemma p2417 : Aug 1 2 11 0 10 6 0 := matrix_leaf (by decide)
lemma p2418 : Aug 1 2 11 0 8 7 0 := matrix_leaf (by decide)
lemma p2419 : Aug 2 6 7 3 6 2 3 := Z 3 0 3 (V (U p2277)) p2181
lemma p2420 : Aug 2 6 8 3 9 2 3 := Z 3 0 3 (V (U p2277)) p2419
lemma p2421 : Aug 2 8 8 4 12 1 4 := Y 1 1 3 p2270 p2420
lemma p2422 : Aug 2 8 9 5 12 1 3 := Z 3 1 4 (V (U p2178)) p2421
lemma p2423 : Aug 2 8 10 6 12 1 2 := Z 2 1 5 (V (U p2178)) p2422
lemma p2424 : Aug 2 10 10 7 15 0 3 := Y 0 1 6 p2272 p2423
lemma p2425 : Aug 2 10 11 8 15 0 2 := Z 2 1 7 (V (U p2173)) p2424
lemma p2426 : Aug 2 11 11 8 22 0 2 := Y 0 0 8 (U p2418) p2425
lemma p2427 : Aug 2 11 12 8 28 0 2 := Z 2 0 8 (V (U p2417)) p2426
lemma p2428 : Aug 2 12 12 8 36 0 2 := Y 0 0 8 (U p2416) p2427
lemma p2429 : Aug 2 12 13 8 43 0 2 := Z 2 0 8 (V (U p2415)) p2428
lemma p2430 : Aug 2 13 13 8 52 0 2 := Y 0 0 8 (U p2378) p2429
lemma p2431 : Aug 2 13 14 8 60 0 2 := Z 2 0 8 (V (U p2414)) p2430
lemma p2432 : Aug 2 14 14 8 70 0 2 := Y 0 0 8 (U p2377) p2431
lemma p2433 : Aug 2 14 15 8 79 0 2 := Z 2 0 8 (V (U p2413)) p2432
lemma p2434 : Aug 1 14 14 0 70 0 9 := matrix_leaf (by decide)
lemma p2435 : Aug 1 14 14 0 56 0 10 := matrix_leaf (by decide)
lemma p2436 : Aug 1 12 13 0 60 8 0 := matrix_leaf (by decide)
lemma p2437 : Aug 1 12 13 0 48 9 0 := matrix_leaf (by decide)
lemma p2438 : Aug 1 2 12 0 6 9 0 := matrix_leaf (by decide)
lemma p2439 : Aug 2 2 6 0 5 7 0 := Z 0 0 0 (V (U p26)) p256
lemma p2440 : Aug 2 2 7 0 7 7 0 := Z 0 0 0 (V (U p26)) (U p2439)
lemma p2441 : Aug 2 2 8 0 7 9 0 := Z 0 0 0 (V (U p26)) p2440
lemma p2442 : Aug 2 2 9 0 9 9 0 := Z 0 0 0 (V (U p26)) (U p2441)
lemma p2443 : Aug 2 2 10 0 9 11 0 := Z 0 0 0 (V (U p26)) p2442
lemma p2444 : Aug 2 2 11 0 9 13 0 := Z 0 0 0 (V (U p26)) p2443
lemma p2445 : Aug 1 2 10 0 6 7 0 := matrix_leaf (by decide)
lemma p2446 : Aug 1 2 9 1 8 0 0 := matrix_leaf (by decide)
lemma p2447 : Aug 2 7 8 3 14 1 4 := Z 4 1 2 (V (U p2331)) p2324
lemma p2448 : Aug 2 7 9 4 14 1 3 := Z 3 1 3 (V (U p2331)) p2447
lemma p2449 : Aug 2 9 9 5 18 0 4 := Y 0 1 4 p2379 p2448
lemma p2450 : Aug 2 9 10 6 18 0 3 := Z 3 1 5 (V (U p2446)) p2449
lemma p2451 : Aug 2 10 10 6 25 0 3 := Y 0 0 6 (U p2445) p2450
lemma p2452 : Aug 2 10 11 6 32 3 0 := Z 0 0 6 (V (U p2445)) (V p2451)
lemma p2453 : Aug 2 11 12 6 45 0 3 := Z 3 0 6 (V (U p2444)) (V p2452)
lemma p2454 : Aug 2 12 12 6 54 0 3 := Y 0 0 6 (U p2438) p2453
lemma p2455 : Aug 2 2 11 1 4 6 1 := Z 1 0 1 (V (U p2)) p2380
lemma p2456 : Aug 1 2 10 0 8 6 0 := matrix_leaf (by decide)
lemma p2457 : Aug 2 2 6 1 4 4 0 := Z 0 0 1 (V p7) (U p8)
lemma p2458 : Aug 2 2 8 1 5 6 0 := Z 0 0 1 (V p7) p2457
lemma p2459 : Aug 2 2 10 1 6 8 0 := Z 0 0 1 (V p7) p2458
lemma p2460 : Aug 1 2 8 0 6 5 0 := matrix_leaf (by decide)
lemma p2461 : Aug 2 5 6 2 5 2 3 := Z 3 0 2 (V (U p2320)) p571
lemma p2462 : Aug 2 5 7 2 5 3 3 := Z 3 0 2 (V (U p2320)) p2461
lemma p2463 : Aug 2 7 7 3 7 2 4 := Y 2 1 2 p2319 p2462
lemma p2464 : Aug 2 7 8 4 7 2 3 := Z 3 1 3 (V (U p2331)) p2463
lemma p2465 : Aug 2 8 8 4 12 2 3 := Y 2 0 4 (U p2460) p2464
lemma p2466 : Aug 2 8 10 5 17 2 2 := Z 2 1 4 (V p2458) p2465
lemma p2467 : Aug 2 10 10 6 25 1 2 := Y 1 1 5 (U p2459) p2466
lemma p2468 : Aug 2 10 11 6 31 1 2 := Z 2 0 6 (V (U p2456)) p2467
lemma p2469 : Aug 2 11 12 7 35 3 0 := Z 0 1 6 (V p2455) (V p2468)
lemma p2470 : Aug 2 8 9 4 16 1 4 := Z 4 0 4 (V (U p2276)) p2421
lemma p2471 : Aug 2 8 10 4 20 1 4 := Z 4 0 4 (V (U p2276)) p2470
lemma p2472 : Aug 2 10 10 5 25 0 5 := Y 0 1 4 (U p2380) p2471
lemma p2473 : Aug 2 10 11 5 30 0 5 := Z 5 0 5 (V (U p2275)) p2472
lemma p2474 : Aug 1 10 10 0 40 0 6 := matrix_leaf (by decide)
lemma p2475 : Aug 2 5 6 3 5 1 2 := Z 2 1 2 (V (U p2333)) p571
lemma p2476 : Aug 2 5 7 4 5 1 1 := Z 1 1 3 (V (U p2333)) p2475
lemma p2477 : Aug 2 7 7 5 7 0 2 := Y 0 1 4 p2319 p2476
lemma p2478 : Aug 2 7 8 6 7 0 1 := Z 1 1 5 (V (U p2331)) p2477
lemma p2479 : Aug 2 8 8 6 12 0 1 := Y 0 0 6 (U p2460) p2478
lemma p2480 : Aug 2 8 9 6 17 1 0 := Z 0 0 6 (V (U p2460)) (V p2479)
lemma p2481 : Aug 2 8 10 6 22 1 0 := Z 0 0 6 (V (U p2460)) p2480
lemma p2482 : Aug 2 2 6 0 4 5 1 := Z 1 0 0 (V p7) p296
lemma p2483 : Aug 1 2 6 0 2 5 0 := matrix_leaf (by decide)
lemma p2484 : Aug 2 6 6 1 15 1 4 := Y 1 0 1 (U p2483) p2322
lemma p2485 : Aug 2 6 8 1 19 2 4 := Z 4 0 1 (V p2482) p2484
lemma p2486 : Aug 2 8 8 2 24 1 5 := Y 1 1 1 (U p2383) p2485
lemma p2487 : Aug 1 2 7 0 6 4 0 := matrix_leaf (by decide)
lemma p2488 : Aug 1 2 6 1 5 0 0 := matrix_leaf (by decide)
lemma p2489 : Aug 2 4 6 3 2 2 1 := Z 1 1 2 (V (U p2340)) p473
lemma p2490 : Aug 2 6 6 4 3 1 2 := Y 1 1 3 p1247 p2489
lemma p2491 : Aug 2 6 7 5 3 1 1 := Z 1 1 4 (V (U p2488)) p2490
lemma p2492 : Aug 2 7 7 5 7 1 1 := Y 1 0 5 (U p2487) p2491
lemma p2493 : Aug 2 7 8 5 11 1 1 := Z 1 0 5 (V (U p2487)) p2492
lemma p2494 : Aug 2 8 8 5 16 1 1 := Y 1 0 5 (U p2460) p2493
lemma p2495 : Aug 2 2 6 0 3 6 1 := Z 1 0 0 (V p7) p145
lemma p2496 : Aug 2 6 6 1 12 2 4 := Y 2 0 1 (U p2495) p1505
lemma p2497 : Aug 2 6 8 2 13 3 3 := Z 3 1 1 (V p1247) p2496
lemma p2498 : Aug 2 4 6 2 9 1 1 := Z 1 1 1 (V (U p8)) p357
lemma p2499 : Aug 2 6 6 3 12 0 2 := Y 0 1 2 (U p2268) p2498
lemma p2500 : Aug 2 6 6 1 9 2 5 := Y 2 0 1 p2314 p1505
lemma p2501 : Aug 2 4 6 2 7 2 1 := Z 1 1 1 (V p114) p357
lemma p2502 : Aug 1 4 4 0 4 0 3 := matrix_leaf (by decide)
lemma p2503 : Aug 4 6 6 5 5 4 5 := Y 4 2 3 (U p2501) p1493
lemma p2504 : Aug 6 6 6 6 4 7 9 := X 4 1 5 p2500 (V p2503)
lemma p2505 : Aug 6 6 8 9 6 7 6 := Z 6 3 6 (U (V (U p2499))) p2504
lemma p2506 : Aug 6 8 8 11 10 4 9 := Y 4 2 9 (U p2497) (U p2505)
lemma p2507 : Aug 8 8 8 16 5 5 10 := X 5 5 11 p2494 p2506
lemma p2508 : Aug 8 8 10 18 6 10 8 := Z 8 2 16 (V (U p2486)) p2507
lemma p2509 : Aug 8 10 10 24 7 4 8 := Y 4 6 18 (U p2481) p2508
lemma p2510 : Aug 10 10 10 30 1 5 10 := X 1 6 24 p2467 p2509
lemma p2511 : Aug 10 10 11 30 5 7 10 := Z 10 0 30 (V (U p2474)) (U p2510)
lemma p2512 : Aug 10 11 12 35 7 15 0 := Z 0 5 30 (V (U p2473)) (V (U p2511))
lemma p2513 : Aug 11 12 12 42 18 0 0 := Y 0 7 35 (U p2469) (U p2512)
lemma p2514 : Aug 12 12 13 48 0 3 12 := Z 12 6 42 (V (U p2454)) (V (U p2513))
lemma p2515 : Aug 12 13 13 48 12 0 12 := Y 0 0 48 (U p2437) (U p2514)
lemma p2516 : Aug 12 13 14 48 20 0 12 := Z 12 0 48 (V (U p2436)) p2515
lemma p2517 : Aug 13 14 14 56 0 12 14 := Y 12 8 48 (U p2431) (U p2516)
lemma p2518 : Aug 14 14 14 56 0 14 22 := X 0 0 56 p2435 (V p2517)
lemma p2519 : Aug 14 14 15 56 0 31 14 := Z 14 0 56 (V (U p2434)) (V p2518)
lemma p2520 : Aug 14 15 16 64 0 16 23 := Z 23 8 56 (V (U p2433)) (V p2519)
lemma p2521 : Aug 14 16 16 64 0 16 32 := Y 16 0 64 (U p2412) p2520
lemma p2522 : Aug 14 16 17 64 0 24 32 := Z 32 0 64 (V (U p2411)) p2521
lemma p2523 : Aug 14 16 18 64 0 32 32 := Z 32 0 64 (V (U p2411)) p2522
lemma p2524 : Aug 14 18 18 72 0 24 36 := Y 24 8 64 (U p2399) p2523
lemma p2525 : Aug 14 18 19 72 0 32 36 := Z 36 0 72 (V (U p2410)) p2524
lemma p2526 : Aug 14 18 20 72 0 40 36 := Z 36 0 72 (V (U p2410)) p2525
lemma p2527 : Aug 14 20 20 80 0 32 40 := Y 32 8 72 (U p2401) p2526
lemma p2528 : Aug 14 20 21 80 0 40 40 := Z 40 0 80 (V (U p2409)) p2527
lemma p2529 : Aug 14 20 22 80 0 48 40 := Z 40 0 80 (V (U p2409)) p2528
lemma p2530 : Aug 14 22 22 88 0 40 44 := Y 40 8 80 (U p2403) p2529
lemma p2531 : Aug 14 22 23 88 0 48 44 := Z 44 0 88 (V (U p2408)) p2530
lemma p2532 : Aug 14 23 24 96 0 48 40 := Z 40 8 88 (V (U p2404)) (V p2531)
lemma p2533 : Aug 14 24 24 96 0 48 48 := Y 48 0 96 (U p2407) p2532
lemma p2534 : Aug 14 24 25 96 0 56 48 := Z 48 0 96 (V (U p2407)) p2533
lemma p2535 : Aug 14 25 26 104 0 52 48 := Z 48 8 96 (V (U p2406)) (V p2534)
lemma p2536 : Aug 14 25 28 112 0 56 40 := Z 40 8 104 (V (U p2406)) p2535
lemma p2537 : Aug 14 25 30 120 0 60 32 := Z 32 8 112 (V (U p2406)) p2536
lemma p2538 : Aug 14 25 32 128 0 64 24 := Z 24 8 120 (V (U p2406)) p2537
lemma p2539 : Aug 14 25 34 136 0 68 16 := Z 16 8 128 (V (U p2406)) p2538
lemma p2540 : Aug 14 25 36 144 0 72 8 := Z 8 8 136 (V (U p2406)) p2539
lemma p2541 : Aug 14 25 38 152 0 76 0 := Z 0 8 144 (V (U p2406)) p2540
lemma p2542 : Aug 14 38 38 228 0 0 4 := Y 0 76 152 (U p2376) p2541
lemma p2543 : Aug 14 38 39 228 0 12 0 := Z 0 0 228 (V (U p2265)) (V p2542)
lemma p2544 : Aug 14 39 40 240 0 0 0 := Z 0 12 228 (V (U p2219)) (V p2543)
lemma p2545 : Aug 14 40 40 240 0 0 8 := Y 0 0 240 (U p2264) p2544
lemma p2546 : Aug 14 40 41 240 0 16 0 := Z 0 0 240 (V (U p2264)) (V p2545)
lemma p2547 : Aug 14 41 42 252 0 0 4 := Z 4 12 240 (V (U p2221)) (V p2546)
lemma p2548 : Aug 14 42 42 252 0 0 12 := Y 0 0 252 (U p2263) p2547
lemma p2549 : Aug 14 42 43 252 0 20 0 := Z 0 0 252 (V (U p2263)) (V p2548)
lemma p2550 : Aug 14 43 44 264 0 0 8 := Z 8 12 252 (V (U p2223)) (V p2549)
lemma p2551 : Aug 14 44 44 264 0 0 16 := Y 0 0 264 (U p2262) p2550
lemma p2552 : Aug 14 44 45 264 0 24 0 := Z 0 0 264 (V (U p2262)) (V p2551)
lemma p2553 : Aug 14 45 46 276 0 0 12 := Z 12 12 264 (V (U p2225)) (V p2552)
lemma p2554 : Aug 14 46 46 276 0 0 20 := Y 0 0 276 (U p2261) p2553
lemma p2555 : Aug 14 46 47 276 0 28 0 := Z 0 0 276 (V (U p2261)) (V p2554)
lemma p2556 : Aug 14 47 48 288 0 0 16 := Z 16 12 276 (V (U p2227)) (V p2555)
lemma p2557 : Aug 14 48 48 288 0 0 24 := Y 0 0 288 (U p2260) p2556
lemma p2558 : Aug 14 48 49 288 0 32 0 := Z 0 0 288 (V (U p2260)) (V p2557)
lemma p2559 : Aug 14 49 50 300 0 0 20 := Z 20 12 288 (V (U p2229)) (V p2558)
lemma p2560 : Aug 14 50 50 300 0 0 28 := Y 0 0 300 (U p2259) p2559
lemma p2561 : Aug 14 50 51 300 0 36 0 := Z 0 0 300 (V (U p2259)) (V p2560)
lemma p2562 : Aug 14 51 52 312 0 0 24 := Z 24 12 300 (V (U p2231)) (V p2561)
lemma p2563 : Aug 14 52 52 312 0 0 32 := Y 0 0 312 (U p2258) p2562
lemma p2564 : Aug 14 52 53 312 0 40 0 := Z 0 0 312 (V (U p2258)) (V p2563)
lemma p2565 : Aug 14 53 54 324 0 0 28 := Z 28 12 312 (V (U p2233)) (V p2564)
lemma p2566 : Aug 14 54 54 324 0 0 36 := Y 0 0 324 (U p2257) p2565
lemma p2567 : Aug 14 54 55 324 0 44 0 := Z 0 0 324 (V (U p2257)) (V p2566)
lemma p2568 : Aug 14 55 56 336 0 0 32 := Z 32 12 324 (V (U p2235)) (V p2567)
lemma p2569 : Aug 14 56 56 336 0 0 40 := Y 0 0 336 (U p2256) p2568
lemma p2570 : Aug 14 56 57 336 0 48 0 := Z 0 0 336 (V (U p2256)) (V p2569)
lemma p2571 : Aug 14 57 58 348 0 0 36 := Z 36 12 336 (V (U p2237)) (V p2570)
lemma p2572 : Aug 14 58 58 348 0 0 44 := Y 0 0 348 (U p2255) p2571
lemma p2573 : Aug 14 58 59 348 0 52 0 := Z 0 0 348 (V (U p2255)) (V p2572)
lemma p2574 : Aug 14 59 60 360 0 0 40 := Z 40 12 348 (V (U p2239)) (V p2573)
lemma p2575 : Aug 14 60 60 360 0 0 48 := Y 0 0 360 (U p2254) p2574
lemma p2576 : Aug 14 60 61 360 0 56 0 := Z 0 0 360 (V (U p2254)) (V p2575)
lemma p2577 : Aug 14 61 62 372 0 0 44 := Z 44 12 360 (V (U p2241)) (V p2576)
lemma p2578 : Aug 14 62 62 372 0 0 52 := Y 0 0 372 (U p2253) p2577
lemma p2579 : Aug 14 62 63 372 0 60 0 := Z 0 0 372 (V (U p2253)) (V p2578)
lemma p2580 : Aug 14 63 64 384 0 0 48 := Z 48 12 372 (V (U p2243)) (V p2579)
lemma p2581 : Aug 14 64 64 384 0 0 56 := Y 0 0 384 (U p2252) p2580
lemma p2582 : Aug 14 64 65 384 0 64 0 := Z 0 0 384 (V (U p2252)) (V p2581)
lemma p2583 : Aug 14 65 66 396 0 0 52 := Z 52 12 384 (V (U p2245)) (V p2582)
lemma p2584 : Aug 14 66 66 396 0 0 60 := Y 0 0 396 (U p2251) p2583
lemma p2585 : Aug 14 66 67 396 0 68 0 := Z 0 0 396 (V (U p2251)) (V p2584)
lemma p2586 : Aug 14 67 68 408 0 0 56 := Z 56 12 396 (V (U p2247)) (V p2585)
lemma p2587 : Aug 14 68 68 408 0 0 64 := Y 0 0 408 (U p2250) p2586
lemma p2588 : Aug 14 68 69 408 0 72 0 := Z 0 0 408 (V (U p2250)) (V p2587)
lemma p2589 : Aug 14 69 70 420 0 0 60 := Z 60 12 408 (V (U p2249)) (V p2588)
lemma p2590 : Aug 14 69 72 432 0 0 48 := Z 48 12 420 (V (U p2249)) p2589
lemma p2591 : Aug 14 69 74 444 0 0 36 := Z 36 12 432 (V (U p2249)) p2590
lemma p2592 : Aug 14 69 76 456 0 0 24 := Z 24 12 444 (V (U p2249)) p2591
lemma p2593 : Aug 14 69 78 468 0 0 12 := Z 12 12 456 (V (U p2249)) p2592
lemma p2594 : Aug 14 69 80 480 0 0 0 := Z 0 12 468 (V (U p2249)) p2593
lemma p2595 : M 2 2 1 0 0 0 1 1 0 0 0 := R (by decide)
lemma p2596 : M 2 2 1 0 0 0 1 1 0 0 1 := R (by decide)
lemma p2597 : M 2 2 2 0 0 0 1 1 0 0 0 := K 1 0 0 p2595 p2596
lemma p2598 : M 2 1 2 0 0 0 1 1 0 2 0 := Q (by decide)
lemma p2599 : M 2 3 2 0 0 0 2 1 0 0 0 := J 0 0 0 p2597 p2598
lemma p2600 : M 2 1 2 0 0 0 1 1 0 0 2 := Q (by decide)
lemma p2601 : M 1 2 2 0 2 0 0 1 0 1 2 := P (by decide)
lemma p2602 : M 2 2 2 0 2 0 1 1 0 1 2 := I 2 0 0 p2601 (N 1 1 1 2 p2)
lemma p2603 : M 2 3 2 0 2 0 2 1 0 0 2 := J 0 0 0 p2600 p2602
lemma p2604 : M 2 3 4 0 2 0 2 1 0 0 0 := K 2 0 0 p2599 p2603
lemma p2605 : M 3 3 2 0 0 0 6 1 2 0 0 := J 0 0 0 p108 (N 1 2 2 0 (U (V p224)))
lemma p2606 : M 3 3 4 0 2 0 6 1 2 0 0 := K 6 0 0 p2605 (N 1 2 0 2 (U (V (U p225))))
lemma p2607 : M 5 3 4 0 2 0 8 1 0 0 0 := I 2 0 0 p2604 p2606
lemma p2608 : M 1 2 4 0 4 0 0 1 0 3 0 := P (by decide)
lemma p2609 : M 2 2 4 0 4 0 1 1 0 3 0 := I 4 0 0 p2608 (N 1 1 3 0 p140)
lemma p2610 : M 1 2 4 0 4 0 0 1 0 5 0 := P (by decide)
lemma p2611 : M 2 2 4 0 4 0 1 1 0 5 0 := I 4 0 0 p2610 (N 1 1 5 0 p140)
lemma p2612 : M 2 4 4 0 8 0 2 1 0 3 0 := J 0 0 0 p2609 p2611
lemma p2613 : M 5 4 4 0 8 0 8 1 0 3 0 := I 8 0 0 p2612 (N 1 2 3 0 p290)
lemma p2614 : M 5 7 4 0 10 0 16 1 0 0 0 := J 0 0 0 p2607 p2613
lemma p2615 : M 2 4 2 0 2 0 4 1 0 0 4 := J 0 0 0 p717 (N 1 0 2 4 (U p27))
lemma p2616 : M 5 4 2 0 2 1 11 1 0 0 4 := I 2 0 0 p2615 (N 1 2 0 4 (V (U p216)))
lemma p2617 : M 2 2 2 0 0 0 2 1 0 0 6 := I 0 0 0 p747 (N 1 1 0 6 p26)
lemma p2618 : M 2 2 4 0 0 0 2 1 0 0 6 := K 2 0 0 p2617 p751
lemma p2619 : M 2 4 4 0 4 0 4 1 0 0 6 := J 0 0 0 p2618 (N 1 0 2 6 (U p251))
lemma p2620 : M 5 4 4 0 4 2 11 1 0 0 6 := I 4 0 0 p2619 (N 1 2 0 6 p229)
lemma p2621 : M 5 4 6 0 6 3 11 1 0 0 4 := K 11 0 0 p2616 p2620
lemma p2622 : Aug 3 5 6 2 1 9 3 := Z 3 2 0 (V p88) (V p678)
lemma p2623 : M 5 7 6 2 15 1 14 1 0 0 4 := J 1 0 2 p2621 (N 1 0 4 4 (U p2622))
lemma p2624 : M 5 7 10 2 25 1 14 1 0 0 0 := K 14 0 2 p2614 p2623
lemma p2625 : M 2 2 1 0 0 0 2 1 5 0 0 := R (by decide)
lemma p2626 : M 2 2 1 0 0 0 2 1 5 0 1 := R (by decide)
lemma p2627 : M 2 2 2 0 0 0 2 1 5 0 0 := K 2 0 0 p2625 p2626
lemma p2628 : M 2 2 5 0 2 1 2 1 5 0 0 := K 2 0 0 p2627 (N 1 5 0 2 (U p59))
lemma p2629 : M 2 2 1 0 0 0 2 1 7 0 0 := R (by decide)
lemma p2630 : M 2 2 1 0 0 0 2 1 7 0 1 := R (by decide)
lemma p2631 : M 2 2 2 0 0 0 2 1 7 0 0 := K 2 0 0 p2629 p2630
lemma p2632 : M 2 2 1 0 0 0 2 1 9 0 0 := R (by decide)
lemma p2633 : M 2 2 1 0 0 0 2 1 9 0 1 := R (by decide)
lemma p2634 : M 2 2 2 0 0 0 2 1 9 0 0 := K 2 0 0 p2632 p2633
lemma p2635 : M 4 2 2 0 0 0 4 1 7 0 0 := I 0 0 0 p2631 p2634
lemma p2636 : M 4 2 5 0 2 2 4 1 7 0 0 := K 4 0 0 p2635 (N 1 7 0 2 (U (V p237)))
lemma p2637 : M 6 2 5 0 2 3 6 1 5 0 0 := I 2 0 0 p2628 p2636
lemma p2638 : Aug 5 5 6 3 0 12 8 := Z 8 1 2 (V (U p2321)) (V (U p670))
lemma p2639 : M 6 7 5 3 10 0 18 1 5 0 0 := J 0 0 3 p2637 (N 1 5 2 0 (U (V p2638)))
lemma p2640 : Aug 3 5 6 0 3 9 6 := Z 6 0 0 (V (U p646)) (V p657)
lemma p2641 : Aug 4 4 5 0 2 8 8 := Z 8 0 0 (V (U p298)) (V (U p313))
lemma p2642 : Aug 4 5 6 0 3 12 8 := Z 8 0 0 (V (U p1654)) (V p2641)
lemma p2643 : Aug 5 6 7 0 21 14 3 := Z 3 0 0 (V (U p2640)) (V (U p2642))
lemma p2644 : M 6 7 10 3 24 3 18 1 5 0 0 := K 18 3 0 p2639 (N 1 5 0 5 (V (U p2643)))
lemma p2645 : M 11 7 10 5 22 4 32 1 0 0 0 := I 22 2 3 p2624 p2644
lemma p2646 : M 1 2 2 0 0 0 0 1 0 7 0 := P (by decide)
lemma p2647 : M 2 2 2 0 0 0 2 1 0 7 0 := I 0 0 0 p2646 (N 1 1 7 0 p26)
lemma p2648 : M 2 2 5 0 3 0 2 1 0 7 0 := K 2 0 0 p2647 (N 1 0 7 2 (U p28))
lemma p2649 : M 5 2 5 1 2 3 4 1 0 7 0 := I 2 0 1 p2648 (N 1 2 7 0 (U p396))
lemma p2650 : M 1 2 2 0 0 0 0 1 0 9 0 := P (by decide)
lemma p2651 : M 2 2 2 0 0 2 0 1 0 9 0 := I 0 0 0 p2650 (N 1 1 9 0 (V p26))
lemma p2652 : M 2 1 2 0 0 2 0 1 0 11 0 := Q (by decide)
lemma p2653 : M 1 2 2 0 0 0 0 1 0 12 0 := P (by decide)
lemma p2654 : M 2 2 2 0 0 2 0 1 0 12 0 := I 0 0 0 p2653 (N 1 1 12 0 (V p26))
lemma p2655 : M 2 3 2 0 0 2 0 1 0 11 0 := J 2 0 0 p2652 p2654
lemma p2656 : M 2 5 2 0 0 2 0 1 0 9 0 := J 2 0 0 p2651 p2655
lemma p2657 : M 5 5 2 0 0 4 10 1 0 9 0 := I 0 0 0 p2656 (N 1 2 9 0 (V (U p260)))
lemma p2658 : M 5 5 5 0 9 4 10 1 0 9 0 := K 10 0 0 p2657 (N 1 0 9 2 (U (V (U p679))))
lemma p2659 : M 5 7 5 1 11 3 14 1 0 7 0 := J 3 1 0 p2649 p2658
lemma p2660 : Aug 2 5 5 1 0 4 4 := Y 4 0 1 p259 p687
lemma p2661 : Aug 5 5 5 0 1 10 14 := Y 10 0 0 (U p660) (U p809)
lemma p2662 : Aug 5 5 7 1 14 18 0 := Z 0 1 0 (V (U p2660)) (V (U p2661))
lemma p2663 : M 5 7 10 2 29 3 13 1 0 7 0 := K 13 1 1 p2659 (N 1 0 7 5 (V (U p2662)))
lemma p2664 : Aug 2 4 4 1 6 0 3 := Y 0 1 0 (U p242) (U p240)
lemma p2665 : Aug 4 4 6 1 1 11 6 := Z 6 1 0 (V (U p2664)) (V p520)
lemma p2666 : Aug 4 6 7 1 20 11 1 := Z 1 0 1 (V (U p449)) (V (U p2665))
lemma p2667 : Aug 3 6 6 0 2 8 9 := Z 9 0 0 (V (U p447)) (V p449)
lemma p2668 : Aug 2 4 6 1 10 0 3 := Z 3 1 0 (V p459) (V p517)
lemma p2669 : Aug 4 4 6 0 1 11 8 := Z 8 0 0 (V (U p313)) (V (U p290))
lemma p2670 : Aug 4 6 6 1 1 10 11 := Y 10 1 0 (U p2668) p2669
lemma p2671 : Aug 6 6 7 1 18 20 1 := Z 1 0 1 (V (U p2667)) (V (U p2670))
lemma p2672 : Aug 6 7 10 2 29 2 19 := Z 19 1 1 (V (U p2666)) (V p2671)
lemma p2673 : M 11 7 10 4 27 5 32 1 0 7 0 := I 27 2 2 p2663 (N 1 5 7 0 p2672)
lemma p2674 : M 11 14 10 9 49 0 64 1 0 0 0 := J 0 5 4 p2645 p2673
lemma p2675 : M 2 5 2 0 3 0 5 1 0 0 10 := J 0 0 0 p757 (N 1 0 2 10 (V p67))
lemma p2676 : M 5 5 2 0 3 1 13 1 0 0 10 := I 3 0 0 p2675 (N 1 2 0 10 (V (U p814)))
lemma p2677 : M 5 5 1 0 2 0 13 1 0 0 12 := R (by decide)
lemma p2678 : M 1 2 2 0 0 0 0 1 0 0 13 := P (by decide)
lemma p2679 : M 2 2 2 0 0 0 2 1 0 0 13 := I 0 0 0 p2678 (N 1 1 0 13 p26)
lemma p2680 : M 2 5 2 0 3 0 5 1 0 0 13 := J 0 0 0 p2679 (N 1 0 2 13 (V p67))
lemma p2681 : M 5 5 2 0 3 1 13 1 0 0 13 := I 3 0 0 p2680 (N 1 2 0 13 (V (U p814)))
lemma p2682 : M 5 5 3 0 5 1 13 1 0 0 12 := K 13 0 0 p2677 p2681
lemma p2683 : M 5 5 5 0 8 2 13 1 0 0 10 := K 13 0 0 p2676 p2682
lemma p2684 : M 5 7 5 2 11 0 16 1 0 0 10 := J 0 0 2 p2683 (N 1 0 5 10 (U p1636))
lemma p2685 : M 1 2 2 0 0 0 0 1 0 0 15 := P (by decide)
lemma p2686 : M 2 2 2 0 0 0 2 1 0 0 15 := I 0 0 0 p2685 (N 1 1 0 15 p26)
lemma p2687 : M 2 5 2 0 4 0 4 1 0 0 15 := J 0 0 0 p2686 (N 1 0 2 15 (V (U p90)))
lemma p2688 : M 5 5 2 0 4 0 13 1 0 0 15 := I 4 0 0 p2687 (N 1 2 0 15 (V (U p1122)))
lemma p2689 : M 5 5 1 0 2 0 13 1 0 0 17 := R (by decide)
lemma p2690 : M 1 2 2 0 0 0 0 1 0 0 18 := P (by decide)
lemma p2691 : M 2 2 2 0 0 0 2 1 0 0 18 := I 0 0 0 p2690 (N 1 1 0 18 p26)
lemma p2692 : M 2 5 2 0 3 0 5 1 0 0 18 := J 0 0 0 p2691 (N 1 0 2 18 (V p67))
lemma p2693 : M 5 5 2 0 3 1 13 1 0 0 18 := I 3 0 0 p2692 (N 1 2 0 18 (V (U p814)))
lemma p2694 : M 5 5 3 0 5 1 13 1 0 0 17 := K 13 0 0 p2689 p2693
lemma p2695 : M 5 5 5 0 9 1 13 1 0 0 15 := K 13 0 0 p2688 p2694
lemma p2696 : M 5 7 5 1 13 0 17 1 0 0 15 := J 0 0 1 p2695 (N 1 0 5 15 (U p2660))
lemma p2697 : M 5 7 10 3 24 0 15 1 0 0 10 := K 15 2 1 p2684 p2696
lemma p2698 : Aug 3 5 6 0 4 12 3 := Z 3 0 0 (V p1010) (V p1010)
lemma p2699 : Aug 2 4 5 0 9 3 2 := Z 2 0 0 (V (U p145)) (V p96)
lemma p2700 : Aug 4 5 6 0 4 10 9 := Z 9 0 0 (V (U p2699)) (V p1762)
lemma p2701 : Aug 5 6 7 0 22 12 4 := Z 4 0 0 (V (U p2698)) (V (U p2700))
lemma p2702 : Aug 5 5 6 0 2 16 10 := Z 10 0 0 (V (U p809)) (V (U p809))
lemma p2703 : Aug 5 6 7 2 20 13 0 := Z 0 2 0 (V (U p1710)) (V (U p2702))
lemma p2704 : Aug 6 7 10 2 25 4 20 := Z 20 0 2 (V (U p2701)) (V (U p2703))
lemma p2705 : M 11 7 10 5 22 4 35 1 0 0 10 := I 22 3 2 p2697 (N 1 5 0 10 p2704)
lemma p2706 : Aug 4 5 5 0 5 7 9 := X 5 0 0 p691 p602
lemma p2707 : Aug 5 5 7 0 13 15 5 := Z 5 0 0 (V (U p1001)) (V (U p2706))
lemma p2708 : Aug 5 7 10 2 33 5 11 := Z 11 0 2 (V (U p2707)) (V (U p1638))
lemma p2709 : Aug 2 6 10 2 0 8 4 := Z 4 1 1 (V p1734) (V p1734)
lemma p2710 : Aug 5 6 10 0 2 25 14 := Y 25 0 0 (U p258) (U p266)
lemma p2711 : Aug 6 7 10 2 33 0 18 := Y 0 2 0 (U p2709) (U p2710)
lemma p2712 : Aug 7 10 11 4 5 29 31 := Z 31 2 2 (V (U p2708)) (V (U p2711))
lemma p2713 : M 11 14 10 9 53 0 64 1 0 0 10 := J 0 5 4 p2705 (N 1 0 7 10 (U (V p2712)))
lemma p2714 : M 11 14 20 18 102 0 55 1 0 0 0 := K 55 9 9 p2674 p2713
lemma p2715 : M 1 3 2 0 2 0 1 1 11 0 0 := P (by decide)
lemma p2716 : M 2 1 2 0 1 0 0 1 12 0 0 := Q (by decide)
lemma p2717 : M 1 2 2 0 1 0 1 1 12 1 0 := P (by decide)
lemma p2718 : M 1 2 2 0 1 0 1 1 13 1 0 := P (by decide)
lemma p2719 : M 2 2 2 0 1 0 2 1 12 1 0 := I 1 0 0 p2717 p2718
lemma p2720 : M 2 3 2 0 2 0 2 1 12 0 0 := J 0 0 0 p2716 p2719
lemma p2721 : M 3 3 2 0 2 0 3 1 11 0 0 := I 2 0 0 p2715 p2720
lemma p2722 : M 3 3 4 0 4 2 3 1 11 0 0 := K 3 0 0 p2721 (N 1 11 0 2 (V (U p181)))
lemma p2723 : M 3 6 4 1 7 1 7 1 11 0 0 := J 1 0 1 p2722 (N 1 11 3 0 (U p294))
lemma p2724 : M 1 3 2 0 2 0 1 1 14 0 0 := P (by decide)
lemma p2725 : M 2 1 2 0 1 0 0 1 15 0 0 := Q (by decide)
lemma p2726 : M 1 2 2 0 1 0 1 1 15 1 0 := P (by decide)
lemma p2727 : M 1 2 2 0 1 0 1 1 16 1 0 := P (by decide)
lemma p2728 : M 2 2 2 0 1 0 2 1 15 1 0 := I 1 0 0 p2726 p2727
lemma p2729 : M 2 3 2 0 2 0 2 1 15 0 0 := J 0 0 0 p2725 p2728
lemma p2730 : M 3 3 2 0 2 0 3 1 14 0 0 := I 2 0 0 p2724 p2729
lemma p2731 : M 3 3 4 0 5 1 3 1 14 0 0 := K 3 0 0 p2730 (N 1 14 0 2 (U (V (U p68))))
lemma p2732 : M 3 6 4 0 8 1 9 1 14 0 0 := J 1 0 0 p2731 (N 1 14 3 0 (U p226))
lemma p2733 : M 6 6 4 1 7 2 16 1 11 0 0 := I 7 1 0 p2723 p2732
lemma p2734 : Aug 6 6 6 0 2 17 17 := X 2 0 0 (V p2667) p2667
lemma p2735 : M 6 6 10 1 24 4 16 1 11 0 0 := K 16 1 0 p2733 (N 1 11 0 4 (U p2734))
lemma p2736 : M 2 2 1 0 0 0 2 1 17 0 0 := R (by decide)
lemma p2737 : M 2 2 1 0 0 0 2 1 17 0 1 := R (by decide)
lemma p2738 : M 2 2 2 0 0 0 2 1 17 0 0 := K 2 0 0 p2736 p2737
lemma p2739 : M 2 2 5 0 2 1 2 1 17 0 0 := K 2 0 0 p2738 (N 1 17 0 2 (U p59))
lemma p2740 : M 2 6 5 0 10 1 6 1 17 0 0 := J 1 0 0 p2739 (N 1 17 2 0 p1654)
lemma p2741 : M 2 2 1 0 0 0 2 1 19 0 0 := R (by decide)
lemma p2742 : M 2 2 1 0 0 0 2 1 19 0 1 := R (by decide)
lemma p2743 : M 2 2 2 0 0 0 2 1 19 0 0 := K 2 0 0 p2741 p2742
lemma p2744 : M 2 2 1 0 0 0 2 1 21 0 0 := R (by decide)
lemma p2745 : M 2 2 1 0 0 0 2 1 21 0 1 := R (by decide)
lemma p2746 : M 2 2 2 0 0 0 2 1 21 0 0 := K 2 0 0 p2744 p2745
lemma p2747 : M 4 2 2 0 0 0 4 1 19 0 0 := I 0 0 0 p2743 p2746
lemma p2748 : M 4 2 5 1 1 2 3 1 19 0 0 := K 3 0 1 p2747 (N 1 19 0 2 (U (V p93)))
lemma p2749 : M 4 6 5 3 7 0 9 1 19 0 0 := J 0 1 2 p2748 (N 1 19 2 0 (U p283))
lemma p2750 : M 6 6 5 3 7 1 15 1 17 0 0 := I 7 0 3 p2740 p2749
lemma p2751 : M 6 6 10 3 22 1 15 1 17 0 0 := K 15 3 0 p2750 (N 1 17 0 5 (U (V (U p1178))))
lemma p2752 : M 12 6 10 4 21 5 31 1 11 0 0 := I 21 1 3 p2735 p2751
lemma p2753 : Aug 4 4 6 1 3 12 4 := Z 4 1 0 (V (U p340)) (V p441)
lemma p2754 : Aug 4 6 8 2 21 10 2 := Z 2 1 1 (V (U p2753)) (V (U p1532))
lemma p2755 : Aug 4 4 6 2 0 9 6 := Z 6 0 2 (V (U p290)) (V (U p239))
lemma p2756 : Aug 4 6 6 3 0 8 9 := Y 8 1 2 (U p2668) p2755
lemma p2757 : Aug 4 4 6 0 2 10 8 := Z 8 0 0 (V (U p313)) (V (U p313))
lemma p2758 : Aug 4 6 6 0 3 10 12 := Y 10 0 0 (U p1212) p2757
lemma p2759 : Aug 6 6 8 3 19 20 0 := Z 0 3 0 (U (V (U p2756))) (V (U p2758))
lemma p2760 : Aug 6 8 10 5 29 2 18 := Z 18 2 3 (V (U p2754)) (V p2759)
lemma p2761 : Aug 2 6 8 0 26 6 1 := Z 1 0 0 (V p1105) (V p1105)
lemma p2762 : Aug 2 4 8 0 16 0 4 := Z 4 0 0 p282 p282
lemma p2763 : Aug 2 8 8 0 28 0 9 := Y 0 0 0 p1199 p2762
lemma p2764 : Aug 2 4 8 0 14 1 4 := Z 4 0 0 p376 p282
lemma p2765 : Aug 2 8 8 0 28 1 8 := Y 1 0 0 p2764 p2764
lemma p2766 : Aug 4 8 8 0 28 1 17 := X 28 0 0 p2765 p2763
lemma p2767 : Aug 6 8 8 0 28 1 26 := X 28 0 0 p2763 p2766
lemma p2768 : Aug 6 8 10 0 34 2 26 := Z 26 0 0 (V (U p2761)) p2767
lemma p2769 : Aug 8 10 12 5 4 44 29 := Z 29 5 0 (V (U p2760)) (V (U p2768))
lemma p2770 : M 12 14 10 9 50 0 75 1 11 0 0 := J 0 4 5 p2752 (N 1 11 6 0 (U (V p2769)))
lemma p2771 : Aug 4 6 6 1 16 2 9 := Y 2 0 1 (U p1129) (U p1719)
lemma p2772 : Aug 6 6 10 1 4 26 16 := Z 16 1 0 (V (U p2771)) p2734
lemma p2773 : Aug 5 6 6 3 15 1 9 := Y 1 2 1 (U p1698) (U p1053)
lemma p2774 : Aug 6 6 10 3 1 24 15 := Z 15 3 0 (V (U p2773)) (V (U p1178))
lemma p2775 : Aug 6 10 12 4 5 31 23 := Z 23 1 3 (V p2772) (V p2774)
lemma p2776 : Aug 10 12 14 9 75 52 0 := Z 0 4 5 (V (U p2775)) (V (U p2769))
lemma p2777 : M 12 14 20 18 102 0 66 1 11 0 0 := K 66 9 9 p2770 (N 1 11 0 10 (V (U p2776)))
lemma p2778 : M 23 14 20 36 84 0 121 1 0 0 0 := I 84 18 18 p2714 p2777
lemma p2779 : M 2 5 2 0 3 0 5 1 0 0 20 := J 0 0 0 p836 (N 1 0 2 20 (V p67))
lemma p2780 : M 5 5 2 0 3 1 13 1 0 0 20 := I 3 0 0 p2779 (N 1 2 0 20 (V (U p814)))
lemma p2781 : M 5 5 1 0 2 0 13 1 0 0 22 := R (by decide)
lemma p2782 : M 1 2 2 0 0 0 0 1 0 0 23 := P (by decide)
lemma p2783 : M 2 2 2 0 0 0 2 1 0 0 23 := I 0 0 0 p2782 (N 1 1 0 23 p26)
lemma p2784 : M 2 5 2 0 3 0 5 1 0 0 23 := J 0 0 0 p2783 (N 1 0 2 23 (V p67))
lemma p2785 : M 5 5 2 0 3 1 13 1 0 0 23 := I 3 0 0 p2784 (N 1 2 0 23 (V (U p814)))
lemma p2786 : M 5 5 3 0 5 1 13 1 0 0 22 := K 13 0 0 p2781 p2785
lemma p2787 : M 5 5 5 0 8 2 13 1 0 0 20 := K 13 0 0 p2780 p2786
lemma p2788 : M 5 7 5 2 11 0 16 1 0 0 20 := J 0 0 2 p2787 (N 1 0 5 20 (U p1636))
lemma p2789 : M 1 2 2 0 0 0 0 1 0 0 25 := P (by decide)
lemma p2790 : M 2 2 2 0 0 0 2 1 0 0 25 := I 0 0 0 p2789 (N 1 1 0 25 p26)
lemma p2791 : M 2 5 2 0 4 0 4 1 0 0 25 := J 0 0 0 p2790 (N 1 0 2 25 (V (U p90)))
lemma p2792 : M 5 5 2 0 4 0 13 1 0 0 25 := I 4 0 0 p2791 (N 1 2 0 25 (V (U p1122)))
lemma p2793 : M 5 5 1 0 2 0 13 1 0 0 27 := R (by decide)
lemma p2794 : M 1 2 2 0 0 0 0 1 0 0 28 := P (by decide)
lemma p2795 : M 2 2 2 0 0 0 2 1 0 0 28 := I 0 0 0 p2794 (N 1 1 0 28 p26)
lemma p2796 : M 2 5 2 0 3 0 5 1 0 0 28 := J 0 0 0 p2795 (N 1 0 2 28 (V p67))
lemma p2797 : M 5 5 2 0 3 1 13 1 0 0 28 := I 3 0 0 p2796 (N 1 2 0 28 (V (U p814)))
lemma p2798 : M 5 5 3 0 5 1 13 1 0 0 27 := K 13 0 0 p2793 p2797
lemma p2799 : M 5 5 5 0 9 1 13 1 0 0 25 := K 13 0 0 p2792 p2798
lemma p2800 : M 5 7 5 1 13 0 17 1 0 0 25 := J 0 0 1 p2799 (N 1 0 5 25 (U p2660))
lemma p2801 : M 5 7 10 3 24 0 15 1 0 0 20 := K 15 2 1 p2788 p2800
lemma p2802 : M 11 7 10 5 22 4 35 1 0 0 20 := I 22 3 2 p2801 (N 1 5 0 20 p2704)
lemma p2803 : M 11 14 10 9 53 0 64 1 0 0 20 := J 0 5 4 p2802 (N 1 0 7 20 (U (V p2712)))
lemma p2804 : M 1 2 2 0 0 0 0 1 0 0 30 := P (by decide)
lemma p2805 : M 2 2 2 0 0 0 2 1 0 0 30 := I 0 0 0 p2804 (N 1 1 0 30 p26)
lemma p2806 : M 2 5 2 0 3 0 5 1 0 0 30 := J 0 0 0 p2805 (N 1 0 2 30 (V p67))
lemma p2807 : M 5 5 2 0 3 1 13 1 0 0 30 := I 3 0 0 p2806 (N 1 2 0 30 (V (U p814)))
lemma p2808 : M 5 5 1 0 2 0 13 1 0 0 32 := R (by decide)
lemma p2809 : M 1 2 2 0 0 0 0 1 0 0 33 := P (by decide)
lemma p2810 : M 2 2 2 0 0 0 2 1 0 0 33 := I 0 0 0 p2809 (N 1 1 0 33 p26)
lemma p2811 : M 2 5 2 0 3 0 5 1 0 0 33 := J 0 0 0 p2810 (N 1 0 2 33 (V p67))
lemma p2812 : M 5 5 2 0 3 1 13 1 0 0 33 := I 3 0 0 p2811 (N 1 2 0 33 (V (U p814)))
lemma p2813 : M 5 5 3 0 5 1 13 1 0 0 32 := K 13 0 0 p2808 p2812
lemma p2814 : M 5 5 5 0 8 2 13 1 0 0 30 := K 13 0 0 p2807 p2813
lemma p2815 : M 5 7 5 2 11 0 16 1 0 0 30 := J 0 0 2 p2814 (N 1 0 5 30 (U p1636))
lemma p2816 : M 1 2 2 0 0 0 0 1 0 0 35 := P (by decide)
lemma p2817 : M 2 2 2 0 0 0 2 1 0 0 35 := I 0 0 0 p2816 (N 1 1 0 35 p26)
lemma p2818 : M 2 5 2 0 4 0 4 1 0 0 35 := J 0 0 0 p2817 (N 1 0 2 35 (V (U p90)))
lemma p2819 : M 5 5 2 0 4 0 13 1 0 0 35 := I 4 0 0 p2818 (N 1 2 0 35 (V (U p1122)))
lemma p2820 : M 5 5 1 0 2 0 13 1 0 0 37 := R (by decide)
lemma p2821 : M 1 2 2 0 0 0 0 1 0 0 38 := P (by decide)
lemma p2822 : M 2 2 2 0 0 0 2 1 0 0 38 := I 0 0 0 p2821 (N 1 1 0 38 p26)
lemma p2823 : M 2 5 2 0 3 0 5 1 0 0 38 := J 0 0 0 p2822 (N 1 0 2 38 (V p67))
lemma p2824 : M 5 5 2 0 3 1 13 1 0 0 38 := I 3 0 0 p2823 (N 1 2 0 38 (V (U p814)))
lemma p2825 : M 5 5 3 0 5 1 13 1 0 0 37 := K 13 0 0 p2820 p2824
lemma p2826 : M 5 5 5 0 9 1 13 1 0 0 35 := K 13 0 0 p2819 p2825
lemma p2827 : M 5 7 5 1 13 0 17 1 0 0 35 := J 0 0 1 p2826 (N 1 0 5 35 (U p2660))
lemma p2828 : M 5 7 10 3 24 0 15 1 0 0 30 := K 15 2 1 p2815 p2827
lemma p2829 : M 11 7 10 5 22 4 35 1 0 0 30 := I 22 3 2 p2828 (N 1 5 0 30 p2704)
lemma p2830 : M 11 14 10 9 53 0 64 1 0 0 30 := J 0 5 4 p2829 (N 1 0 7 30 (U (V p2712)))
lemma p2831 : M 11 14 20 18 106 0 55 1 0 0 20 := K 55 9 9 p2803 p2830
lemma p2832 : Aug 7 10 12 4 4 38 27 := Z 27 2 2 (V (U p2672)) (V (U p2672))
lemma p2833 : Aug 10 12 14 8 76 54 0 := Z 0 4 4 (V (U p2832)) (V (U p2832))
lemma p2834 : Aug 12 14 20 16 108 0 68 := Z 68 8 8 (V (U p2833)) (V (U p2833))
lemma p2835 : M 23 14 20 34 90 0 123 1 0 0 20 := I 90 18 16 p2831 (N 1 11 0 20 p2834)
lemma p2836 : M 23 14 40 70 174 0 87 1 0 0 0 := K 87 36 34 p2778 p2835
lemma p2837 : M 1 3 2 0 2 0 1 1 23 0 0 := P (by decide)
lemma p2838 : M 2 1 2 0 1 0 0 1 24 0 0 := Q (by decide)
lemma p2839 : M 1 2 2 0 1 0 1 1 24 1 0 := P (by decide)
lemma p2840 : M 1 2 2 0 1 0 1 1 25 1 0 := P (by decide)
lemma p2841 : M 2 2 2 0 1 0 2 1 24 1 0 := I 1 0 0 p2839 p2840
lemma p2842 : M 2 3 2 0 2 0 2 1 24 0 0 := J 0 0 0 p2838 p2841
lemma p2843 : M 3 3 2 0 2 0 3 1 23 0 0 := I 2 0 0 p2837 p2842
lemma p2844 : M 3 3 4 0 4 2 3 1 23 0 0 := K 3 0 0 p2843 (N 1 23 0 2 (V (U p181)))
lemma p2845 : M 3 6 4 1 7 1 7 1 23 0 0 := J 1 0 1 p2844 (N 1 23 3 0 (U p294))
lemma p2846 : M 1 3 2 0 2 0 1 1 26 0 0 := P (by decide)
lemma p2847 : M 2 1 2 0 1 0 0 1 27 0 0 := Q (by decide)
lemma p2848 : M 1 2 2 0 1 0 1 1 27 1 0 := P (by decide)
lemma p2849 : M 1 2 2 0 1 0 1 1 28 1 0 := P (by decide)
lemma p2850 : M 2 2 2 0 1 0 2 1 27 1 0 := I 1 0 0 p2848 p2849
lemma p2851 : M 2 3 2 0 2 0 2 1 27 0 0 := J 0 0 0 p2847 p2850
lemma p2852 : M 3 3 2 0 2 0 3 1 26 0 0 := I 2 0 0 p2846 p2851
lemma p2853 : M 3 3 4 0 5 1 3 1 26 0 0 := K 3 0 0 p2852 (N 1 26 0 2 (U (V (U p68))))
lemma p2854 : M 3 6 4 0 8 1 9 1 26 0 0 := J 1 0 0 p2853 (N 1 26 3 0 (U p226))
lemma p2855 : M 6 6 4 1 7 2 16 1 23 0 0 := I 7 1 0 p2845 p2854
lemma p2856 : M 6 6 10 1 24 4 16 1 23 0 0 := K 16 1 0 p2855 (N 1 23 0 4 (U p2734))
lemma p2857 : M 2 2 1 0 0 0 2 1 29 0 0 := R (by decide)
lemma p2858 : M 2 2 1 0 0 0 2 1 29 0 1 := R (by decide)
lemma p2859 : M 2 2 2 0 0 0 2 1 29 0 0 := K 2 0 0 p2857 p2858
lemma p2860 : M 2 2 5 0 2 1 2 1 29 0 0 := K 2 0 0 p2859 (N 1 29 0 2 (U p59))
lemma p2861 : M 2 6 5 0 10 1 6 1 29 0 0 := J 1 0 0 p2860 (N 1 29 2 0 p1654)
lemma p2862 : M 2 2 1 0 0 0 2 1 31 0 0 := R (by decide)
lemma p2863 : M 2 2 1 0 0 0 2 1 31 0 1 := R (by decide)
lemma p2864 : M 2 2 2 0 0 0 2 1 31 0 0 := K 2 0 0 p2862 p2863
lemma p2865 : M 2 2 1 0 0 0 2 1 33 0 0 := R (by decide)
lemma p2866 : M 2 2 1 0 0 0 2 1 33 0 1 := R (by decide)
lemma p2867 : M 2 2 2 0 0 0 2 1 33 0 0 := K 2 0 0 p2865 p2866
lemma p2868 : M 4 2 2 0 0 0 4 1 31 0 0 := I 0 0 0 p2864 p2867
lemma p2869 : M 4 2 5 1 1 2 3 1 31 0 0 := K 3 0 1 p2868 (N 1 31 0 2 (U (V p93)))
lemma p2870 : M 4 6 5 3 7 0 9 1 31 0 0 := J 0 1 2 p2869 (N 1 31 2 0 (U p283))
lemma p2871 : M 6 6 5 3 7 1 15 1 29 0 0 := I 7 0 3 p2861 p2870
lemma p2872 : M 6 6 10 3 22 1 15 1 29 0 0 := K 15 3 0 p2871 (N 1 29 0 5 (U (V (U p1178))))
lemma p2873 : M 12 6 10 4 21 5 31 1 23 0 0 := I 21 1 3 p2856 p2872
lemma p2874 : M 12 14 10 9 50 0 75 1 23 0 0 := J 0 4 5 p2873 (N 1 23 6 0 (U (V p2769)))
lemma p2875 : M 12 14 20 17 104 0 67 1 23 0 0 := K 67 9 8 p2874 (N 1 23 0 10 (V (U p2833)))
lemma p2876 : M 1 3 2 0 2 0 1 1 35 0 0 := P (by decide)
lemma p2877 : M 2 1 2 0 1 0 0 1 36 0 0 := Q (by decide)
lemma p2878 : M 1 2 2 0 1 0 1 1 36 1 0 := P (by decide)
lemma p2879 : M 1 2 2 0 1 0 1 1 37 1 0 := P (by decide)
lemma p2880 : M 2 2 2 0 1 0 2 1 36 1 0 := I 1 0 0 p2878 p2879
lemma p2881 : M 2 3 2 0 2 0 2 1 36 0 0 := J 0 0 0 p2877 p2880
lemma p2882 : M 3 3 2 0 2 0 3 1 35 0 0 := I 2 0 0 p2876 p2881
lemma p2883 : M 3 3 4 0 4 2 3 1 35 0 0 := K 3 0 0 p2882 (N 1 35 0 2 (V (U p181)))
lemma p2884 : M 3 6 4 1 7 1 7 1 35 0 0 := J 1 0 1 p2883 (N 1 35 3 0 (U p294))
lemma p2885 : M 1 3 2 0 2 0 1 1 38 0 0 := P (by decide)
lemma p2886 : M 2 1 2 0 1 0 0 1 39 0 0 := Q (by decide)
lemma p2887 : M 1 2 2 0 1 0 1 1 39 1 0 := P (by decide)
lemma p2888 : M 1 2 2 0 1 0 1 1 40 1 0 := P (by decide)
lemma p2889 : M 2 2 2 0 1 0 2 1 39 1 0 := I 1 0 0 p2887 p2888
lemma p2890 : M 2 3 2 0 2 0 2 1 39 0 0 := J 0 0 0 p2886 p2889
lemma p2891 : M 3 3 2 0 2 0 3 1 38 0 0 := I 2 0 0 p2885 p2890
lemma p2892 : M 3 3 4 0 5 1 3 1 38 0 0 := K 3 0 0 p2891 (N 1 38 0 2 (U (V (U p68))))
lemma p2893 : M 3 6 4 0 8 1 9 1 38 0 0 := J 1 0 0 p2892 (N 1 38 3 0 (U p226))
lemma p2894 : M 6 6 4 1 7 2 16 1 35 0 0 := I 7 1 0 p2884 p2893
lemma p2895 : M 6 6 10 1 24 4 16 1 35 0 0 := K 16 1 0 p2894 (N 1 35 0 4 (U p2734))
lemma p2896 : M 2 2 1 0 0 0 2 1 41 0 0 := R (by decide)
lemma p2897 : M 2 2 1 0 0 0 2 1 41 0 1 := R (by decide)
lemma p2898 : M 2 2 2 0 0 0 2 1 41 0 0 := K 2 0 0 p2896 p2897
lemma p2899 : M 2 2 5 0 2 1 2 1 41 0 0 := K 2 0 0 p2898 (N 1 41 0 2 (U p59))
lemma p2900 : M 2 6 5 0 10 1 6 1 41 0 0 := J 1 0 0 p2899 (N 1 41 2 0 p1654)
lemma p2901 : M 2 2 1 0 0 0 2 1 43 0 0 := R (by decide)
lemma p2902 : M 2 2 1 0 0 0 2 1 43 0 1 := R (by decide)
lemma p2903 : M 2 2 2 0 0 0 2 1 43 0 0 := K 2 0 0 p2901 p2902
lemma p2904 : M 2 2 1 0 0 0 2 1 45 0 0 := R (by decide)
lemma p2905 : M 2 2 1 0 0 0 2 1 45 0 1 := R (by decide)
lemma p2906 : M 2 2 2 0 0 0 2 1 45 0 0 := K 2 0 0 p2904 p2905
lemma p2907 : M 4 2 2 0 0 0 4 1 43 0 0 := I 0 0 0 p2903 p2906
lemma p2908 : M 4 2 5 1 1 2 3 1 43 0 0 := K 3 0 1 p2907 (N 1 43 0 2 (U (V p93)))
lemma p2909 : M 4 6 5 3 7 0 9 1 43 0 0 := J 0 1 2 p2908 (N 1 43 2 0 (U p283))
lemma p2910 : M 6 6 5 3 7 1 15 1 41 0 0 := I 7 0 3 p2900 p2909
lemma p2911 : M 6 6 10 3 22 1 15 1 41 0 0 := K 15 3 0 p2910 (N 1 41 0 5 (U (V (U p1178))))
lemma p2912 : M 12 6 10 4 21 5 31 1 35 0 0 := I 21 1 3 p2895 p2911
lemma p2913 : M 12 14 10 9 50 0 75 1 35 0 0 := J 0 4 5 p2912 (N 1 35 6 0 (U (V p2769)))
lemma p2914 : M 12 14 20 17 104 0 67 1 35 0 0 := K 67 9 8 p2913 (N 1 35 0 10 (V (U p2833)))
lemma p2915 : M 24 14 20 34 87 0 134 1 23 0 0 := I 87 17 17 p2875 p2914
lemma p2916 : Aug 12 14 20 17 106 0 67 := Z 67 9 8 (V (U p2776)) (V (U p2833))
lemma p2917 : Aug 14 20 24 34 0 134 89 := Z 89 17 17 (V (U p2916)) (V (U p2916))
lemma p2918 : M 24 14 40 68 176 0 100 1 23 0 0 := K 100 34 34 p2915 (N 1 23 0 20 (U (V p2917)))
lemma p2919 : M 47 14 40 138 106 0 187 1 0 0 0 := I 106 70 68 p2836 p2918
lemma p2920 : M 2 1 2 0 0 0 1 1 0 0 40 := Q (by decide)
lemma p2921 : M 1 2 2 0 2 0 0 1 0 1 40 := P (by decide)
lemma p2922 : M 2 2 2 0 2 0 1 1 0 1 40 := I 2 0 0 p2921 (N 1 1 1 40 p2)
lemma p2923 : M 2 3 2 0 2 0 2 1 0 0 40 := J 0 0 0 p2920 p2922
lemma p2924 : M 2 1 3 0 0 0 1 1 0 0 42 := Q (by decide)
lemma p2925 : M 2 2 1 0 1 0 1 1 0 1 42 := R (by decide)
lemma p2926 : M 1 2 2 0 2 0 0 1 0 1 43 := P (by decide)
lemma p2927 : M 2 2 2 0 2 0 1 1 0 1 43 := I 2 0 0 p2926 (N 1 1 1 43 p2)
lemma p2928 : M 2 2 3 0 3 0 1 1 0 1 42 := K 1 0 0 p2925 p2927
lemma p2929 : M 2 3 3 0 3 0 2 1 0 0 42 := J 0 0 0 p2924 p2928
lemma p2930 : M 2 3 5 0 5 0 2 1 0 0 40 := K 2 0 0 p2923 p2929
lemma p2931 : M 5 3 5 2 3 1 5 1 0 0 40 := I 3 0 2 p2930 (N 1 2 0 40 (U p88))
lemma p2932 : M 5 7 5 3 10 0 14 1 0 0 40 := J 0 2 1 p2931 (N 1 0 3 40 (U p1655))
lemma p2933 : M 1 2 2 0 0 0 0 1 0 0 45 := P (by decide)
lemma p2934 : M 2 2 2 0 0 0 2 1 0 0 45 := I 0 0 0 p2933 (N 1 1 0 45 p26)
lemma p2935 : M 5 2 2 0 0 3 5 1 0 0 45 := I 0 0 0 p2934 (N 1 2 0 45 (U (V p67)))
lemma p2936 : M 5 5 2 0 1 3 13 1 0 0 45 := J 3 0 0 p2935 (N 1 0 2 45 (U (V (U p814))))
lemma p2937 : M 5 5 1 0 0 2 13 1 0 0 47 := R (by decide)
lemma p2938 : M 1 2 2 0 0 0 0 1 0 0 48 := P (by decide)
lemma p2939 : M 2 2 2 0 0 0 2 1 0 0 48 := I 0 0 0 p2938 (N 1 1 0 48 p26)
lemma p2940 : M 2 5 2 0 2 0 6 1 0 0 48 := J 0 0 0 p2939 (N 1 0 2 48 (V p90))
lemma p2941 : M 5 5 2 0 2 2 13 1 0 0 48 := I 2 0 0 p2940 (N 1 2 0 48 (V (U p263)))
lemma p2942 : M 5 5 3 0 2 4 13 1 0 0 47 := K 13 0 0 p2937 p2941
lemma p2943 : M 5 5 5 0 3 7 13 1 0 0 45 := K 13 0 0 p2936 p2942
lemma p2944 : M 5 7 5 2 5 5 15 1 0 0 45 := J 5 0 2 p2943 (N 1 0 5 45 (U p997))
lemma p2945 : M 5 7 10 5 15 5 12 1 0 0 40 := K 12 3 2 p2932 p2944
lemma p2946 : Aug 5 6 7 3 21 6 3 := Z 3 1 2 (V (U p1157)) (V (U p444))
lemma p2947 : Aug 6 7 10 5 15 5 19 := Z 19 3 2 (V (U p2946)) (V (U p1769))
lemma p2948 : M 11 7 10 10 10 10 31 1 0 0 40 := I 10 5 5 p2945 (N 1 5 0 40 p2947)
lemma p2949 : Aug 2 5 5 0 10 3 3 := Y 3 0 0 (U p643) p69
lemma p2950 : Aug 3 5 5 0 10 4 5 := Y 4 0 0 (U p690) (U p1000)
lemma p2951 : Aug 5 5 5 0 7 8 10 := Z 10 0 0 (V (U p2949)) (V (U p2950))
lemma p2952 : Aug 5 5 7 2 10 12 5 := Z 5 2 0 (V (U p997)) (V (U p2951))
lemma p2953 : Aug 5 7 10 5 25 5 9 := Z 9 3 2 (V (U p1705)) (V p2952)
lemma p2954 : Aug 4 5 6 2 4 6 8 := Z 8 1 1 (V (U p362)) (V (U p362))
lemma p2955 : Aug 5 6 7 3 15 11 3 := Z 3 1 2 (V (U p1157)) (V (U p2954))
lemma p2956 : Aug 5 6 7 2 16 14 2 := Z 2 1 1 (V (U p1053)) (V (U p1776))
lemma p2957 : Aug 6 7 10 5 25 5 13 := Z 13 3 2 (V (U p2955)) (V (U p2956))
lemma p2958 : Aug 7 10 11 10 10 22 20 := Z 20 5 5 (V (U p2953)) (V (U p2957))
lemma p2959 : M 11 14 10 20 30 0 53 1 0 0 40 := J 0 10 10 p2948 (N 1 0 7 40 (U (V p2958)))
lemma p2960 : M 1 2 2 0 0 0 0 1 0 0 50 := P (by decide)
lemma p2961 : M 2 2 2 0 0 0 2 1 0 0 50 := I 0 0 0 p2960 (N 1 1 0 50 p26)
lemma p2962 : M 2 5 2 0 3 0 5 1 0 0 50 := J 0 0 0 p2961 (N 1 0 2 50 (V p67))
lemma p2963 : M 5 5 2 0 3 1 13 1 0 0 50 := I 3 0 0 p2962 (N 1 2 0 50 (V (U p814)))
lemma p2964 : M 5 5 1 0 2 0 13 1 0 0 52 := R (by decide)
lemma p2965 : M 1 2 2 0 0 0 0 1 0 0 53 := P (by decide)
lemma p2966 : M 2 2 2 0 0 0 2 1 0 0 53 := I 0 0 0 p2965 (N 1 1 0 53 p26)
lemma p2967 : M 2 5 2 0 3 0 5 1 0 0 53 := J 0 0 0 p2966 (N 1 0 2 53 (V p67))
lemma p2968 : M 5 5 2 0 3 1 13 1 0 0 53 := I 3 0 0 p2967 (N 1 2 0 53 (V (U p814)))
lemma p2969 : M 5 5 3 0 5 1 13 1 0 0 52 := K 13 0 0 p2964 p2968
lemma p2970 : M 5 5 5 0 8 2 13 1 0 0 50 := K 13 0 0 p2963 p2969
lemma p2971 : M 5 7 5 2 11 0 16 1 0 0 50 := J 0 0 2 p2970 (N 1 0 5 50 (U p1636))
lemma p2972 : M 1 2 2 0 0 0 0 1 0 0 55 := P (by decide)
lemma p2973 : M 2 2 2 0 0 0 2 1 0 0 55 := I 0 0 0 p2972 (N 1 1 0 55 p26)
lemma p2974 : M 2 5 2 0 4 0 4 1 0 0 55 := J 0 0 0 p2973 (N 1 0 2 55 (V (U p90)))
lemma p2975 : M 5 5 2 0 4 0 13 1 0 0 55 := I 4 0 0 p2974 (N 1 2 0 55 (V (U p1122)))
lemma p2976 : M 5 5 1 0 2 0 13 1 0 0 57 := R (by decide)
lemma p2977 : M 1 2 2 0 0 0 0 1 0 0 58 := P (by decide)
lemma p2978 : M 2 2 2 0 0 0 2 1 0 0 58 := I 0 0 0 p2977 (N 1 1 0 58 p26)
lemma p2979 : M 2 5 2 0 3 0 5 1 0 0 58 := J 0 0 0 p2978 (N 1 0 2 58 (V p67))
lemma p2980 : M 5 5 2 0 3 1 13 1 0 0 58 := I 3 0 0 p2979 (N 1 2 0 58 (V (U p814)))
lemma p2981 : M 5 5 3 0 5 1 13 1 0 0 57 := K 13 0 0 p2976 p2980
lemma p2982 : M 5 5 5 0 9 1 13 1 0 0 55 := K 13 0 0 p2975 p2981
lemma p2983 : M 5 7 5 1 13 0 17 1 0 0 55 := J 0 0 1 p2982 (N 1 0 5 55 (U p2660))
lemma p2984 : M 5 7 10 3 24 0 15 1 0 0 50 := K 15 2 1 p2971 p2983
lemma p2985 : M 11 7 10 5 22 4 35 1 0 0 50 := I 22 3 2 p2984 (N 1 5 0 50 p2704)
lemma p2986 : M 11 14 10 9 53 0 64 1 0 0 50 := J 0 5 4 p2985 (N 1 0 7 50 (U (V p2712)))
lemma p2987 : M 11 14 20 29 83 0 44 1 0 0 40 := K 44 20 9 p2959 p2986
lemma p2988 : Aug 5 6 7 2 17 12 3 := Z 3 1 1 (V (U p1835)) (V (U p1662))
lemma p2989 : Aug 6 7 10 4 24 6 15 := Z 15 2 2 (V (U p2988)) (V (U p2988))
lemma p2990 : Aug 4 5 6 2 1 12 5 := Z 5 1 1 (V (U p1064)) (V p1661)
lemma p2991 : Aug 5 6 7 2 21 11 1 := Z 1 0 2 (V (U p2640)) (V (U p2990))
lemma p2992 : Aug 5 5 6 0 1 17 10 := Z 10 0 0 (V (U p809)) (V (U p679))
lemma p2993 : Aug 5 6 7 1 22 14 0 := Z 0 1 0 (V (U p1734)) (V (U p2992))
lemma p2994 : Aug 6 7 10 3 25 1 20 := Z 20 2 1 (V (U p2991)) (V (U p2993))
lemma p2995 : Aug 7 10 12 7 7 35 21 := Z 21 4 3 (V (U p2989)) (V (U p2994))
lemma p2996 : Aug 10 12 14 14 70 42 0 := Z 0 7 7 (V (U p2995)) (V (U p2995))
lemma p2997 : Aug 12 14 20 28 84 0 56 := Z 56 14 14 (V (U p2996)) (V (U p2996))
lemma p2998 : M 23 14 20 57 55 0 100 1 0 0 40 := I 55 29 28 p2987 (N 1 11 0 40 p2997)
lemma p2999 : M 1 2 2 0 0 0 0 1 0 0 60 := P (by decide)
lemma p3000 : M 2 2 2 0 0 0 2 1 0 0 60 := I 0 0 0 p2999 (N 1 1 0 60 p26)
lemma p3001 : M 2 5 2 0 3 0 5 1 0 0 60 := J 0 0 0 p3000 (N 1 0 2 60 (V p67))
lemma p3002 : M 5 5 2 0 3 1 13 1 0 0 60 := I 3 0 0 p3001 (N 1 2 0 60 (V (U p814)))
lemma p3003 : M 5 5 1 0 2 0 13 1 0 0 62 := R (by decide)
lemma p3004 : M 1 2 2 0 0 0 0 1 0 0 63 := P (by decide)
lemma p3005 : M 2 2 2 0 0 0 2 1 0 0 63 := I 0 0 0 p3004 (N 1 1 0 63 p26)
lemma p3006 : M 2 5 2 0 3 0 5 1 0 0 63 := J 0 0 0 p3005 (N 1 0 2 63 (V p67))
lemma p3007 : M 5 5 2 0 3 1 13 1 0 0 63 := I 3 0 0 p3006 (N 1 2 0 63 (V (U p814)))
lemma p3008 : M 5 5 3 0 5 1 13 1 0 0 62 := K 13 0 0 p3003 p3007
lemma p3009 : M 5 5 5 0 8 2 13 1 0 0 60 := K 13 0 0 p3002 p3008
lemma p3010 : M 5 7 5 2 11 0 16 1 0 0 60 := J 0 0 2 p3009 (N 1 0 5 60 (U p1636))
lemma p3011 : M 1 2 2 0 0 0 0 1 0 0 65 := P (by decide)
lemma p3012 : M 2 2 2 0 0 0 2 1 0 0 65 := I 0 0 0 p3011 (N 1 1 0 65 p26)
lemma p3013 : M 2 5 2 0 4 0 4 1 0 0 65 := J 0 0 0 p3012 (N 1 0 2 65 (V (U p90)))
lemma p3014 : M 5 5 2 0 4 0 13 1 0 0 65 := I 4 0 0 p3013 (N 1 2 0 65 (V (U p1122)))
lemma p3015 : M 5 5 1 0 2 0 13 1 0 0 67 := R (by decide)
lemma p3016 : M 1 2 2 0 0 0 0 1 0 0 68 := P (by decide)
lemma p3017 : M 2 2 2 0 0 0 2 1 0 0 68 := I 0 0 0 p3016 (N 1 1 0 68 p26)
lemma p3018 : M 2 5 2 0 3 0 5 1 0 0 68 := J 0 0 0 p3017 (N 1 0 2 68 (V p67))
lemma p3019 : M 5 5 2 0 3 1 13 1 0 0 68 := I 3 0 0 p3018 (N 1 2 0 68 (V (U p814)))
lemma p3020 : M 5 5 3 0 5 1 13 1 0 0 67 := K 13 0 0 p3015 p3019
lemma p3021 : M 5 5 5 0 9 1 13 1 0 0 65 := K 13 0 0 p3014 p3020
lemma p3022 : M 5 7 5 1 13 0 17 1 0 0 65 := J 0 0 1 p3021 (N 1 0 5 65 (U p2660))
lemma p3023 : M 5 7 10 3 24 0 15 1 0 0 60 := K 15 2 1 p3010 p3022
lemma p3024 : M 11 7 10 5 22 4 35 1 0 0 60 := I 22 3 2 p3023 (N 1 5 0 60 p2704)
lemma p3025 : M 11 14 10 9 53 0 64 1 0 0 60 := J 0 5 4 p3024 (N 1 0 7 60 (U (V p2712)))
lemma p3026 : M 1 2 2 0 0 0 0 1 0 0 70 := P (by decide)
lemma p3027 : M 2 2 2 0 0 0 2 1 0 0 70 := I 0 0 0 p3026 (N 1 1 0 70 p26)
lemma p3028 : M 2 5 2 0 6 0 2 1 0 0 70 := J 0 0 0 p3027 (N 1 0 2 70 (V (U p630)))
lemma p3029 : Aug 2 3 5 0 6 6 0 := Z 0 0 0 (V (U p28)) (V p29)
lemma p3030 : M 5 5 2 0 6 0 8 1 0 0 70 := I 6 0 0 p3028 (N 1 2 0 70 (V (U p3029)))
lemma p3031 : M 5 5 1 0 3 0 8 1 0 0 72 := R (by decide)
lemma p3032 : M 1 2 2 0 0 0 0 1 0 0 73 := P (by decide)
lemma p3033 : M 2 2 2 0 0 0 2 1 0 0 73 := I 0 0 0 p3032 (N 1 1 0 73 p26)
lemma p3034 : M 2 5 2 0 4 0 4 1 0 0 73 := J 0 0 0 p3033 (N 1 0 2 73 (V (U p90)))
lemma p3035 : M 5 5 2 0 4 2 8 1 0 0 73 := I 4 0 0 p3034 (N 1 2 0 73 (V (U p690)))
lemma p3036 : M 5 5 3 0 7 2 8 1 0 0 72 := K 8 0 0 p3031 p3035
lemma p3037 : M 5 5 5 0 13 2 8 1 0 0 70 := K 8 0 0 p3030 p3036
lemma p3038 : M 5 7 5 2 16 0 11 1 0 0 70 := J 0 0 2 p3037 (N 1 0 5 70 (U p1636))
lemma p3039 : M 2 4 1 0 2 0 2 1 0 0 75 := R (by decide)
lemma p3040 : M 2 4 1 0 0 1 2 1 0 0 76 := R (by decide)
lemma p3041 : M 2 4 1 0 2 0 2 1 0 0 77 := R (by decide)
lemma p3042 : M 2 4 2 0 2 1 2 1 0 0 76 := K 2 0 0 p3040 p3041
lemma p3043 : M 2 4 3 0 4 1 2 1 0 0 75 := K 2 0 0 p3039 p3042
lemma p3044 : M 5 4 3 1 3 2 7 1 0 0 75 := I 3 0 1 p3043 (N 1 2 0 75 (V p154))
lemma p3045 : M 2 2 1 0 0 0 2 1 0 0 78 := R (by decide)
lemma p3046 : M 1 2 2 0 0 0 0 1 0 0 79 := P (by decide)
lemma p3047 : M 2 2 2 0 0 0 2 1 0 0 79 := I 0 0 0 p3046 (N 1 1 0 79 p26)
lemma p3048 : M 2 2 3 0 0 0 2 1 0 0 78 := K 2 0 0 p3045 p3047
lemma p3049 : M 2 4 3 0 6 0 2 1 0 0 78 := J 0 0 0 p3048 (N 1 0 2 78 (U p630))
lemma p3050 : M 5 4 3 0 6 0 8 1 0 0 78 := I 6 0 0 p3049 (N 1 2 0 78 (V p233))
lemma p3051 : M 5 4 6 1 9 2 7 1 0 0 75 := K 7 1 0 p3044 p3050
lemma p3052 : M 5 7 6 3 18 0 10 1 0 0 75 := J 0 1 2 p3051 (N 1 0 4 75 (U p2622))
lemma p3053 : M 5 7 11 5 34 0 8 1 0 0 70 := K 8 2 3 p3038 p3052
lemma p3054 : Aug 4 5 6 0 0 12 10 := Z 10 0 0 (V (U p1722)) (V (U p1722))
lemma p3055 : Aug 5 6 7 0 18 20 0 := Z 0 0 0 (V (U p1176)) (V (U p3054))
lemma p3056 : Aug 3 6 6 3 3 5 5 := Y 5 2 1 (U p1225) p1090
lemma p3057 : Aug 3 4 6 2 8 2 3 := Z 3 1 1 (V (U p459)) p1141
lemma p3058 : Aug 3 4 6 1 9 1 5 := Z 5 1 0 (V p154) (V p233)
lemma p3059 : Aug 4 6 6 3 3 7 8 := Y 7 2 1 (U p3057) (U p3058)
lemma p3060 : Aug 6 6 7 6 12 13 0 := Z 0 3 3 (V (U p3056)) (V (U p3059))
lemma p3061 : Aug 6 7 11 6 33 0 12 := Z 12 0 6 (V (U p3055)) (V (U p3060))
lemma p3062 : M 11 7 11 11 28 0 20 1 0 0 70 := I 28 5 6 p3053 (N 1 5 0 70 p3061)
lemma p3063 : Aug 4 5 7 0 14 14 2 := Z 2 0 0 (V (U p657)) (V (U p2641))
lemma p3064 : Aug 3 4 6 0 4 6 6 := Z 6 0 0 (V p274) (V p274)
lemma p3065 : Aug 4 6 7 0 14 14 4 := Z 4 0 0 (V (U p3064)) (V (U p1732))
lemma p3066 : Aug 4 7 11 0 28 6 14 := Z 14 0 0 (V p3063) (V p3065)
lemma p3067 : Aug 2 3 7 0 9 1 3 := Z 3 0 0 p68 p151
lemma p3068 : Aug 2 3 4 0 9 2 0 := Z 0 0 0 (V (U p630)) (V (U p28))
lemma p3069 : Aug 2 4 7 0 19 1 2 := Z 2 0 0 (V p3068) p440
lemma p3070 : Aug 2 7 7 0 28 1 5 := Y 1 0 0 p3067 p3069
lemma p3071 : Aug 1 7 7 0 28 0 3 := matrix_leaf (by decide)
lemma p3072 : Aug 3 7 7 0 28 1 8 := X 28 0 0 p3071 p3070
lemma p3073 : Aug 5 7 7 0 28 2 13 := X 28 0 0 p3070 p3072
lemma p3074 : Aug 3 6 7 0 3 9 9 := Z 9 0 0 (V p1139) (V p1747)
lemma p3075 : Aug 3 3 4 0 3 9 0 := Z 0 0 0 (V (U p232)) (V (U p631))
lemma p3076 : Aug 3 4 6 0 6 0 9 := Z 9 0 0 (V p3075) (V p3075)
lemma p3077 : Aug 4 4 6 0 3 6 10 := Z 10 0 0 (V (U p440)) p1976
lemma p3078 : Aug 4 6 7 0 3 19 6 := Z 6 0 0 (V (U p3076)) (V p3077)
lemma p3079 : Aug 6 7 7 0 28 3 15 := Y 3 0 0 (U p3074) (U p3078)
lemma p3080 : Aug 7 7 11 0 5 28 28 := Z 28 0 0 (V (U p3073)) (V (U p3079))
lemma p3081 : Aug 7 11 11 0 11 28 42 := Y 28 0 0 (U p3066) p3080
lemma p3082 : M 11 14 11 11 56 0 62 1 0 0 70 := J 0 11 0 p3062 (N 1 0 7 70 (U p3081))
lemma p3083 : M 11 14 21 20 109 0 53 1 0 0 60 := K 53 9 11 p3025 p3082
lemma p3084 : Aug 4 5 6 2 2 10 6 := Z 6 1 1 (V (U p1577)) (V (U p1577))
lemma p3085 : Aug 5 6 7 4 16 11 0 := Z 0 2 2 (V (U p1698)) (V (U p3084))
lemma p3086 : Aug 6 6 7 1 19 19 1 := Z 1 0 1 (V (U p2667)) (U (V (U p2670)))
lemma p3087 : Aug 6 7 11 5 30 1 15 := Z 15 4 1 (V (U p3085)) (V p3086)
lemma p3088 : Aug 3 6 6 0 0 9 9 := Y 9 0 0 (U p447) p1747
lemma p3089 : Aug 4 6 6 0 0 12 12 := Y 12 0 0 (U p504) (U p504)
lemma p3090 : Aug 6 6 7 0 21 21 0 := Z 0 0 0 (V (U p3088)) (V (U p3089))
lemma p3091 : Aug 6 7 11 0 35 3 21 := Z 21 0 0 (V (U p2643)) (V p3090)
lemma p3092 : Aug 7 11 12 5 4 36 30 := Z 30 5 0 (V (U p3087)) (V (U p3091))
lemma p3093 : Aug 6 7 11 1 32 4 20 := Z 20 0 1 (V (U p2643)) (V p2671)
lemma p3094 : Aug 3 3 6 0 0 6 6 := Z 6 0 0 p272 p272
lemma p3095 : Aug 3 6 6 0 2 6 11 := Y 6 0 0 p3094 p205
lemma p3096 : Aug 6 6 7 1 17 21 1 := Z 1 0 1 (V (U p3095)) (U (V (U p2670)))
lemma p3097 : Aug 6 7 11 3 30 1 19 := Z 19 2 1 (V (U p2703)) (V p3096)
lemma p3098 : Aug 7 11 12 4 5 39 29 := Z 29 1 3 (V (U p3093)) (V (U p3097))
lemma p3099 : Aug 11 12 14 9 75 59 0 := Z 0 5 4 (V (U p3092)) (V (U p3098))
lemma p3100 : Aug 12 14 21 18 111 0 66 := Z 66 9 9 (V (U p2776)) (V (U p3099))
lemma p3101 : M 23 14 21 38 91 0 119 1 0 0 60 := I 91 20 18 p3083 (N 1 11 0 60 p3100)
lemma p3102 : M 23 14 41 95 146 0 62 1 0 0 40 := K 62 57 38 p2998 p3101
lemma p3103 : Aug 6 6 10 2 5 25 14 := Z 14 1 1 (V (U p1822)) (V (U p1724))
lemma p3104 : Aug 6 10 12 5 6 29 22 := Z 22 3 2 (V p2774) (V p3103)
lemma p3105 : Aug 5 6 8 2 22 12 3 := Z 3 1 1 (V (U p1662)) (V (U p1662))
lemma p3106 : Aug 4 5 6 1 1 11 8 := Z 8 1 0 (V (U p2144)) (V p1762)
lemma p3107 : Aug 5 6 8 2 22 16 0 := Z 0 1 1 (V (U p3106)) (V (U p3106))
lemma p3108 : Aug 6 8 10 4 28 3 20 := Z 20 2 2 (V (U p3105)) (V (U p3107))
lemma p3109 : Aug 2 5 8 0 16 8 1 := Z 1 0 0 (V p1654) (V p1654)
lemma p3110 : Aug 4 5 8 1 15 17 0 := Z 0 1 0 (V (U p1661)) (V (U p1762))
lemma p3111 : Aug 5 6 8 1 25 15 1 := Y 15 0 1 (U p3109) (U p3110)
lemma p3112 : Aug 6 8 10 2 30 2 24 := Z 24 1 1 (V (U p3111)) (V (U p3111))
lemma p3113 : Aug 8 10 12 6 5 44 26 := Z 26 4 2 (V (U p3108)) (V (U p3112))
lemma p3114 : Aug 10 12 14 11 73 48 0 := Z 0 5 6 (V (U p3104)) (V (U p3113))
lemma p3115 : Aug 12 14 20 22 96 0 62 := Z 62 11 11 (V (U p3114)) (V (U p3114))
lemma p3116 : Aug 14 20 24 44 0 124 74 := Z 74 22 22 (V (U p3115)) (V (U p3115))
lemma p3117 : Aug 4 5 6 3 3 9 4 := Z 4 1 2 (V (U p1064)) (V p299)
lemma p3118 : Aug 5 6 7 5 15 8 1 := Z 1 2 3 (V (U p1156)) (V (U p3117))
lemma p3119 : Aug 6 7 11 6 27 2 14 := Z 14 5 1 (V (U p3118)) (V p3086)
lemma p3120 : Aug 7 11 12 7 6 34 26 := Z 26 6 1 (V (U p3119)) (V (U p3093))
lemma p3121 : Aug 6 7 11 2 29 5 19 := Z 19 1 1 (V (U p1816)) (V p2671)
lemma p3122 : Aug 5 6 7 3 19 10 1 := Z 1 1 2 (V (U p1053)) (V (U p3084))
lemma p3123 : Aug 6 7 11 4 27 2 18 := Z 18 3 1 (V (U p3122)) (V p3096)
lemma p3124 : Aug 7 11 12 6 7 37 25 := Z 25 2 4 (V (U p3121)) (V (U p3123))
lemma p3125 : Aug 11 12 14 13 71 51 0 := Z 0 7 6 (V (U p3120)) (V (U p3124))
lemma p3126 : Aug 12 14 21 24 99 0 60 := Z 60 11 13 (V (U p3114)) (V (U p3125))
lemma p3127 : Aug 14 21 24 48 0 120 75 := Z 75 24 24 (V (U p3126)) (V (U p3126))
lemma p3128 : Aug 14 24 41 92 0 149 76 := Z 76 44 48 (V p3116) (V p3127)
lemma p3129 : M 47 14 41 187 54 0 138 1 0 0 40 := I 54 95 92 p3102 (N 1 23 0 40 (U p3128))
lemma p3130 : M 47 14 81 325 160 0 0 1 0 0 0 := K 0 138 187 p2919 p3129
lemma p3131 : M 2 1 2 0 0 1 0 0 0 0 0 := Q (by decide)
lemma p3132 : M 2 1 2 0 0 1 0 0 0 1 0 := Q (by decide)
lemma p3133 : M 2 2 2 0 0 1 0 0 0 0 0 := J 1 0 0 p3131 p3132
lemma p3134 : M 2 2 5 0 3 4 0 0 0 0 0 := K 0 0 0 p3133 (N 0 0 0 2 p67)
lemma p3135 : M 3 2 1 0 0 0 3 0 2 0 0 := R (by decide)
lemma p3136 : M 3 2 1 0 0 0 3 0 2 0 1 := R (by decide)
lemma p3137 : M 3 2 2 0 0 0 3 0 2 0 0 := K 3 0 0 p3135 p3136
lemma p3138 : M 3 2 5 0 3 0 3 0 2 0 0 := K 3 0 0 p3137 (N 0 2 0 2 (U p232))
lemma p3139 : M 5 2 5 0 3 4 3 0 0 0 0 := I 3 0 0 p3134 p3138
lemma p3140 : Aug 5 5 5 0 4 10 11 := Y 10 0 0 (U p264) (U p649)
lemma p3141 : M 5 7 5 0 13 4 14 0 0 0 0 := J 4 0 0 p3139 (N 0 0 2 0 (U p3140))
lemma p3142 : Aug 5 5 7 1 13 19 0 := Z 0 1 0 (V (U p2660)) (V (U p1182))
lemma p3143 : M 5 7 10 1 32 4 13 0 0 0 0 := K 13 0 1 p3141 (N 0 0 0 5 (V (U p3142)))
lemma p3144 : M 3 2 1 0 0 0 3 0 5 0 0 := R (by decide)
lemma p3145 : M 3 2 1 0 0 0 3 0 5 0 1 := R (by decide)
lemma p3146 : M 3 2 2 0 0 0 3 0 5 0 0 := K 3 0 0 p3144 p3145
lemma p3147 : M 3 2 5 1 2 0 2 0 5 0 0 := K 2 0 1 p3146 (N 0 5 0 2 (U p395))
lemma p3148 : M 3 2 5 1 2 0 2 0 8 0 0 := K 2 0 1 p945 (N 0 8 0 2 (U p395))
lemma p3149 : M 6 2 5 2 1 0 4 0 5 0 0 := I 1 1 1 p3147 p3148
lemma p3150 : M 6 2 10 4 4 0 2 0 5 0 0 := K 2 2 2 p3149 (N 0 5 0 5 (U (V p1710)))
lemma p3151 : Aug 2 4 5 0 0 5 4 := Z 4 0 0 (V p251) (V p289)
lemma p3152 : Aug 4 5 5 0 15 0 8 := Y 0 0 0 (U p3151) (U p288)
lemma p3153 : Aug 4 5 10 0 25 4 8 := Z 8 0 0 p3152 p589
lemma p3154 : Aug 5 6 10 0 4 25 13 := Y 25 0 0 (U p258) (U p3153)
lemma p3155 : M 6 7 10 4 29 0 15 0 5 0 0 := J 0 4 0 p3150 (N 0 5 2 0 (U p3154))
lemma p3156 : M 11 7 10 5 28 4 28 0 0 0 0 := I 28 1 4 p3143 p3155
lemma p3157 : Aug 1 3 4 0 4 3 0 := matrix_leaf (by decide)
lemma p3158 : Aug 3 3 4 0 4 7 1 := X 4 0 0 p3157 p209
lemma p3159 : Aug 3 4 5 0 6 2 7 := Z 7 0 0 (V (U p216)) (V p3158)
lemma p3160 : Aug 4 5 5 0 4 6 11 := Y 6 0 0 (U p620) (U p3159)
lemma p3161 : Aug 5 5 7 1 10 18 3 := Z 3 1 0 (V (U p1405)) (V (U p3160))
lemma p3162 : Aug 5 7 10 2 24 3 17 := Z 17 1 1 (V p3161) (V p2662)
lemma p3163 : Aug 3 5 6 0 2 12 4 := Z 4 0 0 (V p688) (V p688)
lemma p3164 : Aug 5 6 7 1 23 12 1 := Z 1 0 1 (V (U p3163)) (V (U p3106))
lemma p3165 : Aug 6 7 10 2 24 2 22 := Z 22 1 1 (V (U p3164)) (V (U p3164))
lemma p3166 : Aug 7 10 11 4 5 39 22 := Z 22 2 2 (V (U p3162)) (V (U p3165))
lemma p3167 : M 11 14 10 9 50 0 67 0 0 0 0 := J 0 5 4 p3156 (N 0 0 7 0 (U (V p3166)))
lemma p3168 : Aug 5 7 10 2 28 0 17 := Z 17 1 1 (V p2662) (V p2662)
lemma p3169 : Aug 5 6 7 1 18 15 2 := Z 2 0 1 (V (U p2640)) (V (U p1723))
lemma p3170 : Aug 6 7 10 3 27 5 16 := Z 16 2 1 (V (U p2988)) (V (U p3169))
lemma p3171 : Aug 7 10 11 5 5 33 25 := Z 25 2 3 (V (U p3168)) (V (U p3170))
lemma p3172 : Aug 10 11 14 10 66 50 0 := Z 0 5 5 (V (U p3171)) (V (U p3171))
lemma p3173 : M 11 14 20 19 100 0 57 0 0 0 0 := K 57 9 10 p3167 (N 0 0 0 10 (V (U p3172)))
lemma p3174 : M 1 3 2 0 2 0 1 0 11 0 0 := P (by decide)
lemma p3175 : M 2 1 2 0 1 0 0 0 12 0 0 := Q (by decide)
lemma p3176 : M 1 2 2 0 1 0 1 0 12 1 0 := P (by decide)
lemma p3177 : M 1 2 2 0 1 0 1 0 13 1 0 := P (by decide)
lemma p3178 : M 2 2 2 0 1 0 2 0 12 1 0 := I 1 0 0 p3176 p3177
lemma p3179 : M 2 3 2 0 2 0 2 0 12 0 0 := J 0 0 0 p3175 p3178
lemma p3180 : M 3 3 2 0 2 0 3 0 11 0 0 := I 2 0 0 p3174 p3179
lemma p3181 : M 3 3 5 0 3 5 3 0 11 0 0 := K 3 0 0 p3180 (N 0 11 0 2 (V p87))
lemma p3182 : M 3 2 1 0 0 0 3 0 14 0 0 := R (by decide)
lemma p3183 : M 3 2 1 0 0 0 3 0 14 0 1 := R (by decide)
lemma p3184 : M 3 2 2 0 0 0 3 0 14 0 0 := K 3 0 0 p3182 p3183
lemma p3185 : M 3 3 2 0 0 0 6 0 14 0 0 := J 0 0 0 p3184 (N 0 14 2 0 (U (V p224)))
lemma p3186 : M 3 3 5 0 3 0 6 0 14 0 0 := K 6 0 0 p3185 (N 0 14 0 2 (U p272))
lemma p3187 : M 6 3 5 0 3 5 9 0 11 0 0 := I 3 0 0 p3181 p3186
lemma p3188 : Aug 4 4 5 1 3 8 5 := Z 5 0 1 (V (U p376)) (V (U p1141))
lemma p3189 : Aug 4 5 6 2 3 8 7 := Z 7 1 1 (V (U p2144)) (V p3188)
lemma p3190 : M 6 7 5 2 10 3 17 0 11 0 0 := J 3 0 2 p3187 (N 0 11 3 0 (U (V p3189)))
lemma p3191 : M 6 7 10 3 25 5 16 0 11 0 0 := K 16 2 1 p3190 (N 0 11 0 5 (V (U p3169)))
lemma p3192 : M 3 2 1 0 0 0 3 0 17 0 0 := R (by decide)
lemma p3193 : M 3 2 1 0 0 0 3 0 17 0 1 := R (by decide)
lemma p3194 : M 3 2 2 0 0 0 3 0 17 0 0 := K 3 0 0 p3192 p3193
lemma p3195 : M 3 2 5 1 2 0 2 0 17 0 0 := K 2 0 1 p3194 (N 0 17 0 2 (U p395))
lemma p3196 : M 3 2 1 0 0 0 3 0 20 0 0 := R (by decide)
lemma p3197 : M 3 2 1 0 0 0 3 0 20 0 1 := R (by decide)
lemma p3198 : M 3 2 2 0 0 0 3 0 20 0 0 := K 3 0 0 p3196 p3197
lemma p3199 : M 3 2 5 0 3 0 3 0 20 0 0 := K 3 0 0 p3198 (N 0 20 0 2 (U p232))
lemma p3200 : M 6 2 5 1 2 0 5 0 17 0 0 := I 2 1 0 p3195 p3199
lemma p3201 : M 6 7 5 1 12 0 22 0 17 0 0 := J 0 1 0 p3200 (N 0 17 2 0 (U (V p2992)))
lemma p3202 : M 6 7 10 2 26 0 21 0 17 0 0 := K 21 1 1 p3201 (N 0 17 0 5 (V (U p2993)))
lemma p3203 : M 12 7 10 5 23 5 37 0 11 0 0 := I 23 3 2 p3191 p3202
lemma p3204 : Aug 6 7 10 2 28 0 21 := Z 21 1 1 (V (U p2993)) (V (U p2993))
lemma p3205 : Aug 7 10 12 5 5 37 25 := Z 25 3 2 (V (U p3170)) (V (U p3204))
lemma p3206 : M 12 14 10 10 48 0 74 0 11 0 0 := J 0 5 5 p3203 (N 0 11 7 0 (U (V p3205)))
lemma p3207 : M 12 14 20 19 100 0 65 0 11 0 0 := K 65 10 9 p3206 (N 0 11 0 10 (V (U p2776)))
lemma p3208 : M 23 14 20 38 81 0 122 0 0 0 0 := I 81 19 19 p3173 p3207
lemma p3209 : Aug 11 14 20 20 100 0 56 := Z 56 10 10 (V (U p3172)) (V (U p3172))
lemma p3210 : Aug 10 12 14 10 74 50 0 := Z 0 5 5 (V (U p3205)) (V (U p3205))
lemma p3211 : Aug 12 14 20 20 100 0 64 := Z 64 10 10 (V (U p3210)) (V (U p3210))
lemma p3212 : Aug 14 20 23 40 0 120 80 := Z 80 20 20 (V (U p3209)) (V (U p3211))
lemma p3213 : M 23 14 40 78 161 0 82 0 0 0 0 := K 82 38 40 p3208 (N 0 0 0 20 (U (V p3212)))
lemma p3214 : Aug 2 4 5 0 10 0 4 := Z 4 0 0 (V p753) (V p517)
lemma p3215 : Aug 4 5 5 0 0 10 10 := Y 10 0 0 (U p3214) (U p1722)
lemma p3216 : Aug 5 5 7 0 15 20 0 := Z 0 0 0 (V (U p1166)) (V (U p3215))
lemma p3217 : Aug 5 7 11 0 33 0 20 := Z 20 0 0 (V p3216) (V p3055)
lemma p3218 : Aug 2 3 6 2 9 0 0 := Z 0 0 2 p225 p61
lemma p3219 : Aug 1 3 6 0 3 5 0 := matrix_leaf (by decide)
lemma p3220 : Aug 2 3 6 0 3 6 2 := Z 2 0 0 (V p59) p237
lemma p3221 : Aug 3 3 6 0 3 11 2 := X 3 0 0 p3219 p3220
lemma p3222 : Aug 3 5 6 2 3 9 2 := Y 9 2 0 (U p3218) p3221
lemma p3223 : Aug 2 4 5 2 9 1 0 := Z 0 0 2 (V (U p327)) (V p420)
lemma p3224 : Aug 4 5 6 3 2 5 8 := Z 8 2 1 (V (U p3223)) (V p1775)
lemma p3225 : Aug 5 6 7 5 14 10 0 := Z 0 2 3 (V (U p3222)) (V (U p3224))
lemma p3226 : Aug 6 7 11 11 22 0 8 := Z 8 5 6 (V (U p3225)) (V p3060)
lemma p3227 : Aug 7 11 11 11 0 22 28 := Y 22 0 11 (U p3217) (U p3226)
lemma p3228 : Aug 4 4 5 0 3 7 8 := Z 8 0 0 (V (U p298)) (V (U p1558))
lemma p3229 : Aug 4 5 7 0 11 15 3 := Z 3 0 0 (V (U p1625)) (V (U p3228))
lemma p3230 : Aug 4 7 11 0 27 5 15 := Z 15 0 0 (V p3229) (V p2094)
lemma p3231 : Aug 2 3 7 0 11 2 2 := Z 2 0 0 p225 p96
lemma p3232 : Aug 2 4 7 0 17 2 2 := Z 2 0 0 (V p216) p440
lemma p3233 : Aug 2 7 7 0 28 2 4 := Y 2 0 0 p3231 p3232
lemma p3234 : Aug 3 7 7 0 28 2 7 := X 28 0 0 p3071 p3233
lemma p3235 : Aug 5 7 7 0 28 3 12 := X 28 0 0 p3070 p3234
lemma p3236 : Aug 7 7 11 0 6 27 28 := Z 28 0 0 (V (U p3235)) (V (U p3079))
lemma p3237 : Aug 7 11 11 0 11 27 43 := Y 27 0 0 (U p3230) p3236
lemma p3238 : Aug 11 11 14 11 55 65 0 := Z 0 11 0 (U (V (U p3227))) (V (U p3237))
lemma p3239 : Aug 11 14 21 21 105 0 55 := Z 55 10 11 (V (U p3172)) (V p3238)
lemma p3240 : Aug 5 6 7 1 19 13 3 := Z 3 0 1 (V (U p1239)) (V (U p1768))
lemma p3241 : Aug 6 7 11 2 32 4 18 := Z 18 1 1 (V (U p3240)) (V p3086)
lemma p3242 : Aug 4 4 5 2 0 7 6 := Z 6 0 2 (V (U p282)) (V (U p239))
lemma p3243 : Aug 4 5 6 3 0 9 6 := Z 6 1 2 (V (U p2144)) (V p3242)
lemma p3244 : Aug 5 6 7 3 18 12 0 := Z 0 0 3 (V (U p2640)) (V (U p3243))
lemma p3245 : Aug 6 7 11 4 30 1 17 := Z 17 3 1 (V (U p3244)) (V p2671)
lemma p3246 : Aug 7 11 12 6 5 35 28 := Z 28 2 4 (V (U p3241)) (V (U p3245))
lemma p3247 : Aug 3 6 6 0 4 7 9 := Z 9 0 0 (V (U p447)) (V p1731)
lemma p3248 : Aug 4 6 6 2 2 9 9 := Y 9 1 1 (U p2668) p1719
lemma p3249 : Aug 6 6 7 2 16 18 2 := Z 2 0 2 (V (U p3247)) (V (U p3248))
lemma p3250 : Aug 6 7 11 3 29 5 17 := Z 17 1 2 (V (U p3240)) (V p3249)
lemma p3251 : Aug 6 6 7 1 16 22 1 := Z 1 0 1 (V (U p3095)) (V (U p2670))
lemma p3252 : Aug 6 7 11 2 30 1 21 := Z 21 1 1 (V (U p2993)) (V p3251)
lemma p3253 : Aug 7 11 12 5 6 38 27 := Z 27 3 2 (V (U p3250)) (V (U p3252))
lemma p3254 : Aug 11 12 14 11 73 55 0 := Z 0 6 5 (V (U p3246)) (V (U p3253))
lemma p3255 : Aug 12 14 21 21 105 0 63 := Z 63 10 11 (V (U p3210)) (V (U p3254))
lemma p3256 : Aug 14 21 23 42 0 118 84 := Z 84 21 21 (V (U p3239)) (V (U p3255))
lemma p3257 : Aug 14 23 41 82 0 164 78 := Z 78 40 42 (V p3212) (V p3256)
lemma p3258 : M 23 14 81 160 325 0 0 0 0 0 0 := K 0 78 82 p3213 (N 0 0 0 40 (U p3257))
lemma p3259 : Aug 14 70 81 487 0 0 0 := (U (combine (by decide) p3130 p3258))
lemma p3260 : Aug 2 3 6 0 6 2 3 := Z 3 0 0 p68 p68
lemma p3261 : Aug 2 4 6 1 8 1 3 := Z 3 1 0 (V p93) (V p517)
lemma p3262 : Aug 2 6 7 1 14 6 1 := Z 1 0 1 (V p3260) (V p3261)
lemma p3263 : Aug 2 3 7 1 3 4 2 := Z 2 0 1 p232 p135
lemma p3264 : Aug 2 4 7 1 4 4 3 := Z 3 0 1 (V p237) p314
lemma p3265 : Aug 2 7 7 2 7 3 5 := Y 3 1 1 p3263 p3264
lemma p3266 : Aug 2 7 13 3 21 4 4 := Z 4 1 2 (V p3262) p3265
lemma p3267 : Aug 2 6 8 2 12 6 1 := Z 1 1 1 (V p1505) (V p1505)
lemma p3268 : Aug 2 4 7 1 7 3 3 := Z 3 0 1 (V p209) p415
lemma p3269 : Aug 2 4 7 1 6 3 3 := Z 3 0 1 (V p209) p314
lemma p3270 : Aug 2 7 8 2 13 6 2 := Z 2 1 1 (V p3268) (V p3269)
lemma p3271 : Aug 2 8 13 4 25 3 4 := Z 4 2 2 (V p3267) (V p3270)
lemma p3272 : Aug 2 13 15 7 46 8 0 := Z 0 3 4 (V p3266) (V p3271)
lemma p3273 : Aug 3 6 6 3 11 2 4 := Y 2 3 0 (U p1300) (U p1545)
lemma p3274 : Aug 6 6 7 4 4 15 10 := Z 10 3 1 (V (U p3273)) (V (U p1697))
lemma p3275 : Aug 3 3 6 0 7 7 2 := Z 2 0 0 (U (V (U p451))) (V (U p451))
lemma p3276 : Aug 3 6 7 2 11 5 5 := Z 5 0 2 (V p3275) (V p1451)
lemma p3277 : Aug 4 6 7 2 11 4 10 := Z 10 1 1 (V (U p2040)) (V p982)
lemma p3278 : Aug 6 7 7 4 9 9 15 := Y 9 2 2 (U p3276) (U p3277)
lemma p3279 : Aug 6 7 13 8 13 19 11 := Z 11 4 4 (V p3274) p3278
lemma p3280 : Aug 4 6 7 2 5 15 4 := Z 4 0 2 (V (U p1480)) (V p1932)
lemma p3281 : Aug 6 7 7 3 26 4 8 := Y 4 1 2 (U p1529) (U p3280)
lemma p3282 : Aug 3 4 7 1 6 3 6 := Z 6 1 0 (V p94) p229
lemma p3283 : Aug 3 7 7 1 9 3 12 := Y 3 0 1 p1961 p3282
lemma p3284 : Aug 3 4 4 4 0 1 2 := Y 1 2 2 (U p420) (U p420)
lemma p3285 : Aug 3 4 7 5 3 2 1 := Z 1 1 4 (V p154) p3284
lemma p3286 : Aug 4 4 7 1 2 7 9 := Z 9 1 0 (V (U p492)) p441
lemma p3287 : Aug 4 7 7 6 4 2 10 := Y 2 5 1 (U p3285) p3286
lemma p3288 : Aug 7 7 7 7 3 5 22 := X 3 1 6 p3283 p3287
lemma p3289 : Aug 7 7 13 10 9 11 19 := Z 19 3 7 (V (U p3281)) (U p3288)
lemma p3290 : Aug 7 13 13 18 28 3 30 := Y 3 8 10 (U p3279) p3289
lemma p3291 : Aug 4 4 6 4 4 5 2 := Z 2 1 3 (V (U p1141)) (U (V (U p336)))
lemma p3292 : Aug 4 6 6 6 6 3 3 := Y 3 2 4 (U p2501) p3291
lemma p3293 : Aug 6 6 8 9 6 11 3 := Z 3 6 3 (V (U p3292)) (V (U p1452))
lemma p3294 : Aug 4 4 6 5 3 3 2 := Z 2 1 4 (V (U p357)) (U p195)
lemma p3295 : Aug 4 6 7 8 6 4 0 := Z 0 3 5 (V (U p184)) (V p3294)
lemma p3296 : Aug 3 4 6 0 12 6 2 := Z 2 0 0 (V (U p274)) (V (U p274))
lemma p3297 : Aug 4 6 7 1 13 4 11 := Z 11 0 1 (V (U p3296)) (V p982)
lemma p3298 : Aug 6 7 8 9 8 11 5 := Z 5 8 1 (V (U p3295)) (V (U p3297))
lemma p3299 : Aug 6 8 13 18 14 8 2 := Z 2 9 9 (V p3293) (V p3298)
lemma p3300 : Aug 6 7 8 5 23 9 5 := Z 5 3 2 (V (U p1560)) (V (U p1959))
lemma p3301 : Aug 3 5 7 2 10 0 7 := Z 7 1 1 (V p735) (V p1095)
lemma p3302 : Aug 4 5 7 2 10 6 6 := Z 6 1 1 (V (U p540)) (V p1633)
lemma p3303 : Aug 5 7 7 4 6 8 13 := Y 8 2 2 (U p3301) (U p3302)
lemma p3304 : Aug 7 7 8 5 13 23 5 := Z 5 1 4 (V (U p2069)) (V (U p3303))
lemma p3305 : Aug 7 8 13 10 22 10 18 := Z 18 5 5 (V (U p3300)) (V p3304)
lemma p3306 : Aug 8 13 13 28 18 4 20 := Y 4 18 10 (U p3299) (U p3305)
lemma p3307 : Aug 13 13 15 46 7 50 0 := Z 0 18 28 (V (U p3290)) (V (U p3306))
lemma p3308 : Aug 13 15 15 53 58 0 0 := Y 0 7 46 (U p3272) (U p3307)
lemma p3309 : Aug 3 3 7 1 5 6 3 := Z 3 0 1 p451 p560
lemma p3310 : Aug 2 2 2 0 1 1 3 := X 1 0 0 p38 p401
lemma p3311 : Aug 2 2 3 0 2 4 1 := Z 1 0 0 (V (U p38)) (V p3310)
lemma p3312 : Aug 2 3 4 0 4 1 4 := Z 4 0 0 (V p3311) (V p90)
lemma p3313 : Aug 3 4 4 1 2 3 6 := Y 3 1 0 (U p135) (U p3312)
lemma p3314 : Aug 3 4 7 2 4 4 5 := Z 5 1 1 (V p94) p3313
lemma p3315 : Aug 3 7 7 3 10 3 8 := Y 3 1 2 (U p3309) p3314
lemma p3316 : Aug 4 7 7 4 9 4 10 := Y 4 2 2 (U p1987) p2057
lemma p3317 : Aug 7 7 7 7 6 7 18 := X 6 3 4 p3315 p3316
lemma p3318 : Aug 3 4 7 2 3 4 5 := Z 5 1 1 (V p94) p310
lemma p3319 : Aug 3 7 7 3 9 3 8 := Y 3 1 2 (U p3309) p3318
lemma p3320 : Aug 4 7 7 3 9 5 11 := Y 5 1 2 (U p1943) p2057
lemma p3321 : Aug 7 7 7 6 6 8 19 := X 6 3 3 p3319 p3320
lemma p3322 : Aug 7 7 14 13 13 14 12 := Z 12 7 6 (U p3317) p3321
lemma p3323 : Aug 3 4 7 1 10 7 2 := Z 2 0 1 (V (U p183)) (V p1141)
lemma p3324 : Aug 4 4 4 4 0 2 4 := X 0 2 2 p149 p149
lemma p3325 : Aug 4 4 7 6 0 5 2 := Z 2 2 4 (V (U p239)) p3324
lemma p3326 : Aug 4 7 7 7 7 4 4 := Y 4 1 6 (U p3323) p3325
lemma p3327 : Aug 3 4 7 0 4 11 4 := Z 4 0 0 (V p287) (V p667)
lemma p3328 : Aug 4 4 4 0 2 2 12 := Z 12 0 0 (V (U p477)) (V (U p477))
lemma p3329 : Aug 4 4 7 0 3 4 12 := Z 12 0 0 (V (U p478)) p3328
lemma p3330 : Aug 4 7 7 0 14 4 16 := Y 4 0 0 (U p3327) p3329
lemma p3331 : Aug 7 7 8 7 8 20 7 := Z 7 7 0 (V (U p3326)) (V (U p3330))
lemma p3332 : Aug 3 4 7 2 7 3 4 := Z 4 1 1 (V p154) p194
lemma p3333 : Aug 3 4 4 0 7 3 4 := Y 3 0 0 (U p330) (U p193)
lemma p3334 : Aug 4 4 7 2 6 7 5 := Z 5 0 2 (V (U p3333)) p341
lemma p3335 : Aug 4 7 7 4 9 5 9 := Y 5 2 2 (U p3332) p3334
lemma p3336 : Aug 4 7 7 3 10 5 11 := Y 5 1 2 (U p1943) p1990
lemma p3337 : Aug 7 7 8 7 10 20 6 := Z 6 4 3 (V (U p3335)) (V (U p3336))
lemma p3338 : Aug 7 8 14 14 18 13 13 := Z 13 7 7 (V p3331) (V p3337)
lemma p3339 : Aug 7 14 15 27 31 25 0 := Z 0 13 14 (V p3322) (V p3338)
lemma p3340 : Aug 1 3 3 0 1 0 3 := matrix_leaf (by decide)
lemma p3341 : Aug 3 3 4 0 5 6 1 := Z 1 0 0 (V (U p3340)) (U (V (U p87)))
lemma p3342 : Aug 3 4 7 1 6 5 5 := Z 5 0 1 (V p3341) p527
lemma p3343 : Aug 4 7 7 3 11 4 11 := Y 4 1 2 (U p3342) (U p2057)
lemma p3344 : Aug 3 4 7 2 7 5 3 := Z 3 1 1 (V p608) p2089
lemma p3345 : Aug 4 4 7 3 4 6 5 := Z 5 1 2 (V (U p1988)) p198
lemma p3346 : Aug 4 7 7 5 9 4 8 := Y 4 2 3 (U p3344) p3345
lemma p3347 : Aug 7 7 8 8 8 19 6 := Z 6 3 5 (V (U p3343)) (V (U p3346))
lemma p3348 : Aug 7 8 14 15 16 13 12 := Z 12 7 8 (V p3331) (V p3347)
lemma p3349 : Aug 4 7 8 4 11 12 4 := Z 4 2 2 (V p1990) (V p2057)
lemma p3350 : Aug 7 8 8 8 24 7 8 := Y 7 4 4 (U p3349) (U p3349)
lemma p3351 : Aug 4 7 8 1 14 17 4 := Z 4 1 0 (V (U p1977)) (V (U p2003))
lemma p3352 : Aug 4 4 7 4 2 6 4 := Z 4 2 2 (V (U p175)) p315
lemma p3353 : Aug 4 7 8 7 8 7 3 := Z 3 4 3 (V p3352) (V p1966)
lemma p3354 : Aug 7 8 8 8 24 7 7 := Y 7 1 7 (U p3351) (U p3353)
lemma p3355 : Aug 8 8 14 16 14 15 16 := Z 16 8 8 (V (U p3350)) (V (U p3354))
lemma p3356 : Aug 8 14 15 31 27 28 0 := Z 0 15 16 (V (U p3348)) (V p3355)
lemma p3357 : Aug 14 15 15 58 53 0 0 := Y 0 27 31 (U p3339) (U p3356)
lemma p3358 : Aug 15 15 27 111 0 0 0 := Z 0 53 58 (V (U p3308)) (V (U p3357))
lemma p3359 : Aug 3 4 7 1 9 6 3 := Z 3 0 1 (V p587) p1648
lemma p3360 : Aug 4 7 7 3 9 7 9 := Y 7 1 2 (U p3359) p2050
lemma p3361 : Aug 4 7 7 3 9 6 10 := Y 6 1 2 (U p2068) p2055
lemma p3362 : Aug 7 7 8 6 13 19 6 := Z 6 3 3 (V (U p3360)) (V (U p3361))
lemma p3363 : Aug 3 4 7 3 6 3 3 := Z 3 1 2 (V p154) p379
lemma p3364 : Aug 4 7 7 6 10 3 6 := Y 3 3 3 (U p3363) (U p1966)
lemma p3365 : Aug 7 7 8 10 6 15 6 := Z 6 4 6 (V (U p2064)) (V (U p3364))
lemma p3366 : Aug 7 8 14 16 19 12 9 := Z 9 6 10 (V p3362) (V p3365)
lemma p3367 : Aug 4 6 8 4 8 8 6 := Z 6 2 2 (V p1367) (V p1367)
lemma p3368 : Aug 4 6 8 3 9 14 3 := Z 3 2 1 (V (U p1669)) (V p1352)
lemma p3369 : Aug 6 8 8 7 22 5 9 := Y 5 4 3 (U p3367) (U p3368)
lemma p3370 : Aug 4 4 8 2 8 9 4 := Z 4 0 2 p2051 (U p1965)
lemma p3371 : Aug 4 8 8 6 13 4 8 := Y 4 2 4 (U p3370) p370
lemma p3372 : Aug 4 4 4 0 4 5 7 := X 4 0 0 p666 p197
lemma p3373 : Aug 4 4 8 2 7 8 5 := Z 5 0 2 p3372 p341
lemma p3374 : Aug 4 4 8 4 5 5 4 := Z 4 2 2 (U p198) p198
lemma p3375 : Aug 4 8 8 6 13 3 9 := Y 3 2 4 (U p3373) p3374
lemma p3376 : Aug 8 8 8 12 7 7 17 := X 7 6 6 p3371 p3375
lemma p3377 : Aug 8 8 14 19 12 16 10 := Z 10 7 12 (V (U p3369)) p3376
lemma p3378 : Aug 8 14 15 35 24 19 0 := Z 0 16 19 (V (U p3366)) (V p3377)
lemma p3379 : Aug 4 7 7 3 9 4 12 := Y 4 1 2 (U p3282) (U p2057)
lemma p3380 : Aug 7 7 8 6 9 23 6 := Z 6 3 3 (V (U p3320)) (V (U p3379))
lemma p3381 : Aug 7 8 14 11 13 18 18 := Z 18 6 5 (V p3380) (V p2036)
lemma p3382 : Aug 4 6 8 3 7 14 4 := Z 4 2 1 (V p1669) (V p1506)
lemma p3383 : Aug 4 6 8 2 8 16 4 := Z 4 1 1 (V p1352) (V p1352)
lemma p3384 : Aug 6 8 8 5 30 5 8 := Y 5 3 2 (U p3382) (U p3383)
lemma p3385 : Aug 4 4 8 2 4 7 7 := Z 7 0 2 p843 (U p845)
lemma p3386 : Aug 4 4 8 2 6 7 6 := Z 6 0 2 p771 (U p198)
lemma p3387 : Aug 4 8 8 4 10 5 13 := Y 5 2 2 p3385 p3386
lemma p3388 : Aug 4 4 8 2 5 6 7 := Z 7 0 2 p1351 p347
lemma p3389 : Aug 4 8 8 4 10 4 14 := Y 4 2 2 p3388 p3388
lemma p3390 : Aug 8 8 8 8 6 9 27 := X 6 4 4 p3387 p3389
lemma p3391 : Aug 8 8 14 13 11 17 22 := Z 22 5 8 (V (U p3384)) p3390
lemma p3392 : Aug 8 14 15 24 35 40 0 := Z 0 11 13 (V (U p3381)) (V (U p3391))
lemma p3393 : Aug 14 15 16 59 59 0 0 := Z 0 35 24 (V (U p3378)) (V (U p3392))
lemma p3394 : Aug 15 16 28 118 0 0 0 := Z 0 59 59 (V (U p3393)) (V (U p3393))
lemma p3395 : Aug 4 4 6 1 5 10 4 := Z 4 1 0 (V (U p340)) (V p771)
lemma p3396 : Aug 4 6 7 2 17 7 4 := Z 4 1 1 (V (U p1438)) (V (U p3395))
lemma p3397 : Aug 5 6 7 3 16 9 4 := Z 4 1 2 (V (U p1012)) (V (U p1567))
lemma p3398 : Aug 6 7 9 5 16 8 14 := Z 14 2 3 (V (U p3396)) (V (U p3397))
lemma p3399 : Aug 3 3 3 0 0 0 9 := X 0 0 0 p271 p631
lemma p3400 : Aug 3 3 6 0 3 15 0 := Z 0 0 0 (V (U p272)) (V p3399)
lemma p3401 : Aug 3 4 6 3 7 0 3 := Z 3 3 0 (V p156) (V p233)
lemma p3402 : Aug 3 6 7 3 22 3 0 := Z 0 0 3 (V (U p3400)) (V p3401)
lemma p3403 : Aug 2 4 6 0 9 0 5 := Z 5 0 0 (V p297) p842
lemma p3404 : Aug 4 6 6 1 1 8 13 := Y 8 0 1 (U p3403) p1788
lemma p3405 : Aug 6 6 7 1 14 24 1 := Z 1 0 1 (V (U p3095)) (V (U p3404))
lemma p3406 : Aug 6 7 9 4 17 1 21 := Z 21 3 1 (V (U p3402)) (V p3405)
lemma p3407 : Aug 7 9 12 9 9 35 12 := Z 12 5 4 (V (U p3398)) (V (U p3406))
lemma p3408 : Aug 4 6 8 2 24 8 2 := Z 2 1 1 (V (U p2753)) (V (U p2753))
lemma p3409 : Aug 5 6 8 3 23 11 1 := Z 1 2 1 (V (U p3084)) (V (U p1768))
lemma p3410 : Aug 6 8 9 5 19 3 21 := Z 21 2 3 (V (U p3408)) (V (U p3409))
lemma p3411 : Aug 4 6 8 2 22 8 3 := Z 3 1 1 (V (U p1820)) (V (U p1820))
lemma p3412 : Aug 6 8 9 4 20 6 20 := Z 20 2 2 (V (U p3411)) (V (U p3105))
lemma p3413 : Aug 8 9 12 9 9 41 15 := Z 15 5 4 (V (U p3410)) (V (U p3412))
lemma p3414 : Aug 9 12 15 18 76 27 0 := Z 0 9 9 (V (U p3407)) (V (U p3413))
lemma p3415 : Aug 12 15 18 36 54 0 58 := Z 58 18 18 (V (U p3414)) (V (U p3414))
lemma p3416 : Aug 4 6 7 2 16 10 2 := Z 2 1 1 (V (U p1090)) (V (U p1532))
lemma p3417 : Aug 3 5 6 0 12 6 4 := Z 4 0 0 (V (U p1000)) (V (U p1000))
lemma p3418 : Aug 3 4 5 2 1 3 5 := Z 5 2 0 (V (U p91)) (V p228)
lemma p3419 : Aug 4 5 6 3 9 9 0 := Z 0 2 1 (V (U p3418)) (V (U p281))
lemma p3420 : Aug 5 6 7 3 15 4 9 := Z 9 0 3 (V (U p3417)) (V (U p3419))
lemma p3421 : Aug 6 7 9 5 14 11 13 := Z 13 2 3 (V (U p3416)) (V (U p3420))
lemma p3422 : Aug 3 4 7 4 3 5 1 := Z 1 2 2 (V p98) p421
lemma p3423 : Aug 4 4 7 1 6 17 1 := Z 1 1 0 (V (U p527)) (V p3328)
lemma p3424 : Aug 4 7 7 5 22 2 2 := Y 2 4 1 (U p3422) (U p3423)
lemma p3425 : Aug 3 5 7 0 4 13 4 := Z 4 0 0 (V p688) (V p1625)
lemma p3426 : Aug 4 5 7 1 3 13 7 := Z 7 1 0 (V (U p1577)) (V p2641)
lemma p3427 : Aug 5 7 7 1 26 3 11 := Y 3 0 1 (U p3425) (U p3426)
lemma p3428 : Aug 7 7 9 6 5 13 21 := Z 21 5 1 (V (U p3424)) (V (U p3427))
lemma p3429 : Aug 7 9 13 11 16 34 8 := Z 8 5 6 (V (U p3421)) (V p3428)
lemma p3430 : Aug 4 6 8 4 16 8 2 := Z 2 2 2 (V (U p1367)) (V (U p1367))
lemma p3431 : Aug 4 5 6 2 6 8 5 := Z 5 1 1 (V (U p1065)) (V (U p1065))
lemma p3432 : Aug 5 6 8 4 16 10 4 := Z 4 2 2 (V (U p3431)) (V (U p3431))
lemma p3433 : Aug 6 8 9 8 18 6 12 := Z 12 4 4 (V (U p3430)) (V (U p3432))
lemma p3434 : Aug 4 4 7 1 2 14 5 := Z 5 1 0 (V (U p518)) (V p843)
lemma p3435 : Aug 4 4 7 0 3 11 8 := Z 8 0 0 (V (U p313)) p505
lemma p3436 : Aug 4 7 8 1 25 13 2 := Z 2 1 0 (V (U p3434)) (V (U p3435))
lemma p3437 : Aug 4 5 7 4 6 5 5 := Z 5 2 2 (V (U p2146)) (V p1666)
lemma p3438 : Aug 5 7 8 7 19 5 3 := Z 3 4 3 (V (U p3437)) (V (U p1628))
lemma p3439 : Aug 7 8 9 8 18 5 18 := Z 18 1 7 (V (U p3436)) (V (U p3438))
lemma p3440 : Aug 8 9 13 16 11 30 10 := Z 10 8 8 (V (U p3433)) (V (U p3439))
lemma p3441 : Aug 9 13 15 27 64 18 0 := Z 0 11 16 (V (U p3429)) (V (U p3440))
lemma p3442 : Aug 13 15 18 54 36 0 37 := Z 37 27 27 (V (U p3441)) (V (U p3441))
lemma p3443 : Aug 15 18 25 90 0 95 0 := Z 0 36 54 (V (U p3415)) (V (U p3442))
lemma p3444 : Aug 5 6 7 3 20 8 2 := Z 2 1 2 (V (U p1835)) (V (U p480))
lemma p3445 : Aug 6 7 10 5 19 3 18 := Z 18 3 2 (V (U p3444)) (V (U p2991))
lemma p3446 : Aug 5 6 7 2 18 10 4 := Z 4 1 1 (V (U p1157)) (V (U p1829))
lemma p3447 : Aug 6 7 10 4 20 8 16 := Z 16 2 2 (V (U p3446)) (V (U p3446))
lemma p3448 : Aug 7 10 12 9 11 34 15 := Z 15 5 4 (V (U p3445)) (V (U p3447))
lemma p3449 : Aug 5 6 8 2 24 9 4 := Z 4 1 1 (V (U p1829)) (V (U p1622))
lemma p3450 : Aug 3 4 5 0 5 0 9 := Z 9 0 0 (V (U p3068)) (V p3075)
lemma p3451 : Aug 4 5 6 1 2 15 4 := Z 4 1 0 (V (U p443)) (V (U p3450))
lemma p3452 : Aug 5 6 8 2 24 13 1 := Z 1 1 1 (V (U p1723)) (V (U p3451))
lemma p3453 : Aug 6 8 10 4 22 5 22 := Z 22 2 2 (V (U p3449)) (V (U p3452))
lemma p3454 : Aug 4 4 6 2 2 10 4 := Z 4 1 1 (V (U p518)) (V (U p518))
lemma p3455 : Aug 4 6 8 3 22 8 1 := Z 1 2 1 (V (U p3454)) (V (U p2753))
lemma p3456 : Aug 3 4 6 0 8 3 6 := Z 6 0 0 (V p274) (V p233)
lemma p3457 : Aug 4 6 6 2 5 6 10 := Y 6 0 2 (U p3456) (U p1472)
lemma p3458 : Aug 6 6 8 4 11 21 3 := Z 3 2 2 (V (U p3457)) (V (U p1507))
lemma p3459 : Aug 6 8 10 7 19 4 18 := Z 18 3 4 (V (U p3455)) (V p3458)
lemma p3460 : Aug 8 10 12 11 9 40 15 := Z 15 4 7 (V (U p3453)) (V (U p3459))
lemma p3461 : Aug 10 12 15 20 74 30 0 := Z 0 9 11 (V (U p3448)) (V (U p3460))
lemma p3462 : Aug 12 15 19 38 57 0 56 := Z 56 18 20 (V (U p3414)) (V (U p3461))
lemma p3463 : Aug 6 7 10 6 16 4 17 := Z 17 3 3 (V (U p3444)) (V (U p3444))
lemma p3464 : Aug 3 5 7 3 5 6 3 := Z 3 1 2 (V p465) (V p99)
lemma p3465 : Aug 4 5 7 4 4 8 4 := Z 4 2 2 (V (U p1672)) (V p283)
lemma p3466 : Aug 5 7 7 7 14 1 7 := Y 1 3 4 (U p3464) (U p3465)
lemma p3467 : Aug 3 5 7 0 6 9 6 := Z 6 0 0 (V p1000) (V p657)
lemma p3468 : Aug 4 5 7 0 6 12 8 := Z 8 0 0 (V (U p1828)) (V p2641)
lemma p3469 : Aug 5 7 7 0 21 6 14 := Y 6 0 0 (U p3467) (U p3468)
lemma p3470 : Aug 7 7 10 7 13 15 14 := Z 14 7 0 (U (V (U p3466))) (V (U p3469))
lemma p3471 : Aug 7 10 13 13 17 31 9 := Z 9 6 7 (V (U p3463)) (V p3470)
lemma p3472 : Aug 4 4 6 2 5 7 4 := Z 4 1 1 (V (U p1648)) (V (U p1141))
lemma p3473 : Aug 4 6 8 4 17 6 3 := Z 3 2 2 (V (U p2041)) (V (U p3472))
lemma p3474 : Aug 4 6 6 4 4 5 7 := Y 5 1 3 (U p3261) p1493
lemma p3475 : Aug 6 6 8 5 13 16 3 := Z 3 4 1 (U (V (U p3474))) (V (U p1513))
lemma p3476 : Aug 6 8 10 9 19 6 12 := Z 12 4 5 (V (U p3473)) (V p3475)
lemma p3477 : Aug 3 4 5 0 11 3 3 := Z 3 0 0 (V (U p491)) (V (U p183))
lemma p3478 : Aug 4 5 7 1 4 8 10 := Z 10 0 1 (V (U p3477)) (V p1775)
lemma p3479 : Aug 3 4 4 0 8 3 3 := Y 3 0 0 (U p193) (U p491)
lemma p3480 : Aug 4 4 5 0 5 5 8 := Z 8 0 0 (V (U p770)) (V (U p3479))
lemma p3481 : Aug 4 5 7 0 5 17 5 := Z 5 0 0 (V (U p3450)) (V p3480)
lemma p3482 : Aug 5 7 8 1 25 15 4 := Z 4 1 0 (V (U p3478)) (V (U p3481))
lemma p3483 : Aug 7 8 10 8 20 7 18 := Z 18 1 7 (V (U p3482)) (V (U p3438))
lemma p3484 : Aug 8 10 13 17 13 30 11 := Z 11 9 8 (V (U p3476)) (V (U p3483))
lemma p3485 : Aug 10 13 15 30 61 20 0 := Z 0 13 17 (V (U p3471)) (V (U p3484))
lemma p3486 : Aug 13 15 19 57 38 0 34 := Z 34 27 30 (V (U p3441)) (V (U p3485))
lemma p3487 : Aug 15 19 25 95 0 90 0 := Z 0 38 57 (V (U p3462)) (V (U p3486))
lemma p3488 : Aug 15 25 37 185 0 0 0 := Z 0 90 95 (V p3443) (V p3487)
lemma p3489 : Aug 3 5 7 1 5 7 6 := Z 6 0 1 (V p635) (V p281)
lemma p3490 : Aug 5 7 7 3 15 3 14 := Y 3 1 2 (U p3489) (U p2034)
lemma p3491 : Aug 3 4 7 0 2 9 6 := Z 6 0 0 (V p274) p512
lemma p3492 : Aug 4 4 7 0 2 19 4 := Z 4 0 0 (V (U p1130)) (V p1976)
lemma p3493 : Aug 4 7 7 0 28 2 10 := Y 2 0 0 (U p3491) (U p3492)
lemma p3494 : Aug 7 7 7 0 3 18 28 := Z 28 0 0 (V (U p3072)) (V (U p3493))
lemma p3495 : Aug 7 7 12 3 6 42 15 := Z 15 3 0 (V (U p3490)) (V p3494)
lemma p3496 : Aug 3 3 6 0 2 10 3 := Z 3 0 0 (V p87) (V p87)
lemma p3497 : Aug 3 4 6 1 11 1 4 := Z 4 1 0 (V (U p459)) p313
lemma p3498 : Aug 3 6 7 1 21 7 1 := Z 1 0 1 (V (U p3496)) (V p3497)
lemma p3499 : Aug 6 7 8 3 20 1 19 := Z 19 1 2 (V (U p3498)) (V (U p2703))
lemma p3500 : Aug 3 6 8 0 2 11 9 := Z 9 0 0 (V p1747) (V p449)
lemma p3501 : Aug 4 4 6 0 1 14 6 := Z 6 0 0 (V (U p842)) (V p843)
lemma p3502 : Aug 4 6 8 0 2 12 14 := Z 14 0 0 (V p3501) (V p3501)
lemma p3503 : Aug 6 7 8 0 23 2 23 := Y 2 0 0 (U p3500) (U p3502)
lemma p3504 : Aug 7 8 12 3 3 42 20 := Z 20 3 0 (V (U p3499)) (V (U p3503))
lemma p3505 : Aug 7 12 15 6 9 35 39 := Z 39 3 3 (V p3495) (V p3504)
lemma p3506 : Aug 2 4 7 0 12 1 4 := Z 4 0 0 (V p517) p376
lemma p3507 : Aug 2 7 8 0 24 8 1 := Z 1 0 0 (V p3506) (V p3506)
lemma p3508 : Aug 1 4 4 0 0 0 4 := matrix_leaf (by decide)
lemma p3509 : Aug 4 4 4 0 0 6 10 := X 0 0 0 p3508 p512
lemma p3510 : Aug 4 4 7 1 0 9 9 := Z 9 1 0 (V (U p213)) p3509
lemma p3511 : Aug 4 6 7 1 2 9 13 := Z 13 1 0 (V (U p214)) (V p3501)
lemma p3512 : Aug 4 7 10 2 2 22 8 := Z 8 1 1 (V p3510) (V p3511)
lemma p3513 : Aug 4 7 10 1 3 17 13 := Z 13 1 0 (V p3426) (V p1875)
lemma p3514 : Aug 7 8 10 3 39 1 21 := Y 1 2 1 (U p3512) (U p3513)
lemma p3515 : Aug 7 8 12 3 47 2 21 := Z 21 0 3 (V (U p3507)) p3514
lemma p3516 : Aug 4 4 6 0 2 13 6 := Z 6 0 0 (V (U p376)) (V p843)
lemma p3517 : Aug 4 4 6 2 1 11 4 := Z 4 0 2 (V (U p842)) (V p315)
lemma p3518 : Aug 4 6 8 2 3 10 11 := Z 11 0 2 (V p3516) (V p3517)
lemma p3519 : Aug 4 6 8 1 4 12 11 := Z 11 1 0 (V p2665) (V p506)
lemma p3520 : Aug 6 8 8 3 22 2 22 := Y 2 2 1 (U p3518) (U p3519)
lemma p3521 : Aug 8 8 12 6 4 44 19 := Z 19 3 3 (V (U p3520)) (V (U p3520))
lemma p3522 : Aug 8 12 15 9 6 40 41 := Z 41 3 6 (V (U p3515)) (V p3521)
lemma p3523 : Aug 12 15 15 15 75 0 80 := Y 0 6 9 (U p3505) (U p3522)
lemma p3524 : Aug 3 6 7 0 4 12 6 := Z 6 0 0 (V p205) (V p1771)
lemma p3525 : Aug 3 4 6 0 14 3 3 := Z 3 0 0 (V (U p183)) (V (U p3075))
lemma p3526 : Aug 4 6 7 0 4 9 14 := Z 14 0 0 (V (U p3525)) (V p3501)
lemma p3527 : Aug 6 7 7 0 21 4 20 := Y 4 0 0 (U p3524) (U p3526)
lemma p3528 : Aug 3 7 7 6 5 1 5 := Y 1 1 5 p2030 p3285
lemma p3529 : Aug 3 4 7 0 8 8 4 := Z 4 0 0 (V p587) (V p667)
lemma p3530 : Aug 4 7 7 1 10 7 13 := Y 7 0 1 (U p3529) p3286
lemma p3531 : Aug 7 7 7 7 4 12 14 := X 4 6 1 (V p3528) p3530
lemma p3532 : Aug 7 7 13 7 8 32 14 := Z 14 0 7 (V (U p3527)) p3531
lemma p3533 : Aug 4 6 7 2 15 13 0 := Z 0 1 1 (V (U p1203)) (V (U p1788))
lemma p3534 : Aug 3 4 6 0 6 9 3 := Z 3 0 0 (V p226) (V (U p183))
lemma p3535 : Aug 4 6 7 1 16 9 5 := Z 5 0 1 (V (U p3534)) (V (U p1708))
lemma p3536 : Aug 6 7 8 3 22 5 14 := Z 14 2 1 (V (U p3533)) (V (U p3535))
lemma p3537 : Aug 4 4 7 1 3 13 5 := Z 5 1 0 (V (U p518)) (V p505)
lemma p3538 : Aug 4 7 7 2 20 2 10 := Y 2 1 1 (U p2011) (U p3537)
lemma p3539 : Aug 3 4 7 1 2 6 6 := Z 6 0 1 (V p228) p310
lemma p3540 : Aug 4 7 7 2 20 1 11 := Y 1 1 1 (U p3539) (U p3434)
lemma p3541 : Aug 7 7 8 4 3 21 18 := Z 18 2 2 (V (U p3538)) (V (U p3540))
lemma p3542 : Aug 7 8 13 7 8 32 18 := Z 18 3 4 (V (U p3536)) (V p3541)
lemma p3543 : Aug 7 13 15 14 16 32 25 := Z 25 7 7 (V p3532) (V p3542)
lemma p3544 : Aug 4 6 7 2 5 8 10 := Z 10 1 1 (V (U p3497)) (V p1820)
lemma p3545 : Aug 6 7 8 4 16 20 3 := Z 3 2 2 (V (U p3544)) (V (U p3544))
lemma p3546 : Aug 4 7 7 2 6 8 12 := Y 8 1 1 (U p3359) p3510
lemma p3547 : Aug 7 7 8 4 16 24 4 := Z 4 2 2 (V (U p3546)) (V (U p3546))
lemma p3548 : Aug 7 8 13 8 44 7 12 := Z 12 4 4 (V (U p3545)) (V (U p3547))
lemma p3549 : Aug 4 6 8 2 5 10 10 := Z 10 1 1 (V p1820) (V p2665)
lemma p3550 : Aug 6 8 8 4 20 3 20 := Y 3 2 2 (U p3549) (U p3549)
lemma p3551 : Aug 4 7 8 2 6 10 12 := Z 12 1 1 (V p3537) (V p3537)
lemma p3552 : Aug 7 8 8 4 20 4 24 := Y 4 2 2 (U p3551) (U p3551)
lemma p3553 : Aug 8 8 13 8 7 44 16 := Z 16 4 4 (V (U p3550)) (V (U p3552))
lemma p3554 : Aug 8 13 15 16 14 28 36 := Z 36 8 8 (V (U p3548)) (V p3553)
lemma p3555 : Aug 13 15 15 30 60 0 61 := Y 0 14 16 (U p3543) (U p3554)
lemma p3556 : Aug 15 15 25 45 0 141 45 := Z 45 15 30 (V (U p3523)) (V (U p3555))
lemma p3557 : Aug 3 4 6 0 2 12 3 := Z 3 0 0 (V p226) (V p226)
lemma p3558 : Aug 4 6 7 1 23 9 1 := Z 1 0 1 (V (U p3557)) (V (U p2665))
lemma p3559 : Aug 6 7 8 1 21 1 23 := Z 23 1 0 (V (U p3558)) (V (U p308))
lemma p3560 : Aug 1 3 6 1 10 0 0 := matrix_leaf (by decide)
lemma p3561 : Aug 3 4 6 1 3 10 2 := Y 10 1 0 (U p3560) p3221
lemma p3562 : Aug 4 6 7 2 19 8 2 := Z 2 1 1 (V (U p3561)) (V (U p1532))
lemma p3563 : Aug 6 7 8 3 19 3 18 := Z 18 2 1 (V (U p3562)) (V (U p2666))
lemma p3564 : Aug 7 8 12 4 4 41 18 := Z 18 1 3 (V (U p3559)) (V (U p3563))
lemma p3565 : Aug 4 6 8 1 3 10 13 := Z 13 1 0 (V p442) (V p3501)
lemma p3566 : Aug 4 6 8 1 3 14 10 := Z 10 1 0 (V p1719) (V p2669)
lemma p3567 : Aug 6 8 8 2 24 2 23 := Y 2 1 1 (U p3565) (U p3566)
lemma p3568 : Aug 8 8 12 4 4 46 22 := Z 22 2 2 (V (U p3567)) (V (U p3567))
lemma p3569 : Aug 8 12 15 8 87 40 0 := Z 0 4 4 (V (U p3564)) (V (U p3568))
lemma p3570 : Aug 12 15 16 16 80 0 79 := Z 79 8 8 (V (U p3569)) (V (U p3569))
lemma p3571 : Aug 4 7 7 2 20 3 9 := Y 3 1 1 (U p2022) (U p2127)
lemma p3572 : Aug 7 7 8 4 6 18 18 := Z 18 2 2 (V (U p3571)) (V (U p3571))
lemma p3573 : Aug 7 8 13 7 9 36 15 := Z 15 3 4 (V (U p3563)) (V p3572)
lemma p3574 : Aug 6 8 8 2 24 3 22 := Y 3 1 1 (U p3519) (U p3519)
lemma p3575 : Aug 4 4 7 2 0 11 6 := Z 6 0 2 (V (U p290)) p244
lemma p3576 : Aug 4 7 8 4 7 8 9 := Z 9 2 2 (V p458) (V p3575)
lemma p3577 : Aug 4 4 7 1 6 10 5 := Z 5 1 0 (V (U p1648)) (V p1707)
lemma p3578 : Aug 4 7 8 3 8 11 8 := Z 8 2 1 (V p316) (V p3577)
lemma p3579 : Aug 7 8 8 7 19 4 17 := Y 4 4 3 (U p3576) (U p3578)
lemma p3580 : Aug 8 8 13 9 7 39 17 := Z 17 2 7 (V (U p3574)) (V (U p3579))
lemma p3581 : Aug 8 13 15 16 75 32 0 := Z 0 7 9 (V (U p3573)) (V (U p3580))
lemma p3582 : Aug 13 15 16 32 64 0 59 := Z 59 16 16 (V (U p3581)) (V (U p3581))
lemma p3583 : Aug 15 16 25 48 0 138 48 := Z 48 16 32 (V (U p3570)) (V (U p3582))
lemma p3584 : Aug 15 25 31 93 0 93 93 := Z 93 45 48 (V p3556) (V p3583)
lemma p3585 : Aug 15 31 50 186 0 186 0 := Z 0 93 93 (V p3584) (V p3584)
lemma p3586 : Aug 15 50 62 372 0 0 0 := Z 0 186 186 (V p3585) (V p3585)
lemma p3587 : Aug 5 7 10 0 40 0 15 := Z 15 0 0 (V (U p3216)) (V (U p3216))
lemma p3588 : Aug 6 7 10 0 40 0 18 := Z 18 0 0 (V (U p3055)) (V (U p3055))
lemma p3589 : Aug 7 10 11 0 0 33 40 := Z 40 0 0 (V (U p3587)) (V (U p3588))
lemma p3590 : Aug 5 5 8 0 20 20 0 := Z 0 0 0 (V (U p3215)) (V (U p3215))
lemma p3591 : Aug 5 8 10 0 40 0 20 := Z 20 0 0 (V p3590) (V p3590)
lemma p3592 : Aug 5 6 8 0 24 20 0 := Z 0 0 0 (V (U p3054)) (V (U p3054))
lemma p3593 : Aug 6 8 10 0 40 0 24 := Z 24 0 0 (V (U p3592)) (V (U p3592))
lemma p3594 : Aug 8 10 11 0 0 44 40 := Z 40 0 0 (V (U p3591)) (V (U p3593))
lemma p3595 : Aug 10 11 15 0 77 80 0 := Z 0 0 0 (V (U p3589)) (V (U p3594))
lemma p3596 : Aug 5 6 7 0 24 15 0 := Z 0 0 0 (V (U p1177)) (V (U p3054))
lemma p3597 : Aug 4 4 6 0 0 9 10 := Z 10 0 0 (V (U p212)) p3509
lemma p3598 : Aug 4 6 6 0 0 9 15 := Y 9 0 0 (U p3403) p3597
lemma p3599 : Aug 6 6 7 0 18 24 0 := Z 0 0 0 (V (U p3088)) (V (U p3598))
lemma p3600 : Aug 6 7 11 0 33 0 24 := Z 24 0 0 (V (U p3596)) (V p3599)
lemma p3601 : Aug 7 11 11 0 0 33 44 := Y 33 0 0 (U p3217) (U p3600)
lemma p3602 : Aug 5 8 11 0 44 0 20 := Z 20 0 0 (V p3590) (V p3592)
lemma p3603 : Aug 6 6 8 0 24 24 0 := Z 0 0 0 (V (U p3089)) (V (U p3089))
lemma p3604 : Aug 6 8 11 0 44 0 24 := Z 24 0 0 (V (U p3592)) (V p3603)
lemma p3605 : Aug 8 11 11 0 0 44 44 := Y 44 0 0 (U p3602) (U p3604)
lemma p3606 : Aug 11 11 15 0 77 88 0 := Z 0 0 0 (V (U p3601)) (V (U p3605))
lemma p3607 : Aug 11 15 21 0 168 0 77 := Z 77 0 0 (V (U p3595)) (V (U p3606))
lemma p3608 : Aug 6 7 10 0 35 0 21 := Z 21 0 0 (V (U p1814)) (V p3090)
lemma p3609 : Aug 7 10 12 0 0 42 35 := Z 35 0 0 (V (U p3608)) (V (U p3608))
lemma p3610 : Aug 4 6 8 0 21 18 0 := Z 0 0 0 (V (U p307)) (V (U p3597))
lemma p3611 : Aug 6 6 8 0 21 27 0 := Z 0 0 0 (V (U p3089)) (V (U p3598))
lemma p3612 : Aug 6 8 10 0 45 0 21 := Z 21 0 0 (V (U p3610)) (V (U p3611))
lemma p3613 : Aug 8 10 12 0 0 42 45 := Z 45 0 0 (V (U p3612)) (V (U p3612))
lemma p3614 : Aug 10 12 15 0 84 80 0 := Z 0 0 0 (V (U p3609)) (V (U p3613))
lemma p3615 : Aug 6 7 11 0 44 0 18 := Z 18 0 0 (V (U p3055)) (V (U p3599))
lemma p3616 : Aug 7 11 12 0 0 36 44 := Z 44 0 0 (V (U p3615)) (V (U p3615))
lemma p3617 : Aug 8 11 12 0 0 48 44 := Z 44 0 0 (V (U p3604)) (V (U p3604))
lemma p3618 : Aug 11 12 15 0 84 88 0 := Z 0 0 0 (V (U p3616)) (V (U p3617))
lemma p3619 : Aug 12 15 21 0 168 0 84 := Z 84 0 0 (V (U p3614)) (V (U p3618))
lemma p3620 : Aug 15 21 23 0 0 161 168 := Z 168 0 0 (V (U p3607)) (V (U p3619))
lemma p3621 : Aug 4 4 5 0 4 6 8 := Z 8 0 0 (V (U p770)) (V (U p1558))
lemma p3622 : Aug 4 5 7 0 13 12 4 := Z 4 0 0 (V (U p588)) (V (U p3621))
lemma p3623 : Aug 4 7 11 0 30 8 12 := Z 12 0 0 (V p3622) (V p1733)
lemma p3624 : Aug 2 3 7 0 14 0 2 := Z 2 0 0 p225 p962
lemma p3625 : Aug 2 4 7 0 14 0 4 := Z 4 0 0 (V p517) p282
lemma p3626 : Aug 2 7 7 0 28 0 6 := Y 0 0 0 p3624 p3625
lemma p3627 : Aug 5 7 7 0 28 1 14 := X 28 0 0 p3626 p3072
lemma p3628 : Aug 6 7 7 0 28 2 16 := X 28 0 0 p3072 p3072
lemma p3629 : Aug 7 7 11 0 3 30 28 := Z 28 0 0 (V (U p3627)) (V (U p3628))
lemma p3630 : Aug 7 11 11 0 11 30 40 := Y 30 0 0 (U p3623) p3629
lemma p3631 : Aug 4 5 8 1 20 13 0 := Z 0 1 0 (V (U p253)) p1372
lemma p3632 : Aug 2 5 7 3 0 4 2 := Z 2 1 2 (V p687) (V p1197)
lemma p3633 : Aug 5 7 8 3 20 18 0 := Z 0 3 0 (V (U p3632)) (V p1419)
lemma p3634 : Aug 5 8 11 4 33 0 17 := Z 17 1 3 (V (U p3631)) (V p3633)
lemma p3635 : Aug 5 6 8 3 21 14 0 := Z 0 2 1 (V (U p2990)) (V (U p1723))
lemma p3636 : Aug 4 6 6 2 2 8 10 := Y 8 1 1 (U p3058) (U p3058)
lemma p3637 : Aug 6 6 8 4 16 20 0 := Z 0 2 2 (V (U p3636)) (V (U p3636))
lemma p3638 : Aug 6 8 11 7 30 0 17 := Z 17 3 4 (V (U p3635)) (V p3637)
lemma p3639 : Aug 8 11 11 11 0 26 34 := Y 26 4 7 (U p3634) (U p3638)
lemma p3640 : Aug 11 11 15 11 64 66 0 := Z 0 0 11 (V (U p3630)) (U (V (U p3639)))
lemma p3641 : Aug 11 15 22 11 152 0 66 := Z 66 11 0 (V p3640) (V (U p3606))
lemma p3642 : Aug 3 5 6 0 2 6 9 := Z 9 0 0 (V p1803) (V p1803)
lemma p3643 : Aug 5 6 7 1 17 17 1 := Z 1 0 1 (V (U p3642)) (V (U p3106))
lemma p3644 : Aug 6 7 11 3 35 3 15 := Z 15 1 2 (V (U p3643)) (V (U p3249))
lemma p3645 : Aug 7 11 12 6 6 30 32 := Z 32 3 3 (V (U p3644)) (V (U p3644))
lemma p3646 : Aug 5 6 8 1 23 18 0 := Z 0 1 0 (V (U p1734)) (V p1246)
lemma p3647 : Aug 4 4 6 1 4 8 6 := Z 6 1 0 (V (U p357)) p1707
lemma p3648 : Aug 4 6 6 1 4 8 11 := Y 8 0 1 (U p3403) p3647
lemma p3649 : Aug 6 6 8 2 16 22 3 := Z 3 1 1 (V (U p3648)) (V (U p3648))
lemma p3650 : Aug 6 8 11 3 34 3 21 := Z 21 1 2 (V (U p3646)) (V p3649)
lemma p3651 : Aug 8 11 12 6 6 42 31 := Z 31 3 3 (V (U p3650)) (V (U p3650))
lemma p3652 : Aug 11 12 15 12 72 63 0 := Z 0 6 6 (V (U p3645)) (V (U p3651))
lemma p3653 : Aug 12 15 22 12 151 0 72 := Z 72 0 12 (V (U p3618)) (V (U p3652))
lemma p3654 : Aug 15 22 23 23 0 138 140 := Z 140 11 12 (V (U p3641)) (V (U p3653))
lemma p3655 : Aug 15 23 43 23 0 308 138 := Z 138 0 23 (V p3620) (V p3654)
lemma p3656 : Aug 15 43 46 46 0 276 285 := Z 285 23 23 (V p3655) (V p3655)
lemma p3657 : Aug 15 23 44 46 0 280 115 := Z 115 23 23 (V p3654) (V p3654)
lemma p3658 : Aug 15 44 46 92 0 230 234 := Z 234 46 46 (V p3657) (V p3657)
lemma p3659 : Aug 15 46 87 138 0 519 184 := Z 184 46 92 (V p3656) (V p3658)
lemma p3660 : Aug 15 21 24 0 0 168 168 := Z 168 0 0 (V (U p3619)) (V (U p3619))
lemma p3661 : Aug 15 22 24 24 0 144 139 := Z 139 12 12 (V (U p3653)) (V (U p3653))
lemma p3662 : Aug 15 24 43 24 0 307 144 := Z 144 0 24 (V p3660) (V p3661)
lemma p3663 : Aug 15 43 47 47 0 282 284 := Z 284 23 24 (V p3655) (V p3662)
lemma p3664 : Aug 15 24 44 48 0 278 120 := Z 120 24 24 (V p3661) (V p3661)
lemma p3665 : Aug 15 44 47 94 0 235 232 := Z 232 46 48 (V p3657) (V p3664)
lemma p3666 : Aug 15 47 87 141 0 516 188 := Z 188 47 94 (V p3663) (V p3665)
lemma p3667 : Aug 15 87 93 279 0 372 378 := Z 378 138 141 (V p3659) (V p3666)
lemma p3668 : Aug 15 46 88 184 0 468 138 := Z 138 92 92 (V p3658) (V p3658)
lemma p3669 : Aug 15 47 88 188 0 464 141 := Z 141 94 94 (V p3665) (V p3665)
lemma p3670 : Aug 15 88 93 372 0 279 280 := Z 280 184 188 (V p3668) (V p3669)
lemma p3671 : Aug 15 93 175 651 0 658 0 := Z 0 279 372 (V p3667) (V p3670)
lemma p3672 : Aug 15 87 94 282 0 376 375 := Z 375 141 141 (V p3666) (V p3666)
lemma p3673 : Aug 15 88 94 376 0 282 276 := Z 276 188 188 (V p3669) (V p3669)
lemma p3674 : Aug 15 94 175 658 0 651 0 := Z 0 282 376 (V p3672) (V p3673)
lemma p3675 : Aug 15 175 187 1309 0 0 0 := Z 0 651 658 (V p3671) (V p3674)
lemma p3676 : Aug 2 3 7 0 6 3 3 := Z 3 0 0 p68 p193
lemma p3677 : Aug 2 4 7 0 8 3 4 := Z 4 0 0 (V p209) p197
lemma p3678 : Aug 2 7 7 0 14 3 7 := Y 3 0 0 p3676 p3677
lemma p3679 : Aug 2 3 7 0 7 0 4 := Z 4 0 0 p29 p286
lemma p3680 : Aug 2 4 7 0 7 0 6 := Z 6 0 0 (V p491) p346
lemma p3681 : Aug 2 7 7 0 14 0 10 := Y 0 0 0 p3679 p3680
lemma p3682 : Aug 4 7 7 0 14 3 17 := X 14 0 0 p3678 p3681
lemma p3683 : Aug 7 7 8 7 7 21 7 := Z 7 7 0 (V (U p3326)) (V (U p3682))
lemma p3684 : Aug 3 3 4 0 3 7 2 := Z 2 0 0 (V (U p1468)) (V (U p1582))
lemma p3685 : Aug 3 4 7 1 6 4 6 := Z 6 0 1 (V p3684) p418
lemma p3686 : Aug 4 7 7 3 10 4 12 := Y 4 1 2 (U p3685) (U p2057)
lemma p3687 : Aug 7 7 8 7 9 21 6 := Z 6 4 3 (V (U p3335)) (V (U p3686))
lemma p3688 : Aug 7 8 14 14 16 13 14 := Z 14 7 7 (V p3683) (V p3687)
lemma p3689 : Aug 4 4 7 1 5 6 8 := Z 8 1 0 (V (U p331)) p1351
lemma p3690 : Aug 4 7 7 1 12 5 14 := Y 5 0 1 (U p276) (U p3689)
lemma p3691 : Aug 3 4 7 2 8 2 4 := Z 4 1 1 (V p154) p518
lemma p3692 : Aug 4 7 7 5 8 5 7 := Y 5 2 3 (U p3691) p1966
lemma p3693 : Aug 7 7 8 6 10 21 7 := Z 7 1 5 (V (U p3690)) (V (U p3692))
lemma p3694 : Aug 7 8 14 13 18 14 14 := Z 14 7 6 (V p3331) (V p3693)
lemma p3695 : Aug 7 14 16 27 34 28 0 := Z 0 14 13 (V p3688) (V p3694)
lemma p3696 : Aug 4 7 8 2 11 14 6 := Z 6 1 1 (V (U p2052)) (V p3286)
lemma p3697 : Aug 4 5 7 2 9 4 8 := Z 8 1 1 (V (U p362)) (V p528)
lemma p3698 : Aug 4 4 5 0 6 9 4 := Z 4 0 0 (V (U p197)) (V (U p667))
lemma p3699 : Aug 4 5 7 1 10 6 8 := Z 8 1 0 (V (U p737)) (V p3698)
lemma p3700 : Aug 5 7 8 3 10 16 8 := Z 8 2 1 (V (U p3697)) (V (U p3699))
lemma p3701 : Aug 7 8 9 5 30 14 8 := Z 8 2 3 (V (U p3696)) (V (U p3700))
lemma p3702 : Aug 4 7 8 4 14 12 2 := Z 2 2 2 (V (U p2055)) (V (U p2055))
lemma p3703 : Aug 4 5 7 4 5 6 5 := Z 5 2 2 (V (U p2146)) (V p431)
lemma p3704 : Aug 4 5 7 3 6 5 7 := Z 7 1 2 (V (U p362)) (V p372)
lemma p3705 : Aug 5 7 8 7 11 12 2 := Z 2 4 3 (V (U p3703)) (V (U p3704))
lemma p3706 : Aug 7 8 9 11 24 4 7 := Z 7 4 7 (V (U p3702)) (V (U p3705))
lemma p3707 : Aug 8 9 14 16 18 15 19 := Z 19 5 11 (V (U p3701)) (V (U p3706))
lemma p3708 : Aug 4 5 7 3 9 4 6 := Z 6 1 2 (V (U p737)) (V p1666)
lemma p3709 : Aug 1 2 3 1 1 1 0 := matrix_leaf (by decide)
lemma p3710 : Aug 2 3 3 2 2 0 1 := Y 0 1 1 (U p3709) p11
lemma p3711 : Aug 3 3 4 3 1 2 1 := Z 1 1 2 (V (U p43)) (V (U p3710))
lemma p3712 : Aug 3 4 5 3 6 2 1 := Z 1 0 3 (V (U p209)) (V (U p3711))
lemma p3713 : Aug 4 5 7 5 7 3 4 := Z 4 3 2 (V (U p3712)) (V p1666)
lemma p3714 : Aug 5 7 8 8 7 10 4 := Z 4 3 5 (V (U p3708)) (V (U p3713))
lemma p3715 : Aug 7 8 9 9 27 8 6 := Z 6 1 8 (V (U p3351)) (V (U p3714))
lemma p3716 : Aug 8 9 14 18 16 12 18 := Z 18 9 9 (V (U p3715)) (V (U p3715))
lemma p3717 : Aug 9 14 16 34 27 37 0 := Z 0 16 18 (V (U p3707)) (V (U p3716))
lemma p3718 : Aug 14 16 16 61 65 0 0 := Y 0 27 34 (U p3695) (U p3717)
lemma p3719 : Aug 4 7 8 3 8 19 1 := Z 1 3 0 (V (U p1947)) (V p3329)
lemma p3720 : Aug 4 4 4 0 5 5 6 := Z 6 0 0 (U (V (U p1632))) (V (U p1632))
lemma p3721 : Aug 4 4 7 1 8 8 5 := Z 5 1 0 (V (U p1648)) p3720
lemma p3722 : Aug 4 4 7 1 1 8 9 := Z 9 1 0 (V (U p213)) p441
lemma p3723 : Aug 4 7 8 2 9 14 7 := Z 7 1 1 (V p3721) (V p3722)
lemma p3724 : Aug 7 8 8 5 33 6 8 := Y 6 3 2 (U p3719) (U p3723)
lemma p3725 : Aug 4 4 8 2 4 5 8 := Z 8 0 2 p1976 (U p1946)
lemma p3726 : Aug 4 8 8 4 10 3 15 := Y 3 2 2 p3725 (U p3388)
lemma p3727 : Aug 8 8 8 8 6 6 30 := X 6 4 4 p3726 p3726
lemma p3728 : Aug 8 8 15 13 12 14 25 := Z 25 5 8 (V (U p3724)) p3727
lemma p3729 : Aug 4 7 8 2 8 10 11 := Z 11 1 1 (V p2127) (V p2127)
lemma p3730 : Aug 4 7 8 2 8 18 4 := Z 4 1 1 (V p1977) (V p1977)
lemma p3731 : Aug 7 8 8 4 28 6 15 := Y 6 2 2 (U p3729) (U p3730)
lemma p3732 : Aug 4 4 8 0 6 8 9 := Z 9 0 0 p1351 p1351
lemma p3733 : Aug 4 8 8 2 13 6 15 := Y 6 0 2 p3732 (U p3386)
lemma p3734 : Aug 4 4 8 2 4 9 6 := Z 6 0 2 p505 p198
lemma p3735 : Aug 4 8 8 6 9 5 9 := Y 5 2 4 p3734 p353
lemma p3736 : Aug 8 8 8 8 7 11 24 := X 7 2 6 p3733 p3735
lemma p3737 : Aug 8 8 15 12 13 26 20 := Z 20 4 8 (V (U p3731)) p3736
lemma p3738 : Aug 8 15 16 25 40 45 0 := Z 0 13 12 (V (U p3728)) (V (U p3737))
lemma p3739 : Aug 4 7 8 4 14 4 9 := Z 9 2 2 (V p458) (V p458)
lemma p3740 : Aug 7 8 8 8 16 10 11 := Y 10 4 4 (U p3739) (U p3702)
lemma p3741 : Aug 4 8 8 4 16 7 8 := Y 7 2 2 p3370 p3370
lemma p3742 : Aug 8 8 8 8 12 14 16 := X 12 4 4 p3741 p3741
lemma p3743 : Aug 8 8 15 16 23 24 8 := Z 8 8 8 (U (V (U p3740))) p3742
lemma p3744 : Aug 4 7 8 6 7 10 3 := Z 3 3 3 (V (U p1966)) (V p1953)
lemma p3745 : Aug 7 8 8 12 20 1 6 := Y 1 6 6 (U p3744) (U p3744)
lemma p3746 : Aug 4 4 8 4 3 7 4 := Z 4 2 2 p198 p315
lemma p3747 : Aug 4 8 8 6 7 5 10 := Y 5 2 4 p3734 p3746
lemma p3748 : Aug 8 8 8 12 1 10 20 := X 1 6 6 p3747 p3747
lemma p3749 : Aug 8 8 15 24 2 16 8 := Z 8 12 12 (V (U p3745)) p3748
lemma p3750 : Aug 8 15 16 40 25 16 0 := Z 0 16 24 (V p3743) (V p3749)
lemma p3751 : Aug 15 16 16 65 61 0 0 := Y 0 25 40 (U p3738) (U p3750)
lemma p3752 : Aug 16 16 29 126 0 0 0 := Z 0 61 65 (V (U p3718)) (V (U p3751))
lemma p3753 : Aug 2 3 4 1 3 4 0 := Z 0 0 1 (V (U p329)) (V p97)
lemma p3754 : Aug 3 4 4 1 8 1 3 := Z 3 1 0 (V (U p3753)) (V (U p209))
lemma p3755 : Aug 4 4 7 3 2 6 6 := Z 6 1 2 (V (U p3754)) p845
lemma p3756 : Aug 4 7 8 4 11 15 1 := Z 1 1 3 (V (U p1977)) (V (U p3755))
lemma p3757 : Aug 4 7 8 4 11 8 7 := Z 7 2 2 (V p1647) (V p316)
lemma p3758 : Aug 7 8 8 8 23 7 8 := Y 7 4 4 (U p3756) (U p3757)
lemma p3759 : Aug 1 2 2 0 0 1 2 := matrix_leaf (by decide)
lemma p3760 : Aug 2 2 2 0 0 2 3 := X 0 0 0 p26 (V p3759)
lemma p3761 : Aug 2 2 4 1 1 2 2 := Z 2 1 0 (U p402) p3760
lemma p3762 : Aug 2 4 4 1 4 2 3 := Y 2 1 0 p3761 p296
lemma p3763 : Aug 4 4 4 2 3 3 6 := X 3 1 1 p3762 p116
lemma p3764 : Aug 4 4 8 3 6 7 5 := Z 5 2 1 p3763 p1989
lemma p3765 : Aug 4 8 8 5 13 5 10 := Y 5 3 2 p3764 p3373
lemma p3766 : Aug 4 8 8 4 14 4 12 := Y 4 2 2 (U p3386) (U p3386)
lemma p3767 : Aug 8 8 8 9 9 9 22 := X 9 5 4 p3765 p3766
lemma p3768 : Aug 8 8 15 17 16 17 14 := Z 14 8 9 (V (U p3758)) p3767
lemma p3769 : Aug 4 4 7 5 3 7 1 := Z 1 1 4 (V (U p518)) p2139
lemma p3770 : Aug 4 7 8 8 7 4 4 := Z 4 5 3 (V p3769) (V p2073)
lemma p3771 : Aug 7 8 8 9 21 6 8 := Y 6 8 1 (U p3770) (U p3351)
lemma p3772 : Aug 4 4 8 0 8 10 7 := Z 7 0 0 p3372 p3372
lemma p3773 : Aug 4 8 8 2 15 6 14 := Y 6 0 2 (U p3772) p3388
lemma p3774 : Aug 4 8 8 6 11 5 8 := Y 5 2 4 p3370 p3746
lemma p3775 : Aug 8 8 8 8 9 11 22 := X 9 2 6 p3773 p3774
lemma p3776 : Aug 8 8 15 17 17 17 13 := Z 13 9 8 (U (V (U p3771))) p3775
lemma p3777 : Aug 8 15 16 34 33 27 0 := Z 0 17 17 (V p3768) (V p3776)
lemma p3778 : Aug 2 4 5 0 13 1 2 := Z 2 0 0 (V (U p327)) (V p216)
lemma p3779 : Aug 2 2 5 0 0 0 4 := Z 4 0 0 p326 p490
lemma p3780 : Aug 2 5 5 0 5 0 8 := Y 0 0 0 p3779 p659
lemma p3781 : Aug 4 5 5 0 5 3 13 := X 5 0 0 p602 p3780
lemma p3782 : Aug 4 5 7 0 6 5 13 := Z 13 0 0 (V (U p3778)) p3781
lemma p3783 : Aug 5 7 8 2 13 21 4 := Z 4 0 2 (V (U p3782)) (V (U p2034))
lemma p3784 : Aug 7 8 9 9 28 7 6 := Z 6 7 2 (V (U p3353)) (V (U p3783))
lemma p3785 : Aug 4 5 8 3 6 7 7 := Z 7 2 1 (V p372) (V p1580)
lemma p3786 : Aug 4 5 8 2 7 6 9 := Z 9 1 1 (V p641) (V p1775)
lemma p3787 : Aug 5 8 8 5 13 4 16 := Y 4 3 2 (U p3785) (U p3786)
lemma p3788 : Aug 8 8 9 9 8 28 9 := Z 9 4 5 (V (U p3766)) (V (U p3787))
lemma p3789 : Aug 8 9 15 18 15 15 19 := Z 19 9 9 (V (U p3784)) (V p3788)
lemma p3790 : Aug 4 4 7 3 5 8 3 := Z 3 1 2 (V (U p1141)) p1965
lemma p3791 : Aug 4 7 8 5 13 9 3 := Z 3 3 2 (V (U p3790)) (V p2057)
lemma p3792 : Aug 5 7 8 2 16 20 3 := Z 3 1 1 (V (U p3478)) (V (U p3478))
lemma p3793 : Aug 7 8 9 7 29 6 11 := Z 11 5 2 (V (U p3791)) (V (U p3792))
lemma p3794 : Aug 4 8 8 4 12 5 12 := Y 5 2 2 p3386 p3386
lemma p3795 : Aug 4 5 8 2 9 6 8 := Z 8 1 1 (V p528) (V p1580)
lemma p3796 : Aug 5 8 8 4 12 7 16 := Y 7 2 2 (U p3795) (U p3795)
lemma p3797 : Aug 8 8 9 8 12 28 8 := Z 8 4 4 (V (U p3794)) (V (U p3796))
lemma p3798 : Aug 8 9 15 15 18 19 21 := Z 21 7 8 (V (U p3793)) (V p3797)
lemma p3799 : Aug 9 15 16 33 34 40 0 := Z 0 18 15 (V (U p3789)) (V (U p3798))
lemma p3800 : Aug 15 16 17 67 67 0 0 := Z 0 34 33 (V (U p3777)) (V (U p3799))
lemma p3801 : Aug 16 17 30 134 0 0 0 := Z 0 67 67 (V (U p3800)) (V (U p3800))
lemma p3802 : M 2 2 1 0 0 1 0 1 0 0 2 := R (by decide)
lemma p3803 : M 2 2 3 0 0 2 0 1 0 0 0 := K 0 0 0 p105 p3802
lemma p3804 : M 2 2 1 0 0 1 0 1 0 2 0 := R (by decide)
lemma p3805 : M 1 2 2 0 2 0 0 1 0 2 1 := P (by decide)
lemma p3806 : M 2 2 2 0 2 1 0 1 0 2 1 := I 2 0 0 p3805 (N 1 1 2 1 (V p2))
lemma p3807 : M 2 2 3 0 2 2 0 1 0 2 0 := K 0 0 0 p3804 p3806
lemma p3808 : M 2 4 3 0 2 2 0 1 0 0 0 := J 2 0 0 p3803 p3807
lemma p3809 : M 2 2 1 0 0 0 2 1 2 0 0 := R (by decide)
lemma p3810 : M 2 2 1 0 0 0 2 1 2 0 1 := R (by decide)
lemma p3811 : M 2 2 2 0 0 1 2 1 2 0 1 := K 2 0 0 p3810 (N 1 2 0 2 (V (U p2)))
lemma p3812 : M 2 2 3 0 0 1 2 1 2 0 0 := K 2 0 0 p3809 p3811
lemma p3813 : M 2 4 3 0 2 1 4 1 2 0 0 := J 1 0 0 p3812 (N 1 2 2 0 (U p59))
lemma p3814 : M 4 4 3 0 2 3 4 1 0 0 0 := I 2 0 0 p3808 p3813
lemma p3815 : M 1 4 2 0 4 0 0 1 0 0 3 := P (by decide)
lemma p3816 : M 2 4 2 0 4 1 0 1 0 0 3 := I 4 0 0 p3815 (N 1 1 0 3 (V p140))
lemma p3817 : M 4 4 2 0 4 1 4 1 0 0 3 := I 4 0 0 p3816 (N 1 2 0 3 (V p753))
lemma p3818 : M 4 4 5 0 6 4 4 1 0 0 0 := K 4 0 0 p3814 p3817
lemma p3819 : M 2 4 2 0 2 0 4 1 4 0 0 := J 0 0 0 p726 (N 1 4 2 0 (U p27))
lemma p3820 : M 2 4 5 0 6 1 4 1 4 0 0 := K 4 0 0 p3819 (N 1 4 0 2 (V p209))
lemma p3821 : M 6 4 5 0 6 5 8 1 0 0 0 := I 6 0 0 p3818 p3820
lemma p3822 : M 1 4 5 0 12 0 0 1 0 4 0 := P (by decide)
lemma p3823 : Aug 1 4 5 0 4 4 0 := matrix_leaf (by decide)
lemma p3825 : Aug 4 5 5 0 5 4 12 := Y 4 0 0 (U p3823) p479
lemma p3826 : M 6 4 5 0 12 5 4 1 0 4 0 := I 12 0 0 p3822 (N 1 1 4 0 (U (V p3825)))
lemma p3827 : M 6 8 5 0 18 5 12 1 0 0 0 := J 5 0 0 p3821 p3826
lemma p3828 : M 1 2 2 0 0 0 0 1 0 0 5 := P (by decide)
lemma p3829 : M 2 2 2 0 0 0 2 1 0 0 5 := I 0 0 0 p3828 (N 1 1 0 5 p26)
lemma p3830 : M 2 4 2 0 4 0 2 1 0 0 5 := J 0 0 0 p3829 (N 1 0 2 5 (U (V p326)))
lemma p3831 : M 2 2 1 0 0 0 2 1 0 0 7 := R (by decide)
lemma p3832 : M 2 2 3 0 0 0 2 1 0 0 7 := K 2 0 0 p3831 p751
lemma p3833 : M 2 4 3 0 6 0 2 1 0 0 7 := J 0 0 0 p3832 (N 1 0 2 7 (U p630))
lemma p3834 : M 2 4 5 0 10 0 2 1 0 0 5 := K 2 0 0 p3830 p3833
lemma p3835 : M 6 4 5 2 8 4 4 1 0 0 5 := I 8 0 2 p3834 (N 1 2 0 5 (U p372))
lemma p3836 : Aug 4 5 6 3 3 3 9 := Z 9 1 2 (V (U p740)) (V p977)
lemma p3837 : M 6 8 5 5 17 1 7 1 0 0 5 := J 1 2 3 p3835 (N 1 0 4 5 (U (V p3836)))
lemma p3838 : M 6 8 10 5 35 6 7 1 0 0 0 := K 7 0 5 p3827 p3837
lemma p3839 : M 1 2 2 0 2 0 0 1 6 0 0 := P (by decide)
lemma p3840 : M 1 2 2 0 2 0 0 1 7 0 0 := P (by decide)
lemma p3841 : M 2 2 2 0 2 0 0 1 6 0 0 := I 2 0 0 p3839 p3840
lemma p3842 : M 2 4 2 0 4 0 2 1 6 0 0 := J 0 0 0 p3841 (N 1 6 2 0 (U p27))
lemma p3843 : M 2 4 5 0 11 1 2 1 6 0 0 := K 2 0 0 p3842 (N 1 6 0 2 (V p216))
lemma p3844 : M 1 2 2 0 2 0 0 1 8 0 0 := P (by decide)
lemma p3845 : M 1 2 2 0 2 0 0 1 9 0 0 := P (by decide)
lemma p3846 : M 2 2 2 0 2 0 0 1 8 0 0 := I 2 0 0 p3844 p3845
lemma p3847 : M 2 4 2 0 4 0 2 1 8 0 0 := J 0 0 0 p3846 (N 1 8 2 0 (U p27))
lemma p3848 : M 1 2 2 0 2 0 0 1 10 0 0 := P (by decide)
lemma p3849 : M 1 2 2 0 2 0 0 1 11 0 0 := P (by decide)
lemma p3850 : M 2 2 2 0 2 0 0 1 10 0 0 := I 2 0 0 p3848 p3849
lemma p3851 : M 2 4 2 0 4 0 2 1 10 0 0 := J 0 0 0 p3850 (N 1 10 2 0 (U p27))
lemma p3852 : M 4 4 2 0 4 0 4 1 8 0 0 := I 4 0 0 p3847 p3851
lemma p3853 : M 4 4 5 0 11 2 4 1 8 0 0 := K 4 0 0 p3852 (N 1 8 0 2 (U (V (U p229))))
lemma p3854 : M 6 4 5 0 11 3 6 1 6 0 0 := I 11 0 0 p3843 p3853
lemma p3855 : M 6 8 5 0 19 3 18 1 6 0 0 := J 3 0 0 p3854 (N 1 6 4 0 (U (V p2642)))
lemma p3856 : Aug 1 4 5 1 12 0 0 := matrix_leaf (by decide)
lemma p3858 : Aug 5 6 6 3 9 1 14 := Y 1 1 2 (U p1237) (U p1843)
lemma p3859 : Aug 5 6 8 4 14 17 0 := Z 0 1 3 (V (U p1237)) (V p3858)
lemma p3860 : M 6 8 10 4 36 3 14 1 6 0 0 := K 14 0 4 p3855 (N 1 6 0 5 (V (U p3859)))
lemma p3861 : M 12 8 10 9 31 9 21 1 0 0 0 := I 31 5 4 p3838 p3860
lemma p3862 : M 1 2 2 0 0 0 0 1 0 8 0 := P (by decide)
lemma p3863 : M 2 2 2 0 0 0 2 1 0 8 0 := I 0 0 0 p3862 (N 1 1 8 0 p26)
lemma p3864 : M 2 2 4 1 0 1 1 1 0 8 0 := K 1 0 1 p3863 (N 1 0 8 2 p5)
lemma p3865 : M 1 2 2 0 0 0 0 1 0 10 0 := P (by decide)
lemma p3866 : M 2 2 2 0 0 2 0 1 0 10 0 := I 0 0 0 p3865 (N 1 1 10 0 (V p26))
lemma p3867 : M 2 2 4 0 4 2 0 1 0 10 0 := K 0 0 0 p3866 (N 1 0 10 2 (U (V p326)))
lemma p3868 : M 2 4 4 1 4 1 1 1 0 8 0 := J 1 1 0 p3864 p3867
lemma p3869 : M 6 4 4 1 4 5 8 1 0 8 0 := I 4 1 0 p3868 (N 1 2 8 0 (U p3372))
lemma p3870 : M 3 2 2 0 0 4 0 1 0 12 0 := I 0 0 0 p2653 (N 1 1 12 0 (V p326))
lemma p3871 : M 3 2 4 0 4 4 0 1 0 12 0 := K 0 0 0 p3870 (N 1 0 12 2 (U (V p490)))
lemma p3872 : M 1 2 2 0 0 0 0 1 0 14 0 := P (by decide)
lemma p3873 : M 3 2 2 0 0 4 0 1 0 14 0 := I 0 0 0 p3872 (N 1 1 14 0 (V p326))
lemma p3874 : M 3 2 4 0 4 4 0 1 0 14 0 := K 0 0 0 p3873 (N 1 0 14 2 (U (V p490)))
lemma p3875 : M 3 4 4 0 8 4 0 1 0 12 0 := J 4 0 0 p3871 p3874
lemma p3876 : M 6 4 4 0 8 6 4 1 0 12 0 := I 8 0 0 p3875 (N 1 3 12 0 p1558)
lemma p3877 : M 6 8 4 1 12 5 12 1 0 8 0 := J 5 1 0 p3869 p3876
lemma p3878 : Aug 2 6 6 1 3 4 5 := Y 4 0 1 p1104 p1248
lemma p3879 : Aug 2 2 6 0 3 9 0 := Z 0 0 0 (V (U p26)) p643
lemma p3880 : Aug 2 4 6 1 15 2 0 := Z 0 1 0 (V (U p242)) p477
lemma p3881 : Aug 2 6 6 1 24 0 2 := Z 2 0 1 (V (U p3879)) (V p3880)
lemma p3882 : Aug 1 2 5 0 2 4 0 := matrix_leaf (by decide)
lemma p3883 : Aug 2 5 5 1 15 1 1 := Y 1 0 1 (U p3882) p740
lemma p3884 : Aug 2 5 6 1 19 1 1 := Z 1 0 1 (V (U p3882)) p3883
lemma p3885 : Aug 2 6 6 1 24 1 1 := Y 1 0 1 (U p2483) p3884
lemma p3886 : Aug 4 6 6 2 23 1 3 := X 23 1 1 p3885 p3881
lemma p3887 : Aug 6 6 6 3 1 5 22 := Z 22 1 2 (V (U p3881)) (V (U p3886))
lemma p3888 : Aug 6 6 8 4 9 27 0 := Z 0 1 3 (V (U p3878)) (V (U p3887))
lemma p3889 : M 6 8 10 5 39 5 8 1 0 8 0 := K 8 1 4 p3877 (N 1 0 8 4 (V (U p3888)))
lemma p3890 : Aug 1 6 8 0 16 0 4 := matrix_leaf (by decide)
lemma p3891 : Aug 2 3 6 1 0 5 2 := Z 2 0 1 (V (U p66)) p687
lemma p3892 : Aug 3 6 6 0 10 1 12 := Y 1 0 0 (U p1316) (U p1316)
lemma p3893 : Aug 3 6 8 1 15 14 0 := Z 0 1 0 (V (U p3891)) (V p3892)
lemma p3894 : Aug 2 6 6 0 3 5 6 := Y 5 0 0 p1104 p1265
lemma p3895 : Aug 2 6 6 3 0 3 3 := Y 3 1 2 (U p2488) p1710
lemma p3896 : Aug 1 4 6 0 18 0 1 := matrix_leaf (by decide)
lemma p3897 : Aug 2 4 5 0 14 3 0 := Z 0 0 0 (V (U p211)) (V p212)
lemma p3898 : Aug 2 4 6 0 18 3 0 := Z 0 0 0 (V (U p211)) p3897
lemma p3899 : Aug 3 4 6 0 18 3 1 := X 18 0 0 p3896 p3898
lemma p3900 : Aug 4 4 6 0 3 18 2 := Y 18 0 0 (U p3896) (U p3899)
lemma p3901 : Aug 4 5 6 0 3 18 3 := Y 18 0 0 (U p3896) p3900
lemma p3902 : Aug 4 6 6 0 3 4 18 := Z 18 0 0 (V (U p3896)) (V p3901)
lemma p3903 : Aug 6 6 6 3 0 7 21 := X 0 3 0 p3895 p3902
lemma p3904 : Aug 6 6 8 3 13 26 0 := Z 0 0 3 (U (V (U p3894))) (V (U p3903))
lemma p3905 : Aug 6 8 9 4 40 0 12 := Z 12 1 3 (V (U p3893)) (V (U p3904))
lemma p3906 : Aug 6 8 10 4 40 4 12 := Z 12 0 4 (V (U p3890)) p3905
lemma p3907 : M 12 8 10 9 35 9 20 1 0 8 0 := I 35 5 4 p3889 (N 1 6 8 0 p3906)
lemma p3908 : M 12 16 10 18 66 0 41 1 0 0 0 := J 0 9 9 p3861 p3907
lemma p3909 : M 1 4 2 0 4 0 0 1 0 0 10 := P (by decide)
lemma p3910 : M 3 4 2 1 3 1 0 1 0 0 10 := I 3 0 1 p3909 (N 1 1 0 10 (V (U p242)))
lemma p3911 : M 1 2 3 0 0 0 0 1 0 0 12 := P (by decide)
lemma p3912 : M 3 2 3 0 0 6 0 1 0 0 12 := I 0 0 0 p3911 (N 1 1 0 12 p630)
lemma p3913 : M 3 4 3 0 1 6 1 1 0 0 12 := J 6 0 0 p3912 (N 1 0 2 12 (U p222))
lemma p3914 : M 3 4 5 1 4 7 0 1 0 0 10 := K 0 1 0 p3910 p3913
lemma p3916 : M 6 4 5 2 3 9 6 1 0 0 10 := I 3 1 1 p3914 (N 1 3 0 10 p443)
lemma p3917 : Aug 4 5 6 4 7 2 5 := Z 5 2 2 (V (U p1111)) (V p1666)
lemma p3918 : M 6 8 5 6 8 5 8 1 0 0 10 := J 5 2 4 p3916 (N 1 0 4 10 (U (V p3917)))
lemma p3919 : M 2 4 2 0 4 0 2 1 0 0 15 := J 0 0 0 p2686 (N 1 0 2 15 (U (V p326)))
lemma p3920 : M 2 2 1 0 0 0 2 1 0 0 17 := R (by decide)
lemma p3921 : M 2 2 3 0 0 0 2 1 0 0 17 := K 2 0 0 p3920 p2691
lemma p3922 : M 2 4 3 0 6 0 2 1 0 0 17 := J 0 0 0 p3921 (N 1 0 2 17 (U p630))
lemma p3923 : M 2 4 5 0 10 0 2 1 0 0 15 := K 2 0 0 p3919 p3922
lemma p3924 : M 6 4 5 2 8 4 4 1 0 0 15 := I 8 0 2 p3923 (N 1 2 0 15 (U p372))
lemma p3926 : M 6 8 5 4 16 2 10 1 0 0 15 := J 2 2 2 p3924 (N 1 0 4 15 (U (V p2954)))
lemma p3927 : M 6 8 10 10 24 7 4 1 0 0 10 := K 4 6 4 p3918 p3926
lemma p3928 : Aug 1 6 8 0 18 5 0 := matrix_leaf (by decide)
lemma p3929 : Aug 2 6 6 2 6 2 4 := Y 2 1 1 p2268 p1101
lemma p3930 : Aug 2 6 7 2 9 2 4 := Z 4 0 2 (V (U p2277)) p3929
lemma p3931 : Aug 2 6 8 2 12 2 4 := Z 4 0 2 (V (U p2277)) p3930
lemma p3932 : Aug 1 6 6 0 12 0 4 := matrix_leaf (by decide)
lemma p3935 : Aug 5 5 6 6 2 4 6 := Z 6 2 4 (V (U p644)) (V (U p552))
lemma p3936 : Aug 5 6 6 6 6 4 6 := Y 4 0 6 (U p2345) p3935
lemma p3937 : Aug 6 6 6 6 6 6 8 := X 6 0 6 p3932 (V p3936)
lemma p3938 : Aug 6 6 7 6 8 10 6 := Z 6 0 6 (V (U p3932)) (U (V p3937))
lemma p3939 : Aug 6 6 8 6 8 14 6 := Z 6 0 6 (V (U p3932)) p3938
lemma p3940 : Aug 6 8 8 8 16 6 10 := Y 6 2 6 (U p3931) (U p3939)
lemma p3941 : Aug 6 8 9 8 21 6 10 := Z 10 0 8 (V (U p3928)) p3940
lemma p3942 : Aug 6 8 10 8 26 6 10 := Z 10 0 8 (V (U p3928)) p3941
lemma p3943 : M 12 8 10 18 16 13 14 1 0 0 10 := I 16 10 8 p3927 (N 1 6 0 10 p3942)
lemma p3944 : Aug 2 2 7 0 3 11 0 := Z 0 0 0 (V (U p26)) p3879
lemma p3945 : Aug 2 2 8 0 3 13 0 := Z 0 0 0 (V (U p26)) p3944
lemma p3946 : Aug 2 8 10 2 37 5 1 := Z 1 0 2 (V (U p3945)) (V p2486)
lemma p3947 : Aug 1 8 10 0 24 7 0 := matrix_leaf (by decide)
lemma p3948 : Aug 1 2 8 0 2 7 0 := matrix_leaf (by decide)
lemma p3949 : Aug 1 2 7 0 2 6 0 := matrix_leaf (by decide)
lemma p3950 : Aug 2 6 6 2 12 0 4 := Y 0 1 1 (U p1247) p3261
lemma p3951 : Aug 2 6 7 2 15 0 4 := Z 4 0 2 (V (U p2277)) p3950
lemma p3952 : Aug 2 7 7 2 21 0 4 := Y 0 0 2 (U p3949) p3951
lemma p3953 : Aug 2 7 8 2 25 0 4 := Z 4 0 2 (V (U p2487)) p3952
lemma p3954 : Aug 2 8 8 2 32 0 4 := Y 0 0 2 (U p3948) p3953
lemma p3955 : Aug 2 8 9 2 37 0 4 := Z 4 0 2 (V (U p2460)) p3954
lemma p3956 : Aug 1 7 8 0 8 0 6 := matrix_leaf (by decide)
lemma p3957 : Aug 3 5 5 1 13 2 3 := Y 2 0 1 (U p2145) p362
lemma p3958 : Aug 3 5 6 1 17 3 2 := Z 2 0 1 (V (U p2145)) (V p3957)
lemma p3959 : Aug 3 5 7 1 21 3 2 := Z 2 0 1 (V (U p2145)) p3958
lemma p3960 : Aug 3 7 7 2 25 2 4 := Y 2 1 1 (U p3263) p3959
lemma p3961 : Aug 7 7 8 3 5 15 24 := Z 24 2 1 (V (U p3960)) (V (U p3427))
lemma p3962 : Aug 7 8 8 3 15 5 30 := Y 5 0 3 (U p3956) (U p3961)
lemma p3963 : Aug 8 8 9 9 6 30 9 := Z 9 6 3 (U (V (U p2479))) (V (U p3962))
lemma p3964 : Aug 8 9 10 11 6 13 28 := Z 28 2 9 (V (U p3955)) (V p3963)
lemma p3965 : Aug 8 10 10 11 13 13 28 := Y 13 0 11 (U p3947) p3964
lemma p3966 : Aug 8 10 12 13 18 14 26 := Z 26 2 11 (V (U p3946)) p3965
lemma p3967 : M 12 16 10 31 42 0 28 1 0 0 10 := J 0 18 13 p3943 (N 1 0 8 10 (U (V p3966)))
lemma p3968 : M 12 16 20 49 108 0 10 1 0 0 0 := K 10 18 31 p3908 p3967
lemma p3969 : M 3 2 1 0 0 0 3 1 12 0 0 := R (by decide)
lemma p3970 : M 3 2 1 0 0 0 3 1 12 0 1 := R (by decide)
lemma p3971 : M 3 2 2 0 0 0 3 1 12 0 0 := K 3 0 0 p3969 p3970
lemma p3972 : M 3 4 2 0 2 0 6 1 12 0 0 := J 0 0 0 p3971 (N 1 12 2 0 (U (V p28)))
lemma p3973 : M 3 4 5 0 8 0 6 1 12 0 0 := K 6 0 0 p3972 (N 1 12 0 2 (V p233))
lemma p3974 : M 2 2 1 0 0 0 2 1 15 0 0 := R (by decide)
lemma p3975 : M 2 2 1 0 0 0 2 1 15 0 1 := R (by decide)
lemma p3976 : M 2 2 2 0 0 0 2 1 15 0 0 := K 2 0 0 p3974 p3975
lemma p3977 : M 2 4 2 0 2 0 4 1 15 0 0 := J 0 0 0 p3976 (N 1 15 2 0 (U p27))
lemma p3978 : M 2 1 2 0 0 2 0 1 17 0 0 := Q (by decide)
lemma p3979 : M 2 1 2 0 0 2 0 1 17 1 0 := Q (by decide)
lemma p3980 : M 2 2 2 0 0 2 0 1 17 0 0 := J 2 0 0 p3978 p3979
lemma p3981 : M 2 4 2 0 2 2 0 1 17 0 0 := J 2 0 0 p3980 (N 1 17 2 0 (V (U p27)))
lemma p3982 : M 4 4 2 0 2 2 4 1 15 0 0 := I 2 0 0 p3977 p3981
lemma p3983 : M 4 4 5 2 6 4 2 1 15 0 0 := K 2 0 2 p3982 (N 1 15 0 2 (U (V (U p136))))
lemma p3984 : M 7 4 5 2 6 4 8 1 12 0 0 := I 6 0 2 p3973 p3983
lemma p3985 : Aug 4 4 5 3 0 8 3 := Z 3 0 3 (V (U p842)) (V (U p235))
lemma p3986 : Aug 4 5 7 3 3 6 8 := Z 8 0 3 (V (U p3477)) (V p3985)
lemma p3987 : M 7 8 5 5 14 1 14 1 12 0 0 := J 1 2 3 p3984 (N 1 12 4 0 (U (V p3986)))
lemma p3988 : Aug 2 5 5 0 15 2 2 := Y 2 0 0 (U p3882) p1774
lemma p3989 : Aug 3 5 5 0 15 2 4 := X 15 0 0 p813 p3988
lemma p3990 : Aug 3 5 8 0 23 7 2 := Z 2 0 0 (V (U p1238)) (V p3989)
lemma p3991 : Aug 1 4 8 0 12 5 0 := matrix_leaf (by decide)
lemma p3992 : Aug 4 4 8 0 12 18 1 := Z 1 0 0 (V (U p843)) (V (U p843))
lemma p3993 : Aug 4 5 8 0 23 12 1 := Y 12 0 0 (U p3991) (U p3992)
lemma p3994 : Aug 5 7 8 0 19 23 3 := Y 23 0 0 (U p3990) (U p3993)
lemma p3995 : M 7 8 10 5 37 4 14 1 12 0 0 := K 14 5 0 p3987 (N 1 12 0 5 (V (U p3994)))
lemma p3996 : M 3 2 1 0 0 0 3 1 19 0 0 := R (by decide)
lemma p3997 : M 3 2 1 0 0 0 3 1 19 0 1 := R (by decide)
lemma p3998 : M 3 2 2 0 0 0 3 1 19 0 0 := K 3 0 0 p3996 p3997
lemma p3999 : M 3 4 2 0 4 0 3 1 19 0 0 := J 0 0 0 p3998 (N 1 19 2 0 (U (V p490)))
lemma p4000 : M 3 4 5 1 10 1 2 1 19 0 0 := K 2 0 1 p3999 (N 1 19 0 2 (V (U p94)))
lemma p4001 : M 1 2 2 0 2 0 0 1 22 0 0 := P (by decide)
lemma p4002 : M 1 2 2 0 2 0 0 1 23 0 0 := P (by decide)
lemma p4003 : M 2 2 2 0 2 0 0 1 22 0 0 := I 2 0 0 p4001 p4002
lemma p4004 : M 2 4 2 0 4 0 2 1 22 0 0 := J 0 0 0 p4003 (N 1 22 2 0 (U p27))
lemma p4005 : M 1 2 2 0 2 0 0 1 24 0 0 := P (by decide)
lemma p4006 : M 1 2 2 0 2 0 0 1 25 0 0 := P (by decide)
lemma p4007 : M 2 2 2 0 2 0 0 1 24 0 0 := I 2 0 0 p4005 p4006
lemma p4008 : M 2 4 2 0 4 0 2 1 24 0 0 := J 0 0 0 p4007 (N 1 24 2 0 (U p27))
lemma p4009 : M 4 4 2 0 4 0 4 1 22 0 0 := I 4 0 0 p4004 p4008
lemma p4010 : M 4 4 5 0 11 2 4 1 22 0 0 := K 4 0 0 p4009 (N 1 22 0 2 (U (V (U p229))))
lemma p4011 : M 7 4 5 1 10 3 6 1 19 0 0 := I 10 1 0 p4000 p4010
lemma p4012 : M 7 8 5 2 17 2 19 1 19 0 0 := J 2 1 1 p4011 (N 1 19 4 0 (U (V p3426)))
lemma p4013 : Aug 3 5 6 0 18 6 1 := Z 1 0 0 (V (U p1803)) (V (U p1803))
lemma p4014 : Aug 3 5 8 1 22 8 0 := Z 0 1 0 (V (U p687)) p4013
lemma p4015 : Aug 5 7 8 1 20 22 1 := Y 22 1 0 (U p4014) (U p3993)
lemma p4016 : M 7 8 10 3 39 3 18 1 19 0 0 := K 18 2 1 p4012 (N 1 19 0 5 (V (U p4015)))
lemma p4017 : M 14 8 10 8 34 7 32 1 12 0 0 := I 34 5 3 p3995 p4016
lemma p4018 : Aug 2 2 8 0 5 7 1 := Z 1 0 0 (V p7) p2482
lemma p4019 : Aug 1 2 8 0 4 6 0 := matrix_leaf (by decide)
lemma p4020 : Aug 2 2 7 0 5 9 0 := Z 0 0 0 (V (U p26)) p2439
lemma p4021 : Aug 2 5 6 1 5 3 4 := Z 4 0 1 (V (U p2320)) p576
lemma p4022 : Aug 2 6 6 1 9 3 4 := Y 3 0 1 (U p2339) p4021
lemma p4023 : Aug 2 6 7 1 13 4 3 := Z 3 0 1 (V (U p2339)) (V p4022)
lemma p4024 : Aug 2 7 8 1 22 3 4 := Z 4 0 1 (V (U p4020)) (V p4023)
lemma p4025 : Aug 2 8 8 1 28 3 4 := Y 3 0 1 (U p4019) p4024
lemma p4026 : Aug 2 8 10 1 35 4 4 := Z 4 0 1 (V (U p4018)) p4025
lemma p4027 : Aug 2 2 8 0 1 7 2 := Z 2 0 0 (V (U p2)) p2332
lemma p4028 : Aug 2 6 7 0 18 1 6 := Z 6 0 0 (V (U p2277)) p1213
lemma p4029 : Aug 2 6 8 0 21 1 6 := Z 6 0 0 (V (U p2277)) p4028
lemma p4030 : Aug 2 8 9 0 32 1 8 := Z 8 0 0 (V (U p2276)) p2765
lemma p4031 : Aug 2 8 10 0 36 1 8 := Z 8 0 0 (V (U p2276)) p4030
lemma p4032 : Aug 2 8 8 2 28 0 5 := Y 0 0 2 (U p3948) p2335
lemma p4033 : Aug 2 6 7 1 3 5 5 := Z 5 0 1 (V (U p2179)) p3878
lemma p4034 : Aug 2 6 8 1 3 6 5 := Z 5 0 1 (V (U p2179)) p4033
lemma p4035 : Aug 2 8 8 2 4 5 6 := Y 5 1 1 p2175 p4034
lemma p4036 : Aug 2 4 5 1 9 2 1 := Z 1 0 1 (V (U p215)) (V p357)
lemma p4037 : Aug 2 4 6 1 12 2 1 := Z 1 0 1 (V (U p215)) p4036
lemma p4038 : Aug 2 6 6 2 15 1 2 := Y 1 1 1 (U p2268) p4037
lemma p4039 : Aug 6 6 8 2 3 19 15 := Z 15 2 0 (V (U p4038)) p2734
lemma p4040 : Aug 6 8 8 2 4 19 21 := Y 19 0 2 (U p4029) p4039
lemma p4041 : Aug 8 8 8 4 2 25 26 := X 2 2 2 (V p4035) p4040
lemma p4042 : Aug 8 8 10 6 2 30 24 := Z 24 2 4 (V (U p4032)) p4041
lemma p4043 : Aug 8 10 10 6 3 30 32 := Y 30 0 6 (U p4031) p4042
lemma p4044 : Aug 8 10 12 6 4 40 30 := Z 30 0 6 (V (U p4031)) (V p4043)
lemma p4045 : Aug 8 10 14 7 8 44 29 := Z 29 1 6 (V (U p4026)) p4044
lemma p4046 : M 14 16 10 15 63 0 76 1 12 0 0 := J 0 8 7 p4017 (N 1 12 8 0 (U (V p4045)))
lemma p4047 : Aug 2 2 7 0 2 5 2 := Z 2 0 0 (V (U p2)) p2278
lemma p4048 : Aug 2 2 8 0 2 6 2 := Z 2 0 0 (V (U p2)) p4047
lemma p4049 : Aug 2 2 9 0 2 7 2 := Z 2 0 0 (V (U p2)) p4048
lemma p4050 : Aug 2 2 10 0 2 8 2 := Z 2 0 0 (V (U p2)) p4049
lemma p4051 : Aug 1 2 8 0 8 0 1 := matrix_leaf (by decide)
lemma p4052 : Aug 2 6 7 1 6 4 5 := Z 5 0 1 (V (U p2179)) p1504
lemma p4053 : Aug 2 6 8 1 6 5 5 := Z 5 0 1 (V (U p2179)) p4052
lemma p4054 : Aug 2 8 8 2 8 4 6 := Y 4 1 1 p2383 p4053
lemma p4055 : Aug 2 8 9 2 8 5 6 := Z 6 0 2 (V (U p4051)) p4054
lemma p4056 : Aug 2 8 10 2 8 6 6 := Z 6 0 2 (V (U p4051)) p4055
lemma p4057 : Aug 2 10 10 2 10 6 8 := Y 6 0 2 p4050 p4056
lemma p4058 : Aug 2 10 12 2 12 10 6 := Z 6 0 2 (V p4050) (V p4057)
lemma p4059 : Aug 2 10 14 2 14 12 6 := Z 6 0 2 (V p4050) p4058
lemma p4060 : Aug 1 2 10 0 4 8 0 := matrix_leaf (by decide)
lemma p4061 : Aug 2 2 9 0 7 11 0 := Z 0 0 0 (V (U p26)) p2441
lemma p4062 : Aug 2 8 8 2 20 2 5 := Y 2 0 2 (U p4019) p2325
lemma p4063 : Aug 2 8 9 2 26 5 2 := Z 2 0 2 (V (U p4019)) (V p4062)
lemma p4064 : Aug 2 9 10 2 37 2 5 := Z 5 0 2 (V (U p4061)) (V p4063)
lemma p4065 : Aug 2 10 10 2 45 2 5 := Y 2 0 2 (U p4060) p4064
lemma p4066 : Aug 2 10 11 2 53 5 2 := Z 2 0 2 (V (U p4060)) (V p4065)
lemma p4067 : Aug 2 10 12 2 61 5 2 := Z 2 0 2 (V (U p4060)) p4066
lemma p4068 : Aug 1 10 12 0 12 0 9 := matrix_leaf (by decide)
lemma p4069 : Aug 1 2 10 0 2 9 0 := matrix_leaf (by decide)
lemma p4070 : Aug 2 2 9 0 1 8 2 := Z 2 0 0 (V (U p2)) p4027
lemma p4071 : Aug 1 2 6 0 0 6 0 := matrix_leaf (by decide)
lemma p4072 : Aug 2 5 6 0 9 0 7 := Z 7 0 0 (V p643) (V p627)
lemma p4074 : Aug 2 7 9 0 28 1 7 := Z 7 0 0 (V (U p2318)) p1753
lemma p4075 : Aug 2 9 9 0 36 1 9 := Y 1 0 0 (U p4070) p4074
lemma p4076 : Aug 2 9 10 0 36 2 9 := Z 9 0 0 (V (U p2313)) p4075
lemma p4077 : Aug 2 10 10 0 45 2 9 := Y 2 0 0 (U p4069) p4076
lemma p4078 : Aug 2 10 11 0 54 9 2 := Z 2 0 0 (V (U p4069)) (V p4077)
lemma p4079 : Aug 1 10 10 0 10 0 9 := matrix_leaf (by decide)
lemma p4080 : Aug 2 7 9 1 28 0 6 := Z 6 1 0 (V (U p2331)) p1753
lemma p4081 : Aug 2 9 9 1 36 0 8 := Y 0 0 1 (U p4070) p4080
lemma p4082 : Aug 2 9 10 2 36 0 7 := Z 7 1 1 (V (U p2446)) p4081
lemma p4083 : Aug 1 2 8 0 0 8 0 := matrix_leaf (by decide)
lemma p4084 : Aug 1 2 6 0 0 0 2 := matrix_leaf (by decide)
lemma p4085 : Aug 2 6 6 0 9 0 9 := Y 0 0 0 (U p4084) p4072
lemma p4088 : Aug 2 8 9 0 36 9 0 := Z 0 0 0 (V (U p4083)) (V p2763)
lemma p4089 : Aug 1 8 8 0 8 0 7 := matrix_leaf (by decide)
lemma p4090 : Aug 1 2 7 0 4 5 0 := matrix_leaf (by decide)
lemma p4091 : Aug 2 4 6 2 6 1 2 := Z 2 0 2 (V (U p2279)) p2341
lemma p4092 : Aug 2 6 6 3 9 0 3 := Y 0 1 2 (U p2268) p4091
lemma p4093 : Aug 2 6 7 4 9 0 2 := Z 2 1 3 (V (U p2488)) p4092
lemma p4094 : Aug 2 7 7 4 14 0 2 := Y 0 0 4 (U p4090) p4093
lemma p4095 : Aug 2 7 8 4 18 0 2 := Z 2 0 4 (V (U p2487)) p4094
lemma p4096 : Aug 3 5 6 3 10 0 4 := Y 0 0 3 (U p1503) (U p1929)
lemma p4097 : Aug 3 6 6 3 15 0 4 := Y 0 0 3 (U p3219) p4096
lemma p4098 : Aug 3 6 7 3 20 4 0 := Z 0 0 3 (V (U p3219)) (V p4097)
lemma p4099 : Aug 6 7 8 4 18 0 19 := Z 19 3 1 (V (U p4098)) (V (U p2993))
lemma p4100 : Aug 7 8 8 8 0 14 21 := Y 14 4 4 (U p4095) (U p4099)
lemma p4101 : Aug 8 8 8 8 0 21 21 := X 0 0 8 p4089 (V p4100)
lemma p4102 : Aug 8 8 9 8 21 28 0 := Z 0 0 8 (V (U p4089)) (V (U p4101))
lemma p4103 : Aug 8 9 10 8 30 0 28 := Z 28 0 8 (V (U p4088)) (V p4102)
lemma p4104 : Aug 9 10 10 10 0 28 35 := Y 28 2 8 (U p4082) (U p4103)
lemma p4105 : Aug 10 10 10 10 0 35 37 := X 0 0 10 p4079 (V p4104)
lemma p4106 : Aug 10 10 11 10 37 44 0 := Z 0 0 10 (V (U p4079)) (U (V (U p4105)))
lemma p4107 : Aug 10 11 12 10 46 2 44 := Z 44 0 10 (V (U p4078)) (V p4106)
lemma p4108 : Aug 10 12 12 10 46 2 53 := Y 2 0 10 (U p4068) p4107
lemma p4109 : Aug 10 12 14 12 51 4 51 := Z 51 2 10 (V (U p4067)) p4108
lemma p4110 : Aug 10 14 14 14 63 2 57 := Y 2 2 12 (U p4059) p4109
lemma p4111 : Aug 10 14 16 16 75 63 0 := Z 0 2 14 (V (U p4059)) (V p4110)
lemma p4112 : M 14 16 20 31 126 0 60 1 12 0 0 := K 60 15 16 p4046 (N 1 12 0 10 (V (U p4111)))
lemma p4113 : M 26 16 20 80 77 0 70 1 0 0 0 := I 77 49 31 p3968 p4112
lemma p4114 : M 1 2 4 0 2 2 0 1 26 0 0 := P (by decide)
lemma p4115 : M 2 2 1 0 0 0 2 1 27 0 0 := R (by decide)
lemma p4116 : M 2 2 1 0 0 0 2 1 27 0 1 := R (by decide)
lemma p4117 : M 2 2 2 0 0 0 2 1 27 0 0 := K 2 0 0 p4115 p4116
lemma p4118 : M 2 2 4 0 2 0 2 1 27 0 0 := K 2 0 0 p4117 (N 1 27 0 2 (U p27))
lemma p4119 : M 3 2 4 0 2 2 2 1 26 0 0 := I 2 0 0 p4114 p4118
lemma p4120 : M 3 4 4 0 6 2 4 1 26 0 0 := J 2 0 0 p4119 (N 1 26 2 0 (U p237))
lemma p4121 : M 3 2 1 0 0 0 3 1 29 0 0 := R (by decide)
lemma p4122 : M 3 2 1 0 0 0 3 1 29 0 1 := R (by decide)
lemma p4123 : M 3 2 2 0 0 0 3 1 29 0 0 := K 3 0 0 p4121 p4122
lemma p4124 : M 3 2 4 2 0 0 1 1 29 0 0 := K 1 0 2 p4123 (N 1 29 0 2 (U (V p31)))
lemma p4125 : M 3 4 4 2 4 0 3 1 29 0 0 := J 0 2 0 p4124 (N 1 29 2 0 (U p237))
lemma p4126 : M 6 4 4 2 4 2 7 1 26 0 0 := I 4 0 2 p4120 p4125
lemma p4127 : M 6 8 4 3 10 1 16 1 26 0 0 := J 1 2 1 p4126 (N 1 26 4 0 (U (V p1532)))
lemma p4128 : Aug 2 6 6 1 6 4 4 := Y 4 0 1 p2482 p1248
lemma p4129 : Aug 4 6 6 2 5 7 9 := Y 7 1 1 (U p3261) p3647
lemma p4130 : Aug 6 6 6 3 4 11 13 := X 4 1 2 p4128 p4129
lemma p4131 : Aug 6 6 8 4 15 17 3 := Z 3 1 3 (V (U p4128)) (V (U p4130))
lemma p4132 : M 6 8 10 7 27 4 12 1 26 0 0 := K 12 3 4 p4127 (N 1 26 0 4 (V (U p4131)))
lemma p4133 : M 1 3 2 0 2 0 1 1 32 0 0 := P (by decide)
lemma p4134 : M 2 1 2 0 1 0 0 1 33 0 0 := Q (by decide)
lemma p4135 : M 1 2 2 0 1 0 1 1 33 1 0 := P (by decide)
lemma p4136 : M 1 2 2 0 1 0 1 1 34 1 0 := P (by decide)
lemma p4137 : M 2 2 2 0 1 0 2 1 33 1 0 := I 1 0 0 p4135 p4136
lemma p4138 : M 2 3 2 0 2 0 2 1 33 0 0 := J 0 0 0 p4134 p4137
lemma p4139 : M 3 3 2 0 2 0 3 1 32 0 0 := I 2 0 0 p4133 p4138
lemma p4140 : M 3 3 5 0 7 1 3 1 32 0 0 := K 3 0 0 p4139 (N 1 32 0 2 (U (V p87)))
lemma p4141 : M 3 3 5 0 7 1 3 1 35 0 0 := K 3 0 0 p2882 (N 1 35 0 2 (U (V p87)))
lemma p4142 : M 6 3 5 0 7 2 6 1 32 0 0 := I 7 0 0 p4140 p4141
lemma p4144 : M 6 8 5 0 17 2 22 1 32 0 0 := J 2 0 0 p4142 (N 1 32 3 0 (U (V p2702)))
lemma p4145 : Aug 5 6 8 2 20 15 2 := Z 2 1 1 (V (U p1237)) (V p1822)
lemma p4146 : M 6 8 10 2 32 4 20 1 32 0 0 := K 20 0 2 p4144 (N 1 32 0 5 (V (U p4145)))
lemma p4147 : M 12 8 10 9 25 8 32 1 26 0 0 := I 25 7 2 p4132 p4146
lemma p4148 : Aug 1 8 10 0 40 0 4 := matrix_leaf (by decide)
lemma p4149 : Aug 2 6 7 2 3 4 4 := Z 4 0 2 (V (U p2179)) p1249
lemma p4150 : Aug 2 7 7 2 7 4 4 := Y 4 0 2 (U p2487) p4149
lemma p4151 : Aug 2 7 8 2 11 4 4 := Z 4 0 2 (V (U p2487)) p4150
lemma p4152 : Aug 2 8 8 2 16 4 4 := Y 4 0 2 (U p2460) p4151
lemma p4153 : Aug 2 8 9 2 21 4 4 := Z 4 0 2 (V (U p2460)) p4152
lemma p4154 : Aug 2 8 10 2 26 4 4 := Z 4 0 2 (V (U p2460)) p4153
lemma p4155 : Aug 2 5 6 1 16 1 2 := Z 2 0 1 (V (U p643)) (V p4036)
lemma p4156 : Aug 2 6 6 1 21 1 2 := Y 1 0 1 (U p2483) p4155
lemma p4157 : Aug 2 6 8 1 27 2 2 := Z 2 0 1 (V (U p2495)) p4156
lemma p4158 : Aug 2 8 8 2 32 1 3 := Y 1 1 1 (U p2383) p4157
lemma p4163 : Aug 7 8 8 4 4 19 23 := Y 19 1 3 (U p4024) (U p3499)
lemma p4164 : Aug 8 8 8 4 4 19 30 := X 4 0 4 p4089 p4163
lemma p4165 : Aug 8 8 10 6 5 22 28 := Z 28 2 4 (V (U p4158)) p4164
lemma p4166 : Aug 8 10 10 8 9 20 32 := Y 20 2 6 (U p4154) p4165
lemma p4167 : Aug 8 10 11 8 9 24 32 := Z 32 0 8 (V (U p4148)) p4166
lemma p4168 : Aug 8 10 12 8 9 28 32 := Z 32 0 8 (V (U p4148)) p4167
lemma p4169 : M 12 16 10 17 57 0 60 1 26 0 0 := J 0 9 8 p4147 (N 1 26 8 0 (U (V p4168)))
lemma p4170 : Aug 1 2 10 0 10 0 1 := matrix_leaf (by decide)
lemma p4171 : Aug 2 8 8 1 8 5 7 := Y 5 0 1 p4048 p4053
lemma p4172 : Aug 2 8 9 1 8 6 7 := Z 7 0 1 (V (U p4051)) p4171
lemma p4173 : Aug 2 8 10 1 8 7 7 := Z 7 0 1 (V (U p4051)) p4172
lemma p4174 : Aug 2 10 10 1 10 7 9 := Y 7 0 1 p4050 p4173
lemma p4175 : Aug 2 10 11 1 10 8 9 := Z 9 0 1 (V (U p4170)) p4174
lemma p4176 : Aug 2 10 12 1 10 9 9 := Z 9 0 1 (V (U p4170)) p4175
lemma p4177 : Aug 1 2 9 0 6 6 0 := matrix_leaf (by decide)
lemma p4178 : Aug 1 2 9 0 4 7 0 := matrix_leaf (by decide)
lemma p4179 : Aug 2 4 6 2 4 2 2 := Z 2 0 2 (V (U p2279)) p473
lemma p4180 : Aug 2 6 6 3 6 1 3 := Y 1 1 2 p2268 p4179
lemma p4181 : Aug 2 6 7 3 9 1 3 := Z 3 0 3 (V (U p2277)) p4180
lemma p4182 : Aug 2 7 7 3 14 1 3 := Y 1 0 3 (U p4090) p4181
lemma p4183 : Aug 2 7 8 3 18 1 3 := Z 3 0 3 (V (U p2487)) p4182
lemma p4184 : Aug 2 8 8 3 24 1 3 := Y 1 0 3 (U p4019) p4183
lemma p4185 : Aug 2 8 9 3 29 1 3 := Z 3 0 3 (V (U p2460)) p4184
lemma p4186 : Aug 2 9 9 3 36 1 3 := Y 1 0 3 (U p4178) p4185
lemma p4187 : Aug 2 9 10 3 42 1 3 := Z 3 0 3 (V (U p4177)) p4186
lemma p4188 : Aug 2 10 10 3 50 1 3 := Y 1 0 3 (U p4060) p4187
lemma p4189 : Aug 2 2 10 0 1 9 2 := Z 2 0 0 (V (U p2)) p4070
lemma p4190 : Aug 2 8 9 2 4 6 6 := Z 6 0 2 (V (U p4051)) p4035
lemma p4191 : Aug 2 8 10 2 4 7 6 := Z 6 0 2 (V (U p4051)) p4190
lemma p4192 : Aug 2 10 10 2 5 7 8 := Y 7 0 2 p4189 p4191
lemma p4193 : Aug 2 6 6 0 12 2 6 := Y 2 0 0 (U p2278) p1250
lemma p4194 : Aug 2 6 7 0 15 2 6 := Z 6 0 0 (V (U p2277)) p4193
lemma p4195 : Aug 2 6 8 0 18 2 6 := Z 6 0 0 (V (U p2277)) p4194
lemma p4196 : Aug 2 8 8 0 24 2 8 := Y 2 0 0 (U p4048) p4195
lemma p4197 : Aug 2 8 9 0 28 2 8 := Z 8 0 0 (V (U p2276)) p4196
lemma p4198 : Aug 2 8 10 0 32 2 8 := Z 8 0 0 (V (U p2276)) p4197
lemma p4199 : Aug 2 6 6 2 18 1 1 := Y 1 0 2 (U p3879) p2498
lemma p4200 : Aug 2 6 8 2 27 1 1 := Z 1 0 2 (V (U p3879)) p4199
lemma p4201 : Aug 2 8 8 3 32 0 2 := Y 0 1 2 (U p2383) p4200
lemma p4202 : Aug 4 4 7 0 1 13 8 := Z 8 0 0 (V (U p312)) p2669
lemma p4203 : Aug 4 4 8 0 1 15 8 := Z 8 0 0 (V (U p312)) p4202
lemma p4204 : Aug 4 8 8 0 2 15 16 := Y 15 0 0 p4203 p4203
lemma p4205 : Aug 4 8 8 0 2 12 19 := Y 12 0 0 (U p1199) p3502
lemma p4206 : Aug 8 8 8 0 2 27 35 := X 2 0 0 p4204 p4205
lemma p4207 : Aug 8 8 10 3 2 29 32 := Z 32 3 0 (V (U p4201)) p4206
lemma p4208 : Aug 8 10 10 3 4 29 40 := Y 29 0 3 (U p4198) p4207
lemma p4209 : Aug 10 10 10 5 2 36 48 := X 2 2 3 p4192 p4208
lemma p4210 : Aug 10 10 12 8 3 39 45 := Z 45 3 5 (V (U p4188)) p4209
lemma p4211 : Aug 10 12 12 9 48 2 54 := Y 2 1 8 (U p4176) (U p4210)
lemma p4212 : Aug 10 12 14 10 57 63 1 := Z 1 1 9 (V (U p4176)) (V p4211)
lemma p4213 : Aug 10 12 16 11 66 72 0 := Z 0 1 10 (V (U p4176)) p4212
lemma p4214 : M 12 16 20 28 129 0 49 1 26 0 0 := K 49 17 11 p4169 (N 1 26 0 10 (V (U p4213)))
lemma p4215 : M 3 2 1 0 0 0 3 1 38 0 0 := R (by decide)
lemma p4216 : M 3 2 1 0 0 0 3 1 38 0 1 := R (by decide)
lemma p4217 : M 3 2 2 0 0 0 3 1 38 0 0 := K 3 0 0 p4215 p4216
lemma p4218 : M 3 4 2 0 2 0 6 1 38 0 0 := J 0 0 0 p4217 (N 1 38 2 0 (U (V p28)))
lemma p4219 : M 3 4 5 0 8 0 6 1 38 0 0 := K 6 0 0 p4218 (N 1 38 0 2 (V p233))
lemma p4220 : M 2 4 2 0 2 0 4 1 41 0 0 := J 0 0 0 p2898 (N 1 41 2 0 (U p27))
lemma p4221 : M 2 1 2 0 0 2 0 1 43 0 0 := Q (by decide)
lemma p4222 : M 2 1 2 0 0 2 0 1 43 1 0 := Q (by decide)
lemma p4223 : M 2 2 2 0 0 2 0 1 43 0 0 := J 2 0 0 p4221 p4222
lemma p4224 : M 2 4 2 0 2 2 0 1 43 0 0 := J 2 0 0 p4223 (N 1 43 2 0 (V (U p27)))
lemma p4225 : M 4 4 2 0 2 2 4 1 41 0 0 := I 2 0 0 p4220 p4224
lemma p4226 : M 4 4 5 2 6 4 2 1 41 0 0 := K 2 0 2 p4225 (N 1 41 0 2 (U (V (U p136))))
lemma p4227 : M 7 4 5 2 6 4 8 1 38 0 0 := I 6 0 2 p4219 p4226
lemma p4230 : Aug 4 5 7 1 5 10 8 := Z 8 1 0 (V (U p2144)) p2706
lemma p4231 : M 7 8 5 3 14 3 18 1 38 0 0 := J 3 2 1 p4227 (N 1 38 4 0 (U (V p4230)))
lemma p4232 : Aug 4 5 6 0 3 6 13 := Z 13 0 0 (V (U p3778)) (V p1423)
lemma p4233 : Aug 4 5 7 1 3 6 12 := Z 12 1 0 (V (U p3856)) p4232
lemma p4234 : Aug 5 7 8 2 19 19 2 := Z 2 1 1 (V (U p3426)) (V (U p4233))
lemma p4235 : M 7 8 10 5 33 5 16 1 38 0 0 := K 16 3 2 p4231 (N 1 38 0 5 (V (U p4234)))
lemma p4236 : M 3 2 1 0 0 0 3 1 45 0 0 := R (by decide)
lemma p4237 : M 3 2 1 0 0 0 3 1 45 0 1 := R (by decide)
lemma p4238 : M 3 2 2 0 0 0 3 1 45 0 0 := K 3 0 0 p4236 p4237
lemma p4239 : M 3 4 2 0 4 0 3 1 45 0 0 := J 0 0 0 p4238 (N 1 45 2 0 (U (V p490)))
lemma p4240 : M 3 4 5 1 10 1 2 1 45 0 0 := K 2 0 1 p4239 (N 1 45 0 2 (V (U p94)))
lemma p4241 : M 1 2 2 0 2 0 0 1 48 0 0 := P (by decide)
lemma p4242 : M 1 2 2 0 2 0 0 1 49 0 0 := P (by decide)
lemma p4243 : M 2 2 2 0 2 0 0 1 48 0 0 := I 2 0 0 p4241 p4242
lemma p4244 : M 2 4 2 0 4 0 2 1 48 0 0 := J 0 0 0 p4243 (N 1 48 2 0 (U p27))
lemma p4245 : M 1 2 2 0 2 0 0 1 50 0 0 := P (by decide)
lemma p4246 : M 1 2 2 0 2 0 0 1 51 0 0 := P (by decide)
lemma p4247 : M 2 2 2 0 2 0 0 1 50 0 0 := I 2 0 0 p4245 p4246
lemma p4248 : M 2 4 2 0 4 0 2 1 50 0 0 := J 0 0 0 p4247 (N 1 50 2 0 (U p27))
lemma p4249 : M 4 4 2 0 4 0 4 1 48 0 0 := I 4 0 0 p4244 p4248
lemma p4250 : M 4 4 5 0 11 2 4 1 48 0 0 := K 4 0 0 p4249 (N 1 48 0 2 (U (V (U p229))))
lemma p4251 : M 7 4 5 1 10 3 6 1 45 0 0 := I 10 1 0 p4240 p4250
lemma p4252 : M 7 8 5 2 17 2 19 1 45 0 0 := J 2 1 1 p4251 (N 1 45 4 0 (U (V p3426)))
lemma p4253 : Aug 2 5 7 1 5 4 4 := Z 4 0 1 (V (U p2320)) p4021
lemma p4254 : Aug 2 5 6 0 14 4 2 := Z 2 0 0 (V (U p3882)) (V p264)
lemma p4255 : Aug 5 6 7 2 14 4 12 := Z 12 0 2 (V (U p4254)) (V p1400)
lemma p4256 : Aug 5 7 8 3 18 16 3 := Z 3 1 2 (V (U p4253)) (V p4255)
lemma p4257 : M 7 8 10 5 33 5 16 1 45 0 0 := K 16 2 3 p4252 (N 1 45 0 5 (V (U p4256)))
lemma p4258 : M 14 8 10 10 28 10 32 1 38 0 0 := I 28 5 5 p4235 p4257
lemma p4259 : Aug 1 8 8 0 32 0 4 := matrix_leaf (by decide)
lemma p4260 : Aug 1 8 8 0 16 0 6 := matrix_leaf (by decide)
lemma p4261 : Aug 2 6 7 1 12 2 5 := Z 5 0 1 (V (U p2277)) p2500
lemma p4262 : Aug 2 7 8 2 16 6 1 := Z 1 1 1 (V (U p2319)) (V p4261)
lemma p4263 : Aug 2 5 6 0 13 2 4 := Z 4 0 0 (V (U p2346)) p264
lemma p4264 : Aug 2 6 6 0 18 2 4 := Y 2 0 0 (U p2483) p4263
lemma p4265 : Aug 2 6 7 0 23 4 2 := Z 2 0 0 (V (U p2483)) (V p4264)
lemma p4266 : Aug 1 6 6 0 6 0 5 := matrix_leaf (by decide)
lemma p4267 : Aug 5 6 6 6 0 7 8 := Y 7 3 3 (U p4096) (U p4096)
lemma p4268 : Aug 6 6 6 6 0 8 12 := X 0 0 6 p4266 (V p4267)
lemma p4269 : Aug 6 6 7 6 8 17 0 := Z 0 0 6 (V (U p4266)) (V (U p4268))
lemma p4270 : Aug 6 7 8 6 12 2 17 := Z 17 0 6 (V (U p4265)) (V p4269)
lemma p4271 : Aug 7 8 8 8 8 10 18 := Y 10 2 6 (U p4262) (U p4270)
lemma p4272 : Aug 8 8 8 8 8 10 24 := X 8 0 8 p4260 p4271
lemma p4273 : Aug 8 8 9 8 8 14 24 := Z 24 0 8 (V (U p4259)) p4272
lemma p4274 : Aug 8 8 10 8 8 18 24 := Z 24 0 8 (V (U p4259)) p4273
lemma p4275 : Aug 8 10 10 10 10 16 30 := Y 16 2 8 (U p2284) p4274
lemma p4276 : Aug 8 10 11 10 10 20 30 := Z 30 0 10 (V (U p4148)) p4275
lemma p4277 : Aug 8 10 12 10 10 24 30 := Z 30 0 10 (V (U p4148)) p4276
lemma p4278 : Aug 8 10 13 10 10 28 30 := Z 30 0 10 (V (U p4148)) p4277
lemma p4279 : Aug 8 10 14 10 10 32 30 := Z 30 0 10 (V (U p4148)) p4278
lemma p4280 : M 14 16 10 20 58 0 64 1 38 0 0 := J 0 10 10 p4258 (N 1 38 8 0 (U (V p4279)))
lemma p4281 : Aug 2 7 8 2 7 4 5 := Z 5 0 2 (V (U p2318)) p3265
lemma p4282 : Aug 2 7 9 2 7 5 5 := Z 5 0 2 (V (U p2318)) p4281
lemma p4283 : Aug 2 9 9 2 9 5 7 := Y 5 0 2 p4049 p4282
lemma p4284 : Aug 2 9 10 2 9 6 7 := Z 7 0 2 (V (U p2313)) p4283
lemma p4285 : Aug 2 10 11 2 11 9 6 := Z 6 0 2 (V p4050) (V p4284)
lemma p4286 : Aug 2 10 13 2 13 11 6 := Z 6 0 2 (V p4050) p4285
lemma p4287 : Aug 2 10 14 2 19 11 6 := Z 6 0 2 (V (U p2456)) p4286
lemma p4288 : Aug 2 2 8 0 3 5 2 := Z 2 0 0 (V (U p2)) p2315
lemma p4289 : Aug 2 2 9 0 3 6 2 := Z 2 0 0 (V (U p2)) p4288
lemma p4290 : Aug 2 2 10 0 3 7 2 := Z 2 0 0 (V (U p2)) p4289
lemma p4291 : Aug 2 8 9 2 12 4 6 := Z 6 0 2 (V (U p2276)) p4054
lemma p4292 : Aug 2 8 10 2 12 5 6 := Z 6 0 2 (V (U p4051)) p4291
lemma p4293 : Aug 2 10 10 2 15 5 8 := Y 5 0 2 p4290 p4292
lemma p4294 : Aug 2 10 11 2 15 6 8 := Z 8 0 2 (V (U p4170)) p4293
lemma p4295 : Aug 2 10 12 2 15 7 8 := Z 8 0 2 (V (U p4170)) p4294
lemma p4296 : Aug 2 2 9 1 2 6 1 := Z 1 0 1 (V (U p2)) p2383
lemma p4297 : Aug 2 2 10 1 2 7 1 := Z 1 0 1 (V (U p2)) p4296
lemma p4298 : Aug 2 10 10 3 10 5 7 := Y 5 1 2 p4297 p4056
lemma p4299 : Aug 2 6 7 1 20 4 1 := Z 1 0 1 (V (U p2483)) (V p2484)
lemma p4300 : Aug 2 7 8 1 29 1 4 := Z 4 0 1 (V (U p4020)) (V p4299)
lemma p4301 : Aug 2 8 8 1 36 1 4 := Y 1 0 1 (U p3948) p4300
lemma p4302 : Aug 2 6 7 0 3 6 6 := Z 6 0 0 (V (U p2179)) p3894
lemma p4303 : Aug 2 6 8 0 3 7 6 := Z 6 0 0 (V (U p2179)) p4302
lemma p4304 : Aug 2 8 8 0 4 7 8 := Y 7 0 0 p4027 p4303
lemma p4305 : Aug 2 4 6 0 16 1 2 := Z 2 0 0 (V (U p215)) p3778
lemma p4306 : Aug 2 6 6 0 21 1 4 := Y 1 0 0 (U p1104) p4305
lemma p4307 : Aug 2 6 7 0 25 1 4 := Z 4 0 0 (V (U p2339)) p4306
lemma p4308 : Aug 2 4 6 0 15 0 3 := Z 3 0 0 (V (U p297)) p212
lemma p4309 : Aug 4 4 5 0 3 12 4 := Z 4 0 0 (V (U p2502)) (V p1351)
lemma p4310 : Aug 4 4 6 0 3 15 4 := Z 4 0 0 (V (U p2502)) p4309
lemma p4311 : Aug 4 6 6 0 3 7 15 := Z 15 0 0 (V (U p4308)) (V p4310)
lemma p4312 : Aug 6 6 6 0 3 12 21 := X 3 0 0 p3894 p4311
lemma p4313 : Aug 6 6 7 0 3 25 12 := Z 12 0 0 (V (U p3932)) (V p4312)
lemma p4314 : Aug 6 7 8 0 4 16 25 := Z 25 0 0 (V (U p4307)) (V p4313)
lemma p4315 : Aug 6 8 8 0 4 16 29 := Y 16 0 0 (U p3890) p4314
lemma p4316 : Aug 8 8 8 0 4 23 37 := X 4 0 0 p4304 p4315
lemma p4317 : Aug 8 8 10 1 5 27 36 := Z 36 1 0 (V (U p4301)) p4316
lemma p4318 : Aug 8 10 10 7 6 21 36 := Y 21 6 1 (U p2481) p4317
lemma p4319 : Aug 10 10 10 10 3 26 43 := X 3 3 7 p4298 p4318
lemma p4320 : Aug 10 10 12 13 4 29 40 := Z 40 3 10 (V (U p4188)) p4319
lemma p4321 : Aug 10 12 12 15 36 2 48 := Y 2 2 13 (U p4295) (U p4320)
lemma p4322 : Aug 10 12 14 17 41 4 46 := Z 46 2 15 (V (U p4067)) p4321
lemma p4323 : Aug 10 14 14 19 52 2 52 := Y 2 2 17 (U p4287) p4322
lemma p4324 : Aug 10 14 16 21 63 58 0 := Z 0 2 19 (V (U p4287)) (V p4323)
lemma p4325 : M 14 16 20 41 116 0 43 1 38 0 0 := K 43 20 21 p4280 (N 1 38 0 10 (V (U p4324)))
lemma p4326 : M 26 16 20 69 88 0 92 1 26 0 0 := I 88 28 41 p4214 p4325
lemma p4327 : M 52 16 20 149 8 0 162 1 0 0 0 := I 8 80 69 p4113 p4326
lemma p4328 : M 2 2 1 0 0 0 2 1 0 0 22 := R (by decide)
lemma p4329 : M 2 2 3 0 0 0 2 1 0 0 22 := K 2 0 0 p4328 p2783
lemma p4330 : M 2 4 3 0 6 0 2 1 0 0 22 := J 0 0 0 p4329 (N 1 0 2 22 (U p630))
lemma p4331 : M 2 4 5 0 10 0 2 1 0 0 20 := K 2 0 0 p837 p4330
lemma p4332 : M 5 4 5 1 9 2 5 1 0 0 20 := I 9 0 1 p4331 (N 1 2 0 20 p362)
lemma p4333 : M 5 8 5 2 16 1 14 1 0 0 20 := J 1 1 1 p4332 (N 1 0 4 20 (U p1655))
lemma p4334 : M 2 4 2 0 4 0 2 1 0 0 25 := J 0 0 0 p2790 (N 1 0 2 25 (U (V p326)))
lemma p4335 : M 2 2 1 0 0 0 2 1 0 0 27 := R (by decide)
lemma p4336 : M 2 2 3 0 0 0 2 1 0 0 27 := K 2 0 0 p4335 p2795
lemma p4337 : M 2 4 3 0 6 0 2 1 0 0 27 := J 0 0 0 p4336 (N 1 0 2 27 (U p630))
lemma p4338 : M 2 4 5 0 10 0 2 1 0 0 25 := K 2 0 0 p4334 p4337
lemma p4339 : M 5 4 5 1 9 2 5 1 0 0 25 := I 9 0 1 p4338 (N 1 2 0 25 p362)
lemma p4340 : M 5 8 5 2 16 1 14 1 0 0 25 := J 1 1 1 p4339 (N 1 0 4 25 (U p1655))
lemma p4341 : M 5 8 10 4 32 2 12 1 0 0 20 := K 12 2 2 p4333 p4340
lemma p4342 : Aug 1 5 8 0 16 0 3 := matrix_leaf (by decide)
lemma p4343 : Aug 2 5 6 2 11 2 1 := Z 1 1 1 (V p570) (V p4036)
lemma p4344 : Aug 2 5 8 3 13 3 0 := Z 0 1 2 (V p570) p4343
lemma p4346 : Aug 3 5 6 0 11 9 2 := Z 2 0 0 (V (U p1010)) (V (U p1238))
lemma p4347 : Aug 2 4 6 0 14 5 0 := Z 0 0 0 (V (U p211)) p255
lemma p4348 : Aug 3 4 6 0 14 6 1 := Z 1 0 0 (V (U p228)) (V (U p228))
lemma p4349 : Aug 4 5 6 0 11 14 1 := Y 14 0 0 (U p4347) (U p4348)
lemma p4350 : Aug 5 6 7 0 23 3 11 := Z 11 0 0 (V (U p4346)) (V (U p4349))
lemma p4351 : Aug 5 7 8 3 27 13 0 := Z 0 3 0 (V (U p3632)) (V p4350)
lemma p4352 : Aug 5 8 9 6 30 0 10 := Z 10 3 3 (V (U p4344)) (V p4351)
lemma p4353 : Aug 5 8 10 6 30 3 10 := Z 10 0 6 (V (U p4342)) p4352
lemma p4354 : M 10 8 10 10 26 5 22 1 0 0 20 := I 26 4 6 p4341 (N 1 5 0 20 p4353)
lemma p4355 : Aug 2 7 7 1 7 5 5 := Y 5 0 1 (U p2487) p4033
lemma p4356 : Aug 2 7 8 1 11 5 5 := Z 5 0 1 (V (U p2487)) p4355
lemma p4357 : Aug 2 8 8 1 16 5 5 := Y 5 0 1 (U p2460) p4356
lemma p4358 : Aug 2 8 9 1 21 5 5 := Z 5 0 1 (V (U p2460)) p4357
lemma p4359 : Aug 2 8 10 1 26 5 5 := Z 5 0 1 (V (U p2460)) p4358
lemma p4360 : Aug 2 6 8 0 29 1 4 := Z 4 0 0 (V (U p2339)) p4307
lemma p4361 : Aug 2 8 8 0 36 1 6 := Y 1 0 0 (U p4027) p4360
lemma p4362 : Aug 2 5 7 0 15 1 5 := Z 5 0 0 (V (U p2320)) p257
lemma p4363 : Aug 2 7 7 0 21 1 7 := Y 1 0 0 (U p2332) p4362
lemma p4364 : Aug 2 7 8 0 21 2 7 := Z 7 0 0 (V (U p2318)) p4363
lemma p4365 : Aug 2 4 6 3 6 0 1 := Z 1 1 2 (V (U p2340)) p1810
lemma p4366 : Aug 2 6 6 3 15 0 1 := Y 0 0 3 (U p3879) p4365
lemma p4367 : Aug 2 6 7 3 19 0 1 := Z 1 0 3 (V (U p2339)) p4366
lemma p4368 : Aug 6 7 8 4 17 2 18 := Z 18 3 1 (V (U p4367)) (V p3096)
lemma p4369 : Aug 7 8 8 4 4 17 25 := Y 17 0 4 (U p4364) (U p4368)
lemma p4370 : Aug 8 8 8 4 4 17 32 := X 4 0 4 p4089 p4369
lemma p4371 : Aug 8 8 10 4 5 23 32 := Z 32 0 4 (V (U p4361)) p4370
lemma p4372 : Aug 8 10 10 5 10 22 37 := Y 22 1 4 (U p4359) p4371
lemma p4373 : M 10 16 10 15 63 0 44 1 0 0 20 := J 0 10 5 p4354 (N 1 0 8 20 (U (V p4372)))
lemma p4374 : M 2 4 2 0 4 0 2 1 0 0 30 := J 0 0 0 p2805 (N 1 0 2 30 (U (V p326)))
lemma p4375 : M 2 2 1 0 0 1 0 1 0 0 32 := R (by decide)
lemma p4376 : M 2 2 2 0 0 2 0 1 0 0 33 := I 0 0 0 p2809 (N 1 1 0 33 (V p26))
lemma p4377 : M 2 2 3 0 0 3 0 1 0 0 32 := K 0 0 0 p4375 p4376
lemma p4378 : M 2 4 3 2 0 1 0 1 0 0 32 := J 1 0 2 p4377 (N 1 0 2 32 p31)
lemma p4379 : M 2 4 5 2 4 1 0 1 0 0 30 := K 0 0 2 p4374 p4378
lemma p4380 : M 5 4 5 2 4 4 6 1 0 0 30 := I 4 2 0 p4379 (N 1 2 0 30 p1566)
lemma p4381 : M 5 8 5 4 11 2 11 1 0 0 30 := J 2 2 2 p4380 (N 1 0 4 30 (U (V p1066)))
lemma p4382 : Aug 1 2 5 0 4 1 1 := matrix_leaf (by decide)
lemma p4383 : Aug 2 5 5 1 3 3 4 := Y 3 0 1 (U p4382) p483
lemma p4384 : Aug 5 5 8 3 12 17 1 := Z 1 1 2 (V (U p4383)) p1406
lemma p4385 : M 10 8 5 7 8 3 28 1 0 0 30 := I 8 4 3 p4381 (N 1 5 0 30 (V p4384))
lemma p4386 : M 2 1 3 0 0 0 1 1 0 0 35 := Q (by decide)
lemma p4387 : M 2 2 1 0 1 0 1 1 0 1 35 := R (by decide)
lemma p4388 : M 2 2 3 0 3 0 1 1 0 1 35 := K 1 0 0 p4387 p899
lemma p4389 : M 2 3 3 0 3 0 2 1 0 0 35 := J 0 0 0 p4386 p4388
lemma p4390 : M 5 3 3 0 3 1 7 1 0 0 35 := I 3 0 0 p4389 (N 1 2 0 35 (U p87))
lemma p4391 : M 2 1 3 0 0 0 1 1 0 0 38 := Q (by decide)
lemma p4392 : M 2 2 1 0 1 0 1 1 0 1 38 := R (by decide)
lemma p4393 : M 1 2 2 0 2 0 0 1 0 1 39 := P (by decide)
lemma p4394 : M 2 2 2 0 2 0 1 1 0 1 39 := I 2 0 0 p4393 (N 1 1 1 39 p2)
lemma p4395 : M 2 2 3 0 3 0 1 1 0 1 38 := K 1 0 0 p4392 p4394
lemma p4396 : M 2 3 3 0 3 0 2 1 0 0 38 := J 0 0 0 p4391 p4395
lemma p4397 : M 5 3 3 0 3 1 7 1 0 0 38 := I 3 0 0 p4396 (N 1 2 0 38 (U p87))
lemma p4398 : M 5 3 6 0 6 2 7 1 0 0 35 := K 7 0 0 p4390 p4397
lemma p4399 : M 5 8 6 0 22 2 17 1 0 0 35 := J 2 0 0 p4398 (N 1 0 3 35 (U p2702))
lemma p4400 : Aug 5 6 8 1 21 17 2 := Z 2 0 1 (V (U p1721)) (V p1724)
lemma p4401 : M 10 8 6 1 21 4 34 1 0 0 35 := I 21 0 1 p4399 (N 1 5 0 35 (V p4400))
lemma p4402 : M 10 8 11 8 29 7 27 1 0 0 30 := K 27 7 1 p4385 p4401
lemma p4403 : Aug 2 8 10 7 17 0 0 := Z 0 1 6 (V p2458) p2479
lemma p4404 : Aug 2 6 6 0 21 0 5 := Y 0 0 0 (U p4071) p257
lemma p4405 : Aug 2 6 7 0 27 5 0 := Z 0 0 0 (V (U p4071)) (V p4404)
lemma p4406 : Aug 2 7 8 0 36 0 5 := Z 5 0 0 (V (U p4020)) (V p4405)
lemma p4407 : Aug 2 8 8 0 44 0 5 := Y 0 0 0 (U p4083) p4406
lemma p4408 : Aug 2 3 6 0 12 2 1 := Z 1 0 0 p222 p222
lemma p4409 : Aug 2 4 6 0 17 2 1 := Y 2 0 0 (U p2483) p4408
lemma p4410 : Aug 2 5 6 0 22 2 1 := Y 2 0 0 (U p2483) p4409
lemma p4411 : Aug 2 6 6 0 27 1 2 := Z 2 0 0 (V (U p2483)) (V p4410)
lemma p4412 : Aug 2 6 7 0 32 1 2 := Z 2 0 0 (V (U p2483)) p4411
lemma p4413 : Aug 2 6 8 0 37 1 2 := Z 2 0 0 (V (U p2483)) p4412
lemma p4414 : Aug 2 8 8 0 44 1 4 := Y 1 0 0 (U p4027) p4413
lemma p4415 : Aug 4 8 8 0 44 1 9 := X 44 0 0 p4414 p4407
lemma p4416 : Aug 6 8 8 0 44 1 14 := X 44 0 0 p4407 p4415
lemma p4417 : Aug 8 8 8 0 1 19 44 := Z 44 0 0 (V (U p4407)) (V (U p4416))
lemma p4418 : Aug 8 8 10 0 1 24 44 := Z 44 0 0 (V (U p4407)) p4417
lemma p4419 : Aug 8 10 10 7 1 17 44 := Y 17 7 0 (U p4403) p4418
lemma p4420 : Aug 8 10 11 7 8 44 17 := Z 17 0 7 (V (U p3947)) (V p4419)
lemma p4421 : M 10 16 11 15 73 0 44 1 0 0 30 := J 0 8 7 p4402 (N 1 0 8 30 (U p4420))
lemma p4422 : M 10 16 21 30 136 0 29 1 0 0 20 := K 29 15 15 p4373 p4421
lemma p4423 : Aug 1 14 16 0 84 10 0 := matrix_leaf (by decide)
lemma p4424 : Aug 2 2 13 1 3 9 1 := Z 1 0 1 (V (U p2)) p2274
lemma p4425 : Aug 2 2 14 1 3 10 1 := Z 1 0 1 (V (U p2)) p4424
lemma p4426 : Aug 1 2 11 0 11 0 1 := matrix_leaf (by decide)
lemma p4427 : Aug 2 2 11 1 2 8 1 := Z 1 0 1 (V (U p2)) p4297
lemma p4428 : Aug 2 9 9 3 9 4 6 := Y 4 1 2 p4296 p4282
lemma p4429 : Aug 2 9 10 3 9 5 6 := Z 6 0 3 (V (U p2313)) p4428
lemma p4430 : Aug 2 9 11 3 9 6 6 := Z 6 0 3 (V (U p2313)) p4429
lemma p4431 : Aug 2 11 11 4 11 5 7 := Y 5 1 3 p4427 p4430
lemma p4432 : Aug 2 11 12 4 11 6 7 := Z 7 0 4 (V (U p4426)) p4431
lemma p4433 : Aug 2 12 12 4 18 6 7 := Y 6 0 4 (U p2415) p4432
lemma p4434 : Aug 2 12 13 4 25 7 6 := Z 6 0 4 (V (U p2415)) (V p4433)
lemma p4435 : Aug 2 12 14 4 32 7 6 := Z 6 0 4 (V (U p2415)) p4434
lemma p4436 : Aug 2 14 14 5 35 6 7 := Y 6 1 4 p4425 p4435
lemma p4437 : Aug 2 14 16 6 38 8 5 := Z 5 1 5 (V p4425) (V p4436)
lemma p4438 : Aug 2 2 10 0 4 6 2 := Z 2 0 0 (V (U p2)) p2317
lemma p4439 : Aug 2 2 11 0 4 7 2 := Z 2 0 0 (V (U p2)) p4438
lemma p4440 : Aug 2 2 12 0 4 8 2 := Z 2 0 0 (V (U p2)) p4439
lemma p4441 : Aug 2 2 13 0 4 9 2 := Z 2 0 0 (V (U p2)) p4440
lemma p4442 : Aug 2 2 14 0 4 10 2 := Z 2 0 0 (V (U p2)) p4441
lemma p4443 : Aug 2 10 10 2 30 2 8 := Y 2 0 2 (U p4438) p2284
lemma p4444 : Aug 2 10 11 2 35 2 8 := Z 8 0 2 (V (U p2275)) p4443
lemma p4445 : Aug 2 10 12 2 40 2 8 := Z 8 0 2 (V (U p2275)) p4444
lemma p4446 : Aug 2 12 12 3 48 1 9 := Y 1 1 2 (U p2274) p4445
lemma p4447 : Aug 2 12 13 3 54 1 9 := Z 9 0 3 (V (U p2267)) p4446
lemma p4448 : Aug 2 12 14 3 60 1 9 := Z 9 0 3 (V (U p2267)) p4447
lemma p4449 : Aug 2 14 14 3 70 1 11 := Y 1 0 3 (U p4442) p4448
lemma p4450 : Aug 1 2 13 0 13 0 1 := matrix_leaf (by decide)
lemma p4451 : Aug 2 2 12 1 4 7 1 := Z 1 0 1 (V (U p2)) p2455
lemma p4452 : Aug 2 2 13 1 4 8 1 := Z 1 0 1 (V (U p2)) p4451
lemma p4453 : Aug 2 9 9 3 18 2 6 := Y 2 1 2 p2379 p2326
lemma p4454 : Aug 2 9 10 3 18 3 6 := Z 6 0 3 (V (U p2313)) p4453
lemma p4455 : Aug 2 9 11 3 18 4 6 := Z 6 0 3 (V (U p2313)) p4454
lemma p4456 : Aug 2 11 11 4 22 3 7 := Y 3 1 3 p2455 p4455
lemma p4457 : Aug 2 11 12 4 22 4 7 := Z 7 0 4 (V (U p4426)) p4456
lemma p4458 : Aug 2 11 13 4 22 5 7 := Z 7 0 4 (V (U p4426)) p4457
lemma p4459 : Aug 2 13 13 5 26 4 8 := Y 4 1 4 p4452 p4458
lemma p4460 : Aug 2 13 14 5 26 5 8 := Z 8 0 5 (V (U p4450)) p4459
lemma p4461 : Aug 2 14 14 5 35 5 8 := Y 5 0 5 (U p2413) p4460
lemma p4462 : Aug 1 2 12 0 4 10 0 := matrix_leaf (by decide)
lemma p4463 : Aug 1 2 11 0 4 9 0 := matrix_leaf (by decide)
lemma p4464 : Aug 2 11 11 3 44 1 7 := Y 1 0 3 (U p4463) p2286
lemma p4465 : Aug 2 11 12 3 50 1 7 := Z 7 0 3 (V (U p2417)) p4464
lemma p4466 : Aug 2 12 12 3 60 1 7 := Y 1 0 3 (U p4462) p4465
lemma p4467 : Aug 2 2 10 0 5 5 2 := Z 2 0 0 (U (V (U p2))) p2317
lemma p4468 : Aug 2 2 11 0 5 6 2 := Z 2 0 0 (V (U p2)) p4467
lemma p4469 : Aug 2 2 12 0 5 7 2 := Z 2 0 0 (V (U p2)) p4468
lemma p4470 : Aug 2 10 11 2 20 5 8 := Z 8 0 2 (V (U p2275)) p4293
lemma p4471 : Aug 2 10 12 2 25 5 8 := Z 8 0 2 (V (U p2275)) p4470
lemma p4472 : Aug 2 12 12 2 30 5 10 := Y 5 0 2 p4469 p4471
lemma p4473 : Aug 1 2 9 0 8 5 0 := matrix_leaf (by decide)
lemma p4474 : Aug 2 9 9 4 18 2 4 := Y 2 0 4 (U p4177) p2386
lemma p4475 : Aug 2 9 10 4 23 2 4 := Z 4 0 4 (V (U p4473)) p4474
lemma p4476 : Aug 2 10 10 4 30 2 4 := Y 2 0 4 (U p2445) p4475
lemma p4477 : Aug 2 10 11 4 36 2 4 := Z 4 0 4 (V (U p2456)) p4476
lemma p4478 : Aug 2 10 12 4 42 2 4 := Z 4 0 4 (V (U p2456)) p4477
lemma p4479 : Aug 2 8 8 3 16 1 5 := Y 1 1 2 (U p2270) p3931
lemma p4480 : Aug 2 8 9 3 20 1 5 := Z 5 0 3 (V (U p2276)) p4479
lemma p4481 : Aug 2 9 9 3 27 1 5 := Y 1 0 3 (U p4178) p4480
lemma p4482 : Aug 2 9 10 3 32 1 5 := Z 5 0 3 (V (U p4473)) p4481
lemma p4483 : Aug 2 10 10 3 40 1 5 := Y 1 0 3 (U p4060) p4482
lemma p4484 : Aug 2 2 8 0 6 6 1 := Z 1 0 0 (U (V p7)) p2482
lemma p4485 : Aug 2 2 10 0 7 8 1 := Z 1 0 0 (V p7) p4484
lemma p4486 : Aug 2 10 10 2 20 5 7 := Y 5 0 2 (U p4485) p4292
lemma p4487 : Aug 2 8 10 2 29 2 5 := Z 5 0 2 (V (U p2441)) p4062
lemma p4488 : Aug 2 8 8 2 12 4 5 := Y 4 0 2 (U p2460) p4281
lemma p4489 : Aug 2 6 6 2 9 2 3 := Y 2 0 2 (U p2339) p2461
lemma p4490 : Aug 2 6 7 2 13 3 2 := Z 2 0 2 (V (U p2339)) (V p4489)
lemma p4491 : Aug 2 6 8 2 17 3 2 := Z 2 0 2 (V (U p2339)) p4490
lemma p4492 : Aug 6 6 8 4 5 15 12 := Z 12 1 3 (V (U p2484)) p4130
lemma p4493 : Aug 6 8 8 6 8 13 14 := Y 13 2 4 (U p4491) p4492
lemma p4494 : Aug 8 8 8 8 6 17 19 := X 6 2 6 p4488 p4493
lemma p4495 : Aug 8 8 10 11 7 20 16 := Z 16 3 8 (V (U p4184)) p4494
lemma p4496 : Aug 8 10 10 13 9 18 21 := Y 18 2 11 (U p4487) p4495
lemma p4497 : Aug 10 10 10 15 7 23 28 := X 7 2 13 p4486 p4496
lemma p4498 : Aug 10 10 12 18 8 28 25 := Z 25 3 15 (V (U p4483)) p4497
lemma p4499 : Aug 10 12 12 22 10 24 29 := Y 24 4 18 (U p4478) p4498
lemma p4500 : Aug 12 12 12 24 8 29 39 := X 8 2 22 p4472 p4499
lemma p4501 : Aug 12 12 14 27 9 36 36 := Z 36 3 24 (V (U p4466)) p4500
lemma p4502 : Aug 12 14 14 30 10 33 45 := Y 33 3 27 (U p4448) p4501
lemma p4503 : Aug 14 14 14 35 5 38 53 := X 5 5 30 p4461 p4502
lemma p4504 : Aug 14 14 16 38 6 64 35 := Z 35 3 35 (V (U p4449)) (V p4503)
lemma p4505 : Aug 14 16 16 44 72 0 40 := Y 0 6 38 (U p4437) (U p4504)
lemma p4506 : Aug 14 16 17 44 82 0 40 := Z 40 0 44 (V (U p4423)) p4505
lemma p4507 : Aug 14 16 18 44 92 0 40 := Z 40 0 44 (V (U p4423)) p4506
lemma p4508 : Aug 14 16 19 44 102 0 40 := Z 40 0 44 (V (U p4423)) p4507
lemma p4509 : Aug 14 16 20 44 112 0 40 := Z 40 0 44 (V (U p4423)) p4508
lemma p4510 : Aug 14 16 21 44 122 0 40 := Z 40 0 44 (V (U p4423)) p4509
lemma p4511 : M 24 16 21 74 92 0 69 1 0 0 20 := I 92 30 44 p4422 (N 1 10 0 20 p4510)
lemma p4512 : Aug 1 7 16 0 42 10 0 := matrix_leaf (by decide)
lemma p4513 : Aug 2 7 8 1 21 1 6 := Z 6 0 1 (V (U p2318)) p2334
lemma p4514 : Aug 2 7 9 1 21 2 6 := Z 6 0 1 (V (U p2318)) p4513
lemma p4515 : Aug 2 7 10 1 21 3 6 := Z 6 0 1 (V (U p2318)) p4514
lemma p4516 : Aug 2 7 11 1 21 4 6 := Z 6 0 1 (V (U p2318)) p4515
lemma p4517 : Aug 2 7 12 1 21 5 6 := Z 6 0 1 (V (U p2318)) p4516
lemma p4518 : Aug 2 7 13 1 21 6 6 := Z 6 0 1 (V (U p2318)) p4517
lemma p4519 : Aug 2 7 14 1 21 7 6 := Z 6 0 1 (V (U p2318)) p4518
lemma p4520 : Aug 2 7 15 1 21 8 6 := Z 6 0 1 (V (U p2318)) p4519
lemma p4521 : Aug 2 7 16 1 21 9 6 := Z 6 0 1 (V (U p2318)) p4520
lemma p4522 : Aug 1 7 14 0 35 9 0 := matrix_leaf (by decide)
lemma p4523 : Aug 2 7 8 1 12 7 3 := Z 3 0 1 (V p2315) (V p2280)
lemma p4524 : Aug 2 7 10 1 15 9 3 := Z 3 0 1 (V p2315) p4523
lemma p4525 : Aug 2 7 12 1 18 11 3 := Z 3 0 1 (V p2315) p4524
lemma p4526 : Aug 2 7 14 1 21 13 3 := Z 3 0 1 (V p2315) p4525
lemma p4527 : Aug 2 6 6 3 9 1 2 := Y 1 0 3 (U p2339) p2475
lemma p4528 : Aug 2 6 7 3 13 2 1 := Z 1 0 3 (V (U p2339)) (V p4527)
lemma p4529 : Aug 2 7 8 4 15 2 1 := Z 1 1 3 (V p2319) (V p4528)
lemma p4530 : Aug 2 7 10 4 24 2 1 := Z 1 0 4 (V (U p4020)) p4529
lemma p4531 : Aug 2 7 12 5 26 3 0 := Z 0 1 4 (V p2319) p4530
lemma p4532 : Aug 2 7 9 3 14 2 4 := Z 4 1 2 (V (U p2331)) p2325
lemma p4533 : Aug 2 7 10 3 14 3 4 := Z 4 0 3 (V (U p2318)) p4532
lemma p4534 : Aug 2 7 11 3 14 4 4 := Z 4 0 3 (V (U p2318)) p4533
lemma p4535 : Aug 2 7 12 3 14 5 4 := Z 4 0 3 (V (U p2318)) p4534
lemma p4536 : Aug 2 7 9 5 15 1 1 := Z 1 0 5 (V (U p2487)) p2493
lemma p4537 : Aug 2 7 10 5 19 1 1 := Z 1 0 5 (V (U p2487)) p4536
lemma p4538 : Aug 2 7 8 1 8 7 4 := Z 4 0 1 (V p4047) (V p4052)
lemma p4539 : Aug 2 7 10 1 10 9 4 := Z 4 0 1 (V p4047) p4538
lemma p4540 : Aug 2 7 8 2 4 6 4 := Z 4 1 1 (V p2174) (V p4033)
lemma p4541 : Aug 2 5 6 0 5 4 5 := Z 5 0 0 (V (U p2320)) p602
lemma p4542 : Aug 2 6 6 0 9 4 5 := Y 4 0 0 (U p2339) p4541
lemma p4543 : Aug 2 6 7 0 13 5 4 := Z 4 0 0 (V (U p2339)) (V p4542)
lemma p4544 : Aug 1 6 6 0 24 0 2 := matrix_leaf (by decide)
lemma p4545 : Aug 2 4 6 0 15 3 1 := Z 1 0 0 (V (U p240)) p477
lemma p4546 : Aug 2 6 6 0 24 1 3 := Z 3 0 0 (V (U p3879)) (V p4545)
lemma p4547 : Aug 3 6 6 0 24 1 5 := X 24 0 0 p4544 p4546
lemma p4548 : Aug 4 6 6 0 24 1 7 := X 24 0 0 p4544 p4547
lemma p4549 : Aug 5 6 6 0 24 1 9 := X 24 0 0 p4544 p4548
lemma p4550 : Aug 6 6 6 0 1 11 24 := Z 24 0 0 (V (U p4544)) (V (U p4549))
lemma p4551 : Aug 6 6 7 0 1 13 24 := Z 24 0 0 (V (U p4544)) p4550
lemma p4552 : Aug 6 7 8 0 6 28 13 := Z 13 0 0 (V (U p4543)) (V p4551)
lemma p4553 : Aug 7 8 8 2 34 4 17 := Y 4 2 0 (U p4540) (U p4552)
lemma p4554 : Aug 7 8 10 6 36 5 13 := Z 13 4 2 (V (U p4529)) p4553
lemma p4555 : Aug 7 10 10 7 45 4 17 := Y 4 1 6 (U p4539) p4554
lemma p4556 : Aug 7 10 12 12 46 5 12 := Z 12 5 7 (V (U p4537)) p4555
lemma p4557 : Aug 7 12 12 15 51 2 16 := Y 2 3 12 (U p4535) p4556
lemma p4558 : Aug 7 12 14 20 54 2 11 := Z 11 5 15 (V (U p4531)) p4557
lemma p4559 : Aug 7 14 14 21 67 1 14 := Y 1 1 20 (U p4526) p4558
lemma p4560 : Aug 7 14 15 21 76 1 14 := Z 14 0 21 (V (U p4522)) p4559
lemma p4561 : Aug 7 14 16 21 85 1 14 := Z 14 0 21 (V (U p4522)) p4560
lemma p4562 : Aug 7 16 16 22 94 0 20 := Y 0 1 21 (U p4521) p4561
lemma p4563 : Aug 7 16 17 22 104 0 20 := Z 20 0 22 (V (U p4512)) p4562
lemma p4564 : Aug 7 16 18 22 114 0 20 := Z 20 0 22 (V (U p4512)) p4563
lemma p4565 : Aug 7 16 19 22 124 0 20 := Z 20 0 22 (V (U p4512)) p4564
lemma p4566 : Aug 7 16 20 22 134 0 20 := Z 20 0 22 (V (U p4512)) p4565
lemma p4567 : Aug 7 16 21 22 144 0 20 := Z 20 0 22 (V (U p4512)) p4566
lemma p4568 : Aug 1 16 21 0 126 0 10 := matrix_leaf (by decide)
lemma p4569 : Aug 2 2 11 0 11 11 0 := Z 0 0 0 (V (U p26)) (U p2443)
lemma p4570 : Aug 2 2 12 0 11 13 0 := Z 0 0 0 (V (U p26)) p4569
lemma p4571 : Aug 2 2 13 0 13 13 0 := Z 0 0 0 (V (U p26)) (U p4570)
lemma p4572 : Aug 2 2 14 0 13 15 0 := Z 0 0 0 (V (U p26)) p4571
lemma p4573 : Aug 2 2 15 0 15 15 0 := Z 0 0 0 (V (U p26)) (U p4572)
lemma p4574 : Aug 2 2 16 0 15 17 0 := Z 0 0 0 (V (U p26)) p4573
lemma p4575 : Aug 1 2 16 0 2 15 0 := matrix_leaf (by decide)
lemma p4576 : Aug 1 2 15 1 14 0 0 := matrix_leaf (by decide)
lemma p4577 : Aug 2 2 11 0 1 10 2 := Z 2 0 0 (V (U p2)) p4189
lemma p4578 : Aug 2 2 12 0 1 11 2 := Z 2 0 0 (V (U p2)) p4577
lemma p4579 : Aug 2 2 13 0 1 12 2 := Z 2 0 0 (V (U p2)) p4578
lemma p4580 : Aug 2 2 14 0 1 13 2 := Z 2 0 0 (V (U p2)) p4579
lemma p4581 : Aug 2 2 15 0 1 14 2 := Z 2 0 0 (V (U p2)) p4580
lemma p4582 : Aug 1 2 13 1 12 0 0 := matrix_leaf (by decide)
lemma p4583 : Aug 1 2 12 0 0 12 0 := matrix_leaf (by decide)
lemma p4584 : Aug 1 2 10 0 0 10 0 := matrix_leaf (by decide)
lemma p4585 : Aug 2 2 8 0 5 11 0 := Z 0 0 0 (V (U p26)) p4020
lemma p4586 : Aug 2 2 9 0 5 13 0 := Z 0 0 0 (V (U p26)) p4585
lemma p4587 : Aug 1 2 8 0 0 0 2 := matrix_leaf (by decide)
lemma p4588 : Aug 2 6 7 0 9 11 0 := Z 0 0 0 (V (U p4084)) (V p4085)
lemma p4589 : Aug 2 7 8 0 12 0 11 := Z 11 0 0 (V p3944) (V p4588)
lemma p4590 : Aug 2 8 8 0 12 0 13 := Y 0 0 0 (U p4587) p4589
lemma p4591 : Aug 2 8 9 0 20 13 0 := Z 0 0 0 (V (U p4083)) (V p4590)
lemma p4592 : Aug 2 9 10 0 25 0 13 := Z 13 0 0 (V p4586) (V p4591)
lemma p4593 : Aug 2 10 10 0 35 0 13 := Y 0 0 0 (U p4584) p4592
lemma p4594 : Aug 2 10 11 0 45 13 0 := Z 0 0 0 (V (U p4584)) (V p4593)
lemma p4595 : Aug 2 11 12 0 54 0 13 := Z 13 0 0 (V p2444) (V p4594)
lemma p4596 : Aug 2 12 12 0 66 0 13 := Y 0 0 0 (U p4583) p4595
lemma p4597 : Aug 2 12 13 0 78 13 0 := Z 0 0 0 (V (U p4583)) (V p4596)
lemma p4598 : Aug 2 13 14 0 91 0 13 := Z 13 0 0 (V p4571) (V p4597)
lemma p4599 : Aug 2 13 15 1 91 0 12 := Z 12 1 0 (V (U p4582)) p4598
lemma p4600 : Aug 2 15 15 1 105 0 14 := Y 0 0 1 (U p4581) p4599
lemma p4601 : Aug 2 15 16 2 105 0 13 := Z 13 1 1 (V (U p4576)) p4600
lemma p4602 : Aug 2 16 16 2 120 0 13 := Y 0 0 2 (U p4575) p4601
lemma p4603 : Aug 2 16 18 2 137 0 13 := Z 13 0 2 (V (U p4574)) p4602
lemma p4604 : Aug 2 16 20 2 154 0 13 := Z 13 0 2 (V (U p4574)) p4603
lemma p4605 : Aug 2 4 7 0 10 9 0 := Z 0 0 0 (V (U p211)) p1391
lemma p4606 : Aug 2 4 8 0 10 11 0 := Z 0 0 0 (V (U p841)) p4605
lemma p4607 : Aug 2 4 9 0 10 13 0 := Z 0 0 0 (V (U p841)) p4606
lemma p4608 : Aug 2 4 10 0 14 13 0 := Z 0 0 0 (V (U p211)) p4607
lemma p4609 : Aug 2 4 11 0 14 15 0 := Z 0 0 0 (V (U p841)) p4608
lemma p4610 : Aug 2 4 12 0 18 15 0 := Z 0 0 0 (V (U p211)) p4609
lemma p4611 : Aug 2 4 13 0 22 15 0 := Z 0 0 0 (V (U p211)) p4610
lemma p4612 : Aug 2 4 14 0 26 15 0 := Z 0 0 0 (V (U p211)) p4611
lemma p4613 : Aug 2 4 15 0 30 15 0 := Z 0 0 0 (V (U p211)) p4612
lemma p4614 : Aug 2 4 16 0 34 15 0 := Z 0 0 0 (V (U p211)) p4613
lemma p4615 : Aug 2 4 8 1 6 4 3 := Z 3 0 1 (V (U p140)) p3269
lemma p4616 : Aug 2 4 9 1 8 4 3 := Z 3 0 1 (V (U p2279)) p4615
lemma p4617 : Aug 2 4 10 1 8 5 3 := Z 3 0 1 (V (U p140)) p4616
lemma p4618 : Aug 2 4 11 1 8 6 3 := Z 3 0 1 (V (U p140)) p4617
lemma p4619 : Aug 2 4 12 1 8 7 3 := Z 3 0 1 (V (U p140)) p4618
lemma p4620 : Aug 2 4 13 1 8 8 3 := Z 3 0 1 (V (U p140)) p4619
lemma p4621 : Aug 2 4 14 1 8 9 3 := Z 3 0 1 (V (U p140)) p4620
lemma p4622 : Aug 2 4 15 1 8 10 3 := Z 3 0 1 (V (U p140)) p4621
lemma p4623 : Aug 2 4 8 1 20 3 0 := Z 0 1 0 (V (U p242)) p4409
lemma p4624 : Aug 2 4 10 1 23 5 0 := Z 0 0 1 (V (U p240)) p4623
lemma p4625 : Aug 2 4 12 1 26 7 0 := Z 0 0 1 (V (U p240)) p4624
lemma p4626 : Aug 2 4 14 1 29 9 0 := Z 0 0 1 (V (U p240)) p4625
lemma p4627 : Aug 1 4 13 0 8 11 0 := matrix_leaf (by decide)
lemma p4628 : Aug 2 4 8 0 14 9 0 := Z 0 0 0 (V (U p211)) p4605
lemma p4629 : Aug 2 4 9 0 18 9 0 := Z 0 0 0 (V (U p211)) p4628
lemma p4630 : Aug 2 4 10 0 22 9 0 := Z 0 0 0 (V (U p211)) p4629
lemma p4631 : Aug 2 4 11 0 26 9 0 := Z 0 0 0 (V (U p211)) p4630
lemma p4632 : Aug 2 4 12 0 30 9 0 := Z 0 0 0 (V (U p211)) p4631
lemma p4633 : Aug 1 4 11 0 8 9 0 := matrix_leaf (by decide)
lemma p4635 : Aug 4 4 8 0 3 5 12 := Z 12 0 0 (V (U p476)) p3329
lemma p4636 : Aug 4 4 9 0 3 6 12 := Z 12 0 0 (V (U p476)) p4635
lemma p4637 : Aug 4 4 10 0 3 7 12 := Z 12 0 0 (V (U p476)) p4636
lemma p4638 : Aug 4 4 11 0 3 8 12 := Z 12 0 0 (V (U p476)) p4637
lemma p4639 : Aug 2 4 7 0 18 5 0 := Z 0 0 0 (V (U p211)) p4347
lemma p4640 : Aug 2 4 6 1 14 1 1 := Z 1 0 1 (V (U p215)) p740
lemma p4641 : Aug 2 4 7 1 17 1 1 := Z 1 0 1 (V (U p215)) p4640
lemma p4642 : Aug 3 4 5 6 0 0 0 := Y 0 3 3 (U p987) (U p987)
lemma p4643 : Aug 3 4 7 6 0 3 0 := Z 0 0 6 (V (U p151)) p4642
lemma p4644 : Aug 4 4 6 0 1 5 12 := Z 12 0 0 (V (U p476)) p479
lemma p4645 : Aug 4 4 7 0 1 6 12 := Z 12 0 0 (V (U p476)) p4644
lemma p4646 : Aug 4 7 7 6 4 0 12 := Y 0 6 0 (U p4643) p4645
lemma p4647 : Aug 4 7 9 7 5 1 11 := Z 11 1 6 (V (U p4641)) p4646
lemma p4648 : Aug 4 7 11 7 10 1 11 := Z 11 0 7 (V (U p4639)) p4647
lemma p4649 : Aug 4 11 11 7 13 1 23 := Y 1 0 7 p4638 p4648
lemma p4650 : Aug 4 11 12 7 22 23 1 := Z 1 0 7 (V (U p4633)) (V p4649)
lemma p4651 : Aug 4 12 13 7 31 1 23 := Z 23 0 7 (V (U p4632)) (V p4650)
lemma p4652 : Aug 4 13 13 7 42 1 23 := Y 1 0 7 (U p4627) p4651
lemma p4653 : Aug 4 13 14 7 53 23 1 := Z 1 0 7 (V (U p4627)) (V p4652)
lemma p4654 : Aug 4 14 15 8 62 1 22 := Z 22 1 7 (V (U p4626)) (V p4653)
lemma p4655 : Aug 4 15 16 9 72 25 0 := Z 0 1 8 (V (U p4622)) (V p4654)
lemma p4656 : Aug 4 16 17 9 87 0 25 := Z 25 0 9 (V (U p4614)) (V p4655)
lemma p4657 : Aug 4 16 19 9 102 0 25 := Z 25 0 9 (V (U p4614)) p4656
lemma p4658 : Aug 2 2 12 0 6 6 2 := Z 2 0 0 (U (V (U p2))) p4468
lemma p4659 : Aug 2 2 13 0 6 7 2 := Z 2 0 0 (V (U p2)) p4658
lemma p4660 : Aug 2 2 14 0 6 8 2 := Z 2 0 0 (V (U p2)) p4659
lemma p4661 : Aug 2 2 15 0 6 9 2 := Z 2 0 0 (V (U p2)) p4660
lemma p4662 : Aug 1 2 14 0 14 7 0 := matrix_leaf (by decide)
lemma p4663 : Aug 2 2 13 0 5 8 2 := Z 2 0 0 (V (U p2)) p4469
lemma p4664 : Aug 2 2 14 0 5 9 2 := Z 2 0 0 (V (U p2)) p4663
lemma p4665 : Aug 2 12 12 3 18 6 9 := Y 6 1 2 p2274 p4295
lemma p4666 : Aug 2 12 13 3 24 6 9 := Z 9 0 3 (V (U p2267)) p4665
lemma p4667 : Aug 2 12 14 3 30 6 9 := Z 9 0 3 (V (U p2267)) p4666
lemma p4668 : Aug 2 14 14 3 35 6 11 := Y 6 0 3 p4664 p4667
lemma p4669 : Aug 2 14 15 3 42 6 11 := Z 11 0 3 (V (U p4662)) p4668
lemma p4670 : Aug 2 15 16 3 48 13 6 := Z 6 0 3 (V p4661) (V p4669)
lemma p4671 : Aug 2 2 9 0 3 15 0 := Z 0 0 0 (V (U p26)) p3945
lemma p4672 : Aug 2 2 10 0 3 17 0 := Z 0 0 0 (V (U p26)) p4671
lemma p4673 : Aug 2 2 11 0 3 19 0 := Z 0 0 0 (V (U p26)) p4672
lemma p4674 : Aug 2 2 12 0 3 21 0 := Z 0 0 0 (V (U p26)) p4673
lemma p4675 : Aug 2 2 13 0 3 23 0 := Z 0 0 0 (V (U p26)) p4674
lemma p4676 : Aug 2 2 14 0 3 25 0 := Z 0 0 0 (V (U p26)) p4675
lemma p4677 : Aug 2 2 12 1 2 9 1 := Z 1 0 1 (V (U p2)) p4427
lemma p4678 : Aug 2 6 8 1 15 2 5 := Z 5 0 1 (V (U p2277)) p4261
lemma p4679 : Aug 2 8 8 2 20 1 6 := Y 1 1 1 (U p2383) p4678
lemma p4680 : Aug 2 8 9 2 24 1 6 := Z 6 0 2 (V (U p2276)) p4679
lemma p4681 : Aug 2 8 10 2 28 1 6 := Z 6 0 2 (V (U p2276)) p4680
lemma p4682 : Aug 2 10 10 2 35 1 8 := Y 1 0 2 (U p4290) p4681
lemma p4683 : Aug 2 10 11 2 40 1 8 := Z 8 0 2 (V (U p2275)) p4682
lemma p4684 : Aug 2 10 12 2 45 1 8 := Z 8 0 2 (V (U p2275)) p4683
lemma p4685 : Aug 2 12 12 3 54 0 9 := Y 0 1 2 (U p4677) p4684
lemma p4686 : Aug 2 12 13 3 60 0 9 := Z 9 0 3 (V (U p2267)) p4685
lemma p4687 : Aug 2 12 14 3 66 0 9 := Z 9 0 3 (V (U p2267)) p4686
lemma p4688 : Aug 2 14 14 3 91 0 9 := Y 0 0 3 (U p4676) p4687
lemma p4689 : Aug 2 2 13 1 5 7 1 := Z 1 0 1 (V (U p2)) p2382
lemma p4690 : Aug 2 10 11 3 15 5 7 := Z 7 0 3 (V (U p2275)) p4298
lemma p4691 : Aug 2 10 12 3 20 5 7 := Z 7 0 3 (V (U p2275)) p4690
lemma p4692 : Aug 2 12 12 4 24 4 8 := Y 4 1 3 p4451 p4691
lemma p4693 : Aug 2 12 13 4 30 4 8 := Z 8 0 4 (V (U p2267)) p4692
lemma p4694 : Aug 2 13 14 5 35 9 3 := Z 3 1 4 (V p4689) (V p4693)
lemma p4695 : Aug 1 12 13 0 52 0 8 := matrix_leaf (by decide)
lemma p4696 : Aug 2 10 12 3 53 2 4 := Z 4 1 2 (V (U p2459)) p4065
lemma p4697 : Aug 2 12 12 4 60 1 5 := Y 1 1 3 (U p4451) p4696
lemma p4698 : Aug 2 8 10 5 12 2 3 := Z 3 1 4 (V (U p2178)) p2386
lemma p4699 : Aug 2 10 10 6 15 1 4 := Y 1 1 5 p2272 p4698
lemma p4700 : Aug 2 10 11 7 15 1 3 := Z 3 1 6 (V (U p2173)) p4699
lemma p4701 : Aug 2 11 11 7 22 1 3 := Y 1 0 7 (U p2418) p4700
lemma p4702 : Aug 2 11 12 7 28 1 3 := Z 3 0 7 (V (U p2417)) p4701
lemma p4703 : Aug 1 10 11 0 33 0 7 := matrix_leaf (by decide)
lemma p4704 : Aug 2 9 9 2 27 2 6 := Y 2 0 2 (U p4178) p2283
lemma p4705 : Aug 2 9 10 2 32 2 6 := Z 6 0 2 (V (U p4473)) p4704
lemma p4706 : Aug 2 10 10 2 40 2 6 := Y 2 0 2 (U p4060) p4705
lemma p4707 : Aug 1 9 10 0 27 7 0 := matrix_leaf (by decide)
lemma p4708 : Aug 2 8 8 1 16 3 7 := Y 3 0 1 p2316 p2281
lemma p4709 : Aug 2 8 9 1 22 7 3 := Z 3 0 1 (V (U p4019)) (V p4708)
lemma p4710 : Aug 2 7 8 4 19 2 0 := Z 0 0 4 (V (U p4090)) (V p4094)
lemma p4711 : Aug 2 5 5 3 5 1 1 := Y 1 0 3 (U p2346) p550
lemma p4712 : Aug 2 5 6 3 8 1 1 := Z 1 0 3 (V (U p2346)) p4711
lemma p4713 : Aug 5 5 6 5 4 6 5 := Z 5 0 5 (V (U p648)) (U p592)
lemma p4714 : Aug 5 6 7 8 5 6 3 := Z 3 3 5 (V (U p4712)) (V p4713)
lemma p4715 : Aug 6 7 7 9 8 4 8 := Y 4 1 8 (U p4261) (U p4714)
lemma p4716 : Aug 7 7 8 12 5 11 5 := Z 5 3 9 (V (U p4182)) (V (U p4715))
lemma p4717 : Aug 7 8 9 16 7 5 7 := Z 7 4 12 (V (U p4710)) (V p4716)
lemma p4718 : Aug 8 9 9 17 12 6 10 := Y 6 1 16 (U p4709) (U p4717)
lemma p4719 : Aug 9 9 10 19 8 16 10 := Z 10 2 17 (V (U p4704)) (V (U p4718))
lemma p4720 : Aug 9 10 10 19 23 8 10 := Y 8 0 19 (U p4707) (U p4719)
lemma p4721 : Aug 10 10 11 21 12 14 21 := Z 21 2 19 (V (U p4706)) (U (V (U p4720)))
lemma p4722 : Aug 10 11 11 21 14 12 28 := Y 12 0 21 (U p4703) (U p4721)
lemma p4723 : Aug 10 11 12 21 14 35 12 := Z 12 0 21 (V (U p4703)) (V p4722)
lemma p4724 : Aug 11 12 12 28 36 7 15 := Y 7 7 21 (U p4702) (U p4723)
lemma p4725 : Aug 12 12 13 32 8 20 32 := Z 32 4 28 (V (U p4697)) (V (U p4724))
lemma p4726 : Aug 12 13 13 32 8 20 40 := Y 20 0 32 (U p4695) p4725
lemma p4727 : Aug 12 13 14 32 8 48 20 := Z 20 0 32 (V (U p4695)) (V p4726)
lemma p4728 : Aug 13 14 14 37 57 3 23 := Y 3 5 32 (U p4694) (U p4727)
lemma p4729 : Aug 14 14 15 40 3 32 54 := Z 54 3 37 (V (U p4688)) (V (U p4728))
lemma p4730 : Aug 14 15 16 48 3 58 24 := Z 24 8 40 (V (U p2396)) (V p4729)
lemma p4731 : Aug 15 16 16 51 71 0 30 := Y 0 3 48 (U p4670) (U p4730)
lemma p4732 : Aug 16 16 17 53 0 43 69 := Z 69 2 51 (V (U p4602)) (V (U p4731))
lemma p4733 : Aug 16 16 19 55 0 56 67 := Z 67 2 53 (V (U p4602)) p4732
lemma p4734 : Aug 16 19 20 64 0 92 47 := Z 47 9 55 (V (U p4657)) (V p4733)
lemma p4735 : Aug 16 20 21 66 0 60 90 := Z 90 2 64 (V (U p4604)) (V p4734)
lemma p4736 : Aug 16 21 21 66 0 60 100 := Y 60 0 66 (U p4568) p4735
lemma p4737 : Aug 16 21 28 88 0 80 78 := Z 78 22 66 (V (U p4567)) p4736
lemma p4738 : M 52 16 21 162 4 0 149 1 0 0 20 := I 4 74 88 p4511 (N 1 24 0 20 (U (V p4737)))
lemma p4739 : M 52 16 41 311 12 0 0 1 0 0 0 := K 0 149 162 p4327 p4738
lemma p4740 : M 2 2 4 1 1 1 0 0 0 0 0 := K 0 0 1 p163 (N 0 0 0 2 (V (U p5)))
lemma p4741 : M 2 4 4 1 3 1 2 0 0 0 0 := J 1 1 0 p4740 (N 0 0 2 0 p115)
lemma p4742 : M 2 8 4 1 11 1 4 0 0 0 0 := J 1 1 0 p4741 (N 0 0 4 0 p770)
lemma p4743 : Aug 2 6 8 1 25 4 1 := Z 1 0 1 (V (U p2483)) p4299
lemma p4744 : M 2 8 10 2 36 2 3 0 0 0 0 := K 3 1 1 p4742 (N 0 0 0 4 (V p4743))
lemma p4745 : M 2 16 10 4 65 0 8 0 0 0 0 := J 0 2 2 p4744 (N 0 0 8 0 p4487)
lemma p4746 : Aug 2 6 6 1 12 1 5 := Y 1 0 1 (U p2278) p3261
lemma p4747 : Aug 2 6 7 1 15 1 5 := Z 5 0 1 (V (U p2277)) p4746
lemma p4748 : Aug 2 6 8 1 18 1 5 := Z 5 0 1 (V (U p2277)) p4747
lemma p4749 : Aug 2 8 8 2 24 0 6 := Y 0 1 1 (U p2175) p4748
lemma p4750 : Aug 2 8 9 2 28 0 6 := Z 6 0 2 (V (U p2276)) p4749
lemma p4751 : Aug 2 8 10 2 32 0 6 := Z 6 0 2 (V (U p2276)) p4750
lemma p4752 : Aug 2 10 10 2 40 0 8 := Y 0 0 2 (U p4050) p4751
lemma p4753 : Aug 2 10 12 2 48 10 0 := Z 0 0 2 (V (U p4050)) (V p4752)
lemma p4754 : Aug 2 10 13 2 57 10 0 := Z 0 0 2 (V (U p4069)) p4753
lemma p4755 : Aug 2 10 14 2 66 10 0 := Z 0 0 2 (V (U p4069)) p4754
lemma p4756 : Aug 2 10 15 2 75 10 0 := Z 0 0 2 (V (U p4069)) p4755
lemma p4757 : Aug 2 10 16 2 84 10 0 := Z 0 0 2 (V (U p4069)) p4756
lemma p4758 : M 2 16 20 6 149 0 6 0 0 0 0 := K 6 4 2 p4745 (N 0 0 0 10 (V p4757))
lemma p4759 : Aug 1 2 16 0 12 10 0 := matrix_leaf (by decide)
lemma p4760 : Aug 1 2 16 0 6 13 0 := matrix_leaf (by decide)
lemma p4761 : Aug 1 2 15 0 12 9 0 := matrix_leaf (by decide)
lemma p4762 : Aug 1 2 15 0 6 12 0 := matrix_leaf (by decide)
lemma p4763 : Aug 1 2 14 0 6 11 0 := matrix_leaf (by decide)
lemma p4764 : Aug 1 2 13 0 6 10 0 := matrix_leaf (by decide)
lemma p4765 : Aug 2 10 12 5 30 1 5 := Z 5 0 5 (V (U p2275)) p2389
lemma p4766 : Aug 2 12 12 6 36 0 6 := Y 0 1 5 (U p2382) p4765
lemma p4767 : Aug 2 12 13 6 42 0 6 := Z 6 0 6 (V (U p2267)) p4766
lemma p4768 : Aug 2 13 13 6 52 0 6 := Y 0 0 6 (U p4764) p4767
lemma p4769 : Aug 2 13 14 6 59 0 6 := Z 6 0 6 (V (U p2163)) p4768
lemma p4770 : Aug 2 14 14 6 70 0 6 := Y 0 0 6 (U p4763) p4769
lemma p4771 : Aug 2 14 15 6 78 0 6 := Z 6 0 6 (V (U p2162)) p4770
lemma p4772 : Aug 2 15 15 6 90 0 6 := Y 0 0 6 (U p4762) p4771
lemma p4773 : Aug 2 15 16 6 99 0 6 := Z 6 0 6 (V (U p4761)) p4772
lemma p4774 : Aug 2 16 16 6 112 0 6 := Y 0 0 6 (U p4760) p4773
lemma p4775 : Aug 2 16 17 6 122 0 6 := Z 6 0 6 (V (U p4759)) p4774
lemma p4776 : Aug 2 16 18 6 132 0 6 := Z 6 0 6 (V (U p4759)) p4775
lemma p4777 : Aug 2 16 19 6 142 0 6 := Z 6 0 6 (V (U p4759)) p4776
lemma p4778 : Aug 2 16 20 6 152 0 6 := Z 6 0 6 (V (U p4759)) p4777
lemma p4779 : Aug 2 16 21 6 162 0 6 := Z 6 0 6 (V (U p4759)) p4778
lemma p4780 : M 2 16 41 12 311 0 0 0 0 0 0 := K 0 6 6 p4758 (N 0 0 0 20 p4779)
lemma p4781 : Aug 16 41 54 325 0 0 0 := (V (U (combine (by decide) p4739 p4780)))
lemma p4782 : Aug 4 5 8 2 18 10 1 := Z 1 1 1 (V (U p1580)) (V (U p1580))
lemma p4783 : Aug 5 5 8 3 7 17 4 := Z 4 3 0 (V (U p1387)) (V p2154)
lemma p4784 : Aug 5 8 9 5 17 5 15 := Z 15 2 3 (V (U p4782)) (V p4783)
lemma p4785 : Aug 4 5 8 1 23 9 1 := Z 1 1 0 (V (U p1775)) (V (U p1423))
lemma p4787 : Aug 5 5 5 0 3 7 15 := Z 15 0 0 (V (U p815)) (V (U p3989))
lemma p4788 : Aug 5 5 8 2 10 22 1 := Z 1 2 0 (V (U p1653)) (V (U p4787))
lemma p4789 : Aug 5 8 9 3 19 2 21 := Z 21 1 2 (V (U p4785)) (V p4788)
lemma p4790 : Aug 8 9 10 8 7 36 14 := Z 14 5 3 (V (U p4784)) (V (U p4789))
lemma p4791 : Aug 4 5 8 2 13 14 1 := Z 1 1 1 (V (U p1580)) (V (U p1702))
lemma p4792 : Aug 4 5 5 1 7 6 6 := Y 6 0 1 (U p1123) (U p1065)
lemma p4793 : Aug 4 5 5 1 7 5 7 := Y 5 0 1 (U p620) (U p618)
lemma p4794 : Aug 5 5 8 2 11 13 6 := Z 6 1 1 (V (U p4792)) (V (U p4793))
lemma p4795 : Aug 5 8 9 4 25 7 11 := Z 11 2 2 (V (U p4791)) (V p4794)
lemma p4796 : Aug 5 5 8 2 13 19 1 := Z 1 1 1 (U (V (U p1655))) (V (U p1704))
lemma p4797 : Aug 5 8 9 3 26 1 18 := Z 18 1 2 (V (U p3631)) (V p4796)
lemma p4798 : Aug 8 9 10 7 8 29 22 := Z 22 4 3 (V (U p4795)) (V (U p4797))
lemma p4799 : Aug 9 10 16 15 65 36 0 := Z 0 8 7 (V (U p4790)) (V (U p4798))
lemma p4800 : Aug 4 5 8 1 18 13 1 := Z 1 1 0 (V (U p1775)) (V (U p2641))
lemma p4801 : Aug 5 5 8 1 14 18 3 := Z 3 1 0 (V (U p1405)) (V (U p3140))
lemma p4802 : Aug 5 8 9 2 27 4 17 := Z 17 1 1 (V (U p4800)) (V p4801)
lemma p4803 : Aug 8 9 10 5 5 35 24 := Z 24 3 2 (V (U p4797)) (V (U p4802))
lemma p4804 : Aug 9 10 16 10 70 48 0 := Z 0 5 5 (V (U p4803)) (V (U p4803))
lemma p4805 : Aug 10 16 18 25 84 0 55 := Z 55 15 10 (V (U p4799)) (V (U p4804))
lemma p4806 : Aug 4 5 8 1 16 13 2 := Z 2 1 0 (V (U p1580)) (V (U p3228))
lemma p4807 : Aug 2 4 5 1 7 3 1 := Z 1 0 1 (V (U p145)) (V p135)
lemma p4808 : Aug 4 5 5 2 4 6 6 := Y 6 1 1 (U p4807) (U p1577)
lemma p4809 : Aug 5 5 8 4 11 13 2 := Z 2 2 2 (V (U p4808)) (V (U p1066))
lemma p4810 : Aug 5 8 9 5 24 4 12 := Z 12 1 4 (V (U p4806)) (V p4809)
lemma p4811 : Aug 2 4 6 1 0 5 3 := Z 3 1 0 (V p252) (V p289)
lemma p4812 : Aug 4 6 8 1 23 14 0 := Z 0 1 0 (V (U p4811)) (V p1108)
lemma p4813 : Aug 6 8 9 3 26 3 21 := Z 21 1 2 (V (U p4812)) (V (U p3105))
lemma p4814 : Aug 8 9 11 8 7 33 21 := Z 21 5 3 (V (U p4810)) (V (U p4813))
lemma p4815 : Aug 4 4 5 0 5 10 4 := Z 4 0 0 (V (U p197)) (V (U p275))
lemma p4816 : Aug 4 5 8 1 17 9 4 := Z 4 1 0 (V (U p1633)) (V (U p4815))
lemma p4817 : Aug 5 5 8 2 16 16 1 := Z 1 1 1 (V (U p1655)) (U (V (U p1655)))
lemma p4818 : Aug 5 8 9 3 25 5 15 := Z 15 1 2 (V (U p4816)) (V p4817)
lemma p4819 : Aug 4 6 8 2 22 12 0 := Z 0 1 1 (V (U p2665)) (V (U p2665))
lemma p4820 : Aug 6 8 9 4 24 3 20 := Z 20 2 2 (V (U p4819)) (V (U p3105))
lemma p4821 : Aug 8 9 11 7 8 35 21 := Z 21 3 4 (V (U p4818)) (V (U p4820))
lemma p4822 : Aug 9 11 16 15 68 42 0 := Z 0 8 7 (V (U p4814)) (V (U p4821))
lemma p4823 : Aug 4 6 8 2 19 10 3 := Z 3 1 1 (V (U p1820)) (V (U p3647))
lemma p4824 : Aug 2 3 4 0 5 5 0 := Z 0 0 0 (V (U p25)) (V p1308)
lemma p4825 : Aug 3 4 5 0 8 3 5 := Z 5 0 0 (V (U p4824)) (V p183)
lemma p4826 : Aug 4 5 6 1 4 10 7 := Z 7 1 0 (V (U p1577)) (V (U p4825))
lemma p4827 : Aug 5 6 8 3 18 14 2 := Z 2 2 1 (V (U p3189)) (V (U p4826))
lemma p4828 : Aug 6 8 9 5 24 5 16 := Z 16 2 3 (V (U p4823)) (V (U p4827))
lemma p4829 : Aug 8 9 11 10 9 28 19 := Z 19 5 5 (V (U p4810)) (V (U p4828))
lemma p4830 : Aug 4 5 8 2 19 6 3 := Z 3 0 2 (V (U p4815)) (V (U p422))
lemma p4831 : Aug 5 8 9 4 19 4 17 := Z 17 2 2 (V (U p4830)) (V p4796)
lemma p4832 : Aug 5 6 8 3 21 10 3 := Z 3 2 1 (V (U p444)) (V (U p1829))
lemma p4833 : Aug 6 8 9 5 18 6 19 := Z 19 2 3 (V (U p3411)) (V (U p4832))
lemma p4834 : Aug 8 9 11 9 10 36 14 := Z 14 4 5 (V (U p4831)) (V (U p4833))
lemma p4835 : Aug 9 11 16 19 64 33 0 := Z 0 10 9 (V (U p4829)) (V (U p4834))
lemma p4836 : Aug 11 16 18 34 75 0 49 := Z 49 15 19 (V (U p4822)) (V (U p4835))
lemma p4837 : Aug 16 18 21 59 0 104 50 := Z 50 25 34 (V (U p4805)) (V (U p4836))
lemma p4838 : Aug 4 5 8 2 17 6 4 := Z 4 1 1 (V (U p628)) (V (U p1649))
lemma p4839 : Aug 5 5 8 2 15 17 1 := Z 1 2 0 (V (U p1653)) (U (V (U p650)))
lemma p4840 : Aug 5 8 9 4 21 5 15 := Z 15 2 2 (V (U p4838)) (V p4839)
lemma p4841 : Aug 6 8 9 4 21 3 22 := Z 22 2 2 (V (U p3408)) (V (U p3452))
lemma p4842 : Aug 8 9 11 8 8 37 17 := Z 17 4 4 (V (U p4840)) (V (U p4841))
lemma p4843 : Aug 9 11 16 16 74 34 0 := Z 0 8 8 (V (U p4842)) (V (U p4842))
lemma p4844 : Aug 5 5 8 2 14 18 1 := Z 1 1 1 (V (U p1655)) (V (U p1655))
lemma p4845 : Aug 5 8 9 4 24 2 16 := Z 16 2 2 (V (U p4782)) (V p4844)
lemma p4846 : Aug 4 4 6 0 0 15 6 := Z 6 0 0 (V (U p842)) (V p3509)
lemma p4847 : Aug 4 6 8 0 27 14 0 := Z 0 0 0 (V (U p4846)) (V (U p307))
lemma p4848 : Aug 2 4 5 0 6 1 5 := Z 5 0 0 (V p297) (V p330)
lemma p4849 : Aug 4 5 6 1 2 14 5 := Z 5 0 1 (V (U p4848)) (V p1687)
lemma p4850 : Aug 5 6 8 1 26 13 2 := Z 2 1 0 (V (U p4849)) (V (U p2642))
lemma p4851 : Aug 6 8 9 1 27 2 26 := Z 26 0 1 (V (U p4847)) (V (U p4850))
lemma p4852 : Aug 8 9 11 5 4 42 23 := Z 23 4 1 (V (U p4845)) (V (U p4851))
lemma p4853 : Aug 5 5 8 1 16 16 3 := Z 3 1 0 (U (V (U p1385))) (V (U p3140))
lemma p4854 : Aug 5 8 9 2 29 5 15 := Z 15 1 1 (V (U p4806)) (V p4853)
lemma p4855 : Aug 2 5 6 0 21 0 3 := Z 3 0 0 (V (U p643)) (V p3897)
lemma p4856 : Aug 3 5 6 1 20 0 3 := X 20 1 0 p1390 p4855
lemma p4857 : Aug 3 6 8 1 25 9 0 := Z 0 0 1 (V (U p1316)) (V p4856)
lemma p4858 : Aug 2 3 6 0 0 6 3 := Z 3 0 0 p232 p232
lemma p4859 : Aug 2 6 6 1 0 5 5 := Y 5 1 0 p3891 p4858
lemma p4860 : Aug 6 6 8 1 20 25 0 := Z 0 1 0 (V (U p4859)) (V (U p1217))
lemma p4861 : Aug 6 8 9 2 29 0 24 := Z 24 1 1 (V (U p4857)) (V p4860)
lemma p4862 : Aug 8 9 11 4 5 39 27 := Z 27 2 2 (V (U p4854)) (V (U p4861))
lemma p4863 : Aug 9 11 16 9 81 50 0 := Z 0 5 4 (V (U p4852)) (V (U p4862))
lemma p4864 : Aug 11 16 18 25 84 0 65 := Z 65 16 9 (V (U p4843)) (V (U p4863))
lemma p4865 : Aug 16 18 21 50 0 120 59 := Z 59 25 25 (V (U p4805)) (V (U p4864))
lemma p4866 : Aug 16 18 42 109 0 224 0 := Z 0 59 50 p4837 p4865
lemma p4867 : Aug 4 5 8 2 4 10 8 := Z 8 1 1 (V p1580) (V p1580)
lemma p4868 : Aug 4 4 5 0 4 11 4 := Z 4 0 0 (V (U p197)) (V (U p229))
lemma p4869 : Aug 4 5 8 1 5 9 10 := Z 10 1 0 (V p1775) (V p4868)
lemma p4870 : Aug 5 8 8 3 19 3 18 := Y 3 2 1 (U p4867) (U p4869)
lemma p4871 : Aug 8 8 10 6 6 36 16 := Z 16 3 3 (V (U p4870)) (V (U p4870))
lemma p4872 : Aug 4 5 8 1 3 17 6 := Z 6 1 0 (V p1661) (V p3228)
lemma p4873 : Aug 4 5 8 0 4 8 13 := Z 13 0 0 (V p1423) (V p1423)
lemma p4874 : Aug 5 8 8 1 25 3 19 := Y 3 1 0 (U p4872) (U p4873)
lemma p4875 : Aug 4 5 8 3 5 11 5 := Z 5 2 1 (V p283) (V p1633)
lemma p4876 : Aug 4 5 8 2 6 10 7 := Z 7 1 1 (V p3188) (V p3188)
lemma p4877 : Aug 5 8 8 5 21 3 12 := Y 3 3 2 (U p4875) (U p4876)
lemma p4878 : Aug 8 8 10 6 6 31 20 := Z 20 1 5 (V (U p4874)) (V (U p4877))
lemma p4879 : Aug 8 10 16 12 67 36 0 := Z 0 6 6 (V (U p4871)) (V (U p4878))
lemma p4880 : Aug 4 5 8 0 18 16 1 := Z 1 0 0 (V (U p1762)) (V (U p1762))
lemma p4881 : Aug 4 8 10 2 31 2 14 := Z 14 0 2 (V p4880) (V p4791)
lemma p4882 : Aug 4 6 8 3 18 12 0 := Z 0 2 1 (V (U p1745)) (V (U p1719))
lemma p4883 : Aug 6 8 10 8 25 3 13 := Z 13 3 5 (V (U p4882)) (V p3475)
lemma p4884 : Aug 8 10 10 10 5 23 27 := Y 23 2 8 (U p4881) (U p4883)
lemma p4889 : Aug 10 10 16 15 45 64 0 := Z 0 10 5 (V (U p4884)) (V (U p4372))
lemma p4890 : Aug 10 16 18 27 81 0 52 := Z 52 12 15 (V (U p4879)) (V p4889)
lemma p4891 : Aug 5 5 8 4 8 16 2 := Z 2 2 2 (V (U p621)) (V (U p621))
lemma p4892 : Aug 5 8 9 6 18 3 14 := Z 14 2 4 (V (U p4782)) (V p4891)
lemma p4893 : Aug 8 9 11 10 9 34 14 := Z 14 6 4 (V (U p4892)) (V (U p3412))
lemma p4894 : Aug 9 11 16 19 70 28 0 := Z 0 10 9 (V (U p4893)) (V (U p4834))
lemma p4895 : Aug 3 5 8 0 19 11 1 := Z 1 0 0 (V (U p1803)) (V p809)
lemma p4896 : Aug 5 8 9 1 34 1 18 := Z 18 0 1 (V (U p4895)) (V p3646)
lemma p4897 : Aug 4 4 6 0 3 9 8 := Z 8 0 0 (V (U p1558)) (V (U p313))
lemma p4898 : Aug 4 6 8 1 19 14 2 := Z 2 1 0 (V (U p1719)) (V (U p4897))
lemma p4899 : Aug 5 6 8 2 18 18 1 := Z 1 1 1 (V (U p1723)) (V (U p1723))
lemma p4900 : Aug 6 8 9 3 32 3 17 := Z 17 1 2 (V (U p4898)) (V (U p4899))
lemma p4901 : Aug 8 9 11 4 4 35 31 := Z 31 1 3 (V (U p4896)) (V (U p4900))
lemma p4902 : Aug 4 5 8 1 19 9 3 := Z 3 1 0 (V (U p3188)) (V (U p4868))
lemma p4903 : Aug 5 8 9 3 23 4 17 := Z 17 1 2 (V (U p4902)) (V p4844)
lemma p4904 : Aug 4 6 8 0 30 12 0 := Z 0 0 0 (V (U p4846)) (V (U p4846))
lemma p4907 : Aug 5 6 8 1 29 13 0 := Z 0 1 0 (V (U p1734)) (V p4549)
lemma p4908 : Aug 6 8 9 1 25 0 29 := Z 29 0 1 (V (U p4904)) (V (U p4907))
lemma p4909 : Aug 8 9 11 4 4 46 22 := Z 22 3 1 (V (U p4903)) (V (U p4908))
lemma p4910 : Aug 9 11 16 8 81 53 0 := Z 0 4 4 (V (U p4901)) (V (U p4909))
lemma p4911 : Aug 11 16 18 27 81 0 62 := Z 62 19 8 (V (U p4894)) (V (U p4910))
lemma p4912 : Aug 16 18 21 54 0 114 54 := Z 54 27 27 (V (U p4890)) (V (U p4911))
lemma p4913 : Aug 5 5 8 4 9 15 2 := Z 2 2 2 (V (U p1066)) (V (U p621))
lemma p4914 : Aug 5 8 9 5 22 3 14 := Z 14 1 4 (V (U p4800)) (V p4913)
lemma p4915 : Aug 5 5 5 0 4 6 15 := Z 15 0 0 (V (U p3988)) (V (U p3989))
lemma p4916 : Aug 5 5 8 1 12 20 3 := Z 3 1 0 (U (V (U p1385))) (V (U p4915))
lemma p4917 : Aug 5 8 9 2 25 3 19 := Z 19 1 1 (V (U p3631)) (V p4916)
lemma p4918 : Aug 8 9 10 7 6 33 20 := Z 20 5 2 (V (U p4914)) (V (U p4917))
lemma p4922 : Aug 5 5 8 2 11 21 1 := Z 1 1 1 (V (U p1655)) (V (U p1704))
lemma p4923 : Aug 5 8 9 2 23 2 21 := Z 21 0 2 (V (U p3993)) (V p4922)
lemma p4924 : Aug 8 9 10 6 7 36 19 := Z 19 2 4 (V (U p4923)) (V (U p4840))
lemma p4925 : Aug 9 10 16 13 69 39 0 := Z 0 7 6 (V (U p4918)) (V (U p4924))
lemma p4926 : Aug 5 8 10 4 28 2 16 := Z 16 2 2 (V p4844) (V p4844)
lemma p4927 : Aug 4 5 8 0 21 12 2 := Z 2 0 0 (V (U p1423)) (V (U p2641))
lemma p4928 : Aug 2 5 8 0 21 6 1 := Z 1 0 0 (V p3778) (V p1654)
lemma p4929 : Aug 5 6 8 1 19 20 1 := Y 20 0 1 (U p4928) (U p3631)
lemma p4930 : Aug 5 8 10 1 31 3 20 := Z 20 0 1 (V (U p4927)) (V p4929)
lemma p4931 : Aug 8 10 10 5 5 27 36 := Y 27 4 1 (U p4926) (U p4930)
lemma p4932 : Aug 10 10 16 10 54 72 0 := Z 0 5 5 (V (U p4931)) (V (U p4931))
lemma p4933 : Aug 10 16 19 23 93 0 59 := Z 59 13 10 (V (U p4925)) (V p4932)
lemma p4934 : Aug 5 5 8 3 12 12 4 := Z 4 3 0 (U (V (U p1387))) (V (U p2951))
lemma p4935 : Aug 5 8 9 5 26 5 10 := Z 10 2 3 (V (U p4791)) (V p4934)
lemma p4936 : Aug 4 6 8 2 20 12 1 := Z 1 1 1 (V (U p1719)) (V (U p1719))
lemma p4937 : Aug 6 8 9 4 27 3 18 := Z 18 2 2 (V (U p4936)) (V (U p4145))
lemma p4938 : Aug 8 9 11 9 8 28 22 := Z 22 5 4 (V (U p4935)) (V (U p4937))
lemma p4939 : Aug 5 5 8 4 5 19 2 := Z 2 2 2 (V (U p1047)) (V (U p978))
lemma p4940 : Aug 5 8 9 4 17 3 19 := Z 19 0 4 (V (U p3993)) (V p4939)
lemma p4941 : Aug 6 8 9 4 17 6 22 := Z 22 2 2 (V (U p3408)) (V (U p3449))
lemma p4942 : Aug 8 9 11 8 9 41 13 := Z 13 4 4 (V (U p4940)) (V (U p4941))
lemma p4943 : Aug 9 11 16 17 69 35 0 := Z 0 9 8 (V (U p4938)) (V (U p4942))
lemma p4944 : Aug 5 8 10 3 29 4 16 := Z 16 2 1 (V p4839) (V p4801)
lemma p4945 : Aug 8 10 11 7 7 36 25 := Z 25 3 4 (V (U p4944)) (V (U p3108))
lemma p4946 : Aug 10 11 16 14 72 50 0 := Z 0 7 7 (V (U p4945)) (V (U p4945))
lemma p4947 : Aug 11 16 19 31 85 0 55 := Z 55 17 14 (V (U p4943)) (V (U p4946))
lemma p4948 : Aug 16 19 21 54 0 114 62 := Z 62 23 31 (V (U p4933)) (V (U p4947))
lemma p4949 : Aug 16 21 37 108 0 116 60 := Z 60 54 54 (V p4912) (V p4948)
lemma p4950 : Aug 4 5 8 2 5 6 10 := Z 10 0 2 (V p4309) (V p977)
lemma p4951 : Aug 4 5 8 2 5 14 5 := Z 5 1 1 (V p1649) (V p1661)
lemma p4952 : Aug 5 8 8 4 20 3 15 := Y 3 2 2 (U p4950) (U p4951)
lemma p4953 : Aug 5 8 8 4 20 2 16 := Y 2 2 2 (U p4867) (U p4867)
lemma p4954 : Aug 8 8 10 8 5 31 16 := Z 16 4 4 (V (U p4952)) (V (U p4953))
lemma p4955 : Aug 4 4 8 0 4 14 7 := Z 7 0 0 p1531 p1531
lemma p4956 : Aug 4 8 8 2 25 2 13 := Y 2 0 2 (U p4955) (U p764)
lemma p4957 : Aug 4 6 8 0 4 16 10 := Z 10 0 0 (V p2757) (V p2757)
lemma p4958 : Aug 6 8 8 1 26 3 23 := Y 3 1 0 (U p3565) (U p4957)
lemma p4959 : Aug 8 8 10 3 5 36 24 := Z 24 2 1 (V (U p4956)) (V (U p4958))
lemma p4960 : Aug 8 10 16 11 10 40 28 := Z 28 8 3 (V p4954) (V p4959)
lemma p4961 : Aug 4 4 8 2 3 8 7 := Z 7 0 2 p843 p347
lemma p4962 : Aug 4 8 8 2 19 3 15 := Y 3 0 2 (U p908) (U p4961)
lemma p4963 : Aug 4 6 8 2 6 8 11 := Z 11 1 1 (V p2753) (V p2753)
lemma p4964 : Aug 4 6 8 1 7 10 11 := Z 11 1 0 (V p1820) (V p506)
lemma p4965 : Aug 6 8 8 3 18 5 22 := Y 5 2 1 (U p4963) (U p4964)
lemma p4966 : Aug 8 8 10 5 8 37 16 := Z 16 2 3 (V (U p4962)) (V (U p4965))
lemma p4967 : Aug 4 4 8 0 3 13 8 := Z 8 0 0 p505 p520
lemma p4968 : Aug 4 4 4 2 0 4 7 := Y 4 0 2 (U p842) (U p410)
lemma p4969 : Aug 4 4 8 2 1 10 7 := Z 7 0 2 p843 p4968
lemma p4970 : Aug 4 8 8 2 23 1 15 := Y 1 0 2 (U p4967) (U p4969)
lemma p4971 : Aug 8 8 10 5 3 37 20 := Z 20 2 3 (V (U p4970)) (V (U p3520))
lemma p4972 : Aug 8 10 16 10 11 36 32 := Z 32 5 5 (V p4966) (V p4971)
lemma p4973 : Aug 10 16 16 21 76 0 60 := Y 0 11 10 (U p4960) (U p4972)
lemma p4974 : Aug 4 5 8 4 6 4 7 := Z 7 2 2 (V p422) (V p422)
lemma p4975 : Aug 4 5 8 3 7 11 4 := Z 4 2 1 (V p299) (V p1649)
lemma p4976 : Aug 5 8 8 7 15 3 11 := Y 3 4 3 (U p4974) (U p4975)
lemma p4977 : Aug 4 4 6 2 4 11 2 := Z 2 0 2 (V (U p229)) (V (U p136))
lemma p4978 : Aug 4 6 8 3 7 6 10 := Z 10 2 1 (V p4977) (V p2753)
lemma p4979 : Aug 4 6 8 3 7 10 7 := Z 7 2 1 (V p1367) (V p1532)
lemma p4980 : Aug 6 8 8 6 16 4 17 := Y 4 3 3 (U p4978) (U p4979)
lemma p4981 : Aug 8 8 11 13 7 28 9 := Z 9 7 6 (V (U p4976)) (V (U p4980))
lemma p4982 : Aug 4 5 8 1 4 13 8 := Z 8 1 0 (V p3188) (V p1762)
lemma p4983 : Aug 5 8 8 2 26 3 16 := Y 3 1 1 (U p4982) (U p4982)
lemma p4984 : Aug 4 6 8 0 4 12 13 := Z 13 0 0 (V p3516) (V p3516)
lemma p4985 : Aug 6 8 8 0 28 4 23 := Y 4 0 0 (U p4984) (U p4957)
lemma p4986 : Aug 8 8 11 2 7 39 26 := Z 26 2 0 (V (U p4983)) (V (U p4985))
lemma p4987 : Aug 8 11 16 15 14 35 26 := Z 26 13 2 (V p4981) (V p4986)
lemma p4988 : Aug 3 4 4 0 7 2 5 := Y 2 0 0 (U p610) (U p237)
lemma p4989 : Aug 4 4 5 1 3 7 6 := Z 6 1 0 (V (U p357)) (V (U p4988))
lemma p4990 : Aug 4 5 8 2 7 11 6 := Z 6 1 1 (V p1633) (V p4989)
lemma p4991 : Aug 5 8 8 4 17 5 15 := Y 5 2 2 (U p3786) (U p4990)
lemma p4992 : Aug 4 6 8 2 7 10 9 := Z 9 1 1 (V p3395) (V p1719)
lemma p4993 : Aug 4 4 6 0 5 13 4 := Z 4 0 0 (V (U p275)) (V (U p229))
lemma p4994 : Aug 4 6 8 1 8 8 12 := Z 12 1 0 (V p2753) (V p4993)
lemma p4995 : Aug 6 8 8 3 18 6 21 := Y 6 2 1 (U p4992) (U p4994)
lemma p4996 : Aug 8 8 11 7 11 36 14 := Z 14 4 3 (V (U p4991)) (V (U p4995))
lemma p4997 : Aug 4 5 8 1 2 13 9 := Z 9 1 0 (V p1580) (V p291)
lemma p4998 : Aug 5 8 8 1 25 2 20 := Y 2 1 0 (U p4997) (U p1201)
lemma p4999 : Aug 4 6 8 3 5 10 8 := Z 8 2 1 (V p1142) (V p1719)
lemma p5000 : Aug 6 8 8 6 20 2 16 := Y 2 3 3 (U p4999) (U p4999)
lemma p5001 : Aug 8 8 11 7 4 36 19 := Z 19 1 6 (V (U p4998)) (V (U p5000))
lemma p5002 : Aug 8 11 16 14 15 33 29 := Z 29 7 7 (V p4996) (V p5001)
lemma p5003 : Aug 11 16 16 29 68 0 55 := Y 0 15 14 (U p4987) (U p5002)
lemma p5004 : Aug 16 16 21 50 0 115 47 := Z 47 21 29 (V (U p4973)) (V (U p5003))
lemma p5005 : Aug 3 4 7 6 4 0 0 := Z 0 3 3 (V p156) p235
lemma p5006 : Aug 4 7 7 7 0 3 9 := Y 3 6 1 (U p5005) p3510
lemma p5007 : Aug 1 7 7 0 7 0 6 := matrix_leaf (by decide)
lemma p5008 : Aug 3 3 7 0 5 9 3 := Z 3 0 0 (V p451) p183
lemma p5009 : Aug 3 7 7 0 7 9 9 := Y 9 0 0 p5008 p3491
lemma p5010 : Aug 4 7 7 0 7 9 15 := X 7 0 0 p5007 p5009
lemma p5011 : Aug 7 7 8 7 18 18 0 := Z 0 7 0 (U (V (U p5006))) (V (U p5010))
lemma p5012 : Aug 7 7 8 0 18 30 7 := Z 7 0 0 (V (U p5010)) (V (U p5010))
lemma p5013 : Aug 7 7 16 7 36 48 0 := Z 0 7 0 p5011 p5012
lemma p5014 : Aug 3 4 7 4 7 2 1 := Z 1 3 1 (V p182) p1141
lemma p5015 : Aug 4 4 7 4 1 7 4 := Z 4 2 2 (V (U p239)) p315
lemma p5016 : Aug 4 7 7 8 3 3 5 := Y 3 4 4 (U p5014) p5015
lemma p5017 : Aug 4 7 7 1 10 3 17 := Y 3 1 0 (U p2011) p3329
lemma p5018 : Aug 7 7 8 9 6 22 2 := Z 2 8 1 (V (U p5016)) (V (U p5017))
lemma p5019 : Aug 3 4 7 0 7 0 9 := Z 9 0 0 (V p3075) p1130
lemma p5020 : Aug 4 7 7 1 3 6 18 := Y 6 0 1 (U p5019) p2012
lemma p5021 : Aug 7 7 8 2 19 29 2 := Z 2 1 1 (U (V (U p522))) (V (U p5020))
lemma p5022 : Aug 7 8 14 11 25 4 20 := Z 20 9 2 (V p5018) (V p5021)
lemma p5023 : Aug 4 7 7 1 10 9 11 := Y 9 0 1 (U p1962) p2052
lemma p5024 : Aug 7 7 8 2 18 22 9 := Z 9 1 1 (V (U p5023)) (V (U p5023))
lemma p5025 : Aug 7 7 8 2 22 26 2 := Z 2 1 1 (V (U p522)) (V (U p522))
lemma p5026 : Aug 7 8 14 4 44 11 20 := Z 20 2 2 (V p5024) (V (U p5025))
lemma p5027 : Aug 7 14 16 15 69 40 0 := Z 0 11 4 (V p5022) (V p5026)
lemma p5028 : Aug 7 16 21 22 105 0 33 := Z 33 7 15 (V p5013) (V p5027)
lemma p5029 : Aug 4 7 7 8 3 2 6 := Y 2 4 4 (U p1964) p3352
lemma p5030 : Aug 3 4 7 0 7 7 5 := Z 5 0 0 (V p183) p667
lemma p5031 : Aug 4 7 7 1 10 6 14 := Y 6 0 1 (U p5030) p2012
lemma p5032 : Aug 7 7 8 9 12 16 2 := Z 2 8 1 (U (V (U p5029))) (V (U p5031))
lemma p5033 : Aug 4 7 7 1 3 12 12 := Y 12 1 0 (U p2031) p4202
lemma p5034 : Aug 7 7 8 2 23 25 2 := Z 2 1 1 (V (U p5033)) (V (U p522))
lemma p5035 : Aug 7 8 14 11 37 4 14 := Z 14 9 2 (V p5032) (V (U p5034))
lemma p5036 : Aug 3 4 7 0 9 9 3 := Z 3 0 0 (V (U p183)) (V p275)
lemma p5037 : Aug 4 7 7 1 10 8 12 := Y 8 0 1 (U p5036) p3722
lemma p5038 : Aug 7 7 8 2 15 25 9 := Z 9 1 1 (V (U p5037)) (V (U p3530))
lemma p5039 : Aug 4 7 7 1 3 9 15 := Y 9 0 1 (U p1962) p3510
lemma p5040 : Aug 7 7 8 2 15 33 2 := Z 2 1 1 (V (U p5039)) (V (U p5020))
lemma p5041 : Aug 7 8 14 4 58 11 13 := Z 13 2 2 (V (U p5038)) (V (U p5040))
lemma p5042 : Aug 7 14 16 15 95 27 0 := Z 0 11 4 (V p5035) (V p5041)
lemma p5043 : Aug 3 3 7 2 2 7 2 := Z 2 0 2 p451 p206
lemma p5044 : Aug 3 7 7 2 4 7 8 := Y 7 2 0 p5043 p3491
lemma p5045 : Aug 3 5 7 0 13 2 8 := Z 8 0 0 (V (U p814)) p809
lemma p5046 : Aug 5 7 7 1 5 12 17 := Y 12 0 1 (U p5045) (U p805)
lemma p5047 : Aug 7 7 8 3 20 24 3 := Z 3 2 1 (U (V (U p5044))) (V (U p5046))
lemma p5048 : Aug 7 8 14 6 40 6 21 := Z 21 3 3 (V p5047) (V p5047)
lemma p5049 : Aug 3 5 7 1 14 3 5 := Z 5 0 1 (V (U p523)) (V p618)
lemma p5050 : Aug 4 5 7 0 15 2 10 := Z 10 0 0 (V (U p804)) (V p513)
lemma p5051 : Aug 5 7 7 1 5 14 15 := Y 14 1 0 (U p5049) (U p5050)
lemma p5052 : Aug 7 7 8 3 22 22 3 := Z 3 2 1 (U (V (U p5044))) (V (U p5051))
lemma p5053 : Aug 7 8 14 12 34 5 13 := Z 13 3 9 (V p5052) (V p5032)
lemma p5054 : Aug 8 14 14 18 11 28 34 := Y 28 6 12 (U p5048) (U p5053)
lemma p5055 : Aug 3 4 6 1 9 4 3 := Z 3 1 0 (V (U p154)) (V p587)
lemma p5056 : Aug 4 6 7 2 7 9 8 := Z 8 1 1 (V (U p5055)) (V p1532)
lemma p5057 : Aug 4 6 7 1 8 5 13 := Z 13 0 1 (V (U p4348)) (V p442)
lemma p5058 : Aug 6 7 8 3 14 21 6 := Z 6 2 1 (V (U p5056)) (V (U p5057))
lemma p5059 : Aug 3 4 6 0 12 3 4 := Z 4 0 0 (V (U p209)) p1558
lemma p5060 : Aug 4 6 7 1 4 10 11 := Z 11 0 1 (V (U p5059)) (V p2665)
lemma p5061 : Aug 6 7 8 2 20 22 3 := Z 3 1 1 (V (U p5060)) (V (U p5060))
lemma p5062 : Aug 6 8 14 5 34 9 19 := Z 19 3 2 (V p5058) (V p5061)
lemma p5063 : Aug 4 7 8 2 6 18 5 := Z 5 1 1 (V p2012) (V p2012)
lemma p5064 : Aug 4 7 8 1 7 13 11 := Z 11 1 0 (V p2108) (V p521)
lemma p5065 : Aug 7 8 8 3 31 5 16 := Y 5 2 1 (U p5063) (U p5064)
lemma p5066 : Aug 4 7 8 2 5 14 9 := Z 9 0 2 (V p3435) (V p316)
lemma p5067 : Aug 4 7 8 1 6 17 8 := Z 8 1 0 (V p3722) (V p2003)
lemma p5068 : Aug 7 8 8 3 31 4 17 := Y 4 2 1 (U p5066) (U p5067)
lemma p5069 : Aug 8 8 14 6 9 33 28 := Z 28 3 3 (V (U p5065)) (V (U p5068))
lemma p5070 : Aug 8 14 14 11 18 28 47 := Y 28 5 6 (U p5062) p5069
lemma p5071 : Aug 14 14 16 29 56 81 0 := Z 0 18 11 (V (U p5054)) (V (U p5070))
lemma p5072 : Aug 14 16 21 44 83 0 66 := Z 66 15 29 (V (U p5042)) (V p5071)
lemma p5073 : Aug 16 21 21 66 0 61 99 := Y 61 22 44 (U p5028) (U p5072)
lemma p5074 : Aug 16 21 37 116 0 108 49 := Z 49 50 66 (V p5004) p5073
lemma p5075 : Aug 16 37 42 224 0 109 0 := Z 0 108 116 (V p4949) (V p5074)
lemma p5076 : Aug 16 42 55 333 0 0 0 := Z 0 109 224 (V p4866) (V p5075)

end GapSeeds.Trees

namespace GapSeeds

theorem span_4_4 : CriticalTensor.Spans 4 4 5 8 := CriticalAugmented.zero_iff_spans.mp Trees.p16
theorem span_4_5 : CriticalTensor.Spans 4 5 6 10 := CriticalAugmented.zero_iff_spans.mp Trees.p23
theorem span_5_5 : CriticalTensor.Spans 5 5 7 12 := CriticalAugmented.zero_iff_spans.mp Trees.p47
theorem span_5_6 : CriticalTensor.Spans 5 6 8 15 := CriticalAugmented.zero_iff_spans.mp Trees.p65
theorem span_5_10 : CriticalTensor.Spans 5 10 12 24 := CriticalAugmented.zero_iff_spans.mp Trees.p74
theorem span_6_6 : CriticalTensor.Spans 6 6 9 18 := CriticalAugmented.zero_iff_spans.mp Trees.p86
theorem span_6_7 : CriticalTensor.Spans 6 7 10 20 := CriticalAugmented.zero_iff_spans.mp Trees.p102
theorem span_6_8 : CriticalTensor.Spans 6 8 11 23 := CriticalAugmented.zero_iff_spans.mp Trees.p169
theorem span_7_7 : CriticalTensor.Spans 7 7 11 24 := CriticalAugmented.zero_iff_spans.mp Trees.p192
theorem span_7_8 : CriticalTensor.Spans 7 8 12 27 := CriticalAugmented.zero_iff_spans.mp Trees.p204
theorem span_7_27 : CriticalTensor.Spans 7 27 31 93 := CriticalAugmented.zero_iff_spans.mp Trees.p324
theorem span_8_8 : CriticalTensor.Spans 8 8 13 31 := CriticalAugmented.zero_iff_spans.mp Trees.p356
theorem span_8_9 : CriticalTensor.Spans 8 9 14 35 := CriticalAugmented.zero_iff_spans.mp Trees.p384
theorem span_9_9 : CriticalTensor.Spans 9 9 15 40 := CriticalAugmented.zero_iff_spans.mp Trees.p430
theorem span_9_10 : CriticalTensor.Spans 9 10 16 44 := CriticalAugmented.zero_iff_spans.mp Trees.p439
theorem span_9_13 : CriticalTensor.Spans 9 13 19 57 := CriticalAugmented.zero_iff_spans.mp Trees.p503
theorem span_9_52 : CriticalTensor.Spans 9 52 58 232 := CriticalAugmented.zero_iff_spans.mp Trees.p549
theorem span_10_10 : CriticalTensor.Spans 10 10 17 49 := CriticalAugmented.zero_iff_spans.mp Trees.p596
theorem span_10_11 : CriticalTensor.Spans 10 11 18 54 := CriticalAugmented.zero_iff_spans.mp Trees.p626
theorem span_10_30 : CriticalTensor.Spans 10 30 37 148 := CriticalAugmented.zero_iff_spans.mp Trees.p702
theorem span_10_31 : CriticalTensor.Spans 10 31 38 153 := CriticalAugmented.zero_iff_spans.mp Trees.p971
theorem span_11_11 : CriticalTensor.Spans 11 11 19 59 := CriticalAugmented.zero_iff_spans.mp Trees.p1021
theorem span_11_12 : CriticalTensor.Spans 11 12 20 65 := CriticalAugmented.zero_iff_spans.mp Trees.p1077
theorem span_11_24 : CriticalTensor.Spans 11 24 32 130 := CriticalAugmented.zero_iff_spans.mp Trees.p1164
theorem span_11_85 : CriticalTensor.Spans 11 85 93 465 := CriticalAugmented.zero_iff_spans.mp Trees.p1283
theorem span_12_12 : CriticalTensor.Spans 12 12 21 71 := CriticalAugmented.zero_iff_spans.mp Trees.p1332
theorem span_12_13 : CriticalTensor.Spans 12 13 22 77 := CriticalAugmented.zero_iff_spans.mp Trees.p1365
theorem span_12_19 : CriticalTensor.Spans 12 19 28 112 := CriticalAugmented.zero_iff_spans.mp Trees.p1384
theorem span_12_20 : CriticalTensor.Spans 12 20 29 118 := CriticalAugmented.zero_iff_spans.mp Trees.p1464
theorem span_13_13 : CriticalTensor.Spans 13 13 23 83 := CriticalAugmented.zero_iff_spans.mp Trees.p1538
theorem span_13_14 : CriticalTensor.Spans 13 14 24 90 := CriticalAugmented.zero_iff_spans.mp Trees.p1565
theorem span_13_18 : CriticalTensor.Spans 13 18 28 115 := CriticalAugmented.zero_iff_spans.mp Trees.p1680
theorem span_13_35 : CriticalTensor.Spans 13 35 45 225 := CriticalAugmented.zero_iff_spans.mp Trees.p1851
theorem span_13_126 : CriticalTensor.Spans 13 126 136 816 := CriticalAugmented.zero_iff_spans.mp Trees.p1915
theorem span_14_14 : CriticalTensor.Spans 14 14 25 97 := CriticalAugmented.zero_iff_spans.mp Trees.p1983
theorem span_14_15 : CriticalTensor.Spans 14 15 26 104 := CriticalAugmented.zero_iff_spans.mp Trees.p1996
theorem span_14_16 : CriticalTensor.Spans 14 16 27 110 := CriticalAugmented.zero_iff_spans.mp Trees.p2082
theorem span_14_17 : CriticalTensor.Spans 14 17 28 117 := CriticalAugmented.zero_iff_spans.mp Trees.p2161
theorem span_14_69 : CriticalTensor.Spans 14 69 80 480 := CriticalAugmented.zero_iff_spans.mp Trees.p2594
theorem span_14_70 : CriticalTensor.Spans 14 70 81 487 := CriticalAugmented.zero_iff_spans.mp Trees.p3259
theorem span_15_15 : CriticalTensor.Spans 15 15 27 111 := CriticalAugmented.zero_iff_spans.mp Trees.p3358
theorem span_15_16 : CriticalTensor.Spans 15 16 28 118 := CriticalAugmented.zero_iff_spans.mp Trees.p3394
theorem span_15_25 : CriticalTensor.Spans 15 25 37 185 := CriticalAugmented.zero_iff_spans.mp Trees.p3488
theorem span_15_50 : CriticalTensor.Spans 15 50 62 372 := CriticalAugmented.zero_iff_spans.mp Trees.p3586
theorem span_15_175 : CriticalTensor.Spans 15 175 187 1309 := CriticalAugmented.zero_iff_spans.mp Trees.p3675
theorem span_16_16 : CriticalTensor.Spans 16 16 29 126 := CriticalAugmented.zero_iff_spans.mp Trees.p3752
theorem span_16_17 : CriticalTensor.Spans 16 17 30 134 := CriticalAugmented.zero_iff_spans.mp Trees.p3801
theorem span_16_41 : CriticalTensor.Spans 16 41 54 325 := CriticalAugmented.zero_iff_spans.mp Trees.p4781
theorem span_16_42 : CriticalTensor.Spans 16 42 55 333 := CriticalAugmented.zero_iff_spans.mp Trees.p5076

private structure Entry where
  a : ℕ
  b : ℕ
  r : ℕ
  span : CriticalTensor.Spans a b (b+a-3) r

private def entries : List Entry := [
  ⟨4,4,8,span_4_4⟩,
  ⟨4,5,10,span_4_5⟩,
  ⟨5,5,12,span_5_5⟩,
  ⟨5,6,15,span_5_6⟩,
  ⟨5,10,24,span_5_10⟩,
  ⟨6,6,18,span_6_6⟩,
  ⟨6,7,20,span_6_7⟩,
  ⟨6,8,23,span_6_8⟩,
  ⟨7,7,24,span_7_7⟩,
  ⟨7,8,27,span_7_8⟩,
  ⟨7,27,93,span_7_27⟩,
  ⟨8,8,31,span_8_8⟩,
  ⟨8,9,35,span_8_9⟩,
  ⟨9,9,40,span_9_9⟩,
  ⟨9,10,44,span_9_10⟩,
  ⟨9,13,57,span_9_13⟩,
  ⟨9,52,232,span_9_52⟩,
  ⟨10,10,49,span_10_10⟩,
  ⟨10,11,54,span_10_11⟩,
  ⟨10,30,148,span_10_30⟩,
  ⟨10,31,153,span_10_31⟩,
  ⟨11,11,59,span_11_11⟩,
  ⟨11,12,65,span_11_12⟩,
  ⟨11,24,130,span_11_24⟩,
  ⟨11,85,465,span_11_85⟩,
  ⟨12,12,71,span_12_12⟩,
  ⟨12,13,77,span_12_13⟩,
  ⟨12,19,112,span_12_19⟩,
  ⟨12,20,118,span_12_20⟩,
  ⟨13,13,83,span_13_13⟩,
  ⟨13,14,90,span_13_14⟩,
  ⟨13,18,115,span_13_18⟩,
  ⟨13,35,225,span_13_35⟩,
  ⟨13,126,816,span_13_126⟩,
  ⟨14,14,97,span_14_14⟩,
  ⟨14,15,104,span_14_15⟩,
  ⟨14,16,110,span_14_16⟩,
  ⟨14,17,117,span_14_17⟩,
  ⟨14,69,480,span_14_69⟩,
  ⟨14,70,487,span_14_70⟩,
  ⟨15,15,111,span_15_15⟩,
  ⟨15,16,118,span_15_16⟩,
  ⟨15,25,185,span_15_25⟩,
  ⟨15,50,372,span_15_50⟩,
  ⟨15,175,1309,span_15_175⟩,
  ⟨16,16,126,span_16_16⟩,
  ⟨16,17,134,span_16_17⟩,
  ⟨16,41,325,span_16_41⟩,
  ⟨16,42,333,span_16_42⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem listed : (entries.map fun e => (e.a,e.b,e.r)) =
    CriticalTensor.RectTail.gapCases := by rfl

theorem spans_all (a b r : ℕ) (h : (a,b,r) ∈ CriticalTensor.RectTail.gapCases) :
    CriticalTensor.Spans a b (b+a-3) r := by
  rw [← listed] at h
  obtain ⟨⟨a',b',r',s⟩,_,eq⟩ := List.mem_map.mp h
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl⟩ := eq
  exact s

end GapSeeds

open CriticalTensor.RectTail

theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R2_H2_R1.H2 := by
  intro a d ha hi ad g R first
  have hit := GapSeeds.spans_all a d _ ((gap_mem_iff a d _).mpr ⟨ha,hi,ad,first,rfl⟩)
  rw [show d+a-3=d+(a-3) by omega] at hit
  exact hit
