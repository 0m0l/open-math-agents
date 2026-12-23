import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R3

/- Augmented tangent induction for Friedland's strict record minima.
   Abo, Ottaviani and Peterson, Induction for secant varieties of Segre varieties,
   Theorem 3.5, https://arxiv.org/abs/math/0607191.
   Two points couple an initial split. Subsequent splits carry prescribed
   zeros through the induction to elementary matrix leaves.
   Ordinary Lean lemmas certify the split tree without trusting its generator. -/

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

private theorem common_pair {Z I₁ J₁ I₂ J₂ : Type} [Fintype I₁] [Fintype J₁] [Fintype I₂] [Fintype J₂]
    (M₁ : Matrix I₁ J₁ (MvPolynomial Z ℂ)) (M₂ : Matrix I₂ J₂ (MvPolynomial Z ℂ))
    (h₁ : ∃ p : Z → ℂ, Function.Injective (M₁.map (MvPolynomial.eval p)).mulVec)
    (h₂ : ∃ p : Z → ℂ, Function.Injective (M₂.map (MvPolynomial.eval p)).mulVec) :
    ∃ p : Z → ℂ, Function.Injective (M₁.map (MvPolynomial.eval p)).mulVec ∧
      Function.Injective (M₂.map (MvPolynomial.eval p)).mulVec := by
  classical
  let I : Bool → Type := fun g => Bool.rec I₁ I₂ g
  let J : Bool → Type := fun g => Bool.rec J₁ J₂ g
  let fi (g : Bool) : Fintype (I g) := by cases g <;> dsimp only [I] <;> infer_instance
  let fj (g : Bool) : Fintype (J g) := by cases g <;> dsimp only [J] <;> infer_instance
  let M (g : Bool) : Matrix (I g) (J g) (MvPolynomial Z ℂ) := by cases g; exact M₁; exact M₂
  let good (g : Bool) (p : Z → ℂ) : Prop := by
    let _ := fj g
    exact Function.Injective ((M g).map (MvPolynomial.eval p)).mulVec
  have each (g : Bool) : ∃ p : Z → ℂ, good g p := by
    cases g
    · exact h₁
    · exact h₂
  obtain ⟨p,hp⟩ := @LastSliceBatch.common_injective Bool Z _ I J fi fj M each
  exact ⟨p,hp false,hp true⟩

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

namespace CriticalTensor

def Spans (a b c r : ℕ) : Prop :=
  ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin c → ℂ,
    ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

end CriticalTensor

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

private theorem common_pair {Z I₁ J₁ I₂ J₂ : Type} [Fintype I₁] [Fintype J₁] [Fintype I₂] [Fintype J₂]
    (M₁ : Matrix I₁ J₁ (MvPolynomial Z ℂ)) (M₂ : Matrix I₂ J₂ (MvPolynomial Z ℂ))
    (h₁ : ∃ p : Z → ℂ, Function.Injective (M₁.map (MvPolynomial.eval p)).mulVec)
    (h₂ : ∃ p : Z → ℂ, Function.Injective (M₂.map (MvPolynomial.eval p)).mulVec) :
    ∃ p : Z → ℂ, Function.Injective (M₁.map (MvPolynomial.eval p)).mulVec ∧
      Function.Injective (M₂.map (MvPolynomial.eval p)).mulVec := by
  classical
  let I : Bool → Type := fun g => Bool.rec I₁ I₂ g
  let J : Bool → Type := fun g => Bool.rec J₁ J₂ g
  let fi (g : Bool) : Fintype (I g) := by cases g <;> dsimp only [I] <;> infer_instance
  let fj (g : Bool) : Fintype (J g) := by cases g <;> dsimp only [J] <;> infer_instance
  let M (g : Bool) : Matrix (I g) (J g) (MvPolynomial Z ℂ) := by cases g; exact M₁; exact M₂
  let good (g : Bool) (p : Z → ℂ) : Prop := by
    let _ := fj g
    exact Function.Injective ((M g).map (MvPolynomial.eval p)).mulVec
  have each (g : Bool) : ∃ p : Z → ℂ, good g p := by
    cases g
    · exact h₁
    · exact h₂
  obtain ⟨p,hp⟩ := @LastSliceBatch.common_injective Bool Z _ I J fi fj M each
  exact ⟨p,hp false,hp true⟩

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

namespace AOPRecords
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
lemma o1 : Aug 1 2 2 0 0 0 2 := matrix_leaf (by decide)
lemma o2 : Aug 1 2 2 1 0 0 1 := matrix_leaf (by decide)
lemma o3 : Aug 2 2 2 0 0 2 2 := X 0 0 0 o1 (V o1)
lemma o4 : Aug 1 2 2 0 2 0 1 := matrix_leaf (by decide)
lemma o5 : Aug 1 2 2 1 1 0 0 := matrix_leaf (by decide)
lemma o6 : Aug 2 2 2 1 0 1 1 := Y 1 0 1 (U o4) (U o5)
lemma o7 : Aug 1 2 2 0 4 0 0 := matrix_leaf (by decide)
lemma o8 : Aug 2 2 2 0 0 0 4 := Z 4 0 0 (V (U o7)) (V (U o7))
lemma o9 : Aug 2 2 2 0 1 1 2 := Z 2 0 0 (U (V (U o4))) (V (U o4))
lemma oa : Aug 2 2 4 1 1 2 1 := Z 1 0 1 o9 o6
lemma ob : Aug 1 2 4 0 4 2 0 := matrix_leaf (by decide)
lemma oc : Aug 1 2 4 1 3 0 0 := matrix_leaf (by decide)
lemma od : Aug 2 2 4 1 2 3 0 := Y 3 0 1 (U ob) (U oc)
lemma oe : Aug 2 4 4 2 4 1 1 := Y 1 1 1 oa (U od)
lemma of : Aug 2 2 3 0 3 3 0 := two_two_three
lemma og : Aug 1 2 3 0 3 0 1 := matrix_leaf (by decide)
lemma oh : Aug 1 2 3 1 2 0 0 := matrix_leaf (by decide)
lemma oi : Aug 2 2 3 1 0 2 1 := Y 2 0 1 (U og) (U oh)
lemma oj : Aug 2 3 4 1 3 1 2 := Z 2 0 1 (V of) (V oi)
lemma ok : Aug 1 4 4 0 4 0 3 := matrix_leaf (by decide)
lemma ol : Aug 2 4 4 2 2 1 2 := Y 1 1 1 oa oa
lemma om : Aug 3 4 4 2 2 2 4 := X 2 0 2 ok (V ol)
lemma on : Aug 1 2 2 0 1 1 1 := matrix_leaf (by decide)
lemma oo : Aug 2 2 3 1 2 2 0 := Z 0 0 1 (V (U on)) (V (U o6))
lemma op : Aug 2 3 4 1 5 0 2 := Z 2 0 1 (V of) (V oo)
lemma oq : Aug 1 2 4 0 2 3 0 := matrix_leaf (by decide)
lemma or : Aug 2 3 4 1 5 1 1 := Y 1 0 1 (U oq) (U oa)
lemma os : Aug 3 4 4 2 1 3 4 := Z 4 1 1 (V (U op)) (V (U or))
lemma ot : Aug 2 2 3 2 0 1 0 := Y 1 1 1 (U oh) (U oh)
lemma ou : Aug 2 3 4 2 3 0 1 := Z 1 0 2 (V of) (V ot)
lemma ov : Aug 3 4 4 4 0 1 2 := Y 1 2 2 (U ou) (U ou)
lemma ow : Aug 3 4 8 6 1 4 0 := Z 0 2 4 os ov
lemma m1 : M 2 1 2 0 0 1 0 1 0 0 0 := Q (by decide)
lemma m2 : M 2 1 2 0 0 1 0 1 0 1 0 := Q (by decide)
lemma m3 : M 2 2 2 0 0 1 0 1 0 0 0 := J 1 0 0 m1 m2
lemma m4 : M 1 2 2 0 0 0 0 1 0 0 2 := P (by decide)
lemma m5 : M 2 2 2 0 0 2 0 1 0 0 2 := I 0 0 0 m4 (N 1 1 0 2 (V o1))
lemma m6 : M 2 2 4 0 0 3 0 1 0 0 0 := K 0 0 0 m3 m5
lemma m7 : M 1 2 2 0 1 0 0 1 0 2 0 := P (by decide)
lemma m8 : M 2 2 2 1 0 0 1 1 0 2 0 := I 0 0 1 m7 (N 1 1 2 0 o2)
lemma m9 : M 2 2 4 1 0 2 1 1 0 2 0 := K 1 1 0 m8 (N 1 0 2 2 o3)
lemma ma : M 2 4 4 1 0 2 1 1 0 0 0 := J 2 0 1 m6 m9
lemma mb : M 1 2 2 0 0 0 0 1 0 0 4 := P (by decide)
lemma mc : M 2 2 2 0 0 2 0 1 0 0 4 := I 0 0 0 mb (N 1 1 0 4 (V o1))
lemma md : M 2 4 2 1 0 1 1 1 0 0 4 := J 1 0 1 mc (N 1 0 2 4 o6)
lemma me : M 1 2 2 0 0 0 0 1 0 0 6 := P (by decide)
lemma mf : M 2 2 2 0 0 0 2 1 0 0 6 := I 0 0 0 me (N 1 1 0 6 o1)
lemma mg : M 2 4 2 0 4 0 2 1 0 0 6 := J 0 0 0 mf (N 1 0 2 6 (U (V o8)))
lemma mh : M 2 4 4 1 4 1 1 1 0 0 4 := K 1 1 0 md mg
lemma mi : M 2 4 8 2 4 3 0 1 0 0 0 := K 0 1 1 ma mh
lemma mj : M 1 2 2 0 0 0 0 1 0 4 0 := P (by decide)
lemma mk : M 2 2 2 0 0 0 2 1 0 4 0 := I 0 0 0 mj (N 1 1 4 0 o1)
lemma ml : M 2 2 4 1 0 1 1 1 0 4 0 := K 1 0 1 mk (N 1 0 4 2 o6)
lemma mm : M 2 1 4 0 0 2 1 1 0 6 0 := Q (by decide)
lemma mn : M 2 1 4 0 2 2 0 1 0 7 0 := Q (by decide)
lemma mo : M 2 2 4 0 2 2 1 1 0 6 0 := J 2 0 0 mm mn
lemma mp : M 2 4 4 1 2 1 2 1 0 4 0 := J 1 1 0 ml mo
lemma mq : M 2 4 8 3 6 2 0 1 0 4 0 := K 0 1 2 mp (N 1 0 4 4 oe)
lemma mr : M 2 8 8 5 10 0 0 1 0 0 0 := J 0 2 3 mi mq
lemma ms : M 2 2 1 0 0 0 1 0 0 0 0 := R (by decide)
lemma mt : M 2 2 1 0 0 0 1 0 0 0 1 := R (by decide)
lemma mu : M 2 2 2 0 0 0 1 0 0 0 0 := K 1 0 0 ms mt
lemma mv : M 2 2 4 1 1 1 0 0 0 0 0 := K 0 0 1 mu (N 0 0 0 2 (V (U o6)))
lemma mw : M 1 2 4 0 2 2 0 0 2 0 0 := P (by decide)
lemma mx : M 3 2 4 1 1 3 0 0 0 0 0 := I 1 1 0 mv mw
lemma my : M 3 4 4 2 2 2 2 0 0 0 0 := J 2 1 1 mx (N 0 0 2 0 (U oj))
lemma mz : M 3 4 8 4 4 6 0 0 0 0 0 := K 0 2 2 my (N 0 0 0 4 (V om))
lemma m10 : M 3 8 8 10 5 0 0 0 0 0 0 := J 0 4 6 mz (N 0 0 4 0 ow)
lemma leaf1 : Aug 5 8 8 17 0 0 0 := (combine (by decide) mr m10)
lemma ox : Aug 2 3 4 0 6 0 3 := Z 3 0 0 (V of) (V of)
lemma oy : Aug 1 2 3 0 0 0 2 := matrix_leaf (by decide)
lemma oz : Aug 1 2 3 0 0 3 0 := matrix_leaf (by decide)
lemma o10 : Aug 2 2 3 0 0 3 2 := X 0 0 0 oy oz
lemma o11 : Aug 2 3 4 1 0 3 2 := Z 2 0 1 (V o10) (V oi)
lemma o12 : Aug 2 4 6 2 0 4 2 := Z 2 1 1 (V o11) (V o11)
lemma o13 : Aug 2 3 6 0 9 0 3 := Z 3 0 0 (V of) ox
lemma o14 : Aug 1 2 6 0 2 5 0 := matrix_leaf (by decide)
lemma o15 : Aug 2 2 3 0 1 2 2 := Z 2 0 0 (V (U o4)) o9
lemma o16 : Aug 2 2 6 0 2 4 2 := Z 2 0 0 o15 o15
lemma o17 : Aug 2 3 6 0 9 2 2 := Y 2 0 0 (U o14) (U o16)
lemma o18 : Aug 3 4 6 0 2 9 5 := Y 9 0 0 (U o13) (U o17)
lemma o19 : Aug 4 5 6 2 13 0 7 := Y 0 2 0 (U o12) (U o18)
lemma o1a : Aug 1 3 3 0 3 0 2 := matrix_leaf (by decide)
lemma o1b : Aug 2 3 3 0 3 2 2 := X 3 0 0 o1a (V o1a)
lemma o1c : Aug 2 3 3 2 0 1 1 := Z 1 1 1 (V (U oh)) (V oi)
lemma o1d : Aug 1 3 5 0 6 3 0 := matrix_leaf (by decide)
lemma o1e : Aug 2 3 5 0 6 6 0 := X 6 0 0 o1d o1d
lemma o1f : Aug 1 2 5 0 4 3 0 := matrix_leaf (by decide)
lemma o1g : Aug 2 2 3 1 1 1 1 := Z 1 0 1 (V (U o4)) (U o6)
lemma o1h : Aug 2 2 5 2 1 2 0 := Z 0 1 1 o6 o1g
lemma o1i : Aug 2 3 5 2 4 2 0 := Y 2 0 2 (U o1f) o1h
lemma o1j : Aug 3 4 5 2 8 4 0 := Y 4 0 2 (U o1e) (U o1i)
lemma o1k : Aug 1 2 3 0 2 2 0 := matrix_leaf (by decide)
lemma o1l : Aug 2 2 3 0 2 4 0 := X 2 0 0 o1k o1k
lemma o1m : Aug 1 2 5 0 5 0 1 := matrix_leaf (by decide)
lemma o1n : Aug 1 2 5 1 4 0 0 := matrix_leaf (by decide)
lemma o1o : Aug 2 2 5 1 0 4 1 := Y 4 0 1 (U o1m) (U o1n)
lemma o1p : Aug 2 3 5 1 0 4 2 := Y 4 0 1 (U o1m) o1o
lemma o1q : Aug 2 5 5 4 5 0 0 := Z 0 2 2 (V o1h) (V o1i)
lemma o1r : Aug 4 5 5 8 1 0 0 := X 1 4 4 o1q o1q
lemma o1s : Aug 1 3 4 0 6 1 1 := matrix_leaf (by decide)
lemma o1t : Aug 3 3 4 0 1 6 4 := Y 6 0 0 (U o1s) (U ox)
lemma o1u : Aug 1 4 5 0 8 3 0 := matrix_leaf (by decide)
lemma o1v : Aug 2 4 5 0 8 6 0 := X 8 0 0 o1u o1u
lemma o1w : Aug 3 4 5 4 4 2 0 := Y 2 2 2 (U o1i) (U o1i)
lemma o1x : Aug 4 5 5 4 8 0 4 := Z 4 0 4 (V (U o1v)) (V (U o1w))
lemma o1y : Aug 2 3 3 1 3 0 2 := Z 2 1 0 (V (U oh)) (V of)
lemma o1z : Aug 2 3 5 1 5 4 0 := Z 0 0 1 (V (U o15)) (V o1y)
lemma o20 : Aug 3 3 5 2 4 5 0 := X 4 0 2 o1d o1i
lemma o21 : Aug 3 5 5 3 9 0 3 := Z 3 1 2 (V (U o1z)) (V (U o20))
lemma o22 : Aug 5 5 7 7 0 7 5 := Z 5 3 4 (V (U o21)) (V (U o1x))
lemma m11 : M 1 5 6 0 12 0 0 1 0 0 0 := P (by decide)
lemma m12 : M 2 2 1 0 0 0 2 1 1 0 0 := R (by decide)
lemma m13 : M 2 2 1 0 0 0 2 1 1 0 1 := R (by decide)
lemma m14 : M 2 2 2 0 0 0 2 1 1 0 0 := K 2 0 0 m12 m13
lemma m15 : M 2 5 2 0 3 0 5 1 1 0 0 := J 0 0 0 m14 (N 1 1 2 0 (V of))
lemma m16 : M 2 2 1 0 0 0 2 1 3 0 0 := R (by decide)
lemma m17 : M 2 2 1 0 0 0 2 1 3 0 1 := R (by decide)
lemma m18 : M 2 2 2 0 0 0 2 1 3 0 0 := K 2 0 0 m16 m17
lemma m19 : M 2 2 1 0 0 0 2 1 5 0 0 := R (by decide)
lemma m1a : M 2 2 1 0 0 0 2 1 5 0 1 := R (by decide)
lemma m1b : M 2 2 2 0 0 0 2 1 5 0 0 := K 2 0 0 m19 m1a
lemma m1c : M 4 2 2 0 0 0 4 1 3 0 0 := I 0 0 0 m18 m1b
lemma m1d : M 4 5 2 0 3 0 10 1 3 0 0 := J 0 0 0 m1c (N 1 3 2 0 (U (V (U ox))))
lemma m1e : M 6 5 2 0 3 0 15 1 1 0 0 := I 3 0 0 m15 m1d
lemma m1f : M 6 5 6 2 10 0 13 1 1 0 0 := K 13 0 2 m1e (N 1 1 0 2 (U (V (U o19))))
lemma m1g : M 7 5 6 2 10 0 13 1 0 0 0 := I 10 0 2 m11 m1f
lemma m1h : M 1 3 3 0 3 0 0 1 0 0 6 := P (by decide)
lemma m1i : M 3 3 3 0 3 2 2 1 0 0 6 := I 3 0 0 m1h (N 1 1 0 6 o1b)
lemma m1j : M 3 5 3 2 4 0 3 1 0 0 6 := J 0 0 2 m1i (N 1 0 3 6 (U o1c))
lemma m1k : M 7 5 3 4 2 0 11 1 0 0 6 := I 2 2 2 m1j (N 1 3 0 6 (V (U o1j)))
lemma m1l : M 1 3 2 0 2 0 0 1 0 0 9 := P (by decide)
lemma m1m : M 3 3 2 0 2 0 4 1 0 0 9 := I 2 0 0 m1l (N 1 1 0 9 (V o1l))
lemma m1n : M 3 3 1 0 1 0 4 1 0 0 11 := R (by decide)
lemma m1o : M 3 3 1 0 1 0 4 1 0 0 12 := R (by decide)
lemma m1p : M 3 3 1 0 0 1 4 1 0 0 13 := R (by decide)
lemma m1q : M 3 3 2 0 1 1 4 1 0 0 12 := K 4 0 0 m1o m1p
lemma m1r : M 3 3 3 0 2 1 4 1 0 0 11 := K 4 0 0 m1n m1q
lemma m1s : M 3 3 5 0 4 1 4 1 0 0 9 := K 4 0 0 m1m m1r
lemma m1t : M 3 5 5 1 8 0 6 1 0 0 9 := J 0 0 1 m1s (N 1 0 3 9 (U o1p))
lemma m1u : M 7 5 5 9 0 0 6 1 0 0 9 := I 0 1 8 m1t (N 1 3 0 9 o1r)
lemma m1v : M 7 5 8 13 2 0 2 1 0 0 6 := K 2 4 9 m1k m1u
lemma m1w : M 7 5 14 15 12 0 0 1 0 0 0 := K 0 2 13 m1g m1v
lemma m1x : M 1 5 3 0 5 0 2 0 0 0 0 := P (by decide)
lemma m1y : M 2 2 1 0 0 0 2 0 1 0 0 := R (by decide)
lemma m1z : M 2 2 1 0 0 0 2 0 1 0 1 := R (by decide)
lemma m20 : M 2 2 2 1 0 0 1 0 1 0 1 := K 1 0 1 m1z (N 0 1 0 2 (V (U o5)))
lemma m21 : M 2 2 3 1 0 0 1 0 1 0 0 := K 1 0 1 m1y m20
lemma m22 : M 2 2 1 0 0 0 2 0 3 0 0 := R (by decide)
lemma m23 : M 2 1 2 0 1 0 0 0 3 1 1 := Q (by decide)
lemma m24 : M 2 2 2 0 1 0 2 0 3 0 1 := J 0 0 0 (N 0 3 0 1 (U o1)) m23
lemma m25 : M 2 2 3 0 1 0 2 0 3 0 0 := K 2 0 0 m22 m24
lemma m26 : M 4 2 3 1 0 0 3 0 1 0 0 := I 0 1 0 m21 m25
lemma m27 : M 4 5 3 1 4 0 9 0 1 0 0 := J 0 1 0 m26 (N 0 1 2 0 (U (V o1t)))
lemma m28 : M 5 5 3 1 4 0 11 0 0 0 0 := I 4 0 1 m1x m27
lemma m29 : M 5 5 7 5 8 0 7 0 0 0 0 := K 7 1 4 m28 (N 0 0 0 3 (U (V (U o1x))))
lemma m2a : M 5 5 14 12 15 0 0 0 0 0 0 := K 0 5 7 m29 (N 0 0 0 7 (U o22))
lemma leaf3 : Aug 5 12 14 29 0 0 0 := (U (combine (by decide) m1w m2a))
lemma o23 : Aug 1 3 3 0 0 0 3 := matrix_leaf (by decide)
lemma o24 : Aug 2 3 3 0 0 3 3 := X 0 0 0 (V o23) o23
lemma o25 : Aug 3 4 4 1 1 4 5 := Z 5 0 1 (V (U ox)) (V (U or))
lemma o26 : Aug 3 4 6 3 1 6 2 := Z 2 2 1 (V (U ou)) (V o25)
lemma o27 : Aug 3 6 6 3 1 5 6 := Z 6 0 3 (V (U o13)) (V o26)
lemma o28 : Aug 1 2 4 0 0 0 2 := matrix_leaf (by decide)
lemma o29 : Aug 1 2 4 0 0 4 0 := matrix_leaf (by decide)
lemma o2a : Aug 2 2 4 0 0 4 2 := X 0 0 0 o28 o29
lemma o2b : Aug 2 4 5 0 10 5 0 := Z 0 0 0 (V (U o2a)) (V ox)
lemma o2c : Aug 4 5 5 2 9 0 8 := Z 8 0 2 (V (U o2b)) (V (U o1j))
lemma o2d : Aug 2 4 4 0 0 4 4 := Z 4 0 0 (V o2a) (V o2a)
lemma o2e : Aug 3 4 4 0 0 6 6 := Z 6 0 0 (V (U ox)) (V (U ox))
lemma o2f : Aug 4 4 5 0 10 10 0 := Z 0 0 0 (V (U o2d)) (V (U o2e))
lemma o2g : Aug 2 2 5 0 4 6 0 := X 4 0 0 o1f o1f
lemma o2h : Aug 2 5 5 2 10 0 2 := Z 2 0 2 (V (U o2g)) (V o1i)
lemma o2i : Aug 5 5 5 5 0 5 7 := Z 7 2 3 (V (U o2h)) (V (U o21))
lemma o2j : Aug 5 5 10 10 0 14 0 := Z 0 5 5 (V o2i) (V o2i)
lemma o2k : Aug 2 2 4 0 1 3 2 := Z 2 0 0 o3 o9
lemma o2l : Aug 2 2 3 0 0 6 0 := X 0 0 0 oz oz
lemma o2m : Aug 2 3 3 0 9 0 0 := Z 0 0 0 (V (U oz)) (V (U o2l))
lemma o2n : Aug 2 2 5 0 5 5 0 := Z 0 0 0 (V (U o3)) of
lemma o2o : Aug 2 5 6 0 15 0 5 := Z 5 0 0 (V o2n) (V o2b)
lemma o2p : Aug 4 5 6 0 15 0 10 := Z 10 0 0 (V (U o2b)) (V o2f)
lemma o2q : Aug 2 5 5 1 10 0 4 := Z 4 0 1 (V o2n) (V o1z)
lemma o2r : Aug 5 5 6 3 0 12 8 := Z 8 1 2 (V (U o2q)) (V (U o2c))
lemma o2s : Aug 5 6 9 3 0 18 12 := Z 12 0 3 (V (U o2p)) (V o2r)
lemma o2t : Aug 3 5 6 4 10 0 2 := Z 2 2 2 (V (U o20)) (V (U o20))
lemma o2u : Aug 5 6 6 2 0 12 13 := Z 13 0 2 (V (U o2o)) (V (U o19))
lemma o2v : Aug 5 6 9 6 0 15 8 := Z 8 4 2 (V (U o2t)) (V o2u)
lemma o2w : Aug 5 9 12 9 0 20 12 := Z 12 3 6 (V o2s) (V o2v)
lemma o2x : Aug 1 2 4 0 4 0 1 := matrix_leaf (by decide)
lemma o2y : Aug 2 2 4 0 2 4 1 := Y 4 0 0 (U o2x) (U ob)
lemma o2z : Aug 2 3 4 0 2 4 2 := Y 4 0 0 (U o2x) o2y
lemma o30 : Aug 3 3 4 2 0 4 2 := Z 2 1 1 (V (U o1y)) (V (U o1y))
lemma o31 : Aug 3 4 5 2 0 5 4 := Z 4 0 2 (V (U ox)) (V o30)
lemma o32 : Aug 1 2 6 0 6 0 1 := matrix_leaf (by decide)
lemma o33 : Aug 1 2 6 0 6 3 0 := matrix_leaf (by decide)
lemma o34 : Aug 2 2 6 0 3 6 1 := Y 6 0 0 (U o32) (U o33)
lemma o35 : Aug 2 3 6 0 3 6 2 := Y 6 0 0 (U o32) o34
lemma o36 : Aug 1 2 6 1 5 0 0 := matrix_leaf (by decide)
lemma o37 : Aug 2 2 6 1 0 5 1 := Y 5 0 1 (U o32) (U o36)
lemma o38 : Aug 2 3 6 1 0 5 2 := Y 5 0 1 (U o32) o37
lemma o39 : Aug 2 6 6 1 3 4 5 := Z 5 0 1 (V o35) (V o38)
lemma o3a : Aug 5 6 6 4 0 10 10 := X 0 1 3 o39 (V o27)
lemma o3b : Aug 5 6 12 8 0 20 6 := Z 6 4 4 o3a o3a
lemma m2b : M 1 2 4 0 2 2 0 1 1 0 0 := P (by decide)
lemma m2c : M 2 2 1 0 0 0 2 1 2 0 0 := R (by decide)
lemma m2d : M 2 2 1 0 0 0 2 1 2 0 1 := R (by decide)
lemma m2e : M 2 2 2 0 0 0 2 1 2 0 0 := K 2 0 0 m2c m2d
lemma m2f : M 2 2 4 1 1 0 1 1 2 0 0 := K 1 0 1 m2e (N 1 2 0 2 (U o6))
lemma m2g : M 3 2 4 1 1 2 1 1 1 0 0 := I 1 0 1 m2b m2f
lemma m2h : M 3 2 6 1 3 3 1 1 1 0 0 := K 1 1 0 m2g (N 1 1 0 4 (U (V o15)))
lemma m2i : M 3 2 1 0 0 0 3 1 4 0 0 := R (by decide)
lemma m2j : M 3 1 2 0 1 0 0 1 4 1 1 := Q (by decide)
lemma m2k : M 3 2 2 0 1 0 3 1 4 0 1 := J 0 0 0 (N 1 4 0 1 (U (V oz))) m2j
lemma m2l : M 3 2 3 0 1 0 3 1 4 0 0 := K 3 0 0 m2i m2k
lemma m2m : M 3 2 6 0 4 0 3 1 4 0 0 := K 3 0 0 m2l (N 1 4 0 3 (U o24))
lemma m2n : M 6 2 6 1 3 3 4 1 1 0 0 := I 3 1 0 m2h m2m
lemma m2o : M 6 5 6 4 8 0 10 1 1 0 0 := J 0 1 3 m2n (N 1 1 2 0 (U o27))
lemma m2p : M 7 5 6 4 8 0 10 1 0 0 0 := I 8 0 4 m11 m2o
lemma m2q : M 3 1 2 0 0 2 1 1 0 0 6 := Q (by decide)
lemma m2r : M 1 2 2 0 2 0 0 1 0 1 6 := P (by decide)
lemma m2s : M 3 2 2 1 1 1 0 1 0 1 6 := I 1 0 1 m2r (N 1 1 1 6 (V (U o6)))
lemma m2t : M 3 4 2 2 2 0 1 1 0 1 6 := J 0 1 1 m2s (N 1 0 3 6 (U (V o1g)))
lemma m2u : M 3 5 2 2 2 0 2 1 0 0 6 := J 0 0 2 m2q m2t
lemma m2v : M 3 5 1 0 3 0 4 1 0 0 8 := R (by decide)
lemma m2w : M 3 1 2 0 0 2 1 1 0 0 9 := Q (by decide)
lemma m2x : M 1 2 2 0 2 0 0 1 0 1 9 := P (by decide)
lemma m2y : M 3 2 2 1 1 1 0 1 0 1 9 := I 1 0 1 m2x (N 1 1 1 9 (V (U o6)))
lemma m2z : M 3 4 2 2 2 0 1 1 0 1 9 := J 0 1 1 m2y (N 1 0 3 9 (U (V o1g)))
lemma m30 : M 3 5 2 2 2 0 2 1 0 0 9 := J 0 0 2 m2w m2z
lemma m31 : M 3 5 3 2 5 0 2 1 0 0 8 := K 2 0 2 m2v m30
lemma m32 : M 3 5 5 4 7 0 0 1 0 0 6 := K 0 2 2 m2u m31
lemma m33 : M 7 5 5 6 5 0 8 1 0 0 6 := I 5 4 2 m32 (N 1 3 0 6 o2c)
lemma m34 : M 7 5 11 10 13 0 4 1 0 0 0 := K 4 4 6 m2p m33
lemma m35 : M 2 2 1 0 0 0 2 1 7 0 0 := R (by decide)
lemma m36 : M 2 2 1 0 0 0 2 1 7 0 1 := R (by decide)
lemma m37 : M 2 2 2 0 0 0 2 1 7 0 0 := K 2 0 0 m35 m36
lemma m38 : M 2 2 1 0 0 0 2 1 9 0 0 := R (by decide)
lemma m39 : M 2 2 1 0 0 0 2 1 9 0 1 := R (by decide)
lemma m3a : M 2 2 2 0 0 0 2 1 9 0 0 := K 2 0 0 m38 m39
lemma m3b : M 4 2 2 0 0 0 4 1 7 0 0 := I 0 0 0 m37 m3a
lemma m3c : M 4 5 2 0 3 0 10 1 7 0 0 := J 0 0 0 m3b (N 1 7 2 0 (U (V (U ox))))
lemma m3d : M 4 5 6 0 13 0 10 1 7 0 0 := K 10 0 0 m3c (N 1 7 0 2 (V o2f))
lemma m3e : M 2 2 1 0 0 0 2 1 11 0 0 := R (by decide)
lemma m3f : M 2 2 1 0 0 0 2 1 11 0 1 := R (by decide)
lemma m3g : M 2 2 2 0 0 0 2 1 11 0 0 := K 2 0 0 m3e m3f
lemma m3h : M 2 5 2 0 3 0 5 1 11 0 0 := J 0 0 0 m3g (N 1 11 2 0 (V of))
lemma m3i : M 2 5 6 0 13 0 5 1 11 0 0 := K 5 0 0 m3h (N 1 11 0 2 (V o2b))
lemma m3j : M 2 2 1 0 0 0 2 1 13 0 0 := R (by decide)
lemma m3k : M 2 2 1 0 0 0 2 1 13 0 1 := R (by decide)
lemma m3l : M 2 2 2 1 0 0 1 1 13 0 1 := K 1 0 1 m3k (N 1 13 0 2 (V (U o5)))
lemma m3m : M 2 2 3 1 0 0 1 1 13 0 0 := K 1 0 1 m3j m3l
lemma m3n : M 2 2 1 0 0 0 2 1 15 0 0 := R (by decide)
lemma m3o : M 2 1 2 0 1 0 0 1 15 1 1 := Q (by decide)
lemma m3p : M 2 2 2 0 1 0 2 1 15 0 1 := J 0 0 0 (N 1 15 0 1 (U o1)) m3o
lemma m3q : M 2 2 3 0 1 0 2 1 15 0 0 := K 2 0 0 m3n m3p
lemma m3r : M 4 2 3 1 0 0 3 1 13 0 0 := I 0 1 0 m3m m3q
lemma m3s : M 4 2 6 2 2 0 2 1 13 0 0 := K 2 1 1 m3r (N 1 13 0 3 (U (V o11)))
lemma m3t : M 4 5 6 2 11 0 7 1 13 0 0 := J 0 2 0 m3s (N 1 13 2 0 (U o18))
lemma m3u : M 6 5 6 2 11 0 12 1 11 0 0 := I 11 0 2 m3i m3t
lemma m3v : M 10 5 6 2 11 0 22 1 7 0 0 := I 11 0 2 m3d m3u
lemma m3w : M 10 5 11 12 11 0 12 1 7 0 0 := K 12 2 10 m3v (N 1 7 0 6 (U (V o2j)))
lemma m3x : M 17 5 11 22 1 0 16 1 0 0 0 := I 1 10 12 m34 m3w
lemma m3y : M 2 1 2 0 1 1 0 1 0 0 11 := Q (by decide)
lemma m3z : M 1 2 2 0 2 0 0 1 0 1 11 := P (by decide)
lemma m40 : M 2 2 2 1 1 0 0 1 0 1 11 := I 1 0 1 m3z (N 1 1 1 11 o5)
lemma m41 : M 2 3 2 1 2 0 0 1 0 0 11 := J 0 0 1 m3y m40
lemma m42 : M 4 3 2 1 2 0 3 1 0 0 11 := I 2 1 0 m41 (N 1 2 0 11 (V of))
lemma m43 : M 4 5 2 1 4 0 6 1 0 0 11 := J 0 1 0 m42 (N 1 0 3 11 (U (V o2k)))
lemma m44 : M 8 5 2 1 4 0 16 1 0 0 11 := I 4 1 0 m43 (N 1 4 0 11 (V (U o2b)))
lemma m45 : M 2 4 1 1 0 0 1 1 0 0 13 := R (by decide)
lemma m46 : M 2 4 1 0 2 0 2 1 0 0 14 := R (by decide)
lemma m47 : M 2 4 2 1 2 0 1 1 0 0 13 := K 1 1 0 m45 m46
lemma m48 : M 2 4 1 1 0 0 1 1 0 0 15 := R (by decide)
lemma m49 : M 2 4 1 0 2 0 2 1 0 0 16 := R (by decide)
lemma m4a : M 2 4 2 1 2 0 1 1 0 0 15 := K 1 1 0 m48 m49
lemma m4b : M 2 4 4 2 4 0 0 1 0 0 13 := K 0 1 1 m47 m4a
lemma m4c : M 2 5 4 2 7 0 0 1 0 0 13 := J 0 2 0 m4b (N 1 0 4 13 (U oq))
lemma m4d : M 8 5 4 4 5 0 13 1 0 0 13 := I 5 2 2 m4c (N 1 2 0 13 (U (V (U o19))))
lemma m4e : M 8 5 6 5 9 0 12 1 0 0 11 := K 12 1 4 m44 m4d
lemma m4f : M 2 2 1 0 0 0 2 1 0 0 17 := R (by decide)
lemma m4g : M 1 2 2 0 0 0 0 1 0 0 18 := P (by decide)
lemma m4h : M 2 2 2 0 0 0 2 1 0 0 18 := I 0 0 0 m4g (N 1 1 0 18 o1)
lemma m4i : M 2 2 3 0 0 0 2 1 0 0 17 := K 2 0 0 m4f m4h
lemma m4j : M 2 5 3 0 9 0 2 1 0 0 17 := J 0 0 0 m4i (N 1 0 2 17 o2m)
lemma m4k : M 1 3 3 0 3 0 0 1 0 0 20 := P (by decide)
lemma m4l : M 2 3 3 0 3 2 0 1 0 0 20 := I 3 0 0 m4k (N 1 1 0 20 (V o1a))
lemma m4m : M 2 5 3 2 4 0 0 1 0 0 20 := J 0 0 2 m4l (N 1 0 3 20 (U ot))
lemma m4n : M 2 5 6 2 13 0 0 1 0 0 17 := K 0 0 2 m4j m4m
lemma m4o : M 4 5 6 2 13 0 5 1 0 0 17 := I 13 2 0 m4n (N 1 2 0 17 o2o)
lemma m4p : M 8 5 6 2 13 0 15 1 0 0 17 := I 13 2 0 m4o (N 1 4 0 17 o2p)
lemma m4q : M 8 5 12 7 22 0 10 1 0 0 11 := K 10 5 2 m4e m4p
lemma m4r : M 17 5 12 16 13 0 22 1 0 0 11 := I 13 7 9 m4q (N 1 8 0 11 (U o2w))
lemma m4s : M 17 5 23 38 14 0 0 1 0 0 0 := K 0 22 16 m3x m4r
lemma m4t : M 2 5 2 0 3 0 4 0 0 0 0 := J 0 0 0 mu (N 0 0 2 0 (V of))
lemma m4u : M 2 5 5 2 7 0 2 0 0 0 0 := K 2 0 2 m4t (N 0 0 0 2 (V o1i))
lemma m4v : M 2 2 1 0 0 0 2 0 2 0 0 := R (by decide)
lemma m4w : M 2 2 1 0 0 0 2 0 2 0 1 := R (by decide)
lemma m4x : M 2 2 2 0 0 0 2 0 2 0 0 := K 2 0 0 m4v m4w
lemma m4y : M 2 2 1 0 0 0 2 0 4 0 0 := R (by decide)
lemma m4z : M 2 2 1 0 0 0 2 0 4 0 1 := R (by decide)
lemma m50 : M 2 2 2 0 0 0 2 0 4 0 0 := K 2 0 0 m4y m4z
lemma m51 : M 4 2 2 0 0 0 4 0 2 0 0 := I 0 0 0 m4x m50
lemma m52 : M 4 2 5 0 2 2 4 0 2 0 0 := K 4 0 0 m51 (N 0 2 0 2 (U (V o2z)))
lemma m53 : M 4 5 5 2 7 0 8 0 2 0 0 := J 0 0 2 m52 (N 0 2 2 0 (U o31))
lemma m54 : M 6 5 5 4 5 0 10 0 0 0 0 := I 5 2 2 m4u m53
lemma m55 : M 6 5 11 6 18 0 8 0 0 0 0 := K 8 4 2 m54 (N 0 0 0 5 (U (V o2u)))
lemma m56 : M 6 5 23 14 38 0 0 0 0 0 0 := K 0 6 8 m55 (N 0 0 0 11 (U o3b))
lemma leaf4 : Aug 5 23 23 54 0 0 0 := (U (combine (by decide) m4s m56))
lemma o3c : Aug 2 3 3 3 0 0 0 := Y 0 1 2 (U oh) ot
lemma o3d : Aug 2 3 4 2 2 2 0 := Y 2 1 1 (U oc) od
lemma o3e : Aug 2 2 4 0 2 2 2 := Z 2 0 0 o9 o9
lemma o3f : Aug 2 3 4 0 5 2 2 := Y 2 0 0 (U oq) o3e
lemma o3g : Aug 3 4 4 2 2 3 3 := Z 3 0 2 (V (U o3f)) (V (U ou))
lemma o3h : Aug 1 3 3 0 6 0 1 := matrix_leaf (by decide)
lemma o3i : Aug 2 3 3 0 6 1 1 := X 6 0 0 (V o3h) o3h
lemma o3j : Aug 1 2 2 0 1 0 2 := matrix_leaf (by decide)
lemma o3k : Aug 2 2 3 1 1 3 0 := Z 0 0 1 (V (U o3j)) (V (U o6))
lemma o3l : Aug 2 3 3 1 5 0 1 := Z 1 0 1 (V (U o1k)) (V (U o3k))
lemma o3m : Aug 3 3 4 1 1 2 5 := Z 5 0 1 (V (U o3i)) (V (U o3l))
lemma o3n : Aug 2 3 3 2 3 0 0 := Z 0 0 2 (V (U o1k)) (V (U ot))
lemma o3o : Aug 2 3 3 0 3 1 3 := Z 3 0 0 (V (U og)) (V of)
lemma o3p : Aug 3 3 3 0 1 3 5 := Y 3 0 0 (U o1a) (U o3o)
lemma o3q : Aug 3 3 5 2 1 3 3 := Z 3 2 0 (V (U o3n)) o3p
lemma o3r : Aug 2 3 3 0 3 0 4 := X 3 0 0 o1a o1a
lemma o3s : Aug 3 3 3 3 0 0 2 := X 0 0 3 o1a o3c
lemma o3t : Aug 3 3 5 3 2 4 0 := Z 0 0 3 (V (U o3r)) (U (V o3s))
lemma o3u : Aug 3 5 6 5 5 3 0 := Z 0 2 3 (V o3q) (V (U o3t))
lemma m57 : M 4 3 1 0 0 1 4 1 0 0 0 := R (by decide)
lemma m58 : M 1 2 2 0 0 0 0 1 0 0 1 := P (by decide)
lemma m59 : M 2 2 2 0 0 1 2 1 1 0 1 := K 2 0 0 m13 (N 1 1 0 2 (V (U o4)))
lemma m5a : M 3 2 2 0 0 1 2 1 0 0 1 := I 0 0 0 m58 m59
lemma m5b : M 3 1 2 0 0 1 2 1 0 2 1 := Q (by decide)
lemma m5c : M 3 3 2 0 0 1 4 1 0 0 1 := J 1 0 0 m5a m5b
lemma m5d : M 1 3 2 0 2 0 0 1 0 0 3 := P (by decide)
lemma m5e : M 3 3 2 0 2 0 4 1 0 0 3 := I 2 0 0 m5d (N 1 1 0 3 (V o1l))
lemma m5f : M 3 3 4 0 2 1 4 1 0 0 1 := K 4 0 0 m5c m5e
lemma m5g : M 1 3 4 0 2 3 0 1 3 0 1 := P (by decide)
lemma m5h : M 4 3 4 0 2 4 4 1 0 0 1 := I 2 0 0 m5f m5g
lemma m5i : M 4 3 5 0 2 5 4 1 0 0 0 := K 4 0 0 m57 m5h
lemma m5j : M 1 3 3 0 3 0 0 1 0 3 0 := P (by decide)
lemma m5k : M 2 3 3 0 3 0 2 1 0 3 0 := I 3 0 0 m5j (N 1 1 3 0 o1a)
lemma m5l : M 4 3 3 3 0 0 2 1 0 3 0 := I 0 0 3 m5k (N 1 2 3 0 o3c)
lemma m5m : M 4 3 5 5 1 0 0 1 0 3 0 := K 0 3 2 m5l (N 1 0 3 3 (U (V (U ou))))
lemma m5n : M 4 6 5 5 3 0 4 1 0 0 0 := J 0 0 5 m5i m5m
lemma m5o : M 2 1 2 0 0 0 1 1 0 0 5 := Q (by decide)
lemma m5p : M 1 2 2 0 2 0 0 1 0 1 5 := P (by decide)
lemma m5q : M 2 2 2 0 2 0 1 1 0 1 5 := I 2 0 0 m5p (N 1 1 1 5 o4)
lemma m5r : M 2 3 2 0 2 0 2 1 0 0 5 := J 0 0 0 m5o m5q
lemma m5s : M 2 1 2 0 0 0 1 1 0 0 7 := Q (by decide)
lemma m5t : M 1 2 2 0 2 0 0 1 0 1 7 := P (by decide)
lemma m5u : M 2 2 2 0 2 0 1 1 0 1 7 := I 2 0 0 m5t (N 1 1 1 7 o4)
lemma m5v : M 2 3 2 0 2 0 2 1 0 0 7 := J 0 0 0 m5s m5u
lemma m5w : M 2 3 4 0 4 0 2 1 0 0 5 := K 2 0 0 m5r m5v
lemma m5x : M 4 3 4 2 2 2 2 1 0 0 5 := I 2 0 2 m5w (N 1 2 0 5 o3d)
lemma m5y : M 4 6 4 4 5 0 5 1 0 0 5 := J 0 2 2 m5x (N 1 0 3 5 (U o3g))
lemma m5z : M 4 6 9 9 8 0 0 1 0 0 0 := K 0 5 4 m5n m5y
lemma m60 : M 1 3 2 0 2 0 0 0 0 0 0 := P (by decide)
lemma m61 : M 2 1 2 0 1 0 0 0 1 0 0 := Q (by decide)
lemma m62 : M 1 2 2 0 1 0 1 0 1 1 0 := P (by decide)
lemma m63 : M 1 2 2 0 1 0 1 0 2 1 0 := P (by decide)
lemma m64 : M 2 2 2 0 1 0 2 0 1 1 0 := I 1 0 0 m62 m63
lemma m65 : M 2 3 2 0 2 0 2 0 1 0 0 := J 0 0 0 m61 m64
lemma m66 : M 3 3 2 0 2 0 2 0 0 0 0 := I 2 0 0 m60 m65
lemma m67 : M 3 3 4 2 3 1 0 0 0 0 0 := K 0 0 2 m66 (N 0 0 0 2 (V (U o1c)))
lemma m68 : M 3 6 4 3 4 0 5 0 0 0 0 := J 0 2 1 m67 (N 0 0 3 0 o3m)
lemma m69 : M 3 6 9 8 9 0 0 0 0 0 0 := K 0 3 5 m68 (N 0 0 0 4 (V o3u))
lemma leaf5 : Aug 6 7 9 19 0 0 0 := (U (combine (by decide) m5z m69))
lemma o3v : Aug 2 2 4 2 0 2 0 := Y 2 1 1 (U oc) (U oc)
lemma o3w : Aug 2 4 4 2 6 0 1 := Y 0 0 2 (U o2y) (U o3v)
lemma o3x : Aug 4 4 4 4 1 1 4 := Z 4 2 2 (U (V (U o3w))) (V (U o3w))
lemma o3y : Aug 1 3 5 0 5 0 2 := matrix_leaf (by decide)
lemma o3z : Aug 2 3 5 0 5 0 4 := X 5 0 0 o3y o3y
lemma o40 : Aug 2 2 5 1 1 3 1 := Z 1 0 1 o3 o1g
lemma o41 : Aug 2 3 5 1 4 3 1 := Y 3 0 1 (U o1f) o40
lemma o42 : Aug 3 4 5 1 3 4 5 := Y 4 0 1 (U o3z) (U o41)
lemma o43 : Aug 3 3 4 3 1 3 0 := Z 0 0 3 (V (U o3o)) (V (U o3c))
lemma o44 : Aug 3 4 5 3 1 3 3 := Z 3 0 3 (V (U ox)) (V o43)
lemma o45 : Aug 4 5 6 4 7 8 0 := Z 0 1 3 (V (U o42)) (V (U o44))
lemma o46 : Aug 2 4 6 2 10 2 0 := Z 0 1 1 (V or) (V or)
lemma m6a : M 3 2 1 0 0 0 3 1 2 0 0 := R (by decide)
lemma m6b : M 3 2 1 0 0 0 3 1 2 0 1 := R (by decide)
lemma m6c : M 3 2 2 0 0 0 3 1 2 0 0 := K 3 0 0 m6a m6b
lemma m6d : M 5 2 2 0 0 1 3 1 0 0 0 := I 0 0 0 m3 m6c
lemma m6e : M 1 2 2 0 1 0 0 1 0 0 2 := P (by decide)
lemma m6f : M 5 2 2 1 0 3 2 1 0 0 2 := I 0 0 1 m6e (N 1 1 0 2 (U (V (U od))))
lemma m6g : M 5 2 4 1 0 4 2 1 0 0 0 := K 2 0 1 m6d m6f
lemma m6h : M 1 4 4 0 8 0 0 1 0 2 0 := P (by decide)
lemma m6i : M 5 4 4 4 4 1 1 1 0 2 0 := I 4 0 4 m6h (N 1 1 2 0 (U (V o3x)))
lemma m6j : M 5 6 4 5 4 0 3 1 0 0 0 := J 0 1 4 m6g m6i
lemma m6k : M 2 1 4 0 2 2 0 1 5 0 0 := Q (by decide)
lemma m6l : M 1 2 4 0 3 0 1 1 5 1 0 := P (by decide)
lemma m6m : M 1 2 4 0 3 2 0 1 6 1 0 := P (by decide)
lemma m6n : M 2 2 4 0 3 2 1 1 5 1 0 := I 3 0 0 m6l m6m
lemma m6o : M 2 3 4 0 5 2 1 1 5 0 0 := J 2 0 0 m6k m6n
lemma m6p : M 2 1 2 0 1 0 0 1 7 0 0 := Q (by decide)
lemma m6q : M 1 2 2 0 1 0 1 1 7 1 0 := P (by decide)
lemma m6r : M 1 2 2 0 1 0 1 1 8 1 0 := P (by decide)
lemma m6s : M 2 2 2 0 1 0 2 1 7 1 0 := I 1 0 0 m6q m6r
lemma m6t : M 2 3 2 0 2 0 2 1 7 0 0 := J 0 0 0 m6p m6s
lemma m6u : M 2 3 4 2 3 0 0 1 7 0 0 := K 0 0 2 m6t (N 1 7 0 2 (V (U ot)))
lemma m6v : M 4 3 4 2 3 2 1 1 5 0 0 := I 3 0 2 m6o m6u
lemma m6w : M 4 6 4 4 5 0 5 1 5 0 0 := J 0 2 2 m6v (N 1 5 3 0 (U om))
lemma m6x : M 9 6 4 9 0 0 8 1 0 0 0 := I 0 5 4 m6j m6w
lemma m6y : M 1 4 2 0 4 0 0 1 0 0 4 := P (by decide)
lemma m6z : M 2 4 2 0 4 1 0 1 0 0 4 := I 4 0 0 m6y (N 1 1 0 4 (V o2x))
lemma m70 : M 1 4 2 0 4 0 0 1 0 0 6 := P (by decide)
lemma m71 : M 2 4 2 0 4 1 0 1 0 0 6 := I 4 0 0 m70 (N 1 1 0 6 (V o2x))
lemma m72 : M 2 4 4 0 8 2 0 1 0 0 4 := K 0 0 0 m6z m71
lemma m73 : M 4 4 4 2 6 2 1 1 0 0 4 := I 6 0 2 m72 (N 1 2 0 4 o3w)
lemma m74 : M 4 6 4 4 8 0 2 1 0 0 4 := J 0 2 2 m73 (N 1 0 4 4 (U (V ol)))
lemma m75 : M 9 6 4 8 4 0 9 1 0 0 4 := I 4 4 4 m74 (N 1 4 0 4 (V (U o45)))
lemma m76 : M 9 6 8 17 4 0 0 1 0 0 0 := K 0 9 8 m6x m75
lemma m77 : M 2 3 2 0 2 0 1 0 0 0 0 := J 0 0 0 mu (N 0 0 2 0 (U (V o1)))
lemma m78 : M 2 3 4 1 4 1 0 0 0 0 0 := K 0 0 1 m77 (N 0 0 0 2 (V (U oi)))
lemma m79 : M 2 6 4 2 7 0 2 0 0 0 0 := J 0 1 1 m78 (N 0 0 3 0 oj)
lemma m7a : M 2 6 8 4 17 0 0 0 0 0 0 := K 0 2 2 m79 (N 0 0 0 4 (V o46))
lemma leaf6 : Aug 6 8 11 23 0 0 0 := (V (U (combine (by decide) m76 m7a)))
lemma o47 : Aug 1 3 4 0 6 2 0 := matrix_leaf (by decide)
lemma o48 : Aug 2 3 4 0 6 4 0 := X 6 0 0 o47 o47
lemma o49 : Aug 1 4 4 0 8 0 2 := matrix_leaf (by decide)
lemma o4a : Aug 2 4 4 0 8 0 4 := X 8 0 0 o49 o49
lemma o4b : Aug 3 4 4 0 8 0 6 := X 8 0 0 o49 o4a
lemma o4c : Aug 3 4 4 2 6 0 3 := X 6 0 2 o49 o3w
lemma o4d : Aug 4 4 6 2 0 9 6 := Z 6 0 2 (V (U o4b)) (V (U o4c))
lemma o4e : Aug 1 3 4 1 6 0 0 := matrix_leaf (by decide)
lemma o4f : Aug 3 3 4 0 1 7 3 := Z 3 0 0 (V (U o3r)) (V (U o3o))
lemma o4g : Aug 3 4 4 1 1 3 6 := Z 6 1 0 (V (U o4e)) (V o4f)
lemma o4h : Aug 2 2 4 1 0 3 1 := Y 3 0 1 (U o2x) (U oc)
lemma o4i : Aug 2 4 4 1 0 3 3 := Z 3 0 1 (V o2a) (V o4h)
lemma o4j : Aug 2 2 4 0 3 3 1 := Z 1 0 0 (U (V o9)) (V o9)
lemma o4k : Aug 2 2 4 0 3 5 0 := Z 0 0 0 (V (U o1)) of
lemma o4l : Aug 2 4 4 0 8 1 3 := Z 3 0 0 (V o4j) (V (U o4k))
lemma o4m : Aug 4 4 4 0 1 7 8 := Z 8 0 0 (V (U o4a)) (V (U o4l))
lemma o4n : Aug 4 4 6 1 10 11 0 := Z 0 1 0 (V (U o4i)) (V (U o4m))
lemma o4o : Aug 3 4 4 0 8 1 5 := X 8 0 0 o49 o4l
lemma o4p : Aug 3 4 6 1 11 7 0 := Z 0 1 0 (V (U o11)) (V o4o)
lemma o4q : Aug 4 6 6 2 14 0 10 := Z 10 1 1 (V (U o4p)) (V (U o4p))
lemma o4r : Aug 2 4 6 2 8 3 0 := Z 0 1 1 (V oj) (V or)
lemma o4s : Aug 2 4 4 1 2 2 3 := Y 2 0 1 o2k oa
lemma o4t : Aug 2 2 4 0 4 4 0 := X 4 0 0 ob ob
lemma o4u : Aug 2 4 4 1 6 0 3 := Z 3 0 1 (V o4t) (V od)
lemma o4v : Aug 2 4 4 1 6 1 2 := Y 1 0 1 (U o2y) (U oa)
lemma o4w : Aug 4 4 4 2 1 5 5 := Z 5 1 1 (V (U o4u)) (V (U o4v))
lemma o4x : Aug 4 4 6 3 7 8 0 := Z 0 1 2 (V (U o4s)) (V (U o4w))
lemma o4y : Aug 4 6 6 5 11 0 5 := Z 5 2 3 (V (U o4r)) (V (U o4x))
lemma o4z : Aug 6 6 8 7 0 15 9 := Z 9 2 5 (V (U o4q)) (V (U o4y))
lemma o50 : Aug 1 3 4 0 4 0 2 := matrix_leaf (by decide)
lemma o51 : Aug 2 3 4 0 4 0 4 := X 4 0 0 o50 o50
lemma o52 : Aug 2 4 4 0 2 3 4 := Y 3 0 0 o2k o2k
lemma o53 : Aug 4 4 4 2 0 5 6 := Z 6 0 2 (V (U o4a)) (V (U o3w))
lemma o54 : Aug 4 4 6 2 9 9 0 := Z 0 0 2 (V (U o52)) (U (V (U o53)))
lemma o55 : Aug 4 6 8 5 16 0 6 := Z 6 2 3 (V o54) (V o4x)
lemma o56 : Aug 6 8 12 14 0 18 8 := Z 8 7 7 (V o4z) (V o4z)
lemma o57 : Aug 2 5 5 2 0 3 3 := Y 3 1 1 o1o o1p
lemma o58 : Aug 2 3 5 0 8 3 1 := Z 1 0 0 (V (U o15)) o3i
lemma o59 : Aug 2 3 5 3 3 0 0 := Z 0 0 3 (V of) o3c
lemma o5a : Aug 2 5 6 3 11 1 0 := Z 0 0 3 (V o58) (V o59)
lemma o5b : Aug 1 2 5 0 0 0 2 := matrix_leaf (by decide)
lemma o5c : Aug 1 2 5 0 0 5 0 := matrix_leaf (by decide)
lemma o5d : Aug 2 2 5 0 0 5 2 := X 0 0 0 o5b o5c
lemma o5e : Aug 2 4 5 1 0 4 3 := Y 4 0 1 o5d o1o
lemma o5f : Aug 4 4 5 0 1 9 8 := Z 8 0 0 (V (U o4a)) (V (U o4o))
lemma o5g : Aug 4 5 6 1 13 11 0 := Z 0 1 0 (V (U o5e)) (V (U o5f))
lemma o5h : Aug 5 6 6 4 12 0 10 := Z 10 3 1 (V (U o5a)) (V (U o5g))
lemma o5i : Aug 2 3 5 1 6 0 2 := Z 2 0 1 (V of) o1y
lemma o5j : Aug 3 3 3 0 2 3 4 := Y 3 0 0 (U o1a) (U o1b)
lemma o5k : Aug 3 3 5 0 3 7 3 := Z 3 0 0 (V (U o3o)) (V o5j)
lemma o5l : Aug 3 5 5 1 3 5 6 := Z 6 1 0 (V (U o5i)) (V o5k)
lemma o5m : Aug 1 3 3 0 4 0 2 := matrix_leaf (by decide)
lemma o5n : Aug 2 3 3 1 3 1 1 := Y 1 0 1 (U o1k) o1g
lemma o5o : Aug 3 3 3 1 1 3 3 := Z 3 0 1 (V (U o5m)) (V (U o5n))
lemma o5p : Aug 3 3 5 2 1 5 2 := Z 2 1 1 (V (U o1y)) o5o
lemma o5q : Aug 3 5 5 3 1 4 4 := Z 4 1 2 (V (U o5i)) (V o5p)
lemma o5r : Aug 5 5 6 4 9 10 0 := Z 0 1 3 (V (U o5l)) (V (U o5q))
lemma o5s : Aug 5 6 11 8 21 0 6 := Z 6 4 4 (V o5r) o5h
lemma m7b : M 1 4 3 0 2 0 0 1 0 0 0 := P (by decide)
lemma m7c : M 3 4 1 0 1 0 6 1 1 0 0 := R (by decide)
lemma m7d : M 1 2 2 0 1 1 0 1 1 0 1 := P (by decide)
lemma m7e : M 2 2 2 1 0 0 1 1 2 0 1 := K 1 0 1 m2d (N 1 2 0 2 (V (U o5)))
lemma m7f : M 3 2 2 1 0 1 1 1 1 0 1 := I 0 0 1 m7d m7e
lemma m7g : M 3 4 2 1 0 1 5 1 1 0 1 := J 1 1 0 m7f (N 1 1 2 1 (U (V o1l)))
lemma m7h : M 3 4 3 1 1 1 5 1 1 0 0 := K 5 0 1 m7c m7g
lemma m7i : M 4 4 3 1 1 1 5 1 0 0 0 := I 1 0 1 m7b m7h
lemma m7j : M 2 2 1 0 0 0 2 1 0 0 3 := R (by decide)
lemma m7k : M 2 2 2 0 0 0 2 1 0 0 4 := I 0 0 0 mb (N 1 1 0 4 o1)
lemma m7l : M 2 2 3 0 0 0 2 1 0 0 3 := K 2 0 0 m7j m7k
lemma m7m : M 2 4 3 0 6 0 2 1 0 0 3 := J 0 0 0 m7l (N 1 0 2 3 (U o2l))
lemma m7n : M 4 4 3 0 6 0 6 1 0 0 3 := I 6 0 0 m7m (N 1 2 0 3 (V o48))
lemma m7o : M 4 4 6 1 7 1 5 1 0 0 0 := K 5 1 0 m7i m7n
lemma m7p : M 1 2 4 0 4 0 0 1 0 4 0 := P (by decide)
lemma m7q : M 2 2 4 1 3 0 0 1 0 4 0 := I 3 0 1 m7p (N 1 1 4 0 oc)
lemma m7r : M 4 2 4 1 3 0 2 1 0 4 0 := I 3 1 0 m7q (N 1 2 4 0 (U o2a))
lemma m7s : M 4 2 6 1 5 1 2 1 0 4 0 := K 2 1 0 m7r (N 1 0 4 4 (U (V o2k)))
lemma m7t : M 4 6 6 2 12 0 7 1 0 0 0 := J 0 1 1 m7o m7s
lemma m7u : M 2 2 1 0 0 0 2 1 4 0 0 := R (by decide)
lemma m7v : M 2 1 2 0 1 0 0 1 4 1 1 := Q (by decide)
lemma m7w : M 2 2 2 0 1 0 2 1 4 0 1 := J 0 0 0 (N 1 4 0 1 (U o1)) m7v
lemma m7x : M 2 2 3 0 1 0 2 1 4 0 0 := K 2 0 0 m7u m7w
lemma m7y : M 2 2 1 0 0 0 2 1 6 0 0 := R (by decide)
lemma m7z : M 2 1 2 0 1 0 0 1 6 1 1 := Q (by decide)
lemma m80 : M 2 2 2 0 1 0 2 1 6 0 1 := J 0 0 0 (N 1 6 0 1 (U o1)) m7z
lemma m81 : M 2 2 3 0 1 0 2 1 6 0 0 := K 2 0 0 m7y m80
lemma m82 : M 4 2 3 0 1 0 4 1 4 0 0 := I 1 0 0 m7x m81
lemma m83 : M 4 2 6 0 3 2 4 1 4 0 0 := K 4 0 0 m82 (N 1 4 0 3 (U (V o2z)))
lemma m84 : M 4 6 6 2 12 0 10 1 4 0 0 := J 0 0 2 m83 (N 1 4 2 0 (U o4d))
lemma m85 : M 8 6 6 4 10 0 17 1 0 0 0 := I 10 2 2 m7t m84
lemma m86 : M 2 1 2 0 0 0 1 1 0 0 6 := Q (by decide)
lemma m87 : M 2 2 2 0 2 0 1 1 0 1 6 := I 2 0 0 m2r (N 1 1 1 6 o4)
lemma m88 : M 2 3 2 0 2 0 2 1 0 0 6 := J 0 0 0 m86 m87
lemma m89 : M 2 1 2 0 0 0 1 1 0 0 8 := Q (by decide)
lemma m8a : M 1 2 2 0 2 0 0 1 0 1 8 := P (by decide)
lemma m8b : M 2 2 2 0 2 0 1 1 0 1 8 := I 2 0 0 m8a (N 1 1 1 8 o4)
lemma m8c : M 2 3 2 0 2 0 2 1 0 0 8 := J 0 0 0 m89 m8b
lemma m8d : M 2 3 4 0 4 0 2 1 0 0 6 := K 2 0 0 m88 m8c
lemma m8e : M 4 3 4 1 3 1 4 1 0 0 6 := I 3 0 1 m8d (N 1 2 0 6 oj)
lemma m8f : M 4 6 4 2 9 0 7 1 0 0 6 := J 0 1 1 m8e (N 1 0 3 6 (U (V o4g)))
lemma m8g : M 8 6 4 3 8 0 18 1 0 0 6 := I 8 2 1 m8f (N 1 4 0 6 (V o4n))
lemma m8h : M 8 6 10 7 18 0 14 1 0 0 0 := K 14 4 3 m85 m8g
lemma m8i : M 1 3 4 1 4 0 0 1 8 0 0 := P (by decide)
lemma m8j : M 1 3 2 0 2 0 1 1 9 0 0 := P (by decide)
lemma m8k : M 2 1 2 0 1 0 0 1 10 0 0 := Q (by decide)
lemma m8l : M 1 2 2 0 1 0 1 1 10 1 0 := P (by decide)
lemma m8m : M 1 2 2 0 1 0 1 1 11 1 0 := P (by decide)
lemma m8n : M 2 2 2 0 1 0 2 1 10 1 0 := I 1 0 0 m8l m8m
lemma m8o : M 2 3 2 0 2 0 2 1 10 0 0 := J 0 0 0 m8k m8n
lemma m8p : M 3 3 2 0 2 0 3 1 9 0 0 := I 2 0 0 m8j m8o
lemma m8q : M 3 3 4 0 5 1 3 1 9 0 0 := K 3 0 0 m8p (N 1 9 0 2 (U (V (U o3o))))
lemma m8r : M 4 3 4 1 4 1 3 1 8 0 0 := I 4 1 0 m8i m8q
lemma m8s : M 4 6 4 2 7 0 9 1 8 0 0 := J 0 1 1 m8r (N 1 8 3 0 (U o4g))
lemma m8t : M 1 3 4 1 4 0 0 1 12 0 0 := P (by decide)
lemma m8u : M 1 3 2 0 2 0 1 1 13 0 0 := P (by decide)
lemma m8v : M 2 1 2 0 1 0 0 1 14 0 0 := Q (by decide)
lemma m8w : M 1 2 2 0 1 0 1 1 14 1 0 := P (by decide)
lemma m8x : M 1 2 2 0 1 0 1 1 15 1 0 := P (by decide)
lemma m8y : M 2 2 2 0 1 0 2 1 14 1 0 := I 1 0 0 m8w m8x
lemma m8z : M 2 3 2 0 2 0 2 1 14 0 0 := J 0 0 0 m8v m8y
lemma m90 : M 3 3 2 0 2 0 3 1 13 0 0 := I 2 0 0 m8u m8z
lemma m91 : M 3 3 4 0 5 1 3 1 13 0 0 := K 3 0 0 m90 (N 1 13 0 2 (U (V (U o3o))))
lemma m92 : M 4 3 4 1 4 1 3 1 12 0 0 := I 4 1 0 m8t m91
lemma m93 : M 4 6 4 2 7 0 9 1 12 0 0 := J 0 1 1 m92 (N 1 12 3 0 (U o4g))
lemma m94 : M 8 6 4 4 5 0 18 1 8 0 0 := I 5 2 2 m8s m93
lemma m95 : M 8 6 10 11 14 0 11 1 8 0 0 := K 11 4 7 m94 (N 1 8 0 4 (U (V o4z)))
lemma m96 : M 16 6 10 18 7 0 25 1 0 0 0 := I 7 7 11 m8h m95
lemma m97 : M 2 1 2 0 0 0 1 1 0 0 10 := Q (by decide)
lemma m98 : M 1 2 2 0 2 0 0 1 0 1 10 := P (by decide)
lemma m99 : M 2 2 2 0 2 0 1 1 0 1 10 := I 2 0 0 m98 (N 1 1 1 10 o4)
lemma m9a : M 2 3 2 0 2 0 2 1 0 0 10 := J 0 0 0 m97 m99
lemma m9b : M 2 1 2 0 0 0 1 1 0 0 12 := Q (by decide)
lemma m9c : M 1 2 2 0 2 0 0 1 0 1 12 := P (by decide)
lemma m9d : M 2 2 2 0 2 0 1 1 0 1 12 := I 2 0 0 m9c (N 1 1 1 12 o4)
lemma m9e : M 2 3 2 0 2 0 2 1 0 0 12 := J 0 0 0 m9b m9d
lemma m9f : M 2 3 4 0 4 0 2 1 0 0 10 := K 2 0 0 m9a m9e
lemma m9g : M 4 3 4 1 3 1 4 1 0 0 10 := I 3 0 1 m9f (N 1 2 0 10 oj)
lemma m9h : M 4 6 4 2 9 0 7 1 0 0 10 := J 0 1 1 m9g (N 1 0 3 10 (U (V o4g)))
lemma m9i : M 8 6 4 3 8 0 18 1 0 0 10 := I 8 2 1 m9h (N 1 4 0 10 (V o4n))
lemma m9j : M 2 1 2 0 0 0 1 1 0 0 14 := Q (by decide)
lemma m9k : M 1 2 2 0 2 0 0 1 0 1 14 := P (by decide)
lemma m9l : M 2 2 2 0 2 0 1 1 0 1 14 := I 2 0 0 m9k (N 1 1 1 14 o4)
lemma m9m : M 2 3 2 0 2 0 2 1 0 0 14 := J 0 0 0 m9j m9l
lemma m9n : M 2 1 2 0 0 0 1 1 0 0 16 := Q (by decide)
lemma m9o : M 1 2 2 0 2 0 0 1 0 1 16 := P (by decide)
lemma m9p : M 2 2 2 0 2 0 1 1 0 1 16 := I 2 0 0 m9o (N 1 1 1 16 o4)
lemma m9q : M 2 3 2 0 2 0 2 1 0 0 16 := J 0 0 0 m9n m9p
lemma m9r : M 2 3 4 0 4 0 2 1 0 0 14 := K 2 0 0 m9m m9q
lemma m9s : M 4 3 4 1 3 1 4 1 0 0 14 := I 3 0 1 m9r (N 1 2 0 14 oj)
lemma m9t : M 4 6 4 2 8 0 8 1 0 0 14 := J 0 1 1 m9s (N 1 0 3 14 (U (V o25)))
lemma m9u : M 2 4 1 1 0 0 1 1 0 0 18 := R (by decide)
lemma m9v : M 2 4 1 0 2 0 2 1 0 0 19 := R (by decide)
lemma m9w : M 2 4 2 1 2 0 1 1 0 0 18 := K 1 1 0 m9u m9v
lemma m9x : M 4 4 2 1 2 0 6 1 0 0 18 := I 2 1 0 m9w (N 1 2 0 18 (V o4k))
lemma m9y : M 4 6 2 1 4 0 9 1 0 0 18 := J 0 1 0 m9x (N 1 0 4 18 (U (V o2k)))
lemma m9z : M 2 1 2 0 0 0 1 1 0 0 20 := Q (by decide)
lemma ma0 : M 1 2 2 0 2 0 0 1 0 1 20 := P (by decide)
lemma ma1 : M 2 2 2 0 2 0 1 1 0 1 20 := I 2 0 0 ma0 (N 1 1 1 20 o4)
lemma ma2 : M 2 3 2 0 2 0 2 1 0 0 20 := J 0 0 0 m9z ma1
lemma ma3 : M 4 3 2 0 2 0 6 1 0 0 20 := I 2 0 0 ma2 (N 1 2 0 20 (V o1l))
lemma ma4 : M 4 6 2 0 6 0 10 1 0 0 20 := J 0 0 0 ma3 (N 1 0 3 20 (U (V (U o51))))
lemma ma5 : M 4 6 4 1 10 0 9 1 0 0 18 := K 9 1 0 m9y ma4
lemma ma6 : M 4 6 8 3 18 0 7 1 0 0 14 := K 7 2 1 m9t ma5
lemma ma7 : M 8 6 8 8 13 0 13 1 0 0 14 := I 13 3 5 ma6 (N 1 4 0 14 o55)
lemma ma8 : M 8 6 12 11 21 0 10 1 0 0 10 := K 10 3 8 m9i ma7
lemma ma9 : M 16 6 12 25 7 0 18 1 0 0 10 := I 7 11 14 ma8 (N 1 8 0 10 (U o56))
lemma maa : M 16 6 22 43 14 0 0 1 0 0 0 := K 0 18 25 m96 ma9
lemma mab : M 5 4 1 0 1 0 9 0 0 0 0 := R (by decide)
lemma mac : M 1 4 4 0 6 0 2 0 0 0 1 := P (by decide)
lemma mad : M 1 2 4 0 3 2 0 0 1 0 1 := P (by decide)
lemma mae : M 3 1 2 0 1 0 0 0 2 1 1 := Q (by decide)
lemma maf : M 3 2 2 0 1 0 3 0 2 0 1 := J 0 0 0 (N 0 2 0 1 (U (V oz))) mae
lemma mag : M 3 2 4 0 3 0 3 0 2 0 1 := K 3 0 0 maf (N 0 2 0 3 (U (V o10)))
lemma mah : M 4 2 4 0 3 2 3 0 1 0 1 := I 3 0 0 mad mag
lemma mai : M 4 4 4 0 6 2 7 0 1 0 1 := J 2 0 0 mah (N 0 1 2 1 (U o52))
lemma maj : M 5 4 4 0 6 2 9 0 0 0 1 := I 6 0 0 mac mai
lemma mak : M 5 4 5 0 7 2 9 0 0 0 0 := K 9 0 0 mab maj
lemma mal : M 5 6 5 2 10 0 12 0 0 0 0 := J 0 0 2 mak (N 0 0 4 0 (U o57))
lemma mam : M 5 6 11 6 22 0 8 0 0 0 0 := K 8 2 4 mal (N 0 0 0 5 o5h)
lemma man : M 5 6 22 14 43 0 0 0 0 0 0 := K 0 6 8 mam (N 0 0 0 11 o5s)
lemma leaf8 : Aug 6 21 22 59 0 0 0 := (U (combine (by decide) maa man))
lemma o5t : Aug 3 3 4 1 3 5 1 := Y 5 0 1 (U o47) (U or)
lemma o5u : Aug 3 3 4 2 2 2 2 := X 2 0 2 o50 o3d
lemma o5v : Aug 3 4 6 3 7 3 1 := Z 1 1 2 (V (U o5t)) (V o5u)
lemma o5w : Aug 2 2 2 2 0 0 0 := X 0 1 1 o5 o5
lemma o5x : Aug 2 2 4 2 1 1 0 := Z 0 0 2 o9 o5w
lemma o5y : Aug 2 4 4 0 8 2 2 := X 8 0 0 o49 (V o49)
lemma o5z : Aug 4 4 4 2 2 3 6 := Z 6 0 2 (V (U o5y)) (V (U o3w))
lemma o60 : Aug 1 2 4 0 3 3 0 := matrix_leaf (by decide)
lemma o61 : Aug 2 3 4 1 4 2 1 := Y 2 0 1 (U o60) oa
lemma o62 : Aug 2 3 4 1 4 3 0 := Y 3 0 1 (U ob) od
lemma o63 : Aug 3 4 4 2 5 1 3 := Z 3 1 1 (V (U o61)) (V (U o62))
lemma o64 : Aug 4 4 5 3 2 5 4 := Z 4 1 2 (V (U o4v)) (V (U o63))
lemma o65 : Aug 3 4 4 3 3 1 2 := Z 2 1 2 (V (U o62)) (V (U ou))
lemma o66 : Aug 4 4 5 5 2 3 1 := Z 1 2 3 (V (U oe)) (V (U o65))
lemma o67 : Aug 4 5 8 8 4 5 0 := Z 0 3 5 (V o64) (V o66)
lemma mao : M 3 1 3 0 0 2 1 1 0 0 0 := Q (by decide)
lemma map : M 3 3 1 0 0 1 3 1 0 1 0 := R (by decide)
lemma maq : M 2 1 2 0 0 1 0 1 0 1 1 := Q (by decide)
lemma mar : M 2 1 2 0 1 1 0 1 0 2 1 := Q (by decide)
lemma mas : M 2 1 2 0 0 1 1 1 0 3 1 := Q (by decide)
lemma mat : M 2 2 2 0 1 1 1 1 0 2 1 := J 1 0 0 mar mas
lemma mau : M 2 3 2 0 1 1 1 1 0 1 1 := J 1 0 0 maq mat
lemma mav : M 1 3 2 0 1 0 2 1 2 1 1 := P (by decide)
lemma maw : M 3 3 2 0 1 1 3 1 0 1 1 := I 1 0 0 mau mav
lemma max : M 3 3 3 0 1 2 3 1 0 1 0 := K 3 0 0 map maw
lemma may : M 3 4 3 0 1 2 4 1 0 0 0 := J 2 0 0 mao max
lemma maz : M 1 2 3 0 2 0 0 1 0 4 0 := P (by decide)
lemma mb0 : M 3 2 3 1 1 1 1 1 0 4 0 := I 1 0 1 maz (N 1 1 4 0 o1g)
lemma mb1 : M 1 2 3 0 2 0 0 1 0 6 0 := P (by decide)
lemma mb2 : M 3 2 3 1 1 1 1 1 0 6 0 := I 1 0 1 mb1 (N 1 1 6 0 o1g)
lemma mb3 : M 3 4 3 2 2 0 2 1 0 4 0 := J 0 1 1 mb0 mb2
lemma mb4 : M 3 8 3 2 3 0 6 1 0 0 0 := J 0 0 2 may mb3
lemma mb5 : M 1 2 2 0 0 0 0 1 0 0 3 := P (by decide)
lemma mb6 : M 3 2 2 0 0 2 2 1 0 0 3 := I 0 0 0 mb5 (N 1 1 0 3 o3)
lemma mb7 : M 3 4 2 1 1 1 3 1 0 0 3 := J 1 0 1 mb6 (N 1 0 2 3 (U (V o1g)))
lemma mb8 : M 1 2 2 0 0 0 0 1 0 0 5 := P (by decide)
lemma mb9 : M 3 2 2 0 0 2 2 1 0 0 5 := I 0 0 0 mb8 (N 1 1 0 5 o3)
lemma mba : M 1 2 2 0 0 0 0 1 0 0 7 := P (by decide)
lemma mbb : M 3 2 2 0 0 2 2 1 0 0 7 := I 0 0 0 mba (N 1 1 0 7 o3)
lemma mbc : M 3 2 4 0 0 4 2 1 0 0 5 := K 2 0 0 mb9 mbb
lemma mbd : M 3 4 4 2 2 2 2 1 0 0 5 := J 2 0 2 mbc (N 1 0 2 5 (U o3d))
lemma mbe : M 3 4 6 3 3 3 1 1 0 0 3 := K 1 1 2 mb7 mbd
lemma mbf : M 3 8 6 6 10 0 2 1 0 0 3 := J 0 3 3 mbe (N 1 0 4 3 o5v)
lemma mbg : M 3 8 9 8 13 0 0 1 0 0 0 := K 0 2 6 mb4 mbf
lemma mbh : M 2 1 2 0 0 1 0 0 0 0 0 := Q (by decide)
lemma mbi : M 2 1 2 0 0 1 0 0 0 1 0 := Q (by decide)
lemma mbj : M 2 2 2 0 0 1 0 0 0 0 0 := J 1 0 0 mbh mbi
lemma mbk : M 2 2 4 0 2 3 0 0 0 0 0 := K 0 0 0 mbj (N 0 0 0 2 (V (U o3)))
lemma mbl : M 2 4 4 2 3 1 0 0 0 0 0 := J 1 0 2 mbk (N 0 0 2 0 o5x)
lemma mbm : M 2 2 4 1 0 1 1 0 2 0 0 := K 1 0 1 m4x (N 0 2 0 2 o6)
lemma mbn : M 2 4 4 1 4 1 2 0 2 0 0 := J 1 1 0 mbm (N 0 2 2 0 (U o2y))
lemma mbo : M 4 4 4 3 2 2 2 0 0 0 0 := I 2 2 1 mbl mbn
lemma mbp : M 4 8 4 5 4 0 8 0 0 0 0 := J 0 3 2 mbo (N 0 0 4 0 o5z)
lemma mbq : M 4 8 9 13 8 0 0 0 0 0 0 := K 0 5 8 mbp (N 0 0 0 4 (V o67))
lemma leaf9 : Aug 7 8 9 23 0 0 0 := (combine (by decide) mbg mbq)
lemma o68 : Aug 2 3 4 1 2 3 1 := Y 3 0 1 (U ob) o4h
lemma o69 : Aug 2 4 5 1 2 3 3 := Z 3 0 1 (V o2a) (V o68)
lemma o6a : Aug 2 4 4 0 6 2 3 := Y 2 0 0 o3e (U o2y)
lemma o6b : Aug 2 4 5 1 7 3 1 := Y 3 0 1 (U o2g) o40
lemma o6c : Aug 2 4 9 1 13 6 1 := Z 1 0 1 (V o6a) o6b
lemma o6d : Aug 2 4 5 1 5 4 1 := Z 1 0 1 (V o3e) (V oj)
lemma o6e : Aug 2 5 9 3 5 4 2 := Z 2 1 2 (V o6d) o57
lemma o6f : Aug 2 9 9 4 18 3 3 := Z 3 1 3 (V o6c) (V o6e)
lemma o6g : Aug 2 4 4 1 4 1 3 := Y 1 0 1 o3e (U oa)
lemma o6h : Aug 3 4 4 3 2 2 2 := Z 2 1 2 (V (U o61)) (V (U ou))
lemma o6i : Aug 4 4 5 4 3 5 1 := Z 1 1 3 (V (U o6g)) (V (U o6h))
lemma o6j : Aug 3 3 4 2 1 3 2 := Z 2 1 1 (V (U o1y)) (V (U o5n))
lemma o6k : Aug 3 4 5 3 6 3 0 := Z 0 1 2 (V (U o68)) (V (U o6j))
lemma o6l : Aug 4 4 5 1 8 8 1 := Z 1 0 1 (V (U o52)) (U (V (U o25)))
lemma o6m : Aug 4 5 7 4 11 1 5 := Z 5 3 1 (V (U o6k)) (V o6l)
lemma o6n : Aug 3 3 4 0 2 6 3 := Z 3 0 0 (V (U o3r)) (V (U o1b))
lemma o6o : Aug 3 4 5 0 10 5 2 := Z 2 0 0 (V (U o2z)) (V (U o6n))
lemma o6p : Aug 4 5 7 0 15 2 10 := Z 10 0 0 (V (U o6o)) (V o2f)
lemma o6q : Aug 3 5 5 4 7 0 2 := Z 2 2 2 (V (U o1i)) (V (U o20))
lemma o6r : Aug 1 2 5 0 2 4 0 := matrix_leaf (by decide)
lemma o6s : Aug 2 2 5 0 2 3 2 := Z 2 0 0 o9 o15
lemma o6t : Aug 2 3 5 0 7 2 2 := Y 2 0 0 (U o6r) (U o6s)
lemma o6u : Aug 3 4 5 1 2 6 4 := Y 6 0 1 (U o6t) (U o5i)
lemma o6v : Aug 4 5 5 2 9 1 7 := Y 1 1 1 (U o69) (U o6u)
lemma o6w : Aug 5 5 7 6 1 9 5 := Z 5 4 2 (V (U o6q)) (V (U o6v))
lemma o6x : Aug 5 7 9 6 3 15 9 := Z 9 0 6 (V (U o6p)) (V o6w)
lemma o6y : Aug 5 5 8 4 2 14 7 := Z 7 2 2 (V (U o6v)) (V (U o6v))
lemma o6z : Aug 5 8 10 8 4 14 10 := Z 10 4 4 (V o6y) (V o6y)
lemma o70 : Aug 2 5 5 1 10 1 3 := Z 3 0 1 (V (U o2g)) (V o41)
lemma o71 : Aug 5 5 5 5 1 5 6 := Z 6 1 4 (V (U o70)) (V (U o6q))
lemma o72 : Aug 5 5 9 7 2 12 4 := Z 4 2 5 (V (U o6v)) o71
lemma o73 : Aug 5 9 10 14 4 8 5 := Z 5 7 7 (V o72) (V o72)
lemma o74 : Aug 5 10 17 22 8 15 0 := Z 0 8 14 (V o6z) (V o73)
lemma mbr : M 2 4 1 0 0 1 2 1 0 0 6 := R (by decide)
lemma mbs : M 2 4 1 0 2 0 2 1 0 0 7 := R (by decide)
lemma mbt : M 2 4 2 0 2 1 2 1 0 0 6 := K 2 0 0 mbr mbs
lemma mbu : M 2 4 4 1 2 2 1 1 0 0 4 := K 1 1 0 md mbt
lemma mbv : M 2 4 8 2 2 4 0 1 0 0 0 := K 0 1 1 ma mbu
lemma mbw : M 1 2 2 0 1 0 0 1 0 4 0 := P (by decide)
lemma mbx : M 2 2 2 1 0 0 1 1 0 4 0 := I 0 0 1 mbw (N 1 1 4 0 o2)
lemma mby : M 2 2 4 1 1 1 1 1 0 4 0 := K 1 1 0 mbx (N 1 0 4 2 o9)
lemma mbz : M 1 2 2 0 0 0 0 1 0 6 0 := P (by decide)
lemma mc0 : M 2 2 2 0 0 0 2 1 0 6 0 := I 0 0 0 mbz (N 1 1 6 0 o1)
lemma mc1 : M 2 2 4 0 0 2 2 1 0 6 0 := K 2 0 0 mc0 (N 1 0 6 2 o3)
lemma mc2 : M 2 4 4 1 1 1 3 1 0 4 0 := J 1 1 0 mby mc1
lemma mc3 : M 2 4 8 1 1 5 3 1 0 4 0 := K 3 1 0 mc2 (N 1 0 4 4 o2d)
lemma mc4 : M 2 8 8 3 3 3 3 1 0 0 0 := J 3 2 1 mbv mc3
lemma mc5 : M 1 2 2 0 0 0 0 1 0 0 8 := P (by decide)
lemma mc6 : M 2 2 2 0 0 2 0 1 0 0 8 := I 0 0 0 mc5 (N 1 1 0 8 (V o1))
lemma mc7 : M 2 4 2 1 0 1 1 1 0 0 8 := J 1 0 1 mc6 (N 1 0 2 8 o6)
lemma mc8 : M 2 4 1 0 0 1 2 1 0 0 10 := R (by decide)
lemma mc9 : M 2 4 1 0 2 0 2 1 0 0 11 := R (by decide)
lemma mca : M 2 4 2 0 2 1 2 1 0 0 10 := K 2 0 0 mc8 mc9
lemma mcb : M 2 4 4 1 2 2 1 1 0 0 8 := K 1 1 0 mc7 mca
lemma mcc : M 2 8 4 1 4 2 5 1 0 0 8 := J 2 1 0 mcb (N 1 0 4 8 o52)
lemma mcd : M 1 2 2 0 0 0 0 1 0 0 12 := P (by decide)
lemma mce : M 2 2 2 0 0 2 0 1 0 0 12 := I 0 0 0 mcd (N 1 1 0 12 (V o1))
lemma mcf : M 2 4 2 0 0 2 2 1 0 0 12 := J 2 0 0 mce (N 1 0 2 12 o3)
lemma mcg : M 1 2 2 0 0 0 0 1 0 0 15 := P (by decide)
lemma mch : M 2 2 2 0 0 2 0 1 0 0 15 := I 0 0 0 mcg (N 1 1 0 15 (V o1))
lemma mci : M 2 4 2 1 0 1 1 1 0 0 15 := J 1 0 1 mch (N 1 0 2 15 o6)
lemma mcj : M 2 4 3 1 2 1 1 1 0 0 14 := K 1 0 1 m46 mci
lemma mck : M 2 4 5 1 2 3 1 1 0 0 12 := K 1 0 1 mcf mcj
lemma mcl : M 2 8 5 2 4 2 4 1 0 0 12 := J 2 1 1 mck (N 1 0 4 12 o69)
lemma mcm : M 2 8 9 3 8 4 3 1 0 0 8 := K 3 1 2 mcc mcl
lemma mcn : M 2 8 17 6 11 7 0 1 0 0 0 := K 0 3 3 mc4 mcm
lemma mco : M 1 2 2 0 0 0 0 1 0 8 0 := P (by decide)
lemma mcp : M 2 2 2 0 0 0 2 1 0 8 0 := I 0 0 0 mco (N 1 1 8 0 o1)
lemma mcq : M 2 2 4 1 0 1 1 1 0 8 0 := K 1 0 1 mcp (N 1 0 8 2 o6)
lemma mcr : M 2 1 4 0 0 2 1 1 0 10 0 := Q (by decide)
lemma mcs : M 2 1 4 0 2 2 0 1 0 11 0 := Q (by decide)
lemma mct : M 2 2 4 0 2 2 1 1 0 10 0 := J 2 0 0 mcr mcs
lemma mcu : M 2 4 4 1 2 1 2 1 0 8 0 := J 1 1 0 mcq mct
lemma mcv : M 2 4 8 1 4 5 2 1 0 8 0 := K 2 1 0 mcu (N 1 0 8 4 (V o52))
lemma mcw : M 1 2 2 0 0 0 0 1 0 12 0 := P (by decide)
lemma mcx : M 2 2 2 0 0 0 2 1 0 12 0 := I 0 0 0 mcw (N 1 1 12 0 o1)
lemma mcy : M 2 2 4 0 0 2 2 1 0 12 0 := K 2 0 0 mcx (N 1 0 12 2 o3)
lemma mcz : M 2 1 4 0 2 2 0 1 0 14 0 := Q (by decide)
lemma md0 : M 1 2 2 0 0 0 0 1 0 15 0 := P (by decide)
lemma md1 : M 2 2 2 0 0 0 2 1 0 15 0 := I 0 0 0 md0 (N 1 1 15 0 o1)
lemma md2 : M 2 2 4 1 0 1 1 1 0 15 0 := K 1 0 1 md1 (N 1 0 15 2 o6)
lemma md3 : M 2 3 4 1 2 1 1 1 0 14 0 := J 1 0 1 mcz md2
lemma md4 : M 2 5 4 1 2 1 3 1 0 12 0 := J 1 0 1 mcy md3
lemma md5 : M 2 5 8 2 4 4 2 1 0 12 0 := K 2 1 1 md4 (N 1 0 12 4 (V o69))
lemma md6 : M 2 9 8 3 8 3 4 1 0 8 0 := J 3 1 2 mcv md5
lemma md7 : M 2 9 17 7 26 6 0 1 0 8 0 := K 0 3 4 md6 (N 1 0 8 8 o6f)
lemma md8 : M 2 17 17 13 37 0 0 1 0 0 0 := J 0 6 7 mcn md7
lemma md9 : M 1 3 2 0 0 0 1 0 0 0 0 := P (by decide)
lemma mda : M 2 2 2 0 0 0 2 0 1 0 0 := K 2 0 0 m1y m1z
lemma mdb : M 2 3 2 0 0 0 4 0 1 0 0 := J 0 0 0 mda (N 0 1 2 0 (U o1))
lemma mdc : M 2 1 2 0 0 2 0 0 3 0 0 := Q (by decide)
lemma mdd : M 2 1 2 0 0 2 0 0 3 1 0 := Q (by decide)
lemma mde : M 2 2 2 0 0 2 1 0 3 1 0 := J 2 0 0 mdd (N 0 3 2 0 (U o4))
lemma mdf : M 2 3 2 0 0 2 1 0 3 0 0 := J 2 0 0 mdc mde
lemma mdg : M 4 3 2 0 0 2 5 0 1 0 0 := I 0 0 0 mdb mdf
lemma mdh : M 5 3 2 0 0 2 6 0 0 0 0 := I 0 0 0 md9 mdg
lemma mdi : M 5 3 4 1 0 6 5 0 0 0 0 := K 5 0 1 mdh (N 0 0 0 2 (U (V (U o1z))))
lemma mdj : M 5 7 4 5 1 2 10 0 0 0 0 := J 2 1 4 mdi (N 0 0 3 0 (U (V o6i)))
lemma mdk : M 5 7 8 9 2 7 6 0 0 0 0 := K 6 5 4 mdj (N 0 0 0 4 (V (U o6m)))
lemma mdl : M 5 7 17 15 5 22 0 0 0 0 0 := K 0 9 6 mdk (N 0 0 0 8 o6x)
lemma mdm : M 5 17 17 37 13 0 0 0 0 0 0 := J 0 15 22 mdl (N 0 0 7 0 o74)
lemma leaf10 : Aug 7 17 17 52 0 0 0 := (combine (by decide) md8 mdm)
lemma o75 : Aug 2 3 3 0 6 0 2 := X 6 0 0 o3h o3h
lemma o76 : Aug 1 3 4 0 0 0 3 := matrix_leaf (by decide)
lemma o77 : Aug 1 3 4 0 0 4 0 := matrix_leaf (by decide)
lemma o78 : Aug 2 3 4 0 0 4 3 := X 0 0 0 o76 o77
lemma o79 : Aug 3 3 4 0 0 4 6 := X 0 0 0 o76 o78
lemma o7a : Aug 2 4 4 0 10 0 3 := Z 3 0 0 (V (U o4k)) (V (U o4k))
lemma o7b : Aug 3 4 8 0 16 0 6 := Z 6 0 0 o4b o4b
lemma o7c : Aug 2 3 4 0 4 4 1 := Y 4 0 0 (U ob) o2y
lemma o7d : Aug 3 4 4 2 6 1 2 := Z 2 0 2 (V (U o7c)) (V (U o3d))
lemma o7e : Aug 4 4 5 2 2 5 6 := Z 6 0 2 (V (U o4a)) (U (V (U o7d)))
lemma o7f : Aug 1 4 5 0 4 4 0 := matrix_leaf (by decide)
lemma o7g : Aug 2 4 5 2 2 2 2 := Y 2 1 1 o40 o40
lemma o7h : Aug 3 4 5 2 2 6 2 := X 2 0 2 o7f o7g
lemma o7i : Aug 4 5 7 4 11 8 0 := Z 0 2 2 (V (U o7h)) (V (U o7e))
lemma o7j : Aug 1 3 5 0 3 4 0 := matrix_leaf (by decide)
lemma o7k : Aug 3 3 3 0 1 2 6 := Z 6 0 0 (V (U o3h)) (V (U o3i))
lemma o7l : Aug 3 3 5 0 2 3 6 := Z 6 0 0 (V (U o3i)) o7k
lemma o7m : Aug 3 4 5 0 6 3 6 := Y 3 0 0 (U o7j) o7l
lemma o7n : Aug 1 4 5 0 10 0 2 := matrix_leaf (by decide)
lemma o7o : Aug 2 4 5 0 10 0 4 := X 10 0 0 o7n o7n
lemma o7p : Aug 3 4 5 0 10 0 6 := X 10 0 0 o7n o7o
lemma o7q : Aug 3 5 6 3 0 6 4 := Z 4 1 2 (V (U o5i)) (V o31)
lemma o7r : Aug 3 5 10 5 0 10 2 := Z 2 2 3 (V o31) o7q
lemma o7s : Aug 4 5 5 0 0 10 10 := Z 10 0 0 (V (U o7o)) (V (U o7p))
lemma o7t : Aug 4 5 5 0 5 6 10 := Z 10 0 0 (V (U o7o)) (V (U o6o))
lemma o7u : Aug 4 5 10 0 5 16 10 := Z 10 0 0 o7s o7t
lemma o7v : Aug 5 7 10 5 26 0 12 := Y 0 5 0 (U o7r) (U o7u)
lemma o7w : Aug 2 5 10 0 25 0 5 := Z 5 0 0 (V o2b) o2o
lemma o7x : Aug 2 2 5 0 1 4 2 := Z 2 0 0 o3 o15
lemma o7y : Aug 2 3 5 0 4 4 2 := Y 4 0 0 (U o1f) o7x
lemma o7z : Aug 2 5 5 0 10 2 4 := Z 4 0 0 (V (U o2g)) (V o7y)
lemma o80 : Aug 1 5 5 0 15 0 2 := matrix_leaf (by decide)
lemma o81 : Aug 2 5 5 0 15 0 4 := X 15 0 0 o80 o80
lemma o82 : Aug 2 5 10 0 25 2 4 := Z 4 0 0 o7z o81
lemma o83 : Aug 4 5 10 0 25 2 9 := X 25 0 0 o7w o82
lemma o84 : Aug 1 5 5 0 10 0 3 := matrix_leaf (by decide)
lemma o85 : Aug 2 5 5 0 10 0 6 := X 10 0 0 o84 o84
lemma o86 : Aug 3 5 5 0 10 2 7 := X 10 0 0 o84 o7z
lemma o87 : Aug 5 5 5 0 2 10 13 := Y 10 0 0 (U o85) (U o86)
lemma o88 : Aug 5 5 7 2 13 16 0 := Z 0 2 0 (V (U o57)) (V (U o87))
lemma o89 : Aug 1 3 5 1 8 0 0 := matrix_leaf (by decide)
lemma o8a : Aug 2 3 5 2 7 0 0 := X 7 1 1 o89 o89
lemma o8b : Aug 3 3 5 0 1 9 3 := Z 3 0 0 (V (U o3r)) (V o3p)
lemma o8c : Aug 3 5 5 2 1 3 7 := Z 7 2 0 (V (U o8a)) (V o8b)
lemma o8d : Aug 3 4 5 1 9 2 3 := Z 3 0 1 (V (U o7c)) (V (U o5t))
lemma o8e : Aug 4 5 5 1 2 7 9 := Z 9 0 1 (V (U o7o)) (V (U o8d))
lemma o8f : Aug 5 5 7 3 12 14 0 := Z 0 2 1 (V (U o8c)) (U (V (U o8e)))
lemma o8g : Aug 5 7 10 5 30 0 10 := Z 10 2 3 (V (U o88)) (V (U o8f))
lemma o8h : Aug 3 4 5 0 0 10 4 := Z 4 0 0 (V (U o51)) (V o79)
lemma o8i : Aug 4 4 5 0 0 10 8 := Z 8 0 0 (V (U o4a)) (V (U o4b))
lemma o8j : Aug 4 5 7 0 20 12 0 := Z 0 0 0 (V (U o8h)) (V (U o8i))
lemma o8k : Aug 2 3 5 0 10 0 2 := Z 2 0 0 (V (U o1l)) o75
lemma o8l : Aug 3 3 3 0 0 3 6 := X 0 0 0 o23 o24
lemma o8m : Aug 3 3 5 0 0 10 3 := Z 3 0 0 (V (U o3r)) (V o8l)
lemma o8n : Aug 3 5 5 0 0 5 10 := Z 10 0 0 (V (U o8k)) (V o8m)
lemma o8o : Aug 5 5 7 0 15 20 0 := Z 0 0 0 (V (U o8n)) (V (U o7s))
lemma o8p : Aug 5 7 9 0 27 0 20 := Z 20 0 0 (V (U o8j)) (V o8o)
lemma o8q : Aug 3 5 5 0 5 5 7 := Z 7 0 0 (V (U o6t)) (V o5k)
lemma o8r : Aug 2 4 4 2 4 0 2 := Z 2 1 1 (V od) (V od)
lemma o8s : Aug 3 4 4 3 3 0 3 := Z 3 0 3 (V (U o47)) (V o43)
lemma o8t : Aug 4 4 5 5 0 5 1 := Z 1 2 3 (V (U o8r)) (V (U o8s))
lemma o8u : Aug 4 5 5 5 0 3 5 := Z 5 0 5 (V (U o7n)) (V o8t)
lemma o8v : Aug 5 5 7 5 10 10 0 := Z 0 0 5 (V (U o8q)) (U (V (U o8u)))
lemma o8w : Aug 5 7 9 9 18 0 6 := Z 6 4 5 (V (U o7i)) (V o8v)
lemma o8x : Aug 7 9 10 9 0 26 18 := Z 18 0 9 (V (U o8p)) (V (U o8w))
lemma o8y : Aug 5 7 10 6 24 0 11 := Z 11 3 3 (V o8f) (V o8f)
lemma o8z : Aug 3 5 7 0 20 9 0 := Z 0 0 0 (V (U o8m)) (V o7p)
lemma o90 : Aug 5 7 7 0 21 0 20 := Z 20 0 0 (V (U o8z)) (V (U o8j))
lemma o91 : Aug 1 3 4 0 3 3 0 := matrix_leaf (by decide)
lemma o92 : Aug 2 3 4 0 3 6 0 := X 3 0 0 o91 o91
lemma o93 : Aug 2 3 4 3 0 1 0 := Y 1 1 2 (U oc) o3v
lemma o94 : Aug 3 3 4 3 0 4 0 := X 0 0 3 o91 o93
lemma o95 : Aug 3 4 5 3 10 0 0 := Z 0 0 3 (V (U o92)) (V (U o94))
lemma o96 : Aug 3 5 7 3 12 6 0 := Z 0 0 3 (V o7l) (V o95)
lemma o97 : Aug 5 7 7 7 14 0 8 := Z 8 3 4 (V (U o96)) (V (U o7i))
lemma o98 : Aug 7 7 10 7 0 28 14 := Z 14 0 7 (V (U o90)) (V (U o97))
lemma o99 : Aug 5 7 8 0 24 0 20 := Z 20 0 0 (V (U o8j)) (V (U o8j))
lemma o9a : Aug 5 7 8 8 16 0 7 := Z 7 4 4 (V (U o7i)) (V (U o7i))
lemma o9b : Aug 7 8 10 8 0 27 16 := Z 16 0 8 (V (U o99)) (V (U o9a))
lemma o9c : Aug 7 10 15 15 0 30 20 := Z 20 7 8 (V o98) (V o9b)
lemma o9d : Aug 2 4 4 1 8 0 2 := Z 2 0 1 (V (U o4k)) (V (U od))
lemma o9e : Aug 4 4 4 2 0 4 7 := Z 7 1 1 (V (U o9d)) (V (U o9d))
lemma o9f : Aug 4 4 4 0 0 8 8 := Z 8 0 0 (V (U o4a)) (V (U o4a))
lemma o9g : Aug 4 4 7 0 14 14 0 := Z 0 0 0 (V (U o2e)) (V (U o9f))
lemma o9h : Aug 1 3 4 0 4 3 0 := matrix_leaf (by decide)
lemma o9i : Aug 1 4 4 1 9 0 0 := matrix_leaf (by decide)
lemma o9j : Aug 3 4 4 1 9 0 3 := X 9 1 0 o9i o7a
lemma o9k : Aug 3 4 5 1 12 0 3 := Z 3 0 1 (V (U o9h)) o9j
lemma o9l : Aug 1 3 4 0 8 0 1 := matrix_leaf (by decide)
lemma o9m : Aug 2 3 4 0 8 0 2 := X 8 0 0 o9l o9l
lemma o9n : Aug 3 4 4 0 0 4 8 := Z 8 0 0 (V (U o9m)) (V (U o9m))
lemma o9o : Aug 4 4 7 0 12 16 0 := Z 0 0 0 (V (U o9n)) (V (U o9f))
lemma o9p : Aug 4 7 8 0 24 0 16 := Z 16 0 0 (V o9o) (V o9o)
lemma o9q : Aug 7 8 9 8 0 23 16 := Z 16 0 8 (V (U o9p)) (V (U o9a))
lemma o9r : Aug 4 7 9 4 27 0 8 := Z 8 0 4 (V (U o9o)) (V o7i)
lemma o9s : Aug 2 4 5 2 0 3 2 := Y 3 1 1 o1o o1o
lemma o9t : Aug 4 5 5 0 10 2 10 := X 10 0 0 o85 o7z
lemma o9u : Aug 4 5 7 2 13 12 0 := Z 0 2 0 (V (U o9s)) (V o9t)
lemma o9v : Aug 5 7 9 5 26 0 10 := Z 10 2 3 (V (U o9u)) (V (U o8f))
lemma o9w : Aug 7 9 9 9 0 18 22 := Z 22 4 5 (V (U o9r)) (V (U o9v))
lemma o9x : Aug 7 9 17 17 0 34 14 := Z 14 8 9 (V o9q) o9w
lemma mdn : M 2 2 1 0 0 0 1 1 0 0 0 := R (by decide)
lemma mdo : M 2 2 1 0 0 0 1 1 0 0 1 := R (by decide)
lemma mdp : M 2 2 2 0 0 0 1 1 0 0 0 := K 1 0 0 mdn mdo
lemma mdq : M 2 1 2 0 0 0 1 1 0 2 0 := Q (by decide)
lemma mdr : M 2 3 2 0 0 0 2 1 0 0 0 := J 0 0 0 mdp mdq
lemma mds : M 2 1 2 0 0 0 1 1 0 0 2 := Q (by decide)
lemma mdt : M 1 2 2 0 2 0 0 1 0 1 2 := P (by decide)
lemma mdu : M 2 2 2 0 2 0 1 1 0 1 2 := I 2 0 0 mdt (N 1 1 1 2 o4)
lemma mdv : M 2 3 2 0 2 0 2 1 0 0 2 := J 0 0 0 mds mdu
lemma mdw : M 2 3 4 0 2 0 2 1 0 0 0 := K 2 0 0 mdr mdv
lemma mdx : M 3 3 2 0 0 0 6 1 2 0 0 := J 0 0 0 m6c (N 1 2 2 0 (U (V oz)))
lemma mdy : M 3 3 4 0 2 0 6 1 2 0 0 := K 6 0 0 mdx (N 1 2 0 2 (U (V (U o75))))
lemma mdz : M 5 3 4 0 2 0 8 1 0 0 0 := I 2 0 0 mdw mdy
lemma me0 : M 2 1 2 0 0 0 1 1 0 0 4 := Q (by decide)
lemma me1 : M 1 2 2 0 2 0 0 1 0 1 4 := P (by decide)
lemma me2 : M 2 2 2 0 2 0 1 1 0 1 4 := I 2 0 0 me1 (N 1 1 1 4 o4)
lemma me3 : M 2 3 2 0 2 0 2 1 0 0 4 := J 0 0 0 me0 me2
lemma me4 : M 2 3 4 0 4 0 2 1 0 0 4 := K 2 0 0 me3 m88
lemma me5 : M 5 3 4 0 4 0 8 1 0 0 4 := I 4 0 0 me4 (N 1 2 0 4 (U o79))
lemma me6 : M 5 3 8 0 6 0 8 1 0 0 0 := K 8 0 0 mdz me5
lemma me7 : M 1 2 2 0 0 0 0 1 0 3 0 := P (by decide)
lemma me8 : M 2 2 2 0 0 0 2 1 0 3 0 := I 0 0 0 me7 (N 1 1 3 0 o1)
lemma me9 : M 2 2 4 0 2 0 2 1 0 3 0 := K 2 0 0 me8 (N 1 0 3 2 (U o3))
lemma mea : M 1 2 4 0 4 0 0 1 0 5 0 := P (by decide)
lemma meb : M 2 2 4 0 4 0 1 1 0 5 0 := I 4 0 0 mea (N 1 1 5 0 o2x)
lemma mec : M 2 4 4 0 6 0 3 1 0 3 0 := J 0 0 0 me9 meb
lemma med : M 2 4 8 0 16 0 3 1 0 3 0 := K 3 0 0 mec (N 1 0 3 4 o7a)
lemma mee : M 5 4 8 0 16 0 9 1 0 3 0 := I 16 0 0 med (N 1 2 3 0 o7b)
lemma mef : M 5 7 8 0 22 0 17 1 0 0 0 := J 0 0 0 me6 mee
lemma meg : M 2 3 2 0 0 0 4 1 5 0 0 := J 0 0 0 m1b (N 1 5 2 0 (U o1))
lemma meh : M 2 3 4 0 2 0 4 1 5 0 0 := K 4 0 0 meg (N 1 5 0 2 (V o1l))
lemma mei : M 1 2 4 0 2 2 0 1 7 0 0 := P (by decide)
lemma mej : M 2 2 1 0 0 0 2 1 8 0 0 := R (by decide)
lemma mek : M 2 2 1 0 0 0 2 1 8 0 1 := R (by decide)
lemma mel : M 2 2 2 0 0 0 2 1 8 0 0 := K 2 0 0 mej mek
lemma mem : M 2 2 4 2 0 0 0 1 8 0 0 := K 0 0 2 mel (N 1 8 0 2 o5w)
lemma men : M 3 2 4 2 0 2 0 1 7 0 0 := I 0 0 2 mei mem
lemma meo : M 3 3 4 2 0 2 2 1 7 0 0 := J 2 2 0 men (N 1 7 2 0 (U o50))
lemma mep : M 5 3 4 2 0 2 6 1 5 0 0 := I 0 0 2 meh meo
lemma meq : M 5 7 4 4 6 0 11 1 5 0 0 := J 0 2 2 mep (N 1 5 3 0 (U (V o7e)))
lemma mer : M 5 7 8 8 14 0 7 1 5 0 0 := K 7 4 4 meq (N 1 5 0 4 (V (U o7i)))
lemma mes : M 10 7 8 8 14 0 24 1 0 0 0 := I 14 0 8 mef mer
lemma met : M 2 4 1 0 0 1 2 1 0 0 8 := R (by decide)
lemma meu : M 2 4 1 0 2 0 2 1 0 0 9 := R (by decide)
lemma mev : M 2 4 2 0 2 1 2 1 0 0 8 := K 2 0 0 met meu
lemma mew : M 2 4 1 0 2 0 2 1 0 0 10 := R (by decide)
lemma mex : M 2 4 1 0 0 1 2 1 0 0 11 := R (by decide)
lemma mey : M 2 4 1 0 2 0 2 1 0 0 12 := R (by decide)
lemma mez : M 2 4 2 0 2 1 2 1 0 0 11 := K 2 0 0 mex mey
lemma mf0 : M 2 4 3 0 4 1 2 1 0 0 10 := K 2 0 0 mew mez
lemma mf1 : M 2 4 5 0 6 2 2 1 0 0 8 := K 2 0 0 mev mf0
lemma mf2 : M 5 4 5 0 6 5 8 1 0 0 8 := I 6 0 0 mf1 (N 1 2 0 8 o7m)
lemma mf3 : M 1 2 2 0 0 0 0 1 0 0 13 := P (by decide)
lemma mf4 : M 2 2 2 0 0 0 2 1 0 0 13 := I 0 0 0 mf3 (N 1 1 0 13 o1)
lemma mf5 : M 2 4 2 0 4 0 2 1 0 0 13 := J 0 0 0 mf4 (N 1 0 2 13 (U (V o8)))
lemma mf6 : M 2 2 1 0 0 0 2 1 0 0 15 := R (by decide)
lemma mf7 : M 1 2 2 0 0 0 0 1 0 0 16 := P (by decide)
lemma mf8 : M 2 2 2 0 0 0 2 1 0 0 16 := I 0 0 0 mf7 (N 1 1 0 16 o1)
lemma mf9 : M 2 2 3 0 0 0 2 1 0 0 15 := K 2 0 0 mf6 mf8
lemma mfa : M 2 4 3 0 6 0 2 1 0 0 15 := J 0 0 0 mf9 (N 1 0 2 15 (U o2l))
lemma mfb : M 2 4 5 0 10 0 2 1 0 0 13 := K 2 0 0 mf5 mfa
lemma mfc : M 5 4 5 0 10 0 8 1 0 0 13 := I 10 0 0 mfb (N 1 2 0 13 o7p)
lemma mfd : M 5 4 10 0 16 5 8 1 0 0 8 := K 8 0 0 mf2 mfc
lemma mfe : M 5 7 10 5 26 0 10 1 0 0 8 := J 0 0 5 mfd (N 1 0 4 8 (U o7r))
lemma mff : M 10 7 10 10 21 0 22 1 0 0 8 := I 21 5 5 mfe (N 1 5 0 8 o7v)
lemma mfg : M 10 7 18 18 35 0 14 1 0 0 0 := K 14 8 10 mes mff
lemma mfh : M 2 2 1 0 0 0 2 1 10 0 0 := R (by decide)
lemma mfi : M 2 2 1 0 0 0 2 1 10 0 1 := R (by decide)
lemma mfj : M 2 2 2 0 0 0 2 1 10 0 0 := K 2 0 0 mfh mfi
lemma mfk : M 2 2 4 0 2 0 2 1 10 0 0 := K 2 0 0 mfj (N 1 10 0 2 (U o3))
lemma mfl : M 3 2 1 0 0 0 3 1 12 0 0 := R (by decide)
lemma mfm : M 3 2 1 0 0 0 3 1 12 0 1 := R (by decide)
lemma mfn : M 3 2 2 0 0 0 3 1 12 0 0 := K 3 0 0 mfl mfm
lemma mfo : M 3 2 4 1 1 0 2 1 12 0 0 := K 2 0 1 mfn (N 1 12 0 2 (U (V oi)))
lemma mfp : M 5 2 4 1 1 0 4 1 10 0 0 := I 1 0 1 mfk mfo
lemma mfq : M 2 2 1 0 0 0 2 1 15 0 1 := R (by decide)
lemma mfr : M 2 2 2 0 0 0 2 1 15 0 0 := K 2 0 0 m3n mfq
lemma mfs : M 2 2 4 0 2 0 2 1 15 0 0 := K 2 0 0 mfr (N 1 15 0 2 (U o3))
lemma mft : M 3 2 1 0 0 0 3 1 17 0 0 := R (by decide)
lemma mfu : M 3 2 1 0 0 0 3 1 17 0 1 := R (by decide)
lemma mfv : M 3 2 2 0 0 0 3 1 17 0 0 := K 3 0 0 mft mfu
lemma mfw : M 3 2 4 1 1 0 2 1 17 0 0 := K 2 0 1 mfv (N 1 17 0 2 (U (V oi)))
lemma mfx : M 5 2 4 1 1 0 4 1 15 0 0 := I 1 0 1 mfs mfw
lemma mfy : M 10 2 4 2 0 0 8 1 10 0 0 := I 0 1 1 mfp mfx
lemma mfz : M 10 7 4 2 9 0 33 1 10 0 0 := J 0 2 0 mfy (N 1 10 2 0 (U (V (U o83))))
lemma mg0 : M 10 7 9 7 19 0 28 1 10 0 0 := K 28 2 5 mfz (N 1 10 0 4 (U (V (U o8g))))
lemma mg1 : M 10 7 18 16 37 0 19 1 10 0 0 := K 19 7 9 mg0 (N 1 10 0 9 (U (V o8x)))
lemma mg2 : M 20 7 18 34 19 0 33 1 0 0 0 := I 19 18 16 mfg mg1
lemma mg3 : M 2 1 2 0 0 0 1 1 0 0 18 := Q (by decide)
lemma mg4 : M 1 2 2 0 2 0 0 1 0 1 18 := P (by decide)
lemma mg5 : M 2 2 2 0 2 0 1 1 0 1 18 := I 2 0 0 mg4 (N 1 1 1 18 o4)
lemma mg6 : M 2 3 2 0 2 0 2 1 0 0 18 := J 0 0 0 mg3 mg5
lemma mg7 : M 2 1 3 0 0 0 1 1 0 0 20 := Q (by decide)
lemma mg8 : M 2 2 1 0 1 0 1 1 0 1 20 := R (by decide)
lemma mg9 : M 1 2 2 0 2 0 0 1 0 1 21 := P (by decide)
lemma mga : M 2 2 2 0 2 0 1 1 0 1 21 := I 2 0 0 mg9 (N 1 1 1 21 o4)
lemma mgb : M 2 2 3 0 3 0 1 1 0 1 20 := K 1 0 0 mg8 mga
lemma mgc : M 2 3 3 0 3 0 2 1 0 0 20 := J 0 0 0 mg7 mgb
lemma mgd : M 2 3 5 0 5 0 2 1 0 0 18 := K 2 0 0 mg6 mgc
lemma mge : M 5 3 5 2 3 1 5 1 0 0 18 := I 3 0 2 mgd (N 1 2 0 18 (U o3q))
lemma mgf : M 5 7 5 3 12 0 12 1 0 0 18 := J 0 2 1 mge (N 1 0 3 18 (U (V o8e)))
lemma mgg : M 10 7 5 6 9 0 26 1 0 0 18 := I 9 3 3 mgf (N 1 5 0 18 (V o8f))
lemma mgh : M 2 1 2 0 0 0 1 1 0 0 23 := Q (by decide)
lemma mgi : M 1 2 2 0 2 0 0 1 0 1 23 := P (by decide)
lemma mgj : M 2 2 2 0 2 0 1 1 0 1 23 := I 2 0 0 mgi (N 1 1 1 23 o4)
lemma mgk : M 2 3 2 0 2 0 2 1 0 0 23 := J 0 0 0 mgh mgj
lemma mgl : M 2 1 3 0 0 0 1 1 0 0 25 := Q (by decide)
lemma mgm : M 2 2 1 0 1 0 1 1 0 1 25 := R (by decide)
lemma mgn : M 1 2 2 0 2 0 0 1 0 1 26 := P (by decide)
lemma mgo : M 2 2 2 0 2 0 1 1 0 1 26 := I 2 0 0 mgn (N 1 1 1 26 o4)
lemma mgp : M 2 2 3 0 3 0 1 1 0 1 25 := K 1 0 0 mgm mgo
lemma mgq : M 2 3 3 0 3 0 2 1 0 0 25 := J 0 0 0 mgl mgp
lemma mgr : M 2 3 5 0 5 0 2 1 0 0 23 := K 2 0 0 mgk mgq
lemma mgs : M 5 3 5 2 3 1 5 1 0 0 23 := I 3 0 2 mgr (N 1 2 0 23 (U o3q))
lemma mgt : M 5 7 5 3 12 0 12 1 0 0 23 := J 0 2 1 mgs (N 1 0 3 23 (U (V o8e)))
lemma mgu : M 2 1 2 0 0 0 1 1 0 0 28 := Q (by decide)
lemma mgv : M 1 2 2 0 2 0 0 1 0 1 28 := P (by decide)
lemma mgw : M 2 2 2 0 2 0 1 1 0 1 28 := I 2 0 0 mgv (N 1 1 1 28 o4)
lemma mgx : M 2 3 2 0 2 0 2 1 0 0 28 := J 0 0 0 mgu mgw
lemma mgy : M 2 1 3 0 0 0 1 1 0 0 30 := Q (by decide)
lemma mgz : M 2 2 1 0 1 0 1 1 0 1 30 := R (by decide)
lemma mh0 : M 1 2 2 0 2 0 0 1 0 1 31 := P (by decide)
lemma mh1 : M 2 2 2 0 2 0 1 1 0 1 31 := I 2 0 0 mh0 (N 1 1 1 31 o4)
lemma mh2 : M 2 2 3 0 3 0 1 1 0 1 30 := K 1 0 0 mgz mh1
lemma mh3 : M 2 3 3 0 3 0 2 1 0 0 30 := J 0 0 0 mgy mh2
lemma mh4 : M 2 3 5 0 5 0 2 1 0 0 28 := K 2 0 0 mgx mh3
lemma mh5 : M 5 3 5 2 3 1 5 1 0 0 28 := I 3 0 2 mh4 (N 1 2 0 28 (U o3q))
lemma mh6 : M 5 7 5 3 12 0 12 1 0 0 28 := J 0 2 1 mh5 (N 1 0 3 28 (U (V o8e)))
lemma mh7 : M 5 7 10 6 24 0 9 1 0 0 23 := K 9 3 3 mgt mh6
lemma mh8 : M 10 7 10 12 18 0 20 1 0 0 23 := I 18 6 6 mh7 (N 1 5 0 23 o8y)
lemma mh9 : M 10 7 15 18 27 0 14 1 0 0 18 := K 14 6 12 mgg mh8
lemma mha : M 20 7 15 33 12 0 34 1 0 0 18 := I 12 18 15 mh9 (N 1 10 0 18 (U o9c))
lemma mhb : M 20 7 33 67 31 0 0 1 0 0 0 := K 0 34 33 mg2 mha
lemma mhc : M 2 3 2 0 0 0 3 0 0 0 0 := J 0 0 0 mu (N 0 0 2 0 (U o1))
lemma mhd : M 2 3 4 0 3 0 3 0 0 0 0 := K 3 0 0 mhc (N 0 0 0 2 (V of))
lemma mhe : M 2 1 2 0 1 0 0 0 2 0 0 := Q (by decide)
lemma mhf : M 1 2 2 0 1 0 1 0 3 1 0 := P (by decide)
lemma mhg : M 2 2 2 0 1 0 2 0 2 1 0 := I 1 0 0 m63 mhf
lemma mhh : M 2 3 2 0 2 0 2 0 2 0 0 := J 0 0 0 mhe mhg
lemma mhi : M 2 3 4 0 3 2 2 0 2 0 0 := K 2 0 0 mhh (N 0 2 0 2 (V o15))
lemma mhj : M 4 3 4 0 3 2 5 0 0 0 0 := I 3 0 0 mhd mhi
lemma mhk : M 4 7 4 2 7 0 12 0 0 0 0 := J 0 0 2 mhj (N 0 0 3 0 (U o9e))
lemma mhl : M 4 7 8 2 21 0 12 0 0 0 0 := K 12 2 0 mhk (N 0 0 0 4 (V o9g))
lemma mhm : M 2 1 3 0 2 0 0 0 4 0 0 := Q (by decide)
lemma mhn : M 1 2 2 0 1 0 1 0 4 1 1 := P (by decide)
lemma mho : M 1 2 2 0 1 0 1 0 5 1 1 := P (by decide)
lemma mhp : M 2 2 2 0 1 0 2 0 4 1 1 := I 1 0 0 mhn mho
lemma mhq : M 2 2 3 0 2 0 2 0 4 1 0 := K 2 0 0 (N 0 4 1 0 (U (V (U o4)))) mhp
lemma mhr : M 2 3 3 0 4 0 2 0 4 0 0 := J 0 0 0 mhm mhq
lemma mhs : M 1 3 3 0 4 0 1 0 6 0 0 := P (by decide)
lemma mht : M 1 3 3 0 4 1 0 0 7 0 0 := P (by decide)
lemma mhu : M 1 3 3 0 4 0 1 0 8 0 0 := P (by decide)
lemma mhv : M 2 3 3 0 4 1 1 0 7 0 0 := I 4 0 0 mht mhu
lemma mhw : M 3 3 3 0 4 1 2 0 6 0 0 := I 4 0 0 mhs mhv
lemma mhx : M 5 3 3 0 4 1 4 0 4 0 0 := I 4 0 0 mhr mhw
lemma mhy : M 5 7 3 1 7 0 16 0 4 0 0 := J 0 0 1 mhx (N 0 4 3 0 (U (V (U o9k))))
lemma mhz : M 5 7 8 4 19 0 13 0 4 0 0 := K 13 1 3 mhy (N 0 4 0 3 (V o8f))
lemma mi0 : M 9 7 8 6 17 0 25 0 0 0 0 := I 17 2 4 mhl mhz
lemma mi1 : M 9 7 16 14 33 0 17 0 0 0 0 := K 17 6 8 mi0 (N 0 0 0 8 (U (V o9q)))
lemma mi2 : M 9 7 33 31 67 0 0 0 0 0 0 := K 0 14 17 mi1 (N 0 0 0 16 (U o9x))
lemma leaf14 : Aug 7 29 33 100 0 0 0 := (U (combine (by decide) mhb mi2))
lemma o9y : Aug 2 2 3 0 0 0 4 := Z 4 0 0 (V (U o7)) o8
lemma o9z : Aug 2 4 5 3 4 0 1 := Z 1 1 2 (V od) (V o3d)
lemma oa0 : Aug 2 4 4 0 6 0 5 := Z 5 0 0 (V o4k) (V o4k)
lemma oa1 : Aug 1 4 4 0 12 0 1 := matrix_leaf (by decide)
lemma oa2 : Aug 2 4 4 0 12 0 2 := X 12 0 0 oa1 oa1
lemma oa3 : Aug 2 4 4 0 12 1 1 := X 12 0 0 (V oa1) oa1
lemma oa4 : Aug 3 4 4 0 12 1 2 := X 12 0 0 oa1 oa3
lemma oa5 : Aug 4 4 5 0 1 4 12 := Z 12 0 0 (V (U oa2)) (V (U oa4))
lemma oa6 : Aug 4 5 6 2 3 14 2 := Z 2 2 0 (V (U o7g)) (V oa5)
lemma oa7 : Aug 2 4 5 1 8 0 3 := Y 0 0 1 (U o7x) (U o1o)
lemma oa8 : Aug 2 4 4 0 6 1 4 := Z 4 0 0 (V o2y) (V o4t)
lemma oa9 : Aug 3 4 4 1 5 2 4 := Z 4 0 1 (V (U o3f)) (V (U o62))
lemma oaa : Aug 4 4 5 1 3 8 5 := Z 5 0 1 (V (U oa8)) (V (U oa9))
lemma oab : Aug 4 5 6 2 3 8 7 := Z 7 1 1 (V (U oa7)) (V oaa)
lemma oac : Aug 2 4 5 2 4 1 2 := Z 2 1 1 (V od) (V o68)
lemma oad : Aug 2 2 4 0 2 6 0 := X 2 0 0 oq oq
lemma oae : Aug 2 4 4 0 10 1 2 := Z 2 0 0 (V (U o2y)) (V (U oad))
lemma oaf : Aug 3 4 4 1 9 1 2 := X 9 1 0 o9i oae
lemma oag : Aug 4 4 5 1 1 5 9 := Z 9 0 1 (V (U o7a)) (V (U oaf))
lemma oah : Aug 4 5 6 3 2 11 3 := Z 3 2 1 (V (U oac)) (V oag)
lemma oai : Aug 5 6 8 5 19 10 0 := Z 0 2 3 (V (U oab)) (V (U oah))
lemma oaj : Aug 3 3 4 0 3 5 3 := Z 3 0 0 (V (U o3o)) (V (U o1b))
lemma oak : Aug 3 4 5 1 6 3 4 := Z 4 1 0 (V (U o62)) (V oaj)
lemma oal : Aug 2 4 5 2 7 1 1 := Z 1 1 1 (V (U od)) (V o61)
lemma oam : Aug 3 4 5 2 7 1 3 := Y 1 0 2 (U o7j) (U o3q)
lemma oan : Aug 4 5 5 4 2 4 5 := Z 5 2 2 (V (U oal)) (V (U oam))
lemma oao : Aug 3 4 5 1 7 1 5 := Z 5 0 1 (V (U o48)) (V o5t)
lemma oap : Aug 4 5 6 2 2 10 6 := Z 6 1 1 (V (U oao)) (V (U oao))
lemma oaq : Aug 5 6 8 4 20 12 0 := Z 0 2 2 (V (U oap)) (V (U oap))
lemma oar : Aug 6 8 10 9 22 0 15 := Z 15 4 5 (V (U oaq)) (V (U oai))
lemma oas : Aug 1 2 3 0 2 1 1 := matrix_leaf (by decide)
lemma oat : Aug 2 2 3 0 2 3 1 := X 2 0 0 oas o1k
lemma oau : Aug 2 3 4 0 4 3 2 := Z 2 0 0 (V o15) (V (U oat))
lemma oav : Aug 3 4 5 3 7 1 1 := Z 1 2 1 (V (U o3d)) (V (U o5t))
lemma oaw : Aug 4 5 5 3 1 5 7 := Z 7 0 3 (V (U o7o)) (V (U oav))
lemma oax : Aug 2 2 5 0 2 8 0 := X 2 0 0 o6r o6r
lemma oay : Aug 2 4 5 0 11 2 2 := Y 2 0 0 (U o6s) (U oax)
lemma oaz : Aug 3 4 5 0 11 3 3 := Z 3 0 0 (V (U o92)) (V (U oaj))
lemma ob0 : Aug 4 5 5 0 5 5 11 := Z 11 0 0 (V (U oay)) (V (U oaz))
lemma ob1 : Aug 5 5 8 5 10 14 0 := Z 0 0 5 (V (U ob0)) (U (V (U o8u)))
lemma ob2 : Aug 5 8 10 10 20 0 9 := Z 9 5 5 (V ob1) (V ob1)
lemma mi3 : M 1 2 3 0 0 0 0 1 0 0 0 := P (by decide)
lemma mi4 : M 2 1 2 0 0 2 0 1 1 0 0 := Q (by decide)
lemma mi5 : M 2 1 2 0 0 2 0 1 1 1 0 := Q (by decide)
lemma mi6 : M 2 2 2 0 0 2 0 1 1 0 0 := J 2 0 0 mi4 mi5
lemma mi7 : M 2 2 3 0 0 4 0 1 1 0 0 := K 0 0 0 mi6 (N 1 1 0 2 (V (U o1)))
lemma mi8 : M 3 2 3 0 0 4 0 1 0 0 0 := I 0 0 0 mi3 mi7
lemma mi9 : M 3 1 3 0 1 4 0 1 0 2 0 := Q (by decide)
lemma mia : M 3 1 3 0 0 4 1 1 0 3 0 := Q (by decide)
lemma mib : M 3 2 3 0 1 4 1 1 0 2 0 := J 4 0 0 mi9 mia
lemma mic : M 3 4 3 0 1 4 1 1 0 0 0 := J 4 0 0 mi8 mib
lemma mid : M 2 1 2 0 1 0 0 1 3 1 1 := Q (by decide)
lemma mie : M 2 2 2 0 1 0 2 1 3 0 1 := J 0 0 0 (N 1 3 0 1 (U o1)) mid
lemma mif : M 2 2 3 0 1 0 2 1 3 0 0 := K 2 0 0 m16 mie
lemma mig : M 2 4 3 0 1 0 6 1 3 0 0 := J 0 0 0 mif (N 1 3 2 0 o9y)
lemma mih : M 5 4 3 0 1 4 7 1 0 0 0 := I 1 0 0 mic mig
lemma mii : M 2 2 2 0 0 0 2 1 0 0 3 := I 0 0 0 mb5 (N 1 1 0 3 o1)
lemma mij : M 2 4 2 0 4 0 2 1 0 0 3 := J 0 0 0 mii (N 1 0 2 3 (U (V o8)))
lemma mik : M 5 4 2 1 3 0 6 1 0 0 3 := I 3 0 1 mij (N 1 2 0 3 (V (U o62)))
lemma mil : M 5 4 5 1 4 4 6 1 0 0 0 := K 6 0 1 mih mik
lemma mim : M 3 1 3 0 0 1 2 1 0 4 0 := Q (by decide)
lemma min : M 1 3 3 0 3 0 0 1 0 5 0 := P (by decide)
lemma mio : M 3 3 3 0 3 1 3 1 0 5 0 := I 3 0 0 min (N 1 1 5 0 o3o)
lemma mip : M 3 4 3 0 3 1 5 1 0 4 0 := J 1 0 0 mim mio
lemma miq : M 3 4 5 1 6 1 4 1 0 4 0 := K 4 0 1 mip (N 1 0 4 3 (V (U o62)))
lemma mir : M 5 4 5 4 3 1 5 1 0 4 0 := I 3 1 3 miq (N 1 3 4 0 o9z)
lemma mis : M 5 8 5 5 7 0 11 1 0 0 0 := J 0 1 4 mil mir
lemma mit : M 1 4 5 0 10 0 0 1 0 0 5 := P (by decide)
lemma miu : M 5 4 5 5 5 0 1 1 0 0 5 := I 5 0 5 mit (N 1 1 0 5 (U o8t))
lemma miv : M 5 8 5 5 11 0 11 1 0 0 5 := J 0 5 0 miu (N 1 0 4 5 (U o7t))
lemma miw : M 5 8 10 10 18 0 6 1 0 0 0 := K 6 5 5 mis miv
lemma mix : M 1 2 2 0 2 0 0 1 5 0 0 := P (by decide)
lemma miy : M 1 2 2 0 2 0 0 1 6 0 0 := P (by decide)
lemma miz : M 2 2 2 0 2 0 0 1 5 0 0 := I 2 0 0 mix miy
lemma mj0 : M 2 4 2 0 4 0 2 1 5 0 0 := J 0 0 0 miz (N 1 5 2 0 (U o3))
lemma mj1 : M 2 4 5 2 7 1 0 1 5 0 0 := K 0 0 2 mj0 (N 1 5 0 2 (V ou))
lemma mj2 : M 2 2 1 0 1 0 0 1 7 0 0 := R (by decide)
lemma mj3 : M 1 2 2 0 1 1 0 1 7 0 1 := P (by decide)
lemma mj4 : M 1 2 2 0 1 1 0 1 8 0 1 := P (by decide)
lemma mj5 : M 2 2 2 0 1 2 0 1 7 0 1 := I 1 0 0 mj3 mj4
lemma mj6 : M 2 2 3 0 2 2 0 1 7 0 0 := K 0 0 0 mj2 mj5
lemma mj7 : M 2 4 3 1 3 1 1 1 7 0 0 := J 1 0 1 mj6 (N 1 7 2 0 o1g)
lemma mj8 : M 2 1 2 0 1 0 0 1 9 1 1 := Q (by decide)
lemma mj9 : M 2 2 2 0 1 0 2 1 9 0 1 := J 0 0 0 (N 1 9 0 1 (U o1)) mj8
lemma mja : M 2 2 3 0 1 0 2 1 9 0 0 := K 2 0 0 m38 mj9
lemma mjb : M 2 4 3 0 4 0 4 1 9 0 0 := J 0 0 0 mja (N 1 9 2 0 (U o10))
lemma mjc : M 4 4 3 1 3 1 5 1 7 0 0 := I 3 1 0 mj7 mjb
lemma mjd : M 4 4 5 1 8 1 5 1 7 0 0 := K 5 1 0 mjc (N 1 7 0 3 (U (V (U oa0))))
lemma mje : M 6 4 5 3 6 2 5 1 5 0 0 := I 6 2 1 mj1 mjd
lemma mjf : M 6 8 5 5 8 0 19 1 5 0 0 := J 0 3 2 mje (N 1 5 4 0 (U (V oa6)))
lemma mjg : M 6 8 10 10 18 0 14 1 5 0 0 := K 14 5 5 mjf (N 1 5 0 5 (V (U oai)))
lemma mjh : M 11 8 10 20 8 0 20 1 0 0 0 := I 8 10 10 miw mjg
lemma mji : M 1 2 2 0 0 0 0 1 0 0 10 := P (by decide)
lemma mjj : M 2 2 2 0 0 0 2 1 0 0 10 := I 0 0 0 mji (N 1 1 0 10 o1)
lemma mjk : M 2 4 2 0 4 0 2 1 0 0 10 := J 0 0 0 mjj (N 1 0 2 10 (U (V o8)))
lemma mjl : M 2 2 2 0 0 2 0 1 0 0 13 := I 0 0 0 mf3 (N 1 1 0 13 (V o1))
lemma mjm : M 2 4 2 1 0 1 1 1 0 0 13 := J 1 0 1 mjl (N 1 0 2 13 o6)
lemma mjn : M 2 4 3 1 2 1 1 1 0 0 12 := K 1 0 1 mey mjm
lemma mjo : M 2 4 5 1 6 1 1 1 0 0 10 := K 1 0 1 mjk mjn
lemma mjp : M 5 4 5 2 5 4 5 1 0 0 10 := I 5 1 1 mjo (N 1 2 0 10 oak)
lemma mjq : M 5 8 5 6 9 0 10 1 0 0 10 := J 0 2 4 mjp (N 1 0 4 10 (U oan))
lemma mjr : M 1 4 5 0 10 0 0 1 0 0 15 := P (by decide)
lemma mjs : M 5 4 5 5 5 0 1 1 0 0 15 := I 5 0 5 mjr (N 1 1 0 15 (U o8t))
lemma mjt : M 5 8 5 5 11 0 11 1 0 0 15 := J 0 5 0 mjs (N 1 0 4 15 (U o7t))
lemma mju : M 5 8 10 11 20 0 5 1 0 0 10 := K 5 6 5 mjq mjt
lemma mjv : M 11 8 10 20 11 0 20 1 0 0 10 := I 11 11 9 mju (N 1 5 0 10 oar)
lemma mjw : M 11 8 20 40 19 0 0 1 0 0 0 := K 0 20 20 mjh mjv
lemma mjx : M 2 4 2 0 2 0 3 0 0 0 0 := J 0 0 0 mu (N 0 0 2 0 (U o3))
lemma mjy : M 2 4 5 0 6 2 3 0 0 0 0 := K 3 0 0 mjx (N 0 0 0 2 (V oau))
lemma mjz : M 3 2 1 0 0 0 3 0 2 0 0 := R (by decide)
lemma mk0 : M 3 2 1 0 0 0 3 0 2 0 1 := R (by decide)
lemma mk1 : M 3 2 2 0 0 0 3 0 2 0 0 := K 3 0 0 mjz mk0
lemma mk2 : M 3 4 2 0 2 0 6 0 2 0 0 := J 0 0 0 mk1 (N 0 2 2 0 (U (V o10)))
lemma mk3 : M 3 4 5 1 5 1 5 0 2 0 0 := K 5 0 1 mk2 (N 0 2 0 2 (V o5t))
lemma mk4 : M 5 4 5 1 5 3 8 0 0 0 0 := I 5 0 1 mjy mk3
lemma mk5 : M 5 8 5 4 10 0 15 0 0 0 0 := J 0 1 3 mk4 (N 0 0 4 0 (U oaw))
lemma mk6 : M 5 8 10 9 20 0 10 0 0 0 0 := K 10 4 5 mk5 (N 0 0 0 5 (V ob1))
lemma mk7 : M 5 8 20 19 40 0 0 0 0 0 0 := K 0 9 10 mk6 (N 0 0 0 10 ob2)
lemma leaf17 : Aug 8 16 20 61 0 0 0 := (U (combine (by decide) mjw mk7))
lemma ob3 : Aug 2 3 4 2 0 2 1 := Y 2 1 1 (U oc) o4h
lemma ob4 : Aug 3 3 4 0 3 9 0 := X 3 0 0 o91 o92
lemma ob5 : Aug 3 4 6 0 14 3 3 := Z 3 0 0 (V (U oaj)) (V (U ob4))
lemma ob6 : Aug 3 4 6 1 13 1 3 := Z 3 0 1 (V (U o7c)) o9j
lemma ob7 : Aug 4 6 6 1 4 6 13 := Z 13 0 1 (V (U ob5)) (V (U ob6))
lemma ob8 : Aug 4 4 4 0 2 7 7 := X 2 0 0 (V o52) o52
lemma ob9 : Aug 4 4 6 1 2 10 6 := Z 6 1 0 (V (U o4u)) ob8
lemma oba : Aug 4 4 6 2 1 8 6 := Z 6 0 2 (V (U o4o)) (V (U o4c))
lemma obb : Aug 4 6 8 3 18 12 0 := Z 0 1 2 (V (U ob9)) (V (U oba))
lemma obc : Aug 4 4 4 0 1 6 9 := Y 6 0 0 (U oa0) (U oa8)
lemma obd : Aug 3 4 4 0 8 2 4 := Z 4 0 0 (V (U o7c)) (V (U o7c))
lemma obe : Aug 3 4 6 0 12 3 4 := Z 4 0 0 (V (U o7c)) obd
lemma obf : Aug 3 4 6 1 11 1 4 := Z 4 1 0 (V (U o62)) o4o
lemma obg : Aug 4 6 6 1 4 8 11 := Z 11 0 1 (V (U obe)) (V (U obf))
lemma obh : Aug 2 4 6 1 10 0 3 := Z 3 0 1 (V o48) (V o62)
lemma obi : Aug 4 4 6 3 1 8 4 := Z 4 1 2 (V (U o4u)) o4w
lemma obj : Aug 4 6 6 4 1 7 7 := Z 7 1 3 (V (U obh)) (V obi)
lemma obk : Aug 6 6 8 5 15 18 0 := Z 0 1 4 (V (U obg)) (V (U obj))
lemma obl : Aug 2 3 4 0 9 2 0 := Z 0 0 0 (V (U o10)) (V (U o2l))
lemma obm : Aug 3 4 4 0 4 0 9 := Z 9 0 0 (V (U obl)) (V (U obl))
lemma obn : Aug 1 3 6 0 3 5 0 := matrix_leaf (by decide)
lemma obo : Aug 3 3 6 0 3 3 6 := Z 6 0 0 (U o7k) o7k
lemma obp : Aug 3 4 6 0 8 3 6 := Y 3 0 0 (U obn) obo
lemma obq : Aug 4 4 6 2 0 6 8 := Z 8 1 1 (V (U o9j)) (V (U o9j))
lemma obr : Aug 4 6 7 2 3 14 6 := Z 6 0 2 (V (U obp)) (V obq)
lemma obs : Aug 4 4 6 1 1 11 6 := Z 6 1 0 (V (U o4u)) (V o4m)
lemma obt : Aug 4 6 7 2 2 10 10 := Z 10 1 1 (V (U obf)) (V obs)
lemma obu : Aug 4 4 6 2 2 7 6 := Z 6 0 2 (V (U o4b)) (U (V (U o7d)))
lemma obv : Aug 3 4 4 1 5 1 5 := Z 5 0 1 (V (U o48)) (V (U or))
lemma obw : Aug 4 4 6 2 2 10 4 := Z 4 1 1 (V (U obv)) (V (U obv))
lemma obx : Aug 4 6 8 4 17 10 0 := Z 0 2 2 (V (U obu)) (V (U obw))
lemma oby : Aug 6 8 8 7 22 0 14 := Z 14 3 4 (V (U obb)) (V (U obx))
lemma obz : Aug 4 4 4 0 2 6 8 := Z 8 0 0 (V (U o4a)) (V (U o5y))
lemma oc0 : Aug 4 4 8 2 11 14 0 := Z 0 0 2 (V (U obz)) (V (U o53))
lemma oc1 : Aug 4 4 4 2 2 4 5 := Z 5 1 1 (V (U o4v)) (V (U o4v))
lemma oc2 : Aug 4 4 8 4 9 9 0 := Z 0 2 2 (U (V (U oc1))) (V (U oc1))
lemma oc3 : Aug 4 8 8 6 23 0 7 := Z 7 2 4 (V (U oc0)) (V oc2)
lemma oc4 : Aug 8 8 8 12 0 14 17 := Z 17 6 6 (V (U oc3)) (V (U oc3))
lemma oc5 : Aug 8 8 14 19 0 28 10 := Z 10 7 12 (V (U oby)) oc4
lemma oc6 : Aug 3 4 7 2 8 2 4 := Z 4 1 1 (V o5t) obv
lemma oc7 : Aug 3 4 6 0 10 3 5 := Z 5 0 0 (V (U o3f)) o4o
lemma oc8 : Aug 3 3 4 0 6 6 0 := X 6 0 0 o47 o48
lemma oc9 : Aug 3 4 6 3 7 0 3 := Z 3 0 3 (V oc8) (V o43)
lemma oca : Aug 3 6 8 3 17 8 0 := Z 0 0 3 (V oc7) (V oc9)
lemma ocb : Aug 6 8 9 8 26 0 12 := Z 12 3 5 (V (U oca)) (V (U obk))
lemma occ : Aug 4 4 7 0 1 13 8 := Z 8 0 0 (V (U o4b)) o4m
lemma ocd : Aug 4 4 4 0 0 6 10 := Z 10 0 0 (V (U o7a)) (V (U o7a))
lemma oce : Aug 4 4 7 1 0 9 9 := Z 9 1 0 (V (U o9j)) ocd
lemma ocf : Aug 4 7 8 1 22 17 0 := Z 0 0 1 (V (U occ)) (V (U oce))
lemma ocg : Aug 2 4 4 1 4 2 2 := Y 2 0 1 o4j oa
lemma och : Aug 1 4 4 0 5 0 3 := matrix_leaf (by decide)
lemma oci : Aug 3 4 4 1 4 2 5 := X 4 0 1 och ocg
lemma ocj : Aug 4 4 5 2 4 7 3 := Z 3 1 1 (V (U ocg)) (V (U oci))
lemma ock : Aug 4 5 7 4 5 6 5 := Z 5 2 2 (V (U oam)) (V ocj)
lemma ocl : Aug 3 4 5 3 4 2 2 := Y 2 0 3 (U o3y) (U o3t)
lemma ocm : Aug 4 5 7 5 4 8 2 := Z 2 3 2 (V (U ocl)) (V o7e)
lemma ocn : Aug 5 7 8 9 14 7 0 := Z 0 4 5 (V (U ock)) (V (U ocm))
lemma oco : Aug 7 8 9 10 24 0 13 := Z 13 1 9 (V (U ocf)) (V (U ocn))
lemma ocp : Aug 8 9 13 18 0 25 16 := Z 16 8 10 (V (U ocb)) (V (U oco))
lemma mk8 : M 1 2 4 0 4 0 0 1 0 3 0 := P (by decide)
lemma mk9 : M 2 2 4 0 4 0 1 1 0 3 0 := I 4 0 0 mk8 (N 1 1 3 0 o2x)
lemma mka : M 2 5 4 0 6 0 3 1 0 0 0 := J 0 0 0 mdw mk9
lemma mkb : M 2 5 2 1 0 1 2 1 0 0 4 := J 1 0 1 mc (N 1 0 2 4 (V oi))
lemma mkc : M 2 5 6 1 6 1 2 1 0 0 0 := K 2 0 1 mka mkb
lemma mkd : M 2 1 6 0 4 2 0 1 0 5 0 := Q (by decide)
lemma mke : M 1 2 4 0 4 0 0 1 0 6 0 := P (by decide)
lemma mkf : M 2 2 4 1 3 0 0 1 0 6 0 := I 3 0 1 mke (N 1 1 6 0 oc)
lemma mkg : M 2 2 6 1 5 1 0 1 0 6 0 := K 0 1 0 mkf (N 1 0 6 4 (U (V o9)))
lemma mkh : M 2 3 6 1 9 1 0 1 0 5 0 := J 1 0 1 mkd mkg
lemma mki : M 2 8 6 2 15 0 2 1 0 0 0 := J 0 1 1 mkc mkh
lemma mkj : M 1 4 6 0 10 0 2 1 2 0 0 := P (by decide)
lemma mkk : M 2 2 4 1 0 1 1 1 3 0 0 := K 1 0 1 m18 (N 1 3 0 2 o6)
lemma mkl : M 2 4 4 1 4 1 2 1 3 0 0 := J 1 1 0 mkk (N 1 3 2 0 (U o2y))
lemma mkm : M 2 4 6 1 9 1 2 1 3 0 0 := K 2 1 0 mkl (N 1 3 0 4 (V (U o4k)))
lemma mkn : M 3 4 6 1 9 1 4 1 2 0 0 := I 9 0 1 mkj mkm
lemma mko : M 1 2 4 0 2 2 0 1 5 0 0 := P (by decide)
lemma mkp : M 2 2 1 0 0 0 2 1 6 0 1 := R (by decide)
lemma mkq : M 2 2 2 0 0 0 2 1 6 0 0 := K 2 0 0 m7y mkp
lemma mkr : M 2 2 4 0 2 0 2 1 6 0 0 := K 2 0 0 mkq (N 1 6 0 2 (U o3))
lemma mks : M 3 2 4 0 2 2 2 1 5 0 0 := I 2 0 0 mko mkr
lemma mkt : M 3 4 4 2 4 0 3 1 5 0 0 := J 0 0 2 mks (N 1 5 2 0 (U ob3))
lemma mku : M 3 4 6 3 7 0 2 1 5 0 0 := K 2 2 1 mkt (N 1 5 0 4 (V (U o62)))
lemma mkv : M 6 4 6 4 6 1 6 1 2 0 0 := I 6 1 3 mkn mku
lemma mkw : M 6 8 6 5 12 0 19 1 2 0 0 := J 0 4 1 mkv (N 1 2 4 0 (U ob7))
lemma mkx : M 8 8 6 7 10 0 21 1 0 0 0 := I 10 2 5 mki mkw
lemma mky : M 2 4 1 0 2 0 2 1 0 0 6 := R (by decide)
lemma mkz : M 2 4 1 0 0 1 2 1 0 0 7 := R (by decide)
lemma ml0 : M 2 4 1 0 2 0 2 1 0 0 8 := R (by decide)
lemma ml1 : M 2 4 2 0 2 1 2 1 0 0 7 := K 2 0 0 mkz ml0
lemma ml2 : M 2 4 3 0 4 1 2 1 0 0 6 := K 2 0 0 mky ml1
lemma ml3 : M 4 4 3 2 2 1 4 1 0 0 6 := I 2 0 2 ml2 (N 1 2 0 6 (V o3d))
lemma ml4 : M 2 2 1 0 0 0 2 1 0 0 9 := R (by decide)
lemma ml5 : M 2 2 3 0 0 0 2 1 0 0 9 := K 2 0 0 ml4 mjj
lemma ml6 : M 2 4 3 0 6 0 2 1 0 0 9 := J 0 0 0 ml5 (N 1 0 2 9 (U o2l))
lemma ml7 : M 4 4 3 0 6 0 6 1 0 0 9 := I 6 0 0 ml6 (N 1 2 0 9 (V o48))
lemma ml8 : M 4 4 6 2 8 1 4 1 0 0 6 := K 4 2 0 ml3 ml7
lemma ml9 : M 4 8 6 3 18 0 10 1 0 0 6 := J 0 2 1 ml8 (N 1 0 4 6 (U ob9))
lemma mla : M 8 8 6 6 15 0 22 1 0 0 6 := I 15 3 3 ml9 (N 1 4 0 6 (V obb))
lemma mlb : M 8 8 12 13 25 0 15 1 0 0 0 := K 15 7 6 mkx mla
lemma mlc : M 2 4 4 2 4 0 1 1 8 0 0 := J 0 2 0 mem (N 1 8 2 0 (U o2y))
lemma mld : M 2 4 6 2 9 0 1 1 8 0 0 := K 1 2 0 mlc (N 1 8 0 4 (V (U o4k)))
lemma mle : M 2 4 2 0 2 0 4 1 10 0 0 := J 0 0 0 mfj (N 1 10 2 0 (U o3))
lemma mlf : M 2 1 2 0 0 2 0 1 12 0 0 := Q (by decide)
lemma mlg : M 2 1 2 0 0 2 0 1 12 1 0 := Q (by decide)
lemma mlh : M 2 2 2 0 0 2 0 1 12 0 0 := J 2 0 0 mlf mlg
lemma mli : M 2 4 2 2 0 0 0 1 12 0 0 := J 0 0 2 mlh (N 1 12 2 0 o5w)
lemma mlj : M 4 4 2 2 0 0 4 1 10 0 0 := I 0 0 2 mle mli
lemma mlk : M 4 4 6 2 9 1 4 1 10 0 0 := K 4 2 0 mlj (N 1 10 0 2 (U (V obc)))
lemma mll : M 6 4 6 4 7 1 5 1 8 0 0 := I 7 2 2 mld mlk
lemma mlm : M 6 8 6 5 13 0 18 1 8 0 0 := J 0 4 1 mll (N 1 8 4 0 (U ob7))
lemma mln : M 6 8 12 10 28 0 13 1 8 0 0 := K 13 5 5 mlm (N 1 8 0 6 (V obk))
lemma mlo : M 14 8 12 23 15 0 28 1 0 0 0 := I 15 13 10 mlb mln
lemma mlp : M 1 4 3 0 3 0 1 1 0 0 12 := P (by decide)
lemma mlq : M 3 4 3 1 2 1 4 1 0 0 12 := I 2 0 1 mlp (N 1 1 0 12 (V o68))
lemma mlr : M 6 4 3 1 2 1 13 1 0 0 12 := I 2 1 0 mlq (N 1 3 0 12 (V ob4))
lemma mls : M 1 4 2 0 2 0 1 1 0 0 15 := P (by decide)
lemma mlt : M 3 4 2 0 2 1 5 1 0 0 15 := I 2 0 0 mls (N 1 1 0 15 (V o2y))
lemma mlu : M 1 2 2 0 0 0 0 1 0 0 17 := P (by decide)
lemma mlv : M 3 2 2 0 0 2 2 1 0 0 17 := I 0 0 0 mlu (N 1 1 0 17 o3)
lemma mlw : M 3 4 2 2 0 0 3 1 0 0 17 := J 0 0 2 mlv (N 1 0 2 17 (U (V ot)))
lemma mlx : M 3 4 4 2 2 1 3 1 0 0 15 := K 3 0 2 mlt mlw
lemma mly : M 6 4 4 2 2 1 12 1 0 0 15 := I 2 2 0 mlx (N 1 3 0 15 obm)
lemma mlz : M 6 4 7 3 4 2 11 1 0 0 12 := K 11 1 2 mlr mly
lemma mm0 : M 6 8 7 5 18 0 17 1 0 0 12 := J 0 3 2 mlz (N 1 0 4 12 (U obr))
lemma mm1 : M 2 4 1 1 0 0 1 1 0 0 20 := R (by decide)
lemma mm2 : M 2 4 1 0 2 0 2 1 0 0 21 := R (by decide)
lemma mm3 : M 2 4 2 1 2 0 1 1 0 0 20 := K 1 1 0 mm1 mm2
lemma mm4 : M 2 4 3 1 4 0 1 1 0 0 19 := K 1 0 1 m9v mm3
lemma mm5 : M 6 4 3 1 4 1 9 1 0 0 19 := I 4 1 0 mm4 (N 1 2 0 19 (U (V (U o4o))))
lemma mm6 : M 2 4 1 1 0 0 1 1 0 0 22 := R (by decide)
lemma mm7 : M 2 4 1 0 2 0 2 1 0 0 23 := R (by decide)
lemma mm8 : M 2 4 2 1 2 0 1 1 0 0 22 := K 1 1 0 mm6 mm7
lemma mm9 : M 1 2 2 0 0 0 0 1 0 0 24 := P (by decide)
lemma mma : M 2 2 2 0 0 0 2 1 0 0 24 := I 0 0 0 mm9 (N 1 1 0 24 o1)
lemma mmb : M 2 4 2 0 4 0 2 1 0 0 24 := J 0 0 0 mma (N 1 0 2 24 (U (V o8)))
lemma mmc : M 2 4 4 1 6 0 1 1 0 0 22 := K 1 1 0 mm8 mmb
lemma mmd : M 6 4 4 1 6 1 9 1 0 0 22 := I 6 1 0 mmc (N 1 2 0 22 (U o4m))
lemma mme : M 6 4 7 2 10 2 8 1 0 0 19 := K 8 1 1 mm5 mmd
lemma mmf : M 6 8 7 4 20 0 18 1 0 0 19 := J 0 2 2 mme (N 1 0 4 19 (U obt))
lemma mmg : M 6 8 14 9 38 0 13 1 0 0 12 := K 13 5 4 mm0 mmf
lemma mmh : M 14 8 14 28 19 0 23 1 0 0 12 := I 19 9 19 mmg (N 1 6 0 12 (U oc5))
lemma mmi : M 14 8 26 51 34 0 0 1 0 0 0 := K 0 23 28 mlo mmh
lemma mmj : M 1 3 3 0 2 1 0 0 0 0 0 := P (by decide)
lemma mmk : M 2 1 3 0 1 2 0 0 1 0 0 := Q (by decide)
lemma mml : M 1 2 2 1 0 0 0 0 1 1 1 := P (by decide)
lemma mmm : M 1 2 2 0 1 0 1 0 2 1 1 := P (by decide)
lemma mmn : M 2 2 2 1 0 0 1 0 1 1 1 := I 0 1 0 mml mmm
lemma mmo : M 2 2 3 1 0 1 1 0 1 1 0 := K 1 0 1 (N 0 1 1 0 (V (U o4))) mmn
lemma mmp : M 2 3 3 1 1 1 1 0 1 0 0 := J 1 0 1 mmk mmo
lemma mmq : M 3 3 3 1 1 2 1 0 0 0 0 := I 1 0 1 mmj mmp
lemma mmr : M 3 4 3 1 1 2 3 0 0 0 0 := J 2 1 0 mmq (N 0 0 3 0 (U o1a))
lemma mms : M 3 4 7 2 10 2 2 0 0 0 0 := K 2 1 1 mmr (N 0 0 0 3 o9j)
lemma mmt : M 3 8 7 4 18 0 6 0 0 0 0 := J 0 2 2 mms (N 0 0 4 0 oc6)
lemma mmu : M 3 2 1 0 0 0 3 0 3 0 0 := R (by decide)
lemma mmv : M 3 1 2 0 1 0 0 0 3 1 1 := Q (by decide)
lemma mmw : M 3 2 2 0 1 0 3 0 3 0 1 := J 0 0 0 (N 0 3 0 1 (U (V oz))) mmv
lemma mmx : M 3 2 3 0 1 0 3 0 3 0 0 := K 3 0 0 mmu mmw
lemma mmy : M 3 4 3 0 4 0 6 0 3 0 0 := J 0 0 0 mmx (N 0 3 2 0 (U o24))
lemma mmz : M 3 2 1 0 0 0 3 0 6 0 0 := R (by decide)
lemma mn0 : M 3 1 2 0 1 0 0 0 6 1 1 := Q (by decide)
lemma mn1 : M 3 2 2 0 1 0 3 0 6 0 1 := J 0 0 0 (N 0 6 0 1 (U (V oz))) mn0
lemma mn2 : M 3 2 3 0 1 0 3 0 6 0 0 := K 3 0 0 mmz mn1
lemma mn3 : M 3 4 3 0 4 0 6 0 6 0 0 := J 0 0 0 mn2 (N 0 6 2 0 (U o24))
lemma mn4 : M 6 4 3 0 4 0 12 0 3 0 0 := I 4 0 0 mmy mn3
lemma mn5 : M 6 4 7 2 8 2 10 0 3 0 0 := K 10 0 2 mn4 (N 0 3 0 3 (U (V obw)))
lemma mn6 : M 6 8 7 4 18 0 20 0 3 0 0 := J 0 2 2 mn5 (N 0 3 4 0 (U obt))
lemma mn7 : M 9 8 7 8 14 0 26 0 0 0 0 := I 14 4 4 mmt mn6
lemma mn8 : M 9 8 13 16 26 0 18 0 0 0 0 := K 18 8 8 mn7 (N 0 0 0 7 (U (V (U ocb))))
lemma mn9 : M 9 8 26 34 51 0 0 0 0 0 0 := K 0 16 18 mn8 (N 0 0 0 13 (U ocp))
lemma leaf18 : Aug 8 23 26 87 0 0 0 := (U (combine (by decide) mmi mn9))
lemma ocq : Aug 2 4 4 2 8 0 0 := Z 0 0 2 (V (U oad)) (V (U o3v))
lemma ocr : Aug 4 4 4 2 0 3 8 := Z 8 0 2 (V (U o7a)) (V (U ocq))
lemma ocs : Aug 1 3 3 1 4 0 0 := matrix_leaf (by decide)
lemma oct : Aug 3 3 4 1 1 3 4 := Z 4 1 0 (V (U ocs)) o3p
lemma ocu : Aug 3 4 4 0 12 0 3 := Z 3 0 0 (V (U o92)) (V (U o92))
lemma ocv : Aug 4 4 6 0 0 6 12 := Z 12 0 0 (V (U ocu)) (V (U ocu))
lemma ocw : Aug 2 3 3 0 0 0 6 := X 0 0 0 o23 o23
lemma ocx : Aug 2 4 6 0 13 1 3 := Z 3 0 0 (V (U o4k)) o4l
lemma ocy : Aug 4 4 4 0 1 5 10 := Z 10 0 0 (V (U o7a)) (V (U oae))
lemma ocz : Aug 4 4 6 1 3 12 4 := Z 4 1 0 (V (U ocg)) (V ocy)
lemma od0 : Aug 4 6 6 1 4 7 12 := Z 12 0 1 (V (U ocx)) (V ocz)
lemma od1 : Aug 3 6 8 3 19 7 0 := Z 0 0 3 (V obe) (V oc9)
lemma od2 : Aug 1 4 6 0 12 0 2 := matrix_leaf (by decide)
lemma od3 : Aug 2 4 6 3 9 0 0 := Z 0 1 2 (V (U od)) o3w
lemma od4 : Aug 3 4 6 3 9 0 2 := X 9 0 3 od2 od3
lemma od5 : Aug 4 6 6 4 1 6 8 := Z 8 1 3 (V (U obf)) (V (U od4))
lemma od6 : Aug 6 6 8 5 16 17 0 := Z 0 1 4 (V (U obg)) (U (V (U od5)))
lemma od7 : Aug 6 8 9 8 23 0 14 := Z 14 3 5 (V (U od1)) (V od6)
lemma od8 : Aug 4 4 4 2 1 4 6 := Z 6 0 2 (V (U o4a)) (U (V (U o3w)))
lemma od9 : Aug 4 4 6 2 1 11 4 := Z 4 0 2 (V (U oa0)) (V od8)
lemma oda : Aug 4 6 8 3 4 8 10 := Z 10 1 2 (V ocz) (V od9)
lemma odb : Aug 1 2 4 0 3 1 1 := matrix_leaf (by decide)
lemma odc : Aug 2 3 4 1 2 2 2 := Y 2 0 1 (U odb) oa
lemma odd : Aug 4 4 7 2 2 9 6 := Z 6 0 2 (V (U o4b)) o5z
lemma ode : Aug 2 4 4 0 4 2 4 := Y 2 0 0 o3e o3e
lemma odf : Aug 3 4 4 0 4 2 7 := X 4 0 0 ok ode
lemma odg : Aug 4 4 7 2 5 13 2 := Z 2 0 2 (V (U odf)) (V (U o5z))
lemma odh : Aug 4 4 7 3 1 12 3 := Z 3 3 0 (V (U o8s)) (V obc)
lemma odi : Aug 4 7 8 5 6 5 10 := Z 10 2 3 (V odg) (V odh)
lemma odj : Aug 2 4 6 1 0 5 3 := Z 3 0 1 (V o78) (V o11)
lemma odk : Aug 1 3 6 0 9 3 0 := matrix_leaf (by decide)
lemma odl : Aug 2 3 6 0 9 6 0 := X 9 0 0 odk odk
lemma odm : Aug 2 6 6 0 18 0 6 := Z 6 0 0 (V odl) (V odl)
lemma odn : Aug 2 2 6 0 5 7 0 := Z 0 0 0 o1l of
lemma odo : Aug 2 4 6 0 11 5 1 := Z 1 0 0 (V (U o2k)) (V o4l)
lemma odp : Aug 2 6 6 0 18 1 5 := Z 5 0 0 (V (U odn)) (V odo)
lemma odq : Aug 4 6 6 0 18 1 11 := X 18 0 0 odm odp
lemma odr : Aug 4 6 8 1 23 14 0 := Z 0 1 0 (V (U odj)) (V odq)
lemma ods : Aug 6 8 8 2 28 0 22 := Z 22 1 1 (V (U odr)) (V (U odr))
lemma odt : Aug 3 3 7 0 1 13 3 := Z 3 0 0 (V o8l) o4f
lemma odu : Aug 3 3 5 0 6 9 0 := X 6 0 0 o1d o1e
lemma odv : Aug 1 3 5 0 9 2 0 := matrix_leaf (by decide)
lemma odw : Aug 2 3 5 0 9 4 0 := X 9 0 0 odv odv
lemma odx : Aug 2 3 5 1 8 2 0 := X 8 0 1 odv o89
lemma ody : Aug 3 4 5 1 6 8 0 := Y 8 0 1 (U odw) (U odx)
lemma odz : Aug 3 5 7 1 12 0 8 := Z 8 0 1 (V odu) (V ody)
lemma oe0 : Aug 3 7 8 1 25 11 0 := Z 0 0 1 (V (U odt)) (V odz)
lemma oe1 : Aug 4 5 7 2 2 11 7 := Z 7 2 0 (V (U oam)) (V o5f)
lemma oe2 : Aug 5 7 8 4 22 14 0 := Z 0 2 2 (V (U oe1)) (V (U oe1))
lemma oe3 : Aug 7 8 8 5 25 0 21 := Z 21 1 4 (V (U oe0)) (V (U oe2))
lemma oe4 : Aug 8 8 13 7 0 43 23 := Z 23 2 5 (V (U ods)) (V (U oe3))
lemma oe5 : Aug 2 4 6 0 9 0 5 := Z 5 0 0 (V o4k) oa0
lemma oe6 : Aug 4 4 6 0 2 13 6 := Z 6 0 0 (V (U oa8)) (V obc)
lemma oe7 : Aug 4 6 6 0 3 9 13 := Z 13 0 0 (V (U ocx)) (V oe6)
lemma oe8 : Aug 2 4 6 0 12 0 4 := X 12 0 0 od2 od2
lemma oe9 : Aug 3 4 6 0 12 0 6 := X 12 0 0 od2 oe8
lemma oea : Aug 4 6 6 0 3 10 12 := Z 12 0 0 (V (U oe9)) (V (U obe))
lemma oeb : Aug 4 6 6 3 0 8 9 := Z 9 0 3 (V (U oe9)) (V (U od4))
lemma oec : Aug 6 6 8 3 19 20 0 := Z 0 0 3 (V (U oea)) (U (V (U oeb)))
lemma oed : Aug 4 6 8 2 22 12 0 := Z 0 1 1 (V (U obs)) (V (U obs))
lemma oee : Aug 4 5 6 1 1 11 8 := Z 8 1 0 (V (U oa7)) (V o5f)
lemma oef : Aug 5 6 8 2 22 16 0 := Z 0 1 1 (V (U oee)) (V (U oee))
lemma oeg : Aug 6 8 9 4 28 0 20 := Z 20 2 2 (V (U oed)) (V (U oef))
lemma oeh : Aug 4 6 7 1 1 12 11 := Z 11 0 1 (V (U oe9)) (V obs)
lemma oei : Aug 6 7 8 2 24 22 0 := Z 0 1 1 (V (U oeh)) (V (U oeh))
lemma oej : Aug 1 4 7 0 16 3 0 := matrix_leaf (by decide)
lemma oek : Aug 4 4 6 0 1 8 10 := Z 10 0 0 (V (U o7a)) ocy
lemma oel : Aug 4 6 7 0 4 16 8 := Z 8 0 0 (V (U obp)) (V oek)
lemma oem : Aug 4 7 7 0 7 8 16 := Z 16 0 0 (V (U oej)) (V oel)
lemma oen : Aug 3 4 7 4 12 0 0 := Z 0 3 1 (V (U o43)) o9j
lemma oeo : Aug 4 4 7 3 0 13 3 := Z 3 3 0 (V (U o8s)) (V ocd)
lemma oep : Aug 4 7 7 7 0 3 9 := Z 9 4 3 (V (U oen)) (V oeo)
lemma oeq : Aug 7 7 8 7 17 19 0 := Z 0 0 7 (V (U oem)) (U (V (U oep)))
lemma oer : Aug 7 8 13 9 39 0 17 := Z 17 2 7 (V (U oei)) (V oeq)
lemma oes : Aug 6 8 8 4 24 0 20 := Z 20 2 2 (V (U oed)) (V (U oed))
lemma oet : Aug 4 4 7 2 3 8 6 := Z 6 0 2 (V (U o4b)) (U o5z)
lemma oeu : Aug 4 4 7 3 2 11 3 := Z 3 1 2 (V (U obv)) (V od8)
lemma oev : Aug 4 7 8 5 19 9 0 := Z 0 2 3 (V (U oet)) (V (U oeu))
lemma oew : Aug 7 8 8 10 18 0 14 := Z 14 5 5 (V (U oev)) (V (U oev))
lemma oex : Aug 8 8 13 14 0 34 14 := Z 14 4 10 (V (U oes)) (V (U oew))
lemma oey : Aug 8 13 15 23 0 31 25 := Z 25 9 14 (V (U oer)) (V oex)
lemma oez : Aug 4 4 7 1 2 14 5 := Z 5 1 0 (V (U obv)) (V obc)
lemma of0 : Aug 4 4 8 2 12 13 0 := Z 0 0 2 (V (U obz)) (U (V (U o53)))
lemma of1 : Aug 4 8 8 4 24 0 11 := Z 11 2 2 (V of0) (V of0)
lemma of2 : Aug 4 8 16 8 48 0 7 := Z 7 4 4 of1 of1
lemma mna : M 2 2 1 0 0 1 0 1 0 0 2 := R (by decide)
lemma mnb : M 2 2 3 0 0 2 0 1 0 0 0 := K 0 0 0 m3 mna
lemma mnc : M 2 2 2 0 0 1 2 1 2 0 1 := K 2 0 0 m2d (N 1 2 0 2 (V (U o4)))
lemma mnd : M 2 2 3 0 0 1 2 1 2 0 0 := K 2 0 0 m2c mnc
lemma mne : M 4 2 3 0 0 3 2 1 0 0 0 := I 0 0 0 mnb mnd
lemma mnf : M 2 2 1 0 0 0 2 1 0 2 0 := R (by decide)
lemma mng : M 2 1 2 1 0 0 0 1 0 2 1 := Q (by decide)
lemma mnh : M 2 2 2 1 0 0 1 1 0 2 1 := J 0 1 0 mng mas
lemma mni : M 2 2 3 1 0 0 1 1 0 2 0 := K 1 0 1 mnf mnh
lemma mnj : M 4 2 3 1 0 2 3 1 0 2 0 := I 0 1 0 mni (N 1 2 2 0 o15)
lemma mnk : M 4 4 3 1 0 2 5 1 0 0 0 := J 2 0 1 mne mnj
lemma mnl : M 2 4 3 0 1 0 6 1 4 0 0 := J 0 0 0 m7x (N 1 4 2 0 o9y)
lemma mnm : M 6 4 3 1 0 2 11 1 0 0 0 := I 0 1 0 mnk mnl
lemma mnn : M 2 2 2 0 0 2 0 1 0 0 3 := I 0 0 0 mb5 (N 1 1 0 3 (V o1))
lemma mno : M 2 4 2 1 0 1 1 1 0 0 3 := J 1 0 1 mnn (N 1 0 2 3 o6)
lemma mnp : M 2 2 2 0 0 0 2 1 0 0 5 := I 0 0 0 mb8 (N 1 1 0 5 o1)
lemma mnq : M 2 4 2 0 4 0 2 1 0 0 5 := J 0 0 0 mnp (N 1 0 2 5 (U (V o8)))
lemma mnr : M 2 4 4 1 4 1 1 1 0 0 3 := K 1 1 0 mno mnq
lemma mns : M 6 4 4 3 2 1 9 1 0 0 3 := I 2 1 2 mnr (N 1 2 0 3 (U ocr))
lemma mnt : M 6 4 7 4 2 3 8 1 0 0 0 := K 8 1 3 mnm mns
lemma mnu : M 6 4 3 3 1 4 3 1 0 4 0 := I 1 2 1 mb3 (N 1 3 4 0 (V (U oct)))
lemma mnv : M 6 4 7 3 13 4 3 1 0 4 0 := K 3 3 0 mnu (N 1 0 4 3 (U (V ocv)))
lemma mnw : M 6 8 7 7 15 0 11 1 0 0 0 := J 0 4 3 mnt mnv
lemma mnx : M 3 2 1 0 0 0 3 1 6 0 0 := R (by decide)
lemma mny : M 3 1 2 0 1 0 0 1 6 1 1 := Q (by decide)
lemma mnz : M 3 2 2 0 1 0 3 1 6 0 1 := J 0 0 0 (N 1 6 0 1 (U (V oz))) mny
lemma mo0 : M 3 2 3 0 1 0 3 1 6 0 0 := K 3 0 0 mnx mnz
lemma mo1 : M 3 4 3 0 4 0 6 1 6 0 0 := J 0 0 0 mo0 (N 1 6 2 0 (U o24))
lemma mo2 : M 3 2 1 0 0 0 3 1 9 0 0 := R (by decide)
lemma mo3 : M 3 1 2 0 1 0 0 1 9 1 1 := Q (by decide)
lemma mo4 : M 3 2 2 0 1 0 3 1 9 0 1 := J 0 0 0 (N 1 9 0 1 (U (V oz))) mo3
lemma mo5 : M 3 2 3 0 1 0 3 1 9 0 0 := K 3 0 0 mo2 mo4
lemma mo6 : M 3 4 3 0 4 0 6 1 9 0 0 := J 0 0 0 mo5 (N 1 9 2 0 (U o24))
lemma mo7 : M 6 4 3 0 4 0 12 1 6 0 0 := I 4 0 0 mo1 mo6
lemma mo8 : M 6 4 7 2 8 2 10 1 6 0 0 := K 10 0 2 mo7 (N 1 6 0 3 (U (V obw)))
lemma mo9 : M 6 8 7 4 18 0 20 1 6 0 0 := J 0 2 2 mo8 (N 1 6 4 0 (U obt))
lemma moa : M 12 8 7 11 11 0 31 1 0 0 0 := I 11 7 4 mnw mo9
lemma mob : M 1 2 3 0 0 0 0 1 0 0 7 := P (by decide)
lemma moc : M 3 2 3 0 0 0 4 1 0 0 7 := I 0 0 0 mob (N 1 1 0 7 o9y)
lemma mod : M 3 4 3 0 6 0 4 1 0 0 7 := J 0 0 0 moc (N 1 0 2 7 (U (V ocw)))
lemma moe : M 6 4 3 3 3 0 5 1 0 0 7 := I 3 0 3 mod (N 1 3 0 7 (V (U o43)))
lemma mof : M 6 8 3 3 7 0 17 1 0 0 7 := J 0 3 0 moe (N 1 0 4 7 (U (V (U obe))))
lemma mog : M 1 2 2 0 0 0 0 1 0 0 11 := P (by decide)
lemma moh : M 2 2 2 0 0 2 0 1 0 0 11 := I 0 0 0 mog (N 1 1 0 11 (V o1))
lemma moi : M 2 4 2 1 0 1 1 1 0 0 11 := J 1 0 1 moh (N 1 0 2 11 o6)
lemma moj : M 2 4 3 1 2 1 1 1 0 0 10 := K 1 0 1 mew moi
lemma mok : M 2 4 1 0 2 0 2 1 0 0 13 := R (by decide)
lemma mol : M 2 4 1 1 0 0 1 1 0 0 14 := R (by decide)
lemma mom : M 2 4 1 0 2 0 2 1 0 0 15 := R (by decide)
lemma mon : M 2 4 2 1 2 0 1 1 0 0 14 := K 1 1 0 mol mom
lemma moo : M 2 4 3 1 4 0 1 1 0 0 13 := K 1 0 1 mok mon
lemma mop : M 2 4 6 2 6 1 0 1 0 0 10 := K 0 1 1 moj moo
lemma moq : M 6 4 6 4 4 1 8 1 0 0 10 := I 4 2 2 mop (N 1 2 0 10 (U obq))
lemma mor : M 6 8 6 5 16 0 15 1 0 0 10 := J 0 4 1 moq (N 1 0 4 10 (U (V od0)))
lemma mos : M 6 8 9 8 23 0 12 1 0 0 7 := K 12 3 5 mof mor
lemma mot : M 12 8 9 16 15 0 26 1 0 0 7 := I 15 8 8 mos (N 1 6 0 7 od7)
lemma mou : M 12 8 16 27 26 0 15 1 0 0 0 := K 15 11 16 moa mot
lemma mov : M 2 2 1 0 0 0 2 1 12 0 0 := R (by decide)
lemma mow : M 2 2 1 0 0 0 2 1 12 0 1 := R (by decide)
lemma mox : M 2 2 2 0 0 0 2 1 12 0 0 := K 2 0 0 mov mow
lemma moy : M 2 2 4 1 0 1 1 1 12 0 0 := K 1 0 1 mox (N 1 12 0 2 o6)
lemma moz : M 2 4 4 1 4 1 2 1 12 0 0 := J 1 1 0 moy (N 1 12 2 0 (U o2y))
lemma mp0 : M 2 2 1 0 0 0 2 1 14 0 0 := R (by decide)
lemma mp1 : M 2 2 1 0 0 0 2 1 14 0 1 := R (by decide)
lemma mp2 : M 2 2 2 0 0 0 2 1 14 0 0 := K 2 0 0 mp0 mp1
lemma mp3 : M 2 4 2 0 2 0 4 1 14 0 0 := J 0 0 0 mp2 (N 1 14 2 0 (U o3))
lemma mp4 : M 2 2 1 0 0 0 2 1 16 0 0 := R (by decide)
lemma mp5 : M 2 2 1 0 0 0 2 1 16 0 1 := R (by decide)
lemma mp6 : M 2 2 2 0 0 0 2 1 16 0 0 := K 2 0 0 mp4 mp5
lemma mp7 : M 2 4 2 0 2 0 4 1 16 0 0 := J 0 0 0 mp6 (N 1 16 2 0 (U o3))
lemma mp8 : M 4 4 2 0 2 0 8 1 14 0 0 := I 2 0 0 mp3 mp7
lemma mp9 : M 4 4 4 0 5 1 8 1 14 0 0 := K 8 0 0 mp8 (N 1 14 0 2 (U (V (U o4l))))
lemma mpa : M 6 4 4 1 4 2 10 1 12 0 0 := I 4 1 0 moz mp9
lemma mpb : M 6 4 8 4 8 3 7 1 12 0 0 := K 7 1 3 mpa (N 1 12 0 4 (U (V obi)))
lemma mpc : M 6 8 8 7 16 0 17 1 12 0 0 := J 0 4 3 mpb (N 1 12 4 0 (U oda))
lemma mpd : M 1 2 4 0 2 2 0 1 18 0 0 := P (by decide)
lemma mpe : M 2 2 1 0 0 0 2 1 19 0 0 := R (by decide)
lemma mpf : M 2 2 1 0 0 0 2 1 19 0 1 := R (by decide)
lemma mpg : M 2 2 2 0 0 0 2 1 19 0 0 := K 2 0 0 mpe mpf
lemma mph : M 2 2 4 1 1 0 1 1 19 0 0 := K 1 0 1 mpg (N 1 19 0 2 (U o6))
lemma mpi : M 3 2 4 1 1 2 1 1 18 0 0 := I 1 0 1 mpd mph
lemma mpj : M 3 4 4 2 3 1 3 1 18 0 0 := J 1 1 1 mpi (N 1 18 2 0 (U odc))
lemma mpk : M 2 2 1 0 0 0 2 1 21 0 0 := R (by decide)
lemma mpl : M 2 2 1 0 0 0 2 1 21 0 1 := R (by decide)
lemma mpm : M 2 2 2 0 0 0 2 1 21 0 0 := K 2 0 0 mpk mpl
lemma mpn : M 2 2 4 1 0 1 1 1 21 0 0 := K 1 0 1 mpm (N 1 21 0 2 o6)
lemma mpo : M 2 4 4 1 4 1 2 1 21 0 0 := J 1 1 0 mpn (N 1 21 2 0 (U o2y))
lemma mpp : M 2 2 1 0 0 0 2 1 23 0 0 := R (by decide)
lemma mpq : M 2 2 1 0 0 0 2 1 23 0 1 := R (by decide)
lemma mpr : M 2 2 2 0 0 0 2 1 23 0 0 := K 2 0 0 mpp mpq
lemma mps : M 2 2 4 1 0 1 1 1 23 0 0 := K 1 0 1 mpr (N 1 23 0 2 o6)
lemma mpt : M 2 4 4 1 4 1 2 1 23 0 0 := J 1 1 0 mps (N 1 23 2 0 (U o2y))
lemma mpu : M 4 4 4 2 3 2 4 1 21 0 0 := I 3 1 1 mpo mpt
lemma mpv : M 7 4 4 4 1 3 7 1 18 0 0 := I 1 2 2 mpj mpu
lemma mpw : M 7 4 8 6 7 5 5 1 18 0 0 := K 5 4 2 mpv (N 1 18 0 4 (U (V odd)))
lemma mpx : M 7 8 8 11 12 0 15 1 18 0 0 := J 0 6 5 mpw (N 1 18 4 0 (U odi))
lemma mpy : M 13 8 8 18 5 0 32 1 12 0 0 := I 5 7 11 mpc mpx
lemma mpz : M 13 8 16 25 28 0 25 1 12 0 0 := K 25 18 7 mpy (N 1 12 0 8 (U (V oe4)))
lemma mq0 : M 25 8 16 52 1 0 40 1 0 0 0 := I 1 27 25 mou mpz
lemma mq1 : M 2 4 1 1 0 0 1 1 0 0 16 := R (by decide)
lemma mq2 : M 2 4 1 0 2 0 2 1 0 0 17 := R (by decide)
lemma mq3 : M 2 4 2 1 2 0 1 1 0 0 16 := K 1 1 0 mq1 mq2
lemma mq4 : M 4 4 2 1 2 0 6 1 0 0 16 := I 2 1 0 mq3 (N 1 2 0 16 (V o4k))
lemma mq5 : M 2 4 4 2 4 0 0 1 0 0 18 := K 0 1 1 m9w mm3
lemma mq6 : M 4 4 4 2 4 0 5 1 0 0 18 := I 4 2 0 mq5 (N 1 2 0 18 oa0)
lemma mq7 : M 4 4 6 3 6 0 4 1 0 0 16 := K 4 1 2 mq4 mq6
lemma mq8 : M 6 4 6 3 6 0 9 1 0 0 16 := I 6 3 0 mq7 (N 1 4 0 16 oe5)
lemma mq9 : M 6 8 6 3 19 0 18 1 0 0 16 := J 0 3 0 mq8 (N 1 0 4 16 (U (V oe7)))
lemma mqa : M 12 8 6 6 16 0 38 1 0 0 16 := I 16 3 3 mq9 (N 1 6 0 16 (V oec))
lemma mqb : M 1 4 3 0 6 0 0 1 0 0 22 := P (by decide)
lemma mqc : M 3 4 3 1 5 1 1 1 0 0 22 := I 5 0 1 mqb (N 1 1 0 22 (V or))
lemma mqd : M 6 4 3 1 5 1 7 1 0 0 22 := I 5 1 0 mqc (N 1 3 0 22 (V oc8))
lemma mqe : M 6 8 3 2 9 0 18 1 0 0 22 := J 0 1 1 mqd (N 1 0 4 22 (U (V (U obf))))
lemma mqf : M 2 4 1 0 2 0 2 1 0 0 25 := R (by decide)
lemma mqg : M 1 2 2 0 0 0 0 1 0 0 26 := P (by decide)
lemma mqh : M 2 2 2 0 0 2 0 1 0 0 26 := I 0 0 0 mqg (N 1 1 0 26 (V o1))
lemma mqi : M 2 4 2 1 0 1 1 1 0 0 26 := J 1 0 1 mqh (N 1 0 2 26 o6)
lemma mqj : M 2 4 3 1 2 1 1 1 0 0 25 := K 1 0 1 mqf mqi
lemma mqk : M 2 4 1 0 2 0 2 1 0 0 28 := R (by decide)
lemma mql : M 2 4 1 1 0 0 1 1 0 0 29 := R (by decide)
lemma mqm : M 2 4 1 0 2 0 2 1 0 0 30 := R (by decide)
lemma mqn : M 2 4 2 1 2 0 1 1 0 0 29 := K 1 1 0 mql mqm
lemma mqo : M 2 4 3 1 4 0 1 1 0 0 28 := K 1 0 1 mqk mqn
lemma mqp : M 2 4 6 2 6 1 0 1 0 0 25 := K 0 1 1 mqj mqo
lemma mqq : M 6 4 6 4 4 1 8 1 0 0 25 := I 4 2 2 mqp (N 1 2 0 25 (U obq))
lemma mqr : M 6 8 6 5 16 0 15 1 0 0 25 := J 0 4 1 mqq (N 1 0 4 25 (U (V od0)))
lemma mqs : M 6 8 9 7 25 0 13 1 0 0 22 := K 13 2 5 mqe mqr
lemma mqt : M 12 8 9 11 21 0 33 1 0 0 22 := I 21 7 4 mqs (N 1 6 0 22 oeg)
lemma mqu : M 12 8 15 17 37 0 27 1 0 0 16 := K 27 6 11 mqa mqt
lemma mqv : M 25 8 15 40 14 0 52 1 0 0 16 := I 14 17 23 mqu (N 1 12 0 16 (U oey))
lemma mqw : M 25 8 31 92 15 0 0 1 0 0 0 := K 0 52 40 mq0 mqv
lemma mqx : M 1 4 3 0 2 0 2 0 0 0 0 := P (by decide)
lemma mqy : M 3 1 2 1 0 0 0 0 1 0 0 := Q (by decide)
lemma mqz : M 3 3 1 0 0 0 6 0 1 1 1 := R (by decide)
lemma mr0 : M 3 3 2 0 0 1 6 0 1 1 0 := K 6 0 0 (N 0 1 1 0 (V (U o3h))) mqz
lemma mr1 : M 3 4 2 1 0 0 6 0 1 0 0 := J 0 1 0 mqy mr0
lemma mr2 : M 3 4 3 2 0 0 5 0 1 0 0 := K 5 1 1 mr1 (N 0 1 0 2 (V (U o4e)))
lemma mr3 : M 4 4 3 2 0 0 7 0 0 0 0 := I 0 0 2 mqx mr2
lemma mr4 : M 4 4 7 2 6 1 7 0 0 0 0 := K 7 2 0 mr3 (N 0 0 0 3 (U obc))
lemma mr5 : M 4 8 7 3 20 0 12 0 0 0 0 := J 0 2 1 mr4 (N 0 0 4 0 (U oez))
lemma mr6 : M 4 8 15 7 44 0 8 0 0 0 0 := K 8 3 4 mr5 (N 0 0 0 7 of1)
lemma mr7 : M 4 8 31 15 92 0 0 0 0 0 0 := K 0 7 8 mr6 (N 0 0 0 15 of2)
lemma leaf19 : Aug 8 29 31 109 0 0 0 := (U (combine (by decide) mqw mr7))
lemma of3 : Aug 2 4 5 1 6 1 3 := Z 3 0 1 (V o4t) (V o68)
lemma of4 : Aug 3 4 5 0 5 5 5 := Z 5 0 0 (V (U o3f)) (V oaj)
lemma of5 : Aug 3 5 5 4 7 1 1 := Z 1 1 3 (V (U o41)) (V (U o3t))
lemma of6 : Aug 5 5 5 5 2 4 6 := Z 6 1 4 (V (U o70)) (V (U of5))
lemma of7 : Aug 5 5 9 5 13 15 0 := Z 0 0 5 (V (U o7t)) (U (V (U o2i)))
lemma of8 : Aug 3 3 5 0 1 4 6 := Z 6 0 0 (V (U o75)) o7k
lemma of9 : Aug 3 5 5 1 8 0 8 := Y 0 1 0 (U o1p) (U of8)
lemma ofa : Aug 1 4 5 0 5 0 3 := matrix_leaf (by decide)
lemma ofb : Aug 2 2 5 1 2 2 1 := Z 1 0 1 o9 o1g
lemma ofc : Aug 2 4 5 1 4 2 3 := Y 2 0 1 o6s ofb
lemma ofd : Aug 3 4 5 1 4 2 6 := X 4 0 1 ofa ofc
lemma ofe : Aug 3 5 5 1 8 2 6 := Y 2 0 1 (U o7j) ofd
lemma off : Aug 5 5 6 2 2 14 7 := Z 7 1 1 (V (U of9)) (V (U ofe))
lemma ofg : Aug 5 6 9 4 24 13 0 := Z 0 2 2 (V (U oap)) (V (U off))
lemma ofh : Aug 1 2 3 0 3 2 0 := matrix_leaf (by decide)
lemma ofi : Aug 2 3 3 0 5 0 3 := Z 3 0 0 (V (U ofh)) (V of)
lemma ofj : Aug 2 3 5 0 8 5 0 := Z 0 0 0 (V (U o10)) (V ofi)
lemma ofk : Aug 2 5 5 0 13 0 5 := Z 5 0 0 (V o2n) (V ofj)
lemma ofl : Aug 3 3 5 1 4 8 0 := Y 8 0 1 (U odv) (U odx)
lemma ofm : Aug 3 5 5 2 11 1 3 := Z 3 1 1 (V (U o41)) (V (U ofl))
lemma ofn : Aug 5 5 5 2 1 8 11 := Z 11 0 2 (V (U ofk)) (V (U ofm))
lemma ofo : Aug 5 5 9 3 15 20 0 := Z 0 1 2 (V (U o8e)) (V (U ofn))
lemma ofp : Aug 1 4 5 0 12 2 0 := matrix_leaf (by decide)
lemma ofq : Aug 2 4 4 0 4 0 6 := X 4 0 0 ok ok
lemma ofr : Aug 2 4 4 0 4 3 3 := X 4 0 0 (V ok) ok
lemma ofs : Aug 3 4 4 0 4 3 6 := X 4 0 0 ok ofr
lemma oft : Aug 4 4 5 0 3 12 4 := Z 4 0 0 (V (U ofq)) (V (U ofs))
lemma ofu : Aug 4 5 5 0 5 4 12 := Z 12 0 0 (V (U ofp)) (V oft)
lemma ofv : Aug 5 5 5 5 0 6 6 := Z 6 1 4 (V (U o2q)) (V (U o6q))
lemma ofw : Aug 5 5 9 5 10 18 0 := Z 0 0 5 (V (U ofu)) (V (U ofv))
lemma ofx : Aug 5 9 10 8 25 0 15 := Z 15 3 5 (V ofo) (V ofw)
lemma ofy : Aug 5 5 6 3 2 10 8 := Z 8 1 2 (V (U o70)) (V (U o6v))
lemma ofz : Aug 5 6 9 5 18 15 0 := Z 0 2 3 (V (U oab)) (V (U ofy))
lemma og0 : Aug 3 4 5 2 4 2 4 := Z 4 1 1 (V (U or)) (V o5t)
lemma og1 : Aug 3 4 5 3 3 4 1 := Z 1 1 2 (V (U oj)) (V o5u)
lemma og2 : Aug 4 5 6 5 6 5 1 := Z 1 2 3 (V (U og0)) (V (U og1))
lemma og3 : Aug 3 5 5 3 4 2 4 := Y 2 0 3 (U o3z) (U o3t)
lemma og4 : Aug 2 3 5 0 6 1 3 := Z 3 0 0 (V of) o3o
lemma og5 : Aug 3 3 5 3 3 3 0 := Z 0 0 3 (V (U o3o)) (U (V o3s))
lemma og6 : Aug 3 5 5 3 4 3 3 := Z 3 0 3 (V (U og4)) (V og5)
lemma og7 : Aug 5 5 6 6 5 7 1 := Z 1 3 3 (V (U og3)) (V (U og6))
lemma og8 : Aug 5 6 9 11 12 2 0 := Z 0 5 6 (V (U og2)) (V (U og7))
lemma og9 : Aug 6 9 10 16 17 0 7 := Z 7 5 11 (V (U ofz)) (V (U og8))
lemma oga : Aug 9 10 11 24 0 22 9 := Z 9 8 16 (V (U ofx)) (V (U og9))
lemma mr8 : M 1 3 5 0 3 0 0 1 0 0 0 := P (by decide)
lemma mr9 : M 2 1 2 0 1 0 0 1 1 1 1 := Q (by decide)
lemma mra : M 2 2 2 0 1 0 2 1 1 0 1 := J 0 0 0 (N 1 1 0 1 (U o1)) mr9
lemma mrb : M 2 2 3 0 1 0 2 1 1 0 0 := K 2 0 0 m12 mra
lemma mrc : M 2 3 3 0 1 0 4 1 1 0 0 := J 0 0 0 mrb (N 1 1 2 0 (U oy))
lemma mrd : M 2 1 3 0 1 2 0 1 3 0 0 := Q (by decide)
lemma mre : M 2 2 1 0 0 0 2 1 3 1 1 := R (by decide)
lemma mrf : M 2 2 2 0 0 1 2 1 3 1 1 := K 2 0 0 mre (N 1 3 1 2 (V (U o4)))
lemma mrg : M 2 2 3 0 0 2 2 1 3 1 0 := K 2 0 0 (N 1 3 1 0 (V (U o4))) mrf
lemma mrh : M 2 3 3 0 1 2 2 1 3 0 0 := J 2 0 0 mrd mrg
lemma mri : M 4 3 3 0 1 2 6 1 1 0 0 := I 1 0 0 mrc mrh
lemma mrj : M 4 3 5 1 2 3 5 1 1 0 0 := K 5 0 1 mri (N 1 1 0 3 (U (V (U or))))
lemma mrk : M 5 3 5 1 2 3 5 1 0 0 0 := I 2 0 1 mr8 mrj
lemma mrl : M 1 2 5 0 4 1 0 1 0 3 0 := P (by decide)
lemma mrm : M 5 2 5 1 3 3 3 1 0 3 0 := I 3 0 1 mrl (N 1 1 3 0 (U o69))
lemma mrn : M 3 1 3 0 0 1 2 1 0 5 0 := Q (by decide)
lemma mro : M 1 3 3 0 3 0 0 1 0 6 0 := P (by decide)
lemma mrp : M 3 3 3 0 3 1 3 1 0 6 0 := I 3 0 0 mro (N 1 1 6 0 o3o)
lemma mrq : M 3 4 3 0 3 1 5 1 0 5 0 := J 1 0 0 mrn mrp
lemma mrr : M 3 4 5 1 6 1 4 1 0 5 0 := K 4 0 1 mrq (N 1 0 5 3 (V (U o62)))
lemma mrs : M 5 4 5 2 5 2 7 1 0 5 0 := I 5 1 1 mrr (N 1 3 5 0 of3)
lemma mrt : M 5 6 5 3 8 1 10 1 0 3 0 := J 1 1 2 mrm mrs
lemma mru : M 5 9 5 4 10 0 15 1 0 0 0 := J 0 1 3 mrk mrt
lemma mrv : M 2 4 2 0 2 0 4 1 0 0 5 := J 0 0 0 mnp (N 1 0 2 5 (U o3))
lemma mrw : M 2 2 1 0 0 0 2 1 0 0 7 := R (by decide)
lemma mrx : M 2 2 2 0 0 0 2 1 0 0 8 := I 0 0 0 mc5 (N 1 1 0 8 o1)
lemma mry : M 2 2 3 0 0 0 2 1 0 0 7 := K 2 0 0 mrw mrx
lemma mrz : M 2 4 3 0 3 0 4 1 0 0 7 := J 0 0 0 mry (N 1 0 2 7 (U o10))
lemma ms0 : M 2 4 5 0 5 0 4 1 0 0 5 := K 4 0 0 mrv mrz
lemma ms1 : M 5 4 5 0 5 5 9 1 0 0 5 := I 5 0 0 ms0 (N 1 2 0 5 of4)
lemma ms2 : M 5 9 5 5 12 0 14 1 0 0 5 := J 0 0 5 ms1 (N 1 0 4 5 (U (V o2i)))
lemma ms3 : M 5 9 10 9 22 0 10 1 0 0 0 := K 10 4 5 mru ms2
lemma ms4 : M 2 4 2 0 2 0 4 1 0 0 10 := J 0 0 0 mjj (N 1 0 2 10 (U o3))
lemma ms5 : M 2 2 1 0 0 0 2 1 0 0 12 := R (by decide)
lemma ms6 : M 2 2 3 0 0 0 2 1 0 0 12 := K 2 0 0 ms5 mf4
lemma ms7 : M 2 4 3 0 3 0 4 1 0 0 12 := J 0 0 0 ms6 (N 1 0 2 12 (U o10))
lemma ms8 : M 2 4 5 0 5 0 4 1 0 0 10 := K 4 0 0 ms4 ms7
lemma ms9 : M 5 4 5 0 5 5 9 1 0 0 10 := I 5 0 0 ms8 (N 1 2 0 10 of4)
lemma msa : M 5 9 5 5 12 0 14 1 0 0 10 := J 0 0 5 ms9 (N 1 0 4 10 (U (V o2i)))
lemma msb : M 2 2 2 0 0 0 2 1 0 0 15 := I 0 0 0 mcg (N 1 1 0 15 o1)
lemma msc : M 2 4 2 0 2 0 4 1 0 0 15 := J 0 0 0 msb (N 1 0 2 15 (U o3))
lemma msd : M 2 4 3 0 3 0 4 1 0 0 17 := J 0 0 0 m4i (N 1 0 2 17 (U o10))
lemma mse : M 2 4 5 0 5 0 4 1 0 0 15 := K 4 0 0 msc msd
lemma msf : M 5 4 5 0 5 5 9 1 0 0 15 := I 5 0 0 mse (N 1 2 0 15 of4)
lemma msg : M 5 9 5 5 12 0 14 1 0 0 15 := J 0 0 5 msf (N 1 0 4 15 (U (V o2i)))
lemma msh : M 5 9 10 10 24 0 9 1 0 0 10 := K 9 5 5 msa msg
lemma msi : M 5 9 20 19 46 0 0 1 0 0 0 := K 0 9 10 ms3 msh
lemma msj : M 2 4 2 0 1 1 2 0 0 0 0 := J 1 0 0 mbj (N 0 0 2 0 o9)
lemma msk : M 2 4 5 1 4 3 1 0 0 0 0 := K 1 0 1 msj (N 0 0 0 2 (V oj))
lemma msl : M 1 3 3 1 2 0 0 0 2 0 0 := P (by decide)
lemma msm : M 2 1 3 0 1 2 0 0 3 0 0 := Q (by decide)
lemma msn : M 1 2 2 1 0 0 0 0 3 1 1 := P (by decide)
lemma mso : M 2 2 2 1 0 0 1 0 3 1 1 := I 0 1 0 msn mhn
lemma msp : M 2 2 3 2 0 0 0 0 3 1 0 := K 0 1 1 (N 0 3 1 0 (V (U o5))) mso
lemma msq : M 2 3 3 2 1 0 0 0 3 0 0 := J 0 0 2 msm msp
lemma msr : M 3 3 3 3 0 0 0 0 2 0 0 := I 0 1 2 msl msq
lemma mss : M 3 4 3 3 0 0 2 0 2 0 0 := J 0 3 0 msr (N 0 2 3 0 (U o1a))
lemma mst : M 3 4 5 3 2 2 2 0 2 0 0 := K 2 3 0 mss (N 0 2 0 3 (V (U o3f)))
lemma msu : M 5 4 5 4 1 5 3 0 0 0 0 := I 1 1 3 msk mst
lemma msv : M 5 9 5 9 3 0 9 0 0 0 0 := J 0 4 5 msu (N 0 0 4 0 of6)
lemma msw : M 5 9 10 14 18 0 4 0 0 0 0 := K 4 9 5 msv (N 0 0 0 5 (V (U of7)))
lemma msx : M 3 2 1 0 0 0 3 0 5 0 0 := R (by decide)
lemma msy : M 3 2 1 0 0 0 3 0 5 0 1 := R (by decide)
lemma msz : M 3 2 2 0 0 0 3 0 5 0 0 := K 3 0 0 msx msy
lemma mt0 : M 3 4 2 0 2 0 6 0 5 0 0 := J 0 0 0 msz (N 0 5 2 0 (U (V o10)))
lemma mt1 : M 3 4 5 1 5 1 5 0 5 0 0 := K 5 0 1 mt0 (N 0 5 0 2 (V o5t))
lemma mt2 : M 3 2 1 0 0 0 3 0 8 0 0 := R (by decide)
lemma mt3 : M 3 2 1 0 0 0 3 0 8 0 1 := R (by decide)
lemma mt4 : M 3 2 2 0 0 0 3 0 8 0 0 := K 3 0 0 mt2 mt3
lemma mt5 : M 3 4 2 0 2 0 6 0 8 0 0 := J 0 0 0 mt4 (N 0 8 2 0 (U (V o10)))
lemma mt6 : M 3 4 5 1 5 1 5 0 8 0 0 := K 5 0 1 mt5 (N 0 8 0 2 (V o5t))
lemma mt7 : M 6 4 5 2 4 2 10 0 5 0 0 := I 4 1 1 mt1 mt6
lemma mt8 : M 6 9 5 4 11 0 24 0 5 0 0 := J 0 2 2 mt7 (N 0 5 4 0 (U (V off)))
lemma mt9 : M 6 9 10 8 24 0 20 0 5 0 0 := K 20 4 4 mt8 (N 0 5 0 5 (V (U ofg)))
lemma mta : M 11 9 10 22 10 0 24 0 0 0 0 := I 10 14 8 msw mt9
lemma mtb : M 11 9 20 46 19 0 0 0 0 0 0 := K 0 22 24 mta (N 0 0 0 10 (U (V oga)))
lemma leaf20 : Aug 9 16 20 67 0 0 0 := (U (combine (by decide) msi mtb))
lemma ogb : Aug 1 2 2 0 2 0 2 := matrix_leaf (by decide)
lemma ogc : Aug 2 2 2 0 1 2 2 := Z 2 0 0 (U (V (U o4))) (V (U ogb))
lemma ogd : Aug 2 2 4 0 1 4 2 := Z 2 0 0 o3 ogc
lemma oge : Aug 2 4 4 0 1 4 4 := Z 4 0 0 (V o2a) (V ogd)
lemma ogf : Aug 2 4 8 1 1 7 3 := Z 3 0 1 oge o4i
lemma ogg : Aug 2 4 8 2 0 6 2 := Z 2 1 1 o4i o4i
lemma ogh : Aug 2 8 8 3 1 5 5 := Z 5 1 2 (V ogf) (V ogg)
lemma ogi : Aug 2 3 4 0 3 2 3 := Z 3 0 0 (V o10) (V of)
lemma ogj : Aug 2 3 7 0 3 5 3 := Z 3 0 0 o24 ogi
lemma ogk : Aug 2 4 7 0 4 5 4 := Z 4 0 0 (V o2z) o52
lemma ogl : Aug 2 2 7 0 2 5 2 := Z 2 0 0 o15 o2k
lemma ogm : Aug 2 2 7 1 2 4 1 := Z 1 0 1 o15 oa
lemma ogn : Aug 2 4 7 1 4 4 3 := Y 4 0 1 ogl ogm
lemma ogo : Aug 2 7 8 1 8 7 4 := Z 4 0 1 (V ogk) (V ogn)
lemma ogp : Aug 2 4 8 1 0 7 3 := Z 3 0 1 o2d o4i
lemma ogq : Aug 2 4 8 1 4 7 2 := Z 2 0 1 (V o52) (V o4s)
lemma ogr : Aug 2 8 8 2 4 5 6 := Z 6 1 1 (V ogp) (V ogq)
lemma ogs : Aug 2 8 15 3 12 9 5 := Z 5 1 2 (V ogo) ogr
lemma ogt : Aug 2 4 7 1 2 5 3 := Z 3 0 1 (V o78) o4s
lemma ogu : Aug 2 7 8 2 4 6 4 := Z 4 1 1 (V ogt) (V ogt)
lemma ogv : Aug 2 8 8 2 8 4 6 := Z 6 1 1 (V ogq) (V ogq)
lemma ogw : Aug 2 3 7 0 12 6 0 := Z 0 0 0 (V o75) o48
lemma ogx : Aug 2 7 7 1 14 3 5 := Z 5 0 1 (V ogw) (V ogt)
lemma ogy : Aug 2 7 15 3 18 9 3 := Z 3 1 2 ogx ogu
lemma ogz : Aug 2 4 7 0 11 5 2 := Z 2 0 0 (V o3f) (V o6a)
lemma oh0 : Aug 2 7 8 1 15 5 4 := Z 4 0 1 (V ogz) (V ogn)
lemma oh1 : Aug 2 4 8 1 6 6 2 := Z 2 0 1 (V o52) ocg
lemma oh2 : Aug 2 8 8 2 12 4 5 := Z 5 1 1 (V oh1) (V oh1)
lemma oh3 : Aug 2 8 15 3 27 9 3 := Z 3 1 2 (V oh0) (V oh2)
lemma oh4 : Aug 2 15 15 6 45 6 6 := Z 6 3 3 (V ogy) (V oh3)
lemma oh5 : Aug 1 3 6 0 6 0 2 := matrix_leaf (by decide)
lemma oh6 : Aug 3 3 4 0 0 8 3 := X 0 0 0 o77 o78
lemma oh7 : Aug 3 4 6 0 0 6 8 := Z 8 0 0 (V oh6) (V oh6)
lemma oh8 : Aug 2 3 4 0 7 2 1 := Y 2 0 0 (U oq) (U o2y)
lemma oh9 : Aug 2 3 7 0 13 3 1 := Z 1 0 0 o3i oh8
lemma oha : Aug 4 4 5 1 7 9 1 := X 7 0 1 o1v o6b
lemma ohb : Aug 4 4 7 1 10 13 1 := Z 1 0 1 (V (U o52)) oha
lemma ohc : Aug 4 7 8 1 24 1 13 := Z 13 0 1 (V o9g) (V ohb)
lemma ohd : Aug 2 4 5 0 12 4 0 := X 12 0 0 ofp ofp
lemma ohe : Aug 2 4 5 1 11 1 1 := Y 1 0 1 (U oax) (U o40)
lemma ohf : Aug 4 4 5 1 5 11 1 := Y 11 0 1 (U ohd) (U ohe)
lemma ohg : Aug 4 4 7 1 8 15 1 := Z 1 0 1 (V (U o52)) ohf
lemma ohh : Aug 3 4 4 4 4 0 0 := Z 0 2 2 (V (U o3d)) (V (U o3d))
lemma ohi : Aug 4 4 7 8 1 1 0 := Z 0 4 4 (V (U ohh)) o3x
lemma ohj : Aug 4 7 8 9 16 1 0 := Z 0 1 8 (V (U ohg)) (V ohi)
lemma ohk : Aug 7 8 8 10 2 13 15 := Z 15 1 9 (V (U ohc)) (V (U ohj))
lemma ohl : Aug 1 3 7 0 9 4 0 := matrix_leaf (by decide)
lemma ohm : Aug 2 3 7 0 9 8 0 := X 9 0 0 ohl ohl
lemma ohn : Aug 1 4 7 0 12 4 0 := matrix_leaf (by decide)
lemma oho : Aug 2 4 7 0 12 8 0 := X 12 0 0 ohn ohn
lemma ohp : Aug 2 7 7 0 21 0 8 := Z 8 0 0 (V ohm) (V oho)
lemma ohq : Aug 2 3 7 0 7 7 1 := Z 1 0 0 (V o3o) o7c
lemma ohr : Aug 2 4 7 0 14 7 0 := Z 0 0 0 (V ox) (V o4a)
lemma ohs : Aug 2 7 7 0 21 1 7 := Z 7 0 0 (V ohq) (V ohr)
lemma oht : Aug 4 7 7 0 21 1 15 := X 21 0 0 ohp ohs
lemma ohu : Aug 2 3 7 1 10 4 0 := Z 0 0 1 o3i o62
lemma ohv : Aug 3 4 7 2 8 9 0 := Y 9 1 1 (U ohu) (U ohu)
lemma ohw : Aug 2 4 4 3 4 0 0 := Y 0 1 2 (U od) o5x
lemma ohx : Aug 4 4 4 4 1 2 3 := Z 3 1 3 (V (U o4v)) (V (U ohw))
lemma ohy : Aug 4 4 7 5 5 5 1 := Z 1 1 4 (V (U oa9)) (U (V ohx))
lemma ohz : Aug 4 7 7 7 14 1 3 := Z 3 2 5 (V (U ohv)) (V ohy)
lemma oi0 : Aug 7 7 8 7 2 18 14 := Z 14 0 7 (V (U oht)) (V (U ohz))
lemma oi1 : Aug 3 4 4 0 3 4 6 := Z 6 0 0 (V (U o1s)) (V o6n)
lemma oi2 : Aug 4 4 7 2 9 11 1 := Z 1 0 2 (V (U oi1)) (V (U o4w))
lemma oi3 : Aug 4 4 7 4 7 8 0 := Z 0 2 2 (V (U om)) (U (V (U oc1)))
lemma oi4 : Aug 4 7 8 6 19 1 5 := Z 5 2 4 (V (U oi2)) (V (U oi3))
lemma oi5 : Aug 7 8 8 7 2 18 18 := Z 18 1 6 (V (U ohc)) (V (U oi4))
lemma oi6 : Aug 7 8 15 14 4 32 11 := Z 11 7 7 (V oi0) oi5
lemma oi7 : Aug 3 3 4 0 1 3 6 := Z 6 0 0 (V (U o75)) (V (U o3i))
lemma oi8 : Aug 3 4 7 1 12 9 0 := Z 0 0 1 (V (U oi7)) (V o9j)
lemma oi9 : Aug 4 4 7 4 6 9 0 := Z 0 2 2 (V (U om)) (V (U oc1))
lemma oia : Aug 4 7 7 5 15 0 8 := Z 8 1 4 (V (U oi8)) (V oi9)
lemma oib : Aug 3 4 7 0 12 12 0 := Z 0 0 0 (V (U o79)) (V o4b)
lemma oic : Aug 4 4 4 4 2 2 2 := Z 2 2 2 (V (U oe)) (V (U oe))
lemma oid : Aug 4 4 7 5 3 7 1 := Z 1 1 4 (V (U obv)) oic
lemma oie : Aug 4 7 7 5 15 1 7 := Z 7 0 5 (V (U oib)) (V oid)
lemma oif : Aug 7 7 8 10 1 15 10 := Z 10 5 5 (V (U oia)) (V (U oie))
lemma oig : Aug 4 7 8 0 28 0 14 := Z 14 0 0 (V o9g) (V o9g)
lemma oih : Aug 4 7 8 2 26 2 9 := Z 9 1 1 (V (U ohb)) (V (U ohb))
lemma oii : Aug 7 8 8 2 2 23 26 := Z 26 0 2 (V (U oig)) (V (U oih))
lemma oij : Aug 7 8 15 12 3 36 13 := Z 13 10 2 (V oif) (V oii)
lemma oik : Aug 7 15 16 24 6 26 24 := Z 24 12 12 (V oij) (V oij)
lemma oil : Aug 2 2 6 2 0 4 0 := Y 4 1 1 (U o36) (U o36)
lemma oim : Aug 2 3 6 3 0 3 0 := Y 3 1 2 (U o36) oil
lemma oin : Aug 3 3 6 3 0 8 0 := X 0 0 3 obn oim
lemma oio : Aug 1 4 6 0 6 0 3 := matrix_leaf (by decide)
lemma oip : Aug 2 2 6 0 3 3 2 := Z 2 0 0 (U o15) o15
lemma oiq : Aug 2 4 6 0 6 3 4 := Y 3 0 0 oip oip
lemma oir : Aug 3 4 6 0 6 3 7 := X 6 0 0 oio oiq
lemma ois : Aug 3 6 7 3 14 7 0 := Z 0 3 0 (V (U oin)) (V oir)
lemma oit : Aug 1 4 6 0 4 5 0 := matrix_leaf (by decide)
lemma oiu : Aug 2 4 6 1 3 5 2 := Y 5 0 1 o34 o37
lemma oiv : Aug 3 4 6 1 3 10 2 := X 3 0 1 oit oiu
lemma oiw : Aug 4 4 6 2 2 4 8 := Z 8 1 1 (V (U oaf)) (V (U oaf))
lemma oix : Aug 4 6 7 3 14 10 1 := Z 1 1 2 (V (U oiv)) (V (U oiw))
lemma oiy : Aug 6 7 7 6 17 1 11 := Z 11 3 3 (V (U ois)) (V (U oix))
lemma oiz : Aug 3 4 7 0 0 7 8 := Z 8 0 0 (V oh6) o9n
lemma oj0 : Aug 3 4 7 1 2 6 6 := Z 6 0 1 (V o4f) o4g
lemma oj1 : Aug 3 7 8 1 2 14 6 := Z 6 0 1 (V oiz) (V oj0)
lemma oj2 : Aug 3 4 8 0 12 3 6 := Z 6 0 0 ofs o4b
lemma oj3 : Aug 4 4 8 0 0 12 10 := Z 10 0 0 ocd ocd
lemma oj4 : Aug 4 7 8 0 3 12 16 := Y 12 0 0 (U oj2) oj3
lemma oj5 : Aug 7 7 8 1 2 26 22 := X 2 1 0 oj1 oj4
lemma oj6 : Aug 7 7 14 7 3 37 16 := Z 16 6 1 (V (U oiy)) oj5
lemma oj7 : Aug 4 4 7 1 11 12 1 := Z 1 0 1 (U (V (U o52))) oha
lemma oj8 : Aug 4 7 7 1 24 1 11 := Z 11 0 1 (V (U oib)) (V (U oj7))
lemma oj9 : Aug 7 7 8 2 2 22 23 := Z 23 1 1 (V (U oj8)) (V (U oj8))
lemma oja : Aug 3 4 7 2 12 6 0 := Z 0 1 1 (V (U oct)) (V oaf)
lemma ojb : Aug 4 7 7 3 16 1 11 := Z 11 2 1 (V (U oja)) (V ohb)
lemma ojc : Aug 3 4 7 6 4 0 0 := Z 0 3 3 (V o43) o8s
lemma ojd : Aug 4 7 7 10 9 0 0 := Z 0 6 4 (V (U ojc)) (V (U oi9))
lemma oje : Aug 7 7 8 13 1 11 6 := Z 6 3 10 (V (U ojb)) (V (U ojd))
lemma ojf : Aug 7 8 14 15 3 29 9 := Z 9 2 13 (V oj9) (V oje)
lemma ojg : Aug 7 14 15 22 6 25 22 := Z 22 7 15 (V oj6) (V ojf)
lemma ojh : Aug 7 14 30 44 12 50 0 := Z 0 22 22 ojg ojg
lemma mtc : M 2 1 3 0 0 2 0 1 0 0 0 := Q (by decide)
lemma mtd : M 2 2 1 0 0 1 1 1 0 1 0 := R (by decide)
lemma mte : M 2 1 2 0 0 1 1 1 0 2 1 := Q (by decide)
lemma mtf : M 2 2 2 0 0 1 1 1 0 1 1 := J 1 0 0 maq mte
lemma mtg : M 2 2 3 0 0 2 1 1 0 1 0 := K 1 0 0 mtd mtf
lemma mth : M 2 3 3 0 0 2 1 1 0 0 0 := J 2 0 0 mtc mtg
lemma mti : M 2 1 2 0 0 2 0 1 0 0 3 := Q (by decide)
lemma mtj : M 1 2 2 0 0 0 1 1 0 1 3 := P (by decide)
lemma mtk : M 2 2 2 0 0 2 1 1 0 1 3 := I 0 0 0 mtj (N 1 1 1 3 (V o1))
lemma mtl : M 2 3 2 0 0 2 1 1 0 0 3 := J 2 0 0 mti mtk
lemma mtm : M 2 1 2 0 1 1 0 1 0 0 5 := Q (by decide)
lemma mtn : M 2 2 1 0 1 0 1 1 0 1 5 := R (by decide)
lemma mto : M 2 2 1 0 0 1 1 1 0 1 6 := R (by decide)
lemma mtp : M 2 2 2 0 1 1 1 1 0 1 5 := K 1 0 0 mtn mto
lemma mtq : M 2 3 2 0 2 1 1 1 0 0 5 := J 1 0 0 mtm mtp
lemma mtr : M 2 3 4 0 2 3 1 1 0 0 3 := K 1 0 0 mtl mtq
lemma mts : M 2 3 7 0 2 5 1 1 0 0 0 := K 1 0 0 mth mtr
lemma mtt : M 2 2 1 0 0 0 2 1 0 3 0 := R (by decide)
lemma mtu : M 1 2 2 0 0 1 0 1 0 3 1 := P (by decide)
lemma mtv : M 2 2 2 0 0 1 2 1 0 3 1 := I 0 0 0 mtu (N 1 1 3 1 o1)
lemma mtw : M 2 2 3 0 0 1 2 1 0 3 0 := K 2 0 0 mtt mtv
lemma mtx : M 2 2 1 0 0 0 2 1 0 5 0 := R (by decide)
lemma mty : M 1 2 2 0 0 1 0 1 0 5 1 := P (by decide)
lemma mtz : M 2 2 2 0 0 1 2 1 0 5 1 := I 0 0 0 mty (N 1 1 5 1 o1)
lemma mu0 : M 2 2 3 0 0 1 2 1 0 5 0 := K 2 0 0 mtx mtz
lemma mu1 : M 2 4 3 0 0 1 4 1 0 3 0 := J 1 0 0 mtw mu0
lemma mu2 : M 2 4 7 1 0 4 3 1 0 3 0 := K 3 0 1 mu1 (N 1 0 3 3 o4i)
lemma mu3 : M 2 7 7 1 2 4 4 1 0 0 0 := J 4 0 1 mts mu2
lemma mu4 : M 2 1 2 0 0 2 0 1 0 0 7 := Q (by decide)
lemma mu5 : M 1 2 2 0 0 0 1 1 0 1 7 := P (by decide)
lemma mu6 : M 2 2 2 0 0 2 1 1 0 1 7 := I 0 0 0 mu5 (N 1 1 1 7 (V o1))
lemma mu7 : M 2 3 2 0 0 2 1 1 0 0 7 := J 2 0 0 mu4 mu6
lemma mu8 : M 2 1 2 0 0 2 0 1 0 0 9 := Q (by decide)
lemma mu9 : M 1 2 2 0 0 0 1 1 0 1 9 := P (by decide)
lemma mua : M 2 2 2 0 0 2 1 1 0 1 9 := I 0 0 0 mu9 (N 1 1 1 9 (V o1))
lemma mub : M 2 3 2 0 0 2 1 1 0 0 9 := J 2 0 0 mu8 mua
lemma muc : M 2 3 4 0 0 4 1 1 0 0 7 := K 1 0 0 mu7 mub
lemma mud : M 2 7 4 1 0 3 4 1 0 0 7 := J 3 0 1 muc (N 1 0 3 7 o4i)
lemma mue : M 2 1 2 0 0 2 0 1 0 0 11 := Q (by decide)
lemma muf : M 1 2 2 0 0 0 1 1 0 1 11 := P (by decide)
lemma mug : M 2 2 2 0 0 2 1 1 0 1 11 := I 0 0 0 muf (N 1 1 1 11 (V o1))
lemma muh : M 2 3 2 0 0 2 1 1 0 0 11 := J 2 0 0 mue mug
lemma mui : M 2 1 2 0 0 2 0 1 0 0 13 := Q (by decide)
lemma muj : M 1 2 2 0 0 0 1 1 0 1 13 := P (by decide)
lemma muk : M 2 2 2 0 0 2 1 1 0 1 13 := I 0 0 0 muj (N 1 1 1 13 (V o1))
lemma mul : M 2 3 2 0 0 2 1 1 0 0 13 := J 2 0 0 mui muk
lemma mum : M 2 3 4 0 0 4 1 1 0 0 11 := K 1 0 0 muh mul
lemma mun : M 2 7 4 0 0 4 5 1 0 0 11 := J 4 0 0 mum (N 1 0 3 11 o2d)
lemma muo : M 2 7 8 1 0 7 4 1 0 0 7 := K 4 1 0 mud mun
lemma mup : M 2 7 15 2 2 11 3 1 0 0 0 := K 3 1 1 mu3 muo
lemma muq : M 2 2 1 0 0 0 2 1 0 7 0 := R (by decide)
lemma mur : M 1 2 2 0 0 1 0 1 0 7 1 := P (by decide)
lemma mus : M 2 2 2 0 0 1 2 1 0 7 1 := I 0 0 0 mur (N 1 1 7 1 o1)
lemma mUT : M 2 2 3 0 0 1 2 1 0 7 0 := K 2 0 0 muq mus
lemma muu : M 2 2 1 0 0 0 2 1 0 9 0 := R (by decide)
lemma muv : M 1 2 2 0 0 1 0 1 0 9 1 := P (by decide)
lemma muw : M 2 2 2 0 0 1 2 1 0 9 1 := I 0 0 0 muv (N 1 1 9 1 o1)
lemma mux : M 2 2 3 0 0 1 2 1 0 9 0 := K 2 0 0 muu muw
lemma muy : M 2 4 3 0 0 1 4 1 0 7 0 := J 1 0 0 mUT mux
lemma muz : M 2 4 7 1 0 4 3 1 0 7 0 := K 3 0 1 muy (N 1 0 7 3 o4i)
lemma mv0 : M 2 2 1 0 0 0 2 1 0 11 0 := R (by decide)
lemma mv1 : M 1 2 2 0 0 1 0 1 0 11 1 := P (by decide)
lemma mv2 : M 2 2 2 0 0 1 2 1 0 11 1 := I 0 0 0 mv1 (N 1 1 11 1 o1)
lemma mv3 : M 2 2 3 0 0 1 2 1 0 11 0 := K 2 0 0 mv0 mv2
lemma mv4 : M 2 2 1 0 0 0 2 1 0 13 0 := R (by decide)
lemma mv5 : M 1 2 2 0 0 1 0 1 0 13 1 := P (by decide)
lemma mv6 : M 2 2 2 0 0 1 2 1 0 13 1 := I 0 0 0 mv5 (N 1 1 13 1 o1)
lemma mv7 : M 2 2 3 0 0 1 2 1 0 13 0 := K 2 0 0 mv4 mv6
lemma mv8 : M 2 4 3 0 0 1 4 1 0 11 0 := J 1 0 0 mv3 mv7
lemma mv9 : M 2 4 7 1 0 4 3 1 0 11 0 := K 3 0 1 mv8 (N 1 0 11 3 o4i)
lemma mva : M 2 8 7 2 0 3 6 1 0 7 0 := J 3 1 1 muz mv9
lemma mvb : M 2 8 15 5 1 8 3 1 0 7 0 := K 3 2 3 mva (N 1 0 7 7 ogh)
lemma mvc : M 2 15 15 7 3 6 6 1 0 0 0 := J 6 2 5 mup mvb
lemma mvd : M 2 4 1 0 0 1 2 1 0 0 15 := R (by decide)
lemma mve : M 2 4 1 0 0 1 2 1 0 0 16 := R (by decide)
lemma mvf : M 2 4 2 0 2 1 2 1 0 0 16 := K 2 0 0 mve mq2
lemma mvg : M 2 4 3 0 2 2 2 1 0 0 15 := K 2 0 0 mvd mvf
lemma mvh : M 2 2 2 0 0 2 0 1 0 0 18 := I 0 0 0 m4g (N 1 1 0 18 (V o1))
lemma mvi : M 2 4 2 1 0 1 1 1 0 0 18 := J 1 0 1 mvh (N 1 0 2 18 o6)
lemma mvj : M 2 4 1 0 0 1 2 1 0 0 20 := R (by decide)
lemma mvk : M 2 4 2 0 2 1 2 1 0 0 20 := K 2 0 0 mvj mm2
lemma mvl : M 2 4 4 1 2 2 1 1 0 0 18 := K 1 1 0 mvi mvk
lemma mvm : M 2 4 7 1 4 4 1 1 0 0 15 := K 1 0 1 mvg mvl
lemma mvn : M 2 7 7 1 7 4 4 1 0 0 15 := J 4 1 0 mvm (N 1 0 4 15 ogj)
lemma mvo : M 2 1 2 0 0 2 0 1 0 0 22 := Q (by decide)
lemma mvp : M 1 2 2 0 0 0 1 1 0 1 22 := P (by decide)
lemma mvq : M 2 2 2 0 0 2 1 1 0 1 22 := I 0 0 0 mvp (N 1 1 1 22 (V o1))
lemma mvr : M 2 3 2 0 0 2 1 1 0 0 22 := J 2 0 0 mvo mvq
lemma mvs : M 2 1 2 0 0 2 0 1 0 0 24 := Q (by decide)
lemma mvt : M 1 2 2 0 0 0 1 1 0 1 24 := P (by decide)
lemma mvu : M 2 2 2 0 0 2 1 1 0 1 24 := I 0 0 0 mvt (N 1 1 1 24 (V o1))
lemma mvv : M 2 3 2 0 0 2 1 1 0 0 24 := J 2 0 0 mvs mvu
lemma mvw : M 2 3 4 0 0 4 1 1 0 0 22 := K 1 0 0 mvr mvv
lemma mvx : M 2 7 4 1 0 3 4 1 0 0 22 := J 3 0 1 mvw (N 1 0 3 22 o4i)
lemma mvy : M 2 1 2 0 0 2 0 1 0 0 26 := Q (by decide)
lemma mvz : M 1 2 2 0 0 0 1 1 0 1 26 := P (by decide)
lemma mw0 : M 2 2 2 0 0 2 1 1 0 1 26 := I 0 0 0 mvz (N 1 1 1 26 (V o1))
lemma mw1 : M 2 3 2 0 0 2 1 1 0 0 26 := J 2 0 0 mvy mw0
lemma mw2 : M 2 1 2 0 1 1 0 1 0 0 28 := Q (by decide)
lemma mw3 : M 2 2 1 0 1 0 1 1 0 1 28 := R (by decide)
lemma mw4 : M 2 2 1 0 0 1 1 1 0 1 29 := R (by decide)
lemma mw5 : M 2 2 2 0 1 1 1 1 0 1 28 := K 1 0 0 mw3 mw4
lemma mw6 : M 2 3 2 0 2 1 1 1 0 0 28 := J 1 0 0 mw2 mw5
lemma mw7 : M 2 3 4 0 2 3 1 1 0 0 26 := K 1 0 0 mw1 mw6
lemma mw8 : M 2 7 4 1 4 2 4 1 0 0 26 := J 2 0 1 mw7 (N 1 0 3 26 o4s)
lemma mw9 : M 2 7 8 2 4 5 3 1 0 0 22 := K 3 1 1 mvx mw8
lemma mwa : M 2 7 15 3 11 9 2 1 0 0 15 := K 2 1 2 mvn mw9
lemma mwb : M 2 15 15 6 23 6 7 1 0 0 15 := J 6 3 3 mwa (N 1 0 7 15 ogs)
lemma mwc : M 2 15 30 13 26 12 0 1 0 0 0 := K 0 7 6 mvc mwb
lemma mwd : M 2 1 3 0 0 1 1 1 0 15 0 := Q (by decide)
lemma mwe : M 2 2 1 0 0 0 2 1 0 16 0 := R (by decide)
lemma mwf : M 1 2 2 0 0 1 0 1 0 16 1 := P (by decide)
lemma mwg : M 2 2 2 0 0 1 2 1 0 16 1 := I 0 0 0 mwf (N 1 1 16 1 o1)
lemma mwh : M 2 2 3 0 0 1 2 1 0 16 0 := K 2 0 0 mwe mwg
lemma mwi : M 2 3 3 0 0 1 3 1 0 15 0 := J 1 0 0 mwd mwh
lemma mwj : M 2 3 7 0 0 5 3 1 0 15 0 := K 3 0 0 mwi (N 1 0 15 3 o78)
lemma mwk : M 2 2 1 0 0 0 2 1 0 18 0 := R (by decide)
lemma mwl : M 1 2 2 0 0 1 0 1 0 18 1 := P (by decide)
lemma mwm : M 2 2 2 0 0 1 2 1 0 18 1 := I 0 0 0 mwl (N 1 1 18 1 o1)
lemma mwn : M 2 2 3 0 0 1 2 1 0 18 0 := K 2 0 0 mwk mwm
lemma mwo : M 2 2 1 0 1 0 1 1 0 20 0 := R (by decide)
lemma mwp : M 2 1 2 0 1 1 0 1 0 20 1 := Q (by decide)
lemma mwq : M 2 1 2 0 0 1 1 1 0 21 1 := Q (by decide)
lemma mwr : M 2 2 2 0 1 1 1 1 0 20 1 := J 1 0 0 mwp mwq
lemma mws : M 2 2 3 0 2 1 1 1 0 20 0 := K 1 0 0 mwo mwr
lemma mwt : M 2 4 3 0 2 1 3 1 0 18 0 := J 1 0 0 mwn mws
lemma mwu : M 2 4 7 1 4 4 2 1 0 18 0 := K 2 0 1 mwt (N 1 0 18 3 (V o4s))
lemma mwv : M 2 7 7 1 4 4 5 1 0 15 0 := J 4 0 1 mwj mwu
lemma mww : M 2 7 15 3 8 10 3 1 0 15 0 := K 3 1 2 mwv (N 1 0 15 7 ogu)
lemma mwx : M 2 2 1 0 0 0 2 1 0 22 0 := R (by decide)
lemma mwy : M 1 2 2 0 0 1 0 1 0 22 1 := P (by decide)
lemma mwz : M 2 2 2 0 0 1 2 1 0 22 1 := I 0 0 0 mwy (N 1 1 22 1 o1)
lemma mx0 : M 2 2 3 0 0 1 2 1 0 22 0 := K 2 0 0 mwx mwz
lemma mx1 : M 2 2 1 0 0 0 2 1 0 24 0 := R (by decide)
lemma mx2 : M 1 2 2 0 0 1 0 1 0 24 1 := P (by decide)
lemma mx3 : M 2 2 2 0 0 1 2 1 0 24 1 := I 0 0 0 mx2 (N 1 1 24 1 o1)
lemma mx4 : M 2 2 3 0 0 1 2 1 0 24 0 := K 2 0 0 mx1 mx3
lemma mx5 : M 2 4 3 0 0 1 4 1 0 22 0 := J 1 0 0 mx0 mx4
lemma mx6 : M 2 4 7 1 0 4 3 1 0 22 0 := K 3 0 1 mx5 (N 1 0 22 3 o4i)
lemma mx7 : M 2 1 4 0 0 2 1 1 0 26 0 := Q (by decide)
lemma mx8 : M 2 1 4 0 2 2 0 1 0 27 0 := Q (by decide)
lemma mx9 : M 2 2 4 0 2 2 1 1 0 26 0 := J 2 0 0 mx7 mx8
lemma mxa : M 2 1 4 0 0 2 1 1 0 28 0 := Q (by decide)
lemma mxb : M 2 1 4 0 2 2 0 1 0 29 0 := Q (by decide)
lemma mxc : M 2 2 4 0 2 2 1 1 0 28 0 := J 2 0 0 mxa mxb
lemma mxd : M 2 4 4 0 4 2 2 1 0 26 0 := J 2 0 0 mx9 mxc
lemma mxe : M 2 4 7 0 7 5 2 1 0 26 0 := K 2 0 0 mxd (N 1 0 26 4 (V ogi))
lemma mxf : M 2 8 7 1 7 4 5 1 0 22 0 := J 4 1 0 mx6 mxe
lemma mxg : M 2 8 15 3 15 10 3 1 0 22 0 := K 3 1 2 mxf (N 1 0 22 7 (V ogv))
lemma mxh : M 2 15 15 6 23 7 6 1 0 15 0 := J 7 3 3 mww mxg
lemma mxi : M 2 15 30 12 68 13 0 1 0 15 0 := K 0 6 6 mxh (N 1 0 15 15 oh4)
lemma mxj : M 2 30 30 25 94 0 0 1 0 0 0 := J 0 13 12 mwc mxi
lemma mxk : M 2 2 3 0 0 3 0 0 0 0 0 := K 0 0 0 mbj (N 0 0 0 2 (V (U o1)))
lemma mxl : M 2 4 3 1 0 2 1 0 0 0 0 := J 2 0 1 mxk (N 0 0 2 0 oi)
lemma mxm : M 2 1 2 0 1 0 0 0 2 1 1 := Q (by decide)
lemma mxn : M 2 2 2 0 1 0 2 0 2 0 1 := J 0 0 0 (N 0 2 0 1 (U o1)) mxm
lemma mxo : M 2 2 3 0 1 0 2 0 2 0 0 := K 2 0 0 m4v mxn
lemma mxp : M 2 4 3 0 1 0 6 0 2 0 0 := J 0 0 0 mxo (N 0 2 2 0 o9y)
lemma mxq : M 4 4 3 1 0 2 7 0 0 0 0 := I 0 1 0 mxl mxp
lemma mxr : M 4 4 7 1 1 9 7 0 0 0 0 := K 7 1 0 mxq (N 0 0 0 3 o4m)
lemma mxs : M 4 8 7 2 1 8 16 0 0 0 0 := J 8 1 1 mxr (N 0 0 4 0 oce)
lemma mxt : M 3 1 2 0 0 3 0 0 4 0 0 := Q (by decide)
lemma mxu : M 3 1 2 0 0 3 0 0 4 1 0 := Q (by decide)
lemma mxv : M 3 2 2 0 0 3 0 0 4 0 0 := J 3 0 0 mxt mxu
lemma mxw : M 3 6 2 0 0 3 6 0 4 0 0 := J 3 0 0 mxv (N 0 4 2 0 (V (U ox)))
lemma mxx : M 3 6 3 0 0 5 6 0 4 0 0 := K 6 0 0 mxw (N 0 4 0 2 (V (U oh5)))
lemma mxy : M 3 6 7 0 0 13 6 0 4 0 0 := K 6 0 0 mxx (N 0 4 0 3 (V oh7))
lemma mxz : M 3 8 7 0 3 13 7 0 4 0 0 := J 13 0 0 mxy (N 0 4 6 0 (U oh9))
lemma my0 : M 7 8 7 2 1 21 23 0 0 0 0 := I 1 2 0 mxs mxz
lemma my1 : M 7 8 15 12 3 34 13 0 0 0 0 := K 13 2 10 my0 (N 0 0 0 7 ohk)
lemma my2 : M 7 16 15 26 7 20 24 0 0 0 0 := J 20 12 14 my1 (N 0 0 8 0 oi6)
lemma my3 : M 7 16 30 50 13 44 0 0 0 0 0 := K 0 26 24 my2 (N 0 0 0 15 (V oik))
lemma my4 : M 7 30 30 94 25 0 0 0 0 0 0 := J 0 50 44 my3 (N 0 0 16 0 ojh)
lemma leaf23 : Aug 9 30 30 121 0 0 0 := (combine (by decide) mxj my4)
lemma oji : Aug 2 4 4 1 8 1 1 := Y 1 0 1 (U oad) (U oa)
lemma ojj : Aug 3 3 4 1 2 6 1 := X 2 0 1 o91 o68
lemma ojk : Aug 2 3 3 2 2 0 1 := Z 1 1 1 (V (U oh)) (V oo)
lemma ojl : Aug 3 3 4 3 1 2 1 := Z 1 1 2 (V (U o5n)) (V (U ojk))
lemma ojm : Aug 3 4 5 4 4 1 1 := Z 1 1 3 (V (U o62)) (V ojl)
lemma ojn : Aug 4 5 5 5 4 2 3 := Z 3 1 4 (V (U o6b)) (V (U ojm))
lemma ojo : Aug 2 2 4 0 0 0 4 := Z 4 0 0 o8 o8
lemma ojp : Aug 2 4 5 2 9 1 0 := Z 0 2 0 (V (U o3v)) (V oh8)
lemma ojq : Aug 4 4 5 2 3 9 2 := Y 9 0 2 (U oay) (U ojp)
lemma ojr : Aug 4 5 5 2 9 3 5 := Z 5 1 1 (V (U of3)) (V (U ody))
lemma ojs : Aug 5 5 8 4 6 10 7 := Z 7 2 2 (V (U ojr)) (V (U ojr))
lemma ojt : Aug 3 4 5 1 7 6 1 := X 7 0 1 o1u o6b
lemma oju : Aug 4 5 5 2 9 2 6 := Z 6 1 1 (V (U o6b)) (V (U ojt))
lemma ojv : Aug 5 5 8 4 4 12 7 := Z 7 2 2 (V (U oju)) (V (U oju))
lemma ojw : Aug 4 4 5 2 6 6 2 := Z 2 0 2 (V (U ode)) (U (V (U om)))
lemma ojx : Aug 4 5 8 4 12 4 4 := Z 4 2 2 (V ojw) (V ojw)
lemma ojy : Aug 5 8 9 8 8 11 8 := Z 8 4 4 (V (U ojx)) (V ojv)
lemma ojz : Aug 2 5 5 0 10 3 3 := X 10 0 0 (V o84) o84
lemma ok0 : Aug 4 5 5 0 10 3 9 := X 10 0 0 o85 ojz
lemma ok1 : Aug 3 4 4 2 2 1 5 := X 2 0 2 ok ol
lemma ok2 : Aug 3 4 5 2 5 5 1 := Z 1 0 2 (V (U o91)) (V ok1)
lemma ok3 : Aug 4 5 5 5 5 2 2 := Z 2 3 2 (V (U o9z)) (V (U ok2))
lemma ok4 : Aug 5 5 8 5 5 11 5 := Z 5 0 5 (V (U ok0)) (V (U ok3))
lemma ok5 : Aug 4 5 5 5 5 1 3 := Z 3 1 4 (V (U o6b)) (V (U o1w))
lemma ok6 : Aug 5 5 8 5 6 10 5 := Z 5 0 5 (V (U ok0)) (U (V (U ok5)))
lemma ok7 : Aug 2 4 5 2 5 2 1 := Z 1 1 1 (V oa) (V o61)
lemma ok8 : Aug 4 5 5 4 7 2 3 := Z 3 2 2 (V (U ok7)) (V (U ok2))
lemma ok9 : Aug 5 5 8 6 5 8 5 := Z 5 2 4 (V (U ojr)) (V (U ok8))
lemma oka : Aug 5 8 10 11 18 10 0 := Z 0 5 6 (V (U ok6)) (V (U ok9))
lemma my5 : M 2 1 2 0 0 2 0 1 2 0 0 := Q (by decide)
lemma my6 : M 2 1 2 0 0 2 0 1 2 1 0 := Q (by decide)
lemma my7 : M 2 2 2 0 0 2 1 1 2 1 0 := J 2 0 0 my6 (N 1 2 2 0 (U o4))
lemma my8 : M 2 3 2 0 0 2 1 1 2 0 0 := J 2 0 0 my5 my7
lemma my9 : M 2 3 4 0 2 4 1 1 2 0 0 := K 1 0 0 my8 (N 1 2 0 2 (V (U o15)))
lemma mya : M 4 3 4 0 2 4 3 1 0 0 0 := I 2 0 0 mdw my9
lemma myb : M 2 2 4 1 3 0 0 1 0 3 0 := I 3 0 1 mk8 (N 1 1 3 0 oc)
lemma myc : M 4 2 4 2 2 2 0 1 0 3 0 := I 2 1 1 myb (N 1 2 3 0 (U od))
lemma myd : M 4 5 4 2 4 2 3 1 0 0 0 := J 2 0 2 mya myc
lemma mye : M 4 1 4 0 0 4 2 1 0 0 4 := Q (by decide)
lemma myf : M 2 1 2 0 0 2 0 1 0 1 4 := Q (by decide)
lemma myg : M 2 2 2 1 0 1 0 1 0 1 4 := J 1 0 1 myf (N 1 0 2 4 (U o5))
lemma myh : M 2 2 4 1 2 1 0 1 0 1 4 := K 0 1 0 myg m87
lemma myi : M 2 4 4 1 8 1 0 1 0 1 4 := J 1 1 0 myh (N 1 0 3 4 (U oad))
lemma myj : M 4 4 4 2 7 2 1 1 0 1 4 := I 7 1 1 myi (N 1 2 1 4 oji)
lemma myk : M 4 5 4 2 7 2 3 1 0 0 4 := J 2 0 2 mye myj
lemma myl : M 4 5 8 4 11 4 1 1 0 0 0 := K 1 2 2 myd myk
lemma mym : M 2 2 1 0 0 0 2 1 4 0 1 := R (by decide)
lemma myn : M 2 2 2 0 0 0 2 1 4 0 0 := K 2 0 0 m7u mym
lemma myo : M 2 2 4 1 0 1 1 1 4 0 0 := K 1 0 1 myn (N 1 4 0 2 o6)
lemma myp : M 2 5 4 2 5 0 2 1 4 0 0 := J 0 1 1 myo (N 1 4 2 0 or)
lemma myq : M 3 2 1 0 0 0 3 1 6 0 1 := R (by decide)
lemma myr : M 3 2 2 0 0 0 3 1 6 0 0 := K 3 0 0 mnx myq
lemma mys : M 3 2 4 0 0 3 3 1 6 0 0 := K 3 0 0 myr (N 1 6 0 2 (U (V of)))
lemma myt : M 3 5 4 1 6 2 4 1 6 0 0 := J 2 0 1 mys (N 1 6 2 0 (U ojj))
lemma myu : M 5 5 4 3 4 2 6 1 4 0 0 := I 4 2 1 myp myt
lemma myv : M 5 5 8 8 7 4 1 1 4 0 0 := K 1 3 5 myu (N 1 4 0 4 (U (V (U ojn))))
lemma myw : M 9 5 8 12 3 8 2 1 0 0 0 := I 3 4 8 myl myv
lemma myx : M 1 2 2 0 0 0 0 1 0 5 0 := P (by decide)
lemma myy : M 2 2 2 0 0 0 2 1 0 5 0 := I 0 0 0 myx (N 1 1 5 0 o1)
lemma myz : M 2 2 4 0 0 2 2 1 0 5 0 := K 2 0 0 myy (N 1 0 5 2 o3)
lemma mz0 : M 4 2 4 0 0 2 6 1 0 5 0 := I 0 0 0 myz (N 1 2 5 0 ojo)
lemma mz1 : M 1 3 3 0 3 0 0 1 0 7 0 := P (by decide)
lemma mz2 : M 2 3 3 0 3 0 2 1 0 7 0 := I 3 0 0 mz1 (N 1 1 7 0 o1a)
lemma mz3 : M 2 3 4 0 5 0 2 1 0 7 0 := K 2 0 0 mz2 (N 1 0 7 3 (V (U o1k)))
lemma mz4 : M 4 3 4 2 3 0 3 1 0 7 0 := I 3 0 2 mz3 (N 1 2 7 0 ou)
lemma mz5 : M 4 5 4 2 3 0 9 1 0 5 0 := J 0 0 2 mz0 mz4
lemma mz6 : M 4 5 8 4 6 2 7 1 0 5 0 := K 7 2 2 mz5 (N 1 0 5 4 (V ojq))
lemma mz7 : M 9 5 8 8 2 12 14 1 0 5 0 := I 2 4 4 mz6 (N 1 4 5 0 ojs)
lemma mz8 : M 9 10 8 20 5 0 16 1 0 0 0 := J 0 12 8 myw mz7
lemma mz9 : M 4 1 4 0 0 4 2 1 0 0 8 := Q (by decide)
lemma mza : M 2 2 1 0 1 0 1 1 0 1 8 := R (by decide)
lemma mzb : M 2 2 1 0 0 1 1 1 0 1 9 := R (by decide)
lemma mzc : M 2 2 2 0 1 1 1 1 0 1 8 := K 1 0 0 mza mzb
lemma mzd : M 2 2 1 0 1 0 1 1 0 1 10 := R (by decide)
lemma mze : M 2 2 1 0 0 1 1 1 0 1 11 := R (by decide)
lemma mzf : M 2 2 2 0 1 1 1 1 0 1 10 := K 1 0 0 mzd mze
lemma mzg : M 2 2 4 0 2 2 1 1 0 1 8 := K 1 0 0 mzc mzf
lemma mzh : M 2 4 4 0 8 2 1 1 0 1 8 := J 2 0 0 mzg (N 1 0 3 8 (U oad))
lemma mzi : M 4 4 4 2 6 2 2 1 0 1 8 := I 6 0 2 mzh (N 1 2 1 8 o3w)
lemma mzj : M 4 5 4 2 6 2 4 1 0 0 8 := J 2 0 2 mz9 mzi
lemma mzk : M 4 1 4 0 0 4 2 1 0 0 12 := Q (by decide)
lemma mzl : M 2 2 1 0 1 0 1 1 0 1 12 := R (by decide)
lemma mzm : M 2 2 1 0 0 1 1 1 0 1 13 := R (by decide)
lemma mzn : M 2 2 2 0 1 1 1 1 0 1 12 := K 1 0 0 mzl mzm
lemma mzo : M 2 2 1 0 1 0 1 1 0 1 14 := R (by decide)
lemma mzp : M 2 2 1 0 0 1 1 1 0 1 15 := R (by decide)
lemma mzq : M 2 2 2 0 1 1 1 1 0 1 14 := K 1 0 0 mzo mzp
lemma mzr : M 2 2 4 0 2 2 1 1 0 1 12 := K 1 0 0 mzn mzq
lemma mzs : M 2 4 4 0 8 2 1 1 0 1 12 := J 2 0 0 mzr (N 1 0 3 12 (U oad))
lemma mzt : M 4 4 4 2 6 2 2 1 0 1 12 := I 6 0 2 mzs (N 1 2 1 12 o3w)
lemma mzu : M 4 5 4 2 6 2 4 1 0 0 12 := J 2 0 2 mzk mzt
lemma mzv : M 4 5 8 4 12 4 2 1 0 0 8 := K 2 2 2 mzj mzu
lemma mzw : M 9 5 8 8 8 8 9 1 0 0 8 := I 8 4 4 mzv (N 1 4 0 8 (U ojv))
lemma mzx : M 9 10 8 16 16 0 20 1 0 0 8 := J 0 8 8 mzw (N 1 0 5 8 (U (V ojy)))
lemma mzy : M 9 10 16 36 21 0 0 1 0 0 0 := K 0 20 16 mz8 mzx
lemma mzz : M 2 2 4 0 1 2 1 0 0 0 0 := K 1 0 0 mu (N 0 0 0 2 (V o9))
lemma m100 : M 2 5 4 0 4 2 4 0 0 0 0 := J 2 0 0 mzz (N 0 0 2 0 ogi)
lemma m101 : M 2 2 1 0 0 0 2 0 3 0 1 := R (by decide)
lemma m102 : M 2 2 2 0 0 0 2 0 3 0 0 := K 2 0 0 m22 m101
lemma m103 : M 2 2 4 2 0 0 0 0 3 0 0 := K 0 0 2 m102 (N 0 3 0 2 o5w)
lemma m104 : M 3 2 4 2 0 2 0 0 2 0 0 := I 0 0 2 mw m103
lemma m105 : M 3 5 4 3 1 1 4 0 2 0 0 := J 1 2 1 m104 (N 0 2 2 0 oct)
lemma m106 : M 5 5 4 3 1 3 8 0 0 0 0 := I 1 0 3 m100 m105
lemma m107 : M 5 5 8 5 7 5 6 0 0 0 0 := K 6 3 2 m106 (N 0 0 0 4 (U (V (U oju))))
lemma m108 : M 5 10 8 10 18 0 11 0 0 0 0 := J 0 5 5 m107 (N 0 0 5 0 (U ok4))
lemma m109 : M 5 10 16 21 36 0 0 0 0 0 0 := K 0 10 11 m108 (N 0 0 0 8 (V oka))
lemma leaf25 : Aug 10 14 16 59 0 0 0 := (U (combine (by decide) mzy m109))
lemma okb : Aug 3 4 5 2 6 3 2 := Z 2 0 2 (V (U o7c)) (V o5u)
lemma okc : Aug 3 4 5 1 11 3 1 := X 11 0 1 ofp ohe
lemma okd : Aug 4 5 5 1 7 1 11 := Z 11 0 1 (V (U ohd)) (V (U okc))
lemma oke : Aug 2 3 5 0 5 5 1 := Z 1 0 0 (V (U o15)) (V o3o)
lemma okf : Aug 3 5 6 0 15 3 5 := Z 5 0 0 (V (U oke)) (V o6o)
lemma okg : Aug 5 6 7 0 3 15 15 := Z 15 0 0 (V (U okf)) (V (U o2p))
lemma okh : Aug 3 3 5 1 2 5 3 := Z 3 1 0 (V (U o1y)) o5j
lemma oki : Aug 2 4 5 0 5 5 2 := Z 2 0 0 (V o3e) (V ogi)
lemma okj : Aug 2 4 5 2 7 2 0 := Z 0 1 1 (V (U oa)) (V or)
lemma okk : Aug 3 4 5 1 8 4 2 := Y 4 0 1 (U o3y) (U ofl)
lemma okl : Aug 4 5 5 3 6 2 6 := Z 6 2 1 (V (U okj)) (V (U okk))
lemma okm : Aug 5 5 7 4 4 12 5 := Z 5 1 3 (V (U ofe)) (V (U okl))
lemma okn : Aug 3 3 5 0 4 6 3 := Z 3 0 0 (V (U o1b)) (V o5j)
lemma oko : Aug 3 3 5 2 2 7 0 := Y 7 1 1 (U o89) (U odx)
lemma okp : Aug 3 5 6 2 13 3 2 := Z 2 0 2 (V (U okn)) (V (U oko))
lemma okq : Aug 3 4 5 1 5 5 3 := Z 3 0 1 (V (U o51)) (V (U o5t))
lemma okr : Aug 3 4 5 2 4 7 0 := Y 7 1 1 (U odx) (U odx)
lemma oks : Aug 4 5 6 3 12 3 3 := Z 3 1 2 (V (U okq)) (V (U okr))
lemma okt : Aug 5 6 7 5 6 5 10 := Z 10 2 3 (V (U okp)) (V (U oks))
lemma oku : Aug 2 2 6 1 3 5 0 := Y 5 0 1 (U o33) (U o36)
lemma okv : Aug 2 3 6 2 3 4 0 := Y 4 1 1 (U o36) oku
lemma okw : Aug 3 3 6 0 5 5 4 := Z 4 0 0 (U o5j) o5j
lemma okx : Aug 3 5 6 2 9 3 4 := Y 3 2 0 (U okv) okw
lemma oky : Aug 4 4 5 2 5 7 2 := Z 2 0 2 (V (U ofr)) (V (U om))
lemma okz : Aug 4 5 6 4 7 2 5 := Z 5 2 2 (V (U okj)) (V oky)
lemma ol0 : Aug 5 6 7 6 5 9 5 := Z 5 2 4 (V (U okx)) (V (U okz))
lemma ol1 : Aug 6 7 10 11 14 15 0 := Z 0 5 6 (V (U okt)) (V (U ol0))
lemma ol2 : Aug 2 4 5 0 7 4 2 := Y 4 0 0 o7x (U o2g)
lemma ol3 : Aug 4 5 5 1 12 2 6 := Z 6 0 1 (V (U ol2)) (V (U ody))
lemma ol4 : Aug 5 5 7 3 3 9 10 := Z 10 2 1 (V (U ofm)) (V (U ol3))
lemma ol5 : Aug 4 5 6 4 10 2 3 := Z 3 2 2 (V (U ok2)) (V (U ok2))
lemma ol6 : Aug 3 5 6 1 13 3 4 := Z 4 1 0 (V (U o41)) (V o6o)
lemma ol7 : Aug 5 6 7 5 5 7 9 := Z 9 1 4 (V (U ol6)) (V (U ol5))
lemma ol8 : Aug 2 2 5 0 3 7 0 := Z 0 0 0 (V o8) of
lemma ol9 : Aug 2 5 5 0 15 1 3 := Z 3 0 0 (V (U ol8)) (V o58)
lemma ola : Aug 3 5 5 0 15 1 5 := X 15 0 0 o80 ol9
lemma olb : Aug 3 5 7 0 20 2 5 := Z 5 0 0 (V (U oke)) ola
lemma olc : Aug 3 5 7 2 10 0 7 := Z 7 1 1 (V ofl) (V ody)
lemma old : Aug 3 7 10 2 30 12 0 := Z 0 0 2 (V olb) (V olc)
lemma ole : Aug 3 4 4 0 8 3 3 := Z 3 0 0 (V (U ogi)) (V (U o92))
lemma olf : Aug 3 4 8 0 20 3 3 := Z 3 0 0 ole ocu
lemma olg : Aug 4 4 8 0 0 20 6 := Z 6 0 0 (V ocd) (V ocd)
lemma olh : Aug 4 7 8 0 3 20 9 := Y 20 0 0 (U olf) olg
lemma oli : Aug 1 4 6 0 12 3 0 := matrix_leaf (by decide)
lemma olj : Aug 2 4 6 0 12 6 0 := X 12 0 0 oli oli
lemma olk : Aug 3 4 6 0 12 9 0 := X 12 0 0 oli olj
lemma oll : Aug 1 4 6 0 8 4 0 := matrix_leaf (by decide)
lemma olm : Aug 2 2 6 1 4 4 0 := Z 0 0 1 (V o9) (U od)
lemma oln : Aug 2 2 6 2 1 3 0 := Z 0 0 2 o15 ot
lemma olo : Aug 2 4 6 3 5 2 0 := Y 2 1 2 olm oln
lemma olp : Aug 3 4 6 3 5 6 0 := X 5 0 3 oll olo
lemma olq : Aug 3 6 8 3 17 0 6 := Z 6 0 3 (V olk) (V olp)
lemma olr : Aug 4 4 6 0 10 14 0 := Z 0 0 0 (V (U o9n)) (V (U o2e))
lemma ols : Aug 4 6 8 0 20 0 14 := Z 14 0 0 (V olr) (V olr)
lemma olt : Aug 6 7 8 3 0 17 20 := Y 17 3 0 (U olq) (U ols)
lemma olu : Aug 7 8 10 3 37 29 0 := Z 0 0 3 (V (U olh)) (V (U olt))
lemma olv : Aug 7 10 11 5 49 0 27 := Z 27 2 3 (V (U old)) (V olu)
lemma olw : Aug 2 5 5 0 10 1 5 := Z 5 0 0 (V o2n) (V oke)
lemma olx : Aug 3 5 5 0 10 1 8 := X 10 0 0 o84 olw
lemma oly : Aug 5 5 7 0 3 18 10 := Z 10 0 0 (V (U olx)) (V (U o9t))
lemma olz : Aug 2 3 6 2 0 4 1 := Y 4 1 1 (U o36) o37
lemma om0 : Aug 3 3 6 0 2 10 3 := Z 3 0 0 (V o8l) (V o5j)
lemma om1 : Aug 3 5 6 2 14 0 4 := Y 0 2 0 (U olz) (U om0)
lemma om2 : Aug 2 3 5 1 7 1 1 := Y 1 0 1 (U o6r) (U o40)
lemma om3 : Aug 3 4 5 1 4 7 2 := Y 7 0 1 (U o58) (U om2)
lemma om4 : Aug 4 5 6 2 14 4 3 := Z 3 1 1 (V (U om3)) (V (U om3))
lemma om5 : Aug 5 6 7 4 4 7 12 := Z 12 2 2 (V (U om1)) (V (U om4))
lemma om6 : Aug 3 5 6 2 8 0 7 := Z 7 1 1 (V ofl) (V ofl)
lemma om7 : Aug 4 5 6 2 8 4 7 := Z 7 1 1 (V (U okk)) (V (U okk))
lemma om8 : Aug 5 6 7 4 4 14 6 := Z 6 2 2 (V (U om6)) (V (U om7))
lemma om9 : Aug 6 7 10 8 21 18 0 := Z 0 4 4 (V (U om5)) (V (U om8))
lemma oma : Aug 3 5 5 0 10 3 6 := X 10 0 0 o84 ojz
lemma omb : Aug 1 5 6 0 12 0 3 := matrix_leaf (by decide)
lemma omc : Aug 2 5 6 0 12 0 6 := X 12 0 0 omb omb
lemma omd : Aug 2 2 6 0 4 5 1 := Z 1 0 0 (V o9) o4j
lemma ome : Aug 1 2 6 0 4 4 0 := matrix_leaf (by decide)
lemma omf : Aug 2 2 6 1 2 3 1 := Z 1 0 1 o15 o1g
lemma omg : Aug 2 3 6 1 6 3 1 := Y 3 0 1 (U ome) omf
lemma omh : Aug 2 5 6 1 11 3 2 := Y 3 0 1 (U omd) omg
lemma omi : Aug 3 5 6 1 11 3 5 := X 11 0 1 omb omh
lemma omj : Aug 5 5 6 1 3 11 11 := Y 11 0 1 (U omc) (U omi)
lemma omk : Aug 5 5 8 3 3 13 9 := Z 9 2 1 (V (U o2h)) omj
lemma oml : Aug 4 5 6 2 12 2 6 := Z 6 1 1 (V (U ojt)) (V (U ojt))
lemma omm : Aug 5 6 8 4 4 12 10 := Z 10 2 2 (V (U oml)) (V (U oml))
lemma omn : Aug 6 8 10 8 24 20 0 := Z 0 4 4 (V (U omm)) (V (U omm))
lemma omo : Aug 2 4 5 0 6 7 0 := Z 0 0 0 (V ojo) (V ox)
lemma omp : Aug 3 4 5 2 4 6 1 := Z 1 1 1 (V (U o68)) (V o3m)
lemma omq : Aug 4 5 5 2 13 1 4 := Z 4 0 2 (V (U omo)) (V (U omp))
lemma omr : Aug 5 5 7 2 2 9 13 := Z 13 0 2 (V (U ola)) (V (U omq))
lemma oms : Aug 1 3 3 1 2 0 1 := matrix_leaf (by decide)
lemma omt : Aug 2 3 3 1 2 1 2 := X 2 0 1 o1a (V oms)
lemma omu : Aug 3 3 4 1 2 5 2 := Z 2 0 1 (V (U o3r)) (U (V (U omt)))
lemma omv : Aug 3 4 5 2 8 3 1 := Z 1 1 1 (V (U o68)) (V (U omu))
lemma omw : Aug 4 5 5 2 8 1 8 := Z 8 0 2 (V (U o2b)) (V (U omv))
lemma omx : Aug 5 5 7 2 2 16 8 := Z 8 0 2 (V (U olx)) (V (U omw))
lemma omy : Aug 5 7 10 4 25 21 0 := Z 0 2 2 (V (U omr)) (V (U omx))
lemma omz : Aug 7 10 11 12 39 0 17 := Z 17 4 8 (V (U omy)) (V (U om9))
lemma on0 : Aug 2 5 5 2 10 1 1 := Z 1 2 0 (V (U o1h)) (V o58)
lemma on1 : Aug 5 5 8 3 4 12 9 := Z 9 2 1 (V (U on0)) omj
lemma on2 : Aug 5 5 8 4 3 13 7 := Z 7 2 2 (V (U o6v)) (V (U oju))
lemma on3 : Aug 5 8 10 7 25 16 0 := Z 0 3 4 (V (U on1)) (V (U on2))
lemma on4 : Aug 8 10 11 15 36 0 17 := Z 17 7 8 (V (U on3)) (V (U omn))
lemma on5 : Aug 10 11 15 27 0 34 24 := Z 24 12 15 (V (U omz)) (V (U on4))
lemma on6 : Aug 3 4 5 1 10 5 0 := Z 0 1 0 (V (U o11)) (V (U o4f))
lemma on7 : Aug 2 3 3 1 0 2 2 := Y 2 0 1 (U og) oi
lemma on8 : Aug 3 3 5 1 5 7 0 := Z 0 1 0 (V (U on7)) (V (U o3p))
lemma on9 : Aug 3 5 7 2 9 2 6 := Z 6 1 1 (V on8) (V om3)
lemma ona : Aug 2 3 4 1 3 0 3 := Z 3 0 1 (V o1l) (V o3k)
lemma onb : Aug 3 4 5 2 5 4 2 := Z 2 1 1 (V (U ona)) (V (U o5t))
lemma onc : Aug 3 5 7 2 14 2 4 := Z 4 0 2 (V (U odu)) (V onb)
lemma ond : Aug 3 7 10 4 23 10 0 := Z 0 2 2 (V on9) (V onc)
lemma one : Aug 3 5 8 2 14 2 5 := Z 5 1 1 (V ojt) (V ojt)
lemma onf : Aug 3 8 10 4 28 10 0 := Z 0 2 2 (V one) (V one)
lemma ong : Aug 3 10 15 8 51 0 6 := Z 6 4 4 (V ond) (V onf)
lemma m10a : M 2 3 1 0 0 0 2 1 0 0 0 := R (by decide)
lemma m10b : M 2 1 2 0 0 0 1 1 0 0 1 := Q (by decide)
lemma m10c : M 1 2 2 0 1 0 0 1 0 1 1 := P (by decide)
lemma m10d : M 1 2 2 0 1 0 1 1 1 1 1 := P (by decide)
lemma m10e : M 2 2 2 0 1 0 1 1 0 1 1 := I 1 0 0 m10c m10d
lemma m10f : M 2 3 2 0 1 0 2 1 0 0 1 := J 0 0 0 m10b m10e
lemma m10g : M 2 3 3 0 1 0 2 1 0 0 0 := K 2 0 0 m10a m10f
lemma m10h : M 2 2 1 0 0 0 2 1 0 3 1 := R (by decide)
lemma m10i : M 2 2 2 0 1 0 2 1 0 3 1 := K 2 0 0 m10h (N 1 0 3 2 (U (V (U o4))))
lemma m10j : M 2 2 3 0 1 0 2 1 0 3 0 := K 2 0 0 mtt m10i
lemma m10k : M 2 5 3 0 2 0 4 1 0 0 0 := J 0 0 0 m10g m10j
lemma m10l : M 1 4 2 0 2 0 2 1 2 0 0 := P (by decide)
lemma m10m : M 2 1 2 0 0 2 0 1 3 0 0 := Q (by decide)
lemma m10n : M 2 1 2 0 0 2 0 1 3 1 0 := Q (by decide)
lemma m10o : M 2 2 2 0 0 2 0 1 3 0 0 := J 2 0 0 m10m m10n
lemma m10p : M 2 4 2 1 1 1 0 1 3 0 0 := J 1 0 1 m10o (N 1 3 2 0 (V (U o6)))
lemma m10q : M 3 4 2 1 1 1 2 1 2 0 0 := I 1 0 1 m10l m10p
lemma m10r : M 3 5 2 1 1 1 4 1 2 0 0 := J 1 1 0 m10q (N 1 2 4 0 (U (V o1k)))
lemma m10s : M 3 5 3 1 1 3 4 1 2 0 0 := K 4 1 0 m10r (N 1 2 0 2 (V (U o3y)))
lemma m10t : M 5 5 3 1 1 3 8 1 0 0 0 := I 1 0 1 m10k m10s
lemma m10u : M 3 2 2 0 0 0 4 1 0 0 3 := I 0 0 0 mb5 (N 1 1 0 3 o8)
lemma m10v : M 3 5 2 0 6 0 4 1 0 0 3 := J 0 0 0 m10u (N 1 0 2 3 (U (V (U ocw))))
lemma m10w : M 3 1 2 0 0 2 1 1 0 0 5 := Q (by decide)
lemma m10x : M 3 2 2 1 1 1 0 1 0 1 5 := I 1 0 1 m5p (N 1 1 1 5 (V (U o6)))
lemma m10y : M 3 4 2 2 2 0 1 1 0 1 5 := J 0 1 1 m10x (N 1 0 3 5 (U (V o1g)))
lemma m10z : M 3 5 2 2 2 0 2 1 0 0 5 := J 0 0 2 m10w m10y
lemma m110 : M 3 5 4 2 8 0 2 1 0 0 3 := K 2 0 2 m10v m10z
lemma m111 : M 5 5 4 2 8 0 7 1 0 0 3 := I 8 2 0 m110 (N 1 3 0 3 (V o2b))
lemma m112 : M 5 5 7 3 9 3 6 1 0 0 0 := K 6 1 2 m10t m111
lemma m113 : M 1 5 3 0 5 0 0 1 0 5 0 := P (by decide)
lemma m114 : M 5 5 3 2 3 2 6 1 0 5 0 := I 3 0 2 m113 (N 1 1 5 0 (V (U okb)))
lemma m115 : M 5 5 7 3 14 3 5 1 0 5 0 := K 5 2 1 m114 (N 1 0 5 3 (U (V (U okd))))
lemma m116 : M 5 10 7 6 23 0 11 1 0 0 0 := J 0 3 3 m112 m115
lemma m117 : M 1 5 3 0 4 0 3 1 5 0 0 := P (by decide)
lemma m118 : M 2 1 3 0 1 2 0 1 6 0 0 := Q (by decide)
lemma m119 : M 1 2 2 1 0 0 0 1 6 1 1 := P (by decide)
lemma m11a : M 1 2 2 0 1 0 1 1 7 1 1 := P (by decide)
lemma m11b : M 2 2 2 1 0 0 1 1 6 1 1 := I 0 1 0 m119 m11a
lemma m11c : M 2 2 3 1 0 1 1 1 6 1 0 := K 1 0 1 (N 1 6 1 0 (V (U o4))) m11b
lemma m11d : M 2 4 3 2 1 0 2 1 6 1 0 := J 0 1 1 m11c (N 1 6 3 0 o1g)
lemma m11e : M 2 5 3 2 2 0 2 1 6 0 0 := J 0 0 2 m118 m11d
lemma m11f : M 3 5 3 2 2 0 5 1 5 0 0 := I 2 0 2 m117 m11e
lemma m11g : M 3 2 1 0 0 0 3 1 8 0 0 := R (by decide)
lemma m11h : M 3 2 1 0 0 0 3 1 8 0 1 := R (by decide)
lemma m11i : M 3 2 2 1 0 0 2 1 8 0 1 := K 2 0 1 m11h (N 1 8 0 2 (U (V (U oh))))
lemma m11j : M 3 2 3 1 0 0 2 1 8 0 0 := K 2 0 1 m11g m11i
lemma m11k : M 3 5 3 1 3 0 7 1 8 0 0 := J 0 1 0 m11j (N 1 8 2 0 (U o3p))
lemma m11l : M 6 5 3 3 1 0 12 1 5 0 0 := I 1 2 1 m11f m11k
lemma m11m : M 6 5 7 3 11 0 12 1 5 0 0 := K 12 3 0 m11l (N 1 5 0 3 (U (V (U o2p))))
lemma m11n : M 6 10 7 3 26 0 27 1 5 0 0 := J 0 3 0 m11m (N 1 5 5 0 (U okg))
lemma m11o : M 11 10 7 9 20 0 38 1 0 0 0 := I 20 6 3 m116 m11n
lemma m11p : M 5 2 3 0 0 3 6 1 0 0 7 := I 0 0 0 mry (N 1 2 0 7 (U o3r))
lemma m11q : M 5 5 3 1 3 2 11 1 0 0 7 := J 2 0 1 m11p (N 1 0 2 7 (U (V okh)))
lemma m11r : M 3 3 1 0 1 0 4 1 0 0 10 := R (by decide)
lemma m11s : M 3 3 1 0 0 1 4 1 0 0 11 := R (by decide)
lemma m11t : M 3 3 2 0 1 1 4 1 0 0 10 := K 4 0 0 m11r m11s
lemma m11u : M 1 3 2 0 0 0 1 1 0 0 12 := P (by decide)
lemma m11v : M 3 3 2 0 0 2 4 1 0 0 12 := I 0 0 0 m11u (N 1 1 0 12 (V o10))
lemma m11w : M 3 3 4 0 1 3 4 1 0 0 10 := K 4 0 0 m11t m11v
lemma m11x : M 3 5 4 3 2 0 4 1 0 0 10 := J 0 0 3 m11w (N 1 0 3 10 (U o93))
lemma m11y : M 5 5 4 3 2 2 9 1 0 0 10 := I 2 3 0 m11x (N 1 3 0 10 (V oki))
lemma m11z : M 5 5 7 4 5 4 8 1 0 0 7 := K 8 1 3 m11q m11y
lemma m120 : M 5 10 7 8 17 0 13 1 0 0 7 := J 0 4 4 m11z (N 1 0 5 7 (U okm))
lemma m121 : M 11 10 7 19 6 0 28 1 0 0 7 := I 6 8 11 m120 (N 1 5 0 7 (V ol1))
lemma m122 : M 11 10 14 28 26 0 19 1 0 0 0 := K 19 9 19 m11o m121
lemma m123 : M 2 1 3 0 1 2 0 1 11 0 0 := Q (by decide)
lemma m124 : M 1 2 2 1 0 0 0 1 11 1 1 := P (by decide)
lemma m125 : M 1 2 2 0 1 0 1 1 12 1 1 := P (by decide)
lemma m126 : M 2 2 2 1 0 0 1 1 11 1 1 := I 0 1 0 m124 m125
lemma m127 : M 2 2 3 1 0 1 1 1 11 1 0 := K 1 0 1 (N 1 11 1 0 (V (U o4))) m126
lemma m128 : M 2 4 3 1 1 1 3 1 11 1 0 := J 1 1 0 m127 (N 1 11 3 0 o15)
lemma m129 : M 2 5 3 1 2 1 3 1 11 0 0 := J 1 0 1 m123 m128
lemma m12a : M 3 2 1 0 0 0 3 1 13 0 0 := R (by decide)
lemma m12b : M 3 2 1 0 0 0 3 1 13 0 1 := R (by decide)
lemma m12c : M 3 2 2 1 0 0 2 1 13 0 1 := K 2 0 1 m12b (N 1 13 0 2 (U (V (U oh))))
lemma m12d : M 3 2 3 1 0 0 2 1 13 0 0 := K 2 0 1 m12a m12c
lemma m12e : M 3 5 3 1 2 0 8 1 13 0 0 := J 0 1 0 m12d (N 1 13 2 0 (U o7k))
lemma m12f : M 5 5 3 2 1 1 11 1 11 0 0 := I 1 1 1 m129 m12e
lemma m12g : M 5 5 7 3 7 3 10 1 11 0 0 := K 10 2 1 m12f (N 1 11 0 3 (U (V (U ol3))))
lemma m12h : M 5 10 7 6 16 0 20 1 11 0 0 := J 0 3 3 m12g (N 1 11 5 0 (U ol4))
lemma m12i : M 3 2 1 0 0 0 3 1 16 0 0 := R (by decide)
lemma m12j : M 3 2 1 0 0 0 3 1 16 0 1 := R (by decide)
lemma m12k : M 3 2 2 1 0 0 2 1 16 0 1 := K 2 0 1 m12j (N 1 16 0 2 (U (V (U oh))))
lemma m12l : M 3 2 3 1 0 0 2 1 16 0 0 := K 2 0 1 m12i m12k
lemma m12m : M 3 5 3 1 2 0 8 1 16 0 0 := J 0 1 0 m12l (N 1 16 2 0 (U o7k))
lemma m12n : M 1 2 3 0 2 1 0 1 19 0 0 := P (by decide)
lemma m12o : M 2 2 1 0 1 0 0 1 20 0 0 := R (by decide)
lemma m12p : M 1 2 2 0 1 1 0 1 20 0 1 := P (by decide)
lemma m12q : M 1 2 2 0 1 1 0 1 21 0 1 := P (by decide)
lemma m12r : M 2 2 2 0 1 2 0 1 20 0 1 := I 1 0 0 m12p m12q
lemma m12s : M 2 2 3 0 2 2 0 1 20 0 0 := K 0 0 0 m12o m12r
lemma m12t : M 3 2 3 0 2 3 0 1 19 0 0 := I 2 0 0 m12n m12s
lemma m12u : M 3 5 3 0 3 3 5 1 19 0 0 := J 3 0 0 m12t (N 1 19 2 0 o3p)
lemma m12v : M 6 5 3 1 2 3 13 1 16 0 0 := I 2 1 0 m12m m12u
lemma m12w : M 6 5 7 5 5 5 9 1 16 0 0 := K 9 1 4 m12v (N 1 16 0 3 (U (V (U ol5))))
lemma m12x : M 6 10 7 10 12 0 18 1 16 0 0 := J 0 5 5 m12w (N 1 16 5 0 (U ol7))
lemma m12y : M 11 10 7 16 6 0 38 1 11 0 0 := I 6 6 10 m12h m12x
lemma m12z : M 11 10 14 21 33 0 33 1 11 0 0 := K 33 16 5 m12y (N 1 11 0 7 (U (V (U olv))))
lemma m130 : M 22 10 14 49 5 0 52 1 0 0 0 := I 5 28 21 m122 m12z
lemma m131 : M 2 2 1 0 0 0 2 1 0 0 14 := R (by decide)
lemma m132 : M 2 2 3 0 0 0 2 1 0 0 14 := K 2 0 0 m131 msb
lemma m133 : M 2 5 3 0 5 0 5 1 0 0 14 := J 0 0 0 m132 (N 1 0 2 14 ofi)
lemma m134 : M 5 5 3 1 4 0 13 1 0 0 14 := I 4 0 1 m133 (N 1 2 0 14 (V ofl))
lemma m135 : M 2 2 2 0 0 0 2 1 0 0 17 := I 0 0 0 mlu (N 1 1 0 17 o1)
lemma m136 : M 1 2 2 0 0 0 0 1 0 0 19 := P (by decide)
lemma m137 : M 2 2 2 0 0 0 2 1 0 0 19 := I 0 0 0 m136 (N 1 1 0 19 o1)
lemma m138 : M 2 2 4 0 0 0 2 1 0 0 17 := K 2 0 0 m135 m137
lemma m139 : M 2 5 4 0 6 0 5 1 0 0 17 := J 0 0 0 m138 (N 1 0 2 17 ox)
lemma m13a : M 5 5 4 2 4 0 12 1 0 0 17 := I 4 0 2 m139 (N 1 2 0 17 (V okr))
lemma m13b : M 5 5 7 3 8 0 11 1 0 0 14 := K 11 1 2 m134 m13a
lemma m13c : M 5 10 7 3 26 0 21 1 0 0 14 := J 0 3 0 m13b (N 1 0 5 14 (U oly))
lemma m13d : M 11 10 7 11 18 0 39 1 0 0 14 := I 18 3 8 m13c (N 1 5 0 14 (V om9))
lemma m13e : M 2 2 1 0 0 0 2 1 0 0 21 := R (by decide)
lemma m13f : M 1 2 2 0 0 0 0 1 0 0 22 := P (by decide)
lemma m13g : M 2 2 2 0 0 0 2 1 0 0 22 := I 0 0 0 m13f (N 1 1 0 22 o1)
lemma m13h : M 2 2 3 0 0 0 2 1 0 0 21 := K 2 0 0 m13e m13g
lemma m13i : M 2 5 3 0 6 0 4 1 0 0 21 := J 0 0 0 m13h (N 1 0 2 21 o75)
lemma m13j : M 5 5 3 3 3 0 7 1 0 0 21 := I 3 0 3 m13i (N 1 2 0 21 (V og5))
lemma m13k : M 2 2 1 0 0 0 2 1 0 0 26 := R (by decide)
lemma m13l : M 1 2 2 0 0 0 0 1 0 0 27 := P (by decide)
lemma m13m : M 2 2 2 0 0 0 2 1 0 0 27 := I 0 0 0 m13l (N 1 1 0 27 o1)
lemma m13n : M 2 2 3 0 0 0 2 1 0 0 26 := K 2 0 0 m13k m13m
lemma m13o : M 2 2 5 0 0 0 2 1 0 0 24 := K 2 0 0 mma m13n
lemma m13p : M 2 5 5 0 10 0 4 1 0 0 24 := J 0 0 0 m13o (N 1 0 2 24 o8k)
lemma m13q : M 5 5 5 0 10 3 10 1 0 0 24 := I 10 0 0 m13p (N 1 2 0 24 oma)
lemma m13r : M 5 5 8 3 13 3 7 1 0 0 21 := K 7 3 0 m13j m13q
lemma m13s : M 5 10 8 6 26 0 16 1 0 0 21 := J 0 3 3 m13r (N 1 0 5 21 (U omk))
lemma m13t : M 11 10 8 14 18 0 36 1 0 0 21 := I 18 6 8 m13s (N 1 5 0 21 (V omn))
lemma m13u : M 11 10 15 25 36 0 25 1 0 0 14 := K 25 11 14 m13d m13t
lemma m13v : M 22 10 15 52 9 0 49 1 0 0 14 := I 9 25 27 m13u (N 1 11 0 14 (U on5))
lemma m13w : M 22 10 29 101 14 0 0 1 0 0 0 := K 0 49 52 m130 m13v
lemma m13x : M 3 5 3 1 1 2 5 0 0 0 0 := J 2 1 0 mmq (N 0 0 3 0 (U o3r))
lemma m13y : M 3 5 7 2 11 2 4 0 0 0 0 := K 4 1 1 m13x (N 0 0 0 3 (V on6))
lemma m13z : M 3 10 7 4 20 0 10 0 0 0 0 := J 0 2 2 m13y (N 0 0 5 0 on9)
lemma m140 : M 3 10 14 6 50 0 8 0 0 0 0 := K 8 4 2 m13z (N 0 0 0 7 (V old))
lemma m141 : M 3 10 29 14 101 0 0 0 0 0 0 := K 0 6 8 m140 (N 0 0 0 14 ong)
lemma leaf30 : Aug 10 25 29 117 0 0 0 := (U (combine (by decide) m13w m141))
lemma onh : Aug 4 4 6 1 9 12 0 := Z 0 1 0 (V (U o4i)) (V (U obc))
lemma oni : Aug 4 4 6 2 8 10 0 := Z 0 0 2 (V (U o52)) (V (U o53))
lemma onj : Aug 4 6 8 3 22 0 7 := Z 7 1 2 (V (U onh)) (V (U oni))
lemma onk : Aug 4 4 6 0 8 16 0 := Z 0 0 0 (V (U o9n)) (V (U o9n))
lemma onl : Aug 4 4 6 4 4 5 2 := Z 2 0 4 (V (U oa8)) (U (V ohx))
lemma onm : Aug 4 6 8 4 21 2 4 := Z 4 0 4 (V (U onk)) (V (U onl))
lemma onn : Aug 6 8 8 7 2 11 18 := Z 18 3 4 (V (U onj)) (V (U onm))
lemma ono : Aug 2 3 5 2 0 3 1 := Y 3 1 1 (U o1n) o1o
lemma onp : Aug 3 5 9 0 25 3 5 := Z 5 0 0 (V o6o) ola
lemma onq : Aug 4 4 8 0 0 16 8 := Z 8 0 0 o9f o9f
lemma onr : Aug 4 4 5 0 2 8 8 := Z 8 0 0 (V (U o4a)) (V (U obd))
lemma ons : Aug 4 4 5 2 1 6 6 := Z 6 0 2 (V (U o4a)) (V (U o7d))
lemma ont : Aug 4 5 8 2 3 14 6 := Z 6 0 2 (V onr) (V ons)
lemma onu : Aug 4 8 9 2 3 14 14 := Z 14 0 2 (V onq) (V ont)
lemma onv : Aug 4 4 6 0 12 12 0 := Z 0 0 0 (V (U o9n)) (U (V (U o9n)))
lemma onw : Aug 4 6 8 0 24 0 12 := Z 12 0 0 (V onv) (V onv)
lemma onx : Aug 2 4 5 0 2 4 4 := Z 4 0 0 (V o2a) (V o2z)
lemma ony : Aug 4 5 6 0 12 12 2 := Z 2 0 0 (V (U onx)) (V (U onr))
lemma onz : Aug 4 5 6 3 9 9 0 := Z 0 1 2 (V (U o69)) (V (U ons))
lemma oo0 : Aug 5 6 8 3 21 2 9 := Z 9 0 3 (V (U ony)) (V (U onz))
lemma oo1 : Aug 6 8 9 3 2 21 21 := Z 21 0 3 (V (U onw)) (V (U oo0))
lemma oo2 : Aug 8 9 10 5 35 35 0 := Z 0 2 3 (V (U onu)) (V (U oo1))
lemma oo3 : Aug 5 5 5 0 3 10 12 := Y 10 0 0 (U o85) (U oma)
lemma oo4 : Aug 4 4 6 1 3 9 6 := Z 6 1 0 (V (U o4v)) ob8
lemma oo5 : Aug 2 4 6 1 8 4 1 := Y 4 0 1 omd olm
lemma oo6 : Aug 4 4 6 1 8 13 0 := Z 0 1 0 (V (U o4i)) (V (U ocy))
lemma oo7 : Aug 4 6 6 2 17 1 7 := Z 7 1 1 (V (U oo5)) (V (U oo6))
lemma oo8 : Aug 3 4 6 0 8 12 0 := Z 0 0 0 (V (U o79)) (V (U o79))
lemma oo9 : Aug 2 4 6 2 6 1 2 := Y 1 1 1 (U omf) (U omf)
lemma ooa : Aug 3 4 6 2 6 5 2 := X 6 0 2 oll oo9
lemma oob : Aug 4 6 6 2 17 2 6 := Z 6 0 2 (V (U oo8)) (V (U ooa))
lemma ooc : Aug 6 6 8 4 3 13 15 := Z 15 2 2 (V (U oo7)) (V (U oob))
lemma ood : Aug 1 3 3 0 4 1 1 := matrix_leaf (by decide)
lemma ooe : Aug 3 3 3 1 2 2 3 := Z 3 0 1 (V (U ood)) (V (U o5n))
lemma oof : Aug 3 3 5 1 4 5 2 := Z 2 0 1 (V (U o1b)) (V ooe)
lemma oog : Aug 3 5 5 1 10 2 5 := Z 5 0 1 (V (U o1e)) (V oof)
lemma ooh : Aug 5 5 5 2 3 8 9 := Z 9 1 1 (V (U o70)) (V (U oog))
lemma ooi : Aug 5 5 9 4 5 14 7 := Z 7 2 2 (V (U oju)) ooh
lemma ooj : Aug 5 5 5 5 2 5 5 := Z 5 0 5 (V (U o84)) (V (U ok3))
lemma ook : Aug 5 5 9 5 4 15 5 := Z 5 0 5 (V (U o9t)) ooj
lemma ool : Aug 5 9 10 9 29 12 0 := Z 0 4 5 (V (U ooi)) (V (U ook))
lemma oom : Aug 3 5 5 0 10 0 9 := X 10 0 0 o84 o85
lemma oon : Aug 5 5 6 0 3 15 10 := Z 10 0 0 (V (U oom)) (V (U oma))
lemma ooo : Aug 5 6 9 0 3 20 15 := Z 15 0 0 (V (U o2p)) (V oon)
lemma oop : Aug 3 5 6 1 16 0 5 := Z 5 0 1 (V (U odu)) (V (U on8))
lemma ooq : Aug 5 6 6 2 0 10 15 := Z 15 1 1 (V (U oop)) (V (U oop))
lemma oor : Aug 5 6 9 3 0 15 14 := Z 14 1 2 (V (U oop)) ooq
lemma oos : Aug 6 9 10 3 35 29 0 := Z 0 0 3 (V (U ooo)) (V (U oor))
lemma oot : Aug 9 10 11 12 41 0 26 := Z 26 9 3 (V (U ool)) (V (U oos))
lemma oou : Aug 4 5 5 1 12 1 7 := Z 7 0 1 (V (U o1v)) (V (U ojt))
lemma oov : Aug 5 5 8 2 3 13 11 := Z 11 1 1 (V (U oou)) (V (U ol3))
lemma oow : Aug 1 4 5 0 0 0 4 := matrix_leaf (by decide)
lemma oox : Aug 1 4 5 0 0 5 0 := matrix_leaf (by decide)
lemma ooy : Aug 2 4 5 0 0 5 4 := X 0 0 0 oow oox
lemma ooz : Aug 2 5 8 0 5 6 5 := Z 5 0 0 (V ooy) (V oki)
lemma op0 : Aug 3 5 8 3 2 8 4 := Z 4 1 2 (V o6u) (V o31)
lemma op1 : Aug 5 5 8 3 2 14 9 := X 2 0 3 ooz op0
lemma op2 : Aug 5 8 10 5 27 20 0 := Z 0 2 3 (V (U oov)) (V (U op1))
lemma op3 : Aug 2 4 5 0 4 3 4 := Y 3 0 0 o6s o6s
lemma op4 : Aug 4 5 10 4 18 4 4 := Z 4 2 2 oju oju
lemma op5 : Aug 3 4 5 0 6 8 2 := Y 8 0 0 (U o58) (U o58)
lemma op6 : Aug 4 5 6 2 15 2 4 := Z 4 0 2 (V (U op5)) (V (U okr))
lemma op7 : Aug 4 6 10 4 27 10 0 := Z 0 2 2 (V oml) (V op6)
lemma op8 : Aug 3 3 6 0 9 9 0 := X 9 0 0 odk odl
lemma op9 : Aug 3 6 6 0 18 0 9 := Z 9 0 0 (V op8) (V op8)
lemma opa : Aug 2 3 6 1 6 5 0 := Y 5 0 1 (U o33) oku
lemma opb : Aug 3 4 6 2 10 5 0 := Z 0 0 2 (V (U o6n)) (V (U o30))
lemma opc : Aug 3 6 6 3 15 0 4 := Z 4 1 2 (V (U opa)) (V opb)
lemma opd : Aug 6 6 6 3 0 13 15 := Z 15 0 3 (V (U op9)) (V (U opc))
lemma ope : Aug 6 6 10 3 22 28 0 := Z 0 0 3 (V (U oe7)) (V (U opd))
lemma opf : Aug 6 10 10 7 32 0 24 := Z 24 4 3 (V (U op7)) (V ope)
lemma opg : Aug 2 2 6 0 1 5 2 := Z 2 0 0 o10 o15
lemma oph : Aug 2 2 6 1 1 4 1 := Z 1 0 1 o15 oi
lemma opi : Aug 2 4 6 1 2 4 3 := Y 4 0 1 opg oph
lemma opj : Aug 4 6 6 2 14 1 9 := Y 1 1 1 (U opi) (U ob9)
lemma opk : Aug 3 4 6 1 9 7 1 := Z 1 0 1 (V (U o2z)) (V obv)
lemma opl : Aug 4 6 6 2 14 2 8 := Z 8 1 1 (V (U opk)) (V (U opk))
lemma opm : Aug 6 6 8 4 3 17 12 := Z 12 2 2 (V (U opj)) (V (U opl))
lemma opn : Aug 6 8 10 7 25 22 0 := Z 0 3 4 (V (U oda)) (V (U opm))
lemma opo : Aug 8 10 12 14 44 0 18 := Z 18 7 7 (V (U opn)) (V (U opn))
lemma opp : Aug 4 5 6 3 9 3 5 := Z 5 1 2 (V (U ojt)) (V (U okb))
lemma opq : Aug 4 6 10 6 21 8 0 := Z 0 3 3 (V opp) (V oks)
lemma opr : Aug 2 5 6 1 13 1 3 := Z 3 0 1 (V odw) (V o41)
lemma ops : Aug 5 6 6 3 3 9 11 := Z 11 1 2 (V (U opr)) (V (U oml))
lemma opt : Aug 2 3 6 0 3 10 0 := X 3 0 0 obn obn
lemma opu : Aug 3 5 6 0 13 3 6 := Y 3 0 0 (U opt) obo
lemma opv : Aug 2 3 6 0 3 4 3 := Z 3 0 0 o24 o3o
lemma opw : Aug 3 3 6 3 0 6 1 := Z 1 1 2 (V (U o1y)) o30
lemma opx : Aug 3 5 6 3 10 0 4 := Y 0 0 3 (U opv) (U opw)
lemma opy : Aug 5 6 6 3 3 10 10 := Z 10 0 3 (V (U opu)) (V (U opx))
lemma opz : Aug 6 6 10 6 19 21 0 := Z 0 3 3 (V (U ops)) (V (U opy))
lemma oq0 : Aug 6 10 10 12 27 0 15 := Z 15 6 6 (V (U opq)) (V opz)
lemma oq1 : Aug 10 10 12 19 0 39 20 := Z 20 7 12 (V (U opf)) (V (U oq0))
lemma oq2 : Aug 10 12 18 33 0 38 25 := Z 25 14 19 (V (U opo)) (V oq1)
lemma oq3 : Aug 4 5 7 3 11 1 7 := Z 7 2 1 (V (U o1j)) (V oha)
lemma oq4 : Aug 4 5 7 1 19 3 5 := Z 5 0 1 (V (U op5)) (V (U ohf))
lemma oq5 : Aug 4 4 5 1 6 10 1 := Z 1 0 1 (V (U o52)) (V (U o4g))
lemma oq6 : Aug 4 5 7 2 18 1 5 := Z 5 1 1 (V (U ody)) (V (U oq5))
lemma oq7 : Aug 5 7 8 3 4 10 17 := Z 17 1 2 (V (U oq4)) (V (U oq6))
lemma oq8 : Aug 2 5 5 2 5 1 3 := Z 3 0 2 (V o2n) (V ono)
lemma oq9 : Aug 2 5 5 0 15 2 2 := Z 2 0 0 (V (U oax)) (V o6t)
lemma oqa : Aug 3 5 5 0 15 2 4 := X 15 0 0 o80 oq9
lemma oqb : Aug 5 5 5 0 3 7 15 := Z 15 0 0 (V (U ol9)) (V (U oqa))
lemma oqc : Aug 5 5 7 2 4 18 5 := Z 5 2 0 (V (U oq8)) (V oqb)
lemma oqd : Aug 5 7 9 4 5 10 16 := Z 16 2 2 (V (U oq6)) (V oqc)
lemma oqe : Aug 5 5 7 2 3 12 10 := Z 10 2 0 (V (U o2h)) oo3
lemma oqf : Aug 5 7 9 5 4 17 9 := Z 9 3 2 (V (U oq3)) (V oqe)
lemma oqg : Aug 7 9 10 9 27 25 0 := Z 0 4 5 (V (U oqd)) (V (U oqf))
lemma oqh : Aug 7 10 18 18 54 0 16 := Z 16 9 9 (V oqg) (V oqg)
lemma m142 : M 1 3 2 0 0 0 0 1 0 0 0 := P (by decide)
lemma m143 : M 2 3 2 0 0 0 4 1 1 0 0 := J 0 0 0 m14 (N 1 1 2 0 (U o1))
lemma m144 : M 3 3 2 0 0 0 4 1 0 0 0 := I 0 0 0 m142 m143
lemma m145 : M 3 3 1 0 1 0 4 1 0 0 2 := R (by decide)
lemma m146 : M 3 3 1 0 0 1 4 1 0 0 3 := R (by decide)
lemma m147 : M 3 3 2 0 1 1 4 1 0 0 2 := K 4 0 0 m145 m146
lemma m148 : M 3 3 4 0 1 1 4 1 0 0 0 := K 4 0 0 m144 m147
lemma m149 : M 3 2 4 1 3 0 1 1 0 3 0 := I 3 0 1 mk8 (N 1 1 3 0 (U o4h))
lemma m14a : M 3 5 4 1 4 0 5 1 0 0 0 := J 0 0 1 m148 m149
lemma m14b : M 3 3 1 0 1 0 4 1 0 0 4 := R (by decide)
lemma m14c : M 3 3 1 0 0 1 4 1 0 0 5 := R (by decide)
lemma m14d : M 3 3 2 0 1 1 4 1 0 0 4 := K 4 0 0 m14b m14c
lemma m14e : M 1 3 2 0 0 0 1 1 0 0 6 := P (by decide)
lemma m14f : M 3 3 2 0 0 2 4 1 0 0 6 := I 0 0 0 m14e (N 1 1 0 6 (V o10))
lemma m14g : M 3 3 4 0 1 3 4 1 0 0 4 := K 4 0 0 m14d m14f
lemma m14h : M 3 5 4 1 4 2 5 1 0 0 4 := J 2 0 1 m14g (N 1 0 3 4 (U o68))
lemma m14i : M 3 5 8 2 8 2 4 1 0 0 0 := K 4 1 1 m14a m14h
lemma m14j : M 3 2 4 1 3 0 1 1 0 5 0 := I 3 0 1 mea (N 1 1 5 0 (U o4h))
lemma m14k : M 3 3 1 0 0 1 3 1 0 7 0 := R (by decide)
lemma m14l : M 1 3 2 0 3 0 0 1 0 7 1 := P (by decide)
lemma m14m : M 3 3 2 0 3 0 3 1 0 7 1 := I 3 0 0 m14l (N 1 1 7 1 (V of))
lemma m14n : M 3 3 3 0 5 0 3 1 0 7 1 := K 3 0 0 m14m (N 1 0 7 3 (U (V (U o1a))))
lemma m14o : M 3 3 4 0 5 1 3 1 0 7 0 := K 3 0 0 m14k m14n
lemma m14p : M 3 5 4 1 8 0 4 1 0 5 0 := J 0 1 0 m14j m14o
lemma m14q : M 3 5 8 2 16 2 3 1 0 5 0 := K 3 1 1 m14p (N 1 0 5 4 (V okk))
lemma m14r : M 3 10 8 4 24 0 7 1 0 0 0 := J 0 2 2 m14i m14q
lemma m14s : M 2 2 4 0 1 1 2 1 3 0 0 := K 2 0 0 m18 (N 1 3 0 2 o9)
lemma m14t : M 2 4 4 0 4 1 4 1 3 0 0 := J 1 0 0 m14s (N 1 3 2 0 (U o2k))
lemma m14u : M 2 2 4 0 1 1 2 1 5 0 0 := K 2 0 0 m1b (N 1 5 0 2 o9)
lemma m14v : M 2 4 4 0 4 1 4 1 5 0 0 := J 1 0 0 m14u (N 1 5 2 0 (U o2k))
lemma m14w : M 4 4 4 0 4 2 8 1 3 0 0 := I 4 0 0 m14t m14v
lemma m14x : M 4 4 8 0 10 4 8 1 3 0 0 := K 8 0 0 m14w (N 1 3 0 4 (U obz))
lemma m14y : M 2 2 4 0 1 1 2 1 7 0 0 := K 2 0 0 m37 (N 1 7 0 2 o9)
lemma m14z : M 2 4 4 0 4 1 4 1 7 0 0 := J 1 0 0 m14y (N 1 7 2 0 (U o2k))
lemma m150 : M 2 2 4 0 1 1 2 1 9 0 0 := K 2 0 0 m3a (N 1 9 0 2 o9)
lemma m151 : M 2 4 4 0 4 1 4 1 9 0 0 := J 1 0 0 m150 (N 1 9 2 0 (U o2k))
lemma m152 : M 4 4 4 0 4 2 8 1 7 0 0 := I 4 0 0 m14z m151
lemma m153 : M 4 4 8 2 8 3 6 1 7 0 0 := K 6 0 2 m152 (N 1 7 0 4 (U od8))
lemma m154 : M 8 4 8 2 8 7 14 1 3 0 0 := I 8 0 2 m14x m153
lemma m155 : M 8 10 8 9 19 0 32 1 3 0 0 := J 0 2 7 m154 (N 1 3 4 0 (U onn))
lemma m156 : M 11 10 8 13 15 0 39 1 0 0 0 := I 15 4 9 m14r m155
lemma m157 : M 3 3 1 0 1 0 4 1 0 0 8 := R (by decide)
lemma m158 : M 3 3 1 0 0 1 4 1 0 0 9 := R (by decide)
lemma m159 : M 3 3 2 0 1 1 4 1 0 0 8 := K 4 0 0 m157 m158
lemma m15a : M 1 3 2 0 2 0 0 1 0 0 10 := P (by decide)
lemma m15b : M 3 3 2 0 2 0 4 1 0 0 10 := I 2 0 0 m15a (N 1 1 0 10 (V o1l))
lemma m15c : M 3 3 4 0 3 1 4 1 0 0 8 := K 4 0 0 m159 m15b
lemma m15d : M 3 5 4 1 6 0 6 1 0 0 8 := J 0 0 1 m15c (N 1 0 3 8 (U o11))
lemma m15e : M 3 3 1 0 1 0 4 1 0 0 14 := R (by decide)
lemma m15f : M 3 3 1 0 1 0 4 1 0 0 15 := R (by decide)
lemma m15g : M 3 3 1 0 0 1 4 1 0 0 16 := R (by decide)
lemma m15h : M 3 3 2 0 1 1 4 1 0 0 15 := K 4 0 0 m15f m15g
lemma m15i : M 3 3 3 0 2 1 4 1 0 0 14 := K 4 0 0 m15e m15h
lemma m15j : M 3 3 5 0 3 2 4 1 0 0 12 := K 4 0 0 m1q m15i
lemma m15k : M 3 5 5 2 6 0 5 1 0 0 12 := J 0 0 2 m15j (N 1 0 3 12 (U ono))
lemma m15l : M 3 5 9 3 12 0 4 1 0 0 8 := K 4 1 2 m15d m15k
lemma m15m : M 3 10 9 3 37 0 9 1 0 0 8 := J 0 3 0 m15l (N 1 0 5 8 onp)
lemma m15n : M 11 10 9 8 32 0 44 1 0 0 8 := I 32 3 5 m15m (N 1 3 0 8 (V oo2))
lemma m15o : M 11 10 17 21 47 0 31 1 0 0 0 := K 31 13 8 m156 m15n
lemma m15p : M 2 2 2 0 0 1 2 1 11 0 1 := K 2 0 0 m3f (N 1 11 0 2 (V (U o4)))
lemma m15q : M 2 2 3 0 0 1 2 1 11 0 0 := K 2 0 0 m3e m15p
lemma m15r : M 2 5 3 1 3 0 4 1 11 0 0 := J 0 0 1 m15q (N 1 11 2 0 o1y)
lemma m15s : M 1 5 3 0 4 0 3 1 13 0 0 := P (by decide)
lemma m15t : M 2 1 3 0 1 2 0 1 14 0 0 := Q (by decide)
lemma m15u : M 1 2 2 1 0 0 0 1 14 1 1 := P (by decide)
lemma m15v : M 1 2 2 0 1 0 1 1 15 1 1 := P (by decide)
lemma m15w : M 2 2 2 1 0 0 1 1 14 1 1 := I 0 1 0 m15u m15v
lemma m15x : M 2 2 3 1 0 1 1 1 14 1 0 := K 1 0 1 (N 1 14 1 0 (V (U o4))) m15w
lemma m15y : M 2 4 3 2 1 0 2 1 14 1 0 := J 0 1 1 m15x (N 1 14 3 0 o1g)
lemma m15z : M 2 5 3 2 2 0 2 1 14 0 0 := J 0 0 2 m15t m15y
lemma m160 : M 3 5 3 2 2 0 5 1 13 0 0 := I 2 0 2 m15s m15z
lemma m161 : M 5 5 3 3 1 0 9 1 11 0 0 := I 1 1 2 m15r m160
lemma m162 : M 5 5 8 3 11 3 9 1 11 0 0 := K 9 3 0 m161 (N 1 11 0 3 (U oo3))
lemma m163 : M 5 10 8 6 24 0 18 1 11 0 0 := J 0 3 3 m162 (N 1 11 5 0 (U omk))
lemma m164 : M 1 2 4 0 2 2 0 1 16 0 0 := P (by decide)
lemma m165 : M 2 2 1 0 0 0 2 1 17 0 0 := R (by decide)
lemma m166 : M 2 2 1 0 0 0 2 1 17 0 1 := R (by decide)
lemma m167 : M 2 2 2 0 0 0 2 1 17 0 0 := K 2 0 0 m165 m166
lemma m168 : M 2 2 4 1 1 0 1 1 17 0 0 := K 1 0 1 m167 (N 1 17 0 2 (U o6))
lemma m169 : M 3 2 4 1 1 2 1 1 16 0 0 := I 1 0 1 m164 m168
lemma m16a : M 3 4 4 2 4 1 2 1 16 0 0 := J 1 1 1 m169 (N 1 16 2 0 (U o68))
lemma m16b : M 3 2 1 0 0 0 3 1 19 0 0 := R (by decide)
lemma m16c : M 3 2 1 0 0 0 3 1 19 0 1 := R (by decide)
lemma m16d : M 3 2 2 0 0 0 3 1 19 0 0 := K 3 0 0 m16b m16c
lemma m16e : M 3 2 4 0 2 0 3 1 19 0 0 := K 3 0 0 m16d (N 1 19 0 2 (U (V o10)))
lemma m16f : M 3 4 4 0 6 0 6 1 19 0 0 := J 0 0 0 m16e (N 1 19 2 0 (U o78))
lemma m16g : M 6 4 4 2 4 1 8 1 16 0 0 := I 4 2 0 m16a m16f
lemma m16h : M 6 4 8 3 10 4 7 1 16 0 0 := K 7 2 1 m16g (N 1 16 0 4 (U (V oo4)))
lemma m16i : M 6 10 8 7 23 0 22 1 16 0 0 := J 0 3 4 m16h (N 1 16 4 0 (U ooc))
lemma m16j : M 11 10 8 13 17 0 40 1 11 0 0 := I 17 6 7 m163 m16i
lemma m16k : M 11 10 17 25 43 0 28 1 11 0 0 := K 28 13 12 m16j (N 1 11 0 8 (U (V (U oot))))
lemma m16l : M 22 10 17 46 22 0 59 1 0 0 0 := I 22 21 25 m15o m16k
lemma m16m : M 2 5 3 0 6 0 4 1 0 0 17 := J 0 0 0 m4i (N 1 0 2 17 o75)
lemma m16n : M 5 5 3 3 3 0 7 1 0 0 17 := I 3 0 3 m16m (N 1 2 0 17 (V og5))
lemma m16o : M 1 2 2 0 0 0 0 1 0 0 20 := P (by decide)
lemma m16p : M 2 2 2 0 0 0 2 1 0 0 20 := I 0 0 0 m16o (N 1 1 0 20 o1)
lemma m16q : M 2 2 1 0 0 0 2 1 0 0 22 := R (by decide)
lemma m16r : M 1 2 2 0 0 0 0 1 0 0 23 := P (by decide)
lemma m16s : M 2 2 2 0 0 0 2 1 0 0 23 := I 0 0 0 m16r (N 1 1 0 23 o1)
lemma m16t : M 2 2 3 0 0 0 2 1 0 0 22 := K 2 0 0 m16q m16s
lemma m16u : M 2 2 5 0 0 0 2 1 0 0 20 := K 2 0 0 m16p m16t
lemma m16v : M 2 5 5 0 10 0 4 1 0 0 20 := J 0 0 0 m16u (N 1 0 2 20 o8k)
lemma m16w : M 5 5 5 0 10 3 10 1 0 0 20 := I 10 0 0 m16v (N 1 2 0 20 oma)
lemma m16x : M 5 5 8 3 13 3 7 1 0 0 17 := K 7 3 0 m16n m16w
lemma m16y : M 5 10 8 6 26 0 16 1 0 0 17 := J 0 3 3 m16x (N 1 0 5 17 (U omk))
lemma m16z : M 10 10 8 11 21 0 36 1 0 0 17 := I 21 6 5 m16y (N 1 5 0 17 (V op2))
lemma m170 : M 2 1 2 0 0 0 1 1 0 0 25 := Q (by decide)
lemma m171 : M 1 2 2 0 2 0 0 1 0 1 25 := P (by decide)
lemma m172 : M 2 2 2 0 2 0 1 1 0 1 25 := I 2 0 0 m171 (N 1 1 1 25 o4)
lemma m173 : M 2 3 2 0 2 0 2 1 0 0 25 := J 0 0 0 m170 m172
lemma m174 : M 4 3 2 1 1 1 3 1 0 0 25 := I 1 0 1 m173 (N 1 2 0 25 (V o1g))
lemma m175 : M 2 1 3 0 0 0 1 1 0 0 27 := Q (by decide)
lemma m176 : M 2 2 1 0 1 0 1 1 0 1 27 := R (by decide)
lemma m177 : M 2 2 3 0 3 0 1 1 0 1 27 := K 1 0 0 m176 mgw
lemma m178 : M 2 3 3 0 3 0 2 1 0 0 27 := J 0 0 0 m175 m177
lemma m179 : M 4 3 3 0 3 2 4 1 0 0 27 := I 3 0 0 m178 (N 1 2 0 27 o1b)
lemma m17a : M 4 3 5 1 4 3 3 1 0 0 25 := K 3 1 0 m174 m179
lemma m17b : M 4 5 5 1 7 3 7 1 0 0 25 := J 3 1 0 m17a (N 1 0 3 25 (U op3))
lemma m17c : M 2 1 2 0 0 0 1 1 0 0 30 := Q (by decide)
lemma m17d : M 1 2 2 0 2 0 0 1 0 1 30 := P (by decide)
lemma m17e : M 2 2 2 0 2 0 1 1 0 1 30 := I 2 0 0 m17d (N 1 1 1 30 o4)
lemma m17f : M 2 3 2 0 2 0 2 1 0 0 30 := J 0 0 0 m17c m17e
lemma m17g : M 4 3 2 1 1 1 3 1 0 0 30 := I 1 0 1 m17f (N 1 2 0 30 (V o1g))
lemma m17h : M 2 1 3 0 0 0 1 1 0 0 32 := Q (by decide)
lemma m17i : M 2 2 1 0 1 0 1 1 0 1 32 := R (by decide)
lemma m17j : M 1 2 2 0 2 0 0 1 0 1 33 := P (by decide)
lemma m17k : M 2 2 2 0 2 0 1 1 0 1 33 := I 2 0 0 m17j (N 1 1 1 33 o4)
lemma m17l : M 2 2 3 0 3 0 1 1 0 1 32 := K 1 0 0 m17i m17k
lemma m17m : M 2 3 3 0 3 0 2 1 0 0 32 := J 0 0 0 m17h m17l
lemma m17n : M 4 3 3 0 3 2 4 1 0 0 32 := I 3 0 0 m17m (N 1 2 0 32 o1b)
lemma m17o : M 4 3 5 1 4 3 3 1 0 0 30 := K 3 1 0 m17g m17n
lemma m17p : M 4 5 5 3 6 1 5 1 0 0 30 := J 1 1 2 m17o (N 1 0 3 30 (U o7g))
lemma m17q : M 4 5 10 4 13 4 4 1 0 0 25 := K 4 1 3 m17b m17p
lemma m17r : M 4 10 10 8 31 0 8 1 0 0 25 := J 0 4 4 m17q (N 1 0 5 25 op4)
lemma m17s : M 10 10 10 15 24 0 32 1 0 0 25 := I 24 8 7 m17r (N 1 4 0 25 opf)
lemma m17t : M 10 10 18 26 45 0 21 1 0 0 17 := K 21 11 15 m16z m17s
lemma m17u : M 22 10 18 59 12 0 46 1 0 0 17 := I 12 26 33 m17t (N 1 10 0 17 (U oq2))
lemma m17v : M 22 10 35 105 34 0 0 1 0 0 0 := K 0 46 59 m16l m17u
lemma m17w : M 1 2 2 0 0 0 0 0 0 0 0 := P (by decide)
lemma m17x : M 3 2 2 0 0 0 2 0 0 0 0 := I 0 0 0 m17w mda
lemma m17y : M 3 2 4 0 2 1 2 0 0 0 0 := K 2 0 0 m17x (N 0 0 0 2 (U (V o15)))
lemma m17z : M 3 5 4 0 8 1 6 0 0 0 0 := J 1 0 0 m17y (N 0 0 2 0 (U o1t))
lemma m180 : M 1 2 4 0 2 2 0 0 3 0 0 := P (by decide)
lemma m181 : M 3 2 1 0 0 0 3 0 4 0 0 := R (by decide)
lemma m182 : M 3 2 1 0 0 0 3 0 4 0 1 := R (by decide)
lemma m183 : M 3 2 2 0 0 0 3 0 4 0 0 := K 3 0 0 m181 m182
lemma m184 : M 3 2 4 0 2 0 3 0 4 0 0 := K 3 0 0 m183 (N 0 4 0 2 (U (V o10)))
lemma m185 : M 4 2 4 0 2 2 3 0 3 0 0 := I 2 0 0 m180 m184
lemma m186 : M 4 5 4 1 7 1 7 0 3 0 0 := J 1 0 1 m185 (N 0 3 2 0 (U (V o25)))
lemma m187 : M 7 5 4 1 7 2 13 0 0 0 0 := I 7 0 1 m17z m186
lemma m188 : M 7 5 8 4 14 3 10 0 0 0 0 := K 10 1 3 m187 (N 0 0 0 4 (U (V (U oq3))))
lemma m189 : M 7 10 8 7 24 0 27 0 0 0 0 := J 0 4 3 m188 (N 0 0 5 0 (U oq7))
lemma m18a : M 7 10 17 16 51 0 18 0 0 0 0 := K 18 7 9 m189 (N 0 0 0 8 (V oqg))
lemma m18b : M 7 10 35 34 105 0 0 0 0 0 0 := K 0 16 18 m18a (N 0 0 0 17 oqh)
lemma leaf32 : Aug 10 29 35 141 0 0 0 := (U (combine (by decide) m17v m18b))
lemma oqi : Aug 2 4 6 2 7 2 1 := Y 2 1 1 omf (U oku)
lemma oqj : Aug 2 6 8 3 16 1 2 := Z 2 1 2 (V oo5) (V o4r)
lemma oqk : Aug 4 5 5 3 6 3 5 := Z 5 1 2 (V (U o6b)) (V (U okb))
lemma oql : Aug 2 3 6 0 9 4 1 := Y 4 0 0 (U ome) (U omd)
lemma oqm : Aug 3 3 6 0 7 9 1 := Y 9 0 0 (U odk) (U oql)
lemma oqn : Aug 3 5 6 1 12 6 2 := Y 6 1 0 (U omg) (U oqm)
lemma oqo : Aug 4 5 6 5 8 1 3 := Z 3 1 4 (V (U ojt)) (V (U o1w))
lemma oqp : Aug 5 6 7 6 7 5 7 := Z 7 1 5 (V (U oqn)) (V (U oqo))
lemma oqq : Aug 3 4 5 0 7 6 3 := Y 6 0 0 (U o1d) okn
lemma oqr : Aug 4 5 6 2 11 4 5 := Z 5 0 2 (V (U oqq)) (V (U ok2))
lemma oqs : Aug 3 3 6 0 8 8 1 := Z 1 0 0 (V (U o7k)) (U (V (U o7k)))
lemma oqt : Aug 3 3 6 3 3 5 0 := Z 0 0 3 (V o3p) (U (V o3s))
lemma oqu : Aug 3 6 6 3 11 1 5 := Z 5 0 3 (V oqs) (V oqt)
lemma oqv : Aug 4 4 6 5 4 5 0 := Z 0 1 4 (V (U o6g)) (U (V (U ohx)))
lemma oqw : Aug 4 6 6 7 7 1 2 := Z 2 2 5 (V (U oqi)) (V (U oqv))
lemma oqx : Aug 6 6 7 10 3 6 4 := Z 4 3 7 (V (U oqu)) (U (V (U oqw)))
lemma oqy : Aug 5 5 8 4 5 11 7 := Z 7 2 2 (V (U oju)) (V (U ojr))
lemma oqz : Aug 3 4 5 1 3 8 2 := Z 2 1 0 (V (U odc)) (V oi7)
lemma or0 : Aug 4 5 6 2 12 7 2 := Z 2 1 1 (V (U o42)) (V (U oqz))
lemma or1 : Aug 4 5 6 3 11 5 2 := Z 2 1 2 (V (U ofc)) (V (U ojq))
lemma or2 : Aug 5 6 8 5 12 4 9 := Z 9 2 3 (V (U or0)) (V (U or1))
lemma or3 : Aug 5 8 11 9 23 16 0 := Z 0 4 5 (V (U oqy)) (V or2)
lemma or4 : Aug 3 4 5 0 4 7 4 := X 4 0 0 o7f op3
lemma or5 : Aug 4 5 6 1 11 9 3 := Z 3 0 1 (V (U or4)) (V (U o42))
lemma or6 : Aug 4 4 5 4 4 5 0 := Z 0 2 2 (U (V (U ol))) (V (U om))
lemma or7 : Aug 4 5 6 6 6 0 3 := Z 3 2 4 (V (U okj)) (V or6)
lemma or8 : Aug 5 6 8 7 9 6 5 := Z 5 1 6 (V (U or5)) (V (U or7))
lemma or9 : Aug 3 4 6 2 8 2 3 := Z 3 1 1 (V (U o62)) oa9
lemma ora : Aug 4 6 6 3 9 4 7 := Z 7 1 2 (V (U opk)) (V (U or9))
lemma orb : Aug 4 6 6 6 6 3 3 := Z 3 2 4 (V (U oqi)) (V onl)
lemma orc : Aug 6 6 8 9 7 10 3 := Z 3 3 6 (V (U ora)) (V (U orb))
lemma ord : Aug 6 8 11 16 16 8 0 := Z 0 7 9 (V (U or8)) (V (U orc))
lemma ore : Aug 8 11 11 25 24 0 7 := Z 7 9 16 (V (U or3)) (V (U ord))
lemma m18c : M 2 2 1 0 0 1 0 1 0 0 4 := R (by decide)
lemma m18d : M 2 2 2 0 0 2 0 1 0 0 5 := I 0 0 0 mb8 (N 1 1 0 5 (V o1))
lemma m18e : M 2 2 3 0 0 3 0 1 0 0 4 := K 0 0 0 m18c m18d
lemma m18f : M 2 5 3 1 0 2 2 1 0 0 4 := J 2 0 1 m18e (N 1 0 2 4 on7)
lemma m18g : M 2 5 7 1 6 2 2 1 0 0 0 := K 2 0 1 mka m18f
lemma m18h : M 2 3 3 0 3 0 2 1 0 5 0 := I 3 0 0 min (N 1 1 5 0 o1a)
lemma m18i : M 1 3 3 0 3 0 0 1 0 8 0 := P (by decide)
lemma m18j : M 2 3 3 0 3 0 2 1 0 8 0 := I 3 0 0 m18i (N 1 1 8 0 o1a)
lemma m18k : M 2 6 3 0 6 0 4 1 0 5 0 := J 0 0 0 m18h m18j
lemma m18l : M 2 6 7 2 13 1 2 1 0 5 0 := K 2 0 2 m18k (N 1 0 5 3 (V oqi))
lemma m18m : M 2 11 7 3 19 0 4 1 0 0 0 := J 0 1 2 m18g m18l
lemma m18n : M 2 2 2 0 0 2 0 1 0 0 7 := I 0 0 0 mba (N 1 1 0 7 (V o1))
lemma m18o : M 2 4 2 1 0 1 1 1 0 0 7 := J 1 0 1 m18n (N 1 0 2 7 o6)
lemma m18p : M 1 2 2 0 0 0 0 1 0 0 9 := P (by decide)
lemma m18q : M 2 2 2 0 0 0 2 1 0 0 9 := I 0 0 0 m18p (N 1 1 0 9 o1)
lemma m18r : M 2 4 2 0 4 0 2 1 0 0 9 := J 0 0 0 m18q (N 1 0 2 9 (U (V o8)))
lemma m18s : M 2 4 4 1 4 1 1 1 0 0 7 := K 1 1 0 m18o m18r
lemma m18t : M 2 5 4 1 7 1 1 1 0 0 7 := J 1 1 0 m18s (N 1 0 4 7 (U oq))
lemma m18u : M 2 4 1 0 0 1 2 1 0 0 13 := R (by decide)
lemma m18v : M 2 4 2 0 2 1 2 1 0 0 13 := K 2 0 0 m18u m46
lemma m18w : M 2 4 4 0 4 2 2 1 0 0 11 := K 2 0 0 mez m18v
lemma m18x : M 2 5 4 0 7 2 2 1 0 0 11 := J 2 0 0 m18w (N 1 0 4 11 (U oq))
lemma m18y : M 2 5 8 1 14 3 1 1 0 0 7 := K 1 1 0 m18t m18x
lemma m18z : M 2 11 8 4 30 0 3 1 0 0 7 := J 0 1 3 m18y (N 1 0 5 7 oqj)
lemma m190 : M 2 11 15 7 49 0 0 1 0 0 0 := K 0 3 4 m18m m18z
lemma m191 : M 2 2 3 0 2 1 0 0 0 0 0 := K 0 0 0 mbj (N 0 0 0 2 (U (V (U o1))))
lemma m192 : M 2 5 3 0 5 1 3 0 0 0 0 := J 1 0 0 m191 (N 0 0 2 0 o3o)
lemma m193 : M 3 3 1 0 1 0 3 0 2 0 0 := R (by decide)
lemma m194 : M 1 2 2 0 1 1 0 0 2 1 1 := P (by decide)
lemma m195 : M 1 2 2 0 1 1 0 0 3 1 1 := P (by decide)
lemma m196 : M 2 2 2 0 1 1 1 0 3 1 1 := I 1 0 0 m195 mhn
lemma m197 : M 3 2 2 0 1 2 1 0 2 1 1 := I 1 0 0 m194 m196
lemma m198 : M 3 3 2 0 1 2 3 0 2 0 1 := J 2 0 0 (N 0 2 0 1 (U (V o1k))) m197
lemma m199 : M 3 3 3 0 2 2 3 0 2 0 0 := K 3 0 0 m193 m198
lemma m19a : M 3 5 3 2 3 0 4 0 2 0 0 := J 0 0 2 m199 (N 0 2 3 0 (U o1c))
lemma m19b : M 5 5 3 2 3 1 7 0 0 0 0 := I 3 0 2 m192 m19a
lemma m19c : M 5 5 7 5 6 6 4 0 0 0 0 := K 4 2 3 m19b (N 0 0 0 3 (V (U oqk)))
lemma m19d : M 5 11 7 11 13 0 11 0 0 0 0 := J 0 5 6 m19c (N 0 0 5 0 oqp)
lemma m19e : M 2 2 1 0 0 0 2 0 5 0 0 := R (by decide)
lemma m19f : M 2 1 2 0 1 0 0 0 5 1 1 := Q (by decide)
lemma m19g : M 2 2 2 0 1 0 2 0 5 0 1 := J 0 0 0 (N 0 5 0 1 (U o1)) m19f
lemma m19h : M 2 2 3 0 1 0 2 0 5 0 0 := K 2 0 0 m19e m19g
lemma m19i : M 2 5 3 0 1 0 8 0 5 0 0 := J 0 0 0 m19h (N 0 5 2 0 ocw)
lemma m19j : M 2 1 2 0 0 2 0 0 7 0 0 := Q (by decide)
lemma m19k : M 2 1 2 0 0 2 0 0 7 1 0 := Q (by decide)
lemma m19l : M 2 2 2 0 0 2 0 0 7 0 0 := J 2 0 0 m19j m19k
lemma m19m : M 2 4 2 0 0 2 2 0 7 0 0 := J 2 0 0 m19l (N 0 7 2 0 o3)
lemma m19n : M 2 1 2 0 0 2 0 0 9 0 0 := Q (by decide)
lemma m19o : M 2 1 2 0 0 2 0 0 9 1 0 := Q (by decide)
lemma m19p : M 2 2 2 0 0 2 0 0 9 0 0 := J 2 0 0 m19n m19o
lemma m19q : M 2 4 2 0 0 2 2 0 9 0 0 := J 2 0 0 m19p (N 0 9 2 0 o3)
lemma m19r : M 4 4 2 0 0 4 4 0 7 0 0 := I 0 0 0 m19m m19q
lemma m19s : M 4 4 3 0 0 7 4 0 7 0 0 := K 4 0 0 m19r (N 0 7 0 2 (V (U ok)))
lemma m19t : M 4 5 3 1 0 6 4 0 7 0 0 := J 6 0 1 m19s (N 0 7 4 0 (U (V o4e)))
lemma m19u : M 6 5 3 1 0 6 12 0 5 0 0 := I 0 0 1 m19i m19t
lemma m19v : M 6 5 7 3 5 10 10 0 5 0 0 := K 10 1 2 m19u (N 0 5 0 3 (U (V (U oqr))))
lemma m19w : M 6 11 7 13 11 0 14 0 5 0 0 := J 0 3 10 m19v (N 0 5 5 0 (U oqx))
lemma m19x : M 11 11 7 24 0 0 25 0 0 0 0 := I 0 11 13 m19d m19w
lemma m19y : M 11 11 15 49 7 0 0 0 0 0 0 := K 0 24 25 m19x (N 0 0 0 7 (U (V (U ore))))
lemma leaf33 : Aug 11 13 15 58 0 0 0 := (U (combine (by decide) m190 m19y))
lemma orf : Aug 4 4 4 2 3 3 5 := Z 5 1 1 (U (V (U o4v))) (V (U o4v))
lemma org : Aug 4 4 5 5 1 4 1 := Z 1 2 3 (V (U o8r)) (V (U o65))
lemma orh : Aug 1 2 2 0 3 0 1 := matrix_leaf (by decide)
lemma ori : Aug 2 2 2 0 1 1 3 := Z 3 0 0 (U (V (U orh))) (V (U orh))
lemma orj : Aug 2 2 4 0 3 4 1 := Z 1 0 0 (U (V o9)) (V ori)
lemma ork : Aug 2 4 4 1 7 1 2 := Z 2 0 1 (V (U orj)) (V (U od))
lemma orl : Aug 4 4 4 1 2 5 7 := Z 7 0 1 (V (U o4l)) (V (U ork))
lemma orm : Aug 3 4 4 1 5 3 3 := Z 3 0 1 (V (U o50)) (V (U o5t))
lemma orn : Aug 4 4 5 1 5 6 5 := Z 5 0 1 (V (U o6a)) (V (U orm))
lemma oro : Aug 4 4 4 0 4 6 6 := Z 6 0 0 (V (U o6a)) (V (U o6a))
lemma orp : Aug 4 4 5 3 4 4 3 := Z 3 2 1 (U (V (U o8r))) (V (U oa9))
lemma orq : Aug 4 4 9 3 8 10 3 := Z 3 0 3 oro orp
lemma orr : Aug 4 5 5 2 4 5 7 := Z 7 1 1 (V (U oa7)) (V (U okk))
lemma ors : Aug 4 5 9 4 11 9 3 := Z 3 2 2 (V (U oky)) (V orr)
lemma ort : Aug 4 9 9 7 19 6 6 := Z 6 3 4 (V orq) (V ors)
lemma oru : Aug 4 7 8 2 20 2 12 := Z 12 1 1 (V ohb) (V ohb)
lemma orv : Aug 4 4 7 2 8 10 2 := Z 2 0 2 (V (U ofs)) (U (V (U oc1)))
lemma orw : Aug 4 7 8 7 15 3 3 := Z 3 2 5 (V (U orv)) (V ohy)
lemma orx : Aug 4 5 7 3 12 6 3 := Z 3 1 2 (V (U okq)) (V (U ocj))
lemma ory : Aug 4 5 7 3 12 10 0 := Z 0 1 2 (V (U o6u)) (V (U ons))
lemma orz : Aug 5 7 8 6 16 3 9 := Z 9 3 3 (V (U orx)) (V (U ory))
lemma os0 : Aug 7 8 9 13 6 12 9 := Z 9 7 6 (V (U orw)) (V (U orz))
lemma os1 : Aug 3 4 4 0 4 4 5 := X 4 0 0 ok (V ode)
lemma os2 : Aug 4 4 7 2 9 9 2 := Z 2 0 2 (V (U os1)) (U (V (U oc1)))
lemma os3 : Aug 4 4 7 5 4 6 1 := Z 1 1 4 (V (U oa9)) oic
lemma os4 : Aug 4 7 8 7 13 3 4 := Z 4 2 5 (V os2) (V os3)
lemma os5 : Aug 4 4 5 2 4 8 2 := Z 2 0 2 (V (U ode)) (V (U om))
lemma os6 : Aug 4 5 7 4 10 6 2 := Z 2 2 2 (V (U og0)) (V (U os5))
lemma os7 : Aug 5 7 8 8 12 4 6 := Z 6 4 4 (V (U os6)) (V (U os6))
lemma os8 : Aug 7 8 9 15 7 10 5 := Z 5 7 8 (V (U os4)) (V (U os7))
lemma os9 : Aug 4 5 7 2 12 10 2 := Z 2 1 1 (V (U o42)) (V (U oaa))
lemma osa : Aug 4 7 9 3 24 3 9 := Z 9 1 2 (V (U oj7)) (V os9)
lemma osb : Aug 4 5 7 3 10 6 4 := Z 4 1 2 (V (U ody)) (V o7e)
lemma osc : Aug 3 3 5 1 3 4 3 := Y 4 0 1 (U o3y) (U o41)
lemma osd : Aug 3 5 5 1 3 4 7 := Y 4 0 1 (U o3z) osc
lemma ose : Aug 5 5 7 4 9 14 0 := Z 0 1 3 (V (U osd)) (V (U oaw))
lemma osf : Aug 5 7 9 7 20 4 6 := Z 6 3 4 (V (U osb)) (V (U ose))
lemma osg : Aug 7 9 9 10 7 15 17 := Z 17 3 7 (V (U osa)) (V (U osf))
lemma osh : Aug 7 9 17 25 14 22 0 := Z 0 15 10 (V os8) (V osg)
lemma m19z : M 1 2 2 0 0 0 0 1 0 2 0 := P (by decide)
lemma m1a0 : M 2 2 2 0 0 0 2 1 0 2 0 := I 0 0 0 m19z (N 1 1 2 0 o1)
lemma m1a1 : M 2 4 2 0 0 0 3 1 0 0 0 := J 0 0 0 mdp m1a0
lemma m1a2 : M 2 2 2 0 0 2 0 1 2 0 0 := J 2 0 0 my5 my6
lemma m1a3 : M 2 4 2 0 0 2 2 1 2 0 0 := J 2 0 0 m1a2 (N 1 2 2 0 o3)
lemma m1a4 : M 4 4 2 0 0 2 5 1 0 0 0 := I 0 0 0 m1a1 m1a3
lemma m1a5 : M 2 4 1 1 0 0 1 1 0 0 2 := R (by decide)
lemma m1a6 : M 2 4 1 0 2 0 2 1 0 0 3 := R (by decide)
lemma m1a7 : M 2 4 2 1 2 0 1 1 0 0 2 := K 1 1 0 m1a5 m1a6
lemma m1a8 : M 4 4 2 1 2 1 4 1 0 0 2 := I 2 1 0 m1a7 (N 1 2 0 2 (V o4j))
lemma m1a9 : M 4 4 4 1 2 3 4 1 0 0 0 := K 4 0 1 m1a4 m1a8
lemma m1aa : M 4 4 4 2 1 5 3 1 0 0 4 := I 1 1 1 mbu (N 1 2 0 4 (V o4s))
lemma m1ab : M 4 4 8 3 3 8 2 1 0 0 0 := K 2 1 2 m1a9 m1aa
lemma m1ac : M 2 2 4 0 0 2 2 1 0 4 0 := K 2 0 0 mk (N 1 0 4 2 o3)
lemma m1ad : M 2 4 4 0 2 2 3 1 0 4 0 := J 2 0 0 m1ac mo
lemma m1ae : M 4 4 4 0 2 5 7 1 0 4 0 := I 2 0 0 m1ad (N 1 2 4 0 o52)
lemma m1af : M 4 4 8 2 4 9 5 1 0 4 0 := K 5 0 2 m1ae (N 1 0 4 4 oc1)
lemma m1ag : M 4 8 8 5 7 6 7 1 0 0 0 := J 6 3 2 m1ab m1af
lemma m1ah : M 1 4 4 0 4 0 1 1 0 0 8 := P (by decide)
lemma m1ai : M 2 4 4 0 4 3 1 1 0 0 8 := I 4 0 0 m1ah (N 1 1 0 8 (V ok))
lemma m1aj : M 4 4 4 0 4 5 5 1 0 0 8 := I 4 0 0 m1ai (N 1 2 0 8 ode)
lemma m1ak : M 4 8 4 2 7 3 10 1 0 0 8 := J 3 0 2 m1aj (N 1 0 4 8 orf)
lemma m1al : M 4 4 2 0 0 4 6 1 0 0 12 := I 0 0 0 mcf (N 1 2 0 12 (V o2a))
lemma m1am : M 4 4 1 0 0 2 6 1 0 0 14 := R (by decide)
lemma m1an : M 4 2 2 0 0 3 3 1 0 0 15 := I 0 0 0 mcg (N 1 1 0 15 (U (V of)))
lemma m1ao : M 4 4 2 0 1 3 6 1 0 0 15 := J 3 0 0 m1an (N 1 0 2 15 (U (V o4j)))
lemma m1ap : M 4 4 3 0 1 5 6 1 0 0 14 := K 6 0 0 m1am m1ao
lemma m1aq : M 4 4 5 0 1 9 6 1 0 0 12 := K 6 0 0 m1al m1ap
lemma m1ar : M 4 8 5 5 2 4 7 1 0 0 12 := J 4 0 5 m1aq (N 1 0 4 12 org)
lemma m1as : M 4 8 9 7 9 7 5 1 0 0 8 := K 5 2 5 m1ak m1ar
lemma m1at : M 4 8 17 12 16 13 0 1 0 0 0 := K 0 5 7 m1ag m1as
lemma m1au : M 1 2 2 0 0 0 0 1 0 10 0 := P (by decide)
lemma m1av : M 2 2 2 0 0 2 0 1 0 10 0 := I 0 0 0 m1au (N 1 1 10 0 (V o1))
lemma m1aw : M 2 2 4 0 4 2 0 1 0 10 0 := K 0 0 0 m1av (N 1 0 10 2 (U (V o8)))
lemma m1ax : M 2 4 4 1 4 1 1 1 0 8 0 := J 1 1 0 mcq m1aw
lemma m1ay : M 4 4 4 2 3 2 4 1 0 8 0 := I 3 1 1 m1ax (N 1 2 8 0 o6g)
lemma m1az : M 4 4 8 3 5 9 3 1 0 8 0 := K 3 2 1 m1ay (N 1 0 8 4 (V orl))
lemma m1b0 : M 4 2 2 0 0 3 3 1 0 12 0 := I 0 0 0 mcw (N 1 1 12 0 (U (V of)))
lemma m1b1 : M 4 2 4 0 1 6 3 1 0 12 0 := K 3 0 0 m1b0 (N 1 0 12 2 (U (V o4j)))
lemma m1b2 : M 4 3 4 2 1 4 2 1 0 14 0 := I 1 1 1 md3 (N 1 2 14 0 o68)
lemma m1b3 : M 4 5 4 2 2 4 5 1 0 12 0 := J 4 0 2 m1b1 m1b2
lemma m1b4 : M 4 5 8 3 7 9 4 1 0 12 0 := K 4 2 1 m1b3 (N 1 0 12 4 (V orn))
lemma m1b5 : M 4 9 8 6 12 6 7 1 0 8 0 := J 6 3 3 m1az m1b4
lemma m1b6 : M 4 9 17 13 31 12 0 1 0 8 0 := K 0 6 7 m1b5 (N 1 0 8 8 ort)
lemma m1b7 : M 4 17 17 25 47 0 0 1 0 0 0 := J 0 12 13 m1at m1b6
lemma m1b8 : M 3 2 4 0 0 4 2 0 0 0 0 := K 2 0 0 m17x (N 0 0 0 2 (U (V (U o1l))))
lemma m1b9 : M 3 4 4 0 4 4 3 0 0 0 0 := J 4 0 0 m1b8 (N 0 0 2 0 (U o7c))
lemma m1ba : M 2 2 2 0 0 2 0 0 3 0 0 := J 2 0 0 mdc mdd
lemma m1bb : M 2 2 4 0 2 4 0 0 3 0 0 := K 0 0 0 m1ba (N 0 3 0 2 (V (U o3)))
lemma m1bc : M 2 4 4 0 4 4 1 0 3 0 0 := J 4 0 0 m1bb (N 0 3 2 0 o2y)
lemma m1bd : M 2 2 1 0 0 0 2 0 5 0 1 := R (by decide)
lemma m1be : M 2 2 2 0 0 0 2 0 5 0 0 := K 2 0 0 m19e m1bd
lemma m1bf : M 2 2 4 1 0 1 1 0 5 0 0 := K 1 0 1 m1be (N 0 5 0 2 o6)
lemma m1bg : M 2 4 4 2 2 0 2 0 5 0 0 := J 0 1 1 m1bf (N 0 5 2 0 (U oa))
lemma m1bh : M 4 4 4 2 2 4 3 0 3 0 0 := I 2 0 2 m1bc m1bg
lemma m1bi : M 7 4 4 2 2 8 6 0 0 0 0 := I 2 0 2 m1b9 m1bh
lemma m1bj : M 7 4 8 7 3 15 1 0 0 0 0 := K 1 2 5 m1bi (N 0 0 0 4 (U (V (U oid))))
lemma m1bk : M 7 8 8 9 5 13 13 0 0 0 0 := J 13 7 2 m1bj (N 0 0 4 0 (U oru))
lemma m1bl : M 7 8 17 22 11 25 0 0 0 0 0 := K 0 9 13 m1bk (N 0 0 0 8 os0)
lemma m1bm : M 7 17 17 47 25 0 0 0 0 0 0 := J 0 22 25 m1bl (N 0 0 8 0 osh)
lemma leaf35 : Aug 11 17 17 74 0 0 0 := (combine (by decide) m1b7 m1bm)
lemma osi : Aug 3 4 6 1 3 4 6 := Z 6 0 1 (V o4f) (V ojj)
lemma osj : Aug 3 4 6 1 5 7 3 := Z 3 0 1 (V o79) (V (U o5t))
lemma osk : Aug 4 6 6 3 9 2 9 := Z 9 0 3 (V (U olk)) (V (U od4))
lemma osl : Aug 3 4 6 1 11 4 2 := Z 2 0 1 (V (U o92)) (V oa9)
lemma osm : Aug 4 6 6 1 13 2 11 := Z 11 0 1 (V (U olk)) (V (U osl))
lemma osn : Aug 4 4 4 0 3 6 7 := Y 6 0 0 (U oa8) (U o6a)
lemma oso : Aug 4 4 6 1 8 10 2 := Z 2 1 0 (V (U o4s)) (V (U osn))
lemma osp : Aug 4 6 6 2 14 3 7 := Z 7 1 1 (V (U oo5)) (V (U oso))
lemma osq : Aug 6 6 8 4 5 15 12 := Z 12 2 2 (V (U opl)) (V (U osp))
lemma osr : Aug 2 4 6 1 5 4 2 := Y 4 0 1 omd oph
lemma oss : Aug 3 4 6 1 5 4 5 := X 5 0 1 oio osr
lemma ost : Aug 1 5 5 0 5 0 4 := matrix_leaf (by decide)
lemma osu : Aug 3 5 6 2 4 6 4 := Z 4 1 1 (V okh) (V okh)
lemma osv : Aug 3 5 6 3 11 3 1 := Z 1 1 2 (V (U osc)) (V (U oko))
lemma osw : Aug 5 6 6 6 6 2 8 := Z 8 3 3 (V (U osv)) (V (U osv))
lemma osx : Aug 6 6 9 9 4 17 3 := Z 3 3 6 (V (U osk)) (V (U osw))
lemma osy : Aug 2 4 6 1 7 3 2 := Y 3 0 1 (U omd) omf
lemma osz : Aug 3 4 6 1 7 7 2 := X 7 0 1 oll osy
lemma ot0 : Aug 4 6 6 3 12 4 5 := Z 5 1 2 (V (U osz)) (V (U ooa))
lemma ot1 : Aug 3 5 6 0 12 6 4 := Z 4 0 0 (V (U okn)) (V (U okn))
lemma ot2 : Aug 3 3 5 0 2 8 3 := Z 3 0 0 (V (U o3r)) (V o5j)
lemma ot3 : Aug 3 3 3 1 1 1 5 := Z 5 0 1 (V (U o3h)) (U (V (U o3l)))
lemma ot4 : Aug 3 3 5 1 1 3 5 := Z 5 0 1 (V (U o75)) ot3
lemma ot5 : Aug 3 5 6 1 11 8 1 := Z 1 0 1 (V (U ot2)) (V (U ot4))
lemma ot6 : Aug 5 6 6 1 14 5 11 := Z 11 0 1 (V (U ot1)) (V (U ot5))
lemma ot7 : Aug 6 6 9 4 9 16 11 := Z 11 3 1 (V (U ot0)) (V (U ot6))
lemma ot8 : Aug 3 5 6 0 11 9 2 := Y 9 0 0 (U oql) oqm
lemma ot9 : Aug 3 3 6 3 4 4 0 := Z 0 0 3 (V o5j) (U (V o3s))
lemma ota : Aug 3 5 6 4 7 3 1 := Y 3 1 3 (U omg) ot9
lemma otb : Aug 5 6 6 4 12 3 7 := Z 7 0 4 (V (U ot8)) (V (U ota))
lemma otc : Aug 6 6 9 6 6 14 10 := Z 10 2 4 (V (U osp)) (V (U otb))
lemma otd : Aug 6 9 12 10 15 21 10 := Z 10 4 6 (V ot7) (V otc)
lemma ote : Aug 2 4 6 1 6 5 1 := Y 5 0 1 o34 oku
lemma otf : Aug 2 4 6 1 10 3 1 := Z 1 0 1 (V o3f) (V or)
lemma otg : Aug 4 4 6 0 10 11 2 := Z 2 0 0 (V (U o52)) (V (U ob8))
lemma oth : Aug 4 6 6 1 13 3 10 := Z 10 1 0 (V (U otf)) (V otg)
lemma oti : Aug 3 4 6 2 8 5 1 := Y 5 1 1 (U omg) (U opa)
lemma otj : Aug 4 6 6 4 10 2 6 := Z 6 2 2 (V (U oti)) (V (U oti))
lemma otk : Aug 6 6 8 5 5 16 9 := Z 9 1 4 (V (U oth)) (V (U otj))
lemma otl : Aug 2 2 4 0 0 8 0 := Z 0 0 0 (V o8) (V o8)
lemma otm : Aug 2 4 4 2 0 2 2 := Z 2 1 1 (V o4h) (V o4h)
lemma otn : Aug 3 4 6 0 10 9 1 := Y 9 0 0 (U oql) (U odl)
lemma oto : Aug 4 4 6 1 9 9 2 := Z 2 1 0 (U (V (U o4s))) (V (U osn))
lemma otp : Aug 4 6 7 1 18 3 9 := Z 9 0 1 (V (U otn)) (V oto)
lemma otq : Aug 4 4 4 0 3 4 9 := Y 4 0 0 (U ofq) (U ofr)
lemma otr : Aug 4 4 6 1 7 11 2 := Z 2 1 0 (U (V (U o4s))) (V (U otq))
lemma ots : Aug 4 6 7 1 16 2 11 := Z 11 0 1 (V (U olk)) (V otr)
lemma ott : Aug 4 4 6 2 7 8 2 := Z 2 0 2 (V (U ofs)) (U (V (U om)))
lemma otu : Aug 4 6 7 3 14 3 7 := Z 7 1 2 (V (U opk)) (V ott)
lemma otv : Aug 6 7 8 4 5 18 13 := Z 13 1 3 (V (U ots)) (V (U otu))
lemma otw : Aug 4 4 4 2 3 4 4 := Z 4 0 2 (V (U o6a)) (V (U oe))
lemma otx : Aug 4 4 6 3 6 6 2 := Z 2 1 2 (V (U ocg)) (V (U otw))
lemma oty : Aug 4 6 6 4 10 3 5 := Z 5 1 3 (V (U oo5)) (V otx)
lemma otz : Aug 2 5 6 0 14 4 2 := Z 2 0 0 (V o6t) (V o6t)
lemma ou0 : Aug 4 4 5 1 2 9 5 := Z 5 0 1 (V (U oa8)) (V (U obv))
lemma ou1 : Aug 4 5 6 2 12 8 1 := Z 1 1 1 (V (U o69)) (V (U ou0))
lemma ou2 : Aug 5 6 6 2 12 3 12 := Z 12 0 2 (V (U otz)) (V (U ou1))
lemma ou3 : Aug 6 6 9 6 6 17 8 := Z 8 4 2 (V (U oty)) (V (U ou2))
lemma ou4 : Aug 6 9 12 12 34 16 0 := Z 0 6 6 (V (U ou3)) (V (U ou3))
lemma ou5 : Aug 4 6 7 2 19 1 8 := Z 8 0 2 (V (U otn)) (V (U oni))
lemma ou6 : Aug 1 3 5 0 0 0 3 := matrix_leaf (by decide)
lemma ou7 : Aug 1 3 5 0 0 5 0 := matrix_leaf (by decide)
lemma ou8 : Aug 2 3 5 0 0 5 3 := X 0 0 0 ou6 ou7
lemma ou9 : Aug 3 3 5 0 0 5 6 := X 0 0 0 ou6 ou8
lemma oua : Aug 3 5 6 1 8 6 4 := Z 4 0 1 (V ou9) (V (U ofl))
lemma oub : Aug 4 4 5 1 2 4 9 := Z 9 0 1 (V (U oae)) (V (U oaf))
lemma ouc : Aug 4 5 6 2 7 12 1 := Z 1 1 1 (V (U o69)) (V (U oub))
lemma oud : Aug 5 6 7 3 18 5 6 := Z 6 1 2 (V (U oua)) (V (U ouc))
lemma oue : Aug 6 7 9 5 6 14 16 := Z 16 2 3 (V (U ou5)) (V (U oud))
lemma ouf : Aug 4 4 6 3 3 9 2 := Z 2 1 2 (V (U o6g)) (V o5z)
lemma oug : Aug 4 6 7 3 12 2 9 := Z 9 0 3 (V (U olk)) (V ouf)
lemma ouh : Aug 1 5 6 0 15 3 0 := matrix_leaf (by decide)
lemma oui : Aug 2 2 6 0 4 8 0 := X 4 0 0 ome ome
lemma ouj : Aug 2 5 6 1 14 3 1 := Y 3 0 1 (U oui) omg
lemma ouk : Aug 3 5 6 1 14 6 1 := X 14 0 1 ouh ouj
lemma oul : Aug 4 5 6 2 13 6 2 := Z 2 0 2 (V (U or4)) (V (U o7h))
lemma oum : Aug 5 6 7 3 12 3 12 := Z 12 1 2 (V (U ouk)) (V (U oul))
lemma oun : Aug 6 7 9 6 5 21 9 := Z 9 3 3 (V (U oug)) (V (U oum))
lemma ouo : Aug 7 9 12 11 35 25 0 := Z 0 5 6 (V (U oue)) (V (U oun))
lemma oup : Aug 9 12 13 23 41 0 23 := Z 23 12 11 (V (U ou4)) (V (U ouo))
lemma ouq : Aug 2 3 6 1 3 3 2 := Z 2 0 1 o3o on7
lemma our : Aug 4 4 6 1 4 8 6 := Z 6 1 0 (V (U o4v)) osn
lemma ous : Aug 2 3 6 0 6 6 1 := Y 6 0 0 (U o33) o34
lemma out : Aug 2 6 6 0 15 1 6 := Z 6 0 0 (V ous) (V odl)
lemma ouu : Aug 4 6 6 3 12 3 6 := Z 6 1 2 (V (U oo5)) (V (U ott))
lemma ouv : Aug 6 6 6 3 4 12 12 := Z 12 0 3 (V (U out)) (V (U ouu))
lemma ouw : Aug 3 3 6 0 2 4 6 := Z 6 0 0 o7k o7k
lemma oux : Aug 1 3 6 0 12 0 1 := matrix_leaf (by decide)
lemma ouy : Aug 1 3 6 0 12 2 0 := matrix_leaf (by decide)
lemma ouz : Aug 2 3 6 0 12 2 1 := X 12 0 0 oux ouy
lemma ov0 : Aug 3 3 6 0 2 12 2 := Y 12 0 0 (U oux) (U ouz)
lemma ov1 : Aug 3 6 6 0 16 2 8 := Y 2 0 0 (U ouw) (U ov0)
lemma ov2 : Aug 1 3 6 0 6 4 0 := matrix_leaf (by decide)
lemma ov3 : Aug 3 3 6 0 6 10 1 := X 6 0 0 ov2 ous
lemma ov4 : Aug 3 3 6 3 3 3 1 := Z 1 1 2 (V (U o5n)) o5u
lemma ov5 : Aug 3 6 6 3 13 2 3 := Z 3 0 3 (V (U ov3)) (V ov4)
lemma ov6 : Aug 6 6 6 3 4 11 13 := Z 13 0 3 (V (U ov1)) (V (U ov5))
lemma ov7 : Aug 2 3 6 1 3 5 1 := Y 5 0 1 (U o33) o37
lemma ov8 : Aug 3 6 6 3 13 1 4 := Y 1 1 2 (U ov7) or9
lemma ov9 : Aug 6 6 6 6 3 7 10 := Z 10 3 3 (V (U ov8)) (V (U ov5))
lemma ova : Aug 6 6 12 9 7 18 7 := Z 7 3 6 ov6 ov9
lemma ovb : Aug 6 6 6 3 3 12 13 := Z 13 0 3 (V (U ov1)) (V (U ov8))
lemma ovc : Aug 6 6 12 6 25 25 0 := Z 0 3 3 (U (V (U ovb))) (V (U ovb))
lemma ovd : Aug 3 3 6 1 6 7 1 := Z 1 0 1 (V (U o5j)) (V (U o5o))
lemma ove : Aug 3 6 6 1 14 2 7 := Z 7 0 1 (V oqs) (V ovd)
lemma ovf : Aug 6 6 7 4 5 13 11 := Z 11 1 3 (V (U ove)) (V (U ouu))
lemma ovg : Aug 6 6 7 5 4 11 11 := Z 11 3 2 (V (U ov5)) (V (U opl))
lemma ovh : Aug 6 7 12 9 24 22 0 := Z 0 4 5 (V (U ovf)) (V (U ovg))
lemma ovi : Aug 6 12 13 15 49 0 16 := Z 16 6 9 (V ovc) (V ovh)
lemma m1bn : M 2 1 3 0 1 2 0 1 2 0 0 := Q (by decide)
lemma m1bo : M 2 2 1 0 0 0 2 1 2 1 1 := R (by decide)
lemma m1bp : M 2 2 2 0 0 1 2 1 2 1 1 := K 2 0 0 m1bo (N 1 2 1 2 (V (U o4)))
lemma m1bq : M 2 2 3 0 0 2 2 1 2 1 0 := K 2 0 0 (N 1 2 1 0 (V (U o4))) m1bp
lemma m1br : M 2 3 3 0 1 2 2 1 2 0 0 := J 2 0 0 m1bn m1bq
lemma m1bs : M 4 3 3 0 1 2 4 1 0 0 0 := I 1 0 0 m10g m1br
lemma m1bt : M 2 1 3 0 0 0 1 1 0 0 3 := Q (by decide)
lemma m1bu : M 2 2 1 0 1 0 1 1 0 1 3 := R (by decide)
lemma m1bv : M 2 2 3 0 3 0 1 1 0 1 3 := K 1 0 0 m1bu me2
lemma m1bw : M 2 3 3 0 3 0 2 1 0 0 3 := J 0 0 0 m1bt m1bv
lemma m1bx : M 4 3 3 0 3 2 4 1 0 0 3 := I 3 0 0 m1bw (N 1 2 0 3 o1b)
lemma m1by : M 4 3 6 0 4 4 4 1 0 0 0 := K 4 0 0 m1bs m1bx
lemma m1bz : M 4 3 3 0 3 1 5 1 0 3 0 := I 3 0 0 m5k (N 1 2 3 0 o3o)
lemma m1c0 : M 4 3 6 2 5 2 3 1 0 3 0 := K 3 0 2 m1bz (N 1 0 3 3 (U (V o6j)))
lemma m1c1 : M 4 6 6 2 9 2 7 1 0 0 0 := J 2 0 2 m1by m1c0
lemma m1c2 : M 2 3 2 0 0 0 4 1 4 0 0 := J 0 0 0 myn (N 1 4 2 0 (U o1))
lemma m1c3 : M 2 1 2 0 0 2 0 1 6 0 0 := Q (by decide)
lemma m1c4 : M 2 1 2 0 0 2 0 1 6 1 0 := Q (by decide)
lemma m1c5 : M 2 2 2 0 0 2 1 1 6 1 0 := J 2 0 0 m1c4 (N 1 6 2 0 (U o4))
lemma m1c6 : M 2 3 2 0 0 2 1 1 6 0 0 := J 2 0 0 m1c3 m1c5
lemma m1c7 : M 4 3 2 0 0 2 5 1 4 0 0 := I 0 0 0 m1c2 m1c6
lemma m1c8 : M 4 3 6 1 5 3 4 1 4 0 0 := K 4 0 1 m1c7 (N 1 4 0 2 (U (V o25)))
lemma m1c9 : M 4 6 6 2 9 2 10 1 4 0 0 := J 2 1 1 m1c8 (N 1 4 3 0 (U osi))
lemma m1ca : M 8 6 6 4 7 4 17 1 0 0 0 := I 7 2 2 m1c1 m1c9
lemma m1cb : M 4 1 3 0 0 3 2 1 0 0 6 := Q (by decide)
lemma m1cc : M 2 2 2 1 1 0 0 1 0 1 7 := I 1 0 1 m5t (N 1 1 1 7 o5)
lemma m1cd : M 2 2 3 1 1 1 0 1 0 1 6 := K 0 0 1 mto m1cc
lemma m1ce : M 4 2 3 1 1 2 2 1 0 1 6 := I 1 1 0 m1cd (N 1 2 1 6 (U o15))
lemma m1cf : M 4 3 3 1 1 2 4 1 0 0 6 := J 2 0 1 m1cb m1ce
lemma m1cg : M 4 1 3 0 0 3 2 1 0 0 9 := Q (by decide)
lemma m1ch : M 2 2 2 1 1 0 0 1 0 1 10 := I 1 0 1 m98 (N 1 1 1 10 o5)
lemma m1ci : M 2 2 3 1 1 1 0 1 0 1 9 := K 0 0 1 mzb m1ch
lemma m1cj : M 4 2 3 1 1 2 2 1 0 1 9 := I 1 1 0 m1ci (N 1 2 1 9 (U o15))
lemma m1ck : M 4 3 3 1 1 2 4 1 0 0 9 := J 2 0 1 m1cg m1cj
lemma m1cl : M 4 3 6 2 2 4 3 1 0 0 6 := K 3 1 1 m1cf m1ck
lemma m1cm : M 4 6 6 3 9 3 6 1 0 0 6 := J 3 2 1 m1cl (N 1 0 3 6 (U osj))
lemma m1cn : M 8 6 6 6 6 5 15 1 0 0 6 := I 6 3 3 m1cm (N 1 4 0 6 osk)
lemma m1co : M 8 6 12 10 13 9 11 1 0 0 0 := K 11 4 6 m1ca m1cn
lemma m1cp : M 2 2 1 0 0 1 0 1 0 6 0 := R (by decide)
lemma m1cq : M 1 2 2 0 2 0 0 1 0 6 1 := P (by decide)
lemma m1cr : M 2 2 2 0 2 1 0 1 0 6 1 := I 2 0 0 m1cq (N 1 1 6 1 (V o4))
lemma m1cs : M 2 2 3 0 2 2 0 1 0 6 0 := K 0 0 0 m1cp m1cr
lemma m1ct : M 4 2 3 1 1 3 1 1 0 6 0 := I 1 0 1 m1cs (N 1 2 6 0 o1g)
lemma m1cu : M 4 2 6 1 4 6 1 1 0 6 0 := K 1 1 0 m1ct (N 1 0 6 3 (U (V ogi)))
lemma m1cv : M 4 4 4 2 3 3 3 1 0 8 0 := I 3 1 1 m1ax (N 1 2 8 0 ocg)
lemma m1cw : M 4 4 6 3 6 4 2 1 0 8 0 := K 2 2 1 m1cv (N 1 0 8 4 (U (V (U o6g))))
lemma m1cx : M 4 6 6 4 10 3 3 1 0 6 0 := J 3 1 3 m1cu m1cw
lemma m1cy : M 8 6 6 5 9 5 14 1 0 6 0 := I 9 4 1 m1cx (N 1 4 6 0 osm)
lemma m1cz : M 8 6 12 9 21 10 10 1 0 6 0 := K 10 5 4 m1cy (N 1 0 6 6 (U (V osq)))
lemma m1d0 : M 8 12 12 19 34 0 21 1 0 0 0 := J 0 10 9 m1co m1cz
lemma m1d1 : M 2 3 2 0 0 0 4 1 8 0 0 := J 0 0 0 mel (N 1 8 2 0 (U o1))
lemma m1d2 : M 2 1 2 0 0 2 0 1 10 0 0 := Q (by decide)
lemma m1d3 : M 2 1 2 0 0 2 0 1 10 1 0 := Q (by decide)
lemma m1d4 : M 2 2 2 0 0 2 1 1 10 1 0 := J 2 0 0 m1d3 (N 1 10 2 0 (U o4))
lemma m1d5 : M 2 3 2 0 0 2 1 1 10 0 0 := J 2 0 0 m1d2 m1d4
lemma m1d6 : M 4 3 2 0 0 2 5 1 8 0 0 := I 0 0 0 m1d1 m1d5
lemma m1d7 : M 4 3 6 2 3 4 3 1 8 0 0 := K 3 0 2 m1d6 (N 1 8 0 2 (U o3g))
lemma m1d8 : M 4 6 6 3 7 3 8 1 8 0 0 := J 3 2 1 m1d7 (N 1 8 3 0 (U oss))
lemma m1d9 : M 2 2 5 0 1 2 2 1 12 0 0 := K 2 0 0 mox (N 1 12 0 2 o15)
lemma m1da : M 3 2 1 0 0 0 3 1 14 0 0 := R (by decide)
lemma m1db : M 3 2 1 0 0 0 3 1 14 0 1 := R (by decide)
lemma m1dc : M 3 2 2 0 0 0 3 1 14 0 0 := K 3 0 0 m1da m1db
lemma m1dd : M 3 2 5 0 1 3 3 1 14 0 0 := K 3 0 0 m1dc (N 1 14 0 2 (U o3o))
lemma m1de : M 5 2 5 0 1 5 5 1 12 0 0 := I 1 0 0 m1d9 m1dd
lemma m1df : M 5 3 5 0 1 5 9 1 12 0 0 := J 5 0 0 m1de (N 1 12 2 0 (U ost))
lemma m1dg : M 5 3 6 1 1 5 8 1 12 0 0 := K 8 0 1 m1df (N 1 12 0 5 (U (V (U o89))))
lemma m1dh : M 5 6 6 3 7 3 12 1 12 0 0 := J 3 1 2 m1dg (N 1 12 3 0 (U osu))
lemma m1di : M 9 6 6 6 4 6 20 1 8 0 0 := I 4 3 3 m1d8 m1dh
lemma m1dj : M 9 6 12 15 7 10 11 1 8 0 0 := K 11 6 9 m1di (N 1 8 0 6 (U (V osx)))
lemma m1dk : M 9 12 12 25 28 0 21 1 8 0 0 := J 0 15 10 m1dj (N 1 8 6 0 (U otd))
lemma m1dl : M 17 12 12 44 9 0 42 1 0 0 0 := I 9 19 25 m1d0 m1dk
lemma m1dm : M 2 4 1 1 0 0 1 1 0 0 12 := R (by decide)
lemma m1dn : M 2 4 2 1 2 0 1 1 0 0 12 := K 1 1 0 m1dm mok
lemma m1do : M 4 4 2 1 2 1 4 1 0 0 12 := I 2 1 0 m1dn (N 1 2 0 12 (V o4j))
lemma m1dp : M 1 4 2 0 4 0 0 1 0 0 14 := P (by decide)
lemma m1dq : M 2 4 2 1 3 0 0 1 0 0 14 := I 3 0 1 m1dp (N 1 1 0 14 (V oc))
lemma m1dr : M 2 2 2 0 0 2 0 1 0 0 16 := I 0 0 0 mf7 (N 1 1 0 16 (V o1))
lemma m1ds : M 2 4 2 0 1 2 1 1 0 0 16 := J 2 0 0 m1dr (N 1 0 2 16 (V o9))
lemma m1dt : M 2 4 4 1 4 2 0 1 0 0 14 := K 0 1 0 m1dq m1ds
lemma m1du : M 4 4 4 2 3 3 3 1 0 0 14 := I 3 1 1 m1dt (N 1 2 0 14 o6g)
lemma m1dv : M 4 4 6 3 5 4 2 1 0 0 12 := K 2 1 2 m1do m1du
lemma m1dw : M 4 6 6 4 10 3 3 1 0 0 12 := J 3 3 1 m1dv (N 1 0 4 12 (U ote))
lemma m1dx : M 8 6 6 5 9 5 14 1 0 0 12 := I 9 4 1 m1dw (N 1 4 0 12 osm)
lemma m1dy : M 8 12 6 10 18 0 30 1 0 0 12 := J 0 5 5 m1dx (N 1 0 6 12 (U (V otk)))
lemma m1dz : M 1 3 3 0 3 0 0 1 0 0 18 := P (by decide)
lemma m1e0 : M 2 3 3 0 3 2 0 1 0 0 18 := I 3 0 0 m1dz (N 1 1 0 18 (V o1a))
lemma m1e1 : M 4 3 3 0 3 3 3 1 0 0 18 := I 3 0 0 m1e0 (N 1 2 0 18 o3o)
lemma m1e2 : M 4 6 3 2 5 1 6 1 0 0 18 := J 1 0 2 m1e1 (N 1 0 3 18 (U (V o6j)))
lemma m1e3 : M 1 2 2 0 0 0 0 1 0 0 21 := P (by decide)
lemma m1e4 : M 2 2 2 0 0 0 2 1 0 0 21 := I 0 0 0 m1e3 (N 1 1 0 21 o1)
lemma m1e5 : M 2 2 4 0 0 0 2 1 0 0 21 := K 2 0 0 m1e4 m16s
lemma m1e6 : M 2 4 4 0 8 0 2 1 0 0 21 := J 0 0 0 m1e5 (N 1 0 2 21 (U otl))
lemma m1e7 : M 4 4 4 0 8 2 4 1 0 0 21 := I 8 0 0 m1e6 (N 1 2 0 21 o5y)
lemma m1e8 : M 4 6 4 2 10 0 6 1 0 0 21 := J 0 0 2 m1e7 (N 1 0 4 21 (U otm))
lemma m1e9 : M 4 6 7 4 15 1 4 1 0 0 18 := K 4 2 2 m1e2 m1e8
lemma m1ea : M 8 6 7 5 14 4 13 1 0 0 18 := I 14 4 1 m1e9 (N 1 4 0 18 otp)
lemma m1eb : M 8 12 7 9 27 0 31 1 0 0 18 := J 0 5 4 m1ea (N 1 0 6 18 (U (V otv)))
lemma m1ec : M 8 12 13 19 45 0 21 1 0 0 12 := K 21 10 9 m1dy m1eb
lemma m1ed : M 17 12 13 42 22 0 44 1 0 0 12 := I 22 19 23 m1ec (N 1 8 0 12 oup)
lemma m1ee : M 17 12 25 86 31 0 0 1 0 0 0 := K 0 44 42 m1dl m1ed
lemma m1ef : M 2 1 3 0 0 3 0 0 0 0 0 := Q (by decide)
lemma m1eg : M 2 2 1 0 0 1 1 0 0 1 0 := R (by decide)
lemma m1eh : M 1 2 2 1 0 0 0 0 0 1 1 := P (by decide)
lemma m1ei : M 1 2 2 0 1 1 0 0 1 1 1 := P (by decide)
lemma m1ej : M 2 2 2 1 0 1 0 0 0 1 1 := I 0 1 0 m1eh m1ei
lemma m1ek : M 2 2 3 1 0 2 0 0 0 1 0 := K 0 0 1 m1eg m1ej
lemma m1el : M 2 3 3 1 0 2 0 0 0 0 0 := J 2 0 1 m1ef m1ek
lemma m1em : M 2 3 6 1 6 3 0 0 0 0 0 := K 0 1 0 m1el (N 0 0 0 3 o3i)
lemma m1en : M 2 6 6 2 9 2 2 0 0 0 0 := J 2 1 1 m1em (N 0 0 3 0 ouq)
lemma m1eo : M 2 2 2 1 0 0 1 0 2 0 1 := K 1 0 1 m4w (N 0 2 0 2 (V (U o5)))
lemma m1ep : M 2 2 3 1 0 0 1 0 2 0 0 := K 1 0 1 m4v m1eo
lemma m1eq : M 2 1 2 0 1 0 0 0 4 1 1 := Q (by decide)
lemma m1er : M 2 2 2 0 1 0 2 0 4 0 1 := J 0 0 0 (N 0 4 0 1 (U o1)) m1eq
lemma m1es : M 2 2 3 0 1 0 2 0 4 0 0 := K 2 0 0 m4y m1er
lemma m1et : M 4 2 3 1 0 0 3 0 2 0 0 := I 0 1 0 m1ep m1es
lemma m1eu : M 4 2 6 1 1 4 3 0 2 0 0 := K 3 1 0 m1et (N 0 2 0 3 (U (V o7c)))
lemma m1ev : M 4 6 6 2 9 3 9 0 2 0 0 := J 3 1 1 m1eu (N 0 2 2 0 (U our))
lemma m1ew : M 6 6 6 4 7 5 11 0 0 0 0 := I 7 2 2 m1en m1ev
lemma m1ex : M 6 6 12 7 19 9 8 0 0 0 0 := K 8 4 3 m1ew (N 0 0 0 6 (U ouv))
lemma m1ey : M 6 12 12 16 37 0 15 0 0 0 0 := J 0 7 9 m1ex (N 0 0 6 0 (U ova))
lemma m1ez : M 6 12 25 31 86 0 0 0 0 0 0 := K 0 16 15 m1ey (N 0 0 0 12 ovi)
lemma leaf38 : Aug 12 23 25 119 0 0 0 := (U (combine (by decide) m1ee m1ez))
lemma ovj : Aug 4 4 6 1 6 12 2 := Z 2 1 0 (V (U o4s)) (V (U otq))
lemma ovk : Aug 2 3 6 1 9 3 0 := Y 3 0 1 (U ome) (U oku)
lemma ovl : Aug 3 5 6 1 9 9 1 := Y 9 1 0 (U ovk) ov3
lemma ovm : Aug 4 5 6 2 8 10 2 := Z 2 1 1 (V (U o42)) (V (U o42))
lemma ovn : Aug 5 6 7 3 19 3 7 := Z 7 1 2 (V (U ovl)) (V (U ovm))
lemma ovo : Aug 3 4 5 0 8 9 0 := X 8 0 0 o1u o1v
lemma ovp : Aug 4 4 5 0 8 12 0 := Z 0 0 0 (V (U o2d)) (V (U o9n))
lemma ovq : Aug 4 5 7 0 21 0 8 := Z 8 0 0 (V (U ovo)) (V (U ovp))
lemma ovr : Aug 2 5 7 0 21 0 4 := Z 4 0 0 (V odw) (V ohd)
lemma ovs : Aug 2 3 5 0 3 8 0 := X 3 0 0 o7j o7j
lemma ovt : Aug 3 5 7 2 19 3 1 := Z 1 0 2 (V (U ovs)) (V ofm)
lemma ovu : Aug 5 5 7 2 3 19 5 := Y 19 0 2 (U ovr) (U ovt)
lemma ovv : Aug 5 7 9 2 3 13 19 := Z 19 0 2 (V (U ovq)) (V ovu)
lemma ovw : Aug 3 5 7 2 13 8 0 := Z 0 2 0 (V (U ono)) (V o86)
lemma ovx : Aug 3 7 9 3 25 0 7 := Z 7 1 2 (V oi8) (V ovw)
lemma ovy : Aug 3 4 5 0 2 6 6 := Z 6 0 0 (V (U ox)) (V o6n)
lemma ovz : Aug 4 5 7 0 14 14 2 := Z 2 0 0 (V (U ovy)) (V (U onr))
lemma ow0 : Aug 4 7 9 0 28 2 14 := Z 14 0 0 (V o9g) (V ovz)
lemma ow1 : Aug 7 7 9 3 2 25 21 := Y 25 3 0 (U ovx) (U ow0)
lemma ow2 : Aug 7 9 12 5 38 40 0 := Z 0 2 3 (V (U ovv)) (V (U ow1))
lemma ow3 : Aug 2 4 6 0 14 5 0 := Z 0 0 0 (V ox) (V o9m)
lemma ow4 : Aug 2 3 6 0 6 8 0 := X 6 0 0 ov2 ov2
lemma ow5 : Aug 3 4 6 0 14 6 1 := Y 6 0 0 (U ous) (U ow4)
lemma ow6 : Aug 4 5 6 0 11 14 1 := Y 14 0 0 (U ow3) (U ow5)
lemma ow7 : Aug 3 4 6 0 12 6 2 := Z 2 0 0 (V (U o6n)) (V (U o6n))
lemma ow8 : Aug 4 6 6 0 15 2 12 := Z 12 0 0 (V (U ow7)) (V (U olk))
lemma ow9 : Aug 2 6 6 2 15 1 2 := Z 2 1 1 (V omg) (V ovk)
lemma owa : Aug 4 6 6 1 16 1 10 := Z 10 0 1 (V (U odo)) (V (U o4n))
lemma owb : Aug 6 6 6 3 2 12 14 := Z 14 2 1 (V (U ow9)) (V (U owa))
lemma owc : Aug 6 6 10 3 4 26 12 := Z 12 0 3 (V (U ow8)) (V owb)
lemma owd : Aug 4 6 7 1 21 1 9 := Z 9 0 1 (V (U otn)) (V (U onh))
lemma owe : Aug 3 6 6 0 12 2 10 := Z 10 0 0 (V ov3) (V ov3)
lemma owf : Aug 6 6 7 3 4 19 9 := Z 9 0 3 (V (U owe)) (V (U osk))
lemma owg : Aug 6 7 10 4 5 18 18 := Z 18 1 3 (V (U owd)) (V owf)
lemma owh : Aug 2 4 6 0 9 6 1 := Z 1 0 0 (V (U o2k)) (V oa8)
lemma owi : Aug 2 6 7 0 18 1 6 := Z 6 0 0 (V odl) (V owh)
lemma owj : Aug 3 6 7 1 17 2 7 := Z 7 0 1 (V oqs) (V opk)
lemma owk : Aug 5 6 7 1 17 3 13 := X 17 0 1 owi owj
lemma owl : Aug 5 6 7 4 14 1 10 := Z 10 3 1 (V (U osv)) (V (U o5g))
lemma owm : Aug 6 7 10 5 4 23 13 := Z 13 1 4 (V (U owk)) (V (U owl))
lemma own : Aug 7 10 12 9 41 31 0 := Z 0 4 5 (V (U owg)) (V (U owm))
lemma owo : Aug 3 4 5 0 3 4 7 := Z 7 0 0 (V (U oh8)) (V o4f)
lemma owp : Aug 3 4 5 0 3 9 3 := Z 3 0 0 (V (U ogi)) (V oi7)
lemma owq : Aug 4 5 6 0 13 10 3 := Z 3 0 0 (V (U owo)) (V (U owp))
lemma owr : Aug 4 4 5 2 0 7 6 := Z 6 0 2 (V (U o4a)) (V (U o4c))
lemma ows : Aug 4 5 6 2 11 10 0 := Z 0 0 2 (V (U onx)) (V (U owr))
lemma owt : Aug 5 6 8 2 20 3 11 := Z 11 0 2 (V (U owq)) (V (U ows))
lemma owu : Aug 4 6 8 2 22 0 9 := Z 9 1 1 (V (U o4n)) (V (U o4n))
lemma owv : Aug 4 5 6 1 10 11 2 := Y 11 0 1 (U olj) (U osl)
lemma oww : Aug 5 6 8 2 22 4 9 := Z 9 1 1 (V (U owv)) (V (U owv))
lemma owx : Aug 6 8 9 4 4 18 20 := Z 20 2 2 (V (U owu)) (V (U oww))
lemma owy : Aug 2 4 7 3 0 4 1 := Z 1 1 2 (V o11) otm
lemma owz : Aug 2 5 7 3 0 4 2 := Z 2 1 2 (V o1p) (V o9s)
lemma ox0 : Aug 2 7 9 6 0 3 1 := Z 1 3 3 (V owy) (V owz)
lemma ox1 : Aug 4 7 9 0 6 12 16 := Z 16 0 0 (V (U oej)) oj4
lemma ox2 : Aug 6 7 9 6 0 15 17 := X 0 6 0 ox0 ox1
lemma ox3 : Aug 3 3 6 0 5 11 1 := Z 1 0 0 (V (U o7k)) (V (U o3p))
lemma ox4 : Aug 3 3 6 0 5 9 2 := Y 9 0 0 (U odk) (U o17)
lemma ox5 : Aug 3 6 6 0 20 3 5 := Z 5 0 0 (V (U ox4)) (V (U ox3))
lemma ox6 : Aug 3 6 9 0 31 4 5 := Z 5 0 0 (V (U ox3)) ox5
lemma ox7 : Aug 4 6 6 0 12 2 14 := Z 14 0 0 (V (U ow5)) (V (U ow5))
lemma ox8 : Aug 2 5 6 0 17 4 1 := Y 4 0 0 (U oui) oql
lemma ox9 : Aug 4 4 5 0 2 13 4 := Z 4 0 0 (V (U ofq)) (V (U odf))
lemma oxa : Aug 4 5 6 0 17 8 2 := Z 2 0 0 (V (U onx)) (V (U ox9))
lemma oxb : Aug 5 6 6 0 12 3 17 := Z 17 0 0 (V (U ox8)) (V (U oxa))
lemma oxc : Aug 6 6 9 0 5 31 12 := Z 12 0 0 (V (U ox7)) (V (U oxb))
lemma oxd : Aug 6 9 9 0 9 17 31 := Z 31 0 0 (V (U ox6)) (V oxc)
lemma oxe : Aug 4 6 8 3 17 2 8 := Z 8 1 2 (V oso) (V o54)
lemma oxf : Aug 4 5 6 2 9 8 3 := Z 3 1 1 (V (U ofd)) (V (U om3))
lemma oxg : Aug 5 6 8 4 16 6 7 := Z 7 2 2 (V (U oxf)) (V (U oxf))
lemma oxh : Aug 6 8 9 7 8 15 13 := Z 13 3 4 (V (U oxe)) (V (U oxg))
lemma oxi : Aug 4 6 8 3 19 2 7 := Z 7 1 2 (V (U onh)) (V ott)
lemma oxj : Aug 4 5 6 3 7 7 3 := Z 3 1 2 (V (U okq)) (V (U og0))
lemma oxk : Aug 5 6 8 5 17 5 5 := Z 5 2 3 (V (U ovm)) (V (U oxj))
lemma oxl : Aug 6 8 9 8 7 12 14 := Z 14 3 5 (V (U oxi)) (V (U oxk))
lemma oxm : Aug 8 9 12 15 27 27 0 := Z 0 7 8 (V (U oxh)) (V (U oxl))
lemma oxn : Aug 4 6 9 2 23 0 10 := Z 10 1 1 (V o4n) (V o5g)
lemma oxo : Aug 2 5 5 0 5 4 4 := X 5 0 0 ost (V ost)
lemma oxp : Aug 3 5 5 0 5 4 8 := X 5 0 0 ost oxo
lemma oxq : Aug 3 3 5 3 0 6 0 := Z 0 0 3 (V (U o3r)) (V o3s)
lemma oxr : Aug 3 5 5 5 0 0 4 := Z 4 2 3 (V (U o8a)) (V oxq)
lemma oxs : Aug 5 5 6 5 8 8 0 := Z 0 0 5 (V (U oxp)) (U (V (U oxr)))
lemma oxt : Aug 5 6 9 7 18 0 6 := Z 6 2 5 (V (U ows)) (V oxs)
lemma oxu : Aug 6 9 9 9 0 16 16 := Z 16 2 7 (V (U oxn)) (V (U oxt))
lemma oxv : Aug 9 9 12 9 33 47 0 := Z 0 0 9 (V (U oxd)) (V (U oxu))
lemma oxw : Aug 9 12 17 24 74 0 18 := Z 18 15 9 (V (U oxm)) (V (U oxv))
lemma oxx : Aug 5 6 7 4 17 2 7 := Z 7 4 0 (V (U ota)) (V (U ow6))
lemma oxy : Aug 6 7 10 7 7 13 14 := Z 14 3 4 (V (U oud)) (V (U oxx))
lemma oxz : Aug 3 5 6 0 13 9 1 := Y 9 0 0 (U odl) oqm
lemma oy0 : Aug 4 5 6 3 10 7 1 := Z 1 1 2 (V (U o42)) (V (U o7h))
lemma oy1 : Aug 5 6 7 3 16 2 10 := Z 10 0 3 (V (U oxz)) (V (U oy0))
lemma oy2 : Aug 1 5 6 0 10 4 0 := matrix_leaf (by decide)
lemma oy3 : Aug 2 5 6 2 8 2 2 := Y 2 1 1 omf omg
lemma oy4 : Aug 3 5 6 2 8 6 2 := X 8 0 2 oy2 oy3
lemma oy5 : Aug 1 3 4 1 3 0 1 := matrix_leaf (by decide)
lemma oy6 : Aug 3 3 4 1 3 4 2 := X 3 1 0 oy5 o7c
lemma oy7 : Aug 3 4 5 1 4 6 3 := Z 3 0 1 (V (U o51)) (V (U oy6))
lemma oy8 : Aug 4 5 6 2 8 9 3 := Z 3 1 1 (V (U ofd)) (V (U oy7))
lemma oy9 : Aug 5 6 7 4 15 5 6 := Z 6 2 2 (V (U oy4)) (V (U oy8))
lemma oya : Aug 6 7 10 7 7 16 12 := Z 12 3 4 (V (U oy1)) (V (U oy9))
lemma oyb : Aug 7 10 12 14 29 26 0 := Z 0 7 7 (V (U oxy)) (V (U oya))
lemma oyc : Aug 4 5 6 1 15 7 2 := Z 2 1 0 (V (U o69)) (V (U oft))
lemma oyd : Aug 4 6 10 3 28 4 5 := Z 5 1 2 (V oyc) (V oul)
lemma oye : Aug 2 4 6 0 13 4 1 := Z 1 0 0 (V (U o2k)) (V oae)
lemma oyf : Aug 4 6 6 1 10 3 12 := Z 12 0 1 (V (U oye)) (V ovj)
lemma oyg : Aug 2 3 6 0 6 4 2 := X 6 0 0 oh5 ov2
lemma oyh : Aug 3 3 6 0 6 8 2 := X 6 0 0 ov2 oyg
lemma oyi : Aug 3 6 6 0 18 3 6 := Z 6 0 0 (V (U oyh)) (V (U ov3))
lemma oyj : Aug 3 3 6 3 2 6 0 := Z 0 0 3 (V o8l) (U (V o3s))
lemma oyk : Aug 3 6 6 3 15 2 2 := Z 2 0 3 (V (U ox4)) (V (U oyj))
lemma oyl : Aug 6 6 6 3 5 8 15 := Z 15 0 3 (V (U oyi)) (V (U oyk))
lemma oym : Aug 6 6 10 4 8 27 7 := Z 7 1 3 (V (U oyf)) (V oyl)
lemma oyn : Aug 6 10 10 7 12 12 24 := Z 24 3 4 (V (U oyd)) (V oym)
lemma oyo : Aug 4 4 6 2 7 11 0 := Z 0 1 1 (V (U o4g)) (V (U o25))
lemma oyp : Aug 4 6 10 6 21 3 3 := Z 3 2 4 (V (U oyo)) oty
lemma oyq : Aug 4 6 6 3 12 2 7 := Z 7 1 2 (V (U opk)) (V (U oti))
lemma oyr : Aug 6 6 10 6 4 21 9 := Z 9 3 3 (V (U oyq)) (V owb)
lemma oys : Aug 6 10 10 12 7 12 15 := Z 15 6 6 (V (U oyp)) (V oyr)
lemma oyt : Aug 10 10 12 19 24 39 0 := Z 0 7 12 (V (U oyn)) (V (U oys))
lemma oyu : Aug 10 12 17 33 65 0 10 := Z 10 14 19 (V (U oyb)) (V (U oyt))
lemma oyv : Aug 12 17 19 57 0 28 41 := Z 41 24 33 (V (U oxw)) (V (U oyu))
lemma m1f0 : M 1 3 2 0 0 0 1 1 0 0 2 := P (by decide)
lemma m1f1 : M 3 3 2 0 0 2 4 1 0 0 2 := I 0 0 0 m1f0 (N 1 1 0 2 (V o10))
lemma m1f2 : M 3 3 4 0 0 2 4 1 0 0 0 := K 4 0 0 m144 m1f1
lemma m1f3 : M 1 3 4 0 6 0 0 1 0 3 0 := P (by decide)
lemma m1f4 : M 3 3 4 1 5 1 1 1 0 3 0 := I 5 0 1 m1f3 (N 1 1 3 0 or)
lemma m1f5 : M 3 6 4 1 5 1 5 1 0 0 0 := J 1 0 1 m1f2 m1f4
lemma m1f6 : M 1 3 4 1 4 0 0 1 3 0 0 := P (by decide)
lemma m1f7 : M 2 1 4 0 2 2 0 1 4 0 0 := Q (by decide)
lemma m1f8 : M 1 2 4 0 3 0 1 1 4 1 0 := P (by decide)
lemma m1f9 : M 1 2 4 0 3 2 0 1 5 1 0 := P (by decide)
lemma m1fa : M 2 2 4 0 3 2 1 1 4 1 0 := I 3 0 0 m1f8 m1f9
lemma m1fb : M 2 3 4 0 5 2 1 1 4 0 0 := J 2 0 0 m1f7 m1fa
lemma m1fc : M 3 3 4 1 4 2 1 1 3 0 0 := I 4 1 0 m1f6 m1fb
lemma m1fd : M 3 6 4 1 5 2 7 1 3 0 0 := J 2 1 0 m1fc (N 1 3 3 0 oi7)
lemma m1fe : M 6 6 4 2 4 3 12 1 0 0 0 := I 4 1 1 m1f5 m1fd
lemma m1ff : M 3 3 1 0 1 0 4 1 0 0 6 := R (by decide)
lemma m1fg : M 3 3 1 0 1 0 4 1 0 0 7 := R (by decide)
lemma m1fh : M 3 3 1 0 0 1 4 1 0 0 8 := R (by decide)
lemma m1fi : M 3 3 2 0 1 1 4 1 0 0 7 := K 4 0 0 m1fg m1fh
lemma m1fj : M 3 3 3 0 2 1 4 1 0 0 6 := K 4 0 0 m1ff m1fi
lemma m1fk : M 3 3 5 0 3 2 4 1 0 0 4 := K 4 0 0 m14d m1fj
lemma m1fl : M 3 6 5 0 11 2 7 1 0 0 4 := J 2 0 0 m1fk (N 1 0 3 4 (U ot2))
lemma m1fm : M 6 6 5 4 7 3 10 1 0 0 4 := I 7 0 4 m1fl (N 1 3 0 4 (V ota))
lemma m1fn : M 6 6 9 6 11 6 8 1 0 0 0 := K 8 2 4 m1fe m1fm
lemma m1fo : M 2 1 4 0 2 2 0 1 0 6 0 := Q (by decide)
lemma m1fp : M 1 2 2 0 0 0 0 1 0 7 0 := P (by decide)
lemma m1fq : M 2 2 2 0 0 0 2 1 0 7 0 := I 0 0 0 m1fp (N 1 1 7 0 o1)
lemma m1fr : M 2 2 4 1 0 1 1 1 0 7 0 := K 1 0 1 m1fq (N 1 0 7 2 o6)
lemma m1fs : M 2 3 4 1 2 1 1 1 0 6 0 := J 1 0 1 m1fo m1fr
lemma m1ft : M 2 1 4 0 2 2 0 1 0 9 0 := Q (by decide)
lemma m1fu : M 2 3 4 0 4 2 1 1 0 9 0 := J 2 0 0 m1ft mct
lemma m1fv : M 2 6 4 1 6 1 2 1 0 6 0 := J 1 1 0 m1fs m1fu
lemma m1fw : M 6 6 4 2 5 3 14 1 0 6 0 := I 5 1 1 m1fv (N 1 2 6 0 (V ovj))
lemma m1fx : M 6 6 9 6 12 6 10 1 0 6 0 := K 10 2 4 m1fw (N 1 0 6 4 (U (V (U otb))))
lemma m1fy : M 6 12 9 12 23 0 18 1 0 0 0 := J 0 6 6 m1fn m1fx
lemma m1fz : M 3 3 2 0 0 0 6 1 6 0 0 := J 0 0 0 myr (N 1 6 2 0 (U (V oz)))
lemma m1g0 : M 3 3 4 0 2 0 6 1 6 0 0 := K 6 0 0 m1fz (N 1 6 0 2 (U (V (U o75))))
lemma m1g1 : M 3 6 4 0 6 0 12 1 6 0 0 := J 0 0 0 m1g0 (N 1 6 3 0 (U o79))
lemma m1g2 : M 2 2 4 1 1 0 1 1 9 0 0 := K 1 0 1 m3a (N 1 9 0 2 (U o6))
lemma m1g3 : M 2 1 2 0 0 2 0 1 11 0 0 := Q (by decide)
lemma m1g4 : M 2 1 2 0 0 2 0 1 11 1 0 := Q (by decide)
lemma m1g5 : M 2 2 2 0 0 2 0 1 11 0 0 := J 2 0 0 m1g3 m1g4
lemma m1g6 : M 2 2 4 0 2 4 0 1 11 0 0 := K 0 0 0 m1g5 (N 1 11 0 2 (V (U o3)))
lemma m1g7 : M 4 2 4 1 1 4 1 1 9 0 0 := I 1 1 0 m1g2 m1g6
lemma m1g8 : M 4 6 4 3 3 2 7 1 9 0 0 := J 2 1 2 m1g7 (N 1 9 2 0 o5z)
lemma m1g9 : M 7 6 4 3 3 2 19 1 6 0 0 := I 3 0 3 m1g1 m1g8
lemma m1ga : M 7 6 9 6 10 5 16 1 6 0 0 := K 16 3 3 m1g9 (N 1 6 0 4 (U (V (U ovn))))
lemma m1gb : M 7 12 9 11 24 0 32 1 6 0 0 := J 0 6 5 m1ga (N 1 6 6 0 (U oue))
lemma m1gc : M 13 12 9 23 12 0 50 1 0 0 0 := I 12 12 11 m1fy m1gb
lemma m1gd : M 2 2 2 0 0 2 0 1 0 0 9 := I 0 0 0 m18p (N 1 1 0 9 (V o1))
lemma m1ge : M 2 4 2 1 0 1 1 1 0 0 9 := J 1 0 1 m1gd (N 1 0 2 9 o6)
lemma m1gf : M 2 2 2 0 0 0 2 1 0 0 11 := I 0 0 0 mog (N 1 1 0 11 o1)
lemma m1gg : M 2 4 2 0 4 0 2 1 0 0 11 := J 0 0 0 m1gf (N 1 0 2 11 (U (V o8)))
lemma m1gh : M 2 4 4 1 4 1 1 1 0 0 9 := K 1 1 0 m1ge m1gg
lemma m1gi : M 2 6 4 1 8 1 2 1 0 0 9 := J 1 1 0 m1gh (N 1 0 4 9 (U o2y))
lemma m1gj : M 6 6 4 2 7 3 12 1 0 0 9 := I 7 1 1 m1gi (N 1 2 0 9 (V oso))
lemma m1gk : M 3 3 1 0 1 0 4 1 0 0 13 := R (by decide)
lemma m1gl : M 3 3 1 0 0 1 4 1 0 0 14 := R (by decide)
lemma m1gm : M 3 3 2 0 1 1 4 1 0 0 13 := K 4 0 0 m1gk m1gl
lemma m1gn : M 3 3 1 0 1 0 4 1 0 0 16 := R (by decide)
lemma m1go : M 3 3 1 0 0 1 4 1 0 0 17 := R (by decide)
lemma m1gp : M 3 3 2 0 1 1 4 1 0 0 16 := K 4 0 0 m1gn m1go
lemma m1gq : M 3 3 3 0 2 1 4 1 0 0 15 := K 4 0 0 m15f m1gp
lemma m1gr : M 3 3 5 0 3 2 4 1 0 0 13 := K 4 0 0 m1gm m1gq
lemma m1gs : M 3 6 5 0 11 2 7 1 0 0 13 := J 2 0 0 m1gr (N 1 0 3 13 (U ot2))
lemma m1gt : M 6 6 5 4 7 3 10 1 0 0 13 := I 7 0 4 m1gs (N 1 3 0 13 (V ota))
lemma m1gu : M 6 6 9 6 14 6 8 1 0 0 9 := K 8 2 4 m1gj m1gt
lemma m1gv : M 6 12 9 12 31 0 16 1 0 0 9 := J 0 6 6 m1gu (N 1 0 6 9 (U ou3))
lemma m1gw : M 13 12 9 17 26 0 56 1 0 0 9 := I 26 12 5 m1gv (N 1 6 0 9 (V ow2))
lemma m1gx : M 13 12 18 40 38 0 33 1 0 0 0 := K 33 23 17 m1gc m1gw
lemma m1gy : M 2 4 2 0 4 0 2 1 0 0 20 := J 0 0 0 m16p (N 1 0 2 20 (U (V o8)))
lemma m1gz : M 2 4 4 1 4 1 1 1 0 0 18 := K 1 1 0 mvi m1gy
lemma m1h0 : M 2 6 4 1 8 1 2 1 0 0 18 := J 1 1 0 m1gz (N 1 0 4 18 (U o2y))
lemma m1h1 : M 6 6 4 2 7 3 12 1 0 0 18 := I 7 1 1 m1h0 (N 1 2 0 18 (V oso))
lemma m1h2 : M 3 3 1 0 1 0 4 1 0 0 22 := R (by decide)
lemma m1h3 : M 3 3 1 0 0 1 4 1 0 0 23 := R (by decide)
lemma m1h4 : M 3 3 2 0 1 1 4 1 0 0 22 := K 4 0 0 m1h2 m1h3
lemma m1h5 : M 3 3 1 0 1 0 4 1 0 0 24 := R (by decide)
lemma m1h6 : M 3 3 1 0 1 0 4 1 0 0 25 := R (by decide)
lemma m1h7 : M 3 3 1 0 0 1 4 1 0 0 26 := R (by decide)
lemma m1h8 : M 3 3 2 0 1 1 4 1 0 0 25 := K 4 0 0 m1h6 m1h7
lemma m1h9 : M 3 3 3 0 2 1 4 1 0 0 24 := K 4 0 0 m1h5 m1h8
lemma m1ha : M 3 3 5 0 3 2 4 1 0 0 22 := K 4 0 0 m1h4 m1h9
lemma m1hb : M 3 6 5 0 11 2 7 1 0 0 22 := J 2 0 0 m1ha (N 1 0 3 22 (U ot2))
lemma m1hc : M 6 6 5 4 7 3 10 1 0 0 22 := I 7 0 4 m1hb (N 1 3 0 22 (V ota))
lemma m1hd : M 6 6 9 6 14 6 8 1 0 0 18 := K 8 2 4 m1h1 m1hc
lemma m1he : M 6 12 9 12 31 0 16 1 0 0 18 := J 0 6 6 m1hd (N 1 0 6 18 (U ou3))
lemma m1hf : M 13 12 9 17 26 0 56 1 0 0 18 := I 26 12 5 m1he (N 1 6 0 18 (V ow2))
lemma m1hg : M 3 3 1 0 1 0 4 1 0 0 27 := R (by decide)
lemma m1hh : M 3 3 1 0 0 1 4 1 0 0 28 := R (by decide)
lemma m1hi : M 3 3 2 0 1 1 4 1 0 0 27 := K 4 0 0 m1hg m1hh
lemma m1hj : M 3 6 2 1 3 0 7 1 0 0 27 := J 0 0 1 m1hi (N 1 0 3 27 (U (V (U o1y))))
lemma m1hk : M 1 3 3 0 3 0 0 1 0 0 29 := P (by decide)
lemma m1hl : M 3 3 3 0 3 1 3 1 0 0 29 := I 3 0 0 m1hk (N 1 1 0 29 o3o)
lemma m1hm : M 3 6 3 0 6 1 8 1 0 0 29 := J 1 0 0 m1hl (N 1 0 3 29 (U o3p))
lemma m1hn : M 3 6 5 1 9 1 7 1 0 0 27 := K 7 1 0 m1hj m1hm
lemma m1ho : M 6 6 5 2 8 2 16 1 0 0 27 := I 8 1 1 m1hn (N 1 3 0 27 (V ovl))
lemma m1hp : M 1 2 2 0 0 0 0 1 0 0 32 := P (by decide)
lemma m1hq : M 2 2 2 0 0 0 2 1 0 0 32 := I 0 0 0 m1hp (N 1 1 0 32 o1)
lemma m1hr : M 2 4 2 0 4 0 2 1 0 0 32 := J 0 0 0 m1hq (N 1 0 2 32 (U (V o8)))
lemma m1hs : M 2 4 1 0 2 0 2 1 0 0 34 := R (by decide)
lemma m1ht : M 1 2 2 0 0 0 0 1 0 0 35 := P (by decide)
lemma m1hu : M 2 2 2 0 0 2 0 1 0 0 35 := I 0 0 0 m1ht (N 1 1 0 35 (V o1))
lemma m1hv : M 2 4 2 1 0 1 1 1 0 0 35 := J 1 0 1 m1hu (N 1 0 2 35 o6)
lemma m1hw : M 2 4 3 1 2 1 1 1 0 0 34 := K 1 0 1 m1hs m1hv
lemma m1hx : M 2 4 5 1 6 1 1 1 0 0 32 := K 1 0 1 m1hr m1hw
lemma m1hy : M 2 6 5 2 9 0 2 1 0 0 32 := J 0 1 1 m1hx (N 1 0 4 32 (U o40))
lemma m1hz : M 6 6 5 2 9 1 16 1 0 0 32 := I 9 2 0 m1hy (N 1 2 0 32 (V ow6))
lemma m1i0 : M 6 6 10 4 17 3 14 1 0 0 27 := K 14 2 2 m1ho m1hz
lemma m1i1 : M 6 12 10 7 43 0 26 1 0 0 27 := J 0 4 3 m1i0 (N 1 0 6 27 (U owc))
lemma m1i2 : M 13 12 10 16 34 0 57 1 0 0 27 := I 34 7 9 m1i1 (N 1 6 0 27 (V own))
lemma m1i3 : M 13 12 19 33 60 0 40 1 0 0 18 := K 40 17 16 m1hf m1i2
lemma m1i4 : M 13 12 37 73 98 0 0 1 0 0 0 := K 0 40 33 m1gx m1i3
lemma m1i5 : M 1 3 4 0 4 0 1 0 0 0 0 := P (by decide)
lemma m1i6 : M 1 3 2 0 2 0 1 0 1 0 0 := P (by decide)
lemma m1i7 : M 3 3 2 0 2 0 3 0 1 0 0 := I 2 0 0 m1i6 mhh
lemma m1i8 : M 3 3 4 0 4 2 3 0 1 0 0 := K 3 0 0 m1i7 (N 0 1 0 2 (V (U o1b)))
lemma m1i9 : M 4 3 4 0 4 2 4 0 0 0 0 := I 4 0 0 m1i5 m1i8
lemma m1ia : M 4 6 4 1 8 1 9 0 0 0 0 := J 1 0 1 m1i9 (N 0 0 3 0 (U o25))
lemma m1ib : M 2 2 4 1 1 0 1 0 4 0 0 := K 1 0 1 m50 (N 0 4 0 2 (U o6))
lemma m1ic : M 2 2 1 0 0 0 2 0 6 0 0 := R (by decide)
lemma m1id : M 2 2 1 0 0 0 2 0 6 0 1 := R (by decide)
lemma m1ie : M 2 2 2 0 0 0 2 0 6 0 0 := K 2 0 0 m1ic m1id
lemma m1if : M 2 2 4 0 2 0 2 0 6 0 0 := K 2 0 0 m1ie (N 0 6 0 2 (U o3))
lemma m1ig : M 4 2 4 1 1 0 3 0 4 0 0 := I 1 1 0 m1ib m1if
lemma m1ih : M 4 6 4 1 8 0 11 0 4 0 0 := J 0 1 0 m1ig (N 0 4 2 0 (U o4m))
lemma m1ii : M 8 6 4 2 7 1 20 0 0 0 0 := I 7 1 1 m1ia m1ih
lemma m1ij : M 8 6 9 4 18 4 18 0 0 0 0 := K 18 2 2 m1ii (N 0 0 0 4 (U (V (U owt))))
lemma m1ik : M 8 12 9 8 36 0 38 0 0 0 0 := J 0 4 4 m1ij (N 0 0 6 0 (U owx))
lemma m1il : M 2 1 2 0 1 0 0 0 8 0 0 := Q (by decide)
lemma m1im : M 1 2 2 0 1 0 1 0 8 1 0 := P (by decide)
lemma m1in : M 1 2 2 0 1 0 1 0 9 1 0 := P (by decide)
lemma m1io : M 2 2 2 0 1 0 2 0 8 1 0 := I 1 0 0 m1im m1in
lemma m1ip : M 2 3 2 0 2 0 2 0 8 0 0 := J 0 0 0 m1il m1io
lemma m1iq : M 2 1 2 0 1 0 0 0 10 0 0 := Q (by decide)
lemma m1ir : M 1 2 2 0 1 0 1 0 10 1 0 := P (by decide)
lemma m1is : M 1 2 2 0 1 0 1 0 11 1 0 := P (by decide)
lemma m1it : M 2 2 2 0 1 0 2 0 10 1 0 := I 1 0 0 m1ir m1is
lemma m1iu : M 2 3 2 0 2 0 2 0 10 0 0 := J 0 0 0 m1iq m1it
lemma m1iv : M 4 3 2 0 2 0 4 0 8 0 0 := I 2 0 0 m1ip m1iu
lemma m1iw : M 4 6 2 0 4 0 12 0 8 0 0 := J 0 0 0 m1iv (N 0 8 3 0 (U (V (U o9m))))
lemma m1ix : M 2 2 1 0 0 0 2 0 12 0 0 := R (by decide)
lemma m1iy : M 2 2 1 0 0 0 2 0 12 0 1 := R (by decide)
lemma m1iz : M 2 2 2 0 0 0 2 0 12 0 0 := K 2 0 0 m1ix m1iy
lemma m1j0 : M 3 1 2 0 0 3 0 0 14 0 0 := Q (by decide)
lemma m1j1 : M 3 1 2 0 0 3 0 0 14 1 0 := Q (by decide)
lemma m1j2 : M 3 2 2 0 0 3 0 0 14 0 0 := J 3 0 0 m1j0 m1j1
lemma m1j3 : M 5 2 2 0 0 3 2 0 12 0 0 := I 0 0 0 m1iz m1j2
lemma m1j4 : M 5 6 2 3 1 0 6 0 12 0 0 := J 0 0 3 m1j3 (N 0 12 2 0 (U (V (U o9z))))
lemma m1j5 : M 9 6 2 3 1 0 18 0 8 0 0 := I 1 0 3 m1iw m1j4
lemma m1j6 : M 9 6 9 9 18 0 12 0 8 0 0 := K 12 3 6 m1j5 (N 0 8 0 2 (U (V ox2)))
lemma m1j7 : M 9 12 9 9 35 0 43 0 8 0 0 := J 0 9 0 m1j6 (N 0 8 6 0 (U oxd))
lemma m1j8 : M 17 12 9 17 27 0 81 0 0 0 0 := I 27 8 9 m1ik m1j7
lemma m1j9 : M 17 12 18 41 45 0 57 0 0 0 0 := K 57 17 24 m1j8 (N 0 0 0 9 (U (V (U oxw))))
lemma m1ja : M 17 12 37 98 73 0 0 0 0 0 0 := K 0 41 57 m1j9 (N 0 0 0 18 (U oyv))
lemma leaf40 : Aug 12 30 37 173 0 0 0 := (U (combine (by decide) m1i4 m1ja))
lemma oyw : Aug 3 3 4 0 2 2 6 := Z 6 0 0 (V (U o3i)) (V (U o3i))
lemma oyx : Aug 4 6 7 3 17 8 1 := Z 1 1 2 (V (U oiv)) (V (U obu))
lemma oyy : Aug 3 3 6 0 7 7 2 := Z 2 0 0 (U (V (U o5j))) (V (U o5j))
lemma oyz : Aug 3 5 6 1 10 6 3 := Y 6 1 0 (U omg) oyy
lemma oz0 : Aug 5 6 6 2 12 6 9 := Z 9 1 1 (V (U oyz)) (V (U oyz))
lemma oz1 : Aug 3 3 6 0 4 6 4 := Y 6 0 0 (U oh5) (U oyg)
lemma oz2 : Aug 3 3 6 0 4 8 3 := Z 3 0 0 (V o5j) (V o5j)
lemma oz3 : Aug 3 6 6 0 14 4 7 := Y 4 0 0 (U oz1) (U oz2)
lemma oz4 : Aug 3 6 6 3 11 3 3 := Z 3 0 3 (V (U oyh)) (V ov4)
lemma oz5 : Aug 6 6 6 3 7 10 11 := Z 11 0 3 (V (U oz3)) (V (U oz4))
lemma oz6 : Aug 6 6 11 5 13 19 9 := Z 9 2 3 (V (U oz0)) oz5
lemma oz7 : Aug 3 5 5 0 5 3 9 := Z 9 0 0 (V (U odw)) (V o8b)
lemma oz8 : Aug 3 3 4 3 2 2 0 := Z 0 0 3 (V (U o1b)) (V (U o3c))
lemma oz9 : Aug 3 4 5 4 5 0 1 := Z 1 1 3 (V (U o62)) (V oz8)
lemma oza : Aug 4 5 5 5 0 4 4 := Z 4 1 4 (V (U oa7)) (V (U oz9))
lemma ozb : Aug 5 5 7 5 7 13 0 := Z 0 0 5 (V (U oz7)) (V (U oza))
lemma ozc : Aug 3 5 6 5 6 0 2 := Z 2 2 3 (V o20) (V o3t)
lemma ozd : Aug 5 6 7 7 8 5 4 := Z 4 5 2 (V (U ozc)) (V (U oxf))
lemma oze : Aug 5 7 11 12 21 4 0 := Z 0 5 7 (V (U ozb)) (V ozd)
lemma ozf : Aug 3 5 6 1 4 6 6 := Z 6 0 1 (V (U o6t)) (V o6u)
lemma ozg : Aug 4 5 6 1 4 11 6 := Y 11 0 1 (U oe8) (U osl)
lemma ozh : Aug 5 6 7 2 17 12 3 := Z 3 1 1 (V (U ozf)) (V (U ozg))
lemma ozi : Aug 2 4 6 0 4 4 4 := Y 4 0 0 o16 o16
lemma ozj : Aug 3 4 6 0 4 9 4 := X 4 0 0 oit ozi
lemma ozk : Aug 3 6 6 0 4 7 9 := Z 9 0 0 (V (U o13)) (V ozj)
lemma ozl : Aug 4 6 6 2 2 8 10 := Z 10 1 1 (V (U obf)) (V (U obf))
lemma ozm : Aug 6 6 7 2 17 17 2 := Z 2 0 2 (V (U ozk)) (U (V (U ozl)))
lemma ozn : Aug 6 7 11 4 29 5 15 := Z 15 2 2 (V (U ozh)) (V ozm)
lemma ozo : Aug 7 11 11 16 9 15 17 := Z 17 12 4 (V (U oze)) (V (U ozn))
lemma ozp : Aug 3 3 6 0 4 4 5 := Z 5 0 0 o3p (U o3p)
lemma ozq : Aug 6 6 7 2 4 16 14 := Z 14 0 2 (V (U ov1)) (V (U opl))
lemma ozr : Aug 3 6 6 0 6 6 9 := Z 9 0 0 (V (U o17)) (V ozj)
lemma ozs : Aug 4 4 6 2 3 9 4 := Z 4 1 1 (V (U obv)) (V (U oa9))
lemma ozt : Aug 4 6 6 3 3 7 8 := Z 8 1 2 (V (U obh)) (V ozs)
lemma ozu : Aug 6 6 7 3 14 16 3 := Z 3 0 3 (V (U ozr)) (U (V (U ozt)))
lemma ozv : Aug 3 3 4 0 4 4 3 := X 4 0 0 o50 o7c
lemma ozw : Aug 3 4 6 1 9 4 3 := Z 3 0 1 (V ozv) (V (U o5t))
lemma ozx : Aug 3 6 7 4 15 3 1 := Z 1 3 1 (V (U oyj)) (V ozw)
lemma ozy : Aug 4 4 6 0 2 10 8 := Z 8 0 0 (V (U o4b)) (V (U obd))
lemma ozz : Aug 4 6 7 0 19 13 2 := Z 2 0 0 (V (U o18)) (V (U ozy))
lemma o100 : Aug 6 7 7 4 16 3 15 := Z 15 4 0 (V (U ozx)) (V (U ozz))
lemma o101 : Aug 6 7 13 7 30 6 12 := Z 12 3 4 (V ozu) o100
lemma o102 : Aug 1 3 3 0 1 0 3 := matrix_leaf (by decide)
lemma o103 : Aug 3 3 6 0 3 11 2 := X 3 0 0 obn o35
lemma o104 : Aug 3 6 7 2 15 3 5 := Z 5 0 2 (V (U oqm)) (V ooa)
lemma o105 : Aug 6 7 7 5 6 12 12 := Z 12 2 3 (V (U o104)) (V (U otu))
lemma o106 : Aug 3 6 7 2 16 6 2 := Z 2 0 2 (V (U oz2)) (V or9)
lemma o107 : Aug 4 6 7 2 16 10 2 := Z 2 0 2 (V (U ozj)) (V (U obu))
lemma o108 : Aug 6 7 7 4 16 4 14 := Z 14 2 2 (V (U o106)) (V (U o107))
lemma o109 : Aug 1 2 7 0 4 5 0 := matrix_leaf (by decide)
lemma o10a : Aug 2 2 7 1 3 3 1 := Z 1 0 1 o15 (U oa)
lemma o10b : Aug 2 3 7 1 8 3 1 := Y 3 0 1 (U o109) o10a
lemma o10c : Aug 3 3 7 1 7 8 1 := Y 8 0 1 (U ohl) (U o10b)
lemma o10d : Aug 3 4 7 1 11 8 1 := Z 1 0 1 (V (U o6n)) (V obv)
lemma o10e : Aug 3 7 7 2 18 2 7 := Z 7 1 1 (V o10c) (V o10d)
lemma o10f : Aug 3 4 7 3 7 5 1 := Z 1 1 2 (V (U o5t)) (V om)
lemma o10g : Aug 4 7 7 5 15 3 5 := Z 5 3 2 (V (U o10f)) (V (U orv))
lemma o10h : Aug 7 7 7 7 5 12 13 := Z 13 2 5 (V (U o10e)) (V (U o10g))
lemma o10i : Aug 7 7 13 11 9 26 9 := Z 9 4 7 (V (U o108)) o10h
lemma o10j : Aug 2 6 6 1 12 2 4 := Z 4 0 1 (V omd) (V oo5)
lemma o10k : Aug 4 6 6 5 8 3 4 := Z 4 2 3 (V (U oqi)) (V otx)
lemma o10l : Aug 6 6 6 6 6 7 7 := Z 7 1 5 (V (U o10j)) (U (V (U o10k)))
lemma o10m : Aug 1 6 6 0 12 0 4 := matrix_leaf (by decide)
lemma o10n : Aug 2 6 6 3 9 0 3 := Y 0 1 2 (U omf) oo9
lemma o10o : Aug 3 6 6 3 9 3 4 := X 9 0 3 o10m (V o10n)
lemma o10p : Aug 4 4 6 2 5 7 4 := Z 4 1 1 (V (U oa9)) (V (U orm))
lemma o10q : Aug 4 6 6 3 9 5 6 := Z 6 1 2 (V (U oo5)) (V o10p)
lemma o10r : Aug 6 6 7 6 8 10 6 := Z 6 3 3 (V (U o10o)) (V (U o10q))
lemma o10s : Aug 6 6 13 12 15 17 0 := Z 0 6 6 (V (U o10l)) o10r
lemma o10t : Aug 3 6 6 3 11 2 4 := Y 2 0 3 okw (U oyj)
lemma o10u : Aug 6 6 7 4 5 14 10 := Z 10 3 1 (V (U o10t)) (V (U oth))
lemma o10v : Aug 3 3 6 3 2 4 1 := Z 1 1 2 (V (U o5n)) o6j
lemma o10w : Aug 3 6 7 5 8 3 2 := Z 2 3 2 (V o10v) (V ooa)
lemma o10x : Aug 3 4 6 0 2 6 7 := Z 7 0 0 (V o4f) (V o4f)
lemma o10y : Aug 4 4 6 0 2 7 10 := Z 10 0 0 (V (U oae)) ocy
lemma o10z : Aug 4 6 7 0 13 17 2 := Z 2 0 0 (V (U o10x)) (V (U o10y))
lemma o110 : Aug 6 7 7 5 20 4 8 := Z 8 5 0 (V (U o10w)) (V (U o10z))
lemma o111 : Aug 6 7 13 9 34 18 0 := Z 0 4 5 (V (U o10u)) (V o110)
lemma o112 : Aug 6 13 13 21 51 0 6 := Z 6 12 9 (V (U o10s)) (V o111)
lemma o113 : Aug 3 6 6 3 7 3 5 := Y 3 0 3 oz1 ov4
lemma o114 : Aug 2 4 6 1 12 2 1 := Z 1 0 1 (V oh8) (V or)
lemma o115 : Aug 4 6 6 2 8 3 11 := Z 11 1 1 (V (U o114)) (V ovj)
lemma o116 : Aug 6 6 7 5 6 16 5 := Z 5 3 2 (V (U o113)) (V (U o115))
lemma o117 : Aug 1 2 7 0 6 4 0 := matrix_leaf (by decide)
lemma o118 : Aug 2 2 7 0 1 6 2 := Z 2 0 0 o10 o2k
lemma o119 : Aug 2 3 7 0 5 6 2 := Y 6 0 0 (U o117) o118
lemma o11a : Aug 3 4 7 5 8 0 0 := Z 0 3 2 (V oz8) o4c
lemma o11b : Aug 3 6 7 5 14 0 2 := Y 0 0 5 (U o119) o11a
lemma o11c : Aug 4 6 7 1 18 10 3 := Z 3 0 1 (V (U ozj)) (V (U oo4))
lemma o11d : Aug 6 7 7 6 10 5 13 := Z 13 5 1 (V (U o11b)) (V (U o11c))
lemma o11e : Aug 6 7 13 11 26 18 0 := Z 0 5 6 (V (U o116)) (V o11d)
lemma o11f : Aug 3 6 7 0 22 3 6 := Z 6 0 0 (V (U ov3)) (V ow7)
lemma o11g : Aug 2 4 6 0 8 5 2 := Y 5 0 0 omd omd
lemma o11h : Aug 3 4 6 0 8 9 2 := X 8 0 0 oll o11g
lemma o11i : Aug 4 4 4 0 2 4 10 := Z 10 0 0 (V (U oae)) (V (U oae))
lemma o11j : Aug 4 4 6 0 8 13 2 := Z 2 0 0 (U (V (U o52))) (V (U o11i))
lemma o11k : Aug 4 6 7 0 22 4 8 := Z 8 0 0 (V (U o11h)) (V (U o11j))
lemma o11l : Aug 6 7 7 0 7 14 22 := Z 22 0 0 (V (U o11f)) (V (U o11k))
lemma o11m : Aug 3 3 7 0 9 12 0 := X 9 0 0 ohl ohm
lemma o11n : Aug 3 4 7 3 8 6 0 := Z 0 1 2 (V (U ojj)) (V ok1)
lemma o11o : Aug 3 7 7 3 20 0 6 := Z 6 0 3 (V (U o11m)) (V o11n)
lemma o11p : Aug 4 7 7 4 19 0 8 := Z 8 0 4 (V (U oib)) (V oi3)
lemma o11q : Aug 7 7 7 7 0 14 16 := Z 16 3 4 (V (U o11o)) (V (U o11p))
lemma o11r : Aug 7 7 13 7 30 36 0 := Z 0 0 7 (V (U o11l)) (U (V (U o11q)))
lemma o11s : Aug 7 13 13 18 54 0 19 := Z 19 11 7 (V (U o11e)) (V (U o11r))
lemma o11t : Aug 13 13 13 39 0 25 33 := Z 33 21 18 (V (U o112)) (V (U o11s))
lemma m1jb : M 1 3 2 0 2 0 1 1 2 0 0 := P (by decide)
lemma m1jc : M 2 1 2 0 1 0 0 1 3 0 0 := Q (by decide)
lemma m1jd : M 1 2 2 0 1 0 1 1 3 1 0 := P (by decide)
lemma m1je : M 1 2 2 0 1 0 1 1 4 1 0 := P (by decide)
lemma m1jf : M 2 2 2 0 1 0 2 1 3 1 0 := I 1 0 0 m1jd m1je
lemma m1jg : M 2 3 2 0 2 0 2 1 3 0 0 := J 0 0 0 m1jc m1jf
lemma m1jh : M 3 3 2 0 2 0 3 1 2 0 0 := I 2 0 0 m1jb m1jg
lemma m1ji : M 3 3 4 0 2 4 3 1 2 0 0 := K 3 0 0 m1jh (N 1 2 0 2 (V (U o3r)))
lemma m1jj : M 5 3 4 0 2 4 5 1 0 0 0 := I 2 0 0 mdw m1ji
lemma m1jk : M 2 1 4 0 2 2 0 1 0 3 0 := Q (by decide)
lemma m1jl : M 2 1 4 0 0 2 1 1 0 4 0 := Q (by decide)
lemma m1jm : M 2 1 4 0 2 2 0 1 0 5 0 := Q (by decide)
lemma m1jn : M 2 2 4 0 2 2 1 1 0 4 0 := J 2 0 0 m1jl m1jm
lemma m1jo : M 2 3 4 0 4 2 1 1 0 3 0 := J 2 0 0 m1jk m1jn
lemma m1jp : M 5 3 4 1 3 3 5 1 0 3 0 := I 3 0 1 m1jo (N 1 2 3 0 (U oct))
lemma m1jq : M 5 6 4 1 5 3 10 1 0 0 0 := J 3 0 1 m1jj m1jp
lemma m1jr : M 1 3 4 1 4 0 0 1 5 0 0 := P (by decide)
lemma m1js : M 2 1 4 0 2 2 0 1 6 0 0 := Q (by decide)
lemma m1jt : M 1 2 4 0 3 0 1 1 6 1 0 := P (by decide)
lemma m1ju : M 1 2 4 0 3 2 0 1 7 1 0 := P (by decide)
lemma m1jv : M 2 2 4 0 3 2 1 1 6 1 0 := I 3 0 0 m1jt m1ju
lemma m1jw : M 2 3 4 0 5 2 1 1 6 0 0 := J 2 0 0 m1js m1jv
lemma m1jx : M 3 3 4 1 4 2 1 1 5 0 0 := I 4 1 0 m1jr m1jw
lemma m1jy : M 3 6 4 1 5 2 7 1 5 0 0 := J 2 1 0 m1jx (N 1 5 3 0 oi7)
lemma m1jz : M 1 3 2 0 2 0 1 1 8 0 0 := P (by decide)
lemma m1k0 : M 2 1 2 0 1 0 0 1 9 0 0 := Q (by decide)
lemma m1k1 : M 1 2 2 0 1 0 1 1 9 1 0 := P (by decide)
lemma m1k2 : M 2 2 2 0 1 0 2 1 9 1 0 := I 1 0 0 m1k1 m8l
lemma m1k3 : M 2 3 2 0 2 0 2 1 9 0 0 := J 0 0 0 m1k0 m1k2
lemma m1k4 : M 3 3 2 0 2 0 3 1 8 0 0 := I 2 0 0 m1jz m1k3
lemma m1k5 : M 3 3 4 0 4 2 3 1 8 0 0 := K 3 0 0 m1k4 (N 1 8 0 2 (V (U o1b)))
lemma m1k6 : M 3 6 4 0 6 2 9 1 8 0 0 := J 2 0 0 m1k5 (N 1 8 3 0 oyw)
lemma m1k7 : M 6 6 4 1 5 4 16 1 5 0 0 := I 5 1 0 m1jy m1k6
lemma m1k8 : M 11 6 4 2 4 7 26 1 0 0 0 := I 4 1 1 m1jq m1k7
lemma m1k9 : M 2 1 2 0 0 0 1 1 0 6 0 := Q (by decide)
lemma m1ka : M 2 3 2 0 0 0 3 1 0 6 0 := J 0 0 0 m1k9 m1fq
lemma m1kb : M 2 3 4 0 3 0 3 1 0 6 0 := K 3 0 0 m1ka (N 1 0 6 2 (V of))
lemma m1kc : M 5 3 4 2 1 3 5 1 0 6 0 := I 1 0 2 m1kb (N 1 2 6 0 o6j)
lemma m1kd : M 1 2 2 0 0 0 0 1 0 9 0 := P (by decide)
lemma m1ke : M 2 2 2 0 0 2 0 1 0 9 0 := I 0 0 0 m1kd (N 1 1 9 0 (V o1))
lemma m1kf : M 2 2 4 0 4 2 0 1 0 9 0 := K 0 0 0 m1ke (N 1 0 9 2 (U (V o8)))
lemma m1kg : M 1 2 2 0 0 0 0 1 0 11 0 := P (by decide)
lemma m1kh : M 2 2 2 0 0 2 0 1 0 11 0 := I 0 0 0 m1kg (N 1 1 11 0 (V o1))
lemma m1ki : M 2 2 4 0 4 2 0 1 0 11 0 := K 0 0 0 m1kh (N 1 0 11 2 (U (V o8)))
lemma m1kj : M 2 4 4 0 8 2 0 1 0 9 0 := J 2 0 0 m1kf m1ki
lemma m1kk : M 5 4 4 2 6 3 2 1 0 9 0 := I 6 0 2 m1kj (N 1 2 9 0 o7d)
lemma m1kl : M 5 7 4 4 7 1 7 1 0 6 0 := J 1 2 2 m1kc m1kk
lemma m1km : M 11 7 4 7 4 2 24 1 0 6 0 := I 4 4 3 m1kl (N 1 5 6 0 (V (U oyx)))
lemma m1kn : M 11 13 4 9 8 0 50 1 0 0 0 := J 0 2 7 m1k8 m1km
lemma m1ko : M 2 1 3 0 0 0 1 1 0 0 6 := Q (by decide)
lemma m1kp : M 2 2 1 0 1 0 1 1 0 1 6 := R (by decide)
lemma m1kq : M 2 2 3 0 3 0 1 1 0 1 6 := K 1 0 0 m1kp m5u
lemma m1kr : M 2 3 3 0 3 0 2 1 0 0 6 := J 0 0 0 m1ko m1kq
lemma m1ks : M 2 3 5 0 5 0 2 1 0 0 4 := K 2 0 0 me3 m1kr
lemma m1kt : M 5 3 5 1 4 3 5 1 0 0 4 := I 4 0 1 m1ks (N 1 2 0 4 (U osc))
lemma m1ku : M 5 6 5 2 8 2 12 1 0 0 4 := J 2 1 1 m1kt (N 1 0 3 4 (U osd))
lemma m1kv : M 2 1 2 0 0 0 1 1 0 0 9 := Q (by decide)
lemma m1kw : M 2 2 2 0 2 0 1 1 0 1 9 := I 2 0 0 m2x (N 1 1 1 9 o4)
lemma m1kx : M 2 3 2 0 2 0 2 1 0 0 9 := J 0 0 0 m1kv m1kw
lemma m1ky : M 5 3 2 1 1 1 5 1 0 0 9 := I 1 0 1 m1kx (N 1 2 0 9 (V (U o5n)))
lemma m1kz : M 5 6 2 2 2 0 12 1 0 0 9 := J 0 1 1 m1ky (N 1 0 3 9 (U (V (U om2))))
lemma m1l0 : M 2 1 2 0 0 0 1 1 0 0 11 := Q (by decide)
lemma m1l1 : M 2 2 2 0 2 0 1 1 0 1 11 := I 2 0 0 m3z (N 1 1 1 11 o4)
lemma m1l2 : M 2 3 2 0 2 0 2 1 0 0 11 := J 0 0 0 m1l0 m1l1
lemma m1l3 : M 2 1 2 0 0 0 1 1 0 0 13 := Q (by decide)
lemma m1l4 : M 1 2 2 0 2 0 0 1 0 1 13 := P (by decide)
lemma m1l5 : M 2 2 2 0 2 0 1 1 0 1 13 := I 2 0 0 m1l4 (N 1 1 1 13 o4)
lemma m1l6 : M 2 3 2 0 2 0 2 1 0 0 13 := J 0 0 0 m1l3 m1l5
lemma m1l7 : M 2 3 4 0 4 0 2 1 0 0 11 := K 2 0 0 m1l2 m1l6
lemma m1l8 : M 2 6 4 0 10 0 5 1 0 0 11 := J 0 0 0 m1l7 (N 1 0 3 11 ox)
lemma m1l9 : M 5 6 4 0 10 1 14 1 0 0 11 := I 10 0 0 m1l8 (N 1 2 0 11 (V otn))
lemma m1la : M 5 6 6 2 12 1 12 1 0 0 9 := K 12 2 0 m1kz m1l9
lemma m1lb : M 5 6 11 4 20 3 10 1 0 0 4 := K 10 2 2 m1ku m1la
lemma m1lc : M 11 6 11 9 15 16 19 1 0 0 4 := I 15 4 5 m1lb (N 1 5 0 4 (U oz6))
lemma m1ld : M 11 13 11 25 32 0 34 1 0 0 4 := J 0 9 16 m1lc (N 1 0 6 4 (U (V ozo)))
lemma m1le : M 11 13 15 34 40 0 25 1 0 0 0 := K 25 9 25 m1kn m1ld
lemma m1lf : M 2 1 2 0 0 0 1 1 0 0 15 := Q (by decide)
lemma m1lg : M 1 2 2 0 2 0 0 1 0 1 15 := P (by decide)
lemma m1lh : M 2 2 2 0 2 0 1 1 0 1 15 := I 2 0 0 m1lg (N 1 1 1 15 o4)
lemma m1li : M 2 3 2 0 2 0 2 1 0 0 15 := J 0 0 0 m1lf m1lh
lemma m1lj : M 2 1 3 0 0 0 1 1 0 0 17 := Q (by decide)
lemma m1lk : M 2 2 1 0 1 0 1 1 0 1 17 := R (by decide)
lemma m1ll : M 2 2 3 0 3 0 1 1 0 1 17 := K 1 0 0 m1lk mg5
lemma m1lm : M 2 3 3 0 3 0 2 1 0 0 17 := J 0 0 0 m1lj m1ll
lemma m1ln : M 2 3 5 0 5 0 2 1 0 0 15 := K 2 0 0 m1li m1lm
lemma m1lo : M 5 3 5 1 4 3 5 1 0 0 15 := I 4 0 1 m1ln (N 1 2 0 15 (U osc))
lemma m1lp : M 5 6 5 2 8 2 12 1 0 0 15 := J 2 1 1 m1lo (N 1 0 3 15 (U osd))
lemma m1lq : M 5 3 2 1 1 1 5 1 0 0 20 := I 1 0 1 ma2 (N 1 2 0 20 (V (U o5n)))
lemma m1lr : M 5 6 2 2 2 0 12 1 0 0 20 := J 0 1 1 m1lq (N 1 0 3 20 (U (V (U om2))))
lemma m1ls : M 2 1 2 0 0 0 1 1 0 0 22 := Q (by decide)
lemma m1lt : M 1 2 2 0 2 0 0 1 0 1 22 := P (by decide)
lemma m1lu : M 2 2 2 0 2 0 1 1 0 1 22 := I 2 0 0 m1lt (N 1 1 1 22 o4)
lemma m1lv : M 2 3 2 0 2 0 2 1 0 0 22 := J 0 0 0 m1ls m1lu
lemma m1lw : M 2 1 2 0 0 0 1 1 0 0 24 := Q (by decide)
lemma m1lx : M 1 2 2 0 2 0 0 1 0 1 24 := P (by decide)
lemma m1ly : M 2 2 2 0 2 0 1 1 0 1 24 := I 2 0 0 m1lx (N 1 1 1 24 o4)
lemma m1lz : M 2 3 2 0 2 0 2 1 0 0 24 := J 0 0 0 m1lw m1ly
lemma m1m0 : M 2 3 4 0 4 0 2 1 0 0 22 := K 2 0 0 m1lv m1lz
lemma m1m1 : M 2 6 4 0 10 0 5 1 0 0 22 := J 0 0 0 m1m0 (N 1 0 3 22 ox)
lemma m1m2 : M 5 6 4 0 10 1 14 1 0 0 22 := I 10 0 0 m1m1 (N 1 2 0 22 (V otn))
lemma m1m3 : M 5 6 6 2 12 1 12 1 0 0 20 := K 12 2 0 m1lr m1m2
lemma m1m4 : M 5 6 11 4 20 3 10 1 0 0 15 := K 10 2 2 m1lp m1m3
lemma m1m5 : M 11 6 11 9 15 16 19 1 0 0 15 := I 15 4 5 m1m4 (N 1 5 0 15 (U oz6))
lemma m1m6 : M 11 13 11 25 32 0 34 1 0 0 15 := J 0 9 16 m1m5 (N 1 0 6 15 (U (V ozo)))
lemma m1m7 : M 11 13 26 59 72 0 0 1 0 0 0 := K 0 34 25 m1le m1m6
lemma m1m8 : M 2 1 3 0 1 1 0 0 0 0 0 := Q (by decide)
lemma m1m9 : M 2 2 1 0 1 0 1 0 0 1 0 := R (by decide)
lemma m1ma : M 1 2 2 0 1 1 0 0 0 1 1 := P (by decide)
lemma m1mb : M 1 2 2 0 1 0 1 0 1 1 1 := P (by decide)
lemma m1mc : M 2 2 2 0 1 1 1 0 0 1 1 := I 1 0 0 m1ma m1mb
lemma m1md : M 2 2 3 0 2 1 1 0 0 1 0 := K 1 0 0 m1m9 m1mc
lemma m1me : M 2 3 3 0 3 1 1 0 0 0 0 := J 1 0 0 m1m8 m1md
lemma m1mf : M 3 3 3 1 2 1 1 0 0 0 0 := I 2 0 1 m1me msl
lemma m1mg : M 3 3 6 1 8 2 1 0 0 0 0 := K 1 1 0 m1mf (N 0 0 0 3 (U (V o7k)))
lemma m1mh : M 3 6 6 1 11 2 7 0 0 0 0 := J 2 1 0 m1mg (N 0 0 3 0 obo)
lemma m1mi : M 1 3 3 1 2 0 0 0 3 0 0 := P (by decide)
lemma m1mj : M 2 1 3 0 1 2 0 0 4 0 0 := Q (by decide)
lemma m1mk : M 1 2 2 1 0 0 0 0 4 1 1 := P (by decide)
lemma m1ml : M 2 2 2 1 0 0 1 0 4 1 1 := I 0 1 0 m1mk mho
lemma m1mm : M 2 2 3 2 0 0 0 0 4 1 0 := K 0 1 1 (N 0 4 1 0 (V (U o5))) m1ml
lemma m1mn : M 2 3 3 2 1 0 0 0 4 0 0 := J 0 0 2 m1mj m1mm
lemma m1mo : M 3 3 3 3 0 0 0 0 3 0 0 := I 0 1 2 m1mi m1mn
lemma m1mp : M 3 3 6 3 5 1 0 0 3 0 0 := K 0 3 0 m1mo (N 0 3 0 3 (U (V o3p)))
lemma m1mq : M 3 6 6 3 9 1 5 0 3 0 0 := J 1 3 0 m1mp (N 0 3 3 0 ozp)
lemma m1mr : M 6 6 6 4 8 3 12 0 0 0 0 := I 8 1 3 m1mh m1mq
lemma m1ms : M 6 6 13 6 24 7 10 0 0 0 0 := K 10 4 2 m1mr (N 0 0 0 6 (U ozq))
lemma m1mt : M 6 13 13 13 54 0 22 0 0 0 0 := J 0 6 7 m1ms (N 0 0 6 0 o101)
lemma m1mu : M 3 2 1 0 0 0 3 0 6 0 1 := R (by decide)
lemma m1mv : M 3 2 2 1 0 0 2 0 6 0 1 := K 2 0 1 m1mu (N 0 6 0 2 (U (V (U oh))))
lemma m1mw : M 3 2 3 1 0 0 2 0 6 0 0 := K 2 0 1 mmz m1mv
lemma m1mx : M 3 3 3 1 0 0 5 0 6 0 0 := J 0 1 0 m1mw (N 0 6 2 0 (U o102))
lemma m1my : M 3 3 6 1 1 2 5 0 6 0 0 := K 5 1 0 m1mx (N 0 6 0 3 o7k)
lemma m1mz : M 3 6 6 1 12 2 7 0 6 0 0 := J 2 1 0 m1my (N 0 6 3 0 (U o103))
lemma m1n0 : M 2 2 1 0 0 0 2 0 9 0 0 := R (by decide)
lemma m1n1 : M 2 2 1 0 0 0 2 0 9 0 1 := R (by decide)
lemma m1n2 : M 2 2 2 0 0 0 2 0 9 0 0 := K 2 0 0 m1n0 m1n1
lemma m1n3 : M 2 3 2 0 0 0 4 0 9 0 0 := J 0 0 0 m1n2 (N 0 9 2 0 (U o1))
lemma m1n4 : M 2 1 2 0 0 2 0 0 11 0 0 := Q (by decide)
lemma m1n5 : M 2 1 2 0 0 2 0 0 11 1 0 := Q (by decide)
lemma m1n6 : M 2 2 2 0 0 2 1 0 11 1 0 := J 2 0 0 m1n5 (N 0 11 2 0 (U o4))
lemma m1n7 : M 2 3 2 0 0 2 1 0 11 0 0 := J 2 0 0 m1n4 m1n6
lemma m1n8 : M 4 3 2 0 0 2 5 0 9 0 0 := I 0 0 0 m1n3 m1n7
lemma m1n9 : M 4 3 6 2 3 4 3 0 9 0 0 := K 3 0 2 m1n8 (N 0 9 0 2 (U o3g))
lemma m1na : M 4 6 6 3 10 3 6 0 9 0 0 := J 3 2 1 m1n9 (N 0 9 3 0 (U osj))
lemma m1nb : M 7 6 6 4 9 5 13 0 6 0 0 := I 9 1 3 m1mz m1na
lemma m1nc : M 7 6 13 9 21 11 8 0 6 0 0 := K 8 4 5 m1nb (N 0 6 0 6 (U o105))
lemma m1nd : M 7 13 13 20 47 0 17 0 6 0 0 := J 0 9 11 m1nc (N 0 6 6 0 (U o10i))
lemma m1ne : M 13 13 13 33 34 0 39 0 0 0 0 := I 34 13 20 m1mt m1nd
lemma m1nf : M 13 13 26 72 59 0 0 0 0 0 0 := K 0 33 39 m1ne (N 0 0 0 13 (U o11t))
lemma leaf44 : Aug 13 24 26 133 0 0 0 := (U (combine (by decide) m1m7 m1nf))
lemma o11u : Aug 4 4 7 3 0 6 7 := Z 7 1 2 (V (U o9j)) ocr
lemma o11v : Aug 2 3 4 0 6 3 1 := X 6 0 0 o1s o47
lemma o11w : Aug 3 3 4 0 5 6 1 := Y 6 0 0 (U o47) (U o11v)
lemma o11x : Aug 4 7 7 3 16 3 9 := Z 9 1 2 (V (U o10d)) (V orv)
lemma o11y : Aug 4 4 6 2 4 5 6 := Z 6 0 2 (V (U obd)) (U (V (U o7d)))
lemma o11z : Aug 4 6 7 3 12 9 3 := Z 3 1 2 (V (U osj)) (V (U o11y))
lemma o120 : Aug 4 7 12 6 24 6 6 := Z 6 3 3 (V o11z) (V o11z)
lemma o121 : Aug 3 4 5 2 3 4 3 := Z 3 0 2 (V (U o3f)) (V o6j)
lemma o122 : Aug 2 4 6 2 4 2 2 := Y 2 1 1 omf omf
lemma o123 : Aug 3 4 6 2 4 2 5 := X 4 0 2 oio o122
lemma o124 : Aug 4 5 6 2 5 4 9 := Y 4 0 2 (U oiq) (U o123)
lemma o125 : Aug 2 4 6 0 14 2 2 := Z 2 0 0 (V oh8) (V oh8)
lemma o126 : Aug 4 4 4 0 3 3 10 := Z 10 0 0 (U (V (U oae))) (V (U oae))
lemma o127 : Aug 4 4 6 1 5 13 2 := Z 2 1 0 (V (U o4s)) (V o126)
lemma o128 : Aug 4 6 6 1 7 4 13 := Z 13 0 1 (V (U o125)) (V o127)
lemma o129 : Aug 3 5 6 1 5 3 8 := Z 8 0 1 (V o8b) (V ofl)
lemma o12a : Aug 4 4 5 2 2 10 2 := Z 2 0 2 (V (U ofq)) (V (U om))
lemma o12b : Aug 4 5 6 3 3 3 9 := Z 9 1 2 (V (U ohe)) (V o12a)
lemma o12c : Aug 5 6 7 4 6 17 2 := Z 2 1 3 (V (U o129)) (V (U o12b))
lemma o12d : Aug 6 6 7 4 6 13 10 := Z 10 3 1 (V (U oz4)) (V (U oth))
lemma o12e : Aug 6 7 11 8 30 12 2 := Z 2 4 4 (V (U o12c)) (V (U o12d))
lemma o12f : Aug 3 3 6 0 1 5 6 := Z 6 0 0 o8l o7k
lemma o12g : Aug 3 5 6 1 10 0 8 := Y 0 1 0 (U o38) (U o12f)
lemma o12h : Aug 5 6 7 3 8 11 8 := Z 8 1 2 (V (U o12g)) (V (U oxf))
lemma o12i : Aug 3 3 6 0 4 10 2 := Z 2 0 0 (V o7k) (V (U o5j))
lemma o12j : Aug 3 3 6 1 4 9 1 := Z 1 0 1 (V o7k) (V (U o5o))
lemma o12k : Aug 3 6 6 1 8 3 9 := Z 9 0 1 (V o12i) (V o12j)
lemma o12l : Aug 3 4 6 2 10 2 2 := Z 2 1 1 (V (U o5t)) (V (U o5t))
lemma o12m : Aug 4 6 6 3 6 4 9 := Z 9 1 2 (V (U osl)) (V (U o12l))
lemma o12n : Aug 6 6 7 4 7 18 5 := Z 5 1 3 (V (U o12k)) (V (U o12m))
lemma o12o : Aug 6 7 11 7 29 13 4 := Z 4 3 4 (V (U o12h)) (V (U o12n))
lemma o12p : Aug 3 5 6 2 3 3 7 := Z 7 0 2 (V o8b) (V oko)
lemma o12q : Aug 5 6 7 4 11 14 1 := Z 1 2 2 (V (U o12p)) (V (U oab))
lemma o12r : Aug 4 6 6 5 5 4 5 := Z 5 2 3 (V (U oti)) (V (U oc9))
lemma o12s : Aug 6 6 7 8 7 10 2 := Z 2 3 5 (V (U o113)) (V (U o12r))
lemma o12t : Aug 6 7 11 12 24 3 3 := Z 3 4 8 (V (U o12q)) (V (U o12s))
lemma o12u : Aug 7 11 12 19 16 7 17 := Z 17 7 12 (V (U o12o)) (V (U o12t))
lemma o12v : Aug 3 5 6 2 7 3 5 := Z 5 0 2 (V (U o6t)) (V ok2)
lemma o12w : Aug 4 5 6 5 4 3 4 := Z 4 1 4 (V (U okk)) (V (U oz9))
lemma o12x : Aug 5 6 7 7 6 9 2 := Z 2 2 5 (V (U o12v)) (V (U o12w))
lemma o12y : Aug 3 6 6 0 6 4 11 := Z 11 0 0 (V o103) (V o103)
lemma o12z : Aug 4 6 6 3 3 6 9 := Z 9 0 3 (V (U obe)) (V (U od4))
lemma o130 : Aug 6 6 7 3 10 20 3 := Z 3 0 3 (V (U o12y)) (V (U o12z))
lemma o131 : Aug 6 7 11 10 29 5 3 := Z 3 7 3 (V (U o12x)) (V (U o130))
lemma o132 : Aug 3 5 7 2 15 4 2 := Z 2 1 1 (V (U osc)) (V okc)
lemma o133 : Aug 4 5 7 2 15 2 6 := Z 6 1 1 (V (U ojt)) (V (U oha))
lemma o134 : Aug 5 7 7 4 6 8 13 := Z 13 2 2 (V (U o132)) (V (U o133))
lemma o135 : Aug 3 6 7 1 21 7 1 := Z 1 0 1 (V (U om0)) (V obf)
lemma o136 : Aug 6 7 7 2 8 10 20 := Z 20 1 1 (V (U o135)) (V (U owd))
lemma o137 : Aug 7 7 11 6 18 33 4 := Z 4 4 2 (V (U o134)) (V (U o136))
lemma o138 : Aug 7 11 13 16 23 7 23 := Z 23 10 6 (V (U o131)) (V o137)
lemma o139 : Aug 3 5 6 2 5 3 6 := Y 3 2 0 (U okv) o12f
lemma o13a : Aug 5 6 7 4 7 15 3 := Z 3 2 2 (V (U o139)) (V (U o124))
lemma o13b : Aug 4 6 6 1 13 4 9 := Z 9 0 1 (V (U otn)) (V (U ozw))
lemma o13c : Aug 6 6 7 4 7 12 10 := Z 10 3 1 (V (U oz4)) (V (U o13b))
lemma o13d : Aug 6 7 11 8 27 13 3 := Z 3 4 4 (V (U o13a)) (V (U o13c))
lemma o13e : Aug 2 2 7 2 2 3 0 := Z 0 1 1 o1g oa
lemma o13f : Aug 2 5 7 3 11 1 1 := Y 1 2 1 (U o13e) o10b
lemma o13g : Aug 2 4 5 0 8 1 4 := Y 1 0 0 (U o7x) (U o7x)
lemma o13h : Aug 4 5 5 4 3 4 4 := Z 4 0 4 (V (U o13g)) (V (U o1w))
lemma o13i : Aug 5 5 7 7 7 7 0 := Z 0 3 4 (V (U og6)) (V (U o13h))
lemma o13j : Aug 5 7 7 10 8 1 4 := Z 4 3 7 (V (U o13f)) (V o13i)
lemma o13k : Aug 3 4 6 1 13 4 1 := Z 1 0 1 (V (U o2z)) (V oaf)
lemma o13l : Aug 3 6 7 4 17 2 1 := Z 1 3 1 (V (U o10v)) (V o13k)
lemma o13m : Aug 2 4 6 0 2 5 4 := Y 5 0 0 opg opg
lemma o13n : Aug 4 5 6 1 15 1 7 := Z 7 0 1 (V (U ovo)) (V (U ojt))
lemma o13o : Aug 4 6 7 1 20 11 1 := Z 1 0 1 (V (U o13m)) (V o13n)
lemma o13p : Aug 6 7 7 5 13 2 16 := Z 16 4 1 (V (U o13l)) (V (U o13o))
lemma o13q : Aug 7 7 11 15 3 20 3 := Z 3 10 5 (V (U o13j)) (V (U o13p))
lemma o13r : Aug 7 11 13 23 16 6 12 := Z 12 8 15 (V (U o13d)) (V o13q)
lemma o13s : Aug 11 13 14 39 13 35 0 := Z 0 16 23 (V (U o138)) (V (U o13r))
lemma m1ng : M 4 1 4 0 0 2 3 1 0 3 0 := Q (by decide)
lemma m1nh : M 2 1 2 0 0 0 1 1 0 4 0 := Q (by decide)
lemma m1ni : M 2 3 2 0 0 0 3 1 0 4 0 := J 0 0 0 m1nh myy
lemma m1nj : M 2 3 4 0 3 0 3 1 0 4 0 := K 3 0 0 m1ni (N 1 0 4 2 (V of))
lemma m1nk : M 4 3 4 0 3 2 6 1 0 4 0 := I 3 0 0 m1nj (N 1 2 4 0 ogi)
lemma m1nl : M 4 4 4 0 3 2 9 1 0 3 0 := J 2 0 0 m1ng m1nk
lemma m1nm : M 4 4 6 1 4 3 8 1 0 3 0 := K 8 0 1 m1nl (N 1 0 3 4 (V (U oji)))
lemma m1nn : M 4 7 6 1 8 3 12 1 0 0 0 := J 3 0 1 m1by m1nm
lemma m1no : M 2 3 3 0 3 2 0 1 0 0 6 := I 3 0 0 m1h (N 1 1 0 6 (V o1a))
lemma m1np : M 4 3 3 0 3 3 3 1 0 0 6 := I 3 0 0 m1no (N 1 2 0 6 o3o)
lemma m1nq : M 1 3 4 0 4 0 0 1 0 0 9 := P (by decide)
lemma m1nr : M 4 3 4 3 1 3 0 1 0 0 9 := I 1 0 3 m1nq (N 1 1 0 9 o43)
lemma m1ns : M 4 3 7 3 4 6 0 1 0 0 6 := K 0 0 3 m1np m1nr
lemma m1nt : M 4 7 7 6 4 3 7 1 0 0 6 := J 3 3 3 m1ns (N 1 0 3 6 o11u)
lemma m1nu : M 4 7 13 7 12 6 6 1 0 0 0 := K 6 1 6 m1nn m1nt
lemma m1nv : M 4 3 1 0 0 1 6 1 0 7 0 := R (by decide)
lemma m1nw : M 2 1 2 0 0 1 1 1 0 7 1 := Q (by decide)
lemma m1nx : M 1 2 2 0 2 0 0 1 0 8 1 := P (by decide)
lemma m1ny : M 2 2 2 1 1 0 0 1 0 8 1 := I 1 0 1 m1nx (N 1 1 8 1 o5)
lemma m1nz : M 2 3 2 1 1 0 1 1 0 7 1 := J 0 0 1 m1nw m1ny
lemma m1o0 : M 4 3 2 1 1 0 5 1 0 7 1 := I 1 1 0 m1nz (N 1 2 7 1 (V o1l))
lemma m1o1 : M 4 3 3 1 1 1 5 1 0 7 0 := K 5 0 1 m1nv m1o0
lemma m1o2 : M 4 3 6 1 2 6 5 1 0 7 0 := K 5 1 0 m1o1 (N 1 0 7 3 (U (V o11w)))
lemma m1o3 : M 1 4 3 0 4 0 0 1 0 10 0 := P (by decide)
lemma m1o4 : M 4 4 3 1 3 1 5 1 0 10 0 := I 3 0 1 m1o3 (N 1 1 10 0 (V o5t))
lemma m1o5 : M 4 4 6 2 5 5 4 1 0 10 0 := K 4 1 1 m1o4 (N 1 0 10 3 (V (U oa9)))
lemma m1o6 : M 4 7 6 3 7 4 9 1 0 7 0 := J 4 1 2 m1o2 m1o5
lemma m1o7 : M 4 7 13 6 23 7 6 1 0 7 0 := K 6 3 3 m1o6 (N 1 0 7 6 o11x)
lemma m1o8 : M 4 14 13 13 35 0 12 1 0 0 0 := J 0 7 6 m1nu m1o7
lemma m1o9 : M 4 1 3 0 0 3 2 1 0 0 13 := Q (by decide)
lemma m1oa : M 2 2 2 1 1 0 0 1 0 1 14 := I 1 0 1 m9k (N 1 1 1 14 o5)
lemma m1ob : M 2 2 3 1 1 1 0 1 0 1 13 := K 0 0 1 mzm m1oa
lemma m1oc : M 4 2 3 1 1 2 2 1 0 1 13 := I 1 1 0 m1ob (N 1 2 1 13 (U o15))
lemma m1od : M 4 3 3 1 1 2 4 1 0 0 13 := J 2 0 1 m1o9 m1oc
lemma m1oe : M 2 1 3 0 0 0 1 1 0 0 16 := Q (by decide)
lemma m1of : M 2 2 1 0 1 0 1 1 0 1 16 := R (by decide)
lemma m1og : M 1 2 2 0 2 0 0 1 0 1 17 := P (by decide)
lemma m1oh : M 2 2 2 0 2 0 1 1 0 1 17 := I 2 0 0 m1og (N 1 1 1 17 o4)
lemma m1oi : M 2 2 3 0 3 0 1 1 0 1 16 := K 1 0 0 m1of m1oh
lemma m1oj : M 2 3 3 0 3 0 2 1 0 0 16 := J 0 0 0 m1oe m1oi
lemma m1ok : M 4 3 3 0 3 1 5 1 0 0 16 := I 3 0 0 m1oj (N 1 2 0 16 o3o)
lemma m1ol : M 4 3 6 1 4 3 4 1 0 0 13 := K 4 1 0 m1od m1ok
lemma m1om : M 4 7 6 3 11 1 10 1 0 0 13 := J 1 1 2 m1ol (N 1 0 3 13 (U obu))
lemma m1on : M 2 1 2 0 0 0 1 1 0 0 19 := Q (by decide)
lemma m1oo : M 1 2 2 0 2 0 0 1 0 1 19 := P (by decide)
lemma m1op : M 2 2 2 0 2 0 1 1 0 1 19 := I 2 0 0 m1oo (N 1 1 1 19 o4)
lemma m1oq : M 2 3 2 0 2 0 2 1 0 0 19 := J 0 0 0 m1on m1op
lemma m1or : M 4 3 2 0 2 2 3 1 0 0 19 := I 2 0 0 m1oq (N 1 2 0 19 (V (U o15)))
lemma m1os : M 2 1 2 0 0 2 0 1 0 0 21 := Q (by decide)
lemma m1ot : M 2 1 2 0 0 2 0 1 0 1 21 := Q (by decide)
lemma m1ou : M 2 2 2 1 0 1 0 1 0 1 21 := J 1 0 1 m1ot (N 1 0 2 21 (U o5))
lemma m1ov : M 2 3 2 1 0 1 0 1 0 0 21 := J 1 0 1 m1os m1ou
lemma m1ow : M 4 3 2 1 0 3 2 1 0 0 21 := I 0 1 0 m1ov (N 1 2 0 21 (V o15))
lemma m1ox : M 4 3 2 0 2 2 3 1 0 0 23 := I 2 0 0 mgk (N 1 2 0 23 (V (U o15)))
lemma m1oy : M 4 3 4 1 2 5 2 1 0 0 21 := K 2 1 0 m1ow m1ox
lemma m1oz : M 4 3 6 1 4 7 2 1 0 0 19 := K 2 0 1 m1or m1oy
lemma m1p0 : M 4 7 6 3 4 5 10 1 0 0 19 := J 5 1 2 m1oz (N 1 0 3 19 obq)
lemma m1p1 : M 4 7 12 6 15 6 7 1 0 0 13 := K 7 3 3 m1om m1p0
lemma m1p2 : M 4 14 12 12 39 0 13 1 0 0 13 := J 0 6 6 m1p1 (N 1 0 7 13 o120)
lemma m1p3 : M 4 14 25 25 74 0 0 1 0 0 0 := K 0 13 12 m1o8 m1p2
lemma m1p4 : M 5 3 6 2 3 5 4 0 0 0 0 := K 4 0 2 mdh (N 0 0 0 2 (U (V o121)))
lemma m1p5 : M 5 7 6 4 7 3 13 0 0 0 0 := J 3 2 2 m1p4 (N 0 0 3 0 (U o124))
lemma m1p6 : M 2 1 3 0 1 2 0 0 5 0 0 := Q (by decide)
lemma m1p7 : M 1 2 2 1 0 0 0 0 5 1 1 := P (by decide)
lemma m1p8 : M 1 2 2 0 1 0 1 0 6 1 1 := P (by decide)
lemma m1p9 : M 2 2 2 1 0 0 1 0 5 1 1 := I 0 1 0 m1p7 m1p8
lemma m1pa : M 2 2 3 1 0 1 1 0 5 1 0 := K 1 0 1 (N 0 5 1 0 (V (U o4))) m1p9
lemma m1pb : M 2 3 3 1 1 1 1 0 5 0 0 := J 1 0 1 m1p6 m1pa
lemma m1pc : M 2 3 6 2 4 2 0 0 5 0 0 := K 0 1 1 m1pb (N 0 5 0 3 o5n)
lemma m1pd : M 2 2 1 0 0 0 2 0 7 0 0 := R (by decide)
lemma m1pe : M 2 2 1 0 0 0 2 0 7 0 1 := R (by decide)
lemma m1pf : M 2 2 2 0 0 0 2 0 7 0 0 := K 2 0 0 m1pd m1pe
lemma m1pg : M 2 3 2 0 0 0 4 0 7 0 0 := J 0 0 0 m1pf (N 0 7 2 0 (U o1))
lemma m1ph : M 2 2 2 0 0 2 1 0 9 1 0 := J 2 0 0 m19o (N 0 9 2 0 (U o4))
lemma m1pi : M 2 3 2 0 0 2 1 0 9 0 0 := J 2 0 0 m19n m1ph
lemma m1pj : M 4 3 2 0 0 2 5 0 7 0 0 := I 0 0 0 m1pg m1pi
lemma m1pk : M 4 3 6 1 5 3 4 0 7 0 0 := K 4 0 1 m1pj (N 0 7 0 2 (U (V o25)))
lemma m1pl : M 6 3 6 3 3 5 4 0 5 0 0 := I 3 2 1 m1pc m1pk
lemma m1pm : M 6 7 6 4 7 4 17 0 5 0 0 := J 4 3 1 m1pl (N 0 5 3 0 (U o128))
lemma m1pn : M 11 7 6 8 3 7 30 0 0 0 0 := I 3 4 4 m1p5 m1pm
lemma m1po : M 11 7 12 16 5 19 22 0 0 0 0 := K 22 8 8 m1pn (N 0 0 0 6 (U (V (U o12e))))
lemma m1pp : M 11 14 12 35 12 0 39 0 0 0 0 := J 0 16 19 m1po (N 0 0 7 0 (U o12u))
lemma m1pq : M 11 14 25 74 25 0 0 0 0 0 0 := K 0 35 39 m1pp (N 0 0 0 12 (V o13s))
lemma leaf48 : Aug 14 15 25 101 0 0 0 := (U (combine (by decide) m1p3 m1pq))
lemma o13t : Aug 2 4 6 0 10 7 0 := Z 0 0 0 (V o51) (V ox)
lemma o13u : Aug 4 5 6 0 16 10 1 := Y 10 0 0 (U o13t) (U otn)
lemma o13v : Aug 2 5 6 0 15 6 0 := Z 0 0 0 (V o3z) (V o8k)
lemma o13w : Aug 4 5 6 1 14 3 6 := Z 6 0 1 (V (U oqq)) (V (U ody))
lemma o13x : Aug 5 6 6 1 9 6 14 := Z 14 0 1 (V (U o13v)) (V (U o13w))
lemma o13y : Aug 2 4 5 0 9 3 2 := Z 2 0 0 (V (U o2y)) (V o3f)
lemma o13z : Aug 4 5 6 1 6 7 8 := Z 8 0 1 (V (U o13y)) (V oaa)
lemma o140 : Aug 4 5 6 2 5 10 4 := Z 4 0 2 (V (U o7m)) (V (U og0))
lemma o141 : Aug 5 6 8 3 17 12 4 := Z 4 1 2 (V (U o13z)) (V (U o140))
lemma o142 : Aug 4 4 4 0 4 5 7 := X 4 0 0 ode ofr
lemma o143 : Aug 4 4 6 1 5 10 4 := Z 4 1 0 (V (U o6g)) (V o142)
lemma o144 : Aug 4 4 6 2 4 8 4 := Z 4 1 1 (V (U oa9)) (V (U oa9))
lemma o145 : Aug 4 6 8 3 18 8 3 := Z 3 1 2 (V (U o143)) (V (U o144))
lemma o146 : Aug 4 4 6 0 4 11 6 := Z 6 0 0 (V (U oa8)) (V osn)
lemma o147 : Aug 4 6 6 1 7 7 10 := Z 10 1 0 (V (U otf)) (V o146)
lemma o148 : Aug 4 6 6 4 4 6 6 := Z 6 2 2 (V (U or9)) (V (U or9))
lemma o149 : Aug 6 6 8 5 13 16 3 := Z 3 1 4 (V (U o147)) (V (U o148))
lemma o14a : Aug 6 8 10 8 21 6 13 := Z 13 3 5 (V (U o145)) (V o149)
lemma o14b : Aug 4 5 6 2 7 6 6 := Z 6 1 1 (V (U oao)) (V (U ojt))
lemma o14c : Aug 5 6 7 3 12 10 6 := Z 6 1 2 (V (U oua)) (V (U o14b))
lemma o14d : Aug 3 5 6 1 5 9 3 := Z 3 0 1 (V of8) (V (U osc))
lemma o14e : Aug 4 5 6 2 4 6 8 := Z 8 1 1 (V (U o8d)) (V (U o8d))
lemma o14f : Aug 5 6 7 3 15 11 3 := Z 3 1 2 (V (U o14d)) (V (U o14e))
lemma o14g : Aug 2 2 6 2 2 2 0 := Z 0 1 1 o1g o1g
lemma o14h : Aug 2 3 6 2 6 2 0 := Y 2 0 2 (U ome) o14g
lemma o14i : Aug 3 5 6 2 6 6 3 := Y 6 2 0 (U o14h) oz2
lemma o14j : Aug 4 5 6 2 6 8 5 := Z 5 1 1 (V (U of3)) (V orn)
lemma o14k : Aug 5 6 7 4 14 8 4 := Z 4 2 2 (V (U o14i)) (V (U o14j))
lemma o14l : Aug 6 7 10 7 19 7 11 := Z 11 3 4 (V (U o14f)) (V (U o14k))
lemma o14m : Aug 7 10 12 14 14 22 12 := Z 12 7 7 (V (U o14l)) (V (U o14l))
lemma o14n : Aug 4 4 6 3 4 8 2 := Z 2 1 2 (V (U o6g)) (V orf)
lemma o14o : Aug 4 6 6 4 4 5 7 := Z 7 1 3 (V (U obh)) (V o14n)
lemma o14p : Aug 2 4 6 3 3 3 0 := Y 3 1 2 oku oil
lemma o14q : Aug 3 4 6 3 3 3 3 := X 3 0 3 oio o14p
lemma o14r : Aug 4 4 6 3 4 5 4 := Z 4 1 2 (V (U o4v)) orf
lemma o14s : Aug 3 4 6 1 9 1 5 := Z 5 0 1 (V oc8) (V o5t)
lemma o14t : Aug 3 6 7 1 19 8 1 := Z 1 0 1 (V (U om0)) (V o14s)
lemma o14u : Aug 4 6 7 0 20 10 4 := Z 4 0 0 (V (U ozj)) (V (U o146))
lemma o14v : Aug 6 7 7 1 18 5 19 := Z 19 1 0 (V (U o14t)) (V (U o14u))
lemma o14w : Aug 3 6 6 3 5 3 6 := Z 6 0 3 (V ox4) (V opw)
lemma o14x : Aug 6 6 7 4 13 13 4 := Z 4 3 1 (U (V (U o14w))) (V (U o147))
lemma o14y : Aug 6 7 12 7 29 7 10 := Z 10 3 4 (V (U ozu)) (V o14x)
lemma o14z : Aug 3 4 6 2 6 2 4 := Z 4 1 1 (V o5t) (V o5t)
lemma o150 : Aug 3 6 7 2 14 7 2 := Z 2 0 2 (V (U oz2)) (V o14z)
lemma o151 : Aug 4 6 7 6 10 4 2 := Z 2 2 4 (V (U ooa)) (V (U onl))
lemma o152 : Aug 6 7 7 8 11 4 8 := Z 8 2 6 (V (U o150)) (V (U o151))
lemma o153 : Aug 7 7 12 9 9 27 10 := Z 10 1 8 (V (U o14v)) (V (U o152))
lemma o154 : Aug 7 12 13 16 16 20 20 := Z 20 7 9 (V (U o14y)) (V o153)
lemma o155 : Aug 3 6 6 0 6 5 10 := Z 10 0 0 (V om0) (V o12i)
lemma o156 : Aug 6 6 7 3 11 19 3 := Z 3 0 3 (V (U o155)) (V (U o12z))
lemma o157 : Aug 4 4 6 0 5 13 4 := Z 4 0 0 (V (U odf)) (V (U ofs))
lemma o158 : Aug 4 6 6 1 7 5 12 := Z 12 1 0 (V (U o114)) (V o157)
lemma o159 : Aug 6 6 7 4 8 18 4 := Z 4 3 1 (V (U o14w)) (V (U o158))
lemma o15a : Aug 6 7 12 7 19 7 15 := Z 15 3 4 (V o156) (V o159)
lemma o15b : Aug 3 3 6 0 6 6 3 := X 6 0 0 oh5 ous
lemma o15c : Aug 3 4 6 0 10 6 3 := Y 6 0 0 (U oyg) (U ous)
lemma o15d : Aug 3 6 7 0 16 6 6 := Z 6 0 0 (V o15b) (V o15c)
lemma o15e : Aug 2 3 6 0 6 0 4 := X 6 0 0 oh5 oh5
lemma o15f : Aug 3 4 6 0 4 6 6 := Y 6 0 0 (U o15e) (U oyg)
lemma o15g : Aug 4 6 7 1 15 12 3 := Z 3 0 1 (V (U o15f)) (V (U oo4))
lemma o15h : Aug 6 7 7 1 18 9 15 := Z 15 0 1 (V (U o15d)) (V (U o15g))
lemma o15i : Aug 7 7 12 9 17 19 10 := Z 10 1 8 (V (U o15h)) (U (V (U o152)))
lemma o15j : Aug 7 12 13 16 26 25 10 := Z 10 7 9 (V (U o15a)) (V (U o15i))
lemma o15k : Aug 3 3 6 1 4 7 2 := Z 2 0 1 (V o5j) (V ooe)
lemma o15l : Aug 3 3 6 3 1 5 1 := Z 1 1 2 (V (U o1y)) o6j
lemma o15m : Aug 3 6 6 4 5 3 4 := Z 4 1 3 (V o15k) (V o15l)
lemma o15n : Aug 4 6 6 3 6 6 7 := Z 7 1 2 (V (U ozw)) (V (U or9))
lemma o15o : Aug 6 6 7 7 10 10 2 := Z 2 4 3 (U (V (U o15m))) (V (U o15n))
lemma o15p : Aug 3 6 6 3 5 4 5 := Z 5 0 3 (V oz2) (V o15l)
lemma o15q : Aug 6 6 7 7 10 11 1 := Z 1 3 4 (V (U o15p)) (V (U o148))
lemma o15r : Aug 6 7 12 14 21 3 3 := Z 3 7 7 (V o15o) (V (U o15q))
lemma o15s : Aug 3 3 6 0 6 12 0 := X 6 0 0 ov2 ow4
lemma o15t : Aug 3 6 7 3 15 3 3 := Z 3 0 3 (V (U o15s)) (V o14q)
lemma o15u : Aug 4 6 7 3 15 7 3 := Z 3 1 2 (V (U osj)) (V (U o144))
lemma o15v : Aug 6 7 7 6 10 6 12 := Z 12 3 3 (V (U o15t)) (V (U o15u))
lemma o15w : Aug 6 7 7 6 10 7 11 := Z 11 3 3 (V (U ois)) (V (U otu))
lemma o15x : Aug 7 7 12 12 13 23 4 := Z 4 6 6 (V (U o15v)) (V (U o15w))
lemma o15y : Aug 7 12 13 26 16 7 9 := Z 9 14 12 (V (U o15r)) (V o15x)
lemma o15z : Aug 12 13 14 42 32 19 0 := Z 0 16 26 (V (U o15j)) (V (U o15y))
lemma m1pr : M 1 2 4 0 2 2 0 1 2 0 0 := P (by decide)
lemma m1ps : M 2 2 4 2 0 0 0 1 3 0 0 := K 0 0 2 m18 (N 1 3 0 2 o5w)
lemma m1pt : M 3 2 4 2 0 2 0 1 2 0 0 := I 0 0 2 m1pr m1ps
lemma m1pu : M 3 3 4 2 0 2 2 1 2 0 0 := J 2 2 0 m1pt (N 1 2 2 0 (U o50))
lemma m1pv : M 5 3 4 2 0 2 4 1 0 0 0 := I 0 0 2 mdw m1pu
lemma m1pw : M 2 1 2 0 0 2 0 1 0 0 4 := Q (by decide)
lemma m1px : M 2 2 2 0 1 2 0 1 0 1 4 := J 2 0 0 myf (N 1 0 2 4 (U (V o4)))
lemma m1py : M 2 3 2 0 1 2 0 1 0 0 4 := J 2 0 0 m1pw m1px
lemma m1pz : M 5 3 2 0 1 3 6 1 0 0 4 := I 1 0 0 m1py (N 1 2 0 4 (V (U o3i)))
lemma m1q0 : M 5 3 6 2 1 5 4 1 0 0 0 := K 4 2 0 m1pv m1pz
lemma m1q1 : M 5 3 3 3 0 3 1 1 0 3 0 := I 0 0 3 m5j (N 1 1 3 0 (U (V (U o43))))
lemma m1q2 : M 5 3 6 3 6 4 1 1 0 3 0 := K 1 3 0 m1q1 (N 1 0 3 3 (U (V of8)))
lemma m1q3 : M 5 6 6 5 7 2 5 1 0 0 0 := J 2 2 3 m1q0 m1q2
lemma m1q4 : M 2 1 2 0 0 2 0 1 5 0 0 := Q (by decide)
lemma m1q5 : M 2 1 2 0 0 2 0 1 5 1 0 := Q (by decide)
lemma m1q6 : M 2 2 2 0 0 2 1 1 5 1 0 := J 2 0 0 m1q5 (N 1 5 2 0 (U o4))
lemma m1q7 : M 2 3 2 0 0 2 1 1 5 0 0 := J 2 0 0 m1q4 m1q6
lemma m1q8 : M 3 2 1 0 0 0 3 1 7 0 0 := R (by decide)
lemma m1q9 : M 3 2 1 0 0 0 3 1 7 0 1 := R (by decide)
lemma m1qa : M 3 2 2 0 0 0 3 1 7 0 0 := K 3 0 0 m1q8 m1q9
lemma m1qb : M 3 3 2 0 0 0 6 1 7 0 0 := J 0 0 0 m1qa (N 1 7 2 0 (U (V oz)))
lemma m1qc : M 5 3 2 0 0 2 7 1 5 0 0 := I 0 0 0 m1q7 m1qb
lemma m1qd : M 5 6 2 2 0 0 14 1 5 0 0 := J 0 0 2 m1qc (N 1 5 3 0 (U (V (U o8a))))
lemma m1qe : M 5 6 6 2 10 1 14 1 5 0 0 := K 14 2 0 m1qd (N 1 5 0 2 (V (U o13u)))
lemma m1qf : M 10 6 6 7 5 3 19 1 0 0 0 := I 5 5 2 m1q3 m1qe
lemma m1qg : M 2 1 3 0 0 3 0 1 0 0 6 := Q (by decide)
lemma m1qh : M 2 1 2 0 0 2 0 1 0 1 7 := Q (by decide)
lemma m1qi : M 2 2 2 1 0 1 0 1 0 1 7 := J 1 0 1 m1qh (N 1 0 2 7 (U o5))
lemma m1qj : M 2 2 3 1 0 2 0 1 0 1 6 := K 0 0 1 mto m1qi
lemma m1qk : M 2 3 3 1 0 2 0 1 0 0 6 := J 2 0 1 m1qg m1qj
lemma m1ql : M 5 3 3 1 0 4 6 1 0 0 6 := I 0 1 0 m1qk (N 1 2 0 6 o7k)
lemma m1qm : M 2 1 3 0 0 3 0 1 0 0 9 := Q (by decide)
lemma m1qn : M 2 1 2 0 0 2 0 1 0 1 10 := Q (by decide)
lemma m1qo : M 2 2 2 1 0 1 0 1 0 1 10 := J 1 0 1 m1qn (N 1 0 2 10 (U o5))
lemma m1qp : M 2 2 3 1 0 2 0 1 0 1 9 := K 0 0 1 mzb m1qo
lemma m1qq : M 2 3 3 1 0 2 0 1 0 0 9 := J 2 0 1 m1qm m1qp
lemma m1qr : M 5 3 3 1 0 4 6 1 0 0 9 := I 0 1 0 m1qq (N 1 2 0 9 o7k)
lemma m1qs : M 5 3 6 2 0 8 5 1 0 0 6 := K 5 1 1 m1ql m1qr
lemma m1qt : M 5 6 6 4 6 6 7 1 0 0 6 := J 6 2 2 m1qs (N 1 0 3 6 (U oy4))
lemma m1qu : M 10 6 6 5 5 12 21 1 0 0 6 := I 5 4 1 m1qt (N 1 5 0 6 o13x)
lemma m1qv : M 10 6 12 12 10 15 14 1 0 0 0 := K 14 7 5 m1qf m1qu
lemma m1qw : M 2 2 4 0 2 0 2 1 0 6 0 := K 2 0 0 mc0 (N 1 0 6 2 (U o3))
lemma m1qx : M 1 2 4 0 4 0 0 1 0 8 0 := P (by decide)
lemma m1qy : M 2 2 4 0 4 0 1 1 0 8 0 := I 4 0 0 m1qx (N 1 1 8 0 o2x)
lemma m1qz : M 2 4 4 0 6 0 3 1 0 6 0 := J 0 0 0 m1qw m1qy
lemma m1r0 : M 5 4 4 1 5 3 6 1 0 6 0 := I 5 0 1 m1qz (N 1 2 6 0 orm)
lemma m1r1 : M 5 4 6 2 8 4 5 1 0 6 0 := K 5 1 1 m1r0 (N 1 0 6 4 (U (V (U of3))))
lemma m1r2 : M 2 2 2 0 0 0 2 1 0 10 0 := I 0 0 0 m1au (N 1 1 10 0 o1)
lemma m1r3 : M 2 2 4 0 2 0 2 1 0 10 0 := K 2 0 0 m1r2 (N 1 0 10 2 (U o3))
lemma m1r4 : M 1 2 4 0 4 0 0 1 0 12 0 := P (by decide)
lemma m1r5 : M 2 2 4 0 4 0 1 1 0 12 0 := I 4 0 0 m1r4 (N 1 1 12 0 o2x)
lemma m1r6 : M 2 4 4 0 6 0 3 1 0 10 0 := J 0 0 0 m1r3 m1r5
lemma m1r7 : M 5 4 4 1 5 3 6 1 0 10 0 := I 5 0 1 m1r6 (N 1 2 10 0 orm)
lemma m1r8 : M 5 4 6 2 8 4 5 1 0 10 0 := K 5 1 1 m1r7 (N 1 0 10 4 (U (V (U of3))))
lemma m1r9 : M 5 8 6 4 16 2 10 1 0 6 0 := J 2 2 2 m1r1 m1r8
lemma m1ra : M 10 8 6 7 13 6 22 1 0 6 0 := I 13 4 3 m1r9 (N 1 5 6 0 (V o141))
lemma m1rb : M 10 8 12 15 26 12 14 1 0 6 0 := K 14 7 8 m1ra (N 1 0 6 6 (U (V (U o14a))))
lemma m1rc : M 10 14 12 27 36 0 28 1 0 0 0 := J 0 12 15 m1qv m1rb
lemma m1rd : M 2 1 3 0 0 0 1 1 0 0 12 := Q (by decide)
lemma m1re : M 2 2 3 0 3 0 1 1 0 1 12 := K 1 0 0 mzl m1l5
lemma m1rf : M 2 3 3 0 3 0 2 1 0 0 12 := J 0 0 0 m1rd m1re
lemma m1rg : M 5 3 3 0 3 1 7 1 0 0 12 := I 3 0 0 m1rf (N 1 2 0 12 (U o3p))
lemma m1rh : M 5 3 3 2 0 2 5 1 0 0 15 := I 0 0 2 m1gq (N 1 3 0 15 o1c)
lemma m1ri : M 5 3 6 2 3 3 5 1 0 0 12 := K 5 0 2 m1rg m1rh
lemma m1rj : M 5 7 6 4 11 1 12 1 0 0 12 := J 1 2 2 m1ri (N 1 0 3 12 (U oab))
lemma m1rk : M 10 7 6 7 8 7 22 1 0 0 12 := I 8 4 3 m1rj (N 1 5 0 12 (V o14c))
lemma m1rl : M 2 1 3 0 0 0 1 1 0 0 18 := Q (by decide)
lemma m1rm : M 2 2 1 0 1 0 1 1 0 1 18 := R (by decide)
lemma m1rn : M 2 2 3 0 3 0 1 1 0 1 18 := K 1 0 0 m1rm m1op
lemma m1ro : M 2 3 3 0 3 0 2 1 0 0 18 := J 0 0 0 m1rl m1rn
lemma m1rp : M 5 3 3 0 3 1 7 1 0 0 18 := I 3 0 0 m1ro (N 1 2 0 18 (U o3p))
lemma m1rq : M 3 3 1 0 1 0 4 1 0 0 21 := R (by decide)
lemma m1rr : M 3 3 3 0 2 1 4 1 0 0 21 := K 4 0 0 m1rq m1h4
lemma m1rs : M 5 3 3 2 0 2 5 1 0 0 21 := I 0 0 2 m1rr (N 1 3 0 21 o1c)
lemma m1rt : M 5 3 6 2 3 3 5 1 0 0 18 := K 5 0 2 m1rp m1rs
lemma m1ru : M 5 7 6 4 11 1 12 1 0 0 18 := J 1 2 2 m1rt (N 1 0 3 18 (U oab))
lemma m1rv : M 10 7 6 7 8 7 22 1 0 0 18 := I 8 4 3 m1ru (N 1 5 0 18 (V o14c))
lemma m1rw : M 10 7 12 14 16 14 15 1 0 0 12 := K 15 7 7 m1rk m1rv
lemma m1rx : M 10 14 12 28 38 0 27 1 0 0 12 := J 0 14 14 m1rw (N 1 0 7 12 (U o14m))
lemma m1ry : M 10 14 24 55 74 0 0 1 0 0 0 := K 0 27 28 m1rc m1rx
lemma m1rz : M 1 3 4 0 2 2 0 0 0 0 0 := P (by decide)
lemma m1s0 : M 2 3 4 0 2 0 4 0 1 0 0 := K 4 0 0 mdb (N 0 1 0 2 (V o1l))
lemma m1s1 : M 3 3 4 0 2 2 4 0 0 0 0 := I 2 0 0 m1rz m1s0
lemma m1s2 : M 3 3 6 1 3 3 3 0 0 0 0 := K 3 0 1 m1s1 (N 0 0 0 4 (V (U o5n)))
lemma m1s3 : M 1 3 6 0 4 4 0 0 3 0 0 := P (by decide)
lemma m1s4 : M 2 3 3 0 1 0 4 0 4 0 0 := J 0 0 0 m1es (N 0 4 2 0 (U oy))
lemma m1s5 : M 2 3 6 0 4 0 4 0 4 0 0 := K 4 0 0 m1s4 (N 0 4 0 3 o3r)
lemma m1s6 : M 3 3 6 0 4 4 4 0 3 0 0 := I 4 0 0 m1s3 m1s5
lemma m1s7 : M 6 3 6 1 3 7 7 0 0 0 0 := I 3 1 0 m1s2 m1s6
lemma m1s8 : M 6 7 6 5 8 3 14 0 0 0 0 := J 3 1 4 m1s7 (N 0 0 3 0 (U o14o))
lemma m1s9 : M 6 7 12 7 25 5 12 0 0 0 0 := K 12 5 2 m1s8 (N 0 0 0 6 (V ozm))
lemma m1sa : M 3 1 3 0 1 3 0 0 6 0 0 := Q (by decide)
lemma m1sb : M 1 2 2 0 1 1 0 0 7 1 1 := P (by decide)
lemma m1sc : M 1 2 2 0 1 0 1 0 8 1 1 := P (by decide)
lemma m1sd : M 2 2 2 0 1 1 1 0 7 1 1 := I 1 0 0 m1sb m1sc
lemma m1se : M 3 2 2 0 1 1 2 0 6 1 1 := I 1 0 0 m1p8 m1sd
lemma m1sf : M 3 2 3 0 1 3 2 0 6 1 0 := K 2 0 0 (N 0 6 1 0 (U (V (U o1k)))) m1se
lemma m1sg : M 3 3 3 0 2 3 2 0 6 0 0 := J 3 0 0 m1sa m1sf
lemma m1sh : M 3 3 6 0 6 6 2 0 6 0 0 := K 2 0 0 m1sg (N 0 6 0 3 (U (V (U o5j))))
lemma m1si : M 3 7 6 3 9 3 5 0 6 0 0 := J 3 0 3 m1sh (N 0 6 3 0 o14q)
lemma m1sj : M 2 1 3 0 1 2 0 0 9 0 0 := Q (by decide)
lemma m1sk : M 2 2 1 0 0 0 2 0 9 1 1 := R (by decide)
lemma m1sl : M 2 2 2 0 0 1 2 0 9 1 1 := K 2 0 0 m1sk (N 0 9 1 2 (V (U o4)))
lemma m1sm : M 2 2 3 0 0 2 2 0 9 1 0 := K 2 0 0 (N 0 9 1 0 (V (U o4))) m1sl
lemma m1sn : M 2 3 3 0 1 2 2 0 9 0 0 := J 2 0 0 m1sj m1sm
lemma m1so : M 2 1 3 0 1 2 0 0 11 0 0 := Q (by decide)
lemma m1sp : M 2 2 1 0 0 0 2 0 11 1 1 := R (by decide)
lemma m1sq : M 2 2 2 0 0 1 2 0 11 1 1 := K 2 0 0 m1sp (N 0 11 1 2 (V (U o4)))
lemma m1sr : M 2 2 3 0 0 2 2 0 11 1 0 := K 2 0 0 (N 0 11 1 0 (V (U o4))) m1sq
lemma m1ss : M 2 3 3 0 1 2 2 0 11 0 0 := J 2 0 0 m1so m1sr
lemma m1st : M 4 3 3 0 1 4 4 0 9 0 0 := I 1 0 0 m1sn m1ss
lemma m1su : M 4 3 6 2 3 6 2 0 9 0 0 := K 2 0 2 m1st (N 0 9 0 3 (U (V o5u)))
lemma m1sv : M 4 7 6 5 7 3 6 0 9 0 0 := J 3 2 3 m1su (N 0 9 3 0 o14r)
lemma m1sw : M 7 7 6 8 4 6 11 0 6 0 0 := I 4 3 5 m1si m1sv
lemma m1sx : M 7 7 12 9 23 11 10 0 6 0 0 := K 10 8 1 m1sw (N 0 6 0 6 (U (V (U o14v))))
lemma m1sy : M 13 7 12 16 16 16 22 0 0 0 0 := I 16 7 9 m1s9 m1sx
lemma m1sz : M 13 14 12 32 36 0 42 0 0 0 0 := J 0 16 16 m1sy (N 0 0 7 0 (U (V o154)))
lemma m1t0 : M 13 14 24 74 55 0 0 0 0 0 0 := K 0 32 42 m1sz (N 0 0 0 12 (V (U o15z)))
lemma leaf52 : Aug 14 23 24 131 0 0 0 := (U (combine (by decide) m1ry m1t0))
lemma o160 : Aug 2 3 4 0 8 3 0 := Z 0 0 0 (V (U oz)) (V ofi)
lemma o161 : Aug 3 4 4 0 3 2 8 := Z 8 0 0 (V (U o9m)) (V (U o160))
lemma o162 : Aug 4 4 5 1 4 11 2 := Z 2 1 0 (V (U o4s)) (V (U o161))
lemma o163 : Aug 4 4 4 0 2 2 12 := Z 12 0 0 (V (U oa3)) (V (U oa3))
lemma o164 : Aug 4 4 7 1 5 18 1 := Z 1 1 0 (V (U o4g)) (V o163)
lemma o165 : Aug 4 5 7 1 11 15 1 := Z 1 0 1 (V (U onx)) (V okd)
lemma o166 : Aug 2 4 7 2 13 2 0 := Z 0 1 1 (V or) oji
lemma o167 : Aug 3 4 7 0 15 8 1 := Z 1 0 0 (V (U oi7)) (V oa4)
lemma o168 : Aug 4 5 7 2 10 13 1 := Y 13 2 0 (U o166) (U o167)
lemma o169 : Aug 5 7 8 3 28 2 9 := Z 9 1 2 (V (U o165)) (V (U o168))
lemma o16a : Aug 4 4 5 3 3 5 3 := Z 3 0 3 (V (U oa8)) (U (V (U o65)))
lemma o16b : Aug 4 5 7 5 7 7 1 := Z 1 2 3 (V (U og0)) (V (U o16a))
lemma o16c : Aug 4 5 5 3 1 6 6 := Z 6 1 2 (V (U oa7)) (V (U oam))
lemma o16d : Aug 5 5 7 4 10 13 0 := Z 0 1 3 (V (U osd)) (V (U o16c))
lemma o16e : Aug 4 4 4 0 0 4 12 := Z 12 0 0 (V (U oa2)) (V (U oa2))
lemma o16f : Aug 4 4 7 0 8 20 0 := Z 0 0 0 (V (U o9n)) (V (U o16e))
lemma o16g : Aug 4 5 7 1 14 7 5 := Z 5 0 1 (V (U op5)) (V (U orn))
lemma o16h : Aug 4 7 9 1 34 5 7 := Z 7 0 1 (V (U o16f)) (V o16g)
lemma o16i : Aug 4 5 7 1 8 16 2 := Z 2 0 1 (V (U owo)) (V (U oub))
lemma o16j : Aug 2 5 5 1 5 3 3 := Z 3 0 1 (V o7x) (V o41)
lemma o16k : Aug 5 5 5 0 5 6 14 := X 5 0 0 ost o7t
lemma o16l : Aug 5 5 7 1 8 17 5 := Z 5 1 0 (V (U o16j)) (V o16k)
lemma o16m : Aug 5 7 9 2 33 7 7 := Z 7 1 1 (V (U o16i)) (V (U o16l))
lemma o16n : Aug 7 9 9 3 12 14 32 := Z 32 1 2 (V (U o16h)) (V (U o16m))
lemma o16o : Aug 5 5 5 0 2 8 15 := Z 15 0 0 (V (U o81)) (V (U oqa))
lemma o16p : Aug 5 5 7 2 11 18 0 := Z 0 2 0 (V (U o57)) (V (U o16o))
lemma o16q : Aug 3 5 7 1 12 7 3 := Z 3 0 1 (V of8) (V okc)
lemma o16r : Aug 5 7 8 3 25 3 10 := Z 10 1 2 (V (U o16q)) (V (U o16p))
lemma o16s : Aug 7 8 10 6 6 20 22 := Z 22 3 3 (V (U o16r)) (V (U o16r))
lemma o16t : Aug 4 5 7 2 11 8 4 := Z 4 1 1 (V (U okq)) (V (U orn))
lemma o16u : Aug 5 7 9 4 26 4 9 := Z 9 2 2 (V (U o16t)) (V (U o16p))
lemma o16v : Aug 7 9 10 8 8 18 22 := Z 22 4 4 (V (U o16u)) (V (U o16u))
lemma o16w : Aug 9 10 14 16 36 44 0 := Z 0 8 8 (V (U o16v)) (V (U o16v))
lemma o16x : Aug 4 4 4 2 2 2 7 := Z 7 1 1 (V (U oji)) (V (U oji))
lemma o16y : Aug 4 4 7 1 5 11 5 := Z 5 1 0 (V (U oa9)) (V osn)
lemma o16z : Aug 4 4 7 2 4 14 2 := Z 2 0 2 (V (U odf)) (V o16x)
lemma o170 : Aug 4 7 8 3 25 7 3 := Z 3 1 2 (V (U o16y)) (V (U o16z))
lemma o171 : Aug 5 7 8 4 24 0 11 := Z 11 2 2 (V (U o9u)) (V (U o9u))
lemma o172 : Aug 7 8 9 7 7 14 21 := Z 21 3 4 (V (U o170)) (V (U o171))
lemma o173 : Aug 4 5 7 2 13 5 5 := Z 5 1 1 (V (U ody)) (V orn)
lemma o174 : Aug 4 7 9 4 26 7 3 := Z 3 2 2 (V (U odg)) (V o173)
lemma o175 : Aug 2 4 5 0 13 1 2 := Z 2 0 0 (V (U oad)) (V oh8)
lemma o176 : Aug 3 4 5 1 12 1 2 := Z 2 0 1 (V (U o92)) (V (U ojj))
lemma o177 : Aug 4 5 5 1 2 4 12 := Z 12 0 1 (V (U o175)) (V (U o176))
lemma o178 : Aug 5 5 7 3 11 15 0 := Z 0 2 1 (U (V (U o8c))) (V (U o177))
lemma o179 : Aug 5 7 9 5 25 2 9 := Z 9 2 3 (V (U os9)) (V (U o178))
lemma o17a : Aug 7 9 9 9 9 12 21 := Z 21 4 5 (V (U o174)) (V (U o179))
lemma o17b : Aug 9 9 14 18 24 42 0 := Z 0 9 9 (V (U o17a)) (V (U o17a))
lemma o17c : Aug 3 4 5 0 8 4 4 := Z 4 0 0 (V (U o7c)) (V ozv)
lemma o17d : Aug 4 5 6 1 5 9 7 := Z 7 0 1 (V (U o17c)) (V (U oao))
lemma o17e : Aug 5 6 7 2 18 10 4 := Z 4 1 1 (V (U o14d)) (V (U o17d))
lemma o17f : Aug 4 5 7 2 16 4 4 := Z 4 1 1 (V (U okq)) (V (U ohf))
lemma o17g : Aug 5 7 9 4 17 4 14 := Z 14 2 2 (V (U o17f)) (V o88)
lemma o17h : Aug 4 6 7 2 20 5 4 := Z 4 1 1 (V (U osj)) (V (U o127))
lemma o17i : Aug 3 5 6 1 2 11 3 := Z 3 0 1 (V of8) (V ot4)
lemma o17j : Aug 4 5 6 1 2 9 9 := Z 9 0 1 (V (U o7p)) (V (U o8d))
lemma o17k : Aug 5 6 7 2 20 12 1 := Z 1 1 1 (V (U o17i)) (V (U o17j))
lemma o17l : Aug 6 7 9 4 17 5 18 := Z 18 2 2 (V (U o17h)) (V (U o17k))
lemma o17m : Aug 7 9 11 8 9 32 13 := Z 13 4 4 (V (U o17g)) (V (U o17l))
lemma o17n : Aug 2 5 5 2 5 2 2 := Z 2 1 1 (V o40) (V o41)
lemma o17o : Aug 3 5 5 0 10 4 5 := Z 5 0 0 (V (U o3y)) (V o6o)
lemma o17p : Aug 5 5 5 0 7 8 10 := Z 10 0 0 (V (U ojz)) (V (U o17o))
lemma o17q : Aug 5 5 7 2 10 12 5 := Z 5 2 0 (V (U o17n)) (V (U o17p))
lemma o17r : Aug 5 7 10 5 25 5 9 := Z 9 2 3 (V o17q) (V (U o178))
lemma o17s : Aug 3 5 6 1 3 9 4 := Z 4 0 1 (V ou9) (V osc)
lemma o17t : Aug 4 4 5 1 1 10 5 := Z 5 0 1 (V (U oa0)) (V (U obv))
lemma o17u : Aug 4 5 6 1 3 7 10 := Z 10 0 1 (V (U oay)) (V o17t)
lemma o17v : Aug 5 6 7 2 16 14 2 := Z 2 1 1 (V (U o17s)) (V (U o17u))
lemma o17w : Aug 6 7 10 5 25 5 13 := Z 13 2 3 (V (U o17v)) (V (U o14f))
lemma o17x : Aug 7 10 11 10 10 22 20 := Z 20 5 5 (V (U o17r)) (V (U o17w))
lemma o17y : Aug 2 3 5 0 12 2 0 := Z 0 0 0 (V (U o2l)) (V o75)
lemma o17z : Aug 2 5 7 1 18 3 1 := Z 1 0 1 (V o17y) (V of3)
lemma o180 : Aug 3 5 7 1 18 2 4 := Z 4 1 0 (V (U ofl)) (V o6o)
lemma o181 : Aug 5 5 7 2 5 17 5 := Y 17 1 1 (U o17z) (U o180)
lemma o182 : Aug 5 5 7 3 10 16 0 := Z 0 2 1 (V (U o8c)) (V (U o8e))
lemma o183 : Aug 5 7 10 5 15 5 14 := Z 14 2 3 (V o181) (V o182)
lemma o184 : Aug 2 4 5 0 6 2 4 := Z 4 0 0 (V o2y) (V o7c)
lemma o185 : Aug 4 5 6 1 3 13 5 := Z 5 0 1 (V (U o184)) (V oag)
lemma o186 : Aug 5 6 7 2 22 9 2 := Z 2 1 1 (V (U o17s)) (V (U o185))
lemma o187 : Aug 4 5 6 2 4 12 3 := Z 3 1 1 (V (U ofd)) (V (U ofd))
lemma o188 : Aug 5 6 7 3 21 6 3 := Z 3 1 2 (V (U o14d)) (V (U o187))
lemma o189 : Aug 6 7 10 5 15 5 19 := Z 19 2 3 (V (U o186)) (V (U o188))
lemma o18a : Aug 7 10 11 10 10 33 10 := Z 10 5 5 (V (U o183)) (V (U o189))
lemma o18b : Aug 10 11 14 20 55 30 0 := Z 0 10 10 (V (U o17x)) (V (U o18a))
lemma o18c : Aug 4 5 7 1 16 11 1 := Z 1 0 1 (V (U onx)) (V oou)
lemma o18d : Aug 5 7 9 4 23 1 13 := Z 13 1 3 (V (U o18c)) (V o8f)
lemma o18e : Aug 4 6 7 2 13 12 2 := Z 2 0 2 (V (U ozj)) (V (U oiw))
lemma o18f : Aug 6 7 9 5 22 8 10 := Z 10 2 3 (V (U o18e)) (V (U o14c))
lemma o18g : Aug 7 9 11 9 9 23 18 := Z 18 4 5 (V (U o18d)) (V (U o18f))
lemma o18h : Aug 3 4 5 1 1 8 3 := Z 3 0 1 (V (U o51)) (V oct)
lemma o18i : Aug 4 5 7 1 21 7 1 := Z 1 1 0 (V (U o18h)) (V (U ox9))
lemma o18j : Aug 5 5 7 3 7 19 0 := Z 0 2 1 (V (U o8c)) (V (U o177))
lemma o18k : Aug 5 7 9 4 14 1 18 := Z 18 1 3 (V (U o18i)) (V o18j)
lemma o18l : Aug 4 6 7 2 19 8 2 := Z 2 1 1 (V (U oiv)) (V (U oo4))
lemma o18m : Aug 6 7 9 5 13 8 16 := Z 16 2 3 (V (U o18l)) (V (U oud))
lemma o18n : Aug 7 9 11 9 9 34 9 := Z 9 4 5 (V (U o18k)) (V (U o18m))
lemma o18o : Aug 9 11 14 18 57 27 0 := Z 0 9 9 (V (U o18g)) (V (U o18n))
lemma o18p : Aug 11 14 19 38 57 0 37 := Z 37 18 20 (V (U o18o)) (V (U o18b))
lemma m1t1 : M 1 4 4 0 4 0 0 1 0 0 0 := P (by decide)
lemma m1t2 : M 3 2 1 0 0 0 3 1 1 0 0 := R (by decide)
lemma m1t3 : M 3 2 1 0 0 0 3 1 1 0 1 := R (by decide)
lemma m1t4 : M 3 2 2 0 0 0 3 1 1 0 0 := K 3 0 0 m1t2 m1t3
lemma m1t5 : M 3 4 2 0 2 0 6 1 1 0 0 := J 0 0 0 m1t4 (N 1 1 2 0 (U (V o10)))
lemma m1t6 : M 3 4 4 1 3 1 5 1 1 0 0 := K 5 0 1 m1t5 (N 1 1 0 2 (V (U or)))
lemma m1t7 : M 4 4 4 1 3 1 5 1 0 0 0 := I 3 0 1 m1t1 m1t6
lemma m1t8 : M 2 1 2 0 0 2 0 1 0 4 0 := Q (by decide)
lemma m1t9 : M 2 2 2 0 0 2 0 1 0 5 0 := I 0 0 0 myx (N 1 1 5 0 (V o1))
lemma m1ta : M 2 3 2 0 0 2 0 1 0 4 0 := J 2 0 0 m1t8 m1t9
lemma m1tb : M 2 3 4 0 6 2 0 1 0 4 0 := K 0 0 0 m1ta (N 1 0 4 2 (V (U o2l)))
lemma m1tc : M 4 3 4 0 6 2 3 1 0 4 0 := I 6 0 0 m1tb (N 1 2 4 0 ox)
lemma m1td : M 4 7 4 1 9 1 8 1 0 0 0 := J 1 1 0 m1t7 m1tc
lemma m1te : M 1 2 4 0 2 2 0 1 4 0 0 := P (by decide)
lemma m1tf : M 3 2 1 0 0 0 3 1 5 0 0 := R (by decide)
lemma m1tg : M 3 2 1 0 0 0 3 1 5 0 1 := R (by decide)
lemma m1th : M 3 2 2 0 0 0 3 1 5 0 0 := K 3 0 0 m1tf m1tg
lemma m1ti : M 3 2 4 0 2 0 3 1 5 0 0 := K 3 0 0 m1th (N 1 5 0 2 (U (V o10)))
lemma m1tj : M 4 2 4 0 2 2 3 1 4 0 0 := I 2 0 0 m1te m1ti
lemma m1tk : M 4 7 4 1 9 1 12 1 4 0 0 := J 1 0 1 m1tj (N 1 4 2 0 (V oha))
lemma m1tl : M 8 7 4 2 8 2 20 1 0 0 0 := I 8 1 1 m1td m1tk
lemma m1tm : M 4 1 2 0 0 2 2 1 0 0 4 := Q (by decide)
lemma m1tn : M 2 2 1 0 1 0 1 1 0 1 4 := R (by decide)
lemma m1to : M 2 2 1 0 0 1 1 1 0 1 5 := R (by decide)
lemma m1tp : M 2 2 2 0 1 1 1 1 0 1 4 := K 1 0 0 m1tn m1to
lemma m1tq : M 4 2 2 0 1 2 3 1 0 1 4 := I 1 0 0 m1tp (N 1 2 1 4 o9)
lemma m1tr : M 4 3 2 0 1 2 5 1 0 0 4 := J 2 0 0 m1tm m1tq
lemma m1ts : M 4 3 5 1 2 4 4 1 0 0 4 := K 4 0 1 m1tr m1cf
lemma m1tt : M 4 7 5 2 13 3 6 1 0 0 4 := J 3 1 1 m1ts (N 1 0 3 4 (U o162))
lemma m1tu : M 8 7 5 4 11 3 18 1 0 0 4 := I 11 2 2 m1tt (N 1 4 0 4 (V o9u))
lemma m1tv : M 8 7 9 6 19 5 16 1 0 0 0 := K 16 2 4 m1tl m1tu
lemma m1tw : M 2 3 4 1 2 1 1 1 0 7 0 := J 1 0 1 mn mcq
lemma m1tx : M 4 3 4 1 2 3 4 1 0 7 0 := I 2 1 0 m1tw (N 1 2 7 0 ogi)
lemma m1ty : M 4 2 4 0 2 4 3 1 0 10 0 := I 2 0 0 m1r3 (N 1 2 10 0 o2y)
lemma m1tz : M 2 2 4 0 1 1 2 1 0 12 0 := K 2 0 0 mcx (N 1 0 12 2 o9)
lemma m1u0 : M 4 2 4 0 1 4 4 1 0 12 0 := I 1 0 0 m1tz (N 1 2 12 0 o2k)
lemma m1u1 : M 4 4 4 0 3 4 7 1 0 10 0 := J 4 0 0 m1ty m1u0
lemma m1u2 : M 4 7 4 1 5 3 11 1 0 7 0 := J 3 1 0 m1tx m1u1
lemma m1u3 : M 8 7 4 2 4 4 29 1 0 7 0 := I 4 1 1 m1u2 (N 1 4 7 0 (V o164))
lemma m1u4 : M 8 7 9 5 13 6 26 1 0 7 0 := K 26 2 3 m1u3 (N 1 0 7 4 (U (V (U o169))))
lemma m1u5 : M 8 14 9 11 32 0 42 1 0 0 0 := J 0 6 5 m1tv m1u4
lemma m1u6 : M 2 1 2 0 1 0 0 1 8 0 0 := Q (by decide)
lemma m1u7 : M 2 2 2 0 1 0 2 1 8 1 0 := I 1 0 0 m6r m1k1
lemma m1u8 : M 2 3 2 0 2 0 2 1 8 0 0 := J 0 0 0 m1u6 m1u7
lemma m1u9 : M 2 3 4 0 6 0 2 1 8 0 0 := K 2 0 0 m1u8 (N 1 8 0 2 (V (U o1l)))
lemma m1ua : M 2 3 4 0 6 0 2 1 10 0 0 := K 2 0 0 m8o (N 1 10 0 2 (V (U o1l)))
lemma m1ub : M 4 3 4 0 6 0 4 1 8 0 0 := I 6 0 0 m1u9 m1ua
lemma m1uc : M 4 7 4 0 14 0 12 1 8 0 0 := J 0 0 0 m1ub (N 1 8 3 0 (U o9f))
lemma m1ud : M 4 7 9 5 21 1 7 1 8 0 0 := K 7 0 5 m1uc (N 1 8 0 4 (V o16b))
lemma m1ue : M 2 1 4 0 2 2 0 1 12 0 0 := Q (by decide)
lemma m1uf : M 1 2 4 0 3 0 1 1 12 1 0 := P (by decide)
lemma m1ug : M 1 2 4 0 3 2 0 1 13 1 0 := P (by decide)
lemma m1uh : M 2 2 4 0 3 2 1 1 12 1 0 := I 3 0 0 m1uf m1ug
lemma m1ui : M 2 3 4 0 5 2 1 1 12 0 0 := J 2 0 0 m1ue m1uh
lemma m1uj : M 1 3 4 1 4 0 0 1 14 0 0 := P (by decide)
lemma m1uk : M 2 1 4 0 2 2 0 1 15 0 0 := Q (by decide)
lemma m1ul : M 1 2 4 0 3 0 1 1 15 1 0 := P (by decide)
lemma m1um : M 1 2 4 0 3 2 0 1 16 1 0 := P (by decide)
lemma m1un : M 2 2 4 0 3 2 1 1 15 1 0 := I 3 0 0 m1ul m1um
lemma m1uo : M 2 3 4 0 5 2 1 1 15 0 0 := J 2 0 0 m1uk m1un
lemma m1up : M 3 3 4 1 4 2 1 1 14 0 0 := I 4 1 0 m1uj m1uo
lemma m1uq : M 5 3 4 1 4 4 2 1 12 0 0 := I 4 0 1 m1ui m1up
lemma m1ur : M 5 7 4 3 6 2 11 1 12 0 0 := J 2 1 2 m1uq (N 1 12 3 0 (U (V ojq)))
lemma m1us : M 5 7 9 7 19 2 7 1 12 0 0 := K 7 3 4 m1ur (N 1 12 0 4 (V (U o16d)))
lemma m1ut : M 9 7 9 12 14 3 14 1 8 0 0 := I 14 5 7 m1ud m1us
lemma m1uu : M 9 14 9 15 28 0 46 1 8 0 0 := J 0 12 3 m1ut (N 1 8 7 0 (U o16n))
lemma m1uv : M 17 14 9 26 17 0 88 1 0 0 0 := I 17 11 15 m1u5 m1uu
lemma m1uw : M 1 3 2 0 0 0 1 1 0 0 9 := P (by decide)
lemma m1ux : M 3 3 2 0 0 2 4 1 0 0 9 := I 0 0 0 m1uw (N 1 1 0 9 (V o10))
lemma m1uy : M 3 3 3 0 1 2 4 1 0 0 11 := K 4 0 0 m11s m1q
lemma m1uz : M 3 3 5 0 1 4 4 1 0 0 9 := K 4 0 0 m1ux m1uy
lemma m1v0 : M 3 7 5 1 12 3 5 1 0 0 9 := J 3 0 1 m1uz (N 1 0 3 9 okc)
lemma m1v1 : M 8 7 5 3 10 3 23 1 0 0 9 := I 10 1 2 m1v0 (N 1 3 0 9 (V o16p))
lemma m1v2 : M 1 3 2 0 0 0 1 1 0 0 14 := P (by decide)
lemma m1v3 : M 3 3 2 0 0 2 4 1 0 0 14 := I 0 0 0 m1v2 (N 1 1 0 14 (V o10))
lemma m1v4 : M 3 3 1 0 1 0 4 1 0 0 17 := R (by decide)
lemma m1v5 : M 3 3 1 0 0 1 4 1 0 0 18 := R (by decide)
lemma m1v6 : M 3 3 2 0 1 1 4 1 0 0 17 := K 4 0 0 m1v4 m1v5
lemma m1v7 : M 3 3 3 0 1 2 4 1 0 0 16 := K 4 0 0 m15g m1v6
lemma m1v8 : M 3 3 5 0 1 4 4 1 0 0 14 := K 4 0 0 m1v3 m1v7
lemma m1v9 : M 3 7 5 1 12 3 5 1 0 0 14 := J 3 0 1 m1v8 (N 1 0 3 14 okc)
lemma m1va : M 8 7 5 3 10 3 23 1 0 0 14 := I 10 1 2 m1v9 (N 1 3 0 14 (V o16p))
lemma m1vb : M 8 7 10 6 20 6 20 1 0 0 9 := K 20 3 3 m1v1 m1va
lemma m1vc : M 8 14 10 12 40 0 42 1 0 0 9 := J 0 6 6 m1vb (N 1 0 7 9 (U o16s))
lemma m1vd : M 17 14 10 28 24 0 86 1 0 0 9 := I 24 12 16 m1vc (N 1 8 0 9 (V o16w))
lemma m1ve : M 17 14 19 54 41 0 60 1 0 0 0 := K 60 26 28 m1uv m1vd
lemma m1vf : M 4 1 2 0 0 2 2 1 0 0 19 := Q (by decide)
lemma m1vg : M 2 2 1 0 1 0 1 1 0 1 19 := R (by decide)
lemma m1vh : M 2 2 1 0 0 1 1 1 0 1 20 := R (by decide)
lemma m1vi : M 2 2 2 0 1 1 1 1 0 1 19 := K 1 0 0 m1vg m1vh
lemma m1vj : M 4 2 2 0 1 2 3 1 0 1 19 := I 1 0 0 m1vi (N 1 2 1 19 o9)
lemma m1vk : M 4 3 2 0 1 2 5 1 0 0 19 := J 2 0 0 m1vf m1vj
lemma m1vl : M 4 1 2 0 0 2 2 1 0 0 21 := Q (by decide)
lemma m1vm : M 2 2 1 0 1 0 1 1 0 1 21 := R (by decide)
lemma m1vn : M 2 2 1 0 0 1 1 1 0 1 22 := R (by decide)
lemma m1vo : M 2 2 2 0 1 1 1 1 0 1 21 := K 1 0 0 m1vm m1vn
lemma m1vp : M 4 2 2 0 1 2 3 1 0 1 21 := I 1 0 0 m1vo (N 1 2 1 21 o9)
lemma m1vq : M 4 3 2 0 1 2 5 1 0 0 21 := J 2 0 0 m1vl m1vp
lemma m1vr : M 4 3 4 0 2 4 5 1 0 0 19 := K 5 0 0 m1vk m1vq
lemma m1vs : M 4 7 4 2 4 2 12 1 0 0 19 := J 2 0 2 m1vr (N 1 0 3 19 o16x)
lemma m1vt : M 8 7 4 3 3 7 23 1 0 0 19 := I 3 2 1 m1vs (N 1 4 0 19 (V o16y))
lemma m1vu : M 2 4 2 0 4 0 2 1 0 0 23 := J 0 0 0 m16s (N 1 0 2 23 (U (V o8)))
lemma m1vv : M 4 4 2 0 4 0 6 1 0 0 23 := I 4 0 0 m1vu (N 1 2 0 23 (V o4t))
lemma m1vw : M 2 4 1 0 0 1 2 1 0 0 26 := R (by decide)
lemma m1vx : M 2 4 1 0 2 0 2 1 0 0 27 := R (by decide)
lemma m1vy : M 2 4 2 0 2 1 2 1 0 0 26 := K 2 0 0 m1vw m1vx
lemma m1vz : M 2 4 3 0 4 1 2 1 0 0 25 := K 2 0 0 mqf m1vy
lemma m1w0 : M 4 4 3 0 4 2 6 1 0 0 25 := I 4 0 0 m1vz (N 1 2 0 25 (V o7c))
lemma m1w1 : M 4 4 5 0 8 2 6 1 0 0 23 := K 6 0 0 m1vv m1w0
lemma m1w2 : M 4 7 5 2 13 0 10 1 0 0 23 := J 0 0 2 m1w1 (N 1 0 4 23 (U o31))
lemma m1w3 : M 8 7 5 4 11 0 22 1 0 0 23 := I 11 2 2 m1w2 (N 1 4 0 23 (V o9u))
lemma m1w4 : M 8 7 9 7 14 7 19 1 0 0 19 := K 19 3 4 m1vt m1w3
lemma m1w5 : M 8 14 9 14 28 0 40 1 0 0 19 := J 0 7 7 m1w4 (N 1 0 7 19 (U o172))
lemma m1w6 : M 17 14 9 32 10 0 82 1 0 0 19 := I 10 14 18 m1w5 (N 1 8 0 19 (V o17b))
lemma m1w7 : M 1 3 2 0 0 0 1 1 0 0 28 := P (by decide)
lemma m1w8 : M 3 3 2 0 0 2 4 1 0 0 28 := I 0 0 0 m1w7 (N 1 1 0 28 (V o10))
lemma m1w9 : M 3 3 1 0 0 1 4 1 0 0 30 := R (by decide)
lemma m1wa : M 3 3 1 0 1 0 4 1 0 0 31 := R (by decide)
lemma m1wb : M 3 3 1 0 0 1 4 1 0 0 32 := R (by decide)
lemma m1wc : M 3 3 2 0 1 1 4 1 0 0 31 := K 4 0 0 m1wa m1wb
lemma m1wd : M 3 3 3 0 1 2 4 1 0 0 30 := K 4 0 0 m1w9 m1wc
lemma m1we : M 3 3 5 0 1 4 4 1 0 0 28 := K 4 0 0 m1w8 m1wd
lemma m1wf : M 3 7 5 1 12 3 5 1 0 0 28 := J 3 0 1 m1we (N 1 0 3 28 okc)
lemma m1wg : M 8 7 5 3 10 3 23 1 0 0 28 := I 10 1 2 m1wf (N 1 3 0 28 (V o16p))
lemma m1wh : M 1 3 2 0 0 0 1 1 0 0 33 := P (by decide)
lemma m1wi : M 3 3 2 0 0 2 4 1 0 0 33 := I 0 0 0 m1wh (N 1 1 0 33 (V o10))
lemma m1wj : M 3 3 1 0 0 1 4 1 0 0 35 := R (by decide)
lemma m1wk : M 3 3 1 0 1 0 4 1 0 0 36 := R (by decide)
lemma m1wl : M 3 3 1 0 0 1 4 1 0 0 37 := R (by decide)
lemma m1wm : M 3 3 2 0 1 1 4 1 0 0 36 := K 4 0 0 m1wk m1wl
lemma m1wn : M 3 3 3 0 1 2 4 1 0 0 35 := K 4 0 0 m1wj m1wm
lemma m1wo : M 3 3 5 0 1 4 4 1 0 0 33 := K 4 0 0 m1wi m1wn
lemma m1wp : M 3 7 5 1 12 3 5 1 0 0 33 := J 3 0 1 m1wo (N 1 0 3 33 okc)
lemma m1wq : M 8 7 5 3 10 3 23 1 0 0 33 := I 10 1 2 m1wp (N 1 3 0 33 (V o16p))
lemma m1wr : M 8 7 10 6 20 6 20 1 0 0 28 := K 20 3 3 m1wg m1wq
lemma m1ws : M 8 14 10 12 40 0 42 1 0 0 28 := J 0 6 6 m1wr (N 1 0 7 28 (U o16s))
lemma m1wt : M 17 14 10 28 24 0 86 1 0 0 28 := I 24 12 16 m1ws (N 1 8 0 28 (V o16w))
lemma m1wu : M 17 14 19 60 34 0 54 1 0 0 19 := K 54 32 28 m1w6 m1wt
lemma m1wv : M 17 14 38 114 75 0 0 1 0 0 0 := K 0 54 60 m1ve m1wu
lemma m1ww : M 2 3 4 0 4 2 1 0 0 0 0 := K 1 0 0 m77 (N 0 0 0 2 (V (U o15)))
lemma m1wx : M 1 3 4 0 4 2 0 0 2 0 0 := P (by decide)
lemma m1wy : M 2 1 2 0 1 0 0 0 3 0 0 := Q (by decide)
lemma m1wz : M 1 2 2 0 1 0 1 0 4 1 0 := P (by decide)
lemma m1x0 : M 2 2 2 0 1 0 2 0 3 1 0 := I 1 0 0 mhf m1wz
lemma m1x1 : M 2 3 2 0 2 0 2 0 3 0 0 := J 0 0 0 m1wy m1x0
lemma m1x2 : M 2 3 4 1 3 1 1 0 3 0 0 := K 1 0 1 m1x1 (N 0 3 0 2 (V o1g))
lemma m1x3 : M 3 3 4 1 3 3 1 0 2 0 0 := I 3 0 1 m1wx m1x2
lemma m1x4 : M 5 3 4 1 3 5 2 0 0 0 0 := I 3 0 1 m1ww m1x3
lemma m1x5 : M 5 7 4 2 4 4 13 0 0 0 0 := J 4 1 1 m1x4 (N 0 0 3 0 (U (V ohf)))
lemma m1x6 : M 5 7 9 5 18 4 10 0 0 0 0 := K 10 2 3 m1x5 (N 0 0 0 4 (V (U o8f)))
lemma m1x7 : M 2 3 2 0 0 0 4 0 5 0 0 := J 0 0 0 m1be (N 0 5 2 0 (U o1))
lemma m1x8 : M 6 3 2 0 0 2 9 0 5 0 0 := I 0 0 0 m1x7 m1pj
lemma m1x9 : M 6 3 4 0 3 2 9 0 5 0 0 := K 9 0 0 m1x8 (N 0 5 0 2 (U (V (U o13))))
lemma m1xa : M 6 7 4 2 9 0 18 0 5 0 0 := J 0 0 2 m1x9 (N 0 5 3 0 (U (V o4d)))
lemma m1xb : M 6 7 9 4 19 4 16 0 5 0 0 := K 16 2 2 m1xa (N 0 5 0 4 (V (U o17e)))
lemma m1xc : M 11 7 9 9 14 8 26 0 0 0 0 := I 14 5 4 m1x6 m1xb
lemma m1xd : M 11 14 9 17 27 0 58 0 0 0 0 := J 0 9 8 m1xc (N 0 0 7 0 (U (V o17m)))
lemma m1xe : M 11 14 19 37 57 0 38 0 0 0 0 := K 38 17 20 m1xd (N 0 0 0 9 (V (U o18b)))
lemma m1xf : M 11 14 38 75 114 0 0 0 0 0 0 := K 0 37 38 m1xe (N 0 0 0 19 o18p)
lemma leaf54 : Aug 14 28 38 191 0 0 0 := (U (combine (by decide) m1wv m1xf))
lemma o18q : Aug 4 4 8 2 11 12 1 := Z 1 0 2 (V (U osn)) (V (U o4w))
lemma o18r : Aug 4 6 8 2 18 12 2 := Z 2 1 1 (V (U oo4)) (V (U oo4))
lemma o18s : Aug 4 4 6 1 4 11 4 := Y 11 0 1 (U od2) (U osl)
lemma o18t : Aug 4 4 6 2 3 6 6 := Z 6 0 2 (V (U obd)) (V (U o7d))
lemma o18u : Aug 4 6 8 3 17 10 2 := Z 2 1 2 (V (U o18s)) (V (U o18t))
lemma o18v : Aug 6 8 8 5 22 4 15 := Z 15 2 3 (V (U o18r)) (V (U o18u))
lemma o18w : Aug 4 7 8 4 18 4 7 := Z 7 2 2 (V os2) (V os2)
lemma o18x : Aug 4 7 8 2 24 2 10 := Z 10 1 1 (V (U oj7)) (V (U oj7))
lemma o18y : Aug 4 4 7 2 7 11 2 := Z 2 0 2 (V (U ofs)) (V (U oc1))
lemma o18z : Aug 4 7 8 4 22 4 5 := Z 5 2 2 (V (U o18y)) (V (U o18y))
lemma o190 : Aug 7 8 8 6 6 15 20 := Z 20 2 4 (V (U o18x)) (V (U o18z))
lemma o191 : Aug 4 4 4 0 3 5 8 := Z 8 0 0 (V (U o4l)) (V (U o5y))
lemma o192 : Aug 4 6 6 0 18 2 10 := Z 10 0 0 (V (U otn)) (V (U otn))
lemma o193 : Aug 4 4 6 0 3 12 6 := Z 6 0 0 (V (U oa8)) (V obz)
lemma o194 : Aug 4 6 8 1 22 12 2 := Z 2 0 1 (V (U o193)) (V (U ob9))
lemma o195 : Aug 4 6 8 2 21 10 2 := Z 2 1 1 (V (U oo4)) (V (U ocz))
lemma o196 : Aug 6 8 8 3 22 4 20 := Z 20 1 2 (V (U o194)) (V (U o195))
lemma o197 : Aug 6 8 8 7 18 3 14 := Z 14 3 4 (V (U o145)) (V (U obx))
lemma o198 : Aug 8 8 12 10 7 34 15 := Z 15 3 7 (V (U o196)) (V (U o197))
lemma o199 : Aug 4 6 6 1 16 3 8 := Z 8 0 1 (V (U owh)) (V (U oso))
lemma o19a : Aug 6 6 6 3 5 9 14 := Z 14 2 1 (U (V (U ow9))) (V (U o199))
lemma o19b : Aug 6 6 10 4 8 17 13 := Z 13 1 3 (V (U o199)) o19a
lemma o19c : Aug 2 6 6 1 18 1 3 := Z 3 0 1 (V oql) (V ovk)
lemma o19d : Aug 6 6 6 3 2 10 16 := Z 16 1 2 (V (U o19c)) (V (U oo7))
lemma o19e : Aug 6 6 10 5 4 16 14 := Z 14 2 3 (V (U oob)) o19d
lemma o19f : Aug 6 10 12 9 12 27 12 := Z 12 4 5 (V o19b) (V o19e)
lemma o19g : Aug 4 5 6 0 14 2 9 := Y 2 0 0 (U o13m) (U o18)
lemma o19h : Aug 5 6 6 1 3 12 13 := Z 13 1 0 (V (U opr)) (V (U o19g))
lemma o19i : Aug 6 6 8 1 19 22 3 := Z 3 0 1 (V (U ozk)) (V (U o19h))
lemma o19j : Aug 6 8 10 2 31 5 21 := Z 21 1 1 (V (U o194)) (V o19i)
lemma o19k : Aug 4 6 8 4 15 10 1 := Z 1 2 2 (V (U o18t)) (V (U ozs))
lemma o19l : Aug 6 6 8 6 13 13 3 := Z 3 3 3 (U (V (U o15n))) (V (U o15n))
lemma o19m : Aug 6 8 10 10 23 4 9 := Z 9 4 6 (V (U o19k)) (V o19l)
lemma o19n : Aug 8 10 12 12 9 30 21 := Z 21 2 10 (V (U o19j)) (V (U o19m))
lemma o19o : Aug 10 12 14 21 57 33 0 := Z 0 9 12 (V (U o19f)) (V (U o19n))
lemma o19p : Aug 4 4 8 0 13 17 1 := Z 1 0 0 (V (U obc)) (V (U o4m))
lemma o19q : Aug 4 4 8 2 8 15 1 := Z 1 0 2 (V (U otq)) (V (U od8))
lemma o19r : Aug 4 8 8 2 21 2 15 := Z 15 0 2 (V o19p) (V o19q)
lemma o19s : Aug 4 6 8 3 20 8 2 := Z 2 1 2 (V (U o18s)) (V (U ozs))
lemma o19t : Aug 6 8 8 5 18 4 18 := Z 18 2 3 (V (U o195)) (V (U o19s))
lemma o19u : Aug 8 8 10 7 6 33 16 := Z 16 2 5 (V (U o19r)) (V (U o19t))
lemma o19v : Aug 2 3 5 0 3 3 3 := Z 3 0 0 (V o10) o3o
lemma o19w : Aug 4 5 5 0 15 1 7 := X 15 0 0 o81 ol9
lemma o19x : Aug 4 5 7 1 19 10 0 := Z 0 1 0 (V (U o5e)) (V o19w)
lemma o19y : Aug 5 7 9 3 21 0 17 := Z 17 1 2 (V (U o19x)) (V o16p)
lemma o19z : Aug 5 7 9 4 20 7 10 := Z 10 2 2 (V (U os9)) (V o17q)
lemma o1a0 : Aug 7 9 10 7 7 27 17 := Z 17 3 4 (V (U o19y)) (V (U o19z))
lemma o1a1 : Aug 5 7 8 4 20 4 10 := Z 10 2 2 (V (U os9)) (V (U os9))
lemma o1a2 : Aug 7 8 10 8 8 20 16 := Z 16 4 4 (V (U o1a1)) (V (U o1a1))
lemma o1a3 : Aug 4 5 7 2 18 8 0 := Z 0 1 1 (V (U o18h)) (V (U o17t))
lemma o1a4 : Aug 5 7 8 4 16 0 16 := Z 16 2 2 (V (U o1a3)) (V (U o1a3))
lemma o1a5 : Aug 5 7 8 4 16 8 9 := Z 9 2 2 (V (U o16t)) (V (U o16t))
lemma o1a6 : Aug 7 8 10 8 8 25 12 := Z 12 4 4 (V (U o1a4)) (V (U o1a5))
lemma o1a7 : Aug 8 10 14 16 45 28 0 := Z 0 8 8 (V (U o1a2)) (V (U o1a6))
lemma o1a8 : Aug 4 5 7 2 15 9 1 := Z 1 1 1 (V (U o69)) (V ol3)
lemma o1a9 : Aug 5 7 9 5 21 1 12 := Z 12 2 3 (V (U o1a8)) (V o8f)
lemma o1aa : Aug 4 5 7 2 8 9 5 := Z 5 0 2 (V (U oqq)) (V o7e)
lemma o1ab : Aug 3 5 5 2 6 3 4 := Y 3 1 1 (U o41) osc
lemma o1ac : Aug 4 5 5 1 7 4 8 := Z 8 0 1 (V (U o13y)) (V (U okk))
lemma o1ad : Aug 5 5 7 3 7 12 5 := Z 5 2 1 (V (U o1ab)) (V (U o1ac))
lemma o1ae : Aug 5 7 9 5 21 10 5 := Z 5 2 3 (V (U o1aa)) (V (U o1ad))
lemma o1af : Aug 7 9 10 10 11 17 16 := Z 16 5 5 (V (U o1a9)) (V (U o1ae))
lemma o1ag : Aug 4 5 7 1 18 8 2 := Z 2 0 1 (V (U owp)) (V (U ou0))
lemma o1ah : Aug 1 3 4 0 7 2 0 := matrix_leaf (by decide)
lemma o1ai : Aug 3 3 4 0 4 7 1 := Y 7 0 0 (U o1ah) (U oh8)
lemma o1aj : Aug 3 4 5 0 11 2 4 := Z 4 0 0 (V (U o7c)) (V (U o1ai))
lemma o1ak : Aug 4 5 5 0 4 6 11 := Z 11 0 0 (V (U oay)) (V (U o1aj))
lemma o1al : Aug 5 5 7 1 10 18 3 := Z 3 1 0 (V (U osd)) (V (U o1ak))
lemma o1am : Aug 5 7 9 2 18 5 17 := Z 17 1 1 (V (U o1ag)) (V o1al)
lemma o1an : Aug 5 5 7 5 3 10 5 := Z 5 0 5 (V (U olx)) (V (U ok3))
lemma o1ao : Aug 5 7 9 9 11 5 6 := Z 6 4 5 (V (U o7i)) (V o1an)
lemma o1ap : Aug 7 9 10 11 10 23 9 := Z 9 2 9 (V (U o1am)) (V (U o1ao))
lemma o1aq : Aug 9 10 14 21 40 25 0 := Z 0 10 11 (V (U o1af)) (V (U o1ap))
lemma o1ar : Aug 10 14 17 37 53 0 24 := Z 24 16 21 (V (U o1a7)) (V (U o1aq))
lemma o1as : Aug 4 7 8 2 16 2 14 := Z 14 1 1 (V ohg) (V ohg)
lemma o1at : Aug 1 2 4 0 1 4 0 := matrix_leaf (by decide)
lemma o1au : Aug 2 3 4 0 7 1 2 := Y 1 0 0 (U o1at) (U o2k)
lemma o1av : Aug 3 4 4 0 3 3 7 := Z 7 0 0 (V (U o1au)) (V (U oh8))
lemma o1aw : Aug 4 4 5 1 5 10 2 := Z 2 1 0 (V (U o4s)) (V (U o1av))
lemma o1ax : Aug 4 5 7 2 15 5 4 := Z 4 1 1 (V (U okq)) (V (U o1aw))
lemma o1ay : Aug 5 7 8 4 14 5 13 := Z 13 2 2 (V (U o1ax)) (V (U o1a8))
lemma o1az : Aug 7 8 9 6 7 27 12 := Z 12 2 4 (V (U o1as)) (V (U o1ay))
lemma o1b0 : Aug 4 4 4 0 4 4 8 := Z 8 0 0 (V (U o5y)) (V (U o5y))
lemma o1b1 : Aug 4 4 7 0 7 14 4 := Z 4 0 0 (V (U ofs)) (V o1b0)
lemma o1b2 : Aug 4 4 5 0 5 10 4 := Z 4 0 0 (V (U ode)) (V (U ofs))
lemma o1b3 : Aug 4 5 7 1 17 6 4 := Z 4 1 0 (V (U om3)) (V (U o1b2))
lemma o1b4 : Aug 4 7 9 1 31 8 6 := Z 6 0 1 (V (U o1b1)) (V o1b3)
lemma o1b5 : Aug 4 4 5 0 4 6 8 := Z 8 0 0 (V (U o5y)) (V (U obd))
lemma o1b6 : Aug 4 5 7 0 13 12 4 := Z 4 0 0 (V (U or4)) (V (U o1b5))
lemma o1b7 : Aug 5 7 9 2 30 4 11 := Z 11 0 2 (V (U o1b6)) (V (U o16p))
lemma o1b8 : Aug 7 9 9 3 12 17 29 := Z 29 1 2 (V (U o1b4)) (V (U o1b7))
lemma o1b9 : Aug 4 7 9 5 23 1 7 := Z 7 0 5 (V (U o9o)) (V o16b)
lemma o1ba : Aug 4 4 5 2 3 4 6 := Z 6 0 2 (V (U o4a)) (U (V (U o4c)))
lemma o1bb : Aug 4 5 7 3 11 8 2 := Z 2 1 2 (V (U om3)) (V (U o1ba))
lemma o1bc : Aug 5 7 9 7 21 2 7 := Z 7 3 4 (V (U o1bb)) (V (U o16d))
lemma o1bd : Aug 7 9 9 12 3 14 16 := Z 16 5 7 (V (U o1b9)) (V (U o1bc))
lemma o1be : Aug 9 9 14 15 33 43 0 := Z 0 3 12 (V (U o1b8)) (U (V (U o1bd)))
lemma o1bf : Aug 9 14 18 30 66 0 28 := Z 28 15 15 (V o1be) (V o1be)
lemma m1xg : M 4 2 2 0 0 1 2 1 0 0 0 := I 0 0 0 m3 m2e
lemma m1xh : M 2 2 3 0 0 3 0 1 0 0 2 := K 0 0 0 mna mnn
lemma m1xi : M 4 2 3 0 0 6 2 1 0 0 2 := I 0 0 0 m1xh (N 1 2 0 2 o10)
lemma m1xj : M 4 2 5 0 0 7 2 1 0 0 0 := K 2 0 0 m1xg m1xi
lemma m1xk : M 2 2 2 0 0 2 0 1 0 2 0 := I 0 0 0 m19z (N 1 1 2 0 (V o1))
lemma m1xl : M 2 2 2 0 0 2 0 1 0 4 0 := I 0 0 0 mj (N 1 1 4 0 (V o1))
lemma m1xm : M 2 4 2 0 0 2 0 1 0 2 0 := J 2 0 0 m1xk m1xl
lemma m1xn : M 4 4 2 0 0 4 4 1 0 2 0 := I 0 0 0 m1xm (N 1 2 2 0 (V o2a))
lemma m1xo : M 4 4 5 2 5 5 2 1 0 2 0 := K 2 0 2 m1xn (N 1 0 2 2 (U (V (U ok1))))
lemma m1xp : M 4 6 5 2 5 5 4 1 0 0 0 := J 5 0 2 m1xj m1xo
lemma m1xq : M 4 2 2 0 0 0 4 1 4 0 0 := I 0 0 0 myn mkq
lemma m1xr : M 4 2 5 1 2 0 3 1 4 0 0 := K 3 0 1 m1xq (N 1 4 0 2 (U (V o11)))
lemma m1xs : M 4 6 5 1 6 0 15 1 4 0 0 := J 0 1 0 m1xr (N 1 4 2 0 (U oa5))
lemma m1xt : M 8 6 5 3 4 5 19 1 0 0 0 := I 4 2 1 m1xp m1xs
lemma m1xu : M 4 3 2 2 0 0 3 1 0 0 5 := I 0 0 2 m5r (N 1 2 0 5 (V ot))
lemma m1xv : M 2 1 3 0 0 0 1 1 0 0 7 := Q (by decide)
lemma m1xw : M 2 2 1 0 1 0 1 1 0 1 7 := R (by decide)
lemma m1xx : M 2 2 3 0 3 0 1 1 0 1 7 := K 1 0 0 m1xw m8b
lemma m1xy : M 2 3 3 0 3 0 2 1 0 0 7 := J 0 0 0 m1xv m1xx
lemma m1xz : M 4 3 3 0 3 1 5 1 0 0 7 := I 3 0 0 m1xy (N 1 2 0 7 o3o)
lemma m1y0 : M 4 3 5 2 3 1 3 1 0 0 5 := K 3 2 0 m1xu m1xz
lemma m1y1 : M 4 6 5 3 9 0 7 1 0 0 5 := J 0 2 1 m1y0 (N 1 0 3 5 (U o6u))
lemma m1y2 : M 8 6 5 3 9 2 19 1 0 0 5 := I 9 3 0 m1y1 (N 1 4 0 5 (V ony))
lemma m1y3 : M 8 6 10 6 13 7 16 1 0 0 0 := K 16 3 3 m1xt m1y2
lemma m1y4 : M 2 2 4 0 4 0 1 1 0 6 0 := I 4 0 0 mke (N 1 1 6 0 o2x)
lemma m1y5 : M 2 4 4 0 8 0 2 1 0 6 0 := J 0 0 0 m1y4 m1qy
lemma m1y6 : M 4 4 4 0 8 1 5 1 0 6 0 := I 8 0 0 m1y5 (N 1 2 6 0 o4l)
lemma m1y7 : M 4 4 1 0 0 1 8 1 0 10 0 := R (by decide)
lemma m1y8 : M 1 2 2 0 2 0 0 1 0 10 1 := P (by decide)
lemma m1y9 : M 2 2 2 0 2 0 1 1 0 10 1 := I 2 0 0 m1y8 (N 1 1 10 1 o4)
lemma m1ya : M 2 2 1 0 0 0 2 1 0 12 1 := R (by decide)
lemma m1yb : M 2 2 2 0 1 0 2 1 0 12 1 := K 2 0 0 m1ya (N 1 0 12 2 (U (V (U o4))))
lemma m1yc : M 2 4 2 0 3 0 3 1 0 10 1 := J 0 0 0 m1y9 m1yb
lemma m1yd : M 4 4 2 0 3 0 8 1 0 10 1 := I 3 0 0 m1yc (N 1 2 10 1 (V o4k))
lemma m1ye : M 4 4 3 0 5 0 8 1 0 10 1 := K 8 0 0 m1yd (N 1 0 10 3 (U (V (U o49))))
lemma m1yf : M 4 4 4 0 5 1 8 1 0 10 0 := K 8 0 0 m1y7 m1ye
lemma m1yg : M 4 8 4 0 13 1 13 1 0 6 0 := J 1 0 0 m1y6 m1yf
lemma m1yh : M 8 8 4 2 11 2 25 1 0 6 0 := I 11 0 2 m1yg (N 1 4 6 0 (V o18q))
lemma m1yi : M 8 8 10 7 26 6 20 1 0 6 0 := K 20 2 5 m1yh (N 1 0 6 4 (U (V (U o18v))))
lemma m1yj : M 8 14 10 13 39 0 36 1 0 0 0 := J 0 6 7 m1y3 m1yi
lemma m1yk : M 4 7 4 1 10 1 11 1 0 0 10 := J 1 1 0 m9g (N 1 0 3 10 (U ob8))
lemma m1yl : M 4 7 4 1 10 1 11 1 0 0 14 := J 1 1 0 m9s (N 1 0 3 14 (U ob8))
lemma m1ym : M 4 7 8 2 20 2 10 1 0 0 10 := K 10 1 1 m1yk m1yl
lemma m1yn : M 8 7 8 6 16 6 17 1 0 0 10 := I 16 2 4 m1ym (N 1 4 0 10 o18w)
lemma m1yo : M 8 14 8 12 31 0 37 1 0 0 10 := J 0 6 6 m1yn (N 1 0 7 10 (U o190))
lemma m1yp : M 8 14 18 25 70 0 24 1 0 0 0 := K 24 13 12 m1yj m1yo
lemma m1yq : M 2 3 4 1 3 1 1 1 8 0 0 := K 1 0 1 m1u8 (N 1 8 0 2 (V o1g))
lemma m1yr : M 2 6 4 1 6 1 4 1 8 0 0 := J 1 1 0 m1yq (N 1 8 3 0 ogi)
lemma m1ys : M 1 2 4 0 2 2 0 1 10 0 0 := P (by decide)
lemma m1yt : M 3 2 1 0 0 0 3 1 11 0 0 := R (by decide)
lemma m1yu : M 3 2 1 0 0 0 3 1 11 0 1 := R (by decide)
lemma m1yv : M 3 2 2 0 0 0 3 1 11 0 0 := K 3 0 0 m1yt m1yu
lemma m1yw : M 3 2 4 1 1 0 2 1 11 0 0 := K 2 0 1 m1yv (N 1 11 0 2 (U (V oi)))
lemma m1yx : M 4 2 4 1 1 2 2 1 10 0 0 := I 1 0 1 m1ys m1yw
lemma m1yy : M 4 6 4 1 6 2 10 1 10 0 0 := J 2 1 0 m1yx (N 1 10 2 0 (U o191))
lemma m1yz : M 6 6 4 2 5 3 14 1 8 0 0 := I 5 1 1 m1yr m1yy
lemma m1z0 : M 6 6 8 4 12 6 12 1 8 0 0 := K 12 2 2 m1yz (N 1 8 0 4 (U (V (U osp))))
lemma m1z1 : M 3 3 2 0 0 0 6 1 14 0 0 := J 0 0 0 m1dc (N 1 14 2 0 (U (V oz)))
lemma m1z2 : M 3 3 4 0 0 2 6 1 14 0 0 := K 6 0 0 m1z1 (N 1 14 0 2 (V (U o75)))
lemma m1z3 : M 3 6 4 2 4 0 8 1 14 0 0 := J 0 0 2 m1z2 (N 1 14 3 0 (U o30))
lemma m1z4 : M 1 3 4 1 4 0 0 1 17 0 0 := P (by decide)
lemma m1z5 : M 2 1 4 0 2 2 0 1 18 0 0 := Q (by decide)
lemma m1z6 : M 1 2 4 0 3 0 1 1 18 1 0 := P (by decide)
lemma m1z7 : M 1 2 4 0 3 2 0 1 19 1 0 := P (by decide)
lemma m1z8 : M 2 2 4 0 3 2 1 1 18 1 0 := I 3 0 0 m1z6 m1z7
lemma m1z9 : M 2 3 4 0 5 2 1 1 18 0 0 := J 2 0 0 m1z5 m1z8
lemma m1za : M 3 3 4 1 4 2 1 1 17 0 0 := I 4 1 0 m1z4 m1z9
lemma m1zb : M 3 6 4 1 5 2 7 1 17 0 0 := J 2 1 0 m1za (N 1 17 3 0 oi7)
lemma m1zc : M 6 6 4 3 3 2 15 1 14 0 0 := I 3 2 1 m1z3 m1zb
lemma m1zd : M 6 6 8 3 13 4 15 1 14 0 0 := K 15 3 0 m1zc (N 1 14 0 4 (U (V (U o192))))
lemma m1ze : M 12 6 8 7 9 10 27 1 8 0 0 := I 9 4 3 m1z0 m1zd
lemma m1zf : M 12 14 8 17 24 0 61 1 8 0 0 := J 0 7 10 m1ze (N 1 8 6 0 (U (V o198)))
lemma m1zg : M 12 14 18 38 57 0 40 1 8 0 0 := K 40 17 21 m1zf (N 1 8 0 8 (V (U o19o)))
lemma m1zh : M 20 14 18 63 32 0 64 1 0 0 0 := I 32 25 38 m1yp m1zg
lemma m1zi : M 4 2 2 0 0 3 3 1 0 0 22 := I 0 0 0 m13f (N 1 1 0 22 (U (V of)))
lemma m1zj : M 4 4 2 0 1 3 6 1 0 0 22 := J 3 0 0 m1zi (N 1 0 2 22 (U (V o4j)))
lemma m1zk : M 4 4 2 0 4 0 6 1 0 0 24 := I 4 0 0 mmb (N 1 2 0 24 (V o4t))
lemma m1zl : M 4 4 4 0 5 3 6 1 0 0 22 := K 6 0 0 m1zj m1zk
lemma m1zm : M 4 6 4 1 7 2 9 1 0 0 22 := J 2 0 1 m1zl (N 1 0 4 22 (U o4s))
lemma m1zn : M 4 6 8 2 17 2 8 1 0 0 18 := K 8 1 1 ma5 m1zm
lemma m1zo : M 10 6 8 6 13 7 20 1 0 0 18 := I 13 2 4 m1zn (N 1 4 0 18 (U osq))
lemma m1zp : M 10 14 8 13 29 0 53 1 0 0 18 := J 0 6 7 m1zo (N 1 0 6 18 (U (V o19u)))
lemma m1zq : M 2 1 2 0 0 0 1 1 0 0 26 := Q (by decide)
lemma m1zr : M 2 3 2 0 2 0 2 1 0 0 26 := J 0 0 0 m1zq mgo
lemma m1zs : M 2 3 4 0 4 0 2 1 0 0 26 := K 2 0 0 m1zr mgx
lemma m1zt : M 5 3 4 0 4 4 5 1 0 0 26 := I 4 0 0 m1zs (N 1 2 0 26 ozv)
lemma m1zu : M 5 7 4 2 10 2 10 1 0 0 26 := J 2 0 2 m1zt (N 1 0 3 26 (U (V o7e)))
lemma m1zv : M 1 2 2 0 0 0 0 1 0 0 30 := P (by decide)
lemma m1zw : M 2 2 2 0 0 0 2 1 0 0 30 := I 0 0 0 m1zv (N 1 1 0 30 o1)
lemma m1zx : M 2 5 2 0 3 0 5 1 0 0 30 := J 0 0 0 m1zw (N 1 0 2 30 (V of))
lemma m1zy : M 5 5 2 0 3 3 8 1 0 0 30 := I 3 0 0 m1zx (N 1 2 0 30 (V (U o19v)))
lemma m1zz : M 1 2 3 0 0 0 0 1 0 0 32 := P (by decide)
lemma m200 : M 3 2 3 0 0 3 2 1 0 0 32 := I 0 0 0 m1zz (N 1 1 0 32 o10)
lemma m201 : M 3 5 3 0 5 3 3 1 0 0 32 := J 3 0 0 m200 (N 1 0 2 32 (U (V (U o3p))))
lemma m202 : M 5 5 3 0 5 4 8 1 0 0 32 := I 5 0 0 m201 (N 1 3 0 32 (V oke))
lemma m203 : M 5 5 5 0 8 7 8 1 0 0 30 := K 8 0 0 m1zy m202
lemma m204 : M 5 7 5 2 10 5 10 1 0 0 30 := J 5 0 2 m203 (N 1 0 5 30 (U o17n))
lemma m205 : M 5 7 9 4 20 7 8 1 0 0 26 := K 8 2 2 m1zu m204
lemma m206 : M 10 7 9 7 17 7 25 1 0 0 26 := I 17 4 3 m205 (N 1 5 0 26 o19y)
lemma m207 : M 10 14 9 14 34 0 52 1 0 0 26 := J 0 7 7 m206 (N 1 0 7 26 (U (V o1a0)))
lemma m208 : M 10 14 17 27 63 0 39 1 0 0 18 := K 39 13 14 m1zp m207
lemma m209 : M 20 14 17 64 26 0 63 1 0 0 18 := I 26 27 37 m208 (N 1 10 0 18 o1ar)
lemma m20a : M 20 14 35 127 58 0 0 1 0 0 0 := K 0 63 64 m1zh m209
lemma m20b : M 2 3 4 1 3 1 1 0 2 0 0 := K 1 0 1 mhh (N 0 2 0 2 (V o1g))
lemma m20c : M 4 3 4 1 3 3 2 0 0 0 0 := I 3 0 1 m1ww m20b
lemma m20d : M 4 7 4 1 6 3 11 0 0 0 0 := J 3 1 0 m20c (N 0 0 3 0 otq)
lemma m20e : M 4 7 8 1 22 3 11 0 0 0 0 := K 11 1 0 m20d (N 0 0 0 4 (V (U o9o)))
lemma m20f : M 2 2 3 1 0 1 1 0 4 1 0 := K 1 0 1 (N 0 4 1 0 (V (U o4))) m1ml
lemma m20g : M 2 3 3 1 1 1 1 0 4 0 0 := J 1 0 1 m1mj m20f
lemma m20h : M 5 3 3 1 1 4 3 0 4 0 0 := I 1 1 0 m20g m1sg
lemma m20i : M 5 7 3 2 3 3 11 0 4 0 0 := J 3 1 1 m20h (N 0 4 3 0 (U (V (U okk))))
lemma m20j : M 5 7 8 6 17 3 7 0 4 0 0 := K 7 2 4 m20i (N 0 4 0 3 (V (U ose)))
lemma m20k : M 9 7 8 7 16 6 18 0 0 0 0 := I 16 1 6 m20e m20j
lemma m20l : M 9 14 8 13 28 0 45 0 0 0 0 := J 0 7 6 m20k (N 0 0 7 0 (U (V o1az)))
lemma m20m : M 9 14 17 28 61 0 30 0 0 0 0 := K 30 13 15 m20l (N 0 0 0 8 (V o1be))
lemma m20n : M 9 14 35 58 127 0 0 0 0 0 0 := K 0 28 30 m20m (N 0 0 0 17 o1bf)
lemma leaf55 : Aug 14 29 35 187 0 0 0 := (U (combine (by decide) m20a m20n))
lemma o1bg : Aug 4 4 5 1 4 7 5 := Z 5 0 1 (V (U o6a)) (V (U oa9))
lemma o1bh : Aug 4 6 7 3 10 8 5 := Z 5 1 2 (V (U osz)) (V o18t)
lemma o1bi : Aug 2 3 7 0 9 1 3 := Z 3 0 0 o3o ox
lemma o1bj : Aug 1 7 7 0 21 0 4 := matrix_leaf (by decide)
lemma o1bk : Aug 2 2 7 0 6 8 0 := X 6 0 0 o117 o117
lemma o1bl : Aug 2 4 7 0 9 6 2 := Y 6 0 0 o118 (U o1bk)
lemma o1bm : Aug 2 7 7 0 21 2 6 := Z 6 0 0 (V ogw) (V o1bl)
lemma o1bn : Aug 3 7 7 0 21 2 10 := X 21 0 0 o1bj o1bm
lemma o1bo : Aug 3 6 7 6 10 2 0 := Z 0 3 3 (V ov4) (V o5v)
lemma o1bp : Aug 6 7 7 7 14 3 9 := Z 9 6 1 (V (U o1bo)) (V (U o15g))
lemma o1bq : Aug 4 4 5 0 0 5 12 := Z 12 0 0 (V (U oa2)) (V (U ocu))
lemma o1br : Aug 4 6 7 2 7 9 8 := Z 8 1 1 (V (U ozw)) (V oo4)
lemma o1bs : Aug 6 7 8 4 18 16 5 := Z 5 2 2 (V (U o1br)) (V (U o1br))
lemma o1bt : Aug 4 5 7 4 7 7 3 := Z 3 2 2 (V (U ok2)) (V o7e)
lemma o1bu : Aug 5 7 8 8 14 6 3 := Z 3 4 4 (V (U o1bt)) (V (U o1bt))
lemma o1bv : Aug 4 6 7 1 6 11 9 := Z 9 1 0 (V (U ozw)) (V ozy)
lemma o1bw : Aug 4 6 7 2 5 8 10 := Z 10 1 1 (V (U obf)) (V o18s)
lemma o1bx : Aug 6 7 8 3 19 19 4 := Z 4 1 2 (V (U o1bv)) (V (U o1bw))
lemma o1by : Aug 7 8 11 11 25 7 11 := Z 11 8 3 (V (U o1bu)) (V (U o1bx))
lemma o1bz : Aug 4 5 7 3 5 10 4 := Z 4 1 2 (V (U of3)) (V orr)
lemma o1c0 : Aug 3 6 7 3 18 5 0 := Z 0 0 3 (V (U o103)) (V oc9)
lemma o1c1 : Aug 6 7 7 4 16 1 17 := Z 17 3 1 (V (U o1c0)) (V (U o13o))
lemma o1c2 : Aug 2 5 5 0 5 3 5 := Z 5 0 0 (V o2n) (V ou8)
lemma o1c3 : Aug 3 5 7 0 6 9 6 := Z 6 0 0 (V okn) (V ovy)
lemma o1c4 : Aug 3 6 7 3 14 0 6 := Z 6 0 3 (V op8) (V olp)
lemma o1c5 : Aug 2 3 6 1 9 1 1 := Y 1 0 1 (U o14) (U oph)
lemma o1c6 : Aug 3 4 6 2 4 8 1 := Y 8 1 1 (U o1c5) (U ovk)
lemma o1c7 : Aug 4 6 7 4 13 7 2 := Z 2 2 2 (V (U o1c6)) (V (U o11y))
lemma o1c8 : Aug 6 7 7 7 7 8 10 := Z 10 3 4 (V (U o1c4)) (V (U o1c7))
lemma o1c9 : Aug 4 5 7 1 5 10 8 := Z 8 1 0 (V (U okk)) (V o5f)
lemma o1ca : Aug 4 5 7 2 4 8 8 := Z 8 1 1 (V (U o8d)) (V ou0)
lemma o1cb : Aug 5 7 8 3 18 16 3 := Z 3 1 2 (V (U o1c9)) (V (U o1ca))
lemma o1cc : Aug 4 4 6 1 6 9 4 := Z 4 1 0 (V (U ocg)) (V o142)
lemma o1cd : Aug 4 6 7 2 13 5 8 := Z 8 1 1 (V (U opk)) (V o1cc)
lemma o1ce : Aug 6 7 8 4 17 10 11 := Z 11 2 2 (V (U o1cd)) (V (U o18e))
lemma o1cf : Aug 7 8 11 7 26 14 14 := Z 14 3 4 (V (U o1cb)) (V (U o1ce))
lemma o1cg : Aug 4 5 7 2 4 15 3 := Z 3 1 1 (V (U ofd)) (V oub)
lemma o1ch : Aug 5 7 8 4 23 11 2 := Z 2 2 2 (V (U o1ca)) (V (U o1cg))
lemma o1ci : Aug 4 6 7 2 5 15 4 := Z 4 0 2 (V (U oir)) (V oiw)
lemma o1cj : Aug 6 7 8 4 23 14 3 := Z 3 2 2 (V (U o1bw)) (V (U o1ci))
lemma o1ck : Aug 7 8 11 8 25 5 19 := Z 19 4 4 (V (U o1ch)) (V (U o1cj))
lemma o1cl : Aug 8 11 14 15 19 33 18 := Z 18 7 8 (V (U o1cf)) (V (U o1ck))
lemma o1cm : Aug 3 4 7 0 10 3 6 := Z 6 0 0 (V oc8) ofs
lemma o1cn : Aug 4 4 7 0 2 12 8 := Z 8 0 0 (V (U o4b)) obz
lemma o1co : Aug 3 3 7 1 6 9 1 := Z 1 0 1 (V (U o5j)) o5t
lemma o1cp : Aug 3 4 7 2 11 5 1 := Z 1 1 1 (V (U ojj)) (V oa9)
lemma o1cq : Aug 3 7 7 3 20 2 4 := Z 4 1 2 (V (U o1co)) (V o1cp)
lemma o1cr : Aug 4 4 7 1 9 14 1 := Z 1 0 1 (U (V (U o52))) ohf
lemma o1cs : Aug 4 7 7 4 19 2 6 := Z 6 3 1 (V (U o10f)) (V (U o1cr))
lemma o1ct : Aug 7 7 7 7 4 10 16 := Z 16 3 4 (V (U o1cq)) (V (U o1cs))
lemma o1cu : Aug 3 4 7 0 13 6 3 := Z 3 0 0 (V (U ob4)) (V ofs)
lemma o1cv : Aug 4 4 7 2 0 11 6 := Z 6 0 2 (V (U o4b)) o53
lemma o1cw : Aug 4 7 7 2 6 9 11 := Z 11 0 2 (V (U o1cu)) (V o1cv)
lemma o1cx : Aug 3 4 7 1 11 1 5 := Z 5 0 1 (V oc8) obv
lemma o1cy : Aug 4 7 7 2 6 10 10 := Z 10 1 1 (V (U o1cx)) (V o16y)
lemma o1cz : Aug 7 7 8 4 19 21 4 := Z 4 2 2 (V (U o1cw)) (V (U o1cy))
lemma o1d0 : Aug 7 8 14 8 38 8 17 := Z 17 4 4 (V o1cz) (V o1cz)
lemma o1d1 : Aug 2 4 7 0 10 2 4 := Z 4 0 0 (V o7c) oa8
lemma o1d2 : Aug 2 5 7 0 15 1 5 := Z 5 0 0 (V oke) (V o2b)
lemma o1d3 : Aug 3 4 7 1 10 7 2 := Z 2 0 1 (V oi7) oaf
lemma o1d4 : Aug 4 7 7 3 16 4 8 := Z 8 1 2 (V (U o1d3)) (V os2)
lemma o1d5 : Aug 3 4 7 1 9 6 3 := Z 3 0 1 (V ozv) orm
lemma o1d6 : Aug 4 7 7 3 16 5 7 := Z 7 1 2 (V (U o1d5)) (V (U orv))
lemma o1d7 : Aug 7 7 8 6 9 15 13 := Z 13 3 3 (V (U o1d4)) (V (U o1d6))
lemma o1d8 : Aug 4 6 8 3 15 10 3 := Z 3 1 2 (V (U o143)) (V (U o11y))
lemma o1d9 : Aug 4 6 8 4 14 8 3 := Z 3 2 2 (V (U o10p)) (V (U o10p))
lemma o1da : Aug 6 8 8 7 18 6 11 := Z 11 3 4 (V (U o1d8)) (V (U o1d9))
lemma o1db : Aug 4 4 8 0 13 15 2 := Z 2 0 0 (V (U obz)) (V (U ob8))
lemma o1dc : Aug 4 8 8 0 26 4 15 := Z 15 0 0 (V o1db) (V o1db)
lemma o1dd : Aug 4 4 8 4 7 9 1 := Z 1 2 2 (V orf) (V (U otw))
lemma o1de : Aug 4 8 8 8 18 2 3 := Z 3 4 4 (V (U o1dd)) (V (U o1dd))
lemma o1df : Aug 8 8 8 8 7 17 18 := Z 18 0 8 (V (U o1dc)) (U (V (U o1de)))
lemma o1dg : Aug 8 8 14 15 13 29 10 := Z 10 7 8 (V (U o1da)) (V o1df)
lemma o1dh : Aug 2 4 7 0 2 6 4 := Z 4 0 0 (V o78) o52
lemma o1di : Aug 2 7 7 0 7 6 6 := Z 6 0 0 (V o119) (V o1dh)
lemma o1dj : Aug 2 5 7 0 17 3 3 := Z 3 0 0 (V o58) (V o13y)
lemma o1dk : Aug 5 5 7 0 4 17 10 := Z 10 0 0 (V (U o86)) (V (U o9t))
lemma o1dl : Aug 5 7 7 0 7 13 17 := Z 17 0 0 (V (U o1dj)) (V o1dk)
lemma o1dm : Aug 7 7 7 0 7 19 23 := X 7 0 0 o1di o1dl
lemma o1dn : Aug 1 3 7 0 7 0 2 := matrix_leaf (by decide)
lemma o1do : Aug 3 3 7 3 4 6 0 := Z 0 0 3 (V o5j) oz8
lemma o1dp : Aug 3 4 7 3 6 4 2 := Y 4 0 3 (U o1dn) (U o1do)
lemma o1dq : Aug 3 7 7 4 15 3 3 := Z 3 1 3 (V (U o1co)) (V o1dp)
lemma o1dr : Aug 7 7 7 7 7 11 12 := Z 12 4 3 (V (U o1dq)) (V (U o1d4))
lemma o1ds : Aug 7 7 14 7 14 34 12 := Z 12 0 7 (V o1dm) o1dr
lemma o1dt : Aug 3 4 7 1 13 3 3 := Z 3 1 0 (V (U o5t)) obd
lemma o1du : Aug 4 4 7 1 3 13 5 := Z 5 1 0 (V (U obv)) (V obz)
lemma o1dv : Aug 4 7 7 2 6 8 12 := Z 12 1 1 (V (U o1dt)) (V o1du)
lemma o1dw : Aug 7 7 8 4 17 23 4 := Z 4 2 2 (V (U o1dv)) (V (U o1cw))
lemma o1dx : Aug 3 4 7 3 11 2 1 := Z 1 1 2 (V (U o5t)) o7d
lemma o1dy : Aug 4 4 7 2 6 12 2 := Z 2 0 2 (V (U ofs)) (V (U o5z))
lemma o1dz : Aug 4 7 7 5 8 3 9 := Z 9 3 2 (V (U o1dx)) (V o1dy)
lemma o1e0 : Aug 4 4 7 3 3 10 3 := Z 3 1 2 (V (U obv)) (V oc1)
lemma o1e1 : Aug 4 7 7 5 8 4 8 := Z 8 2 3 (V (U o1cp)) (V o1e0)
lemma o1e2 : Aug 7 7 8 10 7 17 3 := Z 3 5 5 (V (U o1dz)) (V (U o1e1))
lemma o1e3 : Aug 7 8 14 14 24 7 13 := Z 13 4 10 (V o1dw) (V o1e2)
lemma o1e4 : Aug 7 14 15 21 58 25 0 := Z 0 7 14 (V (U o1ds)) (V o1e3)
lemma o1e5 : Aug 3 4 7 0 14 7 2 := Z 2 0 0 (V (U o6n)) (V obd)
lemma o1e6 : Aug 4 7 7 0 21 2 14 := Z 14 0 0 (V (U o1e5)) (V o9g)
lemma o1e7 : Aug 3 4 7 2 7 8 1 := Z 1 0 2 (V oi7) (V o7d)
lemma o1e8 : Aug 4 7 7 7 14 2 2 := Z 2 2 5 (V (U o1e7)) (V (U os3))
lemma o1e9 : Aug 7 7 8 7 4 16 14 := Z 14 0 7 (V (U o1e6)) (V (U o1e8))
lemma o1ea : Aug 4 7 7 2 13 6 10 := Z 10 1 1 (V (U o10d)) (V o16y)
lemma o1eb : Aug 3 4 7 2 9 5 2 := Z 2 1 1 (V (U oy6)) orm
lemma o1ec : Aug 4 4 7 3 5 8 3 := Z 3 1 2 (V (U oa9)) otw
lemma o1ed : Aug 4 7 7 5 10 5 6 := Z 6 2 3 (V (U o1eb)) (V o1ec)
lemma o1ee : Aug 7 7 8 7 11 16 8 := Z 8 2 5 (V (U o1ea)) (V (U o1ed))
lemma o1ef : Aug 7 8 14 14 15 22 9 := Z 9 7 7 (V o1e9) (V o1ee)
lemma o1eg : Aug 4 4 8 0 14 14 2 := Z 2 0 0 (V (U ob8)) (V (U ob8))
lemma o1eh : Aug 4 4 8 2 9 12 2 := Z 2 0 2 (V (U o142)) (V (U oc1))
lemma o1ei : Aug 4 8 8 2 23 4 12 := Z 12 0 2 (V o1eg) (V o1eh)
lemma o1ej : Aug 4 4 8 4 7 7 2 := Z 2 2 2 (U otw) otw
lemma o1ek : Aug 4 8 8 6 19 4 5 := Z 5 2 4 (V (U o1eh)) (V o1ej)
lemma o1el : Aug 8 8 8 8 8 17 17 := Z 17 2 6 (V (U o1ei)) (V (U o1ek))
lemma o1em : Aug 8 8 14 15 14 28 10 := Z 10 7 8 (V (U o1da)) o1el
lemma o1en : Aug 8 14 15 29 50 19 0 := Z 0 14 15 (V (U o1ef)) (V (U o1em))
lemma o1eo : Aug 14 15 15 50 44 0 29 := Z 29 21 29 (V (U o1e4)) (V (U o1en))
lemma m20o : M 2 2 1 0 0 1 0 1 0 1 0 := R (by decide)
lemma m20p : M 1 2 2 0 1 1 0 1 1 1 1 := P (by decide)
lemma m20q : M 2 2 2 0 1 1 0 1 0 1 1 := I 1 0 0 m10c m20p
lemma m20r : M 2 2 3 0 1 2 0 1 0 1 0 := K 0 0 0 m20o m20q
lemma m20s : M 2 3 3 0 1 2 0 1 0 0 0 := J 2 0 0 mtc m20r
lemma m20t : M 3 1 2 0 1 0 0 1 2 1 1 := Q (by decide)
lemma m20u : M 3 2 2 0 1 0 3 1 2 0 1 := J 0 0 0 (N 1 2 0 1 (U (V oz))) m20t
lemma m20v : M 3 2 3 0 1 0 3 1 2 0 0 := K 3 0 0 m6a m20u
lemma m20w : M 3 3 3 0 1 0 6 1 2 0 0 := J 0 0 0 m20v (N 1 2 2 0 (U o23))
lemma m20x : M 5 3 3 0 1 2 6 1 0 0 0 := I 1 0 0 m20s m20w
lemma m20y : M 3 3 1 0 1 0 4 1 0 0 3 := R (by decide)
lemma m20z : M 3 3 1 0 0 1 4 1 0 0 4 := R (by decide)
lemma m210 : M 3 3 2 0 1 1 4 1 0 0 3 := K 4 0 0 m20y m20z
lemma m211 : M 1 3 2 0 2 0 0 1 0 0 5 := P (by decide)
lemma m212 : M 3 3 2 0 2 0 4 1 0 0 5 := I 2 0 0 m211 (N 1 1 0 5 (V o1l))
lemma m213 : M 3 3 4 0 3 1 4 1 0 0 3 := K 4 0 0 m210 m212
lemma m214 : M 5 3 4 1 2 4 5 1 0 0 3 := I 2 0 1 m213 (N 1 3 0 3 o68)
lemma m215 : M 5 3 7 1 3 6 5 1 0 0 0 := K 5 0 1 m20x m214
lemma m216 : M 1 4 3 0 4 0 0 1 0 3 0 := P (by decide)
lemma m217 : M 5 4 3 0 4 2 8 1 0 3 0 := I 4 0 0 m216 (N 1 1 3 0 (U (V (U obd))))
lemma m218 : M 5 4 7 1 9 6 7 1 0 3 0 := K 7 0 1 m217 (N 1 0 3 3 (U (V o1bg)))
lemma m219 : M 5 7 7 2 12 5 12 1 0 0 0 := J 5 1 1 m215 m218
lemma m21a : M 2 3 2 0 0 0 4 1 7 0 0 := J 0 0 0 m37 (N 1 7 2 0 (U o1))
lemma m21b : M 2 1 2 0 0 2 0 1 9 0 0 := Q (by decide)
lemma m21c : M 2 1 2 0 0 2 0 1 9 1 0 := Q (by decide)
lemma m21d : M 2 2 2 0 0 2 1 1 9 1 0 := J 2 0 0 m21c (N 1 9 2 0 (U o4))
lemma m21e : M 2 3 2 0 0 2 1 1 9 0 0 := J 2 0 0 m21b m21d
lemma m21f : M 4 3 2 0 0 2 5 1 7 0 0 := I 0 0 0 m21a m21e
lemma m21g : M 6 3 2 0 0 2 9 1 5 0 0 := I 0 0 0 meg m21f
lemma m21h : M 6 3 3 0 0 5 9 1 5 0 0 := K 9 0 0 m21g (N 1 5 0 2 (U (V (U odk))))
lemma m21i : M 6 3 7 3 0 10 6 1 5 0 0 := K 6 0 3 m21h (N 1 5 0 3 (U (V olp)))
lemma m21j : M 6 7 7 6 8 7 11 1 5 0 0 := J 7 3 3 m21i (N 1 5 3 0 (U o1bh))
lemma m21k : M 11 7 7 8 6 12 23 1 0 0 0 := I 6 2 6 m219 m21j
lemma m21l : M 2 4 3 0 6 0 2 1 0 0 7 := J 0 0 0 mry (N 1 0 2 7 (U o2l))
lemma m21m : M 2 2 2 0 0 0 2 1 0 0 12 := I 0 0 0 mcd (N 1 1 0 12 o1)
lemma m21n : M 2 4 2 0 4 0 2 1 0 0 12 := J 0 0 0 m21m (N 1 0 2 12 (U (V o8)))
lemma m21o : M 2 4 4 0 6 1 2 1 0 0 10 := K 2 0 0 mca m21n
lemma m21p : M 2 4 7 0 12 1 2 1 0 0 7 := K 2 0 0 m21l m21o
lemma m21q : M 2 7 7 0 21 1 5 1 0 0 7 := J 1 0 0 m21p (N 1 0 4 7 o1bi)
lemma m21r : M 5 7 7 0 21 3 15 1 0 0 7 := I 21 0 0 m21q (N 1 2 0 7 o1bn)
lemma m21s : M 11 7 7 7 14 6 24 1 0 0 7 := I 14 0 7 m21r (N 1 5 0 7 o1bp)
lemma m21t : M 11 7 14 15 20 18 16 1 0 0 0 := K 16 8 7 m21k m21s
lemma m21u : M 2 1 2 1 0 0 0 1 0 7 1 := Q (by decide)
lemma m21v : M 2 1 2 0 0 1 1 1 0 8 1 := Q (by decide)
lemma m21w : M 2 2 2 1 0 0 1 1 0 7 1 := J 0 1 0 m21u m21v
lemma m21x : M 2 2 3 1 0 0 1 1 0 7 0 := K 1 0 1 muq m21w
lemma m21y : M 2 4 3 1 0 0 3 1 0 7 0 := J 0 1 0 m21x mux
lemma m21z : M 5 4 3 1 0 3 10 1 0 7 0 := I 0 1 0 m21y (N 1 2 7 0 (V o4f))
lemma m220 : M 5 4 7 2 5 4 9 1 0 7 0 := K 9 1 1 m21z (N 1 0 7 3 (U (V o17t)))
lemma m221 : M 3 1 3 0 1 4 0 1 0 11 0 := Q (by decide)
lemma m222 : M 3 1 3 0 0 4 1 1 0 12 0 := Q (by decide)
lemma m223 : M 3 2 3 0 1 4 1 1 0 11 0 := J 4 0 0 m221 m222
lemma m224 : M 1 2 3 0 2 0 0 1 0 13 0 := P (by decide)
lemma m225 : M 3 2 3 0 2 4 0 1 0 13 0 := I 2 0 0 m224 (N 1 1 13 0 o1l)
lemma m226 : M 3 4 3 0 3 4 1 1 0 11 0 := J 4 0 0 m223 m225
lemma m227 : M 5 4 3 1 2 5 4 1 0 11 0 := I 2 0 1 m226 (N 1 3 11 0 (V o68))
lemma m228 : M 5 4 7 1 14 5 4 1 0 11 0 := K 4 1 0 m227 (N 1 0 11 3 (U (V o1bq)))
lemma m229 : M 5 8 7 3 19 3 13 1 0 7 0 := J 3 2 1 m220 m228
lemma m22a : M 11 8 7 7 15 8 29 1 0 7 0 := I 15 3 4 m229 (N 1 5 7 0 (V o1bs))
lemma m22b : M 11 8 14 18 26 15 18 1 0 7 0 := K 18 7 11 m22a (N 1 0 7 7 (U (V (U o1by))))
lemma m22c : M 11 15 14 33 46 0 34 1 0 0 0 := J 0 15 18 m21t m22b
lemma m22d : M 1 3 3 0 3 0 0 1 0 0 14 := P (by decide)
lemma m22e : M 5 3 3 3 0 1 3 1 0 0 14 := I 0 0 3 m22d (N 1 1 0 14 (U (V o43)))
lemma m22f : M 2 1 2 0 0 0 1 1 0 0 17 := Q (by decide)
lemma m22g : M 2 3 2 0 2 0 2 1 0 0 17 := J 0 0 0 m22f m1oh
lemma m22h : M 2 3 4 0 4 0 2 1 0 0 17 := K 2 0 0 m22g m1oq
lemma m22i : M 5 3 4 2 2 2 4 1 0 0 17 := I 2 0 2 m22h (N 1 2 0 17 o5u)
lemma m22j : M 5 3 7 5 2 3 1 1 0 0 14 := K 1 3 2 m22e m22i
lemma m22k : M 5 7 7 8 12 0 5 1 0 0 14 := J 0 5 3 m22j (N 1 0 3 14 (U o1bz))
lemma m22l : M 11 7 7 12 8 1 22 1 0 0 14 := I 8 8 4 m22k (N 1 5 0 14 o1c1)
lemma m22m : M 2 4 2 0 2 0 4 1 0 0 21 := J 0 0 0 m1e4 (N 1 0 2 21 (U o3))
lemma m22n : M 5 4 2 0 2 1 11 1 0 0 21 := I 2 0 0 m22m (N 1 2 0 21 (V (U oh8)))
lemma m22o : M 2 2 1 0 0 0 2 1 0 0 25 := R (by decide)
lemma m22p : M 2 2 2 0 0 0 2 1 0 0 26 := I 0 0 0 mqg (N 1 1 0 26 o1)
lemma m22q : M 2 2 3 0 0 0 2 1 0 0 25 := K 2 0 0 m22o m22p
lemma m22r : M 2 2 5 0 0 0 2 1 0 0 23 := K 2 0 0 m16s m22q
lemma m22s : M 5 2 5 0 0 5 6 1 0 0 23 := I 0 0 0 m22r (N 1 2 0 23 (U o3z))
lemma m22t : M 5 4 5 0 3 5 11 1 0 0 23 := J 5 0 0 m22s (N 1 0 2 23 (U o1c2))
lemma m22u : M 5 4 7 0 5 6 11 1 0 0 21 := K 11 0 0 m22n m22t
lemma m22v : M 5 7 7 0 14 6 17 1 0 0 21 := J 6 0 0 m22u (N 1 0 4 21 (U o1c3))
lemma m22w : M 11 7 7 7 7 14 27 1 0 0 21 := I 7 0 7 m22v (N 1 5 0 21 o1c8)
lemma m22x : M 11 7 14 19 15 15 15 1 0 0 14 := K 15 12 7 m22l m22w
lemma m22y : M 11 15 14 34 48 0 33 1 0 0 14 := J 0 19 15 m22x (N 1 0 7 14 (U o1cl))
lemma m22z : M 11 15 28 67 94 0 0 1 0 0 0 := K 0 33 34 m22c m22y
lemma m230 : M 1 3 3 0 2 0 1 0 0 0 0 := P (by decide)
lemma m231 : M 3 3 3 1 1 1 2 0 0 0 0 := I 1 0 1 m230 mmp
lemma m232 : M 3 3 7 1 8 2 2 0 0 0 0 := K 2 1 0 m231 (N 0 0 0 3 (U o4f))
lemma m233 : M 3 7 7 1 18 2 8 0 0 0 0 := J 2 1 0 m232 (N 0 0 3 0 o1cm)
lemma m234 : M 2 3 3 0 1 0 4 0 3 0 0 := J 0 0 0 m25 (N 0 3 2 0 (U oy))
lemma m235 : M 2 2 1 0 0 0 2 0 5 1 1 := R (by decide)
lemma m236 : M 2 2 2 0 0 1 2 0 5 1 1 := K 2 0 0 m235 (N 0 5 1 2 (V (U o4)))
lemma m237 : M 2 2 3 0 0 2 2 0 5 1 0 := K 2 0 0 (N 0 5 1 0 (V (U o4))) m236
lemma m238 : M 2 3 3 0 1 2 2 0 5 0 0 := J 2 0 0 m1p6 m237
lemma m239 : M 4 3 3 0 1 2 6 0 3 0 0 := I 1 0 0 m234 m238
lemma m23a : M 4 3 7 0 7 2 6 0 3 0 0 := K 6 0 0 m239 (N 0 3 0 3 (U o2e))
lemma m23b : M 4 7 7 0 19 2 14 0 3 0 0 := J 2 0 0 m23a (N 0 3 3 0 (U o1cn))
lemma m23c : M 7 7 7 1 18 4 22 0 0 0 0 := I 18 1 0 m233 m23b
lemma m23d : M 7 7 14 8 28 8 15 0 0 0 0 := K 15 1 7 m23c (N 0 0 0 7 (U o1ct))
lemma m23e : M 7 15 14 16 66 0 32 0 0 0 0 := J 0 8 8 m23d (N 0 0 7 0 o1d0)
lemma m23f : M 1 3 3 0 4 1 0 0 9 0 0 := P (by decide)
lemma m23g : M 1 3 3 0 4 0 1 0 10 0 0 := P (by decide)
lemma m23h : M 2 3 3 0 4 1 1 0 9 0 0 := I 4 0 0 m23f m23g
lemma m23i : M 4 3 3 0 4 2 2 0 7 0 0 := I 4 0 0 mhv m23h
lemma m23j : M 4 3 7 2 7 8 0 0 7 0 0 := K 0 0 2 m23i (N 0 7 0 3 (U (V o4c)))
lemma m23k : M 4 7 7 7 12 3 1 0 7 0 0 := J 3 2 5 m23j (N 0 7 3 0 ohy)
lemma m23l : M 2 1 3 0 2 0 0 0 11 0 0 := Q (by decide)
lemma m23m : M 1 2 2 0 1 0 1 0 11 1 1 := P (by decide)
lemma m23n : M 1 2 2 0 1 0 1 0 12 1 1 := P (by decide)
lemma m23o : M 2 2 2 0 1 0 2 0 11 1 1 := I 1 0 0 m23m m23n
lemma m23p : M 2 2 3 0 2 0 2 0 11 1 0 := K 2 0 0 (N 0 11 1 0 (U (V (U o4)))) m23o
lemma m23q : M 2 3 3 0 4 0 2 0 11 0 0 := J 0 0 0 m23l m23p
lemma m23r : M 2 3 7 0 9 2 2 0 11 0 0 := K 2 0 0 m23q (N 0 11 0 3 o3f)
lemma m23s : M 2 7 7 0 19 2 6 0 11 0 0 := J 2 0 0 m23r (N 0 11 3 0 o1d1)
lemma m23t : M 2 2 1 0 0 0 2 0 13 0 0 := R (by decide)
lemma m23u : M 2 1 2 0 1 0 0 0 13 1 1 := Q (by decide)
lemma m23v : M 2 2 2 0 1 0 2 0 13 0 1 := J 0 0 0 (N 0 13 0 1 (U o1)) m23u
lemma m23w : M 2 2 3 0 1 0 2 0 13 0 0 := K 2 0 0 m23t m23v
lemma m23x : M 2 2 7 0 4 1 2 0 13 0 0 := K 2 0 0 m23w (N 0 13 0 3 (U o2k))
lemma m23y : M 2 7 7 0 19 1 7 0 13 0 0 := J 1 0 0 m23x (N 0 13 2 0 o1d2)
lemma m23z : M 4 7 7 0 19 3 13 0 11 0 0 := I 19 0 0 m23s m23y
lemma m240 : M 8 7 7 7 12 6 14 0 7 0 0 := I 12 7 0 m23k m23z
lemma m241 : M 8 7 14 13 25 15 8 0 7 0 0 := K 8 7 6 m240 (N 0 7 0 7 (U (V o1d7)))
lemma m242 : M 8 15 14 28 54 0 18 0 7 0 0 := J 0 13 15 m241 (N 0 7 7 0 (U o1dg))
lemma m243 : M 15 15 14 44 38 0 50 0 0 0 0 := I 38 16 28 m23e m242
lemma m244 : M 15 15 28 94 67 0 0 0 0 0 0 := K 0 44 50 m243 (N 0 0 0 14 (U (V (U o1eo))))
lemma leaf56 : Aug 15 26 28 163 0 0 0 := (U (combine (by decide) m22z m244))
lemma o1ep : Aug 4 4 5 1 0 6 9 := Z 9 0 1 (V (U o7a)) (V (U o9j))
lemma o1eq : Aug 2 5 5 0 5 0 8 := Z 8 0 0 (V oax) (V ovs)
lemma o1er : Aug 4 5 5 0 5 3 13 := X 5 0 0 o1eq o1c2
lemma o1es : Aug 4 5 8 1 6 5 12 := Z 12 1 0 (V (U o176)) o1er
lemma o1et : Aug 2 4 5 0 4 8 0 := X 4 0 0 o7f o7f
lemma o1eu : Aug 4 4 5 0 4 11 4 := X 4 0 0 op3 o1et
lemma o1ev : Aug 4 5 8 2 21 6 2 := Z 2 0 2 (V (U o1eu)) (V (U o12a))
lemma o1ew : Aug 5 8 8 4 12 4 19 := Z 19 2 2 (V (U o1ev)) (V (U o1ev))
lemma o1ex : Aug 4 4 5 2 1 11 2 := Z 2 0 2 (V (U ofq)) (V (U ok1))
lemma o1ey : Aug 4 5 8 3 20 7 0 := Z 0 1 2 (V (U ou0)) (V (U o1ex))
lemma o1ez : Aug 5 5 8 2 11 21 1 := Z 1 1 1 (V (U o177)) (V (U o8e))
lemma o1f0 : Aug 5 8 9 5 18 1 18 := Z 18 3 2 (V (U o1ey)) (V o1ez)
lemma o1f1 : Aug 4 4 8 2 10 13 1 := Z 1 0 2 (V (U otq)) (U (V (U od8)))
lemma o1f2 : Aug 4 5 8 2 18 10 1 := Z 1 1 1 (V (U ou0)) (V (U ou0))
lemma o1f3 : Aug 4 8 9 4 31 2 8 := Z 8 2 2 (V (U o1f1)) (V o1f2)
lemma o1f4 : Aug 4 5 8 2 9 14 3 := Z 3 1 1 (V oub) (V (U o1bg))
lemma o1f5 : Aug 2 2 5 2 0 3 0 := Y 3 1 1 (U o1n) (U o1n)
lemma o1f6 : Aug 2 3 5 3 0 2 0 := Y 2 1 2 (U o1n) o1f5
lemma o1f7 : Aug 3 5 5 3 4 0 6 := Y 0 3 0 (U o1f6) o7l
lemma o1f8 : Aug 5 5 8 3 8 16 4 := Z 4 3 0 (V (U o1f7)) (V (U o17p))
lemma o1f9 : Aug 5 8 9 5 30 7 6 := Z 6 2 3 (V (U o1f4)) (V (U o1f8))
lemma o1fa : Aug 8 9 9 9 9 14 26 := Z 26 4 5 (V (U o1f3)) (V (U o1f9))
lemma o1fb : Aug 4 4 8 2 6 13 3 := Z 3 0 2 (V o191) (V orf)
lemma o1fc : Aug 4 5 8 2 16 10 2 := Z 2 1 1 (V (U oaa)) (V (U oaa))
lemma o1fd : Aug 5 8 8 4 20 4 14 := Z 14 2 2 (V (U o1fc)) (V (U o1fc))
lemma o1fe : Aug 4 4 8 0 10 18 2 := Z 2 0 0 (V (U o11i)) (V (U obz))
lemma o1ff : Aug 4 4 8 2 5 16 2 := Z 2 0 2 (V otq) (V o16x)
lemma o1fg : Aug 4 8 8 2 15 4 16 := Z 16 0 2 (V o1fe) (V o1ff)
lemma o1fh : Aug 4 4 5 0 3 11 5 := Z 5 0 0 (V (U och)) (V o191)
lemma o1fi : Aug 4 5 8 1 20 10 2 := Z 2 0 1 (V (U o1fh)) (V (U ou0))
lemma o1fj : Aug 4 4 5 4 3 6 0 := Z 0 2 2 (V (U ol)) (V (U om))
lemma o1fk : Aug 4 5 8 5 16 1 2 := Z 2 1 4 (V (U oq5)) (V (U o1fj))
lemma o1fl : Aug 5 8 8 6 11 4 15 := Z 15 1 5 (V (U o1fi)) (V (U o1fk))
lemma o1fm : Aug 8 8 9 8 8 31 9 := Z 9 2 6 (V (U o1fg)) (V (U o1fl))
lemma o1fn : Aug 4 6 8 3 9 6 9 := Z 9 1 2 (V otr) (V obw)
lemma o1fo : Aug 4 4 7 1 6 10 5 := Z 5 1 0 (V (U orm)) (V osn)
lemma o1fp : Aug 4 4 7 1 1 15 5 := Z 5 1 0 (V (U obv)) (V ocd)
lemma o1fq : Aug 4 7 8 2 9 6 14 := Z 14 1 1 (V o1fp) (V ohg)
lemma o1fr : Aug 4 6 8 2 22 8 3 := Z 3 1 1 (V (U o18s)) (V (U o18s))
lemma o1fs : Aug 4 6 8 3 21 6 3 := Z 3 1 2 (V (U o127)) (V (U o144))
lemma o1ft : Aug 6 8 8 5 14 6 19 := Z 19 2 3 (V (U o1fr)) (V (U o1fs))
lemma o1fu : Aug 4 7 8 3 26 3 6 := Z 6 1 2 (V (U ohg)) (V (U o18y))
lemma o1fv : Aug 2 3 4 2 4 1 0 := Z 0 1 1 (V o1g) (V (U o3k))
lemma o1fw : Aug 3 4 4 2 5 0 4 := Z 4 0 2 (V (U o48)) (V (U o1fv))
lemma o1fx : Aug 4 4 7 2 1 12 5 := Z 5 2 0 (V (U o1fw)) (V o4m)
lemma o1fy : Aug 4 7 8 3 26 10 0 := Z 0 1 2 (V (U oez)) (V (U o1fx))
lemma o1fz : Aug 7 8 8 6 13 6 23 := Z 23 3 3 (V (U o1fu)) (V (U o1fy))
lemma o1g0 : Aug 8 8 13 11 12 42 8 := Z 8 5 6 (V (U o1ft)) (V (U o1fz))
lemma o1g1 : Aug 4 6 8 2 26 4 4 := Z 4 1 1 (V (U o127)) (V (U o127))
lemma o1g2 : Aug 5 6 8 2 26 10 2 := Z 2 1 1 (V (U o185)) (V (U o185))
lemma o1g3 : Aug 6 8 9 4 14 6 24 := Z 24 2 2 (V (U o1g1)) (V (U o1g2))
lemma o1g4 : Aug 4 7 8 2 26 10 2 := Z 2 1 1 (V (U o1du)) (V (U o1du))
lemma o1g5 : Aug 7 8 9 5 13 12 23 := Z 23 2 3 (V (U o1g4)) (V (U o16r))
lemma o1g6 : Aug 8 9 13 9 18 47 9 := Z 9 4 5 (V (U o1g3)) (V (U o1g5))
lemma o1g7 : Aug 4 6 8 4 18 8 1 := Z 1 2 2 (V (U ozs)) (V (U ozs))
lemma o1g8 : Aug 5 6 8 4 18 11 2 := Z 2 2 2 (V (U o14e)) (V (U o187))
lemma o1g9 : Aug 6 8 9 8 19 3 14 := Z 14 4 4 (V (U o1g7)) (V (U o1g8))
lemma o1ga : Aug 4 4 7 2 5 6 6 := Z 6 0 2 (V (U obd)) (U o5z)
lemma o1gb : Aug 4 7 8 4 19 8 3 := Z 3 2 2 (V (U o1ga)) (V (U odg))
lemma o1gc : Aug 4 5 7 3 6 5 7 := Z 7 1 2 (V (U o8d)) (V os5)
lemma o1gd : Aug 4 5 7 3 6 12 2 := Z 2 1 2 (V (U ofd)) (V (U o1ba))
lemma o1ge : Aug 5 7 8 6 17 9 3 := Z 3 3 3 (V (U o1gc)) (V (U o1gd))
lemma o1gf : Aug 7 8 9 10 17 6 13 := Z 13 4 6 (V (U o1gb)) (V (U o1ge))
lemma o1gg : Aug 8 9 13 18 9 27 9 := Z 9 8 10 (V (U o1g9)) (V (U o1gf))
lemma o1gh : Aug 9 13 16 27 74 18 0 := Z 0 9 18 (V (U o1g6)) (V (U o1gg))
lemma o1gi : Aug 4 6 8 2 24 4 5 := Z 5 1 1 (V (U ovj)) (V (U ovj))
lemma o1gj : Aug 4 6 8 2 24 8 2 := Z 2 1 1 (V (U ocz)) (V (U ocz))
lemma o1gk : Aug 6 8 8 4 12 7 22 := Z 22 2 2 (V (U o1gi)) (V (U o1gj))
lemma o1gl : Aug 4 7 8 2 28 2 8 := Z 8 1 1 (V (U o1cr)) (V (U o1cr))
lemma o1gm : Aug 4 7 8 2 28 10 1 := Z 1 1 1 (V (U oez)) (V (U oez))
lemma o1gn : Aug 7 8 8 4 12 9 26 := Z 26 2 2 (V (U o1gl)) (V (U o1gm))
lemma o1go : Aug 8 8 13 8 16 48 8 := Z 8 4 4 (V (U o1gk)) (V (U o1gn))
lemma o1gp : Aug 4 6 8 4 16 8 2 := Z 2 2 2 (V (U o144)) (V (U o144))
lemma o1gq : Aug 6 8 8 8 16 4 12 := Z 12 4 4 (V (U o1gp)) (V (U o1gp))
lemma o1gr : Aug 4 4 7 2 4 7 6 := Z 6 0 2 (V (U obd)) o5z
lemma o1gs : Aug 4 7 8 4 21 8 2 := Z 2 2 2 (V (U o1gr)) (V (U o16z))
lemma o1gt : Aug 7 8 8 8 16 4 17 := Z 17 4 4 (V (U o1gs)) (V (U o1gs))
lemma o1gu : Aug 8 8 13 16 8 29 8 := Z 8 8 8 (V (U o1gq)) (V (U o1gt))
lemma o1gv : Aug 8 13 16 24 77 16 0 := Z 0 8 16 (V (U o1go)) (V (U o1gu))
lemma o1gw : Aug 13 16 17 51 34 0 50 := Z 50 24 27 (V (U o1gv)) (V (U o1gh))
lemma m245 : M 1 2 4 0 0 0 0 1 0 0 0 := P (by decide)
lemma m246 : M 3 2 4 0 0 3 3 1 1 0 0 := K 3 0 0 m1t4 (N 1 1 0 2 (U (V of)))
lemma m247 : M 4 2 4 0 0 3 3 1 0 0 0 := I 0 0 0 m245 m246
lemma m248 : M 2 1 4 1 0 1 0 1 0 2 0 := Q (by decide)
lemma m249 : M 2 2 4 1 2 1 0 1 0 2 0 := J 1 1 0 m248 m1jk
lemma m24a : M 4 2 4 1 2 2 2 1 0 2 0 := I 2 1 0 m249 (N 1 2 2 0 (U o2k))
lemma m24b : M 4 4 4 1 2 2 5 1 0 0 0 := J 2 0 1 m247 m24a
lemma m24c : M 4 4 4 2 1 4 4 1 0 0 4 := I 1 1 1 mbu (N 1 2 0 4 o4s)
lemma m24d : M 4 4 8 3 3 6 3 1 0 0 0 := K 3 1 2 m24b m24c
lemma m24e : M 2 2 2 0 0 2 0 1 0 6 0 := I 0 0 0 mbz (N 1 1 6 0 (V o1))
lemma m24f : M 2 2 4 0 4 2 0 1 0 6 0 := K 0 0 0 m24e (N 1 0 6 2 (U (V o8)))
lemma m24g : M 2 4 4 0 6 2 1 1 0 4 0 := J 2 0 0 m1jn m24f
lemma m24h : M 4 4 4 0 6 4 4 1 0 4 0 := I 6 0 0 m24g (N 1 2 4 0 o6a)
lemma m24i : M 4 4 8 2 12 7 2 1 0 4 0 := K 2 0 2 m24h (N 1 0 4 4 (U (V (U o5z))))
lemma m24j : M 4 8 8 5 15 4 5 1 0 0 0 := J 4 3 2 m24d m24i
lemma m24k : M 2 2 4 0 0 2 2 1 4 0 0 := K 2 0 0 myn (N 1 4 0 2 o3)
lemma m24l : M 2 4 4 0 4 2 3 1 4 0 0 := J 2 0 0 m24k (N 1 4 2 0 (U o2y))
lemma m24m : M 1 3 4 0 4 2 0 1 6 0 0 := P (by decide)
lemma m24n : M 2 3 4 1 3 1 1 1 7 0 0 := K 1 0 1 m6t (N 1 7 0 2 (V o1g))
lemma m24o : M 3 3 4 1 3 3 1 1 6 0 0 := I 3 0 1 m24m m24n
lemma m24p : M 3 4 4 1 3 3 3 1 6 0 0 := J 3 1 0 m24o (N 1 6 3 0 (U o50))
lemma m24q : M 5 4 4 1 3 5 6 1 4 0 0 := I 3 0 1 m24l m24p
lemma m24r : M 5 4 8 2 12 5 5 1 4 0 0 := K 5 1 1 m24q (N 1 4 0 4 (U (V o1ep)))
lemma m24s : M 5 8 8 3 17 4 17 1 4 0 0 := J 4 2 1 m24r (N 1 4 4 0 (U o1es))
lemma m24t : M 9 8 8 8 12 8 22 1 0 0 0 := I 12 5 3 m24j m24s
lemma m24u : M 2 4 2 0 0 0 4 1 0 8 0 := J 0 0 0 mcp m1r2
lemma m24v : M 4 4 2 0 0 2 8 1 0 8 0 := I 0 0 0 m24u (N 1 2 8 0 (V o2a))
lemma m24w : M 4 4 4 0 3 3 8 1 0 8 0 := K 8 0 0 m24v (N 1 0 8 2 (U (V (U o4l))))
lemma m24x : M 4 4 8 2 5 6 6 1 0 8 0 := K 6 0 2 m24w (N 1 0 8 4 o5z)
lemma m24y : M 1 4 4 0 4 1 0 1 0 12 0 := P (by decide)
lemma m24z : M 2 4 4 0 4 1 3 1 0 12 0 := I 4 0 0 m24y (N 1 1 12 0 ok)
lemma m250 : M 4 4 4 0 4 3 7 1 0 12 0 := I 4 0 0 m24z (N 1 2 12 0 ode)
lemma m251 : M 4 4 8 2 7 6 5 1 0 12 0 := K 5 0 2 m250 (N 1 0 12 4 orf)
lemma m252 : M 4 8 8 4 12 4 11 1 0 8 0 := J 4 2 2 m24x m251
lemma m253 : M 9 8 8 8 8 8 30 1 0 8 0 := I 8 4 4 m252 (N 1 4 8 0 o1ew)
lemma m254 : M 9 16 8 16 20 0 52 1 0 0 0 := J 0 8 8 m24t m253
lemma m255 : M 2 4 4 0 4 2 2 1 0 0 8 := K 2 0 0 mev mca
lemma m256 : M 4 4 4 0 4 6 4 1 0 0 8 := I 4 0 0 m255 (N 1 2 0 8 (V ode))
lemma m257 : M 4 8 4 2 7 4 8 1 0 0 8 := J 4 0 2 m256 (N 1 0 4 8 otw)
lemma m258 : M 1 4 2 0 4 0 0 1 0 0 12 := P (by decide)
lemma m259 : M 2 4 2 0 4 1 0 1 0 0 12 := I 4 0 0 m258 (N 1 1 0 12 (V o2x))
lemma m25a : M 4 4 2 0 4 1 4 1 0 0 12 := I 4 0 0 m259 (N 1 2 0 12 (V o4t))
lemma m25b : M 4 4 3 1 2 4 3 1 0 0 14 := I 2 1 0 mcj (N 1 2 0 14 (V ogi))
lemma m25c : M 4 4 5 1 6 5 3 1 0 0 12 := K 3 0 1 m25a m25b
lemma m25d : M 4 8 5 2 12 4 8 1 0 0 12 := J 4 1 1 m25c (N 1 0 4 12 (U orn))
lemma m25e : M 4 8 9 4 19 8 6 1 0 0 8 := K 6 2 2 m257 m25d
lemma m25f : M 9 8 9 9 14 9 24 1 0 0 8 := I 14 4 5 m25e (N 1 4 0 8 o1f0)
lemma m25g : M 9 16 9 18 28 0 50 1 0 0 8 := J 0 9 9 m25f (N 1 0 8 8 (U o1fa))
lemma m25h : M 9 16 17 34 48 0 34 1 0 0 0 := K 34 16 18 m254 m25g
lemma m25i : M 4 2 2 0 0 3 3 1 0 0 17 := I 0 0 0 mlu (N 1 1 0 17 (U (V of)))
lemma m25j : M 4 4 2 0 1 3 6 1 0 0 17 := J 3 0 0 m25i (N 1 0 2 17 (U (V o4j)))
lemma m25k : M 2 4 2 0 4 0 2 1 0 0 19 := J 0 0 0 m137 (N 1 0 2 19 (U (V o8)))
lemma m25l : M 4 4 2 0 4 0 6 1 0 0 19 := I 4 0 0 m25k (N 1 2 0 19 (V o4t))
lemma m25m : M 4 4 4 0 5 3 6 1 0 0 17 := K 6 0 0 m25j m25l
lemma m25n : M 2 4 1 0 0 1 2 1 0 0 21 := R (by decide)
lemma m25o : M 2 4 1 0 2 0 2 1 0 0 22 := R (by decide)
lemma m25p : M 2 4 2 0 2 1 2 1 0 0 21 := K 2 0 0 m25n m25o
lemma m25q : M 2 4 1 0 0 1 2 1 0 0 23 := R (by decide)
lemma m25r : M 2 4 1 0 2 0 2 1 0 0 24 := R (by decide)
lemma m25s : M 2 4 2 0 2 1 2 1 0 0 23 := K 2 0 0 m25q m25r
lemma m25t : M 2 4 4 0 4 2 2 1 0 0 21 := K 2 0 0 m25p m25s
lemma m25u : M 4 4 4 2 2 3 4 1 0 0 21 := I 2 0 2 m25t (N 1 2 0 21 ol)
lemma m25v : M 4 4 8 2 7 6 4 1 0 0 17 := K 4 0 2 m25m m25u
lemma m25w : M 4 8 8 4 20 4 7 1 0 0 17 := J 4 2 2 m25v (N 1 0 4 17 (U o1fb))
lemma m25x : M 9 8 8 8 16 8 21 1 0 0 17 := I 16 4 4 m25w (N 1 4 0 17 o1fd)
lemma m25y : M 9 16 8 16 25 0 52 1 0 0 17 := J 0 8 8 m25x (N 1 0 8 17 (U (V o1fm)))
lemma m25z : M 2 4 1 0 0 1 2 1 0 0 25 := R (by decide)
lemma m260 : M 2 4 1 0 2 0 2 1 0 0 26 := R (by decide)
lemma m261 : M 2 4 2 0 2 1 2 1 0 0 25 := K 2 0 0 m25z m260
lemma m262 : M 2 4 1 0 0 1 2 1 0 0 27 := R (by decide)
lemma m263 : M 2 4 2 0 2 1 2 1 0 0 27 := K 2 0 0 m262 mqk
lemma m264 : M 2 4 4 0 4 2 2 1 0 0 25 := K 2 0 0 m261 m263
lemma m265 : M 4 4 4 0 4 6 4 1 0 0 25 := I 4 0 0 m264 (N 1 2 0 25 (V ode))
lemma m266 : M 4 8 4 2 7 4 8 1 0 0 25 := J 4 0 2 m265 (N 1 0 4 25 otw)
lemma m267 : M 1 4 2 0 4 0 0 1 0 0 29 := P (by decide)
lemma m268 : M 2 4 2 0 4 1 0 1 0 0 29 := I 4 0 0 m267 (N 1 1 0 29 (V o2x))
lemma m269 : M 4 4 2 0 4 1 4 1 0 0 29 := I 4 0 0 m268 (N 1 2 0 29 (V o4t))
lemma m26a : M 2 4 1 0 2 0 2 1 0 0 31 := R (by decide)
lemma m26b : M 2 2 2 0 0 2 0 1 0 0 32 := I 0 0 0 m1hp (N 1 1 0 32 (V o1))
lemma m26c : M 2 4 2 1 0 1 1 1 0 0 32 := J 1 0 1 m26b (N 1 0 2 32 o6)
lemma m26d : M 2 4 3 1 2 1 1 1 0 0 31 := K 1 0 1 m26a m26c
lemma m26e : M 4 4 3 1 2 4 3 1 0 0 31 := I 2 1 0 m26d (N 1 2 0 31 (V ogi))
lemma m26f : M 4 4 5 1 6 5 3 1 0 0 29 := K 3 0 1 m269 m26e
lemma m26g : M 4 8 5 2 12 4 8 1 0 0 29 := J 4 1 1 m26f (N 1 0 4 29 (U orn))
lemma m26h : M 4 8 9 4 19 8 6 1 0 0 25 := K 6 2 2 m266 m26g
lemma m26i : M 9 8 9 9 14 9 24 1 0 0 25 := I 14 4 5 m26h (N 1 4 0 25 o1f0)
lemma m26j : M 9 16 9 18 28 0 50 1 0 0 25 := J 0 9 9 m26i (N 1 0 8 25 (U o1fa))
lemma m26k : M 9 16 17 34 53 0 34 1 0 0 17 := K 34 16 18 m25y m26j
lemma m26l : M 9 16 34 68 101 0 0 1 0 0 0 := K 0 34 34 m25h m26k
lemma m26m : M 2 2 4 0 2 1 1 0 0 0 0 := K 1 0 0 mu (N 0 0 0 2 (U (V o9)))
lemma m26n : M 2 4 4 0 5 1 3 0 0 0 0 := J 1 0 0 m26m (N 0 0 2 0 (U o2k))
lemma m26o : M 2 2 4 1 0 1 1 0 4 0 0 := K 1 0 1 m50 (N 0 4 0 2 o6)
lemma m26p : M 2 4 4 1 4 1 2 0 4 0 0 := J 1 1 0 m26o (N 0 4 2 0 (U o2y))
lemma m26q : M 4 4 4 2 3 2 4 0 2 0 0 := I 3 1 1 mbn m26p
lemma m26r : M 6 4 4 2 3 3 7 0 0 0 0 := I 3 0 2 m26n m26q
lemma m26s : M 6 4 8 4 7 8 5 0 0 0 0 := K 5 2 2 m26r (N 0 0 0 4 (U (V o10p)))
lemma m26t : M 6 8 8 7 13 5 14 0 0 0 0 := J 5 4 3 m26s (N 0 0 4 0 (U o1fn))
lemma m26u : M 3 2 2 0 0 0 3 0 6 0 0 := K 3 0 0 mmz m1mu
lemma m26v : M 3 2 4 0 2 0 3 0 6 0 0 := K 3 0 0 m26u (N 0 6 0 2 (U (V o10)))
lemma m26w : M 3 4 4 0 6 0 6 0 6 0 0 := J 0 0 0 m26v (N 0 6 2 0 (U o78))
lemma m26x : M 1 2 2 0 2 0 0 0 9 0 0 := P (by decide)
lemma m26y : M 1 2 2 0 2 0 0 0 10 0 0 := P (by decide)
lemma m26z : M 2 2 2 0 2 0 0 0 9 0 0 := I 2 0 0 m26x m26y
lemma m270 : M 2 2 4 0 4 2 0 0 9 0 0 := K 0 0 0 m26z (N 0 9 0 2 (V (U o3)))
lemma m271 : M 2 4 4 0 6 2 2 0 9 0 0 := J 2 0 0 m270 (N 0 9 2 0 o3e)
lemma m272 : M 2 2 1 0 0 0 2 0 11 0 0 := R (by decide)
lemma m273 : M 2 2 1 0 0 0 2 0 11 0 1 := R (by decide)
lemma m274 : M 2 2 2 0 0 0 2 0 11 0 0 := K 2 0 0 m272 m273
lemma m275 : M 2 2 4 2 0 0 0 0 11 0 0 := K 0 0 2 m274 (N 0 11 0 2 o5w)
lemma m276 : M 2 4 4 2 4 0 1 0 11 0 0 := J 0 2 0 m275 (N 0 11 2 0 (U o2y))
lemma m277 : M 4 4 4 2 4 2 3 0 9 0 0 := I 4 0 2 m271 m276
lemma m278 : M 7 4 4 2 4 2 9 0 6 0 0 := I 4 0 2 m26w m277
lemma m279 : M 7 4 8 3 9 8 8 0 6 0 0 := K 8 2 1 m278 (N 0 6 0 4 (U (V o1fo)))
lemma m27a : M 7 8 8 5 15 6 22 0 6 0 0 := J 6 3 2 m279 (N 0 6 4 0 (U o1fq))
lemma m27b : M 13 8 8 12 8 11 36 0 0 0 0 := I 8 7 5 m26t m27a
lemma m27c : M 13 16 8 23 16 0 78 0 0 0 0 := J 0 12 11 m27b (N 0 0 8 0 (U (V o1g0)))
lemma m27d : M 13 16 17 50 34 0 51 0 0 0 0 := K 51 23 27 m27c (N 0 0 0 8 (V (U o1gh)))
lemma m27e : M 13 16 34 101 68 0 0 0 0 0 0 := K 0 50 51 m27d (N 0 0 0 17 o1gw)
lemma leaf58 : Aug 16 22 34 171 0 0 0 := (U (combine (by decide) m26l m27e))
lemma o1gx : Aug 4 4 6 1 4 5 8 := Z 8 1 0 (V (U oji)) otq
lemma o1gy : Aug 4 6 7 2 8 6 10 := Z 10 1 1 (V (U osl)) (V o18s)
lemma o1gz : Aug 4 6 7 3 9 11 3 := Z 3 1 2 (V (U oss)) (V (U o11y))
lemma o1h0 : Aug 4 6 7 0 5 13 10 := Z 10 0 0 (V (U oc7)) (V ozy)
lemma o1h1 : Aug 4 6 7 1 4 10 11 := Z 11 0 1 (V (U obe)) (V obs)
lemma o1h2 : Aug 6 7 8 1 23 21 4 := Z 4 0 1 (V (U o1h0)) (V (U o1h1))
lemma o1h3 : Aug 4 6 6 0 6 8 12 := Z 12 0 0 (V (U obe)) (V (U obe))
lemma o1h4 : Aug 6 6 8 3 15 20 3 := Z 3 0 3 (V (U o1h3)) (V (U ozt))
lemma o1h5 : Aug 4 6 8 1 21 10 4 := Z 4 0 1 (V (U o157)) (V (U our))
lemma o1h6 : Aug 4 6 8 2 20 12 1 := Z 1 1 1 (V (U ob9)) (V (U ob9))
lemma o1h7 : Aug 6 8 8 3 22 5 19 := Z 19 1 2 (V (U o1h5)) (V (U o1h6))
lemma o1h8 : Aug 4 6 8 3 16 8 4 := Z 4 1 2 (V (U o1cc)) (V (U o10p))
lemma o1h9 : Aug 6 8 8 7 18 5 12 := Z 12 3 4 (V (U o1h8)) (V (U o19k))
lemma o1ha : Aug 8 8 12 10 10 31 15 := Z 15 3 7 (V (U o1h7)) (V (U o1h9))
lemma o1hb : Aug 3 5 6 2 10 6 1 := Y 6 2 0 (U o14h) oqs
lemma o1hc : Aug 3 5 7 2 14 6 1 := Z 1 0 2 (V (U o7j)) o1hb
lemma o1hd : Aug 4 5 7 2 14 0 8 := Z 8 2 0 (V (U o1j)) (V o2f)
lemma o1he : Aug 5 7 7 4 6 9 12 := Z 12 2 2 (V (U o1hc)) (V (U o1hd))
lemma o1hf : Aug 3 3 7 0 4 10 3 := Z 3 0 0 (V o5j) o6n
lemma o1hg : Aug 3 4 7 1 5 9 3 := Z 3 0 1 (V o79) orm
lemma o1hh : Aug 3 7 7 1 9 6 9 := Z 9 0 1 (V o1hf) (V o1hg)
lemma o1hi : Aug 3 5 7 1 14 3 5 := Z 5 0 1 (V (U odu)) (V okq)
lemma o1hj : Aug 4 5 7 3 12 3 5 := Z 5 1 2 (V (U ojt)) (V ojw)
lemma o1hk : Aug 5 7 7 4 6 10 11 := Z 11 1 3 (V (U o1hi)) (V (U o1hj))
lemma o1hl : Aug 7 7 8 5 17 19 5 := Z 5 1 4 (V (U o1hh)) (U (V (U o1hk)))
lemma o1hm : Aug 3 3 7 0 5 9 3 := Z 3 0 0 (V o5j) oaj
lemma o1hn : Aug 3 4 7 1 4 8 4 := Z 4 0 1 (V oaj) (V o25)
lemma o1ho : Aug 3 7 7 1 9 7 8 := Z 8 0 1 (V o1hm) (V o1hn)
lemma o1hp : Aug 7 7 8 5 18 18 5 := Z 5 1 4 (V (U o1ho)) (U (V (U o1hk)))
lemma o1hq : Aug 7 8 14 10 36 10 13 := Z 13 5 5 (V o1hp) (V o1hp)
lemma o1hr : Aug 3 4 5 2 9 2 1 := Z 1 1 1 (V (U o68)) (V (U ojj))
lemma o1hs : Aug 4 5 7 3 8 2 8 := Z 8 2 1 (V (U o1hr)) (V oq5)
lemma o1ht : Aug 5 7 8 7 9 11 4 := Z 4 3 4 (V (U o1hs)) (V (U o1bt))
lemma o1hu : Aug 4 4 8 2 3 10 6 := Z 6 0 2 obz od8
lemma o1hv : Aug 2 3 4 0 2 3 3 := Y 3 0 0 (U odb) o2k
lemma o1hw : Aug 3 4 4 0 7 2 5 := Y 2 0 0 (U o1hv) (U o2z)
lemma o1hx : Aug 4 4 5 1 3 7 6 := Z 6 1 0 (V (U o4v)) (V (U o1hw))
lemma o1hy : Aug 4 5 8 2 15 11 2 := Z 2 1 1 (V (U o1hx)) (V (U oaa))
lemma o1hz : Aug 4 5 8 6 11 2 2 := Z 2 2 4 (V ojw) (V (U or6))
lemma o1i0 : Aug 5 8 8 8 13 4 9 := Z 9 2 6 (V (U o1hy)) (V (U o1hz))
lemma o1i1 : Aug 4 4 4 0 5 5 6 := Z 6 0 0 (U (V (U o6a))) (V (U o6a))
lemma o1i2 : Aug 4 4 7 1 8 8 5 := Z 5 1 0 (V (U orm)) o1i1
lemma o1i3 : Aug 4 7 8 3 19 7 6 := Z 6 1 2 (V o1i2) (V (U o18y))
lemma o1i4 : Aug 5 7 8 4 18 10 6 := Z 6 2 2 (V (U o1aa)) (V (U o1aa))
lemma o1i5 : Aug 7 8 9 7 17 12 15 := Z 15 3 4 (V (U o1i3)) (V (U o1i4))
lemma o1i6 : Aug 4 4 8 2 8 13 2 := Z 2 0 2 (V o1b0) (V (U oc1))
lemma o1i7 : Aug 4 8 8 4 26 4 6 := Z 6 2 2 (V (U o1i6)) (V (U o1i6))
lemma o1i8 : Aug 4 5 8 1 13 17 1 := Z 1 0 1 (V (U onr)) (V (U oag))
lemma o1i9 : Aug 4 5 8 2 12 10 4 := Z 4 1 1 (V (U orn)) (V (U orn))
lemma o1ia : Aug 5 8 8 3 27 5 11 := Z 11 1 2 (V (U o1i8)) (V (U o1i9))
lemma o1ib : Aug 8 8 9 7 9 17 23 := Z 23 4 3 (V (U o1i7)) (V (U o1ia))
lemma o1ic : Aug 8 9 15 14 21 38 10 := Z 10 7 7 (V (U o1i5)) (V o1ib)
lemma o1id : Aug 4 5 7 1 9 11 5 := Z 5 0 1 (V (U o7m)) (V (U orn))
lemma o1ie : Aug 5 7 8 3 20 10 7 := Z 7 1 2 (V (U o1id)) (V (U o1aa))
lemma o1if : Aug 4 5 7 1 4 8 10 := Z 10 0 1 (V (U oaz)) (V o17t)
lemma o1ig : Aug 4 5 7 3 2 11 5 := Z 5 1 2 (V (U oao)) (V ons)
lemma o1ih : Aug 5 7 8 4 19 15 1 := Z 1 1 3 (V (U o1if)) (V (U o1ig))
lemma o1ii : Aug 7 8 10 7 25 8 16 := Z 16 3 4 (V (U o1ie)) (V (U o1ih))
lemma o1ij : Aug 4 5 8 2 14 10 3 := Z 3 1 1 (V (U o1bg)) (V (U o1bg))
lemma o1ik : Aug 5 8 8 4 20 6 12 := Z 12 2 2 (V (U o1ij)) (V (U o1ij))
lemma o1il : Aug 8 8 10 8 12 24 16 := Z 16 4 4 (V (U o1ik)) (V (U o1ik))
lemma o1im : Aug 8 10 15 15 20 32 17 := Z 17 7 8 (V (U o1ii)) (V o1il)
lemma o1in : Aug 2 2 7 0 3 4 2 := Z 2 0 0 o15 o3e
lemma o1io : Aug 2 4 7 1 6 3 3 := Y 3 0 1 o1in o10a
lemma o1ip : Aug 1 4 7 0 7 0 3 := matrix_leaf (by decide)
lemma o1iq : Aug 3 4 7 1 6 3 6 := X 6 0 1 o1ip o1io
lemma o1ir : Aug 4 5 7 2 6 5 9 := Y 5 1 1 (U o1io) (U o1iq)
lemma o1is : Aug 4 5 7 2 6 12 4 := Z 4 0 2 (V (U o7m)) (V o1ba)
lemma o1it : Aug 5 7 8 4 17 13 4 := Z 4 2 2 (V (U o1ir)) (V (U o1is))
lemma o1iu : Aug 7 8 10 7 29 7 14 := Z 14 3 4 (V (U o1cb)) (V (U o1it))
lemma o1iv : Aug 4 4 8 4 6 10 1 := Z 1 2 2 (V orf) (V orf)
lemma o1iw : Aug 4 8 8 6 15 3 8 := Z 8 2 4 (V o1eh) (V o1iv)
lemma o1ix : Aug 4 6 8 3 19 6 4 := Z 4 1 2 (V (U ovj)) (V (U o10p))
lemma o1iy : Aug 6 8 8 7 14 5 15 := Z 15 3 4 (V (U o1ix)) (V (U o1g7))
lemma o1iz : Aug 8 8 10 13 8 23 8 := Z 8 6 7 (V (U o1iw)) (V (U o1iy))
lemma o1j0 : Aug 8 10 15 20 15 22 16 := Z 16 7 13 (V (U o1iu)) (V o1iz)
lemma o1j1 : Aug 10 15 16 35 54 33 0 := Z 0 15 20 (V (U o1im)) (V (U o1j0))
lemma o1j2 : Aug 4 7 8 3 18 11 3 := Z 3 1 2 (V (U o16y)) (V (U o1gr))
lemma o1j3 : Aug 7 8 8 6 22 6 15 := Z 15 3 3 (V (U o1j2)) (V (U o1j2))
lemma o1j4 : Aug 8 8 14 12 12 30 16 := Z 16 6 6 (V (U o1j3)) (V (U o1j3))
lemma o1j5 : Aug 4 7 8 2 22 10 4 := Z 4 1 1 (V (U o16y)) (V (U o16y))
lemma o1j6 : Aug 7 8 8 4 20 8 20 := Z 20 2 2 (V (U o1j5)) (V (U o1j5))
lemma o1j7 : Aug 4 4 8 0 13 13 3 := Z 3 0 0 (U (V (U osn))) (V (U osn))
lemma o1j8 : Aug 4 4 8 2 10 11 2 := Z 2 0 2 (V (U o142)) (U (V (U oc1)))
lemma o1j9 : Aug 4 8 8 2 23 5 11 := Z 11 0 2 (V o1j7) (V o1j8)
lemma o1ja : Aug 8 8 8 8 9 16 17 := Z 17 2 6 (V (U o1j9)) (V (U o1ek))
lemma o1jb : Aug 8 8 15 12 17 37 12 := Z 12 4 8 (V (U o1j6)) (V o1ja)
lemma o1jc : Aug 4 4 7 2 5 8 5 := Z 5 0 2 (V (U o1hw)) orf
lemma o1jd : Aug 4 7 8 4 14 11 3 := Z 3 2 2 (V (U o1ga)) (V (U o1jc))
lemma o1je : Aug 4 7 8 5 13 9 3 := Z 3 2 3 (V o1ga) (V (U o1ec))
lemma o1jf : Aug 7 8 8 9 20 6 9 := Z 9 4 5 (V (U o1jd)) (V (U o1je))
lemma o1jg : Aug 4 8 8 2 27 3 11 := Z 11 0 2 (V (U o1db)) (V (U o18q))
lemma o1jh : Aug 4 8 8 6 23 3 4 := Z 4 2 4 (V (U o1i6)) (V (U o1iv))
lemma o1ji : Aug 8 8 8 8 6 15 21 := Z 21 2 6 (V (U o1jg)) (V (U o1jh))
lemma o1jj : Aug 8 8 15 17 12 24 12 := Z 12 9 8 (V (U o1jf)) o1ji
lemma o1jk : Aug 8 15 16 29 61 24 0 := Z 0 12 17 (V (U o1jb)) (V (U o1jj))
lemma m27f : M 2 2 3 0 0 1 2 1 1 0 0 := K 2 0 0 m12 m59
lemma m27g : M 3 2 3 0 0 1 2 1 0 0 0 := I 0 0 0 mi3 m27f
lemma m27h : M 1 2 3 0 2 0 0 1 0 2 0 := P (by decide)
lemma m27i : M 3 2 3 0 2 1 2 1 0 2 0 := I 2 0 0 m27h (N 1 1 2 0 (U o15))
lemma m27j : M 3 4 3 0 2 1 4 1 0 0 0 := J 1 0 0 m27g m27i
lemma m27k : M 1 2 3 0 2 1 0 1 3 0 0 := P (by decide)
lemma m27l : M 2 2 1 0 1 0 0 1 4 0 0 := R (by decide)
lemma m27m : M 1 2 2 0 1 1 0 1 4 0 1 := P (by decide)
lemma m27n : M 1 2 2 0 1 1 0 1 5 0 1 := P (by decide)
lemma m27o : M 2 2 2 0 1 2 0 1 4 0 1 := I 1 0 0 m27m m27n
lemma m27p : M 2 2 3 0 2 2 0 1 4 0 0 := K 0 0 0 m27l m27o
lemma m27q : M 3 2 3 0 2 3 0 1 3 0 0 := I 2 0 0 m27k m27p
lemma m27r : M 3 4 3 0 2 3 4 1 3 0 0 := J 3 0 0 m27q (N 1 3 2 0 (U o3r))
lemma m27s : M 6 4 3 0 2 4 8 1 0 0 0 := I 2 0 0 m27j m27r
lemma m27t : M 1 4 4 0 8 0 0 1 0 0 3 := P (by decide)
lemma m27u : M 3 4 4 0 8 1 3 1 0 0 3 := I 8 0 0 m27t (N 1 1 0 3 o4l)
lemma m27v : M 6 4 4 2 6 1 6 1 0 0 3 := I 6 0 2 m27u (N 1 3 0 3 o4c)
lemma m27w : M 6 4 7 2 8 5 6 1 0 0 0 := K 6 0 2 m27s m27v
lemma m27x : M 3 2 3 0 2 1 2 1 0 4 0 := I 2 0 0 maz (N 1 1 4 0 (U o15))
lemma m27y : M 3 2 3 0 2 1 2 1 0 6 0 := I 2 0 0 mb1 (N 1 1 6 0 (U o15))
lemma m27z : M 3 4 3 0 4 1 4 1 0 4 0 := J 1 0 0 m27x m27y
lemma m280 : M 6 4 3 1 3 2 9 1 0 4 0 := I 3 0 1 m27z (N 1 3 4 0 (V o5t))
lemma m281 : M 6 4 7 2 9 5 8 1 0 4 0 := K 8 1 1 m280 (N 1 0 4 3 (U (V oo4)))
lemma m282 : M 6 8 7 4 17 3 14 1 0 0 0 := J 3 2 2 m27w m281
lemma m283 : M 1 4 3 0 4 0 2 1 6 0 0 := P (by decide)
lemma m284 : M 3 4 3 1 3 1 3 1 6 0 0 := I 3 0 1 m283 mj7
lemma m285 : M 1 2 3 0 2 1 0 1 9 0 0 := P (by decide)
lemma m286 : M 2 2 1 0 1 0 0 1 10 0 0 := R (by decide)
lemma m287 : M 1 2 2 0 1 1 0 1 10 0 1 := P (by decide)
lemma m288 : M 1 2 2 0 1 1 0 1 11 0 1 := P (by decide)
lemma m289 : M 2 2 2 0 1 2 0 1 10 0 1 := I 1 0 0 m287 m288
lemma m28a : M 2 2 3 0 2 2 0 1 10 0 0 := K 0 0 0 m286 m289
lemma m28b : M 3 2 3 0 2 3 0 1 9 0 0 := I 2 0 0 m285 m28a
lemma m28c : M 3 4 3 0 4 3 2 1 9 0 0 := J 3 0 0 m28b (N 1 9 2 0 (U o1b))
lemma m28d : M 6 4 3 1 3 4 5 1 6 0 0 := I 3 1 0 m284 m28c
lemma m28e : M 6 4 7 2 11 8 4 1 6 0 0 := K 4 1 1 m28d (N 1 6 0 3 (U (V o1gx)))
lemma m28f : M 6 8 7 4 17 6 14 1 6 0 0 := J 6 2 2 m28e (N 1 6 4 0 (U o1gy))
lemma m28g : M 12 8 7 8 13 9 28 1 0 0 0 := I 13 4 4 m282 m28f
lemma m28h : M 3 2 3 0 0 3 2 1 0 0 7 := I 0 0 0 mob (N 1 1 0 7 o10)
lemma m28i : M 3 4 3 0 3 3 3 1 0 0 7 := J 3 0 0 m28h (N 1 0 2 7 (U (V o3o)))
lemma m28j : M 6 4 3 2 1 5 6 1 0 0 7 := I 1 0 2 m28i (N 1 3 0 7 (V o6j))
lemma m28k : M 2 4 1 1 0 0 1 1 0 0 10 := R (by decide)
lemma m28l : M 2 4 2 1 2 0 1 1 0 0 10 := K 1 1 0 m28k mc9
lemma m28m : M 2 4 4 1 6 0 1 1 0 0 10 := K 1 1 0 m28l m21n
lemma m28n : M 6 4 4 3 4 2 5 1 0 0 10 := I 4 1 2 m28m (N 1 2 0 10 (U (V oc1)))
lemma m28o : M 6 4 7 5 5 7 3 1 0 0 7 := K 3 2 3 m28j m28n
lemma m28p : M 6 8 7 8 16 4 6 1 0 0 7 := J 4 5 3 m28o (N 1 0 4 7 (U o1gz))
lemma m28q : M 12 8 7 9 15 8 27 1 0 0 7 := I 15 8 1 m28p (N 1 6 0 7 (V o1h2))
lemma m28r : M 12 8 14 17 28 17 19 1 0 0 0 := K 19 8 9 m28g m28q
lemma m28s : M 2 4 6 1 8 2 1 1 0 8 0 := K 1 1 0 m1ax (N 1 0 8 4 (V (U o2y)))
lemma m28t : M 6 4 6 2 7 6 7 1 0 8 0 := I 7 1 1 m28s (N 1 2 8 0 (U our))
lemma m28u : M 2 2 4 1 0 1 1 1 0 12 0 := K 1 0 1 mcx (N 1 0 12 2 o6)
lemma m28v : M 1 2 2 0 0 0 0 1 0 14 0 := P (by decide)
lemma m28w : M 2 2 2 0 0 2 0 1 0 14 0 := I 0 0 0 m28v (N 1 1 14 0 (V o1))
lemma m28x : M 2 2 4 0 4 2 0 1 0 14 0 := K 0 0 0 m28w (N 1 0 14 2 (U (V o8)))
lemma m28y : M 2 4 4 1 4 1 1 1 0 12 0 := J 1 1 0 m28u m28x
lemma m28z : M 2 4 6 1 8 2 1 1 0 12 0 := K 1 1 0 m28y (N 1 0 12 4 (V (U o2y)))
lemma m290 : M 6 4 6 2 7 6 7 1 0 12 0 := I 7 1 1 m28z (N 1 2 12 0 (U our))
lemma m291 : M 6 8 6 4 14 4 14 1 0 8 0 := J 4 2 2 m28t m290
lemma m292 : M 12 8 6 7 11 7 34 1 0 8 0 := I 11 4 3 m291 (N 1 6 8 0 (V o1h4))
lemma m293 : M 12 8 14 17 26 17 24 1 0 8 0 := K 24 7 10 m292 (N 1 0 8 6 (U (V o1ha)))
lemma m294 : M 12 16 14 34 54 0 43 1 0 0 0 := J 0 17 17 m28r m293
lemma m295 : M 3 3 1 0 1 0 3 1 12 0 0 := R (by decide)
lemma m296 : M 1 2 2 0 1 1 0 1 12 1 1 := P (by decide)
lemma m297 : M 1 2 2 0 1 1 0 1 13 1 1 := P (by decide)
lemma m298 : M 1 2 2 0 1 0 1 1 14 1 1 := P (by decide)
lemma m299 : M 2 2 2 0 1 1 1 1 13 1 1 := I 1 0 0 m297 m298
lemma m29a : M 3 2 2 0 1 2 1 1 12 1 1 := I 1 0 0 m296 m299
lemma m29b : M 3 3 2 0 1 2 3 1 12 0 1 := J 2 0 0 (N 1 12 0 1 (U (V o1k))) m29a
lemma m29c : M 3 3 3 0 2 2 3 1 12 0 0 := K 3 0 0 m295 m29b
lemma m29d : M 3 3 7 0 7 5 3 1 12 0 0 := K 3 0 0 m29c (N 1 12 0 3 (U oaj))
lemma m29e : M 2 3 2 0 0 0 4 1 15 0 0 := J 0 0 0 mfr (N 1 15 2 0 (U o1))
lemma m29f : M 2 1 2 0 0 2 0 1 17 0 0 := Q (by decide)
lemma m29g : M 2 1 2 0 0 2 0 1 17 1 0 := Q (by decide)
lemma m29h : M 2 2 2 0 0 2 1 1 17 1 0 := J 2 0 0 m29g (N 1 17 2 0 (U o4))
lemma m29i : M 2 3 2 0 0 2 1 1 17 0 0 := J 2 0 0 m29f m29h
lemma m29j : M 4 3 2 0 0 2 5 1 15 0 0 := I 0 0 0 m29e m29i
lemma m29k : M 4 3 7 1 6 4 4 1 15 0 0 := K 4 0 1 m29j (N 1 15 0 2 (U o6u))
lemma m29l : M 7 3 7 1 6 9 7 1 12 0 0 := I 6 0 1 m29d m29k
lemma m29m : M 7 8 7 5 15 5 19 1 12 0 0 := J 5 1 4 m29l (N 1 12 3 0 (U o1he))
lemma m29n : M 7 8 14 10 32 10 14 1 12 0 0 := K 14 5 5 m29m (N 1 12 0 7 (V o1hl))
lemma m29o : M 7 16 14 20 68 0 27 1 12 0 0 := J 0 10 10 m29n (N 1 12 8 0 o1hq)
lemma m29p : M 19 16 14 54 34 0 70 1 0 0 0 := I 34 34 20 m294 m29o
lemma m29q : M 2 4 2 0 2 1 2 1 0 0 15 := K 2 0 0 mvd m49
lemma m29r : M 2 4 3 0 4 1 2 1 0 0 14 := K 2 0 0 m46 m29q
lemma m29s : M 4 4 3 0 4 2 6 1 0 0 14 := I 4 0 0 m29r (N 1 2 0 14 (V o7c))
lemma m29t : M 2 4 1 0 0 1 2 1 0 0 17 := R (by decide)
lemma m29u : M 2 4 1 0 2 0 2 1 0 0 18 := R (by decide)
lemma m29v : M 2 4 2 0 2 1 2 1 0 0 17 := K 2 0 0 m29t m29u
lemma m29w : M 2 4 1 0 0 1 2 1 0 0 19 := R (by decide)
lemma m29x : M 2 4 1 0 2 0 2 1 0 0 20 := R (by decide)
lemma m29y : M 2 4 2 0 2 1 2 1 0 0 19 := K 2 0 0 m29w m29x
lemma m29z : M 2 4 4 0 4 2 2 1 0 0 17 := K 2 0 0 m29v m29y
lemma m2a0 : M 4 4 4 2 2 3 4 1 0 0 17 := I 2 0 2 m29z (N 1 2 0 17 ol)
lemma m2a1 : M 4 4 7 2 6 5 4 1 0 0 14 := K 4 0 2 m29s m2a0
lemma m2a2 : M 4 8 7 4 12 3 10 1 0 0 14 := J 3 2 2 m2a1 (N 1 0 4 14 (U o1ga))
lemma m2a3 : M 9 8 7 11 5 7 21 1 0 0 14 := I 5 4 7 m2a2 (N 1 4 0 14 (V o1ht))
lemma m2a4 : M 4 2 4 0 0 4 4 1 0 0 21 := I 0 0 0 m1e5 (N 1 2 0 21 o2a)
lemma m2a5 : M 4 4 4 0 3 4 7 1 0 0 21 := J 4 0 0 m2a4 (N 1 0 2 21 (U ofr))
lemma m2a6 : M 2 4 2 0 4 0 2 1 0 0 27 := J 0 0 0 m13m (N 1 0 2 27 (U (V o8)))
lemma m2a7 : M 2 4 4 0 6 1 2 1 0 0 25 := K 2 0 0 m261 m2a6
lemma m2a8 : M 4 4 4 0 6 1 7 1 0 0 25 := I 6 0 0 m2a7 (N 1 2 0 25 oa0)
lemma m2a9 : M 4 4 8 0 9 5 7 1 0 0 21 := K 7 0 0 m2a5 m2a8
lemma m2aa : M 4 8 8 2 19 3 13 1 0 0 21 := J 3 0 2 m2a9 (N 1 0 4 21 (U o1hu))
lemma m2ab : M 9 8 8 10 11 7 22 1 0 0 21 := I 11 2 8 m2aa (N 1 4 0 21 o1i0)
lemma m2ac : M 9 8 15 21 16 14 11 1 0 0 14 := K 11 11 10 m2a3 m2ab
lemma m2ad : M 9 16 15 35 54 0 21 1 0 0 14 := J 0 21 14 m2ac (N 1 0 8 14 (U o1ic))
lemma m2ae : M 19 16 15 70 19 0 54 1 0 0 14 := I 19 35 35 m2ad (N 1 9 0 14 (V o1j1))
lemma m2af : M 19 16 29 124 53 0 0 1 0 0 0 := K 0 54 70 m29p m2ae
lemma m2ag : M 2 4 3 0 4 1 2 0 0 0 0 := J 1 0 0 m191 (N 0 0 2 0 (U o15))
lemma m2ah : M 2 4 3 0 4 0 4 0 2 0 0 := J 0 0 0 mxo (N 0 2 2 0 (U o10))
lemma m2ai : M 4 4 3 0 4 1 6 0 0 0 0 := I 4 0 0 m2ag m2ah
lemma m2aj : M 4 4 6 1 8 3 5 0 0 0 0 := K 5 0 1 m2ai (N 0 0 0 3 (U (V (U oa9))))
lemma m2ak : M 4 8 6 2 17 2 11 0 0 0 0 := J 2 1 1 m2aj (N 0 0 4 0 (U oo4))
lemma m2al : M 2 1 2 0 0 2 0 0 4 0 0 := Q (by decide)
lemma m2am : M 2 1 2 0 0 2 0 0 4 1 0 := Q (by decide)
lemma m2an : M 2 2 2 0 0 2 0 0 4 0 0 := J 2 0 0 m2al m2am
lemma m2ao : M 2 4 2 1 1 1 0 0 4 0 0 := J 1 0 1 m2an (N 0 4 2 0 (V (U o6)))
lemma m2ap : M 2 4 2 0 2 0 4 0 6 0 0 := J 0 0 0 m1ie (N 0 6 2 0 (U o3))
lemma m2aq : M 4 4 2 1 1 1 4 0 4 0 0 := I 1 1 0 m2ao m2ap
lemma m2ar : M 4 4 6 1 9 4 4 0 4 0 0 := K 4 1 0 m2aq (N 0 4 0 2 (U (V o191)))
lemma m2as : M 4 8 6 2 17 3 10 0 4 0 0 := J 3 1 1 m2ar (N 0 4 4 0 (U our))
lemma m2at : M 8 8 6 4 15 5 21 0 0 0 0 := I 15 2 2 m2ak m2as
lemma m2au : M 8 8 14 12 33 12 13 0 0 0 0 := K 13 4 8 m2at (N 0 0 0 6 (U (V o1df)))
lemma m2av : M 8 16 14 24 63 0 29 0 0 0 0 := J 0 12 12 m2au (N 0 0 8 0 (U o1j4))
lemma m2aw : M 8 16 29 53 124 0 0 0 0 0 0 := K 0 24 29 m2av (N 0 0 0 14 (V o1jk))
lemma leaf61 : Aug 16 27 29 179 0 0 0 := (U (combine (by decide) m2af m2aw))
lemma o1jl : Aug 3 4 7 4 7 2 1 := Z 1 3 1 (V oz8) oa9
lemma o1jm : Aug 4 7 7 6 11 3 5 := Z 5 4 2 (V (U o1jl)) (V os2)
lemma o1jn : Aug 3 4 6 2 2 5 4 := Z 4 0 2 (V o6n) (V o30)
lemma o1jo : Aug 4 4 6 0 2 4 12 := Z 12 0 0 (V (U oa4)) (V (U oa4))
lemma o1jp : Aug 4 6 7 2 7 16 2 := Z 2 2 0 (V (U o1jn)) (V o1jo)
lemma o1jq : Aug 3 3 7 0 3 11 3 := Z 3 0 0 (V o3p) o6n
lemma o1jr : Aug 3 4 7 1 6 10 2 := Z 2 0 1 (V oi7) (V oa9)
lemma o1js : Aug 3 7 7 1 9 5 10 := Z 10 0 1 (V o1jq) (V o1jr)
lemma o1jt : Aug 7 7 8 5 13 23 5 := Z 5 1 4 (V (U o1js)) (V (U o134))
lemma o1ju : Aug 6 7 8 4 12 20 6 := Z 6 2 2 (V (U o1gy)) (V (U o1gy))
lemma o1jv : Aug 7 7 8 4 12 20 11 := Z 11 2 2 (V (U o1ea)) (V (U o1ea))
lemma o1jw : Aug 7 8 13 8 40 17 8 := Z 8 4 4 (V (U o1ju)) (V (U o1jv))
lemma o1jx : Aug 4 6 7 3 6 13 3 := Z 3 1 2 (V (U oss)) (V oiw)
lemma o1jy : Aug 4 7 7 1 3 9 15 := Y 9 0 1 (U o1cm) oce
lemma o1jz : Aug 1 3 7 0 3 6 0 := matrix_leaf (by decide)
lemma o1k0 : Aug 3 3 7 1 2 6 4 := Z 4 0 1 o3p oct
lemma o1k1 : Aug 3 4 7 1 12 2 4 := Y 2 0 1 (U o1jz) (U o1k0)
lemma o1k2 : Aug 4 7 7 1 3 12 12 := Z 12 1 0 (V (U o1k1)) (V occ)
lemma o1k3 : Aug 7 7 8 2 21 27 2 := Z 2 1 1 (V (U o1jy)) (V (U o1k2))
lemma o1k4 : Aug 4 6 8 2 9 10 8 := Z 8 1 1 (V oo4) (V o1cc)
lemma o1k5 : Aug 4 7 8 3 23 7 4 := Z 4 1 2 (V (U o1fo)) (V (U odg))
lemma o1k6 : Aug 7 8 8 6 14 8 20 := Z 20 3 3 (V (U o1k5)) (V (U o1k5))
lemma o1k7 : Aug 4 6 7 4 5 10 4 := Z 4 2 2 (V (U o14z)) (V o18t)
lemma o1k8 : Aug 6 7 8 7 23 7 2 := Z 2 3 4 (V (U o1jx)) (V (U o1k7))
lemma o1k9 : Aug 1 4 7 0 14 0 2 := matrix_leaf (by decide)
lemma o1ka : Aug 2 4 7 0 14 0 4 := X 14 0 0 o1k9 o1k9
lemma o1kb : Aug 3 4 7 0 14 0 6 := X 14 0 0 o1k9 o1ka
lemma o1kc : Aug 4 7 7 1 3 11 13 := Z 13 0 1 (V (U o1kb)) (V o1du)
lemma o1kd : Aug 7 7 8 2 20 28 2 := Z 2 1 1 (V (U o1jy)) (V (U o1kc))
lemma o1ke : Aug 7 8 13 9 27 4 21 := Z 21 7 2 (V (U o1k8)) (V o1kd)
lemma o1kf : Aug 4 4 6 1 6 6 6 := Z 6 1 0 (U (V (U o4v))) o142
lemma o1kg : Aug 4 6 8 2 15 10 5 := Z 5 1 1 (V o1kf) (V (U o1cc))
lemma o1kh : Aug 4 6 8 2 15 14 2 := Z 2 0 2 (V (U o146)) (V (U oiw))
lemma o1ki : Aug 6 8 8 4 24 7 13 := Z 13 2 2 (V (U o1kg)) (V (U o1kh))
lemma o1kj : Aug 4 7 8 3 16 11 4 := Z 4 1 2 (V (U o1fo)) (V (U o1ga))
lemma o1kk : Aug 7 8 8 6 22 8 13 := Z 13 3 3 (V (U o1kj)) (V (U o1kj))
lemma o1kl : Aug 8 8 13 10 15 26 18 := Z 18 4 6 (V (U o1ki)) (V (U o1kk))
lemma o1km : Aug 8 13 15 19 19 39 17 := Z 17 9 10 (V (U o1ke)) (V o1kl)
lemma o1kn : Aug 4 7 7 2 13 4 12 := Z 12 1 1 (V (U o1dt)) (V ohb)
lemma o1ko : Aug 3 4 7 1 11 3 4 := Z 4 0 1 (V (U o11w)) oa9
lemma o1kp : Aug 4 7 7 3 11 6 9 := Z 9 1 2 (V (U o1ko)) (V orv)
lemma o1kq : Aug 3 4 7 4 8 3 0 := Z 0 1 3 (V (U o5t)) (V o65)
lemma o1kr : Aug 4 4 7 3 4 9 3 := Z 3 1 2 (V (U oa9)) (V oc1)
lemma o1ks : Aug 4 7 7 7 7 3 5 := Z 5 4 3 (V (U o1kq)) (V o1kr)
lemma o1kt : Aug 7 7 8 10 11 12 4 := Z 4 3 7 (V (U o1kp)) (U (V (U o1ks)))
lemma o1ku : Aug 7 8 14 15 30 9 7 := Z 7 5 10 (V (U o1hl)) (V o1kt)
lemma o1kv : Aug 4 7 8 2 23 6 7 := Z 7 1 1 (V o1i2) (V (U ohg))
lemma o1kw : Aug 4 7 8 2 23 14 0 := Z 0 0 2 (V (U o1cn)) (V (U o1cv))
lemma o1kx : Aug 7 8 8 4 20 7 21 := Z 21 2 2 (V (U o1kv)) (V (U o1kw))
lemma o1ky : Aug 4 4 7 3 6 7 3 := Z 3 1 2 (V (U orm)) otw
lemma o1kz : Aug 4 7 8 6 14 6 3 := Z 3 3 3 (V (U o1ky)) (V (U o1ky))
lemma o1l0 : Aug 7 8 8 12 12 6 8 := Z 8 6 6 (V (U o1kz)) (V (U o1kz))
lemma o1l1 : Aug 8 8 14 16 13 29 8 := Z 8 4 12 (V (U o1kx)) (V (U o1l0))
lemma o1l2 : Aug 8 14 15 31 22 15 14 := Z 14 15 16 (V (U o1ku)) (V o1l1)
lemma o1l3 : Aug 3 4 7 1 3 7 5 := Z 5 0 1 (V o6n) o25
lemma o1l4 : Aug 3 7 7 2 11 6 6 := Z 6 1 1 (V (U o10c)) (V o1l3)
lemma o1l5 : Aug 2 3 7 0 3 12 0 := X 3 0 0 o1jz o1jz
lemma o1l6 : Aug 3 3 7 0 3 4 6 := Z 6 0 0 o7k oyw
lemma o1l7 : Aug 3 5 7 0 16 3 6 := Y 3 0 0 (U o1l5) (U o1l6)
lemma o1l8 : Aug 4 5 7 1 15 9 3 := Z 3 0 1 (V (U or4)) (V (U oaa))
lemma o1l9 : Aug 5 7 7 1 12 9 15 := Z 15 0 1 (V (U o1l7)) (V (U o1l8))
lemma o1la : Aug 7 7 8 3 15 21 10 := Z 10 2 1 (V (U o1l4)) (V (U o1l9))
lemma o1lb : Aug 4 7 8 2 16 10 7 := Z 7 1 1 (V o1i2) (V o1i2)
lemma o1lc : Aug 4 4 7 1 1 8 9 := Z 9 1 0 (V (U o9j)) ocy
lemma o1ld : Aug 4 7 8 2 16 18 0 := Z 0 1 1 (V (U o1lc)) (V (U o1lc))
lemma o1le : Aug 7 8 8 4 28 7 14 := Z 14 2 2 (V (U o1lb)) (V (U o1ld))
lemma o1lf : Aug 7 8 15 7 49 17 11 := Z 11 3 4 (V (U o1la)) o1le
lemma o1lg : Aug 4 4 7 1 4 12 5 := Z 5 1 0 (V (U oa9)) (V obz)
lemma o1lh : Aug 4 7 8 2 24 10 3 := Z 3 1 1 (V (U o1lg)) (V (U o1lg))
lemma o1li : Aug 7 8 8 4 20 6 22 := Z 22 2 2 (V (U o1lh)) (V (U o1lh))
lemma o1lj : Aug 4 8 8 0 30 4 13 := Z 13 0 0 (V (U o1db)) (V (U o1db))
lemma o1lk : Aug 4 4 8 2 9 14 1 := Z 1 0 2 (V (U o191)) (V (U od8))
lemma o1ll : Aug 4 8 8 4 26 3 7 := Z 7 2 2 (V (U o1eh)) (V (U o1lk))
lemma o1lm : Aug 8 8 8 4 7 20 26 := Z 26 0 4 (V (U o1lj)) (V (U o1ll))
lemma o1ln : Aug 8 8 15 8 13 48 16 := Z 16 4 4 (V (U o1li)) (V o1lm)
lemma o1lo : Aug 8 15 15 15 30 27 41 := Z 41 7 8 (V (U o1lf)) (V o1ln)
lemma o1lp : Aug 4 7 8 3 15 7 8 := Z 8 1 2 (V o1fo) (V os2)
lemma o1lq : Aug 4 4 7 1 3 6 9 := Z 9 1 0 (V (U oaf)) o11i
lemma o1lr : Aug 4 7 8 3 15 15 1 := Z 1 1 2 (V (U o1lq)) (V (U odd))
lemma o1ls : Aug 7 8 8 6 22 9 12 := Z 12 3 3 (V (U o1lp)) (V (U o1lr))
lemma o1lt : Aug 7 8 15 11 45 14 7 := Z 7 5 6 (V (U o1jt)) o1ls
lemma o1lu : Aug 4 4 7 0 0 14 8 := Z 8 0 0 (V (U o4b)) o9f
lemma o1lv : Aug 4 7 8 0 28 16 0 := Z 0 0 0 (V (U o1lu)) (V (U o1lu))
lemma o1lw : Aug 4 4 7 5 2 8 1 := Z 1 1 4 (V (U obv)) (V ohx)
lemma o1lx : Aug 4 7 8 7 21 3 0 := Z 0 2 5 (V (U odg)) (V (U o1lw))
lemma o1ly : Aug 7 8 8 7 19 0 21 := Z 21 0 7 (V (U o1lv)) (V (U o1lx))
lemma o1lz : Aug 4 8 8 4 24 1 10 := Z 10 2 2 (V o18q) (V (U of0))
lemma o1m0 : Aug 4 4 8 4 8 10 0 := Z 0 2 2 (V (U oc1)) (V (U oc1))
lemma o1m1 : Aug 4 8 8 8 20 0 4 := Z 4 4 4 (V (U o1m0)) (V (U o1m0))
lemma o1m2 : Aug 8 8 8 12 1 14 16 := Z 16 4 8 (V (U o1lz)) (V (U o1m1))
lemma o1m3 : Aug 8 8 15 19 1 37 7 := Z 7 7 12 (V (U o1ly)) (V o1m2)
lemma o1m4 : Aug 8 15 15 30 15 14 26 := Z 26 11 19 (V (U o1lt)) (V o1m3)
lemma o1m5 : Aug 15 15 16 45 53 55 0 := Z 0 15 30 (V (U o1lo)) (U (V (U o1m4)))
lemma m2ax : M 1 4 2 0 2 0 2 1 3 0 0 := P (by decide)
lemma m2ay : M 2 1 2 0 0 2 0 1 4 0 0 := Q (by decide)
lemma m2az : M 2 1 2 0 0 2 0 1 4 1 0 := Q (by decide)
lemma m2b0 : M 2 2 2 0 0 2 0 1 4 0 0 := J 2 0 0 m2ay m2az
lemma m2b1 : M 2 4 2 2 0 0 0 1 4 0 0 := J 0 0 2 m2b0 (N 1 4 2 0 o5w)
lemma m2b2 : M 3 4 2 2 0 0 2 1 3 0 0 := I 0 0 2 m2ax m2b1
lemma m2b3 : M 3 4 3 2 0 2 2 1 3 0 0 := K 2 2 0 m2b2 (N 1 3 0 2 (V (U o50)))
lemma m2b4 : M 6 4 3 2 0 3 6 1 0 0 0 := I 0 0 2 m27j m2b3
lemma m2b5 : M 1 4 2 0 4 0 0 1 0 0 3 := P (by decide)
lemma m2b6 : M 3 4 2 1 3 0 2 1 0 0 3 := I 3 0 1 m2b5 (N 1 1 0 3 (V (U od)))
lemma m2b7 : M 3 4 2 0 2 2 3 1 0 0 5 := J 2 0 0 mb9 (N 1 0 2 5 (U (V (U o15))))
lemma m2b8 : M 3 4 4 1 5 2 2 1 0 0 3 := K 2 1 0 m2b6 m2b7
lemma m2b9 : M 6 4 4 2 4 4 6 1 0 0 3 := I 4 1 1 m2b8 (N 1 3 0 3 oa9)
lemma m2ba : M 6 4 7 4 4 7 4 1 0 0 0 := K 4 2 2 m2b4 m2b9
lemma m2bb : M 3 1 3 0 1 4 0 1 0 4 0 := Q (by decide)
lemma m2bc : M 3 1 3 0 0 4 1 1 0 5 0 := Q (by decide)
lemma m2bd : M 3 2 3 0 1 4 1 1 0 4 0 := J 4 0 0 m2bb m2bc
lemma m2be : M 3 2 3 0 2 4 0 1 0 6 0 := I 2 0 0 mb1 (N 1 1 6 0 o1l)
lemma m2bf : M 3 4 3 0 3 4 1 1 0 4 0 := J 4 0 0 m2bd m2be
lemma m2bg : M 6 4 3 1 2 5 7 1 0 4 0 := I 2 0 1 m2bf (N 1 3 4 0 (V ojj))
lemma m2bh : M 6 4 7 3 8 8 5 1 0 4 0 := K 5 1 2 m2bg (N 1 0 4 3 (U (V o18t)))
lemma m2bi : M 6 8 7 7 12 4 9 1 0 0 0 := J 4 4 3 m2ba m2bh
lemma m2bj : M 1 2 3 0 2 1 0 1 6 0 0 := P (by decide)
lemma m2bk : M 3 2 3 0 2 3 0 1 6 0 0 := I 2 0 0 m2bj mj6
lemma m2bl : M 3 4 3 0 4 3 2 1 6 0 0 := J 3 0 0 m2bk (N 1 6 2 0 (U o1b))
lemma m2bm : M 3 4 7 1 9 8 1 1 6 0 0 := K 1 0 1 m2bl (N 1 6 0 3 (V obv))
lemma m2bn : M 2 2 1 0 1 0 0 1 9 0 0 := R (by decide)
lemma m2bo : M 1 2 2 0 1 1 0 1 9 0 1 := P (by decide)
lemma m2bp : M 2 2 2 0 1 2 0 1 9 0 1 := I 1 0 0 m2bo m287
lemma m2bq : M 2 2 3 0 2 2 0 1 9 0 0 := K 0 0 0 m2bn m2bp
lemma m2br : M 2 4 3 1 3 1 1 1 9 0 0 := J 1 0 1 m2bq (N 1 9 2 0 o1g)
lemma m2bs : M 2 1 2 0 1 0 0 1 11 1 1 := Q (by decide)
lemma m2bt : M 2 2 2 0 1 0 2 1 11 0 1 := J 0 0 0 (N 1 11 0 1 (U o1)) m2bs
lemma m2bu : M 2 2 3 0 1 0 2 1 11 0 0 := K 2 0 0 m3e m2bt
lemma m2bv : M 2 4 3 0 4 0 4 1 11 0 0 := J 0 0 0 m2bu (N 1 11 2 0 (U o10))
lemma m2bw : M 4 4 3 1 3 1 5 1 9 0 0 := I 3 1 0 m2br m2bv
lemma m2bx : M 4 4 7 5 5 3 1 1 9 0 0 := K 1 1 4 m2bw (N 1 9 0 3 oic)
lemma m2by : M 7 4 7 6 4 11 2 1 6 0 0 := I 4 1 5 m2bm m2bx
lemma m2bz : M 7 8 7 12 7 5 7 1 6 0 0 := J 5 6 6 m2by (N 1 6 4 0 (U o1jm))
lemma m2c0 : M 13 8 7 19 0 9 16 1 0 0 0 := I 0 7 12 m2bi m2bz
lemma m2c1 : M 1 4 3 0 3 0 1 1 0 0 7 := P (by decide)
lemma m2c2 : M 3 4 3 1 2 1 4 1 0 0 7 := I 2 0 1 m2c1 (N 1 1 0 7 (V o68))
lemma m2c3 : M 6 4 3 1 2 4 9 1 0 0 7 := I 2 1 0 m2c2 (N 1 3 0 7 (V oaj))
lemma m2c4 : M 3 2 2 0 0 2 2 1 0 0 10 := I 0 0 0 mji (N 1 1 0 10 o3)
lemma m2c5 : M 3 4 2 1 1 1 3 1 0 0 10 := J 1 0 1 m2c4 (N 1 0 2 10 (U (V o1g)))
lemma m2c6 : M 3 2 2 0 0 0 4 1 0 0 12 := I 0 0 0 mcd (N 1 1 0 12 o8)
lemma m2c7 : M 3 4 2 0 4 0 4 1 0 0 12 := J 0 0 0 m2c6 (N 1 0 2 12 (U (V o9y)))
lemma m2c8 : M 3 4 4 1 5 1 3 1 0 0 10 := K 3 1 0 m2c5 m2c7
lemma m2c9 : M 6 4 4 2 4 2 8 1 0 0 10 := I 4 1 1 m2c8 (N 1 3 0 10 obv)
lemma m2ca : M 6 4 7 3 6 6 7 1 0 0 7 := K 7 1 2 m2c3 m2c9
lemma m2cb : M 6 8 7 5 22 4 9 1 0 0 7 := J 4 3 2 m2ca (N 1 0 4 7 (U o1jp))
lemma m2cc : M 13 8 7 9 18 8 26 1 0 0 7 := I 18 5 4 m2cb (N 1 6 0 7 (V (U o1dw)))
lemma m2cd : M 13 8 14 28 18 17 7 1 0 0 0 := K 7 19 9 m2c0 m2cc
lemma m2ce : M 1 2 3 0 2 0 0 1 0 8 0 := P (by decide)
lemma m2cf : M 3 2 3 0 2 1 2 1 0 8 0 := I 2 0 0 m2ce (N 1 1 8 0 (U o15))
lemma m2cg : M 1 2 3 0 2 0 0 1 0 10 0 := P (by decide)
lemma m2ch : M 3 2 3 0 2 1 2 1 0 10 0 := I 2 0 0 m2cg (N 1 1 10 0 (U o15))
lemma m2ci : M 3 4 3 0 4 1 4 1 0 8 0 := J 1 0 0 m2cf m2ch
lemma m2cj : M 6 4 3 1 3 2 9 1 0 8 0 := I 3 0 1 m2ci (N 1 3 8 0 (V o5t))
lemma m2ck : M 6 4 7 2 7 8 8 1 0 8 0 := K 8 1 1 m2cj (N 1 0 8 3 (U (V o1cc)))
lemma m2cl : M 1 2 3 0 2 0 0 1 0 12 0 := P (by decide)
lemma m2cm : M 3 2 3 0 2 1 2 1 0 12 0 := I 2 0 0 m2cl (N 1 1 12 0 (U o15))
lemma m2cn : M 1 2 3 0 2 0 0 1 0 14 0 := P (by decide)
lemma m2co : M 3 2 3 0 2 1 2 1 0 14 0 := I 2 0 0 m2cn (N 1 1 14 0 (U o15))
lemma m2cp : M 3 4 3 0 4 1 4 1 0 12 0 := J 1 0 0 m2cm m2co
lemma m2cq : M 6 4 3 1 3 2 9 1 0 12 0 := I 3 0 1 m2cp (N 1 3 12 0 (V o5t))
lemma m2cr : M 6 4 7 2 7 8 8 1 0 12 0 := K 8 1 1 m2cq (N 1 0 12 3 (U (V o1cc)))
lemma m2cs : M 6 8 7 4 14 6 16 1 0 8 0 := J 6 2 2 m2ck m2cr
lemma m2ct : M 13 8 7 9 9 11 39 1 0 8 0 := I 9 4 5 m2cs (N 1 6 8 0 (V o1jt))
lemma m2cu : M 13 8 14 17 17 28 31 1 0 8 0 := K 31 9 8 m2ct (N 1 0 8 7 (U (V (U o1jw))))
lemma m2cv : M 13 16 14 45 35 0 38 1 0 0 0 := J 0 28 17 m2cd m2cu
lemma m2cw : M 1 4 3 0 3 0 1 1 0 0 14 := P (by decide)
lemma m2cx : M 3 4 3 1 2 1 4 1 0 0 14 := I 2 0 1 m2cw (N 1 1 0 14 (V o68))
lemma m2cy : M 6 4 3 2 1 2 10 1 0 0 14 := I 1 1 1 m2cx (N 1 3 0 14 (V ojj))
lemma m2cz : M 1 4 2 0 2 0 1 1 0 0 17 := P (by decide)
lemma m2d0 : M 3 4 2 0 2 1 5 1 0 0 17 := I 2 0 0 m2cz (N 1 1 0 17 (V o2y))
lemma m2d1 : M 1 4 2 0 2 0 1 1 0 0 19 := P (by decide)
lemma m2d2 : M 3 4 2 0 2 1 5 1 0 0 19 := I 2 0 0 m2d1 (N 1 1 0 19 (V o2y))
lemma m2d3 : M 3 4 4 0 4 2 5 1 0 0 17 := K 5 0 0 m2d0 m2d2
lemma m2d4 : M 6 4 4 2 2 3 10 1 0 0 17 := I 2 0 2 m2d3 (N 1 3 0 17 ok1)
lemma m2d5 : M 6 4 7 4 3 5 8 1 0 0 14 := K 8 2 2 m2cy m2d4
lemma m2d6 : M 6 8 7 7 16 2 11 1 0 0 14 := J 2 4 3 m2d5 (N 1 0 4 14 (U o1jx))
lemma m2d7 : M 13 8 7 9 14 4 38 1 0 0 14 := I 14 7 2 m2d6 (N 1 6 0 14 (V o1k3))
lemma m2d8 : M 2 2 2 0 0 2 0 1 0 0 21 := I 0 0 0 m1e3 (N 1 1 0 21 (V o1))
lemma m2d9 : M 2 4 2 1 0 1 1 1 0 0 21 := J 1 0 1 m2d8 (N 1 0 2 21 o6)
lemma m2da : M 2 4 4 1 2 2 1 1 0 0 21 := K 1 1 0 m2d9 m25s
lemma m2db : M 6 4 4 1 2 6 10 1 0 0 21 := I 2 1 0 m2da (N 1 2 0 21 otq)
lemma m2dc : M 1 4 2 0 4 0 0 1 0 0 25 := P (by decide)
lemma m2dd : M 2 4 2 1 3 0 0 1 0 0 25 := I 3 0 1 m2dc (N 1 1 0 25 (V oc))
lemma m2de : M 2 2 2 0 0 2 0 1 0 0 27 := I 0 0 0 m13l (N 1 1 0 27 (V o1))
lemma m2df : M 2 4 2 0 1 2 1 1 0 0 27 := J 2 0 0 m2de (N 1 0 2 27 (V o9))
lemma m2dg : M 2 4 4 1 4 2 0 1 0 0 25 := K 0 1 0 m2dd m2df
lemma m2dh : M 6 4 4 1 4 3 10 1 0 0 25 := I 4 1 0 m2dg (N 1 2 0 25 (U ocy))
lemma m2di : M 6 4 8 2 6 9 9 1 0 0 21 := K 9 1 1 m2db m2dh
lemma m2dj : M 6 8 8 4 16 7 17 1 0 0 21 := J 7 2 2 m2di (N 1 0 4 21 (U o1k4))
lemma m2dk : M 13 8 8 10 10 15 37 1 0 0 21 := I 10 4 6 m2dj (N 1 6 0 21 o1k6)
lemma m2dl : M 13 8 15 19 24 19 28 1 0 0 14 := K 28 9 10 m2d7 m2dk
lemma m2dm : M 13 16 15 38 63 0 45 1 0 0 14 := J 0 19 19 m2dl (N 1 0 8 14 (U o1km))
lemma m2dn : M 13 16 29 83 98 0 0 1 0 0 0 := K 0 45 38 m2cv m2dm
lemma m2do : M 2 1 2 0 0 2 0 0 1 0 0 := Q (by decide)
lemma m2dp : M 2 1 2 0 0 2 0 0 1 1 0 := Q (by decide)
lemma m2dq : M 2 2 2 0 0 2 0 0 1 0 0 := J 2 0 0 m2do m2dp
lemma m2dr : M 2 2 3 0 0 4 0 0 1 0 0 := K 0 0 0 m2dq (N 0 1 0 2 (V (U o1)))
lemma m2ds : M 2 4 3 0 2 4 0 0 1 0 0 := J 4 0 0 m2dr (N 0 1 2 0 o1l)
lemma m2dt : M 3 4 3 0 2 4 2 0 0 0 0 := I 2 0 0 mqx m2ds
lemma m2du : M 3 4 7 1 7 9 1 0 0 0 0 := K 1 0 1 m2dt (N 0 0 0 3 (V obv))
lemma m2dv : M 2 4 3 0 4 0 4 0 3 0 0 := J 0 0 0 m25 (N 0 3 2 0 (U o10))
lemma m2dw : M 2 4 3 0 4 0 4 0 5 0 0 := J 0 0 0 m19h (N 0 5 2 0 (U o10))
lemma m2dx : M 4 4 3 0 4 0 8 0 3 0 0 := I 4 0 0 m2dv m2dw
lemma m2dy : M 4 4 7 2 6 3 6 0 3 0 0 := K 6 0 2 m2dx (N 0 3 0 3 o5z)
lemma m2dz : M 7 4 7 3 5 12 7 0 0 0 0 := I 5 1 2 m2du m2dy
lemma m2e0 : M 7 8 7 5 9 10 19 0 0 0 0 := J 10 3 2 m2dz (N 0 0 4 0 (U o1kn))
lemma m2e1 : M 7 8 14 10 26 15 14 0 0 0 0 := K 14 5 5 m2e0 (N 0 0 0 7 (V o1hl))
lemma m2e2 : M 2 2 2 0 0 1 2 0 7 0 1 := K 2 0 0 m1pe (N 0 7 0 2 (V (U o4)))
lemma m2e3 : M 2 2 3 0 0 1 2 0 7 0 0 := K 2 0 0 m1pd m2e2
lemma m2e4 : M 2 4 3 0 2 1 4 0 7 0 0 := J 1 0 0 m2e3 (N 0 7 2 0 (U o15))
lemma m2e5 : M 2 2 2 0 0 1 2 0 9 0 1 := K 2 0 0 m1n1 (N 0 9 0 2 (V (U o4)))
lemma m2e6 : M 2 2 3 0 0 1 2 0 9 0 0 := K 2 0 0 m1n0 m2e5
lemma m2e7 : M 2 4 3 0 2 1 4 0 9 0 0 := J 1 0 0 m2e6 (N 0 9 2 0 (U o15))
lemma m2e8 : M 4 4 3 0 2 2 8 0 7 0 0 := I 2 0 0 m2e4 m2e7
lemma m2e9 : M 4 4 7 2 4 5 6 0 7 0 0 := K 6 0 2 m2e8 (N 0 7 0 3 o5z)
lemma m2ea : M 4 8 7 3 14 4 11 0 7 0 0 := J 4 2 1 m2e9 (N 0 7 4 0 (U o1fo))
lemma m2eb : M 2 2 2 0 0 1 2 0 11 0 1 := K 2 0 0 m273 (N 0 11 0 2 (V (U o4)))
lemma m2ec : M 2 2 3 0 0 1 2 0 11 0 0 := K 2 0 0 m272 m2eb
lemma m2ed : M 2 4 3 0 2 1 4 0 11 0 0 := J 1 0 0 m2ec (N 0 11 2 0 (U o15))
lemma m2ee : M 2 2 1 0 0 0 2 0 13 0 1 := R (by decide)
lemma m2ef : M 2 2 2 0 0 1 2 0 13 0 1 := K 2 0 0 m2ee (N 0 13 0 2 (V (U o4)))
lemma m2eg : M 2 2 3 0 0 1 2 0 13 0 0 := K 2 0 0 m23t m2ef
lemma m2eh : M 2 4 3 0 2 1 4 0 13 0 0 := J 1 0 0 m2eg (N 0 13 2 0 (U o15))
lemma m2ei : M 4 4 3 0 2 2 8 0 11 0 0 := I 2 0 0 m2ed m2eh
lemma m2ej : M 4 4 7 2 4 5 6 0 11 0 0 := K 6 0 2 m2ei (N 0 11 0 3 o5z)
lemma m2ek : M 4 8 7 3 14 4 11 0 11 0 0 := J 4 2 1 m2ej (N 0 11 4 0 (U o1fo))
lemma m2el : M 8 8 7 6 11 8 22 0 7 0 0 := I 11 3 3 m2ea m2ek
lemma m2em : M 8 8 14 12 24 16 16 0 7 0 0 := K 16 6 6 m2el (N 0 7 0 7 (U (V (U o1kk))))
lemma m2en : M 15 8 14 22 14 31 30 0 0 0 0 := I 14 10 12 m2e1 m2em
lemma m2eo : M 15 16 14 53 28 0 45 0 0 0 0 := J 0 22 31 m2en (N 0 0 8 0 (U (V o1l2)))
lemma m2ep : M 15 16 29 98 83 0 0 0 0 0 0 := K 0 53 45 m2eo (N 0 0 0 14 (V (U o1m5)))
lemma leaf62 : Aug 16 28 29 183 0 0 0 := (U (combine (by decide) m2dn m2ep))
lemma o1m6 : Aug 4 4 7 0 4 17 4 := Z 4 0 0 (V (U odf)) (V o11i)
lemma o1m7 : Aug 4 4 7 2 3 15 2 := Z 2 0 2 (V (U obm)) (V (U o5z))
lemma o1m8 : Aug 4 7 8 2 7 6 15 := Z 15 0 2 (V o1m6) (V o1m7)
lemma o1m9 : Aug 4 5 7 1 8 9 7 := Z 7 0 1 (V (U o17c)) (V o1bg)
lemma o1ma : Aug 4 4 5 1 3 3 9 := Z 9 0 1 (V (U oae)) (U (V (U oaf)))
lemma o1mb : Aug 4 5 7 2 7 14 2 := Z 2 1 1 (V (U o42)) (V o1ma)
lemma o1mc : Aug 5 7 8 3 23 9 6 := Z 6 1 2 (V (U o1m9)) (V (U o1mb))
lemma o1md : Aug 7 8 9 6 16 10 20 := Z 20 3 3 (V (U o1k5)) (V (U o1mc))
lemma o1me : Aug 4 7 8 2 12 10 9 := Z 9 1 1 (V o1fo) (V o1fo)
lemma o1mf : Aug 5 7 8 3 11 5 17 := Z 17 1 2 (V (U oq4)) (V (U o1a3))
lemma o1mg : Aug 7 8 9 5 15 26 9 := Z 9 2 3 (V (U o1me)) (V (U o1mf))
lemma o1mh : Aug 3 4 6 0 2 12 3 := Z 3 0 0 (V oi7) (V oi7)
lemma o1mi : Aug 4 5 6 0 17 2 7 := Y 2 0 0 (U o13m) (U o1mh)
lemma o1mj : Aug 4 6 9 0 30 13 2 := Z 2 0 0 (V (U oe6)) (V o1mi)
lemma o1mk : Aug 4 4 5 0 2 3 12 := Z 12 0 0 (V (U oa3)) (V (U oa4))
lemma o1ml : Aug 4 5 6 1 5 15 2 := Z 2 1 0 (V (U o69)) (V o1mk)
lemma o1mm : Aug 5 5 6 2 4 12 7 := Z 7 1 1 (V (U ofe)) (V (U ofe))
lemma o1mn : Aug 5 6 9 3 27 9 3 := Z 3 1 2 (V (U o1ml)) (V (U o1mm))
lemma o1mo : Aug 6 9 9 3 22 5 27 := Z 27 0 3 (V (U o1mj)) (V (U o1mn))
lemma o1mp : Aug 4 7 9 5 24 3 5 := Z 5 1 4 (V (U o1cr)) (V os6)
lemma o1mq : Aug 4 5 7 3 4 8 6 := Z 6 1 2 (V (U okk)) (V owr)
lemma o1mr : Aug 5 5 7 3 4 15 5 := Z 5 2 1 (V (U o1ab)) (V (U okd))
lemma o1ms : Aug 5 7 9 6 23 11 1 := Z 1 3 3 (V (U o1mq)) (V (U o1mr))
lemma o1mt : Aug 7 9 9 11 14 6 18 := Z 18 5 6 (V (U o1mp)) (V (U o1ms))
lemma o1mu : Aug 9 9 13 14 11 45 11 := Z 11 3 11 (V (U o1mo)) (V (U o1mt))
lemma o1mv : Aug 4 7 8 4 26 4 3 := Z 3 2 2 (V (U odg)) (V (U odg))
lemma o1mw : Aug 5 7 8 6 24 4 3 := Z 3 3 3 (V (U o1gd)) (V (U o1gd))
lemma o1mx : Aug 7 8 9 10 8 6 20 := Z 20 4 6 (V (U o1mv)) (V (U o1mw))
lemma o1my : Aug 4 6 9 3 24 7 3 := Z 3 1 2 (V (U o127)) (V oqr)
lemma o1mz : Aug 5 6 9 6 21 2 5 := Z 5 0 6 (V (U ow6)) (V (U og7))
lemma o1n0 : Aug 6 9 9 9 9 8 18 := Z 18 3 6 (V (U o1my)) (V (U o1mz))
lemma o1n1 : Aug 4 5 7 3 14 7 1 := Z 1 1 2 (V (U o42)) (V (U o12a))
lemma o1n2 : Aug 4 7 9 4 28 2 6 := Z 6 1 3 (V (U o1cr)) (V o1n1)
lemma o1n3 : Aug 2 4 5 1 9 2 1 := Z 1 0 1 (V (U o2y)) (V or)
lemma o1n4 : Aug 4 5 5 1 7 3 9 := Z 9 1 0 (V (U o1n3)) (V (U o6o))
lemma o1n5 : Aug 5 5 7 3 6 13 5 := Z 5 2 1 (V (U o1ab)) (V (U o1n4))
lemma o1n6 : Aug 5 7 9 5 27 7 4 := Z 4 2 3 (V (U o1mb)) (V (U o1n5))
lemma o1n7 : Aug 7 9 9 9 9 10 23 := Z 23 4 5 (V (U o1n2)) (V (U o1n6))
lemma o1n8 : Aug 9 9 13 18 18 41 0 := Z 0 9 9 (V (U o1n0)) (V (U o1n7))
lemma o1n9 : Aug 4 7 8 3 20 11 2 := Z 2 1 2 (V (U o1lg)) (V (U oet))
lemma o1na : Aug 7 8 9 6 21 9 17 := Z 17 3 3 (V (U o1n9)) (V (U o1ie))
lemma o1nb : Aug 4 4 6 2 4 11 2 := Z 2 0 2 (V (U odf)) (V (U om))
lemma o1nc : Aug 4 6 9 4 22 7 2 := Z 2 2 2 (V (U o1nb)) (V oqr)
lemma o1nd : Aug 4 5 5 2 4 2 10 := Z 10 1 1 (V (U ohe)) (V (U okc))
lemma o1ne : Aug 5 5 6 3 5 13 3 := Z 3 1 2 (V (U o16j)) (V (U o1nd))
lemma o1nf : Aug 5 6 9 5 21 8 3 := Z 3 2 3 (V (U o14j)) (V (U o1ne))
lemma o1ng : Aug 6 9 9 9 15 5 17 := Z 17 4 5 (V (U o1nc)) (V (U o1nf))
lemma o1nh : Aug 4 4 7 0 6 15 4 := Z 4 0 0 (V (U ofs)) (V otq)
lemma o1ni : Aug 2 3 4 0 0 0 6 := X 0 0 0 o76 o76
lemma o1nj : Aug 3 4 5 0 4 12 0 := Z 0 0 0 (V (U o1ni)) (V (U o79))
lemma o1nk : Aug 4 5 7 1 20 5 3 := Z 3 0 1 (V (U o1nj)) (V (U oaa))
lemma o1nl : Aug 4 7 9 1 35 7 5 := Z 5 0 1 (V (U o1nh)) (V o1nk)
lemma o1nm : Aug 2 3 4 2 5 0 0 := Z 0 0 2 (V (U o1l)) (V (U ot))
lemma o1nn : Aug 3 4 5 2 1 3 5 := Z 5 2 0 (V (U o1nm)) (V o4f)
lemma o1no : Aug 3 5 7 2 1 11 3 := Z 3 0 2 (V ou9) (V o1nn)
lemma o1np : Aug 5 6 7 0 23 3 11 := Z 11 0 0 (V (U ot8)) (V (U ow6))
lemma o1nq : Aug 5 7 9 2 34 14 1 := Z 1 2 0 (V (U o1no)) (V o1np)
lemma o1nr : Aug 7 9 9 3 21 6 33 := Z 33 1 2 (V (U o1nl)) (V (U o1nq))
lemma o1ns : Aug 9 9 13 12 11 50 12 := Z 12 9 3 (V (U o1ng)) (V (U o1nr))
lemma o1nt : Aug 4 4 8 2 5 8 6 := Z 6 0 2 obz (U o5z)
lemma o1nu : Aug 4 4 8 2 3 8 7 := Z 7 0 2 obc o16x
lemma o1nv : Aug 4 4 8 2 6 15 2 := Z 2 0 2 (V otq) (V (U o5z))
lemma o1nw : Aug 4 8 8 4 30 4 4 := Z 4 2 2 (V (U o1nv)) (V (U o1nv))
lemma o1nx : Aug 4 5 8 0 11 20 2 := Z 2 0 0 (V (U o1mk)) (V (U onr))
lemma o1ny : Aug 4 5 8 5 6 9 2 := Z 2 2 3 (V o7e) (V orp)
lemma o1nz : Aug 5 8 8 5 29 4 6 := Z 6 0 5 (V (U o1nx)) (V (U o1ny))
lemma o1o0 : Aug 8 8 9 9 8 10 25 := Z 25 4 5 (V (U o1nw)) (V (U o1nz))
lemma o1o1 : Aug 4 4 8 2 5 12 4 := Z 4 0 2 (V osn) (V oc1)
lemma o1o2 : Aug 4 8 8 4 10 8 10 := Z 10 2 2 (V o1o1) (V o1o1)
lemma o1o3 : Aug 4 5 8 1 18 5 6 := Z 6 0 1 (V (U oqq)) ol3
lemma o1o4 : Aug 4 5 8 2 17 6 4 := Z 4 1 1 (V (U orn)) (V (U ohf))
lemma o1o5 : Aug 5 8 8 3 11 10 16 := Z 16 1 2 (V (U o1o3)) (V (U o1o4))
lemma o1o6 : Aug 8 8 9 7 18 26 7 := Z 7 4 3 (V (U o1o2)) (V (U o1o5))
lemma o1o7 : Aug 4 5 8 5 11 5 2 := Z 2 2 3 (V (U oky)) (V orp)
lemma o1o8 : Aug 4 8 9 7 26 3 3 := Z 3 2 5 (V (U o19q)) (V o1o7)
lemma o1o9 : Aug 4 5 8 0 5 12 10 := Z 10 0 0 (V o8i) (V o1b2)
lemma o1oa : Aug 3 5 5 1 8 3 5 := Y 3 0 1 (U o7y) (U osc)
lemma o1ob : Aug 5 5 5 0 1 9 15 := Z 15 0 0 (V (U o81)) (V (U ola))
lemma o1oc : Aug 5 5 8 1 4 20 8 := Z 8 1 0 (V (U o1oa)) (V o1ob)
lemma o1od : Aug 5 8 9 1 32 18 4 := Z 4 0 1 (V (U o1o9)) (V (U o1oc))
lemma o1oe : Aug 8 9 9 8 21 7 25 := Z 25 7 1 (V (U o1o8)) (V (U o1od))
lemma o1of : Aug 8 9 17 15 39 14 18 := Z 18 7 8 (V o1o6) o1oe
lemma o1og : Aug 4 4 8 0 4 14 7 := Z 7 0 0 ob8 ob8
lemma o1oh : Aug 4 4 5 0 7 8 4 := Z 4 0 0 (V (U ofr)) (V (U os1))
lemma o1oi : Aug 4 5 8 0 19 4 8 := Z 8 0 0 (V o1oh) (V (U ovp))
lemma o1oj : Aug 4 8 9 0 33 15 4 := Z 4 0 0 (V (U o1og)) (V o1oi)
lemma o1ok : Aug 4 4 5 3 2 6 3 := Z 3 2 1 (V (U oe)) (V (U obv))
lemma o1ol : Aug 4 5 8 5 10 9 0 := Z 0 2 3 (V (U o1ba)) (V (U o1ok))
lemma o1om : Aug 5 8 9 10 23 0 5 := Z 5 5 5 (V (U o1ol)) (V (U ob1))
lemma o1on : Aug 8 9 9 10 15 9 23 := Z 23 0 10 (V (U o1oj)) (V (U o1om))
lemma o1oo : Aug 8 9 17 19 23 48 0 := Z 0 9 10 (V o1o0) (V o1on)
lemma o1op : Aug 8 17 18 38 46 0 29 := Z 29 19 19 (V o1oo) (V o1oo)
lemma m2eq : M 2 4 4 1 2 1 3 1 4 0 0 := J 1 1 0 myo (N 1 4 2 0 o3e)
lemma m2er : M 6 4 4 2 1 4 7 1 0 0 0 := I 1 1 1 m1a9 m2eq
lemma m2es : M 3 4 2 1 3 0 2 1 0 0 4 := I 3 0 1 m6y (N 1 1 0 4 (V (U od)))
lemma m2et : M 3 2 2 0 0 2 2 1 0 0 6 := I 0 0 0 me (N 1 1 0 6 o3)
lemma m2eu : M 3 4 2 0 2 2 3 1 0 0 6 := J 2 0 0 m2et (N 1 0 2 6 (U (V (U o15))))
lemma m2ev : M 3 4 4 1 5 2 2 1 0 0 4 := K 2 1 0 m2es m2eu
lemma m2ew : M 6 4 4 2 4 3 7 1 0 0 4 := I 4 1 1 m2ev (N 1 3 0 4 obv)
lemma m2ex : M 6 4 8 4 5 7 5 1 0 0 0 := K 5 2 2 m2er m2ew
lemma m2ey : M 3 1 4 0 0 2 2 1 0 4 0 := Q (by decide)
lemma m2ez : M 1 3 4 0 6 0 0 1 0 5 0 := P (by decide)
lemma m2f0 : M 3 3 4 1 5 1 1 1 0 5 0 := I 5 0 1 m2ez (N 1 1 5 0 or)
lemma m2f1 : M 3 4 4 1 5 1 3 1 0 4 0 := J 1 0 1 m2ey m2f0
lemma m2f2 : M 6 4 4 2 4 2 8 1 0 4 0 := I 4 1 1 m2f1 (N 1 3 4 0 obv)
lemma m2f3 : M 6 4 8 3 8 8 7 1 0 4 0 := K 7 2 1 m2f2 (N 1 0 4 4 (U (V o1cc)))
lemma m2f4 : M 6 8 8 7 13 4 12 1 0 0 0 := J 4 4 3 m2ex m2f3
lemma m2f5 : M 3 2 4 0 2 0 3 1 6 0 0 := K 3 0 0 myr (N 1 6 0 2 (U (V o10)))
lemma m2f6 : M 3 4 4 0 6 0 6 1 6 0 0 := J 0 0 0 m2f5 (N 1 6 2 0 (U o78))
lemma m2f7 : M 2 2 2 0 0 2 0 1 9 0 0 := J 2 0 0 m21b m21c
lemma m2f8 : M 2 4 2 2 0 0 0 1 9 0 0 := J 0 0 2 m2f7 (N 1 9 2 0 o5w)
lemma m2f9 : M 2 4 4 2 4 1 0 1 9 0 0 := K 0 2 0 m2f8 (N 1 9 0 2 (V (U o2y)))
lemma m2fa : M 2 2 4 0 2 0 2 1 11 0 0 := K 2 0 0 m3g (N 1 11 0 2 (U o3))
lemma m2fb : M 2 4 4 0 6 0 4 1 11 0 0 := J 0 0 0 m2fa (N 1 11 2 0 (U o2a))
lemma m2fc : M 4 4 4 2 4 1 4 1 9 0 0 := I 4 2 0 m2f9 m2fb
lemma m2fd : M 7 4 4 2 4 1 10 1 6 0 0 := I 4 0 2 m2f6 m2fc
lemma m2fe : M 7 4 8 3 9 6 9 1 6 0 0 := K 9 2 1 m2fd (N 1 6 0 4 (U (V o16y)))
lemma m2ff : M 7 8 8 5 15 4 24 1 6 0 0 := J 4 3 2 m2fe (N 1 6 4 0 (U o1m8))
lemma m2fg : M 13 8 8 12 8 8 36 1 0 0 0 := I 8 7 5 m2f4 m2ff
lemma m2fh : M 1 4 2 0 2 0 1 1 0 0 8 := P (by decide)
lemma m2fi : M 3 4 2 0 2 1 5 1 0 0 8 := I 2 0 0 m2fh (N 1 1 0 8 (V o2y))
lemma m2fj : M 1 4 2 0 2 0 1 1 0 0 10 := P (by decide)
lemma m2fk : M 3 4 2 0 2 1 5 1 0 0 10 := I 2 0 0 m2fj (N 1 1 0 10 (V o2y))
lemma m2fl : M 3 4 4 0 4 2 5 1 0 0 8 := K 5 0 0 m2fi m2fk
lemma m2fm : M 6 4 4 2 2 4 9 1 0 0 8 := I 2 0 2 m2fl (N 1 3 0 8 om)
lemma m2fn : M 6 8 4 3 6 3 19 1 0 0 8 := J 3 2 1 m2fm (N 1 0 4 8 (U (V o143)))
lemma m2fo : M 1 4 2 0 2 0 1 1 0 0 12 := P (by decide)
lemma m2fp : M 3 4 2 0 2 1 5 1 0 0 12 := I 2 0 0 m2fo (N 1 1 0 12 (V o2y))
lemma m2fq : M 3 4 5 1 4 2 4 1 0 0 12 := K 4 0 1 m2fp m2cx
lemma m2fr : M 6 4 5 2 3 4 10 1 0 0 12 := I 3 1 1 m2fq (N 1 3 0 12 ofd)
lemma m2fs : M 6 8 5 3 10 3 19 1 0 0 12 := J 3 2 1 m2fr (N 1 0 4 12 (U (V o17d)))
lemma m2ft : M 6 8 9 6 16 6 16 1 0 0 8 := K 16 3 3 m2fn m2fs
lemma m2fu : M 13 8 9 12 10 16 36 1 0 0 8 := I 10 6 6 m2ft (N 1 6 0 8 o1md)
lemma m2fv : M 13 8 17 24 18 24 24 1 0 0 0 := K 24 12 12 m2fg m2fu
lemma m2fw : M 6 4 4 1 2 4 12 1 0 8 0 := I 2 1 0 mcu (N 1 2 8 0 o126)
lemma m2fx : M 6 4 8 2 6 7 11 1 0 8 0 := K 11 1 1 m2fw (N 1 0 8 4 (U (V ocz)))
lemma m2fy : M 3 2 2 0 0 0 4 1 0 12 0 := I 0 0 0 mcw (N 1 1 12 0 o8)
lemma m2fz : M 3 2 4 0 0 2 4 1 0 12 0 := K 4 0 0 m2fy (N 1 0 12 2 (U (V o1l)))
lemma m2g0 : M 1 3 2 0 1 0 0 1 0 14 0 := P (by decide)
lemma m2g1 : M 3 3 2 1 0 1 2 1 0 14 0 := I 0 0 1 m2g0 (N 1 1 14 0 (V oi))
lemma m2g2 : M 3 3 4 1 4 1 2 1 0 14 0 := K 2 1 0 m2g1 (N 1 0 14 2 (U (V (U o3r))))
lemma m2g3 : M 3 5 4 1 4 1 6 1 0 12 0 := J 1 0 1 m2fz m2g2
lemma m2g4 : M 6 5 4 2 3 3 13 1 0 12 0 := I 3 1 1 m2g3 (N 1 3 12 0 (V om3))
lemma m2g5 : M 6 5 8 3 9 6 12 1 0 12 0 := K 12 2 1 m2g4 (N 1 0 12 4 (U (V (U o13w))))
lemma m2g6 : M 6 9 8 5 15 4 23 1 0 8 0 := J 4 2 3 m2fx m2g5
lemma m2g7 : M 13 9 8 10 10 13 49 1 0 8 0 := I 10 5 5 m2g6 (N 1 6 8 0 (V o1mg))
lemma m2g8 : M 13 9 17 24 21 24 35 1 0 8 0 := K 35 10 14 m2g7 (N 1 0 8 8 (U (V o1mu)))
lemma m2g9 : M 13 17 17 48 39 0 59 1 0 0 0 := J 0 24 24 m2fv m2g8
lemma m2ga : M 3 2 2 0 0 2 2 1 0 0 19 := I 0 0 0 m136 (N 1 1 0 19 o3)
lemma m2gb : M 3 2 4 0 0 4 2 1 0 0 17 := K 2 0 0 mlv m2ga
lemma m2gc : M 3 4 4 0 4 4 3 1 0 0 17 := J 4 0 0 m2gb (N 1 0 2 17 (U o7c))
lemma m2gd : M 6 4 4 2 2 7 6 1 0 0 17 := I 2 0 2 m2gc (N 1 3 0 17 o3g)
lemma m2ge : M 6 8 4 4 4 5 14 1 0 0 17 := J 5 2 2 m2gd (N 1 0 4 17 (U (V ott)))
lemma m2gf : M 1 4 2 0 2 0 1 1 0 0 21 := P (by decide)
lemma m2gg : M 3 4 2 0 2 1 5 1 0 0 21 := I 2 0 0 m2gf (N 1 1 0 21 (V o2y))
lemma m2gh : M 1 4 3 0 3 0 1 1 0 0 23 := P (by decide)
lemma m2gi : M 3 4 3 1 2 1 4 1 0 0 23 := I 2 0 1 m2gh (N 1 1 0 23 (V o68))
lemma m2gj : M 3 4 5 1 4 2 4 1 0 0 21 := K 4 0 1 m2gg m2gi
lemma m2gk : M 6 4 5 2 3 9 6 1 0 0 21 := I 3 1 1 m2gj (N 1 3 0 21 om3)
lemma m2gl : M 6 8 5 4 6 7 14 1 0 0 21 := J 7 2 2 m2gk (N 1 0 4 21 (U (V oxf)))
lemma m2gm : M 6 8 9 8 10 12 10 1 0 0 17 := K 10 4 4 m2ge m2gl
lemma m2gn : M 13 8 9 18 0 18 30 1 0 0 17 := I 0 8 10 m2gm (N 1 6 0 17 o1mx)
lemma m2go : M 13 17 9 36 0 0 71 1 0 0 17 := J 0 18 18 m2gn (N 1 0 8 17 (U (V o1n8)))
lemma m2gp : M 2 4 1 1 0 0 1 1 0 0 26 := R (by decide)
lemma m2gq : M 2 4 2 1 2 0 1 1 0 0 26 := K 1 1 0 m2gp m1vx
lemma m2gr : M 1 2 2 0 0 0 0 1 0 0 28 := P (by decide)
lemma m2gs : M 2 2 2 0 0 0 2 1 0 0 28 := I 0 0 0 m2gr (N 1 1 0 28 o1)
lemma m2gt : M 2 4 2 0 4 0 2 1 0 0 28 := J 0 0 0 m2gs (N 1 0 2 28 (U (V o8)))
lemma m2gu : M 2 4 4 1 6 0 1 1 0 0 26 := K 1 1 0 m2gq m2gt
lemma m2gv : M 6 4 4 1 6 1 9 1 0 0 26 := I 6 1 0 m2gu (N 1 2 0 26 (U o4m))
lemma m2gw : M 6 8 4 2 12 0 20 1 0 0 26 := J 0 1 1 m2gv (N 1 0 4 26 (U (V obs)))
lemma m2gx : M 1 4 2 0 2 0 1 1 0 0 30 := P (by decide)
lemma m2gy : M 3 4 2 0 2 1 5 1 0 0 30 := I 2 0 0 m2gx (N 1 1 0 30 (V o2y))
lemma m2gz : M 1 4 3 0 3 0 1 1 0 0 32 := P (by decide)
lemma m2h0 : M 3 4 3 1 2 1 4 1 0 0 32 := I 2 0 1 m2gz (N 1 1 0 32 (V o68))
lemma m2h1 : M 3 4 5 1 4 2 4 1 0 0 30 := K 4 0 1 m2gy m2h0
lemma m2h2 : M 6 4 5 2 3 4 10 1 0 0 30 := I 3 1 1 m2h1 (N 1 3 0 30 ofd)
lemma m2h3 : M 6 8 5 3 10 3 19 1 0 0 30 := J 3 2 1 m2h2 (N 1 0 4 30 (U (V o17d)))
lemma m2h4 : M 6 8 9 5 22 3 17 1 0 0 26 := K 17 2 3 m2gw m2h3
lemma m2h5 : M 13 8 9 11 16 12 34 1 0 0 26 := I 16 5 6 m2h4 (N 1 6 0 26 o1na)
lemma m2h6 : M 13 17 9 23 28 0 84 1 0 0 26 := J 0 11 12 m2h5 (N 1 0 8 26 (U (V o1ns)))
lemma m2h7 : M 13 17 18 59 28 0 48 1 0 0 17 := K 48 36 23 m2go m2h6
lemma m2h8 : M 13 17 35 107 67 0 0 1 0 0 0 := K 0 48 59 m2g9 m2h7
lemma m2h9 : M 1 4 4 0 4 0 2 0 0 0 0 := P (by decide)
lemma m2ha : M 3 2 1 0 0 0 3 0 1 0 0 := R (by decide)
lemma m2hb : M 3 2 1 0 0 0 3 0 1 0 1 := R (by decide)
lemma m2hc : M 3 2 2 0 0 0 3 0 1 0 0 := K 3 0 0 m2ha m2hb
lemma m2hd : M 3 4 2 0 2 0 6 0 1 0 0 := J 0 0 0 m2hc (N 0 1 2 0 (U (V o10)))
lemma m2he : M 3 4 4 1 3 1 5 0 1 0 0 := K 5 0 1 m2hd (N 0 1 0 2 (V (U or)))
lemma m2hf : M 4 4 4 1 3 1 7 0 0 0 0 := I 3 0 1 m2h9 m2he
lemma m2hg : M 4 4 8 1 6 6 7 0 0 0 0 := K 7 1 0 m2hf (N 0 0 0 4 o191)
lemma m2hh : M 4 8 8 3 14 4 13 0 0 0 0 := J 4 1 2 m2hg (N 0 0 4 0 (U o1nt))
lemma m2hi : M 2 1 3 0 1 2 0 0 6 0 0 := Q (by decide)
lemma m2hj : M 2 2 1 0 0 0 2 0 6 1 1 := R (by decide)
lemma m2hk : M 2 2 2 0 0 1 2 0 6 1 1 := K 2 0 0 m2hj (N 0 6 1 2 (V (U o4)))
lemma m2hl : M 2 2 3 0 0 2 2 0 6 1 0 := K 2 0 0 (N 0 6 1 0 (V (U o4))) m2hk
lemma m2hm : M 2 3 3 0 1 2 2 0 6 0 0 := J 2 0 0 m2hi m2hl
lemma m2hn : M 4 3 3 0 1 2 6 0 4 0 0 := I 1 0 0 m1s4 m2hm
lemma m2ho : M 4 3 4 0 1 4 6 0 4 0 0 := K 6 0 0 m2hn (N 0 4 0 3 (U (V (U o47))))
lemma m2hp : M 4 4 4 0 1 4 9 0 4 0 0 := J 4 0 0 m2ho (N 0 4 3 0 (U ok))
lemma m2hq : M 4 4 8 0 7 5 9 0 4 0 0 := K 9 0 0 m2hp (N 0 4 0 4 (U obc))
lemma m2hr : M 4 8 8 2 15 3 16 0 4 0 0 := J 3 0 2 m2hq (N 0 4 4 0 (U o1nu))
lemma m2hs : M 8 8 8 5 12 7 29 0 0 0 0 := I 12 3 2 m2hh m2hr
lemma m2ht : M 8 8 17 14 22 15 20 0 0 0 0 := K 20 5 9 m2hs (N 0 0 0 8 (U o1o0))
lemma m2hu : M 8 17 17 29 61 0 38 0 0 0 0 := J 0 14 15 m2ht (N 0 0 8 0 o1of)
lemma m2hv : M 8 17 35 67 107 0 0 0 0 0 0 := K 0 29 38 m2hu (N 0 0 0 17 o1op)
lemma leaf64 : Aug 17 21 35 176 0 0 0 := (U (combine (by decide) m2h8 m2hv))
lemma o1oq : Aug 4 4 6 2 3 12 2 := Z 2 0 2 (V (U odf)) (V (U ok1))
lemma o1or : Aug 4 4 6 1 2 13 4 := Z 4 1 0 (V (U o6g)) (V ocy)
lemma o1os : Aug 4 6 7 1 8 5 13 := Z 13 0 1 (V (U ow5)) (V o1or)
lemma o1ot : Aug 5 6 7 1 6 11 14 := Z 14 1 0 (V (U ouj)) (V oon)
lemma o1ou : Aug 6 7 9 2 22 23 5 := Z 5 1 1 (V (U o1bv)) (V (U o1ot))
lemma o1ov : Aug 4 4 6 0 3 15 4 := Z 4 0 0 (V (U obm)) (V (U ofs))
lemma o1ow : Aug 4 6 8 0 6 8 15 := Z 15 0 0 (V o1ov) (V o1ov)
lemma o1ox : Aug 4 5 6 0 16 4 6 := Z 6 0 0 (V (U op5)) (V (U op5))
lemma o1oy : Aug 5 6 8 1 5 13 15 := Z 15 0 1 (V (U o1ox)) (V (U o13n))
lemma o1oz : Aug 6 8 9 1 21 30 5 := Z 5 0 1 (V (U o1ow)) (V (U o1oy))
lemma o1p0 : Aug 4 4 6 3 6 9 0 := Z 0 1 2 (V (U o4s)) (V (U od8))
lemma o1p1 : Aug 4 6 8 7 13 2 2 := Z 2 3 4 (V (U o1p0)) (V onl)
lemma o1p2 : Aug 4 5 6 7 3 1 2 := Z 2 3 4 (V (U o6k)) (V (U oz9))
lemma o1p3 : Aug 5 6 8 9 11 4 1 := Z 1 2 7 (V (U ovm)) (V (U o1p2))
lemma o1p4 : Aug 6 8 9 16 6 3 4 := Z 4 7 9 (V (U o1p1)) (V (U o1p3))
lemma o1p5 : Aug 8 9 12 17 33 9 5 := Z 5 1 16 (V (U o1oz)) (V (U o1p4))
lemma o1p6 : Aug 4 5 6 1 9 7 6 := Z 6 0 1 (V (U ol2)) (V orn)
lemma o1p7 : Aug 4 6 8 2 26 8 1 := Z 1 1 1 (V (U o1or)) (V (U o1or))
lemma o1p8 : Aug 5 6 8 3 25 8 2 := Z 2 1 2 (V (U ozg)) (V (U oa6))
lemma o1p9 : Aug 6 8 9 5 16 3 23 := Z 23 2 3 (V (U o1p7)) (V (U o1p8))
lemma o1pa : Aug 4 6 9 2 26 10 2 := Z 2 1 1 (V (U ocz)) (V o13w)
lemma o1pb : Aug 4 5 6 0 4 10 9 := Z 9 0 0 (V (U o13y)) (V o5f)
lemma o1pc : Aug 2 5 6 0 18 0 4 := Z 4 0 0 (V odw) (V odw)
lemma o1pd : Aug 3 5 6 1 17 3 2 := Z 2 0 1 (V (U ovs)) (V o8d)
lemma o1pe : Aug 5 5 6 1 3 17 6 := Y 17 0 1 (U o1pc) (U o1pd)
lemma o1pf : Aug 5 6 9 1 27 15 3 := Z 3 0 1 (V (U o1pb)) (V (U o1pe))
lemma o1pg : Aug 6 9 9 3 25 5 25 := Z 25 2 1 (V (U o1pa)) (V (U o1pf))
lemma o1ph : Aug 4 4 6 3 5 7 2 := Z 2 1 2 (V (U ocg)) (V orf)
lemma o1pi : Aug 4 5 6 3 8 5 4 := Z 4 0 3 (V (U oqq)) (V (U ocl))
lemma o1pj : Aug 4 6 9 6 15 6 2 := Z 2 3 3 (V (U o1ph)) (V o1pi)
lemma o1pk : Aug 3 4 5 0 5 0 9 := Z 9 0 0 (V (U obl)) (V ob4)
lemma o1pl : Aug 3 4 5 3 2 6 0 := Y 6 1 2 (U odx) (U o8a)
lemma o1pm : Aug 4 5 6 3 6 9 2 := Z 2 0 3 (V (U o1pk)) (V (U o1pl))
lemma o1pn : Aug 2 5 5 1 10 2 2 := Z 2 0 1 (V o6s) (V odx)
lemma o1po : Aug 4 5 5 2 9 4 4 := Z 4 0 2 (V (U o184)) (V (U okr))
lemma o1pp : Aug 5 5 6 3 6 6 8 := Z 8 1 2 (V (U o1pn)) (V (U o1po))
lemma o1pq : Aug 5 6 9 6 15 10 3 := Z 3 3 3 (V (U o1pm)) (V o1pp)
lemma o1pr : Aug 6 9 9 12 16 5 9 := Z 9 6 6 (V (U o1pj)) (V (U o1pq))
lemma o1ps : Aug 9 9 12 15 10 34 13 := Z 13 3 12 (V (U o1pg)) (V (U o1pr))
lemma o1pt : Aug 4 4 6 0 4 14 4 := Z 4 0 0 (V (U odf)) (V (U odf))
lemma o1pu : Aug 4 6 8 1 23 10 3 := Z 3 0 1 (V (U o1pt)) (V (U oo4))
lemma o1pv : Aug 4 4 6 2 5 10 2 := Z 2 0 2 (V (U ofs)) (V (U om))
lemma o1pw : Aug 6 8 8 3 18 6 21 := Z 21 1 2 (V (U o1pu)) (V (U o1fr))
lemma o1px : Aug 4 6 8 4 17 6 3 := Z 3 2 2 (V (U o10p)) (V (U o1pv))
lemma o1py : Aug 6 8 8 7 14 6 14 := Z 14 3 4 (V (U o145)) (V (U o1px))
lemma o1pz : Aug 8 8 12 10 12 35 11 := Z 11 3 7 (V (U o1pw)) (V (U o1py))
lemma o1q0 : Aug 4 4 6 0 8 10 4 := Z 4 0 0 (V (U os1)) (V (U os1))
lemma o1q1 : Aug 4 6 8 1 11 10 9 := Z 9 0 1 (V o1q0) (V oo4)
lemma o1q2 : Aug 4 5 6 1 10 5 7 := Z 7 0 1 (V (U o17c)) (V (U ojt))
lemma o1q3 : Aug 5 6 8 2 10 14 9 := Z 9 1 1 (V (U o1q2)) (V (U o1q2))
lemma o1q4 : Aug 6 8 9 3 24 18 9 := Z 9 1 2 (V (U o1q1)) (V (U o1q3))
lemma o1q5 : Aug 4 4 6 0 1 14 6 := Z 6 0 0 (V (U oa0)) (V obc)
lemma o1q6 : Aug 4 6 8 1 3 10 13 := Z 13 0 1 (V o1q5) (V o1or)
lemma o1q7 : Aug 5 6 8 2 2 14 14 := Z 14 1 1 (V (U o13n)) (V (U o13n))
lemma o1q8 : Aug 6 8 9 3 24 27 1 := Z 1 1 2 (V (U o1q6)) (V (U o1q7))
lemma o1q9 : Aug 8 9 12 6 45 10 21 := Z 21 3 3 (V (U o1q4)) (V (U o1q8))
lemma o1qa : Aug 4 6 8 2 8 8 10 := Z 10 1 1 (V o18s) (V o18s)
lemma o1qb : Aug 4 5 6 1 16 5 3 := Z 3 0 1 (V (U o1nj)) (V (U o42))
lemma o1qc : Aug 5 6 8 3 7 7 14 := Z 14 1 2 (V (U o1qb)) (V (U op6))
lemma o1qd : Aug 6 8 9 5 15 24 5 := Z 5 2 3 (V (U o1qa)) (V (U o1qc))
lemma o1qe : Aug 4 4 6 4 3 6 2 := Z 2 0 4 (V (U oa8)) oic
lemma o1qf : Aug 4 6 8 7 11 2 3 := Z 3 3 4 (V (U o4x)) (V o1qe)
lemma o1qg : Aug 4 5 6 5 7 3 2 := Z 2 2 3 (V (U ok2)) (V (U ocl))
lemma o1qh : Aug 5 6 8 6 12 5 6 := Z 6 1 5 (V (U or5)) (V (U o1qg))
lemma o1qi : Aug 6 8 9 13 7 9 5 := Z 5 7 6 (V (U o1qf)) (V (U o1qh))
lemma o1qj : Aug 8 9 12 18 33 10 2 := Z 2 5 13 (V (U o1qd)) (V (U o1qi))
lemma o1qk : Aug 9 12 16 24 20 23 27 := Z 27 6 18 (V (U o1q9)) (V (U o1qj))
lemma o1ql : Aug 6 8 8 4 16 6 20 := Z 20 2 2 (V (U o1fr)) (V (U o1fr))
lemma o1qm : Aug 6 8 8 8 12 6 13 := Z 13 4 4 (V (U o1px)) (V (U o1px))
lemma o1qn : Aug 8 8 12 12 12 33 8 := Z 8 4 8 (V (U o1ql)) (V (U o1qm))
lemma o1qo : Aug 4 6 8 3 13 6 7 := Z 7 1 2 (V oto) (V o144)
lemma o1qp : Aug 5 6 8 3 13 10 8 := Z 8 1 2 (V (U o1q2)) (V (U oxf))
lemma o1qq : Aug 6 8 9 6 16 15 10 := Z 10 3 3 (V (U o1qo)) (V (U o1qp))
lemma o1qr : Aug 4 6 8 3 5 6 11 := Z 11 1 2 (V o1or) (V o1oq)
lemma o1qs : Aug 5 6 8 3 5 10 13 := Z 13 1 2 (V (U o13n)) (V (U om4))
lemma o1qt : Aug 6 8 9 6 16 24 2 := Z 2 3 3 (V (U o1qr)) (V (U o1qs))
lemma o1qu : Aug 8 9 12 12 39 12 10 := Z 10 6 6 (V (U o1qq)) (V (U o1qt))
lemma o1qv : Aug 8 12 17 24 72 18 0 := Z 0 12 12 (V (U o1qn)) (V o1qu)
lemma o1qw : Aug 5 6 8 3 19 13 2 := Z 2 1 2 (V (U ozg)) (V (U oab))
lemma o1qx : Aug 6 8 9 6 19 6 16 := Z 16 3 3 (V (U o1ix)) (V (U o1qw))
lemma o1qy : Aug 8 9 12 12 12 32 13 := Z 13 6 6 (V (U o1qx)) (V (U o1qx))
lemma o1qz : Aug 2 5 6 0 16 2 3 := Z 3 0 0 (V o58) (V o58)
lemma o1r0 : Aug 3 5 6 1 15 3 3 := Z 3 0 1 (V (U o7y)) (V okc)
lemma o1r1 : Aug 5 5 6 1 5 15 6 := Y 15 0 1 (U o1qz) (U o1r0)
lemma o1r2 : Aug 5 6 9 2 24 13 4 := Z 4 1 1 (V (U o17d)) (V (U o1r1))
lemma o1r3 : Aug 6 9 9 6 20 6 20 := Z 20 4 2 (V (U o1nc)) (V (U o1r2))
lemma o1r4 : Aug 9 9 12 12 12 40 14 := Z 14 6 6 (V (U o1r3)) (V (U o1r3))
lemma o1r5 : Aug 9 12 17 24 72 27 0 := Z 0 12 12 (V (U o1qy)) (V (U o1r4))
lemma o1r6 : Aug 12 17 17 48 45 0 48 := Z 48 24 24 (V (U o1qv)) (V (U o1r5))
lemma o1r7 : Aug 2 4 6 1 11 1 2 := Z 2 0 1 (V (U o4k)) o4v
lemma o1r8 : Aug 2 6 8 1 25 4 1 := Z 1 0 1 (V o125) (V o1r7)
lemma o1r9 : Aug 2 6 9 1 27 5 1 := Z 1 0 1 (V o125) (V opr)
lemma o1ra : Aug 2 6 9 2 18 4 2 := Z 2 1 1 (V osy) (V omh)
lemma o1rb : Aug 2 9 12 3 45 3 3 := Z 3 1 2 (V o1r9) (V o1ra)
lemma o1rc : Aug 2 4 6 0 12 3 2 := Z 2 0 0 (V o3f) (V oh8)
lemma o1rd : Aug 2 4 6 1 9 2 2 := Y 2 0 1 (U o34) (U omf)
lemma o1re : Aug 2 6 8 1 21 4 2 := Z 2 0 1 (V o1rc) (V o1rd)
lemma o1rf : Aug 2 8 12 2 46 3 3 := Z 3 1 1 (V o1re) (V o1r8)
lemma o1rg : Aug 1 2 5 0 3 4 0 := matrix_leaf (by decide)
lemma o1rh : Aug 2 3 5 1 6 2 1 := Y 2 0 1 (U o1rg) ofb
lemma o1ri : Aug 2 5 6 1 14 2 2 := Z 2 0 1 (V o58) (V o1rh)
lemma o1rj : Aug 2 6 9 2 23 4 1 := Z 1 1 1 (V o1rd) (V o1ri)
lemma o1rk : Aug 2 9 12 3 50 2 3 := Z 3 1 2 (V o1r9) (V o1rj)
lemma o1rl : Aug 2 12 17 5 96 6 0 := Z 0 2 3 (V o1rf) (V o1rk)
lemma m2hw : M 1 2 2 0 0 0 0 1 0 0 0 := P (by decide)
lemma m2hx : M 3 2 2 0 0 0 2 1 0 0 0 := I 0 0 0 m2hw m14
lemma m2hy : M 3 2 2 1 0 1 1 1 0 0 2 := I 0 0 1 m6e (N 1 1 0 2 o6)
lemma m2hz : M 3 2 4 1 0 1 1 1 0 0 0 := K 1 0 1 m2hx m2hy
lemma m2i0 : M 1 2 4 0 4 0 0 1 0 2 0 := P (by decide)
lemma m2i1 : M 3 2 4 0 4 2 1 1 0 2 0 := I 4 0 0 m2i0 (N 1 1 2 0 (U o2y))
lemma m2i2 : M 3 4 4 1 4 1 2 1 0 0 0 := J 1 1 0 m2hz m2i1
lemma m2i3 : M 3 2 2 0 0 2 2 1 0 0 4 := I 0 0 0 mb (N 1 1 0 4 o3)
lemma m2i4 : M 3 4 2 0 2 2 3 1 0 0 4 := J 2 0 0 m2i3 (N 1 0 2 4 (U (V (U o15))))
lemma m2i5 : M 3 4 6 1 6 3 2 1 0 0 0 := K 2 1 0 m2i2 m2i4
lemma m2i6 : M 2 2 4 0 0 2 2 1 3 0 0 := K 2 0 0 m18 (N 1 3 0 2 o3)
lemma m2i7 : M 2 4 4 0 4 2 3 1 3 0 0 := J 2 0 0 m2i6 (N 1 3 2 0 (U o2y))
lemma m2i8 : M 4 4 4 0 4 3 7 1 3 0 0 := I 4 0 0 m2i7 m14v
lemma m2i9 : M 4 4 6 1 6 4 6 1 3 0 0 := K 6 0 1 m2i8 (N 1 3 0 4 (U (V (U o4v))))
lemma m2ia : M 7 4 6 2 5 7 8 1 0 0 0 := I 5 1 1 m2i5 m2i9
lemma m2ib : M 3 2 4 0 4 2 1 1 0 4 0 := I 4 0 0 m7p (N 1 1 4 0 (U o2y))
lemma m2ic : M 3 2 6 0 6 4 1 1 0 4 0 := K 1 0 0 m2ib (N 1 0 4 4 (U (V (U o15))))
lemma m2id : M 3 2 6 0 8 4 0 1 0 6 0 := K 0 0 0 m2be (N 1 0 6 3 (U (V ocw)))
lemma m2ie : M 3 4 6 0 14 4 1 1 0 4 0 := J 4 0 0 m2ic m2id
lemma m2if : M 7 4 6 2 12 7 3 1 0 4 0 := I 12 0 2 m2ie (N 1 3 4 0 (U o1oq))
lemma m2ig : M 7 8 6 4 17 5 11 1 0 0 0 := J 5 2 2 m2ia m2if
lemma m2ih : M 1 4 3 0 6 0 0 1 0 0 6 := P (by decide)
lemma m2ii : M 3 4 3 1 5 1 1 1 0 0 6 := I 5 0 1 m2ih (N 1 1 0 6 (V or))
lemma m2ij : M 1 2 3 0 0 0 0 1 0 0 9 := P (by decide)
lemma m2ik : M 3 2 3 0 0 3 2 1 0 0 9 := I 0 0 0 m2ij (N 1 1 0 9 o10)
lemma m2il : M 3 4 3 0 4 3 2 1 0 0 9 := J 3 0 0 m2ik (N 1 0 2 9 (U (V o3r)))
lemma m2im : M 3 4 6 1 9 4 1 1 0 0 6 := K 1 1 0 m2ii m2il
lemma m2in : M 7 4 6 2 8 7 7 1 0 0 6 := I 8 1 1 m2im (N 1 3 0 6 (U oo4))
lemma m2io : M 7 8 6 3 21 6 12 1 0 0 6 := J 6 2 1 m2in (N 1 0 4 6 (U (V o1os)))
lemma m2ip : M 7 8 12 7 38 11 8 1 0 0 0 := K 8 4 3 m2ig m2io
lemma m2iq : M 1 4 2 0 2 0 2 1 7 0 0 := P (by decide)
lemma m2ir : M 3 1 2 0 0 3 0 1 8 0 0 := Q (by decide)
lemma m2is : M 3 1 2 0 0 3 0 1 8 1 0 := Q (by decide)
lemma m2it : M 3 2 2 0 0 3 0 1 8 0 0 := J 3 0 0 m2ir m2is
lemma m2iu : M 3 4 2 1 1 2 0 1 8 0 0 := J 2 0 1 m2it (N 1 8 2 0 (U (V (U oi))))
lemma m2iv : M 4 4 2 1 1 2 2 1 7 0 0 := I 1 0 1 m2iq m2iu
lemma m2iw : M 4 4 6 1 11 5 2 1 7 0 0 := K 2 1 0 m2iv (N 1 7 0 2 (U (V o126)))
lemma m2ix : M 4 8 6 2 21 4 6 1 7 0 0 := J 4 1 1 m2iw (N 1 7 4 0 (U o143))
lemma m2iy : M 2 2 4 1 0 1 1 1 11 0 0 := K 1 0 1 m3g (N 1 11 0 2 o6)
lemma m2iz : M 2 4 4 1 4 1 2 1 11 0 0 := J 1 1 0 m2iy (N 1 11 2 0 (U o2y))
lemma m2j0 : M 2 4 6 1 9 1 2 1 11 0 0 := K 2 1 0 m2iz (N 1 11 0 4 (V (U o4k)))
lemma m2j1 : M 2 1 2 0 1 0 0 1 13 1 1 := Q (by decide)
lemma m2j2 : M 2 2 2 0 1 0 2 1 13 0 1 := J 0 0 0 (N 1 13 0 1 (U o1)) m2j1
lemma m2j3 : M 2 2 3 0 1 0 2 1 13 0 0 := K 2 0 0 m3j m2j2
lemma m2j4 : M 2 4 3 0 4 0 4 1 13 0 0 := J 0 0 0 m2j3 (N 1 13 2 0 (U o10))
lemma m2j5 : M 2 4 6 0 10 0 4 1 13 0 0 := K 4 0 0 m2j4 (N 1 13 0 3 (V o48))
lemma m2j6 : M 4 4 6 1 9 1 6 1 11 0 0 := I 9 1 0 m2j0 m2j5
lemma m2j7 : M 4 8 6 1 22 1 12 1 11 0 0 := J 1 1 0 m2j6 (N 1 11 4 0 (U oe6))
lemma m2j8 : M 8 8 6 3 20 5 18 1 7 0 0 := I 20 2 1 m2ix m2j7
lemma m2j9 : M 8 8 12 10 35 10 11 1 7 0 0 := K 11 3 7 m2j8 (N 1 7 0 6 (U (V (U o1iy))))
lemma m2ja : M 15 8 12 17 28 21 19 1 0 0 0 := I 28 7 10 m2ip m2j9
lemma m2jb : M 3 4 6 1 9 2 3 1 0 8 0 := K 3 0 1 m2ci (N 1 0 8 3 (V (U o5t)))
lemma m2jc : M 7 4 6 1 9 4 11 1 0 8 0 := I 9 1 0 m2jb (N 1 3 8 0 (U ozy))
lemma m2jd : M 3 2 4 0 4 0 2 1 0 12 0 := I 4 0 0 m1r4 (N 1 1 12 0 (U o2a))
lemma m2je : M 1 3 4 0 6 0 0 1 0 14 0 := P (by decide)
lemma m2jf : M 3 3 4 0 6 0 3 1 0 14 0 := I 6 0 0 m2je (N 1 1 14 0 ox)
lemma m2jg : M 3 5 4 0 10 0 5 1 0 12 0 := J 0 0 0 m2jd m2jf
lemma m2jh : M 3 5 6 0 15 1 5 1 0 12 0 := K 5 0 0 m2jg (N 1 0 12 4 (V (U oke)))
lemma m2ji : M 7 5 6 1 14 4 11 1 0 12 0 := I 14 0 1 m2jh (N 1 3 12 0 o13w)
lemma m2jj : M 7 9 6 2 23 3 22 1 0 8 0 := J 3 1 1 m2jc m2ji
lemma m2jk : M 7 9 12 4 46 8 20 1 0 8 0 := K 20 2 2 m2jj (N 1 0 8 6 (V (U o1ou)))
lemma m2jl : M 15 9 12 21 29 17 25 1 0 8 0 := I 29 4 17 m2jk (N 1 7 8 0 o1p5)
lemma m2jm : M 15 17 12 38 57 0 44 1 0 0 0 := J 0 17 21 m2ja m2jl
lemma m2jn : M 2 1 2 0 0 2 0 1 15 0 0 := Q (by decide)
lemma m2jo : M 2 1 2 0 0 2 0 1 15 1 0 := Q (by decide)
lemma m2jp : M 2 2 2 0 0 2 0 1 15 0 0 := J 2 0 0 m2jn m2jo
lemma m2jq : M 2 4 2 1 1 1 0 1 15 0 0 := J 1 0 1 m2jp (N 1 15 2 0 (V (U o6)))
lemma m2jr : M 2 4 2 0 2 0 4 1 17 0 0 := J 0 0 0 m167 (N 1 17 2 0 (U o3))
lemma m2js : M 4 4 2 1 1 1 4 1 15 0 0 := I 1 1 0 m2jq m2jr
lemma m2jt : M 4 4 6 1 7 6 4 1 15 0 0 := K 4 1 0 m2js (N 1 15 0 2 (U (V o1i1)))
lemma m2ju : M 4 8 6 2 16 5 8 1 15 0 0 := J 5 1 1 m2jt (N 1 15 4 0 (U o1cc))
lemma m2jv : M 2 2 1 0 1 0 0 1 19 0 0 := R (by decide)
lemma m2jw : M 1 2 2 0 1 1 0 1 19 0 1 := P (by decide)
lemma m2jx : M 2 2 2 0 1 2 0 1 19 0 1 := I 1 0 0 m2jw m12p
lemma m2jy : M 2 2 3 0 2 2 0 1 19 0 0 := K 0 0 0 m2jv m2jx
lemma m2jz : M 2 4 3 1 3 1 1 1 19 0 0 := J 1 0 1 m2jy (N 1 19 2 0 o1g)
lemma m2k0 : M 1 2 3 0 2 1 0 1 21 0 0 := P (by decide)
lemma m2k1 : M 2 2 1 0 1 0 0 1 22 0 0 := R (by decide)
lemma m2k2 : M 1 2 2 0 1 1 0 1 22 0 1 := P (by decide)
lemma m2k3 : M 1 2 2 0 1 1 0 1 23 0 1 := P (by decide)
lemma m2k4 : M 2 2 2 0 1 2 0 1 22 0 1 := I 1 0 0 m2k2 m2k3
lemma m2k5 : M 2 2 3 0 2 2 0 1 22 0 0 := K 0 0 0 m2k1 m2k4
lemma m2k6 : M 3 2 3 0 2 3 0 1 21 0 0 := I 2 0 0 m2k0 m2k5
lemma m2k7 : M 3 4 3 0 4 3 2 1 21 0 0 := J 3 0 0 m2k6 (N 1 21 2 0 (U o1b))
lemma m2k8 : M 5 4 3 1 3 4 3 1 19 0 0 := I 3 1 0 m2jz m2k7
lemma m2k9 : M 5 4 6 2 8 8 2 1 19 0 0 := K 2 1 1 m2k8 (N 1 19 0 3 (U (V (U o42))))
lemma m2ka : M 5 8 6 3 15 7 8 1 19 0 0 := J 7 2 1 m2k9 (N 1 19 4 0 (U o1p6))
lemma m2kb : M 9 8 6 5 13 12 16 1 15 0 0 := I 13 2 3 m2ju m2ka
lemma m2kc : M 9 8 12 10 36 15 11 1 15 0 0 := K 11 5 5 m2kb (N 1 15 0 6 (U (V (U o1p9))))
lemma m2kd : M 9 17 12 25 70 0 24 1 15 0 0 := J 0 10 15 m2kc (N 1 15 8 0 (U o1ps))
lemma m2ke : M 2 1 2 0 0 2 0 1 24 0 0 := Q (by decide)
lemma m2kf : M 2 1 2 0 0 2 0 1 24 1 0 := Q (by decide)
lemma m2kg : M 2 2 2 0 0 2 0 1 24 0 0 := J 2 0 0 m2ke m2kf
lemma m2kh : M 2 4 2 1 1 1 0 1 24 0 0 := J 1 0 1 m2kg (N 1 24 2 0 (V (U o6)))
lemma m2ki : M 2 2 1 0 0 0 2 1 26 0 0 := R (by decide)
lemma m2kj : M 2 2 1 0 0 0 2 1 26 0 1 := R (by decide)
lemma m2kk : M 2 2 2 0 0 0 2 1 26 0 0 := K 2 0 0 m2ki m2kj
lemma m2kl : M 2 4 2 0 2 0 4 1 26 0 0 := J 0 0 0 m2kk (N 1 26 2 0 (U o3))
lemma m2km : M 4 4 2 1 1 1 4 1 24 0 0 := I 1 1 0 m2kh m2kl
lemma m2kn : M 4 4 6 1 7 6 4 1 24 0 0 := K 4 1 0 m2km (N 1 24 0 2 (U (V o1i1)))
lemma m2ko : M 4 8 6 2 16 5 8 1 24 0 0 := J 5 1 1 m2kn (N 1 24 4 0 (U o1cc))
lemma m2kp : M 2 2 1 0 1 0 0 1 28 0 0 := R (by decide)
lemma m2kq : M 1 2 2 0 1 1 0 1 28 0 1 := P (by decide)
lemma m2kr : M 1 2 2 0 1 1 0 1 29 0 1 := P (by decide)
lemma m2ks : M 2 2 2 0 1 2 0 1 28 0 1 := I 1 0 0 m2kq m2kr
lemma m2kt : M 2 2 3 0 2 2 0 1 28 0 0 := K 0 0 0 m2kp m2ks
lemma m2ku : M 2 4 3 1 3 1 1 1 28 0 0 := J 1 0 1 m2kt (N 1 28 2 0 o1g)
lemma m2kv : M 1 2 3 0 2 1 0 1 30 0 0 := P (by decide)
lemma m2kw : M 2 2 1 0 1 0 0 1 31 0 0 := R (by decide)
lemma m2kx : M 1 2 2 0 1 1 0 1 31 0 1 := P (by decide)
lemma m2ky : M 1 2 2 0 1 1 0 1 32 0 1 := P (by decide)
lemma m2kz : M 2 2 2 0 1 2 0 1 31 0 1 := I 1 0 0 m2kx m2ky
lemma m2l0 : M 2 2 3 0 2 2 0 1 31 0 0 := K 0 0 0 m2kw m2kz
lemma m2l1 : M 3 2 3 0 2 3 0 1 30 0 0 := I 2 0 0 m2kv m2l0
lemma m2l2 : M 3 4 3 0 4 3 2 1 30 0 0 := J 3 0 0 m2l1 (N 1 30 2 0 (U o1b))
lemma m2l3 : M 5 4 3 1 3 4 3 1 28 0 0 := I 3 1 0 m2ku m2l2
lemma m2l4 : M 5 4 6 2 8 8 2 1 28 0 0 := K 2 1 1 m2l3 (N 1 28 0 3 (U (V (U o42))))
lemma m2l5 : M 5 8 6 3 15 7 8 1 28 0 0 := J 7 2 1 m2l4 (N 1 28 4 0 (U o1p6))
lemma m2l6 : M 9 8 6 5 13 12 16 1 24 0 0 := I 13 2 3 m2ko m2l5
lemma m2l7 : M 9 8 12 10 36 15 11 1 24 0 0 := K 11 5 5 m2l6 (N 1 24 0 6 (U (V (U o1p9))))
lemma m2l8 : M 9 17 12 25 70 0 24 1 24 0 0 := J 0 10 15 m2l7 (N 1 24 8 0 (U o1ps))
lemma m2l9 : M 18 17 12 50 45 0 48 1 15 0 0 := I 45 25 25 m2kd m2l8
lemma m2la : M 33 17 12 88 7 0 92 1 0 0 0 := I 7 38 50 m2jm m2l9
lemma m2lb : M 2 4 2 1 3 0 0 1 0 0 12 := I 3 0 1 m258 (N 1 1 0 12 (V oc))
lemma m2lc : M 4 4 2 1 3 1 2 1 0 0 12 := I 3 1 0 m2lb (N 1 2 0 12 (V (U o2y)))
lemma m2ld : M 2 4 2 0 4 1 0 1 0 0 14 := I 4 0 0 m1dp (N 1 1 0 14 (V o2x))
lemma m2le : M 1 4 2 0 4 0 0 1 0 0 16 := P (by decide)
lemma m2lf : M 2 4 2 0 4 1 0 1 0 0 16 := I 4 0 0 m2le (N 1 1 0 16 (V o2x))
lemma m2lg : M 2 4 4 0 8 2 0 1 0 0 14 := K 0 0 0 m2ld m2lf
lemma m2lh : M 4 4 4 0 8 3 3 1 0 0 14 := I 8 0 0 m2lg (N 1 2 0 14 o4l)
lemma m2li : M 4 4 6 1 11 4 2 1 0 0 12 := K 2 1 0 m2lc m2lh
lemma m2lj : M 4 8 6 2 22 3 6 1 0 0 12 := J 3 1 1 m2li (N 1 0 4 12 (U o18s))
lemma m2lk : M 8 8 6 3 21 6 16 1 0 0 12 := I 21 2 1 m2lj (N 1 4 0 12 (V o1pu))
lemma m2ll : M 2 4 3 0 4 1 2 1 0 0 18 := K 2 0 0 m29u m29y
lemma m2lm : M 4 4 3 1 3 3 3 1 0 0 18 := I 3 0 1 m2ll (N 1 2 0 18 (V oj))
lemma m2ln : M 2 4 3 1 4 0 1 1 0 0 21 := K 1 0 1 mm2 mm8
lemma m2lo : M 4 4 3 1 4 2 3 1 0 0 21 := I 4 1 0 m2ln (N 1 2 0 21 (V o3f))
lemma m2lp : M 4 4 6 2 7 5 2 1 0 0 18 := K 2 1 1 m2lm m2lo
lemma m2lq : M 4 8 6 4 17 3 4 1 0 0 18 := J 3 2 2 m2lp (N 1 0 4 18 (U o1pv))
lemma m2lr : M 8 8 6 7 14 6 12 1 0 0 18 := I 14 4 3 m2lq (N 1 4 0 18 (V o145))
lemma m2ls : M 8 8 12 10 35 12 9 1 0 0 12 := K 9 3 7 m2lk m2lr
lemma m2lt : M 16 8 12 20 25 24 20 1 0 0 12 := I 25 10 10 m2ls (N 1 8 0 12 (U o1pz))
lemma m2lu : M 16 17 12 44 52 0 43 1 0 0 12 := J 0 20 24 m2lt (N 1 0 8 12 (U (V o1qk)))
lemma m2lv : M 33 17 12 92 4 0 88 1 0 0 12 := I 4 44 48 m2lu (N 1 16 0 12 (U (V (U o1r6))))
lemma m2lw : M 33 17 24 180 11 0 0 1 0 0 0 := K 0 88 92 m2la m2lv
lemma m2lx : M 2 4 6 1 4 3 2 0 0 0 0 := K 2 0 1 mjx (N 0 0 0 2 (V o4s))
lemma m2ly : M 2 8 6 2 14 2 3 0 0 0 0 := J 2 1 1 m2lx (N 0 0 4 0 otf)
lemma m2lz : M 2 8 12 3 39 3 2 0 0 0 0 := K 2 2 1 m2ly (N 0 0 0 6 (V o1r8))
lemma m2m0 : M 2 17 12 6 84 0 5 0 0 0 0 := J 0 3 3 m2lz (N 0 0 8 0 o1rb)
lemma m2m1 : M 2 17 24 11 180 0 0 0 0 0 0 := K 0 6 5 m2m0 (N 0 0 0 12 (V o1rl))
lemma leaf66 : Aug 17 24 35 193 0 0 0 := (V (U (combine (by decide) m2lw m2m1)))
lemma o1rm : Aug 4 5 6 1 13 5 5 := Z 5 0 1 (V (U op5)) (V (U okq))
lemma o1rn : Aug 5 6 7 2 8 9 12 := Z 12 1 1 (V (U ol6)) (V (U o1rm))
lemma o1ro : Aug 5 6 7 2 7 11 11 := Z 11 0 2 (V (U opu)) (V (U oqr))
lemma o1rp : Aug 6 7 9 4 20 19 5 := Z 5 2 2 (V (U o1br)) (V (U o1ro))
lemma o1rq : Aug 3 4 5 1 6 2 5 := Z 5 0 1 (V (U o11v)) (V o5t)
lemma o1rr : Aug 4 5 6 2 10 5 5 := Z 5 1 1 (V (U o1rq)) (V (U ody))
lemma o1rs : Aug 5 6 7 3 8 10 9 := Z 9 1 2 (V (U omi)) (V (U o1rr))
lemma o1rt : Aug 5 6 8 4 10 7 10 := Z 10 2 2 (V (U oml)) (V (U ou1))
lemma o1ru : Aug 5 6 7 4 9 4 11 := Z 11 2 2 (V (U okp)) (V (U oul))
lemma o1rv : Aug 6 7 9 7 12 16 6 := Z 6 3 4 (V (U o1bh)) (V (U o1ru))
lemma o1rw : Aug 4 6 8 2 10 8 9 := Z 9 1 1 (V o143) (V o143)
lemma o1rx : Aug 4 5 6 1 11 3 8 := Y 3 1 0 (U oiu) (U o15f)
lemma o1ry : Aug 4 5 6 2 10 6 4 := Z 4 1 1 (V (U okq)) (V (U okq))
lemma o1rz : Aug 5 6 8 3 9 12 9 := Z 9 1 2 (V (U o1rx)) (V (U o1ry))
lemma o1s0 : Aug 6 8 9 5 20 18 7 := Z 7 2 3 (V (U o1rw)) (V (U o1rz))
lemma o1s1 : Aug 6 9 15 12 32 13 11 := Z 11 7 5 (V o1rv) (V o1s0)
lemma o1s2 : Aug 2 5 6 2 13 0 2 := Z 2 0 2 (V odw) (V o1i)
lemma o1s3 : Aug 5 5 6 2 3 13 7 := Z 7 1 1 (V (U of9)) (V (U o1oa))
lemma o1s4 : Aug 5 6 7 4 3 9 11 := Z 11 2 2 (V (U o1s2)) (V o1s3)
lemma o1s5 : Aug 2 2 7 1 1 5 1 := Z 1 0 1 o10 oa
lemma o1s6 : Aug 2 3 7 1 5 5 1 := Y 5 0 1 (U o117) o1s5
lemma o1s7 : Aug 2 2 7 2 1 4 0 := Z 0 1 1 oi oa
lemma o1s8 : Aug 2 3 7 2 5 4 0 := Y 4 0 2 (U o117) o1s7
lemma o1s9 : Aug 3 3 7 2 4 5 2 := Y 5 0 2 (U o1dn) (U o1s8)
lemma o1sa : Aug 3 5 7 3 10 3 3 := Y 3 1 2 (U o1s6) (U o1s9)
lemma o1sb : Aug 5 7 7 6 9 7 7 := Z 7 3 3 (V (U o1sa)) (V (U osb))
lemma o1sc : Aug 6 7 9 6 12 15 9 := Z 9 3 3 (V (U oug)) (V (U o14c))
lemma o1sd : Aug 4 7 7 0 14 5 15 := Z 15 0 0 (V (U o167)) (V o1nh)
lemma o1se : Aug 1 5 7 0 14 0 3 := matrix_leaf (by decide)
lemma o1sf : Aug 3 5 7 3 11 1 4 := X 11 0 3 o1se o13f
lemma o1sg : Aug 5 7 7 7 7 6 7 := Z 7 3 4 (V (U o1sf)) (V (U os6))
lemma o1sh : Aug 7 7 9 7 11 22 7 := Z 7 0 7 (V (U o1sd)) (V (U o1sg))
lemma o1si : Aug 7 9 13 13 37 16 5 := Z 5 6 7 (V (U o1sc)) (V (U o1sh))
lemma o1sj : Aug 4 6 7 2 9 3 12 := Z 12 1 1 (V (U o13k)) (V o127)
lemma o1sk : Aug 5 6 7 2 9 7 13 := Z 13 1 1 (V (U ouk)) (V (U o13w))
lemma o1sl : Aug 6 7 9 4 10 25 7 := Z 7 2 2 (V (U o1sj)) (V (U o1sk))
lemma o1sm : Aug 4 7 7 1 17 4 12 := Z 12 0 1 (V (U o1cu)) (V oj7)
lemma o1sn : Aug 3 5 7 1 13 5 4 := Z 4 1 0 (V osc) (V o6o)
lemma o1so : Aug 5 7 7 3 15 6 11 := Z 11 1 2 (V (U o1sn)) (V (U os9))
lemma o1sp : Aug 7 7 9 4 10 23 14 := Z 14 1 3 (V (U o1sm)) (V (U o1so))
lemma o1sq : Aug 7 9 13 8 48 21 6 := Z 6 4 4 (V (U o1sl)) (V (U o1sp))
lemma o1sr : Aug 4 6 7 3 7 3 11 := Z 11 1 2 (V (U o13k)) (V o1oq)
lemma o1ss : Aug 3 5 6 2 10 0 6 := Z 6 1 1 (V on8) (V on8)
lemma o1st : Aug 5 6 7 4 6 10 8 := Z 8 2 2 (V (U o1ss)) (V (U o1ry))
lemma o1su : Aug 6 7 9 7 13 19 3 := Z 3 3 4 (V (U o1sr)) (V (U o1st))
lemma o1sv : Aug 4 7 7 3 9 5 11 := Z 11 1 2 (V (U o1dt)) (V o1dy)
lemma o1sw : Aug 4 5 7 3 13 5 3 := Z 3 1 2 (V (U okq)) (V (U os5))
lemma o1sx : Aug 5 7 7 5 7 7 11 := Z 11 2 3 (V (U onc)) (V (U o1sw))
lemma o1sy : Aug 7 7 9 8 12 22 4 := Z 4 3 5 (V (U o1sv)) (V (U o1sx))
lemma o1sz : Aug 7 9 13 15 41 7 5 := Z 5 7 8 (V (U o1su)) (V (U o1sy))
lemma o1t0 : Aug 9 13 14 23 28 11 33 := Z 33 8 15 (V (U o1sq)) (V (U o1sz))
lemma o1t1 : Aug 4 6 7 1 13 4 11 := Z 11 0 1 (V (U ow7)) (V otr)
lemma o1t2 : Aug 3 5 6 0 16 6 2 := Z 2 0 0 (V (U ot2)) (V (U ot2))
lemma o1t3 : Aug 5 6 7 1 13 4 15 := Z 15 0 1 (V (U o1t2)) (V (U oyc))
lemma o1t4 : Aug 6 7 9 2 8 26 12 := Z 12 1 1 (V (U o1t1)) (V (U o1t3))
lemma o1t5 : Aug 2 3 7 1 7 6 0 := Z 0 0 1 (V o3o) o62
lemma o1t6 : Aug 2 4 7 1 7 6 1 := Z 1 0 1 (V ogi) (V o6g)
lemma o1t7 : Aug 2 7 7 2 14 1 5 := Z 5 1 1 (V o1t5) (V o1t6)
lemma o1t8 : Aug 3 3 7 0 2 12 3 := Z 3 0 0 (V o8l) o6n
lemma o1t9 : Aug 3 4 7 0 5 12 3 := Z 3 0 0 (V oi7) (V ofs)
lemma o1ta : Aug 3 7 7 0 7 6 12 := Z 12 0 0 (V o1t8) (V o1t9)
lemma o1tb : Aug 4 7 7 0 7 10 14 := Z 14 0 0 (V (U o1kb)) (V o1b1)
lemma o1tc : Aug 7 7 7 0 7 16 26 := X 7 0 0 o1ta o1tb
lemma o1td : Aug 7 7 9 2 8 31 14 := Z 14 2 0 (V (U o1t7)) (V o1tc)
lemma o1te : Aug 7 9 13 4 57 26 6 := Z 6 2 2 (V (U o1t4)) (V (U o1td))
lemma o1tf : Aug 4 6 8 3 7 6 10 := Z 10 1 2 (V ovj) (V od9)
lemma o1tg : Aug 6 8 9 6 13 24 4 := Z 4 3 3 (V (U o1tf)) (V (U o1qc))
lemma o1th : Aug 4 7 8 3 12 3 13 := Z 13 1 2 (V ohg) (V o16z)
lemma o1ti : Aug 5 7 8 3 12 10 12 := Z 12 1 2 (V (U o16g)) (V (U o173))
lemma o1tj : Aug 7 8 9 6 13 25 9 := Z 9 3 3 (V (U o1th)) (V (U o1ti))
lemma o1tk : Aug 8 9 13 12 49 13 7 := Z 7 6 6 (V (U o1tg)) (V (U o1tj))
lemma o1tl : Aug 9 13 15 16 39 13 45 := Z 45 4 12 (V (U o1te)) (V (U o1tk))
lemma o1tm : Aug 4 6 7 3 11 5 7 := Z 7 1 2 (V (U opk)) (V o144)
lemma o1tn : Aug 5 6 7 4 10 9 6 := Z 6 2 2 (V (U oy4)) (V (U om7))
lemma o1to : Aug 6 7 9 7 14 13 7 := Z 7 3 4 (V (U o1tm)) (V (U o1tn))
lemma o1tp : Aug 7 7 9 8 13 17 7 := Z 7 2 6 (V (U o1ea)) (V (U o1sb))
lemma o1tq : Aug 7 9 13 15 30 14 6 := Z 6 7 8 (V (U o1to)) (V (U o1tp))
lemma o1tr : Aug 4 6 8 6 8 8 2 := Z 2 3 3 (V o14r) (V o14r)
lemma o1ts : Aug 5 6 8 7 7 9 4 := Z 4 3 4 (V (U o1pi)) (V (U okz))
lemma o1tt : Aug 6 8 9 13 17 6 1 := Z 1 6 7 (V (U o1tr)) (V (U o1ts))
lemma o1tu : Aug 4 7 8 5 7 9 6 := Z 6 2 3 (V odd) (V o1ec)
lemma o1tv : Aug 5 7 8 6 6 10 9 := Z 9 3 3 (V (U o1hj)) (V (U o1hj))
lemma o1tw : Aug 7 8 9 11 19 15 1 := Z 1 5 6 (V (U o1tu)) (V (U o1tv))
lemma o1tx : Aug 8 9 13 24 21 2 6 := Z 6 13 11 (V (U o1tt)) (V (U o1tw))
lemma o1ty : Aug 9 13 15 39 16 12 6 := Z 6 15 24 (V (U o1tq)) (V (U o1tx))
lemma o1tz : Aug 13 15 18 55 25 51 0 := Z 0 16 39 (V (U o1tl)) (V (U o1ty))
lemma m2m2 : M 3 2 1 0 0 0 3 1 3 0 0 := R (by decide)
lemma m2m3 : M 3 1 2 0 1 0 0 1 3 1 1 := Q (by decide)
lemma m2m4 : M 3 2 2 0 1 0 3 1 3 0 1 := J 0 0 0 (N 1 3 0 1 (U (V oz))) m2m3
lemma m2m5 : M 3 2 3 0 1 0 3 1 3 0 0 := K 3 0 0 m2m2 m2m4
lemma m2m6 : M 3 4 3 0 1 0 9 1 3 0 0 := J 0 0 0 m2m5 (N 1 3 2 0 (U ocw))
lemma m2m7 : M 6 4 3 0 1 4 10 1 0 0 0 := I 1 0 0 mic m2m6
lemma m2m8 : M 2 4 1 0 0 1 2 1 0 0 5 := R (by decide)
lemma m2m9 : M 2 4 2 0 2 1 2 1 0 0 5 := K 2 0 0 m2m8 mky
lemma m2ma : M 2 4 4 1 2 2 1 1 0 0 3 := K 1 1 0 mno m2m9
lemma m2mb : M 6 4 4 1 2 7 9 1 0 0 3 := I 2 1 0 m2ma (N 1 2 0 3 o191)
lemma m2mc : M 6 4 7 1 3 11 9 1 0 0 0 := K 9 0 1 m2m7 m2mb
lemma m2md : M 3 3 1 0 0 1 3 1 0 6 0 := R (by decide)
lemma m2me : M 2 1 2 0 1 1 0 1 0 6 1 := Q (by decide)
lemma m2mf : M 2 1 2 0 1 1 0 1 0 7 1 := Q (by decide)
lemma m2mg : M 2 2 2 0 1 1 1 1 0 7 1 := J 1 0 0 m2mf m21v
lemma m2mh : M 2 3 2 0 2 1 1 1 0 6 1 := J 1 0 0 m2me m2mg
lemma m2mi : M 3 3 2 0 2 1 3 1 0 6 1 := I 2 0 0 m2mh (N 1 2 6 1 (V o1k))
lemma m2mj : M 3 3 3 0 2 2 3 1 0 6 0 := K 3 0 0 m2md m2mi
lemma m2mk : M 3 5 3 1 3 1 4 1 0 4 0 := J 1 1 0 mb0 m2mj
lemma m2ml : M 6 5 3 3 1 1 11 1 0 4 0 := I 1 1 2 m2mk (N 1 3 4 0 (V oko))
lemma m2mm : M 6 5 7 6 3 6 8 1 0 4 0 := K 8 3 3 m2ml (N 1 0 4 3 (U (V (U or1))))
lemma m2mn : M 6 9 7 7 6 5 17 1 0 0 0 := J 5 1 6 m2mc m2mm
lemma m2mo : M 2 2 2 0 0 2 0 1 0 0 10 := I 0 0 0 mji (N 1 1 0 10 (V o1))
lemma m2mp : M 2 4 2 1 0 1 1 1 0 0 10 := J 1 0 1 m2mo (N 1 0 2 10 o6)
lemma m2mq : M 2 4 4 1 4 1 1 1 0 0 10 := K 1 1 0 m2mp m21n
lemma m2mr : M 6 4 4 1 4 4 9 1 0 0 10 := I 4 1 0 m2mq (N 1 2 0 10 (U o191))
lemma m2ms : M 6 4 7 2 6 8 8 1 0 0 7 := K 8 1 1 m2c3 m2mr
lemma m2mt : M 6 9 7 4 15 6 20 1 0 0 7 := J 6 2 2 m2ms (N 1 0 4 7 (U o1rn))
lemma m2mu : M 6 9 14 11 21 11 13 1 0 0 0 := K 13 7 4 m2mn m2mt
lemma m2mv : M 2 1 2 1 0 0 0 1 0 9 1 := Q (by decide)
lemma m2mw : M 2 1 2 0 0 1 1 1 0 10 1 := Q (by decide)
lemma m2mx : M 2 2 2 1 0 0 1 1 0 9 1 := J 0 1 0 m2mv m2mw
lemma m2my : M 2 2 3 1 0 0 1 1 0 9 0 := K 1 0 1 muu m2mx
lemma m2mz : M 2 4 3 1 0 0 3 1 0 9 0 := J 0 1 0 m2my mv3
lemma m2n0 : M 6 4 3 1 0 5 11 1 0 9 0 := I 0 1 0 m2mz (N 1 2 9 0 (V (U o4o)))
lemma m2n1 : M 6 4 7 3 2 10 9 1 0 9 0 := K 9 1 2 m2n0 (N 1 0 9 3 (U (V o1pv)))
lemma m2n2 : M 3 2 3 1 1 1 1 1 0 13 0 := I 1 0 1 m224 (N 1 1 13 0 o1g)
lemma m2n3 : M 3 3 1 0 0 1 3 1 0 15 0 := R (by decide)
lemma m2n4 : M 2 1 2 0 1 1 0 1 0 15 1 := Q (by decide)
lemma m2n5 : M 2 1 2 0 1 1 0 1 0 16 1 := Q (by decide)
lemma m2n6 : M 2 1 2 0 0 1 1 1 0 17 1 := Q (by decide)
lemma m2n7 : M 2 2 2 0 1 1 1 1 0 16 1 := J 1 0 0 m2n5 m2n6
lemma m2n8 : M 2 3 2 0 2 1 1 1 0 15 1 := J 1 0 0 m2n4 m2n7
lemma m2n9 : M 3 3 2 0 2 1 3 1 0 15 1 := I 2 0 0 m2n8 (N 1 2 15 1 (V o1k))
lemma m2na : M 3 3 3 0 2 2 3 1 0 15 0 := K 3 0 0 m2n3 m2n9
lemma m2nb : M 3 5 3 1 3 1 4 1 0 13 0 := J 1 1 0 m2n2 m2na
lemma m2nc : M 6 5 3 1 3 4 10 1 0 13 0 := I 3 1 0 m2nb (N 1 3 13 0 (V okn))
lemma m2nd : M 6 5 7 4 7 9 7 1 0 13 0 := K 7 1 3 m2nc (N 1 0 13 3 (U (V (U o1pi))))
lemma m2ne : M 6 9 7 7 9 6 16 1 0 9 0 := J 6 3 4 m2n1 m2nd
lemma m2nf : M 6 9 14 11 29 11 12 1 0 9 0 := K 12 7 4 m2ne (N 1 0 9 7 (V o1rp))
lemma m2ng : M 6 18 14 22 50 0 25 1 0 0 0 := J 0 11 11 m2mu m2nf
lemma m2nh : M 2 4 1 0 0 1 2 1 0 0 14 := R (by decide)
lemma m2ni : M 2 4 3 0 2 2 2 1 0 0 14 := K 2 0 0 m2nh m29q
lemma m2nj : M 6 4 3 1 1 4 11 1 0 0 14 := I 1 0 1 m2ni (N 1 2 0 14 (V (U oaf)))
lemma m2nk : M 2 2 2 0 0 2 0 1 0 0 17 := I 0 0 0 mlu (N 1 1 0 17 (V o1))
lemma m2nl : M 2 4 2 1 0 1 1 1 0 0 17 := J 1 0 1 m2nk (N 1 0 2 17 o6)
lemma m2nm : M 2 4 4 1 2 2 1 1 0 0 17 := K 1 1 0 m2nl m29y
lemma m2nn : M 6 4 4 1 2 5 11 1 0 0 17 := I 2 1 0 m2nm (N 1 2 0 17 o126)
lemma m2no : M 6 4 7 2 3 9 10 1 0 0 14 := K 10 1 1 m2nj m2nn
lemma m2np : M 6 9 7 5 13 6 19 1 0 0 14 := J 6 2 3 m2no (N 1 0 4 14 (U o1rs))
lemma m2nq : M 3 3 1 0 0 1 4 1 0 0 22 := R (by decide)
lemma m2nr : M 3 3 2 0 1 1 4 1 0 0 21 := K 4 0 0 m1rq m2nq
lemma m2ns : M 1 3 2 0 0 0 1 1 0 0 23 := P (by decide)
lemma m2nt : M 3 3 2 0 0 2 4 1 0 0 23 := I 0 0 0 m2ns (N 1 1 0 23 (V o10))
lemma m2nu : M 3 3 4 0 1 3 4 1 0 0 21 := K 4 0 0 m2nr m2nt
lemma m2nv : M 3 4 4 0 4 3 4 1 0 0 21 := J 3 0 0 m2nu (N 1 0 3 21 (U o91))
lemma m2nw : M 6 4 4 2 2 5 8 1 0 0 21 := I 2 0 2 m2nv (N 1 3 0 21 om)
lemma m2nx : M 1 3 2 0 0 0 1 1 0 0 27 := P (by decide)
lemma m2ny : M 3 3 2 0 0 2 4 1 0 0 27 := I 0 0 0 m2nx (N 1 1 0 27 (V o10))
lemma m2nz : M 3 3 4 0 1 3 4 1 0 0 25 := K 4 0 0 m1h8 m2ny
lemma m2o0 : M 3 4 4 0 4 3 4 1 0 0 25 := J 3 0 0 m2nz (N 1 0 3 25 (U o91))
lemma m2o1 : M 6 4 4 2 2 5 8 1 0 0 25 := I 2 0 2 m2o0 (N 1 3 0 25 om)
lemma m2o2 : M 6 4 8 4 4 10 6 1 0 0 21 := K 6 2 2 m2nw m2o1
lemma m2o3 : M 6 9 8 8 11 6 16 1 0 0 21 := J 6 4 4 m2o2 (N 1 0 4 21 (U o1rt))
lemma m2o4 : M 6 9 15 13 24 12 11 1 0 0 14 := K 11 5 8 m2np m2o3
lemma m2o5 : M 6 18 15 25 56 0 22 1 0 0 14 := J 0 13 12 m2o4 (N 1 0 9 14 o1s1)
lemma m2o6 : M 6 18 29 47 106 0 0 1 0 0 0 := K 0 22 25 m2ng m2o5
lemma m2o7 : M 2 2 2 0 0 1 2 0 1 0 1 := K 2 0 0 m1z (N 0 1 0 2 (V (U o4)))
lemma m2o8 : M 2 2 3 0 0 1 2 0 1 0 0 := K 2 0 0 m1y m2o7
lemma m2o9 : M 2 4 3 0 2 1 4 0 1 0 0 := J 1 0 0 m2o8 (N 0 1 2 0 (U o15))
lemma m2oa : M 3 4 3 0 2 1 6 0 0 0 0 := I 2 0 0 mqx m2o9
lemma m2ob : M 3 4 1 0 1 0 6 0 3 0 0 := R (by decide)
lemma m2oc : M 1 2 2 0 1 1 0 0 3 0 1 := P (by decide)
lemma m2od : M 2 2 2 1 0 0 1 0 4 0 1 := K 1 0 1 m4z (N 0 4 0 2 (V (U o5)))
lemma m2oe : M 3 2 2 1 0 1 1 0 3 0 1 := I 0 0 1 m2oc m2od
lemma m2of : M 3 4 2 1 0 1 5 0 3 0 1 := J 1 1 0 m2oe (N 0 3 2 1 (U (V o1l)))
lemma m2og : M 3 4 3 1 1 1 5 0 3 0 0 := K 5 0 1 m2ob m2of
lemma m2oh : M 6 4 3 1 1 2 11 0 0 0 0 := I 1 0 1 m2oa m2og
lemma m2oi : M 6 4 7 3 5 4 9 0 0 0 0 := K 9 1 2 m2oh (N 0 0 0 3 (U (V obw)))
lemma m2oj : M 6 9 7 7 14 0 20 0 0 0 0 := J 0 3 4 m2oi (N 0 0 4 0 (U o1s4))
lemma m2ok : M 1 2 3 0 2 1 0 0 6 0 0 := P (by decide)
lemma m2ol : M 2 2 1 0 1 0 0 0 7 0 0 := R (by decide)
lemma m2om : M 1 2 2 0 1 1 0 0 7 0 1 := P (by decide)
lemma m2on : M 1 2 2 0 1 1 0 0 8 0 1 := P (by decide)
lemma m2oo : M 2 2 2 0 1 2 0 0 7 0 1 := I 1 0 0 m2om m2on
lemma m2op : M 2 2 3 0 2 2 0 0 7 0 0 := K 0 0 0 m2ol m2oo
lemma m2oq : M 3 2 3 0 2 3 0 0 6 0 0 := I 2 0 0 m2ok m2op
lemma m2or : M 3 4 3 0 2 3 4 0 6 0 0 := J 3 0 0 m2oq (N 0 6 2 0 (U o3r))
lemma m2os : M 3 4 7 1 7 6 3 0 6 0 0 := K 3 0 1 m2or (N 0 6 0 3 orm)
lemma m2ot : M 2 2 1 0 1 0 0 0 9 0 0 := R (by decide)
lemma m2ou : M 1 2 2 0 1 1 0 0 9 0 1 := P (by decide)
lemma m2ov : M 1 2 2 0 1 1 0 0 10 0 1 := P (by decide)
lemma m2ow : M 2 2 2 0 1 2 0 0 9 0 1 := I 1 0 0 m2ou m2ov
lemma m2ox : M 2 2 3 0 2 2 0 0 9 0 0 := K 0 0 0 m2ot m2ow
lemma m2oy : M 2 4 3 1 3 1 1 0 9 0 0 := J 1 0 1 m2ox (N 0 9 2 0 o1g)
lemma m2oz : M 2 1 2 0 1 0 0 0 11 1 1 := Q (by decide)
lemma m2p0 : M 2 2 2 0 1 0 2 0 11 0 1 := J 0 0 0 (N 0 11 0 1 (U o1)) m2oz
lemma m2p1 : M 2 2 3 0 1 0 2 0 11 0 0 := K 2 0 0 m272 m2p0
lemma m2p2 : M 2 4 3 0 4 0 4 0 11 0 0 := J 0 0 0 m2p1 (N 0 11 2 0 (U o10))
lemma m2p3 : M 4 4 3 1 3 1 5 0 9 0 0 := I 3 1 0 m2oy m2p2
lemma m2p4 : M 4 4 7 1 7 7 5 0 9 0 0 := K 5 1 0 m2p3 (N 0 9 0 3 oro)
lemma m2p5 : M 7 4 7 2 6 13 8 0 6 0 0 := I 6 1 1 m2os m2p4
lemma m2p6 : M 7 9 7 8 13 7 15 0 6 0 0 := J 7 2 6 m2p5 (N 0 6 4 0 (U o1sb))
lemma m2p7 : M 13 9 7 15 6 7 35 0 0 0 0 := I 6 7 8 m2oj m2p6
lemma m2p8 : M 13 9 14 28 11 23 22 0 0 0 0 := K 22 15 13 m2p7 (N 0 0 0 7 (U (V (U o1si))))
lemma m2p9 : M 13 18 14 51 22 0 55 0 0 0 0 := J 0 28 23 m2p8 (N 0 0 9 0 (U o1t0))
lemma m2pa : M 13 18 29 106 47 0 0 0 0 0 0 := K 0 51 55 m2p9 (N 0 0 0 14 (V o1tz))
lemma leaf69 : Aug 18 19 29 155 0 0 0 := (U (combine (by decide) m2o6 m2pa))
lemma o1u0 : Aug 5 5 5 0 5 8 12 := X 5 0 0 oxo oxp
lemma o1u1 : Aug 5 5 7 2 7 8 10 := Z 10 2 0 (U (V (U o2h))) o1u0
lemma o1u2 : Aug 5 7 10 5 19 15 5 := Z 5 2 3 (V o1u1) (V (U o1ad))
lemma o1u3 : Aug 5 5 6 3 4 8 8 := Z 8 1 2 (V (U o70)) (V (U ojr))
lemma o1u4 : Aug 3 4 5 1 6 7 1 := Z 1 0 1 (V (U o2z)) (V (U o3m))
lemma o1u5 : Aug 4 5 5 2 8 4 5 := Z 5 1 1 (V (U of3)) (V (U o1u4))
lemma o1u6 : Aug 5 5 7 2 7 11 8 := Z 8 0 2 (V (U oma)) (V (U o1u5))
lemma o1u7 : Aug 3 5 5 1 8 4 4 := Z 4 0 1 (V (U o3z)) (V (U ofl))
lemma o1u8 : Aug 5 5 6 2 8 8 7 := Z 7 1 1 (V (U o1u7)) (V (U o1u7))
lemma o1u9 : Aug 5 5 6 3 5 7 8 := Z 8 1 2 (V (U o1pn)) (V (U ojr))
lemma o1ua : Aug 5 6 10 5 13 15 5 := Z 5 2 3 (V o1u8) (V o1u9)
lemma o1ub : Aug 5 10 13 10 32 10 10 := Z 10 5 5 (V o1ua) (V o1u2)
lemma o1uc : Aug 3 6 6 0 16 3 7 := Y 3 0 0 (U opt) oir
lemma o1ud : Aug 6 6 6 3 5 10 13 := Z 13 0 3 (V (U o1uc)) (V (U ov5))
lemma o1ue : Aug 6 7 10 6 13 18 9 := Z 9 3 3 (V (U oum)) (V (U o14c))
lemma o1uf : Aug 1 5 6 0 6 0 4 := matrix_leaf (by decide)
lemma o1ug : Aug 2 5 6 0 6 6 3 := Y 6 0 0 o34 o35
lemma o1uh : Aug 3 5 6 0 6 6 7 := X 6 0 0 o1uf o1ug
lemma o1ui : Aug 5 6 7 3 9 16 3 := Z 3 0 3 (V (U o1uh)) (V (U o12b))
lemma o1uj : Aug 4 5 7 2 14 7 3 := Z 3 1 1 (V (U om3)) (V (U o1bg))
lemma o1uk : Aug 5 7 7 4 13 4 12 := Z 12 2 2 (V (U o1hc)) (V (U o1uj))
lemma o1ul : Aug 5 7 7 4 13 5 11 := Z 11 2 2 (V (U ovw)) (V (U o173))
lemma o1um : Aug 7 7 10 8 9 23 9 := Z 9 4 4 (V (U o1uk)) (V (U o1ul))
lemma o1un : Aug 5 6 6 3 9 6 9 := Z 9 1 2 (V (U omi)) (V (U o1hb))
lemma o1uo : Aug 5 6 6 6 6 5 5 := Z 5 1 5 (V (U oyz)) (V (U ozc))
lemma o1up : Aug 6 6 10 9 11 14 3 := Z 3 3 6 (V (U o1un)) (V (U o1uo))
lemma o1uq : Aug 3 5 6 2 11 3 3 := Z 3 1 1 (V osc) (V (U ofl))
lemma o1ur : Aug 5 6 7 4 7 8 9 := Z 9 2 2 (V (U o1uq)) (V (U oqr))
lemma o1us : Aug 6 7 10 8 23 12 3 := Z 3 4 4 (V (U o1ur)) (V (U o13a))
lemma o1ut : Aug 6 10 13 17 37 6 3 := Z 3 9 8 (V (U o1up)) (V o1us)
lemma o1uu : Aug 5 6 7 3 14 5 9 := Z 9 1 2 (V (U ot5)) (V (U o1ry))
lemma o1uv : Aug 5 6 7 3 14 6 8 := Z 8 1 2 (V (U oyz)) (V (U oxf))
lemma o1uw : Aug 6 7 10 6 11 17 11 := Z 11 3 3 (V (U o1uu)) (V (U o1uv))
lemma o1ux : Aug 7 10 13 14 40 20 3 := Z 3 6 8 (V (U o1uw)) (V (U o1um))
lemma o1uy : Aug 10 13 13 31 26 6 23 := Z 23 17 14 (V (U o1ut)) (V (U o1ux))
lemma o1uz : Aug 4 4 6 0 7 14 2 := Z 2 0 0 (V (U o52)) (V (U o11i))
lemma o1v0 : Aug 4 6 6 0 9 4 14 := Z 14 0 0 (V (U o125)) (V o1uz)
lemma o1v1 : Aug 3 6 6 3 15 1 3 := Z 3 0 3 (V (U o15s)) (V ov4)
lemma o1v2 : Aug 6 6 6 3 6 7 15 := Z 15 0 3 (V (U oyi)) (U (V (U o1v1)))
lemma o1v3 : Aug 6 6 10 3 11 29 6 := Z 6 0 3 (V (U o1v0)) (V (U o1v2))
lemma o1v4 : Aug 3 5 6 0 9 3 8 := Y 3 0 0 (U o35) obo
lemma o1v5 : Aug 4 5 6 1 8 9 5 := Z 5 0 1 (V (U o7m)) (V (U okq))
lemma o1v6 : Aug 5 6 7 1 12 13 8 := Z 8 0 1 (V (U o1v4)) (V (U o1v5))
lemma o1v7 : Aug 2 5 7 2 17 1 1 := Z 1 1 1 (V odx) (V o1n3)
lemma o1v8 : Aug 4 5 5 0 15 2 6 := X 15 0 0 o81 oq9
lemma o1v9 : Aug 4 5 7 0 19 10 2 := Z 2 0 0 (V (U onx)) (V o1v8)
lemma o1va : Aug 5 6 7 2 11 17 3 := Y 17 2 0 (U o1v7) (U o1v9)
lemma o1vb : Aug 6 7 10 3 30 11 10 := Z 10 1 2 (V (U o1v6)) (V (U o1va))
lemma o1vc : Aug 6 10 13 6 59 16 8 := Z 8 3 3 (V (U o1v3)) (V o1vb)
lemma o1vd : Aug 3 5 6 0 17 3 4 := Y 3 0 0 (U o35) (U o103)
lemma o1ve : Aug 5 6 7 0 11 6 17 := Z 17 0 0 (V (U o1vd)) (V (U oxa))
lemma o1vf : Aug 4 5 6 3 14 5 0 := Z 0 1 2 (V (U o69)) (V (U o1ex))
lemma o1vg : Aug 5 6 7 3 8 4 14 := Z 14 0 3 (V (U o1vd)) (V (U o1vf))
lemma o1vh : Aug 6 7 10 3 10 31 8 := Z 8 0 3 (V (U o1ve)) (V (U o1vg))
lemma o1vi : Aug 3 5 7 1 15 8 1 := Z 1 0 1 (V (U ot2)) (V oao)
lemma o1vj : Aug 5 7 7 2 17 4 14 := Z 14 1 1 (V (U o1vi)) (V (U o1l8))
lemma o1vk : Aug 3 5 7 1 14 10 0 := Z 0 1 0 (V (U o1p)) (V olx)
lemma o1vl : Aug 5 7 7 2 17 5 13 := Z 13 1 1 (V (U o1vk)) (V (U o16g))
lemma o1vm : Aug 7 7 10 4 9 27 15 := Z 15 2 2 (V (U o1vj)) (V (U o1vl))
lemma o1vn : Aug 7 10 13 7 58 23 6 := Z 6 3 4 (V (U o1vh)) (V (U o1vm))
lemma o1vo : Aug 10 13 13 13 39 14 52 := Z 52 6 7 (V (U o1vc)) (V (U o1vn))
lemma o1vp : Aug 4 4 6 3 3 6 4 := Z 4 1 2 (V (U o4v)) oc1
lemma o1vq : Aug 4 6 6 4 7 5 5 := Z 5 1 3 (V (U oo5)) (V o1vp)
lemma o1vr : Aug 6 6 6 6 5 7 8 := Z 8 3 3 (V (U o10t)) (V (U oz4))
lemma o1vs : Aug 6 6 10 10 12 13 1 := Z 1 4 6 (V (U o1vq)) (V (U o1vr))
lemma o1vt : Aug 4 5 6 3 6 3 7 := Z 7 1 2 (V (U o8d)) (V (U o1j))
lemma o1vu : Aug 5 6 7 5 6 12 4 := Z 4 2 3 (V (U o12v)) (V (U o1vt))
lemma o1vv : Aug 6 7 10 9 20 13 2 := Z 2 4 5 (V (U o1ur)) (V (U o1vu))
lemma o1vw : Aug 6 10 13 19 33 3 3 := Z 3 10 9 (V (U o1vs)) (V o1vv)
lemma o1vx : Aug 5 6 7 3 9 9 9 := Z 9 1 2 (V (U omi)) (V (U o1ry))
lemma o1vy : Aug 5 6 7 4 8 6 10 := Z 10 1 3 (V (U ol6)) (V (U or1))
lemma o1vz : Aug 6 7 10 7 15 19 5 := Z 5 3 4 (V (U o1vx)) (V (U o1vy))
lemma o1w0 : Aug 5 7 7 3 15 5 12 := Z 12 1 2 (V (U o1vk)) (V (U o173))
lemma o1w1 : Aug 7 7 10 13 9 13 5 := Z 5 3 10 (V (U o1w0)) (U (V (U o13j)))
lemma o1w2 : Aug 7 10 13 20 32 10 2 := Z 2 7 13 (V (U o1vz)) (V (U o1w1))
lemma o1w3 : Aug 10 13 13 39 13 5 13 := Z 13 19 20 (V (U o1vw)) (V (U o1w2))
lemma o1w4 : Aug 13 13 20 52 27 57 0 := Z 0 13 39 (V (U o1vo)) (U (V (U o1w3)))
lemma m2pb : M 1 5 3 0 3 0 0 1 0 0 0 := P (by decide)
lemma m2pc : M 4 1 3 0 1 4 0 1 1 0 0 := Q (by decide)
lemma m2pd : M 1 2 2 1 0 0 0 1 1 1 1 := P (by decide)
lemma m2pe : M 1 2 2 0 1 0 1 1 2 1 1 := P (by decide)
lemma m2pf : M 2 2 2 1 0 0 1 1 1 1 1 := I 0 1 0 m2pd m2pe
lemma m2pg : M 2 2 3 1 0 1 1 1 1 1 0 := K 1 0 1 (N 1 1 1 0 (V (U o4))) m2pf
lemma m2ph : M 2 4 3 1 1 1 3 1 1 1 0 := J 1 1 0 m2pg (N 1 1 3 0 o15)
lemma m2pi : M 1 2 2 1 0 0 0 1 3 1 1 := P (by decide)
lemma m2pj : M 1 2 2 0 1 0 1 1 4 1 1 := P (by decide)
lemma m2pk : M 2 2 2 1 0 0 1 1 3 1 1 := I 0 1 0 m2pi m2pj
lemma m2pl : M 2 2 3 1 0 1 1 1 3 1 0 := K 1 0 1 (N 1 3 1 0 (V (U o4))) m2pk
lemma m2pm : M 2 4 3 1 1 1 3 1 3 1 0 := J 1 1 0 m2pl (N 1 3 3 0 o15)
lemma m2pn : M 4 4 3 2 0 2 6 1 1 1 0 := I 0 1 1 m2ph m2pm
lemma m2po : M 4 5 3 2 1 2 6 1 1 0 0 := J 2 0 2 m2pc m2pn
lemma m2pp : M 5 5 3 2 1 2 6 1 0 0 0 := I 1 0 2 m2pb m2po
lemma m2pq : M 1 2 3 0 0 0 0 1 0 0 3 := P (by decide)
lemma m2pr : M 3 2 3 0 0 3 2 1 0 0 3 := I 0 0 0 m2pq (N 1 1 0 3 o10)
lemma m2ps : M 3 5 3 0 5 3 3 1 0 0 3 := J 3 0 0 m2pr (N 1 0 2 3 (U (V (U o3p))))
lemma m2pt : M 5 5 3 0 5 4 8 1 0 0 3 := I 5 0 0 m2ps (N 1 3 0 3 (V oke))
lemma m2pu : M 5 5 6 2 6 6 6 1 0 0 0 := K 6 2 0 m2pp m2pt
lemma m2pv : M 2 1 4 0 0 2 1 1 0 5 0 := Q (by decide)
lemma m2pw : M 2 2 4 0 2 2 1 1 0 5 0 := J 2 0 0 m2pv m1fo
lemma m2px : M 2 1 4 0 0 2 1 1 0 7 0 := Q (by decide)
lemma m2py : M 2 1 4 0 0 2 1 1 0 8 0 := Q (by decide)
lemma m2pz : M 2 2 4 0 2 2 1 1 0 8 0 := J 2 0 0 m2py m1ft
lemma m2q0 : M 2 3 4 0 2 2 2 1 0 7 0 := J 2 0 0 m2px m2pz
lemma m2q1 : M 2 5 4 0 4 2 3 1 0 5 0 := J 2 0 0 m2pw m2q0
lemma m2q2 : M 2 5 6 0 6 4 3 1 0 5 0 := K 3 0 0 m2q1 (N 1 0 5 4 (V o6s))
lemma m2q3 : M 5 5 6 1 5 7 11 1 0 5 0 := I 5 0 1 m2q2 (N 1 2 5 0 o129)
lemma m2q4 : M 5 10 6 3 11 5 17 1 0 0 0 := J 5 2 1 m2pu m2q3
lemma m2q5 : M 2 5 3 0 4 2 2 1 0 0 6 := J 2 0 0 m1no (N 1 0 3 6 o15)
lemma m2q6 : M 5 5 3 1 3 5 6 1 0 0 6 := I 3 0 1 m2q5 (N 1 2 0 6 (V osc))
lemma m2q7 : M 2 5 4 1 7 1 1 1 0 0 9 := J 1 1 0 m1gh (N 1 0 4 9 (U oq))
lemma m2q8 : M 5 5 4 3 5 3 4 1 0 0 9 := I 5 1 2 m2q7 (N 1 2 0 9 (V okb))
lemma m2q9 : M 5 5 7 4 8 8 3 1 0 0 6 := K 3 1 3 m2q6 m2q8
lemma m2qa : M 5 10 7 7 11 5 13 1 0 0 6 := J 5 4 3 m2q9 (N 1 0 5 6 ol4)
lemma m2qb : M 5 10 13 10 22 10 10 1 0 0 0 := K 10 3 7 m2q4 m2qa
lemma m2qc : M 2 1 4 0 0 2 1 1 0 12 0 := Q (by decide)
lemma m2qd : M 2 1 4 0 0 2 1 1 0 13 0 := Q (by decide)
lemma m2qe : M 2 2 4 0 2 2 1 1 0 13 0 := J 2 0 0 m2qd mcz
lemma m2qf : M 2 3 4 0 2 2 2 1 0 12 0 := J 2 0 0 m2qc m2qe
lemma m2qg : M 2 5 4 0 4 2 3 1 0 10 0 := J 2 0 0 mct m2qf
lemma m2qh : M 5 5 4 2 2 4 9 1 0 10 0 := I 2 0 2 m2qg (N 1 2 10 0 (V o7h))
lemma m2qi : M 5 5 6 3 3 7 8 1 0 10 0 := K 8 2 1 m2qh (N 1 0 10 4 (V (U o70)))
lemma m2qj : M 2 2 1 0 0 0 2 1 0 15 0 := R (by decide)
lemma m2qk : M 2 2 1 0 0 0 2 1 0 15 1 := R (by decide)
lemma m2ql : M 2 2 2 0 1 0 2 1 0 15 1 := K 2 0 0 m2qk (N 1 0 15 2 (U (V (U o4))))
lemma m2qm : M 2 2 3 0 1 0 2 1 0 15 0 := K 2 0 0 m2qj m2ql
lemma m2qn : M 1 3 3 0 3 0 0 1 0 17 0 := P (by decide)
lemma m2qo : M 2 3 3 0 3 0 2 1 0 17 0 := I 3 0 0 m2qn (N 1 1 17 0 o1a)
lemma m2qp : M 2 5 3 0 4 0 4 1 0 15 0 := J 0 0 0 m2qm m2qo
lemma m2qq : M 5 5 3 1 3 3 8 1 0 15 0 := I 3 0 1 m2qp (N 1 2 15 0 (V osc))
lemma m2qr : M 5 5 6 2 6 8 7 1 0 15 0 := K 7 1 1 m2qq (N 1 0 15 3 (V (U o1oa)))
lemma m2qs : M 5 10 6 5 9 5 15 1 0 10 0 := J 5 3 2 m2qi m2qr
lemma m2qt : M 5 10 13 10 28 10 10 1 0 10 0 := K 10 5 5 m2qs (N 1 0 10 6 (V o1u2))
lemma m2qu : M 5 20 13 20 50 0 20 1 0 0 0 := J 0 10 10 m2qb m2qt
lemma m2qv : M 2 5 2 0 2 2 1 1 0 0 13 := J 2 0 0 mjl (N 1 0 2 13 (V (U o15)))
lemma m2qw : M 5 5 2 1 1 3 8 1 0 0 13 := I 1 0 1 m2qv (N 1 2 0 13 (V (U om2)))
lemma m2qx : M 2 2 4 0 0 4 0 1 0 0 15 := K 0 0 0 mch m2nk
lemma m2qy : M 2 5 4 1 4 3 0 1 0 0 15 := J 3 0 1 m2qx (N 1 0 2 15 o62)
lemma m2qz : M 5 5 4 2 3 5 7 1 0 0 15 := I 3 1 1 m2qy (N 1 2 0 15 (V om3))
lemma m2r0 : M 5 5 6 3 4 8 6 1 0 0 13 := K 6 1 2 m2qw m2qz
lemma m2r1 : M 5 10 6 6 8 5 14 1 0 0 13 := J 5 3 3 m2r0 (N 1 0 5 13 o1u3)
lemma m2r2 : M 2 2 2 0 0 2 0 1 0 0 19 := I 0 0 0 m136 (N 1 1 0 19 (V o1))
lemma m2r3 : M 2 5 2 1 1 1 1 1 0 0 19 := J 1 0 1 m2r2 (N 1 0 2 19 (V o1g))
lemma m2r4 : M 5 5 2 2 0 2 8 1 0 0 19 := I 0 1 1 m2r3 (N 1 2 0 19 (V (U om2)))
lemma m2r5 : M 2 2 1 0 0 0 2 1 0 0 23 := R (by decide)
lemma m2r6 : M 2 2 3 0 0 0 2 1 0 0 23 := K 2 0 0 m2r5 mma
lemma m2r7 : M 2 2 5 0 0 0 2 1 0 0 21 := K 2 0 0 m1e4 m2r6
lemma m2r8 : M 5 2 5 0 0 5 6 1 0 0 21 := I 0 0 0 m2r7 (N 1 2 0 21 (U o3z))
lemma m2r9 : M 5 5 5 0 8 5 10 1 0 0 21 := J 5 0 0 m2r8 (N 1 0 2 21 (U (V oxp)))
lemma m2ra : M 5 5 7 2 8 7 8 1 0 0 19 := K 8 2 0 m2r4 m2r9
lemma m2rb : M 5 10 7 4 19 5 16 1 0 0 19 := J 5 2 2 m2ra (N 1 0 5 19 (U o1u6))
lemma m2rc : M 5 10 13 10 27 10 10 1 0 0 13 := K 10 6 4 m2r1 m2rb
lemma m2rd : M 5 20 13 20 59 0 20 1 0 0 13 := J 0 10 10 m2rc (N 1 0 10 13 o1ub)
lemma m2re : M 5 20 26 40 109 0 0 1 0 0 0 := K 0 20 20 m2qu m2rd
lemma m2rf : M 3 4 1 0 1 0 5 0 0 0 0 := R (by decide)
lemma m2rg : M 1 4 2 0 2 0 2 0 0 0 1 := P (by decide)
lemma m2rh : M 2 4 2 0 2 1 3 0 1 0 1 := J 1 0 0 m2o7 (N 0 1 2 1 (U (V o9)))
lemma m2ri : M 3 4 2 0 2 1 5 0 0 0 1 := I 2 0 0 m2rg m2rh
lemma m2rj : M 3 4 3 0 3 1 5 0 0 0 0 := K 5 0 0 m2rf m2ri
lemma m2rk : M 3 4 6 2 4 3 3 0 0 0 0 := K 3 0 2 m2rj (N 0 0 0 3 (V o6j))
lemma m2rl : M 1 4 3 1 4 0 0 0 3 0 0 := P (by decide)
lemma m2rm : M 2 4 1 0 2 0 2 0 4 0 0 := R (by decide)
lemma m2rn : M 1 4 2 0 3 1 0 0 4 0 1 := P (by decide)
lemma m2ro : M 1 4 2 0 3 0 2 0 5 0 1 := P (by decide)
lemma m2rp : M 2 4 2 0 3 1 2 0 4 0 1 := I 3 0 0 m2rn m2ro
lemma m2rq : M 2 4 3 0 5 1 2 0 4 0 0 := K 2 0 0 m2rm m2rp
lemma m2rr : M 3 4 3 1 4 1 2 0 3 0 0 := I 4 1 0 m2rl m2rq
lemma m2rs : M 3 4 6 1 5 7 2 0 3 0 0 := K 2 1 0 m2rr (N 0 3 0 3 (V oi7))
lemma m2rt : M 6 4 6 3 3 10 5 0 0 0 0 := I 3 2 1 m2rk m2rs
lemma m2ru : M 6 10 6 6 8 7 18 0 0 0 0 := J 7 3 3 m2rt (N 0 0 4 0 o1ud)
lemma m2rv : M 6 10 13 12 21 16 12 0 0 0 0 := K 12 6 6 m2ru (N 0 0 0 6 (V o1ue))
lemma m2rw : M 3 5 3 1 5 0 5 0 6 0 0 := J 0 1 0 m1mw (N 0 6 2 0 (U (V o3p)))
lemma m2rx : M 3 5 6 1 9 3 5 0 6 0 0 := K 5 1 0 m2rw (N 0 6 0 3 (V okn))
lemma m2ry : M 2 2 1 0 1 0 0 0 11 0 0 := R (by decide)
lemma m2rz : M 1 2 2 0 1 1 0 0 11 0 1 := P (by decide)
lemma m2s0 : M 1 2 2 0 1 1 0 0 12 0 1 := P (by decide)
lemma m2s1 : M 2 2 2 0 1 2 0 0 11 0 1 := I 1 0 0 m2rz m2s0
lemma m2s2 : M 2 2 3 0 2 2 0 0 11 0 0 := K 0 0 0 m2ry m2s1
lemma m2s3 : M 4 2 3 0 2 4 0 0 9 0 0 := I 2 0 0 m2ox m2s2
lemma m2s4 : M 4 5 3 1 3 3 5 0 9 0 0 := J 3 0 1 m2s3 (N 0 9 2 0 (U (V o5t)))
lemma m2s5 : M 4 5 6 2 8 6 4 0 9 0 0 := K 4 1 1 m2s4 (N 0 9 0 3 (V (U okq)))
lemma m2s6 : M 7 5 6 3 7 9 9 0 6 0 0 := I 7 1 2 m2rx m2s5
lemma m2s7 : M 7 10 6 6 10 6 25 0 6 0 0 := J 6 3 3 m2s6 (N 0 6 5 0 (U (V o1ui)))
lemma m2s8 : M 7 10 13 14 19 15 17 0 6 0 0 := K 17 6 8 m2s7 (N 0 6 0 6 (V o1um))
lemma m2s9 : M 13 10 13 26 7 31 29 0 0 0 0 := I 7 12 14 m2rv m2s8
lemma m2sa : M 13 20 13 57 13 0 52 0 0 0 0 := J 0 26 31 m2s9 (N 0 0 10 0 (U o1uy))
lemma m2sb : M 13 20 26 109 40 0 0 0 0 0 0 := K 0 57 52 m2sa (N 0 0 0 13 (V o1w4))
lemma leaf71 : Aug 18 20 26 151 0 0 0 := (combine (by decide) m2re m2sb)
lemma o1w5 : Aug 4 4 5 0 6 9 4 := Z 4 0 0 (V (U ode)) (V (U os1))
lemma o1w6 : Aug 4 4 10 2 12 15 2 := Z 2 0 2 o1w5 ojw
lemma o1w7 : Aug 4 6 10 2 21 15 3 := Z 3 1 1 (V (U our)) (V o13b)
lemma o1w8 : Aug 4 10 10 4 33 5 13 := Z 13 2 2 (V o1w6) (V o1w7)
lemma o1w9 : Aug 4 5 8 3 11 3 7 := Z 7 1 2 (V oha) (V os5)
lemma o1wa : Aug 4 4 8 0 6 16 5 := Z 5 0 0 (V o191) (V o191)
lemma o1wb : Aug 4 8 9 3 27 12 3 := Z 3 0 3 (V (U o1wa)) (V o1w9)
lemma o1wc : Aug 4 4 6 1 5 7 6 := Z 6 1 0 (U (V (U o4v))) osn
lemma o1wd : Aug 4 6 9 2 17 13 4 := Z 4 1 1 (V (U o1wc)) (V o1q2)
lemma o1we : Aug 4 5 6 2 9 2 8 := Z 8 0 2 (V (U o6o)) (V (U o1j))
lemma o1wf : Aug 4 6 9 3 21 12 1 := Z 1 1 2 (V (U ocz)) (V o1we)
lemma o1wg : Aug 4 9 12 5 38 5 10 := Z 10 2 3 (V o1wd) (V o1wf)
lemma o1wh : Aug 5 5 6 0 2 16 10 := Z 10 0 0 (V (U olx)) (V (U olx))
lemma o1wi : Aug 5 6 9 0 6 16 16 := Z 16 0 0 (V (U o1ox)) (V o1wh)
lemma o1wj : Aug 4 5 6 3 4 7 5 := Z 5 1 2 (V (U oao)) (V (U okb))
lemma o1wk : Aug 5 5 6 2 5 11 7 := Z 7 1 1 (V (U ofe)) (V (U o1oa))
lemma o1wl : Aug 5 6 9 4 9 12 9 := Z 9 2 2 (V (U oqr)) (V o1wk)
lemma o1wm : Aug 3 6 9 0 31 7 3 := Z 3 0 0 (V ob5) (V o1vd)
lemma o1wn : Aug 3 3 6 0 1 11 3 := Z 3 0 0 (V o8l) (V o3p)
lemma o1wo : Aug 3 6 6 0 2 6 11 := Z 11 0 0 (V o1wn) (V o1wn)
lemma o1wp : Aug 3 6 6 0 2 8 9 := Z 9 0 0 (V (U o13)) (V o18)
lemma o1wq : Aug 6 6 6 0 2 14 20 := X 2 0 0 o1wo o1wp
lemma o1wr : Aug 6 6 9 0 20 31 2 := Z 2 0 0 (V (U o1wo)) (V (U o1wq))
lemma o1ws : Aug 6 9 9 0 27 5 31 := Z 31 0 0 (V (U o1wm)) (V o1wr)
lemma o1wt : Aug 4 6 9 6 18 4 2 := Z 2 3 3 (V (U o1ph)) (V or1)
lemma o1wu : Aug 5 6 9 3 21 14 3 := Z 3 1 2 (V (U o17d)) (V (U o1mm))
lemma o1wv : Aug 6 9 9 9 18 5 15 := Z 15 6 3 (V (U o1wt)) (V (U o1wu))
lemma o1ww : Aug 9 9 12 9 10 46 18 := Z 18 0 9 (V (U o1ws)) (V (U o1wv))
lemma o1wx : Aug 5 6 9 1 24 19 2 := Z 2 1 0 (V (U o17j)) (V (U oon))
lemma o1wy : Aug 5 6 9 4 21 11 3 := Z 3 2 2 (V (U o140)) (V (U o1wk))
lemma o1wz : Aug 6 9 10 5 30 5 20 := Z 20 1 4 (V (U o1wx)) (V (U o1wy))
lemma o1x0 : Aug 9 10 12 10 10 40 25 := Z 25 5 5 (V (U o1wz)) (V (U o1wz))
lemma o1x1 : Aug 5 6 9 4 24 10 2 := Z 2 2 2 (V (U o187)) (V (U o1mm))
lemma o1x2 : Aug 6 9 10 5 25 5 23 := Z 23 1 4 (V (U o1pf)) (V (U o1x1))
lemma o1x3 : Aug 9 10 12 10 10 46 20 := Z 20 5 5 (V (U o1x2)) (V (U o1x2))
lemma o1x4 : Aug 10 12 18 20 86 45 0 := Z 0 10 10 (V (U o1x0)) (V (U o1x3))
lemma o1x5 : Aug 5 6 9 3 9 12 11 := Z 11 1 2 (V (U o1rm)) (V o1mm)
lemma o1x6 : Aug 4 5 7 2 5 10 6 := Z 6 1 1 (V (U oao)) (V o1bg)
lemma o1x7 : Aug 2 5 7 1 16 1 3 := Z 3 0 1 (V odw) (V o6b)
lemma o1x8 : Aug 3 3 5 0 3 12 0 := X 3 0 0 o7j ovs
lemma o1x9 : Aug 3 5 7 1 16 6 2 := Z 2 0 1 (V (U o1x8)) (V ofd)
lemma o1xa : Aug 5 5 7 2 7 15 5 := Y 15 1 1 (U o1x7) (U o1x9)
lemma o1xb : Aug 5 7 9 4 9 11 13 := Z 13 2 2 (V (U o133)) (V o1xa)
lemma o1xc : Aug 4 4 6 2 6 6 4 := Z 4 1 1 (V (U orm)) (V (U orm))
lemma o1xd : Aug 4 6 9 5 14 8 3 := Z 3 2 3 (V o1xc) (V o1pi)
lemma o1xe : Aug 5 6 9 4 15 16 3 := Z 3 2 2 (V (U o124)) (V (U o1wk))
lemma o1xf : Aug 6 9 9 9 24 6 10 := Z 10 5 4 (V (U o1xd)) (V (U o1xe))
lemma o1xg : Aug 2 4 7 1 0 6 3 := Z 3 0 1 (V o78) o4i
lemma o1xh : Aug 4 7 9 1 27 18 0 := Z 0 1 0 (V (U o1xg)) (V oht)
lemma o1xi : Aug 5 7 9 2 26 12 7 := Z 7 1 1 (V (U o1m9)) (V (U o16l))
lemma o1xj : Aug 7 9 9 3 30 7 25 := Z 25 1 2 (V (U o1xh)) (V (U o1xi))
lemma o1xk : Aug 9 9 13 12 13 35 21 := Z 21 9 3 (V (U o1xf)) (V (U o1xj))
lemma o1xl : Aug 4 5 6 1 7 5 9 := Z 9 0 1 (V (U o6o)) (V (U o8d))
lemma o1xm : Aug 5 5 6 1 7 13 6 := Y 13 0 1 (U otz) (U ol6)
lemma o1xn : Aug 5 6 9 2 18 15 6 := Z 6 1 1 (V (U o1xl)) (V (U o1xm))
lemma o1xo : Aug 4 5 5 2 4 6 6 := Z 6 1 1 (V (U o6b)) (V (U oao))
lemma o1xp : Aug 5 5 6 3 9 9 3 := Z 3 1 2 (V (U o16j)) (V (U o1xo))
lemma o1xq : Aug 5 6 9 5 15 7 7 := Z 7 2 3 (V (U o1ry)) (V o1xp)
lemma o1xr : Aug 6 9 10 7 22 13 13 := Z 13 2 5 (V (U o1xn)) (V (U o1xq))
lemma o1xs : Aug 5 7 9 4 27 11 3 := Z 3 2 2 (V (U o1x6)) (V (U o181))
lemma o1xt : Aug 3 5 5 2 6 2 5 := Z 5 0 2 (V (U o6t)) (V o20)
lemma o1xu : Aug 5 5 7 3 5 14 5 := Z 5 2 1 (V (U o1xt)) (V (U o1n4))
lemma o1xv : Aug 5 7 9 5 26 9 3 := Z 3 2 3 (V (U o1is)) (V (U o1xu))
lemma o1xw : Aug 7 9 10 9 20 6 22 := Z 22 4 5 (V (U o1xs)) (V (U o1xv))
lemma o1xx : Aug 9 10 13 16 19 35 13 := Z 13 7 9 (V (U o1xr)) (V (U o1xw))
lemma o1xy : Aug 3 4 5 0 12 6 0 := X 12 0 0 ofp ohd
lemma o1xz : Aug 4 5 6 1 9 1 11 := Z 11 0 1 (V (U o1xy)) (V (U okc))
lemma o1y0 : Aug 5 5 6 1 5 9 11 := Y 9 0 1 (U oy2) (U o1xz)
lemma o1y1 : Aug 5 6 9 2 18 18 4 := Z 4 1 1 (V (U o17d)) (V (U o1y0))
lemma o1y2 : Aug 4 5 6 6 8 2 0 := Z 0 3 3 (V (U og1)) (V (U og1))
lemma o1y3 : Aug 5 5 6 5 7 9 0 := Z 0 0 5 (V (U oz7)) (U (V (U oxr)))
lemma o1y4 : Aug 5 6 9 11 9 0 3 := Z 3 6 5 (V (U o1y2)) (V o1y3)
lemma o1y5 : Aug 6 9 10 13 18 7 7 := Z 7 2 11 (V (U o1y1)) (V (U o1y4))
lemma o1y6 : Aug 4 5 7 1 10 13 3 := Z 3 0 1 (V (U or4)) (V o1ma)
lemma o1y7 : Aug 1 5 7 0 15 4 0 := matrix_leaf (by decide)
lemma o1y8 : Aug 5 5 7 2 9 13 5 := Y 13 0 2 (U o1y7) (U o173)
lemma o1y9 : Aug 5 7 9 3 26 8 8 := Z 8 1 2 (V (U o1y6)) (V (U o1y8))
lemma o1ya : Aug 4 5 7 1 3 6 12 := Z 12 1 0 (V (U o176)) (V ox9)
lemma o1yb : Aug 2 4 5 0 14 3 0 := Z 0 0 0 (V (U otl)) (V ox)
lemma o1yc : Aug 2 5 7 0 22 1 3 := Z 3 0 0 (V o58) (V o1yb)
lemma o1yd : Aug 3 4 7 2 14 1 2 := Z 2 1 1 (V (U o5t)) o9j
lemma o1ye : Aug 3 5 7 2 20 1 2 := Y 1 0 2 (U o1jz) o1yd
lemma o1yf : Aug 5 5 7 2 2 20 5 := Y 20 0 2 (U o1yc) (U o1ye)
lemma o1yg : Aug 5 7 9 3 26 17 1 := Z 1 1 2 (V (U o1ya)) (V (U o1yf))
lemma o1yh : Aug 7 9 10 6 25 9 23 := Z 23 3 3 (V (U o1y9)) (V (U o1yg))
lemma o1yi : Aug 9 10 13 19 16 30 12 := Z 12 13 6 (V (U o1y5)) (V (U o1yh))
lemma o1yj : Aug 10 13 18 35 65 25 0 := Z 0 16 19 (V (U o1xx)) (V (U o1yi))
lemma o1yk : Aug 4 6 9 3 21 9 3 := Z 3 1 2 (V (U o143)) (V oqr)
lemma o1yl : Aug 6 9 9 6 23 6 18 := Z 18 3 3 (V (U o1yk)) (V (U o1wu))
lemma o1ym : Aug 9 9 12 12 12 36 17 := Z 17 6 6 (V (U o1yl)) (V (U o1yl))
lemma o1yn : Aug 9 12 18 24 76 31 0 := Z 0 12 12 (V (U o1ym)) (V (U o1r4))
lemma o1yo : Aug 4 5 6 1 7 11 4 := Z 4 0 1 (V (U o1pk)) (V (U om3))
lemma o1yp : Aug 5 5 6 2 6 10 7 := Z 7 1 1 (V (U o1oa)) (V (U o1oa))
lemma o1yq : Aug 5 6 9 3 21 11 5 := Z 5 1 2 (V (U o1yo)) (V (U o1yp))
lemma o1yr : Aug 6 9 10 6 25 8 18 := Z 18 3 3 (V (U o1yq)) (V (U o1wu))
lemma o1ys : Aug 5 6 9 2 24 16 2 := Z 2 1 1 (V (U o185)) (V (U omj))
lemma o1yt : Aug 6 9 10 7 24 5 19 := Z 19 2 5 (V (U o1ys)) (V (U o1nf))
lemma o1yu : Aug 9 10 12 13 13 37 18 := Z 18 6 7 (V (U o1yr)) (V (U o1yt))
lemma o1yv : Aug 10 12 18 26 74 36 0 := Z 0 13 13 (V (U o1yu)) (V (U o1yu))
lemma o1yw : Aug 12 18 19 50 67 0 50 := Z 50 24 26 (V (U o1yn)) (V (U o1yv))
lemma o1yx : Aug 4 4 6 2 6 9 2 := Z 2 0 2 (V (U odf)) (U (V (U om)))
lemma o1yy : Aug 4 6 9 4 19 6 4 := Z 4 2 2 (V (U o1yx)) (V o1ry)
lemma o1yz : Aug 4 5 5 2 4 3 9 := Y 3 1 1 (U ofc) (U ofd)
lemma o1z0 : Aug 5 5 6 3 6 12 3 := Z 3 1 2 (V (U o16j)) (V (U o1yz))
lemma o1z1 : Aug 5 6 9 5 18 9 4 := Z 4 2 3 (V (U o14b)) (V (U o1z0))
lemma o1z2 : Aug 6 9 9 9 15 8 14 := Z 14 4 5 (V (U o1yy)) (V (U o1z1))
lemma o1z3 : Aug 4 4 7 0 5 16 4 := Z 4 0 0 (V (U odf)) (V otq)
lemma o1z4 : Aug 4 5 7 1 16 4 6 := Z 6 1 0 (V (U ody)) (V (U o1oh))
lemma o1z5 : Aug 4 7 9 1 32 10 4 := Z 4 0 1 (V (U o1z3)) (V o1z4)
lemma o1z6 : Aug 2 4 7 1 12 0 3 := Z 3 0 1 (V o48) o4u
lemma o1z7 : Aug 4 5 7 1 6 12 6 := Y 12 1 0 (U o1z6) (U o1cu)
lemma o1z8 : Aug 1 5 7 0 20 3 0 := matrix_leaf (by decide)
lemma o1z9 : Aug 5 5 7 1 6 19 5 := Y 19 0 1 (U o1z8) (U oq4)
lemma o1za : Aug 5 7 9 2 31 11 5 := Z 5 1 1 (V (U o1z7)) (V (U o1z9))
lemma o1zb : Aug 7 9 9 3 21 9 30 := Z 30 1 2 (V (U o1z5)) (V (U o1za))
lemma o1zc : Aug 9 9 13 12 17 44 12 := Z 12 9 3 (V (U o1z2)) (V (U o1zb))
lemma o1zd : Aug 4 7 9 5 21 6 4 := Z 4 2 3 (V (U o18y)) (V osb)
lemma o1ze : Aug 5 5 7 3 5 10 8 := Z 8 1 2 (V (U oog)) (V (U ojr))
lemma o1zf : Aug 5 7 9 6 20 12 2 := Z 2 3 3 (V (U o1bz)) (V (U o1ze))
lemma o1zg : Aug 7 9 9 11 18 6 15 := Z 15 5 6 (V (U o1zd)) (V (U o1zf))
lemma o1zh : Aug 9 9 13 17 12 33 12 := Z 12 6 11 (V (U o1yl)) (V (U o1zg))
lemma o1zi : Aug 9 13 18 29 77 24 0 := Z 0 12 17 (V (U o1zc)) (V (U o1zh))
lemma o1zj : Aug 5 6 9 3 24 13 2 := Z 2 1 2 (V (U ozg)) (V (U o1s3))
lemma o1zk : Aug 6 9 10 6 26 4 21 := Z 21 3 3 (V (U o1zj)) (V (U o1zj))
lemma o1zl : Aug 4 5 7 2 7 7 7 := Z 7 1 1 (V (U okk)) (V oaa)
lemma o1zm : Aug 5 7 9 4 22 12 5 := Z 5 2 2 (V (U o1zl)) (V (U o1xa))
lemma o1zn : Aug 7 9 10 8 24 10 18 := Z 18 4 4 (V (U o1zm)) (V (U o1zm))
lemma o1zo : Aug 9 10 13 14 14 39 18 := Z 18 6 8 (V (U o1zk)) (V (U o1zn))
lemma o1zp : Aug 10 13 18 28 78 36 0 := Z 0 14 14 (V (U o1zo)) (V (U o1zo))
lemma o1zq : Aug 13 18 19 57 60 0 49 := Z 49 29 28 (V (U o1zi)) (V (U o1zp))
lemma o1zr : Aug 18 19 25 107 0 99 10 := Z 10 50 57 (V (U o1yw)) (V (U o1zq))
lemma m2sc : M 2 4 2 0 0 0 4 1 0 4 0 := J 0 0 0 mk mc0
lemma m2sd : M 4 4 2 0 0 2 8 1 0 4 0 := I 0 0 0 m2sc (N 1 2 4 0 (V o2a))
lemma m2se : M 4 4 4 0 3 3 8 1 0 4 0 := K 8 0 0 m2sd (N 1 0 4 2 (U (V (U o4l))))
lemma m2sf : M 4 8 4 1 5 2 13 1 0 0 0 := J 2 1 0 m24b m2se
lemma m2sg : M 4 4 2 0 4 1 4 1 0 0 4 := I 4 0 0 m6z (N 1 2 0 4 (V o4t))
lemma m2sh : M 2 4 1 1 0 0 1 1 0 0 7 := R (by decide)
lemma m2si : M 2 4 2 1 2 0 1 1 0 0 7 := K 1 1 0 m2sh ml0
lemma m2sj : M 2 4 3 1 4 0 1 1 0 0 6 := K 1 0 1 mky m2si
lemma m2sk : M 4 4 3 1 4 2 3 1 0 0 6 := I 4 1 0 m2sj (N 1 2 0 6 (V o3f))
lemma m2sl : M 4 4 5 1 8 3 3 1 0 0 4 := K 3 0 1 m2sg m2sk
lemma m2sm : M 4 8 5 2 11 2 12 1 0 0 4 := J 2 1 1 m2sl (N 1 0 4 4 o1ma)
lemma m2sn : M 4 8 9 3 16 4 11 1 0 0 0 := K 11 1 2 m2sf m2sm
lemma m2so : M 2 4 1 0 0 1 2 1 0 0 9 := R (by decide)
lemma m2sp : M 2 4 2 0 2 1 2 1 0 0 9 := K 2 0 0 m2so mew
lemma m2sq : M 2 4 4 0 4 2 2 1 0 0 9 := K 2 0 0 m2sp mez
lemma m2sr : M 4 4 4 0 4 4 6 1 0 0 9 := I 4 0 0 m2sq (N 1 2 0 9 ode)
lemma m2ss : M 4 8 4 2 7 2 12 1 0 0 9 := J 2 0 2 m2sr (N 1 0 4 9 (U o5z))
lemma m2st : M 1 4 2 0 4 0 0 1 0 0 13 := P (by decide)
lemma m2su : M 2 4 2 0 4 1 0 1 0 0 13 := I 4 0 0 m2st (N 1 1 0 13 (V o2x))
lemma m2sv : M 4 4 2 0 4 1 4 1 0 0 13 := I 4 0 0 m2su (N 1 2 0 13 (V o4t))
lemma m2sw : M 2 4 3 1 4 0 1 1 0 0 15 := K 1 0 1 mom mq3
lemma m2sx : M 4 4 3 1 4 2 3 1 0 0 15 := I 4 1 0 m2sw (N 1 2 0 15 (V o3f))
lemma m2sy : M 4 4 5 1 8 3 3 1 0 0 13 := K 3 0 1 m2sv m2sx
lemma m2sz : M 4 8 5 2 11 2 12 1 0 0 13 := J 2 1 1 m2sy (N 1 0 4 13 o1ma)
lemma m2t0 : M 4 8 9 4 18 4 10 1 0 0 9 := K 10 2 2 m2ss m2sz
lemma m2t1 : M 4 8 18 7 34 8 7 1 0 0 0 := K 7 3 4 m2sn m2t0
lemma m2t2 : M 2 2 4 0 1 1 2 1 0 8 0 := K 2 0 0 mcp (N 1 0 8 2 o9)
lemma m2t3 : M 4 2 4 0 1 4 4 1 0 8 0 := I 1 0 0 m2t2 (N 1 2 8 0 o2k)
lemma m2t4 : M 2 1 4 0 2 2 0 1 0 10 0 := Q (by decide)
lemma m2t5 : M 2 2 2 0 0 0 2 1 0 11 0 := I 0 0 0 m1kg (N 1 1 11 0 o1)
lemma m2t6 : M 2 2 4 1 0 1 1 1 0 11 0 := K 1 0 1 m2t5 (N 1 0 11 2 o6)
lemma m2t7 : M 2 3 4 1 2 1 1 1 0 10 0 := J 1 0 1 m2t4 m2t6
lemma m2t8 : M 4 3 4 1 2 3 4 1 0 10 0 := I 2 1 0 m2t7 (N 1 2 10 0 ogi)
lemma m2t9 : M 4 5 4 1 3 3 8 1 0 8 0 := J 3 0 1 m2t3 m2t8
lemma m2ta : M 4 5 8 2 11 4 7 1 0 8 0 := K 7 1 1 m2t9 (N 1 0 8 4 (V o6l))
lemma m2tb : M 1 2 2 0 0 0 0 1 0 13 0 := P (by decide)
lemma m2tc : M 2 2 2 0 0 0 2 1 0 13 0 := I 0 0 0 m2tb (N 1 1 13 0 o1)
lemma m2td : M 2 2 4 0 2 0 2 1 0 13 0 := K 2 0 0 m2tc (N 1 0 13 2 (U o3))
lemma m2te : M 4 2 4 0 2 4 3 1 0 13 0 := I 2 0 0 m2td (N 1 2 13 0 o2y)
lemma m2tf : M 2 1 4 0 2 2 0 1 0 15 0 := Q (by decide)
lemma m2tg : M 1 2 2 0 0 0 0 1 0 16 0 := P (by decide)
lemma m2th : M 2 2 2 0 0 0 2 1 0 16 0 := I 0 0 0 m2tg (N 1 1 16 0 o1)
lemma m2ti : M 2 2 4 1 0 1 1 1 0 16 0 := K 1 0 1 m2th (N 1 0 16 2 o6)
lemma m2tj : M 2 3 4 1 2 1 1 1 0 15 0 := J 1 0 1 m2tf m2ti
lemma m2tk : M 4 3 4 1 2 3 4 1 0 15 0 := I 2 1 0 m2tj (N 1 2 15 0 ogi)
lemma m2tl : M 4 5 4 1 4 3 7 1 0 13 0 := J 3 0 1 m2te m2tk
lemma m2tm : M 4 5 8 2 13 4 6 1 0 13 0 := K 6 1 1 m2tl (N 1 0 13 4 (V (U oha)))
lemma m2tn : M 4 10 8 4 24 2 13 1 0 8 0 := J 2 2 2 m2ta m2tm
lemma m2to : M 4 10 18 8 57 7 9 1 0 8 0 := K 9 4 4 m2tn (N 1 0 8 8 o1w8)
lemma m2tp : M 4 18 18 15 91 0 16 1 0 0 0 := J 0 7 8 m2t1 m2to
lemma m2tq : M 4 2 2 0 0 3 3 1 0 0 18 := I 0 0 0 m4g (N 1 1 0 18 (U (V of)))
lemma m2tr : M 4 4 2 0 1 3 6 1 0 0 18 := J 3 0 0 m2tq (N 1 0 2 18 (U (V o4j)))
lemma m2ts : M 4 4 2 0 4 0 6 1 0 0 20 := I 4 0 0 m1gy (N 1 2 0 20 (V o4t))
lemma m2tt : M 4 4 4 0 5 3 6 1 0 0 18 := K 6 0 0 m2tr m2ts
lemma m2tu : M 4 4 8 0 10 6 6 1 0 0 18 := K 6 0 0 m2tt m1zl
lemma m2tv : M 4 9 8 3 21 3 13 1 0 0 18 := J 3 0 3 m2tu (N 1 0 4 18 o1w9)
lemma m2tw : M 4 18 8 6 48 0 25 1 0 0 18 := J 0 3 3 m2tv (N 1 0 9 18 (V o1wb))
lemma m2tx : M 2 4 2 1 1 1 0 1 0 0 26 := J 1 0 1 mqh (N 1 0 2 26 (V (U o6)))
lemma m2ty : M 4 4 2 1 1 1 6 1 0 0 26 := I 1 1 0 m2tx (N 1 2 0 26 (V oad))
lemma m2tz : M 2 2 4 0 0 0 2 1 0 0 28 := K 2 0 0 m2gs m1zw
lemma m2u0 : M 4 2 4 0 0 4 4 1 0 0 28 := I 0 0 0 m2tz (N 1 2 0 28 o2a)
lemma m2u1 : M 4 4 4 0 3 4 7 1 0 0 28 := J 4 0 0 m2u0 (N 1 0 2 28 (U ofr))
lemma m2u2 : M 4 4 6 1 4 5 6 1 0 0 26 := K 6 1 0 m2ty m2u1
lemma m2u3 : M 4 9 6 3 12 3 13 1 0 0 26 := J 3 1 2 m2u2 (N 1 0 4 26 om7)
lemma m2u4 : M 2 4 1 1 0 0 1 1 0 0 32 := R (by decide)
lemma m2u5 : M 2 4 1 0 2 0 2 1 0 0 33 := R (by decide)
lemma m2u6 : M 2 4 2 1 2 0 1 1 0 0 32 := K 1 1 0 m2u4 m2u5
lemma m2u7 : M 4 4 2 1 2 0 6 1 0 0 32 := I 2 1 0 m2u6 (N 1 2 0 32 (V o4k))
lemma m2u8 : M 1 4 4 0 4 0 1 1 0 0 34 := P (by decide)
lemma m2u9 : M 2 4 4 0 4 3 1 1 0 0 34 := I 4 0 0 m2u8 (N 1 1 0 34 (V ok))
lemma m2ua : M 4 4 4 0 4 3 7 1 0 0 34 := I 4 0 0 m2u9 (N 1 2 0 34 ofq)
lemma m2ub : M 4 4 6 1 6 3 6 1 0 0 32 := K 6 1 0 m2u7 m2ua
lemma m2uc : M 4 9 6 2 17 2 14 1 0 0 32 := J 2 1 1 m2ub (N 1 0 4 32 o1rx)
lemma m2ud : M 4 9 12 5 29 5 11 1 0 0 26 := K 11 3 2 m2u3 m2uc
lemma m2ue : M 4 18 12 10 67 0 21 1 0 0 26 := J 0 5 5 m2ud (N 1 0 9 26 o1wg)
lemma m2uf : M 4 18 20 16 115 0 15 1 0 0 18 := K 15 6 10 m2tw m2ue
lemma m2ug : M 4 18 38 31 206 0 0 1 0 0 0 := K 0 15 16 m2tp m2uf
lemma m2uh : M 2 4 4 0 3 0 5 0 0 0 0 := J 0 0 0 mhd (N 0 0 3 0 (U o28))
lemma m2ui : M 2 2 4 0 0 2 2 0 2 0 0 := K 2 0 0 m4x (N 0 2 0 2 o3)
lemma m2uj : M 2 2 4 0 0 2 2 0 4 0 0 := K 2 0 0 m50 (N 0 4 0 2 o3)
lemma m2uk : M 4 2 4 0 0 4 4 0 2 0 0 := I 0 0 0 m2ui m2uj
lemma m2ul : M 4 4 4 0 3 4 7 0 2 0 0 := J 4 0 0 m2uk (N 0 2 2 0 (U ofr))
lemma m2um : M 6 4 4 0 3 4 12 0 0 0 0 := I 3 0 0 m2uh m2ul
lemma m2un : M 6 4 9 1 11 5 11 0 0 0 0 := K 11 0 1 m2um (N 0 0 0 4 (U (V oee)))
lemma m2uo : M 6 9 9 1 27 5 27 0 0 0 0 := J 5 1 0 m2un (N 0 0 4 0 (U o1wi))
lemma m2up : M 1 2 4 0 2 2 0 0 6 0 0 := P (by decide)
lemma m2uq : M 2 2 4 1 1 0 1 0 7 0 0 := K 1 0 1 m1pf (N 0 7 0 2 (U o6))
lemma m2ur : M 3 2 4 1 1 2 1 0 6 0 0 := I 1 0 1 m2up m2uq
lemma m2us : M 3 4 4 1 3 2 4 0 6 0 0 := J 2 1 0 m2ur (N 0 6 2 0 (U ogi))
lemma m2ut : M 1 2 4 0 2 2 0 0 9 0 0 := P (by decide)
lemma m2uu : M 2 2 1 0 0 0 2 0 10 0 0 := R (by decide)
lemma m2uv : M 2 2 1 0 0 0 2 0 10 0 1 := R (by decide)
lemma m2uw : M 2 2 2 0 0 0 2 0 10 0 0 := K 2 0 0 m2uu m2uv
lemma m2ux : M 2 2 4 1 1 0 1 0 10 0 0 := K 1 0 1 m2uw (N 0 10 0 2 (U o6))
lemma m2uy : M 3 2 4 1 1 2 1 0 9 0 0 := I 1 0 1 m2ut m2ux
lemma m2uz : M 3 4 4 1 3 2 4 0 9 0 0 := J 2 1 0 m2uy (N 0 9 2 0 (U ogi))
lemma m2v0 : M 6 4 4 2 2 4 8 0 6 0 0 := I 2 1 1 m2us m2uz
lemma m2v1 : M 6 4 9 5 7 8 5 0 6 0 0 := K 5 2 3 m2v0 (N 0 6 0 4 (U (V o1wj)))
lemma m2v2 : M 6 9 9 9 19 4 14 0 6 0 0 := J 4 5 4 m2v1 (N 0 6 4 0 (U o1wl))
lemma m2v3 : M 12 9 9 10 18 9 41 0 0 0 0 := I 18 1 9 m2uo m2v2
lemma m2v4 : M 12 18 9 19 36 0 87 0 0 0 0 := J 0 10 9 m2v3 (N 0 0 9 0 (U (V o1ww)))
lemma m2v5 : M 12 18 19 39 81 0 67 0 0 0 0 := K 67 19 20 m2v4 (N 0 0 0 9 (V (U o1x4)))
lemma m2v6 : M 2 2 4 1 0 1 1 0 12 0 0 := K 1 0 1 m1iz (N 0 12 0 2 o6)
lemma m2v7 : M 2 4 4 1 4 1 2 0 12 0 0 := J 1 1 0 m2v6 (N 0 12 2 0 (U o2y))
lemma m2v8 : M 1 2 4 0 2 2 0 0 14 0 0 := P (by decide)
lemma m2v9 : M 3 2 1 0 0 0 3 0 15 0 0 := R (by decide)
lemma m2va : M 3 2 1 0 0 0 3 0 15 0 1 := R (by decide)
lemma m2vb : M 3 2 2 0 0 0 3 0 15 0 0 := K 3 0 0 m2v9 m2va
lemma m2vc : M 3 2 4 0 2 0 3 0 15 0 0 := K 3 0 0 m2vb (N 0 15 0 2 (U (V o10)))
lemma m2vd : M 4 2 4 0 2 2 3 0 14 0 0 := I 2 0 0 m2v8 m2vc
lemma m2ve : M 4 4 4 0 5 2 7 0 14 0 0 := J 2 0 0 m2vd (N 0 14 2 0 (U o52))
lemma m2vf : M 6 4 4 1 4 3 9 0 12 0 0 := I 4 1 0 m2v7 m2ve
lemma m2vg : M 6 4 9 3 9 9 7 0 12 0 0 := K 7 1 2 m2vf (N 0 12 0 4 (U (V o14j)))
lemma m2vh : M 6 9 9 6 21 6 18 0 12 0 0 := J 6 3 3 m2vg (N 0 12 4 0 (U o1x5))
lemma m2vi : M 1 2 4 0 2 2 0 0 18 0 0 := P (by decide)
lemma m2vj : M 2 2 1 0 0 0 2 0 19 0 0 := R (by decide)
lemma m2vk : M 2 2 1 0 0 0 2 0 19 0 1 := R (by decide)
lemma m2vl : M 2 2 2 0 0 0 2 0 19 0 0 := K 2 0 0 m2vj m2vk
lemma m2vm : M 2 2 4 1 1 0 1 0 19 0 0 := K 1 0 1 m2vl (N 0 19 0 2 (U o6))
lemma m2vn : M 3 2 4 1 1 2 1 0 18 0 0 := I 1 0 1 m2vi m2vm
lemma m2vo : M 3 4 4 1 3 2 4 0 18 0 0 := J 2 1 0 m2vn (N 0 18 2 0 (U ogi))
lemma m2vp : M 2 2 1 0 0 0 2 0 21 0 0 := R (by decide)
lemma m2vq : M 2 2 1 0 0 0 2 0 21 0 1 := R (by decide)
lemma m2vr : M 2 2 2 0 0 0 2 0 21 0 0 := K 2 0 0 m2vp m2vq
lemma m2vs : M 2 2 4 0 0 2 2 0 21 0 0 := K 2 0 0 m2vr (N 0 21 0 2 o3)
lemma m2vt : M 2 4 4 0 4 2 3 0 21 0 0 := J 2 0 0 m2vs (N 0 21 2 0 (U o2y))
lemma m2vu : M 2 2 1 0 0 0 2 0 23 0 0 := R (by decide)
lemma m2vv : M 2 2 1 0 0 0 2 0 23 0 1 := R (by decide)
lemma m2vw : M 2 2 2 0 0 0 2 0 23 0 0 := K 2 0 0 m2vu m2vv
lemma m2vx : M 2 2 4 0 1 1 2 0 23 0 0 := K 2 0 0 m2vw (N 0 23 0 2 o9)
lemma m2vy : M 2 4 4 0 4 1 4 0 23 0 0 := J 1 0 0 m2vx (N 0 23 2 0 (U o2k))
lemma m2vz : M 4 4 4 0 4 3 7 0 21 0 0 := I 4 0 0 m2vt m2vy
lemma m2w0 : M 7 4 4 1 3 5 11 0 18 0 0 := I 3 1 0 m2vo m2vz
lemma m2w1 : M 7 4 9 3 9 10 9 0 18 0 0 := K 9 1 2 m2w0 (N 0 18 0 4 (U (V o1x6)))
lemma m2w2 : M 7 9 9 7 20 6 22 0 18 0 0 := J 6 3 4 m2w1 (N 0 18 4 0 (U o1xb))
lemma m2w3 : M 13 9 9 13 14 12 40 0 12 0 0 := I 14 6 7 m2vh m2w2
lemma m2w4 : M 13 18 9 25 35 0 75 0 12 0 0 := J 0 13 12 m2w3 (N 0 12 9 0 (U (V o1xk)))
lemma m2w5 : M 13 18 19 60 60 0 40 0 12 0 0 := K 40 25 35 m2w4 (N 0 12 0 9 (V (U o1yj)))
lemma m2w6 : M 25 18 19 99 21 0 107 0 0 0 0 := I 21 39 60 m2v5 m2w5
lemma m2w7 : M 25 18 38 206 31 0 0 0 0 0 0 := K 0 99 107 m2w6 (N 0 0 0 19 (U (V o1zr)))
lemma leaf74 : Aug 18 29 38 239 0 0 0 := (U (combine (by decide) m2ug m2w7))
lemma o1zs : Aug 2 3 5 1 3 2 2 := Z 2 0 1 (V of) on7
lemma o1zt : Aug 5 5 7 3 2 10 10 := Z 10 2 1 (V (U ofm)) (V (U oou))
lemma o1zu : Aug 5 5 5 0 5 9 11 := X 5 0 0 oxo o8q
lemma o1zv : Aug 5 5 8 1 8 16 8 := Z 8 1 0 (V (U o1oa)) (V o1zu)
lemma o1zw : Aug 5 5 7 4 8 8 5 := Z 5 1 3 (V (U o1oa)) (U (V (U oqk)))
lemma o1zx : Aug 5 7 10 7 11 15 5 := Z 5 3 4 (V ol4) (V o1zw)
lemma o1zy : Aug 4 5 5 0 10 4 8 := Z 8 0 0 (V (U o1v)) (V (U o17c))
lemma o1zz : Aug 5 5 8 2 8 13 8 := Z 8 0 2 (V (U o1zy)) (V (U o1u5))
lemma o200 : Aug 5 5 8 3 7 9 9 := Z 9 2 1 (U (V (U o2h))) o1y0
lemma o201 : Aug 5 8 10 5 22 17 5 := Z 5 2 3 (V (U o1zz)) (V (U o200))
lemma o202 : Aug 5 10 15 12 33 10 10 := Z 10 7 5 (V o1zx) (V o201)
lemma o203 : Aug 2 5 6 0 13 2 4 := Z 4 0 0 (V o7y) (V odw)
lemma o204 : Aug 5 5 6 0 11 13 5 := Y 13 0 0 (U o203) (U oxz)
lemma o205 : Aug 5 5 7 0 11 17 5 := Z 5 0 0 (V (U ost)) o204
lemma o206 : Aug 5 7 7 0 14 8 17 := Z 17 0 0 (V (U o1dj)) (V o205)
lemma o207 : Aug 3 5 7 4 11 4 0 := Z 0 2 2 (V (U oko)) (V og0)
lemma o208 : Aug 5 7 7 7 7 5 8 := Z 8 4 3 (V (U o207)) (V (U o1hj))
lemma o209 : Aug 7 7 10 7 16 22 7 := Z 7 0 7 (V (U o206)) (U (V (U o208)))
lemma o20a : Aug 3 3 3 0 3 3 3 := Z 3 0 0 (V (U o1a)) (U (V (U o3o)))
lemma o20b : Aug 3 4 5 3 5 0 3 := Z 3 0 3 (V (U o48)) (V o43)
lemma o20c : Aug 3 5 7 0 19 4 4 := Z 4 0 0 (V (U o7y)) oqa
lemma o20d : Aug 5 7 7 0 14 6 19 := Z 19 0 0 (V (U o20c)) (V (U o1v9))
lemma o20e : Aug 3 5 7 0 18 6 3 := Z 3 0 0 (V (U o1x8)) (V o7m)
lemma o20f : Aug 4 5 7 0 18 8 4 := Z 4 0 0 (V (U or4)) (V (U o1eu))
lemma o20g : Aug 5 7 7 0 14 7 18 := Z 18 0 0 (V (U o20e)) (V (U o20f))
lemma o20h : Aug 7 7 10 7 14 24 7 := Z 7 0 7 (V (U o20g)) (U (V (U o1sg)))
lemma o20i : Aug 5 6 6 4 6 6 9 := Z 9 2 2 (V (U o1uq)) (V (U o1uq))
lemma o20j : Aug 6 6 10 5 12 23 5 := Z 5 1 4 (V (U o13x)) (V (U o20i))
lemma o20k : Aug 4 6 8 3 12 12 3 := Z 3 1 2 (V (U o1wc)) (V (U o11y))
lemma o20l : Aug 4 4 6 0 7 11 4 := Z 4 0 0 (V (U ofs)) (V (U os1))
lemma o20m : Aug 4 6 6 1 10 5 10 := Z 10 1 0 (V (U otf)) (V o20l)
lemma o20n : Aug 6 6 8 5 10 15 6 := Z 6 1 4 (V (U o20m)) (V (U o1vq))
lemma o20o : Aug 6 8 10 8 27 9 7 := Z 7 3 5 (V (U o20k)) (V (U o20n))
lemma o20p : Aug 6 10 14 13 50 12 4 := Z 4 5 8 (V (U o20j)) (V o20o)
lemma o20q : Aug 3 5 7 2 16 2 3 := Z 3 1 1 (V (U ofl)) (V okk)
lemma o20r : Aug 5 7 8 4 15 3 14 := Z 14 2 2 (V (U o20q)) (V o88)
lemma o20s : Aug 4 5 7 2 9 4 8 := Z 8 1 1 (V (U o8d)) (V oha)
lemma o20t : Aug 4 5 7 2 9 11 3 := Z 3 1 1 (V (U ofd)) (V (U o1bg))
lemma o20u : Aug 5 7 8 4 15 11 7 := Z 7 2 2 (V (U o20s)) (V (U o20t))
lemma o20v : Aug 7 8 10 8 14 21 11 := Z 11 4 4 (V (U o20r)) (V (U o20u))
lemma o20w : Aug 5 7 8 4 11 7 13 := Z 13 2 2 (V (U o133)) (V (U o1a8))
lemma o20x : Aug 7 8 10 8 14 26 7 := Z 7 4 4 (V (U o20w)) (V (U o20w))
lemma o20y : Aug 8 10 14 16 47 18 6 := Z 6 8 8 (V (U o20v)) (V (U o20x))
lemma o20z : Aug 10 14 14 29 30 10 34 := Z 34 13 16 (V (U o20p)) (V (U o20y))
lemma o210 : Aug 3 4 7 3 3 8 1 := Z 1 1 2 (V oct) (V om)
lemma o211 : Aug 3 7 7 3 6 4 8 := Z 8 0 3 (V o1jq) (V o210)
lemma o212 : Aug 3 4 7 0 11 11 1 := Z 1 0 0 (V (U oi7)) (V o4o)
lemma o213 : Aug 3 7 7 0 14 4 11 := Z 11 0 0 (V o1jq) (V o212)
lemma o214 : Aug 7 7 7 0 9 14 26 := Y 14 0 0 (U o213) (U o1sd)
lemma o215 : Aug 7 7 10 3 18 34 6 := Z 6 3 0 (V (U o211)) (V (U o214))
lemma o216 : Aug 5 7 7 3 15 4 13 := Z 13 1 2 (V (U o1vi)) (V (U o1uj))
lemma o217 : Aug 7 7 10 13 8 14 5 := Z 5 3 10 (V (U o216)) (U (V (U o13j)))
lemma o218 : Aug 7 10 14 16 48 11 5 := Z 5 3 13 (V (U o215)) (V (U o217))
lemma o219 : Aug 4 6 8 2 15 6 8 := Z 8 1 1 (V o1cc) (V oto)
lemma o21a : Aug 4 6 6 2 14 4 6 := Z 6 1 1 (V (U osz)) (V (U osz))
lemma o21b : Aug 6 6 8 4 7 13 12 := Z 12 2 2 (V (U osp)) (V (U o21a))
lemma o21c : Aug 6 8 10 6 13 20 11 := Z 11 2 4 (V (U o219)) (V o21b)
lemma o21d : Aug 4 5 8 1 19 9 3 := Z 3 0 1 (V (U o1eu)) (V (U oaa))
lemma o21e : Aug 5 8 8 2 18 6 18 := Z 18 1 1 (V (U o21d)) (V (U o21d))
lemma o21f : Aug 4 5 8 4 14 4 3 := Z 3 2 2 (V (U oky)) (V (U oky))
lemma o21g : Aug 5 8 8 6 14 5 12 := Z 12 2 4 (V (U o1fc)) (V (U o21f))
lemma o21h : Aug 8 8 10 8 11 30 12 := Z 12 2 6 (V (U o21e)) (V (U o21g))
lemma o21i : Aug 8 10 14 14 50 23 5 := Z 5 6 8 (V (U o21c)) (V (U o21h))
lemma o21j : Aug 10 14 15 30 34 10 34 := Z 34 16 14 (V (U o218)) (V (U o21i))
lemma o21k : Aug 3 3 4 0 2 5 4 := Z 4 0 0 (V (U o5m)) o5j
lemma o21l : Aug 3 4 5 0 9 6 2 := Z 2 0 0 (V (U o2z)) (V (U o21k))
lemma o21m : Aug 3 5 7 0 18 2 6 := Z 6 0 0 (V (U odu)) (V o21l)
lemma o21n : Aug 5 7 7 0 10 10 18 := Z 18 0 0 (V (U o21m)) (V (U o20f))
lemma o21o : Aug 7 7 10 4 19 30 6 := Z 6 0 4 (V (U o21n)) (V (U o1he))
lemma o21p : Aug 3 4 5 4 2 1 2 := Z 2 1 3 (V (U or)) (V o43)
lemma o21q : Aug 3 5 7 5 10 2 0 := Z 0 1 4 (V (U ofl)) (V o21p)
lemma o21r : Aug 4 5 7 5 10 6 0 := Z 0 2 3 (V (U o121)) (V (U o1ok))
lemma o21s : Aug 5 7 7 10 8 0 5 := Z 5 5 5 (V (U o21q)) (V (U o21r))
lemma o21t : Aug 7 7 10 13 10 12 5 := Z 5 3 10 (V (U o1w0)) (U (V (U o21s)))
lemma o21u : Aug 7 10 14 17 42 11 6 := Z 6 4 13 (V (U o21o)) (V (U o21t))
lemma o21v : Aug 4 5 6 1 12 7 4 := Z 4 1 0 (V (U ofc)) (V (U o1b2))
lemma o21w : Aug 5 6 8 3 11 9 10 := Z 10 1 2 (V (U o21v)) (V (U oqr))
lemma o21x : Aug 6 8 10 7 16 20 7 := Z 7 3 4 (V (U o21w)) (V (U o1rt))
lemma o21y : Aug 4 5 8 1 16 13 2 := Z 2 0 1 (V (U oft)) (V (U oub))
lemma o21z : Aug 4 5 8 2 15 6 5 := Z 5 0 2 (V (U o1oh)) (V (U oky))
lemma o220 : Aug 5 8 8 3 19 7 14 := Z 14 1 2 (V (U o21y)) (V (U o21z))
lemma o221 : Aug 4 5 8 1 14 13 3 := Z 3 0 1 (V (U o1b5)) (V (U oaa))
lemma o222 : Aug 4 5 8 6 9 2 3 := Z 3 1 5 (V o6l) (V org)
lemma o223 : Aug 5 8 8 7 15 6 8 := Z 8 1 6 (V (U o221)) (V (U o222))
lemma o224 : Aug 8 8 10 10 13 22 12 := Z 12 3 7 (V (U o220)) (V (U o223))
lemma o225 : Aug 8 10 14 17 42 19 6 := Z 6 7 10 (V (U o21x)) (V (U o224))
lemma o226 : Aug 10 14 15 34 30 12 25 := Z 25 17 17 (V (U o21u)) (V (U o225))
lemma o227 : Aug 14 15 20 64 22 59 0 := Z 0 30 34 (V (U o21j)) (V (U o226))
lemma m2w8 : M 2 1 3 0 1 2 0 1 0 2 0 := Q (by decide)
lemma m2w9 : M 2 2 1 0 0 1 0 1 0 3 0 := R (by decide)
lemma m2wa : M 1 2 2 0 2 0 0 1 0 3 1 := P (by decide)
lemma m2wb : M 2 2 2 0 2 1 0 1 0 3 1 := I 2 0 0 m2wa (N 1 1 3 1 (V o4))
lemma m2wc : M 2 2 3 0 2 2 0 1 0 3 0 := K 0 0 0 m2w9 m2wb
lemma m2wd : M 2 3 3 0 3 2 0 1 0 2 0 := J 2 0 0 m2w8 m2wc
lemma m2we : M 2 5 3 0 3 2 0 1 0 0 0 := J 2 0 0 mnb m2wd
lemma m2wf : M 3 2 2 1 0 0 2 1 2 0 1 := K 2 0 1 m6b (N 1 2 0 2 (U (V (U oh))))
lemma m2wg : M 3 2 3 1 0 0 2 1 2 0 0 := K 2 0 1 m6a m2wf
lemma m2wh : M 3 5 3 1 2 0 8 1 2 0 0 := J 0 1 0 m2wg (N 1 2 2 0 (U o7k))
lemma m2wi : M 5 5 3 1 2 2 8 1 0 0 0 := I 2 0 1 m2we m2wh
lemma m2wj : M 2 2 4 0 0 4 0 1 0 0 3 := K 0 0 0 mnn m18d
lemma m2wk : M 2 5 4 0 4 4 1 1 0 0 3 := J 4 0 0 m2wj (N 1 0 2 3 o7c)
lemma m2wl : M 5 5 4 2 2 6 7 1 0 0 3 := I 2 0 2 m2wk (N 1 2 0 3 (V o7h))
lemma m2wm : M 5 5 7 3 4 8 6 1 0 0 0 := K 6 1 2 m2wi m2wl
lemma m2wn : M 1 2 3 0 2 0 0 1 0 5 0 := P (by decide)
lemma m2wo : M 5 2 3 1 1 2 3 1 0 5 0 := I 1 0 1 m2wn (N 1 1 5 0 (U (V o68)))
lemma m2wp : M 2 1 3 0 0 1 1 1 0 7 0 := Q (by decide)
lemma m2wq : M 2 2 1 0 0 0 2 1 0 8 0 := R (by decide)
lemma m2wr : M 2 1 2 1 0 0 0 1 0 8 1 := Q (by decide)
lemma m2ws : M 2 1 2 0 0 1 1 1 0 9 1 := Q (by decide)
lemma m2wt : M 2 2 2 1 0 0 1 1 0 8 1 := J 0 1 0 m2wr m2ws
lemma m2wu : M 2 2 3 1 0 0 1 1 0 8 0 := K 1 0 1 m2wq m2wt
lemma m2wv : M 2 3 3 1 0 0 2 1 0 7 0 := J 0 0 1 m2wp m2wu
lemma m2ww : M 5 3 3 1 0 2 8 1 0 7 0 := I 0 1 0 m2wv (N 1 2 7 0 o7k)
lemma m2wx : M 5 5 3 2 1 1 11 1 0 5 0 := J 1 1 1 m2wo m2ww
lemma m2wy : M 5 5 7 3 2 8 10 1 0 5 0 := K 10 2 1 m2wx (N 1 0 5 3 (V (U oou)))
lemma m2wz : M 5 10 7 6 6 5 16 1 0 0 0 := J 5 3 3 m2wm m2wy
lemma m2x0 : M 2 5 2 1 1 1 1 1 0 0 7 := J 1 0 1 m18n (N 1 0 2 7 (V o1g))
lemma m2x1 : M 5 5 2 2 0 2 8 1 0 0 7 := I 0 1 1 m2x0 (N 1 2 0 7 (V (U om2)))
lemma m2x2 : M 2 2 1 0 0 0 2 1 0 0 11 := R (by decide)
lemma m2x3 : M 2 2 3 0 0 0 2 1 0 0 11 := K 2 0 0 m2x2 m21m
lemma m2x4 : M 2 2 5 0 0 0 2 1 0 0 9 := K 2 0 0 m18q m2x3
lemma m2x5 : M 5 2 5 0 0 5 6 1 0 0 9 := I 0 0 0 m2x4 (N 1 2 0 9 (U o3z))
lemma m2x6 : M 5 5 5 0 8 5 10 1 0 0 9 := J 5 0 0 m2x5 (N 1 0 2 9 (U (V oxp)))
lemma m2x7 : M 5 5 7 2 8 7 8 1 0 0 7 := K 8 2 0 m2x1 m2x6
lemma m2x8 : M 5 10 7 4 16 5 18 1 0 0 7 := J 5 2 2 m2x7 (N 1 0 5 7 (U o1u1))
lemma m2x9 : M 5 10 14 10 22 10 12 1 0 0 0 := K 12 6 4 m2wz m2x8
lemma m2xa : M 3 2 3 1 1 1 1 1 0 10 0 := I 1 0 1 m2cg (N 1 1 10 0 o1g)
lemma m2xb : M 3 3 1 0 0 1 3 1 0 12 0 := R (by decide)
lemma m2xc : M 2 1 2 0 1 1 0 1 0 12 1 := Q (by decide)
lemma m2xd : M 2 1 2 0 1 1 0 1 0 13 1 := Q (by decide)
lemma m2xe : M 2 1 2 0 0 1 1 1 0 14 1 := Q (by decide)
lemma m2xf : M 2 2 2 0 1 1 1 1 0 13 1 := J 1 0 0 m2xd m2xe
lemma m2xg : M 2 3 2 0 2 1 1 1 0 12 1 := J 1 0 0 m2xc m2xf
lemma m2xh : M 3 3 2 0 2 1 3 1 0 12 1 := I 2 0 0 m2xg (N 1 2 12 1 (V o1k))
lemma m2xi : M 3 3 3 0 2 2 3 1 0 12 0 := K 3 0 0 m2xb m2xh
lemma m2xj : M 3 5 3 1 3 1 4 1 0 10 0 := J 1 1 0 m2xa m2xi
lemma m2xk : M 5 5 3 2 2 3 6 1 0 10 0 := I 2 1 1 m2xj (N 1 3 10 0 (V o1zs))
lemma m2xl : M 5 5 7 3 10 7 5 1 0 10 0 := K 5 2 1 m2xk (N 1 0 10 3 (U (V (U o1ac))))
lemma m2xm : M 2 2 5 0 1 2 2 1 0 15 0 := K 2 0 0 md1 (N 1 0 15 2 o15)
lemma m2xn : M 5 2 5 0 1 8 5 1 0 15 0 := I 1 0 0 m2xm (N 1 2 15 0 (U og4))
lemma m2xo : M 5 1 5 0 0 8 3 1 0 17 0 := Q (by decide)
lemma m2xp : M 1 2 2 0 0 0 0 1 0 18 0 := P (by decide)
lemma m2xq : M 2 2 2 0 0 0 2 1 0 18 0 := I 0 0 0 m2xp (N 1 1 18 0 o1)
lemma m2xr : M 2 2 5 0 2 1 2 1 0 18 0 := K 2 0 0 m2xq (N 1 0 18 2 (U o15))
lemma m2xs : M 5 2 5 0 2 8 4 1 0 18 0 := I 2 0 0 m2xr (N 1 2 18 0 (U o6t))
lemma m2xt : M 5 3 5 0 2 8 7 1 0 17 0 := J 8 0 0 m2xo m2xs
lemma m2xu : M 5 5 5 0 3 8 12 1 0 15 0 := J 8 0 0 m2xn m2xt
lemma m2xv : M 5 5 7 2 5 8 10 1 0 15 0 := K 10 0 2 m2xu (N 1 0 15 5 (U (V (U o2h))))
lemma m2xw : M 5 10 7 5 15 5 15 1 0 10 0 := J 5 3 2 m2xl m2xv
lemma m2xx : M 5 10 14 10 34 10 10 1 0 10 0 := K 10 5 5 m2xw (N 1 0 10 7 (V o1u2))
lemma m2xy : M 5 20 14 20 56 0 22 1 0 0 0 := J 0 10 10 m2x9 m2xx
lemma m2xz : M 2 3 3 0 3 2 0 1 0 0 14 := I 3 0 0 m22d (N 1 1 0 14 (V o1a))
lemma m2y0 : M 2 5 3 0 4 2 2 1 0 0 14 := J 2 0 0 m2xz (N 1 0 3 14 o15)
lemma m2y1 : M 5 5 3 1 3 5 6 1 0 0 14 := I 3 0 1 m2y0 (N 1 2 0 14 (V osc))
lemma m2y2 : M 2 5 4 0 7 2 2 1 0 0 17 := J 2 0 0 m29z (N 1 0 4 17 (U oq))
lemma m2y3 : M 5 5 4 3 4 4 4 1 0 0 17 := I 4 0 3 m2y2 (N 1 2 0 17 (V ocl))
lemma m2y4 : M 5 5 7 4 7 9 3 1 0 0 14 := K 3 1 3 m2y1 m2y3
lemma m2y5 : M 5 10 7 7 9 6 13 1 0 0 14 := J 6 4 3 m2y4 (N 1 0 5 14 o1zt)
lemma m2y6 : M 3 5 4 1 4 2 5 1 0 0 21 := J 2 0 1 m2nu (N 1 0 3 21 (U o68))
lemma m2y7 : M 5 5 4 1 4 4 10 1 0 0 21 := I 4 1 0 m2y6 (N 1 3 0 21 (V oki))
lemma m2y8 : M 1 2 2 0 0 0 0 1 0 0 25 := P (by decide)
lemma m2y9 : M 2 2 2 0 0 0 2 1 0 0 25 := I 0 0 0 m2y8 (N 1 1 0 25 o1)
lemma m2ya : M 2 2 4 0 0 0 2 1 0 0 25 := K 2 0 0 m2y9 m13m
lemma m2yb : M 2 5 4 0 6 0 5 1 0 0 25 := J 0 0 0 m2ya (N 1 0 2 25 ox)
lemma m2yc : M 5 5 4 1 5 3 10 1 0 0 25 := I 5 0 1 m2yb (N 1 2 0 25 (V okq))
lemma m2yd : M 5 5 8 2 9 7 9 1 0 0 21 := K 9 1 1 m2y7 m2yc
lemma m2ye : M 5 10 8 3 25 6 17 1 0 0 21 := J 6 2 1 m2yd (N 1 0 5 21 (U o1zv))
lemma m2yf : M 5 10 15 10 34 12 10 1 0 0 14 := K 10 7 3 m2y5 m2ye
lemma m2yg : M 5 20 15 22 67 0 20 1 0 0 14 := J 0 10 12 m2yf (N 1 0 10 14 o202)
lemma m2yh : M 5 20 29 42 123 0 0 1 0 0 0 := K 0 20 22 m2xy m2yg
lemma m2yi : M 1 3 3 1 0 0 0 0 0 0 0 := P (by decide)
lemma m2yj : M 2 2 1 0 0 0 2 0 1 1 1 := R (by decide)
lemma m2yk : M 2 2 2 0 0 1 2 0 1 1 1 := K 2 0 0 m2yj (N 0 1 1 2 (V (U o4)))
lemma m2yl : M 2 2 3 0 0 2 2 0 1 1 0 := K 2 0 0 (N 0 1 1 0 (V (U o4))) m2yk
lemma m2ym : M 2 3 3 0 1 2 2 0 1 0 0 := J 2 0 0 mmk m2yl
lemma m2yn : M 3 3 3 1 0 2 2 0 0 0 0 := I 0 1 0 m2yi m2ym
lemma m2yo : M 3 5 3 1 0 2 6 0 0 0 0 := J 2 1 0 m2yn (N 0 0 3 0 (U o3r))
lemma m2yp : M 3 5 7 2 7 3 5 0 0 0 0 := K 5 1 1 m2yo (N 0 0 0 3 (V ojt))
lemma m2yq : M 2 2 1 0 1 0 0 0 3 0 0 := R (by decide)
lemma m2yr : M 1 2 2 0 1 1 0 0 4 0 1 := P (by decide)
lemma m2ys : M 2 2 2 0 1 2 0 0 3 0 1 := I 1 0 0 m2oc m2yr
lemma m2yt : M 2 2 3 0 2 2 0 0 3 0 0 := K 0 0 0 m2yq m2ys
lemma m2yu : M 2 2 1 0 1 0 0 0 5 0 0 := R (by decide)
lemma m2yv : M 1 2 2 0 1 1 0 0 5 0 1 := P (by decide)
lemma m2yw : M 1 2 2 0 1 1 0 0 6 0 1 := P (by decide)
lemma m2yx : M 2 2 2 0 1 2 0 0 5 0 1 := I 1 0 0 m2yv m2yw
lemma m2yy : M 2 2 3 0 2 2 0 0 5 0 0 := K 0 0 0 m2yu m2yx
lemma m2yz : M 4 2 3 0 2 4 0 0 3 0 0 := I 2 0 0 m2yt m2yy
lemma m2z0 : M 4 5 3 1 3 3 5 0 3 0 0 := J 3 0 1 m2yz (N 0 3 2 0 (U (V o5t)))
lemma m2z1 : M 4 5 7 3 6 9 3 0 3 0 0 := K 3 1 2 m2z0 (N 0 3 0 3 (V o1ba))
lemma m2z2 : M 7 5 7 5 4 12 8 0 0 0 0 := I 4 2 3 m2yp m2z1
lemma m2z3 : M 7 10 7 9 8 8 20 0 0 0 0 := J 8 5 4 m2z2 (N 0 0 5 0 (U o1uk))
lemma m2z4 : M 7 10 14 16 24 15 13 0 0 0 0 := K 13 9 7 m2z3 (N 0 0 0 7 (V o209))
lemma m2z5 : M 1 2 3 0 2 1 0 0 7 0 0 := P (by decide)
lemma m2z6 : M 2 2 1 0 1 0 0 0 8 0 0 := R (by decide)
lemma m2z7 : M 2 2 2 0 1 2 0 0 8 0 1 := I 1 0 0 m2on m2ou
lemma m2z8 : M 2 2 3 0 2 2 0 0 8 0 0 := K 0 0 0 m2z6 m2z7
lemma m2z9 : M 3 2 3 0 2 3 0 0 7 0 0 := I 2 0 0 m2z5 m2z8
lemma m2za : M 3 5 3 0 5 3 3 0 7 0 0 := J 3 0 0 m2z9 (N 0 7 2 0 o20a)
lemma m2zb : M 3 5 7 3 10 6 0 0 7 0 0 := K 0 0 3 m2za (N 0 7 0 3 (V o20b))
lemma m2zc : M 2 1 3 0 1 2 0 0 10 0 0 := Q (by decide)
lemma m2zd : M 1 2 2 1 0 0 0 0 10 1 1 := P (by decide)
lemma m2ze : M 2 2 2 1 0 0 1 0 10 1 1 := I 0 1 0 m2zd m23m
lemma m2zf : M 2 2 3 1 0 1 1 0 10 1 0 := K 1 0 1 (N 0 10 1 0 (V (U o4))) m2ze
lemma m2zg : M 2 4 3 2 1 0 2 0 10 1 0 := J 0 1 1 m2zf (N 0 10 3 0 o1g)
lemma m2zh : M 2 5 3 2 2 0 2 0 10 0 0 := J 0 0 2 m2zc m2zg
lemma m2zi : M 2 2 2 0 0 1 2 0 12 0 1 := K 2 0 0 m1iy (N 0 12 0 2 (V (U o4)))
lemma m2zj : M 2 2 3 0 0 1 2 0 12 0 0 := K 2 0 0 m1ix m2zi
lemma m2zk : M 2 5 3 1 3 0 4 0 12 0 0 := J 0 0 1 m2zj (N 0 12 2 0 o1y)
lemma m2zl : M 4 5 3 3 1 0 6 0 10 0 0 := I 1 2 1 m2zh m2zk
lemma m2zm : M 4 5 7 4 9 1 5 0 10 0 0 := K 5 3 1 m2zl (N 0 10 0 3 (V o6l))
lemma m2zn : M 7 5 7 7 6 7 5 0 7 0 0 := I 6 3 4 m2zb m2zm
lemma m2zo : M 7 10 7 7 12 7 24 0 7 0 0 := J 7 7 0 m2zn (N 0 7 5 0 (U o20d))
lemma m2zp : M 7 10 14 14 26 14 17 0 7 0 0 := K 17 7 7 m2zo (N 0 7 0 7 (V o20h))
lemma m2zq : M 14 10 14 30 10 29 30 0 0 0 0 := I 10 16 14 m2z4 m2zp
lemma m2zr : M 14 20 14 59 20 0 64 0 0 0 0 := J 0 30 29 m2zq (N 0 0 10 0 (U o20z))
lemma m2zs : M 14 20 29 123 42 0 0 0 0 0 0 := K 0 59 64 m2zr (N 0 0 0 14 (V o227))
lemma leaf76 : Aug 19 20 29 167 0 0 0 := (combine (by decide) m2yh m2zs)

/-- A checked endpoint remembers the exact complex tangent statement. -/
structure Entry where
  a : ℕ
  b : ℕ
  c : ℕ
  r : ℕ
  spans : CriticalTensor.Spans a b c r
  guard : 3 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ r = a*b*c ⌈/⌉ (a+b+c-2)

def entries : List Entry := [
  ⟨5,8,8,17, zero_iff_spans.mp leaf1, by decide⟩,
  ⟨5,12,14,29, zero_iff_spans.mp leaf3, by decide⟩,
  ⟨5,23,23,54, zero_iff_spans.mp leaf4, by decide⟩,
  ⟨6,7,9,19, zero_iff_spans.mp leaf5, by decide⟩,
  ⟨6,8,11,23, zero_iff_spans.mp leaf6, by decide⟩,
  ⟨6,21,22,59, zero_iff_spans.mp leaf8, by decide⟩,
  ⟨7,8,9,23, zero_iff_spans.mp leaf9, by decide⟩,
  ⟨7,17,17,52, zero_iff_spans.mp leaf10, by decide⟩,
  ⟨7,29,33,100, zero_iff_spans.mp leaf14, by decide⟩,
  ⟨8,16,20,61, zero_iff_spans.mp leaf17, by decide⟩,
  ⟨8,23,26,87, zero_iff_spans.mp leaf18, by decide⟩,
  ⟨8,29,31,109, zero_iff_spans.mp leaf19, by decide⟩,
  ⟨9,16,20,67, zero_iff_spans.mp leaf20, by decide⟩,
  ⟨9,30,30,121, zero_iff_spans.mp leaf23, by decide⟩,
  ⟨10,14,16,59, zero_iff_spans.mp leaf25, by decide⟩,
  ⟨10,25,29,117, zero_iff_spans.mp leaf30, by decide⟩,
  ⟨10,29,35,141, zero_iff_spans.mp leaf32, by decide⟩,
  ⟨11,13,15,58, zero_iff_spans.mp leaf33, by decide⟩,
  ⟨11,17,17,74, zero_iff_spans.mp leaf35, by decide⟩,
  ⟨12,23,25,119, zero_iff_spans.mp leaf38, by decide⟩,
  ⟨12,30,37,173, zero_iff_spans.mp leaf40, by decide⟩,
  ⟨13,24,26,133, zero_iff_spans.mp leaf44, by decide⟩,
  ⟨14,15,25,101, zero_iff_spans.mp leaf48, by decide⟩,
  ⟨14,23,24,131, zero_iff_spans.mp leaf52, by decide⟩,
  ⟨14,28,38,191, zero_iff_spans.mp leaf54, by decide⟩,
  ⟨14,29,35,187, zero_iff_spans.mp leaf55, by decide⟩,
  ⟨15,26,28,163, zero_iff_spans.mp leaf56, by decide⟩,
  ⟨16,22,34,171, zero_iff_spans.mp leaf58, by decide⟩,
  ⟨16,27,29,179, zero_iff_spans.mp leaf61, by decide⟩,
  ⟨16,28,29,183, zero_iff_spans.mp leaf62, by decide⟩,
  ⟨17,21,35,176, zero_iff_spans.mp leaf64, by decide⟩,
  ⟨17,24,35,193, zero_iff_spans.mp leaf66, by decide⟩,
  ⟨18,19,29,155, zero_iff_spans.mp leaf69, by decide⟩,
  ⟨18,20,26,151, zero_iff_spans.mp leaf71, by decide⟩,
  ⟨18,29,38,239, zero_iff_spans.mp leaf74, by decide⟩,
  ⟨19,20,29,167, zero_iff_spans.mp leaf76, by decide⟩]

def formats : List (ℕ × ℕ × ℕ × ℕ) := entries.map fun p => (p.a,p.b,p.c,p.r)

theorem spans_of_mem {a b c r : ℕ} (m : (a,b,c,r) ∈ formats) : CriticalTensor.Spans a b c r := by
  obtain ⟨⟨a',b',c',r',h,_⟩,_,eq⟩ := List.mem_map.mp m
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  exact h

theorem rank_of_mem {a b c r : ℕ} (m : (a,b,c,r) ∈ formats) :
    Arxiv.«0805.3777».IsGenericRank [a,b,c] r := by
  obtain ⟨⟨a',b',c',r',h,ha,hab,hbc,hr⟩,_,eq⟩ := List.mem_map.mp m
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
  exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness ha hab hbc hr h

end AOPRecords

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R3.H2 := by
  intro a b c r m
  exact AOPRecords.spans_of_mem m
