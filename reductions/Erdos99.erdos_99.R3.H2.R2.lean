import OMAReductions.R_Erdos99_erdos_99_R3

/-! A two-stage planar perturbation when the diameter is unique. -/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped Topology InnerProductSpace ENNReal

namespace OMA.R_Erdos99_erdos_99_R3_H2_R2

private theorem planar_dist_sq (a b : (EuclideanSpace ℝ (Fin 2))) :
    dist a b ^ 2 = (a 0-b 0)^2+(a 1-b 1)^2 := by
  rw [dist_eq_norm,EuclideanSpace.norm_eq,Real.sq_sqrt (by positivity),Fin.sum_univ_two]
  simp only [PiLp.sub_apply,Real.norm_eq_abs,sq_abs]

private theorem coordinates (p q : (EuclideanSpace ℝ (Fin 2))) (positive : 0<dist p q) :
    ∃ X Y : (EuclideanSpace ℝ (Fin 2)) → ℝ, Y p=Y q ∧
      ∀ a b, dist a b^2=(X a-X b)^2+(Y a-Y b)^2 := by
  let d := dist p q
  let u := p 0-q 0
  let v := p 1-q 1
  let X (a : (EuclideanSpace ℝ (Fin 2))) := (u*a 0+v*a 1)/d
  let Y (a : (EuclideanSpace ℝ (Fin 2))) := (u*a 1-v*a 0)/d
  have sq : d^2=u^2+v^2 := planar_dist_sq p q
  refine ⟨X,Y,?_,?_⟩
  · dsimp [Y]
    congr 1
    dsimp [u,v]
    ring
  · intro a b
    rw [planar_dist_sq]
    dsimp only [X,Y]
    field_simp [show d≠0 from positive.ne']
    linear_combination ((a 0-b 0)^2+(a 1-b 1)^2)*sq

private theorem tag_values (x : ℝ) : ((⌊x⌋%2 : ℤ) : ℝ)=0 ∨ ((⌊x⌋%2 : ℤ) : ℝ)=1 := by
  have lower := Int.emod_nonneg ⌊x⌋ (by decide : (2:ℤ) ≠ 0)
  have upper := Int.emod_lt_of_pos ⌊x⌋ (by decide : 0<(2:ℤ))
  have cases' : ⌊x⌋%2=0 ∨ ⌊x⌋%2=1 := by omega
  rcases cases' with h | h
  · left
    simp [h]
  · right
    simp [h]

private theorem tag_next (x : ℝ) : ((⌊x+1⌋%2 : ℤ) : ℝ)=1-((⌊x⌋%2 : ℤ) : ℝ) := by
  rw [Int.floor_add_one]
  exact_mod_cast (show (⌊x⌋+1)%2=1-⌊x⌋%2 by omega)

private theorem tag_difference_le (x y : ℝ) : (((⌊x⌋%2 : ℤ) : ℝ)-((⌊y⌋%2 : ℤ) : ℝ))^2 ≤ 1 := by
  rcases tag_values x with hx | hx <;> rcases tag_values y with hy | hy <;>
    norm_num [hx,hy]

private theorem tag_unit (x y : ℝ) (unit : (x-y)^2=1) :
    (((⌊x⌋%2 : ℤ) : ℝ)-((⌊y⌋%2 : ℤ) : ℝ))^2=1 := by
  rw [pow_two,mul_self_eq_one_iff] at unit
  rcases unit with forward | backward
  · rw [show x=y+1 by linarith,tag_next]
    rcases tag_values y with h | h <;> norm_num [h]
  · rw [show y=x+1 by linarith,tag_next]
    rcases tag_values x with h | h <;> norm_num [h]

/-- A finite unit-separated planar configuration with a unique diameter
greater than one admits a strictly smaller diameter. -/
theorem improves_unique_diameter (A : Finset (EuclideanSpace ℝ (Fin 2))) {p q : (EuclideanSpace ℝ (Fin 2))}
    (hp : p∈A) (_hq : q∈A) (diameter : dist p q=diam (A:Set (EuclideanSpace ℝ (Fin 2))))
    (large : 1<diam (A:Set (EuclideanSpace ℝ (Fin 2))))
    (sep : ∀ a∈A, ∀ b∈A, a≠b → 1≤dist a b)
    (unique : ∀ a∈A, ∀ b∈A, dist a b=diam (A:Set (EuclideanSpace ℝ (Fin 2))) →
      (a=p ∧ b=q) ∨ (a=q ∧ b=p)) :
    ∃ B : Finset (EuclideanSpace ℝ (Fin 2)), B.card=A.card ∧
      (∀ a∈B, ∀ b∈B, a≠b → 1≤dist a b) ∧ diam (B:Set (EuclideanSpace ℝ (Fin 2)))<diam (A:Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  let d := diam (A:Set (EuclideanSpace ℝ (Fin 2)))
  have dp : 0<d := (by norm_num : (0:ℝ)<1).trans large
  obtain ⟨X,Y,parallel,coords⟩ := coordinates p q (by rwa [diameter])
  let base (l : ℝ) (a b : (EuclideanSpace ℝ (Fin 2))) :=
    (X a-X b)^2+(l*(Y a-Y b))^2
  have preserveOtherDiameters :
      ∀ᶠ l : ℝ in 𝓝[>] (1:ℝ), ∀ a∈A, ∀ b∈A,
        dist a b=d ∨ base l a b<d^2 := by
    apply (Finset.eventually_all A).2
    intro a ha
    apply (Finset.eventually_all A).2
    intro b hb
    by_cases eq : dist a b=d
    · exact Filter.Eventually.of_forall fun l => Or.inl eq
    · have le := dist_le_diam_of_mem A.finite_toSet.isBounded ha hb
      have lt : dist a b<d := lt_of_le_of_ne le eq
      have small : base 1 a b<d^2 := by
        dsimp [base]
        rw [one_mul,←coords]
        gcongr
      have cont : Continuous (fun l => base l a b) := by
        dsimp [base]
        fun_prop
      have lim : Tendsto (fun l => base l a b) (𝓝[>] (1:ℝ)) (𝓝 (base 1 a b)) :=
        cont.continuousAt.continuousWithinAt
      exact ((tendsto_order.1 lim).2 _ small).mono fun l h => Or.inr h
  have scaleAbove : ∀ᶠ l : ℝ in 𝓝[>] (1:ℝ), 1<l := self_mem_nhdsWithin
  obtain ⟨l,hl,scaleKeep⟩ := (scaleAbove.and preserveOtherDiameters).exists
  have scaleGain : 0<l^2-1 := by nlinarith only [hl,sq_nonneg (l-1)]
  have slack {a b : (EuclideanSpace ℝ (Fin 2))} (ha : a∈A) (hb : b∈A) (ne : a≠b)
      (notHorizontal : ¬(dist a b=1 ∧ Y a=Y b)) : 1<base l a b := by
    have distance := sep a ha b hb ne
    have offset :
        base l a b = dist a b^2+(l^2-1)*(Y a-Y b)^2 := by
      rw [coords]
      dsimp [base]
      ring
    rw [offset]
    rcases lt_or_eq_of_le distance with lt | eq
    · have interval : (1:ℝ)<dist a b^2 := by nlinarith only [lt,sq_nonneg (dist a b-1)]
      exact interval.trans_le (le_add_of_nonneg_right (mul_nonneg scaleGain.le (sq_nonneg _)))
    · rw [←eq,one_pow]
      have yne : Y a≠Y b := fun h => notHorizontal ⟨eq.symm,h⟩
      have yPos : 0<(Y a-Y b)^2 :=
        sq_pos_of_ne_zero (sub_ne_zero.mpr yne)
      linarith only [mul_pos scaleGain yPos]
  let tag (x : ℝ) : ℝ := ((⌊x⌋%2 : ℤ) : ℝ)
  let bent (t : ℝ) (a b : (EuclideanSpace ℝ (Fin 2))) :=
    (Real.cos t*(X a-X b))^2+
      (l*(Y a-Y b)+Real.sin t*(tag (X a)-tag (X b)))^2
  have bendAtZero (a b : (EuclideanSpace ℝ (Fin 2))) : bent 0 a b=base l a b := by simp [bent,base]
  have bendLimit (a b : (EuclideanSpace ℝ (Fin 2))) :
      Tendsto (fun t => bent t a b) (𝓝[>] (0:ℝ)) (𝓝 (base l a b)) := by
    have cont : Continuous (fun t => bent t a b) := by
      dsimp [bent]
      fun_prop
    rw [←bendAtZero]
    exact cont.continuousAt.continuousWithinAt
  have keepPairs : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),
      ∀ a∈A, ∀ b∈A, (dist a b=d ∨ bent t a b<d^2) ∧
        (a=b ∨ (dist a b=1 ∧ Y a=Y b) ∨ 1<bent t a b) := by
    apply (Finset.eventually_all A).2
    intro a ha
    apply (Finset.eventually_all A).2
    intro b hb
    have upper : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), dist a b=d ∨ bent t a b<d^2 := by
      rcases scaleKeep a ha b hb with eq | lt
      · exact Filter.Eventually.of_forall fun _ => Or.inl eq
      · exact ((tendsto_order.1 (bendLimit a b)).2 _ lt).mono fun _ h => Or.inr h
    have lower : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),
        a=b ∨ (dist a b=1 ∧ Y a=Y b) ∨ 1<bent t a b := by
      by_cases same : a=b
      · exact Filter.Eventually.of_forall fun _ => Or.inl same
      · by_cases unit : dist a b=1 ∧ Y a=Y b
        · exact Filter.Eventually.of_forall fun _ => Or.inr (Or.inl unit)
        · exact ((tendsto_order.1 (bendLimit a b)).1 _ (slack ha hb same unit)).mono
            fun _ h => Or.inr (Or.inr h)
    exact upper.and lower
  have angles : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0<t ∧ t<Real.pi :=
    Ioo_mem_nhdsGT Real.pi_pos
  obtain ⟨t,⟨tpos,tlt⟩,keep⟩ := (angles.and keepPairs).exists
  have sinPos : 0<Real.sin t := Real.sin_pos_of_pos_of_lt_pi tpos tlt
  have unitCase {a b : (EuclideanSpace ℝ (Fin 2))} (unit : dist a b=1) (horizontal : Y a=Y b) :
      bent t a b=1 := by
    have xsq : (X a-X b)^2=1 := by
      have h := coords a b
      simpa [unit,horizontal] using h.symm
    have parity : (tag (X a)-tag (X b))^2=1 := tag_unit _ _ xsq
    simp only [bent,horizontal,sub_self,mul_zero,zero_add,mul_pow,xsq,parity,mul_one]
    exact Real.cos_sq_add_sin_sq t
  have diameterCase {a b : (EuclideanSpace ℝ (Fin 2))} (ha : a∈A) (hb : b∈A) (eq : dist a b=d) :
      bent t a b<d^2 := by
    have horizontal : Y a=Y b := by
      rcases unique a ha b hb eq with ⟨ha,hb⟩ | ⟨ha,hb⟩
      · rw [ha,hb]
        exact parallel
      · rw [ha,hb]
        exact parallel.symm
    have xsq : (X a-X b)^2=d^2 := by
      have h := coords a b
      simpa [eq,horizontal] using h.symm
    have tagSmall : (tag (X a)-tag (X b))^2<d^2 :=
      (tag_difference_le _ _).trans_lt (by nlinarith only [large,sq_nonneg (d-1)])
    simp only [bent,horizontal,sub_self,mul_zero,zero_add,mul_pow,xsq]
    have less := mul_lt_mul_of_pos_left tagSmall (pow_pos sinPos 2)
    have circle := congrArg (fun w : ℝ => w*d^2) (Real.cos_sq_add_sin_sq t)
    linarith only [less,circle]
  let f (a : (EuclideanSpace ℝ (Fin 2))) : (EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2
    ![Real.cos t*X a, l*Y a+Real.sin t*tag (X a)]
  have distMoved (a b : (EuclideanSpace ℝ (Fin 2))) : dist (f a) (f b)^2=bent t a b := by
    rw [planar_dist_sq]
    dsimp [f,bent]
    ring
  have separated {a b : (EuclideanSpace ℝ (Fin 2))} (ha : a∈A) (hb : b∈A) (ne : a≠b) :
      1≤dist (f a) (f b) := by
    have lower := (keep a ha b hb).2
    have square : 1≤bent t a b := by
      rcases lower with same | unit | greater
      · exact (ne same).elim
      · exact (unitCase unit.1 unit.2).ge
      · exact greater.le
    rw [←distMoved] at square
    by_contra! small
    have impossible : dist (f a) (f b)^2<(1:ℝ)^2 := by gcongr
    rw [one_pow] at impossible
    exact impossible.not_ge square
  have shortened {a b : (EuclideanSpace ℝ (Fin 2))} (ha : a∈A) (hb : b∈A) :
      dist (f a) (f b)<d := by
    have upper := (keep a ha b hb).1
    have square : bent t a b<d^2 := upper.elim (diameterCase ha hb) id
    rw [←distMoved] at square
    by_contra! prior
    have impossible : d^2≤dist (f a) (f b)^2 := by gcongr
    exact square.not_ge impossible
  let B := A.image f
  have inj : Set.InjOn f A := by
    intro a ha b hb eq
    by_contra ne
    have unit := separated ha hb ne
    rw [eq,dist_self] at unit
    norm_num at unit
  refine ⟨B,Finset.card_image_of_injOn inj,?_,?_⟩
  · intro a ha b hb ne
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    exact separated hx hy (fun eq => ne (congrArg f eq))
  · have ne : B.Nonempty := ⟨f p,Finset.mem_image_of_mem f hp⟩
    obtain ⟨a,ha,b,hb,eq⟩ := OMA.R_Erdos99_erdos_99_R3.exists_dist_eq_diam B ne
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    exact eq ▸ shortened hx hy

/-- The diameter lower bound in the sparse-contact step gives the
strict size condition for every configuration with at least five points. -/
theorem improves_unique_diameter_of_card (A : Finset (EuclideanSpace ℝ (Fin 2))) {p q : (EuclideanSpace ℝ (Fin 2))}
    (hp : p∈A) (hq : q∈A) (diameter : dist p q=diam (A:Set (EuclideanSpace ℝ (Fin 2))))
    (five : 5≤A.card)
    (lower : Real.sqrt (A.card:ℝ)-1≤diam (A:Set (EuclideanSpace ℝ (Fin 2))))
    (sep : ∀ a∈A, ∀ b∈A, a≠b → 1≤dist a b)
    (unique : ∀ a∈A, ∀ b∈A, dist a b=diam (A:Set (EuclideanSpace ℝ (Fin 2))) →
      (a=p ∧ b=q) ∨ (a=q ∧ b=p)) :
    ∃ B : Finset (EuclideanSpace ℝ (Fin 2)), B.card=A.card ∧
      (∀ a∈B, ∀ b∈B, a≠b → 1≤dist a b) ∧ diam (B:Set (EuclideanSpace ℝ (Fin 2)))<diam (A:Set (EuclideanSpace ℝ (Fin 2))) := by
  apply improves_unique_diameter A hp hq diameter _ sep unique
  by_contra! small
  have cast_five : (5:ℝ)≤A.card := by exact_mod_cast five
  have root : Real.sqrt (A.card:ℝ)≤2 := by linarith
  have square : Real.sqrt (A.card:ℝ)^2≤(2:ℝ)^2 := by gcongr
  rw [Real.sq_sqrt (Nat.cast_nonneg _)] at square
  norm_num at square
  linarith


/-- Diameters that share an endpoint. -/
def H1 : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset E, A.card = n →
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) → (∃ p ∈ A, ∃ q ∈ A, dist p q = 1) →
    Real.sqrt (n : ℝ) - 1 ≤ diam (A : Set E) →
    diam (A : Set E) ≤ Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) + 3 →
    (∑ p ∈ A, (volume (Metric.ball p (1 / Real.sqrt 3) ∩
        ⋂ q ∈ A.erase p, {x : E | dist x p < dist x q})).toReal ≤
      Real.pi / 4 * (diam (A : Set E) + 2 / Real.sqrt 3) ^ 2) →
    (∀ p ∈ A, (∀ q ∈ A, q ≠ p → 2 / Real.sqrt 3 ≤ dist p q) →
        (volume (Metric.ball p (1 / Real.sqrt 3) ∩
          ⋂ q ∈ A.erase p, {x : E | dist x p < dist x q})).toReal = Real.pi / 3) →
    (∀ p ∈ A, (A.filter (fun q => dist p q = 1)).card ≤ 5) →
    (∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A, ∀ s ∈ A, dist p q = 1 → dist r s = 1 →
      p ≠ r → p ≠ s → q ≠ r → q ≠ s → Disjoint (segment ℝ p q) (segment ℝ r s)) →
    ((A ×ˢ A).filter (fun z => dist z.1 z.2 = diam (A : Set E))).card ≤ 2 * n →
    (∀ v : E → E,
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
      ∃ p ∈ A, ∃ q ∈ A, dist p q = diam (A : Set E) ∧ 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
    (∃ p ∈ A, ∃ q ∈ A, dist p q = diam (A : Set E) ∧
      (∃ u ∈ A, dist p u = 1) ∧ (∃ w ∈ A, dist q w = 1)) →
    (¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
    ((A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)).card < 3 * n →
    (∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, q ≠ r ∧
      dist p q = diam (A : Set E) ∧ dist p r = diam (A : Set E)) →
    ∃ B : Finset E, B.card = n ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧
      diam (B : Set E) < diam (A : Set E)

/-- At least two diameters with disjoint endpoints. -/
def H2 : Prop :=
  let E := EuclideanSpace ℝ (Fin 2)
  ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset E, A.card = n →
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) → (∃ p ∈ A, ∃ q ∈ A, dist p q = 1) →
    Real.sqrt (n : ℝ) - 1 ≤ diam (A : Set E) →
    diam (A : Set E) ≤ Real.sqrt (2 * Real.sqrt 3 / Real.pi * (n : ℝ)) + 3 →
    (∑ p ∈ A, (volume (Metric.ball p (1 / Real.sqrt 3) ∩
        ⋂ q ∈ A.erase p, {x : E | dist x p < dist x q})).toReal ≤
      Real.pi / 4 * (diam (A : Set E) + 2 / Real.sqrt 3) ^ 2) →
    (∀ p ∈ A, (∀ q ∈ A, q ≠ p → 2 / Real.sqrt 3 ≤ dist p q) →
        (volume (Metric.ball p (1 / Real.sqrt 3) ∩
          ⋂ q ∈ A.erase p, {x : E | dist x p < dist x q})).toReal = Real.pi / 3) →
    (∀ p ∈ A, (A.filter (fun q => dist p q = 1)).card ≤ 5) →
    (∀ p ∈ A, ∀ q ∈ A, ∀ r ∈ A, ∀ s ∈ A, dist p q = 1 → dist r s = 1 →
      p ≠ r → p ≠ s → q ≠ r → q ≠ s → Disjoint (segment ℝ p q) (segment ℝ r s)) →
    ((A ×ˢ A).filter (fun z => dist z.1 z.2 = diam (A : Set E))).card ≤ 2 * n →
    (∀ v : E → E,
      (∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
      ∃ p ∈ A, ∃ q ∈ A, dist p q = diam (A : Set E) ∧ 0 ≤ ⟪p - q, v p - v q⟫_ℝ) →
    (∃ p ∈ A, ∃ q ∈ A, dist p q = diam (A : Set E) ∧
      (∃ u ∈ A, dist p u = 1) ∧ (∃ w ∈ A, dist q w = 1)) →
    (¬ ∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1) →
    ((A ×ˢ A).filter (fun z => dist z.1 z.2 = 1)).card < 3 * n →
    (¬ (∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, q ≠ r ∧
      dist p q = diam (A : Set E) ∧ dist p r = diam (A : Set E))) →
    (∃ p ∈ A, ∃ q ∈ A, dist p q = diam (A : Set E) ∧
      ∃ a ∈ A, ∃ b ∈ A, dist a b = diam (A : Set E) ∧
        ¬ ((a=p ∧ b=q) ∨ (a=q ∧ b=p))) →
    ∃ B : Finset E, B.card = n ∧
      (∀ p ∈ B, ∀ q ∈ B, p ≠ q → 1 ≤ dist p q) ∧
      diam (B : Set E) < diam (A : Set E)

theorem main : H1 → H2 → OMA.R_Erdos99_erdos_99_R3.H2 := by
  intro h1 h2
  filter_upwards [h1,h2,Filter.eventually_ge_atTop 5] with n high low large
  intro A card sep min1 diaLower diaUpper volumeBound isolated degree planar
    diamCount firstOrder contactDiam triangle sparse
  classical
  have nonempty : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨p,hp,q,hq,eq⟩ := OMA.R_Erdos99_erdos_99_R3.exists_dist_eq_diam A nonempty
  by_cases unique : ∀ a∈A, ∀ b∈A, dist a b=diam (A:Set (EuclideanSpace ℝ (Fin 2))) →
      (a=p ∧ b=q) ∨ (a=q ∧ b=p)
  · have lower : Real.sqrt (A.card:ℝ)-1≤diam (A:Set (EuclideanSpace ℝ (Fin 2))) := by
      simpa only [card] using diaLower
    simpa only [card] using
      improves_unique_diameter_of_card A hp hq eq (by omega) lower sep unique
  by_cases shared : ∃ a∈A, ∃ b∈A, ∃ c∈A, b≠c ∧
      dist a b=diam (A:Set (EuclideanSpace ℝ (Fin 2))) ∧
      dist a c=diam (A:Set (EuclideanSpace ℝ (Fin 2)))
  · exact high A card sep min1 diaLower diaUpper volumeBound isolated degree planar
      diamCount firstOrder contactDiam triangle sparse shared
  have different : ∃ a∈A, ∃ b∈A, dist a b=diam (A:Set (EuclideanSpace ℝ (Fin 2))) ∧
      ¬ ((a=p ∧ b=q) ∨ (a=q ∧ b=p)) := by
    by_contra no
    apply unique
    intro a ha b hb hab
    by_contra other
    exact no ⟨a,ha,b,hb,hab,other⟩
  exact low A card sep min1 diaLower diaUpper volumeBound isolated degree planar
    diamCount firstOrder contactDiam triangle sparse shared ⟨p,hp,q,hq,eq,different⟩

end OMA.R_Erdos99_erdos_99_R3_H2_R2
