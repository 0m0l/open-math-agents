import OMAReductions.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_realExp_of_realSchanuelConjecture_R2_H4_R1

-- Step TarskiExponentialFunctionProblem.isDecidable_completeTheory_realExp_of_realSchanuelConjecture.R2.H4.R1.H2: hypothesis H2 of reduction TarskiExponentialFunctionProblem.isDecidable_completeTheory_realExp_of_realSchanuelConjecture.R2.H4.R1
-- Credit: @bigdegenenergy
--
-- Write F = system s, in the variables x, and G = system (graph (p, s)), in the variables (y, x).
-- Row 0 of G is  -1 + y * p(x).  Row k + 1 of G is row k of F, and it does not use y.
-- Let w be in the kernel of DG at the point (p(x)⁻¹, x), and let w' be w without its first entry.
-- Rows k + 1 give DF(x) w' = 0, so w' = 0 because DF(x) is injective.
-- Row 0 then gives p(x) * w 0 = 0, so w 0 = 0 because p(x) ≠ 0.
-- So DG is injective. An injective endomorphism of a finite-dimensional space is a unit.

/-! The Jacobian of the graph system `(y * p(x) - 1, F(x))` at `(p(x)⁻¹, x)` is invertible. -/

noncomputable section

namespace OMA.TarskiGraphJac

abbrev Factor : Type := Bool × ℕ
abbrev Mon : Type := ℤ × List Factor
abbrev Poly : Type := List Mon

def bump (v : Factor) : Factor := (v.1, v.2.succ)
def shiftMon (m : Mon) : Mon := (m.1, m.2.map bump)
def timesNew (m : Mon) : Mon := (m.1, (false, 0) :: m.2.map bump)
def graph (u : Poly × List Poly) : List Poly :=
  (((-1, []) : Mon) :: u.1.map timesNew) :: u.2.map (List.map shiftMon)

def coord {n : ℕ} (x : Fin n → ℝ) (i : ℕ) : ℝ :=
  if h : i < n then x ⟨i, h⟩ else 0

def factor {n : ℕ} (x : Fin n → ℝ) (v : Factor) : ℝ :=
  if v.1 then Real.exp (coord x v.2) else coord x v.2

def mon {n : ℕ} (x : Fin n → ℝ) (m : Mon) : ℝ :=
  (m.1 : ℝ) * (m.2.map (factor x)).prod

def value {n : ℕ} (p : Poly) (x : Fin n → ℝ) : ℝ := (p.map (mon x)).sum

def system (s : List Poly) (x : Fin s.length → ℝ) (j : Fin s.length) : ℝ :=
  value (s.get j) x

def point (p : Poly) (s : List Poly) (x : Fin s.length → ℝ) (t : ℝ) :
    Fin (graph (p, s)).length → ℝ :=
  fun i => Nat.casesOn (motive := fun _ => ℝ) i.val t (coord x)

-- Differentiability

theorem coord_of_lt {n : ℕ} (x : Fin n → ℝ) {i : ℕ} (h : i < n) : coord x i = x ⟨i, h⟩ := by
  unfold coord
  exact dif_pos h

theorem coord_of_not_lt {n : ℕ} (x : Fin n → ℝ) {i : ℕ} (h : ¬ i < n) : coord x i = 0 := by
  unfold coord
  exact dif_neg h

theorem differentiable_coord {n : ℕ} (i : ℕ) :
    Differentiable ℝ (fun x : Fin n → ℝ => coord x i) := by
  by_cases h : i < n
  · have e : (fun x : Fin n → ℝ => coord x i) = fun x => x ⟨i, h⟩ :=
      funext fun x => coord_of_lt x h
    rw [e]
    exact fun x => (hasFDerivAt_apply (𝕜 := ℝ) (⟨i, h⟩ : Fin n) x).differentiableAt
  · have e : (fun x : Fin n → ℝ => coord x i) = fun _ => (0 : ℝ) :=
      funext fun x => coord_of_not_lt x h
    rw [e]
    exact differentiable_const _

theorem differentiable_factor {n : ℕ} (v : Factor) :
    Differentiable ℝ (fun x : Fin n → ℝ => factor x v) := by
  by_cases h : v.1 = true
  · have e : (fun x : Fin n → ℝ => factor x v) = fun x => Real.exp (coord x v.2) :=
      funext fun x => if_pos h
    rw [e]
    exact (differentiable_coord v.2).exp
  · have e : (fun x : Fin n → ℝ => factor x v) = fun x => coord x v.2 :=
      funext fun x => if_neg h
    rw [e]
    exact differentiable_coord v.2

theorem differentiable_factors {n : ℕ} (l : List Factor) :
    Differentiable ℝ (fun x : Fin n → ℝ => (l.map (factor x)).prod) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    exact differentiable_const _
  | cons v l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (differentiable_factor v).mul ih

theorem differentiable_mon {n : ℕ} (m : Mon) :
    Differentiable ℝ (fun x : Fin n → ℝ => mon x m) :=
  (differentiable_const (m.1 : ℝ)).mul (differentiable_factors m.2)

theorem differentiable_mons {n : ℕ} (p : Poly) :
    Differentiable ℝ (fun x : Fin n → ℝ => (p.map (mon x)).sum) := by
  induction p with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact differentiable_const _
  | cons m p ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (differentiable_mon m).add ih

theorem differentiable_value {n : ℕ} (p : Poly) :
    Differentiable ℝ (fun x : Fin n → ℝ => value p x) :=
  differentiable_mons p

-- The old variables inside the new ones

/-- Drop the first entry. -/
def tail {n m : ℕ} (hm : m = n + 1) (z : Fin m → ℝ) : Fin n → ℝ :=
  fun i => z ⟨i.val + 1, by have := i.isLt; omega⟩

/-- `tail` as a continuous linear map. -/
def tailL {n m : ℕ} (hm : m = n + 1) : (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin n =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ)
      (⟨i.val + 1, by have := i.isLt; omega⟩ : Fin m)

theorem tailL_apply {n m : ℕ} (hm : m = n + 1) (z : Fin m → ℝ) : tailL hm z = tail hm z := by
  rfl

theorem coord_tail {n m : ℕ} (hm : m = n + 1) (z : Fin m → ℝ) (i : ℕ) :
    coord (tail hm z) i = coord z (i + 1) := by
  by_cases h : i < n
  · have h' : i + 1 < m := by omega
    rw [coord_of_lt _ h, coord_of_lt _ h']
    rfl
  · have h' : ¬ i + 1 < m := by omega
    rw [coord_of_not_lt _ h, coord_of_not_lt _ h']

theorem factor_bump {n m : ℕ} (hm : m = n + 1) (z : Fin m → ℝ) (v : Factor) :
    factor z (bump v) = factor (tail hm z) v := by
  rcases v with ⟨b, k⟩
  show (if b = true then Real.exp (coord z (k + 1)) else coord z (k + 1)) =
    (if b = true then Real.exp (coord (tail hm z) k) else coord (tail hm z) k)
  rw [coord_tail hm z k]

theorem prod_bump {n m : ℕ} (hm : m = n + 1) (z : Fin m → ℝ) (l : List Factor) :
    ((l.map bump).map (factor z)).prod = (l.map (factor (tail hm z))).prod := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    simp only [List.map_cons, List.prod_cons, ih, factor_bump hm z v]

theorem mon_shiftMon {n m : ℕ} (hm : m = n + 1) (z : Fin m → ℝ) (q : Mon) :
    mon z (shiftMon q) = mon (tail hm z) q := by
  show (q.1 : ℝ) * ((q.2.map bump).map (factor z)).prod =
    (q.1 : ℝ) * (q.2.map (factor (tail hm z))).prod
  rw [prod_bump hm z]

theorem factor_new {m : ℕ} (z : Fin m → ℝ) : factor z ((false, 0) : Factor) = coord z 0 := by
  rfl

theorem mon_timesNew {n m : ℕ} (hm : m = n + 1) (z : Fin m → ℝ) (q : Mon) :
    mon z (timesNew q) = coord z 0 * mon (tail hm z) q := by
  show (q.1 : ℝ) * ((((false, 0) : Factor) :: q.2.map bump).map (factor z)).prod =
    coord z 0 * ((q.1 : ℝ) * (q.2.map (factor (tail hm z))).prod)
  rw [List.map_cons, List.prod_cons, prod_bump hm z, factor_new]
  ring

theorem sum_shiftMon {n m : ℕ} (hm : m = n + 1) (z : Fin m → ℝ) (q : Poly) :
    ((q.map shiftMon).map (mon z)).sum = (q.map (mon (tail hm z))).sum := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    simp only [List.map_cons, List.sum_cons, ih, mon_shiftMon hm z a]

theorem sum_timesNew {n m : ℕ} (hm : m = n + 1) (z : Fin m → ℝ) (q : Poly) :
    ((q.map timesNew).map (mon z)).sum = coord z 0 * (q.map (mon (tail hm z))).sum := by
  induction q with
  | nil => simp
  | cons a q ih =>
    simp only [List.map_cons, List.sum_cons, ih, mon_timesNew hm z a, mul_add]

theorem value_shift {n m : ℕ} (hm : m = n + 1) (z : Fin m → ℝ) (q : Poly) :
    value (q.map shiftMon) z = value q (tail hm z) :=
  sum_shiftMon hm z q

theorem mon_minus_one {m : ℕ} (z : Fin m → ℝ) : mon z ((-1, []) : Mon) = -1 := by
  simp [mon]

theorem value_head {n m : ℕ} (hm : m = n + 1) (z : Fin m → ℝ) (p : Poly) :
    value (((-1, []) : Mon) :: p.map timesNew) z = -1 + coord z 0 * value p (tail hm z) := by
  show ((((-1, []) : Mon) :: p.map timesNew).map (mon z)).sum =
    -1 + coord z 0 * (p.map (mon (tail hm z))).sum
  rw [List.map_cons, List.sum_cons, sum_timesNew hm z p, mon_minus_one]

-- The rows of the graph system

theorem graph_length (p : Poly) (s : List Poly) : (graph (p, s)).length = s.length + 1 := by
  simp [graph]

theorem get_graph_zero (p : Poly) (s : List Poly) (h : 0 < (graph (p, s)).length) :
    (graph (p, s)).get ⟨0, h⟩ = ((-1, []) : Mon) :: p.map timesNew := rfl

theorem get_graph_succ (p : Poly) (s : List Poly) (k : ℕ) (h : k + 1 < (graph (p, s)).length)
    (hk : k < s.length) :
    (graph (p, s)).get ⟨k + 1, h⟩ = (s.get ⟨k, hk⟩).map shiftMon := by
  show (s.map (List.map shiftMon)).get ⟨k, _⟩ = (s.get ⟨k, hk⟩).map shiftMon
  simp

theorem system_graph_zero (p : Poly) (s : List Poly) (hm : (graph (p, s)).length = s.length + 1)
    (h0 : 0 < (graph (p, s)).length) (z : Fin (graph (p, s)).length → ℝ) :
    system (graph (p, s)) z ⟨0, h0⟩ = -1 + z ⟨0, h0⟩ * value p (tailL hm z) := by
  show value ((graph (p, s)).get ⟨0, h0⟩) z = -1 + z ⟨0, h0⟩ * value p (tailL hm z)
  rw [tailL_apply, get_graph_zero, value_head hm z p, coord_of_lt z h0]

theorem system_graph_succ (p : Poly) (s : List Poly) (hm : (graph (p, s)).length = s.length + 1)
    (k : ℕ) (hk : k < s.length) (h : k + 1 < (graph (p, s)).length)
    (z : Fin (graph (p, s)).length → ℝ) :
    system (graph (p, s)) z ⟨k + 1, h⟩ = system s (tailL hm z) ⟨k, hk⟩ := by
  show value ((graph (p, s)).get ⟨k + 1, h⟩) z = value (s.get ⟨k, hk⟩) (tailL hm z)
  rw [tailL_apply, get_graph_succ p s k h hk, value_shift hm z]

theorem differentiable_system (s : List Poly) : Differentiable ℝ (system s) :=
  differentiable_pi.mpr fun j => differentiable_value (s.get j)

-- Derivatives, one row at a time

theorem fderiv_row {m n : ℕ} (Φ : (Fin m → ℝ) → (Fin n → ℝ)) (hΦ : Differentiable ℝ Φ)
    (z w : Fin m → ℝ) (j : Fin n) :
    fderiv ℝ (fun y => Φ y j) z w = (fderiv ℝ Φ z w) j := by
  have h1 := (hasFDerivAt_pi'.mp (hΦ z).hasFDerivAt) j
  exact DFunLike.congr_fun h1.fderiv w

theorem fderiv_graph_succ (p : Poly) (s : List Poly) (hm : (graph (p, s)).length = s.length + 1)
    (k : ℕ) (hk : k < s.length) (h : k + 1 < (graph (p, s)).length)
    (z w : Fin (graph (p, s)).length → ℝ) :
    (fderiv ℝ (system (graph (p, s))) z w) ⟨k + 1, h⟩ =
      (fderiv ℝ (system s) (tailL hm z) (tailL hm w)) ⟨k, hk⟩ := by
  have e1 := fderiv_row (system (graph (p, s))) (differentiable_system _) z w ⟨k + 1, h⟩
  have e2 := fderiv_row (system s) (differentiable_system s) (tailL hm z) (tailL hm w) ⟨k, hk⟩
  have hfun : (fun y => system (graph (p, s)) y ⟨k + 1, h⟩) =
      (fun y => system s y ⟨k, hk⟩) ∘ (tailL hm) :=
    funext fun y => system_graph_succ p s hm k hk h y
  have hrow : HasFDerivAt (fun y : Fin s.length → ℝ => system s y ⟨k, hk⟩)
      (fderiv ℝ (fun y : Fin s.length → ℝ => system s y ⟨k, hk⟩) (tailL hm z)) (tailL hm z) :=
    ((differentiable_value (s.get ⟨k, hk⟩)) (tailL hm z)).hasFDerivAt
  have hc := hrow.comp z (tailL hm).hasFDerivAt
  have mid : fderiv ℝ (fun y => system (graph (p, s)) y ⟨k + 1, h⟩) z w =
      fderiv ℝ (fun y => system s y ⟨k, hk⟩) (tailL hm z) (tailL hm w) := by
    rw [hfun]
    exact DFunLike.congr_fun hc.fderiv w
  exact e1.symm.trans (mid.trans e2)

theorem fderiv_graph_zero (p : Poly) (s : List Poly) (hm : (graph (p, s)).length = s.length + 1)
    (h0 : 0 < (graph (p, s)).length) (z w : Fin (graph (p, s)).length → ℝ)
    (hw : tailL hm w = 0) :
    (fderiv ℝ (system (graph (p, s))) z w) ⟨0, h0⟩ = value p (tailL hm z) * w ⟨0, h0⟩ := by
  have e1 := fderiv_row (system (graph (p, s))) (differentiable_system _) z w ⟨0, h0⟩
  have hfun : (fun y => system (graph (p, s)) y ⟨0, h0⟩) =
      fun y : Fin (graph (p, s)).length → ℝ => -1 + y ⟨0, h0⟩ * value p (tailL hm y) :=
    funext fun y => system_graph_zero p s hm h0 y
  have hproj : HasFDerivAt (fun y : Fin (graph (p, s)).length → ℝ => y ⟨0, h0⟩)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (graph (p, s)).length => ℝ) ⟨0, h0⟩) z :=
    hasFDerivAt_apply (𝕜 := ℝ) (⟨0, h0⟩ : Fin (graph (p, s)).length) z
  have hval : HasFDerivAt (fun y : Fin s.length → ℝ => value p y)
      (fderiv ℝ (fun y : Fin s.length → ℝ => value p y) (tailL hm z)) (tailL hm z) :=
    ((differentiable_value p) (tailL hm z)).hasFDerivAt
  have hv : HasFDerivAt (fun y : Fin (graph (p, s)).length → ℝ => value p (tailL hm y))
      ((fderiv ℝ (fun y : Fin s.length → ℝ => value p y) (tailL hm z)).comp (tailL hm)) z :=
    hval.comp z (tailL hm).hasFDerivAt
  have hhead : HasFDerivAt
      (fun y : Fin (graph (p, s)).length → ℝ => -1 + y ⟨0, h0⟩ * value p (tailL hm y))
      (z ⟨0, h0⟩ • ((fderiv ℝ (fun y : Fin s.length → ℝ => value p y) (tailL hm z)).comp (tailL hm)) +
        value p (tailL hm z) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (graph (p, s)).length => ℝ) ⟨0, h0⟩) z :=
    (hproj.mul hv).const_add (-1)
  have mid : fderiv ℝ (fun y => system (graph (p, s)) y ⟨0, h0⟩) z w =
      value p (tailL hm z) * w ⟨0, h0⟩ := by
    rw [hfun, hhead.fderiv]
    simp [hw]
  exact e1.symm.trans mid

-- Injectivity and the conclusion

theorem injective_fderiv_graph (p : Poly) (s : List Poly)
    (hm : (graph (p, s)).length = s.length + 1) (z : Fin (graph (p, s)).length → ℝ)
    (hinj : Function.Injective (fderiv ℝ (system s) (tail hm z)))
    (hp : value p (tail hm z) ≠ 0) :
    Function.Injective (fderiv ℝ (system (graph (p, s))) z) := by
  have hinj' : Function.Injective (fderiv ℝ (system s) (tailL hm z)) := by
    rw [tailL_apply]
    exact hinj
  have hp' : value p (tailL hm z) ≠ 0 := by
    rw [tailL_apply]
    exact hp
  refine (injective_iff_map_eq_zero (fderiv ℝ (system (graph (p, s))) z)).mpr ?_
  intro w hw
  have hA0 : fderiv ℝ (system s) (tailL hm z) (tailL hm w) = 0 := by
    funext k
    have h : k.val + 1 < (graph (p, s)).length := by have := k.isLt; omega
    have e := fderiv_graph_succ p s hm k.val k.isLt h z w
    rw [hw] at e
    exact e.symm
  have hTw : tailL hm w = 0 :=
    hinj' (hA0.trans (map_zero (fderiv ℝ (system s) (tailL hm z))).symm)
  have htw : tail hm w = 0 := by
    rw [← tailL_apply]
    exact hTw
  funext i
  obtain ⟨iv, hiv⟩ := i
  cases iv with
  | zero =>
    have e := fderiv_graph_zero p s hm hiv z w hTw
    rw [hw] at e
    have e' : value p (tailL hm z) * w ⟨0, hiv⟩ = 0 := e.symm
    exact (mul_eq_zero.mp e').resolve_left hp'
  | succ k =>
    have hk : k < s.length := by omega
    exact congrFun htw ⟨k, hk⟩

theorem isUnit_of_injective {m : ℕ} (L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    (h : Function.Injective L) : IsUnit L := by
  have hs : Function.Surjective (L : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) :=
    LinearMap.injective_iff_surjective.mp h
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨h, hs⟩

theorem isUnit_graph (p : Poly) (s : List Poly) (x : Fin s.length → ℝ)
    (hU : IsUnit (fderiv ℝ (system s) x)) (hp : value p x ≠ 0) :
    IsUnit (fderiv ℝ (system (graph (p, s))) (point p s x (value p x)⁻¹)) := by
  have hm : (graph (p, s)).length = s.length + 1 := graph_length p s
  have htail : tail hm (point p s x (value p x)⁻¹) = x := by
    funext i
    exact coord_of_lt x i.isLt
  apply isUnit_of_injective
  apply injective_fderiv_graph p s hm
  · rw [htail]
    exact (ContinuousLinearMap.isUnit_iff_bijective.mp hU).1
  · rw [htail]
    exact hp

end OMA.TarskiGraphJac

end

theorem OMA.solution : OMA.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_realExp_of_realSchanuelConjecture_R2_H4_R1.H2 :=
  fun p s x _ hU hp => OMA.TarskiGraphJac.isUnit_graph p s x hU hp
