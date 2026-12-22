import OMAStatements.S_mo_293544
import Mathlib

-- Problem: mo-293544
-- Upstream: https://mathoverflow.net/questions/293544
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_293544
open OMA.S_mo_293544 Filter Topology

noncomputable def ev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, x => c + x * ev cs x

lemma evAdd (p q : List ℤ) (x : ℝ) :
    ev (polyAdd p q) x = ev p x + ev q x := by
  induction p generalizing q with
  | nil => simp [polyAdd, ev]
  | cons c p ih =>
    cases q with
    | nil => simp [polyAdd, ev]
    | cons d q => simp [polyAdd, ev, ih]; ring

lemma evScale (p : List ℤ) (a : ℤ) (x : ℝ) :
    ev (p.map (fun b => a * b)) x = a * ev p x := by
  induction p with
  | nil => simp [ev]
  | cons c p ih => simp [ev, ih]; ring

lemma evMul (p q : List ℤ) (x : ℝ) :
    ev (polyMul p q) x = ev p x * ev q x := by
  induction p with
  | nil => simp [polyMul, ev]
  | cons c p ih =>
    cases p with
    | nil => simp [polyMul, ev, evScale]
    | cons d p =>
      rw [polyMul, evAdd, evScale, ev, ih, ev, ev, ev]
      ring

lemma evPow (a : ℕ) (x : ℝ) :
    ev (polyPow [-1, 1] a) x = (x - 1)^a := by
  induction a with
  | zero => simp [polyPow, ev]
  | succ a ih =>
    rw [polyPow, evMul, ih, pow_succ]
    simp [ev]
    ring

lemma evAppend (p : List ℤ) (c : ℤ) (x : ℝ) :
    ev (p ++ [c]) x = ev p x + x^p.length * c := by
  induction p with
  | nil => simp [ev]
  | cons d p ih => simp [ev, ih, pow_succ]; ring

lemma evRev (p : List ℤ) {x : ℝ} (hx : x ≠ 0) :
    x * ev p.reverse x = x^p.length * ev p x⁻¹ := by
  induction p with
  | nil => simp [ev]
  | cons c p ih =>
    rw [List.reverse_cons, evAppend, List.length_reverse, mul_add, ih,
      List.length_cons, ev, pow_succ]
    field_simp
    ring

lemma evCont (p : List ℤ) : Continuous (ev p) := by
  induction p with
  | nil => exact continuous_const
  | cons c p ih => exact continuous_const.add (continuous_id.mul ih)

lemma parity (a : ℕ) (R : List ℤ) (hn : polyEval R 1 ≠ 0)
    (hp : (polyMul (polyPow [-1, 1] a) R).reverse = polyMul (polyPow [-1, 1] a) R) :
    a % 2 = 0 := by
  let n := (polyMul (polyPow [-1, 1] a) R).length
  have he : (fun x : ℝ => x * ev R x) =ᶠ[𝓝[>] (1 : ℝ)]
      (fun x => x^n * (-x⁻¹)^a * ev R x⁻¹) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 1 < x at hx
    have h := evRev (polyMul (polyPow [-1, 1] a) R) (show x ≠ 0 by linarith)
    rw [hp, evMul, evMul, evPow, evPow,
      show x⁻¹ - 1 = (x - 1) * (-x⁻¹) by field_simp; ring, mul_pow] at h
    apply mul_left_cancel₀ (pow_ne_zero a (sub_ne_zero.mpr hx.ne'))
    unfold n
    linear_combination h
  have hc := evCont R
  have h₁ : ContinuousAt (fun x : ℝ => x * ev R x) 1 := by fun_prop (disch := norm_num)
  have h₂ : ContinuousAt (fun x : ℝ => x^n * (-x⁻¹)^a * ev R x⁻¹) 1 := by fun_prop (disch := norm_num)
  have hh := tendsto_nhds_unique (h₁.continuousWithinAt (s := Set.Ioi 1))
    ((h₂.continuousWithinAt (s := Set.Ioi 1)).tendsto.congr' he.symm)
  by_contra ha
  have ho : Odd a := Nat.odd_iff.mpr (by omega)
  simp [ho.neg_one_pow] at hh
  have hv : ev R 1 = (polyEval R 1 : ℝ) := by
    clear * - R
    induction R with
    | nil => simp [ev, polyEval]
    | cons c p ih => simp [ev, polyEval, ih]
  exact hn (by exact_mod_cast (show (polyEval R 1 : ℝ) = 0 by linarith))

lemma fs {n : ℕ} (f : Fin n → ℤ) : finSum f = ∑ i, f i := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, Fin.sum_univ_succ, ih]; rfl

variable {r m : ℕ}

lemma lin (M : Fin m → Fin r → ℤ) :
    matApply M = ⇑(Matrix.mulVecLin (Matrix.of M)) := by
  funext u i
  exact fs _

lemma inj (A : SymForm r) (B : SymForm m) (M : Fin m → Fin r → ℤ)
    (ha : IsNonDegenerate A) (hp : PreservesForm A B M) :
    Function.Injective (matApply M) := by
  intro u v h
  apply sub_eq_zero.mp
  apply ha
  intro w
  rw [← hp]
  have hz : matApply M (u - v) = 0 := by
    rw [lin] at h ⊢
    rw [map_sub, h, sub_self]
  simp [hz, formEval, fs]

lemma small (M : Fin m → Fin r → ℤ) (h : r < m) :
    ¬ Function.Surjective (matApply M) := by
  rw [lin]
  intro hs
  have hh := LinearMap.finrank_le_finrank_of_surjective hs
  simp only [Module.finrank_pi, Fintype.card_fin] at hh
  omega

lemma two (f : Fin 2 → ℤ) : finSum f = f 0 + f 1 := by
  simp [fs, Fin.sum_univ_two]

lemma detFormula (M : Fin 2 → Fin 2 → ℤ) : det2 M = M 0 0 * M 1 1 - M 0 1 * M 1 0 := rfl

lemma det (A B : SymForm 2) (M : Fin 2 → Fin 2 → ℤ)
    (hp : PreservesForm A B M) :
    det2 A.gram = det2 M * det2 M * det2 B.gram := by
  have h00 := hp ![1,0] ![1,0]
  have h01 := hp ![1,0] ![0,1]
  have h10 := hp ![0,1] ![1,0]
  have h11 := hp ![0,1] ![0,1]
  simp [formEval, matApply, two] at h00 h01 h10 h11
  change A.gram 0 0 * A.gram 1 1 - A.gram 0 1 * A.gram 1 0 = _
  rw [← h00, ← h01, ← h10, ← h11]
  simp only [detFormula]
  ring

lemma surj (M : Fin 2 → Fin 2 → ℤ) :
    Function.Surjective (matApply M) ↔ det2 M = 1 ∨ det2 M = -1 := by
  constructor
  · intro h
    obtain ⟨u, hu⟩ := h ![1,0]
    obtain ⟨v, hv⟩ := h ![0,1]
    have a := congrFun hu 0
    have b := congrFun hu 1
    have c := congrFun hv 0
    have d := congrFun hv 1
    simp [matApply, two] at a b c d
    apply Int.isUnit_iff.mp
    apply isUnit_iff_dvd_one.mpr
    refine ⟨u 0 * v 1 - u 1 * v 0, ?_⟩
    symm
    simp only [detFormula]
    linear_combination (M 1 0 * v 0 + M 1 1 * v 1) * a - (M 0 0 * v 0 + M 0 1 * v 1) * b + d
  · intro h y
    refine ⟨![det2 M * (M 1 1 * y 0 - M 0 1 * y 1),
      det2 M * (M 0 0 * y 1 - M 1 0 * y 0)], ?_⟩
    have hh : det2 M * det2 M = 1 := by rcases h with h | h <;> simp [h]
    simp only [detFormula] at hh
    funext i
    fin_cases i <;> simp [matApply, two, det2]
    · linear_combination y 0 * hh
    · linear_combination y 1 * hh

lemma blow (r : ℕ) : IsNonDegenerate (blowupForm r) := by
  intro u h
  funext i
  have hi := h (fun j => if i = j then 1 else 0)
  simp [formEval, fs, blowupForm, ← Fin.ext_iff, mul_ite] at hi
  split_ifs at hi <;> simpa using hi

lemma ident (u : Fin r → ℤ) : matApply (idMat r) u = u := by
  funext i
  simp [matApply, idMat, fs, ← Fin.ext_iff, ite_mul]

end OMA.Aux_mo_293544

open OMA.S_mo_293544 OMA.Aux_mo_293544

theorem OMA.solution : type_of% @OMA.S_mo_293544.main := by
  refine ⟨?_, ⟨?_, ?_, det, surj⟩, ⟨fun a R _ => parity a R, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro D
    have hs : Function.Surjective D.resS → Function.Surjective D.sp := by
      intro h y
      obtain ⟨x, rfl⟩ := h y
      exact ⟨_, D.comm x⟩
    exact ⟨hs, fun h hi => ⟨hi, hs h⟩⟩
  · exact fun _ _ A B M ha hp _ _ h => inj A B M ha hp h
  · exact fun _ _ => small
  · intro S r A m B M hr ha hm hp s
    have hi := inj A (B s) (M s) ha (hp s)
    rw [lin] at hi
    have hl := LinearMap.finrank_le_finrank_of_injective hi
    simp only [Module.finrank_pi, Fintype.card_fin] at hl
    have he := hm s
    have lt : r < m s := by omega
    exact ⟨lt, small _ lt⟩
  · intro r
    refine ⟨blow r, ?_, ?_, fun y => ⟨y, ident y⟩⟩
    · intro u v
      rw [ident, ident]
    · intro u v
      rw [ident, ident]
      exact id
  · intro u v
    norm_num [formEval, matApply, two, hypForm, hypForm4, twiceId2]
    ring
  · intro u v h
    funext i
    have hi := congrFun h i
    fin_cases i <;> norm_num [matApply, two, twiceId2] at hi ⊢ <;> omega
  · change ¬ Function.Surjective (matApply twiceId2)
    rw [surj]
    norm_num [detFormula, twiceId2]
