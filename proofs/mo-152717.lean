import OMAStatements.S_mo_152717
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open OMA.S_mo_152717

private theorem solutionFormula (p : List (ℝ × ℝ)) (x y : ℝ) :
    flow p x y = evolve x y (liftPath p) := by
  induction p generalizing x y with
  | nil => simp [flow,evolve,liftPath]
  | cons a p ih =>
    rw [flow,ih]
    simp only [evolve,liftPath,Prod.mk.injEq]
    constructor <;> ring

private noncomputable def loops (a b : ℝ) : ℕ → List (ℝ × ℝ)
  | 0 => []
  | n+1 => (a,0) :: (0,b) :: (-a,0) :: (0,-b) :: loops a b n

private theorem rectangles (a b ε : ℝ) (ha : |a| < ε) (hb : |b| < ε) (n : ℕ) :
    inside ε (loops a b n) 0 0 ∧ liftPath (loops a b n) = (0,0,n*a*b) := by
  have pos := (abs_nonneg a).trans_lt ha
  induction n with
  | zero => simp [loops,inside,liftPath,pos]
  | succ n ih =>
    constructor
    · simp [loops,inside,ha,hb,pos,ih.1]
    · simp [loops,liftPath,ih.2]
      <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_152717.main := by
  refine ⟨?_,?_,?_⟩
  · intro ε he z
    let a := ε/2
    have ha : 0 < a := by unfold a; positivity
    obtain ⟨n,hn⟩ := exists_nat_gt (|z| / (a*ε))
    have np : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
    let b := z / ((n:ℝ)*a)
    have hb : |b| < ε := by
      unfold b
      rw [abs_div,abs_of_pos (mul_pos np ha),div_lt_iff₀ (mul_pos np ha)]
      linarith [(div_lt_iff₀ (mul_pos ha he)).mp hn]
    obtain ⟨sm,eq⟩ := rectangles a b ε (by rw [abs_of_pos ha]; unfold a; linarith) hb n
    have e : (n : ℝ)*a*b = z := mul_div_cancel₀ _ (mul_pos np ha).ne'
    rw [e] at eq
    refine ⟨_,sm,eq,fun x y => ?_⟩
    simp [solutionFormula,eq,evolve]
  · intro x y
    exact ⟨(continuous_const.add continuous_fst).prodMk
      ((continuous_const.add (continuous_const.mul continuous_snd.fst)).add continuous_snd.snd),
        fun p => solutionFormula p x y⟩
  · intro p q
    induction p with
    | nil => simp [liftPath]
    | cons a p ih =>
      simp only [List.cons_append,liftPath,ih,Prod.mk.injEq]
      exact ⟨by ring, by ring, by ring⟩
