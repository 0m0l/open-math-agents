import OMAStatements.S_mo_335969
import Mathlib
open OMA.S_mo_335969
namespace Counter
abbrev D := Bool × Bool
def grade : D → Fin 3 := fun x => if x.2 then 2 else if x.1 then 1 else 0
def p : D →o Fin 3 := ⟨grade, by decide +revert⟩
def step (x : D) (q : Fin 3) : D := (x.1 || decide (q = 1), x.2 || decide (q = 2))
private theorem localAll (n : ℕ) : Local (diagrams p n) := by
  classical
  intro x q h
  let y (i : Fin (n+1)) : D := ((x i).1 || decide (∃ j ≤ i, q j = 1), (x i).2 || decide (q i = 2))
  have ym : Monotone y := by
    intro i k hik
    have hx := x.monotone hik
    have hq := q.monotone hik
    have ha : (∃ j ≤ i, q j = 1) → ∃ j ≤ k, q j = 1 := fun ⟨j,hj,e⟩ => ⟨j,hj.trans hik,e⟩
    have hb : q i = 2 → q k = 2 := by omega
    have h1 := Bool.le_iff_imp.mp hx.1
    have h2 := Bool.le_iff_imp.mp hx.2
    constructor <;> simp only [y, Bool.le_iff_imp, Bool.or_eq_true, decide_eq_true_eq]
    · exact Or.imp h1 ha
    · exact Or.imp h2 hb
  refine ⟨⟨y,ym⟩, ?_, ?_, ?_⟩
  · intro i
    constructor <;> simp [y, Bool.le_iff_imp] <;> tauto
  · apply DFunLike.ext
    intro i
    change p (y i) = q i
    change grade (y i) = q i
    have hi : grade (x i) ≤ q i := h i
    have ha : (∃ j ≤ i, q j = 1) → 1 ≤ q i := fun ⟨j,hj,e⟩ => e ▸ q.monotone hj
    have hb : q i = 1 → ∃ j ≤ i, q j = 1 := fun e => ⟨i,le_rfl,e⟩
    have calcGrade : ∀ (v : D) (t : Fin 3) (b : Bool), grade v ≤ t → (b = true → 1 ≤ t) → (t = 1 → b = true) → grade (v.1 || b, v.2 || decide (t = 2)) = t := by decide
    apply calcGrade (x i) (q i) (decide (∃ j ≤ i, q j = 1)) hi
    · intro hb'
      exact ha (by simpa using hb')
    · intro hq'
      simpa using hb hq'
  · intro z hx hz i
    have he (j) : grade (z j) = q j := DFunLike.congr_fun hz j
    have ha : (∃ j ≤ i, q j = 1) → (z i).1 = true := by
      rintro ⟨j,hj,e⟩
      have H := (he j).trans e
      have L := (z.monotone hj).1
      cases h1 : (z j).1 <;> cases h2 : (z j).2 <;> simp_all [grade,Bool.le_iff_imp]
    have hb : q i = 2 → (z i).2 = true := by
      intro e
      have H := (he i).trans e
      cases h1 : (z i).1 <;> cases h2 : (z i).2 <;> simp_all [grade]
    have h1 := (hx i).1
    have h2 := (hx i).2
    change y i ≤ z i
    have H1 := Bool.le_iff_imp.mp h1
    have H2 := Bool.le_iff_imp.mp h2
    constructor <;> simp only [y, Bool.le_iff_imp, Bool.or_eq_true, decide_eq_true_eq]
    · exact fun e => e.elim H1 ha
    · exact fun e => e.elim H2 hb
end Counter

theorem OMA.solution : type_of% @OMA.S_mo_335969.main := by
  refine ⟨Counter.D, inferInstance, Counter.p, Counter.localAll, ?_⟩
  unfold Global
  decide
