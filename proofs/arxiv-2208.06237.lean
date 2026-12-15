import OMAStatements.S_arxiv_2208_06237
import Mathlib

open OMA.S_arxiv_2208_06237

private lemma finiteval {K : Type*} [Field K] {k} (v : AddValuation K (Value k)) (f : Kˣ) : v (f : K) ≠ ⊤ := by
  intro h
  have hh := v.map_mul (f : K) (↑f⁻¹ : K)
  simp [h] at hh

private lemma evaleq {K : Type*} [Field K] {k} (v : AddValuation K (Value k)) (f g : Kˣ) : eval v f = eval v g ↔ v (f : K) = v (g : K) := by
  unfold eval
  generalize hf : v (f : K) = a
  generalize hg : v (g : K) = b
  cases a with
  | none => exact False.elim (finiteval v f hf)
  | some a =>
    cases b with
    | none => exact False.elim (finiteval v g hg)
    | some b => change a = b ↔ some a = some b; simp only [Option.some.injEq]

private lemma addsmall {K : Type*} [Field K] {k} (v : AddValuation K (Value k)) {a b : K} (h : v a < v b) : v (a+b) = v a := by
  exact AddValuation.map_add_eq_of_lt_left v h

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_06237.main := by
  intro K _ k S f
  letI := tropicalTopology S
  have hc (g : Kˣ) : Continuous (fun v : S => eval v.val g) := by
    let F := fun v : S => fun f : Kˣ => eval v.val f
    have hF : Continuous F := continuous_induced_dom (f := F)
    exact (continuous_apply g).comp hF
  by_cases h : (f : K) + 1 = 0
  · have hf : (f : K) = -1 := by linear_combination h
    have he : {v : S | v.val (f : K) ≤ 0} = Set.univ := by ext v; simp [hf]
    rw [he]; exact isClosed_univ
  let g := Units.mk0 ((f : K)+1) h
  have he : {v : S | v.val (f : K) ≤ 0} = {v : S | eval v.val f = eval v.val 1} ∪ {v : S | eval v.val g = eval v.val f} := by
    ext v
    simp only [Set.mem_setOf_eq, Set.mem_union, evaleq, Units.val_one, AddValuation.map_one]
    change v.val (f : K) ≤ 0 ↔ v.val (f : K) = 0 ∨ v.val ((f : K)+1) = v.val (f : K)
    constructor
    · intro hl
      rcases hl.lt_or_eq with hl|hl
      · exact Or.inr (addsmall v.val (by simpa using hl))
      · exact Or.inl hl
    · rintro (hz|hz)
      · exact hz.le
      · by_contra! hp
        have hh : v.val (1+(f : K)) = v.val 1 := addsmall v.val (by simpa using hp)
        rw [add_comm, hz, AddValuation.map_one] at hh
        exact hp.ne' hh
  rw [he]
  exact (isClosed_eq (hc f) (hc 1)).union (isClosed_eq (hc g) (hc f))
