import OMAStatements.S_mo_133832
import Mathlib.Tactic

open OMA.S_mo_133832

namespace OMA.P_mo_133832

def bad (M : ComplexityModel) (n k : Nat) : Prop :=
  if k % 2 = 0 then
    ∃ x, x < n + 1 ∧ M.size x ≤ n ∧
      (ladnerLang M x ↔ ¬ M.P_enum (k / 2) x)
  else
    ∃ x, x < n + 1 ∧ M.size (M.R_enum (k / 2) x) ≤ n ∧
      (M.SAT x ↔ ¬ ladnerLang M (M.R_enum (k / 2) x))

lemma step (M : ComplexityModel) (n : Nat) :
    ladnerH M (n+1) =
      @ite _ (bad M n (ladnerH M n)) (Classical.propDecidable _)
        (ladnerH M n + 1) (ladnerH M n) := by
  classical
  rw [ladnerH]
  by_cases h : ladnerH M n % 2 = 0 <;> simp [bad, h, ladnerLang]

lemma change_iff (M : ComplexityModel) (n : Nat) :
    ladnerH M (n+1) = ladnerH M n + 1 ↔ bad M n (ladnerH M n) := by
  classical
  rw [step]
  by_cases h : bad M n (ladnerH M n) <;> simp [h]

lemma advances (M : ComplexityModel) (hSat : ¬ M.InP M.SAT) (k n0 : Nat)
    (h0 : ladnerH M n0 = k) :
    ∃ n, ladnerH M n = k ∧ ladnerH M (n+1) = k+1 := by
  classical
  by_contra hn
  have noInc (n : Nat) (h : ladnerH M n = k) : ladnerH M (n+1) ≠ k+1 :=
    fun hh => hn ⟨n, h, hh⟩
  have hp (n : Nat) (hn0 : n0 ≤ n) : ladnerH M n = k := by
    induction n with
    | zero =>
      have hh : n0 = 0 := by omega
      simpa [hh] using h0
    | succ n ih =>
      by_cases hh : n0 ≤ n
      · have q := ih hh
        have nq := noInc n q
        rw [step, q] at nq ⊢
        by_cases h : bad M n k <;> simp_all
      · have hEq : n0 = n+1 := by omega
        simpa [hEq] using h0
  have hb (n : Nat) (hh : n0 ≤ n) : ¬ bad M n k := by
    intro h
    have q := hp n hh
    have r := (change_iff M n).mpr (by simpa [q] using h)
    exact noInc n q (by simpa [q] using r)
  by_cases he : k % 2 = 0
  · have agree (x : Nat) : ladnerLang M x ↔ M.P_enum (k/2) x := by
      have h := hb (n0 + x + M.size x) (by omega)
      rw [bad, if_pos he] at h
      by_contra hneg
      exact h ⟨x, by omega, by omega, by tauto⟩
    have hP := M.P_finite_diff _ _ 0 (M.P_enum_sound (k/2))
      (fun x _ => (agree x).symm)
    apply hSat
    apply M.P_finite_diff _ _ n0 hP
    intro x hx
    simp [ladnerLang, hp _ hx, he]
  · have agree (x : Nat) : M.SAT x ↔ ladnerLang M (M.R_enum (k/2) x) := by
      have h := hb (n0 + x + M.size (M.R_enum (k/2) x)) (by omega)
      rw [bad, if_neg he] at h
      by_contra hneg
      exact h ⟨x, by omega, by omega, by tauto⟩
    have hP : M.InP (ladnerLang M) := by
      apply M.P_finite_diff _ _ n0 M.P_false
      intro x hx
      simp [ladnerLang, hp _ hx, he]
    exact hSat (M.P_closed_red _ _ _ (M.R_enum_sound _) agree hP)

lemma all_steps (M : ComplexityModel) (hSat : ¬ M.InP M.SAT) (k : Nat) :
    ∃ n, ladnerH M n = k ∧ bad M n k := by
  have hreach : ∀ j, ∃ n, ladnerH M n = j := by
    intro j
    induction j with
    | zero => exact ⟨0, by rw [ladnerH]⟩
    | succ j ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, _, hm⟩ := advances M hSat j n hn
      exact ⟨m+1, hm⟩
  obtain ⟨n, hn⟩ := hreach k
  obtain ⟨m, hm, hm'⟩ := advances M hSat k n hn
  exact ⟨m, hm, by simpa [hm] using (change_iff M m).mp (by simpa [hm] using hm')⟩

end OMA.P_mo_133832

open OMA.P_mo_133832

theorem OMA.solution : type_of% @OMA.S_mo_133832.main := by
  classical
  intro M hSat hNP
  have hP : ¬ M.InP (ladnerLang M) := by
    intro h
    obtain ⟨i, hi⟩ := M.P_enum_complete _ h
    obtain ⟨n, _, hb⟩ := all_steps M hSat (2*i)
    have hm : (2*i)%2 = 0 := by omega
    have hd : (2*i)/2 = i := by omega
    rw [bad, if_pos hm, hd] at hb
    obtain ⟨x, _, _, hx⟩ := hb
    have := hi x
    tauto
  have hC : ¬ NPComplete M (ladnerLang M) := by
    intro h
    obtain ⟨f, hf, hred⟩ := h.2 _ M.SAT_in_NP
    obtain ⟨i, hi⟩ := M.R_enum_complete _ hf
    obtain ⟨n, _, hb⟩ := all_steps M hSat (2*i+1)
    have hm : (2*i+1)%2 ≠ 0 := by omega
    have hd : (2*i+1)/2 = i := by omega
    rw [bad, if_neg hm, hd] at hb
    obtain ⟨x, _, _, hx⟩ := hb
    have h := hred x
    rw [hi x] at h
    tauto
  refine ⟨⟨hNP, hP, hC⟩, ?_⟩
  intro W numW hW hU
  dsimp only
  have htag (x : Nat) : W x ↔ disjointUnion W (ladnerLang M) (2*x) := by
    have hm : (2*x)%2 = 0 := by omega
    have hd : (2*x)/2 = x := by omega
    simp [disjointUnion, hm, hd]
  refine ⟨⟨M.NP_disjoint_union _ _ hW.1 hNP, ?_⟩, ?_, ?_⟩
  · intro B hB
    obtain ⟨f,hf,hr⟩ := hW.2 B hB
    exact ⟨fun x => 2*f x, M.poly_comp _ _ M.poly_tag0 hf,
      fun x => (hr x).trans (htag (f x))⟩
  · intro h
    apply hP
    apply M.P_closed_red _ _ _ M.poly_tag1_unary _ h
    intro x
    have hm : (2*x+1)%2 ≠ 0 := by omega
    have hd : (2*x+1)/2 = x := by omega
    simp [unaryOf, M.unpair_pair, disjointUnion, disjointNum, hm, hd]
  · intro h
    obtain ⟨y1, hy1⟩ : ∃ y, ladnerLang M y := by
      by_contra! hn
      exact hP (M.P_finite_diff _ _ 0 M.P_false (by intro x _; simp [hn x]))
    obtain ⟨y0, hy0⟩ : ∃ y, ¬ ladnerLang M y := by
      by_contra! hn
      exact hP (M.P_finite_diff _ _ 0 M.P_true (by intro x _; simp [hn x]))
    let f := fun u =>
      let z := (M.unpair u).1
      let k := (M.unpair u).2
      if z % 2 = 0 then @ite _ (unaryOf M W numW (M.pair (z/2) k))
        (Classical.propDecidable _) y1 y0 else if k = 0 then z/2 else y0
    have hf : M.IsPolyFn f := M.poly_unary_dispatch _ _ _ hU
    have hr (u : Nat) : unaryOf M (disjointUnion W (ladnerLang M))
        (disjointNum numW) u ↔ ladnerLang M (f u) := by
      by_cases he : (M.unpair u).1 % 2 = 0
      · by_cases hd : W ((M.unpair u).1/2) ∧ (M.unpair u).2 = numW ((M.unpair u).1/2) <;>
          simp [f, unaryOf, M.unpair_pair, disjointUnion, disjointNum, he, hd, hy1, hy0]
      · by_cases hk : (M.unpair u).2 = 0 <;>
          simp [f, unaryOf, disjointUnion, disjointNum, he, hk, hy0]
    apply hC
    refine ⟨hNP, ?_⟩
    intro B hB
    obtain ⟨g,hg,hg'⟩ := h.2 B hB
    exact ⟨fun x => f (g x), M.poly_comp _ _ hf hg, fun x => (hg' x).trans (hr (g x))⟩
