import OMAStatements.S_mo_371123
import Mathlib

namespace OMA.X371123
open OMA.S_mo_371123

noncomputable def qs (A : Strategy) (g : Input) : ℕ → Transcript → List Query
  | 0, _ => []
  | n + 1, tr => match A tr with
    | .inl q => q :: qs A g n ((q, response g q) :: tr)
    | .inr _ => []

theorem agree (A : Strategy) (g0 g1 : Input) : ∀ n tr,
    (∀ q ∈ qs A g0 n tr, response g1 q = response g0 q) → run A g1 n tr = run A g0 n tr := by
  intro n
  induction n with
  | zero => intro tr _; rfl
  | succ n ih =>
    intro tr h
    rcases hA : A tr with q | out
    · simp only [qs, hA] at h
      simp only [run, hA]
      rw [h q List.mem_cons_self]
      exact ih _ (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))
    · simp only [run, hA]

theorem mono1 (A : Strategy) (g : Input) : ∀ n tr o, run A g n tr = some o →
    run A g (n + 1) tr = some o := by
  intro n
  induction n with
  | zero =>
    intro tr o h
    rcases hA : A tr with q | out
    · simp [run, hA] at h
    · simp only [run, hA] at h ⊢
      exact h
  | succ n ih =>
    intro tr o h
    rcases hA : A tr with q | out
    · simp only [run, hA] at h ⊢
      exact ih _ _ h
    · simp only [run, hA] at h ⊢
      exact h

theorem mono (A : Strategy) (g : Input) (n : ℕ) (tr : Transcript) (o : Option I)
    (h : run A g n tr = some o) : ∀ m, run A g (n + m) tr = some o := by
  intro m
  induction m with
  | zero => simpa using h
  | succ m ih => exact mono1 A g _ _ _ ih

theorem resp_inv (g : Input) (y : I) (hy : g.eval y = y) : response g (.inverse y) = some y := by
  have hex : ∃ x, g.eval x = y := ⟨y, hy⟩
  simp only [response]
  rw [dif_pos hex]
  congr 1
  apply g.increasing.injective
  rw [Classical.choose_spec hex, hy]

noncomputable def bumpf (x0 δ : ℝ) (x : ℝ) : ℝ := x + max ((δ - |x - x0|) / 2) 0

theorem bump_lt (x0 δ x y : ℝ) (h : x < y) : bumpf x0 δ x < bumpf x0 δ y := by
  unfold bumpf
  have h1 := abs_max_sub_max_le_abs ((δ - |y - x0|) / 2) ((δ - |x - x0|) / 2) 0
  have h2 := abs_abs_sub_abs_le_abs_sub (y - x0) (x - x0)
  have h3 : |(y - x0) - (x - x0)| = y - x := by
    rw [show (y - x0) - (x - x0) = y - x by ring]
    exact abs_of_pos (by linarith)
  have h4 : |(δ - |y - x0|) / 2 - (δ - |x - x0|) / 2| = |(|y - x0| - |x - x0|)| / 2 := by
    rw [show (δ - |y - x0|) / 2 - (δ - |x - x0|) / 2 = -(|y - x0| - |x - x0|) / 2 by ring,
      abs_div, abs_neg]
    norm_num
  have h5 := neg_abs_le (max ((δ - |y - x0|) / 2) 0 - max ((δ - |x - x0|) / 2) 0)
  linarith

theorem bump_cont (x0 δ : ℝ) : Continuous (bumpf x0 δ) := by
  unfold bumpf
  exact continuous_id.add ((((continuous_const.sub
    ((continuous_id.sub continuous_const).abs)).div_const 2).max continuous_const))

theorem bump_range (x0 δ : ℝ) (hδ : x0 + δ ≤ 1) (x : ℝ) (hx : x ∈ I) : bumpf x0 δ x ∈ I := by
  obtain ⟨h0, h1⟩ := hx
  unfold bumpf
  have ha := le_abs_self (x - x0)
  rcases max_cases ((δ - |x - x0|) / 2) 0 with ⟨hm, hpos⟩ | ⟨hm, hneg⟩
  · rw [hm]
    constructor <;> linarith
  · rw [hm]
    constructor <;> linarith

theorem bump_fix (x0 δ z : ℝ) (h : δ ≤ |z - x0|) : bumpf x0 δ z = z := by
  unfold bumpf
  rw [max_eq_right (by linarith)]
  ring

noncomputable def g1 (x0 δ : ℝ) (hδ : x0 + δ ≤ 1) : Input where
  eval x := ⟨bumpf x0 δ x, bump_range x0 δ hδ x x.2⟩
  continuous_eval := ((bump_cont x0 δ).comp continuous_subtype_val).subtype_mk _
  increasing := fun x y hxy => bump_lt x0 δ x y hxy

def g0 : Input where
  eval x := x
  continuous_eval := continuous_id
  increasing := strictMono_id

def pt : Query → ℝ
  | .forward x => x
  | .inverse y => y

end OMA.X371123

open OMA.S_mo_371123 OMA.X371123 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371123.main) := by
  intro h
  obtain ⟨A, hA⟩ := h (1/2) ⟨by norm_num, by norm_num⟩ (1/2) ⟨by norm_num, by norm_num⟩
  obtain ⟨n0, out0, hrun0, hc0⟩ := hA g0
  have hout0 : out0 = none := by
    cases out0 with
    | none => rfl
    | some x =>
      exfalso
      obtain ⟨hx, hlt⟩ := hc0
      simp [g0] at hlt
  subst hout0
  set P : Finset ℝ := ((qs A g0 n0 []).map pt).toFinset with hP
  obtain ⟨x0, hx0I, hx0P⟩ :=
    (Set.Ioo_infinite (by norm_num : (1/8 : ℝ) < 3/8)).exists_notMem_finset P
  have hopen : IsOpen ((P : Set ℝ)ᶜ) := P.finite_toSet.isClosed.isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen x0 (by simpa using hx0P)
  have hfar : ∀ p ∈ P, ε ≤ |p - x0| := by
    intro p hp
    by_contra hc
    push Not at hc
    have : p ∈ Metric.ball x0 ε := by rw [Metric.mem_ball, Real.dist_eq]; exact hc
    exact hball this (by simpa using hp)
  set δ := min ε (1/8) with hδdef
  have hδ0 : 0 < δ := lt_min hε (by norm_num)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδ8 : δ ≤ 1/8 := min_le_right _ _
  obtain ⟨hx0a, hx0b⟩ := hx0I
  have hδ1 : x0 + δ ≤ 1 := by linarith
  let G := g1 x0 δ hδ1
  have hagree : ∀ q ∈ qs A g0 n0 [], response G q = response g0 q := by
    intro q hq
    have hpP : pt q ∈ P := by
      rw [hP, List.mem_toFinset]
      exact List.mem_map_of_mem hq
    have hfix : ∀ z : I, (z : ℝ) = pt q → G.eval z = z := by
      intro z hz
      apply Subtype.ext
      show bumpf x0 δ z = z
      apply bump_fix
      rw [hz]
      exact hδε.trans (hfar _ hpP)
    cases q with
    | forward x =>
      have := hfix x rfl
      simp only [response, this]
      rfl
    | inverse y =>
      rw [resp_inv G y (hfix y rfl), resp_inv g0 y rfl]
  have hrunG : run A G n0 [] = some none := by
    rw [agree A g0 G n0 [] hagree, hrun0]
  obtain ⟨n1, out1, hrun1, hc1⟩ := hA G
  have e1 := mono A G n0 [] none hrunG n1
  have e2 := mono A G n1 [] out1 hrun1 n0
  rw [Nat.add_comm n1 n0, e1] at e2
  have hout1 : out1 = none := by
    have := Option.some.inj e2
    exact this.symm
  subst hout1
  have hx0mem : x0 ∈ I := ⟨by linarith, by linarith⟩
  have hx0s : x0 + 1/2 ∈ I := ⟨by linarith, by linarith⟩
  apply hc1 ⟨x0, hx0mem⟩
  refine ⟨hx0s, ?_⟩
  show bumpf x0 δ (x0 + 1/2) - bumpf x0 δ x0 < 1/2
  rw [bump_fix x0 δ (x0 + 1/2) (by rw [show x0 + 1/2 - x0 = 1/2 by ring]; rw [abs_of_pos (by norm_num)]; linarith)]
  unfold bumpf
  rw [sub_self, abs_zero, sub_zero, max_eq_left (by linarith)]
  linarith
