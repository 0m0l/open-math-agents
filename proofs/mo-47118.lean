import OMAStatements.S_mo_47118
import Mathlib

namespace P14mo47118
open OMA.S_mo_47118

def G : TopGroupoid ℝ (ℝ × ℤ) where
  src := Prod.fst
  tgt := Prod.fst
  ident x := (x, 0)
  comp g f := (g.1, g.2 + f.2)
  inv f := (f.1, -f.2)
  src_ident _ := rfl
  tgt_ident _ := rfl
  src_comp g f h := h
  tgt_comp _ _ _ := rfl
  ident_comp f := by simp
  comp_ident f := by simp
  assoc h g f _ _ := by simp [add_assoc]
  src_inv _ := rfl
  tgt_inv _ := rfl
  inv_comp f := by simp
  comp_inv f := by simp
  continuous_src := continuous_fst
  continuous_tgt := continuous_fst
  continuous_ident := by fun_prop
  continuous_inv := by fun_prop
  continuousOn_comp := by
    apply Continuous.continuousOn
    fun_prop

def N : TDNormalSubgroupoid G where
  carrier := {m | m.1 = 0 ∨ m.2 = 0}
  ident_mem x := Or.inr rfl
  comp_mem m n hm hn h := by
    change m.1 = n.1 at h
    change (m.1 = 0 ∨ m.2 + n.2 = 0)
    rcases hm with hm | hm
    · exact Or.inl hm
    · rcases hn with hn | hn
      · exact Or.inl (h.trans hn)
      · exact Or.inr (by rw [hm, hn]; rfl)
  inv_mem n hn := by
    change (n.1 = 0 ∨ -n.2 = 0)
    rcases hn with hn | hn
    · exact Or.inl hn
    · exact Or.inr (by rw [hn]; rfl)
  totallyDisconnected _ _ := rfl
  normal g n hn h := by
    change n.1 = g.1 at h
    change (g.1 = 0 ∨ g.2 + n.2 + -g.2 = 0)
    rcases hn with hn | hn
    · exact Or.inl (h.symm.trans hn)
    · exact Or.inr (by rw [hn]; ring)

noncomputable def φ (p : ℝ × ℤ) : ℤ := if p.1 = 0 then 0 else p.2

theorem φ_resp (a b : ℝ × ℤ) (h : cosetRel G N a b) : φ a = φ b := by
  obtain ⟨n, hn, ht, rfl⟩ := h
  change n.1 = a.1 at ht
  change φ a = φ (a.1, a.2 + n.2)
  unfold φ
  by_cases ha : a.1 = 0
  · simp [ha]
  · rcases hn with hn | hn
    · exact absurd (ht.symm.trans hn) ha
    · change n.2 = 0 at hn
      simp [ha, hn]

end P14mo47118

open P14mo47118 OMA.S_mo_47118 in
theorem OMA.solution : type_of% @OMA.S_mo_47118.main := by
  refine ⟨ℝ, ℝ × ℤ, inferInstance, inferInstance, G, N, ?_⟩
  intro hopen
  set q := Quot.mk (cosetRel G N) with hq
  let U : Set (ℝ × ℤ) := {p | p.2 = 0}
  have hU : IsOpen U := isOpen_discrete ({0} : Set ℤ) |>.preimage continuous_snd
  have hqU : IsOpen (q '' U) := hopen U hU
  have hcont : Continuous q := continuous_quot_mk
  have hpre : IsOpen (q ⁻¹' (q '' U)) := hqU.preimage hcont
  have hmem : ((0 : ℝ), (1 : ℤ)) ∈ q ⁻¹' (q '' U) := by
    refine ⟨((0 : ℝ), (0 : ℤ)), rfl, ?_⟩
    apply Quot.sound
    exact ⟨((0 : ℝ), (1 : ℤ)), Or.inl rfl, rfl, by simp [G]⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre _ hmem
  have hpt : ((ε / 2 : ℝ), (1 : ℤ)) ∈ Metric.ball ((0 : ℝ), (1 : ℤ)) ε := by
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [dist_self, Real.dist_eq, sub_zero]
    rw [abs_of_pos (by linarith), max_eq_left (by linarith)]
    linarith
  obtain ⟨u, hu, hqu⟩ := hball hpt
  have h1 := congrArg (Quot.lift φ φ_resp) hqu
  simp only [hq, Quot.lift_mk] at h1
  have hu2 : u.2 = 0 := hu
  have hne : (ε / 2 : ℝ) ≠ 0 := by positivity
  unfold φ at h1
  simp [hne, hu2] at h1
