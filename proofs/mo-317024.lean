import OMAStatements.S_mo_317024

open OMA.S_mo_317024

namespace OMA.P_mo_317024

instance (N : ℕ) (μ : Finset ℕ) : Decidable (IsMotif N μ) := by
  unfold IsMotif
  infer_instance

instance (N : ℕ) (μ ν : Finset ℕ) : Decidable (Reflects N μ ν) :=
  decidable_of_iff (∃ R ∈ μ.powerset, ν = (μ \ R) ∪ R.image (fun x => N - x))
    (by simp [Reflects, Finset.mem_powerset])

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
lemma small (N : ℕ) (h : N ≤ 6) :
    ∀ μ ∈ (Finset.range N).powerset.filter (IsMotif N),
    ∀ ν ∈ (Finset.range N).powerset.filter (IsMotif N),
      energy N μ = energy N ν → Reflects N μ ν := by
  interval_cases N <;> decide

lemma bounded (h : IsMotif N μ) : μ ∈ (Finset.range N).powerset := by
  rw [Finset.mem_powerset]
  intro x hx
  exact Finset.mem_range.mpr (by have := h.1 x hx; omega)

lemma medium (N : ℕ) (h : 7 ≤ N) (h' : N < 18) : ∃ e, Accidental N e := by
  interval_cases N
  · exact ⟨12, {4}, {1, 6}, by decide⟩
  · exact ⟨30, {3, 5}, {1, 4, 7}, by decide⟩
  · exact ⟨28, {1, 5}, {2, 7}, by decide⟩
  · exact ⟨25, {5}, {1, 8}, by decide⟩
  · exact ⟨28, {7}, {1, 9}, by decide⟩
  · exact ⟨47, {1, 6}, {2, 9}, by decide⟩
  · exact ⟨42, {7}, {1, 3}, by decide⟩
  · exact ⟨48, {8}, {2, 12}, by decide⟩
  · exact ⟨50, {10}, {1, 3}, by decide⟩
  · exact ⟨63, {9}, {1, 4}, by decide⟩
  · exact ⟨82, {1, 11}, {2, 4}, by decide⟩

lemma reflect_subset (hμ : ∀ x ∈ μ, 2*x ≤ N) (hν : ∀ x ∈ ν, 2*x ≤ N)
    (hr : Reflects N μ ν) : ν ⊆ μ := by
  intro y hy
  obtain ⟨R, hR, hr⟩ := hr
  have hy' := hν y hy
  rw [hr, Finset.mem_union] at hy
  rcases hy with hy | hy
  · exact (Finset.mem_sdiff.mp hy).1
  · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp hy
    have hx' := hμ x (hR hx)
    have : y = x := by omega
    simpa only [this] using hR hx

lemma pair_motif {N x y : ℕ} (hx : 1 ≤ x) (hy : y ≤ N - 1)
    (hxy : x + 2 ≤ y) : IsMotif N {x,y} := by
  constructor
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> omega
  · intro z hz w hw h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz hw
    rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;> omega

lemma pair_energy {N x y : ℕ} (h : x ≠ y) :
    energy N {x,y} = x*(N-x)+y*(N-y) := by
  simp [energy, Finset.sum_insert, h]

def low (N : ℕ) := (N+8)/3
def high (N : ℕ) := (N-1)/2
def bval (N a : ℕ) := 3*a-N-5
def eval (N a : ℕ) := bval N a * (N-bval N a) + a*(N-a)

lemma accident (N a : ℕ) (ha : a ∈ Finset.Icc (low N) (high N)) :
    Accidental N (eval N a) := by
  have ha' := Finset.mem_Icc.mp ha
  unfold low high at ha'
  let b := bval N a
  have hb : b+N+5 = 3*a := by dsimp [b, bval]; omega
  have hb1 : 1 ≤ b := by omega
  have ha3 : 3 ≤ a := by omega
  have hab : b+6 ≤ a := by omega
  have hNa : a ≤ N-1 := by omega
  have hN : a ≤ N := by omega
  have hNb : b ≤ N := by omega
  have hNb' : b+1 ≤ N := by omega
  have hNa' : a-3 ≤ N := by omega
  refine ⟨{b,a}, {b+1,a-3}, pair_motif hb1 hNa (by omega),
    pair_motif (by omega) (by omega) (by omega), ?_, ?_, ?_, ?_⟩
  · rw [pair_energy (by omega)]
    rfl
  · rw [pair_energy (by omega)]
    change (b+1)*(N-(b+1))+(a-3)*(N-(a-3)) = b*(N-b)+a*(N-a)
    zify [hN, hNb, hNb', ha3, hNa'] at hb ⊢
    linear_combination -2*hb
  · intro hr
    have hs := reflect_subset (μ := {b,a}) (ν := {b+1,a-3})
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> omega)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> omega) hr
    have hx := hs (Finset.mem_insert_self (b+1) {a-3})
    simp at hx
    omega
  · intro hr
    have hs := reflect_subset (μ := {b+1,a-3}) (ν := {b,a})
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> omega)
      (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> omega) hr
    have hx := hs (Finset.mem_insert_self b {a})
    simp at hx
    omega

lemma energy_lt {N x y : ℕ} (hxy : x < y) (hy : 2*y ≤ N) :
    x*(N-x) < y*(N-y) := by
  have hNx : x ≤ N := by omega
  have hNy : y ≤ N := by omega
  zify [hNx,hNy] at *
  nlinarith [mul_pos (show (0:ℤ) < y-x by omega) (show (0:ℤ) < N-y-x by omega)]

lemma eval_lt (N : ℕ) {a c : ℕ} (ha : a ∈ Finset.Icc (low N) (high N))
    (hc : c ∈ Finset.Icc (low N) (high N)) (h : a < c) : eval N a < eval N c := by
  have ha' := Finset.mem_Icc.mp ha
  have hc' := Finset.mem_Icc.mp hc
  unfold low high at ha' hc'
  unfold eval
  apply Nat.add_lt_add
  · apply energy_lt <;> unfold bval <;> omega
  · exact energy_lt h (by omega)

end OMA.P_mo_317024

open OMA.P_mo_317024

theorem OMA.solution : type_of% @OMA.S_mo_317024.main := by
  constructor
  · intro N hN e h
    obtain ⟨μ,ν,hm,hn,he,hf,hr,_⟩ := h
    exact hr (small N hN μ (Finset.mem_filter.mpr ⟨bounded hm,hm⟩)
      ν (Finset.mem_filter.mpr ⟨bounded hn,hn⟩) (he.trans hf.symm))
  · intro N hN
    by_cases h : N < 18
    · obtain ⟨e,he⟩ := medium N hN h
      refine ⟨{e}, by simp, by simp; omega, ?_⟩
      intro e' he'
      simpa using (Finset.mem_singleton.mp he' ▸ he)
    · let I := Finset.Icc (low N) (high N)
      have hc : (I.image (eval N)).card = I.card := by
        apply Finset.card_image_iff.mpr
        intro a ha c hc eq
        rcases lt_trichotomy a c with hlt | heq | hgt
        · exact False.elim ((ne_of_lt (eval_lt N ha hc hlt)) eq)
        · exact heq
        · exact False.elim ((ne_of_gt (eval_lt N hc ha hgt)) eq)
      refine ⟨I.image (eval N), ?_, ?_, ?_⟩
      · rw [hc]; dsimp [I]; rw [Nat.card_Icc]; unfold low high; omega
      · rw [hc]; dsimp [I]; rw [Nat.card_Icc]; unfold low high; omega
      · intro e he
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
        exact accident N a ha
