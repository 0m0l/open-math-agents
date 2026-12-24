import OMAStatements.S_mo_354074
import Mathlib

-- Problem: mo-354074
-- Upstream: https://mathoverflow.net/questions/354074
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_354074
namespace OMA.Aux_mo_354074

lemma invBound {m k : ℕ} (hk : 0 < k) (h : k ≤ m) :
    (m : ℚ)⁻¹ ≤ 1 / k := by
  rw [← one_div]
  exact one_div_le_one_div_of_le (by exact_mod_cast hk) (by exact_mod_cast h)

lemma ordered (a b c : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (hp : (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ < 1) :
    (a : ℚ)⁻¹ + (b : ℚ)⁻¹ + (c : ℚ)⁻¹ ≤ 41/42 := by
  by_cases h : 4 ≤ a
  · linarith [invBound (by decide : 0 < 4) h, invBound (k := 4) (by decide) (h.trans hab),
      invBound (k := 4) (by decide) (h.trans (hab.trans hbc))]
  have cases' : (a = 3 ∧ b ≥ 3 ∧ c ≥ 4) ∨ (a = 3 ∧ b = 3 ∧ c = 3) ∨
      (a = 2 ∧ b = 2) ∨ (a = 2 ∧ b = 3 ∧ c ≤ 6) ∨
      (a = 2 ∧ b = 3 ∧ c ≥ 7) ∨ (a = 2 ∧ b = 4 ∧ c = 4) ∨
      (a = 2 ∧ b = 4 ∧ c ≥ 5) ∨ (a = 2 ∧ b ≥ 5 ∧ c ≥ 5) := by omega
  rcases cases' with ⟨rfl,hb,hc⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl,hc⟩ | ⟨rfl,rfl,hc⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,hc⟩ | ⟨rfl,hb,hc⟩
  · linarith [invBound (by decide : 0 < 3) hb, invBound (by decide : 0 < 4) hc]
  · norm_num at hp
  · linarith [show (0 : ℚ) ≤ (c : ℚ)⁻¹ by positivity]
  · interval_cases c <;> norm_num at hp
  · linarith [invBound (by decide : 0 < 7) hc]
  · norm_num at hp
  · linarith [invBound (by decide : 0 < 5) hc]
  · linarith [invBound (by decide : 0 < 5) hb, invBound (by decide : 0 < 5) hc]

lemma triangle (ms : List ℕ) (hm : ∀ m ∈ ms, 2 ≤ m)
    (hl : ms.length = 3) (hp : 2 < coneContrib ms) :
    2 + 1/42 ≤ coneContrib ms := by
  have p := List.mergeSort_perm ms (fun a b => decide (a ≤ b))
  have s := List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
    (by simp; omega) (by simp; omega) ms
  have e : coneContrib (ms.mergeSort (fun a b => decide (a ≤ b))) = coneContrib ms :=
    (p.map (fun m : ℕ => (1 : ℚ) - (m : ℚ)⁻¹)).sum_eq
  rw [← e] at hp ⊢
  have l := p.length_eq.trans hl
  have h : ∀ m ∈ ms.mergeSort (fun a b => decide (a ≤ b)), 2 ≤ m :=
    fun m h => hm m (p.mem_iff.mp h)
  generalize ms.mergeSort (fun a b => decide (a ≤ b)) = xs at l h s hp ⊢
  match xs with
  | [a,b,c] =>
    simp [List.pairwise_cons] at s
    simp [coneContrib] at hp ⊢
    linarith [ordered a b c (h a (by simp)) s.1.1 s.2 (by linarith)]
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at l

lemma estimates (ms : List ℕ) (hm : ∀ m ∈ ms, 2 ≤ m) :
    coneContrib ms ≤ ms.length ∧
    (coneContrib ms = (ms.length : ℚ)/2 ∨
      (ms.length : ℚ)/2 + 1/6 ≤ coneContrib ms) := by
  induction ms with
  | nil => simp [coneContrib]
  | cons a xs ih =>
    simp only [List.forall_mem_cons] at hm
    obtain ⟨hu,hd⟩ := ih hm.2
    rw [show coneContrib (a :: xs) = 1 - (a : ℚ)⁻¹ + coneContrib xs by
      simp [coneContrib], List.length_cons, Nat.cast_add, Nat.cast_one]
    constructor
    · linarith [show (0 : ℚ) ≤ (a : ℚ)⁻¹ by positivity]
    by_cases ha : a = 2
    · subst a
      rcases hd with hd | hd
      · left; linarith
      · right; linarith
    right
    have hi := invBound (m := a) (by decide : 0 < 3) (by omega)
    rcases hd with hd | hd <;> linarith

lemma gap (k : ℕ) (ms : List ℕ) (hm : ∀ m ∈ ms, 2 ≤ m)
    (hp : 0 < (k : ℚ) - 2 + coneContrib ms) :
    1/42 ≤ (k : ℚ) - 2 + coneContrib ms ∧
    (1 ≤ k → 1/6 ≤ (k : ℚ) - 2 + coneContrib ms) := by
  obtain ⟨hu,hd⟩ := estimates ms hm
  have ht : 2 < k + ms.length := by
    exact_mod_cast (show (2 : ℚ) < k + (ms.length : ℚ) by linarith)
  by_cases h : 2*k + ms.length < 4
  · have hk : k = 0 := by omega
    subst k
    norm_num at hp ⊢
    linarith [triangle ms hm (by omega) (by linarith)]
  have he : 1/6 ≤ (k : ℚ) - 2 + coneContrib ms := by
    rcases hd with hd | hd
    · have h5 : 4 < 2*k + ms.length := by
        exact_mod_cast (show (4 : ℚ) < 2*(k : ℚ) + ms.length by linarith)
      have h6 : (5 : ℚ) ≤ 2*(k : ℚ) + ms.length := by exact_mod_cast h5
      linarith
    · have h4 : (4 : ℚ) ≤ 2*(k : ℚ) + ms.length := by exact_mod_cast le_of_not_gt h
      linarith
  exact ⟨by linarith, fun _ => he⟩

lemma bounds (g n N a b : ℕ) (ms : List ℕ) (hg : 2 < 2*g+n)
    (hm : ∀ m ∈ ms, 2 ≤ m) (hr : SatisfiesRH g n N a b ms) :
    (1/42 ≤ negOrbEuler a b ms ∧ N ≤ 42 * negEuler g n) ∧
    (1 ≤ b → 1/6 ≤ negOrbEuler a b ms ∧ N ≤ 6 * negEuler g n) := by
  unfold SatisfiesRH at hr
  have hx : (2 : ℚ) < 2*(g : ℚ)+n := by exact_mod_cast hg
  have hp : 0 < negOrbEuler a b ms := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℚ) N) h]
  have e : negOrbEuler a b ms = ((↑(2*a+b) : ℚ) - 2 + coneContrib ms) := by
    simp [negOrbEuler]
  rw [e] at hp
  have h := gap (2*a+b) ms hm hp
  rw [← e] at h
  have hc : (negEuler g n : ℚ) = (N : ℚ) * negOrbEuler a b ms := by
    unfold negEuler
    rw [Nat.cast_sub hg.le]
    push_cast
    exact hr
  constructor
  · refine ⟨h.1, ?_⟩
    have hu := mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg (α := ℚ) N)
    exact_mod_cast (show (N : ℚ) ≤ 42 * (negEuler g n : ℚ) by linarith)
  intro hb
  have hs := h.2 (by omega)
  refine ⟨hs, ?_⟩
  have hu := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℚ) N)
  exact_mod_cast (show (N : ℚ) ≤ 6 * (negEuler g n : ℚ) by linarith)

lemma orbits (N : ℕ) (ds : List ℕ) (hd : ∀ d ∈ ds, 1 ≤ d ∧ d ∣ N) :
    ((ds.map (fun d => N / d)).sum : ℚ) =
      (N : ℚ) * (ds.length - coneContrib ds : ℚ) := by
  induction ds with
  | nil => simp [coneContrib]
  | cons d ds ih =>
    simp only [List.forall_mem_cons] at hd
    have h : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    rw [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_div hd.1.2 h, ih hd.2]
    simp [coneContrib, div_eq_mul_inv]
    ring

end OMA.Aux_mo_354074

open OMA.Aux_mo_354074

theorem OMA.solution : type_of% @OMA.S_mo_354074.main := by
  refine ⟨fun g n N a b ms hg hm hr => (bounds g n N a b ms hg hm hr).1,
    fun g n N a b ms hb hg hm hr => (bounds g n N a b ms hg hm hr).2 hb,
    ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · norm_num [SatisfiesRH, negOrbEuler, coneContrib]
  · norm_num [SatisfiesRH, negOrbEuler, coneContrib]
  · intro g n N M a b ms hg hm hr he
    have := (bounds g n N a b ms hg hm hr).1.2
    omega
  · norm_num [negEuler]
  · intro g N a ms ds hd
    have e : coneContrib (ms ++ ds) = coneContrib ms + coneContrib ds := by
      simp [coneContrib]
    unfold SatisfiesRH negOrbEuler
    rw [e, orbits N ds hd]
    simp only [Nat.cast_zero]
    constructor <;> intro h <;> linarith
