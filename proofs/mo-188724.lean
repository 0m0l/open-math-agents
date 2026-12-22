import OMAStatements.S_mo_188724
import Mathlib

namespace P188724
open OMA.S_mo_188724 Finset

variable {n : ℕ} {r : Fin n → ℕ}

lemma marginal_eq (p : Joint n r → ℝ) (i : Fin n) (a : Fin (r i + 1)) :
    marginal p i a = ∑ x ∈ univ.filter (fun x : Joint n r => x i = a), p x := by
  unfold marginal; rw [Finset.sum_filter]

lemma sum_marginal (p : Joint n r → ℝ) (i : Fin n) :
    ∑ a, marginal p i a = ∑ x, p x := by
  unfold marginal
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp

lemma marginal_lin (u d : Joint n r → ℝ) (e : ℝ) (i : Fin n) (a : Fin (r i + 1)) :
    marginal (fun x => u x + e * d x) i a = marginal u i a + e * marginal d i a := by
  unfold marginal
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  split_ifs <;> ring

lemma marginal_prod (g : ∀ j : Fin n, Fin (r j + 1) → ℝ) (hg : ∀ j, ∑ b, g j b = 1)
    (i : Fin n) (a : Fin (r i + 1)) :
    marginal (fun x : Joint n r => ∏ j, g j (x j)) i a = g i a := by
  classical
  set f : ∀ j : Fin n, Fin (r j + 1) → ℝ :=
    Function.update g i (fun b => if b = a then g i a else 0) with hf
  have hfi : ∀ b, f i b = if b = a then g i a else 0 := fun b => by simp [hf]
  have hfj : ∀ j, j ≠ i → f j = g j := fun j hj => by simp [hf, hj]
  have key : ∀ x : Joint n r, (if x i = a then ∏ j, g j (x j) else 0) = ∏ j, f j (x j) := by
    intro x
    rw [← Finset.mul_prod_erase univ (fun j => f j (x j)) (mem_univ i),
        ← Finset.mul_prod_erase univ (fun j => g j (x j)) (mem_univ i)]
    have : ∏ j ∈ univ.erase i, f j (x j) = ∏ j ∈ univ.erase i, g j (x j) :=
      Finset.prod_congr rfl (fun j hj => by rw [hfj j (Finset.ne_of_mem_erase hj)])
    rw [this, hfi]
    by_cases h : x i = a
    · simp [h]
    · simp [h]
  unfold marginal
  simp_rw [key]
  rw [← Fintype.prod_sum, ← Finset.mul_prod_erase univ _ (mem_univ i)]
  have h1 : ∑ b, f i b = g i a := by simp [hfi]
  have h2 : ∏ j ∈ univ.erase i, ∑ b, f j b = 1 :=
    Finset.prod_eq_one (fun j hj => by rw [hfj j (Finset.ne_of_mem_erase hj), hg])
  rw [h1, h2, mul_one]

lemma sum_prod (g : ∀ j : Fin n, Fin (r j + 1) → ℝ) (hg : ∀ j, ∑ b, g j b = 1) :
    ∑ x : Joint n r, ∏ j, g j (x j) = 1 := by
  classical
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one (fun j _ => hg j)

def cell : Option (Σ i : Fin n, Fin (r i)) → Joint n r
  | none => fun j => (0 : Fin (r j + 1))
  | some ⟨i, a⟩ => Function.update (fun j => (0 : Fin (r j + 1))) i a.succ

lemma cell_none (j : Fin n) : cell (r := r) none j = 0 := rfl

lemma cell_some_self (i : Fin n) (a : Fin (r i)) : cell (some ⟨i, a⟩) i = a.succ := by
  simp [cell]

lemma cell_some_ne (i j : Fin n) (a : Fin (r i)) (h : j ≠ i) : cell (some ⟨i, a⟩) j = 0 := by
  simp [cell, h]

lemma cell_eq (o : Option (Σ i : Fin n, Fin (r i))) (i : Fin n) (a : Fin (r i))
    (h : cell o i = a.succ) : o = some ⟨i, a⟩ := by
  rcases o with _ | ⟨j, b⟩
  · rw [cell_none] at h; exact absurd h.symm (Fin.succ_ne_zero a)
  · by_cases hij : i = j
    · subst hij
      rw [cell_some_self] at h
      rw [Fin.succ_inj.mp h]
    · rw [cell_some_ne j i b hij] at h; exact absurd h.symm (Fin.succ_ne_zero a)

lemma cell_inj : Function.Injective (cell (n := n) (r := r)) := by
  intro o o' h
  rcases o' with _ | ⟨i, a⟩
  · rcases o with _ | ⟨j, b⟩
    · rfl
    · have := congrFun h j
      rw [cell_some_self, cell_none] at this
      exact absurd this (Fin.succ_ne_zero b)
  · exact cell_eq o i a (by rw [h, cell_some_self])

lemma suff : Sufficient (n := n) (r := r) (univ.image cell)ᶜ := by
  classical
  intro p hp0 hp1 hS
  set q : Joint n r → ℝ := fun x => ∏ i, marginal p i (x i) with hqdef
  have hm1 : ∀ j, ∑ b, marginal p j b = 1 := fun j => by rw [sum_marginal, hp1]
  have hq : ∀ i a, marginal q i a = marginal p i a := fun i a => marginal_prod _ hm1 i a
  have h1 : ∀ x, x ∉ univ.image cell → p x = q x := fun x hx => hS x (by simpa using hx)
  have h2 : ∀ i (a : Fin (r i)), p (cell (some ⟨i, a⟩)) = q (cell (some ⟨i, a⟩)) := by
    intro i a
    have := hq i a.succ
    rw [marginal_eq, marginal_eq] at this
    have hc : cell (some ⟨i, a⟩) ∈ univ.filter (fun x : Joint n r => x i = a.succ) := by
      simp [cell_some_self]
    rw [← Finset.add_sum_erase _ _ hc, ← Finset.add_sum_erase _ _ hc] at this
    have hr : ∑ x ∈ (univ.filter (fun x : Joint n r => x i = a.succ)).erase (cell (some ⟨i, a⟩)), q x
        = ∑ x ∈ (univ.filter (fun x : Joint n r => x i = a.succ)).erase (cell (some ⟨i, a⟩)), p x := by
      refine Finset.sum_congr rfl (fun x hx => (h1 x ?_).symm)
      rw [Finset.mem_erase, Finset.mem_filter] at hx
      intro hxB
      rw [Finset.mem_image] at hxB
      obtain ⟨o, _, rfl⟩ := hxB
      exact hx.1 (by rw [cell_eq o i a hx.2.2])
    linarith
  have h12 : ∀ x, x ≠ cell none → p x = q x := by
    intro x hx
    by_cases hxB : x ∈ univ.image cell
    · rw [Finset.mem_image] at hxB
      obtain ⟨o, _, rfl⟩ := hxB
      rcases o with _ | ⟨i, a⟩
      · exact absurd rfl hx
      · exact h2 i a
    · exact h1 x hxB
  have hq1 : ∑ x, q x = 1 := sum_prod _ hm1
  have h3 : p (cell none) = q (cell none) := by
    have e1 := hp1
    rw [← hq1, ← Finset.add_sum_erase _ _ (mem_univ (cell none)),
      ← Finset.add_sum_erase _ _ (mem_univ (cell none))] at e1
    have : ∑ x ∈ univ.erase (cell none), p x = ∑ x ∈ univ.erase (cell none), q x :=
      Finset.sum_congr rfl (fun x hx => h12 x (Finset.ne_of_mem_erase hx))
    linarith
  intro x
  by_cases hx : x = cell none
  · rw [hx]; exact h3
  · exact h12 x hx

lemma card_S : ((univ.image (cell (n := n) (r := r)))ᶜ).card = (∏ i, (r i + 1)) - (1 + ∑ i, r i) := by
  classical
  rw [Finset.card_compl, Finset.card_image_of_injective _ cell_inj, Finset.card_univ,
    Fintype.card_option, Fintype.card_sigma, Fintype.card_pi]
  simp only [Fintype.card_fin]
  congr 1
  ring

lemma minimal (T : Finset (Joint n r)) (hT : Sufficient T) :
    Fintype.card (Joint n r) ≤ (1 + ∑ i, r i) + T.card := by
  classical
  by_contra hlt
  push Not at hlt
  let M : Matrix (Option (Σ i : Fin n, Fin (r i)) ⊕ T) (Joint n r) ℝ := fun k x =>
    match k with
    | Sum.inl none => 1
    | Sum.inl (some ⟨i, a⟩) => if x i = a.succ then 1 else 0
    | Sum.inr t => if x = t.1 then 1 else 0
  have hdim : Module.finrank ℝ (Option (Σ i : Fin n, Fin (r i)) ⊕ T → ℝ) <
      Module.finrank ℝ (Joint n r → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card,
      Fintype.card_sum, Fintype.card_option, Fintype.card_sigma, Fintype.card_coe]
    simp only [Fintype.card_fin]
    omega
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := Matrix.mulVecLin M) hdim
  obtain ⟨d, hdk, hd0⟩ := (Submodule.ne_bot_iff _).mp hker
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hdk
  have comp : ∀ k, ∑ x, M k x * d x = 0 := fun k => by
    have := congrFun hdk k
    simpa [Matrix.mulVec, dotProduct] using this
  have hsum : ∑ x, d x = 0 := by simpa [M] using comp (Sum.inl none)
  have hT0 : ∀ t ∈ T, d t = 0 := by
    intro t ht
    simpa [M] using comp (Sum.inr ⟨t, ht⟩)
  have hmarg_succ : ∀ i (a : Fin (r i)), marginal d i a.succ = 0 := by
    intro i a
    have := comp (Sum.inl (some ⟨i, a⟩))
    simp only [M, ite_mul, one_mul, zero_mul] at this
    exact this
  have hmarg : ∀ i (a : Fin (r i + 1)), marginal d i a = 0 := by
    intro i a
    refine Fin.cases ?_ (fun b => hmarg_succ i b) a
    have := sum_marginal d i
    rw [Fin.sum_univ_succ, hsum] at this
    simp only [hmarg_succ, Finset.sum_const_zero, add_zero] at this
    exact this
  -- build the counterexample
  set g : ∀ j : Fin n, Fin (r j + 1) → ℝ := fun j _ => 1 / ((r j : ℝ) + 1) with hgdef
  have hg : ∀ j, ∑ b, g j b = 1 := by
    intro j
    simp only [hgdef, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  set c0 : ℝ := ∏ j, 1 / ((r j : ℝ) + 1) with hc0
  have hc0pos : 0 < c0 := Finset.prod_pos (fun j _ => by positivity)
  have hu : ∀ x : Joint n r, ∏ j, g j (x j) = c0 := fun x => rfl
  have hne : ∃ x, d x ≠ 0 := by
    by_contra h
    push Not at h
    exact hd0 (funext h)
  obtain ⟨x0, hx0⟩ := hne
  set c : ℝ := ∑ x, |d x| with hcdef
  have hle : ∀ x, |d x| ≤ c := fun x =>
    Finset.single_le_sum (f := fun x => |d x|) (fun y _ => abs_nonneg (d y)) (mem_univ x)
  have hcpos : 0 < c := lt_of_lt_of_le (abs_pos.mpr hx0) (hle x0)
  set e : ℝ := c0 / c with hedef
  have hepos : 0 < e := div_pos hc0pos hcpos
  set p : Joint n r → ℝ := fun x => (∏ j, g j (x j)) + e * d x with hpdef
  have hmp : ∀ i a, marginal p i a = g i a := by
    intro i a
    rw [hpdef, marginal_lin, marginal_prod g hg, hmarg, mul_zero, add_zero]
  have hp0 : ∀ x, 0 ≤ p x := by
    intro x
    simp only [hpdef, hu]
    have h1 : |e * d x| ≤ c0 := by
      rw [abs_mul, abs_of_pos hepos, hedef, div_mul_eq_mul_div, div_le_iff₀ hcpos]
      exact mul_le_mul_of_nonneg_left (hle x) hc0pos.le
    have := neg_abs_le (e * d x)
    linarith
  have hp1 : ∑ x, p x = 1 := by
    simp only [hpdef]
    rw [Finset.sum_add_distrib, sum_prod g hg, ← Finset.mul_sum, hsum, mul_zero, add_zero]
  have hprod : ∀ x : Joint n r, ∏ i, marginal p i (x i) = c0 := by
    intro x
    simp only [hmp]
    exact hu x
  have := hT p hp0 hp1 (fun x hx => by rw [hprod]; simp [hpdef, hu, hT0 x hx]) x0
  rw [hprod] at this
  simp only [hpdef, hu] at this
  have : e * d x0 = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hepos.ne'
  · exact hx0 h

end P188724
theorem OMA.solution : type_of% @OMA.S_mo_188724.main := by
  intro n _ r
  refine ⟨(Finset.univ.image P188724.cell)ᶜ, P188724.suff, P188724.card_S, fun T hT => ?_⟩
  rw [P188724.card_S]
  have := P188724.minimal T hT
  rw [Fintype.card_pi] at this
  simp only [Fintype.card_fin] at this
  omega
