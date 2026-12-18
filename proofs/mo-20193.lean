import OMAStatements.S_mo_20193
import Mathlib.Tactic

open OMA.S_mo_20193

lemma W46_bd_add {E S : Type} [Fintype E] [Fintype S] (p : E → Equiv.Perm S)
    (z1 z2 : Chain E S) (w : S → ℤ) :
    boundary p (fun i j => z1 i j + z2 i j) w = boundary p z1 w + boundary p z2 w := by
  simp only [boundary, add_mul, Finset.sum_add_distrib]

lemma W46_bd_loop {E S : Type} [Fintype E] [Fintype S] [DecidableEq E] [DecidableEq S]
    (p : E → Equiv.Perm S) (z0 z1 z2 : Chain E S) (w : S → ℤ) :
    boundary p (fun i j => z0 i j + (z1 i j - z2 i j)) w =
      boundary p z0 w + boundary p z1 w - boundary p z2 w := by
  simp only [boundary, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

lemma W46_bd_delta {E S : Type} [Fintype E] [Fintype S] [DecidableEq E] [DecidableEq S]
    (p : E → Equiv.Perm S) (e : E) (s : S) (w : S → ℤ) :
    boundary p (fun i j => if i = e then if j = s then 1 else 0 else 0) w = w s - w (p e s) := by
  simp [boundary, ite_mul, Finset.sum_ite_eq']

lemma W46_bd_edge {E S : Type} [Fintype E] [Fintype S] [DecidableEq E] [DecidableEq S]
    (p : E → Equiv.Perm S) (a : E × Bool) (s : S) (w : S → ℤ) :
    boundary p (fun i j => if i = a.1 then
      (if a.2 then (if j = s then 1 else 0) else (if p a.1 j = s then -1 else 0)) else 0) w =
      w s - w (step p a s) := by
  obtain ⟨e, b⟩ := a
  cases b
  · simp only [boundary, step, Bool.false_eq_true, if_false]
    rw [Finset.sum_eq_single e (fun b _ hb => by simp [hb]) (by simp)]
    simp only [if_true, ite_mul, zero_mul, neg_mul, one_mul]
    simp only [← Equiv.eq_symm_apply, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Equiv.apply_symm_apply]
    ring
  · simp only [boundary, step, if_true]
    simp [ite_mul, Finset.sum_ite_eq']

lemma W46_bd_lifted {E S : Type} [Fintype E] [Fintype S] [DecidableEq E] [DecidableEq S]
    (p : E → Equiv.Perm S) (u : Word E) (s : S) (w : S → ℤ) :
    boundary p (lifted p u s) w = w s - w (dest p u s) := by
  induction u generalizing s with
  | nil => simp [boundary, lifted, dest]
  | cons a u ih =>
    have e : lifted p (a :: u) s = fun i j => (if i = a.1 then
      (if a.2 then (if j = s then 1 else 0) else (if p a.1 j = s then -1 else 0)) else 0) +
        lifted p u (step p a s) i j := by
      funext i j; rfl
    rw [e, W46_bd_add, W46_bd_edge, ih]
    simp only [dest]
    ring

lemma W46_handles_closed (v : Bool → Bool → ℤ) : closed mono (handles v) := by
  intro w
  simp [boundary, Fintype.sum_option, handles, mono]

theorem OMA.solution : type_of% @OMA.S_mo_20193.main := by
  refine ⟨?_, ?_, ?_, ?_, W46_handles_closed, ?_, ?_⟩
  · intro E S _ _ _ _ p o r hr
    refine ⟨?_, ?_⟩
    · intro e s w
      rw [show loop p (fun j => lifted p (r j) o) e s = fun i j =>
        (if i = e then if j = s then 1 else 0 else 0) +
          (lifted p (r s) o i j - lifted p (r (p e s)) o i j) from rfl]
      rw [W46_bd_loop, W46_bd_delta, W46_bd_lifted, W46_bd_lifted, hr, hr]
      ring
    · intro z hz i j
      have hz' := hz (fun k => lifted p (r k) o i j)
      simp only [boundary] at hz'
      simp only [loop, mul_add, Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib]
      simp only [mul_sub, Finset.sum_sub_distrib] at hz'
      rw [sub_eq_zero.mpr (sub_eq_zero.mp hz'), add_zero]
      simp [mul_ite, Finset.sum_ite_eq]
  · intro E S _ _ _ _ p u s w
    exact W46_bd_lifted p u s w
  · intro u
    induction u with
    | nil => intro i j; simp [lifted, downstairs]
    | cons a u ih =>
      intro i j
      have h := ih i j
      obtain ⟨e, b⟩ := a
      rcases e with _ | c <;> cases b <;> cases j <;>
        simp [lifted, step, mono, downstairs] <;> split_ifs <;> omega
  · intro σ
    have hinj := σ.injective
    cases hf : σ false <;> cases ht : σ true
    · exact absurd (hinj (hf.trans ht.symm)) (by decide)
    · left; intro s; cases s <;> simp [hf, ht]
    · right; intro s; cases s <;> simp [mono, hf, ht]
    · exact absurd (hinj (hf.trans ht.symm)) (by decide)
  · intro z hz
    have h0 := hz (fun s => if s then 0 else 1)
    simp [boundary, Fintype.sum_option, mono] at h0
    refine ⟨fun i j => z (some i) j, ⟨z none false, 0, ?_⟩, ?_⟩
    · intro i j
      rcases i with _ | c
      · cases j <;> simp [handles, cap] <;> linarith
      · simp [handles, cap]
    · rintro v' ⟨a, b, hab⟩
      funext c j
      have := hab (some c) j
      simp [handles, cap] at this
      exact this.symm
  · refine ⟨handles (fun _ j => if j then 1 else 0), W46_handles_closed _, ?_⟩
    rintro ⟨a, b, h⟩
    have := h (some false) true
    simp [handles, cap] at this
