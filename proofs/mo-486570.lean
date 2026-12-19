import OMAStatements.S_mo_486570
import Mathlib

namespace OMA.P486570

open OMA.S_mo_486570

/-- formulas whose values climb strictly until they reach the top -/
def g : ℕ → F
  | 0 => F.bot
  | k+1 => F.disj (F.var k) (F.imp (F.var k) (g k))

theorem ev_g_zero {n : ℕ} (u : Nat → C n) : ev u (g 0) = 0 := rfl

theorem ev_g_succ {n : ℕ} (u : Nat → C n) (k : ℕ) :
    ev u (g (k+1)) = max (u k) (gi (u k) (ev u (g k))) := rfl

theorem le_gi {n : ℕ} (z t : C n) : t ≤ gi z t := by
  unfold gi; split_ifs
  · exact le_top
  · exact le_refl _

theorem g_le_succ {n : ℕ} (u : Nat → C n) (k : ℕ) : ev u (g k) ≤ ev u (g (k+1)) := by
  rw [ev_g_succ]
  exact (le_gi _ _).trans (le_max_right _ _)

theorem g_lt_succ {n : ℕ} (u : Nat → C n) (k : ℕ) (h : ev u (g k) < ⊤) :
    ev u (g k) < ev u (g (k+1)) := by
  rw [ev_g_succ]
  unfold gi
  split_ifs with hz
  · exact lt_of_lt_of_le h (le_max_right _ _)
  · push Not at hz
    exact lt_of_lt_of_le hz (le_max_left _ _)

theorem g_mono {n : ℕ} (u : Nat → C n) : Monotone (fun k => ev u (g k)) :=
  monotone_nat_of_le_succ (g_le_succ u)

theorem g_chain {n : ℕ} (u : Nat → C n) (k : ℕ) :
    ∀ d, ev u (g k) < ev u (g (k+d+1)) ∨ ev u (g k) = ⊤ := by
  intro d
  induction d with
  | zero =>
    rcases lt_or_eq_of_le (le_top : ev u (g k) ≤ ⊤) with h | h
    · left; exact g_lt_succ u k h
    · right; exact h
  | succ d ih =>
    rcases ih with h | h
    · left
      exact lt_of_lt_of_le h (g_le_succ u (k+d+1))
    · right; exact h

/-- the substituted formula for a chain value -/
def E (n : ℕ) (t : C n) : F := if t = ⊤ then F.imp F.bot F.bot else g t.val

theorem ev_top_formula {m : ℕ} (u : Nat → C m) : ev u (F.imp F.bot F.bot) = ⊤ := by
  show gi (0 : C m) 0 = ⊤
  unfold gi
  rw [if_pos (le_refl _)]

theorem zero_ne_top (n : ℕ) : (0 : C n) ≠ ⊤ := by
  intro h
  have := congrArg Fin.val h
  simp [Fin.top_eq_last] at this

noncomputable def phi {n m : ℕ} (u : Nat → C m) (t : C n) : C m := ev u (E n t)

theorem phi_top {n m : ℕ} (u : Nat → C m) : phi (n := n) u ⊤ = ⊤ := by
  unfold phi E
  rw [if_pos rfl]
  exact ev_top_formula u

theorem phi_mono {n m : ℕ} (u : Nat → C m) : Monotone (phi (n := n) u) := by
  intro p q hpq
  by_cases hq : q = ⊤
  · rw [hq, phi_top]; exact le_top
  · have hp : p ≠ ⊤ := by
      intro hp; rw [hp] at hpq; exact hq (top_le_iff.mp hpq)
    unfold phi E
    rw [if_neg hp, if_neg hq]
    exact g_mono u (Fin.le_def.mp hpq)

theorem phi_strict {n m : ℕ} (u : Nat → C m) (p q : C n) (hqp : q < p) :
    phi u q < phi u p ∨ phi u q = ⊤ := by
  have hq : q ≠ ⊤ := ne_top_of_lt hqp
  by_cases hp : p = ⊤
  · rw [hp, phi_top]
    rcases lt_or_eq_of_le (le_top : phi u q ≤ ⊤) with h | h
    · left; exact h
    · right; exact h
  · unfold phi E
    rw [if_neg hp, if_neg hq]
    have hlt : q.val < p.val := Fin.lt_def.mp hqp
    obtain ⟨d, hd⟩ : ∃ d, p.val = q.val + d + 1 := ⟨p.val - q.val - 1, by omega⟩
    rw [hd]
    exact g_chain u q.val d

theorem hom {n m : ℕ} (v : Nat → C n) (u : Nat → C m) :
    ∀ f : F, ev u (sub (fun x => E n (v x)) f) = phi u (ev v f) := by
  intro f
  induction f with
  | var x => rfl
  | bot =>
    show (0 : C m) = phi u (0 : C n)
    unfold phi E
    rw [if_neg (zero_ne_top n)]
    rfl
  | conj a b iha ihb =>
    show min (ev u (sub _ a)) (ev u (sub _ b)) = phi u (min (ev v a) (ev v b))
    rw [iha, ihb, (phi_mono u).map_min]
  | disj a b iha ihb =>
    show max (ev u (sub _ a)) (ev u (sub _ b)) = phi u (max (ev v a) (ev v b))
    rw [iha, ihb, (phi_mono u).map_max]
  | imp a b iha ihb =>
    show gi (ev u (sub _ a)) (ev u (sub _ b)) = phi u (gi (ev v a) (ev v b))
    rw [iha, ihb]
    unfold gi
    by_cases hab : ev v a ≤ ev v b
    · rw [if_pos hab, if_pos (phi_mono u hab), phi_top]
    · rw [if_neg hab]
      push Not at hab
      rcases phi_strict u _ _ hab with h | h
      · rw [if_neg (not_le.mpr h)]
      · rw [h]; simp

/-- the valuation that makes `phi` the identity -/
def uN (n : ℕ) : Nat → C n := fun k => ⟨min (k+1) (n+1), by omega⟩

theorem uN_g (n : ℕ) : ∀ k, k ≤ n + 1 → (ev (uN n) (g k)).val = k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    rw [ev_g_succ]
    have hu : (uN n k).val = k + 1 := by simp [uN]; omega
    have hgi : gi (uN n k) (ev (uN n) (g k)) = ev (uN n) (g k) := by
      unfold gi
      rw [if_neg]
      rw [Fin.le_def, hu, h1]; omega
    rw [hgi]
    have : ev (uN n) (g k) ≤ uN n k := by rw [Fin.le_def, hu, h1]; omega
    rw [max_eq_left this, hu]

theorem phi_id (n : ℕ) (t : C n) : phi (uN n) t = t := by
  by_cases ht : t = ⊤
  · rw [ht, phi_top]
  · unfold phi E
    rw [if_neg ht]
    apply Fin.ext
    apply uN_g
    have := t.isLt
    omega

end OMA.P486570

open OMA.S_mo_486570 OMA.P486570 in
theorem OMA.solution : type_of% @OMA.S_mo_486570.main := by
  intro Γ a H n v hΓ
  have hval : ∀ p ∈ Γ, Valid (sub (fun x => E n (v x)) p) := by
    intro p hp m u
    rw [hom v u p, hΓ p hp, phi_top]
  have := H (fun x => E n (v x)) hval n (uN n)
  rw [hom v (uN n) a, phi_id] at this
  exact this
