import OMAStatements.S_oeis_a045831
import Mathlib

namespace OMA.W216

def g (x : Bool × ℕ) : ℤ := if x.1 then 2 * (x.2 : ℤ) + 1 else -(2 * (x.2 : ℤ) + 1)

def rot (c : Fin 3) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  if c = 0 then v else if c = 1 then (v.2.2, v.1, v.2.1) else (v.2.1, v.2.2, v.1)

def Phi (c : Fin 3) (P Q R : ℤ) : ℤ × ℤ × ℤ := rot c (P, Q + R, Q - R)

theorem g_sq (x : Bool × ℕ) :
    g x ^ 2 = 8 * ((OMA.S_oeis_a045831.triangular x.2 : ℕ) : ℤ) + 1 := by
  have h0 : OMA.S_oeis_a045831.triangular x.2 * 2 = x.2 * (x.2 + 1) :=
    Nat.div_mul_cancel (Nat.even_mul_succ_self x.2).two_dvd
  have h : ((OMA.S_oeis_a045831.triangular x.2 : ℕ) : ℤ) * 2 = (x.2 : ℤ) * (x.2 + 1) := by
    exact_mod_cast h0
  unfold g
  split_ifs <;> linear_combination (-4) * h

theorem g_inj : Function.Injective g := by
  rintro ⟨b, p⟩ ⟨b', p'⟩ h
  cases b <;> cases b' <;> simp [g] at h ⊢ <;> omega

theorem g_odd (x : Bool × ℕ) : g x % 2 = 1 := by
  obtain ⟨b, p⟩ := x
  cases b <;> simp [g]

theorem g_surj (P : ℤ) (h : P % 2 = 1) : ∃ x, g x = P := by
  by_cases hP : 0 < P
  · exact ⟨(true, ((P - 1) / 2).toNat), by simp [g]; omega⟩
  · exact ⟨(false, ((-P - 1) / 2).toNat), by simp [g]; omega⟩

theorem Phi_sod (c : Fin 3) (P Q R : ℤ) (hP : P % 2 = 1) (hQ : Q % 2 = 1) (hR : R % 2 = 1) :
    OMA.S_oeis_a045831.sodaliteVertex (Phi c P Q R) := by
  fin_cases c <;>
    simp [Phi, rot, OMA.S_oeis_a045831.sodaliteVertex, OMA.S_oeis_a045831.pairAllowed] <;> omega

theorem sod_form (v : ℤ × ℤ × ℤ) (h : OMA.S_oeis_a045831.sodaliteVertex v) :
    ∃ c P Q R, P % 2 = 1 ∧ Q % 2 = 1 ∧ R % 2 = 1 ∧ v = Phi c P Q R := by
  obtain ⟨x, y, z⟩ := v
  simp only [OMA.S_oeis_a045831.sodaliteVertex, OMA.S_oeis_a045831.pairAllowed] at h
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩ := h
  rcases Int.emod_two_eq_zero_or_one x with hx | hx
  · rcases Int.emod_two_eq_zero_or_one y with hy | hy
    · refine ⟨2, z, (x + y) / 2, (x - y) / 2, by omega, by omega, by omega, ?_⟩
      simp [Phi, rot, Prod.ext_iff]; omega
    · refine ⟨1, y, (z + x) / 2, (z - x) / 2, by omega, by omega, by omega, ?_⟩
      simp [Phi, rot, Prod.ext_iff]; omega
  · refine ⟨0, x, (y + z) / 2, (y - z) / 2, by omega, by omega, by omega, ?_⟩
    simp [Phi, rot, Prod.ext_iff]; omega

theorem Phi_norm (c : Fin 3) (P Q R : ℤ) :
    (Phi c P Q R).1 ^ 2 + (Phi c P Q R).2.1 ^ 2 + (Phi c P Q R).2.2 ^ 2
      = P ^ 2 + 2 * Q ^ 2 + 2 * R ^ 2 := by
  fin_cases c <;> simp [Phi, rot] <;> ring

theorem Phi_inj (c c' : Fin 3) (P Q R P' Q' R' : ℤ) (hP : P % 2 = 1) (hQ : Q % 2 = 1)
    (hR : R % 2 = 1) (hP' : P' % 2 = 1) (hQ' : Q' % 2 = 1) (hR' : R' % 2 = 1)
    (h : Phi c P Q R = Phi c' P' Q' R') : c = c' ∧ P = P' ∧ Q = Q' ∧ R = R' := by
  fin_cases c <;> fin_cases c' <;> simp [Phi, rot, Prod.ext_iff] at h ⊢ <;> omega

end OMA.W216

open OMA.W216 OMA.S_oeis_a045831 in
theorem OMA.solution : type_of% @OMA.S_oeis_a045831.main := by
  intro k
  split_ifs with hk
  · set m := (k - 5) / 8 with hm
    have hk' : k = 8 * m + 5 := by omega
    let S := {p : ℤ × ℤ × ℤ | sodaliteVertex p ∧ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = (k : ℤ)}
    let A := {p : ℕ × ℕ × ℕ | triangular p.1 + 2 * triangular p.2.1 + 2 * triangular p.2.2 = m}
    let F : (Fin 3 × Bool × Bool × Bool) × A → S := fun x =>
      ⟨Phi x.1.1 (g (x.1.2.1, x.2.1.1)) (g (x.1.2.2.1, x.2.1.2.1)) (g (x.1.2.2.2, x.2.1.2.2)), by
        refine ⟨Phi_sod _ _ _ _ (g_odd _) (g_odd _) (g_odd _), ?_⟩
        rw [Phi_norm, g_sq, g_sq, g_sq]
        have := x.2.2
        simp only [A, Set.mem_ofPred_eq] at this
        push_cast [hk', ← this]
        ring⟩
    have hF : Function.Bijective F := by
      constructor
      · rintro ⟨⟨c, b1, b2, b3⟩, ⟨⟨p, q, r⟩, ht⟩⟩ ⟨⟨c', b1', b2', b3'⟩, ⟨⟨p', q', r'⟩, ht'⟩⟩ h
        have h' := congrArg Subtype.val h
        simp only [F] at h'
        obtain ⟨e1, e2, e3, e4⟩ := Phi_inj _ _ _ _ _ _ _ _ (g_odd _) (g_odd _) (g_odd _)
          (g_odd _) (g_odd _) (g_odd _) h'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (g_inj e2)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (g_inj e3)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (g_inj e4)
        subst e1
        rfl
      · rintro ⟨v, hv, hn⟩
        obtain ⟨c, P, Q, R, hP, hQ, hR, rfl⟩ := sod_form v hv
        obtain ⟨⟨b1, p⟩, rfl⟩ := g_surj P hP
        obtain ⟨⟨b2, q⟩, rfl⟩ := g_surj Q hQ
        obtain ⟨⟨b3, r⟩, rfl⟩ := g_surj R hR
        rw [Phi_norm, g_sq, g_sq, g_sq] at hn
        have ht : triangular p + 2 * triangular q + 2 * triangular r = m := by
          simp only at hn
          omega
        exact ⟨⟨(c, b1, b2, b3), ⟨(p, q, r), ht⟩⟩, rfl⟩
    unfold thetaCoefficient a
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    change Nat.card S = 24 * Nat.card A
    rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_prod]
    simp [Nat.card_eq_fintype_card]
  · unfold thetaCoefficient
    suffices hS : {p : ℤ × ℤ × ℤ | sodaliteVertex p ∧ p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = (k : ℤ)} = ∅ by
      rw [hS, Set.ncard_empty]
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hv hn
    obtain ⟨c, P, Q, R, hP, hQ, hR, rfl⟩ := sod_form v hv
    obtain ⟨⟨b1, p⟩, rfl⟩ := g_surj P hP
    obtain ⟨⟨b2, q⟩, rfl⟩ := g_surj Q hQ
    obtain ⟨⟨b3, r⟩, rfl⟩ := g_surj R hR
    rw [Phi_norm, g_sq, g_sq, g_sq] at hn
    simp only at hn
    omega
