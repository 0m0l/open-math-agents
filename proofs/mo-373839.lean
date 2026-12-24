import OMAStatements.S_mo_373839
import Mathlib

namespace OMA.H373839
open OMA.S_mo_373839

lemma ev (x y z : ℤ) (h : x*x*x + 2*y*y*y + 4*z*z*z - 6*x*y*z = 0) : ∃ a, x = 2*a := by
  rcases Int.even_or_odd' x with ⟨a, ha | ha⟩
  · exact ⟨a, ha⟩
  · exfalso; subst ha
    have : (2:ℤ) ∣ 1 := ⟨-(4*a^3+6*a^2+3*a + y^3+2*z^3 - 3*(2*a+1)*y*z), by linear_combination h⟩
    norm_num at this

lemma half (t : ℤ) (h : 2 * t = 0) : t = 0 := by omega

lemma key : ∀ n : ℕ, ∀ x y z : ℤ, x.natAbs + y.natAbs + z.natAbs ≤ n →
    x*x*x + 2*y*y*y + 4*z*z*z - 6*x*y*z = 0 → x = 0 ∧ y = 0 ∧ z = 0 := by
  intro n
  induction n with
  | zero => intro x y z h _; omega
  | succ n ih =>
    intro x y z hn h
    obtain ⟨a, rfl⟩ := ev x y z h
    have h1 : y*y*y + 2*z*z*z + 4*a*a*a - 6*y*z*a = 0 := half _ (by linear_combination h)
    obtain ⟨b, rfl⟩ := ev y z a h1
    have h2 : z*z*z + 2*a*a*a + 4*b*b*b - 6*z*a*b = 0 := half _ (by linear_combination h1)
    obtain ⟨c, rfl⟩ := ev z a b h2
    have h3 : a*a*a + 2*b*b*b + 4*c*c*c - 6*a*b*c = 0 := half _ (by linear_combination h2)
    by_cases hz : a = 0 ∧ b = 0 ∧ c = 0
    · omega
    · have := ih a b c (by omega) h3
      omega

lemma normzero (u : Vec3) : norm3 2 u = 0 ↔ u = (0, 0, 0) := by
  obtain ⟨x, y, z⟩ := u
  constructor
  · intro h
    have h' : x*x*x + 2*y*y*y + 4*z*z*z - 6*x*y*z = 0 := by
      simp only [norm3] at h; linear_combination h
    obtain ⟨h1, h2, h3⟩ := key _ x y z le_rfl h'
    subst h1 h2 h3; rfl
  · intro h; simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [norm3]

lemma discid (D : Int) (u v : Vec3) :
    binDisc (sliceForm D u v) = -27 * D * D * (norm3 D (rev3 (cross3 u v)) * norm3 D (rev3 (cross3 u v))) := by
  obtain ⟨u1, u2, u3⟩ := u
  obtain ⟨v1, v2, v3⟩ := v
  simp only [binDisc, sliceForm, norm3, rev3, cross3]
  ring

end OMA.H373839

open OMA.S_mo_373839 OMA.H373839 in
theorem OMA.solution : type_of% @OMA.S_mo_373839.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro D u v x y
    obtain ⟨u1, u2, u3⟩ := u
    obtain ⟨v1, v2, v3⟩ := v
    constructor
    · simp only [evalCubic, sliceForm, norm3, linComb3]; ring
    · simp only [norm3, mulRing]; ring
  · intro D u v _
    exact discid D u v
  · refine ⟨normzero, ?_⟩
    intro A hA
    obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩⟩ := A
    refine ⟨?_, ?_⟩
    · intro hm
      rw [normzero] at hm
      simp only [rev3, cross3, Prod.mk.injEq] at hm
      obtain ⟨h1, h2, h3⟩ := hm
      have hd : det3 ⟨(a1, a2, a3), (b1, b2, b3), (c1, c2, c3)⟩ =
          c1 * (a2 * b3 - a3 * b2) + c2 * (a3 * b1 - a1 * b3) + c3 * (a1 * b2 - a2 * b1) := by
        simp only [det3, cross3]; ring
      rw [h1, h2, h3] at hd
      unfold isGL3Z at hA
      rcases hA with h | h <;> rw [h] at hd <;> norm_num at hd
    · rw [discid, discid]
      simp only [norm3, rev3, cross3]
      ring
  · intro D p q r s u v hdet u' v' _ _
    rw [discid, discid]
    have : norm3 D (rev3 (cross3 u' v')) = (p*s-q*r)^3 * norm3 D (rev3 (cross3 u v)) := by
      obtain ⟨u1, u2, u3⟩ := u
      obtain ⟨v1, v2, v3⟩ := v
      simp only [u', v', norm3, rev3, cross3, linComb3]; ring
    rw [this]
    rcases hdet with h | h <;> rw [h] <;> ring
  · refine ⟨by decide, ⟨⟨(1,0,0), (0,0,1), (0,1,0)⟩, Or.inr (by decide), by decide, by decide⟩,
      ⟨⟨(0,1,0), (0,0,1), (1,0,0)⟩, Or.inl (by decide), by decide, ?_⟩⟩
    intro x y
    exact ⟨x*x*x + 2*y*y*y, by simp only [evalCubic, sliceForm, norm3]; ring⟩
