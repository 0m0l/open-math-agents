import OMAStatements.S_mo_438515
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_438515
namespace PlaneWitness

abbrev P := ℝ × ℝ
def D (a b : P) := (a.1-b.1)^2 + (a.2-b.2)^2
def C (a b c d : P) := D a b = D c d
def L (a b : P) (t : ℝ) : P :=
  ((1-t)*a.1+t*b.1, (1-t)*a.2+t*b.2)
def B (a b c : P) := ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ b = L a c t

lemma nn (a b : P) : 0 ≤ D a b := add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma sep {a b : P} (h : D a b = 0) : a = b := by
  unfold D at h
  apply Prod.ext <;> nlinarith [sq_nonneg (a.1-b.1), sq_nonneg (a.2-b.2)]

lemma construct (a b c q : P) : ∃ x, B q a x ∧ C a x b c := by
  by_cases e : q = a
  · subst q
    refine ⟨(a.1 + Real.sqrt (D b c), a.2), ⟨0, le_rfl, zero_le_one, ?_⟩, ?_⟩
    · ext <;> simp [L]
    · change (_ - (_ + Real.sqrt (D b c)))^2 + (a.2-a.2)^2 = D b c
      nlinarith [Real.sq_sqrt (nn b c)]
  have h : 0 < D q a := (nn q a).lt_of_ne (fun z => e (sep z.symm))
  let t := Real.sqrt (D b c / D q a)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have ht' : 0 < 1+t := by linarith
  refine ⟨L q a (1+t), ⟨1/(1+t), div_nonneg zero_le_one ht'.le,
    (div_le_iff₀ ht').2 (by linarith), ?_⟩, ?_⟩
  · ext <;> simp only [L] <;> field_simp <;> ring
  · have eq : t^2 * D q a = D b c :=
      (eq_div_iff h.ne').mp (Real.sq_sqrt (div_nonneg (nn b c) h.le))
    exact Eq.trans (show D a (L q a (1+t)) = t^2 * D q a by unfold D L; dsimp; ring) eq

lemma rev {a b c : P} (h : B a b c) : B c b a := by
  obtain ⟨t,h1,h2,rfl⟩ := h
  exact ⟨1-t, by linarith, by linarith, by ext <;> simp only [L] <;> ring⟩

lemma pasch (a p c b q : P) (hp : B a p c) (hq : B b q c) :
    ∃ x, B p x b ∧ B q x a := by
  obtain ⟨t,ht,ht',rfl⟩ := rev hp
  obtain ⟨s,hs,hs',rfl⟩ := rev hq
  by_cases h : s*t = 1
  · have : s = 1 := by nlinarith
    subst s
    have : t = 1 := by linarith
    subst t
    exact ⟨a, ⟨0, le_rfl, zero_le_one, by simp [L]⟩, ⟨1, zero_le_one, le_rfl, by simp [L]⟩⟩
  have hd : 0 < 1-s*t := sub_pos.mpr (lt_of_le_of_ne (by nlinarith) h)
  refine ⟨L (L c a t) b (s*(1-t)/(1-s*t)), ⟨_, div_nonneg
    (mul_nonneg hs (sub_nonneg.mpr ht')) hd.le, (div_le_iff₀ hd).2 (by nlinarith), rfl⟩,
    ⟨t*(1-s)/(1-s*t), div_nonneg (mul_nonneg ht (sub_nonneg.mpr hs')) hd.le,
    (div_le_iff₀ hd).2 (by nlinarith), ?_⟩⟩
  ext <;> simp only [L] <;> field_simp <;> ring

lemma left (a c : P) (t : ℝ) : D a (L a c t) = t^2 * D a c := by
  simp only [D,L]; ring

lemma right (a c : P) (t : ℝ) : D (L a c t) c = (1-t)^2 * D a c := by
  simp only [D,L]; ring

lemma middle (a c d : P) (t : ℝ) :
    D (L a c t) d = (1-t)*D a d + t*D c d - t*(1-t)*D a c := by
  simp only [D,L]; ring

lemma model : TarskiAxioms B C := by
  refine ⟨?_, ?_, ?_, construct, ?_, ?_, pasch⟩
  · intro a b; unfold C D; ring
  · intro a b p q r s hp hr; exact Eq.trans (Eq.symm hp) hr
  · intro a b c h; exact sep (Eq.trans h (by simp [D]))
  · intro a b c d A B' C' d' h hb hb' h1 h2 h3 h4
    obtain ⟨t,ht,hu,rfl⟩ := hb
    obtain ⟨s,hs,hv,rfl⟩ := hb'
    unfold C at *
    rw [left,left] at h1
    rw [right,right] at h2
    have pos : 0 < t^2 * D a c := by
      rw [← left]
      exact (nn _ _).lt_of_ne (fun z => h (sep z.symm))
    have eq : (t*(1-s))^2 = (s*(1-t))^2 := by
      apply mul_right_cancel₀ (show D a c ≠ 0 from fun e => by rw [e,mul_zero] at pos; exact lt_irrefl _ pos)
      calc
        _ = (1-s)^2 * (t^2 * D a c) := by ring
        _ = s^2 * ((1-t)^2 * D a c) := by rw [h1,h2]; ring
        _ = _ := by ring
    have ts : t = s := by
      have := (sq_eq_sq₀ (mul_nonneg ht (sub_nonneg.mpr hv))
        (mul_nonneg hs (sub_nonneg.mpr hu))).mp eq
      linarith
    subst s
    have ne : t ≠ 0 := by intro e; simp [e] at pos
    have e := mul_left_cancel₀ (pow_ne_zero 2 ne) h1
    rw [middle,middle,h3,e] at h4
    apply mul_left_cancel₀ ne
    linarith
  · intro a b h
    obtain ⟨t,_,_,rfl⟩ := h
    ext <;> simp only [L] <;> ring

lemma midpoint {a b c : P} (h : b = L a c (1/2)) : B a b c :=
  ⟨1/2, by norm_num, by norm_num, h⟩

universe u
def BU (a b c : ULift.{u} P) := B a.down b.down c.down
def CU (a b c d : ULift.{u} P) := C a.down b.down c.down d.down
lemma lifted : TarskiAxioms BU.{u} CU := by
  refine ⟨fun a b => model.reversal _ _, fun _ _ _ _ _ _ => model.transitivity _ _ _ _ _ _,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro a b c e
    exact ULift.ext _ _ (model.congruenceIdentity _ _ _ e)
  · intro a b c q
    obtain ⟨x,h⟩ := construct a.down b.down c.down q.down
    exact ⟨⟨x⟩,h⟩
  · intro a b c d a' b' c' d' h
    exact model.fiveSegments _ _ _ _ _ _ _ _ (fun e => h (ULift.ext _ _ e))
  · intro a b h
    exact ULift.ext _ _ (model.betweennessIdentity _ _ h)
  · intro a p c b q h k
    obtain ⟨x,hx⟩ := pasch _ _ _ _ _ h k
    exact ⟨⟨x⟩,hx⟩

end PlaneWitness
open PlaneWitness

-- With AB of length 2 the constructed side AC has squared length 3.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438515.main) := by
  intro h
  let r := Real.sqrt 2
  have hr : r^2 = 2 := Real.sq_sqrt (by norm_num)
  have g : ∀ a o b m d c : P, a ≠ b → C a o o b → IsRight B C a o b →
      B a m b → C a m m b → IsRight B C m o d → C o d o a →
      IsRight B C c m a → C c m o d → C a c a b := by
    intro a o b m d c e h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    obtain ⟨x,hx⟩ := h₂
    obtain ⟨y,hy⟩ := h₅
    obtain ⟨z,hz⟩ := h₇
    exact h lifted ⟨a⟩ ⟨o⟩ ⟨b⟩ ⟨m⟩ ⟨d⟩ ⟨c⟩ (fun k => e (congrArg ULift.down k))
      h₁ ⟨⟨x⟩,hx⟩ h₃ h₄ ⟨⟨y⟩,hy⟩ h₆ ⟨⟨z⟩,hz⟩ h₈
  have bad := g (-1,0) (0,-1) (1,0) (0,0) (r,-1) (0,r)
    (by norm_num) (by norm_num [C,D])
    ⟨(1,-2), midpoint (by ext <;> norm_num [L]), by norm_num [C,D], by norm_num [C,D]⟩
    (midpoint (by ext <;> norm_num [L])) (by norm_num [C,D])
    ⟨(0,-2), midpoint (by ext <;> norm_num [L]), by norm_num [C,D], by norm_num [C,D]⟩
    (by simp only [C,D]; nlinarith)
    ⟨(0,-r), midpoint (by ext <;> simp only [L] <;> ring),
      by simp only [C,D]; ring, by simp only [C,D]; ring⟩
    (by simp only [C,D]; ring)
  simp only [C,D] at bad
  nlinarith
