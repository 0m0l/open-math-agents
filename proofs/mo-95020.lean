import OMAStatements.S_mo_95020
import Mathlib

namespace Jet95020

abbrev V (K : Type) := K × K × K
variable {K : Type} [Field K]

def D (v : V K) := v.2.1 * v.2.1 * v.2.2 + v.2.2 * v.2.2 * v.2.2
def B (v : V K) := v.2.1 * v.2.1 * v.2.2
def E (v : V K) := v.2.1 * v.2.1 * v.2.1

def Rel (F G : V K → K) : Prop :=
  ∃ (L I : V K → V K) (u : K), u ≠ 0 ∧
    (∀ v w, L (v + w) = L v + L w) ∧
    (∀ v w, I (v + w) = I v + I w) ∧
    (∀ v, L (I v) = v) ∧ (∀ v, I (L v) = v) ∧
    (∀ v, (L v).1 = 0 ↔ v.1 = 0) ∧
    ∀ v, v.1 = 0 → F (L v) = u * G v

variable {F G : V K → K}

lemma Rel.symm (h : Rel F G) : Rel G F := by
  obtain ⟨L,I,u,hu,a,b,r,s,p,e⟩ := h
  have q (v : V K) : (I v).1 = 0 ↔ v.1 = 0 := by
    simpa only [r] using (p (I v)).symm
  refine ⟨I,L,u⁻¹,inv_ne_zero hu,b,a,s,r,q,?_⟩
  intro v hv
  have t := e (I v) ((q v).mpr hv)
  rw [r] at t
  rw [t, inv_mul_cancel_left₀ hu]

lemma separate (h2 : (2 : K) ≠ 0)
    (g : G (0,0,1) = 0)
    (dg : ∀ w, G (w + (0,0,1)) + G (w - (0,0,1)) = 2 * G w) :
    ¬ Rel D G := by
  rintro ⟨L,I,u,_,a,b,r,s,p,e⟩
  let z : V K := (0,0,1)
  have hz : z.1 = 0 := rfl
  have root : D (L z) = 0 := (e z hz).trans (by rw [show G z = 0 from g, mul_zero])
  have diff (w : V K) (hw : w.1 = 0) :
      D (w + L z) + D (w - L z) = 2 * D w := by
    have hi : (I w).1 = 0 := (p _).mp (by rw [r, hw])
    have plus := e (I w + z) (by simp [hi,hz])
    have minus := e (I w - z) (by simp [hi,hz])
    have sub : L (I w - z) = w - L z := by
      rw [eq_sub_iff_add_eq, ← a, sub_add_cancel, r]
    have base := e (I w) hi
    rw [r] at base
    rw [a, r] at plus
    rw [sub] at minus
    rw [plus, minus, base, ← mul_add, dg]
    ring
  have d₁ := diff (0,1,0) rfl
  have d₂ := diff (0,0,1) rfl
  have x := (p z).mpr hz
  generalize hl : L z = v at root d₁ d₂ x
  rcases v with ⟨x',y,t⟩
  simp [D] at root d₁ d₂ x
  have yt : 2 * 2 * (y * t) = 0 := by linear_combination d₁
  have yt' := (mul_eq_zero.mp ((mul_eq_zero.mp yt).resolve_left (mul_ne_zero h2 h2)))
  have ht : t = 0 := by
    rcases yt' with hy | ht
    · simp [hy, mul_eq_zero] at root
      exact root
    · exact ht
  have hy : y = 0 := by
    rw [ht] at d₂
    have h : 2 * (y * y) = 0 := by linear_combination d₂
    exact eq_zero_of_mul_self_eq_zero ((mul_eq_zero.mp h).resolve_left h2)
  have zero : L z = 0 := by rw [hl,x,hy,ht]; rfl
  have iz : I 0 = 0 := by simpa using (b 0 0).symm
  have zz : z = 0 := by rw [← s z, zero, iz]
  exact one_ne_zero (show (1 : K) = 0 from congrArg (fun v : V K => v.2.2) zz)

lemma distinct : ¬ Rel (@E K _) B := by
  rintro ⟨L,I,u,hu,a,_,_,_,_,e⟩
  have h := e (0,1,0) rfl
  have k := e (0,0,1) rfl
  have m := e ((0,1,0) + (0,0,1)) (by simp)
  rw [a] at m
  simp [E,B,mul_eq_zero] at h k
  simp [E,B,h,k,Ne.symm hu] at m

end Jet95020

open Jet95020

theorem OMA.solution : type_of% @OMA.S_mo_95020.main := by
  intro K inst h2
  intro W addV smulV IsLin IsLinMap IsQuadMap C A₁ A₂ A₃ D₄ D₅ Ej ADE
  let X : W := (1,0,0)
  let Y : W := (0,1,0)
  let sq : W → K := fun v => v.1 * v.1
  have rank (c : K) (l f g k : W → K) (hc : c ≠ 0) (hl : IsLin l)
      (gx : g X = 1) (gy : g Y = 1) (gs : g (addV X Y) = 2) :
      ¬ C (fun v => c * (l v * l v)) f g k := by
    rintro ⟨L,I,Q,u,m,a,_,_,_,_,hu,_,e,_⟩
    have x := e X
    have y := e Y
    have s := e (addV X Y)
    dsimp only at x y s
    rw [gx, mul_one] at x
    rw [gy, mul_one] at y
    rw [a.1, hl.1, gs] at s
    have h : 2 * c * (l (L X) * l (L Y)) = 0 := by
      linear_combination s - x - y
    rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero h2 hc)) with t | t
    · exact hu (by rw [← x, t]; ring)
    · exact hu (by rw [← y, t]; ring)
  have noA (c : K) (l f : W → K) (hc : c ≠ 0) (hl : IsLin l) :
      let q := fun v => c * (l v * l v)
      ¬ C q f A₁.1 A₁.2 ∧ ¬ C q f A₂.1 A₂.2 ∧ ¬ C q f A₃.1 A₃.2 := by
    refine ⟨rank c l f _ _ hc hl ?_ ?_ ?_, rank c l f _ _ hc hl ?_ ?_ ?_,
      rank c l f _ _ hc hl ?_ ?_ ?_⟩ <;> norm_num [A₁,A₂,A₃,X,Y,addV]
  have necessary (q f : W → K) (h : ADE q f) :
      (¬ ∀ v, q v = 0) ∧
      (∀ (c : K) (l : W → K), c ≠ 0 → IsLin l →
        (∀ v, q v = c * (l v * l v)) →
        ¬ ∃ m : W → K, ∀ v, f v = l v * m v) := by
    constructor
    · intro z
      have aux (g k : W → K) (gx : g X = 1) : ¬ C q f g k := by
        rintro ⟨L,I,Q,u,m,_,_,_,_,_,hu,_,e,_⟩
        exact hu (by simpa [gx,z] using (e X).symm)
      rcases h with h|h|h|h|h|h <;> exact aux _ _ (by simp [X,A₁,A₂,A₃,D₄,D₅,Ej]) h
    · rintro c l hc hl eq ⟨m,hm⟩
      rw [funext eq] at h
      obtain ⟨n₁,n₂,n₃⟩ := noA c l f hc hl
      have aux (g : W → K) (v : W) (hv : v.1 = 0) (hg : g v = 1) :
          ¬ C (fun w => c * (l w * l w)) f sq g := by
        rintro ⟨L,I,Q,u,b,_,_,_,_,_,hu,_,e,d⟩
        have t := e v
        simp [sq,hv,hc,mul_eq_zero] at t
        have r := d v
        simp [hl.1,hm,t,sq,hv,hg] at r
        exact hu r.symm
      rcases h with h|h|h|h|h|h
      · exact n₁ h
      · exact n₂ h
      · exact n₃ h
      · exact aux D₄.2 (0,0,1) rfl (by simp [D₄]) h
      · exact aux D₅.2 (0,1,1) rfl (by simp [D₅]) h
      · exact aux Ej.2 Y rfl (by simp [Ej,Y]) h
  have reduce (F G : W → K) (h : C sq F sq G) : Rel F G := by
    obtain ⟨L,I,Q,u,m,a,b,r,s,_,hu,_,e,d⟩ := h
    have p (v : W) : (L v).1 = 0 ↔ v.1 = 0 := by
      simpa [sq,mul_eq_zero,hu] using (congrArg (fun t : K => t = 0) (e v) |>.to_iff)
    refine ⟨L,I,u,hu,a.1,b.1,r,s,p,?_⟩
    intro v hv
    simpa [sq,addV,hv,(p v).mpr hv] using d v
  have db : ¬ Rel (@D K _) B := by
    apply separate h2 (by simp [B])
    intro w
    simp [B]
    ring
  have de : ¬ Rel (@D K _) E := by
    apply separate h2 (by simp [E])
    intro w
    simp [E]
    ring
  refine ⟨necessary, ⟨noA, fun h => db (reduce D B h),
    fun h => db (reduce B D h).symm, fun h => de (reduce D E h),
    fun h => de (reduce E D h).symm, fun h => distinct (reduce B E h).symm,
    fun h => distinct (reduce E B h)⟩, ?_, ?_⟩
  · intro f dx dy dz
    refine ⟨by simp [f,dx,dy,dz], ?_, ?_⟩
    · intro t v
      dsimp [f,smulV]
      ring
    · intro h
      exact (necessary _ _ h).2 1 (fun v => v.1) one_ne_zero
        ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ => (one_mul _).symm)
        ⟨fun _ => 0, fun _ => (mul_zero _).symm⟩
  · have complete (g : W → K) :
        C sq (fun v => 2 * v.1 * (v.2.1 * v.2.1) + g v) sq g := by
      refine ⟨id,id,(fun v => (-(v.2.1 * v.2.1),0,0)),1,(fun _ => 0),
        ⟨fun _ _ => rfl, fun _ _ => rfl⟩, ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
        fun _ => rfl, fun _ => rfl, ?_, one_ne_zero, ?_, ?_, ?_⟩
      · intro t v
        simp [smulV]
        ring
      · simp [IsLin]
      · simp
      · intro v
        dsimp [sq,addV]
        ring
    constructor
    · simp only [add_assoc]
      exact complete D₄.2
    · exact complete Ej.2
