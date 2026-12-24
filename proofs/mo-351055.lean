import OMAStatements.S_mo_351055
import Mathlib
-- Credit: @pankajarm

namespace OMA.X351

open OMA.S_mo_351055

section
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]

theorem z0 (F : M → N) (h : ∀ u v, F (u + v) = F u + F v) : F 0 = 0 :=
  (AddMonoidHom.mk' F h).map_zero

theorem zneg (F : M → N) (h : ∀ u v, F (u + v) = F u + F v) (u : M) : F (-u) = -F u :=
  (AddMonoidHom.mk' F h).map_neg u

theorem zsub (F : M → N) (h : ∀ u v, F (u + v) = F u + F v) (u v : M) : F (u - v) = F u - F v :=
  (AddMonoidHom.mk' F h).map_sub u v

theorem crefl (m1 : M → M) (h : ∀ u v, m1 (u + v) = m1 u + m1 v) (f : M) :
    Cohomologous m1 f f := ⟨0, by rw [sub_self, z0 m1 h]⟩

theorem csymm (m1 : M → M) (h : ∀ u v, m1 (u + v) = m1 u + m1 v) {f g : M} :
    Cohomologous m1 f g → Cohomologous m1 g f := by
  rintro ⟨k, hk⟩
  refine ⟨-k, ?_⟩
  rw [zneg m1 h, ← hk]; abel

theorem ctrans (m1 : M → M) (h : ∀ u v, m1 (u + v) = m1 u + m1 v) {f g l : M} :
    Cohomologous m1 f g → Cohomologous m1 g l → Cohomologous m1 f l := by
  rintro ⟨k1, hk1⟩ ⟨k2, hk2⟩
  refine ⟨k1 + k2, ?_⟩
  rw [h, ← hk1, ← hk2]; abel

theorem cmap (m1M : M → M) (m1N : N → N) (F : M → N) (hF : ∀ u v, F (u + v) = F u + F v)
    (hc : ∀ u, m1N (F u) = F (m1M u)) {f g : M} :
    Cohomologous m1M f g → Cohomologous m1N (F f) (F g) := by
  rintro ⟨k, hk⟩
  exact ⟨F k, by rw [hc, ← hk, zsub F hF]⟩

end

theorem allParts : type_of% @OMA.S_mo_351055.main := by
  intro R ObA ObB _ HomA HomB _ _ _ _ m1A m2A m3A σA eA m1B m2B m3B σB eB F0 F1 F2 G0 G1 G2 Φ Ψ
    hA hB hF hG hJ
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := hA
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ := hB
  obtain ⟨f1, f2, f3, f4, f5⟩ := hF
  obtain ⟨g1, g2, g3, g4, g5⟩ := hG
  obtain ⟨j1, j2, j3, j4, j5, j6, j7, j8, j9, j10⟩ := hJ
  have m1A0 : ∀ X Y, m1A X Y 0 = 0 := fun X Y => z0 _ (a1 X Y)
  have m2A0l : ∀ X Y Z (f : HomA X Y), m2A X Y Z 0 f = 0 :=
    fun X Y Z f => z0 (fun g => m2A X Y Z g f) (fun u v => a3 X Y Z u v f)
  have m2A0r : ∀ X Y Z (g : HomA Y Z), m2A X Y Z g 0 = 0 :=
    fun X Y Z g => z0 _ (a4 X Y Z g)
  have m1B0 : ∀ X Y, m1B X Y 0 = 0 := fun X Y => z0 _ (b1 X Y)
  have F10 : ∀ X Y, F1 X Y 0 = 0 := fun X Y => z0 _ (f1 X Y)
  have G10 : ∀ X Y, G1 X Y 0 = 0 := fun X Y => z0 _ (g1 X Y)
  have Φ0 : ∀ X Y, Φ X Y 0 = 0 := fun X Y => z0 _ (j1 X Y)
  have Ψ0 : ∀ X Y, Ψ X Y 0 = 0 := fun X Y => z0 _ (j3 X Y)
  -- part 2a
  have p2a : ∀ X Y : ObA, ∀ f : HomA X Y,
      IsCocycle (m1A X Y) f → IsCocycle (m1B (F0 X) (F0 Y)) (F1 X Y f) := by
    intro X Y f hf
    show m1B _ _ (F1 X Y f) = 0
    rw [f2, show m1A X Y f = 0 from hf, F10]
  have gco : ∀ X Y : ObB, ∀ f : HomB X Y,
      IsCocycle (m1B X Y) f → IsCocycle (m1A (G0 X) (G0 Y)) (G1 X Y f) := by
    intro X Y f hf
    show m1A _ _ (G1 X Y f) = 0
    rw [g2, show m1B X Y f = 0 from hf, G10]
  have ηco : ∀ X : ObA, IsCocycle (m1A X (G0 (F0 X))) (Φ X (F0 X) (eB (F0 X))) := by
    intro X
    show m1A _ _ _ = 0
    rw [j2, show m1B _ _ (eB (F0 X)) = 0 from b12 _, Φ0]
  have εco : ∀ Y : ObB, IsCocycle (m1B (F0 (G0 Y)) Y) (Ψ (G0 Y) Y (eA (G0 Y))) := by
    intro Y
    show m1B _ _ _ = 0
    rw [j4, show m1A _ _ (eA (G0 Y)) = 0 from a12 _, Ψ0]
  have rc : ∀ X : ObA, ∀ Y : ObB, ∀ u : HomB (F0 X) Y,
      IsCocycle (m1B (F0 X) Y) u →
      Cohomologous (m1A X (G0 Y)) (Φ X Y u)
        (m2A X (G0 (F0 X)) (G0 Y) (G1 (F0 X) Y u) (Φ X (F0 X) (eB (F0 X)))) := by
    intro X Y u hu
    have c1 := j8 X (F0 X) Y u (eB (F0 X)) hu (b12 _)
    have c2 := cmap (m1B (F0 X) Y) (m1A X (G0 Y)) (Φ X Y) (j1 X Y) (j2 X Y) (b14 _ _ u hu)
    exact ctrans _ (a1 _ _) (csymm _ (a1 _ _) c2) c1
  have rd : ∀ X : ObA, ∀ Y : ObB, ∀ v : HomA X (G0 Y),
      IsCocycle (m1A X (G0 Y)) v →
      Cohomologous (m1B (F0 X) Y) (Ψ X Y v)
        (m2B (F0 X) (F0 (G0 Y)) Y (Ψ (G0 Y) Y (eA (G0 Y))) (F1 X (G0 Y) v)) := by
    intro X Y v hv
    have c1 := j9 X (G0 Y) Y v (eA (G0 Y)) hv (a12 _)
    have c2 := cmap (m1A X (G0 Y)) (m1B (F0 X) Y) (Ψ X Y) (j3 X Y) (j4 X Y) (a13 _ _ v hv)
    exact ctrans _ (b1 _ _) (csymm _ (b1 _ _) c2) c1
  refine ⟨⟨?_, ?_, ?_⟩, ⟨p2a, ?_, ?_⟩, ?_⟩
  · intro X Y Z g f hg hf
    show m1A X Z (m2A X Y Z g f) = 0
    rw [a5, show m1A Y Z g = 0 from hg, show m1A X Y f = 0 from hf, m2A0l, m2A0r, add_zero]
  · intro X Y Z g g' f f' hg hf' ⟨a, ha⟩ ⟨b, hb⟩
    have hg0 : m1A Y Z g = 0 := hg
    have hf0 : m1A X Y f' = 0 := hf'
    have hff : f = f' + m1A X Y b := by rw [← hb]; abel
    have hgg : g = g' + m1A Y Z a := by rw [← ha]; abel
    have e1 : m2A X Y Z g f = m2A X Y Z g f' + m2A X Y Z g (m1A X Y b) := by
      rw [hff, a4]
    have e2 : m2A X Y Z g f' = m2A X Y Z g' f' + m2A X Y Z (m1A Y Z a) f' := by
      rw [hgg, a3]
    refine ⟨m2A X Y Z (σA Y Z g) b + m2A X Y Z a f', ?_⟩
    rw [a1, a5, a5, a7, a6, hg0, hf0, neg_zero, m2A0l, m2A0r, e1, e2]
    abel
  · intro W X Y Z h g f hh hg hf
    refine ⟨m3A W X Y Z h g f, ?_⟩
    rw [a8, show m1A Y Z h = 0 from hh, show m1A X Y g = 0 from hg,
      show m1A W X f = 0 from hf, a9, a10, a11, add_zero, add_zero, add_zero]
  · intro X Y f f' hc
    exact cmap (m1A X Y) (m1B (F0 X) (F0 Y)) (F1 X Y) (f1 X Y) (f2 X Y) hc
  · intro X Y Z g f hg hf
    refine ⟨F2 X Y Z g f, ?_⟩
    rw [f3, show m1A Y Z g = 0 from hg, show m1A X Y f = 0 from hf, f4, f5, add_zero, add_zero]
  · dsimp only
    refine ⟨ηco, εco, rc, rd, ?_, ?_, ?_, ?_⟩
    · intro X X' f hf
      have r := rc X (F0 X') (F1 X X' f) (p2a _ _ f hf)
      have n := j7 X X' (F0 X') f (eB (F0 X')) hf (b12 _)
      have u := cmap (m1B (F0 X) (F0 X')) (m1A X (G0 (F0 X'))) (Φ X (F0 X')) (j1 _ _) (j2 _ _)
        (b13 _ _ (F1 X X' f) (p2a _ _ f hf))
      exact ctrans _ (a1 _ _) (csymm _ (a1 _ _) r) (ctrans _ (a1 _ _) (csymm _ (a1 _ _) u) n)
    · intro Y Y' g hg
      have r := rd (G0 Y) Y' (G1 Y Y' g) (gco _ _ g hg)
      have n := j10 (G0 Y) Y Y' g (eA (G0 Y)) hg (a12 _)
      have u := cmap (m1A (G0 Y) (G0 Y')) (m1B (F0 (G0 Y)) Y') (Ψ (G0 Y) Y') (j3 _ _) (j4 _ _)
        (a14 _ _ (G1 Y Y' g) (gco _ _ g hg))
      exact ctrans _ (b1 _ _) (csymm _ (b1 _ _) n) (ctrans _ (b1 _ _) u r)
    · intro X
      have r := rd X (F0 X) _ (ηco X)
      exact ctrans _ (b1 _ _) (csymm _ (b1 _ _) r) (j5 X (F0 X) _ (b12 _))
    · intro Y
      have r := rc (G0 Y) Y _ (εco Y)
      exact ctrans _ (a1 _ _) (csymm _ (a1 _ _) r) (j6 (G0 Y) Y _ (a12 _))

end OMA.X351

theorem OMA.solution : type_of% @OMA.S_mo_351055.main := OMA.X351.allParts
