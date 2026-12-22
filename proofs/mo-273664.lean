import OMAStatements.S_mo_273664
import Mathlib
open OMA.S_mo_273664
namespace Butterfly
set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
lemma intersection (A B J G X : Pt) (hn : det (sub J A) (sub G B) ≠ 0) :
    (det (sub X A) (sub J A) = 0 ∧ det (sub X B) (sub G B) = 0) ↔
    X = meet A B J G := by
  simp only [det, sub] at hn
  constructor
  · rintro ⟨hu, hv⟩
    simp only [det, sub] at hu hv
    apply Prod.ext <;> dsimp [meet, det, sub]
    · apply (mul_right_cancel₀ hn)
      field_simp [hn]
      linear_combination (J.1-A.1)*hv - (G.1-B.1)*hu
    · apply (mul_right_cancel₀ hn)
      field_simp [hn]
      linear_combination (J.2-A.2)*hv - (G.2-B.2)*hu
  · intro hx
    subst X
    have ht : (det (sub B A) (sub G B) / det (sub J A) (sub G B)) *
        det (sub J A) (sub G B) = det (sub B A) (sub G B) := div_mul_cancel₀ _ hn
    dsimp [det, sub] at ht
    constructor
    · dsimp [meet, det, sub]; ring
    · dsimp [meet, det, sub]
      linear_combination ht
end Butterfly

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_273664.main := by
  intro a h b e f c d A B X hd
  constructor
  · rintro ⟨J, G, hJ, hG, hd, hn, hu, hv⟩
    let m : Pt := ((J.1+G.1)/2, (J.2+G.2)/2)
    let v : Pt := ((J.1-G.1)/2, (J.2-G.2)/2)
    have hp : (m.1+v.1,m.2+v.2) = J := by dsimp [m,v]; ext <;> ring
    have hm : (m.1-v.1,m.2-v.2) = G := by dsimp [m,v]; ext <;> ring
    refine ⟨m, v, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [v]
      nlinarith [hd]
    · dsimp [m,v]
      simp only [F] at hJ hG
      linear_combination (hJ-hG)/2
    · dsimp [m,v,F]
      simp only [F] at hJ hG
      linear_combination (hJ+hG)/2
    · rw [hp,hm]; exact hn
    · rw [hp,hm]; exact (Butterfly.intersection A B J G X hn).mp ⟨hu,hv⟩
  · rintro ⟨m, v, hd, hgrad, hsum, hn, hx⟩
    refine ⟨(m.1+v.1,m.2+v.2), (m.1-v.1,m.2-v.2), ?_, ?_, ?_, hn, ?_⟩
    · simp only [F] at hsum ⊢
      linear_combination hsum + hgrad
    · simp only [F] at hsum ⊢
      linear_combination hsum - hgrad
    · dsimp
      linear_combination 4*hd
    · exact (Butterfly.intersection A B _ _ X hn).mpr hx
