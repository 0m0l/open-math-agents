import OMAStatements.S_mo_102915
import Mathlib
-- Credit: @pankajarm

namespace OMA.X183W2A
open OMA.S_mo_102915

theorem neg_eq_of_add {A : Type} {G : AbGroupData A} (h : IsAbGroup G) {a b : A}
    (hab : G.add a b = G.zero) : b = G.neg a := by
  obtain ⟨ha, h0l, h0r, hc, hn⟩ := h
  calc b = G.add G.zero b := (h0l b).symm
    _ = G.add (G.add (G.neg a) a) b := by rw [hc (G.neg a) a, hn]
    _ = G.add (G.neg a) (G.add a b) := ha _ _ _
    _ = G.neg a := by rw [hab, h0r]

theorem eq_of_sub {A : Type} {G : AbGroupData A} (h : IsAbGroup G) {a b : A}
    (hab : G.add a (G.neg b) = G.zero) : a = b := by
  obtain ⟨ha, h0l, h0r, hc, hn⟩ := h
  calc a = G.add a G.zero := (h0r a).symm
    _ = G.add a (G.add (G.neg b) b) := by rw [hc (G.neg b) b, hn]
    _ = G.add (G.add a (G.neg b)) b := (ha _ _ _).symm
    _ = b := by rw [hab, h0l]

theorem neg_sub {A : Type} {G : AbGroupData A} (h : IsAbGroup G) (a b : A) :
    G.add b (G.neg a) = G.neg (G.add a (G.neg b)) := by
  apply neg_eq_of_add h
  obtain ⟨ha, h0l, h0r, hc, hn⟩ := h
  rw [ha, ← ha (G.neg b), hc (G.neg b) b, hn, h0l, hn]

theorem sub_add_sub {A : Type} {G : AbGroupData A} (h : IsAbGroup G) (a b c : A) :
    G.add (G.add a (G.neg b)) (G.add b (G.neg c)) = G.add a (G.neg c) := by
  obtain ⟨ha, h0l, h0r, hc, hn⟩ := h
  rw [ha, ← ha (G.neg b), hc (G.neg b) b, hn, h0l]

theorem chi_const {P1 P2 M : Type} (G2 : AbGroupData P2) (GM : AbGroupData M)
    (phiPush : P1 → P2) (hM : IsAbGroup GM) (chi : P2 → M)
    (hchi : InDualKer G2 GM phiPush chi) (y1 y2 : P2)
    (hr : CosetRel G2 phiPush y1 y2) : chi y1 = chi y2 := by
  obtain ⟨x, hx⟩ := hr
  obtain ⟨⟨h0, hadd, hneg⟩, hk⟩ := hchi
  apply eq_of_sub hM
  rw [← hneg, ← hadd, hx, hk]

theorem part1 :
    ((∀ {J1 J2 : Type} (G1 : AbGroupData J1) (G2 : AbGroupData J2)
        (phiPull : J2 → J1) (phiPush : J1 → J2) (d : Nat),
        IsGroupHom G1 G2 phiPush →
        (∀ x : J2, phiPush (phiPull x) = nsmul G2 d x) →
        ∀ x : J2, phiPull x = G1.zero → nsmul G2 d x = G2.zero) ∧
      (∀ {P1 P2 M : Type} (G1 : AbGroupData P1) (G2 : AbGroupData P2) (GM : AbGroupData M)
        (phiPush : P1 → P2),
        IsAbGroup G2 → IsAbGroup GM →
        IsGroupHom G1 G2 phiPush →
        ((∀ y : P2, CosetRel G2 phiPush y y) ∧
          (∀ y1 y2 : P2, CosetRel G2 phiPush y1 y2 → CosetRel G2 phiPush y2 y1) ∧
          (∀ y1 y2 y3 : P2, CosetRel G2 phiPush y1 y2 → CosetRel G2 phiPush y2 y3 →
            CosetRel G2 phiPush y1 y3)) ∧
        (∀ chi : P2 → M, InDualKer G2 GM phiPush chi →
          ∀ y1 y2 : P2, CosetRel G2 phiPush y1 y2 → chi y1 = chi y2) ∧
        (∀ y1 y2 : P2, ∀ chi : P2 → M, InDualKer G2 GM phiPush chi →
          chi (G2.add y1 y2) = GM.add (chi y1) (chi y2)) ∧
        (∀ x : P1, ∀ chi : P2 → M, InDualKer G2 GM phiPush chi →
          chi (phiPush x) = GM.zero) ∧
        ((∀ y1 y2 : P2, (∀ chi : P2 → M, InDualKer G2 GM phiPush chi → chi y1 = chi y2) →
            CosetRel G2 phiPush y1 y2) →
          ∀ y1 y2 : P2,
            (∀ chi : P2 → M, InDualKer G2 GM phiPush chi → chi y1 = chi y2) ↔
            CosetRel G2 phiPush y1 y2))) := by
  refine ⟨?_, ?_⟩
  · intro J1 J2 G1 G2 phiPull phiPush d hp hd x hx
    rw [← hd, hx, hp.1]
  · intro P1 P2 M G1 G2 GM phiPush h2 hM hp
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro y
      exact ⟨G1.zero, by rw [h2.2.2.2.2, hp.1]⟩
    · rintro y1 y2 ⟨x, hx⟩
      exact ⟨G1.neg x, by rw [hp.2.2, ← hx, neg_sub h2]⟩
    · rintro y1 y2 y3 ⟨x, hx⟩ ⟨x', hx'⟩
      exact ⟨G1.add x x', by rw [hp.2.1, ← hx, ← hx', sub_add_sub h2]⟩
    · intro chi hchi y1 y2 hr
      exact chi_const G2 GM phiPush hM chi hchi y1 y2 hr
    · intro y1 y2 chi hchi
      exact hchi.1.2.1 y1 y2
    · intro x chi hchi
      exact hchi.2 x
    · intro H y1 y2
      exact ⟨H y1 y2, fun hr chi hchi => chi_const G2 GM phiPush hM chi hchi y1 y2 hr⟩

theorem part2a : ∀ c : Fin 3 × Fin 3, (∀ p : Fin 3 × Fin 3, char3Eval c (isog3Push p) = 0) ↔ c.2 = 0 := by
  unfold char3Eval isog3Push; decide

theorem part2e : ∀ f : Fin 3 → Fin 3, (∀ c1 c2 : Fin 3, f (c1 + c2) = f c1 + f c2) →
        ∃ g : Fin 3, ∀ c1 : Fin 3, evIsog3 g c1 = f c1 := by
  intro f hf
  refine ⟨f 1, ?_⟩
  have h0 : f 0 = 0 := by
    have := hf 0 0
    simp only [add_zero] at this
    have h2 : f 0 + f 0 - f 0 = f 0 - f 0 := by rw [← this]
    simpa using h2
  have h2 : f 2 = f 1 + f 1 := hf 1 1
  intro c1
  unfold evIsog3
  fin_cases c1
  · simp [h0]
  · simp
  · simp only [Fin.reduceFinMk, Fin.isValue]
    rw [h2]
    generalize f 1 = t
    fin_cases t <;> decide

theorem part3 : ∀ x : Fin 3 × Fin 3, f9Cube x = (1, 0) → x = (1, 0) := by
  unfold f9Cube f9Mul; decide

end OMA.X183W2A

theorem OMA.solution : type_of% @OMA.S_mo_102915.main := by
  refine ⟨OMA.X183W2A.part1, ⟨OMA.X183W2A.part2a, ?_, ?_, ?_, OMA.X183W2A.part2e, ?_⟩,
    OMA.X183W2A.part3⟩
  · unfold OMA.S_mo_102915.evIsog3; decide
  · unfold OMA.S_mo_102915.evIsog3; decide
  · unfold OMA.S_mo_102915.evIsog3; decide
  · unfold OMA.S_mo_102915.char3Eval; decide
