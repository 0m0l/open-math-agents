import OMAStatements.S_mo_366849

open OMA.S_mo_366849

namespace OMA.P_mo_366849

lemma bounds {g b : ℕ} (r : RibbonGraph g b) :
    r.halfEdges < 6 * (b + 2 * g) + 1 ∧
    r.vertices < 6 * (b + 2 * g) + 1 ∧
    r.edges < 6 * (b + 2 * g) + 1 := by
  classical
  have hv := Fintype.card_congr (Equiv.sigmaFiberEquiv r.vertex)
  have he := Fintype.card_congr (Equiv.sigmaFiberEquiv r.edge)
  simp only [Fintype.card_sigma, Fintype.card_fin] at hv he
  have hV : 3 * r.vertices ≤ r.halfEdges := by
    rw [← hv]
    calc
      3 * r.vertices = ∑ _v : Fin r.vertices, (3 : ℕ) := by
        simp [Finset.sum_const, Nat.mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun v _ => r.degree v)
  have hE : r.halfEdges = 2 * r.edges := by
    rw [← he]
    simp [r.edgeSize, Finset.sum_const, Nat.mul_comm]
  have := r.euler
  omega

abbrev Index (g b : ℕ) :=
  Fin (6 * (b + 2 * g) + 1) × Fin (6 * (b + 2 * g) + 1) ×
    Fin (6 * (b + 2 * g) + 1)

abbrev Code (g b : ℕ) := Σ i : Index g b,
  (Fin i.1.val → Fin i.2.1.val) × (Fin i.1.val → Fin i.2.2.val) ×
    (Fin i.1.val → Fin b) × Equiv.Perm (Fin i.1.val) × Equiv.Perm (Fin i.1.val)

def encode {g b : ℕ} (r : RibbonGraph g b) : Code g b :=
  ⟨(⟨r.halfEdges, (bounds r).1⟩, ⟨r.vertices, (bounds r).2.1⟩,
    ⟨r.edges, (bounds r).2.2⟩),
    r.vertex, r.edge, r.boundary, r.rotate, r.exchange⟩

lemma encode_injective (g b : ℕ) : Function.Injective (@encode g b) := by
  intro r s h
  rcases r with ⟨H,V,E,v,e,bd,rt,ex,hd,he,heu,hbs,hi,hf,hee,hro,hbo,hc⟩
  rcases s with ⟨H',V',E',v',e',bd',rt',ex',hd',he',heu',hbs',hi',hf',hee',hro',hbo',hc'⟩
  have hH : H = H' := congrArg (fun x : Code g b => x.1.1.val) h
  have hV : V = V' := congrArg (fun x : Code g b => x.1.2.1.val) h
  have hE : E = E' := congrArg (fun x : Code g b => x.1.2.2.val) h
  subst H'
  subst V'
  subst E'
  have hp : (v,e,bd,rt,ex) = (v',e',bd',rt',ex') :=
    eq_of_heq (Sigma.mk.inj_iff.mp h).2
  simp only [Prod.mk.injEq] at hp
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := hp
  rfl

end OMA.P_mo_366849

theorem OMA.solution : type_of% @OMA.S_mo_366849.main := by
  intro g b
  exact Finite.of_injective OMA.P_mo_366849.encode (OMA.P_mo_366849.encode_injective g b)
