import OMAStatements.S_mo_102523

open OMA.S_mo_102523

namespace OMA.P_mo_102523
open MvPolynomial

theorem key {k : Type*} [Field k] {m : ℕ} {G : Type*} (f : Fin m → G → k)
    (p : MvPolynomial (Fin m) k) (g : G) :
    (aeval f p) g = eval (fun i => f i g) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

end OMA.P_mo_102523

theorem OMA.solution : type_of% @OMA.S_mo_102523.main := by
  intro k _ m G _ X _ x
  let f : Fin m → G → k := fun i g => (g • x).val i
  let ψ := (MvPolynomial.aeval f : MvPolynomial (Fin m) k →ₐ[k] (G → k)).rangeRestrict
  have hψ : Function.Surjective ψ := AlgHom.rangeRestrict_surjective _
  have hker : van (zcl (Set.range (fun g : G => (↑(g • x) : Fin m → k)))) = RingHom.ker ψ := by
    ext p
    rw [RingHom.mem_ker]
    have h1 : ψ p = 0 ↔ ∀ g : G, MvPolynomial.eval (fun i => f i g) p = 0 := by
      rw [Subtype.ext_iff]
      constructor
      · intro h g
        have e := OMA.P_mo_102523.key f p g
        have h' : (MvPolynomial.aeval f p) = 0 := h
        rw [← e, h']
        rfl
      · intro h
        show MvPolynomial.aeval f p = 0
        funext g
        rw [OMA.P_mo_102523.key]
        exact h g
    rw [h1]
    constructor
    · intro hp g
      have hmem : (fun i => f i g) ∈ zcl (Set.range (fun g : G => (↑(g • x) : Fin m → k))) := by
        intro q hq
        unfold van at hq
        have h2 := (Ideal.mem_iInf.mp hq) ⟨(fun i => f i g), ⟨g, rfl⟩⟩
        exact RingHom.mem_ker.mp h2
      unfold van at hp
      have h3 := (Ideal.mem_iInf.mp hp) ⟨_, hmem⟩
      exact RingHom.mem_ker.mp h3
    · intro h
      unfold van
      refine Ideal.mem_iInf.mpr ?_
      rintro ⟨y, hy⟩
      rw [RingHom.mem_ker]
      apply hy
      unfold van
      refine Ideal.mem_iInf.mpr ?_
      rintro ⟨z, g, rfl⟩
      rw [RingHom.mem_ker]
      exact h g
  have hadj : Algebra.adjoin k (Set.range (fun i : Fin m => fun g : G => (g • x).val i))
      = (MvPolynomial.aeval f).range := by
    rw [Algebra.adjoin_range_eq_range_aeval]
  rw [hker, hadj]
  exact ⟨Ideal.quotientKerAlgEquivOfSurjective hψ⟩
