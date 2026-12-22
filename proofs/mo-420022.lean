import OMAStatements.S_mo_420022
import Mathlib

-- Problem: mo-420022
-- Upstream: https://mathoverflow.net/questions/420022
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_420022
open OMA.S_mo_420022

lemma dimCohom {k A B C : Type} [Field k]
    [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [FiniteDimensional k B]
    [AddCommGroup C] [Module k C]
    (f : A →ₗ[k] B) (g : B →ₗ[k] C) (h : g.comp f = 0) :
    Module.finrank k (Cohom f g) + Module.finrank k (LinearMap.range f) +
      Module.finrank k (LinearMap.range g) = Module.finrank k B := by
  have le : LinearMap.range f ≤ LinearMap.ker g := LinearMap.range_le_ker_iff.mpr h
  unfold Cohom
  rw [← (Submodule.comapSubtypeEquivOfLe le).finrank_eq,
    Submodule.finrank_quotient_add_finrank, add_comm, g.finrank_range_add_finrank_ker]

lemma vanish {k A B : Type} [Field k] [AddCommGroup A] [Module k A]
    [AddCommGroup B] [Module k B] [FiniteDimensional k B]
    {f : A →ₗ[k] B} (h : Module.finrank k f.range = 0) : f = 0 :=
  LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h)

lemma counts {a b c d e f g j u v w ka kc ke kg kj qb qd qf qg qj
    h00 h01 h02 h10 h11 h12 h20 h21 h22 bp bn : ℕ} {x y : ℤ}
    (A : a = 0) (B : b = 0) (F : f = 0) (H : e = 0)
    (D : d = c) (J : j = g)
    (P : h00 = 1) (Q : h20 = h02) (R : h21 = h01) (S : h12 = h10) (T : h22 = h00)
    (U : u + a + b = h10) (V : v + c + d = h11) (W : w + e + f = h12)
    (K1 : a + ka = h00) (K2 : c + kc = h01) (K3 : e + ke = h02)
    (K4 : g + kg = kc) (K5 : j + kj = ke)
    (Q1 : qb + b = h20) (Q2 : qd + d = h21) (Q3 : qf + f = h22)
    (Q4 : qg + g = qb) (Q5 : qj + j = qd)
    (L : 2 * h10 ≤ u + kg) (M : qg + v + kj = bp + bn)
    (N : y = 2 - 2 * (↑(u + kg) : ℤ) + ↑(qg + v + kj))
    (O : 12 * (1 - (h01 : ℤ) + h02) = x + y)
    (I : 3 * ((bp : ℤ) - bn) = x - 2 * y) (Z : 2 * h20 ≤ bp) :
    c = 0 ∧ d = 0 ∧ g = 0 ∧ j = 0 ∧ ka = 1 ∧ u + kg = h10 + h01 ∧
    qg + v + kj = h20 + h11 + h02 ∧ qj + w = u + kg ∧ qf = 1 ∧
    ((h01 = h10 ∧ u + kg = 2 * h10 ∧ bp = 2 * h20 + 1) ∨
    (h01 = h10 + 1 ∧ u + kg = 2 * h10 + 1 ∧ bp = 2 * h20)) := by
  have key : (bp : ℤ) = 2 * h20 + (u + kg : ℕ) - 2 * h01 + 1 := by omega
  have loss : u + kg + c + g = h10 + h01 := by omega
  have zero : c = 0 ∧ g = 0 := by omega
  omega

end OMA.Aux_mo_420022

open OMA.Aux_mo_420022

theorem OMA.solution : type_of% @OMA.S_mo_420022.main := by
  constructor
  · intros
    apply dimCohom
    assumption
  intro k _ E _ _ _ a b c d e f g j bp bn x y hab hcd hef h00 ha hb dual he hf hd hj
    b0 b1 b2 b3 b4 hbound hsum heuler hnoether hsig hpos
  have h20 : Module.finrank k (E 2 0) = Module.finrank k (E 0 2) := dual 2 0
  have h21 : Module.finrank k (E 2 1) = Module.finrank k (E 0 1) := dual 2 1
  have h12 : Module.finrank k (E 1 2) = Module.finrank k (E 1 0) := dual 1 2
  have h22 : Module.finrank k (E 2 2) = Module.finrank k (E 0 0) := dual 2 2
  have ra : Module.finrank k (LinearMap.range a) = 0 := by simp [ha]
  have rb : Module.finrank k (LinearMap.range b) = 0 := by simp [hb]
  have re : Module.finrank k (LinearMap.range e) = 0 := by simp [he]
  have rf : Module.finrank k (LinearMap.range f) = 0 := by simp [hf]
  have u := dimCohom a b hab
  have v := dimCohom c d hcd
  have w := dimCohom e f hef
  have ka := a.finrank_range_add_finrank_ker
  have kc := c.finrank_range_add_finrank_ker
  have ke := e.finrank_range_add_finrank_ker
  have kg := g.finrank_range_add_finrank_ker
  have kj := j.finrank_range_add_finrank_ker
  have qb := (LinearMap.range b).finrank_quotient_add_finrank
  have qd := (LinearMap.range d).finrank_quotient_add_finrank
  have qf := (LinearMap.range f).finrank_quotient_add_finrank
  have qg := (LinearMap.range g).finrank_quotient_add_finrank
  have qj := (LinearMap.range j).finrank_quotient_add_finrank
  obtain ⟨hc, hd0, hg, hj0, rest⟩ :=
    counts ra rb rf re hd hj h00 h20 h21 h12 h22 u v w ka kc ke kg kj qb qd qf qg qj
      hbound hsum heuler hnoether hsig hpos
  exact ⟨vanish hc, vanish hd0, vanish hg, vanish hj0, rest⟩
