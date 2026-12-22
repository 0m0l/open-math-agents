import OMAStatements.S_mo_454616
import Mathlib

namespace OMA.MO454616

open OMA.S_mo_454616

open OMA.S_mo_454616

theorem main' : 
    ∀ (K V B D C A : Type) (p : K → V) (lattice : Nat → V)
      (mul : Nat → V → V) (pow : Nat → B → B) (unit : B)
      (exp : V → B) (cexp : K → D) (includeD : D → B)
      (flat : D → C) (forget : C → B) (compare : A → C),
    (∀ e : Nat → Nat → V, ∃ v, ∀ i j, v ≠ e i j) →
    (∀ v, ∃ k, p k = v) →
    (∀ n x y, mul n x = mul n y → x = y) →
    (∀ n v, pow n (exp v) = exp (mul n v)) →
    (∀ v, exp v = unit → ∃ j, v = lattice j) →
    (∀ k, includeD (cexp k) = exp (p k)) →
    (∀ d, forget (flat d) = includeD d) →
    (∀ a, ∃ n, pow n (forget (compare a)) = unit) →
    ∃ d, (∀ n, pow n (forget (flat d)) ≠ unit) ∧ ∀ a, compare a ≠ flat d
    := by
  intro K V B D C A p lattice mul pow unit exp cexp includeD flat forget compare hunc hp hmul hpow hexp hD hflat htors
  classical
  obtain ⟨v, hv⟩ := hunc (fun n j => if h : ∃ u, mul n u = lattice j then h.choose else lattice 0)
  have hvl : ∀ n j, mul n v ≠ lattice j := by
    intro n j hnj
    have hex : ∃ u, mul n u = lattice j := ⟨v, hnj⟩
    apply hv n j
    simp only [dif_pos hex]
    exact hmul n _ _ (hnj.trans hex.choose_spec.symm)
  obtain ⟨k, hk⟩ := hp v
  have hd : ∀ n, pow n (forget (flat (cexp k))) ≠ unit := by
    intro n hn
    rw [hflat, hD, hk, hpow] at hn
    obtain ⟨j, hj⟩ := hexp _ hn
    exact hvl n j hj
  refine ⟨cexp k, hd, ?_⟩
  intro a ha
  obtain ⟨n, hn⟩ := htors a
  rw [ha] at hn
  exact hd n hn

end OMA.MO454616

theorem OMA.solution : type_of% @OMA.S_mo_454616.main := by
  exact OMA.MO454616.main'
