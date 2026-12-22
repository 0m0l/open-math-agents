import OMAStatements.S_mo_110844
import Mathlib
-- Credit: @pankajarm

namespace OMA.X288w2

open OMA.S_mo_110844

theorem hodge_nonneg_eq {d e : ℤ} (hd : 0 ≤ d) (he : 0 ≤ e) (h : hodge d e) :
    d = 0 ∧ e = 0 := by
  obtain ⟨u, v, hu, hv, h⟩ := h
  have := h v (-u) (by ring)
  have h1 : 0 ≤ v ^ 2 * d := by positivity
  have h2 : 0 ≤ (-u) ^ 2 * e := by positivity
  have h3 : v ^ 2 * d = 0 := by linarith
  have h4 : (-u) ^ 2 * e = 0 := by linarith
  have hv2 : v ^ 2 ≠ 0 := by positivity
  have hu2 : (-u) ^ 2 ≠ 0 := by
    have : 0 < (-u) ^ 2 := by nlinarith
    omega
  exact ⟨(mul_eq_zero.mp h3).resolve_left hv2, (mul_eq_zero.mp h4).resolve_left hu2⟩

theorem central_of {G : Type} [Group G] (H : Subgroup G) (t : G)
    (hcov : ∀ g, g ∈ H ∨ g * t ∈ H) (ht : t * t = 1)
    (hcomm : ∀ h : H, (h : G) * t = t * h) (g : G) : g * t = t * g := by
  rcases hcov g with hg | hg
  · exact hcomm ⟨g, hg⟩
  · have e := hcomm ⟨g * t, hg⟩
    simp only at e
    have hti : t⁻¹ = t := by rw [inv_eq_iff_mul_eq_one]; exact ht
    calc g * t = g * t * t * t⁻¹ := by group
      _ = t * (g * t) * t⁻¹ := by rw [e]
      _ = t * g := by rw [hti, mul_assoc, mul_assoc, ht, mul_one]

theorem sol : type_of% @OMA.S_mo_110844.main := by
  intro I _ d G _ H s K Y _ q hd hsum hpair hfin hidx hsH hss hcov hcomm hq hker
  obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < d i := by
    by_contra hc
    push Not at hc
    have : ∑ i, d i ≤ 0 := Finset.sum_nonpos (fun i _ => hc i)
    omega
  have huniq : ∀ j, j = i₀ := by
    intro j
    by_contra hj
    have := (hodge_nonneg_eq (hd _) (hd _) (hpair i₀ j (Ne.symm hj))).1
    omega
  have hKtop : ∀ i, K i = ⊤ := by
    intro i
    rw [huniq i]
    have hf := hfin i₀ hi₀
    by_contra hne
    have h1 : (K i₀).index ≠ 1 := fun h => hne (Subgroup.index_eq_one.mp h)
    have h0 : (K i₀).index ≠ 0 := hf.index_ne_zero
    have hgt : 1 < (K i₀).index := by omega
    have := hodge_nonneg_eq (hd i₀) (by
      have : (1 : ℤ) ≤ ((K i₀).index : ℤ) - 1 := by
        have : (2 : ℤ) ≤ ((K i₀).index : ℤ) := by exact_mod_cast hgt
        linarith
      have := hd i₀
      positivity) (hidx i₀ hf hgt)
    omega
  refine ⟨hKtop, ?_, ?_⟩
  · set t := s i₀
    have hcomm' : ∀ h : H, (h : G) * t = t * h := by
      intro h
      exact hcomm i₀ h (by rw [hKtop i₀]; exact Subgroup.mem_top _)
    have hcent : ∀ g, g * t = t * g :=
      central_of H t (hcov i₀) (hss i₀) hcomm'
    have hti : t⁻¹ = t := by rw [inv_eq_iff_mul_eq_one]; exact hss i₀
    -- the normal closure is contained in {1, t}
    let N : Subgroup G :=
      { carrier := {g | g = 1 ∨ g = t}
        mul_mem' := by
          intro a b ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · left; simp
          · right; simp
          · right; simp
          · left; exact hss i₀
        one_mem' := Or.inl rfl
        inv_mem' := by
          intro a ha
          rcases ha with rfl | rfl
          · left; simp
          · right; exact hti }
    have hNn : N.Normal := by
      constructor
      intro n hn g
      rcases hn with rfl | rfl
      · left; simp
      · right
        show g * t * g⁻¹ = t
        rw [hcent g]; group
    have hsub : Subgroup.normalClosure (Set.range s) ≤ N := by
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨j, rfl⟩
      right
      rw [huniq j]
    intro a b hab
    simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype] at hab
    have hm : (a : G) * (b : G)⁻¹ ∈ q.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hab, mul_inv_cancel]
    rw [hker] at hm
    rcases hsub hm with h | h
    · exact Subtype.ext (mul_inv_eq_one.mp h)
    · exfalso
      apply hsH i₀
      show t ∈ H
      rw [← h]
      exact H.mul_mem a.2 (H.inv_mem b.2)
  · intro y
    obtain ⟨g, rfl⟩ := hq y
    rcases hcov i₀ g with hg | hg
    · exact ⟨⟨g, hg⟩, rfl⟩
    · refine ⟨⟨g * s i₀, hg⟩, ?_⟩
      simp only [MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype]
      have : s i₀ ∈ q.ker := by
        rw [hker]; exact Subgroup.subset_normalClosure ⟨i₀, rfl⟩
      rw [map_mul, MonoidHom.mem_ker.mp this, mul_one]

end OMA.X288w2

theorem OMA.solution : type_of% @OMA.S_mo_110844.main := OMA.X288w2.sol
