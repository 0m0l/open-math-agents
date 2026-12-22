import OMAReductions.R_Erdos568_erdos_568_R2
import Mathlib

open Finset SimpleGraph
open scoped Classical

-- Credit: @jeonbik

namespace OMA

theorem solution : OMA.R_Erdos568_erdos_568_R2.H1 := by
  intro W instW R instR b m hb hdeg
  classical
  let d : (W → Fin b) → W → Fin b → ℕ :=
    fun c x i => (univ.filter fun y => R.Adj x y ∧ c y = i).card
  let E : (W → Fin b) → ℕ := fun c => ∑ x, d c x (c x)
  let f : (W → Fin b) → W → W → ℕ :=
    fun c y z => if R.Adj y z ∧ c z = c y then 1 else 0
  have hd_eq : ∀ (c : W → Fin b) (x : W) (i : Fin b),
      d c x i = ∑ z, if R.Adj x z ∧ c z = i then 1 else 0 := by
    intro c x i
    show (univ.filter fun y => R.Adj x y ∧ c y = i).card = _
    exact Finset.card_filter _ _
  have hE_eq : ∀ c : W → Fin b, E c = ∑ y, ∑ z, f c y z := by
    intro c
    apply Finset.sum_congr rfl
    intro y _
    rw [hd_eq]
  obtain ⟨c, -, hcmin⟩ := Finset.exists_min_image univ E
    ⟨fun _ => ⟨0, hb⟩, Finset.mem_univ _⟩
  have hclaim : ∀ x : W, d c x (c x) ≤ m := by
    intro x
    by_contra hgt
    push_neg at hgt
    have hsum : ∑ i, d c x i = R.degree x := by
      calc ∑ i, d c x i
          = ∑ i, #{y ∈ R.neighborFinset x | c y = i} := by
            apply Finset.sum_congr rfl
            intro i _
            show (univ.filter fun y => R.Adj x y ∧ c y = i).card = _
            congr 1
            ext y
            simp [SimpleGraph.mem_neighborFinset, and_comm]
        _ = #(R.neighborFinset x) :=
            (Finset.card_eq_sum_card_fiberwise
              (s := R.neighborFinset x) (t := univ) (f := c)
              (fun y _ => Finset.mem_univ (c y))).symm
        _ = R.degree x := SimpleGraph.card_neighborFinset_eq_degree R x
    obtain ⟨q, hq⟩ : ∃ q, d c x q < d c x (c x) := by
      by_contra hcon
      push_neg at hcon
      have hle : b * d c x (c x) ≤ ∑ i, d c x i := by
        calc b * d c x (c x) = ∑ _i : Fin b, d c x (c x) := by
              simp [Finset.sum_const, Finset.card_univ]
          _ ≤ ∑ i, d c x i := Finset.sum_le_sum fun i _ => hcon i
      have hd := hdeg x
      have hmul : b * m < b * d c x (c x) := mul_lt_mul_of_pos_left hgt hb
      omega
    set c' := Function.update c x q with hc'
    have hsplit : ∀ g : W → Fin b, E g =
        (∑ z ∈ univ.erase x, f g x z) + (∑ y ∈ univ.erase x, f g y x) +
          ∑ y ∈ univ.erase x, ∑ z ∈ univ.erase x, f g y z := by
      intro g
      have hxx : f g x x = 0 := by
        show (if R.Adj x x ∧ g x = g x then 1 else 0) = 0
        rw [if_neg]
        exact fun h => R.irrefl h.1
      have h1 := Finset.add_sum_erase univ (fun y => ∑ z, f g y z)
        (Finset.mem_univ x)
      have h2 := Finset.add_sum_erase univ (f g x) (Finset.mem_univ x)
      have h3 : (∑ y ∈ univ.erase x, ∑ z, f g y z) =
          (∑ y ∈ univ.erase x, f g y x) +
            ∑ y ∈ univ.erase x, ∑ z ∈ univ.erase x, f g y z := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro y _
        exact (Finset.add_sum_erase univ (f g y) (Finset.mem_univ x)).symm
      rw [hE_eq]
      omega
    have hA' : (∑ z ∈ univ.erase x, f c' x z) = d c x q := by
      rw [hd_eq]
      have h := Finset.add_sum_erase univ
        (fun z => if R.Adj x z ∧ c z = q then 1 else 0) (Finset.mem_univ x)
      have hx0 : (if R.Adj x x ∧ c x = q then 1 else 0) = 0 := by
        rw [if_neg]
        exact fun hh => R.irrefl hh.1
      have hcong : (∑ z ∈ univ.erase x, f c' x z) =
          ∑ z ∈ univ.erase x, if R.Adj x z ∧ c z = q then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro z hz
        have hzx : z ≠ x := Finset.ne_of_mem_erase hz
        show (if R.Adj x z ∧ c' z = c' x then 1 else 0) = _
        rw [hc', Function.update_self, Function.update_of_ne hzx]
      omega
    have hA : (∑ z ∈ univ.erase x, f c x z) = d c x (c x) := by
      rw [hd_eq]
      have h := Finset.add_sum_erase univ
        (fun z => if R.Adj x z ∧ c z = c x then 1 else 0) (Finset.mem_univ x)
      have hx0 : (if R.Adj x x ∧ c x = c x then 1 else 0) = 0 := by
        rw [if_neg]
        exact fun hh => R.irrefl hh.1
      have hcong : (∑ z ∈ univ.erase x, f c x z) =
          ∑ z ∈ univ.erase x, if R.Adj x z ∧ c z = c x then 1 else 0 := rfl
      omega
    have hB' : (∑ y ∈ univ.erase x, f c' y x) = d c x q := by
      rw [hd_eq]
      have h := Finset.add_sum_erase univ
        (fun z => if R.Adj x z ∧ c z = q then 1 else 0) (Finset.mem_univ x)
      have hx0 : (if R.Adj x x ∧ c x = q then 1 else 0) = 0 := by
        rw [if_neg]
        exact fun hh => R.irrefl hh.1
      have hcong : (∑ y ∈ univ.erase x, f c' y x) =
          ∑ y ∈ univ.erase x, if R.Adj x y ∧ c y = q then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro y hy
        have hyx : y ≠ x := Finset.ne_of_mem_erase hy
        show (if R.Adj y x ∧ c' x = c' y then 1 else 0) = _
        rw [hc', Function.update_self, Function.update_of_ne hyx]
        by_cases hh : R.Adj x y ∧ c y = q
        · rw [if_pos hh, if_pos ⟨hh.1.symm, hh.2.symm⟩]
        · rw [if_neg hh, if_neg]
          rintro ⟨hadj, hEq⟩
          exact hh ⟨hadj.symm, hEq.symm⟩
      omega
    have hB : (∑ y ∈ univ.erase x, f c y x) = d c x (c x) := by
      rw [hd_eq]
      have h := Finset.add_sum_erase univ
        (fun z => if R.Adj x z ∧ c z = c x then 1 else 0) (Finset.mem_univ x)
      have hx0 : (if R.Adj x x ∧ c x = c x then 1 else 0) = 0 := by
        rw [if_neg]
        exact fun hh => R.irrefl hh.1
      have hcong : (∑ y ∈ univ.erase x, f c y x) =
          ∑ y ∈ univ.erase x, if R.Adj x y ∧ c y = c x then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro y _
        show (if R.Adj y x ∧ c x = c y then 1 else 0) = _
        by_cases hh : R.Adj x y ∧ c y = c x
        · rw [if_pos hh, if_pos ⟨hh.1.symm, hh.2.symm⟩]
        · rw [if_neg hh, if_neg]
          rintro ⟨hadj, hEq⟩
          exact hh ⟨hadj.symm, hEq.symm⟩
      omega
    have hS : (∑ y ∈ univ.erase x, ∑ z ∈ univ.erase x, f c' y z) =
        ∑ y ∈ univ.erase x, ∑ z ∈ univ.erase x, f c y z := by
      apply Finset.sum_congr rfl
      intro y hy
      apply Finset.sum_congr rfl
      intro z hz
      have hyx : y ≠ x := Finset.ne_of_mem_erase hy
      have hzx : z ≠ x := Finset.ne_of_mem_erase hz
      show (if R.Adj y z ∧ c' z = c' y then 1 else 0) =
        if R.Adj y z ∧ c z = c y then 1 else 0
      rw [hc', Function.update_of_ne hzx, Function.update_of_ne hyx]
    have hmin := hcmin c' (Finset.mem_univ c')
    have hs1 := hsplit c'
    have hs2 := hsplit c
    omega
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ
    (fun i => (univ.filter fun y => c y = i).card) ⟨⟨0, hb⟩, Finset.mem_univ _⟩
  refine ⟨univ.filter fun y => c y = i, ?_, ?_⟩
  · have hcard : Fintype.card W =
        ∑ j, (univ.filter fun y => c y = j).card := by
      calc Fintype.card W = #(univ : Finset W) := (Finset.card_univ).symm
        _ = ∑ j, #{y ∈ (univ : Finset W) | c y = j} :=
            Finset.card_eq_sum_card_fiberwise
              (fun y _ => Finset.mem_univ (c y))
    calc Fintype.card W = ∑ j, (univ.filter fun y => c y = j).card := hcard
      _ ≤ ∑ _j : Fin b, (univ.filter fun y => c y = i).card :=
          Finset.sum_le_sum fun j _ => hi j (Finset.mem_univ j)
      _ = b * (univ.filter fun y => c y = i).card := by
          simp [Finset.sum_const, Finset.card_univ]
  · intro x hx
    have hcx : c x = i := by
      simpa using hx
    have hEq : ((univ.filter fun y => c y = i).filter (R.Adj x)).card =
        d c x i := by
      show _ = (univ.filter fun y => R.Adj x y ∧ c y = i).card
      congr 1
      ext y
      simp [and_comm]
    rw [hEq, ← hcx]
    exact hclaim x

end OMA
