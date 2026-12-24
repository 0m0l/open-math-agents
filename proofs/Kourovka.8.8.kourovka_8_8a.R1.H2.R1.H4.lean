import OMAReductions.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1
import Mathlib

/-! Britton's lemma rules out torsion outside conjugates of the base group. -/

-- Credit: @bigdegenenergy

namespace OMA.P_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H4

open HNNExtension HNNExtension.NormalWord

private theorem pinch {G : Type} [Group G] {A B : Subgroup G} (φ : A ≃* B)
    (j : ℤˣ) (g : G) (hg : g ∈ toSubgroup A B j) :
    ∃ k : G, (t ^ (j : ℤ) : HNNExtension G A B φ) * of g * t ^ ((-j : ℤˣ) : ℤ) = of k := by
  rcases Int.units_eq_one_or j with rfl | rfl
  · exact ⟨φ ⟨g, hg⟩, by simpa using (equiv_eq_conj (φ := φ) ⟨g, hg⟩).symm⟩
  · exact ⟨φ.symm ⟨g, hg⟩, by simpa using (equiv_symm_eq_conj (φ := φ) ⟨g, hg⟩).symm⟩

private theorem torsion_free_hnn (G : Type) [Group G] (A B : Subgroup G)
    (φ : A ≃* B) (hG : ∀ g : G, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1) :
    ∀ g : HNNExtension G A B φ, ∀ n : ℕ, n ≠ 0 → g ^ n = 1 → g = 1 := by
  classical
  let E := HNNExtension G A B φ
  let i : G →* E := of
  let T : E := t
  let letter (p : ℤˣ × G) := T ^ (p.1 : ℤ) * i p.2
  let eval (l : List (ℤˣ × G)) := (l.map letter).prod
  have happ (l₁ l₂ : List (ℤˣ × G)) : eval (l₁ ++ l₂) = eval l₁ * eval l₂ := by
    simp [eval, List.prod_append]
  have move_head (w : ReducedWord G A B) :
      ∃ w' : ReducedWord G A B, w'.toList.length = w.toList.length ∧
        (w'.head = 1 ∨ w'.toList = []) ∧ IsConj (w.prod φ) (w'.prod φ) := by
    rcases List.eq_nil_or_concat w.toList with he | ⟨l, x, he⟩
    · exact ⟨w, rfl, Or.inr he, IsConj.refl _⟩
    rw [List.concat_eq_append] at he
    let y : ℤˣ × G := (x.1, x.2 * w.head)
    have hc := List.isChain_append.mp (he ▸ w.chain)
    have hnew : (l ++ [y]).IsChain
        (fun a b : ℤˣ × G => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) := by
      refine hc.1.append (by simp) (fun q hq p hp => ?_)
      obtain rfl : y = p := by simpa using hp
      exact hc.2.2 q hq x (by simp)
    refine ⟨⟨1, l ++ [y], hnew⟩, by rw [he]; simp, Or.inl rfl, ?_⟩
    refine isConj_iff.mpr ⟨(i w.head)⁻¹, ?_⟩
    change (i w.head)⁻¹ * (i w.head * eval w.toList) * ((i w.head)⁻¹)⁻¹ =
      i 1 * eval (l ++ [y])
    rw [he, happ, happ, inv_inv]
    simp [eval, letter, y, mul_assoc]
  intro g n hn hg
  let P (k : ℕ) := ∃ w : ReducedWord G A B, w.toList.length = k ∧ IsConj g (w.prod φ)
  have hP : ∃ k, P k := by
    obtain ⟨d⟩ := TransversalPair.nonempty G A B
    let w := NormalWord.equiv φ d g
    exact ⟨w.toList.length, w.toReducedWord, rfl,
      (NormalWord.equiv φ d).symm_apply_apply g ▸ IsConj.refl _⟩
  obtain ⟨w₀, hl₀, hc₀⟩ := Nat.find_spec hP
  obtain ⟨w, hlw, hheadw, hshift⟩ := move_head w₀
  have hlen := hlw.trans hl₀
  have hconj := hc₀.trans hshift
  have hw : (w.prod φ) ^ n = 1 := by
    obtain ⟨u, hu⟩ := isConj_iff.mp hconj
    rw [← hu, conj_pow, hg, mul_one, mul_inv_cancel]
  suffices h : w.prod φ = 1 by
    obtain ⟨u, hu⟩ := isConj_iff.mp hconj.symm
    simpa [h] using hu.symm
  by_cases hempty : w.toList = []
  · have hw' : i (w.head ^ n) = 1 := by
      simpa [ReducedWord.prod, hempty, ← map_pow] using hw
    have hg' : w.head ^ n = 1 := HNNExtension.of_injective φ (hw'.trans (map_one i).symm)
    simp [ReducedWord.prod, hempty, hG _ _ hn hg']
  have hheadone := hheadw.resolve_right hempty
  have hboundary :
      ∀ x ∈ w.toList.getLast?, ∀ y ∈ w.toList.head?, x.2 ∈ toSubgroup A B x.1 → x.1 = y.1 := by
    intro x hx y hy hxG
    by_contra hxy
    obtain ⟨y', l, hl⟩ := List.exists_cons_of_ne_nil hempty
    have hyy : y' = y := by simpa [hl] using hy
    subst y'
    rcases List.eq_nil_or_concat l with rfl | ⟨m, x', rfl⟩
    · exact hxy (congrArg Prod.fst (by simpa [hl] using hx : y = x)).symm
    have hlist' : w.toList = (y :: m) ++ [x'] := by
      simpa [List.concat_eq_append] using hl
    have hxx : x' = x := by
      rw [hlist', List.getLast?_append] at hx
      simpa using hx
    subst x'
    have hlist : w.toList = y :: (m ++ [x]) := hlist'
    have hj : y.1 = -x.1 := by
      rcases Int.units_eq_one_or x.1 with hx1 | hx1 <;>
        rcases Int.units_eq_one_or y.1 with hy1 | hy1 <;>
        simp_all
    obtain ⟨z, hz⟩ := pinch φ x.1 x.2 hxG
    have hz' : T ^ (x.1 : ℤ) * i x.2 * T ^ (y.1 : ℤ) = i z := by
      rw [hj]
      exact hz
    have hm : m.IsChain (fun a b : ℤˣ × G => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) :=
      (List.isChain_append.mp (hlist ▸ w.chain).tail).1
    let w' : ReducedWord G A B := ⟨z * y.2, m, hm⟩
    have hshort : IsConj (w.prod φ) (w'.prod φ) := by
      apply isConj_iff.mpr
      let v := i z * (T ^ (y.1 : ℤ))⁻¹
      refine ⟨v, ?_⟩
      change v * (i w.head * eval w.toList) * v⁻¹ = i (z * y.2) * eval m
      rw [hlist, hheadone, map_one, one_mul]
      have hev : eval (y :: (m ++ [x])) =
          (T ^ (y.1 : ℤ) * i y.2) * (eval m * (T ^ (x.1 : ℤ) * i x.2)) := by
        change eval ([y] ++ (m ++ [x])) = _
        rw [happ, happ]
        simp [eval, letter]
      rw [hev]
      calc
        _ = i z * i y.2 * eval m * (T ^ (x.1 : ℤ) * i x.2 * T ^ (y.1 : ℤ)) * (i z)⁻¹ := by
          dsimp only [v]
          group
        _ = _ := by rw [hz', mul_inv_cancel_right, map_mul]
    have hmin := Nat.find_min' hP (show P m.length from ⟨w', rfl, hconj.trans hshort⟩)
    rw [← hlen, hlist] at hmin
    simp at hmin
  let repeatWord (k : ℕ) := (List.replicate k w.toList).flatten
  have hrepeat (k : ℕ) : repeatWord (k + 1) = w.toList ++ repeatWord k := by
    simp [repeatWord, List.replicate_succ]
  have hhead (k : ℕ) : (repeatWord (k + 1)).head? = w.toList.head? := by
    obtain ⟨y, l, hl⟩ := List.exists_cons_of_ne_nil hempty
    simp [hrepeat, hl]
  have hchain (k : ℕ) :
      (repeatWord k).IsChain (fun a b => a.2 ∈ toSubgroup A B a.1 → a.1 = b.1) := by
    induction k with
    | zero => exact List.isChain_nil
    | succ k ih =>
      rw [hrepeat]
      apply w.chain.append ih
      intro x hx y hy
      cases k with
      | zero => simp [repeatWord] at hy
      | succ k => exact hboundary x hx y (hhead k ▸ hy)
  have heval (k : ℕ) : eval (repeatWord k) = eval w.toList ^ k := by
    induction k with
    | zero => simp [repeatWord, eval]
    | succ k ih => rw [hrepeat, happ, ih, pow_succ']
  let wn : ReducedWord G A B := ⟨1, repeatWord n, hchain n⟩
  have hprod : wn.prod φ = 1 := by
    change i 1 * eval (repeatWord n) = 1
    rw [map_one, one_mul, heval]
    simpa [ReducedWord.prod, hheadone, eval, letter, T, i] using hw
  have hnil : repeatWord n = [] :=
    HNNExtension.ReducedWord.toList_eq_nil_of_mem_of_range φ wn
      (hprod.symm ▸ Subgroup.one_mem i.range)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact False.elim (hempty (by simpa [hnil] using (hhead k).symm))

end OMA.P_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Kourovka_8_8_kourovka_8_8a_R1_H2_R1.H4 :=
  OMA.P_Kourovka_8_8_kourovka_8_8a_R1_H2_R1_H4.torsion_free_hnn
