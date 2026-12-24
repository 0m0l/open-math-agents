import OMAStatements.S_mo_155764
import Mathlib

namespace OMA.P_mo_155764

open OMA.S_mo_155764

private lemma maxDeg_ge_of_mem {d : List ℕ} {x : ℕ} (hx : x ∈ d) : x ≤ maxDeg d := by
  induction d with
  | nil => cases hx
  | cons a t ih =>
    simp only [maxDeg, List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | ht
    · exact le_max_left _ _
    · exact le_trans (ih ht) (le_max_right _ _)

private lemma maxDeg_mem {d : List ℕ} (hd : d ≠ []) : maxDeg d ∈ d := by
  induction d with
  | nil => exact absurd rfl hd
  | cons a t ih =>
    simp only [maxDeg, List.foldr_cons]
    by_cases ht : t = []
    · subst ht; simp [maxDeg]
    · have hm := ih ht
      by_cases hle : a ≤ maxDeg t
      · rw [show t.foldr max 0 = maxDeg t from rfl, max_eq_right hle]
        exact List.mem_cons_of_mem a hm
      · rw [show t.foldr max 0 = maxDeg t from rfl, max_eq_left (le_of_not_ge hle)]
        exact List.mem_cons_self ..

private lemma excessDeg_ge_sub_one_of_mem {d : List ℕ} {x : ℕ} (hx : x ∈ d) :
    x - 1 ≤ excessDeg d := by
  induction d with
  | nil => cases hx
  | cons a t ih =>
    simp only [excessDeg, List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hx with rfl | ht
    · omega
    · have := ih ht; simp only [excessDeg] at this; omega

private lemma excessDeg_ge_length {d : List ℕ} (hge : ∀ x ∈ d, 2 ≤ x) :
    d.length ≤ excessDeg d := by
  induction d with
  | nil => simp [excessDeg]
  | cons a t ih =>
    simp only [List.length_cons, excessDeg, List.map_cons, List.sum_cons]
    have ha : 2 ≤ a := hge a (List.mem_cons_self ..)
    have ht := ih (fun x hx => hge x (List.mem_cons_of_mem a hx))
    simp only [excessDeg] at ht
    omega

private lemma excessDeg_eq_two_of_ge_two {d : List ℕ} (hge : ∀ x ∈ d, 2 ≤ x)
    (he : excessDeg d = 2) : d = [3] ∨ d = [2, 2] := by
  match d with
  | [] => simp [excessDeg] at he
  | [a] =>
    simp only [excessDeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at he
    have ha : 2 ≤ a := hge a (by simp)
    left; congr 1; omega
  | [a, b] =>
    simp only [excessDeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at he
    have ha : 2 ≤ a := hge a (by simp)
    have hb : 2 ≤ b := hge b (by simp)
    right; have : a = 2 := by omega
    have : b = 2 := by omega
    subst_vars; rfl
  | a :: b :: c :: t =>
    have hlen := excessDeg_ge_length hge
    simp only [List.length_cons] at hlen
    omega

private lemma excessDeg_eq_one_of_ge_two {d : List ℕ} (hge : ∀ x ∈ d, 2 ≤ x)
    (he : excessDeg d = 1) : d = [2] := by
  match d with
  | [] => simp [excessDeg] at he
  | [a] =>
    simp only [excessDeg, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at he
    have ha : 2 ≤ a := hge a (by simp)
    congr 1; omega
  | a :: b :: t =>
    have hlen := excessDeg_ge_length hge
    simp only [List.length_cons] at hlen
    omega

private lemma list_eq_all_two_of_max_le {d : List ℕ} (hge : ∀ x ∈ d, 2 ≤ x)
    (hmax : maxDeg d = 2) : excessDeg d = d.length := by
  induction d with
  | nil => simp [excessDeg]
  | cons a t ih =>
    have ha_ge : 2 ≤ a := hge a (List.mem_cons_self ..)
    have ha_le : a ≤ 2 := hmax ▸ maxDeg_ge_of_mem (List.mem_cons_self ..)
    have ha : a = 2 := by omega
    simp only [excessDeg, List.map_cons, List.sum_cons, List.length_cons, ha]
    have ht_eq : ∀ x ∈ t, x = 2 := fun x hx => by
      have h1 := hge x (List.mem_cons_of_mem a hx)
      have h2 := hmax ▸ maxDeg_ge_of_mem (List.mem_cons_of_mem a hx)
      omega
    have hsum : (t.map (fun x => x - 1)).sum = t.length := by
      clear ih ha ha_ge ha_le hge hmax a
      induction t with
      | nil => simp
      | cons b s ihs =>
        have hb : b = 2 := ht_eq b (List.mem_cons_self ..)
        simp only [List.map_cons, List.sum_cons, List.length_cons, hb]
        rw [ihs (fun x hx => ht_eq x (List.mem_cons_of_mem b hx))]; omega
    omega

private lemma hodge_classify (n : ℕ) (d : List ℕ) (hn : 1 ≤ n) (hd : d ≠ [])
    (hge : ∀ x ∈ d, 2 ≤ x) :
    isHodgeLevelZeroCI n d ↔ d = [2] ∨ (d = [3] ∧ n = 2) ∨ (d = [2, 2] ∧ Even n) := by
  constructor
  · rintro ⟨hle, hbound⟩
    set e := excessDeg d
    set m := maxDeg d
    have hm_mem : m ∈ d := maxDeg_mem hd
    have hm_ge : 2 ≤ m := hge m hm_mem
    have he_ge_m : m - 1 ≤ e := excessDeg_ge_sub_one_of_mem hm_mem
    have hlen_le : d.length ≤ e := excessDeg_ge_length hge
    have hlen_pos : 1 ≤ d.length := List.length_pos_iff.mpr hd
    by_cases hm2 : m = 2
    · have he_len : e = d.length := list_eq_all_two_of_max_le hge hm2
      rw [hm2] at hbound
      by_cases heven : Even n
      · rcases heven with ⟨k, hk⟩
        have hq : (n - 1) / 2 = k - 1 := by omega
        rw [hq] at hbound
        have he_le2 : e ≤ 2 := by omega
        have he_12 : e = 1 ∨ e = 2 := by omega
        rcases he_12 with h1 | h2
        · exact Or.inl (excessDeg_eq_one_of_ge_two hge h1)
        · rcases excessDeg_eq_two_of_ge_two hge h2 with rfl | rfl
          · exfalso; simp [m, maxDeg] at hm2
          · exact Or.inr (Or.inr ⟨rfl, ⟨k, hk⟩⟩)
      · have hodd : n % 2 = 1 := by
          rcases Nat.even_or_odd n with hev | ⟨k, hk⟩
          · exact absurd hev heven
          · omega
        have hq : (n - 1) / 2 = n / 2 := by omega
        have he_le1 : e ≤ 1 := by omega
        have he1 : e = 1 := by omega
        exact Or.inl (excessDeg_eq_one_of_ge_two hge he1)
    · have hm_ge3 : 3 ≤ m := by omega
      by_cases h1 : n = 1
      · subst h1
        have : e = 1 := by omega
        have : m - 1 ≤ 1 := by omega
        omega
      · have hn_ge2 : 2 ≤ n := by omega
        by_cases heven : Even n
        · rcases heven with ⟨k, hk⟩
          have hq : (n - 1) / 2 = k - 1 := by omega
          rw [hq] at hbound
          have hmul : (k - 1) * 3 ≤ (k - 1) * m := Nat.mul_le_mul_left _ hm_ge3
          have hk1 : k = 1 := by omega
          have hn2 : n = 2 := by omega
          have he2 : e = 2 := by omega
          rcases excessDeg_eq_two_of_ge_two hge he2 with rfl | rfl
          · exact Or.inr (Or.inl ⟨rfl, hn2⟩)
          · exfalso; simp [m, maxDeg] at hm_ge3
        · rcases Nat.even_or_odd n with hev | ⟨k, hk⟩
          · exact absurd hev heven
          · have hq : (n - 1) / 2 = k := by omega
            rw [hq] at hbound
            have hmul : k * 3 ≤ k * m := Nat.mul_le_mul_left _ hm_ge3
            have hk_ge1 : 1 ≤ k := by omega
            omega
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, ⟨k, hk⟩⟩)
    · simp only [isHodgeLevelZeroCI, excessDeg, maxDeg, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, List.foldr_cons, List.foldr_nil, max_eq_left (Nat.zero_le _)]
      exact ⟨hn, by omega⟩
    · simp [isHodgeLevelZeroCI, excessDeg, maxDeg]
    · simp only [isHodgeLevelZeroCI, excessDeg, maxDeg, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, List.foldr_cons, List.foldr_nil,
        max_eq_left (Nat.zero_le _), max_self]
      refine ⟨by omega, by omega⟩

end OMA.P_mo_155764

open OMA.P_mo_155764 OMA.S_mo_155764 in
theorem OMA.solution : type_of% @OMA.S_mo_155764.main := by
  refine ⟨?_, ?_, ?_, hodge_classify, ?_⟩
  · rintro N hN ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
  · rintro n _ ⟨k, hk⟩; exact ⟨k, by omega⟩
  · refine ⟨by decide, by decide, ?_, fun n hn hne => ⟨?_, ?_⟩⟩
    · simp only [isHodgeLevelZeroCI, excessDeg, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero]
      omega
    · simp only [canonicalDeg, List.sum_cons, List.sum_nil, add_zero, List.length_cons,
        List.length_nil]
      omega
    · intro h
      have := (hodge_classify n [2, 2] hn (by decide) (by decide)).mp h
      rcases this with h1 | ⟨h1, _⟩ | ⟨_, hev⟩
      · cases h1
      · cases h1
      · exact hne hev
  · intro A B C _ _ _ e hC hA
    classical
    apply hC
    haveI : AddGroup.FG A := hA
    let f : A →+ C := (AddMonoidHom.snd B C).comp e.toAddMonoidHom
    have hsurj : Function.Surjective f := fun c =>
      ⟨e.symm (0, c), by simp [f]⟩
    obtain ⟨S, hS⟩ := hA
    refine ⟨S.image f, ?_⟩
    rw [eq_top_iff]; intro c _
    obtain ⟨a, rfl⟩ := hsurj c
    have ha : a ∈ AddSubgroup.closure (S : Set A) := by rw [hS]; trivial
    have hmap : f a ∈ (AddSubgroup.closure (S : Set A)).map f := ⟨a, ha, rfl⟩
    rw [AddMonoidHom.map_closure, ← Finset.coe_image] at hmap
    exact hmap
