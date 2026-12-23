import OMAStatements.S_mo_120436
import Mathlib

open OMA.S_mo_120436

namespace M1_120436

lemma rep_nonempty (n : ℕ) : {p | ∃ l, Rep n l ∧ l.prod = p}.Nonempty := by
  refine ⟨_, List.replicate n 2, ⟨by simp [List.mem_replicate], ?_⟩, rfl⟩
  simp

lemma attain (n : ℕ) : ∃ l, Rep n l ∧ l.prod = minProd n := Nat.sInf_mem (rep_nonempty n)

lemma le_prod {n : ℕ} {l : List ℕ} (h : Rep n l) : minProd n ≤ l.prod := Nat.sInf_le ⟨l, h, rfl⟩

lemma recur (n : ℕ) (hn : 0 < n) : minProd n = sInf (RecSet minProd n) := by
  have hne : (RecSet minProd n).Nonempty := ⟨_, 2, le_rfl, by simp; omega, rfl⟩
  apply le_antisymm
  · obtain ⟨k, hk2, hkn, hv⟩ := Nat.sInf_mem hne
    obtain ⟨l, ⟨hl1, hl2⟩, hlp⟩ := attain (n - k.choose 2)
    rw [hv, ← hlp]
    have : Rep n (k :: l) := ⟨by simpa using ⟨hk2, hl1⟩, by simp [hl2]; omega⟩
    simpa using le_prod this
  · obtain ⟨l, ⟨hl1, hl2⟩, hlp⟩ := attain n
    rcases l with _ | ⟨k, l⟩
    · simp at hl2; omega
    · simp only [List.mem_cons, forall_eq_or_imp] at hl1
      simp only [List.map_cons, List.sum_cons] at hl2
      have hr : Rep (n - k.choose 2) l := ⟨hl1.2, by omega⟩
      have h1 := le_prod hr
      have h2 : k * minProd (n - k.choose 2) ∈ RecSet minProd n := ⟨k, hl1.1, by omega, rfl⟩
      calc sInf (RecSet minProd n) ≤ k * minProd (n - k.choose 2) := Nat.sInf_le h2
        _ ≤ k * l.prod := Nat.mul_le_mul_left _ h1
        _ = minProd n := by rw [← hlp]; simp

lemma eval (n v : ℕ) (hn : 0 < n) (hv : v ∈ RecSet minProd n) (hlow : ∀ w ∈ RecSet minProd n, v ≤ w) :
    minProd n = v := by
  rw [recur n hn]
  exact le_antisymm (Nat.sInf_le hv) (le_csInf ⟨v, hv⟩ hlow)

lemma kbound (k n : ℕ) (hn : n ≤ 11) (h : k.choose 2 ≤ n) : k ≤ 5 := by
  by_contra hk
  have : (6 : ℕ).choose 2 ≤ k.choose 2 := Nat.choose_le_choose 2 (by omega)
  simp [Nat.choose] at this
  omega

lemma v0 : minProd 0 = 1 := by
  apply le_antisymm
  · simpa using le_prod (n := 0) (l := []) ⟨by simp, by simp⟩
  · obtain ⟨l, ⟨hl1, -⟩, hlp⟩ := attain 0
    rw [← hlp]
    exact Nat.one_le_iff_ne_zero.2 (List.prod_ne_zero (fun h => by have := hl1 0 h; omega))

lemma vals (n : ℕ) (hn : n ≤ 11) : minProd n = [1, 2, 4, 3, 6, 12, 4, 8, 16, 12, 5, 10][n]! := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    interval_cases n
    · exact v0
    all_goals
      refine eval _ _ (by norm_num) ?_ ?_
      · first
        | (refine ⟨2, le_rfl, by decide, ?_⟩; simp [ih, Nat.choose]; done)
        | (refine ⟨3, by norm_num, by decide, ?_⟩; simp [ih, Nat.choose]; done)
        | (refine ⟨4, by norm_num, by decide, ?_⟩; simp [ih, Nat.choose]; done)
        | (refine ⟨5, by norm_num, by decide, ?_⟩; simp [ih, Nat.choose])
      · rintro w ⟨k, hk, hkn, rfl⟩
        have := kbound k _ (by norm_num) hkn
        interval_cases k <;> simp_all [Nat.choose]
end M1_120436

open M1_120436 in
theorem OMA.solution : type_of% @OMA.S_mo_120436.main := by
  refine ⟨recur, ?_⟩
  simp [List.range_succ, vals]

