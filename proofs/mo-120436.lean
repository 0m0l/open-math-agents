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

lemma ev (n v : ℕ) (hv : v ∈ RecSet minProd n)
    (hlow : ∀ k ≤ 5, 2 ≤ k → k.choose 2 ≤ n → v ≤ k * minProd (n - k.choose 2))
    (hn : 0 < n := by norm_num) (h11 : n ≤ 11 := by norm_num) : minProd n = v :=
  eval n v hn hv fun _ ⟨k, hk, hkn, e⟩ => e ▸ hlow k (kbound k n h11 hkn) hk hkn

lemma v0 : minProd 0 = 1 := by
  apply le_antisymm
  · simpa using le_prod (n := 0) (l := []) ⟨by simp, by simp⟩
  · obtain ⟨l, ⟨hl1, -⟩, hlp⟩ := attain 0
    rw [← hlp]
    exact Nat.one_le_iff_ne_zero.2 (List.prod_ne_zero (fun h => by have := hl1 0 h; omega))

lemma v1 : minProd 1 = 2 := ev 1 2 ⟨2, by norm_num, by decide, by simp [Nat.choose, v0]⟩ fun k _ _ _ => by
  interval_cases k <;> simp_all [Nat.choose, v0]

lemma v2 : minProd 2 = 4 := ev 2 4 ⟨2, by norm_num, by decide, by simp [Nat.choose, v1]⟩ fun k _ _ _ => by
  interval_cases k <;> simp_all [Nat.choose, v1]

lemma v3 : minProd 3 = 3 := ev 3 3 ⟨3, by norm_num, by decide, by simp [Nat.choose, v0]⟩ fun k _ _ _ => by
  interval_cases k <;> simp_all [Nat.choose, v0, v2]

lemma v4 : minProd 4 = 6 := ev 4 6 ⟨2, by norm_num, by decide, by simp [Nat.choose, v3]⟩ fun k _ _ _ => by
  interval_cases k <;> simp_all [Nat.choose, v1, v3]

lemma v5 : minProd 5 = 12 := ev 5 12 ⟨2, by norm_num, by decide, by simp [Nat.choose, v4]⟩ fun k _ _ _ => by
  interval_cases k <;> simp_all [Nat.choose, v2, v4]

lemma v6 : minProd 6 = 4 := ev 6 4 ⟨4, by norm_num, by decide, by simp [Nat.choose, v0]⟩ fun k _ _ _ => by
  interval_cases k <;> simp_all [Nat.choose, v0, v3, v5]

lemma v7 : minProd 7 = 8 := ev 7 8 ⟨2, by norm_num, by decide, by simp [Nat.choose, v6]⟩ fun k _ _ _ => by
  interval_cases k <;> simp_all [Nat.choose, v1, v4, v6]

lemma v8 : minProd 8 = 16 := ev 8 16 ⟨2, by norm_num, by decide, by simp [Nat.choose, v7]⟩ fun k _ _ _ => by
  interval_cases k <;> simp_all [Nat.choose, v2, v5, v7]

lemma v9 : minProd 9 = 12 := ev 9 12 ⟨3, by norm_num, by decide, by simp [Nat.choose, v6]⟩ fun k _ _ _ => by
  interval_cases k <;> simp_all [Nat.choose, v3, v6, v8]

lemma v10 : minProd 10 = 5 := ev 10 5 ⟨5, by norm_num, by decide, by simp [Nat.choose, v0]⟩ fun k _ _ _ => by
  interval_cases k <;> simp_all [Nat.choose, v0, v4, v7, v9]

lemma v11 : minProd 11 = 10 := ev 11 10 ⟨2, by norm_num, by decide, by simp [Nat.choose, v10]⟩ fun k _ _ _ => by
  interval_cases k <;> simp_all [Nat.choose, v1, v5, v8, v10]

end M1_120436

open M1_120436 in
theorem OMA.solution : type_of% @OMA.S_mo_120436.main := by
  refine ⟨recur, ?_⟩
  simp [List.range_succ, v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11]

