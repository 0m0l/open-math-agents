import OMAStatements.S_mo_372973

namespace OMA.P372973
open Finset OMA.S_mo_372973

private abbrev realizes {m : ℕ} (w : Fin m → Bool) (k n : ℕ) :=
  ∀ i : Fin m, k + i.val ∣ n ↔ w i = true

private def cover {m : ℕ} (w : Fin m → Bool) (k : ℕ) : ℕ :=
  (univ.filter fun i => w i = true).lcm fun i => k + i.val

private theorem upper {m M : ℕ}
    (cert : ∀ w : Fin m → Bool, ∃ k ∈ Icc 1 10, cover w k ≤ M ∧ realizes w k (cover w k)) :
    ∀ w : Fin m → Bool, ∃ n, 1 ≤ n ∧ n ≤ M ∧ Occurs w n := by
  intro w
  obtain ⟨k, hk, hM, hm⟩ := cert w
  have hk1 := (mem_Icc.mp hk).1
  have hp : 0 < cover w k := by
    apply Nat.pos_of_ne_zero
    intro hz
    obtain ⟨i, _, hi⟩ := Finset.lcm_eq_zero_iff.mp hz
    omega
  exact ⟨cover w k, hp, hM, k, hk1, hm⟩

private theorem lower {m M K : ℕ} (w : Fin m → Bool) (i j : Fin m)
    (hi : w i = true) (hj : w j = true) (hnext : j.val = i.val + 1)
    (large : M ≤ (K + i.val) * (K + j.val))
    (small : ∀ k ∈ Ico 1 K, realizes w k (cover w k) → M ≤ cover w k) :
    ∀ n, 1 ≤ n → Occurs w n → M ≤ n := by
  rintro n hn ⟨k, hk, h⟩
  by_cases hK : K ≤ k
  · have hc : Nat.Coprime (k + i.val) (k + j.val) := by
      rw [hnext, ← Nat.add_assoc]
      exact Nat.coprime_self_add_right.2 (Nat.coprime_one_right _)
    have hd := hc.mul_dvd_of_dvd_of_dvd ((h i).2 hi) ((h j).2 hj)
    exact large.trans ((Nat.mul_le_mul (Nat.add_le_add_right hK _) (Nat.add_le_add_right hK _)).trans
      (Nat.le_of_dvd hn hd))
  · have hd : cover w k ∣ n :=
      lcm_dvd_iff.2 fun a ha => (h a).2 (mem_filter.mp ha).2
    have hm : realizes w k (cover w k) := fun a =>
      ⟨fun ha => (h a).1 (ha.trans hd), fun ha => dvd_lcm (mem_filter.mpr ⟨mem_univ _, ha⟩)⟩
    exact (small k (mem_Ico.mpr ⟨hk, lt_of_not_ge hK⟩) hm).trans (Nat.le_of_dvd hn hd)

private theorem low2 : ∀ n, 1 ≤ n → Occurs ![false, true] n → 3 ≤ n := by
  rintro n hn ⟨k, hk, h⟩
  have h0 := h 0
  have h1 := h 1
  simp at h0 h1
  have := Nat.le_of_dvd hn h1
  by_contra hc
  obtain ⟨rfl, rfl⟩ : k = 1 ∧ n = 2 := by omega
  simp at h0

private theorem key {m M : ℕ}
    (hup : ∀ w : Fin m → Bool, ∃ n, 1 ≤ n ∧ n ≤ M ∧ Occurs w n)
    (w0 : Fin m → Bool) (hlow : ∀ n, 1 ≤ n → Occurs w0 n → M ≤ n) :
    maxN m = M := by
  apply le_antisymm
  · apply Finset.sup_le
    intro w _
    obtain ⟨n, h1, h2, h3⟩ := hup w
    exact (Nat.sInf_le (show n ∈ {n | 1 ≤ n ∧ Occurs w n} from ⟨h1, h3⟩)).trans h2
  · apply le_sup_of_le (mem_univ w0)
    obtain ⟨n, h1, _, h3⟩ := hup w0
    exact le_csInf ⟨n, h1, h3⟩ (fun n hn => hlow n hn.1 hn.2)

end OMA.P372973

open OMA.P372973 in
theorem OMA.solution : type_of% @OMA.S_mo_372973.main := by
  refine ⟨key (upper (by decide +kernel)) ![false] (fun _ h _ => h),
    key (upper (by decide +kernel)) ![false, true] low2, ?_, ?_, ?_, ?_⟩
  · exact key (M := 20) (upper (by decide +kernel)) _ (lower (K := 3) ![false, true, true] 1 2
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
  · exact key (M := 168) (upper (by decide +kernel)) _ (lower (K := 12) ![false, true, true, true] 1 2
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
  · exact key (M := 660) (upper (by decide +kernel)) _ (lower (K := 24) ![false, false, true, true, true] 2 3
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
  · exact key (M := 3960) (upper (by decide +kernel)) _ (lower (K := 62) ![false, true, true, true, true, true] 1 2
      (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
