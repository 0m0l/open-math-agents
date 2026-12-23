import OMAReductions.R_Erdos142_erdos_142_variants_lower_R13_H2_R3_H2_R1_H1_R1
import Mathlib

/-!
Send `S` into `Fin (4 * 2 ^ j)` by the natural cast. The cast is injective on `S`, because
`S` lies below `2 ^ (j + 1)`. A pair `(a, d)` whose `k` terms all lie in the image has `d = 0`:
a nonzero `d` gives, by the first two terms, a step of size below `2 ^ j` up or down, the terms
then never wrap around, and they form a genuine progression of length `k` in `S`. Hence every
admissible pair is `(a, 0)`, and there are at most `4 * 2 ^ j` of them.
-/

theorem OMA.E142d.ap_not_free {S : Set ℕ} {k : ℕ} (hk : 2 ≤ k) (hS : S.IsAPOfLengthFree k)
    (a d : ℕ) (hd : 0 < d) (h : ∀ i < k, a + i * d ∈ S) : False := by
  have hset : {x | ∃ (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞)), a + n • d = x} =
      (((Finset.range k).image (fun n => a + n * d) : Finset ℕ) : Set ℕ) := by
    ext x
    simp
  have hsub : {x | ∃ (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞)), a + n • d = x} ⊆ S := by
    rintro x ⟨n, hn, rfl⟩
    rw [smul_eq_mul]
    exact h n (by exact_mod_cast hn)
  have hcard : ENat.card ↥{x | ∃ (n : ℕ) (_ : (n : ℕ∞) < (k : ℕ∞)), a + n • d = x} = k := by
    rw [hset, ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_image_of_injective, Finset.card_range]
    intro x y hxy
    have hxy' : x * d = y * d := Nat.add_left_cancel hxy
    exact Nat.eq_of_mul_eq_mul_right hd hxy'
  have h1 := hS _ hsub ⟨a, d, hcard, rfl⟩
  have h2 : k ≤ 1 := by exact_mod_cast h1
  omega

theorem OMA.E142d.val_nsmul {n : ℕ} [NeZero n] (i : ℕ) (x : Fin n) :
    (i • x).val = (i * x.val) % n := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [succ_nsmul, Fin.val_add, ih, Nat.succ_mul, Nat.add_mod (i * x.val) x.val n,
      Nat.mod_eq_of_lt x.isLt]

theorem OMA.E142d.core (k M a d : ℕ) (S : Finset ℕ) (hk : 4 ≤ k)
    (hSb : ∀ x ∈ S, M ≤ x ∧ x < 2 * M) (hfree : (S : Set ℕ).IsAPOfLengthFree k)
    (ha : a < 4 * M) (hd : d < 4 * M) (hd0 : 0 < d)
    (hmem : ∀ i < k, (a + i * d) % (4 * M) ∈ S) : False := by
  have h0 := hmem 0 (by omega)
  rw [Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt ha] at h0
  have ha1 := hSb a h0
  have h1 := hmem 1 (by omega)
  rw [Nat.one_mul] at h1
  by_cases hwrap : a + d < 4 * M
  · rw [Nat.mod_eq_of_lt hwrap] at h1
    have hdM := hSb _ h1
    have hind : ∀ i < k, a + i * d < 2 * M ∧ a + i * d ∈ S := by
      intro i
      induction i with
      | zero => intro _; simpa using ⟨ha1.2, h0⟩
      | succ i ih =>
        intro hi
        have hprev := ih (by omega)
        have hstep : a + (i + 1) * d = a + i * d + d := by ring
        have hmem' := hmem (i + 1) hi
        rw [hstep, Nat.mod_eq_of_lt (by omega)] at hmem'
        rw [hstep]
        exact ⟨(hSb _ hmem').2, hmem'⟩
    exact OMA.E142d.ap_not_free (by omega) hfree a d hd0 (fun i hi => (hind i hi).2)
  · push Not at hwrap
    have h1' : (a + d) % (4 * M) = a + d - 4 * M := by
      rw [Nat.mod_eq_sub_mod hwrap, Nat.mod_eq_of_lt (by omega)]
    rw [h1'] at h1
    have hdM := hSb _ h1
    obtain ⟨e, he⟩ : ∃ e, d + e = 4 * M := ⟨4 * M - d, by omega⟩
    have he0 : 0 < e := by omega
    have heM : e < M := by omega
    have hind : ∀ i < k, i * e + M ≤ a ∧ a - i * e ∈ S := by
      intro i
      induction i with
      | zero => intro _; simpa using ⟨ha1.1, h0⟩
      | succ i ih =>
        intro hi
        have hprev := (ih (by omega)).1
        have hue : (i + 1) * e = i * e + e := by ring
        have hsum : (i + 1) * d + (i + 1) * e = (i + 1) * (4 * M) := by rw [← Nat.mul_add, he]
        have hmem' := hmem (i + 1) hi
        have hle : (i + 1) * e ≤ a := by omega
        have heq : a + (i + 1) * d = a - (i + 1) * e + (i + 1) * (4 * M) := by omega
        rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hmem'
        have hb := hSb _ hmem'
        exact ⟨by omega, hmem'⟩
    have hlast := (hind (k - 1) (by omega)).1
    refine OMA.E142d.ap_not_free (by omega) hfree (a - (k - 1) * e) e he0 (fun i hi => ?_)
    have hi2 := (hind (k - 1 - i) (by omega)).2
    have hsplit : (k - 1) * e = (k - 1 - i) * e + i * e := by
      rw [← Nat.add_mul]
      congr 1
      omega
    have heq : a - (k - 1) * e + i * e = a - (k - 1 - i) * e := by omega
    rw [heq]
    exact hi2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R13_H2_R3_H2_R1_H1_R1.H2 := by
  intro k j hk S hS hfree
  have hMpos : 0 < 2 ^ j := by positivity
  have hSb : ∀ x ∈ S, 2 ^ j ≤ x ∧ x < 2 * 2 ^ j := by
    intro x hx
    have hx' := Finset.mem_Ico.mp (hS hx)
    rw [pow_succ] at hx'
    omega
  refine ⟨S.image (fun x => (⟨x % (4 * 2 ^ j), Nat.mod_lt _ (by positivity)⟩ : Fin (4 * 2 ^ j))),
    ?_, ?_⟩
  · apply Finset.card_image_of_injOn
    intro x hx y hy hxy
    have hv : x % (4 * 2 ^ j) = y % (4 * 2 ^ j) := congrArg Fin.val hxy
    have hx' := hSb x hx
    have hy' := hSb y hy
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    exact hv
  · intro P hP
    have hz : ∀ p ∈ P, p.2 = 0 := by
      intro p hp
      by_contra hne
      have hd0 : 0 < p.2.val := by
        rcases Nat.eq_zero_or_pos p.2.val with h | h
        · exact absurd (Fin.ext (by simpa using h)) hne
        · exact h
      refine OMA.E142d.core k (2 ^ j) p.1.val p.2.val S hk hSb hfree p.1.isLt p.2.isLt hd0
        (fun i hi => ?_)
      have hmem := hP p hp ⟨i, hi⟩
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hmem
      have hv : x % (4 * 2 ^ j) = (p.1 + i • p.2).val := congrArg Fin.val hxe
      rw [Fin.val_add, OMA.E142d.val_nsmul] at hv
      have hx' := hSb x hx
      rw [Nat.mod_eq_of_lt (by omega)] at hv
      have hfin : (p.1.val + i * p.2.val) % (4 * 2 ^ j) = x := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt p.1.isLt]
        exact hv.symm
      rw [hfin]
      exact hx
    calc P.card = (P.image Prod.fst).card := by
          symm
          apply Finset.card_image_of_injOn
          intro p hp q hq hpq
          exact Prod.ext hpq (by rw [hz p hp, hz q hq])
      _ ≤ Fintype.card (Fin (4 * 2 ^ j)) := Finset.card_le_univ _
      _ = 4 * 2 ^ j := Fintype.card_fin _
