import OMAStatements.S_oeis_a237628
import Mathlib

namespace OMA.OEISA237628

open OMA.S_oeis_a237628

open OMA.S_oeis_a237628

def candAll : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

def covB (L : List ℕ) (e : ℕ) : Bool := L.any (fun p => L.any (fun q => p + q == e))

def covAllB (n : ℕ) (L : List ℕ) : Bool :=
  (List.range (n - 2)).all (fun k => covB L (2 * k + 6))

def Cov (n : ℕ) (mem : ℕ → Prop) : Prop :=
  ∀ k, k < n - 2 → ∃ p, mem p ∧ ∃ q, mem q ∧ p + q = 2 * k + 6

theorem cov_mono {n : ℕ} {m1 m2 : ℕ → Prop} (h : ∀ x, m1 x → m2 x) (hc : Cov n m1) :
    Cov n m2 := by
  intro k hk
  obtain ⟨p, hp, q, hq, hpq⟩ := hc k hk
  exact ⟨p, h p hp, q, h q hq, hpq⟩

theorem covAllB_iff (n : ℕ) (L : List ℕ) : covAllB n L = true ↔ Cov n (fun x => x ∈ L) := by
  simp only [covAllB, covB, Cov, List.all_eq_true, List.mem_range, List.any_eq_true, beq_iff_eq]

def good (n a : ℕ) : List ℕ → List ℕ → ℕ → Bool
  | [], S, prod => decide (a ≤ prod) || !(covAllB n S)
  | p :: rest, S, prod =>
      (decide (a ≤ prod * p) || good n a rest (p :: S) (prod * p)) &&
      (!(covAllB n (S ++ rest)) || good n a rest S prod)

theorem good_sound (n a : ℕ) : ∀ (rest S : List ℕ) (prod : ℕ), (∀ x ∈ rest, 0 < x) →
    good n a rest S prod = true → ∀ sel : ℕ → Bool,
      Cov n (fun x => x ∈ S ∨ (x ∈ rest ∧ sel x = true)) →
      a ≤ prod * (rest.filter sel).prod := by
  intro rest
  induction rest with
  | nil =>
    intro S prod _ hg sel hc
    have h1 : covAllB n S = true := (covAllB_iff n S).mpr (cov_mono (fun x hx => by
      rcases hx with hx | hx
      · exact hx
      · exact absurd hx.1 (by simp)) hc)
    have h2 : (decide (a ≤ prod) || !(covAllB n S)) = true := hg
    rw [h1] at h2
    simp at h2
    simpa using h2
  | cons p rest ih =>
    intro S prod hpos hg sel hc
    have hg' : ((decide (a ≤ prod * p) || good n a rest (p :: S) (prod * p)) &&
      (!(covAllB n (S ++ rest)) || good n a rest S prod)) = true := hg
    rw [Bool.and_eq_true] at hg'
    obtain ⟨hA, hB⟩ := hg'
    have hpos' : ∀ x ∈ rest, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem p hx)
    have hR : 0 < (rest.filter sel).prod :=
      List.prod_pos (fun x hx => hpos' x (List.mem_of_mem_filter hx))
    by_cases hs : sel p = true
    · rw [List.filter_cons_of_pos hs, List.prod_cons]
      rcases Bool.or_eq_true_iff.mp hA with h | h
      · have h' : a ≤ prod * p := of_decide_eq_true h
        calc a ≤ prod * p := h'
          _ ≤ prod * p * (rest.filter sel).prod := Nat.le_mul_of_pos_right _ hR
          _ = prod * (p * (rest.filter sel).prod) := Nat.mul_assoc _ _ _
      · have h3 := ih (p :: S) (prod * p) hpos' h sel (cov_mono (fun x hx => by
          rcases hx with hx | ⟨hx1, hx2⟩
          · exact Or.inl (List.mem_cons_of_mem p hx)
          · rcases List.mem_cons.mp hx1 with hx1 | hx1
            · exact Or.inl (List.mem_cons.mpr (Or.inl hx1))
            · exact Or.inr ⟨hx1, hx2⟩) hc)
        rw [Nat.mul_assoc] at h3
        exact h3
    · rw [List.filter_cons_of_neg hs]
      have hc' : Cov n (fun x => x ∈ S ∨ (x ∈ rest ∧ sel x = true)) :=
        cov_mono (fun x hx => by
          rcases hx with hx | ⟨hx1, hx2⟩
          · exact Or.inl hx
          · rcases List.mem_cons.mp hx1 with hx1 | hx1
            · rw [hx1] at hx2
              exact absurd hx2 hs
            · exact Or.inr ⟨hx1, hx2⟩) hc
      rcases Bool.or_eq_true_iff.mp hB with h | h
      · have h1 : covAllB n (S ++ rest) = true :=
          (covAllB_iff n (S ++ rest)).mpr (cov_mono (fun x hx => by
            rcases hx with hx | ⟨hx1, _⟩
            · exact List.mem_append_left _ hx
            · exact List.mem_append_right _ hx1) hc')
        rw [h1] at h
        exact absurd h (by decide)
      · exact ih S prod hpos' h sel hc'

theorem cand_prime : ∀ p ∈ candAll, p.Prime := by
  norm_num [candAll]

theorem cand_complete (p : ℕ) (h61 : p ≤ 61) (hp : p.Prime) (h3 : 3 ≤ p) : p ∈ candAll := by
  interval_cases p <;> first | decide | exact absurd hp (by norm_num)

theorem cand_nodup : candAll.Nodup := by decide

def cand (n : ℕ) : List ℕ := candAll.filter (fun x => decide (x ≤ 2 * n - 3))

def wit (a : ℕ) : List ℕ := candAll.filter (fun p => decide (p ∣ a))

theorem three_le_of {p q k : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p + q = 2 * k + 6) :
    3 ≤ p := by
  have h2 := hp.two_le
  by_contra hlt
  have hp2 : p = 2 := by omega
  subst hp2
  have hq2 : q = 2 * (k + 2) := by omega
  have h4 : 2 = q := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp ⟨k + 2, hq2⟩
  omega

theorem lower (n a : ℕ) (hn : 3 ≤ n) (hn2 : n ≤ 32) (hg : good n a (cand n) [] 1 = true)
    (m : ℕ) (hm : GoldbachUpTo n m) : a ≤ m := by
  have hm0 : m ≠ 0 := by
    obtain ⟨p, hp, _, _, _⟩ := hm 6 (by decide) le_rfl (by omega)
    exact (Nat.mem_primeFactors.mp hp).2.2
  have hcov : Cov n (fun x => x ∈ ([] : List ℕ) ∨
      (x ∈ cand n ∧ decide (x ∈ m.primeFactors) = true)) := by
    intro k hk
    obtain ⟨p, hp, q, hq, hpq⟩ := hm (2 * k + 6) ⟨k + 3, by omega⟩ (by omega) (by omega)
    have hp' := (Nat.mem_primeFactors.mp hp).1
    have hq' := (Nat.mem_primeFactors.mp hq).1
    have h3p := three_le_of hp' hq' hpq
    have h3q := three_le_of (k := k) hq' hp' (by omega)
    refine ⟨p, Or.inr ⟨?_, decide_eq_true hp⟩, q, Or.inr ⟨?_, decide_eq_true hq⟩, hpq⟩
    · exact List.mem_filter.mpr ⟨cand_complete p (by omega) hp' h3p, decide_eq_true (by omega)⟩
    · exact List.mem_filter.mpr ⟨cand_complete q (by omega) hq' h3q, decide_eq_true (by omega)⟩
  have hpos : ∀ x ∈ cand n, 0 < x :=
    fun x hx => (cand_prime x (List.mem_of_mem_filter hx)).pos
  have h1 := good_sound n a (cand n) [] 1 hpos hg (fun x => decide (x ∈ m.primeFactors)) hcov
  rw [one_mul] at h1
  have hnd : ((cand n).filter (fun x => decide (x ∈ m.primeFactors))).Nodup :=
    (cand_nodup.filter _).filter _
  have e1 := List.prod_toFinset (fun x : ℕ => x) hnd
  rw [List.map_id'] at e1
  have hsub : ((cand n).filter (fun x => decide (x ∈ m.primeFactors))).toFinset ⊆
      m.primeFactors := by
    intro x hx
    exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
  have hd : ((cand n).filter (fun x => decide (x ∈ m.primeFactors))).prod ∣ m := by
    rw [← e1]
    exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd m)
  exact h1.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd)

theorem upper (n a : ℕ) (h2 : covAllB n (wit a) = true) (h3 : (wit a).prod = a) :
    GoldbachUpTo n a := by
  intro e he h6 hle
  obtain ⟨r, hr⟩ := he
  obtain ⟨p, hp, q, hq, hpq⟩ := (covAllB_iff n (wit a)).mp h2 (r - 3) (by omega)
  have hprime : ∀ x ∈ wit a, x.Prime := fun x hx => cand_prime x (List.mem_of_mem_filter hx)
  have hne : a ≠ 0 := by
    rw [← h3]
    exact (List.prod_pos (fun x hx => (hprime x hx).pos)).ne'
  have hdvd : ∀ x ∈ wit a, x ∣ a := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hprime p hp, hdvd p hp, hne⟩, q,
    Nat.mem_primeFactors.mpr ⟨hprime q hq, hdvd q hq, hne⟩, by omega⟩

theorem allgood : ∀ i, i < 30 →
    (good (i + 3) (listedTerms.getD i 0) (cand (i + 3)) [] 1 &&
      (covAllB (i + 3) (wit (listedTerms.getD i 0)) &&
        decide ((wit (listedTerms.getD i 0)).prod = listedTerms.getD i 0))) = true := by
  decide +kernel

theorem main' : 
    ∀ i : ℕ, i < 30 →
      IsLeast {m : ℕ | GoldbachUpTo (i + 3) m} (listedTerms.getD i 0)
    := by
  intro i hi
  have h := allgood i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨upper _ _ h2 h3, fun m hm => lower _ _ (by omega) (by omega) h1 m hm⟩

end OMA.OEISA237628

theorem OMA.solution : type_of% @OMA.S_oeis_a237628.main := by
  exact OMA.OEISA237628.main'
