import OMAStatements.S_mo_508368
import Mathlib
open Finset

open Function
open scoped BigOperators

namespace OMA

open S_mo_508368

lemma heightStep {n k : ℕ} {f : Fin n → Fin n} {r : Fin n}
    (h : ∀ x, f^[k] x = r) (x : Fin n) (hx : x ≠ r) :
    Nat.find (show ∃ j, f^[j] x = r from ⟨k, h x⟩) =
      Nat.find (show ∃ j, f^[j] (f x) = r from ⟨k, h (f x)⟩) + 1 := by
  let m := Nat.find (show ∃ j, f^[j] (f x) = r from ⟨k, h (f x)⟩)
  apply (Nat.find_eq_iff _).2
  refine ⟨?_, ?_⟩
  · rw [iterate_succ_apply]
    exact Nat.find_spec (show ∃ j, f^[j] (f x) = r from ⟨k, h (f x)⟩)
  · intro j hj hj'
    cases j with
    | zero => exact hx hj'
    | succ j =>
      rw [iterate_succ_apply] at hj'
      have hm : m ≤ j := Nat.find_min' _ hj'
      omega

lemma zeroHeight {n k : ℕ} {f : Fin n → Fin n} {r : Fin n}
    (h : ∀ x, f^[k] x = r) (x : Fin n) :
    Nat.find (show ∃ j, f^[j] x = r from ⟨k, h x⟩) = 0 ↔ x = r := by
  constructor
  · intro hd
    have hs := Nat.find_spec (show ∃ j, f^[j] x = r from ⟨k, h x⟩)
    simpa [hd] using hs
  · intro hx
    exact Nat.eq_zero_of_le_zero (Nat.find_min' _ (show f^[0] x = r from hx))

lemma rootFixed {n k : ℕ} {f : Fin n → Fin n} {r : Fin n}
    (h : ∀ x, f^[k] x = r) : f r = r := by
  calc
    f r = f (f^[k] r) := congrArg f (h r).symm
    _ = f^[k.succ] r := (iterate_succ_apply' _ _ _).symm
    _ = f^[k] (f r) := iterate_succ_apply _ _ _
    _ = r := h _

lemma rangeOne {n k : ℕ} (hn : 0 < n) (f : Fin n → Fin n) :
    (Set.range (f^[k])).encard = 1 ↔ ∃ r, ∀ x, f^[k] x = r := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := Set.encard_eq_one.1 h
    refine ⟨r, fun x => ?_⟩
    have hx : f^[k] x ∈ Set.range (f^[k]) := Set.mem_range_self x
    rwa [hr, Set.mem_singleton_iff] at hx
  · rintro ⟨r, hr⟩
    apply Set.encard_eq_one.2
    refine ⟨r, ?_⟩
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact Set.mem_singleton_iff.2 (hr x)
    · rintro rfl
      exact ⟨⟨0, hn⟩, hr _⟩

noncomputable def toParents {n k : ℕ}
    (f : Fin n → Fin n) (r : Fin n) (hr : ∀ x, f^[k] x = r) :
    Σ d : depthProfiles n k, ∀ x : Fin n, parents d.1 x := by
  let depth (x : Fin n) : ℕ := Nat.find (show ∃ j, f^[j] x = r from ⟨k, hr x⟩)
  let d (x : Fin n) : Fin (k + 1) := ⟨depth x, Nat.lt_succ_of_le (Nat.find_min' _ (hr x))⟩
  have hd0 (x) : d x = 0 ↔ x = r := by
    rw [← Fin.val_inj]
    exact zeroHeight hr x
  have hd : d ∈ depthProfiles n k := by
    have heq : univ.filter (fun x => d x = 0) = {r} := by
      ext x
      simp [hd0]
    simp [depthProfiles, heq]
  refine ⟨⟨d, hd⟩, fun x => ⟨f x, ?_⟩⟩
  simp only [parents, mem_filter, mem_univ, true_and]
  by_cases hx : d x = 0
  · rw [if_pos hx, (hd0 x).1 hx]
    exact rootFixed hr
  · rw [if_neg hx]
    exact (heightStep hr x (fun h => hx ((hd0 x).2 h))).symm

lemma uniqueRoot {n k : ℕ} (d : depthProfiles n k) :
    ∃ r, ∀ x, d.1 x = 0 ↔ x = r := by
  have h : (univ.filter (fun x => d.1 x = 0)).card = 1 :=
    (mem_filter.1 d.prop).2
  obtain ⟨r, hr⟩ := card_eq_one.1 h
  refine ⟨r, fun x => ?_⟩
  simpa using congrArg (fun s : Finset (Fin n) => x ∈ s) hr

lemma iterateDepth {n k : ℕ} (d : depthProfiles n k)
    (P : ∀ x : Fin n, parents d.1 x) (j : ℕ) (x : Fin n) :
    (d.1 (((fun y => (P y).1)^[j]) x) : ℕ) = (d.1 x : ℕ) - j := by
  let f (y : Fin n) := (P y).1
  have hstep (y : Fin n) : (d.1 (f y) : ℕ) = (d.1 y : ℕ) - 1 := by
    have h := (mem_filter.1 (P y).prop).2
    by_cases hy : d.1 y = 0
    · rw [if_pos hy] at h
      simp [f, h, hy]
    · rw [if_neg hy] at h
      change (d.1 (f y) : ℕ) + 1 = (d.1 y : ℕ) at h
      omega
  change (d.1 ((f^[j]) x) : ℕ) = _
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply', hstep, ih]
    omega

lemma reachesRoot {n k : ℕ} (d : depthProfiles n k)
    (P : ∀ x : Fin n, parents d.1 x) {r : Fin n}
    (hr : ∀ x, d.1 x = 0 ↔ x = r) :
    ∀ x, (((fun y => (P y).1)^[k]) x) = r := by
  intro x
  apply (hr _).1
  apply Fin.ext
  rw [iterateDepth]
  exact Nat.sub_eq_zero_of_le (Nat.le_of_lt_succ (d.1 x).isLt)

lemma parentTupleExt {n k : ℕ}
    {p q : Σ d : depthProfiles n k, ∀ x : Fin n, parents d.1 x}
    (hd : p.1 = q.1) (hpq : ∀ x, (p.2 x).1 = (q.2 x).1) : p = q := by
  rcases p with ⟨d, P⟩
  rcases q with ⟨d', Q⟩
  change d = d' at hd
  subst d'
  exact congrArg (Sigma.mk d) (funext fun x => Subtype.ext (hpq x))

lemma parentsCount {n k : ℕ} (hn : 0 < n) :
    Nat.card {f : Fin n → Fin n // (Set.range (f^[k])).encard = 1} =
      Nat.card (Σ d : depthProfiles n k, ∀ x : Fin n, parents d.1 x) := by
  classical
  let L := {f : Fin n → Fin n // (Set.range (f^[k])).encard = 1}
  let R := Σ d : depthProfiles n k, ∀ x : Fin n, parents d.1 x
  let encode (f : L) : R :=
    let h := (rangeOne hn f.1).1 f.prop
    toParents f.1 h.choose h.choose_spec
  let decode (p : R) : L :=
    let h := uniqueRoot p.1
    ⟨fun x => (p.2 x).1,
      (rangeOne hn _).2 ⟨h.choose, reachesRoot p.1 p.2 h.choose_spec⟩⟩
  apply Nat.card_congr
  refine ⟨encode, decode, ?_, ?_⟩
  · intro f
    apply Subtype.ext
    rfl
  · intro p
    let f := decode p
    let h := (rangeOne hn f.1).1 f.prop
    have hroot := uniqueRoot p.1
    have hr : h.choose = hroot.choose := (h.choose_spec ⟨0, hn⟩).symm.trans
      (reachesRoot p.1 p.2 hroot.choose_spec ⟨0, hn⟩)
    have heq : (encode f).1 = p.1 := by
      apply Subtype.ext
      funext x
      apply Fin.ext
      change Nat.find (show ∃ j, (f.1^[j]) x = h.choose from ⟨k, h.choose_spec x⟩) = (p.1.1 x : ℕ)
      apply (Nat.find_eq_iff _).2
      have hiff (j : ℕ) : (f.1^[j]) x = h.choose ↔ (p.1.1 x : ℕ) ≤ j := by
        rw [hr, ← hroot.choose_spec]
        rw [← Fin.val_inj, show ((0 : Fin (k + 1)) : ℕ) = 0 from rfl]
        change (p.1.1 (((fun y => (p.2 y).1)^[j]) x) : ℕ) = 0 ↔ _
        rw [iterateDepth]
        exact Nat.sub_eq_zero_iff_le
      exact ⟨(hiff _).2 le_rfl, fun j hj hreach => (not_le_of_gt hj) ((hiff _).1 hreach)⟩
    exact parentTupleExt heq (fun _ => rfl)

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_508368.main := by
  intro n k hk hn
  rw [OMA.parentsCount (by omega), Nat.card_eq_fintype_card, Fintype.card_sigma]
  rw [← sum_attach (OMA.S_mo_508368.depthProfiles n k)
    (fun d => ∏ x : Fin n, (OMA.S_mo_508368.parents d x).card)]
  rw [← univ_eq_attach]
  apply sum_congr rfl
  intro d _
  rw [Fintype.card_pi]
  exact prod_congr rfl fun _ _ => Fintype.card_coe _
