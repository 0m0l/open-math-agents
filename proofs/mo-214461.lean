import OMAStatements.S_mo_214461
import Mathlib

namespace OMA.S_mo_214461.Aux

open OMA.S_mo_214461

lemma mem_words_succ {N : ℕ} (k : ℕ) (A : Finset (Fin N)) (w : List (Fin N)) :
    w ∈ words (k + 1) A ↔ ∃ x ∈ A, ∃ xs ∈ words k (A.erase x), w = x :: xs := by
  simp only [words, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, xs, hxs, rfl⟩
    exact ⟨x, hx, xs, hxs, rfl⟩
  · rintro ⟨x, hx, xs, hxs, rfl⟩
    exact ⟨x, hx, xs, hxs, rfl⟩

lemma inventory_erase {N p : ℕ} (family : Fin N → Fin p) (A : Finset (Fin N)) (x : Fin N)
    (hx : x ∈ A) :
    inventory (A.erase x) family =
      fun t => if t = family x then inventory A family t - 1 else inventory A family t := by
  funext t
  unfold inventory
  rw [Finset.filter_erase]
  by_cases h : t = family x
  · subst h
    rw [Finset.card_erase_of_mem (by simp [hx])]
    simp
  · rw [Finset.erase_eq_of_notMem]
    · simp [h]
    · simp [Ne.symm h]

lemma key {N p : ℕ} (family : Fin N → Fin p) :
    ∀ (k : ℕ) (A : Finset (Fin N)) (i : Fin p) (s : ℤ),
      ((words k A).filter (fun w => changes family i w = s)).card =
        count k (inventory A family) i s := by
  intro k
  induction k with
  | zero =>
    intro A i s
    by_cases hs : s = 0
    · subst hs
      rw [words, count, Finset.filter_singleton]
      simp [changes]
    · have : ¬ (0 = s) := fun h => hs h.symm
      simp [words, changes, count, hs, this]
  | succ k ih =>
    intro A i s
    have hdisj : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
        Disjoint (((words k (A.erase x)).image (List.cons x)).filter
            (fun w => changes family i w = s))
          (((words k (A.erase y)).image (List.cons y)).filter
            (fun w => changes family i w = s)) := by
      intro x _ y _ hxy
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rw [Finset.mem_filter, Finset.mem_image] at hw1 hw2
      obtain ⟨⟨a, _, rfl⟩, _⟩ := hw1
      obtain ⟨⟨b, _, hb⟩, _⟩ := hw2
      exact hxy (List.cons.inj hb).1.symm
    have step : ∀ x ∈ A,
        (((words k (A.erase x)).image (List.cons x)).filter
            (fun w => changes family i w = s)).card =
          count k (fun t => if t = family x then inventory A family t - 1 else inventory A family t)
            (family x) (s - if i = family x then 0 else 1) := by
      intro x hx
      rw [Finset.filter_image, Finset.card_image_of_injective _ (List.cons_injective)]
      rw [← inventory_erase family A x hx, ← ih (A.erase x) (family x)]
      congr 1
      refine Finset.filter_congr fun xs _ => ?_
      simp only [Function.comp, changes]
      constructor <;> intro h <;> split_ifs at * <;> omega
    rw [words, Finset.filter_biUnion, Finset.card_biUnion hdisj]
    rw [Finset.sum_congr rfl step]
    rw [count]
    rw [← Finset.sum_fiberwise_of_maps_to (s := A) (t := Finset.univ) (g := family)
      (fun x _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])]
    rw [Finset.sum_const, smul_eq_mul]
    rfl

end OMA.S_mo_214461.Aux

theorem OMA.solution : type_of% @OMA.S_mo_214461.main := by
  intro N p q s family first hq
  open OMA.S_mo_214461 OMA.S_mo_214461.Aux in
  cases q with
  | zero => simp [words]
  | succ k =>
    show _ = count k (inventory (Finset.univ.erase first) family) (family first) s
    rw [← key family k (Finset.univ.erase first) (family first) (s : ℤ)]
    have hset : ((words (k + 1) Finset.univ).filter (fun w =>
        w.head? = some first ∧ changes family (family first) w = (s : ℤ))) =
        ((words k (Finset.univ.erase first)).filter
          (fun w => changes family (family first) w = (s : ℤ))).image (List.cons first) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_image, mem_words_succ]
      constructor
      · rintro ⟨⟨x, _, xs, hxs, rfl⟩, h1, h2⟩
        simp only [List.head?_cons, Option.some.injEq] at h1
        subst h1
        refine ⟨xs, ⟨hxs, ?_⟩, rfl⟩
        simpa [changes] using h2
      · rintro ⟨xs, ⟨hxs, h⟩, rfl⟩
        refine ⟨⟨first, Finset.mem_univ _, xs, hxs, rfl⟩, by simp, ?_⟩
        simpa [changes] using h
    rw [hset, Finset.card_image_of_injective _ List.cons_injective]
