import OMAStatements.S_sync_avoiding_word_2n_2
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith

namespace OMA.R_sync_avoiding_word_2n_2_R1

def H1 : Prop :=
  ∀ (n k : ℕ) (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k),
    4 ≤ n → n ≤ 7 → OMA.S_sync_avoiding_word_2n_2.Strong δ →
    (∃ w, OMA.S_sync_avoiding_word_2n_2.Reset δ w) →
    (∀ a : Fin k, 4 ≤ (Finset.univ.image (fun p : Fin n => δ p a)).card) →
    ∀ q : Fin n, ∃ w : List (Fin k), w.length ≤ 2 * n - 2 ∧
      ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q

def H2 : Prop :=
  ∀ (n k : ℕ) (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k),
    8 ≤ n → OMA.S_sync_avoiding_word_2n_2.Strong δ →
    (∃ w, OMA.S_sync_avoiding_word_2n_2.Reset δ w) →
    (∀ a : Fin k, 4 ≤ (Finset.univ.image (fun p : Fin n => δ p a)).card) →
    (∃ a : Fin k, (Finset.univ.image (fun p : Fin n => δ p a)).card = 4) →
    ∀ q : Fin n, ∃ w : List (Fin k), w.length ≤ 2 * n - 2 ∧
      ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q

def H3 : Prop :=
  ∀ (n k : ℕ) (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k),
    8 ≤ n → OMA.S_sync_avoiding_word_2n_2.Strong δ →
    (∃ w, OMA.S_sync_avoiding_word_2n_2.Reset δ w) →
    (∀ a : Fin k, 5 ≤ (Finset.univ.image (fun p : Fin n => δ p a)).card) →
    ∀ q : Fin n, ∃ w : List (Fin k), w.length ≤ 2 * n - 2 ∧
      ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q

section

private lemma act_nil {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (p : Fin n) :
    OMA.S_sync_avoiding_word_2n_2.act δ [] p = p :=
  rfl

private lemma act_cons {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (a : Fin k) (w : List (Fin k)) (p : Fin n) :
    OMA.S_sync_avoiding_word_2n_2.act δ (a :: w) p =
      OMA.S_sync_avoiding_word_2n_2.act δ w (δ p a) :=
  rfl

private lemma act_append {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (u v : List (Fin k)) (p : Fin n) :
    OMA.S_sync_avoiding_word_2n_2.act δ (u ++ v) p =
      OMA.S_sync_avoiding_word_2n_2.act δ v (OMA.S_sync_avoiding_word_2n_2.act δ u p) := by
  simp [OMA.S_sync_avoiding_word_2n_2.act, List.foldl_append]

private lemma act_singleton {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (a : Fin k) (p : Fin n) :
    OMA.S_sync_avoiding_word_2n_2.act δ [a] p = δ p a :=
  rfl

private lemma act_fix_of_all_fix {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (p : Fin n) (hfix : ∀ a : Fin k, δ p a = p) (w : List (Fin k)) :
    OMA.S_sync_avoiding_word_2n_2.act δ w p = p := by
  induction w with
  | nil => rfl
  | cons a ws ih =>
    rw [act_cons, hfix a]
    exact ih

private lemma avoidable_of_strong_reset {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (hn : 2 ≤ n) (hstrong : OMA.S_sync_avoiding_word_2n_2.Strong δ)
    (hreset : ∃ w, OMA.S_sync_avoiding_word_2n_2.Reset δ w) (q : Fin n) :
    ∃ w : List (Fin k), ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q := by
  rcases hreset with ⟨wr, r, hr⟩
  by_cases hrq : r = q
  · subst hrq
    have hcard : 1 < (Finset.univ : Finset (Fin n)).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    have hne : (Finset.univ.erase r).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ r)]
      omega
    rcases hne with ⟨r', hr'⟩
    have hr'ne : r' ≠ r := (Finset.mem_erase.mp hr').1
    rcases hstrong r r' with ⟨u, hu⟩
    refine ⟨wr ++ u, fun p => ?_⟩
    rw [act_append, hr p, hu]
    exact hr'ne
  · exact ⟨wr, fun p => by rw [hr p]; exact hrq⟩

private lemma exists_mover {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n)
    (havoid : ∃ w : List (Fin k), ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q) :
    ∃ a : Fin k, δ q a ≠ q := by
  by_contra h
  push Not at h
  rcases havoid with ⟨w, hw⟩
  exact hw q (act_fix_of_all_fix δ q h w)

private lemma exists_nonbij_letter {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n)
    (havoid : ∃ w : List (Fin k), ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q) :
    ∃ a : Fin k, (Finset.univ.image (fun p : Fin n => δ p a)).card < n := by
  by_contra h
  push Not at h
  have hsurj_letter : ∀ a : Fin k, Function.Surjective (fun p : Fin n => δ p a) := by
    intro a
    have hle : (Finset.univ.image (fun p : Fin n => δ p a)).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_univ _
    have heq : (Finset.univ.image (fun p : Fin n => δ p a)).card = (Finset.univ : Finset (Fin n)).card := by
      have ha := h a
      simp only [Finset.card_univ, Fintype.card_fin] at hle ⊢
      omega
    have himg : Finset.univ.image (fun p : Fin n => δ p a) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by omega)
    intro y
    have hy : y ∈ Finset.univ.image (fun p : Fin n => δ p a) := by
      rw [himg]
      exact Finset.mem_univ y
    rcases Finset.mem_image.mp hy with ⟨p, _, hp⟩
    exact ⟨p, hp⟩
  have hsurj_word : ∀ w : List (Fin k), Function.Surjective (OMA.S_sync_avoiding_word_2n_2.act δ w) := by
    intro w
    induction w with
    | nil => exact Function.surjective_id
    | cons a ws ih =>
      intro y
      rcases ih y with ⟨x, hx⟩
      rcases hsurj_letter a x with ⟨p, hp⟩
      dsimp only at hp
      exact ⟨p, by rw [act_cons, hp, hx]⟩
  rcases havoid with ⟨w, hw⟩
  rcases hsurj_word w q with ⟨p, hp⟩
  exact hw p hp

private lemma pair_avoid_bound {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n)
    (havoid : ∃ w : List (Fin k), ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q)
    (P : Finset (Fin n)) (hP : P.card ≤ 2) :
    ∃ w : List (Fin k),
      w.length ≤ (Finset.univ.filter (fun p : Fin n => ∀ a : Fin k, δ q a ≠ q → δ p a = q)).card + 1 ∧
      ∀ p ∈ P, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q := by
  classical
  let E : Finset (Fin n) :=
    Finset.univ.filter (fun p : Fin n => ∀ a : Fin k, δ q a ≠ q → δ p a = q)
  have hex : ∃ t : ℕ, ∃ w : List (Fin k), w.length = t ∧
      ∀ p ∈ P, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q := by
    rcases havoid with ⟨w, hw⟩
    exact ⟨w.length, w, rfl, fun p _ => hw p⟩
  let t : ℕ := Nat.find hex
  have ht_spec : ∃ w : List (Fin k), w.length = t ∧
      ∀ p ∈ P, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q := Nat.find_spec hex
  have ht_min : ∀ u : List (Fin k),
      (∀ p ∈ P, OMA.S_sync_avoiding_word_2n_2.act δ u p ≠ q) → t ≤ u.length := by
    intro u hu
    exact Nat.find_min' hex ⟨u, rfl, hu⟩
  rcases ht_spec with ⟨w, hwlen, hwavoid⟩
  by_cases ht1 : t ≤ 1
  · exact ⟨w, by omega, hwavoid⟩
  · have ht2 : 2 ≤ t := by omega
    rcases exists_mover δ q havoid with ⟨a0, ha0⟩
    have hstep : ∀ i : Fin (t - 1),
        ∃ r : Fin n, r ∈ E ∧ P.image (OMA.S_sync_avoiding_word_2n_2.act δ (w.take i.val)) = {q, r} := by
      intro i
      let Pi : Finset (Fin n) := P.image (OMA.S_sync_avoiding_word_2n_2.act δ (w.take i.val))
      have hlen_i : (w.take i.val).length = i.val := by
        rw [List.length_take]
        omega
      have hq_in : q ∈ Pi := by
        by_contra hnq
        have hav : ∀ p ∈ P, OMA.S_sync_avoiding_word_2n_2.act δ (w.take i.val) p ≠ q := by
          intro p hp heq
          apply hnq
          exact Finset.mem_image.mpr ⟨p, hp, heq⟩
        have hle := ht_min (w.take i.val) hav
        omega
      have hex_other : ∃ r ∈ Pi, r ≠ q := by
        by_contra hno
        push Not at hno
        have hav : ∀ p ∈ P, OMA.S_sync_avoiding_word_2n_2.act δ (w.take i.val ++ [a0]) p ≠ q := by
          intro p hp
          rw [act_append, act_singleton]
          have hmem : OMA.S_sync_avoiding_word_2n_2.act δ (w.take i.val) p ∈ Pi :=
            Finset.mem_image.mpr ⟨p, hp, rfl⟩
          rw [hno _ hmem]
          exact ha0
        have hle := ht_min (w.take i.val ++ [a0]) hav
        simp only [List.length_append, List.length_singleton, hlen_i] at hle
        omega
      rcases hex_other with ⟨r, hr_in, hr_ne⟩
      have hPi_sub : {q, r} ⊆ Pi := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hq_in
        · rw [Finset.mem_singleton.mp hx]
          exact hr_in
      have hpair_card : ({q, r} : Finset (Fin n)).card = 2 := by
        rw [Finset.card_pair hr_ne.symm]
      have hPi_card : Pi.card ≤ 2 := le_trans Finset.card_image_le hP
      have hPi_eq : Pi = {q, r} :=
        (Finset.eq_of_subset_of_card_le hPi_sub (by omega)).symm
      have hrE : r ∈ E := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ r, fun a ha => ?_⟩
        by_contra hne
        have hav : ∀ p ∈ P, OMA.S_sync_avoiding_word_2n_2.act δ (w.take i.val ++ [a]) p ≠ q := by
          intro p hp
          rw [act_append, act_singleton]
          have hmem : OMA.S_sync_avoiding_word_2n_2.act δ (w.take i.val) p ∈ ({q, r} : Finset (Fin n)) := by
            rw [← hPi_eq]
            exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
          rcases Finset.mem_insert.mp hmem with h1 | h2
          · rw [h1]; exact ha
          · rw [Finset.mem_singleton.mp h2]; exact hne
        have hle := ht_min (w.take i.val ++ [a]) hav
        simp only [List.length_append, List.length_singleton, hlen_i] at hle
        omega
      exact ⟨r, hrE, hPi_eq⟩
    let f : Fin (t - 1) → {r : Fin n // r ∈ E} :=
      fun i => ⟨Classical.choose (hstep i), (Classical.choose_spec (hstep i)).1⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hval : Classical.choose (hstep i) = Classical.choose (hstep j) :=
        congrArg Subtype.val hij
      have hPij : P.image (OMA.S_sync_avoiding_word_2n_2.act δ (w.take i.val)) =
          P.image (OMA.S_sync_avoiding_word_2n_2.act δ (w.take j.val)) := by
        rw [(Classical.choose_spec (hstep i)).2, (Classical.choose_spec (hstep j)).2, hval]
      have hcase : ∀ i1 j1 : Fin (t - 1), i1.val < j1.val →
          P.image (OMA.S_sync_avoiding_word_2n_2.act δ (w.take i1.val)) =
          P.image (OMA.S_sync_avoiding_word_2n_2.act δ (w.take j1.val)) → False := by
        intro i1 j1 hlt heq
        let u := w.take i1.val ++ w.drop j1.val
        have hu_av : ∀ p ∈ P, OMA.S_sync_avoiding_word_2n_2.act δ u p ≠ q := by
          intro p hp
          have hmem : OMA.S_sync_avoiding_word_2n_2.act δ (w.take i1.val) p ∈
              P.image (OMA.S_sync_avoiding_word_2n_2.act δ (w.take j1.val)) := by
            rw [← heq]
            exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
          rcases Finset.mem_image.mp hmem with ⟨p', hp', hpp'⟩
          dsimp only [u]
          rw [act_append, ← hpp', ← act_append, List.take_append_drop]
          exact hwavoid p' hp'
        have hle := ht_min u hu_av
        have hulen : u.length = i1.val + (t - j1.val) := by
          dsimp only [u]
          rw [List.length_append, List.length_take, List.length_drop, hwlen]
          omega
        omega
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact hcase i j hlt hPij
      · exact hcase j i hgt hPij.symm
    have hcard_le : Fintype.card (Fin (t - 1)) ≤ Fintype.card {r : Fin n // r ∈ E} :=
      Fintype.card_le_of_injective f hf_inj
    simp only [Fintype.card_fin, Fintype.card_coe] at hcard_le
    dsimp only [E] at hcard_le
    exact ⟨w, by omega, hwavoid⟩

private lemma row_sum_eq_card {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (S : Finset (Fin n)) (w : List (Fin k)) :
    ∑ j : Fin n, ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = j)).card : ℚ) =
      (S.card : ℚ) := by
  classical
  have hnat : ∑ j : Fin n, (S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = j)).card = S.card := by
    calc
      ∑ j : Fin n, (S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = j)).card
          = ∑ j : Fin n, ∑ p ∈ S, if OMA.S_sync_avoiding_word_2n_2.act δ w p = j then 1 else 0 := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.card_filter]
      _ = ∑ p ∈ S, ∑ j : Fin n, if OMA.S_sync_avoiding_word_2n_2.act δ w p = j then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ _p ∈ S, 1 := by
            refine Finset.sum_congr rfl fun p _ => ?_
            simp
      _ = S.card := by simp
  exact_mod_cast hnat

private lemma row_eq_indicator_of_card_image {n k : ℕ}
    (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (S : Finset (Fin n)) (w : List (Fin k))
    (hcard : (S.image (OMA.S_sync_avoiding_word_2n_2.act δ w)).card = S.card) (j : Fin n) :
    ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = j)).card : ℚ) =
      if j ∈ S.image (OMA.S_sync_avoiding_word_2n_2.act δ w) then 1 else 0 := by
  classical
  have hinj : Set.InjOn (OMA.S_sync_avoiding_word_2n_2.act δ w) (S : Set (Fin n)) :=
    Finset.card_image_iff.mp hcard
  by_cases hj : j ∈ S.image (OMA.S_sync_avoiding_word_2n_2.act δ w)
  · rw [if_pos hj]
    rcases Finset.mem_image.mp hj with ⟨p0, hp0, hp0j⟩
    have hfilt : S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = j) = {p0} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hp, hpj⟩
        exact hinj hp hp0 (hpj.trans hp0j.symm)
      · rintro rfl
        exact ⟨hp0, hp0j⟩
    rw [hfilt]
    simp
  · rw [if_neg hj]
    have hfilt : S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = j) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp heq
      exact hj (Finset.mem_image.mpr ⟨p, hp, heq⟩)
    rw [hfilt]
    simp

private lemma row_span_finrank_bound {n k : ℕ}
    (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (S : Finset (Fin n)) (hS_pos : 0 < S.card)
    (H : Submodule ℚ (Fin n → ℚ))
    (w_out : List (Fin k))
    (hout : (fun j : Fin n =>
      ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w_out p = j)).card : ℚ)) ∉ H)
    (t : ℕ)
    (hHt : ∀ w : List (Fin k), w.length ≤ t →
      (fun j : Fin n =>
        ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = j)).card : ℚ)) ∈ H) :
    t + 1 ≤ Module.finrank ℚ H := by
  classical
  let row : List (Fin k) → (Fin n → ℚ) :=
    fun w j => ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = j)).card : ℚ)
  let T : Fin k → (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) := fun a =>
    { toFun := fun v j => ∑ x : Fin n, if δ x a = j then v x else 0
      map_add' := fun v1 v2 => by
        ext j
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> ring
      map_smul' := fun c v => by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> ring }
  have hTrow : ∀ (w : List (Fin k)) (a : Fin k), T a (row w) = row (w ++ [a]) := by
    intro w a
    ext j
    change ∑ x : Fin n, (if δ x a = j then
      ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = x)).card : ℚ) else 0) =
      ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ (w ++ [a]) p = j)).card : ℚ)
    have hnat : ∑ x : Fin n, (if δ x a = j then
        (S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = x)).card else 0) =
        (S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ (w ++ [a]) p = j)).card := by
      calc
        ∑ x : Fin n, (if δ x a = j then
            (S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = x)).card else 0)
            = ∑ x : Fin n, ∑ p ∈ S,
                if δ x a = j ∧ OMA.S_sync_avoiding_word_2n_2.act δ w p = x then 1 else 0 := by
                refine Finset.sum_congr rfl fun x _ => ?_
                by_cases hx : δ x a = j
                · rw [if_pos hx, Finset.card_filter]
                  refine Finset.sum_congr rfl fun p _ => by simp [hx]
                · simp [hx]
        _ = ∑ p ∈ S, ∑ x : Fin n,
                if δ x a = j ∧ OMA.S_sync_avoiding_word_2n_2.act δ w p = x then 1 else 0 :=
              Finset.sum_comm
        _ = ∑ p ∈ S,
                if OMA.S_sync_avoiding_word_2n_2.act δ (w ++ [a]) p = j then 1 else 0 := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [act_append, act_singleton]
              by_cases hpa : δ (OMA.S_sync_avoiding_word_2n_2.act δ w p) a = j
              · rw [if_pos hpa]
                rw [Finset.sum_eq_single (OMA.S_sync_avoiding_word_2n_2.act δ w p)]
                · simp [hpa]
                · intro x _ hne
                  simp [hne.symm]
                · intro hmem
                  exact False.elim (hmem (Finset.mem_univ _))
              · rw [if_neg hpa]
                refine Finset.sum_eq_zero fun x _ => ?_
                by_cases hxeq : OMA.S_sync_avoiding_word_2n_2.act δ w p = x
                · subst hxeq; simp [hpa]
                · simp [hxeq]
        _ = (S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ (w ++ [a]) p = j)).card := by
              rw [Finset.card_filter]
    calc
      ∑ x : Fin n, (if δ x a = j then
          ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = x)).card : ℚ) else 0)
          = ((∑ x : Fin n, if δ x a = j then
              (S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = x)).card else 0 : ℕ) : ℚ) := by
              push_cast
              refine Finset.sum_congr rfl fun x _ => ?_
              split_ifs <;> simp
      _ = ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ (w ++ [a]) p = j)).card : ℚ) := by
              exact_mod_cast hnat
  let L : ℕ → Submodule ℚ (Fin n → ℚ) :=
    fun i => Submodule.span ℚ { v : Fin n → ℚ | ∃ w : List (Fin k), w.length ≤ i ∧ v = row w }
  have hL_mono : ∀ i j : ℕ, i ≤ j → L i ≤ L j := by
    intro i j hij
    refine Submodule.span_mono ?_
    rintro v ⟨w, hw, rfl⟩
    exact ⟨w, le_trans hw hij, rfl⟩
  have hL_le_H : L t ≤ H := by
    refine Submodule.span_le.mpr ?_
    rintro v ⟨w, hw, rfl⟩
    exact hHt w hw
  have hrow0_ne : row [] ≠ 0 := by
    intro hzero
    have hsum := row_sum_eq_card δ S []
    have hsum0 : ∑ j : Fin n, row [] j = 0 := by
      simp [hzero]
    have hcard0 : (S.card : ℚ) = 0 := by
      rw [← hsum]
      exact hsum0
    have hS0 : S.card = 0 := by exact_mod_cast hcard0
    omega
  have hL0 : 1 ≤ Module.finrank ℚ (L 0) := by
    have hmem : row [] ∈ L 0 := Submodule.subset_span ⟨[], le_rfl, rfl⟩
    have hle : Submodule.span ℚ {row []} ≤ L 0 := Submodule.span_le.mpr (by simp [hmem])
    have h1 : Module.finrank ℚ (Submodule.span ℚ {row []}) = 1 :=
      finrank_span_singleton hrow0_ne
    have hm := Submodule.finrank_mono hle
    omega
  have hstrict : ∀ i : ℕ, i < t → L i < L (i + 1) := by
    intro i hi
    apply lt_of_le_of_ne (hL_mono i (i + 1) (Nat.le_succ i))
    intro heq
    have hinv : ∀ a : Fin k, Submodule.map (T a) (L i) ≤ L i := by
      intro a
      have hstep : Submodule.map (T a) (L i) ≤ L (i + 1) := by
        rw [Submodule.map_le_iff_le_comap]
        refine Submodule.span_le.mpr ?_
        rintro v ⟨w, hw, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, hTrow w a]
        refine Submodule.subset_span ⟨w ++ [a], ?_, rfl⟩
        simp only [List.length_append, List.length_singleton]
        omega
      rwa [← heq] at hstep
    have hall : ∀ u : List (Fin k), row u ∈ L i := by
      intro u
      induction u using List.reverseRecOn with
      | nil => exact Submodule.subset_span ⟨[], Nat.zero_le i, rfl⟩
      | append_singleton u a ih =>
        rw [← hTrow u a]
        exact hinv a (Submodule.mem_map_of_mem ih)
    have hmem_out : row w_out ∈ H := hL_le_H (hL_mono i t (le_of_lt hi) (hall w_out))
    exact hout hmem_out
  have hgrow : ∀ i : ℕ, i ≤ t → i + 1 ≤ Module.finrank ℚ (L i) := by
    intro i
    induction i with
    | zero => intro _; exact hL0
    | succ i ih =>
      intro hi
      have hlt : L i < L (i + 1) := hstrict i (by omega)
      have hfl : Module.finrank ℚ (L i) < Module.finrank ℚ (L (i + 1)) :=
        Submodule.finrank_lt_finrank_of_lt hlt
      have hprev := ih (by omega)
      omega
  exact le_trans (hgrow t le_rfl) (Submodule.finrank_mono hL_le_H)

private lemma triple_avoid_or_compress {n k : ℕ}
    (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q : Fin n)
    (S : Finset (Fin n)) (hS : S.card = 3)
    (havoid : ∃ w : List (Fin k), ∀ p ∈ S, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q) :
    ∃ w : List (Fin k), w.length ≤ n - 1 ∧
      (q ∉ S.image (OMA.S_sync_avoiding_word_2n_2.act δ w) ∨
        (S.image (OMA.S_sync_avoiding_word_2n_2.act δ w)).card < 3) := by
  classical
  have hn3 : 3 ≤ n := by
    have hle : S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega
  by_contra hno
  push Not at hno
  let H : Submodule ℚ (Fin n → ℚ) :=
    { carrier := { v : Fin n → ℚ | ∑ j : Fin n, v j = 3 * v q }
      add_mem' := fun {u v} hu hv => by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at hu hv ⊢
        linarith
      zero_mem' := by simp
      smul_mem' := fun c {v} hv => by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hv ⊢
        rw [hv]
        ring }
  rcases havoid with ⟨w_av, hwav⟩
  have hout : (fun j : Fin n =>
      ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w_av p = j)).card : ℚ)) ∉ H := by
    intro hmem
    have hsum := row_sum_eq_card δ S w_av
    have hfq : S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w_av p = q) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp
      exact hwav p hp
    have heq : ∑ j : Fin n,
        ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w_av p = j)).card : ℚ) =
        3 * ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w_av p = q)).card : ℚ) := hmem
    rw [hsum, hS, hfq] at heq
    norm_num at heq
  have hHt : ∀ w : List (Fin k), w.length ≤ n - 1 →
      (fun j : Fin n =>
        ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = j)).card : ℚ)) ∈ H := by
    intro w hw
    rcases hno w hw with ⟨hqw, hcw⟩
    have hce : (S.image (OMA.S_sync_avoiding_word_2n_2.act δ w)).card = S.card := by
      have hle : (S.image (OMA.S_sync_avoiding_word_2n_2.act δ w)).card ≤ S.card :=
        Finset.card_image_le
      omega
    have hq1 := row_eq_indicator_of_card_image δ S w hce q
    rw [if_pos hqw] at hq1
    have hsum := row_sum_eq_card δ S w
    change ∑ j : Fin n,
      ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = j)).card : ℚ) =
      3 * ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = q)).card : ℚ)
    rw [hsum, hS, hq1]
    norm_num
  have hbound : (n - 1) + 1 ≤ Module.finrank ℚ H :=
    row_span_finrank_bound δ S (by omega) H w_av hout (n - 1) hHt
  have hH_lt : H < (⊤ : Submodule ℚ (Fin n → ℚ)) := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply hout
    rw [htop]
    trivial
  have hH_fin : Module.finrank ℚ H < n := by
    have hlt := Submodule.finrank_lt_finrank_of_lt hH_lt
    simpa [finrank_top, Module.finrank_fin_fun] using hlt
  omega

private lemma triple_omit_state {n k : ℕ}
    (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k) (q y : Fin n) (hn : 4 ≤ n) (hyq : y ≠ q)
    (S : Finset (Fin n)) (hS : S.card = 3)
    (havoid : ∃ w : List (Fin k), ∀ p ∈ S, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q)
    (hno : ∀ w : List (Fin k), w.length ≤ n - 2 →
      q ∈ S.image (OMA.S_sync_avoiding_word_2n_2.act δ w) ∧
      (S.image (OMA.S_sync_avoiding_word_2n_2.act δ w)).card = 3) :
    ∃ w : List (Fin k), w.length ≤ n - 2 ∧
      y ∉ S.image (OMA.S_sync_avoiding_word_2n_2.act δ w) := by
  classical
  by_contra hall
  push Not at hall
  let H : Submodule ℚ (Fin n → ℚ) :=
    { carrier := { v : Fin n → ℚ | ∑ j : Fin n, v j = 3 * v q }
      add_mem' := fun {u v} hu hv => by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at hu hv ⊢
        linarith
      zero_mem' := by simp
      smul_mem' := fun c {v} hv => by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hv ⊢
        rw [hv]
        ring }
  let H' : Submodule ℚ (Fin n → ℚ) :=
    { carrier := { v : Fin n → ℚ | ∑ j : Fin n, v j = 3 * v q ∧ v y = v q }
      add_mem' := fun {u v} hu hv => by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, Finset.sum_add_distrib] at hu hv ⊢
        exact ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩
      zero_mem' := by simp
      smul_mem' := fun c {v} hv => by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum] at hv ⊢
        exact ⟨by rw [hv.1]; ring, by rw [hv.2]⟩ }
  rcases havoid with ⟨w_av, hwav⟩
  have houtH : (fun j : Fin n =>
      ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w_av p = j)).card : ℚ)) ∉ H := by
    intro hmem
    have hsum := row_sum_eq_card δ S w_av
    have hfq : S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w_av p = q) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp
      exact hwav p hp
    have heq : ∑ j : Fin n,
        ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w_av p = j)).card : ℚ) =
        3 * ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w_av p = q)).card : ℚ) := hmem
    rw [hsum, hS, hfq] at heq
    norm_num at heq
  have houtH' : (fun j : Fin n =>
      ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w_av p = j)).card : ℚ)) ∉ H' :=
    fun hm => houtH hm.1
  have hHt : ∀ w : List (Fin k), w.length ≤ n - 2 →
      (fun j : Fin n =>
        ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = j)).card : ℚ)) ∈ H' := by
    intro w hw
    rcases hno w hw with ⟨hqw, hcw⟩
    have hyw : y ∈ S.image (OMA.S_sync_avoiding_word_2n_2.act δ w) := hall w hw
    have hce : (S.image (OMA.S_sync_avoiding_word_2n_2.act δ w)).card = S.card := by omega
    have hq1 := row_eq_indicator_of_card_image δ S w hce q
    rw [if_pos hqw] at hq1
    have hy1 := row_eq_indicator_of_card_image δ S w hce y
    rw [if_pos hyw] at hy1
    have hsum := row_sum_eq_card δ S w
    refine ⟨?_, ?_⟩
    · change ∑ j : Fin n,
        ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = j)).card : ℚ) =
        3 * ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = q)).card : ℚ)
      rw [hsum, hS, hq1]
      norm_num
    · change ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = y)).card : ℚ) =
        ((S.filter (fun p => OMA.S_sync_avoiding_word_2n_2.act δ w p = q)).card : ℚ)
      rw [hy1, hq1]
  have hbound : (n - 2) + 1 ≤ Module.finrank ℚ H' :=
    row_span_finrank_bound δ S (by omega) H' w_av houtH' (n - 2) hHt
  have hH'_le : H' ≤ H := fun _ hv => hv.1
  have hH'_lt : H' < H := by
    apply lt_of_le_of_ne hH'_le
    intro heq
    have hex_z : ∃ z : Fin n, z ≠ q ∧ z ≠ y := by
      have hlt : ({q, y} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
        have hp : ({q, y} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
        simp only [Finset.card_univ, Fintype.card_fin]
        omega
      have hne : (Finset.univ \ ({q, y} : Finset (Fin n))).Nonempty := by
        rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ]
        omega
      rcases hne with ⟨z, hz⟩
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hz
      push Not at hz
      exact ⟨z, hz.2.1, hz.2.2⟩
    rcases hex_z with ⟨z, hzq, hzy⟩
    let v : Fin n → ℚ := Pi.single q (1 : ℚ) + Pi.single z (2 : ℚ)
    have hvq : v q = 1 := by
      simp [v, hzq.symm]
    have hvy : v y = 0 := by
      simp [v, hyq, hzy.symm]
    have hvsum : ∑ j : Fin n, v j = 3 := by
      simp [v, Finset.sum_add_distrib]
      norm_num
    have hvH : v ∈ H := by
      change ∑ j : Fin n, v j = 3 * v q
      rw [hvsum, hvq]
      norm_num
    have hvH' : v ∈ H' := by
      rw [heq]
      exact hvH
    have hyq_eq : v y = v q := hvH'.2
    rw [hvy, hvq] at hyq_eq
    norm_num at hyq_eq
  have hH_lt : H < (⊤ : Submodule ℚ (Fin n → ℚ)) := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply houtH
    rw [htop]
    trivial
  have h1 : Module.finrank ℚ H' < Module.finrank ℚ H :=
    Submodule.finrank_lt_finrank_of_lt hH'_lt
  have h2 : Module.finrank ℚ H < n := by
    have hlt := Submodule.finrank_lt_finrank_of_lt hH_lt
    simpa [finrank_top, Module.finrank_fin_fun] using hlt
  omega

private lemma avoid_of_small_n {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (hn2 : 2 ≤ n) (hn3 : n ≤ 3) (q : Fin n)
    (havoid : ∃ w : List (Fin k), ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q) :
    ∃ w : List (Fin k), w.length ≤ 2 * n - 2 ∧
      ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q := by
  classical
  rcases exists_nonbij_letter δ q havoid with ⟨a, ha⟩
  let S := Finset.univ.image (fun p : Fin n => δ p a)
  by_cases hn2eq : n = 2
  · have hScard : S.card ≤ 1 := by dsimp only [S]; omega
    by_cases hqS : q ∈ S
    · rcases exists_mover δ q havoid with ⟨b, hb⟩
      refine ⟨[a, b], by simp; omega, fun p => ?_⟩
      rw [act_cons, act_singleton]
      have hmem : δ p a ∈ S := Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩
      have hpeq : δ p a = q := Finset.card_le_one.mp hScard (δ p a) hmem q hqS
      rw [hpeq]
      exact hb
    · refine ⟨[a], by simp; omega, fun p => ?_⟩
      rw [act_singleton]
      intro hEq
      exact hqS (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hEq⟩)
  · have hn3eq : n = 3 := by omega
    have hScard : S.card ≤ 2 := by dsimp only [S]; omega
    rcases pair_avoid_bound δ q havoid S hScard with ⟨u, hulen, huav⟩
    rcases exists_mover δ q havoid with ⟨b, hb⟩
    let E : Finset (Fin n) :=
      Finset.univ.filter (fun p : Fin n => ∀ c : Fin k, δ q c ≠ q → δ p c = q)
    have hq_not_E : q ∉ E := by
      simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, not_forall]
      exact ⟨b, hb, hb⟩
    have hE_le : E.card ≤ n - 1 := by
      have hsub : E ⊆ Finset.univ.erase q := fun p hp =>
        Finset.mem_erase.mpr ⟨fun h => hq_not_E (h ▸ hp), Finset.mem_univ p⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ, Fintype.card_fin] at hc
      exact hc
    refine ⟨a :: u, ?_, fun p => ?_⟩
    · simp only [List.length_cons]
      dsimp only [E] at hE_le
      omega
    · rw [act_cons]
      exact huav (δ p a) (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)

private lemma avoid_of_rank_le_three {n k : ℕ} (δ : OMA.S_sync_avoiding_word_2n_2.Aut n k)
    (hn4 : 4 ≤ n) (q : Fin n)
    (havoid : ∃ w : List (Fin k), ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q)
    (hrank : ∃ a : Fin k, (Finset.univ.image (fun p : Fin n => δ p a)).card ≤ 3) :
    ∃ w : List (Fin k), w.length ≤ 2 * n - 2 ∧
      ∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q := by
  classical
  by_contra hlong
  push Not at hlong
  let E : Finset (Fin n) :=
    Finset.univ.filter (fun p : Fin n => ∀ c : Fin k, δ q c ≠ q → δ p c = q)
  have hno_short : ∀ w : List (Fin k),
      (∀ p : Fin n, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q) → 2 * n - 1 ≤ w.length := by
    intro w hw
    by_contra hlt
    rcases hlong w (by omega) with ⟨p, hp⟩
    exact hw p hp
  rcases exists_mover δ q havoid with ⟨a0, ha0⟩
  have hq_not_E : q ∉ E := by
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and, not_forall]
    exact ⟨a0, ha0, ha0⟩
  have hE_le : E.card ≤ n - 1 := by
    have hsub : E ⊆ Finset.univ.erase q := fun p hp =>
      Finset.mem_erase.mpr ⟨fun h => hq_not_E (h ▸ hp), Finset.mem_univ p⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  have hrank_ge3 : ∀ c : Fin k, 3 ≤ (Finset.univ.image (fun p : Fin n => δ p c)).card := by
    intro c
    by_contra hle2
    rcases pair_avoid_bound δ q havoid (Finset.univ.image (fun p : Fin n => δ p c)) (by omega)
      with ⟨u, hulen, huav⟩
    have htot := hno_short (c :: u) (fun p => by
      rw [act_cons]
      exact huav (δ p c) (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩))
    simp only [List.length_cons] at htot
    change u.length ≤ E.card + 1 at hulen
    omega
  rcases hrank with ⟨ar, har⟩
  have har3 : (Finset.univ.image (fun p : Fin n => δ p ar)).card = 3 := by
    have h3 := hrank_ge3 ar
    omega
  have hE_ge : n - 2 ≤ E.card := by
    let Sr := Finset.univ.image (fun p : Fin n => δ p ar)
    have hSr_av : ∃ w : List (Fin k), ∀ p ∈ Sr, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q := by
      rcases havoid with ⟨w, hw⟩
      exact ⟨w, fun p _ => hw p⟩
    rcases triple_avoid_or_compress δ q Sr har3 hSr_av with ⟨u, hulen, hucase⟩
    rcases hucase with hqout | hcomp
    · have htot := hno_short (ar :: u) (fun p heq => by
        rw [act_cons] at heq
        exact hqout (Finset.mem_image.mpr ⟨δ p ar, Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩, heq⟩))
      simp only [List.length_cons] at htot
      omega
    · rcases pair_avoid_bound δ q havoid (Sr.image (OMA.S_sync_avoiding_word_2n_2.act δ u)) (by omega)
        with ⟨v, hvlen, hvav⟩
      have htot := hno_short (ar :: (u ++ v)) (fun p => by
        rw [act_cons, act_append]
        exact hvav (OMA.S_sync_avoiding_word_2n_2.act δ u (δ p ar))
          (Finset.mem_image.mpr ⟨δ p ar, Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩, rfl⟩))
      simp only [List.length_cons, List.length_append] at htot
      change v.length ≤ E.card + 1 at hvlen
      omega
  have hE_fiber : ∀ c : Fin k, δ q c ≠ q →
      (Finset.univ.filter (fun p : Fin n => δ p c = q)) = E ∧
      (Finset.univ.image (fun p : Fin n => δ p c)).card = 3 := by
    intro c hc
    let Ec := Finset.univ.filter (fun p : Fin n => δ p c = q)
    have hsub : E ⊆ Ec := by
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ p, hp.2 c hc⟩
    have himg_sub : Finset.univ.image (fun p : Fin n => δ p c) ⊆
        insert q ((Finset.univ \ Ec).image (fun p : Fin n => δ p c)) := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨p, _, rfl⟩
      by_cases hp : p ∈ Ec
      · rw [Finset.mem_filter] at hp
        rw [hp.2]
        exact Finset.mem_insert_self q _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp⟩, rfl⟩)
    have himg_le : (Finset.univ.image (fun p : Fin n => δ p c)).card ≤ 1 + (n - Ec.card) := by
      have h1 := Finset.card_le_card himg_sub
      have h2 := Finset.card_insert_le q ((Finset.univ \ Ec).image (fun p : Fin n => δ p c))
      have h3 : ((Finset.univ \ Ec).image (fun p : Fin n => δ p c)).card ≤ (Finset.univ \ Ec).card :=
        Finset.card_image_le
      have h4 : (Finset.univ \ Ec).card = n - Ec.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    have h3 := hrank_ge3 c
    have hEc_ge : E.card ≤ Ec.card := Finset.card_le_card hsub
    have hEc_eq : Ec.card = n - 2 := by omega
    have hE_eq_card : E.card = n - 2 := by omega
    have hEq : Ec = E := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    exact ⟨hEq, by omega⟩
  have hE_card : E.card = n - 2 := by
    have h1 := (hE_fiber a0 ha0).1
    have h2 := (hE_fiber a0 ha0).2
    let Ea := Finset.univ.filter (fun p : Fin n => δ p a0 = q)
    have himg_sub : Finset.univ.image (fun p : Fin n => δ p a0) ⊆
        insert q ((Finset.univ \ Ea).image (fun p : Fin n => δ p a0)) := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨p, _, rfl⟩
      by_cases hp : p ∈ Ea
      · rw [Finset.mem_filter] at hp
        rw [hp.2]
        exact Finset.mem_insert_self q _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp⟩, rfl⟩)
    have h1c := Finset.card_le_card himg_sub
    have h2c := Finset.card_insert_le q ((Finset.univ \ Ea).image (fun p : Fin n => δ p a0))
    have h3c : ((Finset.univ \ Ea).image (fun p : Fin n => δ p a0)).card ≤ (Finset.univ \ Ea).card :=
      Finset.card_image_le
    have h4c : (Finset.univ \ Ea).card = n - Ea.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hEaE : Ea.card = E.card := congrArg Finset.card h1
    omega
  have hcompl_card : (Finset.univ \ insert q E).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_insert_of_notMem hq_not_E,
      Finset.card_univ, Fintype.card_fin]
    omega
  rcases Finset.card_eq_one.mp hcompl_card with ⟨y, hy_eq⟩
  have hy_mem : y ∈ Finset.univ \ insert q E := by
    rw [hy_eq]
    exact Finset.mem_singleton_self y
  have hyq : y ≠ q := by
    rw [Finset.mem_sdiff, Finset.mem_insert] at hy_mem
    push Not at hy_mem
    exact hy_mem.2.1
  have hy_not_E : y ∉ E := by
    rw [Finset.mem_sdiff, Finset.mem_insert] at hy_mem
    push Not at hy_mem
    exact hy_mem.2.2
  have huniv_cases : ∀ p : Fin n, p = q ∨ p = y ∨ p ∈ E := by
    intro p
    by_cases hp : p ∈ insert q E
    · rcases Finset.mem_insert.mp hp with rfl | hpE
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hpE)
    · have hps : p ∈ Finset.univ \ insert q E := Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, hp⟩
      rw [hy_eq, Finset.mem_singleton] at hps
      exact Or.inr (Or.inl hps)
  have hE_nonempty : E.Nonempty := by
    rw [← Finset.card_pos]
    omega
  have hmover_props : ∀ c : Fin k, δ q c ≠ q →
      δ y c = y ∧ δ q c ∈ E ∧
      Finset.univ.image (fun p : Fin n => δ p c) = {q, δ q c, y} := by
    intro c hc
    let Sc := Finset.univ.image (fun p : Fin n => δ p c)
    have hSc_card : Sc.card = 3 := (hE_fiber c hc).2
    have hEc_eq : Finset.univ.filter (fun p : Fin n => δ p c = q) = E := (hE_fiber c hc).1
    have hSc_eq : Sc = {q, δ q c, δ y c} := by
      ext s
      simp only [Sc, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨p, rfl⟩
        rcases huniv_cases p with rfl | rfl | hpE
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · have hpEc : p ∈ Finset.univ.filter (fun p : Fin n => δ p c = q) := by
            rw [hEc_eq]; exact hpE
          exact Or.inl (Finset.mem_filter.mp hpEc).2
      · rintro (hs | hs | hs)
        · rw [hs]
          rcases hE_nonempty with ⟨e0, he0⟩
          have he0c : e0 ∈ Finset.univ.filter (fun p : Fin n => δ p c = q) := by
            rw [hEc_eq]; exact he0
          exact ⟨e0, (Finset.mem_filter.mp he0c).2⟩
        · exact ⟨q, hs.symm⟩
        · exact ⟨y, hs.symm⟩
    have hSc_no_short : ∀ w : List (Fin k), w.length ≤ n - 2 →
        q ∈ Sc.image (OMA.S_sync_avoiding_word_2n_2.act δ w) ∧
        (Sc.image (OMA.S_sync_avoiding_word_2n_2.act δ w)).card = 3 := by
      intro w hw
      constructor
      · by_contra hqout
        have htot := hno_short (c :: w) (fun p heq => by
          rw [act_cons] at heq
          exact hqout (Finset.mem_image.mpr ⟨δ p c, Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩, heq⟩))
        simp only [List.length_cons] at htot
        omega
      · have hle : (Sc.image (OMA.S_sync_avoiding_word_2n_2.act δ w)).card ≤ 3 := by
          exact le_trans Finset.card_image_le (by omega)
        by_contra hne3
        rcases pair_avoid_bound δ q havoid (Sc.image (OMA.S_sync_avoiding_word_2n_2.act δ w)) (by omega)
          with ⟨v, hvlen, hvav⟩
        have htot := hno_short (c :: (w ++ v)) (fun p => by
          rw [act_cons, act_append]
          exact hvav (OMA.S_sync_avoiding_word_2n_2.act δ w (δ p c))
            (Finset.mem_image.mpr ⟨δ p c, Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩, rfl⟩))
        simp only [List.length_cons, List.length_append] at htot
        change v.length ≤ E.card + 1 at hvlen
        omega
    have hy_in_Sc : y ∈ Sc := by
      by_contra hynot
      have himg_sub : Sc.image (OMA.S_sync_avoiding_word_2n_2.act δ [c]) ⊆ {q, δ q c} := by
        intro s hs
        rcases Finset.mem_image.mp hs with ⟨p, hp, rfl⟩
        rw [act_singleton]
        rcases huniv_cases p with rfl | rfl | hpE
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · exact False.elim (hynot hp)
        · have hpEc : p ∈ Finset.univ.filter (fun p : Fin n => δ p c = q) := by
            rw [hEc_eq]; exact hpE
          rw [(Finset.mem_filter.mp hpEc).2]
          exact Finset.mem_insert_self q _
      have hcard3 := (hSc_no_short [c] (by simp; omega)).2
      have hcard_le2 : (Sc.image (OMA.S_sync_avoiding_word_2n_2.act δ [c])).card ≤ 2 :=
        le_trans (Finset.card_le_card himg_sub) Finset.card_le_two
      omega
    have hxq_ne_y : δ q c ≠ y := by
      intro hxy
      have hdy_ne_q : δ y c ≠ q := by
        intro hdyq
        have hyEc : y ∈ Finset.univ.filter (fun p : Fin n => δ p c = q) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ y, hdyq⟩
        rw [hEc_eq] at hyEc
        exact hy_not_E hyEc
      have hpair_le2 : ∀ P : Finset (Fin n), P.card ≤ 2 →
          ∃ v : List (Fin k), v.length ≤ 2 ∧
            ∀ p ∈ P, OMA.S_sync_avoiding_word_2n_2.act δ v p ≠ q := by
        intro P hP
        by_cases hqP : q ∈ P
        · by_cases hother : ∃ p ∈ P, p ≠ q
          · rcases hother with ⟨p1, hp1P, hp1ne⟩
            have hPeq : P = {q, p1} := by
              have hsub : {q, p1} ⊆ P := by
                intro s hs
                rcases Finset.mem_insert.mp hs with rfl | hs
                · exact hqP
                · rw [Finset.mem_singleton.mp hs]; exact hp1P
              have h2 : ({q, p1} : Finset (Fin n)).card = 2 := Finset.card_pair hp1ne.symm
              exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
            rcases huniv_cases p1 with rfl | rfl | hp1E
            · exact False.elim (hp1ne rfl)
            · refine ⟨[c], by simp, fun p hp => ?_⟩
              rw [hPeq, Finset.mem_insert, Finset.mem_singleton] at hp
              rw [act_singleton]
              rcases hp with rfl | rfl
              · exact hc
              · exact hdy_ne_q
            · refine ⟨[c, c], by simp, fun p hp => ?_⟩
              rw [hPeq, Finset.mem_insert, Finset.mem_singleton] at hp
              rw [act_cons, act_singleton]
              rcases hp with hpq | hpp1
              · rw [hpq, hxy]; exact hdy_ne_q
              · rw [hpp1]
                have hp1Ec : p1 ∈ Finset.univ.filter (fun p : Fin n => δ p c = q) := by
                  rw [hEc_eq]; exact hp1E
                rw [(Finset.mem_filter.mp hp1Ec).2]
                exact hc
          · push Not at hother
            refine ⟨[c], by simp, fun p hp => ?_⟩
            rw [act_singleton, hother p hp]
            exact hc
        · exact ⟨[], by simp, fun p hp hEq => hqP (hEq ▸ hp)⟩
      have hSc_av : ∃ w : List (Fin k), ∀ p ∈ Sc, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q := by
        rcases havoid with ⟨w, hw⟩
        exact ⟨w, fun p _ => hw p⟩
      rcases triple_avoid_or_compress δ q Sc hSc_card hSc_av with ⟨u, hulen, hucase⟩
      rcases hucase with hqout | hcomp
      · have htot := hno_short (c :: u) (fun p heq => by
          rw [act_cons] at heq
          exact hqout (Finset.mem_image.mpr ⟨δ p c, Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩, heq⟩))
        simp only [List.length_cons] at htot
        omega
      · rcases hpair_le2 (Sc.image (OMA.S_sync_avoiding_word_2n_2.act δ u)) (by omega) with ⟨v, hvlen, hvav⟩
        have htot := hno_short (c :: (u ++ v)) (fun p => by
          rw [act_cons, act_append]
          exact hvav (OMA.S_sync_avoiding_word_2n_2.act δ u (δ p c))
            (Finset.mem_image.mpr ⟨δ p c, Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩, rfl⟩))
        simp only [List.length_cons, List.length_append] at htot
        omega
    have hdy_eq_y : δ y c = y := by
      rw [hSc_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hy_in_Sc
      rcases hy_in_Sc with hy1 | hy2 | hy3
      · exact False.elim (hyq hy1)
      · exact False.elim (hxq_ne_y hy2.symm)
      · exact hy3.symm
    have hxq_in_E : δ q c ∈ E := by
      rcases huniv_cases (δ q c) with h1 | h2 | h3
      · exact False.elim (hc h1)
      · exact False.elim (hxq_ne_y h2)
      · exact h3
    exact ⟨hdy_eq_y, hxq_in_E, by change Sc = {q, δ q c, y}; rw [hSc_eq, hdy_eq_y]⟩
  let S := Finset.univ.image (fun p : Fin n => δ p a0)
  let x := δ q a0
  have hS_card : S.card = 3 := (hE_fiber a0 ha0).2
  have hEa0_eq : Finset.univ.filter (fun p : Fin n => δ p a0 = q) = E := (hE_fiber a0 ha0).1
  have hma0 := hmover_props a0 ha0
  have hdy_a0 : δ y a0 = y := hma0.1
  have hx_E : x ∈ E := hma0.2.1
  have hS_eq : S = {q, x, y} := hma0.2.2
  have hS_no_short : ∀ w : List (Fin k), w.length ≤ n - 2 →
      q ∈ S.image (OMA.S_sync_avoiding_word_2n_2.act δ w) ∧
      (S.image (OMA.S_sync_avoiding_word_2n_2.act δ w)).card = 3 := by
    intro w hw
    constructor
    · by_contra hqout
      have htot := hno_short (a0 :: w) (fun p heq => by
        rw [act_cons] at heq
        exact hqout (Finset.mem_image.mpr ⟨δ p a0, Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩, heq⟩))
      simp only [List.length_cons] at htot
      omega
    · have hle : (S.image (OMA.S_sync_avoiding_word_2n_2.act δ w)).card ≤ 3 :=
        le_trans Finset.card_image_le (by omega)
      by_contra hne3
      rcases pair_avoid_bound δ q havoid (S.image (OMA.S_sync_avoiding_word_2n_2.act δ w)) (by omega)
        with ⟨v, hvlen, hvav⟩
      have htot := hno_short (a0 :: (w ++ v)) (fun p => by
        rw [act_cons, act_append]
        exact hvav (OMA.S_sync_avoiding_word_2n_2.act δ w (δ p a0))
          (Finset.mem_image.mpr ⟨δ p a0, Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩, rfl⟩))
      simp only [List.length_cons, List.length_append] at htot
      change v.length ≤ E.card + 1 at hvlen
      omega
  have hS_av : ∃ w : List (Fin k), ∀ p ∈ S, OMA.S_sync_avoiding_word_2n_2.act δ w p ≠ q := by
    rcases havoid with ⟨w, hw⟩
    exact ⟨w, fun p _ => hw p⟩
  rcases triple_omit_state δ q y hn4 hyq S hS_card hS_av hS_no_short with ⟨w_om, hwom_len, hwom_ny⟩
  have hqx_ge : ∀ v : List (Fin k),
      (∀ p ∈ ({q, x} : Finset (Fin n)), OMA.S_sync_avoiding_word_2n_2.act δ v p ≠ q) →
      n - 1 ≤ v.length := by
    intro v hv
    have hsub_qx : (S.image (OMA.S_sync_avoiding_word_2n_2.act δ (w_om ++ [a0]))) ⊆ {q, x} := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨p, hp, rfl⟩
      rw [act_append, act_singleton]
      have hmem_w : OMA.S_sync_avoiding_word_2n_2.act δ w_om p ∈
          S.image (OMA.S_sync_avoiding_word_2n_2.act δ w_om) :=
        Finset.mem_image.mpr ⟨p, hp, rfl⟩
      rcases huniv_cases (OMA.S_sync_avoiding_word_2n_2.act δ w_om p) with h1 | h2 | h3
      · rw [h1]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
      · exact False.elim (hwom_ny (h2 ▸ hmem_w))
      · have h3c : OMA.S_sync_avoiding_word_2n_2.act δ w_om p ∈
            Finset.univ.filter (fun p : Fin n => δ p a0 = q) := by
          rw [hEa0_eq]; exact h3
        rw [(Finset.mem_filter.mp h3c).2]
        exact Finset.mem_insert_self q _
    have htot := hno_short (a0 :: ((w_om ++ [a0]) ++ v)) (fun p => by
      rw [act_cons, act_append]
      have hmem : OMA.S_sync_avoiding_word_2n_2.act δ (w_om ++ [a0]) (δ p a0) ∈ ({q, x} : Finset (Fin n)) :=
        hsub_qx (Finset.mem_image.mpr ⟨δ p a0, Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩, rfl⟩)
      exact hv _ hmem)
    simp only [List.length_cons, List.length_append, List.length_nil] at htot
    omega
  have hall_fix_y : ∀ c : Fin k, δ y c = y := by
    intro c
    by_cases hcm : δ q c ≠ q
    · exact (hmover_props c hcm).1
    · push Not at hcm
      have hy_in_Sc : y ∈ S.image (fun p : Fin n => δ p c) := by
        by_contra hynot
        have hsub : S.image (OMA.S_sync_avoiding_word_2n_2.act δ [c, a0]) ⊆ {q, x} := by
          intro s hs
          rcases Finset.mem_image.mp hs with ⟨p, hp, rfl⟩
          rw [act_cons, act_singleton]
          have hmem : δ p c ∈ S.image (fun p : Fin n => δ p c) :=
            Finset.mem_image.mpr ⟨p, hp, rfl⟩
          rcases huniv_cases (δ p c) with h1 | h2 | h3
          · rw [h1]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self x)
          · exact False.elim (hynot (h2 ▸ hmem))
          · have h3c : δ p c ∈ Finset.univ.filter (fun p : Fin n => δ p a0 = q) := by
              rw [hEa0_eq]; exact h3
            rw [(Finset.mem_filter.mp h3c).2]
            exact Finset.mem_insert_self q _
        have hcard3 := (hS_no_short [c, a0] (by simp; omega)).2
        have hle2 : (S.image (OMA.S_sync_avoiding_word_2n_2.act δ [c, a0])).card ≤ 2 :=
          le_trans (Finset.card_le_card hsub) Finset.card_le_two
        omega
      rcases Finset.mem_image.mp hy_in_Sc with ⟨p, hpS, hpy⟩
      rw [hS_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hpS
      rcases hpS with rfl | rfl | rfl
      · rw [hcm] at hpy
        exact False.elim (hyq hpy.symm)
      · have hav_ca0 : ∀ p ∈ ({q, x} : Finset (Fin n)),
            OMA.S_sync_avoiding_word_2n_2.act δ [c, a0] p ≠ q := by
          intro p hp
          rw [Finset.mem_insert, Finset.mem_singleton] at hp
          rw [act_cons, act_singleton]
          rcases hp with rfl | rfl
          · rw [hcm]; exact ha0
          · rw [hpy, hdy_a0]; exact hyq
        have hge := hqx_ge [c, a0] hav_ca0
        simp only [List.length_cons, List.length_nil] at hge
        omega
      · exact hpy
  have hy_in_S : y ∈ S := by
    rw [hS_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
  have hy_fixed : OMA.S_sync_avoiding_word_2n_2.act δ w_om y = y :=
    act_fix_of_all_fix δ y hall_fix_y w_om
  exact hwom_ny (Finset.mem_image.mpr ⟨y, hy_in_S, hy_fixed⟩)

end

theorem main : H1 → H2 → H3 → type_of% @OMA.S_sync_avoiding_word_2n_2.main := by
  intro h1 h2 h3 n k δ hn hstrong hreset q
  by_cases hn3 : n ≤ 3
  · exact avoid_of_small_n δ hn hn3 q (avoidable_of_strong_reset δ hn hstrong hreset q)
  · have hn4 : 4 ≤ n := by omega
    by_cases hr3 : ∃ a : Fin k, (Finset.univ.image (fun p : Fin n => δ p a)).card ≤ 3
    · exact avoid_of_rank_le_three δ hn4 q (avoidable_of_strong_reset δ hn hstrong hreset q) hr3
    · push Not at hr3
      have hr4 : ∀ a : Fin k, 4 ≤ (Finset.univ.image (fun p : Fin n => δ p a)).card := by
        intro a
        have h := hr3 a
        omega
      by_cases hn7 : n ≤ 7
      · exact h1 n k δ hn4 hn7 hstrong hreset hr4 q
      · have hn8 : 8 ≤ n := by omega
        by_cases heq4 : ∃ a : Fin k, (Finset.univ.image (fun p : Fin n => δ p a)).card = 4
        · exact h2 n k δ hn8 hstrong hreset hr4 heq4 q
        · push Not at heq4
          have hr5 : ∀ a : Fin k, 5 ≤ (Finset.univ.image (fun p : Fin n => δ p a)).card := by
            intro a
            have h4 := hr4 a
            have hne := heq4 a
            omega
          exact h3 n k δ hn8 hstrong hreset hr5 q

end OMA.R_sync_avoiding_word_2n_2_R1
