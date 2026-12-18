import OMAStatements.S_mo_486368
import Mathlib

open OMA.S_mo_486368

def mo486_path : List Cell := (List.finRange 15).flatMap (fun r =>
  (if r.val % 2 = 0 then List.finRange 17 else (List.finRange 17).reverse).map (fun c => (r, c)))

lemma mo486_len : mo486_path.length = 255 := by decide +kernel

lemma mo486_nodup : mo486_path.Nodup := by decide +kernel

lemma mo486_chain : mo486_path.IsChain (fun x y : Cell =>
    |(x.1.val : ℤ) - y.1.val| + |(x.2.val : ℤ) - y.2.val| = 1) := by decide +kernel

lemma mo486_adj_symm {x y : Cell} (h : Adjacent x y) : Adjacent y x := by
  unfold Adjacent at *
  rw [abs_sub_comm, abs_sub_comm (y.2.val : ℤ)]
  exact h

lemma mo486_adj (P : List Cell) (hnd : P.Nodup) (hlen : P.length = 255)
    (hch : P.IsChain (fun x y : Cell =>
    |(x.1.val : ℤ) - y.1.val| + |(x.2.val : ℤ) - y.2.val| = 1)) (i : ℕ) (h : i + 1 < P.length) :
    Adjacent P[i] P[i + 1] :=
  List.isChain_iff_getElem.1 hch i h

lemma mo486_notmem (P : List Cell) (hnd : P.Nodup) (hlen : P.length = 255)
    (hch : P.IsChain (fun x y : Cell =>
    |(x.1.val : ℤ) - y.1.val| + |(x.2.val : ℤ) - y.2.val| = 1)) (k : ℕ) (hk : k < P.length) :
    P[k] ∉ P.take k := by
  intro hm
  rw [List.mem_take_iff_getElem] at hm
  obtain ⟨j, hj, hjk⟩ := hm
  have := (hnd.getElem_inj_iff).1 hjk
  omega

lemma mo486_take_succ (P : List Cell) (i : ℕ) (hi : i < P.length) :
    (P.take (i + 1)).reverse = P[i] :: (P.take i).reverse := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]
  simp

lemma hlenle {n : ℕ} {s t : State} (h : Runs n s t) : t.1.length ≤ s.1.length + n := by
  induction h with
  | nil s => simp
  | cons hm _ ih =>
    cases hm with
    | eat => simp at ih ⊢; omega
    | advance =>
      simp at ih ⊢
      omega

lemma mo486_runs (P : List Cell) (hnd : P.Nodup) (hlen : P.length = 255)
    (hch : P.IsChain (fun x y : Cell =>
    |(x.1.val : ℤ) - y.1.val| + |(x.2.val : ℤ) - y.2.val| = 1)) : ∀ j i, 1 ≤ i → i + j = 255 →
    Runs j ((P.take i).reverse, P[i]?) (P.reverse, none) := by
  intro j
  induction j with
  | zero =>
    intro i _ hij
    simp only [Nat.add_zero] at hij
    subst hij
    have h1 : P.take 255 = P := by
      rw [← hlen]; exact List.take_length
    have h2 : P[255]? = none := by
      rw [List.getElem?_eq_none_iff, hlen]
    rw [h1, h2]
    exact Runs.nil _
  | succ j ih =>
    intro i hi hij
    have hiL : i < P.length := by rw [hlen]; omega
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hi'L : i' < P.length := by omega
    have hrest := ih (i' + 1 + 1) (by omega) (by omega)
    rw [List.getElem?_eq_getElem hiL]
    rw [mo486_take_succ P i' hi'L]
    refine Runs.cons ?_ (by rwa [mo486_take_succ P (i' + 1) hiL, mo486_take_succ P i' hi'L] at hrest)
    apply Move.eat
    · exact mo486_adj P hnd hlen hch i' hiL
    · rw [← mo486_take_succ P i' hi'L, List.mem_reverse]
      exact mo486_notmem P hnd hlen hch (i' + 1) hiL
    · rw [← mo486_take_succ P i' hi'L, ← mo486_take_succ P (i' + 1) hiL]
      by_cases hend : i' + 1 + 1 = 255
      · left
        refine ⟨?_, ?_⟩
        · rw [List.length_reverse, List.length_take, hlen]; omega
        · rw [List.getElem?_eq_none_iff, hlen]; omega
      · right
        have hlt : i' + 1 + 1 < P.length := by rw [hlen]; omega
        refine ⟨P[i' + 1 + 1], List.getElem?_eq_getElem hlt, ?_⟩
        rw [List.mem_reverse]
        exact mo486_notmem P hnd hlen hch _ hlt

theorem OMA.solution : type_of% @OMA.S_mo_486368.main := by
  obtain ⟨P, hnd, hlen, hch⟩ : ∃ P : List Cell, P.Nodup ∧ P.length = 255 ∧ P.IsChain (fun x y : Cell =>
      |(x.1.val : ℤ) - y.1.val| + |(x.2.val : ℤ) - y.2.val| = 1) :=
    ⟨mo486_path, mo486_nodup, mo486_len, mo486_chain⟩
  constructor
  · refine ⟨((P.take 3).reverse, P[3]?), (P.reverse, none),
      ?_, mo486_runs P hnd hlen hch 252 3 (by norm_num) (by norm_num), ?_, ?_⟩
    · have h0 : 0 < P.length := by rw [hlen]; norm_num
      have h1 : 1 < P.length := by rw [hlen]; norm_num
      have h2 : 2 < P.length := by rw [hlen]; norm_num
      have h3 : 3 < P.length := by rw [hlen]; norm_num
      refine ⟨P[2], P[1], P[0], ?_, ?_, ?_, ?_, ?_⟩
      · rw [mo486_take_succ P 2 h2, mo486_take_succ P 1 h1, mo486_take_succ P 0 h0]
        simp
      · exact mo486_adj_symm (mo486_adj P hnd hlen hch 1 h2)
      · exact mo486_adj_symm (mo486_adj P hnd hlen hch 0 h1)
      · intro h
        have := (hnd.getElem_inj_iff).1 h
        omega
      · right
        refine ⟨P[3], List.getElem?_eq_getElem h3, ?_⟩
        rw [List.mem_reverse]
        exact mo486_notmem P hnd hlen hch 3 h3
    · show P.reverse.Nodup
      exact List.nodup_reverse.2 hnd
    · show P.reverse.length = 255
      rw [List.length_reverse, hlen]
  · rintro n ⟨s, t, ⟨x, y, z, hs, -⟩, hr, -, ht⟩
    have := hlenle hr
    rw [hs, ht] at this
    simp at this
    omega
