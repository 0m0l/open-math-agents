import OMAStatements.S_mo_93164
import Mathlib

namespace T93164
open OMA.S_mo_93164 Finset

lemma score_append (w : ℕ → ℤ) (l : List Box) (c : Box) :
    score w (l ++ [c]) = score w l + w (l.length + 1) * content c := by
  simp [score, List.mapIdx_append]

lemma std_length {S : Shape} {l : List Box} (h : StandardTableau S l) : l.length = S.card := by
  rw [← h.1, List.toFinset_card_of_nodup h.2.1]

lemma mem_cornerList {S : Shape} {c : Box} : c ∈ cornerList S ↔ corner S c := by
  simp only [cornerList, List.mem_filter, List.mem_map, Finset.mem_sort, Finset.mem_image,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨⟨Nat.pair c.1 c.2, ⟨c, h.1, rfl⟩, by simp⟩, h⟩

lemma exists_corner {S : Shape} (hS : S.Nonempty) : ∃ c, corner S c := by
  obtain ⟨c, hc, hmax⟩ := S.exists_max_image (fun b => b.1 + b.2) hS
  refine ⟨c, hc, fun d hd h1 h2 => ?_⟩
  have := hmax d hd
  exact Prod.ext (by omega) (by omega)

lemma diagram_erase {S : Shape} {c : Box} (hS : Diagram S) (hc : corner S c) :
    Diagram (S.erase c) := by
  intro d hd b h1 h2
  rw [Finset.mem_erase] at hd ⊢
  refine ⟨?_, hS d hd.2 b h1 h2⟩
  rintro rfl
  exact hd.1 (hc.2 d hd.2 h1 h2)

lemma std_append {S : Shape} {l : List Box} {c : Box} (hl : StandardTableau (S.erase c) l)
    (hc : corner S c) : StandardTableau S (l ++ [c]) := by
  obtain ⟨hset, hnd, hrow, hcol⟩ := hl
  have hcl : c ∉ l := by
    intro h
    have : c ∈ l.toFinset := List.mem_toFinset.mpr h
    rw [hset] at this; simp at this
  have memL : ∀ b, b ∈ S → b ≠ c → b ∈ l := by
    intro b hb hne; rw [← List.mem_toFinset, hset]; exact Finset.mem_erase.mpr ⟨hne, hb⟩
  have labL : ∀ b ∈ l, label (l ++ [c]) b = label l b := by
    intro b hb; simp [label, List.idxOf_append_of_mem hb]
  have labc : label (l ++ [c]) c = l.length + 1 := by
    simp [label, List.idxOf_append_of_notMem hcl]
  have labLt : ∀ b ∈ l, label l b ≤ l.length := by
    intro b hb; have := List.idxOf_lt_length_of_mem hb; simp only [label]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.toFinset_append, hset]; ext b; simp only [Finset.mem_union, Finset.mem_erase,
      List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_singleton]
    constructor
    · rintro (⟨_, h⟩ | rfl); exacts [h, hc.1]
    · intro h; by_cases e : b = c
      · exact Or.inr e
      · exact Or.inl ⟨e, h⟩
  · rw [List.nodup_append]
    refine ⟨hnd, List.nodup_singleton _, ?_⟩
    intro a ha b hb; rw [List.mem_singleton] at hb; subst hb; rintro rfl; exact hcl ha
  · intro i j k hj hk hjk
    by_cases e2 : (i, k) = c
    · have e1 : (i, j) ≠ c := by rw [← e2]; intro h; simp at h; omega
      rw [e2, labc, labL _ (memL _ hj e1)]
      have := labLt _ (memL _ hj e1); omega
    · by_cases e1 : (i, j) = c
      · exfalso; subst e1
        have := hc.2 (i, k) hk le_rfl (le_of_lt hjk)
        simp at this; omega
      · rw [labL _ (memL _ hj e1), labL _ (memL _ hk e2)]
        exact hrow i j k (mem_erase.mpr ⟨e1, hj⟩) (mem_erase.mpr ⟨e2, hk⟩) hjk
  · intro i j k hj hk hjk
    by_cases e2 : (k, j) = c
    · have e1 : (i, j) ≠ c := by rw [← e2]; intro h; simp at h; omega
      rw [e2, labc, labL _ (memL _ hj e1)]
      have := labLt _ (memL _ hj e1); omega
    · by_cases e1 : (i, j) = c
      · exfalso; subst e1
        have := hc.2 (k, j) hk (le_of_lt hjk) le_rfl
        simp at this; omega
      · rw [labL _ (memL _ hj e1), labL _ (memL _ hk e2)]
        exact hcol i j k (mem_erase.mpr ⟨e1, hj⟩) (mem_erase.mpr ⟨e2, hk⟩) hjk

lemma std_split {S : Shape} {L : List Box} {b : Box} (hS : Diagram S)
    (h : StandardTableau S (L ++ [b])) : corner S b ∧ StandardTableau (S.erase b) L := by
  obtain ⟨hset, hnd, hrow, hcol⟩ := h
  rw [List.nodup_append] at hnd
  have hbl : b ∉ L := fun hb => hnd.2.2 b hb b (List.mem_singleton_self b) rfl
  have hbS : b ∈ S := by rw [← hset]; simp
  have hLset : L.toFinset = S.erase b := by
    rw [← hset, List.toFinset_append]; ext x
    simp only [Finset.mem_union, Finset.mem_erase, List.mem_toFinset, List.toFinset_cons,
      List.toFinset_nil, insert_empty_eq, Finset.mem_singleton]
    constructor
    · intro hx; exact ⟨fun e => hbl (e ▸ hx), Or.inl hx⟩
    · rintro ⟨hne, hx | hx⟩; exacts [hx, absurd hx hne]
  have labL : ∀ x ∈ L, label (L ++ [b]) x = label L x := by
    intro x hx; simp [label, List.idxOf_append_of_mem hx]
  have labb : label (L ++ [b]) b = L.length + 1 := by
    simp [label, List.idxOf_append_of_notMem hbl]
  have labLt : ∀ x ∈ L, label L x ≤ L.length := by
    intro x hx; have := List.idxOf_lt_length_of_mem hx; simp only [label]; omega
  have memL : ∀ x, x ∈ S → x ≠ b → x ∈ L := by
    intro x hx hne; rw [← List.mem_toFinset, hLset]; exact Finset.mem_erase.mpr ⟨hne, hx⟩
  refine ⟨⟨hbS, fun c hc h1 h2 => ?_⟩, hLset, hnd.1, ?_, ?_⟩
  · by_contra hne
    have hcL := memL c hc hne
    obtain ⟨b1, b2⟩ := b
    obtain ⟨c1, c2⟩ := c
    simp only at h1 h2
    have hm : (b1, c2) ∈ S := hS (c1, c2) hc (b1, c2) h1 le_rfl
    have key : label (L ++ [(b1, b2)]) (b1, b2) < label (L ++ [(b1, b2)]) (c1, c2) := by
      rcases lt_or_eq_of_le h2 with h2 | h2
      · have r := hrow b1 b2 c2 hbS hm h2
        rcases lt_or_eq_of_le h1 with h1 | h1
        · have cc := hcol b1 c2 c1 hm hc h1
          omega
        · subst h1; exact r
      · subst h2
        have h1' : b1 < c1 := by
          rcases lt_or_eq_of_le h1 with h1 | h1
          · exact h1
          · subst h1; exact absurd rfl hne
        exact hcol b1 b2 c1 hbS hc h1'
    have := labL _ hcL
    have := labLt _ hcL
    omega
  · intro i j k hj hk hjk
    rw [Finset.mem_erase] at hj hk
    rw [← labL _ (memL _ hj.2 hj.1), ← labL _ (memL _ hk.2 hk.1)]
    exact hrow i j k hj.2 hk.2 hjk
  · intro i j k hj hk hjk
    rw [Finset.mem_erase] at hj hk
    rw [← labL _ (memL _ hj.2 hj.1), ← labL _ (memL _ hk.2 hk.1)]
    exact hcol i j k hj.2 hk.2 hjk

lemma planAux_spec (w : ℕ → ℤ) : ∀ (n : ℕ) (S : Shape), Diagram S → S.card = n →
    StandardTableau S (planAux w n S) ∧
      ∀ v, StandardTableau S v → score w v ≤ score w (planAux w n S) := by
  intro n
  induction n with
  | zero =>
    intro S _ hc
    have hS : S = ∅ := Finset.card_eq_zero.mp hc
    subst hS
    have hstd : StandardTableau (∅ : Shape) [] := by
      refine ⟨by simp, List.nodup_nil, ?_, ?_⟩ <;> intro i j k hj <;> simp at hj
    refine ⟨hstd, fun v hv => ?_⟩
    have : v = [] := by
      have := hv.1
      rwa [List.toFinset_eq_empty_iff] at this
    subst this
    exact le_rfl
  | succ n ih =>
    intro S hS hcard
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨c0, hc0⟩ := exists_corner hne
    have hopts : (cornerList S).map (fun c => planAux w n (S.erase c) ++ [c]) ≠ [] := by
      intro h
      have := mem_cornerList.mpr hc0
      rw [List.map_eq_nil_iff] at h
      rw [h] at this; simp at this
    obtain ⟨m, hm⟩ : ∃ m, List.argmax (score w)
        ((cornerList S).map (fun c => planAux w n (S.erase c) ++ [c])) = some m := by
      rw [← Option.ne_none_iff_exists']
      rwa [Ne, List.argmax_eq_none]
    have hplan : planAux w (n + 1) S = m := by
      show (List.argmax (score w) _).getD [] = m
      rw [hm]; rfl
    rw [hplan]
    have hmem := List.argmax_mem hm
    obtain ⟨c, hcL, rfl⟩ := List.mem_map.mp hmem
    have hc := mem_cornerList.mp hcL
    have hcard' : (S.erase c).card = n := by rw [Finset.card_erase_of_mem hc.1]; omega
    obtain ⟨ih1, _⟩ := ih (S.erase c) (diagram_erase hS hc) hcard'
    refine ⟨std_append ih1 hc, fun v hv => ?_⟩
    rcases List.eq_nil_or_concat' v with h0 | ⟨L, b, rfl⟩
    · subst h0
      have := hv.1
      simp at this
      rw [← this] at hne
      simp at hne
    · obtain ⟨hb, hL⟩ := std_split hS hv
      have hcardb : (S.erase b).card = n := by rw [Finset.card_erase_of_mem hb.1]; omega
      obtain ⟨ihb1, ihb2⟩ := ih (S.erase b) (diagram_erase hS hb) hcardb
      have hle := ihb2 L hL
      have hmemb : planAux w n (S.erase b) ++ [b] ∈
          (cornerList S).map (fun c => planAux w n (S.erase c) ++ [c]) :=
        List.mem_map.mpr ⟨b, mem_cornerList.mpr hb, rfl⟩
      have hmax := List.le_of_mem_argmax hmemb hm
      rw [score_append] at hmax ⊢
      rw [std_length hL, std_length ihb1] at *
      linarith

lemma score_eq_sum {n : ℕ} (l : List Box) (hl : l.length = n) (A : Finset (Fin n)) :
    score (selectedWeight A) l = ∑ j ∈ A, labelContent l j := by
  subst hl
  rw [score, List.mapIdx_eq_ofFn, List.sum_ofFn]
  have hw : ∀ i : Fin l.length, selectedWeight A (i.val + 1) = if i ∈ A then 1 else 0 := by
    intro i
    simp only [selectedWeight, Finset.mem_image, add_left_inj, Fin.val_inj, exists_eq_right]
  simp only [hw, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [labelContent]

end T93164

open OMA.S_mo_93164 T93164 in
theorem OMA.solution : type_of% @OMA.S_mo_93164.main := by
  intro S hS A w l
  obtain ⟨hstd, hmax⟩ := planAux_spec w S.card S hS rfl
  refine ⟨hstd, hmax, fun ρ hρ => ?_⟩
  have hact : ∀ v t, selectedAction ρ A v t = ((score w t.val : ℤ) : ℂ) * v t := by
    intro v t
    rw [selectedAction, LinearMap.sum_apply, Finset.sum_apply]
    rw [Finset.sum_congr rfl (fun j _ => hρ j v t)]
    rw [← Finset.sum_mul, score_eq_sum t.val (std_length t.2) A]
    push_cast
    rfl
  refine ⟨?_, fun z hz => ?_⟩
  · apply Module.End.hasEigenvalue_of_hasEigenvector (x := Pi.single ⟨l, hstd⟩ 1)
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    refine ⟨?_, ?_⟩
    · funext t
      rw [hact]
      by_cases ht : t = ⟨l, hstd⟩
      · subst ht; simp
      · simp [Pi.single_apply, ht]
    · intro h
      have := congrFun h ⟨l, hstd⟩
      simp at this
  · obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hv
    obtain ⟨hv1, hv0⟩ := hv
    obtain ⟨t, ht⟩ : ∃ t, v t ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hv0 (funext hcon)
    have e := congrFun hv1 t
    rw [hact] at e
    simp only [Pi.smul_apply, smul_eq_mul] at e
    have hz : z = ((score w t.val : ℤ) : ℂ) := (mul_right_cancel₀ ht e).symm
    subst hz
    refine ⟨by simp, ?_⟩
    have := hmax t.val t.2
    simp only [Complex.intCast_re]
    exact_mod_cast this
