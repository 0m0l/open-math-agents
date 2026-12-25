import OMAStatements.S_arxiv_2512_08532
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_2512_08532

def dec (xs : List ℕ) : List ℕ := xs.mapIdx (fun i x => x - i)

def strip (xs : List ℕ) : List ℕ := xs.dropWhile (· == 0)

lemma enc_len (xs : List ℕ) : (encodeRow xs).length = xs.length := by simp [encodeRow]

lemma dec_enc (xs : List ℕ) : dec (encodeRow xs) = xs := by
  apply List.ext_getElem <;> simp [dec, encodeRow]

lemma strict_ge (xs : List ℕ) (h : xs.Pairwise (· < ·)) (i j : ℕ) (hij : i ≤ j) (hj : j < xs.length) :
    xs[i]'(by omega) + (j - i) ≤ xs[j] := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have := ih (by omega)
    have h2 := List.pairwise_iff_getElem.1 h k (k+1) (by omega) hj (by omega)
    omega

lemma enc_dec (xs : List ℕ) (h : xs.Pairwise (· < ·)) : encodeRow (dec xs) = xs := by
  apply List.ext_getElem
  · simp [dec, encodeRow]
  · intro i h1 h2
    have := strict_ge xs h 0 i (by omega) h2
    simp [dec, encodeRow]; omega

lemma dec_sorted (xs : List ℕ) (h : xs.Pairwise (· < ·)) : (dec xs).Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hj' : j < xs.length := by simpa [dec] using hj
  have := strict_ge xs h i j (by omega) hj'
  simp [dec]; omega

lemma enc_sorted (xs : List ℕ) (h : xs.Pairwise (· ≤ ·)) : (encodeRow xs).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hj' : j < xs.length := by simpa [encodeRow] using hj
  have := List.pairwise_iff_getElem.1 h i j (by omega) hj' hij
  simp [encodeRow]; omega

lemma enc_sum (xs : List ℕ) : 2 * (encodeRow xs).sum + xs.length = 2 * xs.sum + xs.length * xs.length := by
  induction xs using List.reverseRecOn <;> simp_all [encodeRow]; nlinarith

lemma esum (A B : List ℕ) (h : A.length = B.length + 1) :
    (encodeRow A).sum + (encodeRow B).sum = A.sum + B.sum + (encodeRow B).length * (encodeRow B).length := by
  have := enc_sum A; have := enc_sum B; rw [enc_len]; rw [h] at *; nlinarith

lemma full {l : List ℕ} (h : l.head? ≠ some 0) : strip l = l := List.dropWhile_beq_eq_self_of_head?_ne h

lemma strip_pad (k) {l : List ℕ} (h : l.head? ≠ some 0) : strip (List.replicate k 0 ++ l) = l :=
  (List.dropWhile_append_of_pos (by simp)).trans (full h)

lemma sle (l : List ℕ) : (strip l).length ≤ l.length := List.length_dropWhile_le _ _

lemma lt {l : List ℕ} (h : l.head? = some 0) : (strip l).length < l.length := by
  rcases l with _ | ⟨_ | _, t⟩ <;> simp at h
  exact Nat.lt_succ_of_le (sle t)

lemma pad_strip (l : List ℕ) : List.replicate (l.length - (strip l).length) 0 ++ strip l = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    cases a
    · rw [show strip (0 :: t) = strip t from rfl, List.length_cons, Nat.succ_sub (sle t), List.replicate_succ,
        List.cons_append, ih]
    · simp [strip]

lemma strip_pos {l : List ℕ} (h : l.Pairwise (· ≤ ·)) : ∀ x ∈ strip l, 0 < x := by
  induction l with
  | nil => simp [strip]
  | cons a t ih =>
    cases a
    · exact ih h.of_cons
    · simp [strip]; exact fun x hx => by have := List.rel_of_pairwise_cons h hx; omega

lemma strip_sum (l : List ℕ) : (strip l).sum = l.sum := by simpa using congrArg List.sum (pad_strip l)

lemma zero_mem_enc (l : List ℕ) : 0 ∈ encodeRow l ↔ l.head? = some 0 := by
  cases l with
  | nil => simp [encodeRow]
  | cons a t => simp [encodeRow, List.mapIdx_cons, eq_comm]

def rows (l m : List ℕ) : List ℕ × List ℕ :=
  if l.length ≤ m.length then (List.replicate (m.length + 1 - l.length) 0 ++ l, m)
  else (l, List.replicate (l.length - 1 - m.length) 0 ++ m)

lemma hd {l : List ℕ} (h : ∀ x ∈ l, 0 < x) : l.head? ≠ some 0 := fun e => (h _ (List.mem_of_mem_head? e)).false

lemma rows_props {n} (p : Bipartition n) :
    let r := rows p.lam p.mu
    r.1.length = r.2.length + 1 ∧ r.1.Pairwise (· ≤ ·) ∧ r.2.Pairwise (· ≤ ·) ∧
    ¬ (r.1.head? = some 0 ∧ r.2.head? = some 0) ∧ strip r.1 = p.lam ∧ strip r.2 = p.mu := by
  have hl := hd p.lam_pos
  have hm := hd p.mu_pos
  intro r
  simp only [r, rows]
  split
  · exact ⟨by simp; omega, List.pairwise_append.2 ⟨by simp, p.lam_sorted, fun a ha _ _ => by simp_all⟩,
      p.mu_sorted, fun h => hm h.2, strip_pad _ hl, full hm⟩
  · exact ⟨by simp; omega, p.lam_sorted, List.pairwise_append.2 ⟨by simp, p.mu_sorted, fun a ha _ _ => by simp_all⟩,
      fun h => hl h.1, full hl, strip_pad _ hm⟩

def f {n} (p : Bipartition n) : DefectOneSymbol n where
  top := encodeRow (rows p.lam p.mu).1
  bot := encodeRow (rows p.lam p.mu).2
  top_sorted := enc_sorted _ (rows_props p).2.1
  bot_sorted := enc_sorted _ (rows_props p).2.2.1
  len_eq := by simpa [enc_len] using (rows_props p).1
  reduced := by simpa [zero_mem_enc] using (rows_props p).2.2.2.1
  rank_eq := by
    obtain ⟨h1, -, -, -, h5, h6⟩ := rows_props p
    rw [esum _ _ h1, ← strip_sum (rows _ _).1, ← strip_sum (rows _ _).2, h5, h6, p.sum_eq]

lemma toS {n} (p : Bipartition n) : ((f p).top, (f p).bot) = toSymbolRows p := by
  simp only [toSymbolRows, f, rows]; split <;> rfl

lemma dlen {n} (s : DefectOneSymbol n) : (dec s.top).length = (dec s.bot).length + 1 := by
  simp [dec, s.len_eq]

def g {n} (s : DefectOneSymbol n) : Bipartition n :=
  ⟨strip (dec s.top), strip (dec s.bot), (dec_sorted _ s.top_sorted).sublist (List.dropWhile_sublist _),
    (dec_sorted _ s.bot_sorted).sublist (List.dropWhile_sublist _), strip_pos (dec_sorted _ s.top_sorted),
    strip_pos (dec_sorted _ s.bot_sorted), by
      have := esum _ _ (dlen s)
      rw [enc_dec _ s.top_sorted, enc_dec _ s.bot_sorted] at this
      rw [strip_sum, strip_sum]; have := s.rank_eq; omega⟩

lemma key {n} (s : DefectOneSymbol n) : rows (strip (dec s.top)) (strip (dec s.bot)) = (dec s.top, dec s.bot) := by
  have h := dlen s
  have r := s.reduced
  rw [← enc_dec _ s.top_sorted, ← enc_dec _ s.bot_sorted, zero_mem_enc, zero_mem_enc] at r
  have := sle (dec s.bot)
  unfold rows
  by_cases hA : (dec s.top).head? = some 0
  · rw [full fun hB => r ⟨hA, hB⟩, if_pos, ← h, pad_strip]; have := lt hA; omega
  · rw [full hA, if_neg, h, Nat.add_sub_cancel, pad_strip]; omega

lemma bij (n : ℕ) : Function.Bijective (f (n := n)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨g, fun p => ?_, fun s => ?_⟩
  · have := rows_props p
    cases p; simp_all [g, f, dec_enc]
  · have := key s
    cases s; simp_all [g, f, enc_dec]

def L : List (List ℕ × List ℕ) :=
  [([3],[]), ([1,2],[]), ([1,1,1],[]), ([2],[1]), ([1,1],[1]), ([1],[2]), ([1],[1,1]), ([],[3]), ([],[1,2]), ([],[1,1,1])]

lemma good : ∀ x ∈ L, x.1.Pairwise (· ≤ ·) ∧ x.2.Pairwise (· ≤ ·) ∧ (∀ a ∈ x.1, 0 < a) ∧
    (∀ a ∈ x.2, 0 < a) ∧ x.1.sum + x.2.sum = 3 := by decide

lemma mem (p : Bipartition 3) : (p.lam, p.mu) ∈ L := by
  rcases p with ⟨_ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, l⟩⟩⟩⟩, _ | ⟨u, _ | ⟨v, _ | ⟨w, _ | ⟨z, m⟩⟩⟩⟩, _, _, _, _, _⟩ <;>
    dsimp only <;> simp_all [L] <;> omega

def e3 : Bipartition 3 ≃ Fin 10 :=
  (⟨fun p => ⟨_, mem p⟩, fun x => have h := good _ x.2; ⟨_, _, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
    fun _ => rfl, fun _ => rfl⟩ : Bipartition 3 ≃ {x // x ∈ L}).trans (List.Nodup.getEquiv L (by decide)).symm

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_08532.main := by
  exact ⟨fun n => ⟨OMA_H_S.f, OMA_H_S.toS, OMA_H_S.bij n⟩, ⟨OMA_H_S.e3, trivial⟩,
    ⟨(Equiv.ofBijective _ (OMA_H_S.bij 3)).symm.trans OMA_H_S.e3, trivial⟩⟩
