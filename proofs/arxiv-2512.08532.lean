import OMAStatements.S_arxiv_2512_08532
import Mathlib

namespace OMA_H_S
open OMA.S_arxiv_2512_08532

def dec (xs : List ℕ) : List ℕ := xs.mapIdx (fun i x => x - i)

def strip (xs : List ℕ) : List ℕ := xs.dropWhile (fun x => x == 0)

lemma enc_len (xs : List ℕ) : (encodeRow xs).length = xs.length := by simp [encodeRow]

lemma dec_enc (xs : List ℕ) : dec (encodeRow xs) = xs := by
  apply List.ext_getElem
  · simp [dec, encodeRow]
  · intro i h1 h2; simp [dec, encodeRow]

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
  induction xs using List.reverseRecOn with
  | nil => simp [encodeRow]
  | append_singleton l a ih =>
    have : encodeRow (l ++ [a]) = encodeRow l ++ [a + l.length] := by
      simp [encodeRow, List.mapIdx_append]
    rw [this]
    simp only [List.sum_append, List.length_append, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
    nlinarith

lemma pad_sorted (k : ℕ) (l : List ℕ) (h : l.Pairwise (· ≤ ·)) : (List.replicate k 0 ++ l).Pairwise (· ≤ ·) := by
  rw [List.pairwise_append]
  refine ⟨List.pairwise_replicate.2 (Or.inr le_rfl), h, ?_⟩
  intro a ha b _
  rw [List.eq_of_mem_replicate ha]; omega

lemma strip_pad (k : ℕ) (l : List ℕ) (h : ∀ x ∈ l, 0 < x) : strip (List.replicate k 0 ++ l) = l := by
  induction k with
  | zero =>
    cases l with
    | nil => rfl
    | cons a t =>
      have := h a (by simp)
      have e : (a == 0) = false := by simp; omega
      simp [strip, e]
  | succ k ih => simpa [strip, List.replicate_succ] using ih

lemma pad_strip (l : List ℕ) (h : l.Pairwise (· ≤ ·)) :
    List.replicate (l.length - (strip l).length) 0 ++ strip l = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      have e : strip (0 :: t) = strip t := by simp [strip]
      have le : (strip t).length ≤ t.length := (List.dropWhile_suffix _).length_le
      rw [e, List.length_cons, Nat.succ_sub le, List.replicate_succ, List.cons_append, ih h.of_cons]
    · have e : strip (a :: t) = a :: t := by
        have e : (a == 0) = false := by simp; omega
        simp [strip, e]
      simp [e]

lemma strip_pos (l : List ℕ) (h : l.Pairwise (· ≤ ·)) : ∀ x ∈ strip l, 0 < x := by
  induction l with
  | nil => simp [strip]
  | cons a t ih =>
    rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha
      have e : strip (0 :: t) = strip t := by simp [strip]
      rw [e]; exact ih h.of_cons
    · have e : strip (a :: t) = a :: t := by
        have e : (a == 0) = false := by simp; omega
        simp [strip, e]
      rw [e]
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ha
      · have := List.rel_of_pairwise_cons h hx; omega

lemma strip_sum (l : List ℕ) (h : l.Pairwise (· ≤ ·)) : (strip l).sum = l.sum := by
  conv_rhs => rw [← pad_strip l h]
  simp

lemma zero_mem_enc (l : List ℕ) : 0 ∈ encodeRow l ↔ l.head? = some 0 := by
  cases l with
  | nil => simp [encodeRow]
  | cons a t => simp [encodeRow, List.mapIdx_cons, eq_comm]

def rows (l m : List ℕ) : List ℕ × List ℕ :=
  if l.length ≤ m.length then (List.replicate (m.length + 1 - l.length) 0 ++ l, m)
  else (l, List.replicate (l.length - 1 - m.length) 0 ++ m)

lemma toS {n} (p : Bipartition n) :
    toSymbolRows p = (encodeRow (rows p.lam p.mu).1, encodeRow (rows p.lam p.mu).2) := by
  unfold toSymbolRows rows; split <;> rfl

lemma rows_props {n} (p : Bipartition n) :
    let r := rows p.lam p.mu
    r.1.length = r.2.length + 1 ∧ r.1.Pairwise (· ≤ ·) ∧ r.2.Pairwise (· ≤ ·) ∧
    ¬ (r.1.head? = some 0 ∧ r.2.head? = some 0) ∧ strip r.1 = p.lam ∧ strip r.2 = p.mu := by
  have hl : p.lam.head? ≠ some 0 := by
    intro h; have := p.lam_pos 0 (List.mem_of_mem_head? h); omega
  have hm : p.mu.head? ≠ some 0 := by
    intro h; have := p.mu_pos 0 (List.mem_of_mem_head? h); omega
  have s0l : strip p.lam = p.lam := by simpa using strip_pad 0 p.lam p.lam_pos
  have s0m : strip p.mu = p.mu := by simpa using strip_pad 0 p.mu p.mu_pos
  intro r
  simp only [r, rows]
  split
  · refine ⟨by simp; omega, pad_sorted _ _ p.lam_sorted, p.mu_sorted, fun h => hm h.2,
      strip_pad _ _ p.lam_pos, s0m⟩
  · refine ⟨by simp; omega, p.lam_sorted, pad_sorted _ _ p.mu_sorted, fun h => hl h.1,
      s0l, strip_pad _ _ p.mu_pos⟩

lemma arith (a b n x y sa sb : ℕ) (h : a = b + 1) (e1 : 2 * x + a = 2 * sa + a * a)
    (e2 : 2 * y + b = 2 * sb + b * b) : x + y = n + b * b ↔ sa + sb = n := by
  subst h
  constructor <;> intro <;> nlinarith

def f {n} (p : Bipartition n) : DefectOneSymbol n where
  top := encodeRow (rows p.lam p.mu).1
  bot := encodeRow (rows p.lam p.mu).2
  top_sorted := enc_sorted _ (rows_props p).2.1
  bot_sorted := enc_sorted _ (rows_props p).2.2.1
  len_eq := by simpa [enc_len] using (rows_props p).1
  reduced := by simpa [zero_mem_enc] using (rows_props p).2.2.2.1
  rank_eq := by
    obtain ⟨h1, h2, h3, _, h5, h6⟩ := rows_props p
    rw [enc_len]
    refine (arith _ _ n _ _ _ _ h1 (enc_sum _) (enc_sum _)).2 ?_
    rw [← strip_sum _ h2, ← strip_sum _ h3, h5, h6]; exact p.sum_eq

lemma bij (n : ℕ) : Function.Bijective (f (n := n)) := by
  constructor
  · intro p q h
    have h1 := congrArg (fun s => strip (dec s.top)) h
    have h2 := congrArg (fun s => strip (dec s.bot)) h
    simp only [f, dec_enc] at h1 h2
    rw [(rows_props p).2.2.2.2.1, (rows_props q).2.2.2.2.1] at h1
    rw [(rows_props p).2.2.2.2.2, (rows_props q).2.2.2.2.2] at h2
    cases p; cases q; simp_all
  · intro s
    have ha := dec_sorted _ s.top_sorted
    have hb := dec_sorted _ s.bot_sorted
    have la : (dec s.top).length = s.top.length := by simp [dec]
    have lb : (dec s.bot).length = s.bot.length := by simp [dec]
    have hlen := s.len_eq
    have hsum : (strip (dec s.top)).sum + (strip (dec s.bot)).sum = n := by
      rw [strip_sum _ ha, strip_sum _ hb]
      refine (arith _ _ n s.top.sum s.bot.sum _ _ (by omega : (dec s.top).length = (dec s.bot).length + 1) ?_ ?_).1 ?_
      · have := enc_sum (dec s.top); rwa [enc_dec _ s.top_sorted] at this
      · have := enc_sum (dec s.bot); rwa [enc_dec _ s.bot_sorted] at this
      · rw [lb]; exact s.rank_eq
    refine ⟨⟨strip (dec s.top), strip (dec s.bot), ha.sublist (List.dropWhile_suffix _).sublist,
      hb.sublist (List.dropWhile_suffix _).sublist, strip_pos _ ha, strip_pos _ hb, hsum⟩, ?_⟩
    have key : rows (strip (dec s.top)) (strip (dec s.bot)) = (dec s.top, dec s.bot) := by
      have pa := pad_strip _ ha
      have pb := pad_strip _ hb
      have lea : (strip (dec s.top)).length ≤ (dec s.top).length := (List.dropWhile_suffix _).length_le
      have leb : (strip (dec s.bot)).length ≤ (dec s.bot).length := (List.dropWhile_suffix _).length_le
      have red : ¬ ((dec s.top).head? = some 0 ∧ (dec s.bot).head? = some 0) := by
        rw [← zero_mem_enc, ← zero_mem_enc, enc_dec _ s.top_sorted, enc_dec _ s.bot_sorted]
        exact s.reduced
      have full : ∀ l : List ℕ, l.Pairwise (· ≤ ·) → l.head? ≠ some 0 → strip l = l := by
        intro l _ h
        cases l with
        | nil => rfl
        | cons a t =>
          have e : (a == 0) = false := by simpa using h
          simp [strip, e]
      unfold rows
      split
      · rename_i hc
        have e : strip (dec s.bot) = dec s.bot := by
          by_cases h : (dec s.bot).head? = some 0
          · have := full _ ha (fun h' => red ⟨h', h⟩)
            rw [this] at hc; omega
          · exact full _ hb h
        rw [e]
        have : (dec s.bot).length + 1 = (dec s.top).length := by omega
        rw [this, pa]
      · rename_i hc
        have e : strip (dec s.top) = dec s.top := by
          by_cases h : (dec s.top).head? = some 0
          · have := full _ hb (fun h' => red ⟨h, h'⟩)
            rw [this] at hc
            have lt : (strip (dec s.top)).length < (dec s.top).length := by
              revert h
              generalize dec s.top = l
              intro h
              cases l with
              | nil => simp at h
              | cons a t =>
                have ha0 : a = 0 := by simpa using h
                subst ha0
                have e : strip (0 :: t) = strip t := by simp [strip]
                have le : (strip t).length ≤ t.length := (List.dropWhile_suffix _).length_le
                rw [e, List.length_cons]; omega
            omega
          · exact full _ ha h
        rw [e]
        have : (dec s.top).length - 1 = (dec s.bot).length := by omega
        rw [this, pb]
    have t : (f (n := n) ⟨strip (dec s.top), strip (dec s.bot), ha.sublist (List.dropWhile_suffix _).sublist,
      hb.sublist (List.dropWhile_suffix _).sublist, strip_pos _ ha, strip_pos _ hb, hsum⟩).top = s.top := by
      simp only [f, key, enc_dec _ s.top_sorted]
    have b : (f (n := n) ⟨strip (dec s.top), strip (dec s.bot), ha.sublist (List.dropWhile_suffix _).sublist,
      hb.sublist (List.dropWhile_suffix _).sublist, strip_pos _ ha, strip_pos _ hb, hsum⟩).bot = s.bot := by
      simp only [f, key, enc_dec _ s.bot_sorted]
    revert t b
    generalize f (n := n) _ = u
    intro t b
    cases u; cases s; simp_all

def L : List (List ℕ × List ℕ) :=
  [([3],[]), ([1,2],[]), ([1,1,1],[]), ([2],[1]), ([1,1],[1]), ([1],[2]), ([1],[1,1]), ([],[3]), ([],[1,2]), ([],[1,1,1])]

lemma parts : ∀ l : List ℕ, l.Pairwise (· ≤ ·) → (∀ x ∈ l, 0 < x) → l.sum ≤ 3 →
    l ∈ [[], [1], [2], [3], [1,1], [1,2], [1,1,1]] := by
  intro l hs hp h
  match l, hs, hp, h with
  | [], _, _, _ => simp
  | [a], _, hp, h =>
    have := hp a (by simp)
    simp at h
    interval_cases a <;> simp
  | [a, b], hs, hp, h =>
    have := hp a (by simp)
    have := hp b (by simp)
    have : a ≤ b := by simpa using hs
    simp at h
    have : a = 1 := by omega
    have : b = 1 ∨ b = 2 := by omega
    rcases this with rfl | rfl <;> subst a <;> simp
  | [a, b, c], _, hp, h =>
    have := hp a (by simp)
    have := hp b (by simp)
    have := hp c (by simp)
    simp at h
    have : a = 1 := by omega
    have : b = 1 := by omega
    have : c = 1 := by omega
    subst_vars; simp
  | a :: b :: c :: d :: t, _, hp, h =>
    have := hp a (by simp)
    have := hp b (by simp)
    have := hp c (by simp)
    have := hp d (by simp)
    simp at h; omega

lemma e3 : Nonempty (Bipartition 3 ≃ Fin 10) := by
  have nd : L.Nodup := by decide
  have mem : ∀ p : Bipartition 3, (p.lam, p.mu) ∈ L := by
    intro p
    have h := p.sum_eq
    have a := parts p.lam p.lam_sorted p.lam_pos (by omega)
    have b := parts p.mu p.mu_sorted p.mu_pos (by omega)
    have key : ∀ x ∈ [[], [1], [2], [3], [1,1], [1,2], [1,1,1]], ∀ y ∈ [[], [1], [2], [3], [1,1], [1,2], [1,1,1]],
        List.sum x + List.sum y = 3 → (x, y) ∈ L := by decide
    exact key _ a _ b h
  have good : ∀ x ∈ L, x.1.Pairwise (· ≤ ·) ∧ x.2.Pairwise (· ≤ ·) ∧ (∀ a ∈ x.1, 0 < a) ∧
      (∀ a ∈ x.2, 0 < a) ∧ x.1.sum + x.2.sum = 3 := by decide
  let g : Fin 10 → Bipartition 3 := fun i =>
    have h := good (L[i.val]'(i.isLt)) (List.getElem_mem _)
    ⟨_, _, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  refine ⟨(Equiv.ofBijective g ⟨?_, ?_⟩).symm⟩
  · intro i j hij
    have : L[i.val]'(i.isLt) = L[j.val]'(j.isLt) :=
      Prod.ext (congrArg Bipartition.lam hij) (congrArg Bipartition.mu hij)
    exact Fin.ext ((List.Nodup.getElem_inj_iff nd).1 this)
  · intro p
    obtain ⟨i, hi, h⟩ := List.getElem_of_mem (mem p)
    refine ⟨⟨i, hi⟩, ?_⟩
    have h1 : (g ⟨i, hi⟩).lam = p.lam := congrArg Prod.fst h
    have h2 : (g ⟨i, hi⟩).mu = p.mu := congrArg Prod.snd h
    revert h1 h2
    generalize g ⟨i, hi⟩ = q
    intro h1 h2
    cases p; cases q; simp_all

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_08532.main := by
  refine ⟨fun n => ⟨OMA_H_S.f, fun p => (OMA_H_S.toS p).symm, OMA_H_S.bij n⟩, ?_, ?_⟩
  · obtain ⟨e⟩ := OMA_H_S.e3
    exact ⟨e, trivial⟩
  · obtain ⟨e⟩ := OMA_H_S.e3
    exact ⟨(Equiv.ofBijective _ (OMA_H_S.bij 3)).symm.trans e, trivial⟩
