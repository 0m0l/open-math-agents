import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1_H1_R1

/-!
# Proof of `ComplexityTheory.P_ne_NP.R2.H3.R4.H1.R1.H1.R1.H1.R1.H2`

Encodes `g :: qs` (where `0 < k`, `g < 2 ^ k`, `qs.prod < 2 ^ k`, and `∀ q ∈ qs, 2 ≤ q`) as a
bitstring `w : List Bool` of length `k ≤ w.length ≤ 12 * k` whose 2-bit chunks split on
`[false, false]` decode back to `g :: qs`.

Each bit `b` is encoded as the 2-bit chunk `[true, b]` (never equal to `[false, false]`, with
`getLastD false = b`). We pad `g` to `k` bits (giving `2 * k ≥ k` bits) and encode each `q ∈ qs`
in minimal little-endian binary (length `L(q) ≥ 2` with `2 ^ (L(q) - 1) ≤ q`), separated by
`[false, false]`. Since `∏ 2 ^ (L(q) - 1) ≤ qs.prod < 2 ^ k`, we have `∑ (L(q) - 1) < k`,
and `L(q) + 1 ≤ 3 * (L(q) - 1)` for `L(q) ≥ 2` yields `w.length ≤ 8 * k ≤ 12 * k`.
-/

namespace FieldPacking

private def val (l : List Bool) : ℕ :=
  l.foldr (fun b (v : ℕ) => b.toNat + 2 * v) 0

private def bitsOfLen : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, m => decide (m % 2 = 1) :: bitsOfLen n (m / 2)

private lemma length_bitsOfLen (n m : ℕ) : (bitsOfLen n m).length = n := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => simp [bitsOfLen, ih]

private lemma val_bitsOfLen (n m : ℕ) (hm : m < 2 ^ n) : val (bitsOfLen n m) = m := by
  induction n generalizing m with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hm
    subst hm
    rfl
  | succ n ih =>
    have hm2 : m / 2 < 2 ^ n := by
      rw [pow_succ'] at hm
      omega
    simp only [bitsOfLen, val, List.foldr_cons]
    have hih : (bitsOfLen n (m / 2)).foldr (fun b (v : ℕ) => b.toNat + 2 * v) 0 = m / 2 :=
      ih (m / 2) hm2
    rw [hih]
    by_cases h : m % 2 = 1
    · simp only [h, decide_true, Bool.toNat_true]; omega
    · simp only [h, decide_false, Bool.toNat_false]; omega

private def bitsOf : ℕ → List Bool
  | 0 => []
  | n + 1 => decide ((n + 1) % 2 = 1) :: bitsOf ((n + 1) / 2)

private lemma val_bitsOf (m : ℕ) : val (bitsOf m) = m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero => simp [bitsOf, val]
    | succ m =>
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      simp only [bitsOf, val, List.foldr_cons]
      have hih : (bitsOf ((m + 1) / 2)).foldr (fun b (v : ℕ) => b.toNat + 2 * v) 0 = (m + 1) / 2 :=
        ih ((m + 1) / 2) hlt
      rw [hih]
      by_cases h : (m + 1) % 2 = 1
      · simp only [h, decide_true, Bool.toNat_true]; omega
      · simp only [h, decide_false, Bool.toNat_false]; omega

private lemma bitsOf_pos_spec (m : ℕ) (hm : 1 ≤ m) :
    1 ≤ (bitsOf m).length ∧ 2 ^ ((bitsOf m).length - 1) ≤ m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    cases m with
    | zero => omega
    | succ m =>
      by_cases h1 : m = 0
      · subst h1
        simp [bitsOf]
      · have hdiv_pos : 1 ≤ (m + 1) / 2 := by omega
        have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
        obtain ⟨hlen, hpow⟩ := ih ((m + 1) / 2) hlt hdiv_pos
        have hlen_eq : (bitsOf (m + 1)).length = (bitsOf ((m + 1) / 2)).length + 1 := by
          simp [bitsOf]
        refine ⟨by omega, ?_⟩
        have hsub : (bitsOf (m + 1)).length - 1 = ((bitsOf ((m + 1) / 2)).length - 1) + 1 := by
          omega
        rw [hsub, pow_succ']
        omega

private lemma bitsOf_two_le (q : ℕ) (hq : 2 ≤ q) :
    2 ≤ (bitsOf q).length ∧ 2 ^ ((bitsOf q).length - 1) ≤ q := by
  obtain ⟨_, hpow⟩ := bitsOf_pos_spec q (by omega)
  cases q with
  | zero => omega
  | succ q =>
    have hdiv_pos : 1 ≤ (q + 1) / 2 := by omega
    obtain ⟨hlen_div, _⟩ := bitsOf_pos_spec ((q + 1) / 2) hdiv_pos
    have hlen_eq : (bitsOf (q + 1)).length = (bitsOf ((q + 1) / 2)).length + 1 := by
      simp [bitsOf]
    exact ⟨by omega, hpow⟩

private lemma pow_sum_le_prod (qs : List ℕ) (hqs : ∀ q ∈ qs, 2 ≤ q) :
    2 ^ (qs.map (fun q => (bitsOf q).length - 1)).sum ≤ qs.prod := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hq := (bitsOf_two_le q (hqs q (List.mem_cons_self))).2
    have htail := ih (fun r hr => hqs r (List.mem_cons_of_mem q hr))
    simp only [List.map_cons, List.sum_cons, List.prod_cons, pow_add]
    exact Nat.mul_le_mul hq htail

private lemma sum_add_one_le_three_mul (qs : List ℕ) (hqs : ∀ q ∈ qs, 2 ≤ q) :
    (qs.map (fun q => (bitsOf q).length + 1)).sum ≤
      3 * (qs.map (fun q => (bitsOf q).length - 1)).sum := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hq := (bitsOf_two_le q (hqs q (List.mem_cons_self))).1
    have htail := ih (fun r hr => hqs r (List.mem_cons_of_mem q hr))
    simp only [List.map_cons, List.sum_cons]
    omega

/- ### Chunking and splitting lemmas -/

private lemma toChunks_go_two (cs : List (List Bool)) (hcs : ∀ c ∈ cs, c.length = 2)
    (a b : Bool) (acc₂ : Array (List Bool)) :
    List.toChunks.go 2 cs.flatten #[a, b] acc₂ = acc₂.toList ++ [a, b] :: cs := by
  induction cs generalizing a b acc₂ with
  | nil =>
    simp [List.toChunks.go]
  | cons c cs ih =>
    have hc : c.length = 2 := hcs c List.mem_cons_self
    rcases c with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hc
    simp only [List.flatten_cons, List.cons_append, List.nil_append]
    rw [List.toChunks.go]
    have hsz2 : (#[a, b] : Array Bool).size = 2 := rfl
    simp only [hsz2, beq_self_eq_true, ↓reduceIte]
    rw [List.toChunks.go]
    have hsz1 : (((Array.mkEmpty 2).push x) : Array Bool).size = 1 := by simp
    simp only [hsz1, show (1 == 2) = false by rfl, Bool.false_eq_true, ↓reduceIte]
    have hpush : (((Array.mkEmpty 2).push x).push y) = #[x, y] := by
      apply Array.ext'
      simp
    rw [hpush, ih (fun d hd => hcs d (List.mem_cons_of_mem _ hd)) x y (acc₂.push [a, b])]
    simp [Array.toList_push, List.append_assoc]

private lemma toChunks_two_flatten (cs : List (List Bool)) (hcs : ∀ c ∈ cs, c.length = 2) :
    cs.flatten.toChunks 2 = cs := by
  cases cs with
  | nil => rfl
  | cons c cs =>
    have hc : c.length = 2 := hcs c List.mem_cons_self
    rcases c with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hc
    simp only [List.flatten_cons, List.cons_append, List.nil_append, List.toChunks]
    rw [List.toChunks.go]
    have hsz1 : (#[a] : Array Bool).size = 1 := rfl
    simp only [hsz1, show (1 == 2) = false by rfl, Bool.false_eq_true, ↓reduceIte]
    have hpush : (#[a] : Array Bool).push b = #[a, b] := rfl
    rw [hpush, toChunks_go_two cs (fun d hd => hcs d (List.mem_cons_of_mem _ hd)) a b #[]]
    simp

private lemma splitOnPPrepend_no_sep {α : Type*} (p : α → Bool)
    (blk acc : List α) (hblk : ∀ x ∈ blk, p x = false) :
    List.splitOnPPrepend p blk acc = [acc.reverse ++ blk] := by
  induction blk generalizing acc with
  | nil => simp [List.splitOnPPrepend]
  | cons x xs ih =>
    have hx : p x = false := hblk x List.mem_cons_self
    simp only [List.splitOnPPrepend, hx, Bool.false_eq_true, ↓reduceIte]
    rw [ih (x :: acc) (fun y hy => hblk y (List.mem_cons_of_mem x hy))]
    simp [List.append_assoc]

private lemma splitOnPPrepend_append_sep {α : Type*} (p : α → Bool)
    (blk rest acc : List α) (sep : α)
    (hblk : ∀ x ∈ blk, p x = false) (hsep : p sep = true) :
    List.splitOnPPrepend p (blk ++ sep :: rest) acc =
      (acc.reverse ++ blk) :: List.splitOnPPrepend p rest [] := by
  induction blk generalizing acc with
  | nil =>
    simp [List.splitOnPPrepend, hsep]
  | cons x xs ih =>
    have hx : p x = false := hblk x List.mem_cons_self
    simp only [List.cons_append, List.splitOnPPrepend, hx, Bool.false_eq_true, ↓reduceIte]
    rw [ih (x :: acc) (fun y hy => hblk y (List.mem_cons_of_mem x hy))]
    simp [List.append_assoc]

private def joinSep {α : Type*} (sep : α) : List (List α) → List α
  | [] => []
  | [b] => b
  | b :: bs => b ++ sep :: joinSep sep bs

private lemma splitOnP_joinSep {α : Type*} (p : α → Bool) (sep : α)
    (hsep : p sep = true) (b : List α) (bs : List (List α))
    (hb : ∀ x ∈ b, p x = false) (hbs : ∀ blk ∈ bs, ∀ x ∈ blk, p x = false) :
    List.splitOnP p (joinSep sep (b :: bs)) = b :: bs := by
  induction bs generalizing b with
  | nil =>
    simp only [joinSep, List.splitOnP]
    rw [splitOnPPrepend_no_sep p b [] hb]
    simp
  | cons b₂ rest ih =>
    simp only [joinSep, List.splitOnP]
    rw [splitOnPPrepend_append_sep p b (joinSep sep (b₂ :: rest)) [] sep hb hsep]
    simp only [List.reverse_nil, List.nil_append]
    congr 1
    exact ih b₂ (hbs b₂ List.mem_cons_self) (fun blk hblk => hbs blk (List.mem_cons_of_mem _ hblk))

private def encodeBlock (bs : List Bool) : List (List Bool) :=
  bs.map (fun b => [true, b])

private lemma length_encodeBlock (bs : List Bool) : (encodeBlock bs).length = bs.length :=
  List.length_map _

private lemma encodeBlock_mem_len (bs : List Bool) :
    ∀ c ∈ encodeBlock bs, c.length = 2 := by
  intro c hc
  simp only [encodeBlock, List.mem_map] at hc
  rcases hc with ⟨b, _, rfl⟩
  rfl

private lemma encodeBlock_no_sep (bs : List Bool) :
    ∀ c ∈ encodeBlock bs, (c == [false, false]) = false := by
  intro c hc
  simp only [encodeBlock, List.mem_map] at hc
  rcases hc with ⟨b, _, rfl⟩
  cases b <;> decide

private lemma decode_encodeBlock (bs : List Bool) :
    (encodeBlock bs).map (fun p => p.getLastD false) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [encodeBlock, List.map_cons]
    exact congrArg (b :: ·) ih

private lemma length_joinSep (sep : List Bool) (b : List (List Bool)) (bs : List (List (List Bool))) :
    (joinSep sep (b :: bs)).length = b.length + (bs.map (fun blk => blk.length + 1)).sum := by
  induction bs generalizing b with
  | nil => simp [joinSep]
  | cons b₂ rest ih =>
    simp only [joinSep, List.length_append, List.length_cons, List.map_cons, List.sum_cons]
    rw [ih b₂]
    omega

private lemma mem_joinSep_len (sep : List Bool) (hsep : sep.length = 2)
    (b : List (List Bool)) (bs : List (List (List Bool)))
    (hb : ∀ c ∈ b, c.length = 2) (hbs : ∀ blk ∈ bs, ∀ c ∈ blk, c.length = 2) :
    ∀ c ∈ joinSep sep (b :: bs), c.length = 2 := by
  induction bs generalizing b with
  | nil => simpa [joinSep] using hb
  | cons b₂ rest ih =>
    intro c hc
    simp only [joinSep, List.mem_append, List.mem_cons] at hc
    rcases hc with hcb | rfl | hcrest
    · exact hb c hcb
    · exact hsep
    · exact ih b₂ (hbs b₂ List.mem_cons_self) (fun blk hblk => hbs blk (List.mem_cons_of_mem _ hblk)) c hcrest

private lemma length_flatten_two (cs : List (List Bool)) (hcs : ∀ c ∈ cs, c.length = 2) :
    cs.flatten.length = 2 * cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      hcs c List.mem_cons_self, ih (fun d hd => hcs d (List.mem_cons_of_mem _ hd))]
    omega

end FieldPacking

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R4_H1_R1_H1_R1_H1_R1.H2 := by
  intro k g qs hk hg hprod hqs
  let b0 := FieldPacking.encodeBlock (FieldPacking.bitsOfLen k g)
  let bs := qs.map (fun q => FieldPacking.encodeBlock (FieldPacking.bitsOf q))
  let chunks := FieldPacking.joinSep [false, false] (b0 :: bs)
  let w := chunks.flatten
  have hchunks_len2 : ∀ c ∈ chunks, c.length = 2 := by
    apply FieldPacking.mem_joinSep_len [false, false] rfl b0 bs
    · exact FieldPacking.encodeBlock_mem_len _
    · intro blk hblk
      simp only [bs, List.mem_map] at hblk
      rcases hblk with ⟨q, _, rfl⟩
      exact FieldPacking.encodeBlock_mem_len _
  have hw_len : w.length = 2 * chunks.length := FieldPacking.length_flatten_two chunks hchunks_len2
  have hchunks_cnt :
      chunks.length = k + (qs.map (fun q => (FieldPacking.bitsOf q).length + 1)).sum := by
    have h1 := FieldPacking.length_joinSep [false, false] b0 bs
    have hb0 : b0.length = k := by
      simp [b0, FieldPacking.length_encodeBlock, FieldPacking.length_bitsOfLen]
    have hbs :
        bs.map (fun blk => blk.length + 1) =
          qs.map (fun q => (FieldPacking.bitsOf q).length + 1) := by
      simp [bs, List.map_map, Function.comp_def, FieldPacking.length_encodeBlock]
    rw [hb0, hbs] at h1
    exact h1
  have hsum_lt : (qs.map (fun q => (FieldPacking.bitsOf q).length - 1)).sum < k := by
    have hpow := FieldPacking.pow_sum_le_prod qs hqs
    have hlt : 2 ^ (qs.map (fun q => (FieldPacking.bitsOf q).length - 1)).sum < 2 ^ k :=
      lt_of_le_of_lt hpow hprod
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  have hsum_add := FieldPacking.sum_add_one_le_three_mul qs hqs
  refine ⟨w, by omega, by omega, ?_⟩
  have htoChunks : w.toChunks 2 = chunks := FieldPacking.toChunks_two_flatten chunks hchunks_len2
  have hsplit : chunks.splitOn [false, false] = b0 :: bs := by
    change List.splitOnP (· == [false, false]) chunks = b0 :: bs
    apply FieldPacking.splitOnP_joinSep (· == [false, false]) [false, false] (by decide) b0 bs
    · exact FieldPacking.encodeBlock_no_sep _
    · intro blk hblk
      simp only [bs, List.mem_map] at hblk
      rcases hblk with ⟨q, _, rfl⟩
      exact FieldPacking.encodeBlock_no_sep _
  change ((w.toChunks 2).splitOn [false, false]).map
      (fun l => FieldPacking.val (l.map (fun p => p.getLastD false))) = g :: qs
  rw [htoChunks, hsplit, List.map_cons]
  congr 1
  · simp only [b0, FieldPacking.decode_encodeBlock]
    exact FieldPacking.val_bitsOfLen k g hg
  · simp only [bs, List.map_map]
    have hcongr :
        (qs.map ((fun l => FieldPacking.val (l.map (fun p => p.getLastD false))) ∘
          (fun q => FieldPacking.encodeBlock (FieldPacking.bitsOf q)))) = qs.map id := by
      apply List.map_congr_left
      intro q _
      simp only [Function.comp_apply, id_eq, FieldPacking.decode_encodeBlock]
      exact FieldPacking.val_bitsOf q
    rw [hcongr, List.map_id]
