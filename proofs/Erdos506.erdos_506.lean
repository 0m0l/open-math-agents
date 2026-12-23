import FormalConjectures.ErdosProblems.«506»

/-!
# Minimum number of determined circles

The large branch uses the Elliott bound corrected by Purdy and Smith,
formalized in the merged large-n variant. For the bounded
branch we use the merged small-n algebraic sampling argument (PR #267995). Its search
is finite but impractically large. Original credits are retained below.
-/

section
open Finset Classical
namespace E

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L6 (via LTS Wiki)
theorem f1 {x y : ℝ ×ₗ ℝ} (h : x ≤ y) : x.1 ≤ y.1 :=
  (Prod.Lex.le_iff.1 h).elim le_of_lt fun h => h.1.le

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L9 (via LTS Wiki)
noncomputable def cc (p q : ℝ ×ₗ ℝ) : ℝ ×ₗ ℝ :=
  ((p.2 - q.2) / (p.1 - q.1), p.2 - (p.2 - q.2) / (p.1 - q.1) * p.1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L12 (via LTS Wiki)
theorem cm {p q : ℝ ×ₗ ℝ} (h : p.1 ≠ q.1) : (cc p q).1 * (p.1 - q.1) = p.2 - q.2 :=
  div_mul_cancel₀ _ (sub_ne_zero.2 h)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L15 (via LTS Wiki)
theorem ce {p q θ : ℝ ×ₗ ℝ} (h : p.1 ≠ q.1) :
    cc p q = θ ↔ p.2 - θ.1 * p.1 = θ.2 ∧ q.2 - θ.1 * q.1 = θ.2 := by
  have := cm h
  constructor
  · rintro rfl
    exact ⟨rfl, by change _ = p.2 - (cc p q).1 * p.1; linarith⟩
  · rintro ⟨h1, h2⟩
    have e : (cc p q).1 = θ.1 := mul_right_cancel₀ (sub_ne_zero.2 h) (by linarith)
    exact Prod.ext e (by change p.2 - (cc p q).1 * p.1 = _; rw [e, h1])

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L25 (via LTS Wiki)
noncomputable def dc : List (ℝ ×ₗ ℝ) → ℕ
  | x :: y :: l => (if x.1 < y.1 then 1 else 0) + dc (y :: l)
  | _ => 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L29 (via LTS Wiki)
theorem da (l₁ l₂ : List (ℝ ×ₗ ℝ)) :
    dc l₁ + dc l₂ ≤ dc (l₁ ++ l₂) ∧ dc (l₁ ++ l₂) ≤ dc l₁ + dc l₂ + 1 := by
  induction l₁ with
  | nil => simp [dc]
  | cons x l ih =>
    cases l with
    | nil => cases l₂ <;> simp [dc]; split_ifs <;> omega
    | cons y l => simp only [List.cons_append, dc] at ih ⊢; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L38 (via LTS Wiki)
theorem db (l : List (ℝ ×ₗ ℝ)) : dc l ≤ l.length - 1 ∧
    (l.Pairwise (fun a b => a.1 < b.1) → l.length ≤ dc l + 1) ∧
    (l.Pairwise (fun a b => b.1 < a.1) → dc l = 0) := by
  induction l with
  | nil => simp [dc]
  | cons x l ih =>
    cases l with
    | nil => simp [dc]
    | cons y l =>
      simp only [dc, List.pairwise_cons, List.length_cons] at ih ⊢
      refine ⟨by split_ifs <;> omega, fun h => ?_, fun h => ?_⟩
      · rw [if_pos (h.1 y (by simp))]
        have := ih.2.1 h.2
        omega
      · rw [if_neg (not_lt.2 (h.1 y (by simp)).le), ih.2.2 h.2]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L54 (via LTS Wiki)
theorem spl {α} (p : α → Prop) [DecidablePred p] : ∀ l : List α,
    l.Pairwise (fun a b => p b → p a) → l = l.filter p ++ l.filter (¬ p ·)
  | [], _ => rfl
  | x :: l, h => by
    rw [List.pairwise_cons] at h
    by_cases hx : p x
    · simpa [hx] using spl p l h.2
    · have : ∀ b ∈ l, ¬ p b := fun b hb hpb => hx (h.1 b hb hpb)
      rw [List.filter_cons_of_neg (by simpa using hx), List.filter_cons_of_pos (by simpa using hx),
        List.filter_eq_nil_iff.2 fun a ha => by simpa using this a ha,
        List.filter_eq_self.2 fun a ha => by simpa using this a ha]
      rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L67 (via LTS Wiki)
def RR (θ p q : ℝ ×ₗ ℝ) : Prop := q.1 < p.1 ∧ cc q p ≤ θ ∨ p.1 < q.1 ∧ θ < cc p q

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L69 (via LTS Wiki)
theorem step {θ θ' : ℝ ×ₗ ℝ} {l : List (ℝ ×ₗ ℝ)} (hθ : θ < θ')
    (hE : ∀ p ∈ l, ∀ q ∈ l, p.1 < q.1 → cc p q ≤ θ ∨ θ' ≤ cc p q)
    (hl : l.Pairwise (RR θ)) :
    ∃ l' : List (ℝ ×ₗ ℝ), l'.Perm l ∧ l'.Pairwise (RR θ') ∧
      ∀ T : Finset (ℝ ×ₗ ℝ), (∀ p ∈ T, p ∈ l ∧ p.2 - θ'.1 * p.1 = θ'.2) →
        dc l' + T.card ≤ dc l + 3 := by
  classical
  have h1 : l.Pairwise fun p q => RR θ p q ∧ p.2 - θ'.1 * p.1 ≤ q.2 - θ'.1 * q.1 := by
    refine hl.imp_of_mem fun {p q} hp hq h => ⟨h, ?_⟩
    rcases h with ⟨hx, hc⟩ | ⟨hx, hc⟩
    · have := f1 (hc.trans hθ.le)
      nlinarith [cm hx.ne, mul_nonneg (sub_nonneg.2 this) (sub_pos.2 hx).le]
    · rcases hE p hp q hq hx with h | h
      · exact absurd hc (not_lt.2 h)
      · have := f1 h
        nlinarith [cm hx.ne, mul_nonneg (sub_nonneg.2 this) (sub_pos.2 hx).le]
  have tr : ∀ p ∈ l, ∀ q ∈ l, RR θ p q →
      ¬(p.2 - θ'.1 * p.1 = θ'.2 ∧ q.2 - θ'.1 * q.1 = θ'.2) → RR θ' p q := by
    rintro p hp q hq (⟨hx, hc⟩ | ⟨hx, hc⟩) hn
    · exact Or.inl ⟨hx, hc.trans hθ.le⟩
    · rcases hE p hp q hq hx with h | h
      · exact absurd hc (not_lt.2 h)
      · exact Or.inr ⟨hx, lt_of_le_of_ne h fun e => hn ((ce hx.ne).1 e.symm)⟩
  have e1 := spl (fun p : ℝ ×ₗ ℝ => p.2 - θ'.1 * p.1 < θ'.2) l
    (h1.imp fun h hq => h.2.trans_lt hq)
  have e2 := spl (fun p : ℝ ×ₗ ℝ => p.2 - θ'.1 * p.1 ≤ θ'.2) _
    ((h1.filter (fun p : ℝ ×ₗ ℝ => ¬ p.2 - θ'.1 * p.1 < θ'.2)).imp fun h hq => h.2.trans hq)
  obtain ⟨A, hA⟩ : ∃ A, A = l.filter fun p : ℝ ×ₗ ℝ => p.2 - θ'.1 * p.1 < θ'.2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = l.filter fun p : ℝ ×ₗ ℝ => ¬ p.2 - θ'.1 * p.1 < θ'.2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = M.filter fun p : ℝ ×ₗ ℝ => p.2 - θ'.1 * p.1 ≤ θ'.2 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = M.filter fun p : ℝ ×ₗ ℝ => ¬ p.2 - θ'.1 * p.1 ≤ θ'.2 := ⟨_, rfl⟩
  rw [← hA, ← hM] at e1
  rw [← hM, ← hB, ← hC] at e2
  have mA : ∀ p ∈ A, p.2 - θ'.1 * p.1 < θ'.2 := fun p hp => by
    rw [hA] at hp; have := (List.mem_filter.1 hp).2; exact of_decide_eq_true this
  have mM : ∀ p ∈ M, θ'.2 ≤ p.2 - θ'.1 * p.1 := fun p hp => by
    rw [hM] at hp; have := (List.mem_filter.1 hp).2; exact not_lt.1 (of_decide_eq_true this)
  have mB : ∀ p ∈ B, p.2 - θ'.1 * p.1 = θ'.2 := fun p hp => by
    rw [hB] at hp; have := List.mem_filter.1 hp
    exact le_antisymm (of_decide_eq_true this.2) (mM p this.1)
  have mC : ∀ p ∈ C, θ'.2 < p.2 - θ'.1 * p.1 := fun p hp => by
    rw [hC] at hp; have := (List.mem_filter.1 hp).2; exact not_le.1 (of_decide_eq_true this)
  clear hA hM hB hC
  subst e2
  subst e1
  simp only [List.pairwise_append, List.mem_append] at h1
  obtain ⟨hAA, ⟨hBB, hCC, hBC⟩, hAM⟩ := h1
  have ml : ∀ {p}, (p ∈ A ∨ p ∈ B ∨ p ∈ C) → p ∈ A ++ (B ++ C) := fun h => by simpa using h
  have hB2 : B.Pairwise fun p q => p.1 < q.1 ∧ cc p q = θ' := by
    refine hBB.imp_of_mem fun {p q} hp hq h => ?_
    rcases h.1 with ⟨hx, hc⟩ | ⟨hx, hc⟩
    · exact absurd (((ce hx.ne).2 ⟨mB q hq, mB p hp⟩) ▸ hc) (not_le.2 hθ)
    · exact ⟨hx, (ce hx.ne).2 ⟨mB p hp, mB q hq⟩⟩
  refine ⟨A ++ (B.reverse ++ C), (List.reverse_perm B).append_right C |>.append_left A, ?_, fun T hT => ?_⟩
  · simp only [List.pairwise_append, List.mem_append, List.pairwise_reverse, List.mem_reverse]
    refine ⟨hAA.imp_of_mem fun {p q} hp hq h => tr p (ml (.inl hp)) q (ml (.inl hq)) h.1
        fun h' => (mA p hp).ne h'.1,
      ⟨hB2.imp fun {p q} h => Or.inl ⟨h.1, h.2.le⟩,
        hCC.imp_of_mem fun {p q} hp hq h => tr p (ml (.inr (.inr hp))) q (ml (.inr (.inr hq))) h.1
          fun h' => (mC p hp).ne' h'.1,
        fun p hp q hq => tr p (ml (.inr (.inl hp))) q (ml (.inr (.inr hq))) (hBC p hp q hq).1
          fun h' => (mC q hq).ne' h'.2⟩,
      fun p hp q hq => tr p (ml (.inl hp)) q (ml (.inr hq)) (hAM p hp q hq).1
        fun h' => (mA p hp).ne h'.1⟩
  · have hTB : T ⊆ B.toFinset := fun p hp => by
      obtain ⟨h, h'⟩ := hT p hp
      rcases List.mem_append.1 h with h | h
      · exact absurd h' (mA p h).ne
      · rcases List.mem_append.1 h with h | h
        · simpa using h
        · exact absurd h' (mC p h).ne'
    have := (card_le_card hTB).trans (List.toFinset_card_le B)
    have a1 := da A (B.reverse ++ C)
    have a2 := da B.reverse C
    have a3 := da A (B ++ C)
    have a4 := da B C
    have a5 := (db B).2.1 (hB2.imp fun h => h.1)
    have a6 := (db B.reverse).2.2 (List.pairwise_reverse.2 (hB2.imp fun h => h.1))
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L149 (via LTS Wiki)
theorem swa (S E : Finset (ℝ ×ₗ ℝ))
    (hE : ∀ p ∈ S, ∀ q ∈ S, p.1 < q.1 → cc p q ∈ E) :
    ∀ (es : List (ℝ ×ₗ ℝ)) (θ : ℝ ×ₗ ℝ) (l : List (ℝ ×ₗ ℝ)), (θ :: es).Pairwise (· < ·) →
      (∀ e ∈ E, e ≤ θ ∨ e ∈ es) → (∀ p, p ∈ l ↔ p ∈ S) → l.Pairwise (RR θ) →
      (es.map fun e => (S.filter fun p => p.2 - e.1 * p.1 = e.2).card).sum ≤ dc l + 3 * es.length
  | [], θ, l, _, _, _, _ => by simp
  | e :: es, θ, l, h1, h2, h3, h4 => by
    rw [List.pairwise_cons] at h1
    obtain ⟨l', hp, hR, hd⟩ := step (h1.1 e (by simp)) (fun p hp q hq hx => by
      rcases h2 _ (hE p ((h3 p).1 hp) q ((h3 q).1 hq) hx) with h | h
      · exact Or.inl h
      · rcases List.mem_cons.1 h with h | h
        · exact Or.inr h.ge
        · exact Or.inr ((List.pairwise_cons.1 h1.2).1 _ h).le) h4
    have := swa S E hE es e l' h1.2 (fun x hx => by
      rcases h2 x hx with h | h
      · exact Or.inl (h.trans (h1.1 e (by simp)).le)
      · rcases List.mem_cons.1 h with rfl | h
        exacts [Or.inl le_rfl, Or.inr h]) (fun p => hp.mem_iff.trans (h3 p)) hR
    have := hd (S.filter fun p => p.2 - e.1 * p.1 = e.2) (by simp [h3])
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L172 (via LTS Wiki)
theorem sw (S E : Finset (ℝ ×ₗ ℝ)) (hx : ∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → p = q)
    (hE : ∀ p ∈ S, ∀ q ∈ S, p.1 < q.1 → cc p q ∈ E) :
    ∑ e ∈ E, (S.filter fun p => p.2 - e.1 * p.1 = e.2).card ≤ S.card - 1 + 3 * E.card := by
  obtain ⟨a, ha⟩ := E.finite_toSet.bddBelow
  obtain ⟨θ, h0⟩ := exists_lt a
  have := swa S E hE E.sort θ S.sort
    (List.pairwise_cons.2 ⟨fun e he => h0.trans_le (ha ((mem_sort _).1 he)), E.sortedLT_sort.pairwise⟩)
    (fun e he => Or.inr ((mem_sort _).2 he)) (fun p => mem_sort _)
    (S.sortedLT_sort.pairwise.imp_of_mem fun {p q} hp hq (h : p < q) => by
      have hp := (mem_sort _).1 hp
      have hq := (mem_sort _).1 hq
      have h' : p.1 < q.1 := lt_of_le_of_ne (f1 h.le) fun e => h.ne (hx p hp q hq e)
      exact Or.inr ⟨h', h0.trans_le (ha (hE p hp q hq h'))⟩)
  rw [((E.sort_perm_toList _).map _).sum_eq, sum_map_toList, length_sort] at this
  have := (db S.sort).1
  rw [length_sort] at this
  omega


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L191 (via LTS Wiki)
theorem c2 (p q : ℝ ×ₗ ℝ) : (cc p q).2 = p.2 - (cc p q).1 * p.1 := rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L193 (via LTS Wiki)
def ph (t : ℝ) (p : ℝ × ℝ) : ℝ ×ₗ ℝ := (p.1 + t * p.2, p.2)

variable {P A Q L : Finset (ℝ × ℝ)} {a b c d p q x y z : ℝ × ℝ} {C G : ℝ × ℝ × ℝ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L197 (via LTS Wiki)
def D (a b c : ℝ × ℝ) : ℝ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L199 (via LTS Wiki)
def O (C : ℝ × ℝ × ℝ) (p : ℝ × ℝ) : Prop :=
  p.1 ^ 2 + p.2 ^ 2 + C.1 * p.1 + C.2.1 * p.2 + C.2.2 = 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L202 (via LTS Wiki)
noncomputable def T (a b c : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let u := ((a.1 ^ 2 + a.2 ^ 2 - b.1 ^ 2 - b.2 ^ 2) * (c.2 - a.2) -
    (b.2 - a.2) * (a.1 ^ 2 + a.2 ^ 2 - c.1 ^ 2 - c.2 ^ 2)) / D a b c
  let v := ((b.1 - a.1) * (a.1 ^ 2 + a.2 ^ 2 - c.1 ^ 2 - c.2 ^ 2) -
    (a.1 ^ 2 + a.2 ^ 2 - b.1 ^ 2 - b.2 ^ 2) * (c.1 - a.1)) / D a b c
  (u, v, -a.1 ^ 2 - a.2 ^ 2 - u * a.1 - v * a.2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L209 (via LTS Wiki)
theorem sq0 (h : x ≠ y) : (y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2 ≠ 0 := fun h0 =>
  h (Prod.ext (by nlinarith [sq_nonneg (y.1 - x.1), sq_nonneg (y.2 - x.2)])
    (by nlinarith [sq_nonneg (y.1 - x.1), sq_nonneg (y.2 - x.2)]))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L213 (via LTS Wiki)
theorem To (h : D a b c ≠ 0) : O (T a b c) a ∧ O (T a b c) b ∧ O (T a b c) c := by
  simp only [O, T]
  refine ⟨by ring, ?_, ?_⟩ <;> field_simp <;> simp only [D] <;> ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L217 (via LTS Wiki)
theorem U3 (h : D a b c ≠ 0) (ha : O C a) (hb : O C b) (hc : O C c) (ha' : O G a)
    (hb' : O G b) (hc' : O G c) : C = G := by
  simp only [O] at *
  have h1 : C.1 = G.1 := by
    refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right h)
    simp only [D]
    linear_combination (c.2 - a.2) * (hb - hb' - ha + ha') - (b.2 - a.2) * (hc - hc' - ha + ha')
  have h2 : C.2.1 = G.2.1 := by
    refine sub_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right h)
    simp only [D]
    linear_combination (b.1 - a.1) * (hc - hc' - ha + ha') - (c.1 - a.1) * (hb - hb' - ha + ha')
  exact Prod.ext h1 (Prod.ext h2 (by rw [h1, h2] at ha; linarith))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L230 (via LTS Wiki)
theorem N3 (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : O C a) (hb : O C b) (hc : O C c) :
    D a b c ≠ 0 := fun h => sq0 hbc (by
  simp only [O, D] at *
  have k1 : (b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2) =
      (c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2 := mul_left_cancel₀ (sq0 hab) (by
    linear_combination ((2 * a.2 + C.2.1) * (b.1 - a.1) - (2 * a.1 + C.1) * (b.2 - a.2)) * h +
      ((b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2)) * (hb - ha) -
      ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) * (hc - ha))
  have k2 : (b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2) =
      (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := mul_left_cancel₀ (sq0 hac) (by
    linear_combination -((2 * a.2 + C.2.1) * (c.1 - a.1) - (2 * a.1 + C.1) * (c.2 - a.2)) * h +
      ((b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2)) * (hc - ha) -
      ((c.1 - a.1) ^ 2 + (c.2 - a.2) ^ 2) * (hb - ha))
  linear_combination -k1 - k2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L245 (via LTS Wiki)
theorem U4 (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : O C a) (hb : O C b) (hc : O C c)
    (ha' : O G a) (hb' : O G b) (hc' : O G c) : C = G :=
  U3 (N3 hab hac hbc ha hb hc) ha hb hc ha' hb' hc'

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L249 (via LTS Wiki)
theorem L1 (hab : a ≠ b) (hc : D a b c = 0) (hd : D a b d = 0) (hp : D a b p = 0) :
    D c d p = 0 := by
  refine (mul_eq_zero.1 ?_).resolve_left (sq0 hab)
  simp only [D] at *
  linear_combination ((d.1 - c.1) * (b.1 - a.1) + (d.2 - c.2) * (b.2 - a.2)) * (hp - hc) -
    ((b.1 - a.1) * (p.1 - c.1) + (b.2 - a.2) * (p.2 - c.2)) * (hd - hc)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L256 (via LTS Wiki)
theorem LU (hab : a ≠ b) (hcd : c ≠ d) (hc : D a b c = 0) (hd : D a b d = 0) :
    D a b p = 0 ↔ D c d p = 0 :=
  ⟨L1 hab hc hd, L1 hcd (L1 hab hc hd (by simp [D])) (L1 hab hc hd (by unfold D; ring))⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L260 (via LTS Wiki)
noncomputable def B (P : Finset (ℝ × ℝ)) (a b : ℝ × ℝ) := P.filter fun p => D a b p = 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L262 (via LTS Wiki)
noncomputable def Λ (P : Finset (ℝ × ℝ)) := P.offDiag.image fun x => B P x.1 x.2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L264 (via LTS Wiki)
theorem mL : L ∈ Λ P ↔ ∃ a b, (a ∈ P ∧ b ∈ P ∧ a ≠ b) ∧ B P a b = L := by simp [Λ]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L266 (via LTS Wiki)
theorem BL (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b) : B P a b ∈ Λ P :=
  mL.2 ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L269 (via LTS Wiki)
theorem Ba (ha : a ∈ P) : a ∈ B P a b := mem_filter.2 ⟨ha, by simp [D]⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L271 (via LTS Wiki)
theorem Bb (hb : b ∈ P) : b ∈ B P a b := mem_filter.2 ⟨hb, by unfold D; ring⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L273 (via LTS Wiki)
theorem Le (hL : L ∈ Λ P) (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) : L = B P a b := by
  obtain ⟨c, d, ⟨hc, hd, hcd⟩, rfl⟩ := mL.1 hL
  ext p
  simp only [B, mem_filter] at *
  exact and_congr_right fun _ => LU hcd hab ha.2 hb.2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L279 (via LTS Wiki)
theorem BR (P : Finset (ℝ × ℝ)) : ∑ L ∈ Λ P, L.card ≤ P.card - 1 + 3 * (Λ P).card := by
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    (P.offDiag.image fun x => (x.2.1 - x.1.1) / (x.1.2 - x.2.2))
  have hφ : ∀ a ∈ P, ∀ b ∈ P, (ph t a).1 = (ph t b).1 → a = b := by
    intro a ha b hb h
    by_contra hab
    have h : a.1 + t * a.2 = b.1 + t * b.2 := h
    by_cases h2 : a.2 = b.2
    · exact hab (Prod.ext (by rw [h2] at h; linarith) h2)
    · exact ht (mem_image.2 ⟨(a, b), mem_offDiag.2 ⟨ha, hb, hab⟩, by
        rw [div_eq_iff (sub_ne_zero.2 h2)]; linarith⟩)
  have hφi : Set.InjOn (ph t) P := fun a ha b hb h => hφ a ha b hb (congrArg Prod.fst h)
  have hα : ∀ x ∈ P.offDiag, B P x.1 x.2 =
      P.filter fun p => (ph t p).2 - (cc (ph t x.1) (ph t x.2)).1 * (ph t p).1 =
        (cc (ph t x.1) (ph t x.2)).2 := by
    rintro ⟨a, b⟩ hab
    rw [mem_offDiag] at hab
    have hm := cm fun h => hab.2.2 (hφ a hab.1 b hab.2.1 h)
    refine filter_congr fun p _ => ?_
    rw [c2]
    simp only [ph, D] at hm ⊢
    refine ⟨fun h => mul_right_cancel₀ (sub_ne_zero.2 fun h => hab.2.2 (hφ a hab.1 b hab.2.1 h)) ?_,
      fun h => ?_⟩
    · simp only [ph]
      linear_combination (-1) * h - (p.1 + t * p.2 - (a.1 + t * a.2)) * hm
    · linear_combination (-(a.1 + t * a.2 - (b.1 + t * b.2))) * h -
        (p.1 + t * p.2 - (a.1 + t * a.2)) * hm
  have hinj : Set.InjOn (fun e : ℝ ×ₗ ℝ => P.filter fun p => (ph t p).2 - e.1 * (ph t p).1 = e.2)
      (P.offDiag.image fun x => cc (ph t x.1) (ph t x.2)) := by
    intro e he e' he' h
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.1 he
    have ha := Ba (b := b) (mem_offDiag.1 hab).1
    have hb := Bb (a := a) (mem_offDiag.1 hab).2.1
    rw [hα _ hab] at ha hb
    simp only [] at h
    rw [h] at ha hb
    exact (ce fun h' => (mem_offDiag.1 hab).2.2 (hφ a (mem_offDiag.1 hab).1 b
      (mem_offDiag.1 hab).2.1 h')).2 ⟨(mem_filter.1 ha).2, (mem_filter.1 hb).2⟩
  have := sw (P.image (ph t)) (P.offDiag.image fun x => cc (ph t x.1) (ph t x.2))
    (by
      simp only [mem_image]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
      rw [hφ a ha b hb h])
    (by
      simp only [mem_image]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
      exact ⟨(a, b), mem_offDiag.2 ⟨ha, hb, fun e => h.ne (congrArg (fun z => (ph t z).1) e)⟩, rfl⟩)
  have hΛ : Λ P = (P.offDiag.image fun x => cc (ph t x.1) (ph t x.2)).image
      fun e : ℝ ×ₗ ℝ => P.filter fun p => (ph t p).2 - e.1 * (ph t p).1 = e.2 := by
    rw [image_image]
    exact image_congr hα
  rw [hΛ, sum_image hinj, card_image_of_injOn hinj]
  rw [card_image_of_injOn hφi] at this
  refine le_trans (sum_le_sum fun e he => ?_) this
  rw [filter_image, card_image_of_injOn (hφi.mono (filter_subset _ _))]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L335 (via LTS Wiki)
theorem bonf {ι α} [DecidableEq ι] [DecidableEq α] (F : ι → Finset α) (r : ℕ) (I : Finset ι) :
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → (F i ∩ F j).card ≤ r) →
    2 * ∑ i ∈ I, (F i).card + I.card * r ≤ 2 * (I.biUnion F).card + I.card * I.card * r := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih =>
    intro h
    have ih := ih fun i hi j hj => h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)
    have h1 : (F a ∩ I.biUnion F).card ≤ I.card * r := by
      rw [inter_biUnion]
      exact card_biUnion_le.trans ((sum_le_card_nsmul _ _ _ fun i hi =>
        h a (mem_insert_self _ _) i (mem_insert_of_mem hi) fun e => ha (e ▸ hi)).trans (by simp))
    have h2 := card_union_add_card_inter (F a) (I.biUnion F)
    rw [sum_insert ha, biUnion_insert, card_insert_of_notMem ha]
    nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L351 (via LTS Wiki)
theorem KM (hN : 393 ≤ P.card) (hm : ∀ L ∈ Λ P, L.card + 6 ≤ P.card) :
    17 * P.card ≤ 3 * (Λ P).card + 17 := by
  by_cases h : ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧ ((Λ P).filter (x ∈ ·)).card ≤ 17 ∧
      ((Λ P).filter (y ∈ ·)).card ≤ 17
  · obtain ⟨x, hx, y, hy, hxy, dx, dy⟩ := h
    have hL := BL hx hy hxy
    have hq : ∀ q ∈ P \ B P x y, q ∈ P ∧ q ∉ B P x y ∧ x ≠ q ∧ y ≠ q := fun q hq =>
      ⟨(mem_sdiff.1 hq).1, (mem_sdiff.1 hq).2, fun e => (mem_sdiff.1 hq).2 (e ▸ Ba hx),
        fun e => (mem_sdiff.1 hq).2 (e ▸ Bb hy)⟩
    have hQ : (P \ B P x y).card ≤ 16 * 16 := by
      refine (card_le_card_of_injOn (fun q => (B P x q, B P y q))
        (t := ((Λ P).filter (x ∈ ·)).erase (B P x y) ×ˢ ((Λ P).filter (y ∈ ·)).erase (B P x y))
        ?_ ?_).trans ?_
      · intro q h
        obtain ⟨h1, h2, h3, h4⟩ := hq q h
        simp only [coe_product, Set.mem_prod, mem_coe, mem_erase, mem_filter]
        exact ⟨⟨fun e => h2 (e ▸ Bb h1), BL hx h1 h3, Ba hx⟩,
          fun e => h2 (e ▸ Bb h1), BL hy h1 h4, Ba hy⟩
      · intro q h r h' e
        obtain ⟨h1, h2, h3, h4⟩ := hq q h
        obtain ⟨r1, -⟩ := hq r h'
        by_contra hne
        simp only [Prod.mk.injEq] at e
        have e1 := Le (BL hx h1 h3) (Bb h1) (e.1 ▸ Bb r1) hne
        have e2 := Le (BL hy h1 h4) (Bb h1) (e.2 ▸ Bb r1) hne
        exact h2 (Le (BL hx h1 h3) (Ba hx) (e1 ▸ e2 ▸ Ba hy) hxy ▸ Bb h1)
      · rw [card_product, card_erase_of_mem (mem_filter.2 ⟨hL, Ba hx⟩),
          card_erase_of_mem (mem_filter.2 ⟨hL, Bb hy⟩)]
        exact Nat.mul_le_mul (by omega) (by omega)
    have hF : ∀ q ∈ P \ B P x y, ((B P x y).image fun a => B P q a).card = (B P x y).card := by
      intro q h
      obtain ⟨h1, h2, -, -⟩ := hq q h
      refine card_image_of_injOn fun a ha b hb e => ?_
      by_contra hne
      have ha' := (mem_filter.1 ha).1
      have e1 := Le (BL h1 ha' fun e => h2 (e ▸ ha)) (Bb ha')
        (by rw [e]; exact Bb (mem_filter.1 hb).1) hne
      exact h2 (Le hL ha hb hne ▸ e1 ▸ Ba h1)
    have hI := bonf (fun q => (B P x y).image fun a => B P q a) 1 (P \ B P x y) (by
      intro q h r h' hne
      obtain ⟨h1, h2, -, -⟩ := hq q h
      obtain ⟨r1, r2, -, -⟩ := hq r h'
      refine card_le_one.2 fun M hM M' hM' => ?_
      simp only [mem_inter, mem_image] at hM hM'
      obtain ⟨⟨a, ha, rfl⟩, b, hb, eb⟩ := hM
      obtain ⟨⟨a', ha', rfl⟩, b', hb', eb'⟩ := hM'
      have ha1 := (mem_filter.1 ha).1
      have ha1' := (mem_filter.1 ha').1
      rw [Le (BL h1 ha1 fun e => h2 (e ▸ ha)) (Ba h1) (eb ▸ Ba r1) hne,
        Le (BL h1 ha1' fun e => h2 (e ▸ ha')) (Ba h1) (eb' ▸ Ba r1) hne])
    rw [sum_const_nat hF] at hI
    have hU : (insert (B P x y)
        ((P \ B P x y).biUnion fun q => (B P x y).image fun a => B P q a)).card ≤ (Λ P).card := by
      refine card_le_card fun M hM => ?_
      rcases mem_insert.1 hM with rfl | hM
      · exact hL
      · simp only [mem_biUnion, mem_image] at hM
        obtain ⟨q, h, a, ha, rfl⟩ := hM
        obtain ⟨h1, h2, -, -⟩ := hq q h
        exact BL h1 (mem_filter.1 ha).1 fun e => h2 (e ▸ ha)
    rw [card_insert_of_notMem (by
      simp only [mem_biUnion, mem_image, not_exists, not_and]
      intro q h a ha e
      exact (hq q h).2.1 (e ▸ Ba (hq q h).1))] at hU
    have h3 := card_sdiff_add_card_eq_card (filter_subset (fun p => D x y p = 0) P)
    have h4 := hm _ hL
    change (P \ B P x y).card + (B P x y).card = P.card at h3
    generalize (P \ B P x y).card = s at *
    generalize (B P x y).card = m at *
    have k1 : (0 : ℤ) ≤ ((s : ℤ) - 6) * (256 - s) := mul_nonneg (by omega) (by omega)
    have k2 : (0 : ℤ) ≤ ((m : ℤ) + s - 393) * (s - 6) := mul_nonneg (by omega) (by omega)
    zify at *
    nlinarith
  · push Not at h
    have hsw := BR P
    have hdc : ∑ p ∈ P, ((Λ P).filter (p ∈ ·)).card = ∑ L ∈ Λ P, L.card := by
      refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun p L => p ∈ L).trans
        (sum_congr rfl fun L hL => ?_)
      obtain ⟨a, b, -, rfl⟩ := mL.1 hL
      exact congrArg card (by
        rw [bipartiteBelow, filter_mem_eq_inter]; exact inter_eq_right.2 (filter_subset _ _))
    have hS : (P.filter fun p => ((Λ P).filter (p ∈ ·)).card ≤ 17).card ≤ 1 :=
      card_le_one.2 fun x hx y hy => by_contra fun hxy =>
        absurd (mem_filter.1 hy).2 (not_le.2 (h x (mem_filter.1 hx).1 y (mem_filter.1 hy).1 hxy
          (mem_filter.1 hx).2))
    have h1 := card_nsmul_le_sum (P.filter fun p => ¬ ((Λ P).filter (p ∈ ·)).card ≤ 17)
      (fun p => ((Λ P).filter (p ∈ ·)).card) 18 fun p hp => by
        have := (mem_filter.1 hp).2
        omega
    have h2 := sum_le_sum_of_subset (f := fun p => ((Λ P).filter (p ∈ ·)).card)
      (filter_subset (fun p => ¬ ((Λ P).filter (p ∈ ·)).card ≤ 17) P)
    have h3 := card_filter_add_card_filter_not (s := P)
      fun p => ((Λ P).filter (p ∈ ·)).card ≤ 17
    simp only [smul_eq_mul] at h1
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L447 (via LTS Wiki)
theorem MD (hN : 393 ≤ P.card) (hm : ∀ L ∈ Λ P, L.card + 6 ≤ P.card) :
    31 * P.card ≤ 9 * ((Λ P).filter fun L => L.card ≤ 4).card + 31 := by
  have h1 := KM hN hm
  have h2 := BR P
  have h3 : 5 * (Λ P).card ≤ 3 * ((Λ P).filter fun L => L.card ≤ 4).card + ∑ L ∈ Λ P, L.card := by
    rw [card_filter, mul_sum, ← sum_add_distrib, mul_comm, ← smul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun L hL => ?_
    obtain ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩ := mL.1 hL
    have := one_lt_card.2 ⟨a, Ba ha, b, Bb hb, hab⟩
    split_ifs <;> omega
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L459 (via LTS Wiki)
noncomputable def iv (p x : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + (x.1 - p.1) * ((x.1 - p.1) ^ 2 + (x.2 - p.2) ^ 2)⁻¹,
    p.2 + (x.2 - p.2) * ((x.1 - p.1) ^ 2 + (x.2 - p.2) ^ 2)⁻¹)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L463 (via LTS Wiki)
theorem ivs (h : p ≠ x) : ∃ s : ℝ, ((x.1 - p.1) ^ 2 + (x.2 - p.2) ^ 2) * s = 1 ∧
    iv p x = (p.1 + (x.1 - p.1) * s, p.2 + (x.2 - p.2) * s) :=
  ⟨_, mul_inv_cancel₀ (sq0 h), rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L467 (via LTS Wiki)
theorem I1 (h : p ≠ x) : p ≠ iv p x := by
  obtain ⟨s, hs, e⟩ := ivs h
  rw [e]
  intro e'
  have e1 := congrArg Prod.fst e'
  have e2 := congrArg Prod.snd e'
  simp only at e1 e2
  exact h (Prod.ext (by linear_combination ((x.1 - p.1) ^ 2 + (x.2 - p.2) ^ 2) * e1 +
    (x.1 - p.1) * hs) (by linear_combination ((x.1 - p.1) ^ 2 + (x.2 - p.2) ^ 2) * e2 +
    (x.2 - p.2) * hs))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L478 (via LTS Wiki)
theorem I2 (h : p ≠ x) : iv p (iv p x) = x := by
  obtain ⟨t, ht, e'⟩ := ivs (I1 h)
  obtain ⟨s, hs, e⟩ := ivs h
  rw [e', e]
  rw [e] at ht
  dsimp only at ht ⊢
  exact Prod.ext (by linear_combination (x.1 - p.1) * ht - (x.1 - p.1) * s * t * hs)
    (by linear_combination (x.2 - p.2) * ht - (x.2 - p.2) * s * t * hs)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L487 (via LTS Wiki)
theorem I3 (h : p ≠ x) (h' : p ≠ y) : D p (iv p x) (iv p y) = 0 ↔ D p x y = 0 := by
  obtain ⟨s, hs, e⟩ := ivs h
  obtain ⟨t, ht, e'⟩ := ivs h'
  rw [e, e']
  simp only [D]
  constructor <;> intro k
  · linear_combination ((x.1 - p.1) ^ 2 + (x.2 - p.2) ^ 2) * ((y.1 - p.1) ^ 2 + (y.2 - p.2) ^ 2) * k -
      ((x.1 - p.1) * (y.2 - p.2) - (x.2 - p.2) * (y.1 - p.1)) *
        (((y.1 - p.1) ^ 2 + (y.2 - p.2) ^ 2) * t) * hs -
      ((x.1 - p.1) * (y.2 - p.2) - (x.2 - p.2) * (y.1 - p.1)) * ht
  · linear_combination s * t * k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L499 (via LTS Wiki)
theorem I4 (hp : O C p) (h : p ≠ x) : O C (iv p x) ↔
    1 + (2 * p.1 + C.1) * (x.1 - p.1) + (2 * p.2 + C.2.1) * (x.2 - p.2) = 0 := by
  obtain ⟨s, hs, e⟩ := ivs h
  rw [e]
  simp only [O] at *
  constructor <;> intro k
  · linear_combination ((x.1 - p.1) ^ 2 + (x.2 - p.2) ^ 2) * k -
      ((x.1 - p.1) ^ 2 + (x.2 - p.2) ^ 2) * hp -
      (1 + (2 * p.1 + C.1) * (x.1 - p.1) + (2 * p.2 + C.2.1) * (x.2 - p.2) +
        ((x.1 - p.1) ^ 2 + (x.2 - p.2) ^ 2) * s) * hs
  · linear_combination hp + s * k + s * hs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L511 (via LTS Wiki)
theorem AF {u v : ℝ} (hab : a ≠ b) (ha : 1 + u * (a.1 - p.1) + v * (a.2 - p.2) = 0)
    (hb : 1 + u * (b.1 - p.1) + v * (b.2 - p.2) = 0) :
    D a b c = 0 ↔ 1 + u * (c.1 - p.1) + v * (c.2 - p.2) = 0 := by
  simp only [D]
  constructor <;> intro h
  · refine (mul_eq_zero.1 ?_).resolve_left (sq0 hab)
    linear_combination (b.1 - a.1) * ((c.1 - a.1) * (hb - ha) + v * h) +
      (b.2 - a.2) * ((c.2 - a.2) * (hb - ha) - u * h) +
      ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) * ha
  · refine (mul_eq_zero.1 (?_ : (u ^ 2 + v ^ 2) * _ = 0)).resolve_left fun h0 => ?_
    · linear_combination u * ((c.2 - a.2) * (hb - ha) - (b.2 - a.2) * (h - ha)) +
        v * ((b.1 - a.1) * (h - ha) - (c.1 - a.1) * (hb - ha))
    · have hu : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
      have hv : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
      rw [hu, hv] at ha
      norm_num at ha

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L528 (via LTS Wiki)
theorem KI (ha : p ≠ a) (hb : p ≠ b) (hy : p ≠ y) (h : D p a b ≠ 0) :
    O (T p (iv p a) (iv p b)) (iv p y) ↔ D a b y = 0 :=
  have hT := To ((I3 ha hb).not.2 h)
  (I4 hT.1 hy).trans (AF (fun e => h (by rw [e]; unfold D; ring))
    ((I4 hT.1 ha).1 hT.2.1) ((I4 hT.1 hb).1 hT.2.2)).symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L534 (via LTS Wiki)
noncomputable def dt (P : Finset (ℝ × ℝ)) : Finset (ℝ × ℝ × ℝ) :=
  ((P ×ˢ P ×ˢ P).filter fun x => D x.1 x.2.1 x.2.2 ≠ 0).image fun x => T x.1 x.2.1 x.2.2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L537 (via LTS Wiki)
theorem md : C ∈ dt P ↔ ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, D a b c ≠ 0 ∧ O C a ∧ O C b ∧ O C c := by
  rw [dt]
  constructor
  · intro h
    obtain ⟨⟨a, b, c⟩, k, rfl⟩ := mem_image.1 h
    simp only [mem_filter, mem_product] at k
    exact ⟨a, k.1.1, b, k.1.2.1, c, k.1.2.2, k.2, To k.2⟩
  · rintro ⟨a, ha, b, hb, c, hc, h, h1, h2, h3⟩
    exact mem_image.2 ⟨(a, b, c), mem_filter.2 ⟨by simp [ha, hb, hc], h⟩,
      U3 h (To h).1 (To h).2.1 (To h).2.2 h1 h2 h3⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L548 (via LTS Wiki)
theorem PP (hN : 394 ≤ P.card) (hp : p ∈ P) (hL : ∀ L ∈ Λ P, L.card + 6 ≤ P.card)
    (hC : ∀ C, (P.filter (O C)).card + 6 ≤ P.card) :
    53 * P.card ≤ 18 * (((dt P).filter fun C => (P.filter (O C)).card ≤ 5).filter
      fun C => O C p).card + 115 := by
  obtain ⟨X, hXd⟩ : ∃ X, X = (P.erase p).image (iv p) := ⟨_, rfl⟩
  have hX : ∀ y ∈ X, p ≠ y ∧ iv p y ∈ P ∧ p ≠ iv p y := by
    intro y hy
    rw [hXd] at hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    have h := (mem_erase.1 hx).1.symm
    exact ⟨I1 h, by rw [I2 h]; exact (mem_erase.1 hx).2, by rw [I2 h]; exact h⟩
  have hXm : ∀ z ∈ P, p ≠ z → iv p z ∈ X := fun z hz h => by
    rw [hXd]
    exact mem_image.2 ⟨z, mem_erase.2 ⟨h.symm, hz⟩, rfl⟩
  have hXi : Set.InjOn (iv p) X := fun y hy z hz e => by
    rw [← I2 (hX y hy).1, e, I2 (hX z hz).1]
  have hcard : X.card = P.card - 1 := by
    rw [hXd, card_image_of_injOn, card_erase_of_mem hp]
    intro y hy z hz e
    rw [← I2 (mem_erase.1 hy).1.symm, e, I2 (mem_erase.1 hz).1.symm]
  have hmax : ∀ L ∈ Λ X, L.card + 6 ≤ X.card := by
    intro L hL'
    obtain ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩ := mL.1 hL'
    have hc1 : (insert p ((B X a b).image (iv p))).card = (B X a b).card + 1 := by
      rw [card_insert_of_notMem, card_image_of_injOn (s := B X a b) (hXi.mono fun y hy => (mem_filter.1 hy).1)]
      intro h
      obtain ⟨y, hy, e⟩ := mem_image.1 h
      exact (hX y (mem_filter.1 hy).1).2.2 e.symm
    by_cases h0 : D p a b = 0
    · have := hL _ (BL hp (hX a ha).2.1 (hX a ha).2.2)
      have hs : insert p ((B X a b).image (iv p)) ⊆ B P p (iv p a) := by
        intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · exact Ba hp
        · obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
          have hy' := mem_filter.1 hy
          exact mem_filter.2 ⟨(hX y hy'.1).2.1, (I3 (hX a ha).1 (hX y hy'.1).1).2
            ((LU hab (hX a ha).1 (by simp only [D] at h0 ⊢; linarith) (by simp [D])).1 hy'.2)⟩
      have := card_le_card hs
      omega
    · have hs : insert p ((B X a b).image (iv p)) ⊆ P.filter (O (T p (iv p a) (iv p b))) := by
        intro z hz
        rcases mem_insert.1 hz with rfl | hz
        · exact mem_filter.2 ⟨hp, (To ((I3 (hX a ha).1 (hX b hb).1).not.2 h0)).1⟩
        · obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
          have hy' := mem_filter.1 hy
          exact mem_filter.2 ⟨(hX y hy'.1).2.1,
            (KI (hX a ha).1 (hX b hb).1 (hX y hy'.1).1 h0).2 hy'.2⟩
      have := card_le_card hs
      have := hC (T p (iv p a) (iv p b))
      omega
  have h1 := MD (by omega) hmax
  have hrl : ∀ L ∈ Λ X, (∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ D p a b = 0) → ∀ x ∈ L,
      L = X.filter fun y => D p x y = 0 := by
    rintro L hL' ⟨a, ha, b, hb, hab, h0⟩ x hx
    rw [Le hL' ha hb hab] at hx ⊢
    have hx' := mem_filter.1 hx
    exact filter_congr fun y _ => LU hab (hX x hx'.1).1 (by simp only [D] at h0 ⊢; linarith) hx'.2
  have hR := card_mul_le_card_mul (fun (L : Finset (ℝ × ℝ)) (x : ℝ × ℝ) => x ∈ L)
    (s := ((Λ X).filter fun L => L.card ≤ 4).filter
      fun L => ∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ D p a b = 0) (t := X) (m := 2) (n := 1)
    (fun L hL' => by
      obtain ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩ := mL.1 (mem_filter.1 (mem_filter.1 hL').1).1
      exact one_lt_card.2 ⟨a, mem_filter.2 ⟨ha, Ba ha⟩, b, mem_filter.2 ⟨hb, Bb hb⟩, hab⟩)
    (fun x hx => card_le_one.2 fun L hL' M hM => by
      simp only [bipartiteBelow, mem_filter] at hL' hM
      rw [hrl L hL'.1.1.1 hL'.1.2 x hL'.2, hrl M hM.1.1.1 hM.1.2 x hM.2])
  have hNR : (((Λ X).filter fun L => L.card ≤ 4).filter
      fun L => ¬ ∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ D p a b = 0).card ≤
      (((dt P).filter fun C => (P.filter (O C)).card ≤ 5).filter fun C => O C p).card := by
    refine (card_le_card fun L hL' => ?_).trans
      (card_image_le (f := fun C => X.filter fun y => O C (iv p y)))
    simp only [mem_filter] at hL'
    obtain ⟨⟨hL1, h4⟩, hnr⟩ := hL'
    obtain ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩ := mL.1 hL1
    have h0 : D p a b ≠ 0 := fun h => hnr ⟨a, Ba ha, b, Bb hb, hab, h⟩
    have hT := To ((I3 (hX a ha).1 (hX b hb).1).not.2 h0)
    refine mem_image.2 ⟨T p (iv p a) (iv p b), mem_filter.2 ⟨mem_filter.2
      ⟨md.2 ⟨p, hp, _, (hX a ha).2.1, _, (hX b hb).2.1, (I3 (hX a ha).1 (hX b hb).1).not.2 h0, hT⟩,
        ?_⟩, hT.1⟩, filter_congr fun y hy => KI (hX a ha).1 (hX b hb).1 (hX y hy).1 h0⟩
    refine (card_le_card (t := insert p ((B X a b).image (iv p))) fun z hz => ?_).trans
      ((card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans h4)))
    by_cases hz' : p = z
    · exact mem_insert.2 (Or.inl hz'.symm)
    · have hz1 := mem_filter.1 hz
      refine mem_insert.2 (Or.inr (mem_image.2 ⟨iv p z, mem_filter.2 ⟨hXm z hz1.1 hz', ?_⟩, I2 hz'⟩))
      exact (KI (hX a ha).1 (hX b hb).1 (hX _ (hXm z hz1.1 hz')).1 h0).1 (by rw [I2 hz']; exact hz1.2)
  have := card_filter_add_card_filter_not (s := (Λ X).filter fun L => L.card ≤ 4)
    fun L => ∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ D p a b = 0
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L639 (via LTS Wiki)
theorem GN (hN : 394 ≤ P.card) (hL : ∀ L ∈ Λ P, L.card + 6 ≤ P.card)
    (hC : ∀ C, (P.filter (O C)).card + 6 ≤ P.card) :
    (P.card - 1).choose 2 + 1 ≤ (dt P).card := by
  have h1 := card_mul_le_card_mul (fun (q : ℝ × ℝ) (C : ℝ × ℝ × ℝ) => O C q) (s := P)
    (t := (dt P).filter fun C => (P.filter (O C)).card ≤ 5) (m := (53 * P.card - 115) / 18) (n := 5)
    (fun q hq => by
      have := PP hN hq hL hC
      rw [bipartiteAbove]
      omega)
    (fun C hC' => (mem_filter.1 hC').2)
  have h2 := card_le_card (filter_subset (fun C => (P.filter (O C)).card ≤ 5) (dt P))
  obtain ⟨j, hj⟩ : ∃ j, P.card = j + 2 := ⟨P.card - 2, by omega⟩
  rw [hj] at h1 hN ⊢
  have h18 : 53 * (j + 2) ≤ 18 * ((53 * (j + 2) - 115) / 18) + 132 := by omega
  rw [Nat.choose_two_right]
  generalize ((dt P).filter fun C => (P.filter (O C)).card ≤ 5).card = M at *
  generalize (53 * (j + 2) - 115) / 18 = w at *
  have : 45 * ((j + 2 - 1) * (j + 2 - 1 - 1)) + 90 ≤ 90 * M := by
    rw [show j + 2 - 1 = j + 1 by omega, show j + 1 - 1 = j by omega]
    nlinarith
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L661 (via LTS Wiki)
noncomputable def W (q : ℝ × ℝ) (A : Finset (ℝ × ℝ)) : Finset (ℝ × ℝ × ℝ) :=
  (A.offDiag.filter fun x => ¬ D q x.1 x.2 = 0).image fun x => T q x.1 x.2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L664 (via LTS Wiki)
theorem mW (h : C ∈ W q A) :
    O C q ∧ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ D q a b ≠ 0 ∧ O C a ∧ O C b := by
  rw [W] at h
  obtain ⟨⟨a, b⟩, k, rfl⟩ := mem_image.1 h
  simp only [mem_filter, mem_offDiag] at k
  exact ⟨(To k.2).1, a, k.1.1, b, k.1.2.1, k.1.2.2, k.2, (To k.2).2⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L671 (via LTS Wiki)
theorem NM {m i u k δ : ℕ} (hm : 389 ≤ m) (hi : i ≤ 4) (hk : k = 0 ∧ δ = 0 ∨ k = m ∧ δ = 1)
    (h : (i + 1) * (m * m - m - k) + (i + 1) * (m / 2) ≤ 2 * u + (i + 1) * (i + 1) * (m / 2)) :
    (m + i).choose 2 + 1 - (m + i) / 2 ≤ u + δ := by
  rw [Nat.choose_two_right, Nat.mul_sub_one]
  have hmm : 389 * m ≤ m ^ 2 := by nlinarith
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> interval_cases i <;> ring_nf at h ⊢ <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L678 (via LTS Wiki)
theorem FN {k δ : ℕ} (hN : 394 ≤ P.card) (hA : A ⊆ P) (hl : P.card < A.card + 6)
    (hne : ¬ P ⊆ A) (h1 : ∀ q ∈ P \ A, ∀ C, O C q → (A.filter (O C)).card ≤ 2)
    (h2 : ∀ q ∈ P \ A, (A.offDiag.filter fun x => D q x.1 x.2 = 0).card ≤ k)
    (hk : k = 0 ∧ δ = 0 ∨ k = A.card ∧ δ = 1)
    (hδ : ((dt P).filter fun C => ∃ q ∈ P \ A, O C q).card + δ ≤ (dt P).card) :
    (P.card - 1).choose 2 + 1 - (P.card - 1) / 2 ≤ (dt P).card := by
  have hb := bonf (fun q => W q A) (A.card / 2) (P \ A) (fun q hq r hr hne => by
    have := card_mul_le_card_mul (fun (C : ℝ × ℝ × ℝ) (x : ℝ × ℝ) => O C x)
      (s := W q A ∩ W r A) (t := A) (m := 2) (n := 1)
      (fun C hC => by
        obtain ⟨-, a, ha, b, hb, hab, -, hCa, hCb⟩ := mW (mem_inter.1 hC).1
        exact one_lt_card.2 ⟨a, mem_filter.2 ⟨ha, hCa⟩, b, mem_filter.2 ⟨hb, hCb⟩, hab⟩)
      (fun x hx => card_le_one.2 fun C hC G hG => by
        simp only [bipartiteBelow, mem_filter, mem_inter] at hC hG
        exact U4 hne (fun e => (mem_sdiff.1 hq).2 (e ▸ hx)) (fun e => (mem_sdiff.1 hr).2 (e ▸ hx))
          (mW hC.1.1).1 (mW hC.1.2).1 hC.2 (mW hG.1.1).1 (mW hG.1.2).1 hG.2)
    omega)
  have hs : (P \ A).biUnion (fun q => W q A) ⊆ (dt P).filter fun C => ∃ q ∈ P \ A, O C q := by
    intro C hC
    obtain ⟨q, hq, hC⟩ := mem_biUnion.1 hC
    obtain ⟨h, a, ha, b, hb, -, hD, hCa, hCb⟩ := mW hC
    exact mem_filter.2 ⟨md.2 ⟨q, (mem_sdiff.1 hq).1, a, hA ha, b, hA hb, hD, h, hCa, hCb⟩, q, hq, h⟩
  have hw : ∀ q ∈ P \ A, A.card * A.card - A.card - k ≤ 2 * (W q A).card := by
    intro q hq
    have e := card_filter_add_card_filter_not (s := A.offDiag) fun x => D q x.1 x.2 = 0
    rw [offDiag_card] at e
    have := card_le_mul_card_image (f := fun x => T q x.1 x.2)
      (A.offDiag.filter fun x => ¬ D q x.1 x.2 = 0) 2 (fun C hC => by
        refine (card_le_card (t := (A.filter (O C)).offDiag) fun x hx => ?_).trans ?_
        · simp only [mem_filter, mem_offDiag] at hx ⊢
          obtain ⟨⟨⟨ha, hb, hab⟩, hD⟩, rfl⟩ := hx
          exact ⟨⟨ha, (To hD).2.1⟩, ⟨hb, (To hD).2.2⟩, hab⟩
        · rw [offDiag_card]
          have := h1 q hq C (mW hC).1
          generalize (A.filter (O C)).card = t at *
          interval_cases t <;> simp)
    have := h2 q hq
    rw [W]
    omega
  have h3 := card_nsmul_le_sum (P \ A) (fun q => 2 * (W q A).card) _ hw
  rw [← mul_sum, smul_eq_mul] at h3
  have h4 := card_le_card hs
  have h5 := card_sdiff_add_card_eq_card hA
  have h6 : 1 ≤ (P \ A).card := card_pos.2 (nonempty_of_ne_empty fun e => hne (sdiff_eq_empty_iff_subset.1 e))
  obtain ⟨i, hi⟩ : ∃ i, (P \ A).card = i + 1 := ⟨(P \ A).card - 1, by omega⟩
  rw [hi] at hb h3 h5
  have := NM (m := A.card) (i := i) (δ := δ)
    (u := ((dt P).filter fun C => ∃ q ∈ P \ A, O C q).card) (by omega) (by omega) hk (by omega)
  rw [show P.card - 1 = A.card + i by omega]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L729 (via LTS Wiki)
theorem LBd (hN : 394 ≤ P.card) (hl : ¬ ∃ a b, a ≠ b ∧ ∀ p ∈ P, D a b p = 0)
    (hc : ¬ ∃ C, ∀ p ∈ P, O C p) :
    (P.card - 1).choose 2 + 1 - (P.card - 1) / 2 ≤ (dt P).card := by
  by_cases h1 : ∀ L ∈ Λ P, L.card + 6 ≤ P.card
  · by_cases h2 : ∀ C, (P.filter (O C)).card + 6 ≤ P.card
    · have := GN hN h1 h2
      omega
    · push Not at h2
      obtain ⟨C, hC⟩ := h2
      have hq : ∀ q ∈ P \ P.filter (O C), ¬ O C q := fun q hq h =>
        (mem_sdiff.1 hq).2 (mem_filter.2 ⟨(mem_sdiff.1 hq).1, h⟩)
      refine FN (k := (P.filter (O C)).card) (δ := 1) hN (filter_subset _ _) hC
        (fun h => hc ⟨C, fun p hp => (mem_filter.1 (h hp)).2⟩) (fun q hq' G hG => ?_)
        (fun q hq' => ?_) (Or.inr ⟨rfl, rfl⟩) ?_
      · by_contra h
        obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.1 (not_le.1 h)
        simp only [mem_filter] at hx hy hz
        exact hq q hq' (U4 hxy hxz hyz hx.2 hy.2 hz.2 hx.1.2 hy.1.2 hz.1.2 ▸ hG)
      · refine card_le_card_of_injOn Prod.fst
          (fun x hx => (mem_offDiag.1 (mem_filter.1 hx).1).1) ?_
        rintro ⟨x1, x2⟩ hx ⟨y1, y2⟩ hy (e : x1 = y1)
        subst e
        simp only [coe_filter, Set.mem_ofPred_eq, mem_offDiag, mem_filter] at hx hy
        by_contra hne
        exact N3 hx.1.2.2 hy.1.2.2 (fun e => hne (by rw [e])) hx.1.1.2 hx.1.2.1.2 hy.1.2.1.2
          (L1 (fun e => hq q hq' (by rw [e]; exact hx.1.1.2)) (by unfold D; ring) hx.2 hy.2)
      · refine card_lt_card (filter_ssubset.2 ⟨C, ?_, fun ⟨q, hq', h⟩ => hq q hq' h⟩)
        obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ :=
          two_lt_card.1 (show 2 < (P.filter (O C)).card by omega)
        simp only [mem_filter] at hx hy hz
        exact md.2 ⟨x, hx.1, y, hy.1, z, hz.1, N3 hxy hxz hyz hx.2 hy.2 hz.2, hx.2, hy.2, hz.2⟩
  · push Not at h1
    obtain ⟨L, hL, hl'⟩ := h1
    obtain ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩ := mL.1 hL
    refine FN (k := 0) (δ := 0) hN (filter_subset _ _) hl'
      (fun h => hl ⟨a, b, hab, fun p hp => (mem_filter.1 (h hp)).2⟩) (fun q hq C hC => ?_)
      (fun q hq => ?_) (Or.inl ⟨rfl, rfl⟩) (card_le_card (filter_subset _ _))
    · by_contra h
      obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.1 (not_le.1 h)
      simp only [mem_filter] at hx hy hz
      exact N3 hxy hxz hyz hx.2 hy.2 hz.2 ((LU hab hxy hx.1.2 hy.1.2).1 hz.1.2)
    · refine (card_eq_zero.2 (filter_eq_empty_iff.2 ?_)).le
      rintro ⟨x1, x2⟩ hx h
      simp only [mem_offDiag, mem_filter] at hx
      exact (mem_sdiff.1 hq).2 (mem_filter.2 ⟨(mem_sdiff.1 hq).1,
        (LU hab hx.2.2 hx.1.2 hx.2.1.2).2 (by simp only [D] at h ⊢; linarith)⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L776 (via LTS Wiki)
noncomputable def uu (i : ℕ) : ℝ × ℝ :=
  ((1 - ((i : ℝ) + 1) ^ 2) / (1 + ((i : ℝ) + 1) ^ 2), 2 * ((i : ℝ) + 1) / (1 + ((i : ℝ) + 1) ^ 2))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L779 (via LTS Wiki)
noncomputable def vv (j : ℕ) : ℝ × ℝ := if j % 2 = 0 then uu (j / 2) else -uu (j / 2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L781 (via LTS Wiki)
theorem u2 (i : ℕ) : 0 < (uu i).2 := by unfold uu; positivity

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L783 (via LTS Wiki)
theorem u3 : Function.Injective uu := fun i j h => by
  have h1 := congrArg Prod.fst h
  simp only [uu] at h1
  field_simp at h1
  have : ((i : ℝ) + 1) ^ 2 = ((j : ℝ) + 1) ^ 2 := by linarith
  exact Nat.cast_injective (add_right_cancel ((sq_eq_sq₀ (by positivity) (by positivity)).1 this))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L790 (via LTS Wiki)
theorem v1 (j : ℕ) : O (0, 0, -1) (vv j) := by
  have : O (0, 0, -1) (uu (j / 2)) := by
    simp only [O, uu]
    field_simp
    ring
  unfold vv
  split_ifs
  · exact this
  · simpa [O] using this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L800 (via LTS Wiki)
theorem v2 : Function.Injective vv := fun j k h => by
  have a1 := u2 (j / 2)
  have a2 := u2 (k / 2)
  unfold vv at h
  split_ifs at h with h1 h2 h2
  · have := u3 h
    omega
  · have := congrArg Prod.snd h
    simp only [Prod.snd_neg] at this
    linarith
  · have := congrArg Prod.snd h
    simp only [Prod.snd_neg] at this
    linarith
  · have := u3 (neg_injective h)
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L816 (via LTS Wiki)
theorem v3 (j : ℕ) : vv j ≠ -vv j := fun e => by
  have a1 := u2 (j / 2)
  have := congrArg Prod.snd e
  unfold vv at this
  split_ifs at this <;> simp only [Prod.snd_neg, neg_neg] at this <;> linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L822 (via LTS Wiki)
theorem v4 {j m : ℕ} (h : j < 2 * (m / 2)) : ∃ k < m, vv k = -vv j := by
  rcases Nat.mod_two_eq_zero_or_one j with e | e
  · exact ⟨j + 1, by omega, by
      rw [vv, vv, if_neg (by omega), if_pos e, show (j + 1) / 2 = j / 2 by omega]⟩
  · exact ⟨j - 1, by omega, by
      rw [vv, vv, if_pos (by omega), if_neg (by omega), neg_neg, show (j - 1) / 2 = j / 2 by omega]⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L829 (via LTS Wiki)
theorem UP {n : ℕ} (hn : 4 ≤ n) : ∃ P : Finset (ℝ × ℝ), P.card = n ∧
    (∃ x ∈ P, ∃ y ∈ P, ∃ z ∈ P, D x y z ≠ 0) ∧ (¬ ∃ C, ∀ p ∈ P, O C p) ∧
    2 * (dt P).card + 2 * ((n - 1) / 2) ≤ (n - 1) * (n - 1) - (n - 1) + 2 := by
  obtain ⟨A, hAd⟩ : ∃ A, A = (range (n - 1)).image vv := ⟨_, rfl⟩
  have hA : ∀ x ∈ A, O (0, 0, -1) x := fun x hx => by
    rw [hAd] at hx
    obtain ⟨j, -, rfl⟩ := mem_image.1 hx
    exact v1 j
  have ho : ¬ O (0, 0, -1) ((0, 0) : ℝ × ℝ) := by norm_num [O]
  have hoA : ((0, 0) : ℝ × ℝ) ∉ A := fun h => ho (hA _ h)
  have hcA : A.card = n - 1 := by rw [hAd, card_image_of_injective _ v2, card_range]
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.1 (show 2 < A.card by omega)
  have key : ∀ {C : ℝ × ℝ × ℝ} {y z : ℝ × ℝ}, y ∈ A → z ∈ A → y ≠ z → O C (0, 0) → O C y → O C z →
      C ∈ insert (0, 0, -1) (W (0, 0) A) := fun {C y z} hy hz hyz h0 h1 h2 => by
    have hD := N3 (fun e => hoA (by rw [e]; exact hy)) (fun e => hoA (by rw [e]; exact hz)) hyz h0 h1 h2
    exact mem_insert_of_mem (mem_image.2 ⟨(y, z), mem_filter.2 ⟨mem_offDiag.2 ⟨hy, hz, hyz⟩, hD⟩,
      U3 hD (To hD).1 (To hD).2.1 (To hD).2.2 h0 h1 h2⟩)
  have hsub : dt (insert (0, 0) A) ⊆ insert (0, 0, -1) (W (0, 0) A) := by
    intro C hC
    obtain ⟨a, ha, b, hb, c, hc, hD, h1, h2, h3⟩ := md.1 hC
    have hab : a ≠ b := fun e => hD (by rw [e]; simp [D])
    have hac : a ≠ c := fun e => hD (by rw [e]; unfold D; ring)
    have hbc : b ≠ c := fun e => hD (by rw [e]; unfold D; ring)
    rcases mem_insert.1 ha with rfl | ha <;> rcases mem_insert.1 hb with rfl | hb <;>
      rcases mem_insert.1 hc with rfl | hc
    all_goals first
      | exact absurd rfl hab
      | exact absurd rfl hac
      | exact absurd rfl hbc
      | exact key hb hc hbc h1 h2 h3
      | exact key ha hc hac h2 h1 h3
      | exact key ha hb hab h3 h1 h2
      | exact mem_insert.2 (Or.inl (U3 hD h1 h2 h3 (hA a ha) (hA b hb) (hA c hc)))
  refine ⟨insert (0, 0) A, by rw [card_insert_of_notMem hoA, hcA]; omega,
    ⟨x, mem_insert_of_mem hx, y, mem_insert_of_mem hy, z, mem_insert_of_mem hz,
      N3 hxy hxz hyz (hA x hx) (hA y hy) (hA z hz)⟩, ?_, ?_⟩
  · rintro ⟨C, hC⟩
    exact ho (U4 hxy hxz hyz (hC x (mem_insert_of_mem hx)) (hC y (mem_insert_of_mem hy))
      (hC z (mem_insert_of_mem hz)) (hA x hx) (hA y hy) (hA z hz) ▸ hC _ (mem_insert_self _ _))
  · have e := card_filter_add_card_filter_not (s := A.offDiag) fun x => D (0, 0) x.1 x.2 = 0
    rw [offDiag_card, hcA] at e
    have h1 := (card_le_card hsub).trans (card_insert_le _ _)
    have h2 := mul_card_image_le_card (f := fun x => T (0, 0) x.1 x.2)
      (A.offDiag.filter fun x => ¬ D (0, 0) x.1 x.2 = 0) 2 (fun C hC => by
        obtain ⟨⟨y, z⟩, hyz, rfl⟩ := mem_image.1 hC
        simp only [mem_filter, mem_offDiag] at hyz
        have hD : D (0, 0) z y ≠ 0 := fun h => hyz.2 (by simp only [D] at h ⊢; linarith)
        exact one_lt_card.2 ⟨(y, z), mem_filter.2 ⟨mem_filter.2 ⟨mem_offDiag.2 hyz.1, hyz.2⟩, rfl⟩,
          (z, y), mem_filter.2 ⟨mem_filter.2 ⟨mem_offDiag.2 ⟨hyz.1.2.1, hyz.1.1, hyz.1.2.2.symm⟩, hD⟩,
            U3 hD (To hD).1 (To hD).2.1 (To hD).2.2 (To hyz.2).1 (To hyz.2).2.2 (To hyz.2).2.1⟩,
          fun e => hyz.1.2.2 (congrArg Prod.fst e)⟩)
    have h3 : 2 * ((n - 1) / 2) ≤ (A.offDiag.filter fun x => D (0, 0) x.1 x.2 = 0).card := by
      rw [← card_range (2 * ((n - 1) / 2)), ← card_image_of_injective (range (2 * ((n - 1) / 2)))
        (f := fun j => (vv j, -vv j)) fun j k e => v2 (congrArg Prod.fst e)]
      refine card_le_card fun x hx => ?_
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
      rw [mem_range] at hj
      obtain ⟨k, hk, e⟩ := v4 hj
      rw [hAd]
      exact mem_filter.2 ⟨mem_offDiag.2 ⟨mem_image.2 ⟨j, mem_range.2 (by omega), rfl⟩,
        mem_image.2 ⟨k, mem_range.2 hk, e⟩, v3 j⟩, by simp [D]; ring⟩
    rw [W] at h1
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L893 (via LTS Wiki)
abbrev V := EuclideanSpace ℝ (Fin 2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L895 (via LTS Wiki)
def tp (x : V) : ℝ × ℝ := (x 0, x 1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L897 (via LTS Wiki)
noncomputable def op (p : ℝ × ℝ) : V := !₂[p.1, p.2]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L899 (via LTS Wiki)
theorem tpop (p : ℝ × ℝ) : tp (op p) = p := by simp [tp, op]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L901 (via LTS Wiki)
theorem tpi : Function.Injective tp := fun x y h => by
  simp only [tp, Prod.mk.injEq] at h
  ext i
  fin_cases i
  exacts [h.1, h.2]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L907 (via LTS Wiki)
theorem dsq (x y : V) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L912 (via LTS Wiki)
theorem sph {x : V} (h : O C (tp x)) :
    dist x (op (-C.1 / 2, -C.2.1 / 2)) = √(C.1 ^ 2 / 4 + C.2.1 ^ 2 / 4 - C.2.2) := by
  rw [← Real.sqrt_sq dist_nonneg, dsq]
  congr 1
  simp only [O, tp] at h
  simp [op]
  linarith

variable {S : Finset (V)}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L922 (via LTS Wiki)
theorem b1 (h : ∃ a b, a ≠ b ∧ ∀ p ∈ S.image tp, D a b p = 0) :
    Collinear ℝ (S : Set (V)) := by
  obtain ⟨a, b, hab, h⟩ := h
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨op a, op b - op a, fun p hp => ⟨((p 0 - a.1) * (b.1 - a.1) + (p 1 - a.2) * (b.2 - a.2)) /
    ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2), ?_⟩⟩
  have hd := h _ (mem_image_of_mem tp hp)
  have h0 := sq0 hab
  simp only [D, tp] at hd
  ext i
  fin_cases i <;> simp [op] <;> field_simp <;> first
    | linear_combination (b.2 - a.2) * hd
    | linear_combination -(b.2 - a.2) * hd
    | linear_combination (b.1 - a.1) * hd

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L937 (via LTS Wiki)
theorem b2 (h : Collinear ℝ (S : Set (V))) {x y z : V}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) : D (tp x) (tp y) (tp z) = 0 := by
  obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).1 h
  obtain ⟨r1, rfl⟩ := hv x hx
  obtain ⟨r2, rfl⟩ := hv y hy
  obtain ⟨r3, rfl⟩ := hv z hz
  simp [D, tp]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L946 (via LTS Wiki)
theorem b3 (h : EuclideanGeometry.Cospherical (S : Set (V))) :
    ∃ C, ∀ p ∈ S.image tp, O C p := by
  obtain ⟨c, r, hr⟩ := h
  refine ⟨(-2 * c 0, -2 * c 1, c 0 ^ 2 + c 1 ^ 2 - r ^ 2), fun p hp => ?_⟩
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
  have := dsq x c
  rw [hr x hx] at this
  simp only [O, tp]
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L956 (via LTS Wiki)
theorem b4 (h : ∃ C, ∀ p ∈ S.image tp, O C p) :
    EuclideanGeometry.Cospherical (S : Set (V)) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨_, _, fun p hp => sph (hC _ (mem_image_of_mem tp hp))⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L961 (via LTS Wiki)
theorem b5 : Erdos506.numCircles (S : Set (V)) = (dt (S.image tp)).card := by
  unfold Erdos506.numCircles
  have hfin : ∀ s : EuclideanGeometry.Sphere (V),
      {p ∈ (S : Set (V)) | p ∈ s}.Finite :=
    fun s => S.finite_toSet.subset (Set.sep_subset _ _)
  have hon : ∀ {s : EuclideanGeometry.Sphere (V)} {x}, x ∈ s →
      O (-2 * s.center 0, -2 * s.center 1, s.center 0 ^ 2 + s.center 1 ^ 2 - s.radius ^ 2) (tp x) :=
    fun {s x} hx => by
      have := dsq x s.center
      rw [EuclideanGeometry.mem_sphere.1 hx] at this
      simp only [O, tp]
      linarith
  rw [← Set.ncard_coe_finset, ← Set.InjOn.ncard_image (f := fun s :
    EuclideanGeometry.Sphere (V) =>
      (-2 * s.center 0, -2 * s.center 1, s.center 0 ^ 2 + s.center 1 ^ 2 - s.radius ^ 2))]
  · congr 1
    ext C
    simp only [Set.mem_image, Set.mem_ofPred_eq, mem_coe, md]
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := (Set.two_lt_ncard_iff (hfin s)).1 hs
      exact ⟨_, mem_image_of_mem tp ha.1, _, mem_image_of_mem tp hb.1, _, mem_image_of_mem tp hc.1,
        N3 (tpi.ne hab) (tpi.ne hac) (tpi.ne hbc) (hon ha.2) (hon hb.2) (hon hc.2),
        hon ha.2, hon hb.2, hon hc.2⟩
    · rintro ⟨a, ha, b, hb, c, hc, hD, h1, h2, h3⟩
      obtain ⟨a, ka, rfl⟩ := mem_image.1 ha
      obtain ⟨b, kb, rfl⟩ := mem_image.1 hb
      obtain ⟨c, kc, rfl⟩ := mem_image.1 hc
      have hv : 0 ≤ C.1 ^ 2 / 4 + C.2.1 ^ 2 / 4 - C.2.2 := by
        simp only [O, tp] at h1
        nlinarith [sq_nonneg (a 0 + C.1 / 2), sq_nonneg (a 1 + C.2.1 / 2)]
      refine ⟨⟨op (-C.1 / 2, -C.2.1 / 2), √(C.1 ^ 2 / 4 + C.2.1 ^ 2 / 4 - C.2.2)⟩,
        (Set.two_lt_ncard_iff (hfin _)).2 ⟨a, b, c, ⟨ka, sph h1⟩, ⟨kb, sph h2⟩, ⟨kc, sph h3⟩,
          fun e => hD (by rw [e]; simp [D]), fun e => hD (by rw [e]; unfold D; ring),
          fun e => hD (by rw [e]; unfold D; ring)⟩, ?_⟩
      simp only [op, Real.sq_sqrt hv]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
  · intro s hs t ht e
    simp only [Prod.mk.injEq] at e
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (show {p ∈ (S : Set _) | p ∈ s}.ncard ≠ 0 by
      have : 3 ≤ {p ∈ (S : Set _) | p ∈ s}.ncard := hs
      omega)
    obtain ⟨y, hy⟩ := Set.nonempty_of_ncard_ne_zero (show {p ∈ (S : Set _) | p ∈ t}.ncard ≠ 0 by
      have : 3 ≤ {p ∈ (S : Set _) | p ∈ t}.ncard := ht
      omega)
    have h0 : s.center 0 = t.center 0 := by linarith [e.1]
    have h1 : s.center 1 = t.center 1 := by linarith [e.2.1]
    refine EuclideanGeometry.Sphere.ext (by ext i; fin_cases i; exacts [h0, h1])
      ((sq_eq_sq₀ ?_ ?_).1 (by rw [h0, h1] at e; linarith [e.2.2]))
    · rw [← EuclideanGeometry.mem_sphere.1 hx.2]
      exact dist_nonneg
    · rw [← EuclideanGeometry.mem_sphere.1 hy.2]
      exact dist_nonneg

end E

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.large_n.lean#L1017 (via LTS Wiki)
lemma circleLarge (n : ℕ) (hn : 393 < n) :
    IsLeast { k : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
        P.card = n ∧ ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) ∧ ¬ EuclideanGeometry.Cospherical (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        Erdos506.numCircles (P : Set (EuclideanSpace ℝ (Fin 2))) = k }
      ((n - 1).choose 2 + 1 - (n - 1) / 2) := by
  constructor
  · obtain ⟨Q, hc, ⟨x, hx, y, hy, z, hz, hD⟩, hcs, hle⟩ := E.UP (show 4 ≤ n by omega)
    have hQ : (Q.image E.op).image E.tp = Q := by
      rw [image_image]
      simp [Function.comp_def, E.tpop]
    have hlb := E.LBd (P := Q) (by omega) (fun ⟨a, b, hab, h⟩ => by
      by_cases e : x = y
      · exact hD (by rw [e]; simp [E.D])
      · exact hD ((E.LU hab e (h x hx) (h y hy)).1 (h z hz))) hcs
    refine ⟨Q.image E.op, ?_, fun h => hD ?_, fun h => hcs (hQ ▸ E.b3 h), ?_⟩
    · rw [card_image_of_injective _ (Function.LeftInverse.injective E.tpop), hc]
    · have := E.b2 h (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) (mem_image_of_mem _ hz)
      simpa [E.tpop] using this
    · rw [E.b5, hQ]
      rw [hc] at hlb
      show _ = (n - 1).choose 2 + 1 - (n - 1) / 2
      rw [Nat.choose_two_right, Nat.mul_sub_one] at hlb ⊢
      omega
  · rintro k ⟨P, hc, hl, hs, rfl⟩
    rw [E.b5]
    have := E.LBd (P := P.image E.tp) (by rw [card_image_of_injective _ E.tpi]; omega)
      (fun h => hl (E.b1 h)) (fun h => hs (E.b4 h))
    rwa [card_image_of_injective _ E.tpi, hc] at this
end


/-
# A finite algebraic formula for the minimum in Erdős 506

The operations required are arithmetic, determinants, univariate real root
isolation, equality tests on real algebraic numbers and finite sums/products.
The matrices are very large. This formula is intended for exactness, not speed.

For a nonnegative polynomial F we sample its zero locus using the stationary
equations of (1-t) F + t ∑ xᵢ^(d+1)/(d+1). Multiplying the equations by
monomials gives a square matrix for each coordinate. Its determinant is
nonzero by specialization at t=1. Taking the lowest nonvanishing coefficient
in t produces a univariate polynomial. Compactness shows that the product
of these finite root lists contains a zero whenever F has one.
-/

noncomputable section
namespace Grid506
open MvPolynomial Filter Topology
open scoped Polynomial

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L23 (via LTS Wiki)
abbrev Bi := Polynomial (Polynomial ℝ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L25 (via LTS Wiki)
def atPair (t z : ℝ) : Bi →+* ℝ :=
  Polynomial.eval₂RingHom (Polynomial.evalRingHom z) t

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L28 (via LTS Wiki)
@[simp] lemma atPair_C (t z : ℝ) (a : Polynomial ℝ) :
    atPair t z (Polynomial.C a) = a.eval z := by
  simp [atPair]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L32 (via LTS Wiki)
@[simp] lemma atPair_X (t z : ℝ) : atPair t z Polynomial.X = t := by
  simp [atPair]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L35 (via LTS Wiki)
lemma pass (p : Bi) {t z : ℕ → ℝ} {a : ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 a)) :
    Tendsto (fun n => atPair (t n) (z n) p) atTop (𝓝 (atPair 0 a p)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | monomial m c =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, atPair_C, atPair_X]
    exact ((c.continuous.tendsto a).comp hz).mul (ht.pow m)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L44 (via LTS Wiki)
lemma limit_root (p : Bi) (hp : p ≠ 0) {t z : ℕ → ℝ} {a : ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 a))
    (hn : ∀ n, t n ≠ 0) (h : ∀ n, atPair (t n) (z n) p = 0) :
    a ∈ p.trailingCoeff.roots.toFinset := by
  obtain ⟨q,hq⟩ : Polynomial.X ^ p.natTrailingDegree ∣ p :=
    Polynomial.X_pow_dvd_iff.mpr fun _ hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have eq : p.trailingCoeff = q.coeff 0 := by
    change p.coeff p.natTrailingDegree = _
    exact (congrArg (fun r : Bi => r.coeff p.natTrailingDegree) hq).trans
      (by simpa only [zero_add] using Polynomial.coeff_X_pow_mul q p.natTrailingDegree 0)
  have hqz : ∀ n, atPair (t n) (z n) q = 0 := by
    intro n
    have he := h n
    rw [hq, map_mul, map_pow, atPair_X] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (hn n))
  have hlim := pass q ht hz
  simp only [hqz] at hlim
  have e : atPair 0 a q = 0 := tendsto_nhds_unique hlim tendsto_const_nhds
  rw [Multiset.mem_toFinset, Polynomial.mem_roots
    (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hp), Polynomial.IsRoot, eq]
  have E := congrArg (atPair 0 a) (Polynomial.X_mul_divX_add q)
  simpa only [map_add, map_mul, atPair_X, zero_mul, zero_add, atPair_C, e] using E

variable {σ : Type} [Fintype σ]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L69 (via LTS Wiki)
def bound (p : MvPolynomial σ ℝ) : ℕ :=
  2 * (Finset.univ.sup fun i => (pderiv i p).totalDegree) + 1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L72 (via LTS Wiki)
def cap (p : MvPolynomial σ ℝ) := Fintype.card σ * bound p + 1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L74 (via LTS Wiki)
def mons (p : MvPolynomial σ ℝ) : Finset (σ →₀ ℕ) :=
  (Finsupp.finite_of_degree_le (σ := σ) (cap p)).toFinset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L77 (via LTS Wiki)
abbrev Idx (p : MvPolynomial σ ℝ) := ↥(mons p)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L79 (via LTS Wiki)
lemma mem_mons {p : MvPolynomial σ ℝ} {m : σ →₀ ℕ} :
    m ∈ mons p ↔ m.degree ≤ cap p := Set.Finite.mem_toFinset _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L82 (via LTS Wiki)
def mono (m : σ →₀ ℕ) : MvPolynomial σ ℝ := monomial m 1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L84 (via LTS Wiki)
lemma expand (p q : MvPolynomial σ ℝ) (hq : q.totalDegree ≤ cap p) (x : σ → ℝ) :
    ∑ m : Idx p, q.coeff m.val * eval x (mono m.val) = eval x q := by
  classical
  rw [Finset.sum_coe_sort (mons p) (fun m => q.coeff m * eval x (mono m))]
  have hs : q.support ⊆ mons p := fun m hm => mem_mons.mpr ((le_totalDegree hm).trans hq)
  rw [← Finset.sum_subset hs (fun m _ hm => by
    rw [notMem_support_iff.mp hm, zero_mul])]
  conv_rhs => rw [q.as_sum, map_sum]
  exact Finset.sum_congr rfl fun m _ => by simp [mono, eval_monomial]

variable [LinearOrder σ]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L96 (via LTS Wiki)
def divisorsOf (p : MvPolynomial σ ℝ) (m : σ →₀ ℕ) :=
  Finset.univ.filter (fun i => bound p ≤ m i)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L99 (via LTS Wiki)
def row (p : MvPolynomial σ ℝ) (j : σ) (m : Idx p) :
    Bi × MvPolynomial σ ℝ :=
  if h : (divisorsOf p m.val).Nonempty then
    let i := (divisorsOf p m.val).min' h
    (Polynomial.X, mono (m.val - Finsupp.single i (bound p)) * pderiv i p)
  else
    (Polynomial.C Polynomial.X, -(mono m.val * X j))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L107 (via LTS Wiki)
def mat (p : MvPolynomial σ ℝ) (j : σ) : Matrix (Idx p) (Idx p) Bi :=
  Matrix.of fun m l =>
    (if m = l then (row p j m).1 else 0) +
    (1 - Polynomial.X) * Polynomial.C (Polynomial.C ((row p j m).2.coeff l.val))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L112 (via LTS Wiki)
lemma regular (p : MvPolynomial σ ℝ) (j : σ) : (mat p j).det ≠ 0 := by
  have H : (atPair 1 1).mapMatrix (mat p j) = 1 := by
    ext m l
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, mat, Matrix.of_apply,
      map_add, map_mul, map_sub, map_one, atPair_X, sub_self, zero_mul, add_zero,
      Matrix.one_apply]
    by_cases e : m = l
    · rw [if_pos e, if_pos e]
      unfold row
      split <;> simp
    · simp [e]
  intro h
  have h' := congrArg (atPair 1 1) h
  rw [RingHom.map_det, H, Matrix.det_one, map_zero] at h'
  exact one_ne_zero h'

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L128 (via LTS Wiki)
def Crit (p : MvPolynomial σ ℝ) (t : ℝ) (x : σ → ℝ) : Prop :=
  ∀ i, (1 - t) * eval x (pderiv i p) + t * x i ^ bound p = 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L131 (via LTS Wiki)
lemma row_ok (p : MvPolynomial σ ℝ) (j : σ) (m : Idx p)
    (t : ℝ) (x : σ → ℝ) (hx : Crit p t x) :
    (row p j m).2.totalDegree ≤ cap p ∧
    atPair t ((1-t)*x j) (row p j m).1 * eval x (mono m.val) +
      (1-t) * eval x (row p j m).2 = 0 := by
  unfold row
  split
  next h =>
    let i := (divisorsOf p m.val).min' h
    let r := m.val - Finsupp.single i (bound p)
    have hi : bound p ≤ m.val i :=
      (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
    have e : r + Finsupp.single i (bound p) = m.val :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
    change (mono r * pderiv i p).totalDegree ≤ _ ∧ _
    constructor
    · refine (totalDegree_mul _ _).trans ?_
      have hr : (mono r).totalDegree = r.degree := totalDegree_monomial r one_ne_zero
      have hd : (pderiv i p).totalDegree ≤ bound p := by
        have hh := Finset.le_sup (f := fun k => (pderiv k p).totalDegree)
          (Finset.mem_univ i)
        unfold bound
        omega
      rw [hr]
      have hdeg := congrArg Finsupp.degree e
      rw [map_add, Finsupp.degree_single] at hdeg
      exact (Nat.add_le_add_left hd _).trans (hdeg.le.trans (mem_mons.mp m.property))
    · have hm : mono m.val = mono r * X i ^ bound p := by
        rw [← e, mono, mono, X_pow_eq_monomial, monomial_mul, one_mul]
      change atPair t _ Polynomial.X * eval x (mono m.val) +
        (1-t) * eval x (mono r * pderiv i p) = 0
      rw [hm, atPair_X, map_mul, map_pow, eval_X, map_mul]
      linear_combination eval x (mono r) * hx i
  next h =>
    have hd : m.val.degree ≤ Fintype.card σ * bound p := by
      rw [Finsupp.degree_eq_sum]
      calc
        _ ≤ ∑ _i : σ, bound p := Finset.sum_le_sum fun i _ => by
          by_contra! he
          exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.le⟩⟩
        _ = _ := by simp
    constructor
    · change (-(mono m.val * X j)).totalDegree ≤ _
      rw [totalDegree_neg]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, show (mono m.val).totalDegree = m.val.degree from
        totalDegree_monomial m.val one_ne_zero]
      exact Nat.add_le_add_right hd _
    · simp only [atPair_C, Polynomial.eval_X, map_neg, map_mul, eval_X]
      ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L182 (via LTS Wiki)
lemma singular (p : MvPolynomial σ ℝ) (j : σ) (t : ℝ) (x : σ → ℝ)
    (hx : Crit p t x) : atPair t ((1-t)*x j) (mat p j).det = 0 := by
  let v : Idx p → ℝ := fun m => eval x (mono m.val)
  have hv : v ≠ 0 := by
    intro h
    have e := congrFun h ⟨0, mem_mons.mpr (by simp)⟩
    simp [v, mono, eval_monomial] at e
  rw [RingHom.map_det]
  by_contra h
  apply hv
  apply Matrix.eq_zero_of_mulVec_eq_zero h
  ext m
  obtain ⟨hd, he⟩ := row_ok p j m t x hx
  simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply,
    mat, Matrix.of_apply, map_add, map_mul, map_sub, map_one, atPair_X, atPair_C,
    Polynomial.eval_C, apply_ite (atPair t ((1-t)*x j)), map_zero, add_mul, ite_mul,
    zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Pi.zero_apply, v, mul_assoc, ← Finset.mul_sum]
  rw [expand p _ hd]
  exact he


omit [Fintype σ] in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L205 (via LTS Wiki)
lemma slice (q : MvPolynomial σ ℝ) (x : σ → ℝ) (i : σ) :
    HasDerivAt (fun u : ℝ => eval (Function.update x i u) q)
      (eval x (pderiv i q)) (x i) := by
  induction q using MvPolynomial.induction_on with
  | C a => simpa only [eval_C, pderiv_C, map_zero] using hasDerivAt_const (x i) a
  | add a b ha hb => simpa only [map_add] using ha.fun_add hb
  | mul_X q j h =>
    have hj : HasDerivAt (fun u : ℝ => Function.update x i u j)
        (eval x (pderiv i (X j))) (x i) := by
      by_cases he : j = i
      · subst j
        simpa using hasDerivAt_id' (x i)
      · simpa [he, Function.update_of_ne he, pderiv_X_of_ne he] using
          hasDerivAt_const (x i) (x j)
    simpa only [pderiv_mul, map_add, map_mul, eval_X, Function.update_eq_self,
      mul_comm, add_comm] using h.fun_mul hj

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L222 (via LTS Wiki)
def penalty (p : MvPolynomial σ ℝ) : MvPolynomial σ ℝ :=
  ∑ i : σ, X i ^ (bound p + 1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L225 (via LTS Wiki)
def region (p : MvPolynomial σ ℝ) (b : σ → ℝ) :=
  {x : σ → ℝ | eval x (penalty p) ≤ eval b (penalty p)}

omit [LinearOrder σ] in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L229 (via LTS Wiki)
lemma compact_region (p : MvPolynomial σ ℝ) (b : σ → ℝ) :
    IsCompact (region p b) := by
  let R := max 1 (eval b (penalty p))
  refine (isCompact_Icc (a := fun _ : σ => -R) (b := fun _ : σ => R)).of_isClosed_subset
    (isClosed_le (continuous_eval (penalty p)) continuous_const) ?_
  intro x hx
  have he : Even (bound p + 1) := by
    unfold bound
    exact ⟨(Finset.univ.sup fun i => (pderiv i p).totalDegree) + 1, by ring⟩
  have ha (i : σ) : |x i| ≤ R := by
    rcases le_total |x i| 1 with h | h
    · exact h.trans (le_max_left _ _)
    refine (le_self_pow₀ h (Nat.succ_ne_zero (bound p))).trans ?_
    rw [he.pow_abs]
    refine le_trans ?_ ((show eval x (penalty p) ≤ _ from hx).trans (le_max_right _ _))
    simp only [penalty, map_sum, map_pow, eval_X]
    exact Finset.single_le_sum (f := fun j => x j ^ (bound p + 1))
      (fun _ _ => he.pow_nonneg _) (Finset.mem_univ i)
  exact ⟨fun i => (abs_le.mp (ha i)).1, fun i => (abs_le.mp (ha i)).2⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L249 (via LTS Wiki)
lemma min_crit (p : MvPolynomial σ ℝ) (b : σ → ℝ) (hb : eval b p = 0)
    (hp : ∀ x, 0 ≤ eval x p) (t : ℝ) (ht : t ∈ Set.Ioc (0:ℝ) 1) :
    ∃ x ∈ region p b, Crit p t x ∧
      (1-t) * ((bound p : ℝ)+1) * eval x p + t * eval x (penalty p) ≤
        t * eval b (penalty p) := by
  let q := C ((1-t) * ((bound p : ℝ)+1)) * p + C t * penalty p
  have H (y : σ → ℝ) : eval y q =
      (1-t) * ((bound p : ℝ)+1) * eval y p + t * eval y (penalty p) := by
    simp only [q, map_add, map_mul, eval_C]
  have HB : b ∈ region p b := by exact le_refl (eval b (penalty p))
  obtain ⟨x,hx,hm⟩ := (compact_region p b).exists_isMinOn ⟨b,HB⟩
    (continuous_eval q).continuousOn
  have hxb : eval x q ≤ t * eval b (penalty p) := by
    simpa only [H, hb, mul_zero, zero_add] using (show eval x q ≤ eval b q from hm HB)
  have glob (y : σ → ℝ) : eval x q ≤ eval y q := by
    by_cases hy : y ∈ region p b
    · exact hm hy
    have hle : eval b (penalty p) ≤ eval y (penalty p) := le_of_not_ge hy
    rw [H y]
    exact (hxb.trans (mul_le_mul_of_nonneg_left hle ht.1.le)).trans
      (le_add_of_nonneg_left (mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.2)
        (by positivity)) (hp y)))
  refine ⟨x, hx, ?_, by rwa [← H]⟩
  intro i
  have loc : IsLocalMin (fun u : ℝ => eval (Function.update x i u) q) (x i) := by
    apply Filter.Eventually.of_forall
    intro u
    simpa only [Function.update_eq_self] using glob (Function.update x i u)
  have hz := loc.hasDerivAt_eq_zero (slice q x i)
  have hp' : eval x (pderiv i (penalty p)) = ((bound p : ℝ) + 1) * x i ^ bound p := by
    rw [penalty, map_sum, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp only [pderiv_pow, pderiv_X_of_ne hji, mul_zero]
    · simp
  unfold q at hz
  rw [map_add, pderiv_C_mul, pderiv_C_mul, map_add, map_mul, eval_C, map_mul, eval_C, hp'] at hz
  apply (mul_eq_zero.mp (show ((bound p : ℝ)+1) *
    ((1-t) * eval x (pderiv i p) + t * x i ^ bound p) = 0 by
      linear_combination hz)).resolve_left
  positivity

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L291 (via LTS Wiki)
def grid (p : MvPolynomial σ ℝ) : Finset (σ → ℝ) :=
  Fintype.piFinset fun j => (mat p j).det.trailingCoeff.roots.toFinset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L294 (via LTS Wiki)
lemma sample (p : MvPolynomial σ ℝ) (hp : ∀ x, 0 ≤ eval x p)
    (b : σ → ℝ) (hb : eval b p = 0) :
    ∃ x ∈ grid p, eval x p = 0 := by
  let t : ℕ → ℝ := fun n => 1 / ((n:ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hi (n : ℕ) : t n ∈ Set.Ioc (0:ℝ) 1 := by
    unfold t
    exact ⟨by positivity, div_le_one_of_le₀ (by simp) (by positivity)⟩
  choose y hy hc he using fun n => min_crit p b hb hp (t n) (hi n)
  obtain ⟨x,_,f,hf,hx⟩ := (compact_region p b).tendsto_subseq hy
  have ht' := ht.comp hf.tendsto_atTop
  have h1 : Tendsto (fun n => 1 - t (f n)) atTop (𝓝 (1:ℝ)) := by
    simpa only [sub_zero, Function.comp_def] using
      (tendsto_const_nhds (x := (1:ℝ))).sub ht'
  refine ⟨x, Fintype.mem_piFinset.mpr ?_, ?_⟩
  · intro j
    have hz : Tendsto (fun n => (1-t (f n)) * y (f n) j) atTop (𝓝 (x j)) := by
      simpa only [one_mul, Function.comp_def] using h1.mul (tendsto_pi_nhds.mp hx j)
    exact limit_root _ (regular p j) ht' hz (fun n => (hi (f n)).1.ne')
      (fun n => singular p j _ _ (hc (f n)))
  · have H := le_of_tendsto_of_tendsto'
      (((h1.mul_const ((bound p : ℝ)+1)).mul (((continuous_eval p).tendsto x).comp hx)).add
        (ht'.mul (((continuous_eval (penalty p)).tendsto x).comp hx)))
      (ht'.mul_const (eval b (penalty p))) (fun n => he (f n))
    simp only [one_mul, zero_mul, add_zero] at H
    exact le_antisymm (nonpos_of_mul_nonpos_right H (by positivity)) (hp x)

end Grid506
end

/-
The Cartesian circle equations, geometric bridge, and example with one
point off the circle below are excerpts from the local proof of the large-n
variant, proofs/Erdos506.erdos_506.variants.large_n.lean. Its namespace
E506P credits the formal authors at github.com/plby/lean-proofs,
ErdosProblems/Erdos506.lean. The namespace OMA506Bridge is from OMA.
-/
namespace E506P

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L333 (via LTS Wiki)
abbrev Point := ℝ × ℝ

/-- Twice the signed area of the triangle `a b c`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L336 (via LTS Wiki)
def det (a b c : Point) : ℝ :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- Three points are collinear precisely when their signed-area determinant
vanishes. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L341 (via LTS Wiki)
def Collinear (a b c : Point) : Prop := det a b c = 0

/-- Three points are non-collinear.  This condition already implies that the
three points are pairwise distinct. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L345 (via LTS Wiki)
def Noncollinear (a b c : Point) : Prop := det a b c ≠ 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L347 (via LTS Wiki)
@[simp] lemma collinear_iff_det_eq_zero (a b c : Point) :
    Collinear a b c ↔ det a b c = 0 := Iff.rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L350 (via LTS Wiki)
@[simp] lemma noncollinear_iff_det_ne_zero (a b c : Point) :
    Noncollinear a b c ↔ det a b c ≠ 0 := Iff.rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L353 (via LTS Wiki)
lemma noncollinear_ne_left {a b c : Point} (h : Noncollinear a b c) : a ≠ b := by
  intro hab
  subst b
  exact h (by simp [det])

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L358 (via LTS Wiki)
lemma noncollinear_ne_right {a b c : Point} (h : Noncollinear a b c) : a ≠ c := by
  intro hac
  subst c
  exact h (by simp [det])

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L363 (via LTS Wiki)
lemma noncollinear_ne_last {a b c : Point} (h : Noncollinear a b c) : b ≠ c := by
  intro hbc
  subst c
  exact h (by simp [det]; ring)

/-- Coefficients of the monic circle equation
`x² + y² + u*x + v*y + w = 0`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L370 (via LTS Wiki)
structure Circle where
  u : ℝ
  v : ℝ
  w : ℝ

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L375 (via LTS Wiki)
lemma Circle.ext {C D : Circle}
    (hu : C.u = D.u) (hv : C.v = D.v) (hw : C.w = D.w) : C = D := by
  cases C
  cases D
  simp_all

/-- Squared Euclidean norm in coordinate form. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L382 (via LTS Wiki)
def normSq (p : Point) : ℝ := p.1 ^ 2 + p.2 ^ 2

/-- Incidence of a point with a circle equation. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L385 (via LTS Wiki)
def OnCircle (C : Circle) (p : Point) : Prop :=
  normSq p + C.u * p.1 + C.v * p.2 + C.w = 0

/-- The total algebraic formula for the circle through `a`, `b`, and `c`.
Its geometric specification is used only under `Noncollinear a b c`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L390 (via LTS Wiki)
noncomputable def circleThrough (a b c : Point) : Circle :=
  let d := det a b c
  let qab := normSq a - normSq b
  let qac := normSq a - normSq c
  let u := (qab * (c.2 - a.2) - (b.2 - a.2) * qac) / d
  let v := ((b.1 - a.1) * qac - qab * (c.1 - a.1)) / d
  { u := u
    v := v
    w := -normSq a - u * a.1 - v * a.2 }

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L400 (via LTS Wiki)
lemma circleThrough_on_left (a b c : Point) : OnCircle (circleThrough a b c) a := by
  simp [circleThrough, OnCircle]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L403 (via LTS Wiki)
lemma circleThrough_on_middle {a b c : Point} (h : Noncollinear a b c) :
    OnCircle (circleThrough a b c) b := by
  have hd : det a b c ≠ 0 := h
  simp only [circleThrough, OnCircle]
  field_simp [hd]
  simp only [det, normSq] at *
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L411 (via LTS Wiki)
lemma circleThrough_on_right {a b c : Point} (h : Noncollinear a b c) :
    OnCircle (circleThrough a b c) c := by
  have hd : det a b c ≠ 0 := h
  simp only [circleThrough, OnCircle]
  field_simp [hd]
  simp only [det, normSq] at *
  ring

/-- Subtracting two circle equations leaves an affine-linear equation. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L420 (via LTS Wiki)
lemma circle_difference {C D : Circle} {p : Point}
    (hC : OnCircle C p) (hD : OnCircle D p) :
    (C.u - D.u) * p.1 + (C.v - D.v) * p.2 + (C.w - D.w) = 0 := by
  simp only [OnCircle] at hC hD
  linarith

/-- A non-collinear triple determines at most one monic circle equation. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L427 (via LTS Wiki)
lemma circle_eq_of_three {C D : Circle} {a b c : Point}
    (hnc : Noncollinear a b c)
    (hCa : OnCircle C a) (hCb : OnCircle C b) (hCc : OnCircle C c)
    (hDa : OnCircle D a) (hDb : OnCircle D b) (hDc : OnCircle D c) : C = D := by
  have ha := circle_difference hCa hDa
  have hb := circle_difference hCb hDb
  have hc := circle_difference hCc hDc
  have hd : det a b c ≠ 0 := hnc
  let U := C.u - D.u
  let V := C.v - D.v
  let W := C.w - D.w
  have hba : U * (b.1 - a.1) + V * (b.2 - a.2) = 0 := by
    dsimp [U, V, W] at *
    linarith
  have hca : U * (c.1 - a.1) + V * (c.2 - a.2) = 0 := by
    dsimp [U, V, W] at *
    linarith
  have hUdet : U * det a b c = 0 := by
    calc
      U * det a b c =
          (U * (b.1 - a.1)) * (c.2 - a.2) -
            (U * (c.1 - a.1)) * (b.2 - a.2) := by
              simp only [det]
              ring
      _ = (-V * (b.2 - a.2)) * (c.2 - a.2) -
            (-V * (c.2 - a.2)) * (b.2 - a.2) := by
              rw [show U * (b.1 - a.1) = -V * (b.2 - a.2) by linarith,
                show U * (c.1 - a.1) = -V * (c.2 - a.2) by linarith]
      _ = 0 := by ring
  have hVdet : V * det a b c = 0 := by
    calc
      V * det a b c =
          (b.1 - a.1) * (V * (c.2 - a.2)) -
            (c.1 - a.1) * (V * (b.2 - a.2)) := by
              simp only [det]
              ring
      _ = (b.1 - a.1) * (-U * (c.1 - a.1)) -
            (c.1 - a.1) * (-U * (b.1 - a.1)) := by
              rw [show V * (c.2 - a.2) = -U * (c.1 - a.1) by linarith,
                show V * (b.2 - a.2) = -U * (b.1 - a.1) by linarith]
      _ = 0 := by ring
  have hU : U = 0 := (mul_eq_zero.mp hUdet).resolve_right hd
  have hV : V = 0 := (mul_eq_zero.mp hVdet).resolve_right hd
  have hu : C.u = D.u := sub_eq_zero.mp hU
  have hv : C.v = D.v := sub_eq_zero.mp hV
  apply Circle.ext hu hv
  have hw0 : C.w - D.w = 0 := by
    simpa [hu, hv] using ha
  exact sub_eq_zero.mp hw0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L477 (via LTS Wiki)
lemma circleThrough_eq_of_on {C : Circle} {a b c : Point}
    (hnc : Noncollinear a b c)
    (ha : OnCircle C a) (hb : OnCircle C b) (hc : OnCircle C c) :
    circleThrough a b c = C := by
  exact circle_eq_of_three hnc (circleThrough_on_left a b c)
    (circleThrough_on_middle hnc) (circleThrough_on_right hnc) ha hb hc

/-- Three distinct points on one proper circle equation cannot be collinear.
This is the algebraic form of the fact that a line meets a circle at most
twice. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L487 (via LTS Wiki)
lemma noncollinear_of_onCircle_of_pairwise {C : Circle} {a b c : Point}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : OnCircle C a) (hb : OnCircle C b) (hc : OnCircle C c) :
    Noncollinear a b c := by
  intro hdet
  let dx := b.1 - a.1
  let dy := b.2 - a.2
  let ex := c.1 - a.1
  let ey := c.2 - a.2
  let d2 := dx ^ 2 + dy ^ 2
  let e2 := ex ^ 2 + ey ^ 2
  let de := dx * ex + dy * ey
  let lx := 2 * a.1 + C.u
  let ly := 2 * a.2 + C.v
  have hd2pos : 0 < d2 := by
    have hd2nonneg : 0 ≤ d2 := by
      dsimp [d2]
      positivity
    have hd2ne : d2 ≠ 0 := by
      intro hz
      have hdx : dx = 0 := by
        dsimp [d2] at hz
        nlinarith [sq_nonneg dx, sq_nonneg dy]
      have hdy : dy = 0 := by
        dsimp [d2] at hz
        nlinarith [sq_nonneg dx, sq_nonneg dy]
      apply hab
      apply Prod.ext
      · dsimp [dx] at hdx
        linarith
      · dsimp [dy] at hdy
        linarith
    exact lt_of_le_of_ne hd2nonneg (Ne.symm hd2ne)
  have he2pos : 0 < e2 := by
    have he2nonneg : 0 ≤ e2 := by
      dsimp [e2]
      positivity
    have he2ne : e2 ≠ 0 := by
      intro hz
      have hex : ex = 0 := by
        dsimp [e2] at hz
        nlinarith [sq_nonneg ex, sq_nonneg ey]
      have hey : ey = 0 := by
        dsimp [e2] at hz
        nlinarith [sq_nonneg ex, sq_nonneg ey]
      apply hac
      apply Prod.ext
      · dsimp [ex] at hex
        linarith
      · dsimp [ey] at hey
        linarith
    exact lt_of_le_of_ne he2nonneg (Ne.symm he2ne)
  have hbdiff : lx * dx + ly * dy + d2 = 0 := by
    simp only [OnCircle, normSq] at ha hb
    dsimp [lx, ly, dx, dy, d2]
    nlinarith
  have hcdiff : lx * ex + ly * ey + e2 = 0 := by
    simp only [OnCircle, normSq] at ha hc
    dsimp [lx, ly, ex, ey, e2]
    nlinarith
  have hparallel : dx * ey - dy * ex = 0 := by
    simpa only [det, dx, dy, ex, ey] using hdet
  have hlinearIdentity :
      d2 * (lx * ex + ly * ey) - de * (lx * dx + ly * dy) = 0 := by
    have hid :
        d2 * (lx * ex + ly * ey) - de * (lx * dx + ly * dy) =
          (dx * ey - dy * ex) * (-lx * dy + ly * dx) := by
      dsimp [d2, de]
      ring
    rw [hid, hparallel, zero_mul]
  have hde : de = e2 := by
    have hbd : lx * dx + ly * dy = -d2 := by
      linarith only [hbdiff]
    have hcd : lx * ex + ly * ey = -e2 := by
      linarith only [hcdiff]
    rw [hcd, hbd] at hlinearIdentity
    have hfactor : d2 * (de - e2) = 0 := by
      nlinarith only [hlinearIdentity]
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp hfactor).resolve_left (ne_of_gt hd2pos))
  have hlagrange : d2 * e2 - de ^ 2 = 0 := by
    have hid : d2 * e2 - de ^ 2 = (dx * ey - dy * ex) ^ 2 := by
      dsimp [d2, e2, de]
      ring
    rw [hid, hparallel, zero_pow (by norm_num)]
  have hd2eq : d2 = e2 := by
    rw [hde] at hlagrange
    nlinarith only [hlagrange, he2pos]
  have hsame : (ex - dx) ^ 2 + (ey - dy) ^ 2 = 0 := by
    calc
      (ex - dx) ^ 2 + (ey - dy) ^ 2 = e2 + d2 - 2 * de := by
        dsimp [d2, e2, de]
        ring
      _ = 0 := by rw [hd2eq, hde]; ring
  have hex : ex = dx := by
    have hx2 : (ex - dx) ^ 2 = 0 := by
      nlinarith only [hsame, sq_nonneg (ex - dx), sq_nonneg (ey - dy)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx2)
  have hey : ey = dy := by
    have hy2 : (ey - dy) ^ 2 = 0 := by
      nlinarith only [hsame, sq_nonneg (ex - dx), sq_nonneg (ey - dy)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hy2)
  apply hbc
  apply Prod.ext
  · dsimp [ex, dx] at hex
    linarith
  · dsimp [ey, dy] at hey
    linarith


/-- Ordered non-collinear triples from a finite point set. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L598 (via LTS Wiki)
noncomputable def noncollinearTriples (P : Finset Point) :
    Finset ((Point × Point) × Point) := by
  classical
  exact (((P ×ˢ P) ×ˢ P).filter fun t ↦ Noncollinear t.1.1 t.1.2 t.2)

/-- The finite set of distinct circles determined by `P`.  Taking an image
identifies all orderings and all triples lying on the same circle. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L605 (via LTS Wiki)
noncomputable def determinedCircles (P : Finset Point) : Finset Circle := by
  classical
  exact (noncollinearTriples P).image fun t ↦ circleThrough t.1.1 t.1.2 t.2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L609 (via LTS Wiki)
lemma mem_noncollinearTriples {P : Finset Point} {a b c : Point} :
    ((a, b), c) ∈ noncollinearTriples P ↔
      a ∈ P ∧ b ∈ P ∧ c ∈ P ∧ Noncollinear a b c := by
  simp [noncollinearTriples, and_assoc]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L614 (via LTS Wiki)
lemma mem_determinedCircles {P : Finset Point} {C : Circle} :
    C ∈ determinedCircles P ↔
      ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P,
        Noncollinear a b c ∧
        OnCircle C a ∧ OnCircle C b ∧ OnCircle C c := by
  classical
  constructor
  · intro hC
    rcases Finset.mem_image.mp hC with ⟨⟨⟨a, b⟩, c⟩, habc, rfl⟩
    rw [mem_noncollinearTriples] at habc
    exact ⟨a, habc.1, b, habc.2.1, c, habc.2.2.1, habc.2.2.2,
      circleThrough_on_left a b c, circleThrough_on_middle habc.2.2.2,
      circleThrough_on_right habc.2.2.2⟩
  · rintro ⟨a, ha, b, hb, c, hc, hnc, hCa, hCb, hCc⟩
    apply Finset.mem_image.mpr
    refine ⟨((a, b), c), ?_, ?_⟩
    · exact mem_noncollinearTriples.mpr ⟨ha, hb, hc, hnc⟩
    · exact circleThrough_eq_of_on hnc hCa hCb hCc

/-- A finite point set is contained in one affine line. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L634 (via LTS Wiki)
def ContainedInLine (P : Finset Point) : Prop :=
  ∃ a b : Point, a ≠ b ∧ ∀ p ∈ P, Collinear a b p

/-- A finite point set is contained in one circle equation.  For a
non-collinear set this equation necessarily represents a proper circle. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L639 (via LTS Wiki)
def ContainedInCircle (P : Finset Point) : Prop :=
  ∃ C : Circle, ∀ p ∈ P, OnCircle C p

/-- The exact non-degeneracy condition in the corrected resolution. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L643 (via LTS Wiki)
def Admissible (n : ℕ) (P : Finset Point) : Prop :=
  P.card = n ∧ ¬ ContainedInLine P ∧ ¬ ContainedInCircle P


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L647 (via LTS Wiki)
lemma collinear_iff_slope {a b p : Point} (h : b.1 - a.1 ≠ 0) :
    Collinear a b p ↔
      p.2 - a.2 = (b.2 - a.2) / (b.1 - a.1) * (p.1 - a.1) := by
  simp only [Collinear, det]
  constructor
  · intro hcol
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff h).2
    nlinarith
  · intro hslope
    rw [div_mul_eq_mul_div, eq_div_iff h] at hslope
    nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L660 (via LTS Wiki)
lemma collinear_iff_vertical {a b p : Point} (hfst : b.1 = a.1)
    (hne : a ≠ b) : Collinear a b p ↔ p.1 = a.1 := by
  have hsnd : b.2 - a.2 ≠ 0 := by
    intro hz
    apply hne
    apply Prod.ext hfst.symm
    linarith
  simp only [Collinear, det, hfst, sub_self, zero_mul, zero_sub]
  constructor
  · intro h
    have : p.1 - a.1 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp h)).resolve_left hsnd
    linarith
  · intro h
    rw [h, sub_self, mul_zero, neg_zero]

/-- Two distinct points on the line through another distinct pair determine
the same affine line. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L677 (via LTS Wiki)
lemma collinear_line_unique {a b c d p : Point} (hab : a ≠ b) (hcd : c ≠ d)
    (hc : Collinear a b c) (hd : Collinear a b d) :
    Collinear a b p ↔ Collinear c d p := by
  by_cases hdx : b.1 - a.1 = 0
  · have hba : b.1 = a.1 := sub_eq_zero.mp hdx
    have hc1 : c.1 = a.1 := (collinear_iff_vertical hba hab).mp hc
    have hd1 : d.1 = a.1 := (collinear_iff_vertical hba hab).mp hd
    have hdc : d.1 = c.1 := by rw [hd1, hc1]
    rw [collinear_iff_vertical hba hab,
      collinear_iff_vertical hdc hcd]
    exact ⟨fun h ↦ h.trans hc1.symm, fun h ↦ h.trans hc1⟩
  · have hcp :
        c.2 - a.2 = (b.2 - a.2) / (b.1 - a.1) * (c.1 - a.1) :=
      (collinear_iff_slope hdx).mp hc
    have hdp :
        d.2 - a.2 = (b.2 - a.2) / (b.1 - a.1) * (d.1 - a.1) :=
      (collinear_iff_slope hdx).mp hd
    have hdcx : d.1 - c.1 ≠ 0 := by
      intro hz
      apply hcd
      apply Prod.ext
      · linarith
      · have hdc1 : d.1 = c.1 := by linarith
        rw [hdc1] at hdp
        linarith
    rw [collinear_iff_slope hdx, collinear_iff_slope hdcx]
    have hslope :
        (d.2 - c.2) / (d.1 - c.1) =
          (b.2 - a.2) / (b.1 - a.1) := by
      apply (div_eq_iff hdcx).2
      nlinarith
    rw [hslope]
    constructor <;> intro hp <;> linarith



-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L713 (via LTS Wiki)
def origin : Point := (0, 0)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L715 (via LTS Wiki)
def eastPoint : Point := (1, 0)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L717 (via LTS Wiki)
def unitCircle : Circle := ⟨0, 0, -1⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L719 (via LTS Wiki)
def negPoint (x : Point) : Point := (-x.1, -x.2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L721 (via LTS Wiki)
noncomputable def unitParam (t : ℝ) : Point :=
  ((1 - t ^ 2) / (1 + t ^ 2), (2 * t) / (1 + t ^ 2))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L724 (via LTS Wiki)
@[simp] lemma negPoint_fst (x : Point) : (negPoint x).1 = -x.1 := rfl
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L725 (via LTS Wiki)
@[simp] lemma negPoint_snd (x : Point) : (negPoint x).2 = -x.2 := rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L727 (via LTS Wiki)
lemma negPoint_injective : Function.Injective negPoint := by
  intro x y h
  apply Prod.ext
  · have := congrArg Prod.fst h
    simp only [negPoint_fst] at this
    linarith
  · have := congrArg Prod.snd h
    simp only [negPoint_snd] at this
    linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L737 (via LTS Wiki)
lemma unitParam_on_unitCircle (t : ℝ) : OnCircle unitCircle (unitParam t) := by
  have hd : 1 + t ^ 2 ≠ 0 := ne_of_gt (by positivity)
  simp only [OnCircle, unitCircle, unitParam, normSq]
  field_simp [hd]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L743 (via LTS Wiki)
lemma unitParam_recover (t : ℝ) :
    (unitParam t).2 / (1 + (unitParam t).1) = t := by
  have hd : 1 + t ^ 2 ≠ 0 := ne_of_gt (by positivity)
  simp only [unitParam]
  field_simp [hd]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L750 (via LTS Wiki)
lemma unitParam_injective : Function.Injective unitParam := by
  intro s t h
  have h' := congrArg (fun x : Point ↦ x.2 / (1 + x.1)) h
  simpa only [unitParam_recover] using h'

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L755 (via LTS Wiki)
lemma unitParam_snd_pos {t : ℝ} (ht : 0 < t) : 0 < (unitParam t).2 := by
  simp only [unitParam]
  positivity

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L759 (via LTS Wiki)
lemma unitParam_ne_negPoint_unitParam {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    unitParam s ≠ negPoint (unitParam t) := by
  intro h
  have h' := congrArg Prod.snd h
  have hspos := unitParam_snd_pos hs
  have htpos := unitParam_snd_pos ht
  simp only [negPoint_snd] at h'
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L768 (via LTS Wiki)
lemma eastPoint_ne_unitParam {t : ℝ} (ht : 0 < t) : eastPoint ≠ unitParam t := by
  intro h
  have h' := congrArg Prod.snd h
  have htpos := unitParam_snd_pos ht
  simp only [eastPoint] at h'
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L775 (via LTS Wiki)
lemma eastPoint_ne_negPoint_unitParam {t : ℝ} (ht : 0 < t) :
    eastPoint ≠ negPoint (unitParam t) := by
  intro h
  have h' := congrArg Prod.snd h
  have htpos := unitParam_snd_pos ht
  simp only [eastPoint, negPoint_snd] at h'
  linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L783 (via LTS Wiki)
lemma negPoint_on_unitCircle {x : Point} (hx : OnCircle unitCircle x) :
    OnCircle unitCircle (negPoint x) := by
  simp only [OnCircle, unitCircle, normSq, negPoint]
  simp only [OnCircle, unitCircle, normSq] at hx
  nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L789 (via LTS Wiki)
lemma origin_not_on_unitCircle : ¬ OnCircle unitCircle origin := by
  norm_num [OnCircle, unitCircle, origin, normSq]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L792 (via LTS Wiki)
lemma eastPoint_on_unitCircle : OnCircle unitCircle eastPoint := by
  norm_num [OnCircle, unitCircle, eastPoint, normSq]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L795 (via LTS Wiki)
noncomputable def upperPoints (q : ℕ) : Finset Point := by
  classical
  exact (Finset.range q).image fun i ↦ unitParam ((i + 1 : ℕ) : ℝ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L799 (via LTS Wiki)
noncomputable def lowerPoints (q : ℕ) : Finset Point := by
  classical
  exact (upperPoints q).image negPoint

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L803 (via LTS Wiki)
noncomputable def pairedPoints (q : ℕ) : Finset Point := by
  classical
  exact upperPoints q ∪ lowerPoints q

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L807 (via LTS Wiki)
lemma mem_upperPoints {q : ℕ} {x : Point} :
    x ∈ upperPoints q ↔ ∃ i < q, x = unitParam ((i + 1 : ℕ) : ℝ) := by
  classical
  simp [upperPoints, eq_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L812 (via LTS Wiki)
lemma mem_lowerPoints {q : ℕ} {x : Point} :
    x ∈ lowerPoints q ↔ ∃ i < q, x = negPoint (unitParam ((i + 1 : ℕ) : ℝ)) := by
  classical
  simp only [lowerPoints, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [mem_upperPoints] at hy
    rcases hy with ⟨i, hi, rfl⟩
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨unitParam ((i + 1 : ℕ) : ℝ), mem_upperPoints.mpr ⟨i, hi, rfl⟩, rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L824 (via LTS Wiki)
lemma card_upperPoints (q : ℕ) : (upperPoints q).card = q := by
  classical
  have hinj : Set.InjOn (fun i : ℕ ↦ unitParam ((i + 1 : ℕ) : ℝ))
      (Finset.range q) := by
    intro i hi j hj hij
    have hc : ((i + 1 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) :=
      unitParam_injective hij
    have hc' : i + 1 = j + 1 := Nat.cast_injective hc
    omega
  rw [upperPoints, Finset.card_image_iff.mpr hinj, Finset.card_range]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L835 (via LTS Wiki)
lemma card_lowerPoints (q : ℕ) : (lowerPoints q).card = q := by
  classical
  rw [lowerPoints, Finset.card_image_iff.mpr negPoint_injective.injOn,
    card_upperPoints]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L840 (via LTS Wiki)
lemma upperPoints_disjoint_lowerPoints (q : ℕ) :
    Disjoint (upperPoints q) (lowerPoints q) := by
  classical
  rw [Finset.disjoint_left]
  intro x hxU hxL
  rw [mem_upperPoints] at hxU
  rw [mem_lowerPoints] at hxL
  rcases hxU with ⟨i, hi, rfl⟩
  rcases hxL with ⟨j, hj, hbad⟩
  have hiPos : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) := by positivity
  have hjPos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
  exact unitParam_ne_negPoint_unitParam hiPos hjPos hbad

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L853 (via LTS Wiki)
lemma card_pairedPoints (q : ℕ) : (pairedPoints q).card = 2 * q := by
  classical
  rw [pairedPoints, Finset.card_union_of_disjoint (upperPoints_disjoint_lowerPoints q),
    card_upperPoints, card_lowerPoints]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L859 (via LTS Wiki)
lemma mem_pairedPoints {q : ℕ} {x : Point} :
    x ∈ pairedPoints q ↔ x ∈ upperPoints q ∨ x ∈ lowerPoints q := by
  classical
  simp [pairedPoints]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L864 (via LTS Wiki)
lemma pairedPoints_on_unitCircle {q : ℕ} {x : Point} (hx : x ∈ pairedPoints q) :
    OnCircle unitCircle x := by
  rw [mem_pairedPoints] at hx
  rcases hx with hx | hx
  · rw [mem_upperPoints] at hx
    rcases hx with ⟨i, hi, rfl⟩
    exact unitParam_on_unitCircle _
  · rw [mem_lowerPoints] at hx
    rcases hx with ⟨i, hi, rfl⟩
    exact negPoint_on_unitCircle (unitParam_on_unitCircle _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L875 (via LTS Wiki)
lemma eastPoint_not_mem_pairedPoints (q : ℕ) : eastPoint ∉ pairedPoints q := by
  intro h
  rw [mem_pairedPoints] at h
  rcases h with h | h
  · rw [mem_upperPoints] at h
    rcases h with ⟨i, hi, h⟩
    exact eastPoint_ne_unitParam
      (by positivity : (0 : ℝ) < ((i + 1 : ℕ) : ℝ)) h
  · rw [mem_lowerPoints] at h
    rcases h with ⟨i, hi, h⟩
    exact eastPoint_ne_negPoint_unitParam
      (by positivity : (0 : ℝ) < ((i + 1 : ℕ) : ℝ)) h

/-- `m` explicit unit-circle points: antipodal pairs, plus one extra point
when `m` is odd. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L890 (via LTS Wiki)
noncomputable def sharpBase (m : ℕ) : Finset Point := by
  classical
  exact if m % 2 = 0 then pairedPoints (m / 2)
    else insert eastPoint (pairedPoints (m / 2))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L895 (via LTS Wiki)
lemma card_sharpBase (m : ℕ) : (sharpBase m).card = m := by
  classical
  rw [sharpBase]
  split_ifs with heven
  · rw [card_pairedPoints]
    omega
  · rw [Finset.card_insert_of_notMem (eastPoint_not_mem_pairedPoints _),
      card_pairedPoints]
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L905 (via LTS Wiki)
lemma sharpBase_on_unitCircle {m : ℕ} {x : Point} (hx : x ∈ sharpBase m) :
    OnCircle unitCircle x := by
  classical
  rw [sharpBase] at hx
  split_ifs at hx with heven
  · exact pairedPoints_on_unitCircle hx
  · rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact eastPoint_on_unitCircle
    · exact pairedPoints_on_unitCircle hx

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L916 (via LTS Wiki)
lemma admissible_insert_off_circle
    {A : Finset Point} {G : Circle} {p : Point}
    (hA : ∀ x ∈ A, OnCircle G x) (hp : ¬ OnCircle G p)
    (hcard : 3 ≤ A.card) :
    Admissible (A.card + 1) (insert p A) := by
  classical
  have hpA : p ∉ A := by
    intro hpA
    exact hp (hA p hpA)
  refine ⟨by rw [Finset.card_insert_of_notMem hpA], ?_, ?_⟩
  · rintro ⟨r, s, hrs, hline⟩
    have hthree : 2 < A.card := by omega
    rcases Finset.two_lt_card.mp hthree with
      ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩
    have hnc : Noncollinear x y z := noncollinear_of_onCircle_of_pairwise
      hxy hxz hyz (hA x hx) (hA y hy) (hA z hz)
    have hrx := hline x (Finset.mem_insert_of_mem hx)
    have hry := hline y (Finset.mem_insert_of_mem hy)
    have hrz := hline z (Finset.mem_insert_of_mem hz)
    exact hnc ((collinear_line_unique hrs hxy hrx hry).mp hrz)
  · rintro ⟨D, hD⟩
    have hthree : 2 < A.card := by omega
    rcases Finset.two_lt_card.mp hthree with
      ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩
    have hnc : Noncollinear x y z := noncollinear_of_onCircle_of_pairwise
      hxy hxz hyz (hA x hx) (hA y hy) (hA z hz)
    have hDG : D = G := circle_eq_of_three hnc
      (hD x (Finset.mem_insert_of_mem hx))
      (hD y (Finset.mem_insert_of_mem hy))
      (hD z (Finset.mem_insert_of_mem hz))
      (hA x hx) (hA y hy) (hA z hz)
    exact hp (hDG ▸ hD p (Finset.mem_insert_self p A))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L949 (via LTS Wiki)
noncomputable def sharpConfiguration (n : ℕ) : Finset Point :=
  insert origin (sharpBase (n - 1))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L952 (via LTS Wiki)
lemma sharpConfiguration_admissible {n : ℕ} (hn : 4 ≤ n) :
    Admissible n (sharpConfiguration n) := by
  have h := admissible_insert_off_circle
    (A := sharpBase (n - 1))
    (fun x hx ↦ sharpBase_on_unitCircle hx) origin_not_on_unitCircle
    (by rw [card_sharpBase]; omega)
  rw [card_sharpBase] at h
  have hnsub : n - 1 + 1 = n := by omega
  rw [hnsub] at h
  simpa [sharpConfiguration] using h


end E506P

namespace OMA506Bridge

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L968 (via LTS Wiki)
abbrev E2 := EuclideanSpace ℝ (Fin 2)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L970 (via LTS Wiki)
def toP (x : E2) : E506P.Point := (x 0, x 1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L972 (via LTS Wiki)
noncomputable def ofP (p : E506P.Point) : E2 := !₂[p.1, p.2]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L974 (via LTS Wiki)
lemma toP_ofP (p : E506P.Point) : toP (ofP p) = p := by
  simp [toP, ofP]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L977 (via LTS Wiki)
lemma toP_inj : Function.Injective toP := by
  intro x y h
  simp only [toP, Prod.mk.injEq] at h
  ext i
  fin_cases i
  · exact h.1
  · exact h.2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L985 (via LTS Wiki)
def toPE : E2 ↪ E506P.Point := ⟨toP, toP_inj⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L987 (via LTS Wiki)
lemma dist_sq (x y : E2) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L991 (via LTS Wiki)
lemma mem_map_toPE {P : Finset E2} {x : E2} (hx : x ∈ P) : toP x ∈ P.map toPE :=
  Finset.mem_map_of_mem toPE hx

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L994 (via LTS Wiki)
lemma collinear_of_line {P : Finset E2} (h : E506P.ContainedInLine (P.map toPE)) :
    Collinear ℝ (P : Set E2) := by
  obtain ⟨a, b, hab, hall⟩ := h
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨ofP a, ofP b - ofP a, ?_⟩
  intro p hp
  have hd : E506P.det a b (toP p) = 0 := hall (toP p) (mem_map_toPE hp)
  simp only [E506P.det, toP] at hd
  by_cases h1 : b.1 = a.1
  · have h2 : b.2 - a.2 ≠ 0 := by
      intro h2
      apply hab
      exact Prod.ext h1.symm (by linarith)
    have hp1 : p 0 = a.1 := by
      have : (b.2 - a.2) * (p 0 - a.1) = 0 := by rw [h1] at hd; linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h h2
      · linarith
    refine ⟨(p 1 - a.2) / (b.2 - a.2), ?_⟩
    ext i
    fin_cases i
    · simp [ofP, h1, hp1]
    · simp [ofP]
      field_simp
      ring
  · have h2 : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr h1
    refine ⟨(p 0 - a.1) / (b.1 - a.1), ?_⟩
    ext i
    fin_cases i
    · simp [ofP]
      field_simp
      ring
    · simp [ofP]
      field_simp
      linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1030 (via LTS Wiki)
lemma line_of_collinear {P : Finset E2} (h : Collinear ℝ (P : Set E2)) :
    E506P.ContainedInLine (P.map toPE) := by
  obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).mp h
  by_cases hv0 : v = 0
  · refine ⟨toP p₀, toP p₀ + (1, 0), ?_, ?_⟩
    · intro h0
      have := congrArg Prod.fst h0
      simp at this
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
      obtain ⟨r, hr⟩ := hv p hp
      rw [hv0, smul_zero, zero_vadd] at hr
      subst hr
      show E506P.det (toP p) (toP p + (1, 0)) (toP p) = 0
      simp [E506P.det]
  · refine ⟨toP p₀, toP (v + p₀), ?_, ?_⟩
    · intro h0
      apply hv0
      have h0' := toP_inj h0
      have : v + p₀ - p₀ = p₀ - p₀ := by rw [← h0']
      simpa using this
    · intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
      obtain ⟨r, hr⟩ := hv p hp
      subst hr
      show E506P.det (toP p₀) (toP (v + p₀)) (toP (r • v +ᵥ p₀)) = 0
      simp only [E506P.det, toP, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1059 (via LTS Wiki)
lemma circle_of_cospherical {P : Finset E2} (h : EuclideanGeometry.Cospherical (P : Set E2)) :
    E506P.ContainedInCircle (P.map toPE) := by
  obtain ⟨c, r, hr⟩ := h
  refine ⟨⟨-2 * c 0, -2 * c 1, c 0 ^ 2 + c 1 ^ 2 - r ^ 2⟩, ?_⟩
  intro q hq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hq
  have hd := hr p hp
  have h2 := dist_sq p c
  rw [hd] at h2
  simp only [E506P.OnCircle, E506P.normSq]
  change (p 0) ^ 2 + (p 1) ^ 2 + -2 * c 0 * p 0 + -2 * c 1 * p 1 + (c 0 ^ 2 + c 1 ^ 2 - r ^ 2) = 0
  nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1072 (via LTS Wiki)
lemma cospherical_of_circle {P : Finset E2} (h : E506P.ContainedInCircle (P.map toPE)) :
    EuclideanGeometry.Cospherical (P : Set E2) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨ofP (-C.u / 2, -C.v / 2), Real.sqrt (C.u ^ 2 / 4 + C.v ^ 2 / 4 - C.w), ?_⟩
  intro p hp
  have hon := hC (toP p) (mem_map_toPE hp)
  simp only [E506P.OnCircle, E506P.normSq, toP] at hon
  have h2 := dist_sq p (ofP (-C.u / 2, -C.v / 2))
  have h3 : dist p (ofP (-C.u / 2, -C.v / 2)) ^ 2 = C.u ^ 2 / 4 + C.v ^ 2 / 4 - C.w := by
    rw [h2]
    simp [ofP]
    linarith
  rw [← h3, Real.sqrt_sq dist_nonneg]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1086 (via LTS Wiki)
def φ (s : EuclideanGeometry.Sphere E2) : E506P.Circle :=
  ⟨-2 * s.center 0, -2 * s.center 1, s.center 0 ^ 2 + s.center 1 ^ 2 - s.radius ^ 2⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1089 (via LTS Wiki)
lemma on_φ {s : EuclideanGeometry.Sphere E2} {x : E2} (hx : x ∈ s) :
    E506P.OnCircle (φ s) (toP x) := by
  have hd : dist x s.center = s.radius := EuclideanGeometry.mem_sphere.mp hx
  have h2 := dist_sq x s.center
  rw [hd] at h2
  simp only [E506P.OnCircle, E506P.normSq, φ, toP]
  nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1097 (via LTS Wiki)
lemma φ_injOn : Set.InjOn φ {s | ∃ x, x ∈ s} := by
  rintro s ⟨x, hx⟩ t ⟨y, hy⟩ hst
  have hs0 : 0 ≤ s.radius := by
    rw [← EuclideanGeometry.mem_sphere.mp hx]; exact dist_nonneg
  have ht0 : 0 ≤ t.radius := by
    rw [← EuclideanGeometry.mem_sphere.mp hy]; exact dist_nonneg
  simp only [φ, E506P.Circle.mk.injEq] at hst
  obtain ⟨h1, h2, h3⟩ := hst
  have hc0 : s.center 0 = t.center 0 := by linarith
  have hc1 : s.center 1 = t.center 1 := by linarith
  have hc : s.center = t.center := by
    ext i
    fin_cases i
    · exact hc0
    · exact hc1
  have hr2 : s.radius ^ 2 = t.radius ^ 2 := by rw [hc0, hc1] at h3; linarith
  have hr : s.radius = t.radius := by
    have := (sq_eq_sq₀ hs0 ht0).mp hr2
    exact this
  exact EuclideanGeometry.Sphere.ext hc hr

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1118 (via LTS Wiki)
lemma numCircles_eq (P : Finset E2) :
    Erdos506.numCircles (P : Set E2) = (E506P.determinedCircles (P.map toPE)).card := by
  classical
  unfold Erdos506.numCircles
  set S := {s : EuclideanGeometry.Sphere E2 | 3 ≤ {p ∈ (P : Set E2) | p ∈ s}.ncard} with hS
  have hfin : ∀ s : EuclideanGeometry.Sphere E2, {p ∈ (P : Set E2) | p ∈ s}.Finite :=
    fun s => P.finite_toSet.subset (Set.sep_subset _ _)
  have hsub : S ⊆ {s | ∃ x, x ∈ s} := by
    intro s hs
    have h2 : 2 < {p ∈ (P : Set E2) | p ∈ s}.ncard := hs
    obtain ⟨a, b, c, ha, -, -, -, -, -⟩ := (Set.two_lt_ncard_iff (hfin s)).mp h2
    exact ⟨a, ha.2⟩
  rw [← (φ_injOn.mono hsub).ncard_image, ← Set.ncard_coe_finset]
  congr 1
  ext C
  simp only [Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨s, hs, rfl⟩
    have h2 : 2 < {p ∈ (P : Set E2) | p ∈ s}.ncard := hs
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := (Set.two_lt_ncard_iff (hfin s)).mp h2
    have hab' : toP a ≠ toP b := fun h => hab (toP_inj h)
    have hac' : toP a ≠ toP c := fun h => hac (toP_inj h)
    have hbc' : toP b ≠ toP c := fun h => hbc (toP_inj h)
    have hoa := on_φ ha.2
    have hob := on_φ hb.2
    have hoc := on_φ hc.2
    exact E506P.mem_determinedCircles.mpr
      ⟨toP a, mem_map_toPE ha.1, toP b, mem_map_toPE hb.1, toP c, mem_map_toPE hc.1,
        E506P.noncollinear_of_onCircle_of_pairwise hab' hac' hbc' hoa hob hoc, hoa, hob, hoc⟩
  · intro hC
    obtain ⟨a, ha, b, hb, c, hc, hnc, hCa, hCb, hCc⟩ := E506P.mem_determinedCircles.mp hC
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨c', hc', rfl⟩ := Finset.mem_map.mp hc
    set val := C.u ^ 2 / 4 + C.v ^ 2 / 4 - C.w with hval
    let s : EuclideanGeometry.Sphere E2 := ⟨ofP (-C.u / 2, -C.v / 2), Real.sqrt val⟩
    have hmem : ∀ x : E2, E506P.OnCircle C (toP x) → x ∈ s := by
      intro x hx
      simp only [E506P.OnCircle, E506P.normSq, toP] at hx
      apply EuclideanGeometry.mem_sphere.mpr
      have h2 := dist_sq x (ofP (-C.u / 2, -C.v / 2))
      have h3 : dist x (ofP (-C.u / 2, -C.v / 2)) ^ 2 = val := by
        rw [h2, hval]
        simp [ofP]
        linarith
      show dist x (ofP (-C.u / 2, -C.v / 2)) = Real.sqrt val
      rw [← h3, Real.sqrt_sq dist_nonneg]
    have hval0 : 0 ≤ val := by
      have hCa' : E506P.OnCircle C (toP a') := hCa
      simp only [E506P.OnCircle, E506P.normSq, toP] at hCa'
      rw [hval]
      nlinarith [sq_nonneg (a' 0 + C.u / 2), sq_nonneg (a' 1 + C.v / 2)]
    refine ⟨s, ?_, ?_⟩
    · have hab : a' ≠ b' := fun h => E506P.noncollinear_ne_left hnc (by rw [h])
      have hac : a' ≠ c' := fun h => E506P.noncollinear_ne_right hnc (by rw [h])
      have hbc : b' ≠ c' := fun h => E506P.noncollinear_ne_last hnc (by rw [h])
      have h3 : ({a', b', c'} : Set E2).ncard = 3 := Set.ncard_eq_three.mpr ⟨a', b', c', hab, hac, hbc, rfl⟩
      show 3 ≤ {p ∈ (P : Set E2) | p ∈ s}.ncard
      rw [← h3]
      apply Set.ncard_le_ncard _ (hfin s)
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨ha', hmem _ hCa⟩
      · exact ⟨hb', hmem _ hCb⟩
      · exact ⟨hc', hmem _ hCc⟩
    · apply E506P.Circle.ext
      · simp [φ, s, ofP]
        ring
      · simp [φ, s, ofP]
        ring
      · simp only [φ, s]
        rw [Real.sq_sqrt hval0, hval]
        simp [ofP]
        ring

end OMA506Bridge



noncomputable section
namespace Cover506

open MvPolynomial E506P

/- A slot for the reciprocal, two per point, three per monic equation. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1204 (via LTS Wiki)
abbrev Slots (n k : ℕ) :=
  Option ((Fin n ⊕ Fin n) ⊕ (Fin k ⊕ Fin k ⊕ Fin k))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1207 (via LTS Wiki)
abbrev Poly (n k : ℕ) := MvPolynomial (Slots n k) ℝ
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1208 (via LTS Wiki)
abbrev Triple (n : ℕ) := Fin n × Fin n × Fin n

variable {n k : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1212 (via LTS Wiki)
def pt (x : Slots n k → ℝ) (i : Fin n) : Point :=
  (x (some (.inl (.inl i))), x (some (.inl (.inr i))))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1215 (via LTS Wiki)
def circ (x : Slots n k → ℝ) (j : Fin k) : E506P.Circle :=
  ⟨x (some (.inr (.inl j))), x (some (.inr (.inr (.inl j)))),
    x (some (.inr (.inr (.inr j))))⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1219 (via LTS Wiki)
def pack (p : Fin n → Point) (c : Fin k → E506P.Circle) (u : ℝ) : Slots n k → ℝ
  | none => u
  | some (.inl (.inl i)) => (p i).1
  | some (.inl (.inr i)) => (p i).2
  | some (.inr (.inl j)) => (c j).u
  | some (.inr (.inr (.inl j))) => (c j).v
  | some (.inr (.inr (.inr j))) => (c j).w

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1227 (via LTS Wiki)
def a (i : Fin n) : Poly n k := X (some (.inl (.inl i)))
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1228 (via LTS Wiki)
def b (i : Fin n) : Poly n k := X (some (.inl (.inr i)))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1230 (via LTS Wiki)
def area (t : Triple n) : Poly n k :=
  (a t.2.1 - a t.1) * (b t.2.2 - b t.1) -
  (b t.2.1 - b t.1) * (a t.2.2 - a t.1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1234 (via LTS Wiki)
def power (i : Fin n) (j : Fin k) : Poly n k :=
  a i ^ 2 + b i ^ 2 + X (some (.inr (.inl j))) * a i +
  X (some (.inr (.inr (.inl j)))) * b i + X (some (.inr (.inr (.inr j))))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1238 (via LTS Wiki)
def separation (i l : Fin n) : Poly n k :=
  if i = l then 1 else (a i - a l)^2 + (b i - b l)^2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1241 (via LTS Wiki)
def ss {ι : Type} [Fintype ι] (f : ι → Poly n k) : Poly n k :=
  ∑ i, (f i)^2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1244 (via LTS Wiki)
def guardPoly (n k : ℕ) : Poly n k :=
  (∏ i : Fin n, ∏ l : Fin n, separation i l) *
    ss (fun t : Triple n => area t) *
    ∏ j : Fin k, ss (fun i : Fin n => power i j)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1249 (via LTS Wiki)
def block (t : Triple n) (j : Fin k) : Poly n k :=
  (power t.1 j)^2 + (power t.2.1 j)^2 + (power t.2.2 j)^2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1252 (via LTS Wiki)
def residual (n k : ℕ) : Poly n k :=
  ss (fun t : Triple n => area t * ∏ j : Fin k, block t j)

/-- A system of equations reduced to one nonnegative integer-coefficient
polynomial. The reciprocal enforces the three non-degeneracy conditions. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1257 (via LTS Wiki)
def cost (n k : ℕ) : Poly n k :=
  (X none * guardPoly n k - 1)^2 + residual n k

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1260 (via LTS Wiki)
lemma squares {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    r + s = 0 ↔ r = 0 ∧ s = 0 := by
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨rfl,rfl⟩
    simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1268 (via LTS Wiki)
lemma ss_zero {ι : Type} [Fintype ι] (x : Slots n k → ℝ) (f : ι → Poly n k) :
    eval x (ss f) = 0 ↔ ∀ i, eval x (f i) = 0 := by
  simp only [ss, map_sum, map_pow, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _),
    Finset.mem_univ, forall_true_left, sq_eq_zero_iff]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1273 (via LTS Wiki)
lemma area_zero (x : Slots n k → ℝ) (t : Triple n) :
    eval x (area t) = 0 ↔ E506P.Collinear (pt x t.1) (pt x t.2.1) (pt x t.2.2) := by
  simp only [area, a, b, map_sub, map_mul, eval_X, E506P.Collinear, det, pt]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1277 (via LTS Wiki)
lemma power_zero (x : Slots n k → ℝ) (i : Fin n) (j : Fin k) :
    eval x (power i j) = 0 ↔ OnCircle (circ x j) (pt x i) := by
  simp only [power, a, b, map_add, map_mul, map_pow, eval_X, OnCircle, normSq, pt, circ]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1281 (via LTS Wiki)
lemma sep_zero (x : Slots n k → ℝ) (i l : Fin n) :
    eval x (separation i l) = 0 ↔ i ≠ l ∧ pt x i = pt x l := by
  by_cases h : i = l
  · simp [separation, h]
  · simp only [separation, if_false, map_add, map_pow, map_sub, a, b, eval_X,
      squares (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sub_eq_zero,
      h, ne_eq, not_false_eq_true, true_and, pt, Prod.mk.injEq]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1289 (via LTS Wiki)
lemma block_zero (x : Slots n k → ℝ) (t : Triple n) (j : Fin k) :
    eval x (block t j) = 0 ↔ OnCircle (circ x j) (pt x t.1) ∧
      OnCircle (circ x j) (pt x t.2.1) ∧ OnCircle (circ x j) (pt x t.2.2) := by
  simp only [block, map_add, map_pow,
    squares (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),
    squares (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, power_zero, and_assoc]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1296 (via LTS Wiki)
def Good (p : Fin n → Point) (c : Fin k → E506P.Circle) : Prop :=
  (Function.Injective p ∧ ∃ i l m, Noncollinear (p i) (p l) (p m)) ∧
    ∀ j, ¬ ∀ i, OnCircle (c j) (p i)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1300 (via LTS Wiki)
lemma guard_iff (x : Slots n k → ℝ) :
    eval x (guardPoly n k) ≠ 0 ↔ Good (pt x) (circ x) := by
  simp only [guardPoly, map_mul, map_prod, ne_eq, mul_eq_zero, not_or,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, not_exists, sep_zero,
    ss_zero, area_zero, power_zero, Good]
  refine and_congr (and_congr ?_ ?_) Iff.rfl
  · exact ⟨fun h i l hil => Classical.byContradiction fun e => h i l ⟨e, hil⟩,
      fun h i l he => he.1 (h he.2)⟩
  · simp only [not_forall, Prod.exists, E506P.Collinear, Noncollinear, ne_eq]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1310 (via LTS Wiki)
def Covers (p : Fin n → Point) (c : Fin k → E506P.Circle) : Prop :=
  ∀ i l m, Noncollinear (p i) (p l) (p m) →
    ∃ j, OnCircle (c j) (p i) ∧ OnCircle (c j) (p l) ∧ OnCircle (c j) (p m)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1314 (via LTS Wiki)
lemma res_iff (x : Slots n k → ℝ) :
    eval x (residual n k) = 0 ↔ Covers (pt x) (circ x) := by
  simp only [residual, ss_zero, map_mul, map_prod, mul_eq_zero, area_zero,
    Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, block_zero, Prod.forall,
    Covers, E506P.Collinear, Noncollinear, ne_eq]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => or_iff_not_imp_left

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1321 (via LTS Wiki)
lemma res_pos (x : Slots n k → ℝ) : 0 ≤ eval x (residual n k) := by
  simp only [residual, ss, map_sum, map_pow]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1325 (via LTS Wiki)
lemma cost_iff (x : Slots n k → ℝ) :
    eval x (cost n k) = 0 ↔
    x none * eval x (guardPoly n k) = 1 ∧ Covers (pt x) (circ x) := by
  rw [cost, map_add, map_pow, squares (sq_nonneg _) (res_pos x), sq_eq_zero_iff,
    map_sub, map_mul, eval_X, map_one, sub_eq_zero, res_iff]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1331 (via LTS Wiki)
lemma pack_guard (p : Fin n → Point) (c : Fin k → E506P.Circle) (u : ℝ) :
    eval (pack p c u) (guardPoly n k) = eval (pack p c 0) (guardPoly n k) := by
  simp only [guardPoly, map_prod, ss, map_sum, area, separation,
    power, a, b, map_add, map_mul, map_sub, map_pow, eval_X, apply_ite (eval (pack p c u)), apply_ite (eval (pack p c 0)), map_one, pack]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1336 (via LTS Wiki)
lemma system_iff (n k : ℕ) :
    (∃ x, eval x (cost n k) = 0) ↔
    ∃ (p : Fin n → Point) (c : Fin k → E506P.Circle), Good p c ∧ Covers p c := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨hu,hr⟩ := (cost_iff x).mp h
    exact ⟨pt x, circ x, (guard_iff x).mp (right_ne_zero_of_mul_eq_one hu), hr⟩
  · rintro ⟨p,c,hg,hc⟩
    have hn := (guard_iff (pack p c 0)).mpr hg
    refine ⟨pack p c (eval (pack p c 0) (guardPoly n k))⁻¹, (cost_iff _).mpr ⟨?_,hc⟩⟩
    rw [pack_guard p c (eval (pack p c 0) (guardPoly n k))⁻¹]
    exact inv_mul_cancel₀ hn


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1350 (via LTS Wiki)
lemma plane_iff (hn : 4 ≤ n) (k : ℕ) :
    (∃ x, eval x (cost n k) = 0) ↔
    ∃ P, Admissible n P ∧ (determinedCircles P).card ≤ k := by
  classical
  rw [system_iff]
  constructor
  · rintro ⟨p,c,⟨⟨hp,⟨i,l,m,ht⟩⟩,hoff⟩,hc⟩
    let P := Finset.univ.image p
    have mem (j) : p j ∈ P := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
    refine ⟨P, ⟨?_,?_,?_⟩, ?_⟩
    · unfold P
      rw [Finset.card_image_of_injective _ hp, Finset.card_univ,
        Fintype.card_fin]
    · rintro ⟨u,v,huv,h⟩
      exact ht ((collinear_line_unique huv (noncollinear_ne_left ht)
        (h _ (mem i)) (h _ (mem l))).mp (h _ (mem m)))
    · rintro ⟨D,hD⟩
      obtain ⟨j,ha,hb,hc'⟩ := hc i l m ht
      have e : c j = D := circle_eq_of_three ht ha hb hc'
        (hD _ (mem i)) (hD _ (mem l)) (hD _ (mem m))
      apply hoff j
      rw [e]
      exact fun r => hD _ (mem r)
    · have hsub : determinedCircles P ⊆ Finset.univ.image c := by
        intro D hD
        obtain ⟨u,hu,v,hv,w,hw,ht',ha,hb,hd⟩ := mem_determinedCircles.mp hD
        obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hu
        obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hw
        obtain ⟨j,hr,hs,hz⟩ := hc r s z ht'
        exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _,
          circle_eq_of_three ht' hr hs hz ha hb hd⟩
      exact (Finset.card_le_card hsub).trans
        (Finset.card_image_le.trans (by simp))
  · rintro ⟨P,⟨hP,hL,hC⟩,hK⟩
    let e := (P.equivFinOfCardEq hP).symm
    let p : Fin n → Point := fun i => (e i).val
    have mem (i) : p i ∈ P := (e i).property
    have onto (u) (hu : u ∈ P) : ∃ i, p i = u := by
      obtain ⟨i,hi⟩ := e.surjective ⟨u,hu⟩
      exact ⟨i,congrArg Subtype.val hi⟩
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card ↥(determinedCircles P) ≤ Fintype.card (Fin k) by simpa using hK)
    let c : Fin k → E506P.Circle := Function.extend g (fun D => D.val) (fun _ => unitCircle)
    refine ⟨p,c,⟨⟨fun _ _ h => e.injective (Subtype.ext h), ?_⟩,?_⟩,?_⟩
    · obtain ⟨u,hu,v,hv,huv⟩ := Finset.one_lt_card.mp (show 1 < P.card by omega)
      obtain ⟨i,rfl⟩ := onto u hu
      obtain ⟨l,rfl⟩ := onto v hv
      by_contra h
      push Not at h
      apply hL
      refine ⟨p i,p l,huv,?_⟩
      intro w hw
      obtain ⟨m,rfl⟩ := onto w hw
      exact Classical.byContradiction (h i l m)
    · intro j hj
      apply hC
      refine ⟨c j,?_⟩
      intro w hw
      obtain ⟨m,rfl⟩ := onto w hw
      exact hj m
    · intro i l m ht
      let D := circleThrough (p i) (p l) (p m)
      have ha : OnCircle D (p i) := circleThrough_on_left _ _ _
      have hb : OnCircle D (p l) := circleThrough_on_middle ht
      have hd : OnCircle D (p m) := circleThrough_on_right ht
      have hm : D ∈ determinedCircles P := mem_determinedCircles.mpr
        ⟨_,mem i,_,mem l,_,mem m,ht,ha,hb,hd⟩
      refine ⟨g ⟨D,hm⟩, ?_⟩
      rw [show c (g ⟨D,hm⟩) = D from g.injective.extend_apply
        (fun A => A.val) (fun _ => unitCircle) ⟨D,hm⟩]
      exact ⟨ha,hb,hd⟩

/-- Number of vanishing grid entries. Any ordering of the finitely many
slots can be used in the rows of the determinant. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1425 (via LTS Wiki)
def hits (n k : ℕ) : ℕ :=
  letI := LinearOrder.lift' _ (Fintype.equivFin (Slots n k)).injective
  ((Grid506.grid (cost n k)).filter fun x => eval x (cost n k) = 0).card

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1429 (via LTS Wiki)
lemma hits_pos (hn : 4 ≤ n) (k : ℕ) :
    0 < hits n k ↔ ∃ P, Admissible n P ∧ (determinedCircles P).card ≤ k := by
  rw [← plane_iff hn]
  let _ := LinearOrder.lift' _ (Fintype.equivFin (Slots n k)).injective
  unfold hits
  rw [Finset.card_pos]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,(Finset.mem_filter.mp hx).2⟩
  · rintro ⟨x,hx⟩
    have hp (y) : 0 ≤ eval y (cost n k) := by
      rw [cost, map_add, map_pow]
      exact add_nonneg (sq_nonneg _) (res_pos _)
    obtain ⟨y,hy,hz⟩ := Grid506.sample _ hp x hx
    exact ⟨y,Finset.mem_filter.mpr ⟨hy,hz⟩⟩

end Cover506

/-- Count the thresholds below the first nonzero algebraic test. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1448 (via LTS Wiki)
noncomputable def circleFinite (n : ℕ) : ℕ :=
  ((Finset.range (n ^ 3)).filter fun k => Cover506.hits n k = 0).card

open E506P in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1452 (via LTS Wiki)
lemma Cover506.optimal {n : ℕ} (hn : 4 ≤ n) :
    IsLeast {m : ℕ | ∃ P, Admissible n P ∧ (determinedCircles P).card = m}
      (circleFinite n) := by
  classical
  let S := {m : ℕ | ∃ P, Admissible n P ∧ (determinedCircles P).card = m}
  have hS : S.Nonempty := ⟨_, _, sharpConfiguration_admissible hn, rfl⟩
  have H : IsLeast S (sInf S) :=
    ⟨Nat.sInf_mem hS, fun _ h => Nat.sInf_le h⟩
  obtain ⟨Q, hQ, he⟩ := H.1
  have hbound : sInf S ≤ n ^ 3 := by
    rw [← he, determinedCircles]
    refine Finset.card_image_le.trans ?_
    unfold noncollinearTriples
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product, Finset.card_product, hQ.1]
    exact le_of_eq (by ring)
  have heq : circleFinite n = sInf S := by
    have hset : ((Finset.range (n ^ 3)).filter fun k => Cover506.hits n k = 0) =
        Finset.range (sInf S) := by
      ext k
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
      constructor
      · rintro ⟨_,hk⟩
        by_contra! ha
        have hpos := (Cover506.hits_pos hn k).mpr ⟨Q,hQ,he.le.trans ha⟩
        omega
      · intro hk
        refine ⟨hk.trans_le hbound, ?_⟩
        by_contra h
        obtain ⟨P,hP,hle⟩ := (Cover506.hits_pos hn k).mp (Nat.pos_of_ne_zero h)
        exact (not_le_of_gt hk) ((H.2 (show (determinedCircles P).card ∈ S from
          ⟨P,hP,rfl⟩)).trans hle)
    rw [circleFinite, hset, Finset.card_range]
  rw [heq]
  exact H

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/16a831a7accfb96b5213ba70a94fa167e5584fea/proofs/Erdos506.erdos_506.variants.small_n.lean#L1488 (via LTS Wiki)
lemma circleSmall (n : ℕ) (hn : 4 ≤ n) :
    IsLeast { k : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
        P.card = n ∧ ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) ∧ ¬ EuclideanGeometry.Cospherical (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        Erdos506.numCircles (P : Set (EuclideanSpace ℝ (Fin 2))) = k }
      (circleFinite n) := by
  classical
  have H := Cover506.optimal hn
  constructor
  · obtain ⟨Q, ⟨hcard, hl, hc⟩, hQ⟩ := H.1
    have hPQ : (Q.image OMA506Bridge.ofP).map OMA506Bridge.toPE = Q := by
      ext x
      simp only [Finset.mem_map, Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        show OMA506Bridge.toP (OMA506Bridge.ofP z) ∈ Q
        rw [OMA506Bridge.toP_ofP]; exact hz
      · intro hx
        exact ⟨OMA506Bridge.ofP x, ⟨x, hx, rfl⟩, OMA506Bridge.toP_ofP x⟩
    refine ⟨Q.image OMA506Bridge.ofP, ?_, ?_, ?_, ?_⟩
    · rw [← Finset.card_map OMA506Bridge.toPE, hPQ, hcard]
    · intro h
      exact hl (hPQ ▸ OMA506Bridge.line_of_collinear h)
    · intro h
      exact hc (hPQ ▸ OMA506Bridge.circle_of_cospherical h)
    · rw [OMA506Bridge.numCircles_eq, hPQ, hQ]
  · rintro k ⟨P, hcard, hncol, hncos, rfl⟩
    rw [OMA506Bridge.numCircles_eq]
    exact H.2 ⟨P.map OMA506Bridge.toPE,
      ⟨by rw [Finset.card_map, hcard], fun h => hncol (OMA506Bridge.collinear_of_line h),
        fun h => hncos (OMA506Bridge.cospherical_of_circle h)⟩, rfl⟩

end

/-- Only the first 390 admissible inputs require algebraic sampling. -/
noncomputable def OMA.answer (n : ℕ) : ℕ :=
  if n ≤ 393 then circleFinite n else (n - 1) * (n - 1 - 1) / 2 + 1 - (n - 1) / 2

theorem OMA.solution : Erdos506.erdos_506.answer = OMA.answer → type_of% @Erdos506.erdos_506 := by
  intro ans n hn
  rw [ans, OMA.answer]
  split
  · exact circleSmall n hn
  · simpa only [Nat.choose_two_right] using circleLarge n (by omega)
