import FormalConjectures.ErdosProblems.«506»
section
open Finset Classical
namespace E

theorem f1 {x y : ℝ ×ₗ ℝ} (h : x ≤ y) : x.1 ≤ y.1 :=
  (Prod.Lex.le_iff.1 h).elim le_of_lt fun h => h.1.le

noncomputable def cc (p q : ℝ ×ₗ ℝ) : ℝ ×ₗ ℝ :=
  ((p.2 - q.2) / (p.1 - q.1), p.2 - (p.2 - q.2) / (p.1 - q.1) * p.1)

theorem cm {p q : ℝ ×ₗ ℝ} (h : p.1 ≠ q.1) : (cc p q).1 * (p.1 - q.1) = p.2 - q.2 :=
  div_mul_cancel₀ _ (sub_ne_zero.2 h)

theorem ce {p q θ : ℝ ×ₗ ℝ} (h : p.1 ≠ q.1) :
    cc p q = θ ↔ p.2 - θ.1 * p.1 = θ.2 ∧ q.2 - θ.1 * q.1 = θ.2 := by
  have := cm h
  constructor
  · rintro rfl
    exact ⟨rfl, by change _ = p.2 - (cc p q).1 * p.1; linarith⟩
  · rintro ⟨h1, h2⟩
    have e : (cc p q).1 = θ.1 := mul_right_cancel₀ (sub_ne_zero.2 h) (by linarith)
    exact Prod.ext e (by change p.2 - (cc p q).1 * p.1 = _; rw [e, h1])

noncomputable def dc : List (ℝ ×ₗ ℝ) → ℕ
  | x :: y :: l => (if x.1 < y.1 then 1 else 0) + dc (y :: l)
  | _ => 0

theorem da (l₁ l₂ : List (ℝ ×ₗ ℝ)) :
    dc l₁ + dc l₂ ≤ dc (l₁ ++ l₂) ∧ dc (l₁ ++ l₂) ≤ dc l₁ + dc l₂ + 1 := by
  induction l₁ with
  | nil => simp [dc]
  | cons x l ih =>
    cases l with
    | nil => cases l₂ <;> simp [dc]; split_ifs <;> omega
    | cons y l => simp only [List.cons_append, dc] at ih ⊢; omega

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

def RR (θ p q : ℝ ×ₗ ℝ) : Prop := q.1 < p.1 ∧ cc q p ≤ θ ∨ p.1 < q.1 ∧ θ < cc p q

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


theorem c2 (p q : ℝ ×ₗ ℝ) : (cc p q).2 = p.2 - (cc p q).1 * p.1 := rfl

def ph (t : ℝ) (p : ℝ × ℝ) : ℝ ×ₗ ℝ := (p.1 + t * p.2, p.2)

variable {P A Q L : Finset (ℝ × ℝ)} {a b c d p q x y z : ℝ × ℝ} {C G : ℝ × ℝ × ℝ}

def D (a b c : ℝ × ℝ) : ℝ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def O (C : ℝ × ℝ × ℝ) (p : ℝ × ℝ) : Prop :=
  p.1 ^ 2 + p.2 ^ 2 + C.1 * p.1 + C.2.1 * p.2 + C.2.2 = 0

noncomputable def T (a b c : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let u := ((a.1 ^ 2 + a.2 ^ 2 - b.1 ^ 2 - b.2 ^ 2) * (c.2 - a.2) -
    (b.2 - a.2) * (a.1 ^ 2 + a.2 ^ 2 - c.1 ^ 2 - c.2 ^ 2)) / D a b c
  let v := ((b.1 - a.1) * (a.1 ^ 2 + a.2 ^ 2 - c.1 ^ 2 - c.2 ^ 2) -
    (a.1 ^ 2 + a.2 ^ 2 - b.1 ^ 2 - b.2 ^ 2) * (c.1 - a.1)) / D a b c
  (u, v, -a.1 ^ 2 - a.2 ^ 2 - u * a.1 - v * a.2)

theorem sq0 (h : x ≠ y) : (y.1 - x.1) ^ 2 + (y.2 - x.2) ^ 2 ≠ 0 := fun h0 =>
  h (Prod.ext (by nlinarith [sq_nonneg (y.1 - x.1), sq_nonneg (y.2 - x.2)])
    (by nlinarith [sq_nonneg (y.1 - x.1), sq_nonneg (y.2 - x.2)]))

theorem To (h : D a b c ≠ 0) : O (T a b c) a ∧ O (T a b c) b ∧ O (T a b c) c := by
  simp only [O, T]
  refine ⟨by ring, ?_, ?_⟩ <;> field_simp <;> simp only [D] <;> ring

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

theorem U4 (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : O C a) (hb : O C b) (hc : O C c)
    (ha' : O G a) (hb' : O G b) (hc' : O G c) : C = G :=
  U3 (N3 hab hac hbc ha hb hc) ha hb hc ha' hb' hc'

theorem L1 (hab : a ≠ b) (hc : D a b c = 0) (hd : D a b d = 0) (hp : D a b p = 0) :
    D c d p = 0 := by
  refine (mul_eq_zero.1 ?_).resolve_left (sq0 hab)
  simp only [D] at *
  linear_combination ((d.1 - c.1) * (b.1 - a.1) + (d.2 - c.2) * (b.2 - a.2)) * (hp - hc) -
    ((b.1 - a.1) * (p.1 - c.1) + (b.2 - a.2) * (p.2 - c.2)) * (hd - hc)

theorem LU (hab : a ≠ b) (hcd : c ≠ d) (hc : D a b c = 0) (hd : D a b d = 0) :
    D a b p = 0 ↔ D c d p = 0 :=
  ⟨L1 hab hc hd, L1 hcd (L1 hab hc hd (by simp [D])) (L1 hab hc hd (by unfold D; ring))⟩

noncomputable def B (P : Finset (ℝ × ℝ)) (a b : ℝ × ℝ) := P.filter fun p => D a b p = 0

noncomputable def Λ (P : Finset (ℝ × ℝ)) := P.offDiag.image fun x => B P x.1 x.2

theorem mL : L ∈ Λ P ↔ ∃ a b, (a ∈ P ∧ b ∈ P ∧ a ≠ b) ∧ B P a b = L := by simp [Λ]

theorem BL (ha : a ∈ P) (hb : b ∈ P) (hab : a ≠ b) : B P a b ∈ Λ P :=
  mL.2 ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩

theorem Ba (ha : a ∈ P) : a ∈ B P a b := mem_filter.2 ⟨ha, by simp [D]⟩

theorem Bb (hb : b ∈ P) : b ∈ B P a b := mem_filter.2 ⟨hb, by unfold D; ring⟩

theorem Le (hL : L ∈ Λ P) (ha : a ∈ L) (hb : b ∈ L) (hab : a ≠ b) : L = B P a b := by
  obtain ⟨c, d, ⟨hc, hd, hcd⟩, rfl⟩ := mL.1 hL
  ext p
  simp only [B, mem_filter] at *
  exact and_congr_right fun _ => LU hcd hab ha.2 hb.2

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

noncomputable def iv (p x : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + (x.1 - p.1) * ((x.1 - p.1) ^ 2 + (x.2 - p.2) ^ 2)⁻¹,
    p.2 + (x.2 - p.2) * ((x.1 - p.1) ^ 2 + (x.2 - p.2) ^ 2)⁻¹)

theorem ivs (h : p ≠ x) : ∃ s : ℝ, ((x.1 - p.1) ^ 2 + (x.2 - p.2) ^ 2) * s = 1 ∧
    iv p x = (p.1 + (x.1 - p.1) * s, p.2 + (x.2 - p.2) * s) :=
  ⟨_, mul_inv_cancel₀ (sq0 h), rfl⟩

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

theorem I2 (h : p ≠ x) : iv p (iv p x) = x := by
  obtain ⟨t, ht, e'⟩ := ivs (I1 h)
  obtain ⟨s, hs, e⟩ := ivs h
  rw [e', e]
  rw [e] at ht
  dsimp only at ht ⊢
  exact Prod.ext (by linear_combination (x.1 - p.1) * ht - (x.1 - p.1) * s * t * hs)
    (by linear_combination (x.2 - p.2) * ht - (x.2 - p.2) * s * t * hs)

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

theorem KI (ha : p ≠ a) (hb : p ≠ b) (hy : p ≠ y) (h : D p a b ≠ 0) :
    O (T p (iv p a) (iv p b)) (iv p y) ↔ D a b y = 0 :=
  have hT := To ((I3 ha hb).not.2 h)
  (I4 hT.1 hy).trans (AF (fun e => h (by rw [e]; unfold D; ring))
    ((I4 hT.1 ha).1 hT.2.1) ((I4 hT.1 hb).1 hT.2.2)).symm

noncomputable def dt (P : Finset (ℝ × ℝ)) : Finset (ℝ × ℝ × ℝ) :=
  ((P ×ˢ P ×ˢ P).filter fun x => D x.1 x.2.1 x.2.2 ≠ 0).image fun x => T x.1 x.2.1 x.2.2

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

noncomputable def W (q : ℝ × ℝ) (A : Finset (ℝ × ℝ)) : Finset (ℝ × ℝ × ℝ) :=
  (A.offDiag.filter fun x => ¬ D q x.1 x.2 = 0).image fun x => T q x.1 x.2

theorem mW (h : C ∈ W q A) :
    O C q ∧ ∃ a ∈ A, ∃ b ∈ A, a ≠ b ∧ D q a b ≠ 0 ∧ O C a ∧ O C b := by
  rw [W] at h
  obtain ⟨⟨a, b⟩, k, rfl⟩ := mem_image.1 h
  simp only [mem_filter, mem_offDiag] at k
  exact ⟨(To k.2).1, a, k.1.1, b, k.1.2.1, k.1.2.2, k.2, (To k.2).2⟩

theorem NM {m i u k δ : ℕ} (hm : 389 ≤ m) (hi : i ≤ 4) (hk : k = 0 ∧ δ = 0 ∨ k = m ∧ δ = 1)
    (h : (i + 1) * (m * m - m - k) + (i + 1) * (m / 2) ≤ 2 * u + (i + 1) * (i + 1) * (m / 2)) :
    (m + i).choose 2 + 1 - (m + i) / 2 ≤ u + δ := by
  rw [Nat.choose_two_right, Nat.mul_sub_one]
  have hmm : 389 * m ≤ m ^ 2 := by nlinarith
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> interval_cases i <;> ring_nf at h ⊢ <;> omega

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

noncomputable def uu (i : ℕ) : ℝ × ℝ :=
  ((1 - ((i : ℝ) + 1) ^ 2) / (1 + ((i : ℝ) + 1) ^ 2), 2 * ((i : ℝ) + 1) / (1 + ((i : ℝ) + 1) ^ 2))

noncomputable def vv (j : ℕ) : ℝ × ℝ := if j % 2 = 0 then uu (j / 2) else -uu (j / 2)

theorem u2 (i : ℕ) : 0 < (uu i).2 := by unfold uu; positivity

theorem u3 : Function.Injective uu := fun i j h => by
  have h1 := congrArg Prod.fst h
  simp only [uu] at h1
  field_simp at h1
  have : ((i : ℝ) + 1) ^ 2 = ((j : ℝ) + 1) ^ 2 := by linarith
  exact Nat.cast_injective (add_right_cancel ((sq_eq_sq₀ (by positivity) (by positivity)).1 this))

theorem v1 (j : ℕ) : O (0, 0, -1) (vv j) := by
  have : O (0, 0, -1) (uu (j / 2)) := by
    simp only [O, uu]
    field_simp
    ring
  unfold vv
  split_ifs
  · exact this
  · simpa [O] using this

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

theorem v3 (j : ℕ) : vv j ≠ -vv j := fun e => by
  have a1 := u2 (j / 2)
  have := congrArg Prod.snd e
  unfold vv at this
  split_ifs at this <;> simp only [Prod.snd_neg, neg_neg] at this <;> linarith

theorem v4 {j m : ℕ} (h : j < 2 * (m / 2)) : ∃ k < m, vv k = -vv j := by
  rcases Nat.mod_two_eq_zero_or_one j with e | e
  · exact ⟨j + 1, by omega, by
      rw [vv, vv, if_neg (by omega), if_pos e, show (j + 1) / 2 = j / 2 by omega]⟩
  · exact ⟨j - 1, by omega, by
      rw [vv, vv, if_pos (by omega), if_neg (by omega), neg_neg, show (j - 1) / 2 = j / 2 by omega]⟩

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

abbrev V := EuclideanSpace ℝ (Fin 2)

def tp (x : V) : ℝ × ℝ := (x 0, x 1)

noncomputable def op (p : ℝ × ℝ) : V := !₂[p.1, p.2]

theorem tpop (p : ℝ × ℝ) : tp (op p) = p := by simp [tp, op]

theorem tpi : Function.Injective tp := fun x y h => by
  simp only [tp, Prod.mk.injEq] at h
  ext i
  fin_cases i
  exacts [h.1, h.2]

theorem dsq (x y : V) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

theorem sph {x : V} (h : O C (tp x)) :
    dist x (op (-C.1 / 2, -C.2.1 / 2)) = √(C.1 ^ 2 / 4 + C.2.1 ^ 2 / 4 - C.2.2) := by
  rw [← Real.sqrt_sq dist_nonneg, dsq]
  congr 1
  simp only [O, tp] at h
  simp [op]
  linarith

variable {S : Finset (V)}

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

theorem b2 (h : Collinear ℝ (S : Set (V))) {x y z : V}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) : D (tp x) (tp y) (tp z) = 0 := by
  obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).1 h
  obtain ⟨r1, rfl⟩ := hv x hx
  obtain ⟨r2, rfl⟩ := hv y hy
  obtain ⟨r3, rfl⟩ := hv z hz
  simp [D, tp]
  ring

theorem b3 (h : EuclideanGeometry.Cospherical (S : Set (V))) :
    ∃ C, ∀ p ∈ S.image tp, O C p := by
  obtain ⟨c, r, hr⟩ := h
  refine ⟨(-2 * c 0, -2 * c 1, c 0 ^ 2 + c 1 ^ 2 - r ^ 2), fun p hp => ?_⟩
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
  have := dsq x c
  rw [hr x hx] at this
  simp only [O, tp]
  linarith

theorem b4 (h : ∃ C, ∀ p ∈ S.image tp, O C p) :
    EuclideanGeometry.Cospherical (S : Set (V)) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨_, _, fun p hp => sph (hC _ (mem_image_of_mem tp hp))⟩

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

theorem OMA.solution : type_of% @Erdos506.erdos_506.variants.large_n := by
  intro n hn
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
