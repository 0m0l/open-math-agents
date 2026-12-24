import OMAStatements.S_mo_144220
import Mathlib

namespace OMA.W2620

open FreeGroup OMA.S_mo_144220

universe u

section lists

variable {β : Type u}

theorem split_cons {A B P S : List β} {y : β} (h : A ++ y :: B = P ++ S) :
    (∃ C, P = A ++ y :: C ∧ B = C ++ S) ∨ (∃ C, A = P ++ C ∧ S = C ++ y :: B) := by
  rcases List.append_eq_append_iff.1 h with ⟨a', h1, h2⟩ | ⟨c', h1, h2⟩
  · cases a' with
    | nil =>
      right
      refine ⟨[], ?_, ?_⟩
      · simpa using h1.symm
      · simpa using h2.symm
    | cons z a'' =>
      left
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact ⟨a'', h1, rfl⟩
  · right
    exact ⟨c', h1, h2⟩

theorem split_pair {T1 T2 P Rr : List β} {a b c : β}
    (h : T1 ++ a :: b :: T2 = P ++ c :: Rr) :
    (∃ P', P = T1 ++ a :: b :: P' ∧ T2 = P' ++ c :: Rr) ∨ (P = T1 ++ [a] ∧ c = b ∧ Rr = T2) ∨
    (P = T1 ∧ c = a ∧ Rr = b :: T2) ∨ (∃ R', T1 = P ++ c :: R' ∧ Rr = R' ++ a :: b :: T2) := by
  rcases split_cons h with ⟨C, h1, h2⟩ | ⟨C, h1, h2⟩
  · cases C with
    | nil =>
      right; left
      simp only [List.nil_append, List.cons.injEq] at h2
      exact ⟨h1, h2.1.symm, h2.2.symm⟩
    | cons z C' =>
      left
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact ⟨C', h1, rfl⟩
  · cases C with
    | nil =>
      right; right; left
      simp only [List.nil_append, List.cons.injEq] at h2
      refine ⟨?_, h2.1, h2.2⟩
      simpa using h1.symm
    | cons z C' =>
      right; right; right
      simp only [List.cons_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      exact ⟨C', h1, rfl⟩

end lists

variable {α : Type u}

def inv' (a : α × Bool) : α × Bool := (a.1, !a.2)

theorem inv'_inv' (a : α × Bool) : inv' (inv' a) = a := by
  rcases a with ⟨x, b⟩
  simp [inv']

theorem inv'_inj {a b : α × Bool} (h : inv' a = inv' b) : a = b := by
  rw [← inv'_inv' a, h, inv'_inv']

def lt1 (x : α × Bool) : FreeGroup α := FreeGroup.mk [x]

theorem mk_cons (x : α × Bool) (T : List (α × Bool)) :
    FreeGroup.mk (x :: T) = lt1 x * FreeGroup.mk T := by
  rw [lt1, FreeGroup.mul_mk]; rfl

theorem mk_app (A B : List (α × Bool)) :
    FreeGroup.mk (A ++ B) = FreeGroup.mk A * FreeGroup.mk B := FreeGroup.mul_mk.symm

theorem mk_nil : FreeGroup.mk ([] : List (α × Bool)) = 1 := FreeGroup.one_eq_mk.symm

theorem lt1_inv (b : α × Bool) : lt1 (inv' b) = (lt1 b)⁻¹ := by
  rcases b with ⟨x, b⟩
  simp [lt1, inv', FreeGroup.inv_mk, FreeGroup.invRev]

theorem mk_cancel (T1 T2 : List (α × Bool)) (a : α × Bool) :
    FreeGroup.mk (T1 ++ a :: inv' a :: T2) = FreeGroup.mk (T1 ++ T2) := by
  simp only [mk_app, mk_cons, lt1_inv]; group

theorem mk_invRev (U : List (α × Bool)) : FreeGroup.mk (FreeGroup.invRev U) = (FreeGroup.mk U)⁻¹ :=
  FreeGroup.inv_mk.symm

section fct

variable (R : Finset (FreeGroup α))

theorem fct_zero : IsFactorization R 1 0 := ⟨[], rfl, by simp, by simp⟩

theorem fct_mul {i j : ℕ} {a b : FreeGroup α} (ha : IsFactorization R a i)
    (hb : IsFactorization R b j) : IsFactorization R (a * b) (i + j) := by
  obtain ⟨L1, h1, h2, h3⟩ := ha
  obtain ⟨L2, g1, g2, g3⟩ := hb
  refine ⟨L1 ++ L2, by simp [h1, g1], ?_, by simp [h3, g3]⟩
  intro p hp
  rcases List.mem_append.1 hp with h | h
  · exact h2 p h
  · exact g2 p h

theorem conj_prod (g : FreeGroup α) (L : List (FreeGroup α × FreeGroup α)) :
    ((L.map (fun p => (g * p.1, p.2))).map conjTerm).prod = g * (L.map conjTerm).prod * g⁻¹ := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    simp only [conjTerm]
    group

theorem fct_conj {k : ℕ} {a : FreeGroup α} (g : FreeGroup α) (ha : IsFactorization R a k) :
    IsFactorization R (g * a * g⁻¹) k := by
  obtain ⟨L, h1, h2, h3⟩ := ha
  refine ⟨L.map (fun p => (g * p.1, p.2)), by simp [h1], ?_, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    exact h2 q hq
  · rw [conj_prod, h3]

theorem fct_congr {k k' : ℕ} {a a' : FreeGroup α} (hk : k = k') (ha : a = a')
    (h : IsFactorization R a k) : IsFactorization R a' k' := by
  subst hk; subst ha; exact h

def AttF (k : ℕ) (w g r : FreeGroup α) : Prop :=
  ∃ (j : ℕ) (w' : FreeGroup α), k = j + 1 ∧ IsRelator R r ∧ IsFactorization R w' j ∧
    w = g * r * g⁻¹ * w'

theorem att_congr {k k' : ℕ} {w w2 g g2 r : FreeGroup α} (hk : k = k') (hw : w = w2) (hg : g = g2)
    (h : AttF R k w g r) : AttF R k' w2 g2 r := by
  subst hk; subst hw; subst hg; exact h

theorem att_conj {k : ℕ} {w g r : FreeGroup α} (h : FreeGroup α) (H : AttF R k w g r) :
    AttF R k (h * w * h⁻¹) (h * g) r := by
  obtain ⟨j, w', hk, hr, hf, hw⟩ := H
  exact ⟨j, h * w' * h⁻¹, hk, hr, fct_conj R h hf, by rw [hw]; group⟩

theorem att_mul_right {k i : ℕ} {w g r v : FreeGroup α} (H : AttF R k w g r)
    (hv : IsFactorization R v i) : AttF R (k + i) (w * v) g r := by
  obtain ⟨j, w', hk, hr, hf, hw⟩ := H
  exact ⟨j + i, w' * v, by omega, hr, fct_mul R hf hv, by rw [hw]; group⟩

theorem att_mul_left {k i : ℕ} {w g r n : FreeGroup α} (H : AttF R k w g r)
    (hn : IsFactorization R n i) : AttF R (k + i) (n * w) (n * g) r := by
  obtain ⟨j, w', hk, hr, hf, hw⟩ := H
  exact ⟨i + j, n * w', by omega, hr, fct_mul R hn hf, by rw [hw]; group⟩

theorem att_mul_left' {k i : ℕ} {w g r n : FreeGroup α} (H : AttF R k w g r)
    (hn : IsFactorization R n i) : AttF R (k + i) (n * w) g r := by
  obtain ⟨j, w', hk, hr, hf, hw⟩ := H
  exact ⟨i + j, (g * r * g⁻¹)⁻¹ * n * (g * r * g⁻¹)⁻¹⁻¹ * w', by omega, hr,
    fct_mul R (fct_conj R _ hn) hf, by rw [hw]; group⟩

theorem att_cyc {k : ℕ} {w g r : FreeGroup α} (H : AttF R k w g r) : AttF R k w (w * g) r := by
  obtain ⟨j, w', hk, hr, hf, hw⟩ := H
  refine ⟨j, (g * r * g⁻¹) * w' * (g * r * g⁻¹)⁻¹, hk, hr, fct_conj R _ hf, ?_⟩
  subst hw; group

theorem att_cyc' {k : ℕ} {w g r : FreeGroup α} (H : AttF R k w (w * g) r) : AttF R k w g r := by
  obtain ⟨j, w', hk, hr, hf, hw⟩ := H
  refine ⟨j, (g * r * g⁻¹)⁻¹ * w' * (g * r * g⁻¹)⁻¹⁻¹, hk, hr, fct_conj R _ hf, ?_⟩
  have e : w' = ((w * g) * r * (w * g)⁻¹)⁻¹ * w := by
    rw [eq_inv_mul_iff_mul_eq]; exact hw.symm
  rw [e]; group

end fct

section main

variable [DecidableEq α] (R : Finset (FreeGroup α))

def Pos (k : ℕ) (w p : FreeGroup α) (x : α × Bool) : Prop :=
  ∃ r' r'' : FreeGroup α, FreeGroup.norm r' + FreeGroup.norm r'' + 1 ≤ maxRelatorLength R ∧
    AttF R k w (p * r'⁻¹) (r' * lt1 x * r'')

theorem pos_congr {k k' : ℕ} {w w2 p p2 : FreeGroup α} {x : α × Bool} (hk : k = k') (hw : w = w2)
    (hp : p = p2) (h : Pos R k w p x) : Pos R k' w2 p2 x := by
  subst hk; subst hw; subst hp; exact h

theorem pos_conj {k : ℕ} {w p : FreeGroup α} {x : α × Bool} (h : FreeGroup α)
    (H : Pos R k w p x) : Pos R k (h * w * h⁻¹) (h * p) x := by
  obtain ⟨r', r'', hm, ha⟩ := H
  exact ⟨r', r'', hm, att_congr R rfl rfl (mul_assoc _ _ _).symm (att_conj R h ha)⟩

theorem pos_mul_right {k i : ℕ} {w p v : FreeGroup α} {x : α × Bool} (H : Pos R k w p x)
    (hv : IsFactorization R v i) : Pos R (k + i) (w * v) p x := by
  obtain ⟨r', r'', hm, ha⟩ := H
  exact ⟨r', r'', hm, att_mul_right R ha hv⟩

theorem pos_mul_left {k i : ℕ} {w p n : FreeGroup α} {x : α × Bool} (H : Pos R k w p x)
    (hn : IsFactorization R n i) : Pos R (k + i) (n * w) (n * p) x := by
  obtain ⟨r', r'', hm, ha⟩ := H
  exact ⟨r', r'', hm, att_congr R rfl rfl (mul_assoc _ _ _).symm (att_mul_left R ha hn)⟩

theorem pos_mul_left' {k i : ℕ} {w p n : FreeGroup α} {x : α × Bool} (H : Pos R k w p x)
    (hn : IsFactorization R n i) : Pos R (k + i) (n * w) p x := by
  obtain ⟨r', r'', hm, ha⟩ := H
  exact ⟨r', r'', hm, att_mul_left' R ha hn⟩

theorem pos_cyc {k : ℕ} {w p : FreeGroup α} {x : α × Bool} (H : Pos R k w p x) :
    Pos R k w (w * p) x := by
  obtain ⟨r', r'', hm, ha⟩ := H
  exact ⟨r', r'', hm, att_congr R rfl rfl (mul_assoc _ _ _).symm (att_cyc R ha)⟩

theorem pos_cyc' {k : ℕ} {w p : FreeGroup α} {x : α × Bool} (H : Pos R k w (w * p) x) :
    Pos R k w p x := by
  obtain ⟨r', r'', hm, ha⟩ := H
  exact ⟨r', r'', hm, att_cyc' R (att_congr R rfl rfl (mul_assoc _ _ _) ha)⟩

def AllAtt (k : ℕ) (T : List (α × Bool)) : Prop :=
  IsFactorization R (FreeGroup.mk T) k ∧
    ∀ T1 x T2, T = T1 ++ x :: T2 → Pos R k (FreeGroup.mk T) (FreeGroup.mk T1) x

theorem allAtt_nil : AllAtt R 0 ([] : List (α × Bool)) := by
  refine ⟨fct_congr R rfl mk_nil.symm (fct_zero R), ?_⟩
  intro T1 x T2 h
  simp at h

theorem allAtt_cancel {k : ℕ} {T1 T2 : List (α × Bool)} {a : α × Bool}
    (H : AllAtt R k (T1 ++ a :: inv' a :: T2)) : AllAtt R k (T1 ++ T2) := by
  obtain ⟨hf, hp⟩ := H
  refine ⟨fct_congr R rfl (mk_cancel _ _ _) hf, ?_⟩
  intro A y B h
  rcases split_cons h.symm with ⟨C, h1, h2⟩ | ⟨C, h1, h2⟩
  · have := hp A y (C ++ a :: inv' a :: T2) (by simp [h1])
    exact pos_congr R rfl (mk_cancel _ _ _) rfl this
  · have := hp (T1 ++ a :: inv' a :: C) y B (by simp [h2])
    refine pos_congr R rfl (mk_cancel _ _ _) ?_ this
    rw [mk_cancel, h1]

theorem allAtt_rot {k : ℕ} {T : List (α × Bool)} {x : α × Bool}
    (H : AllAtt R k (x :: T)) : AllAtt R k (T ++ [x]) := by
  obtain ⟨hf, hp⟩ := H
  refine ⟨fct_congr R rfl ?_ (fct_conj R (lt1 x)⁻¹ hf), ?_⟩
  · simp only [mk_app, mk_cons, mk_nil]; group
  intro A y B h
  rcases split_cons h.symm with ⟨C, h1, h2⟩ | ⟨C, h1, h2⟩
  · have := pos_conj R (lt1 x)⁻¹ (hp (x :: A) y C (by simp [h1]))
    refine pos_congr R rfl ?_ ?_ this
    · simp only [mk_app, mk_cons, mk_nil]; group
    · simp only [mk_cons]; group
  · cases C with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      simp only [List.append_nil] at h1
      subst h1
      have := pos_cyc R (pos_conj R (lt1 x)⁻¹ (hp [] x A rfl))
      refine pos_congr R rfl ?_ ?_ this
      · simp only [mk_app, mk_cons, mk_nil]; group
      · simp only [mk_cons, mk_nil]; group
    | cons z C' =>
      simp at h2

theorem allAtt_rot' {k : ℕ} {T : List (α × Bool)} {x : α × Bool}
    (H : AllAtt R k (T ++ [x])) : AllAtt R k (x :: T) := by
  obtain ⟨hf, hp⟩ := H
  refine ⟨fct_congr R rfl ?_ (fct_conj R (lt1 x) hf), ?_⟩
  · simp only [mk_app, mk_cons, mk_nil]; group
  intro A y B h
  cases A with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := pos_conj R (lt1 x) (hp T x [] rfl)
    have h2 : Pos R k (FreeGroup.mk (x :: T)) (FreeGroup.mk (x :: T) * 1) x := by
      refine pos_congr R rfl ?_ ?_ this
      · simp only [mk_app, mk_cons, mk_nil]; group
      · simp only [mk_cons]; group
    exact pos_congr R rfl rfl mk_nil.symm (pos_cyc' R h2)
  | cons a A' =>
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := pos_conj R (lt1 x) (hp A' y (B ++ [x]) (by simp))
    refine pos_congr R rfl ?_ ?_ this
    · simp only [mk_app, mk_cons, mk_nil]; group
    · simp only [mk_cons]

theorem allAtt_ins {i j : ℕ} {S P Q : List (α × Bool)} (hS : AllAtt R i S)
    (hPQ : AllAtt R j (P ++ Q)) : AllAtt R (i + j) (P ++ S ++ Q) := by
  have hN : IsFactorization R (FreeGroup.mk P * FreeGroup.mk S * (FreeGroup.mk P)⁻¹) i :=
    fct_conj R _ hS.1
  refine ⟨fct_congr R rfl ?_ (fct_mul R hN hPQ.1), ?_⟩
  · simp only [mk_app]; group
  intro A y B h
  rw [List.append_assoc] at h
  rcases split_cons h.symm with ⟨C, h1, h2⟩ | ⟨C, h1, h2⟩
  · have := pos_mul_left' R (hPQ.2 A y (C ++ Q) (by simp [h1])) hN
    refine pos_congr R (by omega) ?_ rfl this
    simp only [mk_app]; group
  · rcases split_cons h2.symm with ⟨D, h3, h4⟩ | ⟨D, h3, h4⟩
    · have := pos_mul_right R (pos_conj R (FreeGroup.mk P) (hS.2 C y D h3)) hPQ.1
      refine pos_congr R rfl ?_ ?_ this
      · simp only [mk_app]; group
      · rw [h1]; simp only [mk_app]
    · have := pos_mul_left R (hPQ.2 (P ++ D) y B (by simp [h4])) hN
      refine pos_congr R (by omega) ?_ ?_ this
      · simp only [mk_app]; group
      · rw [h1, h3]; simp only [mk_app]; group

theorem norm_rel_le {r : FreeGroup α} (hr : IsRelator R r) :
    FreeGroup.norm r ≤ maxRelatorLength R := by
  rcases hr with h | h
  · exact Finset.le_sup (f := FreeGroup.norm) h
  · have := Finset.le_sup (f := FreeGroup.norm) h
    rwa [FreeGroup.norm_inv_eq] at this

theorem allAtt_rel {r : FreeGroup α} (hr : IsRelator R r) : AllAtt R 1 (FreeGroup.toWord r) := by
  refine ⟨fct_congr R rfl ?_ (fct_conj R 1 (⟨[(1, r)], rfl, by simpa using hr, rfl⟩ :
    IsFactorization R (([(1, r)] : List (FreeGroup α × FreeGroup α)).map conjTerm).prod 1)), ?_⟩
  · simp [conjTerm, FreeGroup.mk_toWord]
  intro A y B h
  have hr2 : FreeGroup.mk A * lt1 y * FreeGroup.mk B = r := by
    have : FreeGroup.mk (FreeGroup.toWord r) = r := FreeGroup.mk_toWord
    rw [h] at this
    rw [← this]; simp only [mk_app, mk_cons]; group
  refine ⟨FreeGroup.mk A, FreeGroup.mk B, ?_, 0, 1, rfl, by rw [hr2]; exact hr, fct_zero R, ?_⟩
  · have h1 := norm_rel_le R hr
    have h2 : FreeGroup.norm r = A.length + (B.length + 1) := by
      rw [FreeGroup.norm, h]; simp
    have h3 := FreeGroup.norm_mk_le (L₁ := A)
    have h4 := FreeGroup.norm_mk_le (L₁ := B)
    omega
  · rw [hr2, FreeGroup.mk_toWord]; group

inductive Dg : ℕ → List (α × Bool) → Prop
  | base (k : ℕ) (T : List (α × Bool)) : AllAtt R k T → Dg k T
  | stick (i j : ℕ) (P S Q : List (α × Bool)) (b : α × Bool) :
      Dg i S → Dg j (P ++ Q) → Dg (i + j) (P ++ b :: (S ++ inv' b :: Q))

theorem dg_cast {k k' : ℕ} {T T' : List (α × Bool)} (hk : k = k') (hT : T = T')
    (h : Dg R k T) : Dg R k' T' := by
  subst hk; subst hT; exact h

theorem dg_fct {k : ℕ} {T : List (α × Bool)} (h : Dg R k T) :
    IsFactorization R (FreeGroup.mk T) k := by
  induction h with
  | base k T h => exact h.1
  | stick i j P S Q b h1 h2 ih1 ih2 =>
    refine fct_congr R rfl ?_ (fct_mul R (fct_conj R (FreeGroup.mk P * lt1 b) ih1) ih2)
    simp only [mk_app, mk_cons, lt1_inv]; group

theorem dg_ins_base {j : ℕ} {P Q : List (α × Bool)} (hPQ : AllAtt R j (P ++ Q)) {i : ℕ}
    {S : List (α × Bool)} (hS : Dg R i S) : Dg R (i + j) (P ++ S ++ Q) := by
  induction hS generalizing P Q with
  | base k T h => exact Dg.base _ _ (allAtt_ins R h hPQ)
  | stick i1 i2 P1 S3 Q1 b h1 h2 ih1 ih2 =>
    have h3 := Dg.stick i1 (i2 + j) (P ++ P1) S3 (Q1 ++ Q) b h1
      (dg_cast R rfl (by simp) (ih2 hPQ))
    exact dg_cast R (by omega) (by simp) h3

theorem dg_ins {i : ℕ} {S : List (α × Bool)} (hS : Dg R i S) {j : ℕ} {T : List (α × Bool)}
    (hT : Dg R j T) : ∀ P Q, T = P ++ Q → Dg R (i + j) (P ++ S ++ Q) := by
  induction hT with
  | base k T h =>
    intro P Q e
    subst e
    exact dg_ins_base R h hS
  | stick j1 j2 P0 T4 Q0 b h1 h2 ih1 ih2 =>
    intro P Q e
    rcases split_cons e with ⟨C, h3, h4⟩ | ⟨C, h3, h4⟩
    · rcases split_cons h4 with ⟨D, h5, h6⟩ | ⟨D, h5, h6⟩
      · have h7 := ih2 (P0 ++ D) Q (by simp [h6])
        have h8 := Dg.stick j1 (i + j2) P0 T4 (D ++ S ++ Q) b h1 (dg_cast R rfl (by simp) h7)
        exact dg_cast R (by omega) (by simp [h3, h5]) h8
      · have h7 := ih1 C D h5
        have h8 := Dg.stick (i + j1) j2 P0 (C ++ S ++ D) Q0 b h7 h2
        exact dg_cast R (by omega) (by simp [h3, h6]) h8
    · have h7 := ih2 P (C ++ Q0) (by simp [h3])
      have h8 := Dg.stick j1 (i + j2) (P ++ S ++ C) T4 Q0 b h1 (dg_cast R rfl (by simp) h7)
      exact dg_cast R (by omega) (by simp [h4]) h8

theorem dg_rot {k : ℕ} {T : List (α × Bool)} (h : Dg R k T) :
    ∀ x T', T = x :: T' → Dg R k (T' ++ [x]) := by
  induction h with
  | base k T h =>
    intro x T' e
    subst e
    exact Dg.base _ _ (allAtt_rot R h)
  | stick i j P S Q b h1 h2 ih1 ih2 =>
    intro x T' e
    cases P with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have h3 := Dg.stick j i S Q [] (inv' b) (dg_cast R rfl (by simp) h2)
        (dg_cast R rfl (by simp) h1)
      exact dg_cast R (by omega) (by simp [inv'_inv']) h3
    | cons p P' =>
      simp only [List.cons_append, List.cons.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      have h3 := ih2 p (P' ++ Q) rfl
      have h4 := Dg.stick i j P' S (Q ++ [p]) b h1 (dg_cast R rfl (by simp) h3)
      exact dg_cast R rfl (by simp) h4

theorem dg_rot' {k : ℕ} {T : List (α × Bool)} (h : Dg R k T) :
    ∀ x T', T = T' ++ [x] → Dg R k (x :: T') := by
  induction h with
  | base k T h =>
    intro x T' e
    subst e
    exact Dg.base _ _ (allAtt_rot' R h)
  | stick i j P S Q b h1 h2 ih1 ih2 =>
    intro x T' e
    rcases List.eq_nil_or_concat Q with rfl | ⟨Q', q, rfl⟩
    · have e2 : (P ++ b :: S) ++ [inv' b] = T' ++ [x] := by simpa using e
      obtain ⟨e3, e4⟩ := List.append_inj' e2 rfl
      simp only [List.cons.injEq, and_true] at e4
      subst e3; subst e4
      have h3 := Dg.stick j i [] P S (inv' b) (dg_cast R rfl (by simp) h2)
        (dg_cast R rfl (by simp) h1)
      exact dg_cast R (by omega) (by simp [inv'_inv']) h3
    · have e2 : (P ++ b :: (S ++ inv' b :: Q')) ++ [q] = T' ++ [x] := by simpa using e
      obtain ⟨e3, e4⟩ := List.append_inj' e2 rfl
      simp only [List.cons.injEq, and_true] at e4
      subst e3; subst e4
      have h3 := ih2 q (P ++ Q') (by simp)
      have h4 := Dg.stick i j (q :: P) S Q' b h1 (dg_cast R rfl (by simp) h3)
      exact dg_cast R rfl (by simp) h4

theorem dg_cancel {k : ℕ} {T : List (α × Bool)} (h : Dg R k T) :
    ∀ T1 T2 a, T = T1 ++ a :: inv' a :: T2 → Dg R k (T1 ++ T2) := by
  induction h with
  | base k T h =>
    intro T1 T2 a e
    subst e
    exact Dg.base _ _ (allAtt_cancel R h)
  | stick i j P S Q b0 h1 h2 ih1 ih2 =>
    intro T1 T2 a e
    rcases split_pair e.symm with ⟨P', e1, e2⟩ | ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ | ⟨R', e1, e2⟩
    · have h3 := ih2 T1 (P' ++ Q) a (by simp [e1])
      have h4 := Dg.stick i j (T1 ++ P') S Q b0 h1 (dg_cast R rfl (by simp) h3)
      exact dg_cast R rfl (by simp [e2]) h4
    · subst e2
      have h3 := dg_ins R h1 h2 T1 (a :: Q) (by simp [e1])
      exact dg_cast R rfl (by simp [← e3, inv'_inv']) h3
    · subst e2
      cases S with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, true_and] at e3
        have h3 := dg_ins R h1 h2 P Q rfl
        exact dg_cast R rfl (by simp [e1, e3]) h3
      | cons c S' =>
        simp only [List.cons_append, List.cons.injEq] at e3
        obtain ⟨rfl, e4⟩ := e3
        have h3 := dg_rot R h1 _ S' rfl
        have h4 := dg_ins R h3 h2 P Q rfl
        exact dg_cast R rfl (by simp [e1, ← e4]) h4
    · rcases split_pair e2.symm with ⟨P'', e3, e4⟩ | ⟨e3, e4, e5⟩ | ⟨e3, e4, e5⟩ | ⟨R'', e3, e4⟩
      · have h3 := ih1 R' P'' a e3
        have h4 := Dg.stick i j P (R' ++ P'') Q b0 h3 h2
        exact dg_cast R rfl (by simp [e1, e4]) h4
      · have e6 : b0 = a := inv'_inj e4
        subst e6
        have h3 := dg_rot' R h1 b0 R' e3
        have h4 := dg_ins R h3 h2 P Q rfl
        exact dg_cast R rfl (by simp [e1, e5]) h4
      · have e6 : b0 = inv' a := by rw [← e4, inv'_inv']
        have h3 := dg_ins R h1 h2 (P ++ [b0]) T2 (by simp [e5, e6])
        exact dg_cast R rfl (by simp [e1, e3]) h3
      · have h3 := ih2 (P ++ R'') T2 a (by simp [e4])
        have h4 := Dg.stick i j P S (R'' ++ T2) b0 h1 (dg_cast R rfl (by simp) h3)
        exact dg_cast R rfl (by simp [e1, e3]) h4

theorem dg_reduce {k : ℕ} : ∀ (n : ℕ) (T : List (α × Bool)), T.length ≤ n → Dg R k T →
    ∃ T', Dg R k T' ∧ FreeGroup.mk T' = FreeGroup.mk T ∧ ∀ L, ¬ FreeGroup.Red.Step T' L := by
  intro n
  induction n with
  | zero =>
    intro T hT h
    have : T = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    exact ⟨[], h, rfl, fun L => FreeGroup.Red.not_step_nil⟩
  | succ n ih =>
    intro T hT h
    by_cases hs : ∃ L, FreeGroup.Red.Step T L
    · obtain ⟨L, hL⟩ := hs
      cases hL with
      | @not L1 L2 x b =>
        have h3 := dg_cancel R h L1 L2 (x, b) rfl
        obtain ⟨T', h4, h5, h6⟩ := ih (L1 ++ L2) (by simp at hT ⊢; omega) h3
        refine ⟨T', h4, ?_, h6⟩
        rw [h5]
        exact (mk_cancel L1 L2 (x, b)).symm
    · exact ⟨T, h, rfl, fun L hL => hs ⟨L, hL⟩⟩

theorem dg_pos {k : ℕ} {T : List (α × Bool)} (h : Dg R k T) :
    (∀ L, ¬ FreeGroup.Red.Step T L) → T ≠ [] →
    ∃ T1 x T2, T = T1 ++ x :: T2 ∧ Pos R k (FreeGroup.mk T) (FreeGroup.mk T1) x := by
  induction h with
  | base k T h =>
    intro _ hne
    cases T with
    | nil => exact absurd rfl hne
    | cons x T => exact ⟨[], x, T, rfl, h.2 [] x T rfl⟩
  | stick i j P S Q b h1 h2 ih1 ih2 =>
    intro hns _
    have hS : ∀ L, ¬ FreeGroup.Red.Step S L := fun L hL =>
      hns _ (FreeGroup.Red.Step.append_left (FreeGroup.Red.Step.cons
        (FreeGroup.Red.Step.append_right hL)))
    have hne : S ≠ [] := by
      rintro rfl
      exact hns (P ++ Q) (FreeGroup.Red.Step.not (L₁ := P) (L₂ := Q) (x := b.1) (b := b.2))
    obtain ⟨S1, x, S2, rfl, hp⟩ := ih1 hS hne
    refine ⟨P ++ b :: S1, x, S2 ++ inv' b :: Q, by simp, ?_⟩
    have h3 := pos_mul_right R (pos_conj R (FreeGroup.mk P * lt1 b) hp) (dg_fct R h2)
    refine pos_congr R rfl ?_ ?_ h3
    · simp only [mk_app, mk_cons, lt1_inv]; group
    · simp only [mk_app, mk_cons]; group

theorem dg_wrap {k : ℕ} {T : List (α × Bool)} (h : Dg R k T) (U : List (α × Bool)) :
    Dg R k (U ++ T ++ FreeGroup.invRev U) := by
  induction U with
  | nil => exact dg_cast R rfl (by simp [FreeGroup.invRev]) h
  | cons b U ih =>
    have h3 := Dg.stick k 0 [] (U ++ T ++ FreeGroup.invRev U) [] b ih
      (Dg.base _ _ (allAtt_nil R))
    refine dg_cast R rfl ?_ h3
    rcases b with ⟨x, b⟩
    simp [FreeGroup.invRev, inv']

theorem dg_list : ∀ L : List (FreeGroup α × FreeGroup α), (∀ p ∈ L, IsRelator R p.2) →
    ∃ T, Dg R L.length T ∧ FreeGroup.mk T = (L.map conjTerm).prod := by
  intro L
  induction L with
  | nil =>
    intro _
    exact ⟨[], Dg.base _ _ (allAtt_nil R), by simp [mk_nil]⟩
  | cons p L ih =>
    intro hL
    obtain ⟨T0, h0, e0⟩ := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
    have hr : IsRelator R p.2 := hL p (List.mem_cons_self ..)
    have h1 := dg_wrap R (Dg.base _ _ (allAtt_rel R hr)) (FreeGroup.toWord p.1)
    have h2 := dg_ins R h1 h0 [] T0 rfl
    refine ⟨_, dg_cast R (by simp; omega) rfl h2, ?_⟩
    simp only [List.nil_append, mk_app, mk_invRev, FreeGroup.mk_toWord, List.map_cons,
      List.prod_cons, e0, conjTerm]

theorem aux.{v} : ∀ (X : Type v) [Fintype X] [DecidableEq X] (R : Finset (FreeGroup X))
    (w : FreeGroup X) (k : ℕ),
      1 ≤ maxRelatorLength R →
      1 ≤ k →
      IsFactorization R w k →
      ∃ (u r : FreeGroup X) (L : List (FreeGroup X × FreeGroup X)),
        IsRelator R r ∧
        L.length = k - 1 ∧
        (∀ p ∈ L, IsRelator R p.2) ∧
        w = u * r * u⁻¹ * (L.map conjTerm).prod ∧
        2 * FreeGroup.norm u < 2 * FreeGroup.norm w + maxRelatorLength R := by
  intro X _ _ R w k hm hk hfac
  by_cases hw : w = 1
  · obtain ⟨L, hlen, hrel, hprod⟩ := hfac
    cases L with
    | nil => simp at hlen; omega
    | cons p L' =>
      refine ⟨1, p.2, L'.map (fun q => (p.1⁻¹ * q.1, q.2)), hrel p (List.mem_cons_self ..), ?_,
        ?_, ?_, ?_⟩
      · simp at hlen ⊢; omega
      · intro q hq
        obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
        exact hrel q' (List.mem_cons_of_mem _ hq')
      · rw [conj_prod]
        rw [hw] at hprod ⊢
        simp only [List.map_cons, List.prod_cons, conjTerm] at hprod
        have e : (L'.map conjTerm).prod = (p.1 * p.2 * p.1⁻¹)⁻¹ :=
          eq_inv_of_mul_eq_one_right hprod.symm
        rw [e]; group
      · rw [hw]; simp [FreeGroup.norm_one]; omega
  · obtain ⟨L, hlen, hrel, hprod⟩ := hfac
    obtain ⟨T, hT, eT⟩ := dg_list R L hrel
    rw [hlen, ← hprod] at *
    obtain ⟨T', h1, h2, h3⟩ := dg_reduce R T.length T le_rfl hT
    rw [eT] at h2
    have hne : T' ≠ [] := by
      rintro rfl
      exact hw (by rw [← h2, mk_nil])
    obtain ⟨T1, x, T2, e, r', r'', hm', j, w', hk', hr, hf, hw'⟩ := dg_pos R h1 h3 hne
    rw [h2] at hw'
    have hnorm : FreeGroup.norm w = T1.length + (T2.length + 1) := by
      rw [← h2, FreeGroup.norm, FreeGroup.toWord_mk,
        FreeGroup.IsReduced.reduce_eq (FreeGroup.isReduced_iff_not_step.2 h3), e]
      simp
    have hn1 := FreeGroup.norm_mk_le (L₁ := T1)
    obtain ⟨L2, hl2, hrl2, hpr2⟩ := hf
    by_cases hc : FreeGroup.norm r' ≤ FreeGroup.norm r'' + 1
    · refine ⟨FreeGroup.mk T1 * r'⁻¹, r' * lt1 x * r'', L2, hr, by omega, hrl2, ?_, ?_⟩
      · rw [← hpr2]; exact hw'
      · have := FreeGroup.norm_mul_le (FreeGroup.mk T1) r'⁻¹
        rw [FreeGroup.norm_inv_eq] at this
        omega
    · refine ⟨FreeGroup.mk T1 * lt1 x * r'', r' * lt1 x * r'', L2, hr, by omega, hrl2, ?_, ?_⟩
      · rw [← hpr2, hw']; group
      · have a1 := FreeGroup.norm_mul_le (FreeGroup.mk T1 * lt1 x) r''
        have a2 := FreeGroup.norm_mul_le (FreeGroup.mk T1) (lt1 x)
        have a3 : FreeGroup.norm (lt1 x) ≤ 1 := FreeGroup.norm_mk_le (L₁ := [x])
        omega

end main

end OMA.W2620

theorem OMA.solution : type_of% @OMA.S_mo_144220.main := OMA.W2620.aux
