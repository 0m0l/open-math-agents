import OMAStatements.S_mo_283411
import Mathlib

open OMA.S_mo_283411

private theorem exists_seq_of_ex {α : Type*} (a : α) (r : α → α → Prop)
    (h : ∀ x, ∃ y, r x y) :
    ∃ f : ℕ → α, f 0 = a ∧ ∀ n, r (f n) (f (n + 1)) := by
  classical
  let next : α → α := fun x => Classical.choose (h x)
  have hnext : ∀ x, r x (next x) := fun x => Classical.choose_spec (h x)
  let f : ℕ → α := fun n => Nat.rec a (fun _ x => next x) n
  refine ⟨f, rfl, ?_⟩
  intro n
  change r (f n) (next (f n))
  exact hnext (f n)

private theorem acc_region_of_terminating {C Q : Type*} (step : C → C → Prop)
    (edge : Q → Q → Prop) (region : C → Q)
    (hlift : ∀ c q, edge (region c) q → ∃ d, step c d ∧ region d = q)
    (c : C)
    (hno : ¬ ∃ f : ℕ → C, f 0 = c ∧ ∀ n, step (f n) (f (n + 1))) :
    Acc (fun q r => edge r q) (region c) := by
  classical
  by_contra hacc
  let Bad : Q → Prop := fun q => ¬ Acc (fun q r => edge r q) q
  have hbad : ∀ q, Bad q → ∃ r, edge q r ∧ Bad r := by
    intro q hq
    by_contra h
    apply hq
    apply Acc.intro
    intro r hqr
    by_contra hr
    exact h ⟨r, hqr, hr⟩
  let a : {q // Bad q} := ⟨region c, hacc⟩
  have hnext : ∀ x : {q // Bad q}, ∃ y : {q // Bad q}, edge x.1 y.1 := by
    intro x
    obtain ⟨r, hqr, hr⟩ := hbad x.1 x.2
    exact ⟨⟨r, hr⟩, hqr⟩
  obtain ⟨qf, hqf0, hqf⟩ :=
    exists_seq_of_ex a (fun x y : {q // Bad q} => edge x.1 y.1) hnext
  let A := Σ n : ℕ, {d : C // region d = (qf n).1}
  have hc : region c = (qf 0).1 := by
    rw [hqf0]
  let a0 : A := ⟨0, c, hc⟩
  have hnextC : ∀ x : A, ∃ y : A,
      y.1 = x.1 + 1 ∧ step x.2.1 y.2.1 := by
    intro x
    have he : edge (region x.2.1) (qf (x.1 + 1)).1 := by
      rw [x.2.2]
      exact hqf x.1
    obtain ⟨d, hd, hdr⟩ := hlift x.2.1 (qf (x.1 + 1)).1 he
    exact ⟨⟨x.1 + 1, d, hdr⟩, rfl, hd⟩
  obtain ⟨g, hg0, hg⟩ := exists_seq_of_ex a0
    (fun x y : A => y.1 = x.1 + 1 ∧ step x.2.1 y.2.1) hnextC
  let f : ℕ → C := fun n => (g n).2.1
  apply hno
  refine ⟨f, ?_, ?_⟩
  · change (g 0).2.1 = c
    rw [hg0]
  · intro n
    change step (g n).2.1 (g (n + 1)).2.1
    exact (hg n).2

private theorem exists_trace_bound_of_acc {C Q : Type*} [Finite Q]
    (step : C → C → Prop) (edge : Q → Q → Prop) (region : C → Q)
    (hedge : ∀ c d, step c d → edge (region c) (region d))
    (q : Q) (hq : Acc (fun q r => edge r q) q) :
    ∃ B : ℕ, ∀ (c : C) (n : ℕ), region c = q → HasTrace step c n → n ≤ B := by
  classical
  induction hq with
  | intro q _hacc ih =>
    let finQ : Fintype Q := Fintype.ofFinite Q
    have hex : ∀ r : Q, ∃ b : ℕ, edge q r →
        ∀ (c : C) (n : ℕ), region c = r → HasTrace step c n → n ≤ b := by
      intro r
      by_cases hqr : edge q r
      · obtain ⟨B, hB⟩ := ih r hqr
        exact ⟨B, fun _ => hB⟩
      · exact ⟨0, fun h => (hqr h).elim⟩
    choose b hb using hex
    let B : ℕ := ((@Finset.univ Q finQ).sum b) + 1
    refine ⟨B, ?_⟩
    intro c n hc ht
    cases ht with
    | zero =>
      exact Nat.zero_le B
    | @next c d n hcd hdt =>
      have he : edge q (region d) := by
        rw [← hc]
        exact hedge c d hcd
      have hn : n ≤ b (region d) := hb (region d) he d n rfl hdt
      have hsum : b (region d) ≤ (@Finset.univ Q finQ).sum b :=
        Finset.single_le_sum (fun i _ => Nat.zero_le (b i))
          (@Finset.mem_univ Q finQ (region d))
      change n + 1 ≤ B
      dsimp [B]
      omega

private theorem exists_max_trace_length {P : ℕ → Prop} (h0 : P 0) :
    ∀ B : ℕ, (∀ m, P m → m ≤ B) →
      ∃ n, P n ∧ ∀ m, P m → m ≤ n := by
  classical
  intro B
  induction B with
  | zero =>
    intro hB
    exact ⟨0, h0, hB⟩
  | succ B ih =>
    intro hB
    by_cases h : P (B + 1)
    · exact ⟨B + 1, h, hB⟩
    · apply ih
      intro m hm
      have hle : m ≤ B + 1 := hB m hm
      have hne : m ≠ B + 1 := by
        intro heq
        apply h
        rwa [← heq]
      omega

theorem OMA.solution : type_of% @OMA.S_mo_283411.main := by
  intro C Q hQ step edge region start hedge hlift hno
  have hacc : Acc (fun q r => edge r q) (region start) :=
    acc_region_of_terminating step edge region hlift start hno
  obtain ⟨B, hB⟩ :=
    exists_trace_bound_of_acc step edge region hedge (region start) hacc
  exact exists_max_trace_length (P := fun n => HasTrace step start n)
    (HasTrace.zero start) B (fun n hn => hB start n rfl hn)
