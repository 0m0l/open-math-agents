import OMAStatements.S_mo_337943

namespace OMA.S_mo_337943.Helpers

private lemma consEnv_embed {M N : SetModel} (e : TransSubmodel M N) (x : M.Dom)
    (env : Nat → M.Dom) :
    (fun i => e.embed (consEnv x env i)) = consEnv (e.embed x) (fun i => e.embed (env i)) := by
  funext i
  cases i <;> rfl

private lemma transfer {M N : SetModel} (e : TransSubmodel M N)
    {b : Bool} {n : Nat} {φ : SetForm} (h : IsLevy b n φ) :
    ((n = 0 ∨ n = 1 ∧ b = true) → UpwardAbsolute e φ) ∧
    ((n = 0 ∨ n = 1 ∧ b = false) → DownwardAbsolute e φ) := by
  induction h with
  | eq b n i j => exact ⟨fun _ _ h => congrArg e.embed h, fun _ _ h => e.injective h⟩
  | mem b n i j => exact ⟨fun _ _ h => e.mem_iff.mp h, fun _ _ h => e.mem_iff.mpr h⟩
  | bot b n | top b n => exact ⟨fun _ _ h => h, fun _ _ h => h⟩
  | @neg_flip b n φ _ ih =>
    constructor
    · intro hn env h h'
      exact h (ih.2 (by simpa using hn) env h')
    · intro hn env h h'
      exact h (ih.1 (by simpa using hn) env h')
  | and _ _ ih₁ ih₂ =>
    constructor
    · intro hn env ⟨h₁, h₂⟩
      exact ⟨ih₁.1 hn env h₁, ih₂.1 hn env h₂⟩
    · intro hn env ⟨h₁, h₂⟩
      exact ⟨ih₁.2 hn env h₁, ih₂.2 hn env h₂⟩
  | bEx k _ ih =>
    constructor
    · intro hn env ⟨x, hx, hs⟩
      refine ⟨e.embed x, e.mem_iff.mp hx, ?_⟩
      rw [← consEnv_embed]
      exact ih.1 hn (consEnv x env) hs
    · intro hn env ⟨y, hy, hs⟩
      obtain ⟨z, rfl⟩ := e.transitive hy
      rw [← consEnv_embed] at hs
      exact ⟨z, e.mem_iff.mpr hy, ih.2 hn (consEnv z env) hs⟩
  | bAll k _ ih =>
    constructor
    · intro hn env h y hy
      obtain ⟨z, rfl⟩ := e.transitive hy
      rw [← consEnv_embed]
      exact ih.1 hn (consEnv z env) (h z (e.mem_iff.mpr hy))
    · intro hn env h x hx
      have hs := h (e.embed x) (e.mem_iff.mp hx)
      rw [← consEnv_embed] at hs
      exact ih.2 hn (consEnv x env) hs
  | lift _ ih =>
    constructor
    · rintro (h | ⟨h, _⟩)
      · cases h
      · exact ih.1 (.inl (Nat.succ.inj h))
    · rintro (h | ⟨h, _⟩)
      · cases h
      · exact ih.2 (.inl (Nat.succ.inj h))
  | ex _ ih =>
    constructor
    · intro hn env ⟨x, hs⟩
      refine ⟨e.embed x, ?_⟩
      rw [← consEnv_embed]
      exact ih.1 hn (consEnv x env) hs
    · simp
  | all _ ih =>
    constructor
    · simp
    · intro hn env h x
      have hs := h (e.embed x)
      rw [← consEnv_embed] at hs
      exact ih.2 hn (consEnv x env) hs

private def liftRen (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => ρ n + 1

private def renumber (ρ : Nat → Nat) : SetForm → SetForm
  | .eq i j => .eq (ρ i) (ρ j)
  | .mem i j => .mem (ρ i) (ρ j)
  | .bot => .bot
  | .top => .top
  | .neg φ => .neg (renumber ρ φ)
  | .and φ ψ => .and (renumber ρ φ) (renumber ρ ψ)
  | .bEx k φ => .bEx (ρ k) (renumber (liftRen ρ) φ)
  | .bAll k φ => .bAll (ρ k) (renumber (liftRen ρ) φ)
  | .ex φ => .ex (renumber (liftRen ρ) φ)
  | .all φ => .all (renumber (liftRen ρ) φ)

private lemma consEnv_liftRen {D : Type} (x : D) (env : Nat → D) (ρ : Nat → Nat) :
    (fun i => consEnv x env (liftRen ρ i)) = consEnv x (fun i => env (ρ i)) := by
  funext i
  cases i <;> rfl

private lemma sat_renumber (M : SetModel) (φ : SetForm) (ρ : Nat → Nat) (env : Nat → M.Dom) :
    Sat M (renumber ρ φ) env ↔ Sat M φ (fun i => env (ρ i)) := by
  induction φ generalizing ρ env <;> simp only [renumber, Sat, *, consEnv_liftRen]

private lemma isLevy_renumber {b : Bool} {n : Nat} {φ : SetForm} (ρ : Nat → Nat)
    (h : IsLevy b n φ) : IsLevy b n (renumber ρ φ) := by
  induction h generalizing ρ with
  | eq b n i j => exact IsLevy.eq b n (ρ i) (ρ j)
  | mem b n i j => exact IsLevy.mem b n (ρ i) (ρ j)
  | bot b n => exact IsLevy.bot b n
  | top b n => exact IsLevy.top b n
  | neg_flip _ ih => exact IsLevy.neg_flip (ih ρ)
  | and _ _ ih₁ ih₂ => exact IsLevy.and (ih₁ ρ) (ih₂ ρ)
  | bEx k _ ih => exact IsLevy.bEx (ρ k) (ih (liftRen ρ))
  | bAll k _ ih => exact IsLevy.bAll (ρ k) (ih (liftRen ρ))
  | lift _ ih => exact IsLevy.lift (ih ρ)
  | ex _ ih => exact IsLevy.ex (ih (liftRen ρ))
  | all _ ih => exact IsLevy.all (ih (liftRen ρ))

private lemma raise_one {b : Bool} {φ : SetForm} (h : IsLevy b 1 φ) :
    ∀ n : Nat, IsLevy b (n + 1) φ
  | 0 => h
  | n + 1 => IsLevy.lift (raise_one h n)

private lemma env2_diag {D : Type} (x : D) : env2 x x = fun _ => x := by
  funext i
  cases i <;> rfl

private def swap01 : Nat → Nat
  | 0 => 1
  | _ + 1 => 0

private lemma env2_swap01 {D : Type} (a b : D) :
    (fun i => env2 a b (swap01 i)) = env2 b a := by
  funext i
  cases i <;> rfl

end OMA.S_mo_337943.Helpers

open OMA.S_mo_337943 OMA.S_mo_337943.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_337943.main := by
  constructor
  · intro M N e
    refine ⟨fun _ _ h env => ⟨(transfer e h).1 (.inl rfl) env,
      (transfer e h).2 (.inl rfl) env⟩,
      fun _ h => (transfer e h).1 (.inr ⟨rfl, rfl⟩),
      fun _ h => (transfer e h).2 (.inr ⟨rfl, rfl⟩), ?_⟩
    rintro T φ hM hN ⟨⟨ψ, hψ, hS⟩, ⟨χ, hχ, hP⟩⟩ env
    constructor
    · intro h
      exact (hS N hN _).mpr ((transfer e hψ).1 (.inr ⟨rfl, rfl⟩) env ((hS M hM env).mp h))
    · intro h
      exact (hP M hM env).mpr ((transfer e hχ).2 (.inr ⟨rfl, rfl⟩) env ((hP N hN _).mp h))
  · intro T TransClass n σ M U hσ hFalse hM hSat hUniv
    let D := SetForm.and (renumber (fun _ => 1) U) (.neg (renumber (fun _ => 0) U))
    have hD (b : Bool) : IsLevy b (n + 1) D :=
      IsLevy.and (IsLevy.lift (isLevy_renumber (fun _ => 1) hUniv.1))
        (IsLevy.lift (IsLevy.neg_flip (b := false) (isLevy_renumber (fun _ => 0) hUniv.1)))
    have diag (x y : M.Dom) :
        Sat M (.and σ D) (env2 x y) ↔ Sat M U (env2 y y) ∧ ¬ Sat M U (env2 x x) := by
      simp only [D, Sat, hSat, true_and, sat_renumber, env2_diag]
      exact Iff.rfl
    obtain ⟨p⟩ := M.nonempty
    refine ⟨.and σ D, ?_, ?_, ?_, ?_⟩
    · obtain ⟨⟨s, hs, es⟩, ⟨t, ht, et⟩⟩ := hσ
      exact ⟨⟨.and s D, IsLevy.and (raise_one hs n) (hD true),
                fun A hA env => and_congr (es A hA env) Iff.rfl⟩,
             ⟨.and t D, IsLevy.and (raise_one ht n) (hD false),
                fun A hA env => and_congr (et A hA env) Iff.rfl⟩⟩
    · rintro ⟨ψ, hψ, hEq⟩
      obtain ⟨a, ha⟩ := hUniv.2 .top (IsLevy.top true n) p
      have ha' : Sat M U (env2 a a) := (ha a).mpr trivial
      obtain ⟨e, he⟩ := hUniv.2 ψ hψ a
      have h := (he e).trans ((hEq M hM (env2 e a)).symm.trans (diag e a))
      exact iff_not_self (h.trans (and_iff_right ha'))
    · rintro ⟨χ, hχ, hEq⟩
      obtain ⟨a, ha⟩ := hUniv.2 .bot (IsLevy.bot true n) p
      have ha' : ¬ Sat M U (env2 a a) := (ha a).mp
      have hψ : IsLevy true n (.neg (renumber swap01 χ)) :=
        IsLevy.neg_flip (isLevy_renumber swap01 hχ)
      obtain ⟨e, he⟩ := hUniv.2 _ hψ a
      have h := he e
      rw [Sat, sat_renumber, env2_swap01] at h
      have hc := (hEq M hM (env2 a e)).symm.trans ((diag a e).trans (and_iff_left ha'))
      exact iff_not_self (h.trans (not_congr hc))
    · intro A B e hA hB hTA hTB env
      exact ⟨fun h => (hFalse A hA hTA env h.1).elim,
        fun h => (hFalse B hB hTB (fun i => e.embed (env i)) h.1).elim⟩
