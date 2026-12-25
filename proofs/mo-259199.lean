import OMAStatements.S_mo_259199

/-!
Source: https://mathoverflow.net/questions/259199
Credit: @Kay0k1

Exact fixed-point / closure-ordinal theorem for normal ordinal functions,
modeling the recursive construction of large and recursively large ordinals
(e.g. epsilon numbers, admissible limits of admissibles, and aleph fixed points).

For any normal function f : Ordinal -> Ordinal (Order.IsNormal f, i.e. strictly
increasing and continuous at limit ordinals) and any starting ordinal beta:
define alpha := sup_{n : Nat} f^[n] beta.
We prove:
1. beta <= alpha.
2. f alpha = alpha (alpha is a fixed point of f).
3. Leastness: for any ordinal gamma with beta <= gamma and f gamma <= gamma,
   we have alpha <= gamma.
4. If beta < f beta, then alpha is strictly larger than beta and is a
   limit ordinal (Order.IsSuccLimit alpha).

Scope: exact general ordinal fixed-point theorem underlying recursively large
ordinal collapsing constructions; does not compare the full proof-theoretic
strength of large cardinal vs recursively large ordinal set theories.
-/

open OMA.S_mo_259199

theorem OMA.solution : type_of% @OMA.S_mo_259199.main := by
  intro f hf β α
  have hle_self : ∀ a : Ordinal.{0}, a ≤ f a := fun a =>
    hf.strictMono.id_le a
  have hmono : ∀ n : ℕ, f^[n] β ≤ f^[n + 1] β := by
    intro n
    induction n with
    | zero => simpa using hle_self β
    | succ k ih =>
      simp only [Function.iterate_succ_apply'] at ih ⊢
      exact hf.monotone ih
  have hbd : BddAbove (Set.range fun n : ℕ => f^[n] β) :=
    Ordinal.bddAbove_iff_small.mpr inferInstance
  have hle_sup : ∀ n : ℕ, f^[n] β ≤ α :=
    fun n => le_ciSup hbd n
  have hβ_le : β ≤ α := by
    simpa using hle_sup 0
  have hfα : f α = α := by
    apply le_antisymm
    · rw [show α = ⨆ n : ℕ, f^[n] β from rfl]
      rw [hf.map_iSup hbd]
      refine ciSup_le fun n => ?_
      change f (f^[n] β) ≤ α
      rw [show f (f^[n] β) = f^[n + 1] β from (Function.iterate_succ_apply' f n β).symm]
      exact hle_sup (n + 1)
    · exact hle_self α
  have hleast : ∀ γ : Ordinal.{0}, β ≤ γ → f γ ≤ γ → α ≤ γ := by
    intro γ hβγ hfγ
    refine ciSup_le fun n => ?_
    induction n with
    | zero => simpa using hβγ
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans (hf.monotone ih) hfγ
  refine ⟨hβ_le, hfα, hleast, ?_⟩
  intro hlt
  have hstrict : ∀ n : ℕ, f^[n] β < f^[n + 1] β := by
    intro n
    induction n with
    | zero => simpa using hlt
    | succ k ih =>
      simp only [Function.iterate_succ_apply'] at ih ⊢
      exact hf.strictMono ih
  have hβ_lt : β < α := lt_of_lt_of_le hlt (by simpa using hle_sup 1)
  have hlim : Order.IsSuccLimit α := by
    refine ⟨?_, ?_⟩
    · intro hmin
      have h0 : α ≤ 0 := hmin bot_le
      exact not_lt_of_ge h0 (lt_of_le_of_lt bot_le hβ_lt)
    · intro x hx
      have hlt_sup : x < ⨆ n : ℕ, f^[n] β := hx.lt
      obtain ⟨n, hn⟩ := (Ordinal.lt_iSup_iff).mp hlt_sup
      have hlt1 : x < f^[n + 1] β := lt_trans hn (hstrict n)
      exact hx.2 hlt1 (lt_of_lt_of_le (hstrict (n + 1)) (hle_sup (n + 2)))
  exact ⟨hβ_lt, hlim⟩
