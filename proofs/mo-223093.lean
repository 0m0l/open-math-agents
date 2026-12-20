import OMAStatements.S_mo_223093
import Mathlib

namespace OMA.MO223093

open OMA.S_mo_223093

open OMA.S_mo_223093

open OMA.S_mo_223093
theorem main' : 
    ∀ (A B P : Nat → Type) (H : Type)
      (a : ∀ n, A (n+1) → A n) (b : ∀ n, B (n+1) → B n)
      (f : ∀ n, A n → B n) (g : ∀ n, B n → A n)
      (_zero : ∀ n, P n) (δ : ∀ n, P n → P (n+1) → P n)
      (set : ∀ n, P n → P (n+1) → P n)
      (π : H → Limit B b),
    (∀ n x, g n (f n x) = x) → (∀ n y, f n (g n y) = y) →
    (∀ n x, f n (a n x) = b n (f (n+1) x)) →
    (∀ n z y, δ n (set n z y) y = z) →
    (∀ R : ∀ n, P n → P (n+1) → Prop,
      (∀ k : Nat, ∃ x : ∀ j, P j, ∀ n < k, R n (x n) (x (n+1))) →
      ∃ x : ∀ j, P j, ∀ n, R n (x n) (x (n+1))) →
    (∀ y, ∃ x, π x = y) →
    ((∀ z : ∀ j, P j, ∃ x : ∀ j, P j, ∀ n, δ n (x n) (x (n+1)) = z n) →
      ∀ x y, π x = π y → x = y) →
    ∃ F : Limit A a → H, (∀ x n, (π (F x)).val n = f n (x.val n)) ∧
      (∀ x y, F x = F y → x = y) ∧ ∀ y, ∃ x, F x = y
    := by
  intro A B P H a b f g zero δ set π hgf hfg hcomm hset hcompact hsurj hinj0
  have hML : ∀ z : ∀ j, P j, ∃ x : ∀ j, P j, ∀ n, δ n (x n) (x (n + 1)) = z n := by
    intro z
    apply hcompact (fun n u v => δ n u v = z n)
    intro k
    let val : Nat → ∀ j, P j := fun d => Nat.rec (motive := fun _ => ∀ j, P j) (fun j => zero j) (fun _ ih j => set j (z j) (ih (j + 1))) d
    refine ⟨fun j => val (k - j) j, ?_⟩
    intro n hn
    have hk : k - n = (k - (n + 1)) + 1 := by omega
    show δ n (val (k - n) n) (val (k - (n + 1)) (n + 1)) = z n
    rw [hk]
    exact hset n (z n) (val (k - (n + 1)) (n + 1))
  have hinj := hinj0 hML
  have hlim : ∀ x : Limit A a, ∀ n, b n (f (n + 1) (x.val (n + 1))) = f n (x.val n) := by
    intro x n
    rw [← hcomm, x.property n]
  choose F hF using fun x : Limit A a => hsurj ⟨fun n => f n (x.val n), hlim x⟩
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x n
    exact congrFun (congrArg Subtype.val (hF x)) n
  · intro x y hxy
    apply Subtype.ext
    funext n
    have h1 : (π (F x)).val n = (π (F y)).val n := by rw [hxy]
    have h2 : f n (x.val n) = f n (y.val n) := by
      have e1 := congrFun (congrArg Subtype.val (hF x)) n
      have e2 := congrFun (congrArg Subtype.val (hF y)) n
      exact e1.symm.trans (h1.trans e2)
    rw [← hgf n (x.val n), h2, hgf]
  · intro y
    have hy : ∀ n, a n (g (n + 1) ((π y).val (n + 1))) = g n ((π y).val n) := by
      intro n
      rw [← hgf n (a n (g (n + 1) ((π y).val (n + 1)))), hcomm, hfg, (π y).property n]
    refine ⟨⟨fun n => g n ((π y).val n), hy⟩, ?_⟩
    apply hinj
    rw [hF]
    apply Subtype.ext
    funext n
    show f n (g n ((π y).val n)) = (π y).val n
    rw [hfg]

end OMA.MO223093

theorem OMA.solution : type_of% @OMA.S_mo_223093.main := by
  exact OMA.MO223093.main'
