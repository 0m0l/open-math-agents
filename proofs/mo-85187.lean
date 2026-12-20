import OMAStatements.S_mo_85187
import Mathlib

-- Problem: mo-85187
-- Upstream: https://mathoverflow.net/questions/85187
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_85187

namespace OMA.Aux_mo_85187

lemma single (p fuel n : ℕ) (h : n ≤ fuel) :
    stripPrimeAux p fuel n ∣ n ∧
    (n ≠ 0 → 2 ≤ p → ¬ p ∣ stripPrimeAux p fuel n) ∧
    ∀ q : ℕ, IsPrimeNat q → q ∣ n → q ∣ p ∨ q ∣ stripPrimeAux p fuel n := by
  induction fuel generalizing n with
  | zero =>
    have : n = 0 := by omega
    subst n
    exact ⟨dvd_refl _, fun hn => False.elim (hn rfl), fun _ _ hd => Or.inr hd⟩
  | succ k ih =>
    rw [stripPrimeAux]
    split
    · rename_i cond
      obtain ⟨hp, hn, hd⟩ := cond
      have eq := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)
      have lt := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp
      obtain ⟨ha, hb, hc⟩ := ih (n / p) (by omega)
      have nz : n / p ≠ 0 := by
        intro he
        rw [he, mul_zero] at eq
        exact hn eq.symm
      refine ⟨ha.trans (dvd_of_mul_left_eq _ eq), fun _ => hb nz, ?_⟩
      intro q hq hqn
      rw [← eq] at hqn
      exact (hq.2 _ _ hqn).elim Or.inl (hc q hq)
    · rename_i cond
      exact ⟨dvd_refl _, fun hn hp hd => cond ⟨hp, hn, Nat.mod_eq_zero_of_dvd hd⟩,
        fun _ _ hd => Or.inr hd⟩

lemma divides (S : List ℕ) (n : ℕ) : stripPrimes S n ∣ n := by
  induction S generalizing n with
  | nil => exact dvd_refl _
  | cons p S ih => exact (ih (stripPrime p n)).trans (single p n n le_rfl).1

lemma clean (S : List ℕ) (n : ℕ) (hn : n ≠ 0) (hs : ∀ p ∈ S, 2 ≤ p) :
    ∀ p ∈ S, ¬ p ∣ stripPrimes S n := by
  induction S generalizing n with
  | nil => simp
  | cons r S ih =>
    intro p hp hd
    rcases List.mem_cons.mp hp with rfl | hm
    · exact (single p n n le_rfl).2.1 hn (hs p (by simp))
        (hd.trans (divides S (stripPrime p n)))
    · have nz : stripPrime r n ≠ 0 := ne_zero_of_dvd_ne_zero hn (single r n n le_rfl).1
      exact ih _ nz (fun t ht => hs t (List.mem_cons_of_mem _ ht)) p hm hd

lemma primeOf {p : ℕ} (h : IsPrimeNat p) : Nat.Prime p := by
  have h2 := h.1
  exact Nat.prime_iff.mpr ⟨by omega, by simp only [Nat.isUnit_iff]; omega, h.2⟩

lemma sound (S : List ℕ) (n q : ℕ) (hs : ∀ p ∈ S, IsPrimeNat p)
    (hq : IsPrimeNat q) (hd : q ∣ n) (he : stripPrimes S n = 1) : q ∈ S := by
  have h2 := hq.1
  induction S generalizing n with
  | nil =>
    change n = 1 at he
    rw [he] at hd
    have := Nat.eq_one_of_dvd_one hd
    omega
  | cons p S ih =>
    rcases (single p n n le_rfl).2.2 q hq hd with hp | hr
    · have := (Nat.dvd_prime (primeOf (hs p (by simp)))).mp hp
      exact List.mem_cons.mpr (.inl (by omega))
    · exact List.mem_cons_of_mem _ (ih _ (fun t ht => hs t (List.mem_cons_of_mem _ ht)) hr he)

end OMA.Aux_mo_85187

open OMA.Aux_mo_85187

theorem OMA.solution : type_of% @OMA.S_mo_85187.main := by
  have ident : ∀ A B x : Int,
      (27 * B - 18 * A * x) * cubicVal A B x +
      (6 * A * x * x - 9 * B * x + 4 * A * A) * cubicDeriv A x = redDisc A B := by
    intros
    unfold cubicVal cubicDeriv redDisc
    ring
  refine ⟨ident, ?_, ?_, divides, clean, sound, fun S => Nat.eq_one_of_dvd_one (divides S 1),
    ?_, rfl, rfl, rfl⟩
  · intro A B x m hf hg
    rw [← ident A B x]
    exact dvd_add (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_right hg _)
  · intro A B u
    unfold weierstrassDisc redDisc weierstrassC4
    constructor <;> ring
  · intro S p n hp hs he
    have hn : n ≠ 0 := by
      intro hz
      subst n
      have zero : ∀ T : List ℕ, stripPrimes T 0 = 0 := by
        intro T
        induction T with
        | nil => rfl
        | cons _ _ ih => exact ih
      rw [zero] at he
      contradiction
    have h2 := (hs p hp).1
    by_contra h
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd h
    refine clean S (p * n) (mul_ne_zero (by omega) hn) (fun r hr => (hs r hr).1) q ?_ hd
    rcases hq.dvd_mul.mp (hd.trans (divides S (p * n))) with hqp | hqn
    · have eq := (Nat.dvd_prime (primeOf (hs p hp))).mp hqp
      rwa [eq.resolve_left hq.ne_one]
    · exact sound S n q hs ⟨hq.two_le, fun _ _ => hq.dvd_mul.mp⟩ hqn he
