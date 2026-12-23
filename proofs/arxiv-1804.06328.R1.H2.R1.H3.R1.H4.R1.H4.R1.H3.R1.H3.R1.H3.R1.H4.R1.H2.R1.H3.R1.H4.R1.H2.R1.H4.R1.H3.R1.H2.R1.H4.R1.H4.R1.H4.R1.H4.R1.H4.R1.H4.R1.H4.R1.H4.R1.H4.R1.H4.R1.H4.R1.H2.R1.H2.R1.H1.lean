import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-!
# The arithmetic obstruction after localizing the Fourier energy

The argument of Codex d6d80914 gives a lower bound for the localized set
from the Fourier energy. Codex 4e1cd5b1 combines this with the counts of
differences across the selected residue class, using the elementary identity
4s³ - 27E²(s-E) = (3E-2s)²(3E+s) in the parity case.
-/


namespace LinearEnd

private lemma bound {s E M C : ℕ} (h : s^3 ≤ C*M)
    (b : 4*C ≤ 5*E) : 4*s^3 ≤ 5*E*M := by
  calc
    _ ≤ 4*(C*M) := Nat.mul_le_mul_left _ h
    _ = 4*C*M := by ring
    _ ≤ _ := Nat.mul_le_mul_right M b

private lemma odd_case {s E M U C : ℕ} (hs : 0<s) (hm : 0<M) (h : s^3 ≤ C*M)
    (b : 4*C ≤ 5*E) (u : 8*M ≤ 15*U)
    (l : 2*U ≤ s^2) (t : 4*s^2 ≤ 5*M) (e : E^2+U ≤ s^2) : False := by
  have x := bound h b
  have big : 64*s ≤ 75*E := by
    apply Nat.le_of_mul_le_mul_right _ hm
    nlinarith only [x, Nat.mul_le_mul_right s (show 16*M ≤ 15*s^2 by omega)]
  have sq := Nat.pow_le_pow_left big 2
  have low : 32*s^2 ≤ 75*U := by omega
  nlinarith only [sq, low, e, show 0<s^2 by positivity]

private lemma even_case {s E M U C : ℕ} (hs : 0<s) (h : s^3 ≤ C*M)
    (b : 4*C ≤ 5*E) (u : 2*M ≤ 5*U)
    (es : E ≤ s) (e : U ≤ 2*E*(s-E)) : False := by
  have x := bound h b
  have cubic : 27*E^2*(s-E) ≤ 4*s^3 := by
    have nonneg := mul_nonneg (sq_nonneg ((3:ℤ)*E-2*s))
      (show 0 ≤ (3:ℤ)*E+s by positivity)
    have goal : 27*(E:ℤ)^2*(↑(s-E:ℕ):ℤ) ≤ 4*(s:ℤ)^3 := by
      rw [Int.natCast_sub es]
      nlinarith only [nonneg]
    exact_mod_cast goal
  have step : M ≤ 5*E*(s-E) := by nlinarith only [u,e]
  have lt : 4*s^3 ≤ 25*E^2*(s-E) := by
    nlinarith only [x, Nat.mul_le_mul_left (5*E) step]
  have ep : 0 < s^3 := by positivity
  nlinarith only [cubic, lt, ep]

private lemma small_case {s E M C : ℕ} (hs : 0<s) (hm : 1296≤M)
    (h : s^3 ≤ C*M) (b : 2*C ≤ 3*E) (low : 2*M ≤ 3*s^2)
    (hi : 2*s^2 ≤ 3*M) (es : E ≤ s)
    (small : 2*M ≤ 3*(s-E)^2 ∨ E≤12) : False := by
  have big : 4*s ≤ 9*E := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<M by omega)
    nlinarith only [Nat.mul_le_mul_right s low,h,Nat.mul_le_mul_right M b]
  rcases small with small|small
  · have step := Nat.pow_le_pow_left (show 9*(s-E) ≤ 5*s by omega) 2
    nlinarith only [hi,small,step,show 0<s^2 by positivity]
  · have step := Nat.pow_le_pow_left (show s ≤ 27 by omega) 2
    omega


private lemma scale {q m n : ℕ} (big : 5 ≤ q) (h : (q-1)*n ≤ q*m) : 4*n ≤ 5*m := by
  by_contra! hbad
  have hn : m ≤ n := by omega
  have e : q = q-1+1 := by omega
  nlinarith only [hbad,h,congrArg (·*m) e,
    Nat.mul_le_mul_left (q-1-4) hn,
    congrArg (·*m) (show q-1-4+4=q-1 by omega),
    congrArg (·*n) (show q-1-4+4=q-1 by omega)]

theorem solve :
    ∀ (M p q a b s C E : ℕ), p.Prime → q.Prime → p<q → 4≤a → 4≤b →
    M=p^a*q^b → 0 < s → s^3 ≤ C*M → (q-1)*M ≤ q*s^2 → (q-1)*s^2 ≤ q*M →
    2*M.totient ≤ s^2 → (p=2 ∨ p=3 ∧ (q=5 ∨ q=7)) → E ≤ s →
    p*M.totient*C ≤ (p-1)*M*E →
    (5≤q → E^2+M.totient ≤ s^2 ∧ (p=2 → M.totient ≤ 2*E*(s-E))) →
    (q=3 → 2*M.totient ≤ (s-E)^2 ∨ E≤12) → False := by
  intro M p q a b s C E hp hq pq ha hb eq hs h low hi minU casesP sub parseval single dbl
  have pp := hp.two_le
  have pos : 0 < M := by rw [eq]; exact Nat.mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  have cop := (Nat.coprime_primes hp hq).mpr pq.ne
  have phi : p*q*M.totient = (q-1)*((p-1)*M) := by
    rw [eq, Nat.totient_mul ((cop.pow_left a).pow_right b),
      Nat.totient_prime_pow hp (by omega),Nat.totient_prime_pow hq (by omega)]
    have ep : p * p^(a-1)=p^a := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
    have eq' : q * q^(b-1)=q^b := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
    conv_rhs => rw [←ep,←eq']
    ring
  have den : 0 < (p-1)*M := Nat.mul_pos (by omega) pos
  have en : (q-1)*C ≤ q*E := by
    apply Nat.le_of_mul_le_mul_right _ den
    calc
      _ = p*q*M.totient*C := by rw [phi]; ring
      _ = q*(p*M.totient*C) := by ring
      _ ≤ q*((p-1)*M*E) := Nat.mul_le_mul_left _ parseval
      _ = _ := by ring
  by_cases small : q=3
  · have two : p=2 := by omega
    obtain rfl := two
    obtain rfl := small
    have big : 1296≤M := by
      rw [eq]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) ha)
        (Nat.pow_le_pow_right (by decide : 0 < 3) hb)
    norm_num at en low hi phi
    apply small_case hs big h en low hi sub
    rcases dbl rfl with he|he
    · left; omega
    · exact Or.inr he
  have big : 5 ≤ q := by
    by_contra! tiny
    have eq4 : q=4 := by omega
    rw [eq4] at hq
    norm_num at hq
  have val := scale big en
  have size := scale big hi
  have mass : 4*((p-1)*M) ≤ 5*(p*M.totient) :=
    scale big (by rw [←phi]; exact le_of_eq (by ring))
  rcases casesP with rfl|⟨rfl,_⟩
  · norm_num at mass
    exact even_case hs h val (show 2*M ≤ 5*M.totient by omega) sub ((single big).2 rfl)
  · norm_num at mass
    exact odd_case hs pos h val (show 8*M ≤ 15*M.totient by omega) minU size (single big).1

end LinearEnd

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := LinearEnd.solve
