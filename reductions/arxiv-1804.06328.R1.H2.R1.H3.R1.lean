import OMAReductions.R_arxiv_1804_06328_R1_H2_R1
import Mathlib

/-!
# Prime-power orders in cyclic formal duality

The prime-power exclusion is known, see Malikiosis, arXiv:1704.04183,
Theorem 6.1 and references there. Here we use a short Fourier shift
argument followed by a first moment test for odd primes and a parity
argument with cyclic differences for powers of two. The binary step
is joint work with Codex d6d80914.
-/

namespace OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1
open OMA.S_arxiv_1804_06328

def H1 : Prop :=
  ∀ (N m : ℕ) [NeZero N], N=2^m → 4 ≤ m → ∀ S : Finset (ZMod N), 2 ∣ S.card →
    (∀ y : ZMod N, y.val%2=1 → nu S y=1) → nu S ((N/2:ℕ) : ZMod N)=0 →
    (∀ y : ZMod N, y≠0 → y≠((N/2:ℕ) : ZMod N) →
      nu S y=nu S (y+((N/2:ℕ) : ZMod N))) → False

def H2 : Prop :=
  ∀ (N p m : ℕ) [NeZero N], p.Prime → N=p^(m+1) →
    ∀ S T : Finset (ZMod N), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y) = nu S y) →
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y) = nu T y) →
      S.card^2=N ∧ (∀ y : ZMod N, ¬ p ∣ y.val → nu S y=1) ∧
      nu S ((N/p:ℕ) : ZMod N)=0 ∧
      ∀ y : ZMod N, y≠0 → y+((N/p:ℕ) : ZMod N)≠0 →
        nu S y=nu S (y+((N/p:ℕ) : ZMod N))

def H3 : Prop :=
  ∀ (N : ℕ) [NeZero N] (a : ZMod N), a+a≠0 →
    ∀ S : Finset (ZMod N), S.card^2=N →
      (∀ y : ZMod N, a*y≠0 → nu S y=1) → False

def H4 : Prop :=
  ∀ (N : ℕ) [NeZero N], N ≠ 4 → ¬ Squarefree N →
    (∀ p m : ℕ, p.Prime → N ≠ p^(m+1)) →
    ∀ (S T : Finset (ZMod N)), IsFormallyDual S T → IsPrimitive S → IsPrimitive T →
      S.card*T.card = N → ¬ Nat.Coprime S.card T.card →
      (∀ y : ZMod N, S.card ∣ T.card^2 * nu S y ∧ (y ≠ 0 → nu S y < S.card)) →
      (∀ y : ZMod N, T.card ∣ S.card^2 * nu T y ∧ (y ≠ 0 → nu T y < T.card)) →
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu S (↑u*y) = nu S y) →
      (∀ (u : (ZMod N)ˣ) (y : ZMod N), nu T (↑u*y) = nu T y) →
      False

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_1804_06328_R1_H2_R1.H3 := by
  intro binary arithmetic moment other N _ four ns S T ht hs ht' card nc ds dt us ut
  by_cases e : ∃ p m : ℕ, p.Prime ∧ N=p^(m+1)
  · obtain ⟨p,m,hp,eq⟩ := e
    obtain ⟨sq,one,zero,period⟩ := arithmetic N p m hp eq S T ht hs ht' us ut
    have div : p ∣ N := by rw [eq,pow_succ]; exact dvd_mul_left _ _
    have mul := Nat.div_mul_cancel div
    have pos := NeZero.pos N
    have hpos : 0 < N/p := Nat.div_pos (Nat.le_of_dvd pos div) hp.pos
    by_cases two : p=2
    · subst p
      have m4 : 4 ≤ m+1 := by
        by_contra! l
        have : m≤2 := by omega
        have less : N ≤ 8 := by
          rw [eq]
          exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : m+1 ≤ 3)
        have lower := OMA.R_arxiv_1804_06328_R1.two_le_card_of_isPrimitive
          (Nat.le_of_dvd pos div) hs
        have upper : S.card ≤ 2 := by
          by_contra! h
          nlinarith
        rw [show S.card=2 by omega] at sq
        omega
      have even : 2 ∣ S.card := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ S.card^2 by rwa [sq])
      have hh : ((N/2:ℕ) : ZMod N)+((N/2:ℕ) : ZMod N)=0 := by
        rw [← Nat.cast_add,show N/2+N/2=N by omega,ZMod.natCast_self]
      refine binary N (m+1) eq m4 S even (fun y hy => one y (by omega)) zero ?_
      intro y hy nne
      apply period y hy
      intro h
      exact nne (add_right_cancel (h.trans hh.symm))
    · have hp3 : 3≤p := by have := hp.two_le; omega
      have lt : N/p+N/p<N := by nlinarith
      have nz : ((N/p:ℕ) : ZMod N)+((N/p:ℕ) : ZMod N)≠0 := by
        rw [← Nat.cast_add,ne_eq,ZMod.natCast_eq_zero_iff]
        exact Nat.not_dvd_of_pos_of_lt (by omega) lt
      apply moment N _ nz S sq
      intro y hy
      apply one y
      rintro ⟨j,hj⟩
      apply hy
      rw [← ZMod.natCast_zmod_val y,← Nat.cast_mul,hj,← mul_assoc,mul,Nat.cast_mul,
        ZMod.natCast_self,zero_mul]
  · exact other N four ns (fun p m hp eq => e ⟨p,m,hp,eq⟩) S T ht hs ht' card nc ds dt us ut

end OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1
