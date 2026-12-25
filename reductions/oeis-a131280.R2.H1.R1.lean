import OMAReductions.R_oeis_a131280_R2
import Mathlib

/-!
# Pollock’s odd tail via cancellation of dyadic Fourier modes

Credit: @pankajarm. Source: https://oeis.org/A131280 (the conjecture
in the comment). The statement by @JeremyDevs uses seven natural-number
indices, allowing zeros. We treat the odd tail of @hafidh561's #153768.

Write O(x) = x(2x²+1)/3. For B = 2^k and a primitive N-th root z, N = 8B³,
the seventh power of the one-term exponential sum counts ordered tuples
after a finite Fourier filter. No residue can wrap around the modulus.
A B-th root other than one contributes zero because O permutes the
residues mod B. The trivial frequency contributes B^7.

The only remaining input H4 is noncancellation against this explicit
term by modes of order greater than B. We prove the converse too. This
criterion uses a finite sum for each n and needs no real limiting argument.
-/

namespace OMA.R_oeis_a131280_R2_H1_R1

def H1 : Prop :=
  ∀ (k : ℕ) (z : ℂ), z^(2^k) = 1 → z ≠ 1 →
    (∑ i : Fin (2^k), z^((i:ℕ) * (2 * (i:ℕ)^2 + 1) / 3)) = 0

def H2 : Prop :=
  ∀ (B : ℕ) (p : Fin B → ℕ) (z : ℂ),
    (∑ i : Fin B, z^(p i))^7 = ∑ x : Fin 7 → Fin B, z^(∑ i : Fin 7, p (x i))

def H3 : Prop :=
  ∀ (N n s : ℕ), n < N → s < N → ∀ z : ℂ, IsPrimitiveRoot z N →
    (∑ t ∈ Finset.range N, (z^t)^(N-n) * (z^t)^s) = if s = n then (N : ℂ) else 0

def H4 : Prop :=
  ∀ n : ℕ, 20000 < n → n % 2 = 1 →
    ∀ k : ℕ, 3*n < 2*(2^k)^3 →
    let B : ℕ := 2^k
    let N : ℕ := 8*B^3
    ∀ z : ℂ, IsPrimitiveRoot z N →
      (∑ t ∈ (Finset.range N).filter (fun t => (z^t)^B ≠ 1),
        (z^t)^(N-n) * (∑ i : Fin B, (z^t)^((i:ℕ) * (2 * (i:ℕ)^2 + 1) / 3))^7) ≠
        -(B:ℂ)^7

theorem clip (n i B : ℕ) (h : i * (2*i^2 + 1) / 3 ≤ n) (hn : 3*n < 2*B^3) : i < B := by
  by_contra! ge
  have hg := Nat.pow_le_pow_left ge 3
  have hi : 2*i^3 ≤ i*(2*i^2+1) := by nlinarith
  have h3 : 3 ∣ i*(2*i^2+1) := by
    apply Nat.modEq_zero_iff_dvd.mp
    have r : i ≡ i % 3 [MOD 3] := by simp [Nat.ModEq]
    refine (r.mul (((r.pow 2).mul_left 2).add_right 1)).trans ?_
    have hr : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
    rcases hr with e | e | e <;> rw [e] <;> decide
  have he := Nat.div_mul_cancel h3
  omega

private theorem nowrap (B : ℕ) (x : Fin 7 → Fin B) :
    ∑ i, (x i : ℕ) * (2 * (x i : ℕ)^2 + 1) / 3 < 8*B^3 := by
  have all (i : Fin 7) : (x i : ℕ) * (2 * (x i : ℕ)^2 + 1) / 3 ≤ B^3 := by
    have h := Nat.pow_le_pow_left (x i).isLt.le 3
    apply le_trans _ h
    have h' : (x i:ℕ) ≤ (x i:ℕ)^3 := Nat.le_self_pow (by decide) _
    have he : (x i:ℕ) * (2 * (x i:ℕ)^2 + 1) = 2*(x i:ℕ)^3 + x i := by ring
    omega
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => all i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  have hb := Nat.zero_lt_of_lt (x 0).isLt
  have : 0 < B^3 := by positivity
  omega

private theorem total (expansion : H2) (orth : H3)
    (B N n : ℕ) (hN : N = 8*B^3) (hn : n < N) (z : ℂ) (hz : IsPrimitiveRoot z N) :
    (∑ t ∈ Finset.range N, (z^t)^(N-n) * (∑ i : Fin B, (z^t)^((i:ℕ) * (2*(i:ℕ)^2+1) / 3))^7) =
      ((Finset.univ.filter (fun x : Fin 7 → Fin B => ∑ i, (x i : ℕ) * (2 * (x i : ℕ)^2 + 1) / 3 = n)).card : ℂ) * N := by
  have exp (t : ℕ) : (z^t)^(N-n) * (∑ i : Fin B, (z^t)^((i:ℕ) * (2*(i:ℕ)^2+1) / 3))^7 =
      ∑ x : Fin 7 → Fin B, (z^t)^(N-n) * (z^t)^(∑ i, (x i : ℕ) * (2 * (x i : ℕ)^2 + 1) / 3) := by
    rw [expansion B (fun i => (i:ℕ) * (2*(i:ℕ)^2+1) / 3), Finset.mul_sum]
  simp_rw [exp]
  rw [Finset.sum_comm]
  simp_rw [fun x : Fin 7 → Fin B => orth N n _ hn (hN.symm ▸ nowrap B x) z hz]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private theorem split_modes (cancel : H1) (k N n : ℕ) (hN : 0 < N)
    (z : ℂ) (hz : IsPrimitiveRoot z N) :
    (∑ t ∈ Finset.range N, (z^t)^(N-n) * (∑ i : Fin (2^k), (z^t)^((i:ℕ) * (2*(i:ℕ)^2+1) / 3))^7) =
      (∑ t ∈ (Finset.range N).filter (fun t => (z^t)^(2^k) ≠ 1), (z^t)^(N-n) * (∑ i : Fin (2^k), (z^t)^((i:ℕ) * (2*(i:ℕ)^2+1) / 3))^7) +
        ((2^k : ℕ) : ℂ)^7 := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun t => (z^t)^(2^k) ≠ 1)]
  congr 1
  rw [Finset.sum_eq_single_of_mem 0]
  · simp
  · simp [hN]
  · intro t ht ht0
    obtain ⟨ht, he⟩ := Finset.mem_filter.mp ht
    have zne : z^t ≠ 1 := by
      intro eq
      exact (Nat.le_of_dvd (Nat.pos_of_ne_zero ht0)
        ((hz.pow_eq_one_iff_dvd t).mp eq)).not_gt (Finset.mem_range.mp ht)
    rw [cancel k (z^t) (by simpa using he) zne]
    norm_num

private theorem criterion (cancel : H1) (expansion : H2) (orth : H3)
    (k n : ℕ) (hn : 3*n < 2*(2^k)^3) (z : ℂ) (hz : IsPrimitiveRoot z (8*(2^k)^3)) :
    ((∑ t ∈ (Finset.range (8*(2^k)^3)).filter (fun t => (z^t)^(2^k) ≠ 1),
       (z^t)^((8*(2^k)^3)-n) * (∑ i : Fin (2^k), (z^t)^((i:ℕ) * (2*(i:ℕ)^2+1) / 3))^7) ≠ -((2^k : ℕ) : ℂ)^7) ↔
    ∃ x : Fin 7 → ℕ, ∑ i, (x i : ℕ) * (2 * (x i : ℕ)^2 + 1) / 3 = n := by
  let B : ℕ := 2^k
  let N : ℕ := 8*B^3
  let S := Finset.univ.filter (fun x : Fin 7 → Fin B => ∑ i, (x i : ℕ) * (2 * (x i : ℕ)^2 + 1) / 3 = n)
  have hN : n < N := by unfold N B; omega
  have ht := total expansion orth B N n rfl hN z hz
  rw [show (∑ t ∈ Finset.range N, (z^t)^(N-n) * (∑ i : Fin B, (z^t)^((i:ℕ) * (2*(i:ℕ)^2+1) / 3))^7) = _ from
    split_modes cancel k N n (by omega) z hz] at ht
  rw [Ne, eq_neg_iff_add_eq_zero]
  rw [ht]
  change (¬ (S.card : ℂ) * (N:ℂ) = 0) ↔ _
  have hp : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp only [mul_eq_zero, hp, or_false, Nat.cast_eq_zero]
  change (S.card ≠ 0) ↔ _
  rw [← Nat.pos_iff_ne_zero, Finset.card_pos]
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨fun i => x i, (Finset.mem_filter.mp hx).2⟩
  · rintro ⟨x,hx⟩
    have hbound (i : Fin 7) : x i < B := by
      apply clip n _ B _ hn
      rw [← hx]
      exact Finset.single_le_sum (fun j _ => Nat.zero_le ((x j : ℕ) * (2 * (x j : ℕ)^2 + 1) / 3)) (Finset.mem_univ i)
    exact ⟨fun i => ⟨x i, hbound i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩

theorem converse (cancel : H1) (expansion : H2) (orth : H3)
    (full : OMA.R_oeis_a131280_R2.H1) : H4 := by
  intro n hn ho k hk B N z hz
  exact (criterion cancel expansion orth k n hk z hz).mpr (full n hn ho)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a131280_R2.H1 := by
  intro cancel expansion orth tail n hn ho
  let k := 3*n
  have hk : 3*n < 2*(2^k)^3 := by
    have ht : 3*n < 2^k := Nat.lt_two_pow_self
    have := Nat.le_self_pow (by decide : 3 ≠ 0) (2^k)
    omega
  have root := Complex.isPrimitiveRoot_exp (8*(2^k)^3) (by positivity)
  exact (criterion cancel expansion orth k n hk _ root).mp (tail n hn ho k hk _ root)

end OMA.R_oeis_a131280_R2_H1_R1
