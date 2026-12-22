import FormalConjectures.GreensOpenProblems.«14»

/-!
# `W 3 32` lower bound

Certificate: the good partition of {1..1006} for w(2;3,32) of Ahmed, Kullmann and Snevily
(https://arxiv.org/abs/1102.5433, Appendix A), as in the earlier proof of this problem (credited to @Deldor14, adapted
from Dominic Dabish's Apache-2.0 Green14 proofs, https://github.com/DomTheDeveloper/formal-conjectures, revision
013a0f04de0057d2bd1034c7cc4caf10ac8dc2cf), here as a red mask in hexadecimal shifted by one bit.
The argument follows the published proof of the sibling Green14.W_3_23_lower: nonemptiness from
`Combinatorics.exists_mono_homothetic_copy` on an antidiagonal, and the check with big-number bit operations, where `M v`
is the bit mask of colour `v` and `F (M v) d L` the intersection of its shifts by 0, d, ..., (L-1)d.
-/

open Finset

def D (x : ℕ) : Fin 2 := .ofNat 2 (0x4020000042090000080000004040024000008011000400020800200110000400080000006801100101020180080200000010c008000282004000002400100020201480000008000020400130000340080008080000004000802000840441000400029000010104800001000000080004200042002080000010000 >>> x + 1)

def M v := Nat.ofBits fun i : Fin 1007 => 0 < i.1 ∧ D i = v

def F (M d : ℕ) : ℕ → ℕ
  | 0 => M
  | n + 1 => F M d n &&& M >>> (n * d)

def A (N L : ℕ) (c : Set.Icc 1 N → Fin 2) v := ∃ s : Finset (Set.Icc 1 N), {(x : ℕ) | x ∈ s}.IsAPOfLength L ∧ ∀ x ∈ s, c x = v

theorem OMA.solution : type_of% @Green14.W_3_32_lower := by
  show 1007 ≤ sInf _
  refine le_csInf (by_contra fun h => ?_) fun N h => not_lt.1 fun o => ?_
  · choose c q using fun N => not_forall.1 fun q => h ⟨N, q⟩
    obtain ⟨a, p, b, v, g⟩ := Combinatorics.exists_mono_homothetic_copy (antidiagonal 31) fun x => c (x.1 + x.2 + 1) ⟨x.1 + 1, by simp⟩
    let N := 31 * a + b.1 + b.2 + 1
    have k {L} (l : L < 33) : A N L (c N) v := by
      let f n := a * n + b.1 + 1
      have k n (h : n < L) : ∃ w, c N ⟨f n, w⟩ = v := by
        obtain ⟨j, y⟩ := Nat.le.dest (by omega : n ≤ 31)
        exact (by grind : a * n + b.1 + (a * j + b.2) + 1 = N) ▸ ⟨_, g (n, j) (by simpa)⟩
      have j : f.Injective := fun _ => by simp [f, p.ne']
      obtain ⟨s, e, k⟩ : ∃ s : Finset (Set.Icc 1 N), {(x : ℕ) | x ∈ s} = f '' Set.Iio L ∧ ∀ x ∈ s, c N x = v :=
        ⟨.subtype _ ((range L).image f), by ext; simp; grind, by simp; grind⟩
      refine ⟨s, ⟨b.1 + 1, a, e ▸ ⟨(j.encard_image _).trans ?_, ?_⟩⟩, k⟩
      simp [Set.encard]
      ext
      simp [f]
      ring_nf
    apply q N
    fin_cases v
    exacts [.inl (k (by simp)), .inr (k (by simp))]
  have P {l v} (K : ∀ d < 1007, F (M v) (d + 1) (l + 2) = 0) : ¬A N (l + 2) (D ·) v := by
    rintro ⟨s, ⟨a, d, c, e⟩, k⟩
    have t n (h : n < l + 2) : (M v).testBit (a + n * d) := by
      obtain ⟨⟨_, w⟩, p, rfl⟩ : ∃ y ∈ s, y.1 = a + n * d := e.ge ⟨n, mod_cast h, rfl⟩
      simpa [M, Nat.testBit_ofBits, k _ p] using ⟨w.2.trans_lt o, w.1⟩
    have q n (j : n ≤ l + 2) : (F (M v) d n).testBit a := by
      induction' n with n h
      · simpa [F] using t 0
      simpa [F, h (by omega), add_comm] using t n j
    obtain _ | d := d
    · rw [e] at c
      simp [show ∃ x : ℕ, (x : ℕ∞) < l + 2 from ⟨0, by simp⟩] at c
      norm_cast at c
      omega
    have r := t 1
    simp [M, Nat.testBit_ofBits] at r
    simpa [K d (by grind)] using q _ le_rfl
  obtain h | h := h (D ·) <;> exact P (by decide +kernel) h
