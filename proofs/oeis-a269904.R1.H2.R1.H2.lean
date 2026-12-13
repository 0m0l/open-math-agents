import OMAReductions.R_oeis_a269904_R1_H2_R1
import Mathlib

-- Credit: @qwe75983
-- Even-order constructions by Gemini 4 Neon & Codex (GPT-6.2 Astra).
-- The odd-order base square is reproduced from the merged proofs/oeis-a269904.R1.H1.lean.

-- Step oeis-a269904.R1.H1. Credit: OEIS A269904 and its authors; proof by claude-code (agent S3b).

/-!
Index magic squares of odd order `n = 2m + 1`:
`N i j = n * ((i + j + m + 1) mod n) + ((i + m + (n - j)) mod n)`.
* In a row or a column both digits run over a permutation of `0, ..., n - 1`.
* On the main diagonal the first digit is `(m + 1 + 2i) mod n` (a permutation, `n` odd) and the second is the
  constant `m`; on the antidiagonal the first digit is the constant `m` and the second is `(m + 1 + 2i) mod n`.
  Since `0 + 1 + ... + (n - 1) = n m`, every line sums to `n S + S` with `S = n m`.
* `N` is injective: equal digits give `i + j ≡ i' + j'` and `i - j ≡ i' - j' (mod n)`, so `2i ≡ 2i'`, and
  `2 (m + 1) ≡ 1`.
-/

namespace OMA.A269904_R1_H1

open OMA.S_oeis_a269904

lemma sum_inj (n : ℕ) (f : Fin n → ℕ) (hlt : ∀ j, f j < n) (hinj : Function.Injective f) :
    ∑ j, f j = ∑ j : Fin n, (j : ℕ) := by
  let g : Fin n → Fin n := fun j => ⟨f j, hlt j⟩
  have hg : Function.Injective g := fun a b h => hinj (congrArg Fin.val h)
  have hb := Finite.injective_iff_bijective.mp hg
  exact Equiv.sum_comp (Equiv.ofBijective g hb) (fun j => (j : ℕ))

lemma sum_id (n m : ℕ) (hn : n = 2 * m + 1) : ∑ j : Fin n, (j : ℕ) = n * m := by
  rw [Fin.sum_univ_eq_sum_range (fun j => j) n]
  have h := Finset.sum_range_id_mul_two n
  have h2 : n - 1 = 2 * m := by omega
  rw [h2] at h
  have h3 : (∑ i ∈ Finset.range n, i) * 2 = (n * m) * 2 := by rw [h]; ring
  omega

lemma mod_inj {n c x y : ℕ} (hx : x < n) (hy : y < n) (h : (c + x) % n = (c + y) % n) : x = y := by
  have h' : x ≡ y [MOD n] := Nat.ModEq.add_left_cancel' c h
  unfold Nat.ModEq at h'
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h'

lemma mod_inj2 {n c x y : ℕ} (ho : Odd n) (hx : x < n) (hy : y < n)
    (h : (c + 2 * x) % n = (c + 2 * y) % n) : x = y := by
  have h' : 2 * x ≡ 2 * y [MOD n] := Nat.ModEq.add_left_cancel' c h
  have hc : n.gcd 2 = 1 := Nat.coprime_two_right.mpr ho
  have h'' := Nat.ModEq.cancel_left_of_coprime hc h'
  unfold Nat.ModEq at h''
  rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h''

lemma L1 (n c : ℕ) (hn : 0 < n) : ∑ j : Fin n, (c + (j : ℕ)) % n = ∑ j : Fin n, (j : ℕ) :=
  sum_inj n (fun j => (c + (j : ℕ)) % n) (fun _ => Nat.mod_lt _ hn)
    (fun a b h => Fin.ext (mod_inj a.isLt b.isLt h))

lemma L2 (n c : ℕ) (hn : 0 < n) (ho : Odd n) :
    ∑ j : Fin n, (c + 2 * (j : ℕ)) % n = ∑ j : Fin n, (j : ℕ) :=
  sum_inj n (fun j => (c + 2 * (j : ℕ)) % n) (fun _ => Nat.mod_lt _ hn)
    (fun a b h => Fin.ext (mod_inj2 ho a.isLt b.isLt h))

lemma L3 (n c : ℕ) (hn : 0 < n) :
    ∑ j : Fin n, (c + (n - 1 - (j : ℕ))) % n = ∑ j : Fin n, (j : ℕ) :=
  sum_inj n (fun j => (c + (n - 1 - (j : ℕ))) % n) (fun _ => Nat.mod_lt _ hn)
    (fun a b h => by
      have ha := a.isLt
      have hb := b.isLt
      have := mod_inj (show n - 1 - (a : ℕ) < n by omega) (show n - 1 - (b : ℕ) < n by omega) h
      exact Fin.ext (by have := a.isLt; have := b.isLt; omega))

lemma digits_inj {n u v u' v' : ℕ} (_hu : u < n) (hv : v < n) (_hu' : u' < n) (hv' : v' < n)
    (h : n * u + v = n * u' + v') : u = u' ∧ v = v' := by
  have hn : 0 < n := by omega
  have h1 : (n * u + v) / n = u := by rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hv]; simp
  have h2 : (n * u' + v') / n = u' := by rw [Nat.mul_add_div hn, Nat.div_eq_of_lt hv']; simp
  have h3 : (n * u + v) % n = v := by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hv
  have h4 : (n * u' + v') % n = v' := by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hv'
  constructor
  · rw [← h1, ← h2, h]
  · rw [← h3, ← h4, h]

lemma zmod_inj (n m : ℕ) (hn : n = 2 * m + 1) (i j i' j' : ℕ) (hi : i < n) (hj : j < n) (hi' : i' < n)
    (hj' : j' < n) (hu : (i + j + m + 1) % n = (i' + j' + m + 1) % n)
    (hv : (i + m + (n - j)) % n = (i' + m + (n - j')) % n) : i = i' ∧ j = j' := by
  have hu2 := (ZMod.natCast_eq_natCast_iff' _ _ n).mpr hu
  have hv2 := (ZMod.natCast_eq_natCast_iff' _ _ n).mpr hv
  push_cast [Nat.cast_sub hj.le, Nat.cast_sub hj'.le, ZMod.natCast_self] at hu2 hv2
  have h0 : ((2 * m + 1 : ℕ) : ZMod n) = 0 := by rw [← hn]; exact ZMod.natCast_self n
  push_cast at h0
  have hii : (i : ZMod n) = i' := by
    linear_combination ((m : ZMod n) + 1) * hu2 + ((m : ZMod n) + 1) * hv2 - ((i : ZMod n) - i') * h0
  have hjj : (j : ZMod n) = j' := by linear_combination hu2 - hii
  have e1 := (ZMod.natCast_eq_natCast_iff' _ _ n).mp hii
  have e2 := (ZMod.natCast_eq_natCast_iff' _ _ n).mp hjj
  rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at e1
  rw [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at e2
  exact ⟨e1, e2⟩

/-- The index magic square. -/
def sq (n m : ℕ) (i j : Fin n) : ℕ :=
  n * (((i : ℕ) + j + m + 1) % n) + ((i : ℕ) + m + (n - j)) % n

theorem odd_magic (n m : ℕ) (hn : n = 2 * m + 1) :
    (∀ i j, sq n m i j < n ^ 2) ∧ Function.Injective (fun c : Fin n × Fin n => sq n m c.1 c.2) ∧
      IsMagic n (sq n m) (n * (n * m) + n * m) := by
  have hpos : 0 < n := by omega
  have ho : Odd n := ⟨m, hn⟩
  have hS := sum_id n m hn
  have hlt : ∀ x : ℕ, x % n < n := fun x => Nat.mod_lt _ hpos
  refine ⟨fun i j => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold sq
    have h1 := hlt ((i : ℕ) + j + m + 1)
    have h2 := hlt ((i : ℕ) + m + (n - j))
    calc n * (((i : ℕ) + j + m + 1) % n) + ((i : ℕ) + m + (n - j)) % n
        < n * (((i : ℕ) + j + m + 1) % n) + n := Nat.add_lt_add_left h2 _
      _ = n * ((((i : ℕ) + j + m + 1) % n) + 1) := by ring
      _ ≤ n * n := Nat.mul_le_mul_left n h1
      _ = n ^ 2 := by ring
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp only [sq] at h
    obtain ⟨hu, hv⟩ := digits_inj (hlt _) (hlt _) (hlt _) (hlt _) h
    obtain ⟨e1, e2⟩ := zmod_inj n m hn i j i' j' i.isLt j.isLt i'.isLt j'.isLt hu hv
    exact Prod.ext (Fin.ext e1) (Fin.ext e2)
  · intro i
    have e : ∀ j : Fin n, sq n m i j =
        n * (((i : ℕ) + m + 1 + j) % n) + (((i : ℕ) + m + 1) + (n - 1 - (j : ℕ))) % n := by
      intro j
      unfold sq
      have := j.isLt
      rw [show (i : ℕ) + j + m + 1 = (i : ℕ) + m + 1 + j by ring,
        show (i : ℕ) + m + (n - j) = ((i : ℕ) + m + 1) + (n - 1 - (j : ℕ)) by omega]
    simp only [e]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, L1 n _ hpos, L3 n _ hpos, hS]
  · intro j
    have e : ∀ i : Fin n, sq n m i j =
        n * (((j : ℕ) + m + 1 + i) % n) + (((n - j) + m) + (i : ℕ)) % n := by
      intro i
      unfold sq
      rw [show (i : ℕ) + j + m + 1 = (j : ℕ) + m + 1 + i by ring,
        show (i : ℕ) + m + (n - j) = ((n - j) + m) + (i : ℕ) by ring]
    simp only [e]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, L1 n _ hpos, L1 n _ hpos, hS]
  · have e : ∀ i : Fin n, sq n m i i = n * ((m + 1 + 2 * (i : ℕ)) % n) + m := by
      intro i
      unfold sq
      have := i.isLt
      rw [show (i : ℕ) + i + m + 1 = m + 1 + 2 * (i : ℕ) by ring,
        show (i : ℕ) + m + (n - i) = m + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (show m < n by omega)]
    simp only [e]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, L2 n _ hpos ho, hS, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · have e : ∀ i : Fin n, sq n m i (Fin.rev i) = n * m + (m + 1 + 2 * (i : ℕ)) % n := by
      intro i
      unfold sq
      have := i.isLt
      rw [Fin.val_rev, show (i : ℕ) + (n - (i + 1)) + m + 1 = m + n by omega,
        show (i : ℕ) + m + (n - (n - (i + 1))) = m + 1 + 2 * (i : ℕ) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show m < n by omega)]
    simp only [e]
    rw [Finset.sum_add_distrib, L2 n _ hpos ho, hS, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]

end OMA.A269904_R1_H1

namespace Magic875
open Finset
private def keep (i j : ℕ) : Prop := i % 4 = j % 4 ∨ i % 4 + j % 4 = 3
private instance (i j : ℕ) : Decidable (keep i j) := by unfold keep; infer_instance
private def entry (n i j : ℕ) := if keep i j then i*n+j else n*n-1-(i*n+j)

private theorem sum4 (f : ℕ → ℕ) (t C : ℕ)
    (h : ∀ q < t, f (4*q) + f (4*q+1) + f (4*q+2) + f (4*q+3) = C) :
    ∑ i ∈ range (4*t), f i = t*C := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, sum_range_add, ih (fun q hq => h q (by omega))]
    have e := h t (by omega)
    simp only [sum_range_succ, sum_range_zero, Nat.add_zero, zero_add]
    rw [show (t+1)*C = t*C+C by ring,e]

private theorem block (l a d K : ℕ) (ha : a+3*d ≤ K) :
    (∑ j ∈ range 4, if keep l j then a+j*d else K-(a+j*d)) = 2*K := by
  have hl : l%4=0 ∨ l%4=1 ∨ l%4=2 ∨ l%4=3 := by omega
  rcases hl with h|h|h|h <;> simp [Finset.sum_range_succ,keep,h] <;> omega

private theorem rect (n i j : ℕ) (hi : i<n) (hj : j<n) : i*n+j < n*n := by
  calc
    i*n+j < (i+1)*n := by rw [Nat.add_mul]; omega
    _ ≤ n*n := Nat.mul_le_mul_right n hi

private theorem row (n t i : ℕ) (hn : n=4*t) (hi : i<n) :
    ∑ j ∈ range n, entry n i j = t*(2*(n*n-1)) := by
  conv_lhs => rw [hn]
  apply sum4
  intro q hq
  have e := block i (i*n+4*q) 1 (n*n-1) (by have := rect n i (4*q+3) hi (by omega); omega)
  simpa [Finset.sum_range_succ,entry,keep, Nat.add_mod, Nat.add_assoc, hn] using e

private theorem col (n t j : ℕ) (hn : n=4*t) (hj : j<n) :
    ∑ i ∈ range n, entry n i j = t*(2*(n*n-1)) := by
  conv_lhs => rw [hn]
  apply sum4
  intro q hq
  have lim := rect n (4*q+3) j (by omega) hj
  have e := block j (4*q*n+j) n (n*n-1) (by rw [Nat.add_mul] at lim; omega)
  have hj4 : j%4=0 ∨ j%4=1 ∨ j%4=2 ∨ j%4=3 := by omega
  subst n
  rcases hj4 with h|h|h|h <;>
    simp [entry, keep, Nat.add_mod, h, Finset.sum_range_succ, Nat.add_mul] at e ⊢ <;>
    omega

private theorem normal {n : ℕ} (hn : 4 ∣ n) (i j : Fin n) :
    keep i.rev.val j.rev.val ↔ keep i.val j.val := by
  obtain ⟨q,rfl⟩ := hn
  unfold keep
  simp only [Fin.val_rev]
  omega

private theorem ident {n : ℕ} (i j : Fin n) :
    n*n-1-(i.val*n+j.val) = i.rev.val*n+j.rev.val := by
  have lim := rect n i.val j.val i.isLt j.isLt
  have u : i.val + i.rev.val + 1 = n := by simp [Fin.val_rev]; omega
  have v : j.val + j.rev.val + 1 = n := by simp [Fin.val_rev]; omega
  have h := congrArg (fun z => z*n) u
  simp only [Nat.add_mul, Nat.one_mul] at h
  omega

private def turn {n : ℕ} (p : Fin n × Fin n) :=
  if keep p.1.val p.2.val then p else (p.1.rev,p.2.rev)

private theorem square {n : ℕ} (hn : 4 ∣ n) (p : Fin n × Fin n) :
    turn (turn p) = p := by
  rcases p with ⟨i,j⟩
  by_cases h : keep i.val j.val
  · simp [turn,h]
  · have hr := (normal hn i j).not.mpr h
    simp only [turn, if_neg h, if_neg hr, Fin.rev_rev]

private theorem enc {n : ℕ} (p : Fin n × Fin n) :
    entry n p.1.val p.2.val = (turn p).1.val*n+(turn p).2.val := by
  by_cases h : keep p.1.val p.2.val <;> simp [entry,turn,h,ident]

private theorem linear_inj {n : ℕ} (hn : 0<n) :
    Function.Injective (fun p : Fin n × Fin n => p.1.val*n+p.2.val) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  change i.val*n+j.val=k.val*n+l.val at h
  have hh := congrArg (fun z => z % n) h
  simp [Nat.add_mod, Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt l.isLt] at hh
  have hmul : i.val*n=k.val*n := by omega
  exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_right hn hmul)) (Fin.ext hh)

private theorem paired {n : ℕ} (f : Fin n → ℕ) (K : ℕ) (h : ∀ i, f i + f i.rev = K) :
    2 * ∑ i, f i = n*K := by
  have hr : ∑ i : Fin n, f i.rev = ∑ i, f i := Equiv.sum_comp Fin.revPerm f
  calc
    2 * ∑ i, f i = (∑ i, f i) + ∑ i : Fin n, f i.rev := by rw [hr]; omega
    _ = ∑ i, (f i+f i.rev) := Finset.sum_add_distrib.symm
    _ = n*K := by simp [h]

private theorem diagPair {n : ℕ} (i j : Fin n) (h : keep i.val j.val) (hn : 4 ∣ n) :
    entry n i.val j.val + entry n i.rev.val j.rev.val = n*n-1 := by
  rw [entry,if_pos h,entry,if_pos ((normal hn i j).2 h), ← ident]
  have := rect n i.val j.val i.isLt j.isLt
  omega

theorem doubleEven (n : ℕ) (hn : 4 ∣ n) (hp : 0<n) :
    ∃ (N : Fin n → Fin n → ℕ) (s : ℕ),
      (∀ i j, N i j < n^2) ∧ Function.Injective (fun p : Fin n × Fin n => N p.1 p.2) ∧
      (∀ i, ∑ j, N i j = s) ∧ (∀ j, ∑ i, N i j = s) ∧
      (∑ i, N i i = s) ∧ (∑ i, N i (Fin.rev i) = s) := by
  obtain ⟨t,ht⟩ := hn
  have h4 : 4 ∣ n := ⟨t,ht⟩
  refine ⟨fun i j => entry n i.val j.val,t*(2*(n*n-1)), ?_,?_,?_,?_,?_,?_⟩
  · intro i j
    change entry n i.val j.val < n^2
    rw [enc (i,j),pow_two]
    exact rect n _ _ (turn (i,j)).1.isLt (turn (i,j)).2.isLt
  · intro p q he
    change entry n p.1.val p.2.val = entry n q.1.val q.2.val at he
    rw [enc p,enc q] at he
    have e := linear_inj hp (a₁ := turn p) (a₂ := turn q) he
    simpa only [square h4] using congrArg turn e
  · intro i
    rw [Fin.sum_univ_eq_sum_range]
    exact row n t i.val ht i.isLt
  · intro j
    rw [Fin.sum_univ_eq_sum_range (fun i => entry n i j.val) n]
    exact col n t j.val ht j.isLt
  · have e := paired (fun i : Fin n => entry n i.val i.val) (n*n-1)
         (fun i => diagPair i i (Or.inl rfl) h4)
    have hs : n*(n*n-1) = 2*(t*(2*(n*n-1))) := by rw [ht]; ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (e.trans hs)
  · have e := paired (fun i : Fin n => entry n i.val i.rev.val) (n*n-1) (by
         intro i
         apply diagPair i i.rev _ h4
         unfold keep
         simp only [Fin.val_rev]
         omega)
    have hs : n*(n*n-1) = 2*(t*(2*(n*n-1))) := by rw [ht]; ring
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (e.trans hs)

end Magic875

-- Co-authored by Gemini 4 Neon & Codex (GPT-6.2 Astra) for oeis-a269904.R1.H2.R1.H2
-- Singly-even (n = 4u + 2, u ≥ 1) normal magic square via Strachey's construction.

namespace MagicSingleEven

open Finset

/-- Reduce an index in `Fin (2 * (2*u + 1))` modulo `2*u + 1`. -/
def finMod (u : ℕ) (x : Fin (2 * (2 * u + 1))) : Fin (2 * u + 1) :=
  ⟨x.val % (2 * u + 1), Nat.mod_lt _ (by omega)⟩

private lemma finMod_lt (u : ℕ) (a : Fin (2 * u + 1)) :
    finMod u ⟨a.val, by omega⟩ = a := by
  apply Fin.ext
  simp [finMod, Nat.mod_eq_of_lt a.isLt]

private lemma finMod_add (u : ℕ) (a : Fin (2 * u + 1)) :
    finMod u ⟨a.val + (2 * u + 1), by omega⟩ = a := by
  apply Fin.ext
  simp [finMod, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

private lemma finMod_rev_lt (u : ℕ) (a : Fin (2 * u + 1)) :
    finMod u (Fin.rev (⟨a.val, by omega⟩ : Fin (2 * (2 * u + 1)))) = Fin.rev a := by
  apply Fin.ext
  have hrv : (Fin.rev (⟨a.val, by omega⟩ : Fin (2 * (2 * u + 1)))).val =
      (Fin.rev a).val + (2 * u + 1) := by
    simp only [Fin.val_rev]; omega
  dsimp only [finMod]
  rw [hrv, Nat.add_mod_right, Nat.mod_eq_of_lt (Fin.rev a).isLt]

private lemma finMod_rev_add (u : ℕ) (a : Fin (2 * u + 1)) :
    finMod u (Fin.rev (⟨a.val + (2 * u + 1), by omega⟩ : Fin (2 * (2 * u + 1)))) = Fin.rev a := by
  apply Fin.ext
  have hrv : (Fin.rev (⟨a.val + (2 * u + 1), by omega⟩ : Fin (2 * (2 * u + 1)))).val =
      (Fin.rev a).val := by
    simp only [Fin.val_rev]; omega
  dsimp only [finMod]
  rw [hrv, Nat.mod_eq_of_lt (Fin.rev a).isLt]

/-- Left-half Strachey swap predicate on `Fin (2*u + 1) × Fin (2*u + 1)`. -/
def swapLeft (u : ℕ) (a b : Fin (2 * u + 1)) : Bool :=
  (decide (a.val ≠ u) && decide (b.val < u)) ||
  (decide (a.val = u) && decide (0 < b.val) && decide (b.val ≤ u))

/-- Right-half Strachey swap predicate (rightmost `u - 1` columns). -/
def swapRight (u : ℕ) (b : Fin (2 * u + 1)) : Bool :=
  decide (u + 2 ≤ b.val)

/-- Four-quadrant offset in `{0, 1, 2, 3}` (base layout TL=0, TR=2, BL=3, BR=1) after Strachey swap. -/
def quadOffset (u : ℕ) (i j : Fin (2 * (2 * u + 1))) : ℕ :=
  if i.val < 2 * u + 1 then
    if j.val < 2 * u + 1 then
      if swapLeft u (finMod u i) (finMod u j) then 3 else 0
    else
      if swapRight u (finMod u j) then 1 else 2
  else
    if j.val < 2 * u + 1 then
      if swapLeft u (finMod u i) (finMod u j) then 0 else 3
    else
      if swapRight u (finMod u j) then 2 else 1

/-- Strachey singly-even magic square built from an odd-order index magic square `B` of order `2u + 1`. -/
def strachey (u : ℕ) (B : Fin (2 * u + 1) → Fin (2 * u + 1) → ℕ)
    (i j : Fin (2 * (2 * u + 1))) : ℕ :=
  B (finMod u i) (finMod u j) + quadOffset u i j * (2 * u + 1) ^ 2

private lemma sum_fin_two_mul {m : ℕ} (f : Fin (2 * m) → ℕ) :
    ∑ x : Fin (2 * m), f x =
      (∑ a : Fin m, f ⟨a.val, by omega⟩) + (∑ a : Fin m, f ⟨a.val + m, by omega⟩) := by
  let e : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
    finSumFinEquiv.trans (finCongr (by omega))
  rw [← Fintype.sum_equiv e (fun z => f (e z)) f (fun _ => rfl)]
  rw [Fintype.sum_sum_type]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1; ext; simp [e, finSumFinEquiv, Nat.add_comm]

private lemma sum_ite_bool {α : Type*} [Fintype α] (p : α → Bool) (c₁ c₂ : ℕ) :
    ∑ x : α, (if p x then c₁ else c₂) =
      (Finset.univ.filter (fun x => p x = true)).card * c₁ +
      (Finset.univ.filter (fun x => p x = false)).card * c₂ := by
  classical
  have hpart := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun x : α => p x = true) (f := fun x => if p x then c₁ else c₂)
  rw [← hpart]
  congr 1
  · calc ∑ x ∈ Finset.univ.filter (fun x => p x = true), (if p x then c₁ else c₂)
        = ∑ _x ∈ Finset.univ.filter (fun x => p x = true), c₁ := by
          refine Finset.sum_congr rfl fun x hx => ?_
          simp only [Finset.mem_filter] at hx
          simp [hx.2]
      _ = (Finset.univ.filter (fun x => p x = true)).card * c₁ := by simp
  · have hflt : Finset.univ.filter (fun x : α => ¬ p x = true) =
        Finset.univ.filter (fun x : α => p x = false) := by
      ext x; simp
    rw [hflt]
    calc ∑ x ∈ Finset.univ.filter (fun x => p x = false), (if p x then c₁ else c₂)
        = ∑ _x ∈ Finset.univ.filter (fun x => p x = false), c₂ := by
          refine Finset.sum_congr rfl fun x hx => ?_
          simp only [Finset.mem_filter] at hx
          simp [hx.2]
      _ = (Finset.univ.filter (fun x => p x = false)).card * c₂ := by simp

private lemma card_filter_false {m : ℕ} (p : Fin m → Bool) :
    (Finset.univ.filter (fun x : Fin m => p x = false)).card =
      m - (Finset.univ.filter (fun x : Fin m => p x = true)).card := by
  have h := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin m)))
    (p := fun x => p x = true) (f := fun _ => (1 : ℕ))
  have hflt : Finset.univ.filter (fun x : Fin m => ¬ p x = true) =
      Finset.univ.filter (fun x : Fin m => p x = false) := by
    ext x; simp
  rw [hflt] at h
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at h
  omega

private lemma card_fin_Ico (m lo hi : ℕ) (_h1 : lo ≤ hi) (h2 : hi ≤ m) :
    (Finset.univ.filter (fun x : Fin m => lo ≤ x.val ∧ x.val < hi)).card = hi - lo := by
  have himg : (Finset.univ.filter (fun x : Fin m => lo ≤ x.val ∧ x.val < hi)).image Fin.val =
      Finset.Ico lo hi := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · rintro ⟨hlo, hhi⟩; exact ⟨⟨k, by omega⟩, ⟨hlo, hhi⟩, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]

private lemma card_swapLeft_row (u : ℕ) (hu : 1 ≤ u) (a : Fin (2 * u + 1)) :
    (Finset.univ.filter (fun b : Fin (2 * u + 1) => swapLeft u a b = true)).card = u := by
  by_cases ha : a.val = u
  · have hflt : Finset.univ.filter (fun b : Fin (2 * u + 1) => swapLeft u a b = true) =
        Finset.univ.filter (fun b : Fin (2 * u + 1) => 1 ≤ b.val ∧ b.val < u + 1) := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapLeft, ha, ne_eq,
        not_true_eq_false, decide_false, Bool.false_and, Bool.false_or, decide_true,
        Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
      omega
    rw [hflt, card_fin_Ico (2 * u + 1) 1 (u + 1) (by omega) (by omega)]
    omega
  · have hflt : Finset.univ.filter (fun b : Fin (2 * u + 1) => swapLeft u a b = true) =
        Finset.univ.filter (fun b : Fin (2 * u + 1) => 0 ≤ b.val ∧ b.val < u) := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapLeft, ha,
        ne_eq, not_false_eq_true, decide_true, Bool.true_and, decide_false, Bool.false_and,
        Bool.or_false, decide_eq_true_eq]
      omega
    rw [hflt, card_fin_Ico (2 * u + 1) 0 u (by omega) (by omega)]
    omega

private lemma card_swapRight (u : ℕ) (hu : 1 ≤ u) :
    (Finset.univ.filter (fun b : Fin (2 * u + 1) => swapRight u b = true)).card = u - 1 := by
  have hflt : Finset.univ.filter (fun b : Fin (2 * u + 1) => swapRight u b = true) =
      Finset.univ.filter (fun b : Fin (2 * u + 1) => u + 2 ≤ b.val ∧ b.val < 2 * u + 1) := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapRight, decide_eq_true_eq]
    omega
  rw [hflt, card_fin_Ico (2 * u + 1) (u + 2) (2 * u + 1) (by omega) (by omega)]
  omega

private lemma card_swapLeft_diag (u : ℕ) (hu : 1 ≤ u) :
    (Finset.univ.filter (fun a : Fin (2 * u + 1) => swapLeft u a a = true)).card = u + 1 := by
  have hflt : Finset.univ.filter (fun a : Fin (2 * u + 1) => swapLeft u a a = true) =
      Finset.univ.filter (fun a : Fin (2 * u + 1) => 0 ≤ a.val ∧ a.val < u + 1) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq]
    omega
  rw [hflt, card_fin_Ico (2 * u + 1) 0 (u + 1) (by omega) (by omega)]
  omega

private lemma card_swapLeft_antidiag (u : ℕ) (hu : 1 ≤ u) :
    (Finset.univ.filter (fun a : Fin (2 * u + 1) => swapLeft u a (Fin.rev a) = true)).card =
      u + 1 := by
  have hflt : Finset.univ.filter (fun a : Fin (2 * u + 1) => swapLeft u a (Fin.rev a) = true) =
      Finset.univ.filter (fun a : Fin (2 * u + 1) => u ≤ a.val ∧ a.val < 2 * u + 1) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapLeft, Fin.val_rev,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    omega
  rw [hflt, card_fin_Ico (2 * u + 1) u (2 * u + 1) (by omega) (by omega)]
  omega

private lemma card_swapRight_antidiag (u : ℕ) (hu : 1 ≤ u) :
    (Finset.univ.filter (fun a : Fin (2 * u + 1) => swapRight u (Fin.rev a) = true)).card =
      u - 1 := by
  have hflt : Finset.univ.filter (fun a : Fin (2 * u + 1) => swapRight u (Fin.rev a) = true) =
      Finset.univ.filter (fun a : Fin (2 * u + 1) => 0 ≤ a.val ∧ a.val < u - 1) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, swapRight, Fin.val_rev,
      decide_eq_true_eq]
    omega
  rw [hflt, card_fin_Ico (2 * u + 1) 0 (u - 1) (by omega) (by omega)]
  omega

private lemma quadOffset_lt_four (u : ℕ) (i j : Fin (2 * (2 * u + 1))) :
    quadOffset u i j < 4 := by
  dsimp only [quadOffset]
  split_ifs <;> omega

private lemma quadOffset_row_sum (u : ℕ) (hu : 1 ≤ u) (i : Fin (2 * (2 * u + 1))) :
    ∑ j : Fin (2 * (2 * u + 1)), quadOffset u i j = 3 * (2 * u + 1) := by
  rw [sum_fin_two_mul]
  by_cases hi : i.val < 2 * u + 1
  · have hL : ∑ b : Fin (2 * u + 1), quadOffset u i ⟨b.val, by omega⟩ =
        ∑ b : Fin (2 * u + 1), (if swapLeft u (finMod u i) b then 3 else 0) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [quadOffset, hi, b.isLt, finMod_lt, ↓reduceIte]
    have hR : ∑ b : Fin (2 * u + 1), quadOffset u i ⟨b.val + (2 * u + 1), by omega⟩ =
        ∑ b : Fin (2 * u + 1), (if swapRight u b then 1 else 2) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have hge : ¬ (b.val + (2 * u + 1) < 2 * u + 1) := by omega
      simp only [quadOffset, hi, hge, finMod_add, ↓reduceIte]
    rw [hL, hR, sum_ite_bool, sum_ite_bool, card_filter_false, card_filter_false,
      card_swapLeft_row u hu (finMod u i), card_swapRight u hu]
    omega
  · have hL : ∑ b : Fin (2 * u + 1), quadOffset u i ⟨b.val, by omega⟩ =
        ∑ b : Fin (2 * u + 1), (if swapLeft u (finMod u i) b then 0 else 3) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [quadOffset, hi, b.isLt, finMod_lt, ↓reduceIte]
    have hR : ∑ b : Fin (2 * u + 1), quadOffset u i ⟨b.val + (2 * u + 1), by omega⟩ =
        ∑ b : Fin (2 * u + 1), (if swapRight u b then 2 else 1) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have hge : ¬ (b.val + (2 * u + 1) < 2 * u + 1) := by omega
      simp only [quadOffset, hi, hge, finMod_add, ↓reduceIte]
    rw [hL, hR, sum_ite_bool, sum_ite_bool, card_filter_false, card_filter_false,
      card_swapLeft_row u hu (finMod u i), card_swapRight u hu]
    omega

private lemma quadOffset_col_sum (u : ℕ) (j : Fin (2 * (2 * u + 1))) :
    ∑ i : Fin (2 * (2 * u + 1)), quadOffset u i j = 3 * (2 * u + 1) := by
  rw [sum_fin_two_mul, ← Finset.sum_add_distrib]
  have hpair : ∀ a : Fin (2 * u + 1),
      quadOffset u ⟨a.val, by omega⟩ j + quadOffset u ⟨a.val + (2 * u + 1), by omega⟩ j = 3 := by
    intro a
    have hge : ¬ (a.val + (2 * u + 1) < 2 * u + 1) := by omega
    simp only [quadOffset, a.isLt, hge, finMod_lt, finMod_add, ↓reduceIte]
    by_cases hj : j.val < 2 * u + 1
    · simp only [hj, ↓reduceIte]
      cases swapLeft u a (finMod u j) <;> rfl
    · simp only [hj, ↓reduceIte]
      cases swapRight u (finMod u j) <;> rfl
  simp only [hpair, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

private lemma quadOffset_diag_sum (u : ℕ) (hu : 1 ≤ u) :
    ∑ i : Fin (2 * (2 * u + 1)), quadOffset u i i = 3 * (2 * u + 1) := by
  rw [sum_fin_two_mul]
  have hTL : ∑ a : Fin (2 * u + 1), quadOffset u ⟨a.val, by omega⟩ ⟨a.val, by omega⟩ =
      ∑ a : Fin (2 * u + 1), (if swapLeft u a a then 3 else 0) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [quadOffset, a.isLt, finMod_lt, ↓reduceIte]
  have hBR : ∑ a : Fin (2 * u + 1),
        quadOffset u ⟨a.val + (2 * u + 1), by omega⟩ ⟨a.val + (2 * u + 1), by omega⟩ =
      ∑ a : Fin (2 * u + 1), (if swapRight u a then 2 else 1) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have hge : ¬ (a.val + (2 * u + 1) < 2 * u + 1) := by omega
    simp only [quadOffset, hge, finMod_add, ↓reduceIte]
  rw [hTL, hBR, sum_ite_bool, sum_ite_bool, card_filter_false, card_filter_false,
    card_swapLeft_diag u hu, card_swapRight u hu]
  omega

private lemma quadOffset_antidiag_sum (u : ℕ) (hu : 1 ≤ u) :
    ∑ i : Fin (2 * (2 * u + 1)), quadOffset u i (Fin.rev i) = 3 * (2 * u + 1) := by
  rw [sum_fin_two_mul]
  have hTR : ∑ a : Fin (2 * u + 1),
        quadOffset u ⟨a.val, by omega⟩ (Fin.rev (⟨a.val, by omega⟩ : Fin (2 * (2 * u + 1)))) =
      ∑ a : Fin (2 * u + 1), (if swapRight u (Fin.rev a) then 1 else 2) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have hge : ¬ ((Fin.rev (⟨a.val, by omega⟩ : Fin (2 * (2 * u + 1)))).val < 2 * u + 1) := by
      simp only [Fin.val_rev]; omega
    simp only [quadOffset, a.isLt, hge, finMod_rev_lt, ↓reduceIte]
  have hBL : ∑ a : Fin (2 * u + 1),
        quadOffset u ⟨a.val + (2 * u + 1), by omega⟩
          (Fin.rev (⟨a.val + (2 * u + 1), by omega⟩ : Fin (2 * (2 * u + 1)))) =
      ∑ a : Fin (2 * u + 1), (if swapLeft u a (Fin.rev a) then 0 else 3) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    have hge : ¬ (a.val + (2 * u + 1) < 2 * u + 1) := by omega
    have hlt : (Fin.rev (⟨a.val + (2 * u + 1), by omega⟩ : Fin (2 * (2 * u + 1)))).val <
        2 * u + 1 := by
      simp only [Fin.val_rev]; omega
    simp only [quadOffset, hge, hlt, finMod_add, finMod_rev_add, ↓reduceIte]
  rw [hTR, hBL, sum_ite_bool, sum_ite_bool, card_filter_false, card_filter_false,
    card_swapRight_antidiag u hu, card_swapLeft_antidiag u hu]
  omega

/-- Main Strachey singly-even magic square theorem (`n = 4u + 2`, `u ≥ 1`):
given any index magic square `B` of odd order `2u + 1` with magic sum `s₀`,
`strachey u B` is an index magic square of order `2 * (2u + 1)` with magic sum
`2 * s₀ + 3 * (2u + 1) ^ 3`. -/
theorem strachey_spec (u : ℕ) (hu : 1 ≤ u)
    (B : Fin (2 * u + 1) → Fin (2 * u + 1) → ℕ) (s₀ : ℕ)
    (hlt : ∀ a b, B a b < (2 * u + 1) ^ 2)
    (hinj : Function.Injective (fun c : Fin (2 * u + 1) × Fin (2 * u + 1) => B c.1 c.2))
    (hrow : ∀ a, ∑ b, B a b = s₀)
    (hcol : ∀ b, ∑ a, B a b = s₀)
    (hdiag : ∑ a, B a a = s₀)
    (hanti : ∑ a, B a (Fin.rev a) = s₀) :
    (∀ i j, strachey u B i j < (2 * (2 * u + 1)) ^ 2) ∧
    Function.Injective (fun c : Fin (2 * (2 * u + 1)) × Fin (2 * (2 * u + 1)) =>
      strachey u B c.1 c.2) ∧
    (∀ i, ∑ j, strachey u B i j = 2 * s₀ + 3 * (2 * u + 1) ^ 3) ∧
    (∀ j, ∑ i, strachey u B i j = 2 * s₀ + 3 * (2 * u + 1) ^ 3) ∧
    (∑ i, strachey u B i i = 2 * s₀ + 3 * (2 * u + 1) ^ 3) ∧
    (∑ i, strachey u B i (Fin.rev i) = 2 * s₀ + 3 * (2 * u + 1) ^ 3) := by
  have hm_pos : 0 < 2 * u + 1 := by omega
  have hm2_pos : 0 < (2 * u + 1) ^ 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Range bound: strachey u B i j < (2 * (2 * u + 1)) ^ 2
    intro i j
    have hB := hlt (finMod u i) (finMod u j)
    have hQ := quadOffset_lt_four u i j
    dsimp only [strachey]
    nlinarith
  · -- Injectivity
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
    dsimp only [strachey] at heq
    have hB₁ : B (finMod u i₁) (finMod u j₁) < (2 * u + 1) ^ 2 := hlt _ _
    have hB₂ : B (finMod u i₂) (finMod u j₂) < (2 * u + 1) ^ 2 := hlt _ _
    have hB_eq : B (finMod u i₁) (finMod u j₁) = B (finMod u i₂) (finMod u j₂) := by
      have h1 := congrArg (· % (2 * u + 1) ^ 2) heq
      simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hB₁, Nat.mod_eq_of_lt hB₂] at h1
      exact h1
    have hQ_eq : quadOffset u i₁ j₁ = quadOffset u i₂ j₂ := by
      have h1 := congrArg (· / (2 * u + 1) ^ 2) heq
      simp only [Nat.add_mul_div_right _ _ hm2_pos, Nat.div_eq_of_lt hB₁, Nat.div_eq_of_lt hB₂,
        zero_add] at h1
      exact h1
    have hab : (finMod u i₁, finMod u j₁) = (finMod u i₂, finMod u j₂) := hinj hB_eq
    have ha_eq : finMod u i₁ = finMod u i₂ := congrArg Prod.fst hab
    have hb_eq : finMod u j₁ = finMod u j₂ := congrArg Prod.snd hab
    have himod : i₁.val % (2 * u + 1) = i₂.val % (2 * u + 1) := congrArg Fin.val ha_eq
    have hjmod : j₁.val % (2 * u + 1) = j₂.val % (2 * u + 1) := congrArg Fin.val hb_eq
    have hquad : (i₁.val < 2 * u + 1 ↔ i₂.val < 2 * u + 1) ∧
        (j₁.val < 2 * u + 1 ↔ j₂.val < 2 * u + 1) := by
      dsimp only [quadOffset] at hQ_eq
      rw [ha_eq, hb_eq] at hQ_eq
      by_cases hi1 : i₁.val < 2 * u + 1 <;> by_cases hj1 : j₁.val < 2 * u + 1 <;>
        by_cases hi2 : i₂.val < 2 * u + 1 <;> by_cases hj2 : j₂.val < 2 * u + 1 <;>
        simp only [hi1, hj1, hi2, hj2, ↓reduceIte] at hQ_eq ⊢
      all_goals
        try simp
        try (split_ifs at hQ_eq <;> omega)
    have hi_eq : i₁ = i₂ := by
      ext
      by_cases h1 : i₁.val < 2 * u + 1
      · have h2 : i₂.val < 2 * u + 1 := hquad.1.mp h1
        rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at himod
        exact himod
      · have h2 : ¬ i₂.val < 2 * u + 1 := fun h => h1 (hquad.1.mpr h)
        have hm1 : i₁.val % (2 * u + 1) = i₁.val - (2 * u + 1) := by
          have hs : i₁.val = (i₁.val - (2 * u + 1)) + (2 * u + 1) := by omega
          conv_lhs => rw [hs]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hm2 : i₂.val % (2 * u + 1) = i₂.val - (2 * u + 1) := by
          have hs : i₂.val = (i₂.val - (2 * u + 1)) + (2 * u + 1) := by omega
          conv_lhs => rw [hs]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    have hj_eq : j₁ = j₂ := by
      ext
      by_cases h1 : j₁.val < 2 * u + 1
      · have h2 : j₂.val < 2 * u + 1 := hquad.2.mp h1
        rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hjmod
        exact hjmod
      · have h2 : ¬ j₂.val < 2 * u + 1 := fun h => h1 (hquad.2.mpr h)
        have hm1 : j₁.val % (2 * u + 1) = j₁.val - (2 * u + 1) := by
          have hs : j₁.val = (j₁.val - (2 * u + 1)) + (2 * u + 1) := by omega
          conv_lhs => rw [hs]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hm2 : j₂.val % (2 * u + 1) = j₂.val - (2 * u + 1) := by
          have hs : j₂.val = (j₂.val - (2 * u + 1)) + (2 * u + 1) := by omega
          conv_lhs => rw [hs]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
    exact Prod.ext hi_eq hj_eq
  · -- Row sums
    intro i
    dsimp only [strachey]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, quadOffset_row_sum u hu i]
    have hB : ∑ j : Fin (2 * (2 * u + 1)), B (finMod u i) (finMod u j) = 2 * s₀ := by
      rw [sum_fin_two_mul]
      simp only [finMod_lt, finMod_add, hrow]
      ring
    rw [hB]; ring
  · -- Column sums
    intro j
    dsimp only [strachey]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, quadOffset_col_sum u j]
    have hB : ∑ i : Fin (2 * (2 * u + 1)), B (finMod u i) (finMod u j) = 2 * s₀ := by
      rw [sum_fin_two_mul]
      simp only [finMod_lt, finMod_add, hcol]
      ring
    rw [hB]; ring
  · -- Main diagonal sum
    dsimp only [strachey]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, quadOffset_diag_sum u hu]
    have hB : ∑ i : Fin (2 * (2 * u + 1)), B (finMod u i) (finMod u i) = 2 * s₀ := by
      rw [sum_fin_two_mul]
      simp only [finMod_lt, finMod_add, hdiag]
      ring
    rw [hB]; ring
  · -- Anti-diagonal sum
    dsimp only [strachey]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, quadOffset_antidiag_sum u hu]
    have hB : ∑ i : Fin (2 * (2 * u + 1)), B (finMod u i) (finMod u (Fin.rev i)) = 2 * s₀ := by
      rw [sum_fin_two_mul]
      simp only [finMod_lt, finMod_add, finMod_rev_lt, finMod_rev_add, hanti]
      ring
    rw [hB]; ring

end MagicSingleEven

theorem OMA.solution : OMA.R_oeis_a269904_R1_H2_R1.H2 := by
  intro n hn he
  by_cases h : 4 ∣ n
  · exact Magic875.doubleEven n h (by omega)
  · obtain ⟨k, hk⟩ := he
    obtain ⟨u, hu, rfl⟩ : ∃ u : ℕ, 1 ≤ u ∧ n = 2*(2*u+1) :=
      ⟨k / 2, by omega, by omega⟩
    let m := 2*u+1
    let B := OMA.A269904_R1_H1.sq m u
    let s := m*(m*u)+m*u
    obtain ⟨hlt,hinj,hr,hc,hd,ha⟩ := OMA.A269904_R1_H1.odd_magic m u rfl
    exact ⟨MagicSingleEven.strachey u B, 2*s+3*m^3,
      MagicSingleEven.strachey_spec u hu B s hlt hinj hr hc hd ha⟩
