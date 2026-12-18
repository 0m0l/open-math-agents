import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4
import Mathlib

/-!
# Detecting noisy scalar products with a modular collision

A pair of distinct masks with equal sums gives a signed relation on the
public coefficients. Apply the same relation to a second vector. For a
secret multiple with bounded errors its distance from zero is at most
one eighth of the modulus. For independent uniform entries, translation by
half the modulus at a differing bit makes the two acceptance events
disjoint. Thus even a finder which usually fails yields a distinguishing
advantage of at least half its success probability.

The two remaining tasks are decision hardness for this particular noisy
distribution and compilation of a deterministic test around a finder.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2

open Turing Finset
open scoped BigOperators

private def dot {d : ℕ} (u : List Bool) (b : Fin (2*d) → ZMod (2^d)) : ZMod (2^d) :=
  ∑ i : Fin (2*d), ((u[i.val]?.getD false).toNat : ZMod (2^d)) * b i

private def close {d : ℕ} (u v : List Bool) (b : Fin (2*d) → ZMod (2^d)) : Prop :=
  ∃ p q : ℕ, 8*p ≤ 2^d ∧ 8*q ≤ 2^d ∧ dot u b + (p : ZMod (2^d)) = dot v b + q

private lemma incompatible {m : ℕ} (hm : 0 < m) (he : m % 2 = 0)
    {x y : ZMod m} {p q r s : ℕ}
    (hp : 8*p ≤ m) (hq : 8*q ≤ m) (hr : 8*r ≤ m) (hs : 8*s ≤ m)
    (h : x + p = y + q) (h' : x + ((m/2 : ℕ) : ZMod m) + r = y + s) : False := by
  have eq : ((m/2 + r + q : ℕ) : ZMod m) = ((s + p : ℕ) : ZMod m) := by
    push_cast
    linear_combination h' - h
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).mp eq
  unfold Nat.ModEq at hmod
  rw [Nat.mod_eq_of_lt (by omega : m/2+r+q < m), Nat.mod_eq_of_lt (by omega : s+p < m)] at hmod
  omega

private lemma shift {d : ℕ} (u : List Bool) (b : Fin (2*d) → ZMod (2^d))
    (i : Fin (2*d)) (t : ZMod (2^d)) :
    dot u (b + fun j => if j = i then t else 0) =
      dot u b + ((u[i.val]?.getD false).toNat : ZMod (2^d)) * t := by
  simp [dot, mul_add, sum_add_distrib, mul_ite]

open scoped Classical in
private lemma uniform_bound {d : ℕ} {u v : List Bool}
    (hu : u.length = 2*d) (hv : v.length = 2*d) (hne : u ≠ v)
    (vote : (Fin (2*d) → ZMod (2^d)) → ℚ)
    (spec : ∀ b, vote b = if close u v b then 1 else 0) :
    (𝔼 b, vote b) + (𝔼 b, vote b) ≤ 1 := by
  classical
  have diff : ∃ i : Fin (2*d), u[i.val]?.getD false ≠ v[i.val]?.getD false := by
    by_contra! same
    apply hne
    apply List.ext_getElem (hu.trans hv.symm)
    intro i hi hj
    simpa only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some]
      using same ⟨i, by omega⟩
  obtain ⟨i, hi⟩ := diff
  have hd : 0 < d := by have := i.isLt; omega
  have he : 2^d % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 hd.ne')
  let t : ZMod (2^d) := ((2^d / 2 : ℕ) : ZMod (2^d))
  let τ := Equiv.addRight (fun j : Fin (2*d) => if j = i then t else 0)
  have disj (b : Fin (2*d) → ZMod (2^d)) (h : close u v b) (h' : close u v (τ b)) : False := by
    obtain ⟨p,q,hp,hq,h⟩ := h
    obtain ⟨r,s,hr,hs,h'⟩ := h'
    change dot u (b + fun j => if j = i then t else 0) + (r : ZMod (2^d)) =
      dot v (b + fun j => if j = i then t else 0) + (s : ZMod (2^d)) at h'
    rw [shift, shift] at h'
    cases ha : u[i.val]?.getD false <;> cases hb : v[i.val]?.getD false <;>
      simp [ha, hb] at hi h'
    · exact incompatible (by positivity) he hq hp hs hr h.symm h'.symm
    · exact incompatible (by positivity) he hp hq hr hs h h'
  have eq := Fintype.expect_equiv τ (fun b => vote (τ b)) vote (fun _ => rfl)
  calc
    _ = 𝔼 b, (vote b + vote (τ b)) := by rw [expect_add_distrib, eq]
    _ ≤ 𝔼 _b : (Fin (2*d) → ZMod (2^d)), (1 : ℚ) := by
      apply expect_le_expect
      intro b _
      rw [spec, spec]
      by_cases hb : close u v b
      · rw [if_pos hb, if_neg (disj b hb), add_zero]
      · simp [hb]; split <;> norm_num
    _ = 1 := Fintype.expect_const _

private def score (d : ℕ) (a u : List Bool) : ℕ :=
  ∑ i ∈ range (2*d), (u[i]?.getD false).toNat *
    ∑ j ∈ range d, (a[i*d+j]?.getD false).toNat * 2^j

private def noisy {d : ℕ} (a : List Bool) (s : ZMod (2^d))
    (e : Fin (2*d) → Fin (2^d / (16*d) + 1)) (i : Fin (2*d)) : ZMod (2^d) :=
  s * ((∑ j ∈ range d, (a[i.val*d+j]?.getD false).toNat * 2^j : ℕ) : ZMod (2^d)) +
    (e i).val

private lemma split_noise {d : ℕ} (a u : List Bool) (s : ZMod (2^d))
    (e : Fin (2*d) → Fin (2^d / (16*d) + 1)) :
    ∃ p : ℕ, 8*p ≤ 2^d ∧ dot u (noisy a s e) = s * (score d a u : ZMod (2^d)) + p := by
  refine ⟨∑ i : Fin (2*d), (u[i.val]?.getD false).toNat * (e i).val, ?_, ?_⟩
  · have h : ∑ i : Fin (2*d), (u[i.val]?.getD false).toNat * (e i).val ≤
        ∑ _i : Fin (2*d), 2^d / (16*d) := by
      apply sum_le_sum
      intro i _
      have h := (e i).isLt
      cases u[i.val]?.getD false <;> simp
      omega
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h
    exact (Nat.mul_le_mul_left 8 h).trans (by
      rw [show 8 * (2*d * (2^d / (16*d))) = 2^d / (16*d) * (16*d) by ring]
      exact Nat.div_mul_le_self _ _)
  · unfold dot noisy score
    rw [← Fin.sum_univ_eq_sum_range (fun i => (u[i]?.getD false).toNat *
      ∑ j ∈ range d, (a[i*d+j]?.getD false).toNat * 2^j) (2*d)]
    rw [Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [Nat.cast_mul, Nat.cast_mul]
    ring

private lemma accepts {d : ℕ} {a u v : List Bool}
    (h : score d a u % 2^d = score d a v % 2^d) (s : ZMod (2^d))
    (e : Fin (2*d) → Fin (2^d / (16*d) + 1)) : close u v (noisy a s e) := by
  obtain ⟨p,hp,hu⟩ := split_noise a u s e
  obtain ⟨q,hq,hv⟩ := split_noise a v s e
  refine ⟨q,p,hq,hp,?_⟩
  rw [hu, hv, (ZMod.natCast_eq_natCast_iff _ _ _).mpr h]
  ring

private lemma advantage (n : ℕ) (a w : List Bool)
    (vote : (Fin (2*(n.sqrt/2)) → ZMod (2^(n.sqrt/2))) → ℚ) :
    let d := n.sqrt / 2
    let u := w.take (2*d)
    let v := (w.drop n).take (2*d)
    let hit := w.length = 2*n ∧ u ≠ v ∧ score d a u % 2^d = score d a v % 2^d
    ∀ [Decidable hit], (∀ b, vote b = 1 ↔ hit ∧ close u v b) →
      (∀ b, vote b = 1 ∨ vote b = 0) →
      (if hit then (1 : ℚ) else 0) ≤
        2 * ((𝔼 s, 𝔼 e, vote (noisy a s e)) - (𝔼 b, vote b)) := by
  classical
  intro d u v hit _ spec binary
  by_cases h : hit
  · obtain ⟨hw,hne,he⟩ := (show w.length = 2*n ∧ u ≠ v ∧
        score d a u % 2^d = score d a v % 2^d from h)
    have hwid : 2*d ≤ n := OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4.width_le n
    have hu : u.length = 2*d := by rw [show u = w.take (2*d) from rfl, List.length_take]; omega
    have hv : v.length = 2*d := by
      rw [show v = (w.drop n).take (2*d) from rfl, List.length_take, List.length_drop]
      omega
    have bound := uniform_bound hu hv hne vote (by
      intro b
      split
      · exact (spec b).mpr ⟨h, by assumption⟩
      · exact (binary b).resolve_left (fun hb => by exact ‹¬ close u v b› ((spec b).mp hb).2))
    have allOne (s : ZMod (2^d)) (e : Fin (2*d) → Fin (2^d / (16*d) + 1)) :
        vote (noisy a s e) = 1 := (spec _).mpr ⟨h, accepts he s e⟩
    rw [if_pos h]
    simp only [allOne, Fintype.expect_const]
    linarith
  · have allZero (b) : vote b = 0 :=
      (binary b).resolve_left (fun hb => h ((spec b).mp hb).1)
    simp only [if_neg h, allZero, Fintype.expect_const]
    norm_num

private lemma normalize {n m k : ℕ} (hn : 2 ≤ n)
    (hit : (Fin n → Bool) × (Fin m → Bool) → Prop) [DecidablePred hit]
    (gap : (Fin n → Bool) × (Fin m → Bool) → ℚ)
    (bound : (𝔼 z, gap z) < 1 / (n : ℚ)^(k+1))
    (each : ∀ z, (if hit z then (1 : ℚ) else 0) ≤ 2 * gap z) :
    ((univ.filter hit).card : ℚ) / 2^(n+m) < 1 / (n : ℚ)^k := by
  have h : (𝔼 z, if hit z then (1 : ℚ) else 0) ≤ 2 * (𝔼 z, gap z) := by
    rw [mul_expect]
    exact expect_le_expect (fun z _ => each z)
  rw [Fintype.expect_eq_sum_div_card, sum_boole, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, ← pow_add] at h
  have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℚ) < n := by linarith
  refine lt_of_le_of_lt h ((mul_lt_mul_of_pos_left bound (by norm_num : (0 : ℚ) < 2)).trans_le ?_)
  rw [pow_succ]
  field_simp
  exact hnq

/-- No efficient test has a nonnegligible advantage for secret multiples
with independent small errors over independent uniform entries.
The public input includes the original independent padding.
The test sees both the public input and a separate random tape. -/
def H1 : Prop :=
  let enc := fun p : ℕ × List Bool × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++
      p.2.2.1.map some ++ [none] ++ p.2.2.2.map some
  ∀ (test : ℕ × List Bool × List Bool × List Bool → Bool) (coins : Polynomial ℕ),
    Nonempty (TM2ComputableInPolyTime enc (fun b => [b]) test) →
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      let d := n.sqrt / 2
      let pack := fun b : Fin (2*d) → ZMod (2^d) =>
        (List.ofFn fun i => List.ofFn fun j : Fin d => (b i).val.testBit j.val).flatten
      (𝔼 z : ((Fin n → Bool) × (Fin (coins.eval n) → Bool)),
        let x := List.ofFn z.1
        let a := x.drop (2*d)
        let wt := fun i : Fin (2*d) =>
          ∑ j ∈ range d, (a[i.val*d+j]?.getD false).toNat * 2^j
        let vote := fun b => if test (n, x, List.ofFn z.2, pack b) then (1 : ℚ) else 0
        (𝔼 s : ZMod (2^d), 𝔼 e : (Fin (2*d) → Fin (2^d / (16*d) + 1)),
          vote (fun i => s * (wt i : ZMod (2^d)) + (e i).val)) -
        (𝔼 b : (Fin (2*d) → ZMod (2^d)), vote b)) < 1 / (n : ℚ)^k

/-- Compile the finder followed by the two modular checks. The bounded
offset condition is just a test of membership in a cyclic interval. -/
def H2 : Prop :=
  let input := fun p : ℕ × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++ p.2.2.map some
  let enc := fun p : ℕ × List Bool × List Bool × List Bool =>
    List.replicate p.1 (some true) ++ [none] ++ p.2.1.map some ++ [none] ++
      p.2.2.1.map some ++ [none] ++ p.2.2.2.map some
  ∀ f : ℕ × List Bool × List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime input id f) →
    ∃ test : ℕ × List Bool × List Bool × List Bool → Bool,
      Nonempty (TM2ComputableInPolyTime enc (fun b => [b]) test) ∧
      ∀ (n : ℕ) (x r : List Bool), x.length = n →
        let d := n.sqrt / 2
        let a := x.drop (2*d)
        let w := f (n,x,r)
        let u := w.take (2*d)
        let v := (w.drop n).take (2*d)
        let score := fun mask : List Bool =>
          ∑ i ∈ range (2*d), (mask[i]?.getD false).toNat *
            ∑ j ∈ range d, (a[i*d+j]?.getD false).toNat * 2^j
        ∀ b : Fin (2*d) → ZMod (2^d),
          let bits := (List.ofFn fun i => List.ofFn fun j : Fin d =>
            (b i).val.testBit j.val).flatten
          let dot := fun mask : List Bool =>
            ∑ i : Fin (2*d), ((mask[i.val]?.getD false).toNat : ZMod (2^d)) * b i
          test (n,x,r,bits) = true ↔
            (w.length = 2*n ∧ u ≠ v ∧ score u % 2^d = score v % 2^d) ∧
              ∃ p q : ℕ, 8*p ≤ 2^d ∧ 8*q ≤ 2^d ∧ dot u + (p : ZMod (2^d)) = dot v + q

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4.H2 := by
  intro hard compile f coins hf k
  obtain ⟨test, ht, spec⟩ := compile f hf
  obtain ⟨N, bound⟩ := hard test coins ht (k+1)
  refine ⟨max 2 N, fun n hn => ?_⟩
  apply normalize (by omega : 2 ≤ n) _ _ (bound n (by omega))
  intro z
  let d := n.sqrt / 2
  let x := List.ofFn z.1
  let r := List.ofFn z.2
  let pack := fun b : Fin (2*d) → ZMod (2^d) =>
    (List.ofFn fun i => List.ofFn fun j : Fin d => (b i).val.testBit j.val).flatten
  let vote := fun b => if test (n,x,r,pack b) then (1 : ℚ) else 0
  apply advantage n (x.drop (2*d)) (f (n,x,r)) vote
  · intro b
    have h : vote b = 1 ↔ test (n,x,r,pack b) = true := by simp [vote]
    exact h.trans (spec n x r List.length_ofFn b)
  · intro b
    unfold vote
    split <;> simp

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R2
