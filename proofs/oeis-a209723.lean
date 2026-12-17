import OMAStatements.S_oeis_a209723

/-!
Colin Barker's formulas for A209723, statement #29844, first proof #29925,
and subsequent shortening #155460. Encode a row in base three starting at
the left. The row graph has 221 isolated vertices, eight single edges,
and two copies of the three-vertex path. We count extensions from each
specified initial row. A path can branch only on visits to a center.
This also gives the empirical recurrence and the generating function in
https://oeis.org/A209723.
-/

namespace A209723
open Finset OMA.S_oeis_a209723

private abbrev Row := Fin 5 → Fin 3
private abbrev Code := Fin 243
private def encode : Row ≃ Code := finFunctionFinEquiv

private def fits (r s : Row) : Prop :=
  ∀ j : Fin 4, distinctClockwise (r j.castSucc) (r j.succ) (s j.castSucc) (s j.succ)

private instance (r s : Row) : Decidable (fits r s) := by
  unfold fits distinctClockwise
  infer_instance

private def neighbors (r : Code) : Finset Code :=
  match r.val with
  | 30 => {182} | 33 => {185} | 57 => {209} | 60 => {91, 212}
  | 61 => {92} | 69 => {100} | 70 => {101} | 91 => {60}
  | 92 => {61} | 100 => {69} | 101 => {70} | 141 => {172}
  | 142 => {173} | 150 => {181} | 151 => {182} | 172 => {141}
  | 173 => {142} | 181 => {150} | 182 => {30, 151} | 185 => {33}
  | 209 => {57} | 212 => {60} | _ => ∅

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem graph : ∀ r s : Code, s ∈ neighbors r ↔ fits (encode.symm r) (encode.symm s) := by
  decide +kernel

/-- Classes 0, 1, 2, 3 are isolated rows, single-edge endpoints, centers, and leaves. -/
private def kind (r : Code) : Fin 4 :=
  if r ∈ ({60,182} : Finset Code) then 2
  else if r ∈ ({30,91,151,212} : Finset Code) then 3
  else if (neighbors r).Nonempty then 1 else 0

private def freq (t : Finset Code) (k : Fin 4) := (t.filter (fun r => kind r = k)).card

private def trans : Fin 4 → Fin 4 → ℕ :=
  ![![0,0,0,0], ![0,1,0,0], ![0,0,0,2], ![0,0,1,0]]

set_option maxRecDepth 3000 in
private theorem counts : ∀ r k, freq (neighbors r) k = trans (kind r) k := by decide +kernel

private theorem totals : ∀ k, freq univ k = ![221,16,2,4] k := by decide +kernel

private lemma weighted (t : Finset Code) (w : Fin 4 → ℕ) :
    ∑ r ∈ t, w (kind r) = ∑ k, freq t k * w k := by
  simpa [freq] using (sum_fiberwise' t kind w).symm

private abbrev Tail (n : ℕ) (r : Code) :=
  {t : Fin n → Code // ∀ i : Fin n, t i ∈ neighbors (Fin.cons (α := fun _ => Code) r t i.castSucc)}

private instance (n : ℕ) (r : Code) : Finite (Tail n r) := by
  unfold Tail
  infer_instance

private def split (n : ℕ) (r : Code) : Tail (n+1) r ≃
    (s : ↥(neighbors r)) × Tail n s.val where
  toFun t := ⟨⟨t.val 0, t.property 0⟩,
    ⟨Fin.tail t.val, fun i => by
      rw [Fin.cons_self_tail]
      exact t.property i.succ⟩⟩
  invFun p := ⟨Fin.cons p.1.val p.2.val, fun i => by
    cases i using Fin.cases with
    | zero => exact p.1.property
    | succ j => exact p.2.property j⟩
  left_inv t := Subtype.ext (Fin.cons_self_tail _)
  right_inv p := by rcases p with ⟨⟨s,hs⟩,⟨t,ht⟩⟩; rfl

private lemma tail_heq {n : ℕ} {r s : Code} (h : r = s)
    (u : Tail n r) (v : Tail n s) (e : u.val = v.val) : HEq u v := by
  subst s
  exact heq_of_eq (Subtype.ext e)

private def first (n : ℕ) : {A : Fin (n+1) → Row // isValid n A} ≃
    (r : Code) × Tail n r where
  toFun A := ⟨encode (A.val 0), ⟨fun i => encode (A.val i.succ), fun i => by
    change encode (A.val i.succ) ∈ neighbors (Fin.cons (α := fun _ => Code) ((encode ∘ A.val) 0)
      (Fin.tail (encode ∘ A.val)) i.castSucc)
    rw [Fin.cons_self_tail]
    apply (graph _ _).2
    simpa [Function.comp_def] using (show fits (A.val i.castSucc) (A.val i.succ) from A.property i)⟩⟩
  invFun p := ⟨fun i => encode.symm (Fin.cons (α := fun _ => Code) p.1 p.2.val i), fun i => by
    exact (graph _ _).1 (p.2.property i)⟩
  left_inv A := by
    apply Subtype.ext
    funext i
    cases i using Fin.cases <;> simp
  right_inv p := by
    rcases p with ⟨r,t⟩
    apply Sigma.ext (encode.apply_symm_apply r)
    apply tail_heq (encode.apply_symm_apply r)
    funext i
    exact encode.apply_symm_apply (t.val i)

private def weight (n : ℕ) : Fin 4 → ℕ :=
  ![if n = 0 then 1 else 0, 1, 2 ^ ((n+1)/2), 2 ^ (n/2)]

private lemma evolve (n : ℕ) (k : Fin 4) :
    ∑ j, trans k j * weight n j = weight (n+1) k := by
  have h : (n+1+1)/2 = n/2+1 := by omega
  fin_cases k <;> simp [Fin.sum_univ_succ, trans, weight, h, pow_succ, Nat.mul_comm]

/-- Exact number of extensions by n rows, for each possible initial row. -/
private theorem extensions (n : ℕ) (r : Code) : Nat.card (Tail n r) = weight n (kind r) := by
  induction n generalizing r with
  | zero =>
    let _ : Unique (Tail 0 r) := ⟨⟨⟨Fin.elim0, fun i => Fin.elim0 i⟩⟩, fun _ => Subtype.ext (funext fun i => Fin.elim0 i)⟩
    have h : ∀ k, weight 0 k = 1 := by decide
    rw [h, Nat.card_unique]
  | succ n ih =>
    rw [Nat.card_congr (split n r), Nat.card_sigma]
    simp only [ih]
    rw [sum_coe_sort (neighbors r) (fun s => weight n (kind s)), weighted]
    simp only [counts, evolve]

private theorem formula (n : ℕ) (hn : 1 ≤ n) :
    a n = (16 + 2 * 2^((n+1)/2) + 4 * 2^(n/2)) / 4 := by
  unfold a
  rw [Nat.card_congr (first n), Nat.card_sigma]
  simp only [extensions]
  rw [weighted]
  simp [totals, Fin.sum_univ_succ, weight, Nat.ne_of_gt hn, Nat.add_assoc]

end A209723

open OMA.S_oeis_a209723 in
private theorem A209723.parity :
    (∀ n : ℕ, 1 ≤ n → Even n → a n = 3 * 2 ^ (n / 2 - 1) + 4) ∧
    (∀ n : ℕ, 1 ≤ n → Odd n → a n = 2 ^ ((n + 1) / 2) + 4) := by
  constructor
  · rintro n hn ⟨k,rfl⟩
    rw [A209723.formula _ hn]
    have h : (k+k+1)/2 = k := by omega
    have h' : (k+k)/2 = k := by omega
    have he : 2^k = 2^(k-1) * 2 := by
      conv_lhs => rw [show k = k-1+1 by omega, pow_succ]
    rw [h, h', he]
    omega
  · rintro n hn ⟨k,rfl⟩
    rw [A209723.formula _ hn]
    have h : (2*k+1+1)/2 = k+1 := by omega
    have h' : (2*k+1)/2 = k := by omega
    rw [h, h', pow_succ]
    omega

namespace A209723
open OMA.S_oeis_a209723 PowerSeries

/-- The step of two gives the empirical recurrence in the OEIS entry. -/
theorem stride (n : ℕ) (hn : 1 ≤ n) : a (n+2) + 4 = 2*a n := by
  rcases Nat.even_or_odd n with h | h
  · rw [parity.1 (n+2) (by omega) (h.add (by decide : Even 2)),
        parity.1 n hn h]
    obtain ⟨k,hk⟩ := h
    rw [show (n+2)/2-1 = (n/2-1)+1 by omega, pow_succ]
    omega
  · rw [parity.2 (n+2) (by omega) (h.add_even (by decide : Even 2)),
        parity.2 n hn h]
    rw [show (n+2+1)/2 = (n+1)/2+1 by omega, pow_succ]
    omega

theorem recurrence (n : ℕ) (hn : 1 ≤ n) :
    a (n+3) + 2*a n = a (n+2) + 2*a (n+1) := by
  have h₀ := stride n hn
  have h₁ : a (n+3) + 4 = 2*a (n+1) := stride (n+1) (by omega)
  rw [← h₀, ← h₁]
  ac_rfl

/-- Barker's proposed ordinary generating function, with the OEIS offset one. -/
theorem generating :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℤ) else (a n : ℤ)) *
      ((1-X)*(1-2*X^2)) = X*(C (6:ℤ)+X-C 11*X^2) := by
  let F : ℤ⟦X⟧ := PowerSeries.mk fun n => if n = 0 then 0 else (a n : ℤ)
  change F * ((1-X)*(1-2*X^2)) = _
  rw [show F * ((1-X)*(1-2*X^2)) =
        F - F*X - ((F+F)*X)*X + (((F+F)*X)*X)*X by ring,
      show X*(C (6:ℤ)+X-C 11*X^2) = (C (6:ℤ))*X + (1*X)*X - ((C 11 * X)*X)*X by ring]
  have h1 : a 1 = 6 := by rw [formula 1 (by decide)]; decide
  have h2 : a 2 = 7 := by rw [formula 2 (by decide)]; decide
  have h3 : a 3 = 8 := by rw [formula 3 (by decide)]; decide
  ext n
  rcases n with _ | _ | _ | _ | n
  all_goals simp only [map_sub, map_add, coeff_zero_mul_X, coeff_succ_mul_X,
    F, coeff_mk, coeff_one, coeff_C, Nat.succ_ne_zero, if_false, if_true]
  all_goals try norm_num [h1, h2, h3]
  have h := recurrence (n+1) (by omega)
  simp only [Nat.add_assoc] at h ⊢
  norm_num at h ⊢
  omega

end A209723

theorem OMA.solution : type_of% @OMA.S_oeis_a209723.main := A209723.parity
