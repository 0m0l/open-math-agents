import OMAReductions.R_ComplexityTheory_P_ne_NP_R3
import Mathlib

/-!
# A binary seed tree for the gap circuit-size lower bound

A seed consists of one distinguished bit and a square-length tail. A doubling
map produces two child seeds. Iterating to depth n and reading the distinguished
bits gives a table of length 2^n. A query follows just one path.

The security assumption concerns a single call to the doubling map. The two
compilation tasks distinguish the cost of following a path from that of
expanding two entire subtrees. The latter cost is charged to the security
budget. The final input is the counting bound for the larger promise cutoff.

The hybrid below pays exactly one error per internal vertex. The context outside
a subtree is fixed before applying the one-call guarantee, even when the other
half of the table has already been replaced by uniform bits.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R3_H3_R2

open Finset
open scoped BigOperators

private lemma uniform_split (a b : ℕ) (f : List Bool → ℝ) :
    (𝔼 w : Fin (a+b) → Bool, f (List.ofFn w)) =
      𝔼 x : Fin a → Bool, 𝔼 y : Fin b → Bool, f (List.ofFn x ++ List.ofFn y) := by
  let e := (Equiv.arrowCongr (finSumFinEquiv (m := a) (n := b)).symm
    (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  rw [Fintype.expect_equiv e _ (fun p => f (List.ofFn p.1 ++ List.ofFn p.2))
    (by intro w; rw [List.ofFn_add]; rfl)]
  simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul, ← Finset.sum_div]
  ring

private lemma first_bit (k : ℕ) (f : List Bool → ℝ) :
    (𝔼 s : Bool × (Fin k → Bool), f [s.1]) =
      𝔼 w : Fin 1 → Bool, f (List.ofFn w) := by
  let e := Fin.consEquiv (n := 0) (fun _ => Bool)
  rw [← Fintype.expect_equiv e (fun p => f [p.1]) _
    (by intro p; simp [List.ofFn_succ, e])]
  simp only [Fintype.expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod,
    Nat.cast_mul, Finset.sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have hk : (Fintype.card (Fin k → Bool) : ℝ) ≠ 0 := by positivity
  have h0 : (Fintype.card (Fin 0 → Bool) : ℝ) ≠ 0 := by positivity
  field_simp

private lemma average_bound {α : Type} [Fintype α] [Nonempty α] (f g : α → ℝ) (d : ℝ)
    (h : ∀ x, f x ≤ g x + d) :
    (𝔼 x, f x) ≤ (𝔼 x, g x) + d := by
  have h' : (𝔼 x, f x) ≤ 𝔼 x, (g x + d) := expect_le_expect fun x _ => h x
  rwa [expect_add_distrib, expect_const univ_nonempty] at h'

private lemma hybrid {S : Type} [Fintype S] [Nonempty S]
    (G : S → S × S) (T : ℕ → S → List Bool) (f : List Bool → ℝ)
    (N : ℕ) (δ : ℝ)
    (hlen : ∀ d s, (T d s).length = 2^d)
    (hbase : ∀ g : List Bool → ℝ, (𝔼 s, g (T 0 s)) =
      𝔼 w : Fin 1 → Bool, g (List.ofFn w))
    (hstep : ∀ d s, T (d+1) s = T d (G s).1 ++ T d (G s).2)
    (hone : ∀ d (l r : List Bool), l.length + 2^(d+1) + r.length = N →
      (𝔼 s, f (l ++ (T d (G s).1 ++ T d (G s).2) ++ r)) ≤
        (𝔼 x, 𝔼 y, f (l ++ (T d x ++ T d y) ++ r)) + δ)
    (d : ℕ) (l r : List Bool) (size : l.length + 2^d + r.length = N) :
    (𝔼 s, f (l ++ T d s ++ r)) ≤
      (𝔼 w : Fin (2^d) → Bool, f (l ++ List.ofFn w ++ r)) + ((2:ℝ)^d - 1)*δ := by
  induction d generalizing l r with
  | zero =>
    simpa using (hbase (fun w => f (l ++ w ++ r))).le
  | succ d ih =>
    have root := hone d l r size
    rw [pow_succ, mul_two] at size
    have right (x : S) := ih (l ++ T d x) r (by rw [List.length_append, hlen]; omega)
    have left (y : Fin (2^d) → Bool) := ih l (List.ofFn y ++ r)
      (by rw [List.length_append, List.length_ofFn]; omega)
    have hr := average_bound _ _ _ right
    have hl := average_bound _ _ _ left
    have hs := uniform_split (2^d) (2^d) (fun w => f (l ++ w ++ r))
    have castSize (a b : ℕ) (e : a = b) :
        (𝔼 w : Fin a → Bool, f (l ++ List.ofFn w ++ r)) =
          (𝔼 w : Fin b → Bool, f (l ++ List.ofFn w ++ r)) := by subst b; rfl
    rw [castSize _ (2^d+2^d) (by rw [pow_succ, mul_two])]
    simp only [hstep, List.append_assoc] at root hr hl hs ⊢
    rw [hs, expect_comm]
    conv at hr => rhs; lhs; rw [expect_comm]
    rw [pow_succ]
    linarith only [root, hr, hl]

/-- A doubling map with cheap individual output bits and exponentially small
one-sided distinguishing advantage against larger circuits. -/
def H1 : Prop :=
  let C := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let ok := fun (n : ℕ) (c : C) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      c.1[i].2.1 < n+i ∧ c.1[i].2.2 < n+i
  let run := fun (c : C) (x : List Bool) =>
    (c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x)[c.2]?.getD false
  ∃ n₀ : ℕ, ∀ n ≥ n₀,
    let S := Bool × (Fin (n^2) → Bool)
    let enc := fun s : S => s.1 :: List.ofFn s.2
    let pair := fun p : S × S => enc p.1 ++ enc p.2
    ∃ G : S → S × S,
      (∀ i : Fin (2*(n^2+1)), ∃ c : C, ok (n^2+1) c ∧ c.1.length ≤ n^8 ∧
        ∀ s, run c (enc s) = (pair (G s))[i.val]?.getD false) ∧
      ∀ c : C, ok (2*(n^2+1)) c → c.1.length ≤ 2^(3*n) →
        (𝔼 s, ((run c (pair (G s))).toNat : ℝ)) ≤
          (𝔼 x, 𝔼 y, ((run c (pair (x,y))).toNat : ℝ)) + 1/(4*2^n)

/-- Path compilation with a fixed root seed. The input bits select the
successive branches, most significant bit first. -/
def H2 : Prop :=
  let C := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let ok := fun (n : ℕ) (c : C) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      c.1[i].2.1 < n+i ∧ c.1[i].2.2 < n+i
  let run := fun (c : C) (x : List Bool) =>
    (c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x)[c.2]?.getD false
  ∀ q : ℕ, 2 ≤ q → ∃ m₀ : ℕ, ∀ m ≥ m₀,
    let n := q*m
    let S := Bool × (Fin (n^2) → Bool)
    let enc := fun s : S => s.1 :: List.ofFn s.2
    let pair := fun p : S × S => enc p.1 ++ enc p.2
    ∀ G : S → S × S,
      (∀ i : Fin (2*(n^2+1)), ∃ c : C, ok (n^2+1) c ∧ c.1.length ≤ n^8 ∧
        ∀ s, run c (enc s) = (pair (G s))[i.val]?.getD false) →
      let T := Nat.rec (motive := fun _ => S → List Bool) (fun s => [s.1])
        (fun _ t s => t (G s).1 ++ t (G s).2)
      ∀ s, ∃ c : C, ok n c ∧ c.1.length ≤ 2^m / (10*n) ∧
        ∀ x : List Bool, x.length = n →
          run c x = (T n s)[x.foldl (fun a b => 2*a + cond b 1 0) 0]?.getD false

/-- Compile a two-seed test by expanding both subtrees in a fixed context
and feeding the assembled table into the given circuit. -/
def H3 : Prop :=
  let C := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let ok := fun (n : ℕ) (c : C) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      c.1[i].2.1 < n+i ∧ c.1[i].2.2 < n+i
  let run := fun (c : C) (x : List Bool) =>
    (c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x)[c.2]?.getD false
  ∃ n₀ : ℕ, ∀ n ≥ n₀,
    let S := Bool × (Fin (n^2) → Bool)
    let enc := fun s : S => s.1 :: List.ofFn s.2
    let pair := fun p : S × S => enc p.1 ++ enc p.2
    ∀ G : S → S × S,
      (∀ i : Fin (2*(n^2+1)), ∃ c : C, ok (n^2+1) c ∧ c.1.length ≤ n^8 ∧
        ∀ s, run c (enc s) = (pair (G s))[i.val]?.getD false) →
      let T := Nat.rec (motive := fun _ => S → List Bool) (fun s => [s.1])
        (fun _ t s => t (G s).1 ++ t (G s).2)
      ∀ c : C, ok (2^n) c → c.1.length^10 ≤ 2^(11*n) →
        ∀ (d : ℕ) (l r : List Bool), l.length + 2^(d+1) + r.length = 2^n →
          ∃ b : C, ok (2*(n^2+1)) b ∧ b.1.length ≤ 2^(3*n) ∧
            ∀ x y, run b (pair (x,y)) = run c (l ++ (T d x ++ T d y) ++ r)

/-- Sparsity at the large cutoff, tested against an arbitrary indicator
supported on the representable tables. -/
def H4 : Prop :=
  let C := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let ok := fun (n : ℕ) (c : C) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      c.1[i].2.1 < n+i ∧ c.1[i].2.2 < n+i
  let run := fun (c : C) (x : List Bool) =>
    (c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x)[c.2]?.getD false
  ∀ q : ℕ, 2 ≤ q → ∃ m₀ : ℕ, ∀ m ≥ m₀,
    let n := q*m
    ∀ p : List Bool → Bool,
      (∀ w : List Bool, w.length = 2^n → p w = true →
        ∃ c : C, ok n c ∧ c.1.length ≤ 2^m ∧
          ∀ x : List Bool, x.length = n →
            run c x = w[x.foldl (fun a b => 2*a + cond b 1 0) 0]?.getD false) →
      (𝔼 w : Fin (2^n) → Bool, ((p (List.ofFn w)).toNat : ℝ)) ≤ 1/2

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_ComplexityTheory_P_ne_NP_R3.H3 := by
  rintro ⟨a, secure⟩ path ⟨b, expand⟩ sparse
  refine ⟨2, le_rfl, ?_⟩
  intro q hq m₁ _
  obtain ⟨u, query⟩ := path q hq
  obtain ⟨v, count⟩ := sparse q hq
  let m := m₁ + a + b + u + v
  let n := q*m
  have hm : m ≤ n := Nat.le_mul_of_pos_left m (by omega : 0 < q)
  refine ⟨m, by unfold m; omega, ?_⟩
  have ha : a ≤ n := by unfold m at hm; omega
  have hb : b ≤ n := by unfold m at hm; omega
  have hu : u ≤ m := by unfold m; omega
  have hv : v ≤ m := by unfold m; omega
  obtain ⟨G, cheap, safe⟩ := secure n ha
  rintro ⟨c, hc, cg, solves⟩
  let C := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let run := fun (c : C) (x : List Bool) =>
    (c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x)[c.2]?.getD false
  let S := Bool × (Fin (n^2) → Bool)
  let T := Nat.rec (motive := fun _ => S → List Bool) (fun s => [s.1])
    (fun _ t s => t (G s).1 ++ t (G s).2)
  let f := fun w => ((run c w).toNat : ℝ)
  have step (d : ℕ) (s : S) : T (d+1) s = T d (G s).1 ++ T d (G s).2 := rfl
  have len (d : ℕ) (s : S) : (T d s).length = 2^d := by
    induction d generalizing s with
    | zero => rfl
    | succ d ih => rw [step, List.length_append, ih, ih, pow_succ, mul_two]
  have yes : (𝔼 s, f (T n s)) = 1 := by
    have h (s : S) : f (T n s) = 1 := by
      have hy : run c (T n s) = true :=
        (solves _ (len n s)).1 (query m hu G cheap s)
      simp [f, hy]
    simp_rw [h]
    exact expect_const univ_nonempty _
  have few : (𝔼 w : Fin (2^n) → Bool, f (List.ofFn w)) ≤ 1/2 := by
    apply count m hv (run c)
    intro w hw ht
    by_contra h
    have hf : run c w = false := (solves w hw).2 h
    exact Bool.noConfusion (ht.symm.trans hf)
  have one (d : ℕ) (l r : List Bool) (sz : l.length + 2^(d+1) + r.length = 2^n) :
      (𝔼 s, f (l ++ (T d (G s).1 ++ T d (G s).2) ++ r)) ≤
        (𝔼 x, 𝔼 y, f (l ++ (T d x ++ T d y) ++ r)) + 1/(4*2^n) := by
    obtain ⟨t, ht, tg, htst⟩ := expand n hb G cheap c hc cg d l r sz
    have h := safe t ht tg
    let pair := fun p : S × S => (p.1.1 :: List.ofFn p.1.2) ++ (p.2.1 :: List.ofFn p.2.2)
    have he (p : S × S) : run t (pair p) = run c (l ++ (T d p.1 ++ T d p.2) ++ r) :=
      htst p.1 p.2
    change (𝔼 s, ((run t (pair (G s))).toNat : ℝ)) ≤
      (𝔼 x, 𝔼 y, ((run t (pair (x,y))).toNat : ℝ)) + 1/(4*2^n) at h
    simp only [he] at h
    exact h
  have hh := hybrid G T f (2^n) (1/(4*2^n)) len (first_bit (n^2)) step one n [] []
    (by simp)
  simp only [List.nil_append, List.append_nil] at hh
  have hδ : ((2:ℝ)^n-1)*(1/(4*2^n)) ≤ 1/4 := by
    field_simp
    linarith
  linarith only [yes, few, hh, hδ]

end OMA.R_ComplexityTheory_P_ne_NP_R3_H3_R2
