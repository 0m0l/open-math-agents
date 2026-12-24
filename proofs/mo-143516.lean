import OMAStatements.S_mo_143516
import Mathlib

-- Problem: mo-143516
-- Upstream: https://mathoverflow.net/questions/143516
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_143516
open OMA.S_mo_143516
variable {V : Type} [Fintype V] {n : ℕ}

lemma total (s : V → Bool) :
    sideSize s false + sideSize s true = Fintype.card V := by
  unfold sideSize
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : V, (1 : ℕ) := Finset.sum_congr rfl fun i _ => by cases s i <;> simp
    _ = _ := by simp

lemma bound (G : V → V → Bool) (s : V → Bool) (b : Bool) (d : ℕ)
    (sym : ∀ i j, G i j = G j i)
    (deg : ∀ i, (∑ j, if G i j then 1 else 0 : ℕ) ≤ d) :
    doubleCut G s ≤ 2 * d * sideSize s b := by
  let f (i j : V) : ℕ := if s i = b then (if G i j then 1 else 0) else 0
  have h : (∑ i, ∑ j, f i j) ≤ d * sideSize s b := by
    unfold sideSize
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases e : s i = b
    · simpa [f, e] using deg i
    · simp [f, e]
  calc
    _ ≤ ∑ i, ∑ j, (f i j + f j i) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      unfold f
      rw [sym j i]
      cases b <;> cases s i <;> cases s j <;> cases G i j <;> decide
    _ = (∑ i, ∑ j, f i j) + ∑ j, ∑ i, f i j := by simp [Finset.sum_add_distrib]
    _ ≤ _ := by rw [Finset.sum_comm (f := fun j i => f i j)]; linarith

def K (u v : Vertex n) : Bool := decide (u.1 = v.1 ∧ u.2.1 ≠ v.2.1)
def M (A : Fin n → Fin n → Bool) (u v : Vertex n) : Bool :=
  if u.2.1 = v.2.1 then
    if u.2.2 = marker n then if v.2.2 = marker n then A u.1 v.1 else false else false
  else false

variable (A : Fin n → Fin n → Bool) (s : Vertex n → Bool)

lemma kd (u : Vertex n) : (∑ v, if K u v then 1 else 0 : ℕ) = blockSize n := by
  rcases u with ⟨i,b,x⟩
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  cases b <;> simp [K]

lemma md (u : Vertex n) : (∑ v, if M A u v then 1 else 0 : ℕ) ≤ n := by
  rcases u with ⟨i,b,x⟩
  have h : (∑ j, if A i j then 1 else 0 : ℕ) ≤ n := by
    exact (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => 1)
      fun j _ => by split <;> simp).trans (by simp)
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  by_cases e : x = marker n <;> cases b <;>
    simp [M, e, ite_and] at * <;> assumption

def layer (b : Bool) (i : Fin n) := s (i,b,marker n)

lemma layers : doubleCut (M A) s =
    doubleCut A (layer s true) + doubleCut A (layer s false) := by
  unfold doubleCut
  simp [M, Fintype.sum_prod_type, layer, ite_and,
    Finset.sum_add_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_ <;> split_ifs <;> grind

lemma full (t : V → Bool) :
    (∑ i, ∑ j, if t i ≠ t j then 1 else 0 : ℕ) =
    2 * sideSize t false * sideSize t true := by
  rw [two_mul, add_mul, mul_comm (sideSize t false) (sideSize t true)]
  conv_rhs => rhs; rw [mul_comm]
  unfold sideSize
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    cases t i <;> cases t j <;> decide

lemma counts :
    doubleCut (reduceGraph A) s + doubleCut K s + doubleCut (M A) s =
    2 * sideSize s false * sideSize s true := by
  rw [← full]
  simp only [doubleCut, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases e : u = v
  · simp [e]
  simp [reduceGraph, projection, e, K, M]
  split_ifs <;> simp_all

lemma valid (h : Valid A) : Valid (reduceGraph A) := by
  constructor
  · intro u v
    unfold reduceGraph projection
    have ha := h.1 u.1 v.1
    split_ifs <;> try simp
    all_goals grind
  · intro u
    simp [reduceGraph, projection]

lemma small (t : Fin n → Bool) : doubleCut A t ≤ n*n := by
  calc
    _ ≤ ∑ _ : Fin n, ∑ _ : Fin n, (1 : ℕ) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by split <;> simp
    _ = _ := by simp

lemma balance {x y a c B : ℕ} (hx : 0 < x) (hxy : x + y = 2*n*B)
    (hb : B = 2*n^2+2) (ha : a ≤ 2*B*x) (hc : c ≤ 2*n*x)
    (hc' : c ≤ 2*(n*n)) (h : 2*x*y ≤ n*(a+c)) : y ≤ n*B := by
  have hy : y ≤ n*B+n*n := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*x by positivity)
    nlinarith only [h, Nat.mul_le_mul_left n (add_le_add ha hc)]
  by_contra! e
  have hn : 0 < n := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at hxy; omega
  have hx' : n*(n*n) < x := by
    rw [hb] at hy hxy
    nlinarith [Nat.mul_le_mul_right (n*n) hn]
  nlinarith only [h, Nat.mul_le_mul_left n (add_le_add ha hc'),
    Nat.mul_le_mul_left (2*x) (show n*B+1 ≤ y from e), hx']

def liftCut (t : Fin n → Bool) (u : Vertex n) :=
  if u.2.1 then t u.1 else !(t u.1)

lemma sizes (t : Fin n → Bool) (b : Bool) :
    sideSize (liftCut t) b = n * blockSize n := by
  unfold sideSize
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  calc
    _ = ∑ _ : Fin n, blockSize n := by
      refine Finset.sum_congr rfl fun i _ => ?_
      cases b <;> cases e : t i <;> simp [liftCut,e]
    _ = _ := by simp

lemma allK (t : Fin n → Bool) :
    doubleCut K (liftCut t) = 2*n*blockSize n*blockSize n := by
  calc
    _ = ∑ _ : Vertex n, blockSize n := by
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Eq.trans ?_ (kd i)
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases i with ⟨i,b,x⟩
      rcases j with ⟨j,c,y⟩
      by_cases e : i = j <;> cases b <;> cases c <;> simp [K, liftCut, e]
    _ = _ := by simp [Vertex]; left; ring

lemma both (t : Fin n → Bool) :
    doubleCut (M A) (liftCut t) = 2 * doubleCut A t := by
  rw [layers, two_mul]
  simp [doubleCut, layer, liftCut]

lemma ratio {x y a c r B k : ℕ} (hn : 0 < n) (hb : 0 < B)
    (cnt : r+a+c = 2*x*y)
    (h : ((n:ℤ)*B)^2*r ≤ 2*(((n:ℤ)*B)^2-n*(B:ℤ)^2-2*k)*x*y) :
    2*x*y ≤ n*(a+c) := by
  zify at *
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < n*(B:ℤ)^2 by positivity)
  have hz : (0:ℤ) ≤ k*x*y := by positivity
  linarith only [h, hz, congrArg (fun z : ℤ => ((n:ℤ)*B)^2*z) cnt]

lemma balanced {r B k : ℕ} (hn : 0 < n) (hb : 0 < B) :
    (((n:ℤ)*B)^2*r ≤ 2*(((n:ℤ)*B)^2-n*(B:ℤ)^2-2*k)*(n* (B:ℤ))*(n*(B:ℤ))) ↔
    r + 2*n*B*B + 4*k ≤ 2*(n*B)*(n*B) := by
  zify
  rw [show 2*(((n:ℤ)*B)^2-n*(B:ℤ)^2-2*k)*(n* (B:ℤ))*(n*(B:ℤ)) =
    ((n:ℤ)*B)^2*(2*((n:ℤ)*B)*(n*B)-2*n*B*B-4*k) by ring,
    mul_le_mul_iff_right₀ (by positivity)]
  constructor <;> intro h <;> linarith

lemma bounds (h : Valid A) (b : Bool) :
    doubleCut K s ≤ 2*blockSize n*sideSize s b ∧
    doubleCut (M A) s ≤ 2*n*sideSize s b := by
  constructor
  · exact bound K s b _ (fun i j => by simp [K, eq_comm]) fun i => (kd i).le
  · apply bound _ _ _ _ _ (md A)
    intro i j
    have ha := h.1 i.1 j.1
    unfold M
    split_ifs <;> grind

end OMA.Aux_mo_143516

open OMA.S_mo_143516 OMA.Aux_mo_143516

theorem OMA.solution : type_of% @OMA.S_mo_143516.main := by
  intro n hn
  have hb : 0 < blockSize n := by unfold blockSize; positivity
  have card : Fintype.card (Vertex n) = 2*n*blockSize n := by
    simp [Vertex]
    ring
  refine ⟨card, by unfold denominator; positivity, ?_⟩
  intro A h k
  refine ⟨valid A h, ?_⟩
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨liftCut t, by rw [sizes]; positivity, by rw [sizes]; positivity, ?_⟩
    have hc := counts A (liftCut t)
    rw [sizes, sizes, allK, both] at hc
    rw [sizes, sizes]
    unfold numerator denominator
    push_cast
    apply (balanced hn hb).mpr
    omega
  · rintro ⟨s, hx, hy, hr⟩
    have hc := counts A s
    unfold numerator denominator at hr
    push_cast at hr
    have hh := ratio hn hb hc hr
    have ht := (total s).trans card
    have hf := bounds A s h false
    have hg := bounds A s h true
    have hm : doubleCut (M A) s ≤ 2*(n*n) := by
      rw [layers, two_mul]
      exact add_le_add (small A _) (small A _)
    have uy := balance hx ht rfl hf.1 hf.2 hm hh
    rw [show 2*sideSize s false*sideSize s true =
      2*sideSize s true*sideSize s false by ring] at hh
    have ux := balance hy ((add_comm _ _).trans ht) rfl hg.1 hg.2 hm hh
    rw [mul_assoc] at ht
    have ex : sideSize s false = n*blockSize n := by omega
    have ey : sideSize s true = n*blockSize n := by omega
    rw [ex, ey] at hr hc
    push_cast at hr
    have hl := (balanced hn hb).mp hr
    have ha := hf.1
    rw [ex, show 2*blockSize n*(n*blockSize n) = 2*n*blockSize n*blockSize n by ring] at ha
    rw [layers] at hc
    by_cases e : 2*k ≤ doubleCut A (layer s true)
    · exact ⟨_, e⟩
    · exact ⟨layer s false, by omega⟩
