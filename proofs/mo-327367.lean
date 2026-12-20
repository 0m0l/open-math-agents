import OMAStatements.S_mo_327367

open Polynomial

namespace OMA.P327367
open OMA.S_mo_327367

theorem hmass : mass triangleBalance = 2 := by decide

theorem hE : triangleEdges = {((0 : Fin 3), (1 : Fin 3)), (0, 2), (1, 2)} := by decide

def e01 : triangleEdges := ⟨(0, 1), by decide⟩
def e02 : triangleEdges := ⟨(0, 2), by decide⟩
def e12 : triangleEdges := ⟨(1, 2), by decide⟩

theorem hU : (Finset.univ : Finset triangleEdges) = {e01, e02, e12} := by decide

theorem sum3 {M : Type*} [AddCommMonoid M] (g : triangleEdges → M) :
    ∑ e : triangleEdges, g e = g e01 + g e02 + g e12 := by
  rw [hU, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

theorem edge_cases (e : triangleEdges) : e = e01 ∨ e = e02 ∨ e = e12 := by
  have : e ∈ (Finset.univ : Finset triangleEdges) := Finset.mem_univ e
  rw [hU] at this
  simpa using this

theorem mem_flows (k : ℕ) (f : BoundedFlow triangleEdges triangleBalance k) :
    f ∈ flows triangleEdges triangleBalance k ↔
      ((f e01).val + (f e02).val = k ∧ (f e12).val = (f e01).val) := by
  unfold flows
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  unfold balance
  simp only [sum3]
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero_pi]
  simp [e01, e02, e12, triangleBalance]
  omega

def mk (k a : ℕ) : BoundedFlow triangleEdges triangleBalance k := fun e =>
  ⟨if e = e02 then k - a else min a k, by
    rw [hmass]; split_ifs <;> omega⟩

theorem wc (k : ℕ) : weightedCount triangleEdges triangleBalance k =
    ∑ a ∈ Finset.range (k + 1), (X : ℤ[X]) ^ (k + a) := by
  unfold weightedCount
  symm
  apply Finset.sum_nbij' (mk k) (fun f => (f e01).val)
  · intro a ha
    try simp only [Finset.mem_coe, Finset.coe_range, Set.mem_Iio, Finset.mem_range] at *
    try simp only [Finset.mem_coe, Finset.coe_range, Set.mem_Iio, Finset.mem_range] at *
    rw [mem_flows]
    simp [mk, e01, e02, e12]
    omega
  · intro f hf
    try simp only [Finset.mem_coe, Finset.coe_range, Set.mem_Iio, Finset.mem_range] at *
    rw [mem_flows] at hf
    try simp only [Finset.mem_coe, Finset.coe_range, Set.mem_Iio, Finset.mem_range] at *
    omega
  · intro a ha
    try simp only [Finset.mem_coe, Finset.coe_range, Set.mem_Iio, Finset.mem_range] at *
    simp [mk, e01, e02]
    omega
  · intro f hf
    try simp only [Finset.mem_coe, Finset.coe_range, Set.mem_Iio, Finset.mem_range] at *
    rw [mem_flows] at hf
    funext e
    apply Fin.ext
    have h1 : e01 ≠ e02 := by decide
    have h2 : e12 ≠ e02 := by decide
    rcases edge_cases e with h | h | h <;> subst h <;> simp [mk, h1, h2] <;> omega
  · intro a ha
    try simp only [Finset.mem_coe, Finset.coe_range, Set.mem_Iio, Finset.mem_range] at *
    congr 1
    unfold weight
    rw [sum3]
    simp [mk, e01, e02, e12]
    omega

theorem part2 (k : ℕ) : (1 - X) * weightedCount triangleEdges triangleBalance k =
    X ^ k - X ^ (2 * k + 1) := by
  rw [wc]
  simp_rw [pow_add]
  rw [← Finset.mul_sum, ← mul_assoc, mul_comm (1 - X) (X ^ k), mul_assoc, mul_neg_geom_sum]
  ring


section general
variable {n : ℕ} (E : EdgeSet n) (b : Fin n → ℤ)

theorem balance_eq (f : E → ℕ) (i : Fin n) : balance E f i =
    ∑ e : E, ((if e.val.1 = i then (f e : ℤ) else 0) - (if e.val.2 = i then (f e : ℤ) else 0)) := by
  unfold balance; rw [Finset.sum_sub_distrib]

theorem edge_bound (hE : ∀ e ∈ E, e.1 < e.2) (m : ℕ) (f : E → ℕ)
    (hf : ∀ i, balance E f i = (m : ℤ) * b i) (e : E) : f e ≤ m * mass b := by
  classical
  set u := e.val.1
  have key : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ u), balance E f i =
      ∑ e' : E, ((if e'.val.1 ≤ u then (f e' : ℤ) else 0) -
        (if e'.val.2 ≤ u then (f e' : ℤ) else 0)) := by
    simp only [balance_eq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e' _
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_ite_eq]; simp
    · rw [Finset.sum_ite_eq]; simp
  have hlow : (f e : ℤ) ≤ ∑ e' : E, ((if e'.val.1 ≤ u then (f e' : ℤ) else 0) -
        (if e'.val.2 ≤ u then (f e' : ℤ) else 0)) := by
    have hterm : ∀ e' : E, 0 ≤ ((if e'.val.1 ≤ u then (f e' : ℤ) else 0) -
        (if e'.val.2 ≤ u then (f e' : ℤ) else 0)) := by
      intro e'
      have h1 := hE e'.val e'.2
      split_ifs with ha hb hb <;> first | (exfalso; exact ha (le_of_lt (lt_of_lt_of_le h1 hb))) | simp | omega
    have := Finset.single_le_sum (fun e' _ => hterm e') (Finset.mem_univ e)
    have h2 : ¬ e.val.2 ≤ u := by have := hE e.val e.2; exact not_le.mpr this
    simpa [u, h2] using this
  rw [← key] at hlow
  simp only [hf] at hlow
  rw [← Finset.mul_sum] at hlow
  have hb : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ u), b i ≤ (mass b : ℤ) := by
    unfold mass
    push_cast
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ u), b i
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ u), |b i| :=
          Finset.sum_le_sum (fun i _ => le_abs_self _)
      _ ≤ ∑ i, |b i| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun i _ _ => abs_nonneg _)
  have : (f e : ℤ) ≤ (m : ℤ) * mass b := le_trans hlow (mul_le_mul_of_nonneg_left hb (by positivity))
  exact_mod_cast this


def sumS (S : Finset (BoundedFlow E b 1)) (e : E) : ℕ := ∑ f ∈ S, (f e).val

theorem balance_add (f g : E → ℕ) (i : Fin n) :
    balance E (fun e => f e + g e) i = balance E f i + balance E g i := by
  simp only [balance_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro e _
  push_cast
  split_ifs <;> ring

theorem balance_sum {ι : Type*} (S : Finset ι) (F : ι → E → ℕ) (i : Fin n) :
    balance E (fun e => ∑ s ∈ S, F s e) i = ∑ s ∈ S, balance E (F s) i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [balance]
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    rw [balance_add, ih]

theorem balance_sumS (S : Finset (BoundedFlow E b 1)) (hS : S ⊆ flows E b 1) (i : Fin n) :
    balance E (sumS E b S) i = (S.card : ℤ) * b i := by
  unfold sumS
  rw [balance_sum]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro f hf
  have := hS hf
  unfold flows at this
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
  rw [this i]; try simp

theorem sumS_le (S : Finset (BoundedFlow E b 1)) (e : E) : sumS E b S e ≤ S.card * mass b := by
  unfold sumS
  rw [Finset.card_eq_sum_ones, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro f _
  have := (f e).isLt
  omega

theorem mem_flows_iff (k : ℕ) (h : BoundedFlow E b k) :
    h ∈ flows E b k ↔ ∀ i, balance E (fun e => (h e).val) i = (k : ℤ) * b i := by
  unfold flows; simp

theorem shift (hE : ∀ e ∈ E, e.1 < e.2) (k : ℕ) (S : Finset (BoundedFlow E b 1))
    (hS : S ⊆ flows E b 1) (hk : S.card ≤ k) :
    (X : ℤ[X]) ^ (∑ f ∈ S, weight f) * weightedCount E b (k - S.card) =
      ∑ h ∈ (flows E b k).filter (fun h => ∀ e, sumS E b S e ≤ (h e).val), X ^ weight h := by
  classical
  unfold weightedCount
  rw [Finset.mul_sum]
  have hbS := balance_sumS E b S hS
  apply Finset.sum_nbij'
    (fun g => fun e => (⟨(g e).val + sumS E b S e, by
        have h1 := (g e).isLt; have h2 := sumS_le E b S e
        have : (k - S.card) * mass b + S.card * mass b = k * mass b := by
          rw [← add_mul, Nat.sub_add_cancel hk]
        omega⟩ : Fin (k * mass b + 1)))
    (fun h => fun e => (⟨min ((h e).val - sumS E b S e) ((k - S.card) * mass b), by
        omega⟩ : Fin ((k - S.card) * mass b + 1)))
  · intro g hg
    simp only [Finset.mem_coe, Finset.mem_filter] at hg ⊢
    rw [mem_flows_iff] at hg ⊢
    refine ⟨fun i => ?_, fun e => by simp⟩
    rw [balance_add, hg i, hbS i]
    push_cast [Nat.cast_sub hk]; ring
  · intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter] at hh ⊢
    obtain ⟨hh1, hh2⟩ := hh
    rw [mem_flows_iff] at hh1 ⊢
    have hbal : ∀ i, balance E (fun e => (h e).val - sumS E b S e) i =
        ((k - S.card : ℕ) : ℤ) * b i := by
      intro i
      have := balance_add E (fun e => (h e).val - sumS E b S e) (sumS E b S) i
      have e1 : (fun e => (h e).val - sumS E b S e + sumS E b S e) = fun e => (h e).val := by
        funext e; have := hh2 e; omega
      rw [e1, hh1 i, hbS i] at this
      push_cast [Nat.cast_sub hk]
      linarith
    have hbd := edge_bound E b hE (k - S.card) _ hbal
    intro i
    convert hbal i using 2
    funext e
    simp only
    have := hbd e
    omega
  · intro g hg
    funext e
    apply Fin.ext
    simp only
    have := (g e).isLt
    omega
  · intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter] at hh
    obtain ⟨hh1, hh2⟩ := hh
    rw [mem_flows_iff] at hh1
    have hbal : ∀ i, balance E (fun e => (h e).val - sumS E b S e) i =
        ((k - S.card : ℕ) : ℤ) * b i := by
      intro i
      have := balance_add E (fun e => (h e).val - sumS E b S e) (sumS E b S) i
      have e1 : (fun e => (h e).val - sumS E b S e + sumS E b S e) = fun e => (h e).val := by
        funext e; have := hh2 e; omega
      rw [e1, hh1 i, hbS i] at this
      push_cast [Nat.cast_sub hk]
      linarith
    have hbd := edge_bound E b hE (k - S.card) _ hbal
    funext e
    apply Fin.ext
    simp only
    have := hbd e
    have := hh2 e
    omega
  · intro g hg
    rw [← pow_add]
    congr 1
    unfold weight sumS
    simp only
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    ring

theorem reduce (hE : ∀ e ∈ E, e.1 < e.2) (k : ℕ) (hk : (flows E b 1).card < k) :
    (∑ S ∈ (flows E b 1).powerset,
      C ((-1 : ℤ) ^ S.card) * X ^ (∑ f ∈ S, weight f) * weightedCount E b (k - S.card)) =
    ∑ h ∈ flows E b k, C (∑ S ∈ (flows E b 1).powerset.filter
        (fun S => ∀ e, sumS E b S e ≤ (h e).val), (-1 : ℤ) ^ S.card) * X ^ weight h := by
  classical
  have step : ∀ S ∈ (flows E b 1).powerset,
      C ((-1 : ℤ) ^ S.card) * X ^ (∑ f ∈ S, weight f) * weightedCount E b (k - S.card) =
      ∑ h ∈ flows E b k, if (∀ e, sumS E b S e ≤ (h e).val) then
        C ((-1 : ℤ) ^ S.card) * X ^ weight h else 0 := by
    intro S hS
    rw [Finset.mem_powerset] at hS
    rw [mul_assoc, shift E b hE k S hS (le_trans (Finset.card_le_card hS) hk.le),
      Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  rw [Finset.sum_filter, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro S _
  split_ifs <;> simp

noncomputable section partA

def rbalance (y : E → ℝ) (i : Fin n) : ℝ :=
  (∑ e : E, if e.val.1 = i then y e else 0) -
    (∑ e : E, if e.val.2 = i then y e else 0)

theorem rbalance_eq (y : E → ℝ) (i : Fin n) : rbalance E y i =
    ∑ e : E, ((if e.val.1 = i then y e else 0) - (if e.val.2 = i then y e else 0)) := by
  unfold rbalance; rw [Finset.sum_sub_distrib]

theorem rbalance_add (f g : E → ℝ) (i : Fin n) :
    rbalance E (fun e => f e + g e) i = rbalance E f i + rbalance E g i := by
  simp only [rbalance_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro e _
  split_ifs <;> ring

theorem rbalance_sub (f g : E → ℝ) (i : Fin n) :
    rbalance E (fun e => f e - g e) i = rbalance E f i - rbalance E g i := by
  simp only [rbalance_eq, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro e _
  split_ifs <;> ring

theorem rbalance_smul (c : ℝ) (f : E → ℝ) (i : Fin n) :
    rbalance E (fun e => c * f e) i = c * rbalance E f i := by
  simp only [rbalance_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro e _
  split_ifs <;> ring

theorem rbalance_sum {ι : Type*} (S : Finset ι) (F : ι → E → ℝ) (i : Fin n) :
    rbalance E (fun e => ∑ s ∈ S, F s e) i = ∑ s ∈ S, rbalance E (F s) i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [rbalance]
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    rw [rbalance_add, ih]

theorem rbalance_zero (i : Fin n) : rbalance E (fun _ => 0) i = 0 := by
  simp [rbalance]

theorem rbalance_of_nat (g : E → ℕ) (i : Fin n) :
    rbalance E (fun e => (g e : ℝ)) i = (balance E g i : ℝ) := by
  unfold rbalance balance
  push_cast
  congr 1 <;> apply Finset.sum_congr rfl <;> intro e _ <;> split_ifs <;> simp

theorem rbalance_zero_eq_zero (hE : ∀ e ∈ E, e.1 < e.2) (x : E → ℝ)
    (hx : ∀ e, 0 ≤ x e) (hb : ∀ i, rbalance E x i = 0) : ∀ e, x e = 0 := by
  classical
  intro e
  set u := e.val.1
  have key : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ u), rbalance E x i =
      ∑ e' : E, ((if e'.val.1 ≤ u then x e' else 0) -
        (if e'.val.2 ≤ u then x e' else 0)) := by
    simp only [rbalance_eq]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e' _
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_ite_eq]; simp
    · rw [Finset.sum_ite_eq]; simp
  have hsum0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ≤ u), rbalance E x i = 0 := by
    simp [hb]
  rw [hsum0] at key
  have hterm : ∀ e' : E, 0 ≤ ((if e'.val.1 ≤ u then x e' else 0) -
      (if e'.val.2 ≤ u then x e' else 0)) := by
    intro e'
    have h1 := hE e'.val e'.2
    have hxe := hx e'
    split_ifs with ha hb1 hb2
    · linarith
    · linarith
    · exfalso; exact ha (le_of_lt (lt_of_lt_of_le h1 hb2))
    · linarith
  have hle := Finset.single_le_sum (fun e' _ => hterm e') (Finset.mem_univ e)
  have h2 : ¬ e.val.2 ≤ u := by have := hE e.val e.2; exact not_le.mpr this
  have hxe0 : x e ≤ 0 := by
    have : ((if e.val.1 ≤ u then x e else 0) - (if e.val.2 ≤ u then x e else 0)) ≤ 0 := by
      linarith [key]
    simpa [u, h2] using this
  linarith [hx e]

abbrev F1 (E : EdgeSet n) (b : Fin n → ℤ) := { f : BoundedFlow E b 1 // f ∈ flows E b 1 }

def fvec (f : F1 E b) : ℝ × (E → ℝ) := (1, fun e => ((f.1 e).val : ℝ))

def flowCone : Set (ℝ × (E → ℝ)) :=
  { w | ∃ c : F1 E b → ℝ, (∀ f, 0 ≤ c f) ∧ w = ∑ f : F1 E b, c f • fvec E b f }

noncomputable def fracEdges (y : E → ℝ) : Finset E := by
  classical
  exact Finset.univ.filter (fun e => ¬ ∃ z : ℤ, (z : ℝ) = y e)

theorem fracEdges_mem_iff (y : E → ℝ) (e : E) :
    e ∈ fracEdges E y ↔ ¬ ∃ z : ℤ, (z : ℝ) = y e := by
  unfold fracEdges
  simp

theorem polytope_mem_convexHull (hE : ∀ e ∈ E, e.1 < e.2) :
    ∀ (y : E → ℝ), (∀ e, 0 ≤ y e) → (∀ i, rbalance E y i = (b i : ℝ)) →
      ∃ c : F1 E b → ℝ, (∀ f, 0 ≤ c f) ∧ (∑ f : F1 E b, c f = 1) ∧
        y = ∑ f : F1 E b, c f • (fun e => ((f.1 e).val : ℝ)) := by
  classical
  suffices hmain : ∀ m : ℕ, ∀ y : E → ℝ, (fracEdges E y).card = m →
      (∀ e, 0 ≤ y e) → (∀ i, rbalance E y i = (b i : ℝ)) →
      ∃ c : F1 E b → ℝ, (∀ f, 0 ≤ c f) ∧ (∑ f : F1 E b, c f = 1) ∧
        y = ∑ f : F1 E b, c f • (fun e => ((f.1 e).val : ℝ)) by
    intro y hy hb
    exact hmain (fracEdges E y).card y rfl hy hb
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro y hm hy hb
    by_cases hFempty : fracEdges E y = ∅
    · have hint : ∀ e, ∃ k : ℕ, (k : ℝ) = y e := by
        intro e
        have he : e ∉ fracEdges E y := by rw [hFempty]; simp
        rw [fracEdges_mem_iff] at he
        push_neg at he
        obtain ⟨z, hz⟩ := he
        have hz0 : 0 ≤ z := by
          have : (0 : ℝ) ≤ (z : ℝ) := hz.symm ▸ hy e
          exact_mod_cast this
        exact ⟨z.toNat, by rw [← hz]; exact_mod_cast Int.toNat_of_nonneg hz0⟩
      choose g hg using hint
      have hbal : ∀ i, balance E g i = 1 * b i := by
        intro i
        have hr : rbalance E (fun e => (g e : ℝ)) i = (b i : ℝ) := by
          convert hb i using 2; ext e; exact hg e
        rw [rbalance_of_nat] at hr
        have hbi : (balance E g i : ℝ) = ((1 * b i : ℤ) : ℝ) := by simpa using hr
        exact_mod_cast hbi
      have hbd := edge_bound E b hE 1 g hbal
      let f0 : BoundedFlow E b 1 := fun e => ⟨g e, Nat.lt_succ_of_le (hbd e)⟩
      have hf0 : f0 ∈ flows E b 1 := by
        rw [mem_flows_iff]; intro i; exact hbal i
      let f1 : F1 E b := ⟨f0, hf0⟩
      refine ⟨fun f => if f = f1 then 1 else 0, fun f => by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
      · simp
      · ext e
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact (hg e).symm
    · set F := fracEdges E y
      have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFempty
      have hno_deg1 : ∀ e ∈ F, ∀ i : Fin n, e.1.1 = i ∨ e.1.2 = i →
          ∃ e' ∈ F, e' ≠ e ∧ (e'.1.1 = i ∨ e'.1.2 = i) := by
        intro e he i hinc
        by_contra hnone
        push_neg at hnone
        have hsum_int : ∀ e' : E, e' ≠ e →
            ∃ z : ℤ, (z : ℝ) = (if e'.1.1 = i then y e' else 0) -
              (if e'.1.2 = i then y e' else 0) := by
          intro e' hne
          by_cases hinc' : e'.1.1 = i ∨ e'.1.2 = i
          · have he' : e' ∉ F := by
              intro hmem
              rcases hinc' with h1' | h2'
              · exact (hnone e' hmem hne).1 h1'
              · exact (hnone e' hmem hne).2 h2'
            rw [fracEdges_mem_iff] at he'
            push_neg at he'
            obtain ⟨z, hz⟩ := he'
            split_ifs with h1 h2
            · exact ⟨0, by simp⟩
            · exact ⟨z, by simp [hz]⟩
            · exact ⟨-z, by simp [hz]⟩
            · exfalso; rcases hinc' with h1' | h2' <;> contradiction
          · push_neg at hinc'
            exact ⟨0, by simp [hinc'.1, hinc'.2]⟩
        have hsum_erase : ∃ Z : ℤ, (Z : ℝ) =
            ∑ e' ∈ Finset.univ.erase e, ((if e'.1.1 = i then y e' else 0) -
              (if e'.1.2 = i then y e' else 0)) := by
          have : ∀ e' ∈ Finset.univ.erase e, ∃ z : ℤ,
              (z : ℝ) = ((if e'.1.1 = i then y e' else 0) -
                (if e'.1.2 = i then y e' else 0)) :=
            fun e' he' => hsum_int e' (Finset.ne_of_mem_erase he')
          choose z hz using this
          refine ⟨∑ e' ∈ (Finset.univ.erase e).attach, z e'.1 e'.2, ?_⟩
          rw [Int.cast_sum]
          rw [← Finset.sum_attach (Finset.univ.erase e)]
          apply Finset.sum_congr rfl
          intro x _
          exact hz x.1 x.2
        obtain ⟨Z, hZ⟩ := hsum_erase
        have hrb := hb i
        rw [rbalance_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ e), ← hZ] at hrb
        have hlt := hE e.1 e.2
        have he_frac : ¬ ∃ z : ℤ, (z : ℝ) = y e := (fracEdges_mem_iff E y e).mp he
        rcases hinc with h1 | h2
        · have h2 : e.1.2 ≠ i := by omega
          simp only [h1, ↓reduceIte, h2, sub_zero] at hrb
          exact he_frac ⟨b i - Z, by push_cast; linarith⟩
        · have h1 : e.1.1 ≠ i := by omega
          simp only [h1, ↓reduceIte, h2, zero_sub] at hrb
          exact he_frac ⟨Z - b i, by push_cast; linarith⟩
      let adj : Fin n → Fin n → Prop := fun u v =>
        ∃ e ∈ F, (e.1.1 = u ∧ e.1.2 = v) ∨ (e.1.1 = v ∧ e.1.2 = u)
      have hadj_symm : ∀ {u v}, adj u v → adj v u := by
        intro u v ⟨e, he, h⟩
        exact ⟨e, he, h.symm⟩
      have hadj_irrefl : ∀ u, ¬ adj u u := by
        intro u ⟨e, _, h⟩
        have hlt := hE e.1 e.2
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hadj_unique : ∀ {u v} {e1 e2 : E},
          ((e1.1.1 = u ∧ e1.1.2 = v) ∨ (e1.1.1 = v ∧ e1.1.2 = u)) →
          ((e2.1.1 = u ∧ e2.1.2 = v) ∨ (e2.1.1 = v ∧ e2.1.2 = u)) → e1 = e2 := by
        intro u v e1 e2 h1 h2
        have hlt1 := hE e1.1 e1.2
        have hlt2 := hE e2.1 e2.2
        apply Subtype.ext
        ext
        · rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;> omega
        · rcases h1 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;> rcases h2 with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;> omega
      have hext : ∀ {u v}, adj u v → ∃ w, adj v w ∧ w ≠ u := by
        intro u v ⟨e, he, huv⟩
        have hinc : e.1.1 = v ∨ e.1.2 = v := by
          rcases huv with ⟨_, h2⟩ | ⟨h1, _⟩
          · right; exact h2
          · left; exact h1
        obtain ⟨e', he', hne, hinc'⟩ := hno_deg1 e he v hinc
        rcases hinc' with h1 | h2
        · refine ⟨e'.1.2, ⟨e', he', Or.inl ⟨h1, rfl⟩⟩, ?_⟩
          intro hw; subst hw
          exact hne (hadj_unique (Or.inr ⟨h1, rfl⟩) huv)
        · refine ⟨e'.1.1, ⟨e', he', Or.inr ⟨rfl, h2⟩⟩, ?_⟩
          intro hw; subst hw
          exact hne (hadj_unique (Or.inl ⟨rfl, h2⟩) huv)
      obtain ⟨e0, he0⟩ := hFne
      let Pair := { p : Fin n × Fin n // adj p.1 p.2 }
      let nextPair : Pair → Pair := fun p =>
        let h := hext p.2
        ⟨(p.1.2, Classical.choose h), (Classical.choose_spec h).1⟩
      let p0 : Pair := ⟨(e0.1.1, e0.1.2), ⟨e0, he0, Or.inl ⟨rfl, rfl⟩⟩⟩
      let seqP : ℕ → Pair := fun r => Nat.iterate nextPair r p0
      let seq : ℕ → Fin n := fun r => (seqP r).1.1
      have hstep : ∀ r, seqP (r + 1) = nextPair (seqP r) :=
        fun r => Function.iterate_succ_apply' nextPair r p0
      have hseq_step : ∀ r, (seqP (r + 1)).1.1 = (seqP r).1.2 := by
        intro r; rw [hstep r]
      have hseq_adj : ∀ r, adj (seq r) (seq (r + 1)) := by
        intro r
        change adj (seqP r).1.1 (seqP (r + 1)).1.1
        rw [hseq_step r]
        exact (seqP r).2
      have hseq_ne2 : ∀ r, seq (r + 2) ≠ seq r := by
        intro r
        change (seqP ((r + 1) + 1)).1.1 ≠ (seqP r).1.1
        rw [hstep (r + 1), hstep r]
        exact (Classical.choose_spec (hext (seqP r).2)).2
      have hrep : ∃ d : ℕ, 0 < d ∧ ∃ a : ℕ, seq (a + d) = seq a := by
        have hcard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
        obtain ⟨x, y, hxy, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (n + 1) => seq k.val) hcard
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hlt | hlt
        · refine ⟨y.val - x.val, Nat.sub_pos_of_lt hlt, x.val, ?_⟩
          rw [Nat.add_sub_cancel' hlt.le]
          exact hfeq.symm
        · refine ⟨x.val - y.val, Nat.sub_pos_of_lt hlt, y.val, ?_⟩
          rw [Nat.add_sub_cancel' hlt.le]
          exact hfeq
      let d := Nat.find hrep
      have hd_spec : 0 < d ∧ ∃ a : ℕ, seq (a + d) = seq a := Nat.find_spec hrep
      have hd_pos : 0 < d := hd_spec.1
      obtain ⟨a, ha⟩ := hd_spec.2
      have hd_ne1 : d ≠ 1 := by
        intro h1
        rw [h1] at ha
        exact hadj_irrefl (seq a) (ha ▸ hseq_adj a)
      have hd_ne2 : d ≠ 2 := by
        intro h2
        rw [h2] at ha
        exact hseq_ne2 a ha
      have hd_ge3 : 3 ≤ d := by omega
      let v : Fin d → Fin n := fun r => seq (a + r.val)
      let next : Fin d → Fin d := fun r => ⟨(r.val + 1) % d, Nat.mod_lt _ hd_pos⟩
      have hv_inj : Function.Injective v := by
        intro r1 r2 hr
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · have hlt_d : r2.val - r1.val < d := by omega
          have hpos : 0 < r2.val - r1.val := by omega
          have heq : seq (a + r1.val + (r2.val - r1.val)) = seq (a + r1.val) := by
            have : a + r1.val + (r2.val - r1.val) = a + r2.val := by omega
            rw [this]
            exact hr.symm
          exact Nat.find_min hrep hlt_d ⟨hpos, a + r1.val, heq⟩
        · have hlt_d : r1.val - r2.val < d := by omega
          have hpos : 0 < r1.val - r2.val := by omega
          have heq : seq (a + r2.val + (r1.val - r2.val)) = seq (a + r2.val) := by
            have : a + r2.val + (r1.val - r2.val) = a + r1.val := by omega
            rw [this]
            exact hr
          exact Nat.find_min hrep hlt_d ⟨hpos, a + r2.val, heq⟩
      have hnext_bij : Function.Bijective next := by
        refine (Fintype.bijective_iff_injective_and_card next).mpr ⟨?_, rfl⟩
        intro r1 r2 hr
        apply Fin.ext
        have hr' : (r1.val + 1) % d = (r2.val + 1) % d := congrArg Fin.val hr
        have h1 : r1.val + 1 < d ∨ r1.val + 1 = d := by omega
        have h2 : r2.val + 1 < d ∨ r2.val + 1 = d := by omega
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hr'; omega
        · rw [Nat.mod_eq_of_lt h1, h2, Nat.mod_self] at hr'; omega
        · rw [h1, Nat.mod_self, Nat.mod_eq_of_lt h2] at hr'; omega
        · omega
      have hnext_ne : ∀ r : Fin d, next r ≠ r := by
        intro r h
        have hr' : (r.val + 1) % d = r.val := congrArg Fin.val h
        by_cases hlt : r.val + 1 < d
        · rw [Nat.mod_eq_of_lt hlt] at hr'; omega
        · have : r.val + 1 = d := by omega
          rw [this, Nat.mod_self] at hr'; omega
      have hnext2_ne : ∀ r : Fin d, next (next r) ≠ r := by
        intro r h
        have hr' : ((r.val + 1) % d + 1) % d = r.val := congrArg Fin.val h
        have : (r.val + 1) % d + 1 = (r.val + 2) ∨ r.val + 1 = d := by
          by_cases hlt : r.val + 1 < d
          · left; rw [Nat.mod_eq_of_lt hlt]
          · right; omega
        rcases this with h1 | h1
        · rw [h1] at hr'
          by_cases hlt2 : r.val + 2 < d
          · rw [Nat.mod_eq_of_lt hlt2] at hr'; omega
          · have hmod : (r.val + 2) % d = r.val + 2 - d := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hmod] at hr'; omega
        · rw [h1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)] at hr'; omega
      have hv_adj : ∀ r : Fin d, adj (v r) (v (next r)) := by
        intro r
        by_cases hlt : r.val + 1 < d
        · have hn : (next r).val = r.val + 1 := Nat.mod_eq_of_lt hlt
          change adj (seq (a + r.val)) (seq (a + (next r).val))
          rw [hn, ← add_assoc]
          exact hseq_adj (a + r.val)
        · have hr1 : r.val + 1 = d := by omega
          have hn : (next r).val = 0 := by change (r.val + 1) % d = 0; rw [hr1, Nat.mod_self]
          change adj (seq (a + r.val)) (seq (a + (next r).val))
          rw [hn, add_zero, ← ha, show a + d = a + r.val + 1 by omega]
          exact hseq_adj (a + r.val)
      choose edgeOf hedgeOf using hv_adj
      let δ : E → ℝ := fun e =>
        ∑ r : Fin d,
          if e.1 = (v r, v (next r)) then (1 : ℝ)
          else if e.1 = (v (next r), v r) then (-1 : ℝ)
          else 0
      have hδ_bal : ∀ i : Fin n, rbalance E δ i = 0 := by
        intro i
        simp only [rbalance_eq, δ]
        have hterm_eq : ∀ e : E,
            ((if e.1.1 = i then
                ∑ r : Fin d, if e.1 = (v r, v (next r)) then (1 : ℝ)
                  else if e.1 = (v (next r), v r) then (-1 : ℝ) else 0
              else 0) -
             (if e.1.2 = i then
                ∑ r : Fin d, if e.1 = (v r, v (next r)) then (1 : ℝ)
                  else if e.1 = (v (next r), v r) then (-1 : ℝ) else 0
              else 0)) =
            ∑ r : Fin d,
              ((if e.1.1 = i then
                  (if e.1 = (v r, v (next r)) then (1 : ℝ)
                   else if e.1 = (v (next r), v r) then (-1 : ℝ) else 0)
                else 0) -
               (if e.1.2 = i then
                  (if e.1 = (v r, v (next r)) then (1 : ℝ)
                   else if e.1 = (v (next r), v r) then (-1 : ℝ) else 0)
                else 0)) := by
          intro e
          by_cases h1 : e.1.1 = i <;> by_cases h2 : e.1.2 = i <;> simp [h1, h2, Finset.sum_sub_distrib]
        simp_rw [hterm_eq]
        rw [Finset.sum_comm]
        have hinner : ∀ r : Fin d,
            ∑ e : E,
              ((if e.1.1 = i then
                  (if e.1 = (v r, v (next r)) then (1 : ℝ)
                   else if e.1 = (v (next r), v r) then (-1 : ℝ) else 0)
                else 0) -
               (if e.1.2 = i then
                  (if e.1 = (v r, v (next r)) then (1 : ℝ)
                   else if e.1 = (v (next r), v r) then (-1 : ℝ) else 0)
                else 0)) =
            (if v r = i then (1 : ℝ) else 0) - (if v (next r) = i then (1 : ℝ) else 0) := by
          intro r
          have hne_vv : v r ≠ v (next r) := fun h => hnext_ne r (hv_inj h).symm
          have er_spec := hedgeOf r
          have honly : ∀ e : E, e ≠ edgeOf r →
              (if e.1 = (v r, v (next r)) then (1 : ℝ)
               else if e.1 = (v (next r), v r) then (-1 : ℝ) else 0) = 0 := by
            intro e hne
            split_ifs with h1 h2
            · exfalso; apply hne
              apply hadj_unique (u := v r) (v := v (next r))
              · exact Or.inl ⟨by rw [h1], by rw [h1]⟩
              · exact er_spec.2
            · exfalso; apply hne
              apply hadj_unique (u := v r) (v := v (next r))
              · exact Or.inr ⟨by rw [h2], by rw [h2]⟩
              · exact er_spec.2
            · rfl
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (edgeOf r))]
          have hzero : ∑ e ∈ Finset.univ.erase (edgeOf r),
              ((if e.1.1 = i then
                  (if e.1 = (v r, v (next r)) then (1 : ℝ)
                   else if e.1 = (v (next r), v r) then (-1 : ℝ) else 0)
                else 0) -
               (if e.1.2 = i then
                  (if e.1 = (v r, v (next r)) then (1 : ℝ)
                   else if e.1 = (v (next r), v r) then (-1 : ℝ) else 0)
                else 0)) = 0 := by
            apply Finset.sum_eq_zero
            intro e he
            rw [honly e (Finset.ne_of_mem_erase he)]
            simp
          rw [hzero, add_zero]
          rcases er_spec.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have heq : (edgeOf r).1 = (v r, v (next r)) := Prod.ext h1 h2
            simp only [heq, ↓reduceIte, h1, h2]
            try (split_ifs <;> ring)
          · have heq : (edgeOf r).1 = (v (next r), v r) := Prod.ext h1 h2
            have hne' : (v (next r), v r) ≠ (v r, v (next r)) := by
              intro h; exact hne_vv (congrArg Prod.fst h).symm
            simp only [heq, hne', ↓reduceIte, h1, h2]
            try (split_ifs <;> ring)
        simp_rw [hinner, Finset.sum_sub_distrib]
        have hbij : ∑ r : Fin d, (if v (next r) = i then (1 : ℝ) else 0) =
            ∑ r : Fin d, (if v r = i then (1 : ℝ) else 0) :=
          Fintype.sum_bijective next hnext_bij _ _ (fun _ => rfl)
        rw [hbij, sub_self]
      have hδ_vals : ∀ e : E, δ e = 0 ∨ δ e = 1 ∨ δ e = -1 := by
        intro e
        by_cases hex : ∃ r : Fin d, e.1 = (v r, v (next r)) ∨ e.1 = (v (next r), v r)
        · obtain ⟨r0, hr0⟩ := hex
          have huniq : ∀ r : Fin d, r ≠ r0 →
              (if e.1 = (v r, v (next r)) then (1 : ℝ)
               else if e.1 = (v (next r), v r) then (-1 : ℝ) else 0) = 0 := by
            intro r hne
            split_ifs with h1 h2
            · exfalso; apply hne
              have hf1 : e.1.1 = v r := by rw [h1]
              have hs1 : e.1.2 = v (next r) := by rw [h1]
              rcases hr0 with h0 | h0
              · have hf0 : e.1.1 = v r0 := by rw [h0]
                exact hv_inj (hf1.symm.trans hf0)
              · have hf0 : e.1.1 = v (next r0) := by rw [h0]
                have hs0 : e.1.2 = v r0 := by rw [h0]
                have ha1 : v r = v (next r0) := hf1.symm.trans hf0
                have ha2 : v (next r) = v r0 := hs1.symm.trans hs0
                exact (hnext2_ne r0 ((congrArg next (hv_inj ha1)).symm.trans (hv_inj ha2))).elim
            · exfalso; apply hne
              have hf2 : e.1.1 = v (next r) := by rw [h2]
              have hs2 : e.1.2 = v r := by rw [h2]
              rcases hr0 with h0 | h0
              · have hf0 : e.1.1 = v r0 := by rw [h0]
                have hs0 : e.1.2 = v (next r0) := by rw [h0]
                have ha1 : v (next r) = v r0 := hf2.symm.trans hf0
                have ha2 : v r = v (next r0) := hs2.symm.trans hs0
                exact (hnext2_ne r0 ((congrArg next (hv_inj ha2)).symm.trans (hv_inj ha1))).elim
              · have hs0 : e.1.2 = v r0 := by rw [h0]
                exact hv_inj (hs2.symm.trans hs0)
            · rfl
          have hsum : δ e =
              if e.1 = (v r0, v (next r0)) then (1 : ℝ)
              else if e.1 = (v (next r0), v r0) then (-1 : ℝ) else 0 := by
            unfold δ
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0)]
            have hz : ∑ r ∈ Finset.univ.erase r0,
                (if e.1 = (v r, v (next r)) then (1 : ℝ)
                 else if e.1 = (v (next r), v r) then (-1 : ℝ) else 0) = 0 :=
              Finset.sum_eq_zero (fun r hr => huniq r (Finset.ne_of_mem_erase hr))
            rw [hz, add_zero]
          rw [hsum]
          split_ifs <;> simp
        · left
          push_neg at hex
          unfold δ
          apply Finset.sum_eq_zero
          intro r _
          obtain ⟨h1, h2⟩ := hex r
          simp [h1, h2]
      have hδ_in_F : ∀ e : E, δ e ≠ 0 → e ∈ F := by
        intro e hne
        have hex : ∃ r : Fin d, e.1 = (v r, v (next r)) ∨ e.1 = (v (next r), v r) := by
          by_contra hnone
          push_neg at hnone
          apply hne
          unfold δ
          apply Finset.sum_eq_zero
          intro r _
          simp [(hnone r).1, (hnone r).2]
        obtain ⟨r, hr⟩ := hex
        have he_eq : e = edgeOf r := by
          apply hadj_unique (u := v r) (v := v (next r))
          · rcases hr with h1 | h2
            · exact Or.inl ⟨by rw [h1], by rw [h1]⟩
            · exact Or.inr ⟨by rw [h2], by rw [h2]⟩
          · exact (hedgeOf r).2
        rw [he_eq]
        exact (hedgeOf r).1
      have hδ_ne0 : ∃ e : E, δ e ≠ 0 := by
        let r0 : Fin d := ⟨0, hd_pos⟩
        refine ⟨edgeOf r0, ?_⟩
        have hne_vv : v r0 ≠ v (next r0) := fun h => hnext_ne r0 (hv_inj h).symm
        have hsum_other : ∀ r : Fin d, r ≠ r0 →
            (if (edgeOf r0).1 = (v r, v (next r)) then (1 : ℝ)
             else if (edgeOf r0).1 = (v (next r), v r) then (-1 : ℝ) else 0) = 0 := by
          intro r hne
          split_ifs with h1 h2
          · exfalso; apply hne
            have hf1 : (edgeOf r0).1.1 = v r := by rw [h1]
            have hs1 : (edgeOf r0).1.2 = v (next r) := by rw [h1]
            rcases (hedgeOf r0).2 with ⟨a0, b0⟩ | ⟨a0, b0⟩
            · exact hv_inj (hf1.symm.trans a0)
            · have ha1 : v r = v (next r0) := hf1.symm.trans a0
              have ha2 : v (next r) = v r0 := hs1.symm.trans b0
              exact (hnext2_ne r0 ((congrArg next (hv_inj ha1)).symm.trans (hv_inj ha2))).elim
          · exfalso; apply hne
            have hf2 : (edgeOf r0).1.1 = v (next r) := by rw [h2]
            have hs2 : (edgeOf r0).1.2 = v r := by rw [h2]
            rcases (hedgeOf r0).2 with ⟨a0, b0⟩ | ⟨a0, b0⟩
            · have ha1 : v (next r) = v r0 := hf2.symm.trans a0
              have ha2 : v r = v (next r0) := hs2.symm.trans b0
              exact (hnext2_ne r0 ((congrArg next (hv_inj ha2)).symm.trans (hv_inj ha1))).elim
            · exact hv_inj (hs2.symm.trans b0)
          · rfl
        have hval : δ (edgeOf r0) =
            if (edgeOf r0).1 = (v r0, v (next r0)) then (1 : ℝ)
            else if (edgeOf r0).1 = (v (next r0), v r0) then (-1 : ℝ) else 0 := by
          unfold δ
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r0)]
          have hz : ∑ r ∈ Finset.univ.erase r0,
              (if (edgeOf r0).1 = (v r, v (next r)) then (1 : ℝ)
               else if (edgeOf r0).1 = (v (next r), v r) then (-1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero (fun r hr => hsum_other r (Finset.ne_of_mem_erase hr))
          rw [hz, add_zero]
        rw [hval]
        rcases (hedgeOf r0).2 with ⟨a0, b0⟩ | ⟨a0, b0⟩
        · have heq : (edgeOf r0).1 = (v r0, v (next r0)) := Prod.ext a0 b0
          simp [heq]
        · have heq : (edgeOf r0).1 = (v (next r0), v r0) := Prod.ext a0 b0
          have hne' : (v (next r0), v r0) ≠ (v r0, v (next r0)) := by
            intro h; exact hne_vv (congrArg Prod.fst h).symm
          simp [heq, hne']
      let S : Finset E := Finset.univ.filter (fun e => δ e ≠ 0)
      have hSne : S.Nonempty := by
        obtain ⟨e, he⟩ := hδ_ne0
        exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩
      let stepPlus : E → ℝ := fun e =>
        if δ e = 1 then (Int.floor (y e) : ℝ) + 1 - y e else y e - (Int.floor (y e) : ℝ)
      let stepMinus : E → ℝ := fun e =>
        if δ e = 1 then y e - (Int.floor (y e) : ℝ) else (Int.floor (y e) : ℝ) + 1 - y e
      have hbounds : ∀ e ∈ S, (Int.floor (y e) : ℝ) < y e ∧ y e < (Int.floor (y e) : ℝ) + 1 := by
        intro e heS
        have heF : e ∈ F := hδ_in_F e (Finset.mem_filter.mp heS).2
        have hnot : ¬ ∃ z : ℤ, (z : ℝ) = y e := (fracEdges_mem_iff E y e).mp heF
        refine ⟨lt_of_le_of_ne (Int.floor_le (y e)) ?_, Int.lt_floor_add_one (y e)⟩
        intro heq
        exact hnot ⟨Int.floor (y e), heq⟩
      have hsp_pos : ∀ e ∈ S, 0 < stepPlus e := by
        intro e heS
        obtain ⟨h1, h2⟩ := hbounds e heS
        dsimp [stepPlus]; simp only [Int.fract] at *; split_ifs <;> linarith
      have hsm_pos : ∀ e ∈ S, 0 < stepMinus e := by
        intro e heS
        obtain ⟨h1, h2⟩ := hbounds e heS
        dsimp [stepMinus]; simp only [Int.fract] at *; split_ifs <;> linarith
      let tp : ℝ := S.inf' hSne stepPlus
      let tm : ℝ := S.inf' hSne stepMinus
      have htp_pos : 0 < tp := (Finset.lt_inf'_iff hSne).mpr hsp_pos
      have htm_pos : 0 < tm := (Finset.lt_inf'_iff hSne).mpr hsm_pos
      obtain ⟨ep, hepS, hep_eq⟩ := Finset.exists_mem_eq_inf' hSne stepPlus
      obtain ⟨em, hemS, hem_eq⟩ := Finset.exists_mem_eq_inf' hSne stepMinus
      have htp_le : ∀ e ∈ S, tp ≤ stepPlus e := fun e he => Finset.inf'_le stepPlus he
      have htm_le : ∀ e ∈ S, tm ≤ stepMinus e := fun e he => Finset.inf'_le stepMinus he
      let yp : E → ℝ := fun e => y e + tp * δ e
      let ym : E → ℝ := fun e => y e - tm * δ e
      have hyp_nn : ∀ e, 0 ≤ yp e := by
        intro e
        rcases hδ_vals e with h0 | h1 | hm1
        · simp [yp, h0, hy e]
        · dsimp [yp]; rw [h1, mul_one]; linarith [hy e, htp_pos]
        · have heS : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ e, by linarith⟩
          have hle := htp_le e heS
          dsimp [stepPlus] at hle
          have hne1 : δ e ≠ 1 := by linarith
          rw [if_neg hne1, Int.fract] at hle
          have hfl : (0 : ℝ) ≤ (Int.floor (y e) : ℝ) := by
            have : (0 : ℤ) ≤ Int.floor (y e) := Int.floor_nonneg.mpr (hy e)
            exact_mod_cast this
          dsimp [yp]; rw [hm1]; linarith
      have hym_nn : ∀ e, 0 ≤ ym e := by
        intro e
        rcases hδ_vals e with h0 | h1 | hm1
        · simp [ym, h0, hy e]
        · have heS : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ e, by linarith⟩
          have hle := htm_le e heS
          dsimp [stepMinus] at hle
          rw [if_pos h1, Int.fract] at hle
          have hfl : (0 : ℝ) ≤ (Int.floor (y e) : ℝ) := by
            have : (0 : ℤ) ≤ Int.floor (y e) := Int.floor_nonneg.mpr (hy e)
            exact_mod_cast this
          dsimp [ym]; rw [h1]; linarith
        · dsimp [ym]; rw [hm1]; linarith [hy e, htm_pos]
      have hyp_bal : ∀ i, rbalance E yp i = (b i : ℝ) := by
        intro i
        have : yp = fun e => y e + tp * δ e := rfl
        rw [this, rbalance_add, rbalance_smul, hδ_bal i, mul_zero, add_zero, hb i]
      have hym_bal : ∀ i, rbalance E ym i = (b i : ℝ) := by
        intro i
        have : ym = fun e => y e - tm * δ e := rfl
        rw [this, rbalance_sub, rbalance_smul, hδ_bal i, mul_zero, sub_zero, hb i]
      have hyp_sub : fracEdges E yp ⊆ F := by
        intro e he
        rw [fracEdges_mem_iff] at he
        by_cases hd0 : δ e = 0
        · refine (fracEdges_mem_iff E y e).mpr ?_
          intro ⟨z, hz⟩; apply he; exact ⟨z, by simp [yp, hd0, hz]⟩
        · exact hδ_in_F e hd0
      have hym_sub : fracEdges E ym ⊆ F := by
        intro e he
        rw [fracEdges_mem_iff] at he
        by_cases hd0 : δ e = 0
        · refine (fracEdges_mem_iff E y e).mpr ?_
          intro ⟨z, hz⟩; apply he; exact ⟨z, by simp [ym, hd0, hz]⟩
        · exact hδ_in_F e hd0
      have hep_not : ep ∉ fracEdges E yp := by
        rw [fracEdges_mem_iff]; push_neg
        have htp_eq : tp = stepPlus ep := hep_eq
        have hd_ne : δ ep ≠ 0 := (Finset.mem_filter.mp hepS).2
        rcases hδ_vals ep with h0 | h1 | hm1
        · exact absurd h0 hd_ne
        · refine ⟨Int.floor (y ep) + 1, ?_⟩
          dsimp [yp]; rw [htp_eq]; dsimp [stepPlus]; rw [if_pos h1, h1]; push_cast; ring
        · refine ⟨Int.floor (y ep), ?_⟩
          have hne1 : δ ep ≠ 1 := by linarith
          dsimp [yp]; rw [htp_eq]; dsimp [stepPlus]; rw [if_neg hne1, Int.fract, hm1]; ring
      have hem_not : em ∉ fracEdges E ym := by
        rw [fracEdges_mem_iff]; push_neg
        have htm_eq : tm = stepMinus em := hem_eq
        have hd_ne : δ em ≠ 0 := (Finset.mem_filter.mp hemS).2
        rcases hδ_vals em with h0 | h1 | hm1
        · exact absurd h0 hd_ne
        · refine ⟨Int.floor (y em), ?_⟩
          dsimp [ym]; rw [htm_eq]; dsimp [stepMinus]; rw [if_pos h1, Int.fract, h1]; ring
        · refine ⟨Int.floor (y em) + 1, ?_⟩
          have hne1 : δ em ≠ 1 := by linarith
          dsimp [ym]; rw [htm_eq]; dsimp [stepMinus]; rw [if_neg hne1, hm1]; push_cast; ring
      have hep_F : ep ∈ F := hδ_in_F ep (Finset.mem_filter.mp hepS).2
      have hem_F : em ∈ F := hδ_in_F em (Finset.mem_filter.mp hemS).2
      have hcard_p : (fracEdges E yp).card < m := by
        rw [← hm]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hyp_sub, fun h => hep_not (h ▸ hep_F)⟩)
      have hcard_m : (fracEdges E ym).card < m := by
        rw [← hm]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hym_sub, fun h => hem_not (h ▸ hem_F)⟩)
      obtain ⟨cp, hcp_nn, hcp_sum, hcp_eq⟩ := ih _ hcard_p yp rfl hyp_nn hyp_bal
      obtain ⟨cm, hcm_nn, hcm_sum, hcm_eq⟩ := ih _ hcard_m ym rfl hym_nn hym_bal
      have hden_pos : 0 < tp + tm := add_pos htp_pos htm_pos
      let wp : ℝ := tm / (tp + tm)
      let wm : ℝ := tp / (tp + tm)
      have hwp_nn : 0 ≤ wp := div_nonneg htm_pos.le hden_pos.le
      have hwm_nn : 0 ≤ wm := div_nonneg htp_pos.le hden_pos.le
      have hweights : wp + wm = 1 := by
        dsimp [wp, wm]; field_simp [hden_pos.ne']; ring
      refine ⟨fun f => wp * cp f + wm * cm f, fun f => add_nonneg (mul_nonneg hwp_nn (hcp_nn f)) (mul_nonneg hwm_nn (hcm_nn f)), ?_, ?_⟩
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hcp_sum, hcm_sum, mul_one, hweights]
      · ext e
        have he_comb : y e = wp * yp e + wm * ym e := by
          dsimp [wp, wm, yp, ym]
          field_simp [hden_pos.ne']
          ring
        rw [he_comb]
        have hpe := congrFun hcp_eq e
        have hme := congrFun hcm_eq e
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hpe hme ⊢
        rw [hpe, hme]
        simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem mem_flowCone_iff (hE : ∀ e ∈ E, e.1 < e.2) (t : ℝ) (x : E → ℝ) :
    (t, x) ∈ flowCone E b ↔ 0 ≤ t ∧ (∀ e, 0 ≤ x e) ∧ (∀ i, rbalance E x i = t * (b i : ℝ)) := by
  constructor
  · rintro ⟨c, hc, hwc⟩
    have ht : t = ∑ f : F1 E b, c f := by
      have h1 := congrArg Prod.fst hwc
      simpa [fvec, Prod.fst_sum] using h1
    have hx : x = ∑ f : F1 E b, c f • (fun e => ((f.1 e).val : ℝ)) := by
      have h2 := congrArg Prod.snd hwc
      simpa [fvec, Prod.snd_sum] using h2
    refine ⟨ht ▸ Finset.sum_nonneg (fun f _ => hc f), fun e => ?_, fun i => ?_⟩
    · rw [hx]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg (fun f _ => mul_nonneg (hc f) (Nat.cast_nonneg _))
    · have hx_fun : x = fun e => ∑ f : F1 E b, c f * ((f.1 e).val : ℝ) := by
        ext e; rw [hx]; simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hx_fun, rbalance_sum]
      simp_rw [rbalance_smul, rbalance_of_nat]
      have hfbal : ∀ f : F1 E b, (balance E (fun e => (f.1 e).val) i : ℝ) = (b i : ℝ) := by
        intro f
        have := (mem_flows_iff E b 1 f.1).mp f.2 i
        simp only [Nat.cast_one, one_mul] at this
        exact_mod_cast this
      simp_rw [hfbal, ← Finset.sum_mul, ht]
  · rintro ⟨ht, hx, hbal⟩
    rcases eq_or_lt_of_le ht with ht0 | htpos
    · subst ht0
      have hx0 : ∀ e, x e = 0 := rbalance_zero_eq_zero E hE x hx (fun i => by simpa using hbal i)
      refine ⟨fun _ => 0, fun _ => le_rfl, ?_⟩
      ext e <;> simp [hx0]
    · let y : E → ℝ := fun e => t⁻¹ * x e
      have hy_nn : ∀ e, 0 ≤ y e := fun e => mul_nonneg (inv_nonneg.mpr htpos.le) (hx e)
      have hy_bal : ∀ i, rbalance E y i = (b i : ℝ) := by
        intro i
        dsimp [y]
        rw [rbalance_smul, hbal i, ← mul_assoc, inv_mul_cancel₀ htpos.ne', one_mul]
      obtain ⟨c, hc_nn, hc_sum, hc_eq⟩ := polytope_mem_convexHull E b hE y hy_nn hy_bal
      refine ⟨fun f => t * c f, fun f => mul_nonneg htpos.le (hc_nn f), ?_⟩
      ext e
      · simp only [fvec, Prod.fst_sum, Prod.smul_fst, smul_eq_mul, mul_one]
        rw [← Finset.mul_sum]
        change t = t * ∑ f : F1 E b, c f
        rw [hc_sum, mul_one]
      · have hce := congrFun hc_eq e
        have hxe : x e = t * y e := by dsimp [y]; field_simp [htpos.ne']
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, fvec, Prod.snd_sum, Prod.smul_snd] at hce ⊢
        rw [hxe, hce, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro f _; ring

end partA

end general

noncomputable section partB

section cone_vanishing
variable {ι W : Type*} [Fintype ι] [DecidableEq ι]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T2Space W]
  [ContinuousAdd W] [ContinuousSMul ℝ W]
variable (v : ι → W) (π : W →ₗ[ℝ] ℝ)

def cone : Set W :=
  { w | ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ w = ∑ i : ι, c i • v i }

def openCone (U : Finset ι) : Set W :=
  { w | ∃ c : U → ℝ, (∀ i : U, 0 < c i) ∧ w = ∑ i : U, c i • v i.1 }

def iterDiff (S : Finset ι) (g : W → ℤ) (w : W) : ℤ :=
  ∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card * g (w - ∑ i ∈ T, v i)

theorem iterDiff_empty (g : W → ℤ) (w : W) : iterDiff v ∅ g w = g w := by
  simp [iterDiff]

theorem iterDiff_insert {a : ι} {S : Finset ι} (ha : a ∉ S) (g : W → ℤ) (w : W) :
    iterDiff v (insert a S) g w = iterDiff v S g w - iterDiff v S g (w - v a) := by
  classical
  unfold iterDiff
  rw [Finset.powerset_insert, Finset.sum_union]
  · have himg : ∑ T ∈ S.powerset.image (insert a), (-1 : ℤ) ^ T.card * g (w - ∑ i ∈ T, v i) =
        - ∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card * g (w - v a - ∑ i ∈ T, v i) := by
      rw [Finset.sum_image]
      · rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro T hT
        have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
        rw [Finset.card_insert_of_notMem haT, Finset.sum_insert haT, pow_succ]
        have hsub : w - (v a + ∑ i ∈ T, v i) = w - v a - ∑ i ∈ T, v i := by abel
        rw [hsub]
        ring
      · intro T1 hT1 T2 hT2 heq
        have h1 : a ∉ T1 := fun h => ha (Finset.mem_powerset.mp hT1 h)
        have h2 : a ∉ T2 := fun h => ha (Finset.mem_powerset.mp hT2 h)
        have := congrArg (fun X => Finset.erase X a) heq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
    rw [himg]; ring
  · rw [Finset.disjoint_left]
    intro T hT1 hT2
    rw [Finset.mem_image] at hT2
    obtain ⟨T', _, rfl⟩ := hT2
    exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a T'))

theorem iterDiff_sum {κ : Type*} (A : Finset κ) (S : Finset ι) (G : κ → W → ℤ) (w : W) :
    iterDiff v S (fun x => ∑ u ∈ A, G u x) w = ∑ u ∈ A, iterDiff v S (G u) w := by
  unfold iterDiff
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem iterDiff_union {A B : Finset ι} (hAB : Disjoint A B) (g : W → ℤ) (w : W) :
    iterDiff v (A ∪ B) g w = iterDiff v B (iterDiff v A g) w := by
  induction B using Finset.induction_on generalizing w with
  | empty => simp [iterDiff_empty]
  | insert a B ha ih =>
    have haA : a ∉ A := Finset.disjoint_right.mp hAB (Finset.mem_insert_self a B)
    have haAB : a ∉ A ∪ B := Finset.notMem_union.mpr ⟨haA, ha⟩
    have hAB' : Disjoint A B := Finset.disjoint_of_subset_right (Finset.subset_insert a B) hAB
    rw [Finset.union_insert, iterDiff_insert v haAB, ih hAB' w, ih hAB' (w - v a),
      ← iterDiff_insert v ha]

theorem iterDiff_eq_zero_of_support (hπ : ∀ i, π (v i) = 1)
    (g : W → ℤ) (M : ℝ) (hg : ∀ w, M < π w → g w = 0) :
    ∀ (S : Finset ι) (w : W), M + (S.card : ℝ) < π w → iterDiff v S g w = 0 := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro w hw
    rw [iterDiff_empty]
    apply hg
    simpa using hw
  | insert a S ha ih =>
    intro w hw
    rw [iterDiff_insert v ha]
    have hcard : ((insert a S).card : ℝ) = (S.card : ℝ) + 1 := by
      rw [Finset.card_insert_of_notMem ha]; push_cast; ring
    have hw1 : M + (S.card : ℝ) < π w := by linarith
    have hw2 : M + (S.card : ℝ) < π (w - v a) := by
      rw [map_sub, hπ a]; linarith
    rw [ih w hw1, ih (w - v a) hw2, sub_zero]

open Classical in
theorem iterDiff_openCone_eq_zero (hπ : ∀ i, π (v i) = 1)
    (U : Finset ι) (hU : LinearIndependent ℝ (fun i : U => v i.1))
    (w : W) (hw : (U.card : ℝ) < π w) :
    iterDiff v U (fun x => if x ∈ openCone v U then (1 : ℤ) else 0) w = 0 := by
  by_cases hspan : ∃ c : U → ℝ, w = ∑ i : U, c i • v i.1
  · obtain ⟨c, hwc⟩ := hspan
    have hsum_c : ∑ i : U, c i = π w := by
      rw [hwc, map_sum]
      simp_rw [map_smul, hπ, smul_eq_mul, mul_one]
    have hsum_lt : ∑ _ : U, (1 : ℝ) < ∑ i : U, c i := by
      rw [hsum_c]
      simpa using hw
    obtain ⟨i0, _, hi0⟩ := Finset.exists_lt_of_sum_lt hsum_lt
    have hUeq : U = insert i0.1 (U.erase i0.1) := (Finset.insert_erase i0.2).symm
    nth_rw 1 [hUeq]
    rw [iterDiff_insert v (Finset.notMem_erase i0.1 U)]
    suffices hmatch : ∀ T ∈ (U.erase i0.1).powerset,
        (w - ∑ i ∈ T, v i ∈ openCone v U ↔ w - v i0.1 - ∑ i ∈ T, v i ∈ openCone v U) by
      have heq : iterDiff v (U.erase i0.1) (fun x => if x ∈ openCone v U then (1 : ℤ) else 0) w =
          iterDiff v (U.erase i0.1) (fun x => if x ∈ openCone v U then (1 : ℤ) else 0) (w - v i0.1) := by
        unfold iterDiff
        apply Finset.sum_congr rfl
        intro T hT
        have := hmatch T hT
        simp [this]
      rw [heq, sub_self]
    intro T hT
    have hTU : T ⊆ U := Finset.Subset.trans (Finset.mem_powerset.mp hT) (Finset.erase_subset i0.1 U)
    have hi0T : i0.1 ∉ T := fun h => Finset.notMem_erase i0.1 U (Finset.mem_powerset.mp hT h)
    have hsumT : ∑ i ∈ T, v i = ∑ i : U, (if i.1 ∈ T then (1 : ℝ) else 0) • v i.1 := by
      symm
      rw [Finset.sum_coe_sort U (fun x => (if x ∈ T then (1 : ℝ) else 0) • v x)]
      simp only [ite_smul, one_smul, zero_smul, ← Finset.sum_filter]
      have hfilt : U.filter (fun x => x ∈ T) = T := by
        ext x; simp only [Finset.mem_filter]; exact ⟨fun hx => hx.2, fun hx => ⟨hTU hx, hx⟩⟩
      rw [hfilt]
    have hvi0 : v i0.1 = ∑ i : U, (if i = i0 then (1 : ℝ) else 0) • v i.1 := by
      simp
    have hw1 : w - ∑ i ∈ T, v i = ∑ i : U, (c i - (if i.1 ∈ T then 1 else 0)) • v i.1 := by
      rw [hwc, hsumT, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; rw [sub_smul]
    have hw2 : w - v i0.1 - ∑ i ∈ T, v i =
        ∑ i : U, (c i - (if i = i0 then 1 else 0) - (if i.1 ∈ T then 1 else 0)) • v i.1 := by
      rw [hwc, hvi0, hsumT, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; rw [sub_smul, sub_smul]
    have huniq : ∀ d1 d2 : U → ℝ,
        (∑ i : U, d1 i • v i.1 = ∑ i : U, d2 i • v i.1) → d1 = d2 := by
      intro d1 d2 hd
      have hdiff : ∑ i : U, (d1 i - d2 i) • v i.1 = 0 := by
        simp_rw [sub_smul, Finset.sum_sub_distrib, hd, sub_self]
      have h0 := Fintype.linearIndependent_iff.mp hU (fun i => d1 i - d2 i) hdiff
      ext i; exact sub_eq_zero.mp (h0 i)
    constructor
    · rintro ⟨d, hd_pos, hwd⟩
      refine ⟨fun i => d i - (if i = i0 then 1 else 0), fun i => ?_, ?_⟩
      · have hd_eq := huniq _ _ (hw1.symm.trans hwd)
        have hdi : d i = c i - (if i.1 ∈ T then 1 else 0) := (congrFun hd_eq i).symm
        dsimp only
        rw [hdi]
        by_cases hi : i = i0
        · subst hi; simp [hi0T]; linarith
        · simp [hi]; have := hd_pos i; linarith [hdi]
      · rw [hw2]
        have hd_eq := huniq _ _ (hw1.symm.trans hwd)
        apply Finset.sum_congr rfl
        intro i _
        have hdi : d i = c i - (if i.1 ∈ T then 1 else 0) := (congrFun hd_eq i).symm
        dsimp only
        rw [hdi]; congr 1; ring
    · rintro ⟨d, hd_pos, hwd⟩
      refine ⟨fun i => d i + (if i = i0 then 1 else 0), fun i => ?_, ?_⟩
      · dsimp only; split_ifs <;> linarith [hd_pos i]
      · rw [hw1]
        have hd_eq := huniq _ _ (hw2.symm.trans hwd)
        apply Finset.sum_congr rfl
        intro i _
        have hdi : d i = c i - (if i = i0 then 1 else 0) - (if i.1 ∈ T then 1 else 0) := (congrFun hd_eq i).symm
        dsimp only
        rw [hdi]; congr 1; ring
  · unfold iterDiff
    apply Finset.sum_eq_zero
    intro T hT
    have hnot : w - ∑ i ∈ T, v i ∉ openCone v U := by
      rintro ⟨d, _, hwd⟩
      apply hspan
      have hTU : T ⊆ U := Finset.mem_powerset.mp hT
      have hsumT : ∑ i ∈ T, v i = ∑ i : U, (if i.1 ∈ T then (1 : ℝ) else 0) • v i.1 := by
        symm
        rw [Finset.sum_coe_sort U (fun x => (if x ∈ T then (1 : ℝ) else 0) • v x)]
        simp only [ite_smul, one_smul, zero_smul, ← Finset.sum_filter]
        have hfilt : U.filter (fun x => x ∈ T) = T := by
          ext x; simp only [Finset.mem_filter]; exact ⟨fun hx => hx.2, fun hx => ⟨hTU hx, hx⟩⟩
        rw [hfilt]
      refine ⟨fun i => d i + (if i.1 ∈ T then 1 else 0), ?_⟩
      calc w = (w - ∑ i ∈ T, v i) + ∑ i ∈ T, v i := by abel
        _ = (∑ i : U, d i • v i.1) + ∑ i : U, (if i.1 ∈ T then (1 : ℝ) else 0) • v i.1 := by rw [hwd, hsumT]
        _ = ∑ i : U, (d i + (if i.1 ∈ T then 1 else 0)) • v i.1 := by
            rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; rw [add_smul]
    simp [hnot]

theorem exists_generic_cost :
    ∃ cost : ι → ℝ, ∀ (U : Finset ι) (j : ι), j ∉ U →
      LinearIndependent ℝ (fun i : U => v i.1) →
      ∀ β : U → ℝ, v j = ∑ i : U, β i • v i.1 →
        cost j ≠ ∑ i : U, β i * cost i.1 := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let P (p : Finset ι × ι) : Prop :=
    p.2 ∉ p.1 ∧ LinearIndependent ℝ (fun i : p.1 => v i.1) ∧
      ∃ β : p.1 → ℝ, v p.2 = ∑ i : p.1, β i • v i.1
  let poly : Finset ι × ι → Polynomial ℝ := fun p =>
    if hp : P p then
      let β := Classical.choose hp.2.2
      Polynomial.X ^ (e p.2).val - ∑ i : p.1, Polynomial.C (β i) * Polynomial.X ^ (e i.1).val
    else 1
  have hpoly_ne : ∀ p, poly p ≠ 0 := by
    intro p
    dsimp [poly]
    split_ifs with hp
    · intro h0
      set β := Classical.choose hp.2.2
      change (Polynomial.X ^ (e p.2).val - ∑ i ∈ p.1.attach, Polynomial.C (β i) * Polynomial.X ^ (e i.1).val) = 0 at h0
      have hcoeff := congrArg (fun f : Polynomial ℝ => f.coeff (e p.2).val) h0
      rw [Polynomial.coeff_zero, Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_pos rfl,
        Polynomial.finsetSum_coeff] at hcoeff
      have hsum0 : ∑ i ∈ p.1.attach, (Polynomial.C (β i) *
          Polynomial.X ^ (e i.1).val).coeff (e p.2).val = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [Polynomial.coeff_C_mul_X_pow, if_neg]
        intro heq
        exact hp.1 (e.injective (Fin.ext heq) ▸ i.2)
      rw [hsum0, sub_zero] at hcoeff
      norm_num at hcoeff
    · exact one_ne_zero
  let bad : Finset ℝ := Finset.univ.biUnion (fun p => (poly p).roots.toFinset)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨fun i => t ^ (e i).val, ?_⟩
  intro U j hj hU β hvj
  have hp : P (U, j) := ⟨hj, hU, β, hvj⟩
  let β0 := Classical.choose hp.2.2
  have hβ_eq : β0 = β := by
    have hspec : v j = ∑ i : U, β0 i • v i.1 := Classical.choose_spec hp.2.2
    have hdiff : ∑ i : U, (β0 i - β i) • v i.1 = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, ← hspec, ← hvj, sub_self]
    have h0 := Fintype.linearIndependent_iff.mp hU _ hdiff
    ext i; exact sub_eq_zero.mp (h0 i)
  have hnotroot : Polynomial.eval t (poly (U, j)) ≠ 0 := by
    intro hr
    apply ht
    rw [Finset.mem_biUnion]
    refine ⟨(U, j), Finset.mem_univ _, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hpoly_ne (U, j)), Polynomial.IsRoot]
    exact hr
  dsimp [poly] at hnotroot
  rw [dif_pos hp] at hnotroot
  change ¬Polynomial.eval t (Polynomial.X ^ (e j).val - ∑ i ∈ U.attach, Polynomial.C (β0 i) * Polynomial.X ^ (e i.1).val) = 0 at hnotroot
  rw [hβ_eq, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_finsetSum] at hnotroot
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hnotroot
  exact sub_ne_zero.mp hnotroot

open Classical in
theorem iterDiff_cone_eq_zero (hπ : ∀ i, π (v i) = 1)
    (w : W) (hw : (Fintype.card ι : ℝ) < π w) :
    iterDiff v Finset.univ (fun x => if x ∈ cone v then (1 : ℤ) else 0) w = 0 := by
  obtain ⟨cost, hcost⟩ := exists_generic_cost v
  let L : (ι → ℝ) → ℝ := fun c => ∑ i : ι, cost i * c i
  let R : W → Set (ι → ℝ) := fun x => { c | (∀ i, 0 ≤ c i) ∧ ∑ i : ι, c i • v i = x }
  have hL_cont : Continuous L :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i))
  have hR_compact : ∀ x : W, IsCompact (R x) := by
    intro x
    let B : Set (ι → ℝ) := Set.pi Set.univ (fun _ => Set.Icc 0 (max 0 (π x)))
    have hB : IsCompact B := isCompact_univ_pi (fun _ => isCompact_Icc)
    have hsub : R x ⊆ B := by
      intro c ⟨hc_nn, hc_sum⟩ i _
      have hsum_pi : ∑ j : ι, c j = π x := by
        rw [← hc_sum, map_sum]
        simp_rw [map_smul, hπ, smul_eq_mul, mul_one]
      have hle : c i ≤ π x := hsum_pi ▸ Finset.single_le_sum (fun j _ => hc_nn j) (Finset.mem_univ i)
      exact ⟨hc_nn i, le_trans hle (le_max_right _ _)⟩
    have hclosed : IsClosed (R x) := by
      change IsClosed ({ c : ι → ℝ | ∀ i, 0 ≤ c i } ∩ { c : ι → ℝ | ∑ i : ι, c i • v i = x })
      apply IsClosed.inter
      · have : { c : ι → ℝ | ∀ i, 0 ≤ c i } = ⋂ i : ι, { c : ι → ℝ | 0 ≤ c i } := by
          ext c; simp
        rw [this]
        exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
      · exact isClosed_eq
          (continuous_finsetSum _ (fun i _ => (continuous_apply i).smul continuous_const))
          continuous_const
    exact IsCompact.of_isClosed_subset hB hclosed hsub
  have hmin_li : ∀ (x : W) (c : ι → ℝ), c ∈ R x → IsMinOn L (R x) c →
      LinearIndependent ℝ (fun i : Finset.univ.filter (fun i => c i ≠ 0) => v i.1) := by
    intro x c ⟨hc_nn, hc_sum⟩ hc_min
    set S := Finset.univ.filter (fun i => c i ≠ 0)
    by_contra hdep
    let D := S.powerset.filter (fun I : Finset ι => ¬ LinearIndependent ℝ (fun i : I => v i.1))
    have hSne : D.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hdep⟩⟩
    obtain ⟨I, hID, hImin⟩ := Finset.exists_min_image D Finset.card hSne
    have hI_sub : I ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hID).1
    have hI_dep : ¬ LinearIndependent ℝ (fun i : I => v i.1) := (Finset.mem_filter.mp hID).2
    have hI_ne : I.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hI_dep
      rw [hempty]
      exact linearIndependent_empty_type
    obtain ⟨j, hjI⟩ := hI_ne
    let U := I.erase j
    have hU_card : U.card < I.card := Finset.card_erase_lt_of_mem hjI
    have hU_li : LinearIndependent ℝ (fun i : U => v i.1) := by
      by_contra hU_dep
      have hU_D : U ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.erase_subset j I) hI_sub), hU_dep⟩
      exact Nat.not_lt.mpr (hImin U hU_D) hU_card
    have hex : ∃ g : I → ℝ, (∑ i : I, g i • v i.1 = 0) ∧ ∃ k : I, g k ≠ 0 := by
      by_contra hnone
      apply hI_dep
      rw [Fintype.linearIndependent_iff]
      intro g hg k
      by_contra hgk
      exact hnone ⟨g, hg, k, hgk⟩
    obtain ⟨g, hg_sum, k, hgk⟩ := hex
    have hgj : g ⟨j, hjI⟩ ≠ 0 := by
      intro h0
      let gU : U → ℝ := fun i => g ⟨i.1, Finset.mem_of_mem_erase i.2⟩
      let gext : ι → ℝ := fun x => if hx : x ∈ I then g ⟨x, hx⟩ else 0
      have hsplitI : ∑ i : I, g i • v i.1 = g ⟨j, hjI⟩ • v j + ∑ i : U, gU i • v i.1 := by
        have hL : ∑ i : I, g i • v i.1 = ∑ x ∈ I, gext x • v x := by
          rw [← Finset.sum_coe_sort I (fun x => gext x • v x)]
          apply Finset.sum_congr rfl; intro i _; simp [gext, i.2]
        have hR : ∑ x ∈ U, gext x • v x = ∑ i : U, gU i • v i.1 := by
          rw [← Finset.sum_coe_sort U (fun x => gext x • v x)]
          apply Finset.sum_congr rfl; intro i _; simp [gext, gU, Finset.mem_of_mem_erase i.2]
        rw [hL, ← Finset.add_sum_erase I (fun x => gext x • v x) hjI, hR]
        simp [gext, hjI]
      have hgU_sum : ∑ i : U, gU i • v i.1 = 0 := by
        have h1 := hsplitI
        rw [h0, zero_smul, zero_add] at h1
        exact h1.symm.trans hg_sum
      have hgU0 := Fintype.linearIndependent_iff.mp hU_li gU hgU_sum
      apply hgk
      by_cases hkj : k = ⟨j, hjI⟩
      · rw [hkj]; exact h0
      · have hkU : k.1 ∈ U := Finset.mem_erase.mpr ⟨fun h => hkj (Subtype.ext h), k.2⟩
        exact hgU0 ⟨k.1, hkU⟩
    let β : U → ℝ := fun i => -(g ⟨i.1, Finset.mem_of_mem_erase i.2⟩ / g ⟨j, hjI⟩)
    have hvj : v j = ∑ i : U, β i • v i.1 := by
      let gext : ι → ℝ := fun x => if hx : x ∈ I then g ⟨x, hx⟩ else 0
      have hsplit : g ⟨j, hjI⟩ • v j + ∑ i : U, g ⟨i.1, Finset.mem_of_mem_erase i.2⟩ • v i.1 = 0 := by
        have hL : ∑ i : I, g i • v i.1 = ∑ x ∈ I, gext x • v x := by
          rw [← Finset.sum_coe_sort I (fun x => gext x • v x)]
          apply Finset.sum_congr rfl; intro i _; simp [gext, i.2]
        have hR : ∑ x ∈ U, gext x • v x = ∑ i : U, g ⟨i.1, Finset.mem_of_mem_erase i.2⟩ • v i.1 := by
          rw [← Finset.sum_coe_sort U (fun x => gext x • v x)]
          apply Finset.sum_congr rfl; intro i _; simp [gext, Finset.mem_of_mem_erase i.2]
        rw [← hg_sum, hL, ← Finset.add_sum_erase I (fun x => gext x • v x) hjI, hR]
        simp [gext, hjI]
      have hmul : g ⟨j, hjI⟩ • v j = ∑ i : U, (-g ⟨i.1, Finset.mem_of_mem_erase i.2⟩) • v i.1 := by
        simp_rw [neg_smul, Finset.sum_neg_distrib]
        exact eq_neg_of_add_eq_zero_left hsplit
      have hinv := congrArg (fun z : W => (g ⟨j, hjI⟩)⁻¹ • z) hmul
      dsimp at hinv
      rw [smul_smul, inv_mul_cancel₀ hgj, one_smul, Finset.smul_sum] at hinv
      rw [hinv]
      apply Finset.sum_congr rfl; intro i _
      rw [smul_smul]; congr 1; dsimp [β]; ring
    let α : ι → ℝ := fun i =>
      if i = j then 1 else if hi : i ∈ U then -β ⟨i, hi⟩ else 0
    have hα_supp : ∀ i, i ∉ S → α i = 0 := by
      intro i hiS
      dsimp [α]
      split_ifs with h1 h2
      · subst h1; exact absurd (hI_sub hjI) hiS
      · exact absurd (hI_sub (Finset.mem_of_mem_erase h2)) hiS
      · rfl
    have hα_sum : ∑ i : ι, α i • v i = 0 := by
      have hsplit : ∑ i : ι, α i • v i = v j - ∑ i : U, β i • v i.1 := by
        have hI_sub_univ : I ⊆ Finset.univ := Finset.subset_univ I
        have hzero : ∀ i ∈ Finset.univ \ I, α i • v i = 0 := by
          intro i hi
          rw [Finset.mem_sdiff] at hi
          dsimp [α]
          have h1 : i ≠ j := fun h => hi.2 (h ▸ hjI)
          have h2 : i ∉ U := fun h => hi.2 (Finset.mem_of_mem_erase h)
          rw [if_neg h1, dif_neg h2, zero_smul]
        rw [← Finset.sum_sdiff hI_sub_univ, Finset.sum_eq_zero hzero, zero_add,
          ← Finset.add_sum_erase I _ hjI]
        have hj_term : α j • v j = v j := by dsimp [α]; rw [if_pos rfl, one_smul]
        rw [hj_term, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        rw [← Finset.sum_coe_sort U (fun i => α i • v i)]
        apply Finset.sum_congr rfl
        intro i _
        have hne : i.1 ≠ j := (Finset.mem_erase.mp i.2).1
        simp [α, hne, i.2, neg_smul]
      rw [hsplit, hvj, sub_self]
    have hLα_ne : L α ≠ 0 := by
      have hLα : L α = cost j - ∑ i : U, β i * cost i.1 := by
        unfold L
        have hzero : ∀ i ∈ Finset.univ \ I, cost i * α i = 0 := by
          intro i hi
          rw [Finset.mem_sdiff] at hi
          dsimp [α]
          have h1 : i ≠ j := fun h => hi.2 (h ▸ hjI)
          have h2 : i ∉ U := fun h => hi.2 (Finset.mem_of_mem_erase h)
          rw [if_neg h1, dif_neg h2, mul_zero]
        rw [← Finset.sum_sdiff (Finset.subset_univ I), Finset.sum_eq_zero hzero, zero_add,
          ← Finset.add_sum_erase I _ hjI]
        have hj_term : cost j * α j = cost j := by dsimp [α]; rw [if_pos rfl, mul_one]
        rw [hj_term, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        rw [← Finset.sum_coe_sort U (fun i => cost i * α i)]
        apply Finset.sum_congr rfl
        intro i _
        have hne : i.1 ≠ j := (Finset.mem_erase.mp i.2).1
        simp [α, hne, i.2]; ring
      rw [hLα]
      exact sub_ne_zero.mpr (hcost U j (Finset.notMem_erase j I) hU_li β hvj)
    let γ : ι → ℝ := fun i => if 0 < L α then α i else -α i
    have hγ_supp : ∀ i, i ∉ S → γ i = 0 := by
      intro i hi; dsimp [γ]; split_ifs <;> simp [hα_supp i hi]
    have hγ_sum : ∑ i : ι, γ i • v i = 0 := by
      dsimp [γ]; split_ifs
      · exact hα_sum
      · simp_rw [neg_smul, Finset.sum_neg_distrib, hα_sum, neg_zero]
    have hLγ_pos : 0 < L γ := by
      have hLneg : L (fun i => -α i) = -L α := by
        unfold L; simp_rw [mul_neg, Finset.sum_neg_distrib]
      dsimp [γ]; split_ifs with hpos
      · exact hpos
      · rw [hLneg]; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hpos) hLα_ne)
    have hSne_S : S.Nonempty := ⟨j, hI_sub hjI⟩
    let m : ℝ := S.inf' hSne_S c
    have hm_pos : 0 < m := by
      rw [Finset.lt_inf'_iff]
      intro i hi
      have hne0 : c i ≠ 0 := (Finset.mem_filter.mp hi).2
      exact lt_of_le_of_ne (hc_nn i) hne0.symm
    let denom : ℝ := 1 + ∑ i : ι, |γ i|
    have hdenom_pos : 0 < denom := by
      have : 0 ≤ ∑ i : ι, |γ i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
      linarith
    let ε : ℝ := m / denom
    have hε_pos : 0 < ε := div_pos hm_pos hdenom_pos
    let c' : ι → ℝ := fun i => c i - ε * γ i
    have hc'_nn : ∀ i, 0 ≤ c' i := by
      intro i
      by_cases hiS : i ∈ S
      · have hle_m : m ≤ c i := Finset.inf'_le c hiS
        have hγ_le : |γ i| ≤ ∑ k : ι, |γ k| := Finset.single_le_sum (fun k _ => abs_nonneg (γ k)) (Finset.mem_univ i)
        have hγ_lt : |γ i| < denom := by linarith
        have h1 : ε * |γ i| ≤ m := by
          dsimp [ε]
          rw [div_mul_eq_mul_div, div_le_iff₀ hdenom_pos]
          exact mul_le_mul_of_nonneg_left hγ_lt.le hm_pos.le
        have h2 : ε * γ i ≤ ε * |γ i| := mul_le_mul_of_nonneg_left (le_abs_self _) hε_pos.le
        dsimp [c']; linarith
      · rw [show c' i = c i - ε * 0 from by dsimp [c']; rw [hγ_supp i hiS]]
        simp [hc_nn i]
    have hc'_sum : ∑ i : ι, c' i • v i = x := by
      dsimp [c']
      simp_rw [sub_smul, Finset.sum_sub_distrib, hc_sum, ← smul_smul, ← Finset.smul_sum, hγ_sum, smul_zero, sub_zero]
    have hc'_R : c' ∈ R x := ⟨hc'_nn, hc'_sum⟩
    have hLc' : L c' < L c := by
      have : L c' = L c - ε * L γ := by
        unfold L; dsimp [c']
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [this]
      linarith [mul_pos hε_pos hLγ_pos]
    exact not_lt.mpr (hc_min hc'_R) hLc'
  have hmin_uniq : ∀ (x : W) (c1 c2 : ι → ℝ),
      c1 ∈ R x → IsMinOn L (R x) c1 → c2 ∈ R x → IsMinOn L (R x) c2 → c1 = c2 := by
    intro x c1 c2 hc1R hc1min hc2R hc2min
    have hL12 : L c1 = L c2 := le_antisymm (hc1min hc2R) (hc2min hc1R)
    let c3 : ι → ℝ := fun i => (c1 i + c2 i) / 2
    have hc3R : c3 ∈ R x := by
      refine ⟨fun i => div_nonneg (add_nonneg (hc1R.1 i) (hc2R.1 i)) (by norm_num), ?_⟩
      dsimp [c3]
      have : ∀ i, ((c1 i + c2 i) / 2) • v i = (1 / 2 : ℝ) • (c1 i • v i) + (1 / 2 : ℝ) • (c2 i • v i) := by
        intro i; rw [smul_smul, smul_smul, ← add_smul]; congr 1; ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.smul_sum, hc1R.2, hc2R.2, ← add_smul]
      norm_num
    have hLc3 : L c3 = L c1 := by
      unfold L; dsimp [c3]
      have : ∑ i : ι, cost i * ((c1 i + c2 i) / 2) = (L c1 + L c2) / 2 := by
        unfold L
        rw [← Finset.sum_add_distrib, Finset.sum_div]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [this, hL12]
      change (L c2 + L c2) / 2 = ∑ x : ι, cost x * c1 x
      rw [← hL12]; unfold L; ring
    have hc3min : IsMinOn L (R x) c3 := by
      intro d hd; rw [hLc3]; exact hc1min hd
    have hli3 := hmin_li x c3 hc3R hc3min
    let S3 := Finset.univ.filter (fun i => c3 i ≠ 0)
    have hsub1 : ∀ i, i ∉ S3 → c1 i = 0 ∧ c2 i = 0 := by
      intro i hi
      simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      dsimp [c3] at hi
      have h1 := hc1R.1 i; have h2 := hc2R.1 i
      constructor <;> linarith
    have hdiff_sum : ∑ i : S3, (c1 i.1 - c2 i.1) • v i.1 = 0 := by
      have h1 : ∑ i : S3, c1 i.1 • v i.1 = x := by
        rw [← hc1R.2, ← Finset.sum_sdiff (Finset.subset_univ S3)]
        have hz : ∑ i ∈ Finset.univ \ S3, c1 i • v i = 0 := by
          apply Finset.sum_eq_zero; intro i hi
          rw [(hsub1 i (Finset.mem_sdiff.mp hi).2).1, zero_smul]
        rw [hz, zero_add, Finset.sum_coe_sort S3 (fun i => c1 i • v i)]
      have h2 : ∑ i : S3, c2 i.1 • v i.1 = x := by
        rw [← hc2R.2, ← Finset.sum_sdiff (Finset.subset_univ S3)]
        have hz : ∑ i ∈ Finset.univ \ S3, c2 i • v i = 0 := by
          apply Finset.sum_eq_zero; intro i hi
          rw [(hsub1 i (Finset.mem_sdiff.mp hi).2).2, zero_smul]
        rw [hz, zero_add, Finset.sum_coe_sort S3 (fun i => c2 i • v i)]
      simp_rw [sub_smul, Finset.sum_sub_distrib, h1, h2, sub_self]
    have h0 := Fintype.linearIndependent_iff.mp hli3 _ hdiff_sum
    ext i
    by_cases hi : i ∈ S3
    · exact sub_eq_zero.mp (h0 ⟨i, hi⟩)
    · rw [(hsub1 i hi).1, (hsub1 i hi).2]
  let IsOpt : Finset ι → Prop := fun U =>
    LinearIndependent ℝ (fun i : U => v i.1) ∧
      ∃ c0 : ι → ℝ, (∀ i, i ∈ U → 0 < c0 i) ∧ (∀ i, i ∉ U → c0 i = 0) ∧
        IsMinOn L (R (∑ i : ι, c0 i • v i)) c0
  have hopt_persist : ∀ U : Finset ι, IsOpt U →
      ∀ c : ι → ℝ, (∀ i, i ∈ U → 0 < c i) → (∀ i, i ∉ U → c i = 0) →
        IsMinOn L (R (∑ i : ι, c i • v i)) c := by
    intro U ⟨_, c0, hc0_pos, hc0_zero, hc0_min⟩ c hc_pos hc_zero
    by_contra hnot
    simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_setOf_eq, not_forall, not_le] at hnot
    obtain ⟨c', hc'R, hLc'⟩ := hnot
    let δ : ι → ℝ := fun i => c' i - c i
    have hδ_sum : ∑ i : ι, δ i • v i = 0 := by
      dsimp [δ]; simp_rw [sub_smul, Finset.sum_sub_distrib, hc'R.2, sub_self]
    have hLδ : L δ < 0 := by
      have : L δ = L c' - L c := by
        unfold L; dsimp [δ]; simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [this]; linarith
    have hδ_nn : ∀ i, i ∉ U → 0 ≤ δ i := by
      intro i hi; dsimp [δ]; rw [hc_zero i hi, sub_zero]; exact hc'R.1 i
    let denom : ℝ := 1 + ∑ i : ι, |δ i|
    have hdenom_pos : 0 < denom := by
      have : 0 ≤ ∑ i : ι, |δ i| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
      linarith
    let m : ℝ := if hU : U.Nonempty then U.inf' hU c0 else 1
    have hm_pos : 0 < m := by
      dsimp [m]; split_ifs with hU
      · exact (Finset.lt_inf'_iff hU).mpr (fun i hi => hc0_pos i hi)
      · norm_num
    let ε : ℝ := m / denom
    have hε_pos : 0 < ε := div_pos hm_pos hdenom_pos
    let c0' : ι → ℝ := fun i => c0 i + ε * δ i
    have hc0'_nn : ∀ i, 0 ≤ c0' i := by
      intro i
      by_cases hiU : i ∈ U
      · have hU_ne : U.Nonempty := ⟨i, hiU⟩
        have hm_eq : m = U.inf' hU_ne c0 := by dsimp [m]; rw [dif_pos hU_ne]
        have hle_m : m ≤ c0 i := hm_eq ▸ Finset.inf'_le c0 hiU
        have hδ_lt : |δ i| < denom := by
          have := Finset.single_le_sum (fun k _ => abs_nonneg (δ k)) (Finset.mem_univ i)
          linarith
        have h1 : ε * |δ i| ≤ m := by
          dsimp [ε]; rw [div_mul_eq_mul_div, div_le_iff₀ hdenom_pos]
          exact mul_le_mul_of_nonneg_left hδ_lt.le hm_pos.le
        have h2 : -ε * δ i ≤ ε * |δ i| := by
          have := neg_le_abs (δ i)
          linarith [mul_le_mul_of_nonneg_left this hε_pos.le]
        dsimp [c0']; linarith
      · have h0 : c0 i = 0 := hc0_zero i hiU
        dsimp [c0']; rw [h0, zero_add]
        exact mul_nonneg hε_pos.le (hδ_nn i hiU)
    have hc0'_sum : ∑ i : ι, c0' i • v i = ∑ i : ι, c0 i • v i := by
      dsimp [c0']
      simp_rw [add_smul, Finset.sum_add_distrib, ← smul_smul, ← Finset.smul_sum, hδ_sum, smul_zero, add_zero]
    have hLc0' : L c0' < L c0 := by
      have : L c0' = L c0 + ε * L δ := by
        unfold L; dsimp [c0']
        simp_rw [mul_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [this]
      linarith [mul_neg_of_pos_of_neg hε_pos hLδ]
    exact not_lt.mpr (hc0_min ⟨hc0'_nn, hc0'_sum⟩) hLc0'
  let OptSet : Finset (Finset ι) := Finset.univ.filter IsOpt
  have hdecomp : ∀ x : W,
      (if x ∈ cone v then (1 : ℤ) else 0) =
        ∑ U ∈ OptSet, (if x ∈ openCone v U then (1 : ℤ) else 0) := by
    intro x
    by_cases hx : x ∈ cone v
    · rw [if_pos hx]
      obtain ⟨c_init, hc_init_nn, hc_init_sum⟩ := hx
      have hRne : (R x).Nonempty := ⟨c_init, hc_init_nn, hc_init_sum.symm⟩
      obtain ⟨c, hcR, hcmin⟩ := (hR_compact x).exists_isMinOn hRne hL_cont.continuousOn
      let U0 : Finset ι := Finset.univ.filter (fun i => c i ≠ 0)
      have hU0_li := hmin_li x c hcR hcmin
      have hU0_opt : IsOpt U0 := by
        refine ⟨hU0_li, c, ?_, ?_, ?_⟩
        · intro i hi
          have hne0 : c i ≠ 0 := (Finset.mem_filter.mp hi).2
          exact lt_of_le_of_ne (hcR.1 i) hne0.symm
        · intro i hi
          simpa [U0] using hi
        · simpa [hcR.2] using hcmin
      have hU0_mem : U0 ∈ OptSet := Finset.mem_filter.mpr ⟨Finset.mem_univ U0, hU0_opt⟩
      have hx_U0 : x ∈ openCone v U0 := by
        refine ⟨fun i => c i.1, fun i => lt_of_le_of_ne (hcR.1 i.1) (Finset.mem_filter.mp i.2).2.symm, ?_⟩
        rw [← hcR.2, ← Finset.sum_sdiff (Finset.subset_univ U0)]
        have hz : ∑ i ∈ Finset.univ \ U0, c i • v i = 0 := by
          apply Finset.sum_eq_zero; intro i hi
          have h0 : c i = 0 := by simpa [U0] using (Finset.mem_sdiff.mp hi).2
          rw [h0, zero_smul]
        rw [hz, zero_add, Finset.sum_coe_sort U0 (fun i => c i • v i)]
      rw [← Finset.add_sum_erase OptSet _ hU0_mem, if_pos hx_U0]
      have hother : ∑ U ∈ OptSet.erase U0, (if x ∈ openCone v U then (1 : ℤ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro U hU
        have hU_opt : IsOpt U := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hU)).2
        have hUne : U ≠ U0 := Finset.ne_of_mem_erase hU
        have hx_notU : x ∉ openCone v U := by
          rintro ⟨d, hd_pos, hxd⟩
          let cU : ι → ℝ := fun i => if hi : i ∈ U then d ⟨i, hi⟩ else 0
          have hcU_sum : ∑ i : ι, cU i • v i = x := by
            rw [hxd, ← Finset.sum_sdiff (Finset.subset_univ U)]
            have hz : ∑ i ∈ Finset.univ \ U, cU i • v i = 0 := by
              apply Finset.sum_eq_zero; intro i hi
              dsimp [cU]; rw [dif_neg (Finset.mem_sdiff.mp hi).2, zero_smul]
            rw [hz, zero_add, ← Finset.sum_coe_sort U (fun i => cU i • v i)]
            apply Finset.sum_congr rfl; intro i _; simp [cU, i.2]
          have hcU_R : cU ∈ R x := ⟨fun i => by dsimp [cU]; split_ifs with hi; exact (hd_pos ⟨i, hi⟩).le; exact le_rfl, hcU_sum⟩
          have hcU_min : IsMinOn L (R x) cU := by
            have := hopt_persist U hU_opt cU (fun i hi => by dsimp [cU]; rw [dif_pos hi]; exact hd_pos ⟨i, hi⟩)
              (fun i hi => by dsimp [cU]; rw [dif_neg hi])
            simpa [hcU_sum] using this
          have hcU_eq : cU = c := hmin_uniq x cU c hcU_R hcU_min hcR hcmin
          apply hUne
          ext i
          simp only [U0, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [← hcU_eq]
          constructor
          · intro hi; dsimp [cU]; rw [dif_pos hi]; exact (hd_pos ⟨i, hi⟩).ne'
          · intro hne; by_contra hni; apply hne; dsimp [cU]; rw [dif_neg hni]
        rw [if_neg hx_notU]
      rw [hother, add_zero]
    · rw [if_neg hx]
      symm
      apply Finset.sum_eq_zero
      intro U _
      have hx_notU : x ∉ openCone v U := by
        rintro ⟨d, hd_pos, hxd⟩
        apply hx
        refine ⟨fun i => if hi : i ∈ U then d ⟨i, hi⟩ else 0,
          fun i => by dsimp only; split_ifs with hi; exact (hd_pos ⟨i, hi⟩).le; exact le_rfl, ?_⟩
        rw [hxd, ← Finset.sum_sdiff (Finset.subset_univ U)]
        have hz : ∑ i ∈ Finset.univ \ U, (if hi : i ∈ U then d ⟨i, hi⟩ else 0) • v i = 0 := by
          apply Finset.sum_eq_zero; intro i hi
          rw [dif_neg (Finset.mem_sdiff.mp hi).2, zero_smul]
        rw [hz, zero_add, ← Finset.sum_coe_sort U (fun i => (if hi : i ∈ U then d ⟨i, hi⟩ else 0) • v i)]
        apply Finset.sum_congr rfl; intro i _; rw [dif_pos i.2]
      rw [if_neg hx_notU]
  have hg_eq : (fun x => if x ∈ cone v then (1 : ℤ) else 0) =
      fun x => ∑ U ∈ OptSet, (if x ∈ openCone v U then (1 : ℤ) else 0) :=
    funext hdecomp
  rw [hg_eq, iterDiff_sum]
  apply Finset.sum_eq_zero
  intro U hU
  have hU_li : LinearIndependent ℝ (fun i : U => v i.1) :=
    (Finset.mem_filter.mp hU).2.1
  have hsplit_univ : Finset.univ = U ∪ (Finset.univ \ U) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_sdiff, true_and]; tauto
  have hdisj : Disjoint U (Finset.univ \ U) := disjoint_sdiff_self_right
  rw [hsplit_univ, iterDiff_union v hdisj]
  apply iterDiff_eq_zero_of_support v π hπ _ (U.card : ℝ)
  · intro x hx
    exact iterDiff_openCone_eq_zero v π hπ U hU_li x hx
  · have hcard : (U.card : ℝ) + ((Finset.univ \ U).card : ℝ) = (Fintype.card ι : ℝ) := by
      have hc : U.card + (Finset.univ \ U).card = Fintype.card ι := by
        rw [← Finset.card_union_of_disjoint hdisj, ← hsplit_univ, Finset.card_univ]
      exact_mod_cast hc
    linarith

end cone_vanishing

end partB

section partC

theorem chi_eq_zero {n : ℕ} (E : EdgeSet n) (b : Fin n → ℤ)
    (hE : ∀ e ∈ E, e.1 < e.2) (k : ℕ) (hk : (flows E b 1).card < k)
    (h : BoundedFlow E b k) (hh : h ∈ flows E b k) :
    ∑ S ∈ (flows E b 1).powerset.filter
      (fun S => ∀ e, sumS E b S e ≤ (h e).val), (-1 : ℤ) ^ S.card = 0 := by
  classical
  let π : (ℝ × (E → ℝ)) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ (E → ℝ)
  have hπ : ∀ f : F1 E b, π (fvec E b f) = 1 := fun _ => rfl
  let w : ℝ × (E → ℝ) := ((k : ℝ), fun e => ((h e).val : ℝ))
  have hw_gt : (Fintype.card (F1 E b) : ℝ) < π w := by
    have hcard : Fintype.card (F1 E b) = (flows E b 1).card := Fintype.card_coe (flows E b 1)
    rw [hcard]
    change ((flows E b 1).card : ℝ) < (k : ℝ)
    exact_mod_cast hk
  have hzero := iterDiff_cone_eq_zero (fvec E b) π hπ w hw_gt
  rw [← hzero]
  unfold iterDiff
  rw [Finset.sum_filter]
  symm
  refine Finset.sum_nbij'
    (fun T => T.map ⟨Subtype.val, Subtype.val_injective⟩)
    (fun S => Finset.univ.filter (fun f : F1 E b => f.1 ∈ S))
    ?_ ?_ ?_ ?_ ?_
  · intro T _
    rw [Finset.mem_powerset]
    intro f hf
    rw [Finset.mem_map] at hf
    obtain ⟨g, _, rfl⟩ := hf
    exact g.2
  · intro S hS
    simp
  · intro T _
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨g, hg, heq⟩
      exact Subtype.ext heq ▸ hg
    · intro hf
      exact ⟨f, hf, rfl⟩
  · intro S hS
    rw [Finset.mem_powerset] at hS
    ext f
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨g, hg, rfl⟩; exact hg
    · intro hf; exact ⟨⟨f, hS hf⟩, hf, rfl⟩
  · intro T _
    set S := T.map ⟨Subtype.val, Subtype.val_injective⟩
    have hScard : S.card = T.card := Finset.card_map _
    have hSsub : S ⊆ flows E b 1 := by
      intro f hf
      rw [Finset.mem_map] at hf
      obtain ⟨g, _, rfl⟩ := hf
      exact g.2
    have hS_le_k : S.card ≤ k := le_trans (Finset.card_le_card hSsub) hk.le
    have hsum_fvec : ∑ f ∈ T, fvec E b f = ((S.card : ℝ), fun e => (sumS E b S e : ℝ)) := by
      ext e
      · simp only [Prod.fst_sum, fvec, Finset.sum_const, nsmul_eq_mul, mul_one, hScard]
      · simp only [Prod.snd_sum, fvec, Finset.sum_apply]
        unfold sumS
        push_cast
        rw [Finset.sum_map]
        rfl
    have hmem_cone : w - ∑ f ∈ T, fvec E b f ∈ cone (fvec E b) ↔ ∀ e, sumS E b S e ≤ (h e).val := by
      have hcone_eq : cone (fvec E b) = flowCone E b := rfl
      rw [hcone_eq, hsum_fvec]
      have hdiff : w - ((S.card : ℝ), fun e => (sumS E b S e : ℝ)) =
          ((k : ℝ) - (S.card : ℝ), fun e => ((h e).val : ℝ) - (sumS E b S e : ℝ)) := by
        ext e <;> simp [w]
      rw [hdiff, mem_flowCone_iff E b hE]
      have ht : (0 : ℝ) ≤ (k : ℝ) - (S.card : ℝ) := by
        have : (S.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hS_le_k
        linarith
      have hbal : ∀ i, rbalance E (fun e => ((h e).val : ℝ) - (sumS E b S e : ℝ)) i =
          ((k : ℝ) - (S.card : ℝ)) * (b i : ℝ) := by
        intro i
        rw [rbalance_sub, rbalance_of_nat, rbalance_of_nat]
        have hhbal : balance E (fun e => (h e).val) i = (k : ℤ) * b i :=
          (mem_flows_iff E b k h).mp hh i
        have hSbal : balance E (sumS E b S) i = (S.card : ℤ) * b i :=
          balance_sumS E b S hSsub i
        rw [hhbal, hSbal]
        push_cast
        ring
      constructor
      · rintro ⟨_, hnn, _⟩ e
        have := hnn e
        have hle : (sumS E b S e : ℝ) ≤ ((h e).val : ℝ) := by linarith
        exact_mod_cast hle
      · intro hle
        refine ⟨ht, fun e => ?_, hbal⟩
        have : (sumS E b S e : ℝ) ≤ ((h e).val : ℝ) := by exact_mod_cast hle e
        linarith
    dsimp only
    rw [hScard, hmem_cone]
    split_ifs <;> simp

end partC

end OMA.P327367

open OMA.P327367 in
theorem OMA.solution : type_of% @OMA.S_mo_327367.main := by
  refine ⟨?_, part2⟩
  intro n E b hE
  dsimp only
  intro k hk
  rw [reduce E b hE k hk]
  apply Finset.sum_eq_zero
  intro h hh
  rw [chi_eq_zero E b hE k hk h hh, map_zero, zero_mul]
